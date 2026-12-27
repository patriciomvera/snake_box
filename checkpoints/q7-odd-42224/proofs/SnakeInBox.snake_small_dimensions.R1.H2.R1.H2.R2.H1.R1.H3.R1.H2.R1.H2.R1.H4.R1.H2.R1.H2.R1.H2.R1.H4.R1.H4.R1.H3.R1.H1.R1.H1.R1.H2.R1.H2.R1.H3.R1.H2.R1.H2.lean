import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1572928) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 15906480325) (lf 958515)) (node (lf 1812127763) (lf 11068532859376786243596) (lf 14832853203) (lf 3285391)) (node (lf 10268893333) (lf 31339638464533) (lf 15369789603) (lf 3457325)) (node (lf 87046201075363972919820304) (lf 4362592315) (lf 16040943787) (lf 3260771))) (node (node (lf 13221666949) (lf 22542605918217) (lf 132505178579089) (lf 1859763)) (node (lf 46731190542357) (lf 16040468655) (lf 53332555702301) (lf 3244303)) (node (lf 120407194820755) (lf 11437260579116744491030) (lf 128108474179749) (lf 3522871)) (node (lf 87650737709102135901454371) (lf 860289795624386718) (lf 110016382146554406048989228) (lf 3244397))) (node (node (lf 92368641532036) (lf 128104447402149) (lf 51132995624981) (lf 8255266875)) (node (lf 117108257235077) (lf 91882494649641645491191824) (lf 139103322218701) (lf 3490073)) (node (lf 10478164982626875768844) (lf 35737953558553) (lf 9076870068535266394278) (lf 3375433)) (node (lf 29139809902597) (lf 46734412128261) (lf 9298240007368015970476) (lf 3375485))) (node (node (lf 3288473613) (lf 58827831894059) (lf 188022797254678) (lf 778303)) (node (lf 3691175955) (lf 3959857203) (lf 12986944728738600452128) (lf 3211559)) (node (lf 10671579287) (lf 16980074677) (lf 132506789404841) (lf 3424597)) (node (lf 125905424130181) (lf 1925325) (lf 62129856946257) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 1835104) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 15906480269) (lf 811091)) (node (lf 12013723795) (lf 15906218125) (lf 16846151899) (lf 3391749)) (node (lf 10805780629) (lf 93091568007182266614972436) (lf 57731139264581) (lf 3309873)) (node (lf 123708011454623) (lf 34638576148511) (lf 62129722712109) (lf 3424613))) (node (node (lf 1140924421) (lf 57728185999399) (lf 131955422757008) (lf 8389566549)) (node (lf 29139004465157) (lf 12819226791) (lf 68725718556701) (lf 3490065)) (node (lf 981886983952621714) (lf 135802505322663) (lf 1044961022799544484) (lf 3359035)) (node (lf 12013854883) (lf 4362477601) (lf 132507057873069) (lf 3342703))) (node (node (lf 42333143932933) (lf 792726454291169416) (lf 12544308434414017740820) (lf 16980598971)) (node (lf 6641530511650192507012) (lf 132504104607919) (lf 8265136760400524181660) (lf 3277083)) (node (lf 8117288054694580748428) (lf 31339638497305) (lf 1108016365720846502) (lf 3162443)) (node (lf 55528894341157) (lf 125908377182341) (lf 62129856929895) (lf 3473789))) (node (node (lf 82209907429036952849055752) (lf 1053937981860438178) (lf 1835220) (lf 1024097)) (node (lf 100615582834835) (lf 3959840787) (lf 123709890896033) (lf 3326247)) (node (lf 14966579351) (lf 12953493661) (lf 1925227) (lf 3359063)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 132507191877809) (lf 105564659515436)))) (node (node (node (node (lf 4630814725) (lf 1966192) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 7583965261) (lf 2056439)) (node (lf 1220629) (lf 3154468903) (lf 9224371956933029675162) (lf 3482023)) (node (lf 17044376608787) (lf 12148170901) (lf 107598678076773038304280612) (lf 3473717)) (node (lf 106113677861009) (lf 4228309039) (lf 62129722662989) (lf 3359079))) (node (node (lf 1677860873) (lf 89462576903014139050622984) (lf 5704933395) (lf 7852433461)) (node (lf 86321931657363) (lf 1450033) (lf 123709890978005) (lf 3490067)) (node (lf 51129505521691) (lf 1107989974220161174) (lf 13208364209916567371846) (lf 3506491)) (node (lf 29139809902627) (lf 106115624206496) (lf 132507057823917) (lf 3424627))) (node (node (lf 918828892453707908) (lf 1044931881915957384) (lf 121510330785941) (lf 8389501021)) (node (lf 7822230220957885309060) (lf 132504104607917) (lf 794719) (lf 3490077)) (node (lf 6375596059) (lf 11585104751532957909034) (lf 57731273498665) (lf 3293515)) (node (lf 99517145063587) (lf 4765294601) (lf 13503521126143666995246) (lf 3408255))) (node (node (lf 11879456905) (lf 26941055131685) (lf 1794139) (lf 794689)) (node (lf 100066162565266) (lf 12148170899) (lf 6913040483) (lf 3457321)) (node (lf 18144022470681) (lf 16980123805) (lf 7181459499) (lf 3490135)) (node (lf 25841275035683) (lf 7315497029) (lf 1085498367919587504) (lf 116560312827956)))) (node (node (node (lf 13221568645) (lf 819750800968704162) (lf 62128917192721) (lf 2056419)) (node (lf 46731190509587) (lf 7449600047) (lf 51133398294557) (lf 3547567)) (node (lf 50031738740763) (lf 31339772698647) (lf 107598678076773038304034852) (lf 3408183)) (node (lf 1335331) (lf 106115691405471) (lf 68726792429645) (lf 3506535))) (node (node (lf 92918464454789) (lf 89464347826477860678582280) (lf 14295916691) (lf 1024123)) (node (lf 117110136283283) (lf 26941055115281) (lf 121510733455517) (lf 3277079)) (node (lf 51129505521677) (lf 35737953558581) (lf 131407277777063) (lf 3408193)) (node (lf 55528894275619) (lf 6778691653) (lf 139104127590605) (lf 3252619))) (node (node (lf 1433759) (lf 58827026571307) (lf 121510330671253) (lf 16980484317)) (node (lf 1677910035) (lf 132503030800529) (lf 123710025195679) (lf 3359011)) (node (lf 86441664369572614550798358) (lf 12953542837) (lf 7047258153) (lf 3178833)) (node (lf 95119098552453) (lf 1477237857751449608) (lf 131957436268774) (lf 3539327))) (node (node (lf 7674638256168252833928) (lf 59926403964941) (lf 6376087579) (lf 3195139)) (node (lf 10330428900450345598996) (lf 12550824099) (lf 6913024035) (lf 3309867)) (node (lf 53328528777241) (lf 864793395117523100) (lf 16846266603) (lf 3318163)) (node (lf 56628003282983) (lf 100344827939109294114897932) (lf 1085497268139327664) (lf 1490998))))) (node (node (node (node (node (lf 141839281831940) (lf 125358553464916) (lf 141839281831940) (lf 141839281831940)) (lf 10846928735012546469922) (lf 13758931085) (lf 1007715)) (node (lf 82814444134824463330082835) (lf 15906250925) (lf 16846135515) (lf 3293443)) (node (lf 88520954929289) (lf 11363446580124630417428) (lf 15772475619) (lf 3522861)) (node (lf 123705863954589) (lf 4362592311) (lf 9224444023324234498218) (lf 3342691))) (node (node (lf 13221798021) (lf 57727112241189) (lf 132506252353681) (lf 1728691)) (node (lf 29138736029701) (lf 11745452199) (lf 68725987057693) (lf 3260687)) (node (lf 120409073901723) (lf 105015642841255) (lf 130307497435301) (lf 3178809)) (node (lf 11208532131) (lf 1581121) (lf 110016824881924623630434348) (lf 3309933))) (node (node (lf 92369178402948) (lf 97318121824393) (lf 12544308438262509879364) (lf 8255135803)) (node (lf 117110136316053) (lf 132503030849709) (lf 123709890863261) (lf 3522841)) (node (lf 14832345243) (lf 31339772715033) (lf 1071984270166999206) (lf 3408201)) (node (lf 55528894308389) (lf 55531042021381) (lf 9298226494919463764140) (lf 3391869))) (node (node (lf 2214731785) (lf 10994736874783114616866) (lf 188021991850006) (lf 7449862207)) (node (lf 3691241495) (lf 3557187603) (lf 15101321437) (lf 3227943)) (node (lf 12819095707) (lf 16980074669) (lf 132506789388457) (lf 3473749)) (node (lf 125906229502117) (lf 1925339) (lf 132507192107241) (lf 1277980)))) (node (node (node (node (lf 10872832132) (lf 131956697071716) (lf 10872832132) (lf 10872832132)) (lf 127004935774371) (lf 8707854109071898083468) (lf 811059)) (node (lf 14161207443) (lf 8707655931444491223180) (lf 14967070875) (lf 3424517)) (node (lf 10268876937) (lf 11363716796102272647188) (lf 59930162520101) (lf 3375413)) (node (lf 88521223381137) (lf 4228341815) (lf 68726792478821) (lf 3457381))) (node (node (lf 1677795333) (lf 57727112241161) (lf 1728595) (lf 8389566517)) (node (lf 46731190509573) (lf 16040452263) (lf 68725718491165) (lf 3358995)) (node (lf 1286173) (lf 135802505322647) (lf 1062975421309026468) (lf 3391803)) (node (lf 8338730055520019054755) (lf 11806208975238511067168) (lf 139104127639781) (lf 3482023))) (node (node (lf 42334217805837) (lf 1044931881915957412) (lf 102762974726246480931749908) (lf 16846250171)) (node (lf 7822122132367603810436) (lf 106114751766697) (lf 9298154428528259072156) (lf 3293467)) (node (lf 2214846487) (lf 35737953443865) (lf 1908841) (lf 3195211)) (node (lf 55528357404677) (lf 116561924366468) (lf 7584211047) (lf 3539325))) (node (node (lf 9731940489) (lf 1053944579064430763) (lf 1736856) (lf 1024065)) (node (lf 100615985504407) (lf 12282405043) (lf 15101206689) (lf 3375401)) (node (lf 14966841503) (lf 16980123829) (lf 7449976939) (lf 3408215)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 132507057856689) (lf 116559775957036)))) (node (node (node (node (lf 78582687194285503361908741) (lf 2064508) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100617059360931) (lf 62128917192781) (lf 2023651)) (node (lf 15944596496403) (lf 7449468971) (lf 1810525) (lf 3490053)) (node (lf 32437673631771) (lf 12148056213) (lf 107598382910851810972958756) (lf 3506485)) (node (lf 123705863905425) (lf 4228309023) (lf 62129722662957) (lf 3408231))) (node (node (lf 2751602697) (lf 89464347826477860678582308) (lf 745555) (lf 16577781943)) (node (lf 99516071190675) (lf 26941189365801) (lf 139103322218715) (lf 3522835)) (node (lf 15944730714125) (lf 1107986125593821334) (lf 13208364209916567371814) (lf 3522875)) (node (lf 55528088969251) (lf 1613893) (lf 139104396091597) (lf 3473779))) (node (node (lf 148437157003280) (lf 1044931881915941000) (lf 14832804037) (lf 14020088513050675347548)) (node (lf 1237015) (lf 132503030833297) (lf 6510338079) (lf 3522845)) (node (lf 4228112407) (lf 11585104751532957909018) (lf 7584161895) (lf 3342667)) (node (lf 125905424130211) (lf 7046995977) (lf 132507192090855) (lf 3441023))) (node (node (lf 14026940553) (lf 26941055131661) (lf 6376104027) (lf 1729450434148171840)) (node (lf 1253401) (lf 12550856883) (lf 7181475939) (lf 3506473)) (node (lf 35736342749213) (lf 16980025517) (lf 109412288176133265261609002) (lf 3539287)) (node (lf 30239321546787) (lf 7315628109) (lf 8892402629997261095088) (lf 125356405981236)))) (node (node (node (lf 11074117765) (lf 1035923583082487970) (lf 12396716473473078755344) (lf 2056403)) (node (lf 46732801122323) (lf 91277957943850287122169894) (lf 68725718605853) (lf 3178761)) (node (lf 10404368998033204142098) (lf 11437260579666835947558) (lf 130307766132963) (lf 3424567)) (node (lf 2886000675) (lf 106115691372719) (lf 68726792429613) (lf 3539303))) (node (node (lf 92919001325701) (lf 89464347826477860678565896) (lf 14698569875) (lf 8389615707)) (node (lf 86321931657349) (lf 62125695672361) (lf 123709890928845) (lf 3375385)) (node (lf 51129237020685) (lf 31339772813353) (lf 131407143526567) (lf 3440961)) (node (lf 29140078370853) (lf 5704818693) (lf 139104127590573) (lf 3449251))) (node (node (lf 11678236816) (lf 32438613270563) (lf 990909030104334484) (lf 139105000063196)) (node (lf 30238650343447) (lf 132504104607889) (lf 15034212510) (lf 3391779)) (node (lf 10805829787) (lf 12953542829) (lf 7584161833) (lf 3342673)) (node (lf 125905692598437) (lf 876621) (lf 131957436268718) (lf 3277185))) (node (node (lf 1204243) (lf 11068262641749675245580) (lf 6107586587) (lf 3227907)) (node (lf 10330428896601853558792) (lf 12550824083) (lf 13060772241828668530722) (lf 3326251)) (node (lf 35736342732817) (lf 1135009372759752860) (lf 15906726059) (lf 3375457)) (node (lf 56628540153895) (lf 14027432133) (lf 1007733) (lf 131953878499386))))) (node (node (node (node (node (lf 1204357) (lf 131955623329876) (lf 1204357) (lf 1204357)) (lf 10847144907794660253730) (lf 15906611405) (lf 1007699)) (node (lf 10134659219) (lf 11611185293) (lf 14832853147) (lf 3326211)) (node (lf 10805780631) (lf 11363716797751741530148) (lf 15504007331) (lf 3359023)) (node (lf 106113677910169) (lf 4362592303) (lf 1941613) (lf 3375461))) (node (node (lf 1122313) (lf 57727649128487) (lf 131956429430988) (lf 1126035161941164210)) (node (lf 46730922074117) (lf 12819226795) (lf 68725718556749) (lf 3293455)) (node (lf 837756402579759250) (lf 105015642841239) (lf 1062977070778040516) (lf 3277113)) (node (lf 11476967587) (lf 4362592313) (lf 132507057873125) (lf 3211631))) (node (node (lf 24740957921293) (lf 128104984289447) (lf 12544200348022960848916) (lf 16980599019)) (node (lf 117108525670533) (lf 106114751783081) (lf 139103322218653) (lf 3195163)) (node (lf 14832378013) (lf 35737953542185) (lf 1108013067185963174) (lf 3457353)) (node (lf 55528088969221) (lf 125908377247941) (lf 9298240007367613317292) (lf 3416479))) (node (node (lf 5435957257) (lf 10994736881380318601250) (lf 188022797156374) (lf 1720442135247568958)) (node (lf 10256632915856673923090) (lf 3959873587) (lf 15101305041) (lf 3260711)) (node (lf 14966579355) (lf 16980074653) (lf 131957033582820) (lf 3490133)) (node (lf 125905692565637) (lf 15705260236) (lf 132507192107217) (lf 1376296)))) (node (node (node (node (lf 1089541) (lf 1867876) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 1712209) (lf 679987)) (node (lf 12013756563) (lf 3288719399) (lf 14698569883) (lf 3449251)) (node (lf 720660063086346376) (lf 11363716797751741415444) (lf 59930162274341) (lf 3391797)) (node (lf 123705863938193) (lf 4228341807) (lf 59930565189677) (lf 3506533))) (node (node (lf 2751537157) (lf 57728185999397) (lf 696403) (lf 7852564565)) (node (lf 46732801187861) (lf 16040583343) (lf 105180088500219139439820828) (lf 3391763)) (node (lf 18143888236565) (lf 855784546461073558) (lf 1062977070777794724) (lf 3440955)) (node (lf 1351717) (lf 12953575601) (lf 139104396091621) (lf 3359091))) (node (node (lf 918820095555379332) (lf 8560081976655523119240) (lf 12544308438262509764628) (lf 16846119099)) (node (lf 7822230220957885309074) (lf 97318390276241) (lf 1826911) (lf 3326235)) (node (lf 4228128799) (lf 11511056563710617616408) (lf 62129454243941) (lf 3244363)) (node (lf 55528894275589) (lf 125358017388676) (lf 7449960551) (lf 3359103))) (node (node (lf 14026940557) (lf 1053944578930204834) (lf 1835160) (lf 925793)) (node (lf 100615985488019) (lf 12550840499) (lf 1013431976714698912) (lf 3408169)) (node (lf 8191210140627843104918) (lf 12953428125) (lf 7315742763) (lf 3424599)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 132506789224625) (lf 131952938975276)))) (node (node (node (lf 10000343173) (lf 127005875298467) (lf 53331750395921) (lf 2023635)) (node (lf 29138736029715) (lf 4228243495) (lf 53332555817045) (lf 3514795)) (node (lf 32437539397651) (lf 99517749035156) (lf 107598678058756990325784612) (lf 3522869)) (node (lf 123708011454617) (lf 106115691405495) (lf 68727060930605) (lf 3424615))) (node (node (lf 2751668233) (lf 89464347790445215167578120) (lf 679955) (lf 16577773750)) (node (lf 117108257235091) (lf 35737416622125) (lf 123709890977949) (lf 3211543)) (node (lf 51129237069845) (lf 1107989974220062870) (lf 13208337187768711561254) (lf 3350935)) (node (lf 29140078338083) (lf 5704884293) (lf 139104396091565) (lf 3506547))) (node (node (lf 1302673) (lf 1400875) (lf 14832803989) (lf 16980599021)) (node (lf 17044108140563) (lf 106114751733905) (lf 778331) (lf 3359007)) (node (lf 6375596055) (lf 11585104749883086422042) (lf 7047274537) (lf 3440973)) (node (lf 125906229436579) (lf 1477237857751449668) (lf 132507192090799) (lf 3473791))) (node (node (lf 14027071633) (lf 59926672416811) (lf 6241869907) (lf 3162371)) (node (lf 31337759301641) (lf 12282388643) (lf 6778806307) (lf 3522857)) (node (lf 18143888220177) (lf 16980025501) (lf 16040960235) (lf 3359067)) (node (lf 56627600613411) (lf 6241755149) (lf 1085498367919390896) (lf 1474612)))) (node (node (node (lf 13221601413) (lf 1035927981531652258) (lf 132506252353741) (lf 2056371)) (node (lf 15944596496389) (lf 11879702695) (lf 68725987057749) (lf 3162383)) (node (lf 120407194837147) (lf 11437260579666835947542) (lf 130307497681061) (lf 3473719)) (node (lf 6644097059) (lf 106115691372703) (lf 59930162339885) (lf 3441003))) (node (node (lf 92919001391241) (lf 97318121824421) (lf 119860996235410) (lf 8389615675)) (node (lf 117108525703317) (lf 35737416605713) (lf 139103322218709) (lf 3408153)) (node (lf 10477894764999764770828) (lf 31339772813337) (lf 135805726941351) (lf 3522881)) (node (lf 24741763391493) (lf 6778560517) (lf 9298240007368016167084) (lf 3187075))) (node (node (lf 1187857) (lf 58826892337187) (lf 6376022039) (lf 1007711)) (node (lf 2080579607) (lf 1466419) (lf 14967062686) (lf 3457315)) (node (lf 10805829783) (lf 12953542813) (lf 132506789404901) (lf 3375445)) (node (lf 99517145063557) (lf 181426532859980) (lf 131407344877742) (lf 102264782405656))) (node (node (lf 1543675923) (lf 11068532859376786292772) (lf 104576584825608357357961242) (lf 3252619)) (node (lf 10330428900450345598984) (lf 1482805) (lf 15504023779) (lf 3375405)) (node (lf 53328528777233) (lf 1564735) (lf 16040943843) (lf 3514795)) (node (lf 30239724199971) (lf 14832771277) (lf 958563) (lf 1523770))))) (node (node (node (node (node (lf 1335429) (lf 1736788) (lf 1335429) (lf 1335429)) (lf 10847144912193109418018) (lf 14832738445) (lf 1007667)) (node (lf 10403111059) (lf 15906218149) (lf 14967070931) (lf 3350935)) (node (lf 10268893321) (lf 11363716797751741530132) (lf 1876069) (lf 3457327)) (node (lf 123705863954585) (lf 4362592287) (lf 62129722712165) (lf 3391845))) (node (node (lf 22541129293829) (lf 31338833174537) (lf 123159329734800) (lf 8389566565)) (node (lf 46732801155093) (lf 16040452267) (lf 51132995575837) (lf 3326223)) (node (lf 981886983952629915) (lf 105015642742935) (lf 1062977070778040484) (lf 3309881)) (node (lf 11476983971) (lf 4362543153) (lf 139104396091627) (lf 3285391))) (node (node (lf 24740957888517) (lf 128104447385737) (lf 12544308438262509879316) (lf 16980599003)) (node (lf 117110136283269) (lf 132503030849705) (lf 139103053717709) (lf 3244315)) (node (lf 10537312397) (lf 35737953542169) (lf 1108016365787996326) (lf 3490121)) (node (lf 29140078338053) (lf 125907840311429) (lf 1957999) (lf 3441021))) (node (node (lf 5436088337) (lf 837765199746654370) (lf 15101239449) (lf 1024113)) (node (lf 87421443301523) (lf 3959840803) (lf 15101304993) (lf 3309863)) (node (lf 12819095703) (lf 12953493677) (lf 131957033582760) (lf 3539285)) (node (lf 125906229436549) (lf 1679437) (lf 132507192107185) (lf 102266124582956)))) (node (node (node (node (lf 4630683653) (lf 1884262) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 6510223437) (lf 13651140117477859147826)) (node (lf 7748434236364146507923) (lf 7449485359) (lf 16846119067) (lf 3457285)) (node (lf 1269787) (lf 12148170917) (lf 107598678076773038304280644) (lf 3424565)) (node (lf 123708011454621) (lf 4228341791) (lf 68726792478765) (lf 3539301))) (node (node (lf 22541666230281) (lf 57728185999369) (lf 6107603027) (lf 7852564533)) (node (lf 46732801122309) (lf 8781505959783715651750) (lf 105181121531399715726917660) (lf 3424531)) (node (lf 18143888236557) (lf 1107989974220161190) (lf 1892455) (lf 3473723)) (node (lf 24741763391523) (lf 12953575585) (lf 132507057823949) (lf 3391859))) (node (node (lf 918828891648401540) (lf 1044928033423917192) (lf 14832804051) (lf 2072701)) (node (lf 7822230220957683957892) (lf 132503030833321) (lf 6510338139) (lf 3391773)) (node (lf 2080595991) (lf 11511025036863824265240) (lf 7047274597) (lf 3260747)) (node (lf 95119098552483) (lf 843847) (lf 7449927727) (lf 3383707))) (node (node (lf 10805715081) (lf 1417261) (lf 15034122392) (lf 925761)) (node (lf 86871620378770) (lf 12148170915) (lf 1859683) (lf 3424553)) (node (lf 1318945) (lf 16980123821) (lf 7449960491) (lf 3473751)) (node (lf 1368103) (lf 6241755205) (lf 1085498367919587536) (lf 1409068)))) (node (node (node (lf 11074084997) (lf 127005875364007) (lf 6510223377) (lf 2023603)) (node (lf 29139004465171) (lf 7449468967) (lf 68725718605909) (lf 3522821)) (node (lf 50031738724379) (lf 1499191) (lf 107598678076771388835266596) (lf 3359031)) (node (lf 123708011454609) (lf 106115691405487) (lf 62129722466349) (lf 3457383))) (node (node (lf 9740061028098951421956) (lf 89464347826474012186542088) (lf 14698586323) (lf 2056315)) (node (lf 117108525670547) (lf 35737416605737) (lf 139103053766869) (lf 3227927)) (node (lf 51129505521685) (lf 9076653868811560468630) (lf 13208364209916567142438) (lf 3375425)) (node (lf 55528357404707) (lf 6778626117) (lf 132507057627309) (lf 3539315))) (node (node (lf 1433745) (lf 32438747504683) (lf 14295802005) (lf 16980599005)) (node (lf 30238247673875) (lf 132504104607913) (lf 778271) (lf 3178785)) (node (lf 6375858207) (lf 9224227823600260169882) (lf 7584161893) (lf 3457357)) (node (lf 99517413531813) (lf 1477237857080344584) (lf 132507192058031) (lf 3506559))) (node (node (lf 14027202705) (lf 59926403964965) (lf 6241869851) (lf 3187075)) (node (lf 10330320810210796666888) (lf 12282388627) (lf 7181492323) (lf 3195179)) (node (lf 35736342732825) (lf 16979959965) (lf 15906726115) (lf 3277149)) (node (lf 30239724216359) (lf 7315496973) (lf 1085498367650955440) (lf 102266795671606)))) (node (node (node (lf 11074183301) (lf 1384489) (lf 123709085556881) (lf 1859795)) (node (lf 29139004497941) (lf 12819243183) (lf 53332555767837) (lf 3211535)) (node (lf 120407060603027) (lf 11437233557518980268054) (lf 130307766132901) (lf 3506487)) (node (lf 6644129827) (lf 864796144299262110) (lf 68726792233005) (lf 3539307))) (node (node (lf 83572548509828) (lf 92919941079177) (lf 1744981) (lf 1007675)) (node (lf 99516071190661) (lf 35737416572945) (lf 123709890928797) (lf 3424537)) (node (lf 10478164982626875818004) (lf 35737953558569) (lf 1108016365787996386) (lf 3547567)) (node (lf 55528357437477) (lf 55531042086981) (lf 8855504637150434525356) (lf 3219847))) (node (node (lf 2214731789) (lf 58827831877675) (lf 188022797254726) (lf 909407)) (node (lf 3691192343) (lf 3691421747) (lf 1843297) (lf 3522851)) (node (lf 12819112095) (lf 16980123835) (lf 128108608659625) (lf 3391829)) (node (lf 125906229469349) (lf 1794253) (lf 1974385) (lf 1245208))) (node (node (lf 1812111379) (lf 11068532857727317475340) (lf 14967087323) (lf 3260675)) (node (lf 10330428900450345582600) (lf 31339638579221) (lf 15772459235) (lf 3440941)) (node (lf 87046200935750735069642768) (lf 35738356244535) (lf 16846282987) (lf 3228003)) (node (lf 56628540137507) (lf 14832738501) (lf 958547) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x562354c7cf0d51183e3d9860e8e0b1ed430746df8f6e183a36ec7b10c1d1b6e3d7860e8ae71e742b946d98f3e15ca27dc77f09f51b563c084fa88fb1dd423e43f98eaa0fe2359c75707f10f763a883dc85371c1414d46b18e0e0a6a0d0c6df03411abe36c81a08d5b1b740d046ab8db606820acc6d502b1020e35980828d531aac04146a58d5e020a350c6b101051a76356808280d31aa403440538d4a014a34bc69d00a51a4e350805280271a5c009468b8d16004a347c68f00251a2634980128d071a2400940038d06000a33fc67f00051a16342800291fb18b447e48a58bf6229246cc62d11b124663158914920b10dc48248ab8c5620e244ec2e5113921061518840854f0a9c48c46a38d46014a35ac00311561ad249ec6130a5519e633c8002927700e4124493983f608da399c73f0e6524de1a9870b0e531f3c39449358a0206aa353c60b0a210b4e3e786a685870b4c161805a8f07000c27d86850e6a1e0a499c0e7126310ec047467b8236000c33d86c68e970f742e8874b0f7e1e92437c86f060d24be0d48624925b135c26a88548daf014c34e87bd0dad24ae02b805507411a8e3d386a292530b7c46144cb8256132a493c42d088d249600c852891230cc419780eb1121248e074810c91ff0e741cd805a8fc30d743f0468d91fe1a34182492185be2112436c2d510d9247e01e8078923b10b4231491b89fa13fc2ee49198b0209a248bc1e10a4d2456170830a8ceb1ef433a80029227037c07d491181a6118a487c611121b16cc32d490b860e1eb422347538ea60f72484c0ff0e1a0c1a465c6311195241e16f831e920b12dc2484903882e0f6243ac33306620aa443a4901865a08fc18a48ff8c4e181c30586530d86144247ec42d0772112443d850e906713dc27c881e893b18a424e844686ff0d041bf82e5075620cc47648fb8c0a111a47cc2df117923de06d80d7105523d60e182df061123ce0f7833291e30d1c18648db8772236a437c60d088d1bc643786f0913f18a4329889f088d23be104885291db037c18e47c9879e14d23c5c4570a511b0e3e4878a8d7f1eec35f46998d321b0a34fc69f00a523ae17081c306920c0c474c70d01fd239e1fd85f891cb0f3c278853091c70df41d846918d221bc2470c211065d1bbe3dd86ee91bf100c29548dd8aba149a3a6c74d07b91d7e2c6881e8d7b1af43af48db89e2143a46cc3b90aae1462094c0870251235e056849f11a523561dc886091a70ee422248d183b6149a467c03501fd23362af85269197029c22448c985ae17e2081c1030491231e104832e8e9f1ddc340c3dd0d021d3a094c16102511b063be86c09043186427f870f9042196a346c70f0e221a3434887c70f16231632986030a2122c61708844832713f42af88b0830f061c0c948c383f60c6a460c1fb0aaa08da45cc4b7117122fe31880a706191da63e78768917b18ac18248bb83220b541d848b9886e116a45bc1e1079214a245ac5d30a0614fa459c0eb00b522c60e985268f9b1f343e7870a915f0b1c02d474985b60b2402d46778cee1d241ee48ad85c20c12455c7bf0cf122a6216846080cb0f5c03283d4914f18fc1a848a58c06181c28a88a390520c12450c7f50386203244fc7c70ec31eec3b0489d87160c7244dc2a904a1226628085268da31d2c1ee46958d2a1b4244bc1cf03550e661cb839884cb09ec140856d04c91bfe14086ff0ec1225612881a304a5224e1ca83309123083402d488f8f5a1122446c66b1025200e33888088fe71fd431888068fe3200c3f8862d0fe5222e27e85248d9f1f1436748898b5a149a443c2cf0b6a17e2442c40107fe196a401c62f0c62200a441c6130a4d1f263d587c89103082417a833290ff145443ec78b0d221c4418543998732016a43dc78b0f561d8a439c20d10e60e6c43cc617066921de10482f5065921d60af805a90e70e6c1964871858a0834128486f8d221c42369c6990da51c063d5870090db0b1402d47878f8a1e1a435c36b102521a6337881090cf12a432946c58f7e1b123ffc6ff0e1d1fb605c885e8dff1eec37f47e98fd20b2c16787fe8fd31fa416b87ec90cb205c39c486383b6092237bc7bf0ded2186216844890bf10e4047485d8502145c37f87898f761e2242dc68d0ec2111242cc2d70be11b963d386e4906b0dfc41a485790621baa38bc0f90e2e1f3c35d485580a60f7434f87bf0e95214e197833302ce03ba3cac7bb0f291c8634c872090a3043c1a9484f8f9e1f32426c6490c49212e27e855f0a811c6e3dd871a8edb1f4c3dd876c9093058c24847158d321c52423c5e509d91c3638686bd8f8a1af23d6c7650e25064e0c9805a8d4f1eb4307468780a61a1c353484583760c12421c1c9060921060d3821c907f0ecc22441e38b62078c293483d85c2194c183883b90361f1a3b2c6950ec920e617083068f871f143e148378f0a1e463e78790906b0cfc15b81fb07560c6c419c73710631f3c38b482f8ac60b6412980730bf120b6002800903d520ae00180530cf21efc34f467d800619ee33e867a90531c44413c7ab0f15209616f83068e7b0eac34c873c90471f143af4821896613041f2481f80060f7433d87b90e99207625e865a90371a34387481988460b642fb48178f8a1c320c1c18d0306016a226c56104220942222c4450bfe113240ac3390fe9) (ReplayFast.packedGroup 6 0x1702477c00911dd28663b4845e8f93153c27887c8942f0c6429a4a15876e0ef440f4a13877218b428a4a118666059c1974a0f85ca13c40ff825b036e14d4355c6ab0f25283623187058ea21c12505c5c904be15ca504c42d0952028444f49c78ea21e32190c9c70641281e2c981c910fa15324c1c6530f8e1d843c48982940b072418548db8c5a236a501c4391402188c18a4a0183a2077400549ff8a2a02440d6831493fb092c00b825091df0bd447749fb83b2094a463c2f5118d27e621c808508b51e8e3d1846282c308441994087810e05824fbc1e104a526ae20085f89113077c444449d89a212744d588a893eb166c44f454d89e2153428849f38b0a17e24f6c2f711fe27b402d49f185ca0e2c19049ef89e2153429949ed81da0cc24f5c36106d61ff41c0880082c3058407742618e9a098434949e98a06174c2a449e785ea085419946a78d4e0c2a43cc4a9124d01c61258071049d0cb643c832c926f0b8431e89371179279610c86330435278e2d985a707c9237e20488de921718c4485474f89e61d3a19ac2d5058a23fc02d80eb066922ce31988b293c31b8c34949df837219f24eec55d1115276e0e1851892db15744b649d985ae092a4ebc5d30a0615024eac0e70219234627e85b111a1274e3d1845e93a3180c32946058f86208c22186050ca5273e0b783b0939b015c01f49cb83ee07cc41541e585a216c429285270bf207941fd83ca93930eec22449c7931e14d24e2c31f0c1a118a4e1c3cf12391d0e287874307a927063a28762937f0d1c04f817711d223c224ec42d014e12724dec1ef0a6d01f603e80e493770aa40b5839e93731e64232450d8dbe0b4c38a875d0f820c2c225850d0ca526de28085290a4e16e41e547178e2e1d524d7c3cf0a6d16464d785248b0f161c2c849b588be26ce30485308833140c31244138832104a4d8c78509e21e442984947814e251a150c5f90bde0a842ee4945838625124d7c023079503462a784f101a108861e7853081a31dac3b787870e0e1d1428a83d7044214d2066c0cd000a03424d6c42d088e117c4d5c8230ed51efe15d87be9353029c3be487b90f6110a4d3c6f10f7d1af635e80f8934b0b4c38549a3877214524d0c2ef11dd1e663a88798933f1cec1d5499d89fa15124cdc5631111266636e87c6915f1eb418343098c5e073418442d985b222ba4cbc02b1055265616f8383063917861dc862d09e20f3c47e88610eba1d8c3c887070a6217841ea489385e6224a4c9c51510f621824c8c1fb118614dc4c7c7450e3922ce47f832f0662085c45949698b1a25a24c6c2eb0665262e2198435103d262617a82f7001525262228949076a2152482c59b1209261e1558218930b0ee42ac89838a1e1824221498186a602044bfc35106a615b408d86cd0ea525f61a580a102ee233a4bdc7510e3d25e6175831492ef0bc4177800a92eb044c0b8813e92e70244224497188760bc43124495822e125242dc85b0f8d25be3e38761088525b627e81e292d710c4224496989e624122eac5d50be91e963d285d092cf0ba421886da92cb052c07d428f851e1d2a4b1c4f30a1d0e2617280db07111e8e30485348e9f1d3427a867c8def1bdc34f47098c66141410a854085831c2416045a18b420f743d146c58d8a046a256c74f095925860a78352836713d40d9495f806203fa3d5c31b0f560c724aec5010a550e261c4831c92b716b432d4959857208ea479c23701a623ca4abc02f02ea03fa4aac5b907c9254e17087b8836706cc28844cf888e0fbc224447d885e045c24c847d085e11cc2234495885e1254267847c83031b5c0c049518faa1d1429845918b221d324a7c63f05a525362c3894b89e614424a4c42f092a111a4a3c8bf0e1a233a1c3c6f104750e161c283870d25251627885510a211d0e3c3874292871e3c28a4941904e144249fc5b90b560f92482c1bf0a2123de06980fa906b0cbc19981670f9f021407747c58552086a113c22707ad1db63b6845e89a7133c26988548f7f00d42ad823a8d5f096c27c86ae8f7b0ae402282808f7710c4223447988f2046a3dcc631014e0c1a3dbc59311b1104e20988548adf15bc3dac0030f671be4131468384be207a0dec0ab008e0eec01681bd0d051eae0fb87aa8f63037c3cf47af84ae20aa3d5c1f311ed1e9e1dd84448f3f03ec35d883111391e762ba85da8f2f14a4293840107951e0612d88a680d3011420b80688eff06fc11d477d85be1d541838779902e1c623bac64d09210bee27f862485f30bec17c800a8ee300e403c47578c46116a3aac2df0639151e16f831a8a87150c30985468e7f0b9441a47358c8e2412342c7350d091bee39a86fa8dd31cd437446cd8e6a1b321eec77907b9014e3bc805280071de400146cb8ef21b2a36ac7a70da919fe3d3867e89f71ee427d46e38f721b8a35bc7b90d6d1b463df86d08cf31efc33c46978f7a1a5a0d0c73f0341020e39f808280271cfc00946f58e7e1bd2381c73f0e051b763dd86dc8d4b1eec352468b8f761a2a36dc7c50db51aae3e286aa8d3b1f1434e46838f8a1a0a395c7c50e551a863be86a080d31df403446898efa1a223a8c77d0ee11d1e3be87468d671eac35946b18f561ac2356c7ab0d591a3e3d5868e8e8b1eac3cb47078f561d1223ec7cf08f90a6e3e7829a8d5f1f3c35741598f9e)) (q (ReplayFast.packedGroup 6 0x89e1b082eb087e089c084c109062a2b2407482eb062a079c0ea85ad11f6057e07482eb062a0dd44c6832d0c2a18440af808f12b6121409348fb8436015c14e82ab008217d4275810c844f203c3f283730fde20340df855109e210fc4d283b90a2a1e143c687910e8e089a188caa30a0a0c4240cc5611032150c107823f030e275402d431181222a8c18888d5041606ac47d875c959f0e8c567427791b609dc28a4a0d885a283255bc6110c26158c2d68ae5110a2ada574c80f0a96153c2a9880d10222b9e2d68ae51042245c1e583e1083a0a82572c5630b5a20842924a9395261f8a152c2eb05492b8e020810c95c32b8419842a586c20a92570c15f042e0e7a4ddc63f06c21ff2084c5ad10420bac05f80b30202042456483610a5628d41e5890f083a263419889bb09d9089e1e782270f912b160ef831510222a8c2808ac495bf15543f24add885a278256dc5ad1042266a4e0c54f13812a9e25487e2868b1f941a287f495170f3c48e87990a6d274e50087e491c318cc47048fb84aa2a2a44cc1d5113117ee2d885f88a6717ec47d4295852a14ca126c1ef004a0932478c95b154e2772432c347056e06ec1d5886511e10fce17189d287df0fbc1f98512915f18c404d88af0f51285e01989ca941b0f3c2a784f10db628343c98a1695ab0bc40598314956f245c1e54a858eca23524edc4ff1509223e2af85289113158427e8888861302bc1e1888f0611274e04d8ad4861302bc18449a1821600ec4bb831492d7077c2b1899b1342188455b47a98c62026c4b545d18ea21d142aa83cf13a5144e28985fd0a31105631789da8827104c2e8874b0f5210543434ad9896e29fa56bc62b10251eee318809b0f752b56218890a959707ec52241c5838a2b2a569c0ad10492b463238a7f08b5007600e83cc88e70fcc239874e959f1f9419fc801067e1fe2566c555101d261e2a2853f0346261a565c3c30a2926964d288069593079c0ea800a958f07241814ac583be158c18a80bf0f2d2b0e16c825095830304005486f85c221ba4b9c76512e52afe27f858293731f241e789b8957b18bc4564abb89e215444824ab98cf21b841014ab795460c5255ac66910252ace21f87f281a318b406847c58f8a263243dc4f1077221ec28a49a58c5a2032437c9a5115903461dc80d0854718c440b882310dd069e15181a695631ae40724aaf8c6608444c680e905d6280418a4aad893e2aae05689268def1bdc1314aa982e605ec3494aa787fe2a924f3c63313cd2a964ee85ad0796008c46e415f80aa057c086801700812a8e05980bf0015260610886330ac2151431083331422041c548496192c22602546c505151929f60048a7c954300940864a9f804214a254ec2110669165e2cb804b05012a6e0c88185020a016c10b832c94a72624529800a953306440c2805a8b6f1fbc2db85a907c92a5e2d785a507c92a560f081d30015062e0c5810d01762a4e058800a95230b642264a8f8bde01de03b85f0951b08542a24a8b8e52229a544c88507c92a1e4018800944b02dc5124a858b5614aa541c62104221512540c52914ff0f141f24a7d842a214a3d6c7ad119525063888585128129ee0d1821894f30f4c2884897859a225c0054a7780e601dc1284a7589121892539c4bd0cda2022538c6450c8e0f92479c8f301f529be1b787ee94db19b44084a6b86e21f8a534c35d0ff9299e1b287fc8d931b2408d4a65896e131c1f248cb8772232a531c09501461a124a9c0df12a527861e7845e87d70fac42a4087810e0cb247ac9e1040d235631688d48e1b03ec38688f494c30d7c3fe4a5f83760c0a52ec45b0a42008c1e64a4585ca2912494c33b1251296e2b181df13b1248619d892094b31cac38c4a578386228c4a24a5582a603e2529c215065d294619d87f88d371c3407c46758cea1a6a527c0a70fbd1ad6057809b0d6a01f2526c6671021292e4088a498cce204a523c2df11d9240e0198902948b0e2c18d4a43814e111a520c6790dc2081a51fc1c9126d28f61708a0494770ab42fa4a398b3628de1dc8982946b14ac1ff83ca8daf166c0e486d6943f166c4dbc6390ca526a62d285268daf18f431589191076194a152ca11065e06ac152839e82ff1b5c0bf499f8dde267a3bfc5590efd192e325857b06ad261601e810c92a70cf44c249458c5e251247ac62f11e917161a389528b7b16f41f085c48a1b18a428647ab86861eaa4c1c62913051c5e19e8716930b18c44d446438c5a261223ec64308f91816314860491a3157446849478692251a4d0c007136d178600489a082fb154c2f0406982fa01a2502c62b14092416313890491eb0cec47a44958c861252357c2e70d5d0b361668a1e8507179c14148db8a9e236a46ec4fd11b9287650e87e493bb16b44ee41a7834e086a4e0c4f10c5a10b41e783b90a6a27042244a338c261e5a518c2d30f0928be3618652945b00cc016882a945718bc1de81cd0a2918061fd8428861b13c42a7851086070c0c300830c9453154c1e789b38ed21e444d98462944f0844319899c92770b5449d4a25818a002a511c3b9089128861ca82f3065d287e0ec893a933b157c4ce4a1d86921fd2438c871041a0b1450e80170495287602b803f10e101c6038803f049d153631781c90b26153201cc2d50072094a50dc7f5067a1fe2141c2830aea) (q (ReplayFast.packedGroup 6 0x96c12b87370e7620c40cd86e10dce19e402980ab008e072c1e180290d1504c640788030cde20441b987ef06c21ff41ba87e313761f7c07a83a3043e0adc09d87f905ca06f42ae84fd0b5a277444c852707662a8c0d68ac9061e01ec0b98353021e080438c883110461cdc1d5812d02621112100c89d148a034c0f7808f0c2a186c21d89d7151105ce15b872d0e521c6c39b889d148a0eac069816f02e605ec08689cb004a02ac023868a837b1fbc15b80f5087e269440681bd0e5a1ca438d87610e6e227452283ab02e605ec070842d139602ac1e18448837b1fbc40681bf087e269417282b701ea229c1a9825704b6097c08a8113022e080430481bd02f62aa40968131025e215433e83c10b3a1bfc22541bd8fde0adc1d587370e721cec41886ef148a1dfc0de8a1684030b941a98113101a06fc21f89a5056e03d410083ab02f6223a100c2e50e7a1cda09dc36105d604ea084c66b1026200c337881106e61fbc1b087fd06ea1f8c4dd87df01ea10fc08487f905ca080c3f28301134a2034278854f077209dc38c8a45040207fc19f872d0f121b7428a88db085e10c40e5859d0ebd0cfe13b873901ea229c1a9811502261cfc1d5817b15520cfc0e5867c8e7f13c413a88db0f0a1cf621682d284070d843fe82e506e61fbc1ba87e31376230c39f871902e605ec3958823114e0d4c12b825b04be045408b812d02622aa442a867d07821112084c52f0cd6204c3378811100610fc17581090fca0c0457489a5101a0f3c27883b9038a208c3c389ff11a907163c9876b04050426297866f1022200c21f83a3043e04244d288030cde20441b987ef074610fc297821f021220340df855109e203d44d183730fde0adc3c2878f038a1cf214dc08f0c2a21d20e2c66f10220d843fe83730fde0adc14d8729043e14bc1ba87e3137610fc1d1817302f6042440684f10aa206fc447860d05ce0ba40e2410985d60d84084433f89e2223a14dc25703f2173c14d41c5837e1a4c33e80ab0786011c0e2885d0f1a16742c68765067e2152447c8a706a6095c12d825f022a045c097869f0cf221541e0859d10b921ee2cc850e8c671fd44f5888c82c318cc0b04851953e1e5a0cdc2e50c7e066c5224819842218cc30c854884ef18b413b42ff84820bfa14fc09d053d1ee62a787b88e1f1624387465d8c66197213bc54f04ed0bfe10882fe853f0ef414f47b98c5a21ea184c62d06111c963198a528e4718bc52b470f8c82282a372c2e3115d071631681c48d7b18c455646778c662a7232ec2f514f9183e30b8a828ae718c4521451989fa223a19cc339132912660c88984883318cc546401d880600721d3c633101d0d16316834510490e960bb80a10d7a23521a7c2df0f710d16542871282ff0ee431882b70efe16741d58033029605fc42a80ad067f12642254311925a11820cdc3510336081211cc03504710bfe106823d054b17dc2fc85a70bb903d6045834b0fca0d1c3fa83410ff2223417580f3100610fc1d1866f10220c0440689a506ea0d843f180f5062a06b40ee82a50c6608441978a11152227341cf42a581420ee421f880f15d213c44c9415f950a1e3207ac0f3087e03d4319821102bd03d605083b9087e203c57483cf11aa1d743b187690e0e247407a83d6853f011c0e5802b0026250a0afc2eb065e0ccc508808514020d841ba839f01960a7c073c0150491022e0af8acf0cde204417f88030cd6204c3fc8815060220343ef89bb074a0c445678561087e1fe440a8301134a0d843fe82e507460cfc216834513a60c3c40c85d70ba6061c04580e7021a00f402d834f0a8a1854308808f0242278c15283e4869f13bc30f86dd011e1cb442840e7820e039c561408b8bae061c2b0823d047e14f429d810d0116039c312805b0caa108c2fc43458ac20c544d086210c2e1874129853f0ba6179c38743118ff2205456783610ffa0b9418983108603077c56d42ff901e057c3fc866b1026205456787df06c21ff4172866f102226ec21f896b101a26945064277877213c4395878704ee0d42152c4c10cb5057e33788110cd6204c3ef83a710060e8c0af82a513020d12152c3a310060e9c337866b1026057c1a28811087e0a94406856315cd0a9640784f10746200c1d3866f0cd6204c0af87f5087e1fcc1a28ae907720a9418082ff0a2a1e144138769085a2b7432e860e854b203c1d18803074e19bc335881302be0d1421f8ae909e20f3c46a875d044f1da43c8820395ba197c298415f862e20443ef82fd06c21ff40af821f069e1c9439186e5040608561528aae840710b410f82eb06e61fbc1ba87e313760c5c21f880f15d22b1440689a509e20ee41018315035a21ec28a84a709321e2433b825f0b1a17342b9420389e20f3c0488aa311aa27040cc875d04061e4414b853082bf0d841758227027718cc152831502762b240748ae102bd04ee40687e50ab20ee417583730fde06fc21f89a5054a18cc1b083750fc610b410a898d065e2844074839f0832175c2a484ef0c32145432d878d0b0a1d9447e885d0276110a10ac80d0fca15641dc82eb06e61fbc0df843f134a0c543198217042a061c0f58005002e043406980eb00b6108c20c84ed11f613342c288a9138e146220cc4c10966195c1f2843d083123ee32d84ed0c8e1372152c63315460c4c10a85050549) (ReplayFast.packedGroup 6 0xb3c2da8377103a1f8c3228647013e0f9441c841d0e16221c2fa87910a96158440785c711c904c640687f50ffa09dc40382e10c5e0d1c1d187ef06f20724456870b10621ca4476835106a61fe412f825b021e0a8440783a70ac2084420c85430a8a28942eb861f08b6060c09842a18c5e07244568711104e13c42a7830d10de28ac2ce898a84ef10b43d685c4844f20340b087f5044e201c44686490c5e00dc1a3836306ca1fbc3f181c902ee027c4df83030e261c44360882701f2037c3fc82f30cde204440e858513c60c3421b83a7109a13bc53c8516844f00dc1a3888d085a232c3b38715117e07241b187ee82c3200c4468173006e03cc1d182970ffa0e0431f816110d20dcc1ba87ef0fc605dc11387f906820b9406f837f11da0ad415e871b0e3e1cb436088a706a603f407c825b022601fc4cb4227897a0bac1138a03062a116c0ee83cd0b66243c20e82ff065e284416c8a3b073d089e1758373018e02e4189800b0bc208243098611035601c440e857b0bd609ac4e6824882c322340b9880d006e201c07a83750fc602841d288d501a6037c41187f905d605844078ae909e20f3c0e24173911a00dc3f28035069620340b987fd0702089c3fa88a10c5e09dc4df82b70fc60ddc3f74227806a0d2c1b983750fde1f8c0bb822682e7223440687e5006e00d414b87f5114218bc4df8172852f0d844464277838615641c381c31579089e15b899f0efd085604f820591d20c0a101c3cf101d080606381fd8172002a0dec59f0b1e1d4a0cfc1dd018e0c520cec6970eb2106a0c3c5af0a4905fe326862482f713dc2984153813e1df209dc4ff1351042605a8ac0806f1f7c1d18a8708ce00da072c213065903462e585530a61022e27e855d11ba149420c807d8046002a01bc1090fea0e8c54388070fe619bc0458811006e19ac40985ad104201f40d68adb0a5623743f283b3101e06ec0e087ef06c60ddc3fe87e3070218fc17080ad10721c2c38987150e521d941a98117022a034436f844b094e20ca068c42d100d01f63358813006e19bc40883a3150e16b4410807d0ac62b6c5728917156e0f2c1f0841d0bf20a8411e899c80fb04243fa83a3150e201c3f9808b0cde20443358813033a1c2c41880370b5a20843f2807d01a21fe4494880f0aba23744788611130d034603e81090fea0e8c54388070fe6022c33788110cd6204c0ce870b0ed21ca401b85ad0a0e137c18b80d10c16180c09d84930cb61914323864907ca1ff41f3835306a211dc2b8819f0e9a1a0435b84fb0eee2b741e784af09ae247408a80e48277201c30487130eca1c2c3b483f308860ecc1da83bb13ba203c56e84d51065034608487f5100e1fcc045866f102219ac40980370b5a0344249865b0c921ff421681bc81a304243fa88070fe6022c3358813033a1c4c3b2842d037a05ec223407d82121fd440387f3011619bc408866b1026067438886910e261d9401b83810ffa0d8c32487ef11e2256c15b880f159a124c11d8233005a00cc0fa83850f7619f2032c67f156100de08487f50fbe201c3378811111a00dc03287e5101a022c03e87f901a207243f783770fc602b41a240d182121fd4403808b0fbe0e8c543866f102200dc03287e500fa1fe41c187f3111a067438588310a8e07bc3898765109e20341dc880f0ac210b41a28543088602b42e385d709261f8c0c380d109de180c2a286650c221334423865a81a304243fa88070fe6022c44681bd14cd01f64c0880e80cb04243fa83a3150e201c3f9808b101a070c3358813033a206c39d8711104e1a4438987650e161ca441884df0ab20ee4452851303fa182c30484f309ea01943fc83830a8e0ce40fb817f0fde0d8c3fe835306a202040a7813a80cb203408487f5100e1fcc045866f0cd60c5c2ac881303860ee40fe84f509e61824305819d0e22209c289881b0e761c4c3b2870b0ed21b942248443061219f433f83ef08e61e8435c88a90b4601f415b815302960eaa01bc66b10262034068821f09e214bc08487f3100e1fd41d18a8715d20ee41e782010e821d743c283d700ca1ea45158515006e06e433a4201879e13c411341fd8a2a20a40ce40d182121fd440387f30fca070c06841bd8c7e21ba0cec8ad060605ee3fe80ad02e70d943f140d18aa213c41e783b9085a034428a87b915ba1e143c684d509ae1e443a387c90a620f5403281f90b9a0faa09dc13b04760adc15f86f6827700b450b4131803a0522084c2fd02120e8c3ef880708ce2a1a097c9e30cb502fe05f81e70629042631987f50212203c33588130cde20441b987ef06c21ff41ba87e313761f7c07a843f074604c43f28889134a08543fc82e5025e0af41d482b502e61cb438d889d148a038c02986e7027505ce17288a706a6096c12f8273022a044c08b80530d262154373867d094e066c05587190d9e0502097c66f10220d843fe83a30fbe203c3f282150ff20b94444880d087e26942b083730fde0dd43f189bb01ea04bc396872f0e521cac38d87010e6e1f4444e8a45075607bc0b9825703fa0a5c33280e10fbe05ec0d689a1049d05ee13d827d0096011c2c6867d09aa1d320b9caa90dc604ee2168205033a1b72097c2e5114e0d4c12b825b04be0454089811702760eac0bd8aa9025e2154371867d0b3a066c0e582810e021c7209dc2e5114e)))) (q (q (ReplayFast.packedGroup 6 0x109e26f8426884b137c21244db89be136a276c4ed1011065e0cb88088313062440444b5896a2022259c4b3101112c6258880889cf139c4044195832a2022274c4e910111396272880889d713ac404441f883e2022211c4231011136626c8808883b107440444bb89762022261c4c3101113062608808897f12fc404418d831a2022271c4e31011119e2338808897b12f4404418f831e2022119c6f10465212e16e82e10c4a19343fe46758cea1682262c009000e0322081ca99041a040c439444d898a1132061c0c30629211e1d38a2090870744105856113b1210617781d106290e161728384853b0a7453d483f85d621cc24c8a9911fe240408642ff8c560bfa41cc4f114620c3241bc0ad0952242a410c50100152076315886690330d0c565480f88ae0c5205fc2eb017d200e15883b08b07191428185d30b051ffe2b082d70b4e174c2f847f782e612223f6c8ff11211f1628283a705ea18923ddc211074e183c2268333004a23da262c4c5007a23fa3dcc8ff076108ce15d82328f6f03ac19647af8e261d944934319863214da3d4c7a9015e1d3a173c62f05cd0f0631f838d0b9e0f023d1c7690f221e8a3d6c2d5123d0cde1d383368f4f0a7410c46818416150a303c4a90c5202b4303830b0e26206c3b287c70a66194a303c6070c1a227a297c52f0d0116ce29785b287530ea440745918b22203a262c4c5101d09de13b880e8f4322d440742a58a5e0a92045c08b101d1e0640c880e8eef238440745198a32203a3b6c8f1101d1d7e4c3880e8eb32a94407475593ce203a33bc677101d197632e880e8e7f212c407460f8c1e203a39dca91101d1c96392880e8e732a6c40744198832203a39bca27101d15262a4880e834f14bc0d34717933a203a386c9e9101d1c264b6880e8dff234440746f79116203a377c9d7101d1b9e46e880e8dcb277440746df9166203a367c709101d064e0c9880e842f085c407420f841e203a105c20b101d175e2eb880e8a7314e440745d38ba6203a282c505101d0846108880e8ac31584407455f8abe203a35fc52f1081086e297821a843b14bc10e45438a86203a2a0c541101d15162a2880e8a7f14fc40745d98a5e176229ec53d101d14ee29d880e8a07140c40744fd89fa203a2eec52f0bb915962978564889b1134407455d8aba203a2b3c52f0acd18d629786348d730d0c38646b78b4a17ba34dc2d70ac617e2113c497044d04de09b80fc8d2f00d449c468b8c561fd2340c2ad0bb919fe03183d8820b2a6408288728ceb0afc3a64671803e0432337c03b13ed0c0610483008cd70b841aa4215806a0852319c2f10fd917ee06d817101f11746014868e82bf057c3db45c98e3223b22e2c175028116ee05989228b6b16141d985128b670bac00480e90f8a0cc22d1c7870f8623122c8c4fd11991456170894e8073078401c44c58ac2183c47044af83760aec18587ff0501102e313840b15750f061e086650c121db2244c63f06a6229c08981150f5d11ce1b2840b8b3628ba1f9c62f0f0e1b6c51583ea87df1c742e8871e87d710d4219898b142a21ea1e1c7c9106e0c321e0c9510cc90eae31781c907020c2c1db83bd0e16262c50c41539436037c0a943a9834615221d2c4f107010e7e311842b12220cca1c3c1f90a6d08ce0dd8232870b18f416940a5814a1e9a11cc55504710e0e1e7855503f60b7c182870b0e2220c43c8869111860c7c29a88c107260e4407084f914590e06317887e86eb06ec1ba437f9332194a1bcc4d108c905ee2e4817a86ef0b844214375806a08121b9c3df07c6170a1b2c55912090d8e2b185fa86c3057407743478d86144a1a2c1df0ac6094a0aac1550ea90d060e1823a867f16bc2fc43398ee61e6c4da4309813e20920c3ca7f030d0c060e9824a85ff166c173c1c9061907160e28824857f07344ef42bd81be1c5a15bc48909b90ad6050862910f10a8e0a083f70ca50a860e488d8852f0b7c17087f684ef22142dc888a844f10bc22341af835e07d4357414d829a2952101c3e507ce21520e2c0df0d35060e1a087f882ef1d3c28a417385ce1e020b0c5910a4d04c62b185f081ff182c28b40f580c2050201bc671101203fc3fa888d026200dc0c187ef0b760ddc3f18177013e19bc410881101ea12f440e86450c8e0f9453f841d0a560a1420540f582c21ff407f87f505c203d401b87f302e6242401a87e4830703fc0b0888d026200dc07983a304de0de4262866f102216b44ad861b0c8a191c1f2841d08d629fc205814708b505ce07f87f502c21ff40988037111a201c3f9866f085a171405388110e262b943b2883e81ff200c07a81610ffa0e044468131006e0dcc1ba87ef0fc605dc33788110b5a0c043f28035056e0eac39d86bf12fa03fc4038091097a207430d864515a103d64468131006e0d041a5834701ea1fe43f287f5100e077c1758315018e02e40058501133621a20b0c803052e1fd40b0888d0c9204c401b836306ca1fbc3f18177013e05cc33788110b5a256c40e8493100e1fcc478842d05462194407890b0fca0f3c3058ae9038905ce14b87f5006e22341b287e3013e1924098866f0cc220442d6895b103a124c40387f311e2080c4d64161911a00dc1a383610fe904c6401888d006e20340b087f5044e1ff413b8807097a18fc1c0862f068e05cc33788110262) (ReplayFast.packedGroup 6 0x40c19183b0830b042440340c190da061417a80eb021a024430b8335048a18844c480c1004214a417587f505d61fc430b833503de0b2c16b82f305ba04a41d183250ff61fa4402880b0c7e0724278830b0e7a1c2a192c2eb0fe2203409485cb05e60b744f784f10f361e4c38a87870a9a1f9c3f5863f12ce1b6c185842f057e161c46d42f58c2e22cc12183348253084433b8129049200ec01e824793121b7a094c129007a091c30786de825304a441f8a008253233402b8677089a08441d382f5066603a409485050752176c1f1857f064a19dc2268a6d08cd0c9621e87c48253084417a83a7066603a4466819100ae1cdc0d68677089a211c03e800b003e006c0ec8771064a176c1f083e3084a04a423384e50292204440687f5100e1fbc3f1815f815a057a192c7370cee113410883a70f02152428183250b7e1094272865b14922312192c61f07fa107c22d846885eb0bd417b88cd0322230c192810d003e002a466c8ff1185232e2338806918b19dc2268810918719dc22683b114da065245ac2491167040c01e87b887db161437b43d587e20fb41ea48af8872002a2dac5b50cb505ae1ef841d09da05ac26e48a98d6e13b2452c2b90301228627e85430a7e29ec4414891858a2a62447c20b0015149e27e8526911b097c12b8854891f06541d840f981f2123c07d48478422211a204c0790bf21024028488b883a0f2a444c55f032e062402d85d7041e150a04ec09d12ad221e03c805a910b001405c83cd08b51cee2fc85f50ac2171c1e789b106191bbe175821114221cea163c56104221bba127c1df000e00ec33780bf049e0b1c10e483f816603a441f487f897a196a013c027047521ee1c582e50f6a229a43ac52507f617ba437c39d01da0cb2434c5270be20aac48d486780822752432c4c10cb5218639487f690af045408b881e85870b0c2fa483d831220a60cb805a90130c7c4ad469790520bfa275c42309d61ee218dc1fb05ca0d0c34b885706351f6631e883c8edb063c25a84ec838b18ac0e246bd863e1db235bc19703122022324c13b1501151e04f85468c6f0bac1d386248acf174c35b448f80c6060218fc1a30fb9080e52788068347068c1b587f3063e06b432386450c9218dc1b8836f07ca0f9c3fe88070fde1fd43f182e1015a0c2c38587110e52123c3fc838b06a60454101448f83460dac3f987f50c921ff4170831f035a0dc43f18807015a0c2c389876506de1fbc3228647091e087c1f281e90cae219430e85670d7a1f7c2a3808b10211af636f81910d7a1c9602a841f0c331374276456783460dac3f987f50c921ff4170831f035a0dc43f18807015a0c2c38987650e161da43228647091e087c1f2865710ca1864392842d0d7a2b742248195099a0ecc2768525083a159a392c1a306d61fcc3fa86490ffa0b8418f81ad06e21f8c40380ad06161c4434887130d82123c308861d0fbe0d240568555006a23ca247c48f0fc907a6002800903d1123e1b58a7106de0dc41f381a30fe60c7c0d686470c8a192431b86110c3a07840e9800b00f6123c3fe88070fde1fd43f1881105c202b4185870b0e221ca43c8820306fa0e2c3fc832f0e6e07bc2a985cb135d080e1a9835102e6044c08b825704be080c40f804507761742247c8650c32158c16b88e70a490c7e18f86490ffa123c17082fd006e068c3238619100e24fc40087e50fe614ac1d9836f06e21fbc3f181bb015a0c2c3898765015a21822c8c33101d21c9218fc48f05fa19243fe81a30c8e18dc30c899b0fba201c49f8a710fe62044295859107ce237c1fd83ff0b960dc43f1836f015a1fbc18f87f9071621a43ec86650cda1334433486985c21c54399830b06a60d440b981c7022e0454341486789da0654235431f863e11aa3f6c36b0fbb00dc400448f806e1fd41b58800863f1eb4308861d0fd901960a7806483fb291418f80df0fb9068e32386450c3229fc43386450c8e29fc30d886914e2131c22d81a303aa07f20d1c48f0fea00dc0d1880090d3191c322861b003e0f94263845a891f19143238a7f0c32123c49f8524819304ac064448f8c8a191c53f8619091e219e32a852a891f19140f081d30482077c4338a65091d219e3228a65035a19143238a7f0c36116c04886490c2218743fa87fd0fbe002c042833314361fe4181838b0e1620c426f448f8c8a191c53f861b08b602d400541a394d6219c322864714fe0bf424781a30aba04ac536846710d1219e09582fd01e621a443387e490d319143238a7f0c36186425e845b07ca13142dc852b003e0dbc0f448678c8a191c53f861902f2219429581ad04292196323893e8a8f0d241f7c2bb0376269c52f41a38c8a191c53f861910ca16b429587df0c8a191c53f86490c22186c30e836f0cae116c0808467003e07a40d183330ff21ff43f284d103f60cec1c583ef0a8d2196322864714fe159c247c6470c8a18644aa8524890f121c53a448d891a123c312485d8312016a426c1df15a9202602d87490bae17da1c1c33b07050fae31383ea8f7715843dd419b8716066a0a9c2fd02a508561a4821488e7189c23941c5867a071234bc5550d2d168e31385a2830f0f7c0c342a18b260a823d6c1910f591bc631588ac86ef18bc1bb44df867a291a1a7c33d069d11a626f846888df137c23744c989be1322236c4df08d9)) (q (ReplayFast.packedGroup 6 0x7663f788ff059a26241ca839d08aa113c33484bb097e12c4272812707ca199c40885a9058615fc2c0857d0c4a225c195885e810b032c3f78085065e26240ec824900320b1433480f6810b032c3f7861506da19a404280f789ce0ec2042c32d010a1fd43ef87e3013e0d6c3fe82e108b60ecc073800501ee00fc03783b081ef092412881ad03b6152c1d2880c81cf0d841d84085898a021400581d901cd0096334809f05c20f3c23287730ede1c5434c8707061606b412582490a9600941e083d907ae03dc03383e902e2199c0ce40cb84de07b440680cb072a288452682f3010e18441ab856313fa0944180803f054e015c53b82690c9617ca065c1ed101a032c47f82438cd2199c408823d8ac6108c2fb85f90aea14ba065c26f0c9e19a406541ed8cd21fd40e4859b0a0e09bc345864f0cce20440e8839d11fe0e541d7842306f612fc2a784ed0e760dcc26e41d1865a0ec41b08197000a00240f6803f0491032e1d8818f06f501563f287dd0312074c02a81ad03ae077c4e981d10fde2034065880704020d641b587fd102618fc313859b0cce204411e86530f8e1e24186423d901a0dac409862706d21f8c21c84930946116c44284eb0802153c39d40cb8fca1f7402a81df101a075c3f781cf0fbe10b41b487e30142032a077c59b1411032e1ac836b0ffa204c254863f13e901560e78055042211aa02ac7dd05d61f940e78009000e178430981ab06ce0c541ac836901960154135805901de21ca02ac007001206243f287dd0492092c0e9857b0b02015443b88ff00e617d42b28457127901560c487e50492073c0778055007d06260e981cf0fca1f7416b82cb10da0b5440887ef073a090c3fa818910de0cb4069816902ba09145088613047909164088621047b292c2e5866d14521e142a6880d152a08f430084290b7214aa11ec4ed097a11aa0c4c2d705961fbc16a886d03de08f412281890c4226241e788110aa6172c29b87930f0e153440688b708d506264088553073a0f3c525866d0b96062429b87930f0e153440682850c0210a42dc852c850b0a1419888830cb224fc26c84ec850b034c0b48a8b09da12f440342438fca1f7416b828510210846100897883a71f740b585df0fca073c0e987370536203412182a1074e084416385750aee1522163c5bd14ca16fc20082c5066627e442942c593121d5c00f80e685430e9c108886d058a2844310879d0a910a6e3f281cf02d60e9c1088737101a090c150829b05d620d44bc429b83a61fbc39b87df149220343fa81c905361ddc30e82c70cb50a863f28737101a090c0b583a705421ddc463862305ee262403e801f08b60b1e5398a48854306b43f281cf0e6e05ac0e987ef0fbe0a1414dc8470ffa18fc1be880d0aae164c3fa82e10c5e292414d870b0e221ca4413817306a625342898371076e0ef442b87e285371fd431782e10616027c5354243839e1f940b581d30fde211c3fe82430fea0a161b58a488487201c31682e10392080c43e82a083a70dbc524416b8fca08440e788110ac205ac1678251049627f401f8a77059e0a1c2fc416b8fca20440e987dd042215841d382eb14220b6412581df0eee1bbc16388ff00de29dc1b588130bf219a42e1840502d5074e3f288110ac208440e7803710020b5c12589fd074e23bc39b81ec8343096c0d040c18c5e03020e7c7e500221f720ccc00900b218544f2808f02c60cb20adc05502b60a6a0c5c6e90ea505f608b811310a9051e305860306a504a62118078824b00ec4fd410988461592082c01b0ee1040e1ce87b681830b8450340bd876e16743a140b5922a2982008c011035a04a418b821f016a034c07489d3079e1fd454a880d09e2153c05e862f100e119c060800b0332073c3f784d106f226e43b5876f0f0e1c1c3a2851105fe28ac1ea85310b1a204c2e7898b06e20d7c55c87e30ffa0b8c04b81150d39030600881d90fde003409481ad016a034c0748a95101a02f44038467043e274c3fa83cf020a03ac43683790ee61dac399878705fe204c1b8835f07621f8c3fe837d11fe0b8402e87f6817b0f3c48e89c709e2153c50940b5802221cc54c80b5065a08f41d840b5816a119c403842d002221cc54c80c1021a02440d6812906fa23fc1ca805d0ffa02f4408817d101a077c0ed81d30fea1fcc3f7818b05c21f8c185870b0e261ca43b289c90fed02f647f82d5002221cc54c80c1021a007c275891f050a051c20340b590e62a64060810d08d219b422a8109017a02d4408888110ee18441ce83950cd2136c09288130e6a04ba060c011047e00f447f832c8023040c19a8243021a02441d481ef018204a4192846705ea0eb41298011083e20442b189c11019101e028840702d5107e19288ca80230c9423388070486040c09480c107520cd4086832508ce0bd41d682530a960e5447f837d012208240f7842d1546062c3fe85cb079e1fd43f987e30c7e14dc170879b0f261c5439988230db60c2c1a98449099e13e427b801110ad0bd604881ef07620cc412282f5101a270440342f58c260bd2121c3a9020600f412187b8864b11a419283a8866b0ea41068334875322d443683ad0f6d0c96081820d04120424192803b021a0cd607583271176016a192c66d0206204400580e905ae12643dc41039122040a17aca9f1465030617a80c10492) (q (ReplayFast.packedGroup 6 0x2b24551808e84db18a416f8837117a1f8c3898973029109a627e83e102c109862a581fb03de09162ad8811152e1bdc53f85d30a85076e0ed87ee8487109c53b805700e6090644a821c847f13dc387406780ce19fa11ec2e50716229a10ac37109910846158823a841b0b443f74209898e24320f6c35b0fdd074e04f8ac683a316342ce86d0839f10c4217881e832f0a6414a416b82d61fe20c4c63f06a605cc42b407780ee109a0bcc7150f0e1a9a0b7c2fd143a1f7a0aec2fd02b7286c3ef413f86e2200209ec0250ff104c60e48512821318241f5410589fa14a4295855d0b8103be0bc821481a30ac447140cb808e0114060c2e50fed021e043835308ee11ec1bf40878e5a1ca436e87c108ea194a01cc5cd04be1b6439988a6804b1f940c487dd004a083401c8087107a03040eb823f0482077443586670762204447f836908461022060c7dd0fca00941068087007208240c481cf0fbe20f41b588130c720844403836706d21fbc3f180ef1412203433385850762204441788fe810f00e43ee80758cd221aa037c9150ff900e63f281cf03a606243ee802500de201c10687df010e03042b1803900aa01d455a8809054a131c213407580aa158c55a83b100ea0a9201cc7df00de03042b1880704120ca419188ff0072002c21c80cb063e202417d8a648197090c40940c18fea07bc406862f0182204c1b8836f06be1f8c3f787fd013e072431f89150e161abc04f862f0392245438888270e261a54385872905c213c42a782e7053e07642c683f110ae0d541a9827906fa273c09e40c1841a19a40f7883d07620df447f839500ba1ff406087e3013e0b842a786390c5e13c43e4879b0f261c5439986db12320d4c4538433086a06e415f811304c20f6c1f940c18c5e0db43f7859b03920f0a043c7e5039e074c0c487dd004a2934409836f00de29344098811100e1fd43ef87ef14da083425e8055107a0dc41af837d073a0ca419188ff0fc61ff404f82e10c7e0304065880d063e196c49f84370c4a146c28e825280df01bc525806f10261f7c3fa820d0cd218e4053883d076223fc1ca823d08461ff440682e109e2153c1dc808703b212a4066c2450fdd021e40683b90a9e0b840f689f3130501be559843f0fea08343ef806f06e203341b787ef01a2021c02a40d1814e0d7c3fe836f0fde03441b887e3087e083404382a5076201d402d815d020a20342d68869152a0bdc0ad4105893e072448a87130eca234a068c2e10a96158c40684f107720762043c35f0ffa0dc43f1837d11fe0174082880d0ac620242d682a5151e0ff448d816080df2984106808706fa01ba043c8110b961fd41708ab30fbe029c10681ef0aa601bc47f805d06e20dbc3f187ef0212071c0da84890e5a1e544d7406f94da01560cb885d076100963f281890fba073c0e98055004a201c3fa82030fe6034404388ff0fbe04c41be83950ffa0dbc3f7805d00de04263fa82e106161c2c38983710e521f8c3fb8047077600ac344406f8fca074c0c487dd00aa1fd40128807039e080c3f980d1010e1f7c098810910220df41ca87fd0b9618fc17088ff00ba06b4124806f00e60dbc3f781c714da0dc43f187f70e5a1cac3b087d10cca1334276813f092618242b9413f885a1b72084c3950ffa0b8447f8109101a13c42a783b903b229ba098c7f5072a1ff417088ff1026090c40684f10a9e0ee41c081ad04d2092a043c7df065a034c043836f10260db43f182b50eba1da44e14087865e10b43ef80870fea1fbc09883b103a205bc249857306e20d7c3ae87670fc61ff428a87150da613e427b8915028204fc0e3804b10ad04c619788130c720cb406987f50fbe1274308808707621fbc40987df06c2063c00487e306f6282407783570b0a165440682a7026220420e8c6110c2a0cb43fa83b102ba0d841af865b04da20240e889e309b61242136c7fd00121fbc40880c1101a24fc2d5849104da176426d82af1051034602a80250fea073c10188070fca1f740c481d305ee26244fe854b01a223fc07342698a96203427883b903b21fbc1b7881303da12a4122c36d0fc507660e4838081a3262416e81d9127620340d684f101a107b631e854b101a159427886d70772177c2868983070210bc218858b0b3219d2068c3b90701009602a87e50fba06240e981cf0fbe009440980d103da091417b80e781ce0cb2122c32d065e185430883b102ba0d8402d87cf000a21c401f824908da12f443f89f9080229720f6c7df01a211b40cb41d985ee262454a893a832f065c1d840d190261fd41be88ff072a01743fe80d114da0dc43f1836f0fde041440681098ac616b453b85f8820b027c17084f10c5e07242a7830b053e218438540d1872a1ff4170863f11fe0e741be819706e20dbc3f187ef013e032c124825101a22044060880d063e147c43f40d1884601e40828406819712f403984ed099a0adc43f8585010a2044404880d0c5e072443e82e6810b0f3c2e586650fae1f543a8874501a2117a012c0550fea1f943ee818903a6073c3ef868b01961fbc042839d11fe0e6c1ca805d0ffa0764334819706da1f8c08484ed013e133426e83e3079e00942ee80d901ba07b4125854b07821a4c121824481a3182406842458a9620342b284f1057e17d44a0891883db0a1c1618a4c821329dc03988630211) (ReplayFast.packedGroup 6 0x87c194816b0716054a130c3490701068e12d868280631f74018854b13c6068c16b85f9083a0f9453887ff10fe153c130880c834700c43f28555042a00c42a58809034609dc25e875880630dc401887e2874b20f427485d484c3169c1f084ff04c100c60188a6082fb1c2c394823c80630dac01885a70c8a21fc40387f50fe602b40be880d14de13fc1d28915035a06ec4cd87e4874b19142d3865b06b7124c3d7417d8062169c322887f14de1fd41708807015a07241ad403187ca13041b8880914de0d7c1b587e3101a1ff43fa81c905c200c42338807015a0d6a018c35f0ffa0dc43f1836b098229bc1f383a30fea1f7c04f8809101a18bc170817d02ea00c448488eb0703009450d417d901220343fa81c90c5e0b8404f830b0e22209c1c6870b0e5218fc32785df02fa0e3c1c0438d89e6163428843818c7e05f41c686a30fb619ca0bec35106a6095c0be437f84be06221bdc621002e24921bcc6210a4a0f1c0b04373879e1e8a1b7c5d705b627b21b6c749091d0bd631e872d0f8e0d441a9865304ae045c08982f486cf2b2418a43638c12142422442cb83920b2a1adc3b90c5e0c2c1c087130c121d9451143578e2a245219fc3dd0df10cd625f87e286630aec0dd8596831f063c3f1432f86fa0152195c1bf0b36168a194c2d70f750c9603c88fe8603174c42c420f8bae083c39f42fb883a0cfa17cc09f01be00d435c429785be1f8414b42f787161ff217ac68703790ba60fc818085c71ea428a42d9901e14a207fc1c90b361d9c3b18715104e03fc502414b85c200d42aa8349037622c448485450e261c440f786c10d2208c407d82b90566052c0c042d58b0a2822169c3cf07ad0b4615483b081df06ec07742cf86ee1ff2166c599077e12944e885168597166c30342218aaa0882128c4f10aa20f3c3e4853103ea15ac4c54241848209420abc0ad02ad071604f81c4858f158c09d400380061c9a162c4310132111a161c3430f6109be1578ad4824b04943f7410584de0412160c2c30fdd07a613781e8857f1c243f742b784de0dca157c26f10590a9e1b187ee854b1bfc3f741e583ca1fba028c26f00a10a2614487ee854309bc2e141eb84de07aa027c26f009d099e137826684d709bc135428b85161fba14dc26f06f50a662d487ee850f0b3c3f741d783ae1fba0e7c3cf0ed21e4456e865f0a6d00be0178958839b216c32941578c6218f425484450ece1d8438a87c702ae24520dcc36d0fdd020e1748115012610d4041877308c5055e0ab850b1039055e3b087c70eba06e40e686310c7a0b8440e82d30b1616640e7415582ae0552119c36f050e08cc3f742958fa61992143c36f108a1fba029c053058102f620780bc850b1c1422f426d85ca0b4a132c661031109862b1816083b30b840ec42458aba16bc43a42298b621fba112c6e510122b6435e42238f9a199204ec09d042b1564406416586ce1fba091c63905ca0e2c44e8a5906a5046e3138a1e813b08543278a4b042a05940fd803710020894111822903e607dc0f7821f048a02743fe81ed0ffa18e401b88010a9609bc08d812304c2201c1ac87f505be22f440d87c7103a078a130c4fd096210dc13083c90a52007c22d426189620f7c1ae854300a2175c2f385e5107a13b423384d90086221a091c64d06b21fd434582df117a1c4440d87010f8e09f4329825509261bdc293802305f208ac211839906ae048c2a185d700b508ae35b85f909da13643a441e386ba1f8a08dc7fd0c7211c42838037100206f42c7859f0df61d3427d83590fea1a2c16f88bd0e161c44169870104ca00dc400835d1316011c3f1409d842a18e40b2847103f613f41158225044608a42a581f305ca0e2c04e87c10f9620c439487150e06227437880d30fea078c3f78353021e020413682810b0a06f437b85270d0a0ecc564801305e210ec048808e813b0e2c17282450bbe085431c816508e207ec27e85070456089411182290a9607cc0fb809d10621ca444e82610fde078c3fa868b0de2229c1a987110102053c14286530ada1684131887b07e20fdc37c868f0d9602a408d4285909e18e401b88010fde16c416885f10b8e199427e81e30d161fd42ef84710a0e0a1c2b88284850f053c040863904c60a1c37c84ab0d96046a130c831113a1ca41c582e50bbe18e42388507006e200413088a70fea1a2c12f86f10e221c04143859f05020fd43294287909e1d343a584fb0cca0a1622e8514813b091410a863902ca07ec01b8801044608a42a586bb0dfa1c2c37887f504c2227438c871b0e561f4c10a863905ca0e2c0fd84fd0a96078c3f78353114e097c12285df02ca11c41ef8225044608a40f981f7013a09b4140409d8c7213f42a58585037a167c29386cd0e962b24332807b02a2046c342868702c2027413cc4670fbd09b61c580371002032c134c3690fc509861ef84fd01be1f7c23388070c5205842c28369154e194a122c669042b05941f183df03f613f42a5881302d220242d68a6502c105962a581fb03de09140b241698ab620420b2c1650cd2059401b88010a9607ec409831f02d220444048277042905a63368165844608a40fd81ef04c2156c01b88010a96204454b826907ca10742fc87490d6e1af4409880709fa1bdc29383b307fe100c276816902ca11ac2a2842d0c2e185413687f51132))))) (q (q (q (ReplayFast.packedGroup 6 0x17c432a83bf13c507461c5863f06a603040968135082e13820bbc38b0c7e1ca4427823d02e6199412f8257044900a61c5863f0e161c4c3888729104e08f41a98173071a095c08a8113022e2854289859d04ea05dc0e8802900d1089633c87a480ef00c418f82250b5a157413b85d300ed0efe25b85b511710ea616f830a873f0dac3fa40b586d602d21c0c561119102d63fa88070d7a26944068a6f006229ac46b87670e2a02b40e480b486ff127c53541d18d3e21540e8896286ef070c451841486eb124c195436f90621da44e2429b806a259446740f9872203e20c6c18d067a13b2095c12b0535033e09580ce80a304ac028404d82560132093c12b024d05260a487e2831b06343f1436989861f8a19ec4b50fc502ee05d87e2818b03143f140b181621f8a05bc0b70fc5050e0a187e2823b04743f1411f823e1f8a043c63b010d00e63208038860f18541cf4153862e054a0ccc631060d020e06c808281db03b40cc4309867a0c221b1c62b104903fe31580fe86bb17f41b1424f8ac6093a19fc439110901960408064865318c456941d38692074a113c629044d0a9e14382a685cf191417343238b4e160a0c1c18310010b9e2d58abe85270a4c2b742a389560a8a16ac0a9012e207a15fc41d1355072e1298315003225da061c7890fba07bc52d880d0b36189c172838b0c7e13c40ff80c300720c340d681cb13b2152c1f5428b85ca0e2c3e3872d02ca0da408d823d0fc612ac1bf4283839223e441d811a830f0f840c342458d7e0a2a116c09f027f04fc3f141d3813e297a0dcc2e5019617143fb41698e920b6c433407780ee17ba0a5c03702ca2002061c2e50db9029e2eb82a90a85004e009821480e723fc1d684230bf1004e0b485550186152c0098813063e09dc3ac401380261fe42aa84fd0186201c0b480371002152c10f863900e6029c116814b037209140f241b98fc61fd42c286068297193c0dc40a78a96030c2aa8037100205a400987f90c7201cc3fa88070c9e087c05387df02961f8c0dcc1b90cd2074c122c6e703d2022a0e9c3a709fa16bc54b853f0a8a175c14185e500aa1db41918486829718e431484a9015a074c27e86e70dee0584011898907fe0f7c36f866903221c92053c54b0186155401b880102d2004c3fc863900e61fd427e8807014e07940dd88bf0e261d940a584a90c0e0ca4222414b8a96030c2aa8037100205a400987f90c7201cc3fa8807014e13f40f286290cd20e9c3f1835d02961ff2039c4fd06d21f8c03987df048a0c4c4284245900e13f44bc8ac905aa058437b83fb074e13f4122836f0bf101ce17583a709fa02fc36f879703220b6c1898ac90b7603a403985f9152e1234498422f80d60432009c09d062e00dc40080c300261fcc3fa8a51045e1f8c1ae81b905ce1ff2117c31700261fd452880c30fe602744038037100202b41838ad30ffa1c4c1af876510f2204a009c5550186201c0b4803710020dac15f836906b2204c3f187fd05ca0e2c2548639013a152c216833f0e421ccc3818a45045a0dc4117801286e318e41a9811702e602ac04c84890d0a06f43de433f8c521d9c3e584430ca60ca61d983ec80270b941c584a90c7218a4223889f0eba1d9c2c2858f0b3e1ca437386f70312032c0d683b300250a764bb8ac905390c1e522877915a50b9e522877911610b3e53487e2853b24d4005422b856a078a0e9c5850452194c41d8a5e828b1fd450e81d2818705a410a82cf006e152c10f88010aaa030c334852709fa05140d4c6f70792149c27e85d70ba629fc21b84b10456108c2f4805b08ae06a41d38989011603b4246808e83531d7c30882f900a905162f885430a7e0e9c14e40c3842a2a5c21b8555006e200416781450c2e0e9c3fc809d018606b429182e703aa08040d442e78ff21fd4528830681871fe411480c305ce1fd40dd830791f21c2c418890701be0bce334827885cf030c3fc866908ce1f7c01a80df06b21ff452282c302461c7c36080fd06d204b43f14145842a155401b8801059e152c0a241a988b619a4258417f850209f4025888c828b2a5c21b822909fa193c10f853f0a8a179c2f281a90a461d7c0bf82e713120bac191801f0762116c0a2829a85cf10dc17341a989fa14fc2f285d70a8a2a5c21b8529079206a44c482e6835310dc10f821903520b9e3128487090619a445440c38ff229441a187f501861f7a167c1690a96155440980310dca16b411283c50ba601dc2b3417f85e605fa166c4b90fc5098e1a8835304c6045c19f417d82fa1bc2165c1c90d2e23e2130c2610e160b2c05687e30fba06e41ae82ce85971d7446a426184c21ff43ee81e30062204c16581ec84c31f7417080311026189c1308377060e02b406642618062204c1dc82cd03920982171c627094a166432942cd90361f1c38888270e261d94018881308e2189c16683b9085a0b8c46a42618e261d9431381b90fc612a4056842d089501be2eb85f080631f741b8803109661f741b582610fe629bc40487e3101a1fd440381c9015a23543b382e70e2a01ba17cc4d910910b9e1af87dc84c3119c3ee80310c8e0d7c1b887e310fe1614259836b14de20243ef880d0fea1ff4130809f0c5e072448a8711104e1a4438986c105ce0ca43f2803506ea255c17c85590efe08dc0b881b3056623d2194c09f0bbe) (ReplayFast.packedGroup 6 0x1014018806900760f8c080403b8076157401884050195040626582688077040403488070076124c01884e50bee083408288130c721f9440682151471041601d84e50bee08340808069080a00c42d284fd023604143cb8021000e25e418a87a70c2e150208dc4050076169427285f70e9201a40f381d508d6002c187831300ed0406034803b080a00c416b826909960f8c0b281430542059c1298105003200fa034c03b020201a416b818480d304bc03482f101720a642d282af06290406097806902020a642d2856104de046a034c101025e0a642d280690c2e05b4233811b86b2046a0b6c843033e002a08dc7e50ff200c440987fd0006124c0b6809d148a203438c87c3023505b6172838b00061f7c40683750b9101a6080812f0aee0a642bc85a50f421c342a585eb0ac205b410c8a7b00d105b60f782a9091e000c24980310ff2113c31282dd05da07f438c88130fca0cac4064101825e15dc2bc810082af0c9402a412f880a12c41f240a58062204a01dc7dd00761fe4202857507ca12c4403833d0062052c15085e70bc6124c05287df001e050c0b340a586b21ff42c28031102618f405086290ca61f1c3b087cb0da61f04394838b014a06e201dc031080a15d41f2833d0962201c240847f0b0a1f7408380b4800700ec00184050aea04bc1f284830aea0f942f185e70062050c12582ab04a617743ee88430a7a14ec0b282a1020a25c400c800a825f00ec2f285e70aea178c0978003080a00c40ad816d091e0f9419e81570f5a00f414482530542078402841578fea00c4409839908ce04ac11487fd100e2034061c3b902ad00ee0618031080a00ec2c2849310260f943fa868b09620cf440380ad0c7220743e38761124d05b63fc88151001030e0188405000600ec0a180c302da1f740b282a10307158c0b3c4670cde21340b3416d80621014001803b0286030c0b682870bd60a84127884d104214a423383ca82cf20843cb414383be0a840eb40c3807605b40978003080a00c40c182d7018613a42fb85630195030e16b803107620594150856303be296c01f82a9000e087201dc16d025e000c202803107c615e42bb803b0186056c0c1826909961154227884100160bc431a8624818710141f185a502da0a6406187dd01e300c40a182688187124c0188059902620343fa811b0d860bfa01dc7dd02da06442f5854b09ce001c09780030762016410e80c3007603c412481670ce1030e097837d001a0a642d283e300061014018815b06b2030a02cc37d001a0a642d283e3025e000c202803100b20e5c15480f102b6030e13481dd0996031c18a82dd10261f7c3fc880d0ffa13c406f83cf0516030c19040f1800a00ec124801f01e204320c8c00702da04bc00187dd05ae17dc4fe84e905a208720c1c1830fbd05b6001816d0ac2061627285f682db000c16b87dc807f17dc1298423007d04be001821f0049041e202803102ca09a426583e30906121415b80bf00a2041c097836d01d605b2097c19511fe0eb4097842300f2147c085897882db06540b6836c820f13f431b40038fba1f94083800306761fd4134800f880a00c4007814388ce132a007c03110260d643fe863d02961f942028585092612c415b88070c52194c3e087cb0f8e1c0c3b087290062204c314847107c60b94162842d124e0e1422180ab07660ed44198105071606b41b84003874600c440980f30b0a124c3fc814306fa0e5431c87fd08ce201c314842d0ca6227c3e087c70e521d843c48643088620340078229152e05cc19e80ad0132000c1a64143832a00c4202836d01d6138c0b684670286121426541078b0a00c408384b1067a02d4403412f91fe0e6c1d684230bba17da083c40500620f9408384cb0fbe28743f2834b04d22002083c577053215e42d2816f092600c4409880d0fea1f943ef834b068620043fc83590ffa18f42058101889e18da065c2a102c902d640987df0c722822034c2ef00d2114418a407787ca0484499406f859201ba034c505125d007600e839e804700cc15c8068803b01dc05a80310bbe2034317835f14de29ac3fe81c905c200742a582150fca05ac16b87ff14ca04bc08083df0c8e196c2c280cb0616024445c83cd0032008c12940cb88e20e2c31f870b0e221ca44278701047a0d4c065817304be095c087811502260a0450a8735099a1994147841309421aca080c7ff14ca0d7c3fe838b05ae0b8431f8a6f039229ac317803113c60f941c085f107ce0fec2e3845b01220c2c38587110e52213c11e8353019605cc332825f04ae045408b885709a628542e8401d816a0d7c3fe82e100ee203453781c914d618bc01885df03a21fe40b580ef0fbe041c1858711104e01dc406843f025e064400e818502021d520c8c43f0c8e0efc3e28184820f02d403b880d03a21fe45358a6f0062177c0b580ef0fbe0d7c3fe82e103920244054801d08e2191c25b83bf0cb61e143c785850e521c0c3de87f706fa0e3c39c880302fd007609783a714de0d7c03b89e3044a187453886570dbe108422d82db032217e400e85f500f214e40838332844b0e9c10487c507ca0c8c386821704cd04be30d8437089e04ba0e8c35f0ffa0b8453781c914d618bc01880290616248404b80a90fca158416b8091071618fc01885df09a205dc3bd878503a21cac3e886650b8e)) (q (ReplayFast.packedGroup 6 0xabc4298217107a07bc0f5801b002e01f401a880d037e116c21580930f1e1bd411a82b109d6055a049c03b01a2035400080290fba036c403803901fe1f9410a81070ff203cc32e820112f207ac00683590ffa20342cd8639037e0444313836512d206cc30588570212126c3a7809301b21a8434e87310ed602540c44109901a000401487dd01b6201c01c80ff0fca00ec1b2860b042a189c4b480d101aa041c3fc82eb074e03cc32e820112f20abc429821703de07ac00683590ffa166c31c81bf022200d4329832b0f821bb4394823503120ac41974107901a166c31c81bf022200d41a1815f01be04243bf802f020e182427982b30621044631384ab076e0d1c3294109868600d41b284730f1e1a6409b41078ee61dac34c81370b4503fe16b8561108603fc00784e5070103fe1008a0308b60afc0e5833f00f900e601d80d500021f740688639101a13c42a780390fca00d455d840b0f0a1e3424d83590f221d1c3fe81af079e0b4c11080830b9a285201cc0d5101a00ec31384f101a2153c14f80010fba18e42cd821f027a0d643fe82e507160a2c01c87890dba0c340db810881b7034401d8639101a166c0b380d58fba09a400040d18fba1f7c01488cb000209a401d8639101a166c31383b9095210b40a140818c7e09b202cc1a3047900ee01b880110d60002014cab5006e20041b58001800218e4406859b0fea00ec0e4862f00b2087c04080290fbe05bc0a2870b0e22206c41886910e02209c3e387bd0ca6126c2558215006a06cc4b48131046e1dfc50a874d05661b8c42a820702e20e4c0aa80db02220562014c037100220443fa803b0002016433480810c72193c40680bd0ff20b7c01488ca817b0e9c08383950255020631c880d1576102c3c784a309521c5440381d304f10166000880d0b36193c01d87f5039218bc09e802500b21f7c0c1815b0e161c4c38887690d82209c05e86090102144205ec80d0c5e054c06f80958cc21182040c09f039218bc28b83d31225016640687f50076000431c813d05be00a4403804b8cd2119a014c59b015a207441d8a048003204c3fa803b101a0724317803710022044018801d06be13c43fe863f05c200a42a884d1079e02f414284330096163402c800104b607d4355825080b30b541d5404b901a0724317894500960d5c3c7404b812e02a4170863f101a07244a287850f1e1ca40d78703026619f43de82570fee0e3c3494029902600dc400835f0ffa04f41c58037100220443fa82e10c7e203400e84f1006200ec0e4862f0a9e00a41d480a9009616742c681890e5a1b741e78a0f1315012e31f880d09e200e418687850f121ca41a98189026a0edc025403b81fe1fd4040880d00b2087c01b8801100e19a40c7821508ce1f7c0b780d1062e05440a7862f0b3600ec01a81c906ee21141de83b70e161c443488827005e08dc3bf836512d206cc1598609095a23d4520847701aa025435441518b361c8c0a7c2e1059d03463ef8035043e1fd40b7859b039218bc3fc829712420ddc3858711077a20c4348802f0efe03443d540ff8fea020431c880d0b36016431780371002078c3fe8215077210543c2878f0f121c543e38a3d05c6194c04d80af0882125c3a78514810300dc4008a6b102501663fa8037100204f4012813f1026064402c880701fe020416740ff88ce056a040c38b05be20340e488bd05060b2c0be8a3f0e1611dc12b88310e52066c44e86e10102053c3624059806e20040c8818f10221fd409f88130c7220342cd813d05be1f9416b862f0762078c1be87fd00b203fc3c2878f0f121ca438a87c7114e05cc50282e30ca6097c04d80af092e207a07fc80d006e20040c783b905ae078c3fe83b106fa18e42cd82df039218bc28b84f309ea03fc04d80af0cfa1b1c0a887c105c6194c24b874c82a31ca40bb835302a211e207fc1c90c5e0ee42cd8517026203fc1ae4059901a0ee43fa81c90c5e13c402c854f107211040ec4191956a04fe01b813e818b03140054185849a241a0bdc23f0f2a05ea0c1c7f5027a204c012815b11f1012e025840f07f104ce13f813306a905e644d8240817702ec549416d8fca20442a387f482d7082c10041678c4e028425483b90399057e01a83430dda1bcc19586c1026f037c09b8912828725bc329412f8ee605e43b5411b8392057a083c36d025603ac4494105894e012c1da84cf08221d841fc410189da000c2fa40f19022155c40640d782060db2065c12b00a20e6421187ac8077072434640038062204c01d8a97101a189c2db80030b0a124c2ef87dd001e1fd40e4828300b21a342ac816a8077000c3ee80cb001e203401d87f4819700c440980030b0a124c1148a9709620cf440380cb001e1fd2065c629015a021c40d87c7136d021e4128a5f027901a60f687fc807712c41308806801f01a40438269007611fc24084b1020e003c3fc403b80d2021c3f2803b092600c4065408782ca101416b80f100620f8c15b8143030501a601d8003080a1614249803100d2201c25880cb014a18e454b87df101a0f9401285b70c4e13c42a785690ff20d6432987fd0f821f1c1c582e510621ca43c4831d02e6021c28780d71429032e4098639152e203420585b680d316140188069152e02d419e4069807601a42a7880c80d3161424980311026203431c8a368077) (q (ReplayFast.packedGroup 6 0x78a036c1bf01fa219200cc0a503160644088801305ae053400c815e80d70644031c013031604ba030c2d7039a123c0c980ca80770eec01d405380c22ad2025c23d02e6097c08d874c802f0b5c0c88193111e0502009c01308ce018400b4039811a02240a4810d00d6013a01bc9890b21005e009804b1025004e00b831700261f7c0e9813d006e1f741b5801d0fea28744088a6f045a0fba009c017074e0c5c0298813027a1f7c03186690072199c0dd80130692062c408817702c210dc01a884b117a1c44348823703de151201cc317027a087c3ee82fd149a062c0bb81a90072059a031c0710fb900e606d86cf03d201f200bc01700721fe401b87dd0fbe29ac1b5835f02b61fd411687fd0716037c26f82bd0f3e1c640ba802b0e560302030c7dd003a29b201cca6f0fb9007e0618810802f1f74409804b002e204a00dc1bb0f7d005e038805302ba2b5c17e863900c206b43fc87df11f21c4c388881b0d821c043e386671022006c33480390b0a03e40b080030ca611c421b84ab08b6054c09b81c5003e03241c8839300c600ac09c807b10aa005c13f403982ee06b447c87110d2201b40bb806f0316036c07882fd030621641c081c3115e174c211814300b612c426c81210eea04aa00dc1ad0ff223e438886910e261b04385883105be0e8c3348335007203e40b0843708b6037c4768091003500e60bb81ad007201b63f281a9002600d410885f0807305dc0c580db01e2063c19a8187030621641c081c30072174c2118143009e047c0a4406180a618e40ae8ad70ff21f7c0308a4d0612206c3e387130d821c2c418809f02ce1614329806d0fca00d4489406d82ee0b5c06f8185026d01860298ad700e229340ae87f905be1f7c0c5817702220ecc03087e5002624840dd80350e161c4c38888310d2200bc11d82b10cd2063c1d881e306fa1ff43d5817d014609cc3444061831605dc03087df05ae01b4340820b0bae078c13581ab0c2e0502036c18b02ee0444078819f059a061c16f8639001600e408f81e30ffa0e2c334818f0292013c03688ed031a17dc38d84cd0b8e0a52038c813149a204c0b5866900e1014e3ee8053102502561d3818b0a89014e02987f5012a2932000c821000107964048000830f061c00041e186f600020d4c1a90001077e1bc800083bb0b9c00041db853a00020ecc69b0001075e163800083ab0d9c00041d38e6e00020e8c20f000100a60148782839b0bec00041cb85b200020e4c1db0001070e54a8000837f0c7c00041b9849e00020dbc889000106ce4508000833f1924000419b909a00020c9c66f000102fe05f80008323157c000418b89fa00020c1c193000105de2ae800082db1464000416b854a00020b3c6e70001058654b80008117022c000415f868a00020acc2a70001055e4ae800082ab05840004151959200020a7c899000105363cb8000828b276c000414394fe00020a0c717000104ee52d8000826b28d4000413391be0002098c93f000104be0f28000825b00a436a411b805213ea088c529000104260f38000820f075400040ff8b5e000207ec5b9000103e6291800081eb148400040f18792000206dc52500010366295800081ab14b400040d18a020002062c2290001030e2b18000816f16b400040a583be000204ac0010aba13f40c385df05d60e9c334809512f21e8429f8ac907ca175c258848713da108c454405390260bcc029881280c300042ae813a80a71f7402987f504d21fe431c835900c21ff204ac0010402075427e88110aba1e2a038c0010aba08a410681a90be1014e00080f309fa1fd43f2855f116e077c4bb831502d601c2014c507000300043ee8a6f005100ee01683d68053204c334803b0052201a01dc0371002000401d800102961fd44068053012a030c3fe4095800200dc0f6880080a700dc029880080531f7423380010052052c3fa406187160b941a1803501be0b0c47687190e3e1cac3608353025a03f2014c02900a700040664029901a00a40e18215014a18e431383a3000202543ef8349013e00d4181870b0e261c4439486950d22209c1a08237051a018418b81ed0ffa014c255849b016e13c418681f51456162c42b83dd0f6619aa05bc49b095620340e186270ca214440d984f30316081a029c97500a605d407a40618052203410a80a5012a1f7c01a8349013e070c18187110d220d0411b828d10361f1c41387130d2a1c2c39488310c72189c1d180010ff20b7c0f980b70ffa0e2c1c4805302ea0184151814104c619444a540b7800207b2052c00100750256000809394de2922014c037000200a4400803b94de204a014c667005100e605b80c480531f742338001005204f40b287f50fbe20343138001019a07b417b815280530294408401784b2097441540018002199c01b880110260dac01b88010052204c00b8a6b0072087c00085df02da09e201cc029102600042ef80f1006e20044068593027a00941b587f5002e18bc0e482df14d6119c3ef815b013e0c1409787130e221b0441385130a22182406f891307a2118a014c0010cce00dc4008813073e000440688071026046c09f401b829a03e200bc66d0003204401d8639101a166c31380010926194c3618108800300a43ee80390076034406a800101b6201c07f87e5042a041c3fc82eb074e03cc32e820112f2) (ReplayFast.packedGroup 6 0x4c3ef87f500361fe40138813006229ac408835f0b96154c3fe838b005617f41e784df131e14c2015c38b02a5009e34587f50ff2056c3ef803306121c2c38986c100261da404f83cf01be054c489836f08c617ec0138391005607fc21a882a80671a2c3fa87f902b61f7c00980cd079e037c0f187fd0716048c44e877d00fe1c6438f80a30e561d440b9846308ca10cc26b867a8053004c10680c5003e05640668011039204940e6842304960134122402782ea257a011c031003e0182010c013079e154c18c8a28803b02a40e38914803719b4009801d0fea2ad45598a6f14d60dfc1af80ad0ffa0b8431f8027003600440128adf0376245438587130e521e4424a81af0eca0b142228447076a0eec30481a30cfa19ac01183510226065c349401b80260d7c3fe8a6b0ff200843f28a510035009e21f846e803b201c0098ab5004e0c5c00e80110fea04f456f866d079e134440881e514d60d7c5378a650ffa06ec17083c10052171c19c87150e6600b43a08903006600dc48a85fd0bfe08843cc89e0806f0b8405480970fee19e41c7869e8067004c0fa84f9034100b600987690f22278430482208053004c0df820903ca02dc00881dd034e040c3a485f5084e015c2298267034a051200ecab5004e0c5c3ef87f5003a04f2013c013156a1fd401387f90fca0b7c5288a6b06be29bc3fe81bb07162b2c38c871d102e1cac3488a5f118202a401987f6804f19b4010c0131022007c05b81e505ae17e41fe8242803b29ac0778a6e803707ec0cc401785561772009c01b0fda1f744098ab50026293400b83a7003602fc01b82eb048e062c0bb842300e6000c01481608027204c526801b002e05941348ab5004a087c1d38177002604240a88043012a085c41e89ed08460b6c03c81cd00a1004e00d80170026062c4bc814d0042044200dc7dd004e006c00e8031002e009400987f3102204fc40387f5015a0aec0dd81bf06be1ff417089150e161c443948701005a196c2c28131095e1ef423880470fee0e3c0bf402d8fea005c01280270376004c3f9801b027e201c056835f0ffa0d6c48a401d8fba1fd400b8025004e06ec00d80130fe6201c00e881105760d7c3fe82e1005a02b424f89150e161c4c38887290eca1c0423e8533058a111c22283310c120eec0d1827d04f60d542c480450226215c4a481f10d5900b6535801a804f1f74537801b8fba2ad440987f5005a005c00d8027017a2932013c7f5102600b455a801b004e293400b88ff032a0e9c0c5817705b6108c2fc800302c222a424584190a8a02ec193822f0291009e55a87f5102600b400d8017149a009c247401b8746005c01281bb043e004c40387df040605bc01a8947117e1c2c38987110e521b043b286910e020a6c07d82270036034c40881770c72014c01c804b04620df41ca80490ffa167c170896080a722fc38987650569012e00b8025002600e411881ef066e01244c4858503bd012613e82810522017c0c0403985662292016c7dd0026204c0c58667102205dc0974029890e22a2013c177074e062c2a2853f05560b6c2f389ed0115005e3fc80530026062c3ee8017006229bc535881100da0dac3fa87f305be009c09883e506be05542b487fd0a9606441c5863f0fca0cec15d81bb108a08cc385871103e61ca4348870106a608ec198802d10ad009e02987dd002e29bc535836b0fea004c40380ad0ff20b7c3f98031102206fc23884b306be196c3fe8585085a041400c80270e161d741858449035a0ecc0b6833b0fc9009e1c587290096020200cc38b085a02b4194877d0e161c4c07087290eca272402c40178fba204c00b801900f6009c3338053032a004c0c5881102ee05840b38155029e04240a881cd154605a2013c8130cce0f7c009880710261f7400b826909521fe41ac87fd0716052c31c8629031620440bb81550b0a194c3e087c70e521d842168173047a0b14493838504be02ac0144019802e1f7440980191499005e40987f5002e00e403187fd0cce1f943fc838b06760b7c31c8013100e18a403584a9015a0ca40cc87d90e161c4440d81f703e602743948691047a0d4c2b68115022e009c13187b5076a012401681c10d1d009e0dd82f50b3e09d401381a280d720440b0817700a6004c0c5806b06d20552035c7dd00a620440bb816100de1f9431c8013100e18a43fc81b30b8e174c1f2841d039a22a410684cd04462482031c7e50fea004c40386290fba1fe40f689210e261d940f184a9155500e63fa806b0cce1fe43fe83df0fca0cec00988070c52062c408817700c612a405680390fb1018e3ee87f90ffa0e2c238833b0026201c314842d00c624840dd870b02fa24dc418838504b6097c44e812d01c60384364406382ee018a035c66707be1fd43fc87e5067618e400988070fba062c408817703c60ca440d87c7103a00e62c28154802f204c33387dd002e0644029881105ae07341f281610601005e02987dd1022064416b81cd0026062c00b800302a9005e3fc87dd00e21ff41c587f500a6204416b81910026201c00b86150c22254c3ef848f014e0be41d040178fba01c41f18053102201ac0c882d7039a06dc0e8807b00c2123c0c98017074202c401c807680f7004c23540718fea204c029881100d606443fc8013100e01c43ef834f0e261d94115407180c2)))) (q (q (ReplayFast.packedGroup 5 0x5e00b80128013004c1a181fb0ffa20641c587190e3a0c6c3958691047a09c411c40078026000c3f2819b014a204400f81b90002053400582ef0395000e00987f50036009c00180250aaa001c2e5809303762924535835f0ffa0b8423388070fe602b448a870b0e26206c1e7842d0e521d1c3b2823f005a00ec2678264800f004c01380030022006c0ca87f5102200c400c801d02560e5424780d706da0b2416d821b01d600240038467019e2b8a00ec01300620654062820d091e0e6c1ce88ff08460b0423385dd07c20f8c26586188033004c40883cf0062204c31c8ad7004a155418b80f308ce03340f1880703761ff4170801912321c2c38987290ed21e440d7874715ba247401d806506a60df433189bd01ad006600982e1085a03340dd83cf0c720c5c0ca80f3012202bc04d80190dd61d743e0801d06fa0e6c47f83ad00ba108c01089e107820a143b9876b09f21ccc33c868506a61a7c08c8833037a12941da86048043004c2168639099a135c26a865f09da040424985dd0886194c2b483b512fe21540d1872f056607e4358401d832a123c06b836d056207bc0758aa10469006600983cf0ed206bc56e891d09ae1ad2001c01b004e1fe43fa80030046024c333881306be1ff423388070fe6004c056838b0c7e154c2e582df079e10b4042817b09aa0064010870b0eba007448a84cf036a062440f88570e5a038435240218f22008200cc42d015a0b7c48584a70031008e009801b0fea009c00187f9102200c456b802900461f940dd83828053004c00188110062204c56b87f900521f9456f8a5100d2004c16f8acb07161c6440b872b06c622b411e80a9012e06c414983cf1321000e53588130cce004c2338811019a00ac3f2801f05ae123c0c981cd02f20f2c01e804f0216004c16b848f02f200f40f18195005e070c0198149000613940ec403382c6047c02d8161055a2162017c0d50496000c0b082a9029204741d0402b802629ac56b87f912421c2c41881e314a22b2c3fe40278fea006c3ef8027004a00ac409803114de29ac2a388108057199c01380130fea00ac3ef809f1022006c3458025006a0d242aa83cf005e06ec04382050e261c440b881750e8e1a4416983d9046e0fa40fc819c805f004c1e7809f006a0d24062820d03da1ff417088ab12121c2c389817102ea1e443a382d307b210341f485f5033a171c1c3402b8d161f7c3fa801b0026009401a83490aaa0e8c1e780cd037600ac10283030e261c4436087470d2203ec033823701ba0ba2015c01303760f3c01a834903c61ff4458870b0e261c440d787470d22298c16983d9005e1d6c1f4841a804f) (ReplayFast.packedGroup 4 0x25e40a8886f0e92006400784bb096201441f28017074a0ec200cc005000625e400a845b09d603d407c85f88017004c0028317027a087c021801500061f7c01a855502ca002c375874105a60ecc00c8313040202e40688157022203fc2f58051002e01541d8836101c9006600a8003000a05944bc81ad020e08d445782b108b612ec07b8051002d002e00983cf0006005400283590ffa0c5c09e85550e521da43c883730a6a14dc06984ef0c16182422f84cd0cc6051c453810f04aa18cc0ed81510016084c4bc883d0032003c22c80d880330054001800505d613b40e585ed09d5005e00a800511fe0eb41d78128802b01d4001400d82660142002c005000f21ac00140058cce004c002821f0cd2000c00381950ff20d6440881fb0ffa0034084831302a205a4247892b0082119c086880701a60f3c48e897b13e1003600980050ff207ec3348007001220442aa8467100e18a4254800d01220054493400d80060d643fe83150c4225dc009842d001a12a43148639002e0ecc1da80d90b0a0584329889f08e21f0404c88330101005e009842d0c52110c00ac1cf0eb900261348002800f001400187f90fbe001c1ac8008800f05940014005800a199c00340058cce19a400188110fca029400f81d702760b5c0af8017007e001400a81e103a9)) (q (ReplayFast.packedGroup 3 0x3a40b4861501da023c275812709161214276400d802a119a005ca4d0026001418b813d0aaa1f7c00181650012193c1ac87fd079e020c00588070c5202d405084a9056a26b42cf858f0eba1d8c26a874d035e1c1c01d867c80170014001800b0212031c4bc400b80260f3c0018005062e04f43ef80350aaa087c021800b03de006c3a082d30766003c1898201017203440ab800d0222005c2f58018801f00140018979001e10e40a8401b8026000c00283590ffa0bac3948769060e003c189820101a206ac12a800d002e0cb406989b308ca118c331860d114d0036001800d02c900660738004801f0054001800502ca) (q (ReplayFast.packedGroup 1 0x18a425483cf085a003c04880b315460c4c44f89ad000216142668157026a222c276400f802600540018359032a00240028011017e0bac4bc81510b66) (ReplayFast.packedGroup 0 0x7dd000e29340098639001600340028003002a00240ca80bf100e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h36 h43 h60 h63 h64 h92 h94 h100 h107 h108 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4076 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u101 Z1937 101),(R u57 Z2918 57)⟩,⟨(R u1 Z398 1),(R Z1102 u30 30),(R u101 Z2307 101),Z3324⟩,⟨(R u108 Z576 108),Z1302,(R u121 Z2523 121),Z3531⟩,⟨Z782,(R u63 Z1557 63),(R u101 Z2742 101),Z3771⟩⟩,⟨⟨(R u65 Z70 65),Z973,Z2053,(R u121 Z2943 121)⟩,⟨Z453,(R u71 Z1165 71),Z2344,Z3385⟩,⟨Z638,(R Z1367 u59 59),Z2583,Z3579⟩,⟨Z833,(R Z1605 u127 127),Z2776,Z3813⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1000,Z2124,(R u57 Z3123 57)⟩,⟨Z481,Z1206,Z2369,Z3437⟩,⟨(R Z678 u30 30),Z1400,Z2642,Z3652⟩,⟨Z878,Z1730,Z2803,Z3873⟩⟩,⟨⟨(R u7 Z337 7),Z1038,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u64 (R u63 Z3221 63) 64)⟩,⟨(R u43 Z509 43),(R u57 Z1242 57),(R Z2457 u44 44),Z3500⟩,⟨(R u71 Z742 71),(R u94 Z1533 94),Z2680,Z3710⟩,⟨Z906,(R u101 Z1892 101),Z2862,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4150 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨(R u65 Z427 65),(R u94 Z1122 94),(R u101 Z2316 101),Z3330⟩,⟨(R u108 Z585 108),Z1312,Z2544,Z3550⟩,⟨Z794,Z1565,Z2757,Z3778⟩⟩,⟨⟨(R u36 Z154 36),Z979,(R (R Z2060 u100 100) u103 103),(R u57 Z2952 57)⟩,⟨Z457,(R u71 Z1172 71),Z2348,Z3397⟩,⟨(R Z651 u69 69),Z1385,(R Z2591 u122 122),Z3589⟩,⟨(R u65 Z851 65),(R u64 Z1626 64),Z2783,Z3825⟩⟩,⟨⟨Z265,(R Z1017 u92 92),(R Z2141 u44 44),(R u121 Z3138 121)⟩,⟨Z487,Z1217,Z2377,Z3446⟩,⟨Z700,Z1408,(R Z2646 u99 99),Z3661⟩,⟨Z882,Z1758,Z2807,Z3877⟩⟩,⟨⟨Z360,(R Z1072 u69 69),(R (R u108 (R (R Z2270 u100 100) u107 107) 108) u124 124),(R u64 (R u63 Z3267 63) 64)⟩,⟨Z522,(R u57 Z1254 57),Z2476,Z3506⟩,⟨(R u71 Z749 71),(R u94 Z1538 94),Z2700,Z3716⟩,⟨Z911,(R u37 Z1906 37),Z2895,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4162 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R u36 Z2023 36),(R u121 Z2935 121)⟩,⟨Z440,(R u7 Z1141 7),Z2325,Z3335⟩,⟨Z600,(R u94 Z1320 94),Z2563,Z3568⟩,⟨Z801,(R u63 Z1571 63),Z2765,Z3784⟩⟩,⟨⟨(R u36 Z159 36),Z991,(R u57 Z2074 57),(R u57 Z2956 57)⟩,⟨Z467,Z1182,Z2356,Z3408⟩,⟨Z656,(R Z1390 u92 92),(R Z2615 u59 59),Z3595⟩,⟨Z866,(R (R Z1657 u92 92) u128 128),Z2792,Z3837⟩⟩,⟨⟨(R Z298 u69 69),(R Z1021 u92 92),Z2150,(R u64 Z3172 64)⟩,⟨Z492,Z1223,(R u63 (R u43 Z2388 43) 63),Z3456⟩,⟨(R u7 Z720 7),(R Z1469 u30 30),Z2651,Z3668⟩,⟨Z892,(R u36 Z1822 36),(R Z2829 u39 39),Z3882⟩⟩,⟨⟨(R u71 Z366 71),Z1077,Z2276,(R u64 (R u63 Z3274 63) 64)⟩,⟨(R (R Z545 u67 67) u107 107),(R u121 Z1271 121),(R u57 Z2490 57),Z3512⟩,⟨Z759,(R u94 Z1542 94),(R u37 Z2719 37),Z3722⟩,⟨Z918,(R u37 Z1911 37),(R Z2907 u128 128),Z4025⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z964 u67 67),Z2031,(R u121 Z2939 121)⟩,⟨Z447,(R u7 Z1149 7),Z2336,Z3339⟩,⟨Z615,Z1349,Z2567,Z3574⟩,⟨Z811,Z1582,Z2770,Z3791⟩⟩,⟨⟨Z179,Z995,(R u121 Z2100 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z476,Z1194,Z2362,Z3427⟩,⟨Z667,Z1395,Z2627,Z3615⟩,⟨Z873,(R u36 Z1726 36),Z2796,Z3854⟩⟩,⟨⟨(R u71 Z330 71),Z1027,Z2161,(R u94 Z3204 94)⟩,⟨(R u43 Z497 43),Z1227,Z2412,Z3477⟩,⟨Z728,(R u94 Z1527 94),(R u36 Z2663 36),Z3689⟩,⟨Z902,(R (R u36 Z1843 36) u44 44),(R (R Z2853 u103 103) u127 127),Z3886⟩⟩,⟨⟨Z386,Z1086,(R u37 Z2291 37),Z3319⟩,⟨(R Z569 u44 44),(R u121 Z1279 121),(R u57 Z2503 57),Z3524⟩,⟨Z771,(R u94 Z1547 94),(R u101 Z2734 101),Z3756⟩,⟨Z924,Z1931,(R Z2911 u128 128),(R (R Z4047 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4134,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z938 u3 3),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨Z410,(R u94 Z1117 94),(R u101 Z2310 101),Z3325⟩,⟨Z577,(R Z1309 u30 30),(R u121 Z2525 121),Z3534⟩,⟨Z788,(R u63 Z1560 63),Z2748,Z3774⟩⟩,⟨⟨(R u65 Z71 65),Z974,Z2057,(R u121 Z2944 121)⟩,⟨Z454,(R u71 Z1167 71),Z2345,Z3386⟩,⟨Z641,Z1378,Z2586,Z3581⟩,⟨(R u65 Z840 65),Z1606,Z2777,Z3816⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),Z1002,(R Z2138 u44 44),(R u57 Z3124 57)⟩,⟨Z482,Z1212,Z2370,Z3439⟩,⟨(R u94 Z688 94),Z1402,(R Z2643 u99 99),Z3653⟩,⟨Z879,Z1732,Z2804,Z3874⟩⟩,⟨⟨(R u7 Z339 7),(R Z1046 u5 5),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u63 Z3231 63)⟩,⟨(R u43 Z512 43),(R u57 Z1245 57),(R u108 Z2462 108),Z3501⟩,⟨(R u71 Z745 71),(R u94 Z1535 94),Z2686,Z3712⟩,⟨Z908,(R u101 Z1901 101),Z2886,(R (R Z3977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4154,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z947,Z1957,(R u57 Z2927 57)⟩,⟨(R u65 Z428 65),Z1125,(R u101 Z2317 101),Z3332⟩,⟨(R u108 Z587 108),(R Z1313 u30 30),Z2548,Z3563⟩,⟨Z795,(R u63 Z1566 63),Z2758,Z3780⟩⟩,⟨⟨(R u36 Z156 36),Z980,Z2064,(R u57 Z2953 57)⟩,⟨Z458,(R u71 Z1174 71),Z2349,Z3401⟩,⟨Z652,Z1386,(R Z2592 u122 122),Z3591⟩,⟨Z859,(R Z1627 u30 30),Z2784,Z3830⟩⟩,⟨⟨Z267,(R Z1018 u92 92),Z2142,(R u121 Z3149 121)⟩,⟨Z488,Z1219,Z2380,Z3447⟩,⟨(R u7 Z710 7),Z1411,Z2647,Z3663⟩,⟨Z883,(R (R Z1760 u97 97) u100 100),(R u63 Z2811 63),Z3879⟩⟩,⟨⟨(R u71 Z361 71),(R Z1073 u69 69),(R (R u108 (R (R Z2273 u100 100) u107 107) 108) u124 124),(R u64 (R u63 Z3268 63) 64)⟩,⟨Z525,(R u121 Z1265 121),(R u108 Z2479 108),Z3508⟩,⟨(R u71 Z751 71),(R u94 Z1539 94),(R u37 Z2703 37),Z3718⟩,⟨Z913,(R u37 Z1907 37),Z2898,Z4008⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z4165 u60 60) u124 124),Z61,Z61⟩,Z954,Z2025,(R u121 Z2936 121)⟩,⟨Z441,(R u7 Z1145 7),Z2329,Z3336⟩,⟨Z602,(R u94 Z1331 94),Z2564,Z3569⟩,⟨Z802,(R u63 Z1572 63),Z2766,Z3786⟩⟩,⟨⟨(R u36 Z160 36),Z992,(R u57 (R u43 Z2076 43) 57),(R u121 Z3040 121)⟩,⟨Z469,Z1183,Z2358,Z3410⟩,⟨Z657,(R Z1391 u92 92),(R Z2616 u59 59),Z3596⟩,⟨Z868,Z1712,Z2793,Z3839⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1022 u92 92),(R u108 Z2154 108),(R Z3183 u30 30)⟩,⟨Z493,Z1224,(R u63 Z2392 63),Z3458⟩,⟨(R u7 Z722 7),(R Z1470 u30 30),(R u36 Z2653 36),Z3670⟩,⟨Z894,(R u36 Z1834 36),Z2833,Z3883⟩⟩,⟨⟨(R u71 Z367 71),Z1079,(R u37 Z2278 37),(R u64 (R Z3290 u60 60) 64)⟩,⟨Z546,(R u121 Z1274 121),(R u57 Z2493 57),Z3514⟩,⟨Z761,(R u94 Z1544 94),Z2722,Z3724⟩,⟨Z919,(R u37 Z1913 37),Z2908,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z966 u67 67),(R Z2035 u39 39),(R u121 Z2940 121)⟩,⟨Z450,Z1151,Z2339,Z3351⟩,⟨(R Z621 u5 5),(R Z1363 u59 59),Z2568,Z3575⟩,⟨(R u1 Z823 1),Z1584,Z2771,Z3792⟩⟩,⟨⟨Z181,Z996,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨Z477,Z1195,Z2366,Z3432⟩,⟨Z670,Z1396,Z2633,Z3616⟩,⟨Z875,(R u36 Z1727 36),Z2797,Z3861⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1028,(R Z2168 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z499,Z1228,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3479⟩,⟨(R u71 Z733 71),(R u94 Z1528 94),(R u36 Z2666 36),Z3696⟩,⟨Z903,(R u37 Z1876 37),(R (R Z2856 u103 103) u127 127),Z3890⟩⟩,⟨⟨Z387,(R Z1097 u30 30),(R u37 Z2294 37),Z3321⟩,⟨(R Z570 u44 44),(R u121 Z1280 121),(R Z2511 u33 33),Z3525⟩,⟨Z772,(R u94 Z1551 94),(R u101 Z2736 101),Z3758⟩,⟨Z926,(R u101 Z1932 101),(R u57 Z2915 57),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z940 u3 3),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨(R u65 Z415 65),(R u94 Z1119 94),(R u101 Z2311 101),Z3327⟩,⟨(R u108 Z579 108),(R Z1310 u30 30),(R u121 Z2529 121),Z3536⟩,⟨Z790,(R u63 Z1562 63),Z2753,Z3775⟩⟩,⟨⟨Z141,Z977,(R (R Z2058 u100 100) u103 103),(R (R u121 Z2945 121) u122 122)⟩,⟨Z455,(R u71 Z1169 71),Z2346,Z3388⟩,⟨(R Z646 u69 69),Z1379,(R Z2588 u122 122),Z3585⟩,⟨(R u65 Z843 65),(R u64 Z1613 64),Z2780,Z3820⟩⟩,⟨⟨Z261,Z1003,(R Z2139 u44 44),(R u121 Z3136 121)⟩,⟨Z484,Z1213,Z2371,Z3443⟩,⟨(R u94 Z694 94),Z1405,(R Z2644 u99 99),Z3656⟩,⟨Z880,Z1755,Z2805,Z3875⟩⟩,⟨⟨(R u7 Z341 7),(R Z1049 u5 5),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z514 u3 3),(R u57 Z1248 57),(R u108 Z2472 108),Z3503⟩,⟨(R u71 Z746 71),(R u94 Z1536 94),(R (R Z2694 u100 100) u124 124),Z3713⟩,⟨Z909,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2888,(R (R Z3996 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4155 u60 60) u124 124),Z35,Z35⟩,Z948,Z2011,(R u57 Z2928 57)⟩,⟨(R u65 Z430 65),(R u7 Z1135 7),(R u101 Z2320 101),Z3333⟩,⟨(R Z593 u92 92),(R Z1314 u30 30),Z2560,Z3564⟩,⟨Z799,(R u63 Z1568 63),Z2760,Z3782⟩⟩,⟨⟨(R u36 Z157 36),Z985,(R u57 (R u43 Z2067 43) 57),(R u57 Z2954 57)⟩,⟨Z459,(R u71 Z1175 71),Z2351,Z3403⟩,⟨Z653,(R Z1388 u92 92),(R Z2593 u122 122),Z3593⟩,⟨Z864,(R u94 Z1634 94),Z2790,Z3833⟩⟩,⟨⟨(R Z295 u69 69),Z1019,(R Z2143 u44 44),(R u121 Z3150 121)⟩,⟨Z489,Z1220,Z2382,Z3449⟩,⟨(R u7 Z713 7),(R Z1417 u60 60),Z2648,Z3665⟩,⟨Z884,(R (R Z1761 u97 97) u100 100),(R u63 Z2817 63),Z3880⟩⟩,⟨⟨(R u71 Z364 71),(R Z1074 u69 69),(R (R u108 (R (R Z2274 u100 100) u107 107) 108) u124 124),(R u64 (R u63 Z3272 63) 64)⟩,⟨Z531,(R u121 Z1268 121),(R Z2485 u128 128),Z3509⟩,⟨Z754,(R u94 Z1540 94),(R u37 Z2710 37),Z3719⟩,⟨Z915,(R u37 Z1908 37),Z2904,Z4013⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z958,Z2026,(R u121 Z2937 121)⟩,⟨Z443,(R u7 Z1146 7),Z2330,Z3337⟩,⟨Z605,(R (R Z1338 u92 92) u122 122),Z2565,Z3570⟩,⟨Z803,Z1580,Z2768,Z3787⟩⟩,⟨⟨(R u36 Z161 36),Z993,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨Z470,Z1184,Z2359,Z3424⟩,⟨Z659,(R Z1392 u92 92),(R Z2618 u59 59),Z3613⟩,⟨Z869,(R u36 Z1723 36),Z2794,Z3840⟩⟩,⟨⟨(R u71 Z320 71),Z1023,(R u108 Z2156 108),(R u94 Z3193 94)⟩,⟨Z494,Z1225,(R u63 (R u43 Z2394 43) 63),Z3460⟩,⟨(R u7 Z723 7),(R Z1472 u30 30),(R u36 Z2657 36),Z3674⟩,⟨Z899,(R (R u36 Z1839 36) u44 44),Z2836,Z3884⟩⟩,⟨⟨(R u71 Z369 71),Z1080,(R u37 Z2281 37),Z3317⟩,⟨Z554,(R u121 Z1276 121),(R u57 Z2497 57),Z3515⟩,⟨Z769,(R u94 Z1545 94),(R u101 Z2729 101),Z3733⟩,⟨Z921,(R u37 Z1914 37),(R Z2909 u128 128),(R (R Z4031 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z969 u67 67),Z2051,(R u121 Z2941 121)⟩,⟨Z451,(R u71 Z1161 71),Z2341,Z3382⟩,⟨Z629,(R Z1364 u59 59),Z2574,Z3577⟩,⟨(R u1 Z827 1),Z1585,Z2772,Z3805⟩⟩,⟨⟨Z184,Z997,(R (R Z2112 u97 97) u107 107),(R u57 Z3112 57)⟩,⟨Z479,Z1196,Z2367,Z3433⟩,⟨(R Z673 u30 30),Z1397,Z2638,Z3619⟩,⟨Z876,(R u36 Z1728 36),Z2801,Z3866⟩⟩,⟨⟨Z334,Z1030,(R u43 Z2183 43),(R u64 (R u63 Z3214 63) 64)⟩,⟨(R u43 Z500 43),Z1235,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3483⟩,⟨(R u71 Z736 71),(R u94 Z1529 94),Z2674,Z3707⟩,⟨Z904,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2858 u103 103) u127 127),Z3944⟩⟩,⟨⟨(R u1 Z389 1),(R Z1098 u30 30),Z2299,Z3322⟩,⟨(R Z571 u44 44),Z1288,(R u121 Z2516 121),Z3527⟩,⟨Z773,Z1553,(R u101 Z2738 101),Z3763⟩,⟨Z928,(R u101 Z1933 101),(R u57 Z2916 57),(R (R Z4062 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4137 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z943 u3 3),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨(R u65 Z424 65),(R u94 Z1120 94),(R u101 Z2313 101),Z3328⟩,⟨(R u108 Z581 108),(R Z1311 u30 30),Z2541,Z3540⟩,⟨Z791,(R u63 Z1563 63),Z2754,Z3776⟩⟩,⟨⟨Z153,Z978,(R (R Z2059 u100 100) u103 103),(R u57 Z2951 57)⟩,⟨Z456,(R u71 Z1171 71),Z2347,Z3390⟩,⟨(R Z649 u69 69),Z1384,(R Z2589 u122 122),Z3586⟩,⟨(R u65 Z849 65),(R u64 Z1624 64),Z2781,Z3823⟩⟩,⟨⟨Z264,Z1012,(R Z2140 u44 44),(R u121 Z3137 121)⟩,⟨Z486,Z1215,Z2372,Z3445⟩,⟨(R u94 Z695 94),Z1406,(R Z2645 u99 99),Z3658⟩,⟨Z881,Z1757,Z2806,Z3876⟩⟩,⟨⟨(R u7 Z343 7),(R Z1070 u69 69),(R u108 Z2262 108),(R u64 (R u63 Z3266 63) 64)⟩,⟨Z520,(R u57 Z1253 57),(R u108 Z2474 108),Z3505⟩,⟨(R u71 Z748 71),(R u94 Z1537 94),(R (R Z2698 u100 100) u124 124),Z3715⟩,⟨Z910,Z1905,Z2889,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4159 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z950,(R u36 Z2022 36),(R (R u57 Z2929 57) u59 59)⟩,⟨Z436,(R u7 Z1139 7),(R u101 Z2322 101),Z3334⟩,⟨Z599,(R u94 Z1319 94),Z2562,Z3566⟩,⟨Z800,(R u63 Z1569 63),Z2762,Z3783⟩⟩,⟨⟨Z158,Z990,(R u57 Z2070 57),(R u57 Z2955 57)⟩,⟨Z460,Z1177,Z2353,Z3405⟩,⟨Z654,(R Z1389 u92 92),Z2594,Z3594⟩,⟨Z865,(R u94 Z1635 94),Z2791,Z3835⟩⟩,⟨⟨(R Z296 u69 69),(R Z1020 u92 92),(R u108 Z2144 108),Z3158⟩,⟨Z491,Z1221,(R u63 Z2385 63),Z3452⟩,⟨(R u7 Z716 7),(R Z1418 u60 60),(R u36 Z2650 36),Z3666⟩,⟨Z891,(R u43 (R u36 Z1773 36) 43),(R u63 Z2824 63),Z3881⟩⟩,⟨⟨(R u71 Z365 71),Z1076,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R u64 (R u63 Z3273 63) 64)⟩,⟨(R (R Z541 u67 67) u107 107),(R u121 Z1270 121),Z2488,Z3510⟩,⟨Z758,(R u94 Z1541 94),(R u37 Z2716 37),Z3721⟩,⟨Z917,(R u37 Z1910 37),(R Z2906 u128 128),(R (R Z4014 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z961,(R u36 Z2029 36),(R u121 Z2938 121)⟩,⟨Z446,(R u7 Z1148 7),Z2335,Z3338⟩,⟨Z609,Z1341,Z2566,Z3572⟩,⟨Z804,Z1581,Z2769,Z3789⟩⟩,⟨⟨(R Z162 u3 3),Z994,(R u121 Z2096 121),Z3105⟩,⟨Z473,Z1193,Z2361,Z3425⟩,⟨Z665,Z1393,(R Z2619 u59 59),Z3614⟩,⟨Z871,(R u36 Z1724 36),Z2795,Z3841⟩⟩,⟨⟨(R u71 Z321 71),Z1025,(R u108 Z2158 108),(R u94 Z3194 94)⟩,⟨Z496,Z1226,(R u63 (R u43 Z2401 43) 63),Z3469⟩,⟨(R u7 Z725 7),Z1499,(R u36 Z2659 36),Z3675⟩,⟨Z901,(R (R u36 Z1842 36) u44 44),Z2839,Z3885⟩⟩,⟨⟨(R u71 Z370 71),Z1083,(R u37 Z2285 37),Z3318⟩,⟨(R Z568 u44 44),(R u121 Z1277 121),(R u57 Z2499 57),Z3519⟩,⟨Z770,(R u94 Z1546 94),(R u101 Z2732 101),Z3746⟩,⟨Z922,(R u37 Z1915 37),(R Z2910 u128 128),Z4034⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z970,Z2052,(R u121 Z2942 121)⟩,⟨Z452,(R u71 Z1163 71),Z2342,Z3384⟩,⟨Z632,(R Z1365 u59 59),Z2580,Z3578⟩,⟨(R u1 Z830 1),(R Z1603 u127 127),Z2773,Z3809⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z999,Z2117,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z480,Z1199,Z2368,Z3434⟩,⟨(R Z675 u30 30),Z1399,(R Z2641 u99 99),Z3620⟩,⟨Z877,Z1729,Z2802,Z3868⟩⟩,⟨⟨(R u7 Z336 7),Z1032,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u64 (R u63 Z3219 63) 64)⟩,⟨(R u43 Z503 43),(R u57 Z1239 57),Z2435,Z3486⟩,⟨(R u71 Z739 71),(R u94 Z1530 94),Z2677,Z3708⟩,⟨Z905,(R u101 Z1891 101),Z2859,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1101 u30 30),(R u101 Z2304 101),Z3323⟩,⟨(R Z572 u44 44),Z1291,(R u121 Z2519 121),Z3530⟩,⟨Z780,Z1554,(R u101 Z2740 101),Z3769⟩,⟨Z932,(R u101 Z1936 101),(R u57 Z2917 57),Z4075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
