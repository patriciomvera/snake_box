import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2481204 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (lf 3422871587) (lf 35738356211743) (lf 1745101)) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 100617059377319) (lf 117111478853765) (lf 4353900032388126785574)) (node (node (lf 10182981059645083369476) (lf 14228357204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 3288719399) (lf 7315497029) (lf 130307497500845)) (node (node (lf 7969822190145161576596) (lf 13893107776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32988906012692) (lf 4353854988144777674774) (lf 17114783975))) (node (node (node (lf 2483101701) (lf 3244315) (lf 2483101701) (lf 2483101701)) (lf 55528894275619) (lf 140200551833775) (lf 123710025195735)) (node (node (lf 1695889) (lf 12886007872) (lf 1695889) (lf 1695889)) (lf 468400752277372936) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 117110136283269) (lf 117659019165736) (lf 117110136283269) (lf 117110136283269)) (lf 16040452263) (lf 1712335) (lf 9372022478413690945710)) (node (node (lf 2214846491) (lf 15033172035) (lf 2214846491) (lf 2214846491)) (lf 531458844581576726) (lf 6510288983) (lf 17114816731))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (lf 99517413499043) (lf 35738154827808) (lf 9445746397715736690848)) (node (node (lf 2951695242168969035784) (lf 15301927012) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3154485291) (lf 114912455614601) (lf 1925227)) (node (node (lf 100615582834835) (lf 125355869110316) (lf 100615582834835) (lf 100615582834835)) (lf 11879702697) (lf 1728595) (lf 974947)) (node (node (lf 14966579355) (lf 14227767375) (lf 14966579355) (lf 14966579355)) (lf 9076653868811560468630) (lf 119311441764505) (lf 141304358756543))) (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412526040113556504708) (lf 1859779) (lf 59930162274341)) (node (node (lf 3025491222364862709779) (lf 116558433779736) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 33538124849165) (lf 876611) (lf 1639370194860933164)) (node (node (lf 396330512580509704) (lf 105565330604086) (lf 396330512580509704) (lf 396330512580509704)) (lf 3557187619) (lf 48384216547396) (lf 2056371)) (node (node (lf 106113677910173) (lf 139652204838996) (lf 106113677910173) (lf 106113677910173)) (lf 8254906429) (lf 1794259) (lf 2105537)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 4228309039) (lf 1008926177527169180)) (node (node (lf 918828891648401540) (lf 10201653272) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 8412670172896167502018) (lf 9076870068535266394310)) (node (node (lf 99516339626131) (lf 15436316774) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 1712333) (lf 69826438324271)) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 9076798002144061571270) (lf 16577781943))) (node (node (node (lf 4630683653) (lf 3277089) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 1144019871287656606) (lf 140202833862815)) (node (node (lf 1695903) (lf 13422362631) (lf 1695903) (lf 1695903)) (lf 128104447402149) (lf 40136939708425) (lf 7047028777)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622125) (lf 1712209) (lf 16040927409)) (node (node (lf 2080595991) (lf 15435874371) (lf 2080595991) (lf 2080595991)) (lf 105015777091751) (lf 53332287332425) (lf 2089087))) (node (node (node (lf 581639) (lf 3227973) (lf 581639) (lf 581639)) (lf 95119098552453) (lf 1153027620231119008) (lf 6778806307)) (node (node (lf 14026940553) (lf 17046757502) (lf 14026940553) (lf 14026940553)) (lf 10994736874783114616866) (lf 119311039013061) (lf 8255299691)) (node (node (lf 118209782161559) (lf 105565196386356) (lf 118209782161559) (lf 118209782161559)) (lf 11879686313) (lf 6107619411) (lf 1007699)) (node (node (lf 8191210140627843104918) (lf 15033172047) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 123709622493385) (lf 9445881521099734106302))) (node (node (node (lf 110512261111941) (lf 3277151) (lf 110512261111941) (lf 110512261111941)) (lf 56627600613411) (lf 55531042054213) (lf 486445941139210276)) (node (node (lf 14161207443) (lf 126454038577176) (lf 14161207443) (lf 14161207443)) (lf 3984766962290204688396) (lf 1679555) (lf 1941739)) (node (node (lf 101715094462613) (lf 12214460470) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 14295916693) (lf 1126035161941164210)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 549473243426537498) (lf 14967070875) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (lf 15235080355) (lf 8523341855) (lf 53332690034719)) (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (lf 1384489) (lf 8412670172895966150788) (lf 9076870068535266164902)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 13758931085) (lf 16040943847)) (node (node (lf 119857371906203) (lf 13423370312) (lf 119857371906203) (lf 119857371906203)) (lf 828761849185206420) (lf 9076798002144061472918) (lf 8523833435))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (lf 55528894341157) (lf 35738356260913) (lf 9371954918371161129118)) (node (node (lf 2214731789) (lf 1695879) (lf 2214731789) (lf 2214731789)) (lf 128104447385737) (lf 3837319128084159971396) (lf 15638257865)) (node (node (lf 30238650343447) (lf 11543273516) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 12396576851988690042896) (lf 17248886961)) (node (node (lf 6375858207) (lf 13422420040) (lf 6375858207) (lf 6375858207)) (lf 100617327796375) (lf 48933972287513) (lf 572024230805094494))) (node (node (node (lf 1630343) (lf 3293511) (lf 1630343) (lf 1630343)) (lf 125905424130181) (lf 1597507) (lf 15772459235)) (node (node (lf 7674638256168252833928) (lf 98966247473176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128654538793122) (lf 8560262138234951729288) (lf 15906726115)) (node (node (lf 6715326495144419672198) (lf 12080242740) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751733905) (lf 14698586323) (lf 679987)) (node (node (lf 53330676293663) (lf 15435874383) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 1008925627905638600) (lf 9408965512754617893054))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (lf 30239724199971) (lf 46734412128261) (lf 1044961022799544484)) (node (node (lf 46730922074131) (lf 12080873524) (lf 46730922074131) (lf 46730922074131)) (lf 792728653582860428) (lf 1925327) (lf 1941733)) (node (node (lf 119307280507017) (lf 123157516910646) (lf 119307280507017) (lf 119307280507017)) (lf 12148170915) (lf 14295802005) (lf 974935)) (node (node (lf 123708011454617) (lf 126459138850916) (lf 123708011454617) (lf 123708011454617)) (lf 4094074925) (lf 1843419) (lf 3260675)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902627) (lf 106115691372703) (lf 69825364451415)) (node (node (lf 9961593105864873607174) (lf 12080701492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26940786647049) (lf 98531217785703672605851654) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 109962437656616) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 663631) (lf 17114718383)) (node (node (lf 10805813397) (lf 14227767363) (lf 10805813397) (lf 10805813397)) (lf 30239992635415) (lf 48934106603593) (lf 2089211))) (node (node (node (lf 11074183301) (lf 3195179) (lf 11074183301) (lf 11074183301)) (lf 88255274378863047984037892) (lf 35738289143856) (lf 53332622901280)) (node (node (lf 5435957257) (lf 14362402902) (lf 5435957257) (lf 5435957257)) (lf 8560118005452542083208) (lf 114912455614661) (lf 15638241449)) (node (node (lf 47832447049751) (lf 13892943916) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 123709085524113) (lf 1153052362329948336)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925158) (lf 6510288921) (lf 572022031244836926))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (lf 125906229436549) (lf 811075) (lf 15772442787)) (node (node (lf 5570207763) (lf 13087473688) (lf 5570207763) (lf 5570207763)) (lf 33538124898341) (lf 630851) (lf 9224444023324234498218)) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 14698569875) (lf 2023635)) (node (node (lf 53330676293649) (lf 117661971955796) (lf 53330676293649) (lf 53330676293649)) (lf 833265998702641304) (lf 6376087635) (lf 17249067233))) (node (node (node (lf 1207006482650996740) (lf 3244399) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 88859811084653856798556166) (lf 117111747322053) (lf 61029808365639)) (node (node (lf 46732801155093) (lf 1597596) (lf 46732801155093) (lf 46732801155093)) (lf 1062944631225090188) (lf 1053962173398220994) (lf 1941677)) (node (node (lf 119309428072601) (lf 12885450816) (lf 119309428072601) (lf 119309428072601)) (lf 1482805) (lf 52232641372183) (lf 8523800631)) (node (lf 1335331) (lf 4362592303) (lf 1843413) (lf 3178761))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (lf 6644097059) (lf 69823350956087) (lf 14295867549)) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (lf 127005875314855) (lf 125907571875973) (lf 4353927054535982366758)) (node (node (lf 86321931657363) (lf 14362574934) (lf 86321931657363) (lf 86321931657363)) (lf 4228259887) (lf 5167947789) (lf 15906480301)) (node (node (lf 7969822186296669536392) (lf 116561118134336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140413874196) (lf 119311441748167) (lf 17114783959))) (node (node (node (lf 4630585349) (lf 3277083) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 140200551833759) (lf 140202833862875)) (node (node (lf 1302663) (lf 1597447) (lf 1302663) (lf 1302663)) (lf 468400752277356552) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 6641530511650192507012) (lf 123156577386536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 1695943) (lf 17248936173)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 531454995955236886) (lf 53332287348761) (lf 2105595))) (node (node (node (lf 73735) (lf 3326257) (lf 73735) (lf 73735)) (lf 125905692565667) (lf 106115691389105) (lf 1859683)) (node (node (lf 10805715085) (lf 15435874311) (lf 10805715085) (lf 10805715085)) (lf 3020251171) (lf 128107668906183) (lf 7449976939)) (node (node (lf 118207768879251) (lf 126455380754476) (lf 118207768879251) (lf 118207768879251)) (lf 12953460911) (lf 5839167571) (lf 974931)) (node (node (lf 12819095703) (lf 14228774996) (lf 12819095703) (lf 12819095703)) (lf 106115288719541) (lf 123709622509769) (lf 140204578824415))) (node (node (node (lf 92918464454789) (lf 3244369) (lf 92918464454789) (lf 92918464454789)) (lf 8412526040113757855876) (lf 1613893) (lf 486445941139456068)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 59927477723173) (lf 876635) (lf 1639370194860736556)) (node (node (lf 396334361072549896) (lf 12214362166) (lf 396334361072549896) (lf 396334361072549896)) (lf 3557187603) (lf 48384216547348) (lf 1859795)) (node (node (lf 106113677910169) (lf 123159664394326) (lf 106113677910169) (lf 106113677910169)) (lf 4228276267) (lf 2056411) (lf 17248821441)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (lf 12013838499) (lf 4228309023) (lf 1826911)) (node (node (lf 918828892453707908) (lf 1277959) (lf 918828892453707908) (lf 918828892453707908)) (lf 6715398561535624495238) (lf 7822338331541218279556) (lf 9076870068535266394278)) (node (node (lf 117108525670547) (lf 17046929534) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 15906513101) (lf 69826438291503)) (node (node (lf 1270064574955216914) (lf 126456722931776) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 101716973625493) (lf 8191327264458147414166) (lf 16577650871))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (lf 55528894308389) (lf 1144019871287591070) (lf 140202699612375)) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (lf 101716705222823) (lf 44535120453641) (lf 15638257893)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 53331750395977) (lf 17248936113)) (node (node (lf 6375596059) (lf 15436636262) (lf 6375596059) (lf 6375596059)) (lf 135802102669479) (lf 6510288981) (lf 69827243663455))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (lf 125905692598437) (lf 1153027620231053472) (lf 7181492323)) (node (node (lf 11879587985) (lf 10470227992) (lf 11879587985) (lf 11879587985)) (lf 96218878664867) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766673) (lf 5839151123) (lf 1007667)) (node (node (lf 1318945) (lf 15034081376) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 123709622493337) (lf 9445881521099733975230))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 46734143692805) (lf 130307497435301)) (node (node (lf 7748434236364146507923) (lf 139648178307096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3984766962290204639244) (lf 1794253) (lf 15906726117)) (node (node (lf 119307280507029) (lf 13893025846) (lf 119307280507029) (lf 119307280507029)) (lf 417827) (lf 117112149942421) (lf 2023543)) (node (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (lf 549473242755448858) (lf 14698569883) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 69823216672815) (lf 69825498701911)) (node (node (lf 385055) (lf 11543085063) (lf 385055) (lf 385055)) (lf 26940786663461) (lf 1630279) (lf 9076870067985174806694)) (node (node (lf 117108525703317) (lf 105564391079976) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 1941709) (lf 17114718443)) (node (node (lf 119857371898002) (lf 1695811) (lf 119857371898002) (lf 119857371898002)) (lf 99517749035156) (lf 9076798001593970114710) (lf 1040507))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (lf 55528357404677) (lf 35738356260897) (lf 1843297)) (node (node (lf 5435957261) (lf 14227767303) (lf 5435957261) (lf 5435957261)) (lf 6789194545579406164104) (lf 3837319124235667931144) (lf 15638257833)) (node (node (lf 47830836387863) (lf 13087637548) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 14027432137) (lf 1153052362330144976)) (node (node (lf 3468267126628559306774) (lf 13893173320) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015642742935) (lf 5973385241) (lf 572024230805094462))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 565315) (lf 15369789603)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 7895918115861830975622) (lf 13893009460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460905) (lf 14295916691) (lf 549504032302579762)) (node (node (lf 35736342700049) (lf 15436734566) (lf 35736342700049) (lf 35736342700049)) (lf 101716973658265) (lf 1008925627905638552) (lf 2105599))) (node (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540137507) (lf 55531042021381) (lf 1062975421309026468)) (node (node (lf 46732801122323) (lf 12215091254) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693907620) (lf 1794243) (lf 15906676941)) (node (node (lf 119309428007063) (lf 125356540198966) (lf 119309428007063) (lf 119309428007063)) (lf 12148170899) (lf 972894631594852500) (lf 974903)) (node (node (lf 123708011454609) (lf 139653278580836) (lf 123708011454609) (lf 123708011454609)) (lf 35738221977645) (lf 1794261) (lf 3293443)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (lf 55528088969251) (lf 140200686117047) (lf 69825364418591)) (node (node (lf 1187975) (lf 12214255623) (lf 1187975) (lf 1187975)) (lf 216195324652584968) (lf 98531217821735768159698950) (lf 57731273498665)) (node (node (lf 99516339626117) (lf 11274936360) (lf 99516339626117) (lf 99516339626117)) (lf 12819226795) (lf 647239) (lf 140203773485287)) (node (node (lf 10537312397) (lf 14228676692) (lf 10537312397) (lf 10537312397)) (lf 34638307581975) (lf 5973401685) (lf 2056427))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 35738289143840) (lf 53332622835744)) (node (node (lf 3288604689) (lf 15033171975) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123400) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 84022336846697872777953286) (lf 116559775957036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783085) (lf 14027399313) (lf 1153052362061512880)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651925142) (lf 5973286937) (lf 4686022498755334094910))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 40134926016521) (lf 40134926016521)) (lf 6641602578041397330052) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 33538393350181) (lf 876621) (lf 1941613)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (lf 1466419) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 10625612834976808763408) (lf 123159530176596) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 864792845495894168) (lf 8255168603) (lf 17249067201))) (node (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (lf 88859811120685952352403462) (lf 125907840344261) (lf 61029808136231)) (node (node (lf 46732801122309) (lf 13423050824) (lf 46732801122309) (lf 46732801122309)) (lf 1062946280693858444) (lf 1679437) (lf 15906480301)) (node (node (lf 119309428007049) (lf 13087801408) (lf 119309428007049) (lf 119309428007049)) (lf 33538661834789) (lf 4353854988144777773126) (lf 7986798679)) (node (lf 2617548835) (lf 4362592287) (lf 15101239453) (lf 3211529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3615787041520735256611) (lf 69823350956079) (lf 1745053)) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 100617059360931) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 15033663584) (lf 99516071190675) (lf 99516071190675)) (lf 7449485359) (lf 7315496973) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 117660629778496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988905898004) (lf 122610110881991) (lf 17114783927))) (node (node (node (lf 2483134469) (lf 3178785) (lf 2483134469) (lf 2483134469)) (lf 24741763391493) (lf 864796144030826654) (lf 140202833862871)) (node (node (lf 1433735) (lf 1105987) (lf 1433735) (lf 1433735)) (lf 97318121824421) (lf 1646665) (lf 7047258153)) (node (node (lf 7822122132367603810436) (lf 125355600674856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450033) (lf 1827023) (lf 16040960177)) (node (node (lf 4228128799) (lf 15301640259) (lf 4228128799) (lf 4228128799)) (lf 531458844581478422) (lf 5973401673) (lf 2105581))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (lf 125906229436579) (lf 869299194036617376) (lf 6913040483)) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (lf 7181017131) (lf 119310502125705) (lf 7315742763)) (node (node (lf 100615985504407) (lf 139649520484396) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 6107603027) (lf 974899)) (node (node (lf 14966579351) (lf 14362001487) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 123709622509721) (lf 140204578693311))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 46734412161093) (lf 486445941139456036)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (lf 2213825486369090469900) (lf 12175328519692063703106) (lf 1639370194458083372)) (node (node (lf 396334361072533512) (lf 13087719478) (lf 396334361072533512) (lf 396334361072533512)) (lf 450611) (lf 396363501956268052) (lf 1859763)) (node (node (lf 123708011454623) (lf 125358687682646) (lf 123708011454623) (lf 123708011454623)) (lf 549473243426603050) (lf 1794203) (lf 17248821441)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (lf 15235063971) (lf 8523341879) (lf 53332690034775)) (node (node (lf 253969) (lf 1278087) (lf 253969) (lf 253969)) (lf 8486285992611741450374) (lf 8412634141899923931268) (lf 8781695141208057757862)) (node (node (lf 117110136283283) (lf 94569274638376) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1679557) (lf 13503516619794991923246)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 101167217918116) (lf 9076798002144061571222) (lf 2056315))) (node (node (node (lf 10000343173) (lf 3260709) (lf 10000343173) (lf 10000343173)) (lf 55528088969221) (lf 1144019320927797406) (lf 140202699579551)) (node (node (lf 927837191354318982) (lf 1695751) (lf 927837191354318982) (lf 927837191354318982)) (lf 128105521160359) (lf 57729796874309) (lf 128108608659657)) (node (node (lf 30238247673875) (lf 100067101294636) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 53331750395921) (lf 16040730801)) (node (node (lf 4228112407) (lf 17046683715) (lf 4228112407) (lf 4228112407)) (lf 105015642841255) (lf 53332287332377) (lf 69827243663423))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (lf 99517145063557) (lf 9445602264933327044768) (lf 6913024035)) (node (node (lf 14027071633) (lf 92369177608216) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 7969930299079227113608) (lf 4501501009324950700074)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 12953460909) (lf 6107586579) (lf 811091)) (node (node (lf 35736342749209) (lf 15301640271) (lf 35736342749209) (lf 35736342749209)) (lf 101717107875993) (lf 119311307448473) (lf 9445881521099197104318))) (node (node (node (lf 110511187435657) (lf 3342687) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 55530236715013) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 11275567144) (lf 1220629) (lf 1220629)) (lf 95119232770189) (lf 1925325) (lf 130307900350637)) (node (node (lf 88520954929289) (lf 116560447045686) (lf 88520954929289) (lf 88520954929289)) (lf 417811) (lf 14564368581) (lf 1040503)) (node (node (lf 106113677861009) (lf 126458870415456) (lf 106113677861009) (lf 106113677861009)) (lf 4362575925) (lf 16846119067) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 69823216672799) (lf 53332690001951)) (node (node (lf 647199) (lf 11543830572) (lf 647199) (lf 647199)) (lf 22542605918217) (lf 56630687899719) (lf 1908841)) (node (node (lf 99516071190661) (lf 11274838056) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 1679501) (lf 17114718439)) (node (node (lf 86322065875085) (lf 1597519) (lf 86322065875085) (lf 86322065875085)) (lf 101167217803412) (lf 1777753) (lf 1007723))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 35738356162593) (lf 53332689952801)) (node (node (lf 2214731785) (lf 14228185172) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123428) (lf 3837319128084159971336) (lf 128108608430249)) (node (node (lf 47832447000599) (lf 109962706092076) (lf 47832447000599) (lf 47832447000599)) (lf 11215841098488869093392) (lf 14027432081) (lf 1153052362330144944)) (node (node (lf 10805829787) (lf 116561655005256) (lf 10805829787) (lf 10805829787)) (lf 135801968320663) (lf 6510288969) (lf 572024230804963390))) (node (node (node (lf 22541666164741) (lf 3162443) (lf 22541666164741) (lf 22541666164741)) (lf 125906229502117) (lf 581699) (lf 15772475619)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (lf 26941055131685) (lf 8560262142083443753096) (lf 16040943843)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 11879653521) (lf 14698602707) (lf 2056439)) (node (node (lf 53328528744465) (lf 17046683727) (lf 53328528744465) (lf 53328528744465)) (lf 106115288604825) (lf 1008925627771322520) (lf 17249067233))) (node (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628540203047) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 29138736029701) (lf 12886179904) (lf 29138736029701) (lf 29138736029701)) (lf 8707655931444491223180) (lf 1925315) (lf 15906676909)) (node (node (lf 119309428007061) (lf 126456051843126) (lf 119309428007061) (lf 119309428007061)) (lf 12282388643) (lf 1761367) (lf 8523800679)) (node (node (lf 8264866511433774596240) (lf 139653412798566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 14698586269) (lf 3326211)))) (node (node (node (node (lf 872488965) (lf 3326231) (lf 872488965) (lf 872488965)) (lf 29140078338083) (lf 140200686117039) (lf 105784551419033653416149022)) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 468400752277372964) (lf 127008023060679) (lf 7047274569)) (node (node (lf 117108525670533) (lf 13892911144) (lf 117108525670533) (lf 117108525670533)) (lf 16040452267) (lf 778319) (lf 140203773485231)) (node (node (lf 720662262378037388) (lf 14362001475) (lf 720662262378037388) (lf 720662262378037388)) (lf 279253416822489110) (lf 48934106603545) (lf 2056411))) (node (node (node (lf 13221798021) (lf 3178801) (lf 13221798021) (lf 13221798021)) (lf 99517145063587) (lf 292768064666468384) (lf 436900846807679008)) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034107016) (lf 110514274869385) (lf 15638012073)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702701) (lf 15101206673) (lf 1153051262549885104)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 9076626847213796245654) (lf 123709622509781) (lf 141304358985951))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (lf 8412526040113757855906) (lf 1630403) (lf 1876069)) (node (node (lf 3422740499) (lf 10201194520) (lf 3422740499) (lf 3422740499)) (lf 59926672416805) (lf 745551) (lf 59930565189677)) (node (node (lf 18143619751945) (lf 126455917625396) (lf 18143619751945) (lf 18143619751945)) (lf 3691421747) (lf 1744981) (lf 2056419)) (node (node (lf 10625756950164884619280) (lf 125358553464916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 864792845361676440) (lf 6376087579) (lf 141304358772929))) (node (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (lf 100616656707747) (lf 112713432342661) (lf 4353927054535982596166)) (node (node (lf 10182836929063844724740) (lf 1278031) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1433647) (lf 5436448837) (lf 15906676941)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 4353854988144777773078) (lf 7986798647)) (node (lf 2885984291) (lf 8523358271) (lf 1843405) (lf 3227913))))) (node (node (node (node (node (lf 1106053) (lf 3260687) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 69823350956063) (lf 1679517)) (node (node (lf 918820095555379332) (lf 10200743943) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 125908377182341) (lf 131407143297191)) (node (node (lf 117108257235091) (lf 15302099044) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 14027432133) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 123158187999296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 118211661586583) (lf 16577781975))) (node (node (node (lf 2483200005) (lf 3244321) (lf 2483200005) (lf 2483200005)) (lf 55528357437477) (lf 1144019871287656622) (lf 123710025162911)) (node (node (lf 1433759) (lf 1597575) (lf 1433759) (lf 1433759)) (lf 92919941079177) (lf 44535120453701) (lf 57731139051561)) (node (node (lf 7822230218758660702340) (lf 126455112319016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 26941189365801) (lf 1958095) (lf 17248936169)) (node (node (lf 6375612447) (lf 15302418532) (lf 6375612447) (lf 6375612447)) (lf 105015777091763) (lf 5973401625) (lf 17181917420))) (node (node (node (lf 319495) (lf 3178821) (lf 319495) (lf 319495)) (lf 99517413531813) (lf 1153027620231119024) (lf 7181475939)) (node (node (lf 10805715081) (lf 17046683655) (lf 10805715081) (lf 10805715081)) (lf 7181000739) (lf 128106595147913) (lf 7449960547)) (node (node (lf 118208171548823) (lf 100067638165556) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 5704933395) (lf 1007715)) (node (node (lf 14966841503) (lf 14362992726) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 119311441666201) (lf 9445881521099734106334))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546787) (lf 55530505183301) (lf 468429893160960036)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (lf 3984766962290204688420) (lf 1695949) (lf 15906726117)) (node (node (lf 84122774184073) (lf 109963377180726) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 48384216432660) (lf 1728691)) (node (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (lf 549473243426603034) (lf 14967070931) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 8523341871) (lf 69825498701915)) (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 8486322024707295297670) (lf 8412670170696942895236) (lf 9076843046387410583718)) (node (node (lf 86321931657349) (lf 98967321215016) (lf 86321931657349) (lf 86321931657349)) (lf 4058562945784431853606) (lf 15906480325) (lf 13503584176538449985582)) (node (node (lf 120407060603027) (lf 13422362691) (lf 120407060603027) (lf 120407060603027)) (lf 101167217918100) (lf 9076770979996205891734) (lf 8523833451))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (lf 29140078338053) (lf 1581121) (lf 8265145767599913156766)) (node (node (lf 1187857) (lf 1105999) (lf 1187857) (lf 1187857)) (lf 128104447402121) (lf 44535120437257) (lf 128108608659625)) (node (node (lf 47830433718291) (lf 105564659515436) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 53331750363153) (lf 17248919785)) (node (node (lf 6375596055) (lf 17047249022) (lf 6375596055) (lf 6375596055)) (lf 105015642841239) (lf 5973385289) (lf 69826438225983))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (lf 125906229469349) (lf 1153027619828400288) (lf 15504023779)) (node (node (lf 14027202705) (lf 94568200896536) (lf 14027202705) (lf 14027202705)) (lf 128654538801323) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (lf 11879686289) (lf 14430150867) (lf 811059)) (node (node (lf 53328528793625) (lf 15302516836) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703145) (lf 123709622395033) (lf 9445881518900173848766))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 55531042086981) (lf 1062977070778040484)) (node (node (lf 29138736029715) (lf 11544002604) (lf 29138736029715) (lf 29138736029715)) (lf 130303739076749) (lf 1794255) (lf 15906726061)) (node (node (lf 119307817394327) (lf 117659958689846) (lf 119307817394327) (lf 119307817394327)) (lf 12282405043) (lf 119311307415701) (lf 974951)) (node (node (lf 123705863905425) (lf 139653010145376) (lf 123705863905425) (lf 123705863905425)) (lf 4362575917) (lf 15101288661) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (lf 24741763391523) (lf 106115691372719) (lf 69825498701855)) (node (node (lf 647215) (lf 12080021511) (lf 647215) (lf 647215)) (lf 26940786663433) (lf 98530627489893313900199942) (lf 7047274597)) (node (node (lf 117108257235077) (lf 13087604776) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 1695823) (lf 16040911023)) (node (node (lf 88521223348365) (lf 1695939) (lf 88521223348365) (lf 88521223348365)) (lf 1499191) (lf 53332287348821) (lf 1007707))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (lf 88253503491431971867082756) (lf 35738221944865) (lf 53332622901328)) (node (node (lf 3288473609) (lf 14362001415) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 3837319128084159954952) (lf 15638241481)) (node (node (lf 47832446984211) (lf 11543371820) (lf 47832446984211) (lf 47832446984211)) (lf 11215908654132681342992) (lf 15101206729) (lf 1071986469257216176)) (node (node (lf 10805829783) (lf 117661166649416) (lf 10805829783) (lf 10805829783)) (lf 7010591510958326464662) (lf 53332287234073) (lf 572024230268092478))) (node (node (node (lf 40134925950981) (lf 3195211) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565637) (lf 680003) (lf 15504007331)) (node (node (lf 1812111379) (lf 10201096216) (lf 1812111379) (lf 1812111379)) (lf 33538393350187) (lf 647245) (lf 16040943787)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (lf 12953460881) (lf 14430134419) (lf 2023651)) (node (node (lf 53330676293657) (lf 17047347326) (lf 53330676293657) (lf 53330676293657)) (lf 864792845495992488) (lf 1794139) (lf 17249067201))) (node (node (node (lf 7379454313395251101828) (lf 3211631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 88858040197222780681601030) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 46730922074117) (lf 1278019) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693907596) (lf 1925339) (lf 1941709)) (node (node (lf 101715631349897) (lf 139650191573046) (lf 101715631349897) (lf 101715631349897)) (lf 12282388627) (lf 47834326425623) (lf 8523800663)) (node (lf 8265006124671624773776) (lf 4362592311) (lf 1794205) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3195163) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 140200686117023) (lf 105785658223678075989245982)) (node (node (lf 1433745) (lf 12885426183) (lf 1433745) (lf 1433745)) (lf 468396903785332744) (lf 7896134315035445444742) (lf 7047274537)) (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 909391) (lf 140203773452463)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 531458844581576742) (lf 53332287348809) (lf 17114816747))) (node (node (node (lf 7231862348606289805445) (lf 3260721) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130211) (lf 35738289045536) (lf 53332220182560)) (node (node (lf 5436219409) (lf 15301640199) (lf 5436219409) (lf 5436219409)) (lf 1400875) (lf 119311039013063) (lf 1049465172316979368)) (node (node (lf 84023517546408279781031942) (lf 123156845821996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751783081) (lf 8265082710607389065360) (lf 1007735)) (node (node (lf 12819095707) (lf 139651399532616) (lf 12819095707) (lf 12819095707)) (lf 9076653869361651826838) (lf 119311441764553) (lf 141304358887615))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8412490009117514285188) (lf 1728707) (lf 55531981545509)) (node (node (lf 5570224147) (lf 13892780056) (lf 5570224147) (lf 5570224147)) (lf 59927477755949) (lf 876623) (lf 59930162339885)) (node (node (lf 396334361072549908) (lf 139650057355316) (lf 396334361072549908) (lf 396334361072549908)) (lf 434227) (lf 46734814781461) (lf 2056403)) (node (node (lf 88521357631641) (lf 126458065109076) (lf 88521357631641) (lf 88521357631641)) (lf 4228358171) (lf 1827035) (lf 2105569))) (node (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (lf 127004935774371) (lf 125908377215173) (lf 4353927054535982596134)) (node (node (lf 10182981044251920580612) (lf 1695900) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 3288719403) (lf 7315529805) (lf 15906676909)) (node (node (lf 7969714099905612644488) (lf 12885549120) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988906012708) (lf 4353827965996922093590) (lf 7986667575)) (node (lf 2886000675) (lf 35738356211759) (lf 1843357) (lf 3195149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27de4ec85a113b5 0x27e64f185a51371 0x27e42d085b5136d 0x15f43a883a093f3) (w 0x4e430a840113f7 0x17dc30384f893fb 0x19fc3a7839e93ff 0x13d400c4a0184de)) (q (w 0x1acc14182ba89eb 0x8f412680189407 0x281e123838c940b 0xcd440088831079) (w 0xf542274a098132 0x143fb87f49417 0x14f41aa873a8feb 0x283e0f6844e941b))) (q (q (w 0x13943f6888110b1 0x284e2378a11800a 0xe0250ac0ed0725 0x15542c94a1786ba) (w 0x286e1af837e9433 0x143f6c7ef0fd9 0x1fac44288028fdf 0x97a50ec0050132)) (q (w 0xef250fc0090026 0x288600c828d01c6 0x1914511c2270cc9 0x289e1e78446944b) (w 0xe3a514c07f05f5 0x75c21d4a2b8222 0xbdc10482d0945b 0xd7c1c04a2f85f6)))) (q (q (q (w 0x28ce115837e9463 0x19ba500c77d1401 0x159251ac6f504aa 0x9bc1cf4a3788c6) (w 0x7940f980ac9473 0x28f61a6844a9477 0x34251fc23106fd 0x88c1bf4a4180fe)) (q (w 0x2643fb880a9487 0xe52405c8530fef 0x31c2274a4587a6 0x292635c89ba948f) (w 0x1df433f874f0745 0x293608f83929497 0x18440088830ff1 0x85433740618132))) (q (q (w 0xc943948725053a 0x294634f89bc949f 0x19fa529c54f0b11 0x184c31c4a5584de) (w 0xdcc086838e94af 0x296e2a7858e94b3 0x1e9a52ec4030871 0x70c0a94a5f8f32)) (q (w 0x215a530c3b9077a 0x2642728803110a 0x299620687b494c7 0x205642388831029) (w 0xae2533c3530e75 0x29a635d83d3049e 0x256a524ca491231 0x1f544c34a6b8d6e))))) (q (q (q (q (w 0x26444558a0494db 0x29be2a980ea940b 0x2b2538c1070031 0x134a539c8b51386) (w 0x266c00c4a758a6e 0xf4c1ea89489337 0x20e6442883894ef 0x41c0c14a79902e)) (q (w 0x1bfc3d34a7b8b9a 0xd241a9892e94fb 0x91c1e782b294ff 0x4141c74a81868a) (w 0x207a542c3731507 0x2a1e40b881f910a 0x1632544c49d0d1d 0x150c2b24a8b8f06))) (q (q (w 0x29c42b94a8d8b36 0x1242538c7630ca6 0x2a3e26984d10a0e 0xe32548c6f90f4d) (w 0x8f41c64a9386e2 0xaec1038260952b 0xcfc0564a97857a 0x2a6e20b83b69533)) (q (w 0xc5454ec1b90159 0x9f41ba83b6953f 0x2a8e3ad83be9543 0xa0454dca9b082e) (w 0x2a9e1ae8382954b 0x2aa622d845d09a1 0x1e143e44aab8032 0x1a5c3334aad8836)))) (q (q (q (w 0xdd41de4aaf8c8a 0x11fc3384ab184fa 0x12743c3858e9567 0x213e43d884e956b) (w 0x1c543e44ab79036 0x2aee14182b89573 0x2af63c284230775 0x2afe1a486f90e79)) (q (w 0xe32560c6f10cdd 0x12744904ac38482 0x2b163b78771124e 0x19b2563c2410725) (w 0x1e0c2c74ac98c9e 0x8fc15c4acb8a9e 0xd2412582bc959b 0x2b4614080ac959f))) (q (q (w 0xaf2569c27d0779 0x2b256ac2bb040e 0x2b5256bc41d083e 0x1e7427c4ad98d7a) (w 0x4241c74adb8f36 0x2b7e30987b495bb 0x1f5431287830f95 0x2b8e378898895c3)) (q (w 0xaea572c353089d 0x93c1c84ae78d7a 0x2bae35a898a95d3 0xbca576c85709c9) (w 0x194c3374aef8df2 0x2bce24e859295e3 0xeea52fc7d714bd 0xd7c1c14af58f16)))))) (q (q (q (q (q (w 0x2be637a867495ef 0x2bf623f8afb8496 0xaea57fc47f0cd9 0x15042c64b01863e) (w 0x2c163ef8a909607 0x2c1e3bc840d0741 0x2c2619083170575 0x1ed2585c7df13b5)) (q (w 0xf92586c7450e96 0x1cfc3db4b0f8f26 0x1d442b247b78f72 0x2e425847b98702) (w 0x150c2be4b118966 0x7042f486309627 0x1b0c3638662962b 0x2dc05a843e962f))) (q (q (w 0x2ad43b1868e9633 0x1ad424f4b1b893a 0x22143f54b1d8946 0x9d41398a1c963f) (w 0x2c861d0839f026e 0xdfa591c6450cc9 0x163a592c35f07da 0x1392593c149093a)) (q (w 0x2b23f4c7e910aa 0x2b218bc0cb062e 0xd0c05648558a76 0x1e6455c4b2986ae) (w 0x1c54141868a9573 0x19c24084d09657 0x2cbe08b8572965b 0x2cc637386510cd9)))) (q (q (q (w 0x2b2599c3410159 0x15542c44b35828a 0x19543444b378c42 0x1ba43994b398e22) (w 0x2cf60a3858c9677 0x121c3384b3f8c4e 0x1ab43384b4184a2 0x20325a1c64f08fe)) (q (w 0x1407f87e71106 0x2d1612882b881ff 0x7b41a883d50899 0x9740058262968f) (w 0x1e9c2868ada84bb 0x9bc350829e84c7 0x29761f98a5c95b7 0x2d2634d826f0539))) (q (q (w 0x2d2e02280470745 0x1a3a51cc77d1471 0x193c3c3849d0d5a 0x2d3e0a483bc969b) (w 0x19c428780310915 0x2d0412882b90cde 0xfc41af8a4296a3 0x2d56241867096a7)) (q (w 0x2d5e02e85bb02c1 0x27ba0dec1bd0325 0x83c1684b598fbe 0x9bc3404b5b8632) (w 0x9ac204839e96bb 0x2d7e04282fa8813 0xa8a5b0c3ef0871 0x12143394b63844a))))) (q (q (q (q (w 0x2d9e13e83b896cb 0x242a5b4c6bd0e79 0x26bc4eb879b13fe 0xc942224b6b8f32) (w 0x2dbe07c838296db 0x15925b8c2151649 0x1abc3374b7381f2 0x2dde3b789f496eb)) (q (w 0xeea5bcc3f50771 0x11a42b34b7b8292 0x1d342b24b7d8b52 0x39c0de4b7f8cce) (w 0x16b40eb815e81cf 0x2e06132829c837b 0x1d545c1c1490b1d 0x19143314b858ebe))) (q (q (w 0x27404f842a970f 0x2e2e3a685609713 0x25da42cc85909c9 0x5341de4b8d8ee6) (w 0x28563b08a14971f 0xd945c8c3f71471 0x2e56355866e9727 0xe3a5cbc2550725)) (q (w 0x2e661e183bd01c6 0x11ee23d86b70cd9 0x158a5cdc0ed0ac5 0x26bc4ff4b9d8a86) (w 0xc7c1dd49ff93ae 0x4c0718a21077a 0xee2510c7610eaa 0xfdc1cf4b9f8506)))) (q (q (q (w 0x5240c14ba186ca 0x2e960e081929747 0x11025d3c22b1649 0x3b41c04ba9865a) (w 0x2eb6322867c9757 0x242a401c8030131 0xcec0564baf8226 0x12543404bb18696)) (q (w 0x4d43bf83a09767 0x2ede1348680976b 0xe0c5dcc7510ac5 0x2ef62348b869777) (w 0x28725dfc22b154d 0x158a5e0c131025a 0x19345084bc38e92 0x1d6c1c64bc58c96))) (q (q (w 0x2f2607c8164978f 0x2f2e1c887670ae5 0x164a5e6c7630d25 0x2a725e7c58d098a) (w 0x2a761de83bb063e 0xe8a5e8c52f0969 0xfb41c04bd386ba 0x9941e04bd586be)) (q (w 0x217642e84e497af 0x21a5ecc3cf0729 0xd1422340878a2a 0x16442aa863097b7) (w 0xf245524bdd8b1e 0x1e0432b8768954b 0x1e0438a868897bf 0x1ff644087fc97c3))))))) (q (q (q (q (q (q (w 0x15825f1c12b0afd 0xc041cf4be588c6 0x2126440884897cf 0x2fa644187e70009) (w 0x2fae2a4860d0af5 0xaea5f6c6b10d15 0x19ba5f7c35500de 0x1e2c3b44bf184a2)) (q (w 0x4ac305858c97e7 0x2fde5dc838097eb 0x1f1a5fcc64f17c1 0x4ac2c64bfb8e2a) (w 0x2ffe3a2838097fb 0x113a5a2c0691689 0x150c2bf4c0186a2 0x30163a485609807))) (q (q (w 0x301e29385210e75 0x19ba572c3d515c9 0x1ae4604c6e70ca2 0x1f3c3aa87cc9817) (w 0x1f3e03580d08f9b 0x6120e4c12b0391 0x108c0564c0d8292 0xd4454c4c0f8842)) (q (w 0x30461ae837e9533 0x304e44886a91155 0x132a528ca511231 0x249a60ac45b08ba) (w 0x294652886a90d3a 0x305e11882231249 0x274c3e683f51471 0x149c292896b123a)))) (q (q (q (w 0x106420b80ac9833 0x30763b3858c9837 0x16225bbc76d16ed 0x13e22f0c5e10bbe) (w 0x1cec39e85130d9e 0x30860a0817c983f 0x2b42611c0ed0709 0x2b461dd83b9028a)) (q (w 0x157e3a6855f0ccd 0x1582612c22b0705 0x1cea613c5430b36 0x1242614c6b10e2a) (w 0x305460f449188b6 0x307e1ae839e982b 0x25ba520c53b1481 0x278a615c7710ee6))) (q (q (w 0x28e2616c5ab0b36 0x8ac4a04c2f86ba 0x30ce10a82b69863 0x30d62d585b311c9) (w 0x1a025c6c76d1719 0x21ec40345798af2 0x30de029817e900f 0x30e63c3849d0b21)) (q (w 0x164261dc265073d 0x19022c5c58b0eb2 0x10b22c8c5250a42 0x1cd261ec09f013a) (w 0x220c4124c3f8e0a 0x2640ed8c419002 0x31163ad85929887 0x1a4a623c7050d25))))) (q (q (q (q (w 0x162a624c64f0f0e 0x15ea625c8b90c16 0x262626c637094e 0x1c5439a4c419882) (w 0x1aac3364c4f8fb6 0x182c31b4c518c9e 0x31562af856098a7 0x315e30d861914c5)) (q (w 0x2eea62cc0f9142d 0x3e40af4c5b81f2 0x1424289873898bb 0x233411588e68a13) (w 0x318638987c898bf 0xee2631c1490b15 0x1e141e04c658ec2 0x319e026804f1192))) (q (q (w 0xbda62dc5b318b5 0x1f2a634c5130a2a 0x1f2a2f1c5e30bbe 0x53c1dd4c6b8ec2) (w 0xcc0454c6d8f16 0x1ac3e781870a2a 0x20fc43d88288117 0x215c44288768f9f)) (q (w 0x109a41fc4e50e1a 0x1ed2213c429014e 0x1fb441044298c16 0x84a3f6c18b000a) (w 0x1b45204857859a 0x31be0798a1c9483 0x2b2638c6ab0ce9 0xe0a19ec34f067a)))) (q (q (q (w 0x31d63328c738e9e 0x8e43f388831055 0x5341dd47e7800a 0x31de3a786649057) (w 0x84a63cc75d0d15 0x3e41c04c7b8ca6 0x2a7e0658a9e98fb 0x1a9463fc4690cd1)) (q (w 0x320e137829e9903 0xaca642c4690965 0x1fac0024c8780c6 0x32263ab86728fd7) (w 0x2c7e0028b1f102d 0x201c04c4c8b827a 0x15f2646c81b100f 0x1a22647c543026a))) (q (q (w 0x19fa648c787093a 0x1f6c2264c938c8a 0x149458a4c958836 0x128622e84a0962b) (w 0x127a390c5270e41 0x1174251449f88ba 0x18be292862e8947 0x123a32dc4610cb5)) (q (w 0x116c246448f88b6 0x122622d8488891b 0x18c22adc45f0ab5 0x30b44fb46318a4a) (w 0xa3e027828e93ef 0xa32145c04f0515 0x1340a8428d809e 0x54e026815282a3)))))) (q (q (q (q (q (w 0x1d229fc5210a7d 0x12c03940758096 0x1de025807680e7 0x2b0a245c45b0915) (w 0x149c18b4ac386e2 0x4f6022813c862f 0x125a09fc045027d 0x12424c44978092)) (q (w 0x126e024849a8933 0x11d202fc04300bd 0x147430e447588a6 0x187e28e861e8c3b) (w 0x11da386c51f0e19 0x1464298447788a6 0x1c3e28f870e8a63 0x4ea13cc04704f1))) (q (q (w 0x11c13b413b808a 0x9ee023827a84ef 0x2b3a534c07114d1 0xd945834acf8d72) (w 0x2b1e1b88ac6960f 0x2c8a58ec45d1639 0x17345964b238d2e 0x2fbe35e8bee965b)) (q (w 0x2f2258dc7871635 0x16746474bc98b66 0x1860218060985b 0x2a3a512c69b1449) (w 0x11845384a8f9552 0x98e22d826294e3 0x2f12554c59b1739 0x147c41f4bc588b2)))) (q (q (q (w 0x27f63bf89fc907f 0x2f025a8c00d16a1 0x545104bc1808a 0x30566038c149443) (w 0x3132568c3cd15a1 0x1dec5904c4d8b3e 0x1fc63f880049643 0x262002c7f30009)) (q (w 0x200404c47f3900a 0x26640480989003 0x2002272c85b09c9 0x22143ff48019106) (w 0x2016442880e8fff 0x2bb23f5c8850fd5 0x22044264809910a 0x20464408810901f))) (q (q (w 0x20ca40cc8811031 0x21ec41648339102 0x1fc643d87f0905b 0x12426c86b10a1) (w 0x21ac04c400590d6 0x139643584e48133 0x20da40ec8451039 0x21144214837908a)) (q (w 0x118623080189087 0x6222dc45b0031 0x117c00c44e989d2 0x1146228801888bf) (w 0x6222ec45d0031 0x228c00c44f389e6 0x21464ca8018908b 0x6242dc9970031))))) (q (q (q (q (w 0x24cc00c486b9322 0x220648b801890f7 0x62441c9af0031 0x23e400c4885934e) (w 0x23e64d580189147 0x6248bc99f0031 0x25ec00c4933929a 0x25964b28018929b)) (q (w 0x6246cc8d90031 0x5427c40199346 0x3600684f8802b 0x13e200bc01709f1) (w 0x115424b44f9914e 0x126622a8498892f 0x125a24dc4550935 0x146c24c44978a36))) (q (q (w 0x126e28d849a8933 0x128242dc8b110b5 0x148c24f44a18a46 0x128e29184a2893f) (w 0x1172228c8a508a1 0x104422445d80a2 0x21464578850908b 0x2c7227cc8b109f1)) (q (w 0x22ac43548a78a46 0x21ee44a887a90d7 0x220a440c8911101 0x230444248839192) (w 0x223644688a2910b 0x245a451c8c511f1 0x22d44cd48b19172 0x23e644c8932916b)))) (q (q (q (w 0x259248bc8a11299 0x222446c4933913a 0x6645e801891b3 0x28824a6c77f1859) (w 0x5445a4965801e 0x1a343ab869092f7 0x26461ae83a08d1b 0x2656476822b120d)) (q (w 0x1d4a4cbc75f0ae5 0x191c3a9499b8c92 0x2ddc1438882933f 0xd8c3f749a38eda) (w 0x1e1c25049a786c2 0x236a4d5c58b0b1a 0x26e24d7c5b90b6a 0x16ee4d788e50b76))) (q (q (w 0x27ba4d7c5a1138d 0x272a510c8eb0b72 0x272a576c9b30b6a 0x16e446f49af935e) (w 0x214450e4b1d9396 0x195436c4c2d88a2 0x22ec50e4c8f8e36 0x287264bc9a11392)) (q (w 0x248a64cc91b122a 0x1a2264dc9eb0d4a 0xe7a64ec7810e36 0x89c1514c9f8ef2) (w 0x19bc287848a9943 0xfbc4774ca38ce2 0x146c405849a994b 0x99c10b829e994f)))))))) (q (q (q (q (q (q (q (w 0x32ae1338bc09953 0x25341fa860b0f95 0x9ac6554cad976a 0x25ee00b897a9957) (w 0x2232581c60b1605 0x2362657c017002a 0xe7a658c017002a 0x1de41b28b071956)) (q (w 0xcb45b04cb3881a 0x32d63b1858896c3 0x36c0c58a870279 0x5400b887a950f) (w 0x1441d82c8996f 0x162a65dc6cb1973 0x1a9c6424cbd8926 0x155c00b845e997f))) (q (q (w 0x162c2c680510aaa 0x330e0958b069983 0x1c3256ec37315b9 0x1b2c662c09910fa) (w 0x1e4c3d983eb060e 0x540068916998f 0x3447c4cc9802e 0x158a665c017002a)) (q (w 0x544424ccd8a8e 0x32de0068cb6999f 0x812668c9390dee 0x164a669c2c30c9a) (w 0x7540b24bcd979a 0x185c5314cd580b2 0x62c1f54cd78c1e 0x201c41d88230592)))) (q (q (q (w 0x11a45bf483b8132 0x19143404cd98d4e 0x1df4137869b19b7 0x1fcc407849899bb) (w 0x2b7e3bb8ade99bf 0x3386297852b19ad 0x31be10c822918dd 0x199a671c4690ccd)) (q (w 0xdbc1c64ce588c6 0x33a63c98ade99cf 0x1622675c31f0519 0x24ca676c14f0c62) (w 0x25ac00b800d002a 0x33c60eb890499df 0xef4076812b02c1 0xa8410a82650722))) (q (q (w 0x332a679c36f0546 0xff456f4ccb92a6 0x1fa442f4cf58f26 0x101c3f94cf78a62) (w 0x1c143444cf9880a 0x33b42c74cfb8926 0x114021816099db 0x30c61118c3099fb)) (q (w 0x3322657c00d195d 0x4ac1e04cc99302 0x10645d84cff84ca 0x25ea680c44f0892) (w 0x994345497b801a 0x340e332829d0c86 0x158a682c4110f69 0x10645944d078a8a))))) (q (q (q (q (w 0x342e16a8b0e9a13 0x3400b80151101 0x343e1fe87b49a1b 0xe52688c0f917a9) (w 0x9946234d1384a6 0x3456382868a988f 0x1d4a686c91d1a19 0x345e10d86490abe)) (q (w 0x34663c986171a09 0x1d4a68bc36b1a2d 0x1ec268dc45708b2 0x1fb268ec51f0a3a) (w 0x69c3da4d1f81b6 0x33343f54d21834a 0x6bc6824d239006 0x177468f4d058f26))) (q (q (w 0x349658f813e9a3f 0x57a693c613027d 0x10fa694c1cd035e 0x2632695c33303a6) (w 0x10e2696c7e10fa6 0x2722697c32b07f2 0xfec21d4d318fbe 0x159269ac1cd1a67)) (q (w 0x331a69bc45708a6 0xcdc14e4d399472 0x34f63f588309a77 0x201c4348b9d0c39) (w 0x147431e461d9a0e 0x266c23b48698a32 0x1fa43fa884706d6 0x11843b44d3f90ba)))) (q (q (q (w 0x1540b24d4188be 0x351627e85669a87 0x26325acc7d316b1 0x1f8c4f74a6d94da) (w 0xdbc1ed4d478fae 0xe3a6a4c393072a 0x58a6a5c36f0786 0x1a026a6c0450086)) (q (w 0xd944b14d4f8c9a 0xc143d94d1b9a36 0x354e1fe8b609aa3 0x355649f825513d5) (w 0x355e084811b11b1 0x356614e80210541 0x237c3cd879d1961 0x356e3c887b49963))) (q (q (w 0x57a5ebc3f517ad 0xf0c1c64d5d835a 0x86c3324d5f86de 0x105420988029ac3) (w 0x35963b989469ac7 0x31f26b3c1d70881 0x1e746654d6986be 0x354c4954d6b8f36)) (q (w 0x35be37889069adb 0x2c4a6b8c6f11281 0x1bc44ad4d738ee2 0x5c0068cce9aeb) (w 0xa8a667c9cf0dee 0x1bc46674d77865e 0x35e62318672999f 0x1e6c46f800d1961)))))) (q (q (q (q (q (w 0x270c4bd4cb18f3a 0xff41f68a2c92f7 0x35f618587f29af7 0xa826bfc40b0741) (w 0xd941f34cff99fe 0xc2c1504d818f26 0x361623786e29b07 0x361e15181fb0541)) (q (w 0x122a6c4c083007d 0x194c3394d8b8d6e 0x33fe67f81629b1b 0xe826c7c1d30fe5) (w 0xa726c8c39f1956 0x2d8a6c9c21704ce 0x364c3f78b6380aa 0x365e1b28d909b2b))) (q (q (w 0xf0c2278d090891 0x36661f78ba89a13 0x1da2579c78715e5 0x34dc5314d9b8aaa) (w 0x1ab43374d9d99fa 0x19246b04d9f8c9e 0x36865a5889a9ac3 0x368e1c982551259)) (q (w 0x369622b84530ac1 0x18da6d3c3731265 0x626d4c5190a3a 0x36ae48281090236) (w 0x36b619981d30881 0xe4a6d7c7090f65 0x210419b4db186e2 0x36d620683ea9b67)))) (q (q (q (w 0x1faa6dbc40d0f65 0x36ee4018db98432 0x2dfa6dec3651b69 0x1a2a6dfc473045a) (w 0x37063c48657050e 0x370e19584050871 0x2fea6e2c39b0541 0x23dc5314dc78c4a)) (q (w 0x19243f74dc99116 0x1e7c3e34dcb90b2 0x1d343404dcd8e26 0xd940988d7e9b9f) (w 0x10261b284089aff 0xa720d0c1a107cd 0x1d4a6e8c30b060a 0xdb61b68dd38a8e))) (q (q (w 0x22d24cdc36b1335 0xbea6eac11b0212 0x21dc3864dd78716 0x68421d48399072) (w 0x6bc31c41a187f6 0x191c5114dd98346 0x37762a385649bb7 0x228a6efc64f1469)) (q (w 0x278a6f0c9090212 0x352a6f1c9b9093a 0xdcc3b44de581da 0x10346744de78ab2) (w 0x37ae36387529bd3 0xe4a5cec59d1739 0x155c55a4ded8212 0x46c4994def829a))))) (q (q (q (q (w 0x46c6f04df191e6 0x2b7443d4de19212 0x96443d4df391de 0x2e2e5c586629beb) (w 0x113a6fbc3210515 0x33ec3d84df9869a 0x1ec267dc7770af6 0x19f26fdc7770c26)) (q (w 0x1de43da4dfd8e0a 0x9bc1504dff8806 0x1c7638e87c89c03 0x28e25aec77d16b9) (w 0x2d763508b5d0e9e 0x1faa701c2271691 0x2872702c36706d2 0x116a099c133025e))) (q (q (w 0xef2703c37506ee 0x376a704c36f078e 0xa2459a4ddb8dba 0xf2c60d83b90776) (w 0x382e3a587b2966b 0x2cfe3b3875b167d 0x125a26ac53709a9 0x2fd431c480b9016)) (q (w 0x9b44054bf582be 0x199a706c67f0cfa 0x203c42c4e0f8456 0x2de2709c4971c23) (w 0x31cc7074e1584ca 0x8a46dd4c738456 0x49601c81249b77 0x383e1ae84030741)))) (q (q (q (w 0xe0a599c3551665 0x212c24b4e17846a 0x4f270dc7eb1c33 0xe7c3f881ad1036) (w 0x74421d4e1d8746 0x2b02710c4011c3f 0x182c4d54ac18d72 0x193c3474e238256)) (q (w 0x90c12b84f49c4b 0x37f66fe87c69c4f 0x1e9c131875d0cd9 0x12545ae4e298de2) (w 0x31ce07c8c7296bb 0x2efa701c32d1c05 0x1e6c3d34e2b81f2 0x30060f58c009c5b))) (q (q (w 0x10fa717c75f0f4d 0x184c31b4e3183ae 0x38d601e848a9c67 0x2cba71bc29902c9) (w 0x1e443d84e398902 0x15cc01881829c77 0x19543b44e3d822e 0x39063a6867c9c7f)) (q (w 0x298a721c12b0b15 0x119c2584d5b9ab6 0x391e3c88a629c8b 0x15ea724cb0d073d) (w 0x1e3c7234e4b8a86 0x38d671a866c9c8f 0x2f743b381c718d9 0x542726c58b0b1e))))))) (q (q (q (q (q (q (w 0x163c2c481c501c6 0x39465d884469c9f 0xf02729c2150725 0x39561ba8789050e) (w 0x2f2a635cc6b0775 0x1d5c5c14e578232 0x1b243a94e598ec6 0xc7c0e3842a9cb7)) (q (w 0xeea72ec58d077a 0x2e0c2c587670f82 0x35409d47c18292 0x398613286829cbf) (w 0xbec17886d305a1 0xae2178c2490106 0x298a369c02d0072 0x31ca731c405080e))) (q (q (w 0x85457c4e6588d2 0x78460d8e509ccf 0x6ec6354e5183d6 0x31dc1bf4c6b836e) (w 0x269c07783809cd3 0x39ae40187f30fd6 0x298a6fec60b1bf9 0x5f2736c6150c1a)) (q (w 0x7642204e6f8396 0x298a739c3331ce3 0x110471083ff03b2 0xa4c1bf4e758872) (w 0x39de1ae8439073e 0x39e62018779183d 0x1faa6e2cdc502c5 0x394a73dc0f101ee)))) (q (q (q (w 0x12546014e7d86b6 0x3a0670288029cff 0x3a0e13582671439 0x15ea742c4950b01) (w 0x373c2bd4e87892a 0x2e405a863c9d13 0x1f1c0e387c89d17 0x1f1a746c7150f02)) (q (w 0x2fe2747c6250fb2 0x31ac18b4bf98d56 0x106c3c28449088e 0x282e0f48a0a98d7) (w 0x2152748c6bd187d 0x22242acc291d1a 0x2b2614c19d0a2a 0x1d242be4e9383c2))) (q (q (w 0x3a5e1a48b5e9d2b 0x3a6638886550d15 0x3a6e1a983cf0569 0x3a7638886551921) (w 0x377a749c1eb1d25 0x8843f74e9f8d56 0xdfc3a786669d43 0x3a963ef8abe9d47)) (q (w 0x2ae2753c74f1465 0x19fa55cc7d30f02 0x2cca754c3050602 0xaec0c38183036e) (w 0x60a755c3cd0506 0x280a756c187036e 0x5140c24eaf879a 0xf3455d4eb1879a))))) (q (q (q (q (w 0x1c7c20e87c89577 0x2fa442384748e3f 0x3ad63898aac9d67 0x1c7a59ac7891669) (w 0x170452d471f8f02 0x29ea75bc1490f16 0x5141df4eb98282 0xd4419f8c1b015a)) (q (w 0x191c6e543bf87aa 0x15943a686629b97 0x5400681229d77 0x1343c18a188247) (w 0x3af627988b108ba 0x3afe1b983d11505 0x297a760c2451525 0x2ac2164ec38dfe))) (q (q (w 0xc7c1094ec58152 0x16dc0b24ec78636 0x127434845b780ba 0x299a348c7870d6a) (w 0x2a8c1db4a678fc2 0x23fe47f8cae876f 0x94411f845d0d1d 0xddc5c74aa38c9e)) (q (w 0x32be1f6843a971f 0x1172732c6a71cc9 0x165c4904ec986ea 0xa32765c91f1246) (w 0xb40c24ecd8016 0xa1c1de4ecf8302 0x1c443494ed186ea 0x130c3494ed38caa)))) (q (q (q (w 0x75c2db4ed58d16 0x1e9c3ae86728b6f 0x2872131c6f104c6 0x10d41f281fd05fe) (w 0x1bc15e4ed783b2 0x3b6e03882bc9db3 0x1c8276ec59d1309 0x14943e34edf8d9e)) (q (w 0xdcc48b4ee18a4e 0x200c30b87b49dc7 0x1f226b1c7791ac6 0xaea772c41d0e32) (w 0x1342773c04b009e 0x3a4c2224ee9893a 0x3bb6382868c9dd7 0x3bbe4428109120d))) (q (q (w 0x220a54ac3711529 0xaf2778c23d049a 0x3bd60348ef384a2 0x3cc23b88150275) (w 0x158c2b08dd901f6 0x205638587b288ef 0x306a77bc775080a 0x3b9c1dc82bb00de)) (q (w 0x3be614183bc9dcf 0x3bee0348483099d 0x2d9a6e7cdcf0afd 0x92415e4b6786ea) (w 0x3bfe1a380631dfb 0x3c0615a802f0575 0x3c0e14084210771 0x3c16026804f0779)))))) (q (q (q (q (q (w 0x3c1e2b9850d0919 0x3c2611e824d08bd 0x3bba0a9c37702a5 0x164a777c9070236) (w 0x71c2c94f0b962a 0xef40e183b89e1b 0x2b7c3a4857a9e1f 0x14bc25b4f118c26)) (q (w 0x2ece3228bb29e27 0x76431f4f158d32 0x164a78cc52f1e2f 0x336a78dc557029a) (w 0x9fc3454cdb8d32 0xcfc7494f1d8cae 0x162278fc4470892 0x31b40564f218ece))) (q (q (w 0x14424f4f239836 0x29867828a60893f 0x164a792c7651e45 0x19c2793c7670762) (w 0x3ca6321874d146e 0x3892795c4630961 0x300460d4e258d5e 0x42c47c4c019e3e)) (q (w 0x1ad4773410b823a 0x4763b287570506 0x384a5a2c6bb1689 0x2a22709c6130c1e) (w 0x47614186b5023a 0x1a3c1a8833f1e49 0x1e24141849d023a 0x924643411d8d6a)))) (q (q (q (w 0xa0c3c48e24867f 0x321e720857e9513 0x39060e385e70c61 0x3b9e32286990cc9) (w 0x275c00b80151105 0x11b411a86669e3f 0x3cb637787a69e4b 0x1ca797c47f0ae5)) (q (w 0x31c03b4f318192 0x3cd612683909e67 0x3b40c14f37822a 0x191434c8ce29e73) (w 0x3cee1f9894499c7 0x3a0602c80551d01 0x3c7a79ec20f0519 0x1fca78fc9d7001a))) (q (q (w 0x11041fc8f3f83b2 0xc8c36c4f418872 0x3d0e3aa87570636 0x128a250c0510941) (w 0x14445344a380a2 0x32de49c8cb6914f 0x323a64ec6551939 0x1be46b84c8f8f3e)) (q (w 0x29b66a38a6c9ae3 0x37526a3c1111aad 0x171459f4d57823e 0x31463788c50967f) (w 0x3c6a6eac6b11d39 0x1e2c5c74e9d8f16 0x268e4d18b8c971f 0x329a668c6f919a1))))) (q (q (q (q (w 0x166c6b94ca78092 0x11ee379847a9ae7 0x2e52379c3731bd9 0x1e2c5c14b958c9e) (w 0x37b63c18e8e9707 0x3b92747c7851e05 0x1aec77a4ee58fb6 0x3bee35d8efa9deb)) (q (w 0x3c9a5dec6991779 0xd1c19f4f038eb6 0x25960048964867f 0x3a5a669c36b19a5) (w 0x1abc55146fb8df6 0x2c9e2e38b269547 0x2a725a2cb4516a1 0x223c64c4a9d9e0a))) (q (q (w 0x32663c58cec96a3 0xbc2676c8fd1b91 0x114c75942f18016 0x30061e48c009b93) (w 0x472709c51d1c25 0x1dec643411d8792 0x335e28e8cd6990f 0x315a616c8451859)) (q (w 0x1140994c578a3a 0x3a0e0238e828267 0x39b24fdc77f13f5 0x1ddc7884e6d8a3a) (w 0x338628e8ce09d2f 0x3aaa740c0431d01 0x147430e4eab8d66 0x348e69b8d228c3b)))) (q (q (q (w 0x1a3269fc4531a7d 0x1a32759c5230a4e 0x2c9a788c04f00a2 0x11547094b278f16) (w 0x4441e8838e9c27 0xf54035817c9e37 0x34561328d149e4f 0xe8a707c7791c1d)) (q (w 0x3d161ae877d04de 0x28e2650c6a71941 0x31040ee4f47961a 0x3d261e583ba9883) (w 0x3d2e11482190fdd 0xee4109831b0855 0x100c4b94f4d9e1e 0x206c09f4f4f93e6))) (q (q (w 0x1ba43d34f51900e 0x3d563748cee9ea7 0x1f843d386070bee 0x181c2fb8cef0f36) (w 0x3d6606a81629eaf 0x19cc337850d1b15 0x31863cf8c609b17 0x2b5a7adc2151ba1)) (q (w 0x3d76227844906ae 0x58a7afc09910f9 0x1ec27b0c1d500b2 0x369a7b1c7b5061a) (w 0x20c17d4da786e2 0x3d9e11883849ecb 0x1cd20cac1951bad 0x19f2285c73b0a16))))))))) (q (q (q (q (q (q (q (q (w 0xdc46f84dd79c26 0x158a6f8c395071a 0x3c46664f698a82 0x3db607b8dbe9ed7) (w 0x327a7b7c0f90ac5 0x1ebc2bd4c9f881a 0x28e434086830e9a 0x9bc24a877f0b4a)) (q (w 0x16c5e84f718d42 0x3dd628987a69ee7 0x5a7bbc701002d 0x2ed27bcc7030dde) (w 0x1bb47bb4f7b86ba 0x90c3808b649eef 0x2d9610a86648e03 0x3dca7bec0d51d05))) (q (q (w 0x2c7c72f4f7f8936 0x1faa58fc0fb01e6 0xe7a7c0cda501e6 0x15fa7c1c74f0e82) (w 0x27727c2c543026a 0x7727c3c91f0d4a 0x1d141ce4f89904e 0x8ac4ae439d874a)) (q (w 0x4441ca43a593e2 0x256c352890e9f17 0x3e3e1e78a949f1b 0x3e4630385f7002d) (w 0x2f3264fc365193d 0x4b41d14bcd8f0e 0xd4c6034f9386d2 0x8c45914f958d72)))) (q (q (q (w 0x3e663598eb29f2f 0x23fa7cdcb2313a5 0x8c43324f9d8bfe 0xf3c5b2838c9f3f) (w 0x3e863228f9e96cb 0x1d6c1b78ee11d89 0x3e844a98a2716ca 0x38c42d4b658c8a)) (q (w 0x3b1412683bd1f43 0xf3c513838d071e 0x3e7c4a94a279f1e 0x1d843aa8799144e) (w 0xd4c34a864516ca 0x148429387e114ce 0x289e7cc89d30db6 0xf9421c82d51645))) (q (q (w 0x1f34762c9d70f26 0xe5c1b283f7084a 0x2ac05485250a4e 0x3b827cfc98107de) (w 0x8545914fa38f0a 0x254c1e2838c9f4b 0x1d6c59182150462 0x3ea61e28ce69f4f)) (q (w 0x3eae10a823112a6 0xe341de80391f41 0xf141b7838f152a 0x1e643e98ee09f43) (w 0x3e847cb89529f5b 0x3e644e986db1f4e 0x1b6c3e98ec49f43 0x25ac1fb836507de))))) (q (q (q (q (w 0x26047d0896b1f3e 0x13bc2788ccf144e 0x289e7cc89d30db6 0x202419483311005) (w 0x289e51389389d8b 0xa3a5e3c2a5178d 0x1d941b783710d12 0xe3429180ab0a4e)) (q (w 0x2f1e60382a5178e 0x274c7cf8ce712d5 0x10bc36d86b30552 0xc9452e4bc7978e) (w 0x1acc1418c0712d6 0x29761188b2313a6 0x2dac3e68fa30849 0x2a4292852713ae))) (q (q (w 0xaac60340a98156 0x29744a942ad855a 0x24e436d80a9178e 0x13c4667842f055a) (w 0x2d92054ca2709de 0xdfa52ec38d0ec2 0x8c45b2c35f07e2 0x274c52e8953178f)) (q (w 0x273c34a86b30552 0x26041a98f950e76 0x148429382ad0152 0x2a651389390db6) (w 0x100c156c365073d 0x29764eb898112d6 0x29741418fab1f35 0x1f4c4eb876d04ca)))) (q (q (q (w 0x1b6c27784f1199e 0x289c05487e11272 0x3541d140a9923a 0x270c3c58a52944f) (w 0x106c3e64a5d938e 0x2a637c80a8980f 0x16427cac22b053d 0x318c4d7459183e2)) (q (w 0x25ac1b28c18935f 0x2e065c08eb29833 0x89c1968b2313a6 0x273c35286db1272) (w 0x2a437886f91302 0x273c3528b809f33 0xd3449c82271f36 0x1484293873b064a))) (q (q (w 0x327a5c0c9cf0db6 0x1f845c04f9f84de 0x2e0605486f11f32 0x301e2928527180d) (w 0xe7c3ae82650d25 0x3eb43c08c189f33 0x3e8e095839c9f43 0xa7a7d3c2271f35)) (q (w 0x15f42bd839b0952 0x272c7d5c61315be 0x1d3423489c30bf2 0x169451186690e8e) (w 0x1ac43c389b3138e 0x1dcc11386951f4e 0x164a7d3c9d712d6 0xe8c2a78faf8256)))))) (q (q (q (q (q (w 0x3eac4e18265138e 0x1d1c3a684690d26 0x26cc57686430e9e 0x274c3588a230cd2) (w 0x149429389cb1646 0x1dcc11386950a46 0x31fc2fc89c29f57 0x1ac47cd4fb1939e)) (q (w 0x3e9c7d58fb11366 0xa444b58fa113ae 0x3e6e4e782270d2a 0x237c2bd8eb7138d) (w 0xcbc02e84a919ae 0x99414e829f064e 0x190c3a684670d26 0x2bb46ed8a230cd2))) (q (q (w 0x22b429185271396 0x31fc4e187891326 0x3e7411389b30eda 0x275c51289d30d62) (w 0x139c6688f9b180e 0x2a436d84ef09e2 0x273c5c0872f0d2a 0x1db47d689d6980f)) (q (w 0x1e247d34f9b8ed6 0x99432186930f02 0x2c8c4e9829d1446 0x1b6c2918527065a) (w 0x24e411389cf0d2a 0x273c60389810df2 0x2a63788b810152 0x1824704816b0b21)))) (q (q (q (w 0x216c0888119040e 0x3afc6a587550072 0x139c3f087a71abe 0x26ba2c8c0a909de) (w 0x26be29185250b2a 0x24e42c88b5312a5 0x2a42938739069a 0x352a2c8c7e10a42)) (q (w 0x3e725c0cd5f024a 0x301e27784f109ce 0x16542d385b314b9 0x254a2d3c5230a4a) (w 0xa8c07682231a96 0xc941a6893916ae 0x148429387e10e72 0x4ac4d9805d0152))) (q (q (w 0x153c52985930b7e 0x1e2c4c085230a4a 0x3e863f0873894bb 0x14842938fa7869a) (w 0x316a7d5c9810152 0x270c7d589390446 0x1fbc6be4fab94ba 0x3dac0fc8d190f66)) (q (w 0xa745b1885b07ea 0x85401c878d0892 0x352c3d38199064a 0x2e0439c89d71abe) (w 0x149c3f08f9b1f5a 0x264c45685170a42 0x270c46f85a70152 0x237c2d38cd50786))))) (q (q (q (q (w 0x94c42d45a79bca 0x3e9c49c4d7d8482 0x29747d589530b4e 0x14942938e9d0f16) (w 0x272c05485230a42 0x26042c888df180e 0x47c6a545918d2a 0x270c6f28aa88b4f)) (q (w 0x13c427388ff0b4e 0x2d4c49c4a5d89de 0x14842938739069a 0x271c52e89530152) (w 0x16464c085910fc2 0x4ac4e38bcd13a5 0x2c1c6748a3904ca 0x1494293840d193e))) (q (q (w 0x3e6252ec3650a46 0x30643c08ee107ea 0x29744eb87db0f9a 0x148c292852706ca) (w 0x29764b587730522 0x274c132812b1799 0x149c51c839f0742 0x1a025e6c5230a4a)) (q (w 0x29744c045778aee 0x3e744e545918b22 0x13bc27884e70b22 0x216e126885a8b23) (w 0x3e8252ec2491ec9 0x26042c8891d06a6 0x164605485210a4e 0x1fda60cc26f0739)))) (q (q (q (w 0xf1c1c74de583b2 0x32d665a86929dc3 0x1fca7b2c3f51459 0x7441848057134e) (w 0x10e414e82a303b2 0x88c521832d1752 0x1ae435b891d1366 0x1a544c988ad0a2e)) (q (w 0xcc47384f9987e6 0x3e761188b249ce3 0x3e664e58f99139e 0x24744b5832d1691) (w 0x1ac435e89af13a6 0x1fca4d7caed163a 0x7447d0c05f0ffa 0x11041368023016a))) (q (q (w 0x2abc196829d0546 0x1ac435e89d3123a 0x1a544568517094a 0x3eae6a989d69f4f) (w 0x24e414886bf1572 0x2b7442d4fb187ea 0x24741e98a95072a 0x10e447f81111f62)) (q (w 0x216e27784f109ce 0x145c21a81d11ab5 0x18e4456899319ae 0x3b9c28086dd19ae) (w 0x1acc4eb89d3155e 0xcc439c891d0fa6 0x216c192832d0652 0x149c0aa8fa71366))))))) (q (q (q (q (q (q (w 0x2a44c988ad0a42 0x16447cd865d1272 0x1f4c1fe89d690b7 0x110421d83250e72) (w 0x26ce05485210a4e 0x2bb41ca821510b5 0x23fc08886bd07a6 0x237c27384ef09e2)) (q (w 0x3e644a989b303ae 0x2bb64e585911272 0x247411389af10b5 0x26cc0eb88df15da) (w 0x24e47cc89531396 0x1f4c7d5485b8b22 0x1ae448e83590e72 0x1484293885b139e))) (q (q (w 0x10bc05480ab0142 0x24e41f785911272 0x66c51740a18b22 0xf1c46f8e31064a) (w 0x3a746be838d0726 0x33d41fe89c711fe 0x2ac278852509ce 0x272c054852309de)) (q (w 0x1e147d6435986de 0x216c1ac89d690b7 0x10ec06b8ed686b3 0x1e4c1f380270872) (w 0x2c945ea83ed07fa 0x22b428b835f1a32 0xd644a989af9326 0x3e6c4e5885b13ae)))) (q (q (q (w 0x216e4d789d686b3 0x272c2c88f9b0fa6 0x216a4d7c0a90f4e 0x3e6c4e589af0f32) (w 0x1f4c3e6485b8b22 0x149c1fa840313ae 0x38146b149af8a4a 0x3aa47b68a390f56)) (q (w 0x273c48e86451402 0x1ac435b86bd13a6 0x1a544c988ad0a2e 0x1754661858a8a2f) (w 0x149430289c30a2e 0x237c4b58f9b0a46 0x272c30989c7163a 0x18e431f80bf11fe))) (q (q (w 0x2c7427784f109ce 0xc9439c87d313ae 0x272c46f81d7087e 0x2a4293896b135e) (w 0x3ebc58345178a42 0x1d543c68adf138e 0x148e29185250ebe 0x2474168824705e5)) (q (w 0x271c0888bcd158e 0x139c1b28cf511fe 0x1cc427780ab09e2 0x3e6c05485230f4e) (w 0xb464b589af1396 0x1e64291c7d30f4d 0x254c28b82d113ae 0x2a4050835910b6))))) (q (q (q (q (w 0x1d5c10940a18b22 0x28660380a085a3 0x10e21acc78b16f5 0x9b4150451787fa) (w 0x16463a3867e8a4b 0x274a42dc36f1dc1 0xa2c1b28eb31472 0x444563885b12d6)) (q (w 0xd2448e8e3111be 0xfb449c88ff12a6 0x139c1fe851707de 0xc9427780ab09e2) (w 0x1f7c4e589d71302 0x1cdc39987e10fa6 0x28405485210a4e 0x2a611183848143))) (q (q (w 0xe42055c1410779 0x164a273c36f078e 0x93c56044ef8ebe 0x8540768cd889e3) (w 0x148609585808a2f 0xe52293c20f0515 0x154c22f48ad822a 0x2476122825911bf)) (q (w 0x216a49cc11110b5 0x7ec50e49538232 0x14417823692d7 0x260612688ac846f) (w 0x10e24c9c7f510a5 0x11a45b949af87ee 0x294c2ef8c989367 0x271e1fe8cae9387)))) (q (q (q (w 0x1b8637084db0dc9 0x18142f9860111fd 0x1ac429b84ca8dcb 0x27c473289bc9397) (w 0x276473289e4939f 0x1d145b749d3936e 0x210c42949d78456 0x33c15d4843866e)) (q (w 0x16c47b74aed8192 0x3e40de4b1d8e86 0x2f3658a858c96f7 0x64e0ce85e50325) (w 0x301e2fb86ef1e3d 0x1a6034847d1dd1 0x326632786f515fd 0x28ea056c0a10159))) (q (q (w 0x2845944a3b8142 0x2f760508bdc9653 0xcf254ec0a11539 0x284568433d8142) (w 0x2b5e0508ad695a3 0x2a7a607c0a1181d 0x28460d4a9f8142 0x5e05080169837)) (q (w 0x2ec2660c0a11981 0x28400a4bb18142 0x36050800c802b 0x3422661c0a11a01) (w 0x2845994d018142 0x2cd60508b349667 0x3a4a684c0a11c51 0x2847554d5b8142)))))) (q (q (q (q (q (w 0x38a60508e4c9afb 0x394242ac0a110a9 0x2846004e4d8142 0x39460508f229803) (w 0x98a091c0a10245 0x2841df42638142 0x3a4e0508eea877f 0x3dda755c0a11eb9)) (q (w 0x2847bc4eb38142 0x2a660508a989dc3 0x3e4208ec0a10239 0x21b430f40a18142) (w 0x305c618890c9dd3 0x24ec3cc8a7c9dd7 0x16c62d889b29e47 0xa2a4d9c7150d15))) (q (q (w 0x18ac50c4f5d840e 0x3dde1fa83b69433 0xfd421d4f7984ca 0x3e660d681629f23) (w 0x3e6e2fb86ef1a19 0x25ea7d3ca911269 0x242a7d5c6ef0bee 0x3ebe4f78fad8bfe)) (q (w 0x3ec64ed85ff1201 0x1d0c4ed85b113d5 0x27cc73289e09f67 0x2c744f04e659252) (w 0x13c1db4b1d8eda 0x2ffe07c8bfe9f6b 0x2ab27dac04d1f69 0x39944df4c6b98d6)))) (q (q (q (w 0x18b438c80ac9ccb 0x3ede60787cb0f92 0x3ee602680510b1d 0x2e343b5854f1385) (w 0x1dc44f48b77093a 0x31744f049c38eda 0x1274714812b1386 0x27a45bb8b8d0ed6)) (q (w 0x75c0aa8a210ee2 0x270e3b6898d13de 0x2784510c6051215 0x26fc02e8bc918bb) (w 0x26344f781d71386 0x381c6cd49c38eda 0x193c23d84831e3e 0x2f266ea88c918a2))) (q (q (w 0x27ca6cdc7451849 0x3e45b58d9b1792 0x2e343b585bf13c2 0x1db43b889e916ee) (w 0x3ef630586389f77 0x270c7dd8a210ba9 0x3c7a4e1c76d02aa 0x12746ea89cb08f2)) (q (w 0x12742e18b370b86 0x1db43b889e916ee 0x1a946394fbb8ed6 0x272c5e4846313e6) (w 0x12745c6876b16d6 0x1dc44f485c316ee 0x1db47dd89e10eda 0x272e2fc89c28b87))))) (q (q (q (q (w 0x2d64639c6ab1a11 0x272c732876d16ee 0x24a44e186330b86 0x5541bc83dd0eda) (w 0x270e23f8c508b87 0x272e3b886051205 0x18043028c9d0245 0x153c23f86ad0ae6)) (q (w 0x3392091c49d0b7e 0x18142b98907132a 0x153c3a0815f01da 0x1c541d9868c99cb) (w 0x1a5435289731572 0x16e40eb8ce49ccb 0x1a4c1d887689f77 0x1804664871b0caa))) (q (q (w 0x3efe3cc876b12c2 0x3eec7e0c6051209 0x18ac0918e651f7e 0x127455a8a530256) (w 0x153c0aa83790ed6 0x1dcc2e189cb0b7e 0x399630289089397 0x1cca4e5c76f1396)) (q (w 0x1f4c38a86f70a66 0x339434a8c9d1a1a 0x1624095862b0246 0x24842a785bf0b1e) (w 0x2b142dc81d7124e 0x244c491876f0ee2 0x5541bc876b1396 0x3ef43e341238b86)))) (q (q (q (w 0x1dac0eb87d30e2a 0x14ce0aa85bb0f32 0x14cc2ddc60511e9 0x48e7e085c30246) (w 0x48c299c76f1cc9 0x272e5d585728247 0x2f82562c01710d5 0x4ac0b14be18d62)) (q (w 0x1f4c5d48f2299cb 0x75c3a283ed18fa 0x277c4eb89f09e47 0x2e9c4ee49d78ede) (w 0x1d1479183ed18fa 0x247a791c1230b86 0x3c8e0918f231a22 0x3eee2dc87431edd))) (q (q (w 0x260a7dfc46318a1 0x3c8e0918f231f76 0x276c3a283ed18f9 0x48e0918f23130e) (w 0x3c8e38a86b10e65 0x279a530c28714c1 0x277a7ddc49f17f2 0x3f0e3e385f90e2a)) (q (w 0x3f163b885f913b1 0x1e647e286251f85 0x170c3ec876f0ed6 0x28cc4f24fc38246) (w 0x28ce51989dc9f8b 0x1bdc00a800d1161 0x2cec3e38f230c46 0x1ac438a85371b82)))))))) (q (q (q (q (q (q (q (w 0x1dac61589e70f32 0x3f1e3ec87710ede 0x1c547e4c5ff1211 0x1dbc3b587990f8e) (w 0x3f1c09185c30c4a 0x3f2e2e181230fb2 0x1e9a4e9cfbb13a5 0x3f363cc8fbb8de2)) (q (w 0x1c544e74fcf8fb2 0x18947e787990f8e 0x1dac3ec8fcb13a6 0x15743b8876f0b86) (w 0x2fea4e7c1231f86 0x1dac4e9c7990faa 0x2484312876f124e 0x273c09185c30ee2))) (q (q (w 0x170e38a8dec8247 0x1db44f0876d1441 0x2fee38d8aac939f 0x5400b800d1145) (w 0x23cc20d8ab89f87 0x1dbc4848fcb8246 0x2ab27e7c6050ee6 0x273a556c7db0e2a)) (q (w 0x5c22d4fcf9f9e 0x121427c8fd1802a 0x2ab46154fd3890e 0x3f5e29886369fab) (w 0x3f3c4ef8aad12d9 0x273c3b9876f0246 0x3f66006825a9f9f 0x3f6e35486a51375)))) (q (q (q (w 0x3f3a7eec99506fd 0x2f224e7c9cf0f32 0x1dc44f48b8d0ed6 0x2f265bb876d16d6) (w 0x15745e48b1d137d 0x27ca58ec9cf0eda 0x3e43b68b1d1b36 0x1f5c7e64b1d939e)) (q (w 0x275a5e4cb1d0246 0x2ab47ab49d78aba 0x2c745e489d70ee6 0x2c743cc8123139e) (w 0x3400b8018939f 0x1dcc7e549d7802a 0x1dbc4e78909163a 0x5400b88b0939f))) (q (q (w 0x1e7c5fd4b1d801a 0x1dbc55c89269793 0x48c3b989110836 0x48e4e7876d1252) (w 0x1da24e7c3771d91 0x381c5518bfb8aae 0x1bc46288ac117e2 0x1dac357864f16d6)) (q (w 0x2ddc5c682831192 0x1db43b889e90246 0x18042f98f1e97e3 0x2e3414186b31d32) (w 0x48c3b6876b16ee 0x3b260958b7a9b37 0x18c47e5c5f71215 0x3b2457983c1038e))))) (q (q (q (q (w 0x127434787650ec6 0x2e34141877113d2 0x366c4f086b30ed6 0x2ddc091898d13de) (w 0x16c44df4ec98eda 0x27cc6cd89e11d92 0x16c63b6874317e2 0xaec7808a4700e9)) (q (w 0x55435987e106a6 0x16c408e83c90506 0x23245bb8b8d0246 0x4763b6877113d2) (w 0x2b22d8c62b1d39 0x273c71247438502 0x18044eb4a478506 0x127c599885497e3))) (q (q (w 0x2ae43468e8d0842 0x30ac14187990fa6 0x215635987151e22 0x1be40068261056d) (w 0x1cec39a850b0192 0x3edc3e383550c56 0x1d7432780c98fa6 0xa0c6e08e990d16)) (q (w 0x1c5478883790ed6 0x48c08e88550d66 0x25c47b28ab884c3 0x4741f6877304c2) (w 0x291c3b442618a66 0x14ce357864f1682 0x3c44064cdc10191 0x14cc35987151d32)))) (q (q (q (w 0x25842a782830f32 0x1dac130898b130a 0x1dbc08e812306f2 0x32130c7730ee2) (w 0x1d9432b8d4100d2 0x1a3c64e862b0f86 0x1ad43488fb90b12 0x153c2df8def093a)) (q (w 0x1d847ea40698506 0x3c044e747c38772 0x2d063b282830d1e 0xf241dc87611559) (w 0x1dac64ec2830836 0x3d5c4794d9b8246 0x98408e8d9b1b83 0x1dc44f34d9b8ee6))) (q (q (w 0x1bac3394ec98ede 0x1f6c1a984469eaf 0x1dcc4ba841b0792 0x48c1308d9b0ede) (w 0xfb44c24261823a 0x181c6774d9b8ee2 0x2ae408e4f658bee 0x3f7e1f689829f9f)) (q (w 0x1f4c7e68e990191 0xde43b586b30e2a 0x47409182831b36 0x441f689168193) (w 0x326064800f000e 0x1dcc06483ed12c1 0x3f361f6898a8193 0x1dbc08e87990192)))))) (q (q (q (q (q (w 0x98451689828193 0x31f47e783f50192 0x277a7e7c0c90e8a 0x9840648fcf17fe) (w 0x193c7d940c98ede 0x1c54348868b1372 0x278c4b882830d66 0x48c3b580c913da)) (q (w 0x1dc43b78261023a 0x32746e040c98ee6 0x1dac091811d0192 0x1c45142618ee6) (w 0x1e646354bff801e 0x2d9c5ff8c9d8fae 0x9844ba841b0792 0x4743b787730192))) (q (q (w 0x2632064c1230ed6 0xfb447a411d87da 0x1f546e38d9a84c3 0x1db43b5811d0f32) (w 0x1dbc7e64fb38192 0x18cc5ac4fb39f66 0x3f3e2fc80c89f9b 0x1d147e78c7d13c1)) (q (w 0x1a4a7e7c76d1f66 0x48a7f0c71b0caa 0x1e643ea8dc710aa 0x371e064876b1f9e) (w 0x1a3263ccc791bd9 0x127c7e7c6b30e2a 0x1a4c453868a9fc7 0x31e63598c78914f)))) (q (q (q (w 0x3f9610a83250569 0x298a63cc71518f1 0x31f44ef4fe78d82 0x2ccc2f78c149fd3) (w 0x53c3ec86bd0a6e 0x294c7dc858d0942 0x48c3b585bd0a9e 0x3245bb8ec90c4a)) (q (w 0x371c3b7877312ea 0x3ecc6e3876f1fd2 0x31943e545bd8e8a 0x3056141841b0792) (w 0xedc1dc862902a5 0xa0c20d83c9182a 0x28ec1a88c9482a7 0x242a1a8ce8f1ca2))) (q (q (w 0x3243f288c91802 0x1db409185bd171a 0x1dac0a98c2a8fcb 0x18944e941538fba) (w 0x48c0aa876b02a6 0x54e2de80c90fca 0x2d9c3b08bff06a1 0x189420d83c90f96)) (q (w 0x1f740a98ec912ea 0x16f43b787730fca 0x3263b581230192 0x3d2a091c62b0f95) (w 0x1a9c333415381e6 0x301c4a2435188d2 0x16f67ba87a71216 0x1f7613284931dd9))))) (q (q (q (q (w 0xa6a1a8c74106a1 0xaca14dc43917ae 0x60c54f87e58072 0x2d124e9c0651d9e) (w 0x2a7c0be4a3b8d5e 0xedc1de8b410da6 0x1b4e03283cd0506 0x3b5a5ebc06d0159)) (q (w 0x167c4da4bff83a2 0x16a44db4c0793b2 0x199a603cc070b2e 0x3cc6dc4c158e82) (w 0x1d141c0837f004e 0x1f0625087c098cb 0x2b42566c27d1599 0x1a3a64acf05181e))) (q (q (w 0x1bfc3394db9850e 0x127c25c8f229b8f 0x12e65fc86f118a2 0x1ccc728c0cf0e69) (w 0xd3c0f38a409daf 0x29061998f40869f 0x1d1469781a11006 0x2ccc5014eed8e7e)) (q (w 0xeec3e2858c9e47 0x24327d9c7610ebe 0x22127cdc8ed1f36 0x3fa60068015002e) (w 0x2b27f5c0d701fd 0x5446c4fed83ce 0x36260878d889fdf 0x3fc63d0862b0f8d)))) (q (q (q (w 0x2b27f9c22b06a1 0x11727fac1ed03c6 0x95c3394ff7820e 0xc840564ff9890e) (w 0x1ab45a68c9100da 0xd5c39e43218c9e 0x3ff631680ac9ff7 0x3ffe2b985e31fa5)) (q (w 0xefa091c7a10245 0x51455e43bf8506 0x2cbe2438b2ea003 0x400e1e68283076d) (w 0xef2802cff313e5 0x40267149007939e 0x220a803d0071c49 0x2e3c1de900b86ea))) (q (q (w 0x220c7038bfaa01b 0x31445b58b95007a 0x403e32788c90de2 0x2514808c3f31485) (w 0x1bc48078b950486 0x27a45c687450ed6 0x404e3b6898d0ee2 0xf3414186d3200d)) (q (w 0x1434005848aa00f 0x40562fc8c51201e 0x1aac80390131251 0x2e340a488c90ed6) (w 0x324475877113d2 0x2e9c4f950138eda 0x1db44c6876d202f 0x1acc3699008a033))))))) (q (q (q (q (q (q (w 0x24a41e682832013 0x524464876b2032 0x23ac3b889e9171a 0x268a80cc76d0192) (w 0x2c6c2fe85f1001a 0x26fc3588def1baa 0x1db43b889e9171a 0x5242fc89e106a2)) (q (w 0x23ac3b889e9171a 0x27cc11590190192 0x40326f7c76d2026 0xf3414186b30da6) (w 0x1a3a806c1491192 0xdd414387690b06 0x403e32786ab201e 0x27844df8b6b200a))) (q (q (w 0x24a46f785c10b8e 0x23ac5c6876b201a 0x1db43b889e90192 0x4066081890aa027) (w 0x38a44e783bd1346 0x2e340a4876b0796 0x324475877113d2 0x2cfc63649a38eda)) (q (w 0x405259fc3cb0832 0x614464876b0642 0x3b3c0c089a3167e 0x27a480981490796) (w 0x1db406488eb0ee2 0x30944f94321971a 0x60407687450642 0xf2c3b889e90292)))) (q (q (q (w 0x3244758b8d2026 0x1ac60d43218eda 0x61419089292006 0x1dc44f481491192) (w 0x32447590130796 0x2fea190cb8d0eda 0x95c44189a386ee 0x2dac37f86730486)) (q (w 0x30965b5900e967f 0x27a45c6876b0642 0x2784802876d0ee2 0xc842e389bf0b82) (w 0x324475877113d2 0x1f9444143218eda 0x306c1ba806b1e4e 0xefc8018b8f077a))) (q (q (w 0xf2c19089290506 0x524464876b2026 0x23ac3b889e9171a 0x2a6a190c76d0192) (w 0xefe1e58ff50512 0xefc6f7876b1849 0x1dc44f481490642 0x1db406488eb1192)) (q (w 0x27844df9005171a 0xefc6f785c10b8e 0x1dc44f481490642 0x2e3406488eb1192) (w 0x403449443218eda 0x2e3447589e90642 0x1dc43b680c90ed6 0x273c24389ca8643))))) (q (q (q (q (w 0x1dac7d98a5b0ed2 0x1dcc46983210e8a 0x1dc4471854f0c9e 0xecc55c43bf8192) (w 0xefc38a86ab0d16 0x234c190876b07da 0xefe064864f0ee6 0x6846978c651005)) (q (w 0x3dcc39f874507da 0x324424988db0d52 0x30d438a86ab17f2 0xc8447283bf11c2) (w 0x238c44388d711ba 0xefe32780c90ee2 0x3eca3f2c6ed0ce5 0x37b434587cd0766))) (q (q (w 0x189438a86ab0fb2 0xc843b5864f077e 0xa441bc83dd11aa 0x1dcc469877111c6) (w 0x2c9446a43bf8192 0xefc1eecc5f0192 0x3fda1dfc2910192 0x1ef43e28fff1caa)) (q (w 0x16344e787690f3e 0x2cbc32781491d6e 0x181447947bd8a9e 0xc843e984b88f8b) (w 0xc846b885229397 0xc843cc83f30cba 0x8546b88b9498bf 0x19743a2837f1486)))) (q (q (q (w 0x34b46394c5f98be 0x31ce62f8c6d8eda 0x31cc3b88ba713c9 0x1d143028a329bdb) (w 0xfb414887451fba 0x39645f04a3398e6 0x37be190849d17c3 0x26943f787eb1dd9)) (q (w 0x8ac10c89cd117e 0xe0407d80f306fe 0x378c5f04f278e8a 0x8ac60a84691372) (w 0xfb47938c9b13d6 0x2f8614883210ee2 0x1dcc5f08ba712e5 0x28cc6f68c73077e))) (q (q (w 0x1dcc6f789609467 0x28cc1df8771130a 0x2f841a8897c97c3 0x262411585bb1306) (w 0x2f7a519cc731466 0x45c083845d139e 0x1e642a78eb70ae6 0xc843ea84b897bf)) (q (w 0x2f862fc8a328973 0x30542348fc7136d 0x12e44f286a50456 0xc843b88be113b2) (w 0x3466044b99466 0x189454585550bfa 0x17c42fe8cee97c3 0x1f1c38d8be10292)))))) (q (q (q (q (q (w 0x1e643ea84b90c4a 0xefc19087730ed6 0x1d7c2e143bf9466 0x1e8400b44b99516) (w 0x272c7e2471b8f3e 0x1e863b887451b36 0xf724e5cca70961 0x3bb21eec2910192)) (q (w 0x27740798c651e96 0x273445f89a513d6 0x17041c0837f0456 0x1e841df874507ba) (w 0x31b41eecc5f07da 0x28cc7f989889467 0x171c4be85c11306 0x1e841df80c911aa))) (q (q (w 0x1e642e143bf87ba 0xefe19087a1077e 0xc841df87991fa9 0x3400b8fee87bb) (w 0x2f240918f750f43 0x3243b588d30836 0xefc3eb87990ee6 0x3272091c3dd0642)) (q (w 0x28ce20d83cb1f6a 0x1e9c3758f6511e5 0x323c2938fe09517 0x259c36d849d1eca) (w 0x25b447983510cca 0x25cc352822b0f8a 0x1dac0918a331516 0x1c7c14887730e82)))) (q (q (q (w 0xc841df87d70f32 0x17043de412387ba 0xefe55c832086a3 0x3c941eec0d717fd) (w 0xf9c21c843b06fe 0x236c47386a30702 0x1dac2a780690a66 0x1e643a0873f0e8a)) (q (w 0x238c44388d711ba 0x48c46688e50ee2 0xc841df83ed07ea 0x2ffc1bf40698192) (w 0x14ce07984390876 0x1cfc3a2838101f6 0x1a4470871f87da 0x235c46e83bf07ea))) (q (q (w 0x1a606488e5110e 0x3240348aad11a9 0x2aea034c3210f32 0x1d0603886b516e2) (w 0xc843b888551241 0x1c7c48f47bd8246 0xc843b5835110ab 0x48c44789151236)) (q (w 0x19541d3876886a3 0x14342468d0d1c7a 0x17042a78bdf164e 0x3fc442a81490f32) (w 0x248c1a887150fa6 0x244c48d8915111e 0x1ef403481230ed6 0xd4619083bf07ea))))) (q (q (q (q (w 0x1d941418a3b148d 0x3adc71e845c90ab 0x26ca519c1490b82 0x8c449f4a3b8d2a) (w 0x303c60a833f148f 0x644f5800708d2 0xa0c19089db1372 0x1c0328f22867f)) (q (w 0x2f261e688b51517 0x114442288510e3d 0xfd419f8bc91516 0xcfe1e683210846) (w 0x28ec19f8a8b122d 0xdd459388551466 0x2e3c1de87650ece 0x108c1a883cd0506))) (q (q (w 0x1dac3de8149077e 0x1e6455680690642 0x1acc36940698642 0xd4648b833f800e) (w 0x142c7f88f550e69 0x1acc3e98e8d1666 0xefe44e87990e2a 0x2d1c285cffd0f95)) (q (w 0x30ac1df89108e3f 0xc843b9876b00d2 0x1d047f140698246 0x3244718321130a) (w 0x1dc409189210506 0xefc20d87c2877f 0x238c49083cd0506 0xc843b880c90ed6)))) (q (q (q (w 0x171425c43bf8246 0x233449081490c4a 0x48c19087710192 0xa0c63c44b980d2) (w 0xc8403484b9077e 0x2cf405643bf8ed6 0x28343e6875f063e 0x1acc3ec85c318f2)) (q (w 0x22742e286250e2a 0xefc61588d31222 0x1dac190812300d2 0x250a034c7730192) (w 0x1bc4291412394fa 0xc860348b770f32 0x249c19083a51649 0x1dbc034898b06f2))) (q (q (w 0x273c56988a2877f 0x1c453d8183022e 0x5242e08eb70942 0x1f047db44b9879a) (w 0x60c025806b00e2 0x2eac1e681491f66 0x262c5bb83ed0e8a 0x23a43b98975077e)) (q (w 0x1dbc3b58ec90192 0x2a444a145c380d2 0x305411887990fa6 0x171c4de84690d46) (w 0x277c19089f10b86 0x2ddc3b583bf0972 0x1dcc4ba80c911d2 0xc860348ec90ede)))))))))) (q (q (q (q (q (w 0x1d841db8ee50519 0x106c7a483cb06ea 0x524190876b16ee 0x25d406488e91d92) (w 0xefe3b780690ee6 0xefc55287d70e3d 0xf2c7a48fb50ec2 0x2ddc3b583210836)) (q (w 0x25d406488e90292 0x1a4764876f0ee6 0x3260098a6080d3 0x162c0e081bb0339) (w 0xf426741c197ba 0x195c6dc4321805e 0x12e63cd8e3e877f 0xdbc32b823d1e99))) (q (q (w 0x3aa2e1c3c50506 0xddc2ab814d179a 0x3ac58a8e9c8e3f 0x2a723a0c557029a) (w 0x1dae0bc874583ce 0xf9a3decf4b1e7d 0x1e4c1af83ed07fa 0xfc30384888f83)) (q (w 0x1f0e0798bfe8913 0x22d23ecc2231649 0x22c242ac103021e 0x1d12506c103021e) (w 0x3ec5ff474582de 0x2f545928a3381e6 0x3c3c0b88f229477 0x1acc3478765077a)))) (q (q (q (w 0x29861e682830f12 0x6e40be802f00ed 0x14cc1c04a8b813a 0x22043c983fd0036) (w 0x243c48d8915111e 0x122c01e8b948a67 0x243a552cc510de2 0x2fa44064aad87da)) (q (w 0x2df42a380fd1a2e 0x256c00d84690ac2 0x1e4c44b894b11f2 0x1aa43038aa507da) (w 0xfb44a74ad38aba 0x18e2569caad15a6 0x11ac2b04b3d83a2 0x11a462a8b7c968f))) (q (q (w 0x23e25e4c22b1757 0x181c5524bcd87da 0x26945ff843897bf 0xff44e388bf139a) (w 0xdfc079822b0f26 0x30561af8be18702 0x10ec05d86351395 0xff468c87b50872)) (q (w 0x256c4a784690f26 0x370c5ef8fdb182a 0x272e2ba855d0cee 0x14ce487835f0a65) (w 0x6c47c82291649 0x3156355868e9857 0x2b4c2998c2b1395 0x16542ae85d102aa))))) (q (q (q (q (w 0xfb41f7892a9397 0x317e303801495a7 0x155c25c80eb031e 0x5243c489cb06ee) (w 0x2824e5c55d0ba2 0x1e4c3d94c658f36 0x1a4c639c70518db 0xfd463287690b06)) (q (w 0x195c1ba82871caa 0x17440a487891396 0x1e2476849cb8aba 0x23e45e68a3098f3) (w 0x40c0878c79191f 0x5244e580ed02ea 0xe124e5c55d0ba2 0x30546cdc22901f6))) (q (q (w 0xd7c3c98a3a982b 0x10ec48d8915111e 0x28ee1f68c150872 0x8646dccf811005) (w 0x30926f1c1d90452 0x1aa45e489f30f12 0x272c4af8929137e 0x272e2ae85d10b2a)) (q (w 0x76410c88931b71 0x2d8468c8bd51a3a 0x1e4c1fe89c7164a 0x10e2612cd9b1b86) (w 0xff459283e505aa 0x3094486835f0f26 0x30946b6890e984b 0x35b65a98944984b)))) (q (q (q (w 0x2f5421c82290f85 0xff44e387c3964a 0x33426cdc35f0f26 0x8a41ee4cd18dd2) (w 0x2c945ea83e70872 0xd7c3c983fd138e 0x36e64e089991166 0x37b64e583ed0c0a)) (q (w 0x17046f7ccf51241 0x272c6f68e3d923e 0x38fe67a89569bdb 0x272c6f689550b82) (w 0x3b2630289e09bdb 0x24f24e5c9cb1bda 0x36e42e08b5319ea 0x38f44944d6d9ada))) (q (w 0x36e448f4d6d9ada 0x391c2558d829b73 0x10cc56f8e970f6e 0x18e4295843703a2) (w 0x12ae3098f190c6e 0x2a926c1c32d0539 0x6f6cc510a1a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(47,9740205143287027277828),(48,193140408490553001469529890820),(52,974901),(57,756688309946753156),(58,900803498022609028),(59,900812294115631236),(67,85771571798148),(69,35893375083005421655375114166913409169),(76,14942214005766452543494),(80,15704809629),(84,270245117720600596),(85,74355727132375418844422291),(86,95668115996806),(100,609136322690525066581593317528),(115,14631002263),(127,207993875130454222513822023684),(133,7859123712404174839860),(142,1144019866924589109),(145,9445858992105339011116),(146,7822162666963474751634),(153,1764762774112797123438590556241924),(157,10256632915856673923090),(158,10256777031044749778962),(159,10256777044239291965458),(168,819742003801809042),(169,982950083301467680192250159110),(201,5903669758649777143948),(202,584363618040370749687284850837),(208,549474892694044703),(222,3579051192003785310228),(224,42207978893596004802721469061015961740),(228,8191210140627843104791),(283,1338767792904755849467804898082820),(302,1026919682631073957),(304,105563585749045),(305,17181745316),(315,10846928735012546469922),(316,10847144907794660253730),(317,10847144912193109418018),(325,819750800968704162),(326,1035923583082487970),(327,1035927981531652258),(333,40877472992095622449657547859660406792),(342,64875347238950),(360,9113493306615820222627),(376,6494037635400023122053),(395,1076457628526428294),(400,8560226109437932511365),(414,97318390186118),(415,74357461126313398867509381),(423,905318643394617489),(424,40878446582428896305222557940843692096),(428,7932955736791659724953),(438,549504032302604307),(462,34088551759894),(466,8486529193584326156325),(475,855785096552431766),(479,9076843046385531412643),(494,91300099497732746570372543641810791140113904180445188),(516,64874877411369),(531,139650863194294),(532,1004372544080232510),(552,89070240825411),(557,887298196832829572),(558,109412279795844),(559,950348591616016516),(560,1022406185653944452),(570,11953868503918762827780),(571,136129065442886797204117845075369622962199),(573,125909249663177),(580,4624914336661580077830680744099973),(581,954875284611965060),(582,1026932878649892996),(583,1026937276696404100),(584,1026937276964839556),(587,179226167279687),(588,179227241021511),(589,179227241136199),(591,14362935495),(592,15436677319),(593,15436792007),(597,1416238893690008196250688762766391711795322886),(604,1108014716453273778),(618,8560302678878136598664),(626,14942340130748496445506),(627,824258248618221716),(628,923326993851793540),(631,9261373532570748764310),(632,125909249466537),(633,986377388634980484),(634,1058434982672908420),(636,128657491853447),(644,140753461944496),(645,5192928283521803664847668568522886),(651,49873687643749365483905065),(656,5571448186699267104838),(657,17114808556),(658,3837386664484639416328),(659,819750801170038951),(664,1513254010118275088),(665,29911037751110723827755915646404624424),(671,1008921229187940496),(685,981902380739747986),(687,3837377677628765667349),(699,292185285143130405016711774231),(700,292185285143130409415026720791),(709,999917878962077846),(712,4538430527368699109414),(723,959372835784401053),(728,9408825884121054503059),(731,3578997148809330630676),(733,14295760960),(734,1153061159361822764),(737,628947897418140033142729547939),(752,1108005919353659590),(753,1153061708849963198),(782,1947346557157528768147616300138502),(783,12913288357382577635358),(791,1008928926708973726),(792,1144037465621479582),(813,1053968771944571042),(838,1071984270166769830),(840,8781690628810659405990),(873,4990047236498757693006849277739141),(880,200118431940652),(882,1917141),(889,99516809453715),(893,923333042709495965),(896,8449626716386507464867),(902,1648378493627318318),(903,1648386740300103726),(909,140204578537635),(910,77380661420849021597499567),(911,628947897159993720094172807315),(912,1144045712696983726),(928,628941247735863363921125736595),(929,6752269531134546804870),(930,609132090343347264607361409177),(949,609132090306431249115688149142),(976,1053962173263577112),(987,69826371108926),(988,3247009800328629886996),(990,1081692321194664008250424543110471812535959558),(992,69823350874138),(993,11145031686499229551403426625787459566172069175302),(994,14295679030),(998,1153061708313116862),(999,2498849),(1004,35737685041193),(1006,1044962114592628775),(1010,8671001163216125796516),(1011,2028404381750012634529708617285636),(1012,14352044320389790793794),(1013,14499438098204019703812),(1014,222849155601905810708910620676),(1015,14647012050793696116740),(1016,14794586003383372529668),(1017,14610172612439680614406),(1018,15089733908562725355524),(1019,15089787958356128956422),(1022,3252489),(1023,3219725),(1024,14351918195407746891782),(1025,14462598659850004201478),(1026,3219733),(1027,14794640053176776130566),(1028,14499618272979467206722),(1029,212949263467218820030055710726),(1031,3252551),(1032,3252501),(1034,4686022498754864070703),(1036,3252503),(1038,3350807),(1039,3219739),(1045,74356870862036485904154771),(1046,3285285),(1049,3252519),(1051,3350823),(1052,1346637318593495086),(1053,11145132046658270196459551353708275680133247008774),(1055,33551602663466231138893870),(1057,12064458881523320717328),(1058,89070240825351),(1060,3252549),(1062,3318087),(1063,3285319),(1064,89070240825423),(1066,7822149156714415562836),(1067,71032730632416633300484259),(1068,14610298737421724516418),(1069,100617461899412),(1070,15053020595190753755202),(1076,53332220174368),(1077,900808995714924616),(1085,774708206148550700),(1088,756693807639068712),(1089,1144003375592931454),(1090,1026909785281298532),(1094,89070912028804),(1105,1035916984536039526),(1107,74357719596934553090203814),(1110,828761848245592197),(1112,963859390498111574),(1114,954852191243370580),(1132,729666712316706840),(1135,959382729979379844),(1148,810737003167514676),(1151,128657491853468),(1163,864780198695960640),(1166,8449568168490229342342),(1177,819744202422255670),(1180,100617461932185),(1190,423386199433338905),(1193,117110270763161),(1202,75868581511854835132178579),(1205,12961311711839042777250506621497425924),(1213,1053962173800874068),(1216,828761848581136517),(1224,531458844581601302),(1225,12064467880474358890500),(1226,1026913084486623269),(1227,1130522268021588116),(1229,549504032503906339),(1231,4501537037571811065906),(1233,9224480046622352793747),(1235,14647012061241271173124),(1237,67103352950441143751065734),(1239,35738154885168),(1241,9408947490659057287334),(1249,127008962683081),(1251,69823350874144),(1253,23203914533627574240937934393640877634570955792449),(1255,109413689352324),(1257,4381473423100591276289134458617989),(1259,1053965472738410592),(1275,123159665344601),(1276,123159665246297),(1277,3468384250457521315862),(1278,3579064714899979952159),(1279,139653681487998),(1280,4058752127206357917737),(1281,8523224525002375504008),(1282,7379512873936181411912),(1283,828761849185280169),(1284,193133457167108237248782532614),(1285,9445602257235738861721),(1286,7895936133009253769302),(1287,9445602261634255102097),(1288,2150158270771006118228631549427716),(1289,144296506903552030783294527340900364894212),(1290,138000857333781),(1291,32989040254996),(1292,9408947483511157735574),(1293,4026966052),(1294,1582191371073917402547305542893572),(1295,1026915284316102803),(1296,17047396478),(1297,3984965149814423920681),(1298,486445391383207977),(1299,4353679326865300561939),(1300,8707655931444088512657),(1301,828761849185149081),(1302,436884902144081945),(1303,8707917141872414662796),(1304,4026966036),(1305,91300099575801688485096865964574980755264649124028422),(1306,1044961022799421613),(1307,887257510808535060),(1308,463904850171019305),(1309,564551437484467110399026118709),(1310,1153027620231028896),(1311,454896551270432813),(1312,8032074386990134681109812731846662),(1313,270245118056177705),(1314,815244452293714068),(1315,8264916019689566937125),(1316,1049448671051579432),(1317,4058752127205888016406),(1318,959366238378950813),(1319,72241767348670681707782182),(1320,126457260343401),(1321,9076798002144061595846),(1322,35667370430758769427669033),(1323,572010484896292896),(1324,117110337872019),(1325,9076770979996407218326),(1326,8707655931444424056965),(1327,17114693825),(1328,69823472861486167660634246),(1329,2150158270771006118235229424582662),(1330,572024230804963383),(1331,1071984268623225001),(1332,8449514108801221181593),(1333,1049449226176331828),(1334,141295700672576),(1335,7859114700806403817619),(1336,567045152502920110435027959940),(1337,954858789118541908),(1338,8560302678878136615048),(1339,833258850064269364),(1340,2449687),(1341,64382716314343088936083592),(1342,140754267447469),(1343,97318120980524),(1344,7121258459103539544200),(1345,828761849185116307),(1346,101167217713299),(1347,3320801259330159706135),(1348,1040457421293019305),(1349,4056954869442127651517530127909012),(1350,47834460618772),(1351,574473094970082794893887996036),(1352,17181917357),(1353,101167217803427),(1354,101167217844387),(1355,4706083584322330994628697533776004),(1356,869292046204256390),(1357,7121271975400382447766),(1358,74355727132375418508853392),(1359,105015240040582),(1360,7010591510957722460310),(1361,74357461333478982599090322),(1362,1040457422232715464),(1363,30240126828564),(1364,5839167508),(1365,574469467638996418572978274436),(1366,810740296265998376),(1367,56631627382820),(1368,9076626847213192241302),(1369,8560320698775009566884),(1370,8523368657784919367830),(1371,2679063),(1372,17114652862),(1373,70126220757662197494259848),(1374,9408668240540568117398),(1375,1153049061915730089),(1376,125909249368228),(1377,101167217877155),(1378,70730204146716229030150216),(1379,99517413482644),(1380,1062977070912282820),(1381,9408812373323179147414),(1382,70126146975197199200444552),(1383,1031425481348817032),(1384,609123930057148854766536884358),(1385,98967589756989),(1386,8560118009301034098824),(1387,1148524020670529670),(1388,7416419876731041898632),(1389,3800358072196287201288),(1390,101167217746067),(1391,572024229395619902),(1392,1148555359034204350),(1393,130305013612608),(1394,1153027618821636249),(1395,7416419876731041923208),(1396,8449437547608159887508),(1397,8597088067438211022912),(1398,8560230603689764896913),(1399,96768634470564),(1400,1062977070777532579),(1401,8523395679382683590806),(1402,7932955736791659724950),(1403,3557064724),(1404,1044961020786090148),(1405,1044961020786090153),(1406,8560320691627378450601),(1407,8707908163813708046537),(1408,70124745022643749386526856),(1409,9076770979992178516051),(1410,16779059373),(1411,8523276310),(1412,8818588603513530818696),(1413,141301472034900),(1414,69825297104947),(1415,571991241563455530),(1416,3837319124235667931153),(1417,4353854988144777797654),(1418,139653010940059),(1419,499958389490360388),(1420,35738288791561),(1421,70126220906306276448059542),(1422,1053962173935091798),(1423,14124386227962115924295612256487645190),(1424,140210792108072183817423701499176711929860),(1425,59380540940324),(1426,4362510372),(1427,8523364151435908800665),(1428,106114751643782),(1429,77078097843478997297979561),(1430,8560248627436069265541),(1431,8449581680390569140357),(1432,129208187396292),(1433,97318121750662),(1434,69822587350213885338714246),(1435,9076811514592278274246),(1436,1108014716520554694),(1437,1153052362263036112),(1438,436900846807556127),(1439,5152341175046194764418373471543422),(1440,609136625549169268745078964393),(1441,1040457422299799716),(1442,70126147164348933305843845),(1443,396363501956308997),(1444,3800484172986323378212),(1445,64874877435911),(1446,1040457422434017446),(1447,74356870835014338048475289),(1448,415961757322706005379592093700),(1449,3557138473),(1450,8560320698774203957381),(1451,328785314464317460),(1452,17248010336),(1453,15704875175),(1454,3800421132488084480041),(1455,8707786537483153735837),(1456,35738289020969),(1457,3837138964855463813125),(1458,3557138468),(1459,9076653869361651851427),(1460,9445795929614049476777),(1461,2056318),(1462,869299194036486193),(1463,382835108740366361),(1464,11073495093),(1465,3247009808025748152345),(1466,8707903660214080315556),(1467,17047535735),(1468,9076626847213796245567),(1469,3579051192005664382998),(1470,454916894383218708),(1471,31435797948646748888268820),(1472,64080189707046046227693714),(1473,7969961829224420925593),(1474,9261238420732495978649),(1475,486445941273698372),(1476,139650863194257),(1477,3984965149813753159748),(1478,17047142519),(1479,968375087236694163),(1480,463906499438460969),(1481,56629211357225),(1482,129757876101284),(1483,1031423832416952468),(1484,74356059173770395689205907),(1485,81919522545746),(1486,47834460266516),(1487,74357461157846844609806505),(1488,64875548565542),(1489,65289927187904617560309896),(1490,122610177499282),(1491,55529699713065),(1492,292766964148150304),(1493,31435797989180795943198756),(1494,4353927054535982620742),(1495,1144031413609341054),(1496,869292046472691846),(1497,35667149065325185036001318),(1498,391847256133091353),(1499,35667149065323534627446819),(1500,48384216293396),(1501,396363500009848852),(1502,486445391383535689),(1503,454893802491289620),(1504,1582191373794443236556237485244420),(1505,67625871384596),(1506,255045572327589054522597621764),(1507,6778429485),(1508,257522057127369080366684348457),(1509,65289853454972069885542548),(1510,6641557529948280332349),(1511,74357129229057803381031049),(1512,31435650374687562276151304),(1513,531454996156563478),(1514,4362510356),(1515,7416374830838089588870),(1516,869294245227561108),(1517,9445602264933327020201),(1518,628947897159993720095179522198),(1519,1040457422232682653),(1520,37885573986075825833279901419593605124),(1521,5571448183400665071686),(1522,108307801612370),(1523,4353710854812276760623),(1524,14351864145614343290884),(1525,4353868500592994476102),(1526,9076870067985174831270),(1527,905324691513983121),(1528,1053965472738484320),(1529,9224389968582155886770),(1530,4990007617582793082264600904409108),(1531,396363500479750164),(1532,140203236565190),(1533,9224480046622352752787),(1534,9076798002144061571095),(1535,11145031676969329415328679643775731340345331466244),(1536,9445602261084029558918),(1537,4353827965997123420182),(1538,67625871384644),(1539,963886881912397913),(1540,129208187396260),(1541,129207985578148),(1542,65289927187904618030112904),(1543,1148522920622030982),(1544,32989040255012),(1545,109962438172777),(1546,564539044887957361836431941673),(1547,1026913077574344741),(1548,463904850170945558),(1549,869299743725060230),(1550,9076798002144061317270),(1551,531458844581601318),(1552,55617339931263982684496008),(1553,81917643235364),(1554,29911118895598676176177613569457135676),(1555,5839167556),(1556,51989713908682455394680964),(1557,6641557529943783841797),(1558,3286111874179291240596150509764612),(1559,463904850171043881),(1560,1026915276597567525),(1561,8560081976655522889765),(1562,123155503587413),(1563,7969714099905612644361),(1564,8523395679932774949014),(1565,752166013118111794),(1566,139650796011665),(1567,1153051262549622895),(1568,237708063293524588112805756934),(1569,193137990638882247014325813254),(1570,8191322758108935512214),(1571,9076838540037124382759),(1572,8781690636508180562086),(1573,7969885235041178214486),(1574,35666890770368059539005509),(1575,9408902454662783312048),(1576,15504023748),(1577,122602056777808),(1578,9076838541688271585446),(1579,2576128491667288936085706539925510),(1580,382838957366747161),(1581,46732801245209),(1582,17046683732),(1583,128657491468435),(1584,1153061708850094270),(1585,8191327264457341984921),(1586,16845660317),(1587,855784546460819582),(1588,112711754424490),(1589,77380661420819881116754054),(1590,69826908110910),(1591,115708966064848249896642402167256806195206),(1592,1062976521021980836),(1593,131400163311678),(1594,3984965149811403948052),(1595,486445941139071012),(1596,1040432681274597526),(1597,8449410519962276364451),(1598,382838957232504857),(1599,3984965149813551734820),(1600,3984951630217771032612),(1601,3837386668332527419400),(1602,31435797948646749224091656),(1603,33249297426088779860983830),(1604,1112518865702125732),(1605,1744450644276205706123557501714436),(1606,10293634499191645536262),(1607,6641557529948280332308),(1608,8781695141208057897161),(1609,4353927054535982620710),(1610,631423775762676315617599103120),(1611,554626153516774707917492453380),(1612,8560329707623531749549),(1613,1026943871617933408),(1614,1148524020201087110),(1615,8523276326),(1616,3726571092053426774024),(1617,70126147164364328548991108),(1618,94568469504061),(1619,3763523139640452431888),(1620,3837170490052855488520),(1621,1582191373794258791633498526580740),(1622,5192928283521803088329183917916185),(1623,35738289086496),(1624,138002400739352),(1625,314460346467187013344116736004),(1626,609138438938069845619039060134),(1627,1053962173263740972),(1628,2150098839976533167854894152990724),(1629,2251510887994791519974630409420804),(1630,999917878961684551),(1631,30528623955072464741277704),(1632,609137229680181815514833797252),(1633,77378373727311667429376134),(1634,274854729019061305799199555590),(1635,21103888009982114734779485821702635526),(1636,1053962173263904832),(1637,1053962173263806516),(1638,48384216039443),(1639,130307833151588),(1640,15906586668),(1641,463895503181217827),(1642,3579064689608527872017),(1643,2576128492272046993798200480104454),(1644,30528623955072462795079700),(1645,4353895527687310065702),(1646,463926291654434857),(1647,252563344724350988826827685894),(1648,2576128492272047016320048250077190),(1649,463926292661215268),(1650,680091924392255496),(1651,101167352160420),(1652,69825498636350),(1653,1035932928931324066),(1654,47152018080079915230937104),(1655,1053962173263822902),(1656,1008892082800304153),(1657,40877493286893997108255926470918217736),(1658,69825498636353),(1659,262470492148165809933201719312),(1660,119688341966159519812812806),(1661,40878466961410817424006821977403351122),(1662,48380189507591),(1663,334869421927225035357501515223408325107720),(1664,9445602261084834889862),(1665,40878588658345829868817308748528033828),(1666,69826907463703),(1667,50033685340180),(1668,17181769957),(1669,38385682439273085002948645),(1670,1053962173263708200),(1671,572024230804963393),(1672,46733606690841),(1673,828761848849531013),(1674,9076843046387409870887),(1675,302093036734689096261987229717),(1676,69826908004383),(1677,100063746375747),(1678,69827176611919),(1679,235228555994759613458237407236),(1680,572024230804463647),(1681,14623232151582935023886520296476295172),(1682,1744450650320982405170890815881220),(1683,688333048816540419273290604562),(1684,3505277726508231893012),(1685,292768063391211537),(1686,17248010304),(1687,35738154819625),(1688,17247764559),(1689,35738154696735),(1690,35738154688537),(1691,48384216424468),(1692,172883050090956037222796190724051727155206),(1693,6166110030382789580446917625937936),(1694,10883876259756947587076),(1695,1360506088001651258648640794274103311535751172),(1696,75566940325728392431321220),(1697,3246811622151467204613),(1698,396363501889232916),(1699,815240603533221912),(1700,7084364968207005712532),(1701,106115154485396),(1702,48380659310599),(1703,4353900032386247475235),(1704,4686022498752112500783),(1705,69823350808617),(1706,8264956587270854148140),(1707,815240603533221972),(1708,468400752277372933),(1709,869290396399935622),(1710,3246910701343672049684),(1711,106115154485412),(1712,486445941138989091),(1713,7951019038277249810684646955024390),(1714,100067638698036),(1715,436884902009765913),(1716,46733271146521),(1717,138002400968756),(1718,42207390574957225420913081610895065141),(1719,15906078820),(1720,15905620012),(1721,51682885672982),(1722,130304208306228),(1723,3837125451857222836232),(1724,1062975421308764229),(1725,572010483352510489),(1726,571993586896374400416123781254),(1727,64874877280281),(1728,571991241563496474),(1729,3837215526049129218084),(1730,110016271452576415123808300),(1731,468400752277348360),(1732,59243748473242993885773957),(1733,8707894651364618567812),(1734,1062975419295498403),(1735,980472087565787576298069237766),(1736,19607695129203419520865495694713159684),(1737,3837170491702391414819),(1738,65965048824849939653355528919397318662),(1739,2393517471826589296975702453780484),(1740,35737148137504),(1741,21103462037290476861639176661428936710),(1742,144294679174493007316924108101138809782288),(1743,1062976521022021796),(1744,100063477383175),(1745,69217718603029749550202924),(1746,5906276419),(1747,819754649997312054),(1748,6510280783),(1749,1008905833206161504),(1750,292766963879583761),(1751,4686022498755132506159),(1752,99516809502868),(1753,14905257468874591666192),(1754,4686022464116690862106),(1755,572024230805094455),(1756,524937356227334941052498313269),(1757,12961311729172319095035640455412973574),(1758,572024226576678938),(1759,31435797948646747076198405),(1760,12953501750),(1761,571992890830872617),(1762,2109588495269298967992738181750792),(1763,1031448572636536996),(1764,207996898847158477818741964804),(1765,2048768509300306193827614299308036),(1766,1153061708850094302),(1767,292185285143085369019565654038),(1768,499956736397221924),(1769,4501537032622934736915),(1770,129208120172745),(1771,172883050740102098074403659647592524513352),(1772,53332219781143),(1773,481942341511651369),(1774,396363501016350739),(1775,1044962122512375981),(1776,1035927430970384486),(1777,8861335024816300333593907162937194079529780551686),(1778,1012664271464551554390421651462),(1779,9224480046622621212819),(1780,69825498636343),(1781,4501537039771236974642),(1782,127008962674888),(1783,7895963138110584791080),(1784,6789221573774105788470),(1785,6789217065226541760556),(1786,69217681669002059599462444),(1787,1076460377775333538),(1788,1153027619828375712),(1789,572024230268117079),(1790,42540468498610612043376402009982492742),(1791,572024229194113079),(1792,3837386668332997222408),(1793,3800484178484351311913),(1794,14499438109751106387972),(1795,887309743919513732),(1796,9076622342513851834518),(1797,572022031244574771),(1798,1315893708236805254329856215789287278739849222),(1799,571992890495377430),(1800,12064648055249806393410),(1801,38387305919409498479984711),(1802,9076626847213795401767),(1803,454892702778163205),(1804,215510050996295),(1805,212947450041573385342862540804),(1806,160627567726412864958653021312499385942020),(1807,436884902144081951),(1808,436884902009823263),(1809,65289927305007552445276183),(1810,9076838541686392299686),(1811,8671001134076987064454),(1812,5152341173534668555019712390946966),(1813,3726625139097782788121),(1814,17181802731),(1815,17181802707),(1816,436884902143983641),(1817,572010484896292944),(1818,584377824689863854081204355237),(1819,26598175997108993214586900),(1820,7969952822025367265413),(1821,572022031244836955),(1823,7896017181306113237044),(1824,1144037465621422271),(1825,999917878962077719),(1826,31435797948644000713482310),(1827,2576170576490284032236265043787782),(1828,4686004471159463534630),(1829,4353854988144777797702),(1830,633883637574137179581516587142),(1831,609131789255712101706524459157),(1832,9445804952208547651729),(1833,99517748903973),(1834,1040435979809480854),(1835,65289853454972069885542553),(1836,8375794705194437501081),(1837,4353931559784541732914),(1838,345767762934076717123223858089625344426134),(1839,10256632915856673923093),(1840,6161744005855139651654),(1841,21103644591356310488466182758950109190),(1842,15436783718),(1843,1044961020786090021),(1844,3984965149811873849380),(1845,106179065827373837923690248959914928029700),(1846,2150175607069896720337866078683142),(1847,6789090952341407989793),(1848,436884902009741329),(1849,436884902009708561),(1850,144295842289536806560234485352461299482630),(1851,35665710034617308832768041),(1852,571992890495377446),(1853,118780098020886115820675078),(1854,99515734843429),(1855,35667112104275346490728470),(1856,1582191373794627758048966672064521),(1857,1582191373794258791636246970105860),(1858,35667112131297494144983062),(1859,35667112131297494145056841),(1860,292185285143112391168226803750),(1861,436900846807162889),(1862,1153061709118496927),(1863,9408668240540568248489),(1864,9445795925764081000559),(1865,58337681387912967446831238),(1866,4538430518571532214294),(1867,4685909892270431715390),(1868,1108014716520554662),(1869,8560158544446459527332),(1870,999917328065290387),(1871,127008962420909),(1872,982954919004746136508650536964),(1873,3837377668281373466660),(1874,1044958822568140969),(1875,454917992216961065),(1876,4353900032388126613551),(1877,9445881489759491326086),(1878,7969822189595405746312),(1879,8523220017553987543176),(1880,65288746528717261757423752),(1881,1067479020399337635),(1882,9445881521098995540151),(1883,968391031162069145),(1884,64382716314359581811826824),(1885,32644834507274265884655636),(1886,77077212341178725563400278),(1887,106115020038291),(1888,125906430894243),(1889,140203102052525),(1890,17614096554156082120668578286408024070),(1891,8338788606713825362083),(1892,139648513851476),(1893,8265105231901643972648),(1894,1035923583082487941),(1895,7969822190145161576581),(1897,1108014716453175462),(1898,74357719596934553291792550),(1899,1153052362330144913),(1900,70125113957525223174865041),(1901,70125113957525223174865049),(1902,7896071203610115440665),(1903,1144045712898310318),(1904,130306759041187),(1905,7084364974254185283648),(1906,1148555360443310255),(1907,486445391383437348),(1908,15053110669932885622814),(1909,1026915284315185189),(1911,1026920231715643492),(1912,9371761233896812986494),(1913,70126146975193350909526149),(1914,8449514110450958409861),(1915,572024229798092847),(1916,74357461130824696754151574),(1917,8449545644995675234437),(1918,70124486732196270763475077),(1919,8560118007651766509701),(1920,8560118009301034123397),(1921,8191322751510859112615),(1922,1107986675685277831),(1923,68916741670855888258367620),(1924,7785341243557791547526),(1925,628947897159989213746773057686),(1926,74356870952116175569674390),(1927,9076626847213796245663),(1928,130857454854279),(1929,31435650374687562141933576),(1930,4353895527688249614374),(1931,436897547735801873),(1932,436897547266039825),(1933,869294245831483545),(1934,9076870068535265927331),(1935,1144042962843959422),(1936,9076798002144061472947),(1937,69822255308815611099938950),(1940,70126146885079021728210964),(1941,7268485587786690797638),(1942,140754267496621),(1943,8449581680390569533588),(1944,941344691298836612),(1945,900812295256481924),(1946,6789217068525546537093),(1947,6789217068525546578053),(1948,7969822186296669437973),(1949,9371720677853955072053),(1950,1035923583283822759),(1951,980477830443131667243044421638),(1952,980477830443131674940632449030),(1953,1112518866104737967),(1954,463901001746030614),(1955,4685936917165052977193),(1956,74356059205296692592320662),(1957,119988322805682997972582406),(1959,9371972910221762240575),(1960,1744480360882367976155257424183302),(1961,17181917419),(1963,1058471821681655972),(1964,3246771085906261729288),(1965,743154968391180329),(1966,819750800968704165),(1967,13540261456164526620678),(1968,3579064689608527888401),(1969,572024230804963375),(1970,128655075549238),(1971,454896551270391828),(1972,116004383006740),(1973,48384216080403),(1974,31435797948646747076239365),(1975,396363501956145177),(1976,38387195193896963911598121),(1977,31435650374687562276347921),(1978,17181917389),(1979,828762947891413055),(1980,828762946816958503),(1981,391847256133115929),(1982,12961311734122568021084137928221917188),(1983,6612323053149803382191377652981777),(1984,973047470382525619916536594436),(1985,54429986775078),(1986,35666558697448435058401305),(1987,1026937274548166740),(1988,14610253670086147768336),(1989,828761848245624985),(1990,1026919682362122292),(1991,106115020169379),(1992,105007723020320),(1993,531454995149824019),(1994,3837377660033761067016),(1995,486445391383273517),(1996,3246910701343672049672),(1997,1067465273147490344),(1998,55529699713069),(1999,69825901027369),(2000,1582206226354241226135316910358532),(2001,83017289097254),(2002,90716957892709),(2003,1153058956982681644),(2004,100617462030500),(2005,8744711566221127163988),(2006,17047494782),(2007,17046683744),(2008,14227865684),(2010,104465954168967),(2012,1108004270019068039),(2013,17181917413),(2014,122602056777760),(2015,15504023621),(2016,15034130528),(2017,1053968771273293926),(2020,15436882022),(2021,17047445630),(2022,17248821374),(2023,1148544911861424294),(2024,8634058123378244501636),(2025,1053968221517553861),(2027,101553347939365898913644560),(2028,579421832369809290518511001762),(2029,125357748199465),(2031,954868679756455989),(2032,9408947492308324499622),(2034,8560118005452541141029),(2035,4766589109642071602924424840478726),(2036,1053967671761666148),(2037,207993875130467734962172903428),(2038,6420192104062886551686),(2042,869290396399902854),(2044,8707894651364685750405),(2045,9445795942808658911377),(2048,9408668240540568117401),(2049,8523251546599669833878),(2051,4990047236500454856520821634154630),(2052,23204081798745632893491867720311469444484234920070),(2053,9371770246592350683262),(2056,292763116193030185),(2059,9371972879433087754281),(2060,1143998427992055934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481204,get4 s2481204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc67c832b087d 0x222c47e8d9a9c7b 0xfb448588ed11ee 0x3b4667a89029b37) (w 0x242c1f68db90b82 0x272e4e588f11b36 0x158a776c6c3107d 0x150c0e88f259cbe)) (q (w 0x126427e8e109e4f 0x309c31b878f0f22 0x38463098adf1d2e 0x1140248c03116d) (w 0x115474b899c9e9b 0x24dc66f8e969eab 0x370c21c832d127a 0x337a7d9c1d903a2))) (q (q (w 0x184c7254cdf8a36 0x2c940a98bd49f6f 0x3edc4e2899d0fe6 0x3d340e881d919be) (w 0x129433b8dc3138e 0xe020a9c5950b8e 0x3f1672f813b01ba 0x3f1270fc4071c3d)) (q (w 0x3edc6b98499156e 0x5540a989210c26 0x171c2528677072e 0x17346dc85951c3e) (w 0x34bc6378bd482a7 0x231c0e881d9164a 0x2ade4f089d5135a 0x2c945ea83fb18dd)))) (q (q (q (w 0x110421d83330656 0x275449489e1156e 0xfb40a988c7135a 0x18e20a9c9cb0b9a) (w 0x1264429881d1e4e 0x25543098fb71ae6 0x17340a9895f12ae 0x5544e584a50b8e)) (q (w 0x54e33b8595072e 0x20d24e5c3ed12b1 0x9ee13d849b109a 0x213621c80bb1881) (w 0x1e4c1fe89c70342 0x22ec4e4815506be 0xfb44f789231b86 0x54e0a98ab792b2))) (q (q (w 0x3d8c31a8f2b18a1 0x20a440788070936 0x1e4c68c81db104e 0x15742e885750cee) (w 0x227c4bf8bc91312 0x261c4be86a9131a 0x9ec15048298b2a 0x2ec02d8f731b0e)) (q (w 0x15d43548829011e 0x19dc1cb85d112fa 0x9ee2ae89870b2a 0x68c429881d1e49) (w 0x150c7db8d730932 0x12942e389850c26 0x19dc1cb815504f6 0x9ee4c3898d0b2a))))) (q (q (q (q (w 0x2e52414c64f18a9 0x1e4c20787b31eb6 0x1b843d786cc98ab 0x18e431f83eb19c2) (w 0x80c3a985450316 0x1fbc69d879303fe 0x1aa41c180f301f6 0x28da101cb5306be)) (q (w 0xdf47a586730a8e 0x207c4208203042a 0x1fcc401809910ea 0x24bc37f8c550fee) (w 0x2624327827b16a6 0x25e444f897f1792 0x25f43548949131a 0x54c2ca89871226))) (q (q (w 0x261c68c898c8407 0x3efc25b46e182a6 0x1b84101805b0a5e 0x25f43548bc91312) (w 0x252448989870b2a 0x295c4c2420382a6 0x165413d82030b8e 0x261c4c689131292)) (q (w 0x193c349420382a6 0xa8411582651312 0x9ee05d805b0546 0x1c1413d8d191885) (w 0x5543c98dfb1ec6 0x184c44f897f0f12 0x18e44c3898d130a 0x26144be86130d52)))) (q (q (q (w 0x260c2e085cd093e 0x244c4a485950406 0x80e0a98987131a 0x31544298f7f0fe5) (w 0x86437f8f4b0fea 0xdfc49780f301f6 0xd7c68c8b530702 0x2f242e889890aea)) (q (w 0x25fc33b84a50d52 0x15742ca889f12f2 0x80c4c689131292 0x18e213dc153130e) (w 0x214c40e8fc50346 0x184c7db8d730932 0x9ec4be85c7130a 0x165433b839702aa))) (q (q (w 0x54c4c3898d1292 0x3547a5427b8406 0x209c1c0837f0afa 0x3d8c0ed874b0e92) (w 0x35c4638408f811e 0x8ac11184631312 0x14bc15184b7042a 0x310a0edc0bb00b6)) (q (w 0x3a54690408f811e 0x25fc0ed808f0346 0x1aa4309889f12f2 0x26144be86130c72) (w 0x9ec4c185c10b9a 0x244c4a4859502aa 0x80c0a98987131a 0xc943598b40811f)))))) (q (q (q (q (q (w 0x400c1de83f50872 0xf3414187890292 0x10e41ad8b7882a7 0xaec10a832506fe) (w 0x1e2403886b51576 0x3faa0edc3cd0506 0xf9c1108203804e 0x1e4c1fe8b2517aa)) (q (w 0x22dc4ce89e506be 0xee43b288a684f7 0x2b7c3d883f50e0a 0x1b8630982830f12) (w 0x15747128cf504f5 0x5540a985d1093e 0x9ee0ed82830f12 0x54c40fc49f14c1))) (q (q (w 0xfb40ed827b1192 0xcfc47c4153811e 0x1e240a48b8f18f2 0x23e213dc3cd0506) (w 0x9ec71f433f821e 0x54e047815312be 0x10ec08780651cdd 0x400c63c83f50032)) (q (w 0xf341418149171e 0x23c4e581db103e 0x24140a98959117a 0x31e41a8415382a6) (w 0xa0c3c48149171e 0x1e4c370427b879a 0xf3413d8351930a 0x54c4c3898d011e)))) (q (q (q (w 0x28aa0a9c939011f 0x94c49e427b86de 0x207e0958d728dc3 0x209e10a8d831289) (w 0x21d608281151119 0x216a4e5c16b10b5 0x23c1e38c7910ea 0x184c6b9415382a6)) (q (w 0x29864808903146f 0x23e04789cb02a5 0x245a0a9c2530031 0x245a4e5c105022a) (w 0x229a5bcc24504b2 0x315623088a78646 0x1e9c33687270db1 0xcb421c47278dd6))) (q (q (w 0x672638c3f318df 0x23e269dc193037e 0x29c1464d87964a 0x3a5669d81930782) (w 0x3c9610a80351b0d 0x2b4c6128d6d12a9 0x1ef2612c5c10b2a 0x271c0798dc31c3e)) (q (w 0x214442288b51b0e 0x23e46478bcd08a2 0x1e2c74a8c250106 0x1d040bc81750b82) (w 0x5d404785c70942 0x35b619e82fa8f7b 0x361e4788d9b1201 0x1b623dec5c10f7a))))) (q (q (q (q (w 0x82417780a118e6 0x1bfc6c64209841a 0xbcc36880a0841b 0xbbe18d83151d8e) (w 0x164c050876310ad 0x824177842b038e 0xfd41d48d3b18ca 0x1b62104c7410f16)) (q (w 0x1e9c17980a10e56 0xbbe3b485551dc2 0xf04103820f0422 0x30943c58c650412) (w 0x23c2e384a10413 0x361c3de817902ea 0x2ab4299420f8b82 0x5d404784a10e82))) (q (q (w 0x1704107891f0b8e 0x128410788ed0412 0x5e40ba808f0b8e 0x2f8437c8d8a8413) (w 0x220445a8bcd1856 0x674792808311f2 0x164c6128d87162a 0xd6c3b3837706ea)) (q (w 0x5d40bc82090eca 0x171c25085c10f16 0x1d7c1774209811e 0x309421581c70b26) (w 0x81c79e85c70942 0xeec18f828d0422 0x1e2c10483bd011e 0x1ed2107c5c11b0e)))) (q (q (q (w 0x182c1fa85338f26 0x29c2fb86308e57 0x361c39583b7051a 0x83c3b383750b26) (w 0x17042e384a10412 0x19ba104c08f0f16 0x33e2107c6f10d6e 0x18e472f81d91032)) (q (w 0x101c3098aa91ae6 0x1bdc665472b9b52 0x2ab60258bd68f7b 0x201c2b1881b1cbd) (w 0x2f5477b8de297af 0x1e4c5928d19138e 0x22dc4e289d913ce 0x7645eb4be192ae))) (q (q (w 0x33d45f04bd783a2 0x30ae0478595184b 0x319630282091bde 0x1edc3858bd70c71) (w 0x2f5e28d85430c26 0x31ce02280490b01 0x24246cdc49511f5 0x31941048ed09bc7)) (q (w 0x3d2c0e88f3e8413 0x2c94697843b01e6 0x27544d683ed17aa 0x29043f94c65918e) (w 0xfec1fc80f31e96 0x31941f68bd5164a 0x24a44d6860513c2 0x8244af88c713aa))))))) (q (q (q (q (q (q (w 0x10e2104c2091216 0x68462083fd0176 0xd7c1f689c71a5e 0x2d462041a18f26) (w 0x27240aa81a09483 0x2ada632c9231176 0x28dc49e42098412 0x5243028c2a9e4b)) (q (w 0x8240a48def0412 0xa141658c7a9857 0x8ac44180ad13e6 0x2c94041807f042a) (w 0x20c8054f278326 0x2d4c4a281931e4e 0x134615895f1252 0x5bc0b581450282))) (q (q (w 0x524768816f8412 0x2adc0b7890b0412 0x244c5a9894882df 0x90c1768e948413) (w 0x118c07686730e4e 0x15042ab85610ac6 0x1e2c2ca876b0ed2 0x1dae32886ff0292)) (q (w 0x43c04181df0339 0x164c48b8b150c62 0x1dac3b3837706ea 0x1e2c2fb86071992) (w 0x12842e089830292 0x181c664476b8b8e 0x24bc3b5879b0f3a 0x25f45e489890412)))) (q (q (q (w 0x16542e085c71306 0x8264c389131292 0xd7c6fd86790ea5 0x262c2a18fb70f26) (w 0x260a3b5c987131a 0x26143b58ab78c0a 0x23c4c5869f0412 0x5bc48989490b2a)) (q (w 0x391a0b7c16f11ea 0x1edc0e8852b0e16 0x3c6431c86370f6a 0x2c9451984388413) (w 0x15ea519cbd5138e 0x115422b899d0c26 0x30ae2198638962b 0x348474ac0bd1885))) (q (q (w 0x3c9e7b186390c6e 0x275a795c12b1625 0x3cfe7ba86e90bee 0xc7c14682070719) (w 0xdbc0a48e090776 0x3d6e49c8903078e 0x24e47ad878b1205 0x2f5c1038f769eb7)) (q (w 0x41408a8909111a 0xe5c0aa838f071a 0x4ac49c83c706de 0x184c7db8f4d1ae6) (w 0x23c2ca8f5b0aea 0x24e44814f5b82de 0x3dfe2e089009eef 0x3d6c49c89531201))))) (q (q (q (q (w 0x24e4476495382de 0x3f1e49c89049eb7 0x38224a9c95302de 0x24e447a4ceb99d6) (w 0x254e4a9816f1fab 0x5bc7eec9391215 0x3c34056416f92a6 0x5f4032806b08be)) (q (w 0x1d143a0827d063e 0xf3478283bb077a 0x343a3a2c1490f16 0x3c3630589538f26) (w 0x1d147f1c7670b26 0x17440a4878b0942 0x9f46474feb8aba 0x323a7f7c78b077a))) (q (q (w 0x40c0878fef06ea 0xf347f58fef81da 0x3fae2ae85d10292 0x1940be81b90855) (w 0x12843a08feb111a 0xef418f827d011e 0x17440a4878b0776 0x3fc60b783cd0aba)) (q (w 0x3fce3a387ab0cfd 0x1ecc77b870719ad 0x3ff6737843a9fef 0x3ffe1f6806507fa) (w 0xddc1ba88f1111a 0x17440a483cd1fe2 0x23c0b78feb0aba 0x1d2421485929fe3)))) (q (q (q (w 0x2f5447850058a82 0x3fc4806c0ed2017 0x3fae047816f1fd6 0x1d0e7da8743076d) (w 0x28ca7f8c0ed1cdd 0x1e4c1fe835f07da 0x254c28e861312ae 0x3fac2e38b151e9a)) (q (w 0xddc3a04a338b2a 0x3fae08787448e83 0x5f27f6c1df1fd9 0x271a807c06b03ce) (w 0x40560be90138396 0x2ac43b388550e89 0xf343c585c10b26 0x271c1ee843890ab))) (q (q (w 0xd7c1fe879307ce 0xdfc1eec02707da 0x406e1af83ed0702 0x255c80ec8b7133a) (w 0x28cc0b78855203f 0x1474305808f0942 0x240a42ac9530c26 0x254c42a86131efe)) (q (w 0x33d44ec48559466 0x21542e385cd1eff 0x184c80f48559466 0x524519c9530a3a) (w 0x77c056485590aa 0x4086807817d203f 0x23d4811c065021e 0xeec1408377122e)))))) (q (q (q (q (q (w 0x14cc1fa8fb5076e 0x5bc1e6878b1562 0x245c0819020a04b 0xedc14088a12046) (w 0x1c467483f51542 0x157481289850ba2 0x408642a816f079a 0xfd41db82651d11)) (q (w 0x25f434e849519d2 0x260c2e085cd130a 0x5bc1e685952042 0x408642a808f1316) (w 0x1d343da8f790d01 0x23d27bcc57b0e92 0x2612810c8552042 0x3a144be50259ae6))) (q (q (w 0x261481289830b9a 0x1654810812b0292 0x3a1642a808f1316 0x1d9c22f8feb11e9) (w 0x2ac425085931d3a 0x26143c581490b8e 0x2284742860b0c26 0x5bc1e6808f10aa)) (q (w 0xdbc088874490ab 0x216c54a88748e8b 0x3a161e6827b079a 0x3fae1e6827b1205) (w 0x215642a8e8502dd 0x3a1611e824d1161 0x93445a5021872a 0x28dc1ca9025847a)))) (q (q (q (w 0x9ea813c3cd2042 0x44447a427b879a 0x1d047ff8018a053 0x3ffe1e6878b1562) (w 0x2f52815c1030031 0x12847ff902d81da 0x7f41014fff8b8e 0x2c941f38bd507ca)) (q (w 0x1e4c1fe835f07da 0x157445d89a102aa 0x1fac41882768407 0x1ebc73083b6a05f) (w 0x80c2e84e6187ea 0x407e807901ea063 0xf3481880712029 0x40ae087902aa02b))) (q (q (w 0x3ffe7ff902d2029 0x2ccc80acb710565 0x15fc3a6868104ca 0x22f44dc869d092a) (w 0x278c4c389590b2a 0x40ce5998ef4a063 0x10e405d83291881 0x2ccc15950358876)) (q (w 0x271c77b884ca06f 0x5543c983fd07da 0x186c4c388bb1392 0x40c42e689db1ae6) (w 0x5240a2817113c6 0xf344ac8fff0256 0x261c04789ed02de 0x45400c484d90aa))))) (q (q (q (q (w 0x8f41268018938f 0x213413d89049fff 0xaca426c85502de 0xce412488558502) (w 0x40c600380652046 0x40e61e68bcd15a6 0x1d0a81dc3ed11e1 0x5f405381cb1f22)) (q (w 0x220c81c80652046 0x2ac44648741201e 0x3fbc1e6878b0292 0x3e460a483cd1216) (w 0x12847c887451215 0xfd465747458b8e 0x72c0ef8caf8e86 0x3e461e6900f02fa))) (q (q (w 0xec4190853b15a1 0x2ccc15d82bd0766 0x1af40a28071079a 0xce42154fef9192) (w 0x9f41e6823b0566 0x10e41928ad8a073 0xfd481c894507e6 0xf347f7888316ce)) (q (w 0x1c47c881450282 0x2ccc15d4ad9931a 0x2b27f7c8c90d7a 0x8ec1598339068e) (w 0x2b641da8feea073 0x26341e68f91028a 0x1744485902d00e2 0x5bc3a284a30aba)))) (q (q (q (w 0xed6426898d011e 0x2f1407f81fb0d01 0x152c06a857e95b3 0x13f40158ad91fdf) (w 0x12cc25a8b2517aa 0x231c0aa8f9100a6 0x242c24a89d5135a 0x2b6624a8beb0d3a)) (q (w 0x8541248f3b06fd 0x40f646490369e77 0x220c1f990391289 0x40f410a8f3b06fe) (w 0x1d443a6868104ca 0x5040a281710afe 0x1a7446483cd0256 0x27842e689bf092a))) (q (q (w 0x2b620b8c59513ea 0x17344df8171175e 0x27d42ca83b513c2 0x23c0b7874513d2) (w 0x23e426898d13de 0x23c4af827b1215 0x1da047c16f109a 0x39040bf83c11d9a)) (q (w 0x1d9c053809d03be 0x12845c18bdd0b16 0x2ea20b7c1490f16 0x404c0bf417187e6) (w 0x2f5213dc08f0292 0x115402483b587ba 0x343a1eecb250a36 0x1d1634a86810e8e)))))))) (q (q (q (q (q (q (q (w 0x39041e0826507ba 0x2e0c2c587670c16 0x1e2c0a4827b098e 0x2136047867702de) (w 0x1cda56ccbe50ce1 0x81c1e04baf8df2 0x162c3b3845f1c82 0x3b360a4878b1706)) (q (w 0x2f3c79dc5df0c61 0xa141e08ec70ec6 0x2f7455689cf08ba 0x2dc43c5871f0292) (w 0x19dc0b7827b00ce 0x3bac5924bcf811e 0x33040428d3aa07b 0x2b6481e8085859a))) (q (q (w 0x1d8c2a0845f0426 0xe9c1d481c70b1a 0x3baa1d3c04b0f16 0x150456c8b2505de) (w 0xbbe3c58b83170a 0x22fc4d289cd0769 0x191434b8680876b 0x12f43388b25076a)) (q (w 0xa3479e821105de 0x23c0b783c104ca 0x19dc3c58149014e 0x1d9c4e78b8285df) (w 0x5241d382ee939b 0x5dc5b8878b0e3e 0x9ec03389cd179e 0xf74047867702de)))) (q (q (q (w 0x15746c34177909a 0x5de1e3817704f7 0x1b8a177c60f0c71 0x11bc1d3c7e910de) (w 0x2abc59182d307bb 0x2b4a12ec21504ba 0x2a7c18d843b15de 0x1632426c1cb07ea)) (q (w 0x2a7e3c587671e1a 0xf044958323175d 0xa8c1328325065a 0x131c55684c1053e) (w 0x972577c3c700a6 0x1adc322867d0e0e 0x1a7c4a8894b14d6 0x18fa12ec493121e))) (q (q (w 0xc9437c87370a52 0x1ecc21f892b0e0a 0x9743c983fd1aa6 0x2bbc0bf81cb05de) (w 0x19dc0b78a9f042a 0x243c34f878b17ba 0x9761e3808f0292 0xc8c39d87a50e6d)) (q (w 0x23e414283c1062a 0x131c55684c100ce 0x2d544ad4aef82fe 0x1174321864514d6) (w 0xf0413282850d02 0x2bbc0f380ad109a 0x2f74249805104ba 0x243c34f878b0e3e))))) (q (q (q (q (w 0x5bc1e38149153e 0x1d1212ec08f0cee 0xa84199832b1016 0x182c72083c104ca) (w 0x1e2c2638b830b16 0xa1602984a50292 0x1a04199832b1015 0x256c13286450542)) (q (w 0x15047208ad90782 0x2e0c72c858b1d9a 0x14c2528951112e 0x1c7c0a4817f00ce) (w 0x335a263c3c70f16 0x1ed4557870708de 0x90c3c9895b0f66 0xccc19683f51256))) (q (q (w 0xa7c15183c104da 0x252c44b8215040e 0x21410947458d3e 0x16346a987631256) (w 0x2a7c3c583a9038e 0x1bd44ad408591f2 0x191438287371256 0x1a043418325065a)) (q (w 0x2141e082650542 0x131c24984c10e8a 0x14c03388f9050a 0x28c0cf81df02fe) (w 0x1c7c33b816f04ba 0x1a7c4a888970f16 0x5240bb8a9f121e 0x5dc478808f078e)))) (q (q (q (w 0x2f844904085878e 0xf1c2ae8677010a 0x205c13487ea810b 0x31cc3958bd682ef) (w 0x84e7db86131ae6 0x10ea042ccf50109 0x9761f6835f0f86 0x3c9a042c5ab0109)) (q (w 0xa162d5889f12fe 0x181c1078e271991 0x15543a986451312 0x182c2c687630a82) (w 0x1e2c49788a1050a 0x1e2c38f816f050b 0x23c0aa876b130a 0xd7c47a85ab0cee))) (q (q (w 0x244c4a4879316a6 0x26121d4c085078e 0xea40958149146e 0x3da42c64085810a) (w 0x255c305878b0753 0x1e4c1fe8cf50f6a 0xf1c04785ab205a 0x1306042816901da)) (q (w 0x245c37f86531b15 0x8ac08781031312 0x24bc1c188f5042a 0x25244898b5306be) (w 0x157404280ed0982 0x72c61b4085878e 0x88c0b8829b0983 0x1304151429b865a)))))) (q (q (q (q (q (w 0xcb411181710983 0x1bd63728900898f 0x36e2395c11311e1 0x6ec0bf47459fbe) (w 0x15cc2ef84bd0c62 0x296c2a784a10b1a 0x181476887c38f16 0x21433b808f0e8a)) (q (w 0x21363028ed09017 0x202c0a48ad98e8a 0x5243e1480b810a 0x255467a89570f87) (w 0xf1c33b808f1016 0x1cac4aa480b810a 0x2141e3880b205a 0x202e2808dc88e57))) (q (q (w 0x260a577c6130af9 0x1cac0428b858b76 0x1cae1308a30810b 0x60c0c080c71539) (w 0x273a5d7c78b0292 0x2ebc0c189cf80ce 0x1e2c0a4816f1c52 0x37bc1098be0979f)) (q (w 0x5542d5827b179e 0xde433b808f072e 0x255a109c0850e8a 0x23c67a8d87179e) (w 0x2ebc768427b8cee 0x9ec1b78bcf9272 0x84e0428213011e 0x19c2054c3f30151)))) (q (q (q (w 0x614535895b097a 0x10ac34081df0c8a 0x99410882070d3e 0xeec1de890f063e) (w 0x40c22e89cd205a 0x5243c58d87021e 0x9ee33b84a10926 0x23b45f0cd5311dd)) (q (w 0x41408a845d1586 0x1e2c714827b1272 0x37ba13dc08f0292 0x3b42612c677184a) (w 0x27dc6128c379272 0x84e109808504f6 0x9ee23f86b70995 0x1f0c61b8ad91c7d))) (q (q (w 0x84c2ae8677011e 0x273472e83ba8f87 0x3b443c581490a9e 0x23c3e18113022e) (w 0x1282109c213010a 0x38a45d78183139e 0x18e23e1c78b0292 0x35cc09581810396)) (q (w 0x26145c286130b56 0x21433b808f0f86 0xa144c149cf8426 0x2d4c39581130206) (w 0x23c0aa894906be 0x40a43c9814901da 0x1e2c0a48e290942 0x244c0428677011e))))) (q (q (q (q (w 0x260a042c9cf0426 0x252447a81130ed6 0x2144c285a12052 0x21633b8213139e) (w 0x22ec0d08fc712b1 0x84e49181551392 0x261a142c1111209 0x199a042c0850426)) (q (w 0x12e437a42139d4e 0xa6a37ac55d0a9e 0xff412e429b87e6 0x26a44e8876b8f26) (w 0x24c43b549cf9186 0x30523b5c893126e 0x395422f4ad997be 0x70472080a30106))) (q (q (w 0x2ad424e8c3917ba 0xfb44e7876b15b2 0x1c7c0a480850536 0x7066c3878b011e) (w 0x256c14dc4690ac1 0x30e42a0894f17be 0xff43da860b0b1a 0x23c0e0895d0f26)) (q (w 0x361c0a4878b010a 0x7060478149153e 0x7023a2c74512a9 0x406a0e0c7450b56) (w 0x23c447b888b11fa 0x70630281c08ed7 0x97254fc98f2035 0x2c543c983fd1a3a)))) (q (q (q (w 0x9764fb87451e9a 0x1dac0e08e3f0c0a 0xdbc1e38bce8383 0x406a0e0c08f0382) (w 0x243c44789151236 0x309a5c2c1c115b3 0x2e125e7c543189a 0x25720e0c1c11eb6)) (q (w 0x182c1d449cf939e 0x39541fa87930f6a 0x43c0818c8f139e 0x23c3a28d870b56) (w 0x1e2c0e080ed010a 0x44c3b543a98292 0x3b421d4c1c10752 0x70471f825d0226))) (q (q (w 0x31e422e425d8752 0xea63c481491c52 0x29840958c7910e9 0x45408c89090752) (w 0x9741e381050222 0x9760e08085011e 0x44447643a995b2 0x7060e0825d0752)) (q (w 0x227c4bf81551e4d 0x2f244c4425d8f26 0x30e44be8ded0d52 0x9721d4c9830b56) (w 0x23c0a483a90c16 0x3c9a12ec9830b56 0x55412e89850c26 0x1e4c4c5889f12fe))))))) (q (q (q (q (q (q (w 0x2144a489830b56 0x15f2042c1c11226 0x16ec042425d835a 0x45422e40858382) (w 0x31e4530c1050753 0x1e240a48baf1c52 0x2125c2c3c706de 0x261a042c1c11faa)) (q (w 0x2144ac81c198ca 0x38a2042c0851f8e 0x1e4c2144c158292 0x309629d84d28853) (w 0x4072290c5211ef1 0x319667a8c37938a 0xf342508c151465 0x122a519c08f010a))) (q (q (w 0x2b3c37d8af900ca 0x148237dc24b0d72 0x60a57cc69d092a 0x3ed2647c1410206) (w 0x330605180a50856 0x2aac0878ead2065 0x1c464786bb159a 0x43c22e4d1d879a)) (q (w 0x5243e18c151562 0x33454e4d3b879a 0x2aac7038141030a 0x2b3426984d10906) (w 0x361e03883cd0d76 0x36e624a86130a41 0x319471f4dc98d2e 0x23c6478d3b1bdf)))) (q (q (q (w 0x2145198071079a 0x1e2c6324a338ed6 0x36e634e8db898cb 0x406a713c04b0305) (w 0x319471f4e2993a2 0x1482519ca330f16 0x148647d8de30d3a 0xf343e181031a75)) (q (w 0xf340a4900898cb 0x37bc69dc2830f12 0x21451983cd1982 0x195c4534a33811e) (w 0x1abc5518aba914f 0x23d2551c2830f12 0x2aee047878b18ca 0x1d0c6f1c3f519d1))) (q (q (w 0x1c40c281e703be 0x184c2d08af912fa 0x18144c18f2b079a 0x261447a86130b42) (w 0x214047898b1576 0x37be0a28f229577 0x228455d8d3b06a1 0x2141e6808f1466)) (q (w 0x29ec08b845c86a3 0x29ee61b89569467 0x1c455dd013030d 0x31963c58c649cb3) (w 0x60a581cb030c71 0x4ac0388e5da05a 0xf3457c8b131372 0x39761e68e5c9d4f))))) (q (q (q (q (w 0x261c1f986fb127d 0x20647c446fb92b2 0x1bec21d8fc5017a 0x12cc25a846913d6) (w 0x4ac7308e5d00a6 0x26e434e84950afe 0x150c1e6839702aa 0x25644ed8ea70c36)) (q (w 0x23c0428351130e 0x1c41e68aba8df7 0x40e45234abb930e 0x3b4815838504fa) (w 0x51445e83cd1576 0x291e4c380711cba 0xfb45238d1d13d5 0x25644c388bd0df6))) (q (q (w 0x31941a889e313da 0x261c101808f010a 0x3962101c35112b2 0x80c4fb89f90226) (w 0x2141e6808f18ca 0x24141a88959130e 0xddc00c411386a2 0x80e3c48c79077a)) (q (w 0x6405688a716cd 0x1ac1018141028a 0x1e2445e83cd00ca 0x37bc72e42038506) (w 0x80c4c388bd079a 0x256408988bd1a76 0x44e042808f06a2 0x301c4f28db91375)))) (q (q (q (w 0x44464790208407 0x409a1a8c903079a 0x44464781830256 0x338c81246fb879a) (w 0x229e13282b3042a 0x60c59981411e2a 0x2eca4fcc3cd1d5a 0x229a523ce0904ca)) (q (w 0x291c0a28f151666 0x23ec1e689f9020a 0xf3410183510df6 0x3ce2101c6b90d2a) (w 0x11a46b98a8d0256 0x277c4de86130df7 0x1ae410189f113ce 0x2a747584203879a))) (q (q (w 0xf345998355028a 0x4140a08182914f 0x22146e4886a93f3 0x9341278e851146) (w 0x80c45382bd15aa 0x301c1e689f906de 0x128460a8cc10226 0x80e0478085079a)) (q (w 0x4ac0c18ab1138d 0x278c4fb84951806 0x80c4f689db1372 0xf3408989f9182a) (w 0x80e250808f010a 0x328a1a8c78b06a1 0x93c35c8391022a 0xdbc5158520938f)))))) (q (q (q (q (q (w 0x301c1e685218c26 0x277c37d89bc948f 0x184c4e38a4713e2 0x1d5c1b783cd06a2) (w 0xa141c843518f16 0xdbc10183511ffe 0x2141e6811313f2 0x2ac41d44203811e)) (q (w 0xf340a487c3182a 0x2a3c12682bc86a3 0xdbc1e686bd114e 0x33041a884a31b0e) (w 0x2141e6811313f2 0x116a1a8c203011e 0x29a45668483009e 0x27e42688a8f079a))) (q (q (w 0x3cdc35e83a9879a 0x80c1a8878b0946 0x2141e6811306de 0x116c2b94203811e) (w 0x3cdc026823d1e12 0xd4608c81830722 0xa0c6608f0f1e45 0x27e41a882030f12)) (q (w 0xdbc04283cd011e 0x93c1c642038226 0x409a37dc36f079a 0x22c4558812b02ce) (w 0x2b420b3c065079a 0x12c0b3836f1bc6 0x1254642416780d6 0x278c4f589f70d2e)))) (q (q (q (w 0x1f0e4f689db1372 0x14c08986fb02ce 0x80c03884a1182a 0x59e0478085079a) (w 0x4140a08a9d0301 0xdbc1e6808f02ce 0x214101806b0226 0xdbc1e689c682cf)) (q (w 0x240a37dc75700e2 0x229e74283910222 0x229c2908a951145 0x1f0c1e68c0706de) (w 0x1c403280530df6 0xf340b38a830f16 0x214101811306de 0x93c46f8f0682cf))) (q (q (w 0x12c08c8391047a 0x3152290c07100ca 0x3c3c0a080ad0b86 0x2e141418ad11c12) (w 0x1ac29081670f12 0x23c101804b00ca 0x44c1b78085079a 0x14844fc8350810b)) (q (w 0x5ba089c36f079a 0x95c6c44167a05a 0x200a101c48302df 0x5fc3f581cb1a66) (w 0x34bc11480ed01e6 0xfb45928bd51ce6 0x27544d688c703f2 0x1f0e081871e8df7))))) (q (q (q (q (w 0x1bec4418203202d 0x2d4c4a281670292 0x1bee49489ef1216 0x200c453c1d11a65) (w 0x34bc11480f30fd6 0xfb45928bd51ce6 0x1bec033888303f2 0x242c4d681670f86)) (q (w 0x24a44f788c713aa 0x4ec0bb868082cf 0x3cc2b14177978a 0x309c232846b02ee) (w 0x2fac2bd8c030c2a 0x16ac34f89ad092a 0x5de2a188c713aa 0x2c4c31b84fd08ed))) (q (q (w 0x399c592446b8a86 0x1584231898d0d6e 0x11de4a289ef0b56 0x150c0bb89bf202e) (w 0x23c0aa816713d2 0x24a44f789f516a6 0x59e1cb8085131a 0x11de80b854308ed)) (q (w 0x158423586151005 0x8ac11480f30fd6 0x2f547398d2f0432 0x150c0bb83ed164a) (w 0x27d40b3878b13d2 0x26b4463839702aa 0x27bc2d5892913aa 0x15820b3c085131a)))) (q (q (q (w 0x5fc23181cb1606 0x5fa0b7c10f02de 0x2f5421580ed03be 0x220c72a82431d8e) (w 0x16ac4a2816f139a 0x193c0a48789131a 0x308c263416f93e6 0x2cfa0bbc3f30446)) (q (w 0x2e2472a40318062 0x5bc018888300ee 0x27cc3278177128a 0x16ac4df86a91792) (w 0x5243c4898d1252 0x19c087817e8063 0x39040ef8e551106 0x30e424e8b2717ba))) (q (q (w 0x27bc0a487c30062 0x34bc6dd40318f12 0x3cc1f68b2500ef 0x3c645e785630c2a) (w 0x231c4c685ab0a86 0x27a44df89ad13aa 0x21423b898c82df 0xc44f4816f16a6)) (q (w 0x24a4047890b02ce 0x257a018c08513de 0x21401881679fba 0xa0419c90148063) (w 0xaec192844082df 0x5bc4a286bd07e6 0x2b424a8281137e 0x4ac0e581e70afe))))))))) (q (q (q (q (q (q (q (q (w 0x23247c881871d5a 0x27d42d5902d079a 0x242c63289e90a86 0x23c018898d13de) (w 0xbf4403416f810a 0x397c0c0881b203e 0x4ac297856301da 0x15ec60184b50c2a)) (q (w 0x1c44df869d092a 0x27a42a1816f00a6 0xe5c0aa89f518ca 0x23244ea88c7011e) (w 0x16ac4858031079a 0x35f20b7c08513de 0x40b404780851192 0x214018816f131a))) (q (q (w 0x77e2348c2682ef 0x26fc24f8e2513e6 0x34ec4f4817700e2 0x23c0b787890506) (w 0x59c01880851192 0x181404289e1010a 0x3fa018c0851216 0x164a042c36106c6)) (q (w 0x368c047c7670852 0x2e5c1f7890c82cf 0x155c78580ea82df 0x79e1378d8282ef) (w 0x9140bb893310f6 0x2e5c1c9821504b2 0x11ae1fe86a1011e 0xff4235808f02dd)))) (q (q (q (w 0x11a47298aae88d7 0x356223bc96d12e6 0x3814263c8070666 0x185c09e88171036) (w 0x11428f870b08aa 0x3e0c3408369161a 0x9bc51c8c191402 0x1f0e35084770df7)) (q (w 0x11da46fc03102aa 0xc446f84778806 0x182c615808e91bf 0x128446f87670b26) (w 0x40142b0408f894a 0x2494201846911bf 0x11ac0478911123e 0x23e25284a10062))) (q (q (w 0x1bec235c3ef1259 0xff45cb816f0d42 0x25b46718972938f 0x25b2523c6a10df6) (w 0x29a62018f4f19c6 0x291c48f8ce31249 0xe4c10a89c714d2 0xc40aa808f0eb6)) (q (w 0x271e5bc8392811f 0x2a0e4b08f9f1225 0x59a047c031011e 0xff421c86fb065a) (w 0xcb46d141678d42 0x2a3e37d8a8d8872 0x2a3a55dc2591265 0x1a840b3875b07fa))))) (q (q (q (q (w 0x964122888082cf 0x2b460bb8393151f 0x1d9c2c9860b0411 0x223c48a891b15a2) (w 0xafc3c983e88413 0x122c07587270312 0x181c2fb88811a1a 0x1d541c98259048a)) (q (w 0x8243ab875b0eb2 0x5540b389110806 0x59e252803107ae 0x8267f184770f85) (w 0xe4c10a8a69148d 0x237a104c2090eb6 0x199c10a83930eb6 0x100c34e84690c8a))) (q (q (w 0x824488891f124a 0xc41eb815502ce 0x1744250808f1506 0x5cc0ba8595094a) (w 0x1bea047c03107ae 0x259c48c840314a2 0x1a7c20186fa82cf 0x171c4b789210413)) (q (w 0x26120b3c15502ce 0x23c0b3897d0b8e 0xfbc4a1408f8062 0x1e4c6ff43e9972e) (w 0x1c9e2c9860b08ef 0x250a3e1c75b0ece 0xfa421c832d172e 0xe4c10a8baa87d3)))) (q (q (q (w 0x1f0c1f489f111bf 0x100c25089bd14a2 0x279c4ef89750b8e 0x165404789271316) (w 0xc41eb817302ea 0x15f45eb896c811f 0x3a5c58687491472 0xfa63098c7315be)) (q (w 0xe7c7db867b0f6d 0xfa23e1cdff0e96 0xc41fe859502aa 0x247c20187c294d3) (w 0x29a43e1c6131222 0x29a60188595011e 0x2b463a987ad0cfd 0x29a60188a691505))) (q (q (w 0x3842541c26b107d 0x262c4ef89750806 0x129453489a913a2 0xc404785750ba2) (w 0x2e5c235408f8b2a 0x18d421f446b951a 0x25cc35488de94d3 0x25b42e3896708d6)) (q (w 0x11ae0ba859512de 0x1da413285831891 0x1edc3c6839f0e0a 0x1e1c3278dff161a) (w 0x9942c18828951b 0x1d2c3c6839f0ed2 0x117a414c7870c9e 0x5dc2c98c49009e)))))) (q (q (q (q (q (w 0x1e7462f4b038f0e 0x160c22e87690972 0x20a43d987051606 0x182c414c7870c9e) (w 0x2c0e0b98175151a 0x91458183ef1279 0x5d45cb839304b2 0x5dc2c288289607)) (q (w 0x10e4196887b0b0b 0x2c9e0b981750f0e 0x12941968fb30881 0x2c9c2e888b7127a) (w 0x2e5c1c98259048a 0x2c0c33b81750b2a 0x3df2581c03108d6 0xe7c1d081d103b2))) (q (q (w 0x2c9e6d48b0d0c72 0x2cfe4a084691269 0xcb414e82651da5 0x15042c18561167e) (w 0x1654303800d0972 0x6742f28fdb0f0e 0xe4c10a803504a6 0x25045d5893496f3)) (q (w 0x160c3494b859fb6 0x1edc3c687050ed2 0x158a2c1c7871bfe 0x38142a383a101aa) (w 0x26ea5c4cda50fd6 0x15c00f802316fe 0x160c28e88031712 0x7440ec804704d6)))) (q (q (q (w 0xcb421f829d0546 0x7e432b8207170a 0x8542ca8fdb04be 0x1ecc3658cd69767) (w 0x1e4c20483eb09f6 0x6240c78fe906ca 0x22142ab80eb0972 0x369478c8bab117e)) (q (w 0xb2227dc2150f0e 0x99c09e86cb14f2 0x2c1c20483eb0f66 0x6241b28793193e) (w 0x21ac069855701d6 0x90423b861709f6 0x3f6c5bc8bb305a6 0x391227dc3930b2a))) (q (q (w 0x19542c18cd70c6a 0x9ac3038ca712f6 0x10fc14e81d104ca 0x17941968ddb1e32) (w 0xd4129819d1276 0xe4c10a85950cee 0x391253cc9991166 0x18d41358a63194e)) (q (w 0xa7402d860f0c2e 0x32846ed8583087e 0x24ec32b8207065a 0x8542ca867704be) (w 0x27744e089991166 0x99c365883a8b07 0x327c20483eb0f66 0x6247b983650f26))))) (q (q (q (q (w 0x155c0bb80eb0926 0x22d4307861701a6 0x160c169824108ee 0x27044da89dd14f2) (w 0x1e1c1c984fb1166 0x2eaa0bbc5951fb6 0x12cc31a843f0532 0x5da27dc4690962)) (q (w 0x5e40ba81550b8e 0x36fa0bbc46b02e6 0x1fcc3fe805f003e 0xa8c0e881d904d6) (w 0x5e6352843f053a 0x38142c1c4730ccd 0x206409e83a10e9e 0x22c43f9880301a6))) (q (q (w 0x11dc12982410c2e 0xccc195832d127a 0x22dc4e2821502f2 0x12941c986a5133a) (w 0x5dc2e889d913ca 0x11ac0ba859502aa 0x368428f8cc482ef 0x37fc58687b70f1e)) (q (w 0xf5c581817688d7 0x22c20bbc08f0062 0x37b42e386ad16aa 0xe1c1b883730eca) (w 0x37fc53484b68ffb 0x2e143c982950526 0x2cfc49a892d073e 0x20c24442939fb6)))) (q (q (q (w 0x369c22e8726852b 0xdc41b987670eb6 0x2d8414982950913 0x5ec0ba85950b8e) (w 0x1c9e1c3835b02e6 0x9943d987051da9 0x25bc2e8839f0f26 0x1d6c1ad87650e4e)) (q (w 0x2d8414a893a8e4f 0x1c9c4ec88b50b8e 0x5ec0ba80310ffa 0x5dc1c3837106e6) (w 0xff4047803107ae 0x3edc28d8e1082ef 0x1a3214ac5751eaa 0x99424987050d62))) (q (q (w 0x1d241cf857b0f6e 0x25b43098dff0e96 0xe1e2528677052a 0x158228dcb270ac5) (w 0x94c1c9472788e6 0xc42ca83868ffb 0x5dc2ba85d1011e 0x337c0ec8638870f)) (q (w 0x101444d896d1f6e 0x12941c38403080e 0x5dc2ba86130ba2 0x23c33b85950062) (w 0x964122882882ef 0x5d4546860b0726 0x100c04783d702e6 0x5dc49080311222))))))) (q (q (q (q (q (q (w 0x249435188de870f 0x5d42ca8387123e 0x171c48c803107ae 0x12c21c3c1771242) (w 0x24942348b1719c2 0x1a2c24986950d56 0x182c382830b0b26 0x9943c98dff0f66)) (q (w 0x1d941ad8767073e 0x171c3c38919070e 0x23c0b985951242 0x2444201888f122a) (w 0xe1e0188177123e 0x15d414a84a50ba1 0x244448f8403070e 0x19dc2ca803102ee))) (q (q (w 0x4c2c24177811e 0xe1e3c389c70012 0x101e49782271755 0x16541c388df1311) (w 0xe1e20686a91306 0x124c7b98b891ac5 0x99413387050d26 0x327c204801b0f66)) (q (w 0xdc448b8793081a 0x1aa41c3876506e6 0x5d42e3878712fa 0x258444f897f02e6) (w 0xe1e2ca89830062 0x1e3c1cf826b0e19 0x184c56f8b0d0f6e 0x203c43c840d0b0b)))) (q (q (q (w 0x26142528fb70932 0x244c4c183870ba2 0x23c33b817712c2 0x23e2ca803107ae) (w 0x205c40d84c70fd5 0xda40d7870b027a 0x3d1c60c8a0106ce 0x5de201826f1472)) (q (w 0x6bc14b8c41087d 0x11dc2048b07193e 0x621c3c4b31622 0xa6c4f544c78ffa) (w 0x40144dc89db17be 0x11a41c3429b8f0e 0x1aa420188bb1392 0x20a65b0893e870f))) (q (q (w 0x276c1c38ded13d5 0x327a1c3c9b9130e 0x124c1c348df84ca 0x5dc4f684030536) (w 0x16542ba89b90d52 0x268445d8923130e 0x15e214dc5d11392 0x1a7c7a38c191f06)) (q (w 0x1ac44f6438784de 0x248c4c38403070e 0x27167df8c268af3 0x1a3c34482071bed) (w 0x1b0c2378c5694d3 0x199c199832b0f66 0x3e0c14e874b18ee 0x1a2a53cc403073e))))) (q (q (q (q (w 0x1d4c13287050c86 0xd943c98c9f0f66 0x100c1c389ed0a86 0x2a364b88923130e) (w 0x100c1cf8a791619 0x4dc2398a1294f3 0x1d1c3c783a10cce 0x1edc3d986190e96)) (q (w 0x2c9e2378c269607 0xe643a986c7107e 0x15ec60186190f56 0x2c0c382868d0926) (w 0x29e4132826b04ce 0xe4c10a89c513d6 0x26844e48a8d0eb6 0xe1c4f685431176))) (q (q (w 0x248c4c384030b2a 0x25c42e389e30af2 0x39f453c45798062 0xa6a4e2c403073e) (w 0x276c1eb81730af2 0x5d4047803112e2 0x3a7c414457982aa 0xe1c4f685791936)) (q (w 0xf5c14d85c713c6 0x261c201815502e6 0x23c01889711246 0x258c4b4901a811f) (w 0xa6e4a381739136 0x2e2440c80010279 0x3c646ec88030fe6 0x20a637d89ce8af3)))) (q (q (q (w 0xa6c2e8857502aa 0x277a546ca510062 0xa6c5288a8d0df6 0xc40aa85d10aea) (w 0x59e0b389e68df7 0x1582546c3e90529 0x764723863709fa 0x2a341f489de967f)) (q (w 0x1bec25285c702ce 0x59e2ca803102aa 0x59a37dc78d0f65 0x204c07e4b7997be) (w 0x8b42a388138fe2 0x2eac5be85610436 0x2ece4ad8b8588d2 0x28ec44b8bd79296))) (q (q (w 0x2de62ca815516f2 0x2de44a78bdf1475 0x2f7c7ed4b7982ce 0x1ed25bcc16716f2) (w 0x14ac21f8e470c6a 0x329c25984b1052e 0x1d12258cf191bb2 0xa5453d44b396f2)) (q (w 0x126253dc4a50cee 0x165453d49939326 0x7642354b798b8e 0x301e31c826b17bb) (w 0x27643098c1f13fa 0x171c5bc896d12aa 0xc40b386770966 0x37b44c541678b2a)))))) (q (q (q (q (q (w 0x1aa45e48989185e 0x1654259c98312fa 0x203c43c858496f3 0x171c4c28fb70932) (w 0x260c6178b79094a 0xc40b389611292 0x2d8414941678b2a 0x369c149c25904a6)) (q (w 0x16161c7839506b6 0xe8409582930911 0x16141c7839506b6 0x94c49d42938222) (w 0xe541b888b516c2 0xa4c2c2cadd071e 0xa4e08885950ba2 0xdc44588b610dc1))) (q (q (w 0x2a3456e838f072a 0x1294088859502aa 0x4442c282930b8e 0x161609589fa8527) (w 0x23c018829302cd 0x101c4c4429387fa 0xdc448b825904a6 0x1aa41ca8add071e)) (q (w 0x171c6748984880f 0x59c088840712fa 0x16541498983011e 0x18e474a863682cf) (w 0x245c129892e880f 0x258420681668dc3 0x15e20b3c0310526 0x2a94493827304ea)))) (q (q (q (w 0x244c447891b0c0e 0xa52149c919123e 0x12942e389210f86 0x2444201891f0b2a) (w 0x59c56c891296f3 0x308e3518baa982b 0xe7c1d08293124a 0xe541c7821506b6)) (q (w 0x16540aa8c150222 0x247c4888403011e 0x2de42e885751232 0x59e01881671226) (w 0x24fa149c2531169 0xdc400c8b6104a6 0x4441ca8add071e 0x2de40d0895896f3))) (q (q (w 0x22ec4e4808f02aa 0xc44b889230806 0x23e3028167130e 0xe7a0b3c2451575) (w 0x6864fe8b0d180e 0x240255dc03111e5 0x15d42e884a5151a 0x37b45c2890696f3)) (q (w 0x240447b888b06f2 0x223260ac8fb0d52 0x30ae08281151586 0x16543b581551829) (w 0x1aa40bb89090b8e 0x222c47e88f711f6 0x1dae2e38abb02aa 0x23f602280470739))))) (q (q (q (q (w 0x240a602cc050f65 0x5545bc808f0ed6 0x2aec20180310b2a 0x7446f2476b811e) (w 0x23c3b588ec9577 0xe7c2958a828ed7 0x1edc31b878f0f22 0x2a0e3da8f47161a)) (q (w 0x1dae047876b11e9 0x24125bcc6ad1bbd 0x6823b5c08f0ed6 0x23ec201861316ba) (w 0x165447988ed1206 0x17342e0808f0062 0x9bc78a41a18ed6 0x23c0d088f48ed7))) (q (q (w 0x2d762f98bf08343 0x23e04781a11209 0x1c2c31c81d1167d 0x6863da87b70e92) (w 0x3c8214dc0310535 0x59c5234b3f8eb6 0x50c59f8393042a 0x1284299860b0b16)) (q (w 0x259c4b781550cee 0x2cfc1c94a478062 0x2eac27d82150926 0x14cc3058ded12e6) (w 0x259c3548a4712ea 0xc44b7896d0b56 0x1d941074a478222 0x24b45f8cb9704aa)))) (q (q (q (w 0x2aba60ac11116c2 0x3c5a1eecb2307ba 0x1fbc42e87f30a5a 0xf7410d822d0fea) (w 0xdb43d98ef70e0e 0x25cc322879316c2 0x6843078617182a 0x16ac4b489631136)) (q (w 0x29a410749638062 0x12743c386ad0c9e 0x30566e8883e92d3 0xe4c3b186b114d1) (w 0x14cc3058b3f0b12 0x258c4ba8787093a 0x23c14d8111148e 0xc44b7896d1222))) (q (q (w 0x33d401888f307fa 0x1aa455288288537 0x26f2414c5750806 0x181c414496397be) (w 0x20a62ba820912c6 0x273a101c0670405 0x824018882912d2 0x2f7a414c1550aea)) (q (w 0x82441489df12d2 0x20a62ba803102aa 0x23f40aa8a3b17ad 0x18e24b1cfdb0806) (w 0xccc21b8e830c2e 0x2efc0bc80f301f6 0x26ec73b8c1f0456 0x23f44c789b1129e)))))))) (q (q (q (q (q (w 0x5544b1898f8806 0x20a63a2829b1052 0x1ecc30587051969 0xe84132874b161a) (w 0xe7a4b1c787073a 0x1d8c58687b7188e 0x4ac61c8ab50c16 0x273c3c3849d12c6)) (q (w 0x55410487451052 0xa6c2ba8403011e 0x20a42d587449053 0x20a640b813c8e8b) (w 0x26f23a2c74515b1 0x29444f389d10956 0x30bc5ef84ab9eaa 0x27dc20188fd1cee))) (q (q (w 0x8244f349b19c7e 0x5542528a7b151a 0x273e4fb84030062 0x184c4fe8bdd14ad) (w 0x307c5e4826b13ca 0x263c5d98403185e 0x5544e789b11fb6 0x27dc47e8f550062)) (q (w 0x263e14d84030e8a 0x27f41f48c07183d 0x100c4ec89550c26 0xc40aa89f7131e) (w 0xa521f4c7450536 0x3b2c30987c3179e 0xfa43e1c91f1242 0xa6c20180310e8a)))) (q (q (q (w 0x16ac2018a8287d3 0x91412c88a28e8b 0x162c59f81430726 0x12844de87450c16) (w 0x5542ba82091352 0x38143a88b468e8b 0x3c642bc88030742 0x37b43a2457991fa)) (q (w 0x80c24447458222 0x2c1c4a1812b172e 0x23c3a2896916c2 0x15d410481110806) (w 0x26f2101c03102aa 0x16ac4d489f1170a 0x100c47e85750412 0x13ec4d247459fb6))) (q (q (w 0x99c2bc44fb88aa 0x327c4c7c51d04d6 0x13ec4d8c6170806 0x15d42d5840308ee) (w 0x117a27dcfdb02aa 0x1443b385570ffa 0x4ac563858b0b1a 0x2d84583860b126a)) (q (w 0x1d143c384fb08ee 0x100c0aa811106f2 0x2b1c12988a289f7 0x27c40bc832d1286) (w 0x258a3a2c2150b56 0x62466349cf8256 0x5e42ab80eb0666 0x16ac1c982150e8a))))) (q (q (q (q (w 0x8244f8840311fa 0x2c1c09583650aea 0x1d143ad8c1c8e8b 0x30e23a2cb070256) (w 0x1d1451dc49d139e 0x11dc305851d0c2e 0x23c10184fb094a 0xa6c1f481110806)) (q (w 0x36944c7420382aa 0x16ac20184fb993e 0x2ff41d047458c2e 0x37b24c7c35b0ece) (w 0x8244ef4a4792d2 0x1b0c2808cd694a3 0x31dc13587b30cce 0xe841ce874b0e9e))) (q (q (w 0x335c723899e94f7 0xe7c13584b108ce 0x16d47b986170806 0x16344da84930a82) (w 0x4ac3058c390b16 0xd943c98b070f6a 0x23c5238f8713ba 0x27044cc88b30806)) (q (w 0xc452887870cee 0xa6c10181550aea 0x12c611685828407 0x4ac2c584930d01) (w 0x191434d826f1832 0x13f455d885c8b07 0xc2c31b86390ac2 0x1d243c78791073e)))) (w 0x100c3da8b0d0f6e 0x133f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(24,9371954901326381654134),(47,9740205143287027277828),(48,193140408490553001469529890820),(52,974901),(57,756688309946753156),(58,900803498022609028),(59,106179065928803219218377066674079066619910),(66,207993875831552096154192756740),(67,85771571798148),(69,35893375083005421655375114166913409169),(71,628941247809623310370184618102),(76,14942214005766452543494),(80,15704809629),(84,292763115857453076),(85,74355727132375418844422291),(86,95668115996806),(100,609136322690525066581593317528),(115,14631002263),(127,207993875130454222513822023684),(133,7859123712404174839860),(137,7969952807180618244249),(142,1144019866924589109),(145,9445858992105339011116),(146,7822162666963474751634),(153,1764762774112797123438590556241924),(157,10256632915856673923090),(158,10256777031044749778962),(159,10256777044239291965458),(168,819742003801809042),(169,67706524398987372758450272),(179,8449428540408032542774),(183,567031248453839304220175999016),(184,292763115857453088),(185,6715186853313629306933),(187,172880724449083081785109934608185095815174),(188,75586034004680468006624550559210089085457916697444358),(201,5903669758649777143948),(202,584363618040370749687284850837),(208,1416257950499659324663945788776340647393607686),(222,3579051192003785310228),(224,67706930204832396812746805),(228,8191210140627843104791),(237,571989053424550845551147974709),(239,55531176370249),(243,31435871632023758079074340),(257,23203836468768383244809366779255947584963644760105),(260,2576158204646452404358483781427224),(262,1031432078418542755),(263,125909249630372),(265,31435797858561011438919716),(283,1338767792904755849467804898082820),(302,35666780062882019517390879),(304,105563585749045),(305,17181745316),(315,10846928735012546469922),(316,10847144907794660253730),(317,8449581680390435315910),(322,1008905832602181728),(325,819750800968704162),(326,1035923583082487970),(327,1035927981531652258),(329,64079746940143485234331732),(330,2576158204344220958474122383917118),(333,345764107475901712252999323173753721462838),(342,64875347238950),(360,9113493306615820222627),(375,572010485097627680),(376,6494037635400023122053),(395,1076457628526428294),(400,8560226109437932511365),(414,97318390186118),(415,54407639334887458893611060),(423,905318643394617489),(424,4381527892462762608930990872215688),(428,7932955736791659724953),(438,549504032302604307),(451,38387748668284466287271977),(462,34088551759894),(466,8486529193584326156325),(467,32947139699609123953328172),(468,315817929958885634541107285734208589332612),(474,68913457641441878597869605),(475,855785096552431766),(479,9076843046385531412643),(494,2150190464163867595326545946050596),(500,2832499568442586856491665977074358848970301505),(515,1967626490880843694467571876298758),(516,64874877411369),(531,139650863194294),(532,122604070289470),(552,89070240825411),(557,887298196832829572),(558,109412279795844),(559,950348591616016516),(560,1022406185653944452),(565,247746667006453188351885506676048682795024),(570,11953868503918762827780),(571,69825297129527),(573,125909249663177),(580,532369229696033565322461044801),(581,954875284611965060),(582,1026932878649892996),(583,1026937276696404100),(584,1026937276964839556),(587,179226167279687),(588,179227241021511),(589,179227241136199),(591,14362935495),(592,15436677319),(593,15436792007),(597,21011472488621782126634956547656814473091062505478),(600,3837377684775725506565),(601,35228598845619295749662578304021340201),(604,1108014716453273778),(608,4381379329380961078131889765908513),(611,554651848061008027171473735776),(618,8560302678878136598664),(626,14942340130748496445506),(627,824258248618221716),(628,923326993851793540),(631,9261373532570748764310),(632,125909249466537),(633,986377388634980484),(634,1058434982672908420),(636,128657491853447),(637,95043462122095410813715785050643906908580765581426712),(644,140753461944496),(645,5192928283521803664847668568522886),(651,49873687643749365483905065),(653,11601985122325933799344215265799627178115214942212),(656,534854479060395826285521346697),(657,17114808556),(658,3837386664484639416328),(659,819750801170038951),(664,1513254010118275088),(665,69826907979838),(671,1008921229187940496),(685,981902380739747986),(687,3837377677628765667349),(699,292185285143130405016711774231),(700,723410487345233996180138538391139878371216061766442401816),(705,4503229787091758818209050919362601),(706,5571340097009608015927),(709,999917878962077846),(712,4538430527368699109414),(723,959372835784401053),(728,9408825884121054503059),(731,3578997148809330630676),(733,14295760960),(734,1153061159361822764),(737,628947897418140033142729547939),(752,1108005919353659590),(753,1153061708849963198),(782,1947346557157528768147616300138502),(783,12913288357382577635358),(791,1008928926708973726),(792,1144037465621479582),(813,1053968771944571042),(838,1071984270166769830),(840,8781690628810659405990),(873,4990047236498757693006849277739141),(880,58035117806039891999981612),(882,1917141),(889,99516809453715),(890,9076838533990817611932),(893,1130473333378105406),(896,8449626716386507464867),(902,1648378493627318318),(903,1648386740300103726),(909,140204578537635),(910,77380661420849021597499567),(911,628947897159993720094172807315),(912,1144045712696983726),(915,454911946580967429),(917,105563585683476),(928,76775054655256758290907283),(929,57430765657765662059315344),(930,172883050476403533105237282110160092078104),(949,35667112162822140841091113),(976,1053962173263577112),(987,69826371108926),(988,3247009800328629886996),(990,1067481769178464308),(992,69823350874138),(993,304928561910369606690808261681841640554536),(994,14295679030),(998,1153061708313116862),(999,2498849),(1004,35737685041193),(1006,1044962114592628775),(1010,8671001163216125796516),(1011,2028404381750012634529708617285636),(1012,14352044320389790793794),(1013,14499438098204019703812),(1014,222849155601905810708910620676),(1015,14647012050793696116740),(1016,14794586003383372529668),(1017,14610172612439680614406),(1018,15089733908562725355524),(1019,15089787958356128956422),(1022,815249400699977861),(1023,3219725),(1024,14351918195407746891782),(1025,14462598659850004201478),(1026,3219733),(1027,14794640053176776130566),(1028,14499618272979467206722),(1029,269896318663066720822047588356),(1031,3252551),(1032,3252501),(1033,163423802475811881415342080004),(1034,4686022498754864070703),(1036,3252503),(1038,3350807),(1039,83019436843093),(1043,628925529855209663759435243558),(1044,14462634679850527547410),(1045,74356870862036485904154771),(1046,3285285),(1049,3252519),(1051,3350823),(1052,1346637318593495086),(1053,11145132046658270196459551353708275680133247008774),(1055,33551602663466231138893870),(1057,12064458881523320717328),(1058,89070240825351),(1060,3252549),(1062,963887426769264705),(1063,3285319),(1064,89070240825423),(1066,55617340003333672759754888),(1067,71032730632416633300484259),(1068,14610298737421724516418),(1069,100617461899412),(1070,15053020595190753755202),(1076,53332220174368),(1077,900808995714924616),(1082,815240603466145941),(1085,774708206148550700),(1088,756693807639068712),(1089,1144003375592931454),(1090,1026909785281298532),(1094,89070912028804),(1105,1035916984536039526),(1107,53330676514847),(1110,828761848245592197),(1112,963859390498111574),(1114,954852191243370580),(1132,729666712316706840),(1135,11208220727),(1148,810737003167514676),(1150,4161200135),(1151,128657491853468),(1163,864780198695960640),(1166,8449568168490229342342),(1177,819744202422255670),(1180,100617461932185),(1190,423386199433338905),(1193,69826907979841),(1201,4685771473527575439172106614923286),(1202,75868581511854835132178579),(1204,8523427204579471048872),(1205,12961311711839042777250506621497425924),(1213,1053962173800874068),(1216,828761848581136517),(1223,609133602681357519346186305591),(1224,531458844581601302),(1225,252561531298705554139634515972),(1226,1026913084486623269),(1227,1130522268021588116),(1229,549504032503906339),(1231,172883050476401057829621643675473445052422),(1233,9224480046622352793747),(1235,14647012061241271173124),(1237,67103352950441143751065734),(1239,35738154885168),(1240,11601985122326099952846165167314934547800257798168),(1241,9408947490659057287334),(1249,127008962683081),(1250,135453800041132696753659201345592939791636251420180486),(1251,69218087537911223741988928),(1253,7084364964907732607040),(1254,7969961814379738636420),(1255,4685771473527575547263449232293943),(1257,4381473423100591276289134458617989),(1259,1053965472738410592),(1275,123159665344601),(1276,65288783485267348429103240),(1277,3468384250457521315862),(1278,3579064714899979952159),(1279,139653681487998),(1280,4058752127206357917737),(1281,8523224525002375504008),(1282,7379512873936181411912),(1283,828761849185280169),(1284,193133457167108237248782532614),(1285,9445602257235738861721),(1286,7895936133009253769302),(1287,9445602261634255102097),(1288,2150158270771006118228631549427716),(1289,144296506903552030783294527340900364894212),(1290,138000857333781),(1291,32989040254996),(1292,9408947483511157735574),(1293,4026966052),(1294,1582191371073917402547305542893572),(1295,1026915284316102803),(1296,17047396478),(1297,3984965149814423920681),(1298,486445391383207977),(1299,4353679326865300561939),(1300,8707655931444088512657),(1301,828761849185149081),(1302,436884902144081945),(1303,8707917141872414662796),(1304,4026966036),(1305,4320650957624447180485462869581960),(1306,1044961022799421613),(1307,572010484829167638),(1308,463904850171019305),(1309,4685786329110905841208892808740919),(1310,1153027620231028896),(1311,454896551270432813),(1312,237708063293524588112805699590),(1313,270245118056177705),(1314,815244452293714068),(1316,1049448671051579432),(1317,4058752127205888016406),(1318,959366238378950813),(1319,72241767348670681707782182),(1321,9076798002144061595846),(1322,35667370430758769427669033),(1323,572010484896292896),(1324,117110337872019),(1325,9076770979996407218326),(1326,8707655931444424056965),(1327,17114693825),(1328,896315842521931925),(1329,2150158270771006118235229424582662),(1330,572024230804963383),(1331,1071984268623225001),(1332,609136625549358428175966994597),(1333,1049449226176331828),(1334,141295700672576),(1335,7859114700806403817619),(1336,567045152502920110435027959940),(1337,954858789118541908),(1338,8560302678878136615048),(1339,833258850064269364),(1340,11601985131855003127344389604771019599228814262278),(1341,95043462200156187280943058468558856026168671967772678),(1342,140754267447469),(1343,97318120980524),(1344,7121258459103539544200),(1346,101167217713299),(1347,3320801259330159706135),(1348,1040457421293019305),(1349,4056954869442127651517530127909012),(1350,19366926235330580429290906030772298197707790819352),(1351,8449424029661579591720),(1352,17181917357),(1353,101167217803427),(1354,101167217844387),(1355,4706083584322330994628697533776004),(1356,869292046204256390),(1357,7121271975400382447766),(1358,74355727132375418508853392),(1359,495214402687944545093315633158),(1360,7010591510957722460310),(1361,69823915515782244624121992),(1362,1040457422232715464),(1363,30240126828564),(1364,5839167508),(1365,574469467638996418572978274436),(1366,905319193217540233),(1367,56631627382820),(1368,9076626847213192241302),(1369,8560320698775009566884),(1370,8523368657784919367830),(1371,105563653046336),(1372,17114652862),(1373,123616244075262640916799494),(1374,9408668240540568117398),(1375,1153049061915730089),(1376,125909249368228),(1377,101167217877155),(1378,70730204146716229030150216),(1379,99517413482644),(1380,1062977070912282820),(1381,9408812373323179147414),(1382,70126146975197199200444552),(1383,1031425481348817032),(1384,2576158204948905274243567503949862),(1385,98967589756989),(1386,8560118009301034098824),(1387,1148524020670529670),(1389,3800358072196287201288),(1390,101167217746067),(1391,572024229395619902),(1392,1148555359034204350),(1393,130305013612608),(1394,1153027618821636249),(1395,7416419876731041923208),(1396,8449437547608159887508),(1397,8597088067438211022912),(1398,8560230603689764896913),(1399,38387748641263419956805654),(1400,1062977070777532579),(1401,8523395679382683590806),(1402,7932955736791659724950),(1403,3557064724),(1404,3732416491514034475475223639154761),(1405,1044961020786090153),(1406,8560320691627378450601),(1407,8707908163813708046537),(1408,70124745022643749386526856),(1409,95043462267062506929389764816913896473779512784732166),(1410,16779059373),(1411,8523276310),(1412,8818588603513530818696),(1413,141301472034900),(1414,69825297104947),(1415,571991241563455530),(1416,3837319124235667931153),(1417,4353854988144777797654),(1418,7895778485578060464195),(1419,499958389490360388),(1420,35738288791561),(1421,70126220906306276448059542),(1422,1053962173935091798),(1423,14124386227962115924295612256487645190),(1424,140210792108072183817423701499176711929860),(1425,59380540940324),(1426,4362510372),(1427,55531176370253),(1428,106114751643782),(1429,77078097843478997297979561),(1430,8560248627436069265541),(1431,8449581680390569140357),(1432,129208187396292),(1433,97318121750662),(1434,69822587350213885338714246),(1435,9076811514592278274246),(1436,1108014716520554694),(1437,1153052362263036112),(1438,436900846807556127),(1439,999917878962077875),(1440,609136625549169268745078964393),(1441,1040457422299799716),(1442,70126147164348933305843845),(1444,3800484172986323378212),(1445,64874877435911),(1446,1040457422434017446),(1447,74356870835014338048475289),(1448,415961757322706005379592093700),(1449,3557138473),(1450,8560320698774203957381),(1451,328785314464317460),(1452,17248010336),(1453,15704875175),(1454,128657894580320),(1455,8707786537483153735837),(1456,35738289020969),(1457,3837138964855463813125),(1458,3557138468),(1459,9076653869361651851427),(1460,9445795929614049476777),(1461,2056318),(1462,869299194036486193),(1463,382835108740366361),(1464,11073495093),(1465,3247009808025748152345),(1466,8707903660214080315556),(1467,17047535735),(1468,1040457421494329517),(1469,3579051192005664382998),(1470,454916894383218708),(1471,31435797948646748888268820),(1472,64080189707046046227693714),(1473,7969961829224420925593),(1474,141574248110168820057152694018814253400070),(1475,486445941273698372),(1476,7971279154683882083623934164516868),(1477,3984965149813753159748),(1478,17047142519),(1479,968375087236694163),(1480,463906499438460969),(1481,56629211357225),(1482,129757876101284),(1483,1031423832416952468),(1484,74356059173770395689205907),(1485,81919522545746),(1486,47834460266516),(1487,74357461157846844609806505),(1488,64875548565542),(1489,65289927187904617560309896),(1490,122610177499282),(1491,55529699713065),(1492,292766964148150304),(1493,31435797989180795943198756),(1494,4353927054535982620742),(1495,65289927187904619238072468),(1496,869292046472691846),(1498,391847256133091353),(1499,35667149065323534627446819),(1500,48384216293396),(1501,396363500009848852),(1502,486445391383535689),(1503,454893802491289620),(1504,1582191373794443236556237485244420),(1505,67625871384596),(1506,255045572327589054522597621764),(1507,6778429485),(1508,257522057127369080366684348457),(1509,65289853454972069885542548),(1510,6641557529948280332349),(1511,4353868502242194792521),(1512,31435650374687562276151304),(1513,531454996156563478),(1514,4362510356),(1516,869294245227561108),(1517,9445602264933327020201),(1520,774704906338050089),(1521,5571448183400665071686),(1522,108307801612370),(1523,4353710854812276760623),(1524,14351864145614343290884),(1525,4353868500592994476102),(1526,9076870067985174831270),(1527,905324691513983121),(1528,1031434827734556820),(1529,9224389968582155886770),(1530,4990007617582793082264600904409108),(1531,396363500479750164),(1532,140203236565190),(1533,9224480046622352752787),(1535,11145031676969329415328679643775731340345331466244),(1536,9445602261084029558918),(1537,4353827965997123420182),(1538,38387748699810214978289726),(1540,129208187396260),(1541,129207985578148),(1542,65289927187904618030112904),(1543,1148522920622030982),(1544,32989040255012),(1545,109962438172777),(1546,2251609940729498768813571132694564),(1547,1026913077574344741),(1548,463904850170945558),(1549,869299743725060230),(1551,531458844581601318),(1552,55617339931263982684496008),(1553,3726679200437400838180),(1554,8560262138234951311496),(1555,5839167556),(1556,51989713908682455394680964),(1557,6789217065775895093397),(1558,3286111874179291240596150509764612),(1559,463904850171043881),(1560,1026915276597567525),(1561,8560081976655522889765),(1562,123155503587413),(1563,7895778474032449986613),(1565,752166013118111794),(1566,139650796011665),(1567,1153051262549622895),(1568,237708063293524588112805756934),(1569,193137990638882247014325813254),(1570,8191322758108935512214),(1573,7969885235041178214486),(1574,35666890770368059539005509),(1575,9408902454662783312048),(1576,15504023748),(1577,122602056777808),(1579,2576128491667288936085706539925510),(1580,382838957366747161),(1581,46732801245209),(1582,17046683732),(1584,1153061708850094270),(1585,8191327264457341984921),(1587,855784546460819582),(1588,112711754424490),(1589,77380661420819881116754054),(1590,69826908110910),(1591,292768064666443817),(1592,292768064196681769),(1593,531476438982516743),(1594,3984965149811403948052),(1595,486445941139071012),(1597,8449410519962276364451),(1598,382838957232504857),(1599,3984965149813551734820),(1600,3984951630217771032612),(1601,3837386668332527419400),(1603,33249297426088779860983830),(1604,1112518865702125732),(1605,1744450644276205706123557501714436),(1606,10293634499191645536262),(1608,8781695141208057897161),(1609,4353927054535982620710),(1610,631423775762676315617599103120),(1611,554626153516774707917492453380),(1612,8560329707623531749549),(1613,1026943871617933408),(1614,1148524020201087110),(1615,8523276326),(1616,3726571092053426774024),(1618,94568469504061),(1619,3763523139640452431888),(1620,3837170490052855488520),(1621,1582191373794258791633498526580740),(1622,5192928283521803088329183917916185),(1623,3732416504209231532651395471024160),(1624,138002400739352),(1625,314460346467187013344116736004),(1627,1053962173263740972),(1628,2150098839976533167854894152990724),(1629,2251510887994791519974630409420804),(1630,999917878961684551),(1631,30528623955072464741277704),(1632,1144019870817902727),(1633,77378373727311667429376134),(1636,1053962173263904832),(1637,1053962173263806516),(1638,48384216039443),(1639,130307833151588),(1640,15906586668),(1641,463895503181217827),(1642,3579064689608527872017),(1643,2576128492272046993798200480104454),(1644,30528623955072462795079700),(1645,4353895527687310065702),(1646,463926291654434857),(1647,30830265051100522454581254),(1648,2576128492272047016320048250077190),(1649,463926292661215268),(1650,680091924392255496),(1651,101167352160420),(1652,69825498636350),(1653,4990042272649342409390900605296790),(1654,47152018080079915230937104),(1655,1053962173263822902),(1656,1008892082800304153),(1657,40877493286893997108255926470918217736),(1658,69825498636353),(1659,262470492148165809933201719312),(1660,119688341966159519812812806),(1661,40878466961410817424006821977403351122),(1662,48380189507591),(1663,334869421927225035357501515223408325107720),(1664,9445602261084834889862),(1665,40878588658345829868817308748528033828),(1666,69826907463703),(1667,50033685340180),(1668,17181769957),(1669,38385682439273085002948645),(1670,1053962173263708200),(1671,572024230804963393),(1672,46733606690841),(1673,828761848849531013),(1674,9076843046387409870887),(1675,302093036734689096261987229717),(1676,69826908004383),(1677,100063746375747),(1679,235228555994759613458237407236),(1680,572024230804463647),(1681,14623232151582935023886520296476295172),(1682,1744450650320982405170890815881220),(1683,688333048816540419273290604562),(1684,3505277726508231893012),(1685,292768063391211537),(1686,17248010304),(1687,35738154819625),(1688,17247764559),(1690,35738154688537),(1691,48384216424468),(1692,172883050090956037222796190724051727155206),(1694,10883876259756947587076),(1695,1360506088001651258648640794274103311535751172),(1696,75566940325728392431321220),(1697,3246811622151467204613),(1698,396363501889232916),(1699,815240603533221912),(1700,7084364968207005712532),(1701,106115154485396),(1702,48380659310599),(1703,4353900032386247475235),(1704,4686022498752112500783),(1705,69823350808617),(1706,8264956587270854148140),(1707,815240603533221972),(1708,468400752277372933),(1709,869290396399935622),(1710,3246910701343672049684),(1711,106115154485412),(1712,486445941138989091),(1714,100067638698036),(1715,436884902009765913),(1716,46733271146521),(1717,138002400968756),(1718,8707642415697001283718),(1719,15906078820),(1720,15905620012),(1721,51682885672982),(1722,130304208306228),(1723,3837125451857222836232),(1724,1062975421308764229),(1725,572010483352510489),(1727,64874877280281),(1728,571991241563496474),(1730,110016271452576415123808300),(1731,4990039804325714370577877165088902),(1733,8707894651364618567812),(1734,1062975419295498403),(1735,980472087565787576298069237766),(1736,19607695129203419520865495694713159684),(1737,3837170491702391414819),(1738,65965048824849939653355528919397318662),(1739,2393517471826589296975702453780484),(1740,35737148137504),(1741,900805694293991495),(1742,144294679174493007316924108101138809782288),(1743,1062976521022021796),(1744,100063477383175),(1746,5906276419),(1747,819754649997312054),(1748,6510280783),(1749,1008905833206161504),(1750,292766963879583761),(1751,4686022498755132506159),(1752,99516809502868),(1753,14905257468874591666192),(1754,4686022464116690862106),(1755,572024230805094455),(1758,572024226576678938),(1759,31435797948646747076198405),(1760,12953501750),(1761,571992890830872617),(1762,2109588495269298967992738181750792),(1763,1031448572636536996),(1765,2048768509300306193827614299308036),(1766,1153061708850094302),(1767,292185285143085369019565654038),(1768,499956736397221924),(1769,4501537032622934736915),(1770,129208120172745),(1771,172883050740102098074403659647592524513352),(1772,53332219781143),(1773,481942341511651369),(1774,396363501016350739),(1776,1035927430970384486),(1779,9224480046622621212819),(1780,69825498636343),(1781,4501537039771236974642),(1782,127008962674888),(1784,6789221573774105788470),(1785,6789217065226541760556),(1786,69217681669002059599462444),(1788,1153027619828375712),(1789,572024230268117079),(1790,42540468498610612043376402009982492742),(1791,572024229194113079),(1792,3837386668332997222408),(1793,3800484178484351311913),(1794,14499438109751106387972),(1795,887309743919513732),(1796,9076622342513851834518),(1797,572022031244574771),(1798,1315893708236805254329856215789287278739849222),(1799,571992890495377430),(1801,38387305919409498479984711),(1802,9076626847213795401767),(1803,454892702778163205),(1804,215510050996295),(1805,212947450041573385342862540804),(1806,160627567726412864958653021312499385942020),(1807,572010483352567839),(1808,436884902009823263),(1809,65289927305007552445276183),(1811,7969822186296669536391),(1812,569490805229620367418743758854),(1813,3726625139097782788121),(1814,17181802731),(1815,17181802707),(1816,436884902143983641),(1817,572010484896292944),(1818,584377824689863854081204355237),(1819,26598175997108993214586900),(1820,7969952822025367265413),(1821,572022031244836955),(1822,8032148663392491718352965956927494),(1825,999917878962077719),(1828,4686004471159463534630),(1829,4353854988144777797702),(1830,633883637574137179581516587142),(1831,609131789255712101706524459157),(1832,9445804952208547651729),(1835,65289853454972069885542553),(1837,4353931559784541732914),(1841,21103644591356310488466182758950109190),(1842,15436783718),(1844,3984965149811873849380),(1845,106179065827373837923690248959914928029700),(1846,2150175607069896720337866078683142),(1847,6789090952341407989793),(1848,436884902009741329),(1849,436884902009708561),(1850,144295842289536806560234485352461299482630),(1852,571992890495377446),(1853,118780098020886115820675078),(1855,35667112104275346490728470),(1856,1582191373794627758048966672064521),(1857,1582191373794258791636246970105860),(1858,7896021708000048857174),(1859,35667112131297494145056841),(1860,292185285143112391168226803750),(1861,436900846807162889),(1862,1153061709118496927),(1863,9408668240540568248489),(1864,9445795925764081000559),(1865,58337681387912967446831238),(1867,4685909892270431715390),(1868,1108014716520554662),(1869,8560158544446459527332),(1870,999917328065290387),(1871,127008962420909),(1872,982954919004746136508650536964),(1873,3837377668281373466660),(1874,1044958822568140969),(1876,4353900032388126613551),(1877,9445881489759491326086),(1878,7969822189595405746312),(1879,8523220017553987543176),(1881,1067479020399337635),(1882,9445881521098995540151),(1883,968391031162069145),(1884,64382716314359581811826824),(1885,32644834507274265884655636),(1886,77077212341178725563400278),(1887,106115020038291),(1888,125906430894243),(1889,140203102052525),(1890,17614096554156082120668578286408024070),(1892,139648513851476),(1895,7969822190145161576581),(1896,963856090687873089),(1897,1108014716453175462),(1898,74357719596934553291792550),(1899,1153052362330144913),(1900,70125113957525223174865041),(1901,70125113957525223174865049),(1902,7896071203610115440665),(1903,1144045712898310318),(1904,130306759041187),(1905,7084364974254185283648),(1906,1148555360443310255),(1907,486445391383437348),(1908,15053110669932885622814),(1910,33551713343930673396203566),(1911,1026920231715643492),(1912,9371761233896812986494),(1913,70126146975193350909526149),(1914,8449514110450958409861),(1915,572024229798092847),(1916,74357461130824696754151574),(1917,8449545644995675234437),(1918,70124486732196270763475077),(1919,8560118007651766509701),(1920,8560118009301034123397),(1921,8191322751510859112615),(1922,1107986675685277831),(1927,9076626847213796245663),(1928,130857454854279),(1929,31435650374687562141933576),(1930,4353895527688249614374),(1932,436897547266039825),(1933,869294245831483545),(1934,9076870068535265927331),(1935,1144042962843959422),(1937,69822255308815611099938950),(1938,64683877601354501627150358),(1940,70126146885079021728210964),(1942,140754267496621),(1943,8449581680390569533588),(1944,941344691298836612),(1945,900812295256481924),(1946,6789217068525546537093),(1947,6789217068525546578053),(1949,139653010940062),(1951,9445858995953294614624),(1952,980477830443131674940632449030),(1953,1112518866104737967),(1954,463901001746030614),(1956,74356059205296692592320662),(1957,119988322805682997972582406),(1958,963835197349601287),(1960,1744480360882367976155257424183302),(1961,17181917419),(1962,7895778474032584220734),(1963,1058471821681655972),(1964,3246771085906261729288),(1966,819750800968704165),(1967,13540261456164526620678),(1968,3579064689608527888401),(1969,572024230804963375),(1970,128655075549238),(1971,454896551270391828),(1972,116004383006740),(1973,48384216080403),(1974,31435797948646747076239365),(1975,396363501956145177),(1976,38387195193896963911598121),(1977,31435650374687562276347921),(1978,17181917389),(1979,963870937719185494),(1981,391847256133115929),(1983,7896161296494189248577),(1984,973047470382525619916536594436),(1985,54429986775078),(1986,35666558697448435058401305),(1987,1026937274548166740),(1989,828761848245624985),(1990,1026919682362122292),(1991,106115020169379),(1993,531454995149824019),(1994,3837377660033761067016),(1995,486445391383273517),(1996,3246910701343672049672),(1997,1067465273147490344),(1998,55529699713069),(1999,69825901027369),(2000,1582206226354241226135316910358532),(2001,83017289097254),(2002,90716957892709),(2003,1153058956982681644),(2004,100617462030500),(2005,8744711566221127163988),(2006,17047494782),(2007,17046683744),(2008,14227865684),(2010,104465954168967),(2011,38387748641263419956830278),(2012,1108004270019068039),(2013,17181917413),(2014,122602056777760),(2016,15034130528),(2017,1053968771273293926),(2020,15436882022),(2021,17047445630),(2022,17248821374),(2023,1148544911861424294),(2024,8634058123378244501636),(2025,1053968221517553861),(2027,101553347939365898913644560),(2028,579421832369809290518511001762),(2029,125357748199465),(2030,1144014922814005374),(2031,954868679756455989),(2032,9408947492308324499622),(2034,8560118005452541141029),(2035,4766589109642071602924424840478726),(2036,1053967671761666148),(2037,7896030721796641857622),(2038,783714856385847430),(2039,4353827965996116385811),(2040,6789090952340601839637),(2041,38387933203288546393972774),(2042,869290396399902854),(2043,1416263397509954253663455898288411655410941958),(2044,8707894651364685750405),(2045,9445795942808658911377),(2046,455608181404310030357679816764),(2047,8264956589474239889504),(2048,9408668240540568117401),(2049,8523251546599669833878),(2051,4990047236500454856520821634154630),(2053,98966516015124),(2054,98966516703297),(2055,55616823408919120069165201),(2056,292763116193030185),(2060,1143998427992055934),(2061,38386973792431835131060230),(2064,64684320566446237181689942),(2065,455614528965879823710009999493),(2066,7822234731705210650708),(2070,9999753269),(2071,1338772745269375909803418336673796),(2072,455617249196601954610082660485),(2074,1947304460244021115265403127529478),(2075,55616823449457564566225030),(2076,455614226734465457947457683590),(2077,98966516015165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac0b781891b01 0x100c1b985570286 0x1d6c4c7416f8222 0x5bc5478393148f) (w 0x100c047899f0c16 0x223c48a891b0222 0x308c48c416f8b56 0x2a0e201853294a3)) (q (w 0x2b663c787ab1bad 0x2d1e0ec8331087d 0x1ecc7fb870707ba 0x2abc234846f15b2) (w 0xf7632286970c1e 0xf744938a3b14a1 0x182c5238393042a 0x23c0b789251506))) (q (q (w 0x245448d81110806 0x80c48f85ab111e 0x267a0b7c3e90536 0x100c47e87b70a3e) (w 0x26dc5bc893c8407 0x8244f3874516c2 0x3d540aa82030c26 0x2f3c54647458806)) (q (w 0x1a94258851a922b 0x1d1c3a4891513ca 0x146e2018f550f6a 0x94c09e80d31161) (w 0x201c49e881b158e 0xccc195832d14f6 0x3d5410a8bab02f2 0x185c28e840311fa)))) (q (q (q (w 0xfa48ac6a50c26 0x20c349868b0976 0x19c3d9893d0e0a 0x9943c98b61136e) (w 0xdc41cf89b11162 0x1d941ad875b06e6 0x27944f389150726 0x1d1428d86130412)) (q (w 0x100c0aa89f71eaa 0xfa414d80310222 0x1f0c0b78f7f02de 0xa6c201803102de) (w 0x28ec27d88fa82df 0x242423b860b0c2e 0x100c0aa85750412 0x5bc47689010b56))) (q (q (w 0x80a1f4c08f0536 0xfa448182038c26 0x24042d588f70536 0x2fc504416f82de) (w 0xfa6705839e8537 0xe841358dd9080d 0x227c4bf8b0d073e 0x262c51d84b288ef)) (q (w 0x182c4c185ab185e 0x262a259c613130a 0x50c4d58ab51f3e 0x271a25dc8a10aae) (w 0x291c25989490222 0x182c30989850976 0x55423b803112c2 0x260c01885ab12c2))))) (q (q (q (q (w 0x2f245c2447791ea 0x160c4c58a3b12fa 0x14cc3058613130a 0x55423b89890d4a) (w 0x16ac4b0889f12f2 0x324a23bc9830062 0x103423b44b384de 0xc44898961011e)) (q (w 0x124c721416f82de 0x9bc34f86831496 0x3edc3ee87b688ef 0x1ba44bd44bb983e) (w 0x146e2d48bc889f7 0xfa299c1151a25 0x3cc666458380ce 0x150c2a3813c8d17))) (q (q (w 0x12ee2cb84ba8e8b 0x5ca3e1c4830ce9 0x18140b747dd8062 0xe9a4cfced1122b) (w 0x10a44c743a789fe 0x181448487870dea 0x1bd62f98fd28853 0x1f1420182090851)) (q (w 0x23c2ba803102aa 0x5bc30288ed02de 0x2ad424e89ce82df 0x5be0b7899e8413) (w 0x20fc43f852d0fed 0xc2c33d84298e1a 0x27f42bd87b70c7a 0x1d243c78791073e)))) (q (q (q (w 0x184c2018dff0e96 0xdc422d452d8b42 0x267e71187b48f8b 0x5be0b7891511e9) (w 0x167c35084951d11 0x117407481828b3f 0x29a401e8243097a 0x37b43568d9f1592)) (q (w 0x1d643b1808f0dfe 0x31c449f837907ae 0x261c2018c2f13da 0x5bc01889711246) (w 0x8ac1f68c1081d3 0x248c4c380e913d6 0x3a60b7803112e2 0x156c121825709e5))) (q (q (w 0x1bfc6f689691b3e 0x12f45df89ea897b 0x27b407480ed01ca 0x22f4638893f185e) (w 0x248c01889710806 0x5da074c16f130e 0x5de201869f070e 0x12f64918d53130d)) (q (w 0x258a48acb97127e 0x10fa2c3c12b0b0e 0x130619682270982 0x130449f8ac7098d) (w 0x1d9c20185570b0e 0x1c145f689b88983 0x99c6138b0308d2 0xe4c4e2821504ca)))))) (q (q (q (q (q (w 0x27ac64d84c113c6 0x27b4201808f122a 0x248c4c389db02ee 0x268445d803112e2) (w 0x1d9c3b181551392 0x5bc07489590eb2 0x5bc0748959050a 0x7060b781c081d3)) (q (w 0x130625e8e9f127d 0x1e4c5838e231bfd 0x261c20188bd0412 0x5fc62b85848413) (w 0x9ac0298b190222 0x2c9c15189050396 0x89c6ed843f14f2 0x100c45d89a1065a))) (q (q (w 0x278c0ef89b8898f 0x1bcc03380188b0b 0xa8c0e5821502fe 0x20ec1998b19087e) (w 0x4e409b86190c8e 0x2c1c6ff87530256 0x23c482879306ca 0x25c420188bb1392)) (q (w 0x2b1c4c389230062 0x99c2c2816f127e 0x268445d89c504d6 0x261c4f184c70a86) (w 0x23c01889711246 0x8244fb828502de 0x256426089eb1936 0x27b404780e90382)))) (q (q (q (w 0x248c4c389db02ee 0x268445d803112e2 0x23e0b781551392 0x36ac56e81530729) (w 0x1ba44eb40e9920a 0x5bc7e0808e82a7 0x269c10e837e811f 0x200c5fb80fb1f02)) (q (w 0x10e419483310fe6 0x200a0b7c3f31c3e 0x25820e0c7eb1ce2 0x2b746f8417382e6) (w 0x934499420991e6 0x23cc1048add047a 0xa164a383d30413 0x26aa0b9c03102e5))) (q (q (w 0x155c0a1818300e2 0xa12260c3d3020a 0x5ce018808f02e6 0x24dc44989312035) (w 0xc946194285925e 0x39e421c8c1104ca 0x5ec35c84c78806 0x9947f2417b87e6)) (q (w 0x100c73c84391822 0x5ee0bd83f30d72 0x8c440b89a50fd5 0x383c608813d043a) (w 0x74407d80f311fa 0x100c1ae843b0702 0x15d40aa817b07e6 0xfcc35e84c682f7))))) (q (q (q (q (w 0x5ee0bd85d100e2 0x1fc440d8d190279 0xdfc07d80f3043a 0x25e40aa83f10702) (w 0xd744c88575113e 0x262a2c2c40d098f 0x307c3db84bb0cf6 0x19ec57544bb8c26)) (q (w 0x184c60f87b70976 0x12ec20984068977 0x184c7db8b130272 0x227c2c285d1130a) (w 0x554142817b12fe 0x5ee0b98595011e 0x35410e822f01fd 0xfcc1c08e0f1822))) (q (q (w 0x260c45989991276 0x5cc1ae815502f6 0x10fc14d863e82f7 0x3e04138880703b2) (w 0x376409e88171036 0xe0c07d80f31b52 0x100c47e835d0522 0x205a2c2ce791c1e)) (q (w 0x159c09e802b1712 0x23f41be868b1bb2 0x8e4416881a8b0f 0x388407d80f3027a) (w 0x16140fd85870702 0xb4c1ae82910cba 0x161673c8e0f0806 0x126c3f98b1917a1)))) (q (q (q (w 0x1fac427827104e6 0x4f440b881b1032 0x161e20188fd1bb2 0x20b628f851d0f6d) (w 0x14351882f0471 0x100c41688fd0b0e 0x8d41da400583f6 0x159423483b48473)) (q (w 0x369400280f30a8e 0x383c169829102aa 0x2c9411c8a9f1cf2 0x55447e8585105a) (w 0x100c0bd8595011e 0x162e3857502e6 0x2c82101c2030b09 0x14b414a89fd03b2))) (q (q (w 0x2d2c07d83b5986e 0x16547aa84a506ba 0xed22b2c403105a 0x80c2b28aa70472) (w 0x5ec0aa8f55105a 0x100c1ae85951696 0x142e884a502e6 0x302c6644005811e)) (q (w 0x80e12585f70c0e 0x23d41018c231311 0x159610188f4876b 0x1fc440d8dd90279) (w 0x20be0798ddc8b0f 0x8d44178587160d 0x15944c484690442 0x15d42e3897d076a))))))) (q (q (q (q (q (q (w 0x227c4bc808f02aa 0x103425d483b8b2a 0x20ec2e889851f6e 0x16540b9808f000a) (w 0x270480d400582f6 0x144c188b31332 0xc2c0148c04800b 0x206c402880701fa)) (q (w 0x20b406a813d102e 0x206c185880682f7 0x158c3a487450f66 0x24d20bdc82d02f6) (w 0x76478c843f0662 0x158c01485868977 0x1d441b383690ac2 0x376425d817b073e))) (q (q (w 0x2c1c20188fd1b4a 0xe5225dc57502aa 0xf4c515483b90ea 0xe541268488909f) (w 0x21d608883d3109e 0x2a541c781051119 0x24561e9835b1e6e 0xe341ca81150911)) (q (w 0x16542e384ba8913 0xe7a25dc173000a 0x3edc3db8b0d0cf6 0x24de2018613052a) (w 0xf4c0888add2041 0x269e4ab890312c7 0x12ec2e884a5126e 0x5cc0028595011e)))) (q (q (q (w 0x181c6058cca8977 0x15e24d5c24b0bee 0x34643d981fb0616 0x100c4168793193e) (w 0x5544d5895b1846 0x5cc25d8595011e 0x144a7894b0aea 0x15e600288f10b8e)) (q (w 0x91c1ca816b0911 0x23c018857907a6 0x2b0c41d45798976 0x255c1e98963048e) (w 0x174425289371077 0x142ca808f0af2 0xe5225dc4bb02e6 0x260448b4579849a))) (q (q (w 0x25244c0ca95150a 0x23c25d89b194ee 0x409445644bb800a 0xf4c54a8a85116a) (w 0x12ec4e3c955138b 0xa12002c08f000a 0x20b447e8da502de 0x385a0b7c4030b56)) (q (w 0x5bc0b9428581f6 0x3ec11c8aa682df 0x10fc05f863e8473 0x9c440384bb83b2) (w 0x376409e85871036 0x383c47e8da50d16 0x100c2d5882d1cf2 0x5540b785850472))))) (q (q (q (q (w 0x15d42d58173011e 0x1254185846a82df 0x27f47db87b703b2 0x23f4309852d126e) (w 0x8e620185ab105a 0x39e40b78f55186e 0x5cc20180310b56 0xca4646813c82df)) (q (w 0x9c621c8e210662 0xa6a235c6b51635 0xa6e21f863f060a 0x9c2296c6171679) (w 0x225c0aa8b0715a6 0x15d4201892b12a2 0x1584239881284e3 0x16163a883670ac6))) (q (q (w 0x5ee1cf817b0741 0x14b40bd836904e1 0x24ac5a3889702aa 0x9c62ba84030b56) (w 0x100c30982391c91 0x204e4d588f08473 0x5ee25d852d02f5 0xda42c249378806)) (q (w 0x225c409895b126e 0x255c13885ab1296 0x5540b7894b0472 0x5be0b9808f0062) (w 0x9c611c8453184d 0x204e1ad884f1229 0x16ac47e827102f5 0x21d44b1417b8806)))) (q (q (q (w 0x240c126848884e3 0x2a1454a8271111a 0x3d5411c427187a6 0xe8409582710aea) (w 0x23c20185ab1026 0x5be0b9816f0062 0x25f211cc4c71309 0x9cc1da898b08d6)) (q (w 0x9c613285ab03f6 0x2a9c32f87930ea5 0x161c0798547105e 0x23d41018989050a) (w 0x16ac1ae889f12f2 0x8e44978271125e 0x307c0478155130a 0x101a11cc9910256))) (q (q (w 0x184c09c87b70616 0x55460f89910472 0x8e62d5889f12fe 0x2eb2138c5ab1845) (w 0x103411c43b58d2e 0x26c40b78173000a 0x2552002c08f02de 0x27044cc88b32036)) (q (w 0x23c0028983138a 0xf4c1238f8a800b 0x3ab406581f682df 0x9c50e4173830e) (w 0x23dc0ec830103f6 0x10ec21c8c1101aa 0x383c6d0882d1c3e 0xd7420183811cf2)))))) (q (q (q (q (q (w 0x1f7400280310c0a 0x33d44d3423987da 0x1404782390b82 0x23c43028004880f) (w 0x50c3e242398472 0x60402580650a42 0x11ae1e98119030e 0x1302244c1bb0c61)) (q (w 0x14841a844c1801e 0x1a1415e435187a6 0x38e40b982b30942 0x3ee422d816d049a) (w 0x1d6c1b88b3f0b1a 0x11ac24484c106a2 0x153c30285730be6 0x101c42683d30232))) (q (q (w 0x5b611c8005011e 0x160b685bb0009 0x26020b6c6a3162d 0x68c620417387a6) (w 0x10e421d83010176 0xd463288f568473 0xe42203c6450ea5 0x8e2235c373020a)) (q (w 0x5544c88e7907da 0x261c20188bb1392 0x8e6018800512e2 0x4445428fff0729) (w 0x2564244c90507a6 0x16002808f0472 0x307c05d830112d5 0x702047c4390876)))) (q (q (q (w 0xfdc04741c1843a 0x388460880fb01e6 0x26b4463811d0702 0xc44bb835d13aa) (w 0x3b24002898d13de 0x476002890b000a 0xe4a11cc35b1721 0x9bc11c8b97104e)) (q (w 0x12943548aa513ea 0x131e1f789448983 0x13044df86b7146a 0x17dc3038f1f0ca2) (w 0x14864c6890b0222 0x26b446381551709 0x1a944f785ab023a 0xfdc0bc4587800a))) (q (q (w 0x5e62d589d5118e 0xfdc3588c3b1d31 0xd6c3ad823913ea 0x1c4439b42398726) (w 0x14a451c89f50d62 0x10dc069863f0b0a 0x5e444183250862 0x3c7c11c821504a6)) (q (w 0x131c37c8ac70bee 0x4443038587137e 0x257c4d688c702aa 0xc44bb85ab023a) (w 0x242c002898d13de 0x4744af852113e6 0x144f0803112ee 0x148619689ae898f))))) (q (q (q (q (w 0x26fc35b8a35128a 0x181c78f86510982 0x1306088898d0bee 0xe8474187450e4d) (w 0x161440d83f7073e 0x220c19580d3100e 0x8e410a825302f2 0x2b1c2fb86071e3e)) (q (w 0x161c4df8521128a 0x55408884c113e6 0x257c4ea89ad118e 0x131c7108e73023a) (w 0x25dc4c689e10b56 0x242c00289ef0062 0x1ba478f4031800a 0x2d0c48e857282f3))) (q (q (w 0x2884018423988fe 0x220a018c0051252 0x2a545428ef1115a 0x257c01884c187a6) (w 0xe52002c005023a 0x23a018c11504b2 0x23e013899101aa 0x4767108ec51ce9)) (q (w 0x131e2dc8c3511c1 0x1144598b7b110d 0x26645b988d68a43 0x1ed222bc45708a6) (w 0x316a2c3c7910c1e 0x349c7454685842a 0x14846d4901a8e4f 0x148600284c708ae)))) (q (q (q (w 0x14844728d1113b5 0xa6c3d94521800a 0x17dc37487a08f8b 0x1e823eec6070f4e) (w 0x159a409c6070bee 0x151c0c5482788de 0x1c2442c484d8a8a 0x1462d88d48e13)) (q (w 0x332243ac5211306 0x284a48ac6070bee 0x197c417491d8442 0x1c2c4c5465f86da) (w 0x3d2c4c487f318a2 0x25e44bf822b19aa 0x20844264937913e 0xafc11083eb0fde))) (q (q (w 0x1be42b282f31312 0x244c1f8892f14fe 0x1ecc3da8617126e 0xdec3a484630056) (w 0x2fdc2b185671ed6 0x3e410a889f12f2 0x1446a89870b5a 0xdee290898310ea)) (q (w 0x1faa2b2c3090cfd 0x8a466a88031ed6 0x227c4bc897f0432 0x260c4c385ad01f2) (w 0x1c9c0af482191aa 0x205c40181d502ca 0x88411a865f0fd6 0x208448982031312)))))))) (q (q (q (q (q (q (q (w 0x10446b483f1125e 0x1cac3c9840d081e 0x3e444f897912fe 0x261c4c188d50b5a) (w 0x21d41bd80050a42 0x335c4328fd68407 0x5ec469437b8fee 0xe541c983c506b6)) (q (w 0x93c208c8cd11a2 0x233a290c8d1119a 0x352412a865f9aa6 0x682393c0050522) (w 0x94c32f41a187ba 0xefc3a088d88cbf 0x1d941c7472b8f0e 0x197c39583db14d2))) (q (q (w 0x1ac44718787093a 0x236c0d088e9052a 0x221c46b88dd1756 0xa444728d49186a) (w 0x1439388e70d4a 0x197e3c5871e852b 0x80c46883fd0529 0x351c4654295800a)) (q (w 0x3bdc2388d2303f2 0x237462888e91fee 0x118c296888711ae 0x158c3a487b50ace) (w 0x3744776472781da 0x1a940d0846f0cca 0x1d343d9872711ce 0x12ec2b385630e92)))) (q (q (q (w 0x341c44388d711ba 0x30d410188d101da 0xff414a800511ca 0x234c2c2817a8343) (w 0x34c1b9838f078a 0x239c11e824d11b2 0x235c46885210822 0x239461a88cd110e)) (q (w 0xe7c4694295800a 0x23a434882650506 0x9c41ee870511b6 0x239c3da87b311c6) (w 0x1c9c3a887490a86 0x235c46e84bb0ac6 0xff446680ed110e 0x239461a81a1052a))) (q (q (w 0x686002820311a2 0x253a14aca951a8d 0x17468b83dd94d6 0x225c0de81631cf6) (w 0x1a540eb85ad1296 0x4fc1b28d388a43 0x1ecc38287370a42 0x1be4411818b0f26)) (q (w 0x24ac40388031032 0xc94196832b1c7a 0x254444b8e310976 0x18fc294852d05de) (w 0x16b40eb86390c26 0x16b47b583fd0317 0x148610189590342 0x14b43c983ef0f89))))) (q (q (q (q (w 0x10ec4a888970b0b 0x75c2d683fd12b2 0x80c4ac81a10a42 0x1a462d68d4c8a43) (w 0x1aac2508ce50b15 0x16b43d987050e6e 0x12aa393c60b03ae 0x267449e8ff71d3e)) (q (w 0x1a442d686f10e4e 0xccc1968325145a 0x12ae30981d7087e 0x32aa393cc811281) (w 0x58c14f813f01ee 0x1a542d6836d02ca 0x1b1c39386f90e6e 0xcb41928ce10d86))) (q (q (w 0x1fcc40c85290c26 0x75c34883330656 0x1e4c3d9870500ba 0x1c343718b228d8f) (w 0x1ecc36384e1134a 0x21f4400886f065a 0x1a44199832b0132 0x12ac295879303ae)) (q (w 0x129402e852b0baa 0x1e4c0eb843f0a52 0x39ec3a68bb68957 0x16b434f85670ac2) (w 0x138421487b289c3 0x125c26c84db09fa 0x217c3c984ab0a62 0x20044018613101e)))) (q (q (q (w 0x14b431c863f0fe6 0x16b417788690d22 0x75c21f83330656 0x12ae0d08521000a) (w 0x36ba26cc32d1941 0x217c40488010f1e 0x2eaa270c53110c2 0x246c2c246c78d4e)) (q (w 0x16b4255843b111e 0x2822255c1a103ae 0xfbc2c2c7931aa2 0x20b4148843b087e) (w 0x12ac2d68f190a5a 0x1c9e0d081d70d22 0x58c1028273027d 0x18416b88190fde))) (q (q (w 0xc1414d87f30852 0x1d443a4874d0f66 0x13f46a2856101ee 0x3dac6d284e109b6) (w 0x18fc29682ef105a 0x10fc51686390c26 0xa442d684bb03ae 0x12ac39381d70d22)) (q (w 0xf14503413f8342 0xff409f429b86de 0xb5e1e28a94827f 0x12ae1b783c5071d) (w 0x1cda26dcf0f206d 0x1c7c2ea84c3097e 0x325a270c78b0e82 0x278c2a1861b1336)))))) (q (q (q (q (q (w 0x647b680d309c2 0x2e5c6aa82531936 0xdbc61a8393158e 0x1be43c9829b1246) (w 0x34a430e44e1927e 0xccc19584e101da 0xa6c49188bb064a 0x1ecc38287b5127e)) (q (w 0x1872270cc350f26 0x1c7e1518dd102ba 0x1a5464d86511469 0x17dc30389d70e3e) (w 0x138421f81d3039a 0x30d445d87b30f6a 0x248c48281a1000a 0x148449f87930536))) (q (q (w 0x3a2270c3fd027e 0x131415b40e99586 0x263c2c985d50986 0x1872262c75b0ece) (w 0xe4c07681651632 0x22ec21f8325098a 0x1872262c60b186a 0x91c26281d302ae)) (q (w 0xc2c4f180e907b6 0x1ed45da812b04ca 0x35fc5838c9f0f66 0x25c4201879306ca) (w 0x22ec290893f09c2 0x4fc0d08005186a 0x2a546d5838e81d3 0x12f4270c36f078a)))) (q (q (q (w 0x1c7e1f7843a897b 0x325a393c9710806 0x1d2c1b387b30616 0x3c40ab83a1073a) (w 0x2ee41cf436781ee 0x1ecc3da861d0616 0x74c0e683671786 0x12f44b884030e4e)) (q (w 0x30d445d852101d2 0x3a609f81a1000a 0x1454284831d145d 0x14b43e2413f98d2) (w 0x17435482a28343 0x1ed428e81a0863b 0xd9e07b8d428343 0x12f65cb87651469))) (q (q (w 0x3a228ac0451ea1 0x14763d4842f0aba 0x1582290c0370915 0xb3417c47278ea2) (w 0x66c2fb80a11dc2 0x200c237870885f3 0x8343f587ef11ce 0x158c231802b0a8e)) (q (w 0x221c10a84bb0ace 0x7e468388dd11ae 0x34645b087b3119e 0x232c6a380ed0f26) (w 0xa441fe8d49186a 0x1ea4002851d042a 0x1d440bd4709885e 0xa541e288d30ac6))))) (q (q (q (q (w 0x232c2ae820301da 0x143848c35119a 0x1c24208842f0f52 0x10bc2ae8203000a) (w 0x5ee28e82150f52 0x16b40eb8e371c61 0x8541488d4901da 0x5ec21787a9000a)) (q (w 0x68214ac51d07fa 0xb6c21f41a18f26 0x6860d081d7145a 0xa540eb86910b5a) (w 0x5ee28e83fd02f6 0xa640b280f10315 0x75c28e83fd087e 0x80c0bd88d10b5a))) (q (q (w 0x10bc3d480050aba 0x16b40eb81a08317 0x234444b818b07fa 0x80c002851d02f6) (w 0x5ee3d4842f0aba 0x1eca0c5c24515e1 0x36aa0d0cc9f1a2a 0x8544828d4905f2)) (q (w 0x80c4ac893f01d2 0x140bd82910aba 0xff45b0842f0f52 0x10460e98802852b) (w 0x131401381d30c39 0x7ec18589e3046e 0x2ed4095812d04ca 0x327c6bf87b30f6a)))) (q (q (q (w 0x25c43c98365160e 0x30d41fe80e90536 0x268445d893f048e 0x80c4ac800511ca) (w 0x248c3d4842f0aba 0x26ba0e9c17b052a 0x25c41f783651a16 0x74c1fe80e909c2)) (q (w 0x10bc2ae820312b2 0x5ec14a89230f52 0x94c120888081d3 0x93443d41d3921a) (w 0x74e0e98247047a 0xb6016803b09a9 0x2a3a11bc789173d 0x9344464295849e))) (q (q (w 0x166474344c591da 0x116433e44d58a86 0x1af453a44e188aa 0x201c2328b108a3b) (w 0x4ec40b881b1012 0x338c4d2888501a6 0x16bc34e8215047a 0x1a445cd83908d23)) (q (w 0x12542a185af1e6e 0x20b43d98ef70e0e 0x12542a185af0afe 0x19f230dc61b0c32) (w 0x125430d87470f56 0xe5c7a68f7715f2 0x186e34e85af06de 0x2ac408a810508bd))))))) (q (q (q (q (q (q (w 0x5245d78b831982 0x1a461b785c50f16 0x2982384c46f0ac1 0x5245d786911562) (w 0x1a461b785c50f16 0x128a19fc103067d 0x1c428e81830292 0x3b64056451d8b9e)) (q (w 0x3aa395c6bd1666 0xad20a5c14b031a 0x1af4599872b0502 0x1eae2868490831b) (w 0x9e23e2c05d0541 0x9e61f281ff83fe 0x3102403c1cd1b1d 0x17c447f4821834e))) (q (q (w 0x23fa426c6ef1047 0x1e9a42fc79b0f3a 0x32942fe885f109a 0x540068ac4909b) (w 0x1e6c3ce85fd10c3 0x1b146c248659f4e 0x73420846c58cce 0x196e368865a8823)) (q (w 0x2902368c78b169d 0x341c6ce40438086 0x38141d048759a52 0x1340a780ac9237) (w 0x25461b18380926f 0x1ac159496381e6 0xf1c615885a92d7 0xdbc6d3497f9272)))) (q (q (q (w 0xc6618c85269303 0xefa293c65d1ae1 0x1e047f043bf8f12 0x269e2fc8b5c931f) (w 0xcfa263c633098d 0x1a460f433f8222 0x264603489909357 0x3262380c6530e01)) (q (w 0xf4c79b49b18d56 0x278e1e389f8939f 0x38e24fbc77b1e29 0x12466f49f98b9a) (w 0x13563bd84d49427 0x52a50ec3c71509 0x1f6c755414b86ee 0x28ae0348bd29443))) (q (q (w 0x3e6a51dc75b1681 0xdd40644a418a26 0x291e1e68c948193 0x1daa528c0112071) (w 0x1ddc7db476b8efe 0x12ce34d84b294c3 0x408a34dc73f1fe5 0xf1c673473f800e)) (q (w 0x1abe357900694eb 0x274a369c0070da5 0x1e242e149d3800e 0x29de0e18a8a8b87) (w 0xe9a53cc4591b95 0xf1c34843a78a32 0x1a463ef88648a33 0x136a2cfc77b0b3d))))) (q (q (q (q (w 0x44c1d444db9e0a 0xe1e3bb83868753 0x146a214c51f0851 0x10dc5ff451b8d4e) (w 0xdee6d4837a8d4f 0x8320e0c3f30381 0x1f84684420d8486 0x3263c480c88487)) (q (w 0x29823bbc785148d 0x1df425948658b2e 0x1abe3c486ae8967 0x31fa369c7890da5) (w 0x16a45d54a478d46 0xea603883a88b53 0x23a23bc77d08ed 0x8bc0e0408f86fa))) (q (q (w 0x10e405d88208383 0x25fc65248218876 0x20843da497f9272 0x2986416888b0f26) (w 0x6ac0d48b0d0741 0x11c623885668357 0xd943c98279193d 0x34843a583a084f3)) (q (w 0x9844784a7b8346 0x2a2e54a888c9507 0xf4c1b981d30729 0x3502427c84f0222) (w 0x2bd2546c00d002e 0xe46a04a8f878a 0xe3c54a8fb5029a 0xf14547878b071a)))) (q (q (q (w 0xf143c48ef8951f 0x2b163c98d1a953f 0x9e4386883710fd 0x2c3c3d9830b0d96) (w 0x1a0213cc365193e 0xea241bc049008e 0x14742e786bd005a 0xea670a829c805b)) (q (w 0x2b6608a82590721 0x45447685c31119 0x23622e1c111020a 0x116a575c121021a) (w 0x1af47524af1807a 0xe341b88d5695eb 0x267c5834b03872a 0x1a4101499f8f26))) (q (q (w 0x6863bc81a09643 0xf6a593c6e90019 0x168c52b4b3d848e 0xdbc1e383588b47) (w 0x29d4120829294af 0x84a120c93b143a 0x3a447042138456 0x1db43d4842f000a)) (q (w 0x16bc23487b88527 0x11a42ff88fa943b 0x1c46c42138426 0x1f3c0ee4a75801e) (w 0x2ec69087cf866a 0x1ecc21c843b060a 0x2ef416e8ce2967f 0xa4c2ff88ca9683)))))) (q (q (q (q (q (w 0x7740498334969f 0x8c45f48825107a 0x3a8c05d8221046a 0x1ce20eec4390876) (w 0x1edc382833599a2 0x72c32085f10c16 0x1f7c21c843b064a 0x216a412c5370b9e)) (q (w 0xf1c1b7838d0a2e 0xcb441245178b5e 0x145c47d897f0872 0x17fc47845179272) (w 0x216a28bc517107b 0xb447d45c38b86 0x170c48484a30c36 0xf1c49c88ed0a32))) (q (q (w 0x20f43b687a9085e 0x2094109402d8a2e 0x982109cc710d4a 0x84e21782130bfe) (w 0x17fc47b888b03b9 0xdf42af41dd8c66 0x20bc0ee85670ac2 0x77635185af08d2)) (q (w 0x22a41e681db0a39 0x2c34690882116a2 0x3b407d874b06c2 0x8c4194838506fe) (w 0x2ec4b1882d0c66 0x76e3b684390876 0x76e0ed88250d21 0x17fc4768af511dd)))) (q (q (q (w 0x76c1f986910a6e 0xa4c016821303ba 0x241a016cb4f07fa 0xb6149802d0bfe) (w 0x1db40bb845519b9 0x10fc192833482ef 0x14dc32081cb0be2 0x76e3ef86910b9e)) (q (w 0x10a0eec5ff11e5 0x10fc151826b14f6 0x1db4113832d053a 0x1fda021c82d0d4a) (w 0x126c5888b071a0a 0x1c3443c887f101e 0x16bc23481df162e 0x102441688fd02ee))) (q (q (w 0x10c0ed876d0d4a 0xa4c3198b4f03ba 0x1db43da860b0e0a 0x10e3b68c6d0f26) (w 0x5de01681dd0525 0x1ecc69083050f9d 0x29ec81a41db8176 0x23f4416876d0876)) (q (w 0x5dc1fe82930c66 0x77e2ff88ec83bb 0x29ec3a58be71881 0x10e421d80bb03b6) (w 0x7743b688fd105a 0xb402182930c66 0x21320bbc17707fa 0xfb441e41db909e))))) (q (q (q (q (w 0xfbc0ef87df03b6 0xa4c5a7804302ee 0xa4a016c02d07fa 0xb448380438bfe) (w 0x5de3b68b3e805b 0xb4021c0431201 0x3ec1178384805b 0x1db42ff8a6083b7)) (q (w 0x10e419482930c66 0x1e4c0bb41dd87fa 0xa4c31981dd07fa 0x77635b8d0882ef) (w 0x370c2ff83fd14c1 0x5dc3b682930c66 0x84e71a866e82ef 0x35b2182c5110a41))) (q (q (w 0xcd6003808304a6 0x23fa28bc23d0725 0x17fc07445198dd2 0x1f7c426451d8eda) (w 0x14763b680e90a3a 0x17fc2fe885f1609 0x354c2ff88ee8a43 0x1db4074852103be)) (q (w 0x2f0c30e87b483bf 0x224c2c245c38eda 0x2c3a290c82d0a42 0x39ec2c2c36b0586) (w 0x20b420885c31b4a 0x73431985210652 0x3a4148843b0176 0x16cc0ef83fd0872)))) (q (q (q (w 0x12aa0e6c51d0eda 0x23f467e889b01da 0x77c2d983fd039a 0x734688883c839b) (w 0x23ca0e6c76d01d2 0x3dc23841df878a 0xb9c01280788823 0x46c6a0402585d2)) (q (w 0x11c61e2839485d3 0x392a28ec11b0ff9 0x6c46b945218ee2 0x6946ae45c3835a) (w 0x192436282048c37 0x85c1348cd28c3b 0x1b167de87ca8d23 0x1e0c4b887d303ae))) (q (q (w 0x1d2e0e68b6b15c2 0x1c4c3e7c0151519 0x1f4c30387c90bc6 0x20961b787830ffb) (w 0x1e0c7ba85e30c11 0x2dac2ae87d315c2 0x319c5b58825039a 0xfdc3a5836f039a)) (q (w 0xbe417445e387ea 0xba612a8b970de6 0x1e0c17cc7d30d89 0x2dac570895903ae) (w 0x178e2f183f5039a 0x1e145b587fd1205 0x25bc1b781cd18ce 0xfdc1fa85e312ae))))))))) (q (q (q (q (q (q (q (q (w 0x179c2ad45e38b66 0xa3400982110ed2 0x1e9c3678f648423 0x179e27c87ce8ab7) (w 0x1d2e2ff83f711e5 0x23cc305855b0f99 0x16744b881d70c72 0x1d2c1fb81cd16d6)) (q (w 0x179a2adc7d307ea 0x1b3e7ba87a70d9e 0xeec1e083c50421 0x2ae438c881f06de) (w 0x1f4c3e587c90c16 0x2dac2ba83f50aba 0x8462ad8785039a 0x156e30587d30f95))) (q (q (w 0x84441e474b9ae6 0xfd436247cf8bc6 0x1f4c4a3878516d6 0xfdc3e7895903ae) (w 0x7342f1859d0422 0xe4c59e838e8423 0xfb46b482108bc7 0x1bf456442118422)) (q (w 0xfdc4bb46c58a1a 0x3eb23e7c1cd0422 0x1e9a3fec211039a 0x348a40fc1cd16d6) (w 0x2dc28a80030002 0x231c22081bd02ca 0xe5c10881cd13aa 0xfec1fc85ad03ae)))) (q (q (q (w 0x1be45d489448003 0x6f45478928837b 0x1f3c1b789e9103e 0x27bc1fa8b6b03ae) (w 0x6f60e682110ffa 0x6f42dec3ef0b79 0x6f60e6821116d6 0x6f43fecd6912bd)) (q (w 0x257c1f68211039a 0x6f610881cd037a 0x207e0de81cd16b1 0x12fc19e86d50e6d) (w 0x52c3b485d50986 0x220c3a085570cbe 0x2ea44a2851d158e 0x17dc78f800101da))) (q (q (w 0x5543038a8f1252 0x2dac46483f50aba 0xdbc0e689e90f16 0x207c31981d70f9e) (w 0x8440e6890b0422 0x232417489f28003 0x335428a42e99216 0x9a44fa433d82be)) (q (w 0x8546ea87ef053a 0x1641c989bf0fe6 0xcf467f80ed00ba 0xba43528f6d1ed6) (w 0xfe41fd83ef128a 0x242c30385f71e3e 0x10c44d689d5118e 0x24a43c583970866))))) (q (q (q (q (w 0x16b43e7836f151e 0x8441fa89e916d6 0x8440008faf039a 0x7343fe8001839a) (w 0x44af83ed0422 0x6f43d28211039a 0x1e9c2fb81788003 0x3f9a0bccb6b1eea)) (q (w 0xc0c30680bf09fa 0x309c31c863f1e3e 0x75c30385f70882 0x26b44ea88c71f5e) (w 0x8440e6890b0b86 0xe320dec0010b3a 0x12ac1e281091de2 0x1b0469f42e986de))) (q (q (w 0x13f430689f308d2 0x18e45cb8c271e3e 0x3b407885f70c7e 0x27544638b9d1f5e) (w 0x181c2ce87710a86 0xf841f789451216 0xdbc174892906ce 0x16740de84330f9e)) (q (w 0x8440e6890b0002 0xcf61f6895e8003 0x8440e681bd0002 0x10ea0deca2d0003) (w 0xa6c477421199e2 0x1be03784ce87c3 0x2f1433f86cb0409 0x3d4c2fe882287f7)))) (q (q (q (w 0x7343ea85ff16d6 0x130e3748cce897f 0x1e9c0008a2d02a5 0x17dc0e68b6b1eea) (w 0x12fc10884bf0fa6 0xb0418742118002 0x12fe2a08592861f 0x3eba28ec53b16d1)) (q (w 0x6f60e68211037a 0x27544bb8b8d1b2d 0x92401f4211935a 0x1f4c548406380c6) (w 0x170e75986728b3b 0x358228acdd90a29 0x21bc3f5836b0c3a 0x81230ec8011006))) (q (q (w 0xe9c3f782c706d6 0x29e4298866510c6 0x18fc2b0861109fa 0x1742af861d0c72) (w 0x3c42d98299052e 0xb1e1f088ec81e3 0x1e9c2fb83ef19a1 0x7340de8b6b0fa6)) (q (w 0x1b0443a8638874f 0x46c6f943e190d2 0x28bc03f80ac8a63 0x18765b5859c80ff) (w 0x6f41d38ca5039a 0x46c0848882874f 0x2dac7e685bc8cbf 0x16f60e683a7037a)))))) (q (q (q (q (q (w 0xc0450483670421 0x35fc1cf843f0976 0x44bb8b8d06ca 0x75c2d989d5118e) (w 0x6f42de83ef13de 0xf82108c1cd074e 0x181c2fb8f1f1a8a 0x27bc0eb85b30c7e)) (q (w 0x24a419583330b7a 0xe9c485821105d2 0x11bc73643e1839a 0x157c0b185610a2a) (w 0x27cc10a86a501e2 0xf840768b970726 0x275446383330656 0x17dc78f86c1135a))) (q (q (w 0x3dac1b383970c0e 0x242c17489290c72 0xfbc4a2821106de 0x16f44f781d7037a) (w 0x10fc2d981cd074e 0x7342de89ef03ae 0x3a82000c3a70002 0x419e40f1846a)) (q (w 0x60e683a7037a 0x1f9a0b1c2311dcd 0x8fc15a41bd83f6 0x1d9432885e6839b) (w 0xba61418fce8423 0x20aa19ec6bd15f9 0x1d843e8436786ee 0x181c7d587a6874f)))) (q (q (q (w 0x14561fb843a87c3 0x147e28f8f5f0e1d 0xee22dec1a51f31 0x1a022f3c36f0786) (w 0x1b563b884950d3a 0x1d060f78ff50009 0x82e103820b0771 0x11723d2c6b90579)) (q (w 0x1f3e5a1824504b2 0x1f461b783c51e69 0x1ff612c824508bd 0x244a40fc3f716c1) (w 0x208e4c4892f044e 0x2caa412c04d1c4d 0x2942415c7850d66 0x4e4509482d84fa))) (q (q (w 0x264a41ec57d0af6 0x150c6b9857b026e 0x12642bf484d8b36 0x284424cc80f026e) (w 0x150c426861910b2 0x1e044d948638b36 0x1eca43ac6b310d3 0x22a620783e5060e)) (q (w 0x1a45b587990405 0xee45f78c0e8407 0x1814465497f8f0a 0xdbc1e28ae89367) (w 0x29463f0826293ab 0x1602530c76509e1 0x2c844c64a798c26 0x1eb63d68752951f))))) (q (q (q (q (w 0x2b2647a86e91229 0x36da3e2c6a10f89 0x10344cf4ae18f26 0xbac2818668933f) (w 0xfcc7b342eb8dbe 0x1c763cf871c8a07 0x11e624084791fa1 0x120600582451b15)) (q (w 0x1ecc06a81fb1975 0x10345838c9f161e 0x32e2574c8a9004e 0x1ecc36581fd01ae) (w 0x22a40138b0f07ce 0xe7c0d6813c81af 0x15c25a4af58746 0x298c401852b0fd6))) (q (q (w 0x50c2c740579ee6 0x28ec11b41438aae 0x2efc44042378d66 0x12d6081810f01da) (w 0xde01b85110921 0x1f0a288c5e91749 0x5a42c747c38d76 0x18ac002416982ea)) (q (w 0x1a42aa8589166e 0x2ac4519818282eb 0xf343c581491d6e 0x2dd22aac0710b82) (w 0x1ad415c462b8c9e 0x3bc4a84a3380e2 0xc3409b805681df 0x19343258f830746)))) (q (q (q (w 0x2fac34186150e9e 0x9bc24a859f0daa 0x2bfa02bc6a90ee2 0x2fc151459f8d6e) (w 0x2fe0ea80590c7e 0x264a4a8c0f716fd 0x4be2be857b025e 0x1d8c2a985c308bd)) (q (w 0x264e7598d8c8b87 0xb2251dc7611e35 0x3782164c2671072 0x20e61ca838d06e2) (w 0x1a41fb8e21011d 0x403c3bb4afd87da 0x2c161e6814106ee 0xdd413e896b0eed))) (q (q (w 0x19442a496b879a 0xf344b588a305e2 0x50467583ba85e3 0x228e1e3836f0026) (w 0x4590ce6513bd 0x24e44844b2b91d2 0x2cf64c58b2b166f 0x15ae2a8856b0b85)) (q (w 0x24222e1c1051841 0x2cfe59e85a78b4e 0x376c3d98d071829 0x2ddc5bf879308de) (w 0xfd420d86a513ea 0x82c493894313e2 0x2a545618ec1042a 0x2cf41e189a91072))))))) (q (q (q (q (q (q (w 0x2cfc4ef85b30f16 0x37840768b3711d2 0x279a41ccb3d1a96 0x352c07688391552) (w 0x2a6241cc9df167a 0x279e22784490832 0x169e59e85a71071 0x1f2241cc1210729)) (q (w 0x17dc4844b378f06 0x1e9c3748f751f86 0x3f0c3038908967b 0x1f8459e879d0f36) (w 0x1e743cd8fc2967b 0x186c0d389fa967f 0x2c1a0d3c13102be 0x1e4c5324b51826a))) (q (q (w 0x3f0c3e98f5294cb 0x2dac4fa85f70c0e 0x242473289df01d2 0x18cc2d389750ee6) (w 0x27b22d3cb3d1316 0x169e2d389ed9f92 0x304259ec1150725 0x26a4461838115fa)) (q (w 0x169c4ae835d13a2 0x2d7630289de95fb 0x25725b9c9090b56 0xbe25bac5a7205a) (w 0x1e1421d83f50f32 0xbe65b98afd12ea 0x15847e1846306a1 0xbc25bbc6070bee)))) (q (q (q (w 0x28fc4938943160a 0x1d245bb89f1074a 0x39944ef89630d4e 0x26a4461832505f2) (w 0x2dcc57e897513a2 0x8541af890916ea 0x25745ea8b25004e 0x1f4c09142f18b4e)) (q (w 0x1fbc4f8821d0f32 0x26a4461896301e2 0x25745ea8b25004e 0x7447a08b5d0b4e) (w 0x274446182f10882 0x48e4fa8b2b1212 0x257446189a91c51 0x2572091c1230b4e))) (q (q (w 0x1da178c5a707da 0xbc409140779ce6 0x181c59f87a68247 0x48c4c586f10fc2) (w 0x732178c9f11212 0x19477941cd84fa 0x1cec76f851c85f3 0xe9629d809f0d7a)) (q (w 0x262c48488c51801 0x48c4c587e10246 0x9e620682788a3b 0x1a9e09187e11315) (w 0x25741c080f91641 0x1e4c13c49a98b4e 0x113c0f68ad713ea 0xa4403488c5088e))))) (q (q (q (q (w 0x23a41ea85a712ba 0x48c4c583531352 0x169c4ae86a706ba 0x142a13cc51d12ea) (w 0x2df2285c78315ae 0x18144ef851d81f2 0x25744848a0b11d2 0x1a9c1a982f10b4e)) (q (w 0xbca4d4c1231316 0x277c7e186d70d0a 0x18142fb86070e6a 0x250c50586f911d2) (w 0x169c4ae83f11212 0x262c353827906a6 0x26a44de86bd0246 0x34fc3078a6484f3))) (q (q (w 0x2b5c4ba89f50f26 0x11bc3608a3d1836 0x15847e181e9069e 0x157c2fb860711d2) (w 0xe0c14280f901e6 0x26f41bf83f11286 0x18144ef82710b56 0x1a44e888c51186)) (q (w 0xd7c11581231316 0xbc435285a712ba 0x1f844848279124e 0x3032091c1231316) (w 0xac1c242798b8e 0x371a178c0fb0f72 0x1e4c06b434f8496 0x1a162d08aee8b4f)))) (q (q (q (w 0x1f2a353c79315d1 0x1e143cc841b0fae 0x48e09189ec8f73 0x341c34582351239) (w 0x1c8211acbbb0ace 0xd4c22547218646 0x1c007888c9187 0x40bb48e98022)) (q (w 0x10ec7f88bd482ef 0x3c12484c04b009a 0x227400389810786 0x249e0f4888c923b) (w 0x22324a1cc7d14e9 0x29f443d495d8c0a 0x3c003895c92eb 0x25d4460498b8022))) (q (q (w 0x22644488ba716a6 0x44448e09079a 0x13c026898b116a 0x220c3cc8917113a) (w 0x25d60088007001e 0x25d24d4c0f11181 0x1c00788830fa6 0x242444449758022)) (q (w 0x13c1db83f50002 0x440078bcd009a 0x22741b78899000e 0x24244ae8a729213) (w 0x13c0268975077a 0x227405280a30136 0x440078007122e 0x2c9416a80d69213)))))) (q (q (q (q (q (w 0x1041c08b0f0872 0x1db41fe8793114a 0xdbc44c8bcd01af 0x1ea421583c106b6) (w 0x13400789171212 0x28c0278011000e 0x250a1e0c89d014a 0x22d2484c0110796)) (q (w 0x44007800718fa 0xf0448e889906be 0x3b4493817c9287 0x12c4a188890702) (w 0x3c00388b51212 0x247444c835f0022 0x262c44e804d0782 0x242652888c09113))) (q (q (w 0x3e41c182150456 0xf241e5889114ea 0x3c0038605116a 0x17dc27c49438022) (w 0x1f844bac6071e5a 0x22344a183bd0ec2 0x3c44483f110f6 0x13c0088007009a)) (q (w 0x247444c835f113a 0x1f8454843c18782 0x1ba427c48898eaa 0x1d543d38f750bee) (w 0x23a647487e10782 0x245c1af83ed01ad 0x44007800711d2 0x22741e087851192)))) (q (q (q (w 0x29cc2fd888c81af 0x22641e38a750002 0x26c67a88bd01ae 0x1c48b878b1172) (w 0x3ed44648011001e 0x1e1405188e90856 0x35e44e80a50782 0x18941e0ca651191)) (q (w 0x22e445e858b0c16 0x262c45a859b0b56 0x44003804d001e 0x165406b877300a2) (w 0x22f63cc859c913b 0x224445e8d991129 0x7dc19f882507a6 0xde4051809b0396))) (q (q (w 0x1c0078917000a 0x23a606b87730022 0x23a40bf833f1119 0x3c003804b009a) (w 0x18e2474c3790022 0x1440268aa91896 0x249c0c2491d913a 0x12c02688e907a2)) (q (w 0x23a6008800f000e 0x285c0f48bcd122d 0x23a444c80ed0252 0x4400780071316) (w 0x396c08e412981ae 0x22545e2867d07e6 0x1ae45fc8afb0246 0x11a425684a71182))))) (q (q (q (q (w 0x118c27e84cd1156 0xf5c2a18c270c1a 0x7a445c8917000a 0x182c294888d0b16) (w 0x247431c863f01f6 0x72c09488250d16 0x22944578041009a 0x1dcc1cb80510096)) (q (w 0x23a444c835d0032 0x3c003898b116a 0x47644e80d70022 0x5ec6908f631885) (w 0x1e0c31b88c9017a 0x15042c581690c16 0x2aa42b18bc31172 0x1444578041123a))) (q (q (w 0x22d40aa80190ee6 0x61444e80d70022 0x13408e817f01da 0x1c4c5800f0096) (w 0x4a63b98a64823b 0x1e0c1e0416981ae 0x162c30580d714b6 0x220a0bdc051009a)) (q (w 0x3c4a686130fae 0x228406b8011000e 0xd9406b417f8002 0xf3c13788908783) (w 0x1d6c3c0838f0246 0x5fc1e083a3195a 0x226400088a1026a 0x184c4418b9d01f2)))) (q (q (q (w 0x3c06b8773129a 0x3c00c8011000e 0x4408e8a75000e 0x5fc4c58a7282ff) (w 0x5fe04d80a50146 0x129c0b686ab1181 0x23142148a131e22 0x15246fd87050cf6)) (q (w 0x18dc2be81d50e92 0x184c53c84150b46 0xe8c18488a50082 0x22747bd813506ba) (w 0x385a0b6c0d70ee6 0x304c14f40f581ea 0x57444884cd1d06 0xf3c10a84630052))) (q (q (w 0xe3c1c985610ac6 0x22d43b385411ed6 0x3cec3c18a5b0b1e 0x28c02588a5115e) (w 0x18dc29481cf03aa 0x182c31c81d71142 0x2274028804d0b16 0x6408e8a7501ae)) (q (w 0xf06003800f0022 0x163c45a85411edd 0x1c026800f14b6 0x3cea256c0510022) (w 0xf0444c84ad0f06 0x1340bf88b90b16 0x47453a80a300a2 0x22e20bfc89d0022)))))))) (q (q (q (q (q (q (w 0x64464816d02f6 0x47453a8007001e 0x5b606b87730022 0x3820bdc7830959) (w 0x8461683df0a96 0x57c18481fb016a 0x69c7bd83a302c2 0x5b40bd88b9026a)) (q (w 0x49c1ae8a17154e 0x29d4003800f1132 0x1dcc44e8011023a 0x2232010c0ed01ae) (w 0x1c0078b9d1aae 0x22d2070c0ed0022 0x3c52d8e4f1ed2 0x1440088007009a))) (q (q (w 0x49e07680d7072e 0x49c3c181691191 0x38445c858b0c16 0x29d4028804d0042) (w 0x8644e8011023a 0x163c45c8de901ad 0x1443af804d0eaa 0x64010817f16d6)) (q (w 0x860088007001e 0x386591802b0cc5 0x842ba898b0ba5 0x49e1b283a2823b) (w 0x2cdc225872514bd 0x2c1c4418b6b0fae 0x44007800701ae 0x22840e5811d1172)))) (q (q (q (w 0x6453a83f503ae 0x5860088007001e 0x30a41c785111889 0x1340078a81079e) (w 0x144027804b000e 0x15746ab854f0136 0x5841d041698022 0x32aa0b0c0d70ee6)) (q (w 0x35c45288af0452 0x5ee1a982b682db 0x230434086bb1e51 0x3d2c07884971122) (w 0x104c3fb87f310a6 0x229445780411192 0x5fe252821501ae 0xa820d3c7db1185))) (q (q (w 0xe5c44883d916da 0x2d344d442b781ae 0x5fc20988c50fe6 0x10415b81a71192) (w 0x22e402788a5115e 0x22745538379023a 0x5fe1fa80d70ee6 0x1047a5817b1121)) (q (w 0x854027804b114a 0x2d3446241a78d2a 0xd4c1ec42b79182 0x220c3ed844b0892) (w 0x5fc0d387f30826 0x1c00783f50736 0x4b41cb88af0082 0x4453a8aa706f2))))) (q (q (q (q (w 0x1af40bd417f81ae 0x5b4448804f0096 0x22d42ea817f1356 0x8455382151316) (w 0x73c0ea81cb01ae 0x3c00c81d71142 0x5840ad8157000e 0x2b9a0b6c01114ea)) (q (w 0x13c02583cf06a6 0x3db45a688c082f7 0xa7c1378cab118a 0x35c02788a5115e) (w 0x1a9434f82b682ff 0x1d342b141a7809e 0x1fdc42984970d02 0x28e413782a10606))) (q (q (w 0xade06b88af0082 0x36445e083030541 0x23047b6821b1d06 0x5fc15b88c5169a) (w 0x22d40bd8891034e 0x229445784a50b7e 0x1dcc44e8021009e 0x73c0ea811d1172)) (q (w 0x3c00c81d71142 0x55c06b812d000e 0x4453a816102b6 0x1f920bdc16d1132) (w 0x48a0bfc2550ca2 0x263c43e870f0966 0x182c79d809914ca 0x1343ad85930812)))) (q (q (q (w 0x14402788af0082 0x69e36080d70146 0x2b6c46287871da5 0x23040d38a4d042a) (w 0x144027808902fe 0x153c00380d70136 0x13e42b681931172 0x22ac0e781d50146)) (q (w 0x1dcc0b48891023e 0x180c08e88b901ae 0x228444680210baa 0x1c007801903ae) (w 0x17d40e5801114ea 0x5b444c817b0baa 0x3c446816102b6 0x4453a8021000e))) (q (q (w 0x26e02e8c828113 0x9bc44886bd14cd 0x1f1c3b386ce82c3 0x1e0c3eb8ebd0b26) (w 0x134007888316d6 0x22e40288011000e 0x3dc27e8bc482d3 0x158c2b087530246)) (q (w 0x1d8c2a087591daa 0x3dac02788af0082 0x2bcc0b0812282db 0x1e4c570870502da) (w 0x14a40b4860f193e 0x13431c863f0c16 0x445088b901ae 0x842ea8089023a)))))) (q (q (q (w 0x1dcc44e898b116a 0x3c00c8a7501ae 0x35c1b28011000e 0x4763098a648113) (w 0x5f41ea8b531121 0x2240f4804b009a 0x1c0078011111a 0x3b45544161912a)) (q (w 0x3c00888b502c2 0xa7a0b0c98b000e 0x25d20b4c29d016e 0x4744418b6b0fae) (w 0x3c008888d0032 0x58406b8773000e 0xcfc1e8817c823b 0x12c008804d1132))) (q (q (w 0x322425f416183d2 0x3b0c2b186310916 0x17dc303887b0dfe 0x224425a82231182) (w 0x22d40518051009a 0x4400780071316 0x2a9c10a80210b8e 0x2274044816101da)) (w 0x5181ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(2,1144037463540572278),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(16,15034155143),(18,663568504858268763906441035792),(22,1026937271796375576),(24,1031425481885556869),(27,125358554259597),(33,954832945628586008),(40,67707778867658026487292039),(43,17115778057366090004492059910343041030),(47,9740205143287027277828),(48,193140408490553001469529890820),(49,59243748495756043683463301),(52,974901),(55,70125372288515545213771921),(57,756688309946753156),(58,900803498022609028),(59,132042519677083010935510340977797804212230),(63,584378427197184580958391869574),(66,207993875831552096154192756740),(67,85771571798148),(68,15033630855),(69,35893375083005421655375114166913409169),(71,160626238498441842470970558828871288004614),(76,14942214005766452543494),(77,31435871668052554829561881),(80,15704809629),(84,292763115857453076),(85,74355727132375418844422291),(86,95668115996806),(95,31435650374669967808471057),(100,8523359633541422145688),(107,1105974),(112,3984965150914137309189),(115,14631002263),(116,1008876143438897217),(119,32988905807891),(120,119989614136321549866778630),(122,454892702778204165),(127,207993875130454222513822023684),(133,7859123712404174839860),(137,7969952807180618244249),(142,1008912428463480885),(145,1884262),(146,7822162666963474751634),(147,64874877337622),(148,8523595831),(151,1315882817539224526187935760129796420176756740),(153,1764762774112797123438590556241924),(157,10256632915856673923090),(158,10256777031044749778962),(159,9445795943907969073325),(161,9076770979995400216723),(165,7748456757111532191891),(168,819742003801809042),(169,1067476271620522080),(176,869281050014048308),(177,3984960646213118894125),(179,8449428540408032542774),(180,468396903785332753),(183,815246651652546713),(184,292763115857453088),(185,864790645600100416),(186,609132695986992818824632541237),(187,954832945695694908),(188,140754535293054),(197,1062977070777671843),(198,60755311661705892692476038),(202,584363618040370749687284850837),(208,609136625549358389139276808247),(213,4686004453566807531547),(222,2028404381750012643538557139468292),(224,132042519677083008819631920249563324235782),(228,8191210140627843104791),(230,70126146975197199670255779),(233,815242252061605928),(237,382838957232463877),(238,17181745353),(239,833265448208531510),(243,31435871632023758079074340),(255,10847144907794861588519),(257,1130526666000957493),(260,828762399142387766),(261,9076653869361651818659),(262,125907236135075),(263,125909249630372),(264,9224480048272425828556),(265,71335183677961896250147016),(282,2150185508474517041085369102270470),(283,8523251547150365360297),(284,571997517122971441599870042246),(288,7822243745500729344044),(289,15571132609),(302,35666780062882019517390879),(304,105563585749045),(305,17181745316),(312,454916894383218724),(315,10846928735012546469922),(316,64987179224166896868991112),(317,8449581680390435315910),(322,454910295165779973),(325,819750800968704162),(326,1035923583082487970),(327,1035927981531652258),(329,1008922873286893592),(330,1031423831544315944),(333,100617462063273),(342,64875347238950),(355,824258248080457768),(356,2251609940123301666887350513639463),(360,9113493306615820222627),(363,100617462030499),(372,1148544911861538985),(373,31435797899093407749742628),(375,572010485097627680),(376,396363500479750149),(380,70126146975193350909665413),(386,116561655931021),(391,4058562945784431878182),(395,1076457628526428294),(396,100067035119783),(398,328789163828871193),(400,8560226109437932511365),(410,8707678449441822711941),(414,1031441426146500777),(415,729669461565677620),(423,1031448572636537001),(424,129207985799332),(428,7932955736791659724953),(435,9076766462650938220691),(438,549504032302604307),(445,172881056634392521548083735157587268730886),(451,4685936913316762279977),(462,34088551759894),(466,77380624437264138659766417),(467,9408947493956987895987),(468,4989928379747691700900711121625124),(474,531485236082286662),(475,855785096552431766),(479,1044962120432017571),(494,1049437675935301684),(496,9445858982205976715348),(500,4686004479955556556838),(509,88307857872962442733620308713897352272783850657071108),(515,4501537035372787810354),(516,64874877411369),(520,396363501620371461),(531,139650863194294),(532,18445188629502782599727253331441336326),(552,89070240825411),(555,954846689792385077),(557,887298196832829572),(558,109412279795844),(559,950348591616016516),(560,1022406185653944452),(565,828761848245592211),(568,824258248953856148),(570,11953868503918762827780),(571,67103352950386161659338793),(572,8634058128326315778182),(573,125909249663177),(576,8707894651364618707107),(580,1008905833675956320),(582,1026932878649892996),(583,1026937276696404100),(584,1026937276964839556),(587,179226167279687),(588,8052408797329839927040204180217875),(589,179227241136199),(591,14362935495),(592,15436677319),(593,15436792007),(597,100617462030484),(600,3837377684775725506565),(601,495452590638030889),(604,1108014716453273778),(605,436897546729144337),(606,1044961019779457172),(608,1144013822497071230),(609,15906586724),(610,6678464537692285845544),(611,116558433886297),(618,463922444504834121),(620,3726571101399275610120),(621,609122116668419432823647404168),(624,531485236149411907),(626,14942340130748496445506),(627,824258248618221716),(628,923326993851793540),(631,9261373532570748764310),(632,125909249466537),(633,986377388634980484),(634,1058434982672908420),(636,128657491853447),(637,1067472972682985556),(641,454899300049461268),(644,140753461944496),(645,633902378359455550247449788550),(650,35738154885152),(651,815249400431665300),(652,130306759295132),(653,3726679198787327926313),(654,3726679198787327926297),(655,38085258972452033805811718),(656,423386749323616326),(657,17114808556),(658,3837386664484639416328),(659,15906676780),(662,572010484896112671),(664,55617266198335831781056556),(665,828761848849571973),(671,1008921229187940496),(682,7933059328928938008729),(685,1148555360443285599),(687,3837377677628765667349),(690,35667370430758769427734575),(693,567040921077903856918271672452),(699,292185285143130405016711774231),(700,828761848581095557),(705,60755754297986471634763909),(706,571991241563414563),(707,572022030372397118),(712,4538430527368699109414),(718,17114808493),(719,1062975421309165769),(721,572010484828733465),(723,21103887920845596129166678914748293126),(724,3837377684225969954852),(728,9408825884121054503059),(731,3578997148809330630676),(733,14295760960),(734,396351403905458184),(737,55617340025843423485517960),(752,1108005919353659590),(753,58035154771594431362695316),(755,9076667383459068944550),(781,396351403905458196),(782,17114177662),(783,12913288357382577635358),(789,1062976521021759652),(791,1008928926708973726),(792,1144037465621479582),(813,1067479570826682530),(815,9371761230047985442942),(834,4686004472810408919062),(837,48384216309779),(838,1071984270166769830),(840,56627869065251),(845,4686026994657910317094),(851,21103887920844991481789430863065423878),(855,69823915515782244624154758),(866,127558852845773),(867,30528956009983187666411556),(872,7932928714643804045465),(873,70126220757662196756037765),(874,463924643527991334),(880,58035117806039891999981612),(882,1917141),(889,99516809453715),(890,128658230124741),(893,1130473333378105406),(896,1031441426414936227),(900,454911946580967501),(902,1648378493627318318),(903,1648386740300103726),(909,140204578537635),(910,9445881518899972260015),(911,35738289020960),(912,1144045712696983743),(915,48384216432691),(917,60755311621173496046141574),(927,55617007930405251917725829),(928,76773209737630265895862390),(929,57430765657765662059315344),(930,10256772556582583205911),(933,77078245480459432440274966),(949,3800484190580187258921),(955,9408663734191557648528),(976,1053962173263577112),(978,8449437544858776797320),(981,125358554259588),(982,38387748704319311962431538),(987,69826371108926),(988,140202632290487),(990,1067481769178464308),(992,69823350874138),(993,8707894637617837539461),(994,3800358068347996520473),(998,1153061708313116862),(999,69823915650907828718575762),(1000,824258248953725061),(1004,35737685041193),(1006,1153058954097655832),(1011,2028404381750012634529708617285636),(1012,14352044320389790793794),(1013,14499438098204019703812),(1014,222849155601905810708910620676),(1015,14647012050793696116740),(1016,14794586003383372529668),(1017,14610172612439680614406),(1018,15089733908562725355524),(1019,15089787958356128956422),(1022,8449559144797226287238),(1023,3219725),(1024,14351918195407746891782),(1025,14462598659850004201478),(1026,3219733),(1027,119686534126683053747281926),(1028,14499618272979467206722),(1029,269896318663066720822047588356),(1031,3252551),(1032,3252501),(1033,128653397786648),(1034,4686022498754864070703),(1036,3252503),(1038,3350807),(1039,35737819258921),(1040,1947346554134476421422183438548998),(1041,8412580083309285474341),(1043,454911946580926484),(1044,14462634679850527547410),(1045,1148544913740587177),(1046,55617339989819574940057736),(1047,396363501016621075),(1049,3252519),(1051,531481937547378695),(1052,959367887847719045),(1053,7895985679202224095284),(1054,19608181976366408559500213862661472272),(1055,33551602663466231138893870),(1057,12064458881523320717328),(1058,89070240825351),(1060,3252549),(1062,160630226750391142434515309491985634607108),(1063,6678482549341814095912),(1064,89070240825423),(1066,55617340003333672759754888),(1067,71032730632416633300484259),(1068,14610298737421724516418),(1069,100617461899412),(1070,15053020595190753755202),(1071,16845996188),(1072,1053962173263970376),(1073,95043462222458291947203576251559880482925205348466692),(1074,572010484829167686),(1076,1148545463832297638),(1077,900808995714924616),(1082,1148544913740472486),(1085,774708206148550700),(1088,756693807639068712),(1089,1144003375592931454),(1090,1026909785281298532),(1092,16577470637),(1094,89070912028804),(1105,74357424232831849524830355),(1107,53330676514847),(1108,4686022498751978291247),(1110,828761848245592197),(1112,963859390498111574),(1114,954852191243370580),(1118,2089133),(1132,729666712316706840),(1135,11208220727),(1148,810737003167514676),(1150,4161200135),(1151,128657491853468),(1156,106113879040100),(1162,128655746637888),(1163,864780198695960640),(1165,973056536625236998775969464324),(1177,819744202422255670),(1179,968374536876777616),(1180,100617461932185),(1192,257522056795314166892698214405),(1193,69826907979841),(1198,117108861190276),(1201,46733271146515),(1202,75868581511854835132178579),(1204,8523427204579471048872),(1205,77075773301490041740353689),(1213,1053962173800874068),(1215,631410175347205651039383765126),(1216,99517815881782),(1221,1745031),(1224,34088551882774),(1225,8449590678241492107427),(1226,1026913084486623269),(1227,1130522268021588116),(1229,549504032503906339),(1231,534855084482621869633850753079),(1233,9224480046622352793747),(1235,15705219168),(1239,35738154885168),(1240,1040457422299799725),(1241,14295433240),(1249,127008962683081),(1250,954862638147510356),(1251,954856040003436596),(1253,7084364964907732607040),(1254,7969961814379738636420),(1255,815249400431583365),(1257,534847829968333896031388483717),(1258,1031424932129874068),(1259,1053965472738410592),(1265,7969817698090406273160),(1267,77378373727311667160940678),(1275,463926292795432998),(1276,959382182840967301),(1277,3468384250457521315862),(1278,3579064714899979952159),(1279,139653681487998),(1280,4058752127206357917737),(1281,8523224525002375504008),(1282,7379512873936181411912),(1283,828761849185280169),(1284,193133457167108237248782532614),(1285,9445602257235738861721),(1286,7895936133009253769302),(1287,9445602261634255102097),(1288,2150158270771006118228631549427716),(1290,138000857333781),(1291,32989040254996),(1292,9408947483511157735574),(1293,4026966052),(1294,3726625148993857298452),(1295,1026915284316102803),(1296,1148524020200898694),(1297,3984965149814423920681),(1298,486445391383207977),(1299,4353679326865300561939),(1300,8707655931444088512657),(1301,30240126844950),(1302,436884902144081945),(1303,8707917141872414662796),(1304,4026966036),(1305,69822882502617717389164697),(1306,1044961022799421613),(1307,572010484829167638),(1308,463904850171019305),(1309,1130509621490065561),(1310,1153027620231028896),(1311,454896551270432813),(1312,130303402541096),(1313,270245118056177705),(1314,815244452293714068),(1315,486444290798067748),(1316,1049448671051579432),(1317,4058752127205888016406),(1319,72241767348670681707782182),(1320,15369511076),(1321,9076798002144061595846),(1322,35667370430758769427669033),(1323,968378385771700377),(1324,117110337872019),(1325,9076770979996407218326),(1326,8707655931444424056965),(1327,17114693825),(1328,125906229551273),(1329,2150158270771006118235229424582662),(1332,609136625549358428175966994597),(1333,1049449226176331828),(1334,141295700672576),(1335,7859114700806403817619),(1336,567045152502920110435027959940),(1339,495233748711197223085636001940),(1341,4686004453566807547935),(1342,140754267447469),(1343,97318120980524),(1345,105565197140029),(1346,101167217713299),(1347,3320801259330159706135),(1348,1040457421293019305),(1349,6789217063576871780484),(1350,619044377214654560520776073350),(1351,9371954912322101182517),(1353,101167217803427),(1354,101167217844387),(1355,4706083584322330994628697533776004),(1356,869292046204256390),(1357,7121271975400382447766),(1358,74355727132375418508853392),(1359,8523220020303370723478),(1360,7010591510957722460310),(1361,69823915515782244624121992),(1362,1040457422232715464),(1363,30240126828564),(1364,5839167508),(1365,574469467638996418572978274436),(1366,905319193217540233),(1367,56631627382820),(1368,9076626847213192241302),(1369,8560320698775009566884),(1370,8523368657784919367830),(1371,105563653046336),(1372,17114652862),(1373,123616244075262640916799494),(1374,9408668240540568117398),(1375,1153049061915730089),(1376,125909249368228),(1377,101167217877155),(1378,100064081920067),(1379,99517413482644),(1380,15906373696),(1381,9408812373323179147414),(1382,70126146975197199200444552),(1383,1031425481348817032),(1384,2576158204948905274243567503949862),(1385,98967589756989),(1386,8560118009301034098824),(1387,1148524020670529670),(1388,8449437547608159756421),(1390,101167217746067),(1391,572024229395619902),(1392,69826908110903),(1393,130305013612608),(1394,1153027618821636249),(1397,7859128216003466666008),(1398,8560230603689764896913),(1400,887299847174111366),(1401,8523395679382683590806),(1402,688330328327437770552456183826),(1403,3557064724),(1404,3732416491514034475475223639154761),(1405,1044961020786090153),(1407,8707908163813708046537),(1408,70124745022643749386526856),(1409,828761848245624916),(1410,77075773269958246540673171),(1411,8523276310),(1412,8818588603513530818696),(1413,141301472034900),(1414,69825297104947),(1415,571991241563455530),(1416,3837319124235667931153),(1417,4353854988144777797654),(1418,7895778485578060464195),(1419,499958389490360388),(1420,35738288791561),(1421,70126220906306276448059542),(1422,1053962173935091798),(1423,14124386227962115924295612256487645190),(1425,59380540940324),(1426,4362510372),(1427,130306759295109),(1428,106114751643782),(1430,8560248627436069265541),(1431,8449581680390569140357),(1432,129208187396292),(1433,97318121750662),(1434,69822587350213885338714246),(1435,9445881521099197046974),(1436,1108014716520554694),(1437,1153052362263036112),(1438,815249400096039045),(1440,3800484189480675581997),(1441,1040457422299799716),(1442,70126147164348933305843845),(1443,436884902143959057),(1444,3800484172986323378212),(1445,64874877435911),(1446,1040457422434017446),(1447,954846692409614360),(1448,69824827285529),(1449,3557138473),(1450,8560320698774203957381),(1451,328785314464317460),(1452,17248010336),(1453,15704875175),(1455,8707786537483153735837),(1456,35738289020969),(1457,3837138964855463813125),(1458,3557138468),(1459,9076653869361651851427),(1460,9445795929614049476777),(1461,2056318),(1463,382835108740366361),(1464,11073495093),(1468,1040457421494329517),(1470,454916894383218708),(1471,31435797948646748888268820),(1472,64080189707046046227693714),(1473,7969961829224420925593),(1475,486445941273698372),(1477,3984965149813753159748),(1478,17047142519),(1479,968375087236694163),(1481,56629211357225),(1482,129757876101284),(1483,1031423832416952468),(1484,74356059173770395689205907),(1485,81919522545746),(1488,64875548565542),(1489,65289927187904617560309896),(1491,55529699713065),(1492,292766964148150304),(1495,65289927187904619238072468),(1496,869292046472691846),(1498,391847256133091353),(1501,396363500009848852),(1502,486445391383535689),(1503,454893802491289620),(1504,1582191373794443236556237485244420),(1505,67625871384596),(1507,6778429485),(1509,65289853454972069885542548),(1510,6641557529948280332349),(1514,4362510356),(1516,869294245227561108),(1517,9445602264933327020201),(1520,774704906338050089),(1521,5571448183400665071686),(1522,108307801612370),(1524,14351864145614343290884),(1525,4353868500592994476102),(1527,905324691513983121),(1528,1031434827734556820),(1529,9224389968582155886770),(1530,4990007617582793082264600904409108),(1531,396363500479750164),(1533,9224480046622352752787),(1536,9445602261084029558918),(1537,4353827965997123420182),(1540,129208187396260),(1541,129207985578148),(1543,1148522920622030982),(1544,32989040255012),(1547,1026913077574344741),(1548,463904850170945558),(1549,869299743725060230),(1554,8560262138234951311496),(1555,5839167556),(1559,463904850171043881),(1560,1026915276597567525),(1566,139650796011665),(1567,1153051262549622895),(1569,193137990638882247014325813254),(1574,35666890770368059539005509),(1575,9408902454662783312048),(1576,15504023748),(1577,122602056777808),(1580,382838957366747161),(1581,46732801245209),(1582,17046683732),(1584,1153061708850094270),(1585,8191327264457341984921),(1589,77380661420819881116754054),(1591,292768064666443817),(1593,531476438982516743),(1594,3984965149811403948052),(1595,486445941139071012),(1597,8449410519962276364451),(1598,382838957232504857),(1603,33249297426088779860983830),(1605,1744450644276205706123557501714436),(1608,8781695141208057897161),(1613,1026943871617933408),(1614,1148524020201087110),(1615,8523276326),(1616,3726571092053426774024),(1618,94568469504061),(1619,3763523139640452431888),(1620,3837170490052855488520),(1623,3732416504209231532651395471024160),(1624,138002400739352),(1625,314460346467187013344116736004),(1627,1053962173263740972),(1629,2251510887994791519974630409420804),(1630,999917878961684551),(1631,30528623955072464741277704),(1633,77378373727311667429376134),(1636,1053962173263904832),(1637,1053962173263806516),(1639,130307833151588),(1640,15906586668),(1641,463895503181217827),(1642,3579064689608527872017),(1643,2576128492272046993798200480104454),(1644,30528623955072462795079700),(1645,4353895527687310065702),(1646,463926291654434857),(1648,2576128492272047016320048250077190),(1649,463926292661215268),(1652,69825498636350),(1654,47152018080079915230937104),(1655,1053962173263822902),(1657,40877493286893997108255926470918217736),(1658,69825498636353),(1659,262470492148165809933201719312),(1660,119688341966159519812812806),(1661,40878466961410817424006821977403351122),(1664,9445602261084834889862),(1665,40878588658345829868817308748528033828),(1667,50033685340180),(1668,17181769957),(1670,1053962173263708200),(1671,572024230804963393),(1675,302093036734689096261987229717),(1676,69826908004383),(1677,100063746375747),(1679,235228555994759613458237407236),(1680,572024230804463647),(1681,14623232151582935023886520296476295172),(1682,1744450650320982405170890815881220),(1685,292768063391211537),(1686,17248010304),(1687,35738154819625),(1688,17247764559),(1690,35738154688537),(1691,48384216424468),(1694,10883876259756947587076),(1696,75566940325728392431321220),(1700,7084364968207005712532),(1701,106115154485396),(1703,4353900032386247475235),(1705,69823350808617),(1708,468400752277372933),(1709,869290396399935622),(1711,106115154485412),(1712,486445941138989091),(1714,100067638698036),(1715,436884902009765913),(1717,138002400968756),(1719,15906078820),(1720,15905620012),(1721,51682885672982),(1722,130304208306228),(1723,3837125451857222836232),(1724,1062975421308764229),(1725,572010483352510489),(1727,64874877280281),(1731,4990039804325714370577877165088902),(1733,8707894651364618567812),(1737,3837170491702391414819),(1738,65965048824849939653355528919397318662),(1741,900805694293991495),(1742,144294679174493007316924108101138809782288),(1743,1062976521022021796),(1744,100063477383175),(1746,5906276419),(1748,6510280783),(1749,1008905833206161504),(1750,292766963879583761),(1752,99516809502868),(1753,14905257468874591666192),(1754,4686022464116690862106),(1758,572024226576678938),(1759,31435797948646747076198405),(1760,12953501750),(1762,2109588495269298967992738181750792),(1766,1153061708850094302),(1767,292185285143085369019565654038),(1768,499956736397221924),(1769,4501537032622934736915),(1770,129208120172745),(1772,53332219781143),(1773,481942341511651369),(1779,9224480046622621212819),(1780,69825498636343),(1781,4501537039771236974642),(1782,127008962674888),(1786,69217681669002059599462444),(1788,1153027619828375712),(1789,572024230268117079),(1790,42540468498610612043376402009982492742),(1791,572024229194113079),(1792,3837386668332997222408),(1793,3800484178484351311913),(1794,14499438109751106387972),(1795,887309743919513732),(1796,9076622342513851834518),(1798,1315893708236805254329856215789287278739849222),(1801,38387305919409498479984711),(1804,215510050996295),(1805,212947450041573385342862540804),(1806,160627567726412864958653021312499385942020),(1807,572010483352567839),(1808,436884902009823263),(1813,3726625139097782788121),(1814,17181802731),(1815,17181802707),(1816,436884902143983641),(1817,572010484896292944),(1821,572022031244836955),(1830,633883637574137179581516587142),(1832,9445804952208547651729),(1835,65289853454972069885542553),(1841,21103644591356310488466182758950109190),(1844,3984965149811873849380),(1845,106179065827373837923690248959914928029700),(1847,6789090952341407989793),(1849,436884902009708561),(1853,118780098020886115820675078),(1855,35667112104275346490728470),(1856,1582191373794627758048966672064521),(1857,1582191373794258791636246970105860),(1858,7896021708000048857174),(1859,35667112131297494145056841),(1861,436900846807162889),(1862,1153061709118496927),(1863,9408668240540568248489),(1864,9445795925764081000559),(1865,58337681387912967446831238),(1867,4685909892270431715390),(1868,1108014716520554662),(1869,8560158544446459527332),(1870,999917328065290387),(1873,3837377668281373466660),(1876,4353900032388126613551),(1878,7969822189595405746312),(1879,8523220017553987543176),(1882,9445881521098995540151),(1883,968391031162069145),(1884,64382716314359581811826824),(1885,32644834507274265884655636),(1887,106115020038291),(1888,125906430894243),(1889,140203102052525),(1892,139648513851476),(1895,7969822190145161576581),(1899,1153052362330144913),(1901,70125113957525223174865049),(1902,7896071203610115440665),(1905,7084364974254185283648),(1906,1148555360443310255),(1908,15053110669932885622814),(1911,1026920231715643492),(1912,9371761233896812986494),(1914,8449514110450958409861),(1915,572024229798092847),(1917,8449545644995675234437),(1918,70124486732196270763475077),(1919,8560118007651766509701),(1920,8560118009301034123397),(1921,8191322751510859112615),(1929,31435650374687562141933576),(1932,436897547266039825),(1934,9076870068535265927331),(1935,1144042962843959422),(1937,69822255308815611099938950),(1938,64683877601354501627150358),(1942,140754267496621),(1943,8449581680390569533588),(1944,941344691298836612),(1945,900812295256481924),(1951,9445858995953294614624),(1952,980477830443131674940632449030),(1953,1112518866104737967),(1954,463901001746030614),(1956,74356059205296692592320662),(1961,17181917419),(1964,3246771085906261729288),(1966,819750800968704165),(1968,3579064689608527888401),(1969,572024230804963375),(1973,48384216080403),(1974,31435797948646747076239365),(1976,38387195193896963911598121),(1978,17181917389),(1985,54429986775078),(1986,35666558697448435058401305),(1987,1026937274548166740),(1990,1026919682362122292),(1991,106115020169379),(1993,531454995149824019),(1994,3837377660033761067016),(1995,486445391383273517),(1998,55529699713069),(1999,69825901027369),(2000,1582206226354241226135316910358532),(2001,83017289097254),(2002,90716957892709),(2004,100617462030500),(2007,17046683744),(2008,14227865684),(2013,17181917413),(2016,15034130528),(2021,17047445630),(2025,1053968221517553861),(2028,579421832369809290518511001762),(2029,125357748199465),(2030,1144014922814005374),(2031,954868679756455989),(2036,1053967671761666148),(2037,7896030721796641857622),(2038,783714856385847430),(2039,4353827965996116385811),(2042,869290396399902854),(2044,8707894651364685750405),(2045,9445795942808658911377),(2046,455608181404310030357679816764),(2047,8264956589474239889504),(2048,9408668240540568117401),(2049,8523251546599669833878),(2053,98966516015124),(2054,98966516703297),(2055,55616823408919120069165201),(2056,292763116193030185),(2060,1143998427992055934),(2061,38386973792431835131060230),(2066,7822234731705210650708),(2070,9999753269),(2071,1338772745269375909803418336673796),(2072,455617249196601954610082660485),(2077,98966516015165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85402883530565 0x1340be80ed154e 0x5840f4804f0096 0x2422027c08901ae) (w 0x13c1ea88910a36 0x262c45a81610032 0x22ac008800f000e 0x14604480210b8e)) (q (w 0x3b0c3f0842d1479 0x146c460805104b6 0x22ac02783d51122 0xde408e88b90b8e) (w 0x29405181e902c2 0x8400c80d7072e 0x22344c588b50112 0x86003800f0022))) (q (q (w 0x17dc27c86eb0a45 0x1c45e825f0c0e 0xdfa027c7990022 0xf4c44c835d179a) (w 0x245c0028215009e 0x1dcc0088007001e 0x12c026817d01ae 0x22f4002404f8112)) (q (w 0x14604480d70ee6 0x388404783ff0381 0xfcc1c0896306fe 0x22641ae8051112a) (w 0x2294457804107a6 0x6448b898b116a 0x1dcc0088007001e 0x12c026817d01ae)))) (q (q (q (w 0x2ae446240198112 0xd6c21283f71472 0x6444883d70726 0x12c026817d009e) (w 0x22400280a50146 0x44003800f122e 0x6606b8773072e 0x14444a83f70e3d)) (q (w 0x245c44680190396 0x840088007001e 0x22f443d401981ae 0x3b419f8a1707e6) (w 0x8448b80050032 0x223404480d70ee6 0x66003800f0022 0x1c00785ff1119))) (q (q (w 0x10ea003c0190022 0x1b9c399400f8346 0x6635581228023 0x1282010ca030245) (w 0x19dc25140418cee 0x13632781228097 0x48a027c6550245 0x1a2409140518e2a)) (q (w 0x28e34781228113 0x48a052c68d0245 0x19dc14740d78d26 0x58633b828c823b) (w 0x48a0b6c6b10245 0x1e24091417b8d5a 0x64e33b86be82ff 0x48a0d1c6b50245))))) (q (q (q (q (w 0x1e1c09141a78d66 0x96e3c081228383 0x48a141c2830245 0x1c44091428d8cae) (w 0xade38b8122851f 0x48a184c49d0245 0x9fc0914287850e 0xf06343812284ff)) (q (w 0x48a144c2890245 0x2d3409143d7956a 0xf7e58d812287b3 0x2592209cb430245) (w 0x340c091448b8cee 0x12866278122893b 0x48a251cd9f0245 0x33ec09144ad966a))) (q (q (w 0x12fe7468122896b 0x48a27ccc510245 0x2e5409145119572 0x15b674c81228a93) (w 0x48a2becdd50245 0x2bcc091458b9922 0x180e4d881228beb 0x48a327c6af0245)) (q (w 0xefc09146558da6 0x195e8018122877f 0x48a343cf230245 0x32409146899386) (w 0x12e625c81228193 0x48a346caa50245 0x2de4091468f92d2 0x1aae53481228d27)))) (q (q (q (w 0x48a356caa30245 0x8e409146af9bda 0x1ac654481228473 0x196a359ca9f0245) (w 0x3c74091465b8cee 0x1afe59c81228d6b 0x48a367ceaf0245 0x1b1409141a18342)) (q (w 0xba617481228d8b 0x48a369c8690245 0x20ac09146e790ea 0x1bfe3e781228dd7) (w 0x48a11bc2370245 0x18ac09147119466 0x18ae33b88a28247 0x1c821d2c6770749))) (q (q (w 0x10743e646778cee 0x182c3dd47158e32 0x35c45885930e0a 0x28e45da82650256) (w 0x118422e8c9f160e 0x1e4c206836508be 0xf3c2274717800e 0x5fc14180a28e3f)) (q (w 0x14ec0374721834e 0x257445a406f8d7a 0x18cc4d347258002 0x9542ff8ca48f03) (w 0x5dc32e84c30ce6 0x13d43c088b5005a 0x14230845b09e6 0x1c9446c876d0f52)))))) (q (q (q (q (q (w 0x5da3c3c007085e 0x1e043c388b5179a 0x13d43d4876d000a 0x1c39288d9085e) (w 0x26043c28d408f03 0x79a3c3c0071266 0x1c5c46c41e78d3e 0x24cc1e783d11102)) (q (w 0x245c3b68d5f071a 0x1e263aa87610f02 0x18e23ddc5bf0b11 0x25823e7c6171a42) (w 0x11469247e59b82 0xfe41948438904b 0x20ae24b8d4e87f3 0x27340a483cb1d9d))) (q (q (w 0x2b600380ac90d3 0x2ca243ac00714e1 0x1c18b487d800e 0x22460038ad6862f) (w 0x306a44ac007181d 0x1c2744899800e 0x117e003845e89d3 0x2aaa27ac00709e9)) (q (w 0x1c279489d800e 0x1186003846089e7 0x2ec222dc00708b5 0x1c66148a1800e) (w 0x22960038d009147 0x2cca455c0071a81 0x1c25648af800e 0x22e60038e06895b)))) (q (q (q (w 0x393245ec0071ab5 0x1c60048c1800e 0x23160038e929187 0x2a62464c0071441) (w 0x1c32748e9800e 0x24260038c6a8c9f 0x3fd2343c0070d0d 0x1c64e491d800e)) (q (w 0x250e0038d86924f 0x63211cc0070471 0x1c395418d800e 0x25360038a8c8e57) (w 0x2bc203fc00700fd 0x1c4cf4965800e 0x25d6003897e92d3 0x11e24bfc0071fd9))) (q (q (w 0x1c3fe4479800e 0x1d0600387408ffb 0x142a2b5c0070ad5 0x1c4f3450b800e) (w 0x153c0e08768800f 0xc0c05b8fa09303 0x30bc0d68b491f2a 0x9bc1ae80690746)) (q (w 0x6dc06580ac816f 0x275a065c4490626 0x29f430385f70f36 0x6b61f8893f120a) (w 0x2b2007c00f011d 0x1c42047c73f028a 0x2d62388c3cd0506 0x3a64ed806901d2))))) (q (q (q (q (w 0x261a4c5c145076d 0x1fea074c0e90fc2 0x1e602f80790ffe 0x8541158a5113d5) (w 0xd7c0d6837e8ff7 0x38b44eb41ad8ff6 0x28424c7c6070bee 0x11bc32380f30bae)) (q (w 0x199463a89d70052 0x1ba437b8d610cd2 0x2724482898f0db6 0x276c3fd88bb1342) (w 0xa440d68c9b13d6 0x113c1ab8898835b 0x6b24c7c3cb0892 0x282c48241ad81d2))) (q (q (w 0x105c48e499f86a6 0x248a4d3c98f088e 0x3a447281ad133e 0x26e474886cc835b) (w 0xafc32384690cc2 0xbcc11a85671786 0x27ac118893f0df2 0x2724553821504c6)) (q (w 0x8d61a988bb1342 0x5440e181b70895 0x16cc07c823482a3 0x25c44618904836f) (w 0x6b44ed80e9036e 0x3e43fd8af6836f 0x6dc0d6892313b6 0xc5444a8424835b)))) (q (q (q (w 0x1f1c39a8ed7038e 0x80c79f41b78f92 0x8d648281ad01d2 0x6da101c2030f4d) (w 0x80a212c051034e 0x3f040d680e9046a 0x15540208eb681d3 0x13c14786d8835b)) (q (w 0xdcc7ff42038f36 0x25641e7838f072a 0x25647c78dab01d2 0x194c278423581d2) (w 0x430289da8aab 0x8d44c3866191ca 0x1fee2df83d6846b 0x256424482351209))) (q (q (w 0x207c491423581d2 0x1b6c2914235846a 0x148e02887c68913 0x3a44ac89390cc1) (w 0xcb41d48b6081d3 0x25c407489048753 0xdbc56c40e9846a 0x1bc42a44235878e)) (q (w 0x18ae3c2862a8cc3 0xa4e149861d13dd 0x2cf230ec3090285 0x414948bb84a6) (w 0x3f04074893f13b6 0xa4e00c824281d3 0x230e4d381e310f9 0x17dc4eb81531c59))))))) (q (q (q (q (q (q (w 0x261c3f089050c0e 0x43411c40e981d2 0x1343b441538dfe 0x6402686d28dff) (w 0x2416329846091cb 0xd4c5f78899046d 0x127a11bc2830792 0xf34174868700e2)) (q (w 0x248e1898f5c8d0f 0x232422381ed1121 0x1aec5aa41ed86a6 0x23261e78a929123) (w 0x1b9a49fc70501ad 0x2aca373c28d04fe 0x1643f949598d6e 0x2aa4b8cd950542))) (q (q (w 0x2d6c17a40ab86ee 0x261e08c839085eb 0xe824cfc6bd1db5 0x1a46088381001e) (w 0x3b94285400f86ba 0xd1c19c80ac8a17 0x160e04185829343 0x21d24d3c3cb134d)) (q (w 0x23aa43ac47f0b9a 0x235c44388dd2036 0x160748069000a 0x1246bc7af0c71) (w 0x3b2446ec0e91af6 0x242a002c0050002 0x2a3a002c00511ba 0x682002c0050b76)))) (q (q (q (w 0x169474341a1881a 0x17e62fc80e88b77 0x23760e083090145 0x5c00a800d10a1) (w 0x1f4c3ef800490a3 0x26a61478b3a800b 0x3a22e4c5c901d1 0x1f5407447e38fc6)) (q (w 0x1f7e3ef80e88fab 0x3a22e5c5cb01d1 0x17ec07445ff8bfe 0x17f62fe80e88bf7) (w 0x3a2312c62501d1 0x18a407446238c46 0x189e31380e88c53 0x3a229bc53701d1))) (q (q (w 0x14f407445398a72 0x173e2e780e88a7b 0x3a22e2c5c501d1 0x17bc07441f183e2) (w 0x17c62f880e88bdf 0x3a2310c62101d1 0x7cc07441e583ca 0x7be0f780e883e7)) (q (w 0x18ba074c64101d1 0x18cc318462f8c66 0x14fe319853e8c63 0x7da304c6330c11) (w 0x18cc0fa41f78c66 0x174e31985d283eb 0x17422eac6330ba9 0x1f8400245d18c66))))) (q (q (q (q (w 0x18ce2fc8fb0800b 0x1d02320c6b915f5 0x1f6c38a4741813e 0x1e1e480068e2b) (w 0x18724d5c77915c1 0xa44427461d8b8e 0x26c63bd8e86909f 0x6aa461c3cb1185)) (q (w 0x11c81741ab8ef2 0x26e350809a9373 0x29ea350c77b0b75 0x1e4c45441a5834a) (w 0x20f63bf883c9153 0x1c5a4dec77515f1 0x1dfc42647178ef2 0xe00183fa8eff))) (q (q (w 0x2b443e82b70e75 0x1cee3cd8f5287f7 0x33b2426c5f110a1 0x141c00648518c0a) (w 0x17e24e1c4d309a2 0x318a4e4c5f30c62 0xfbc0bb49d18c4a 0x16ac42889c093af)) (q (w 0x25c04a80911b52 0x24626f84dd09ae 0x213204ac11517b1 0x34c439d80910bfa) (w 0xc243dd40918122 0x96408c8f30812f 0x8e426884cb049e 0x17240a9847f0826)))) (q (q (q (w 0x11e4265415382f6 0x172431083090afa 0x93c23542398a6e 0x135e38c80ac88f3) (w 0x13764678001125d 0x137e2f585ed0ed1 0x2a6a2e4c8c11145 0x72c45e815f0256)) (q (w 0x17ae29c84cc82bf 0xe663a783990d01 0x2e022f6c8c3131d 0x122e6a5838b0916) (w 0x2402310c0171fb1 0x343c0484d8c0e 0x21466648015002e 0x1e22460c79b0dc9))) (q (q (w 0x1e6c00a8017001a 0x19ca3c4cb6b0f3a 0x1d7437ec6fd0a1a 0x1d7456047898f12) (w 0x2f543ec85a69187 0xd7c7ef8b2507fa 0x25544598999123e 0x2d7c66545a78eda)) (q (w 0x98c54180050e62 0x19bc2d3817715a6 0x1e743cd875d0de2 0x230c460878916d6) (w 0x169c37e8cc88b4f 0x29443ce879b0eba 0x240463e88ca8b4f 0x122c7cf896c8dfb)))))) (q (q (q (q (q (w 0x25ec5b580190c0e 0x22d475f879b0f3a 0x230448f8259048a 0x1e2612185a7049e) (w 0x181c2458f9f12cd 0x1adc43580151d7e 0x2dac3ce879b0032 0x91412c824f1182)) (q (w 0x1adc48c47d98b4e 0x90c2d3824f0fb2 0x230e7cf80188fb3 0x1f943aa87611731) (w 0x3b40af498f885e 0xf0c6a58b81114a 0x9944c781670fc2 0x169c10a88c1053e))) (q (q (w 0x181c245415f8b5e 0x57c65888d30032 0x1a542d3824f1182 0x59c3f089a682bf) (w 0x2dac461815f1d7e 0x122a0afc3250b4e 0x1f843cd85ed1026 0x234c75f81668917)) (q (w 0x23042458018931f 0x263c245c5a7049e 0x169c02e8297193e 0x90a0afc15f16d6) (w 0x1a543aa8cf30916 0x1e243ec85af0486 0x17424542978786 0xa5e3ec8243052e)))) (q (q (q (w 0x234a0b3c8c302cd 0x59c75f831d1186 0x169c10a815f052e 0x1e243ec8b6b0486) (w 0x59e30388ec82bf 0x1e743cd82979a1a 0x57e0af85a7049e 0x19b218ec6b90cd9)) (q (w 0x1ae4378875d0a1a 0x259418e416782ce 0x1d7400a80171a1a 0x1bc42d3879d0f36) (w 0x1254432416782ce 0x122e1038160863b 0x2c1c6f482671915 0x181c4794789993e))) (q (q (w 0x3ec0348d190f12 0x36841c180f901e6 0xd7c0348215158a 0x640d047898bfa) (w 0x1d743c4896d0fb3 0x169c5b5878d0eaa 0x251a3c4c1671182 0x1d543ae87890fb2)) (q (w 0x1e260af8b6b0f1a 0x5400b896509f1 0x1e743cd87890fb3 0x1e6c3ec47898b4e) (w 0x28ba3ecc5a70f3a 0x12b404f80810696 0x23ba1a5c6071196 0xe0c07c834b0c0e))))) (q (q (q (q (w 0x1d84426835f16a6 0x23042d382150f36 0x1bc43ec878902ce 0x12b630388f08697) (w 0xd2e0af87d90696 0x122a256c15f0959 0xf2c1de8f49082e 0xc4c00284468f13)) (q (w 0x1ed41fa83b90916 0x169c3c687550ec2 0x240a3bacb6b0eea 0x184c3ba47d98c0e) (w 0xd2c0b382910fb2 0x52425685fd16d6 0x1d543b083cb0f12 0xd2c0b382910b4e))) (q (q (w 0x181c7cf88f28eeb 0x2dac1a581670eea 0x232c07c89008eeb 0x12b43ba860715ee) (w 0x12b646085a7042a 0x33bc1e587a31145 0x32c442f81e91f3e 0x332c310835f16de)) (q (w 0xa441a584ad12f6 0x1e743cd815f02ce 0x169c10a88c116d6 0x5dc1258ad282bf) (w 0xd2e5b885a682cf 0x2f02030c09100c1 0x24465944ad8122 0x1e2604887f28eeb)))) (q (q (q (w 0x20023d1c09110b1 0x24404c47d98122 0x1fce04888028133 0x21723fbc0910fed) (w 0x24440448018122 0x1fa604887e89007 0x3672272c09109c9 0x24453148098122)) (q (w 0x21760488cf890b3 0x3832461c0911a45 0x244099498f8122 0x269e0488e6a8267) (w 0x3d024e0c0911d05 0x24474049db8122 0x279e048901a93bf 0x2aea4f5c0911885))) (q (q (w 0x24450449ed8122 0x2086048882093df 0x398a403c091100d 0x24450849f18122) (w 0xe048800293eb 0x218a501c09119ed 0x24402b48638122 0x1de048807680af)) (q (w 0x25c205bc091016d 0x24400749718122 0x2466a9893a801f 0x95448f89d71219) (w 0x59c48749d7849e 0x40ea0b3c9d712aa 0x23044aa81770c0e 0x2dac0af88510696)))))))) (q (q (q (q (q (q (q (w 0x32924ebc79b0f3a 0x95404881770c0e 0x23041a5816713ae 0x2dac0af88510b4e) (w 0x23d21a5c79b0f3a 0x1e6c3ce88510c0e 0x57e0af834b16d6 0x251a1a5c7ef0f11)) (q (w 0x1bbc17945a78412 0x21243d149d7859a 0x153c04b4a0988ea 0x96c29140978382) (w 0x4614780108a47 0x282e1b7817f0ed1 0x3dd43748fcb1e3d 0x46968b6b0f4e))) (q (q (w 0x13fc3714a1198ba 0x1eec0b6823889ff 0x8e62a781c10612 0x11ec59885ef0c41) (w 0x11fc0a984130c06 0x7941fd4153809a 0xd621fdc7e303e6 0x614434806d1132)) (q (w 0x17be0a483cb03e2 0x255400283e11201 0x260c048815f0d26 0xa447c386a9136a) (w 0x17f442840918d3e 0x1b6c3d343e18be2 0x1cf43df87368c07 0x1e0c31287ca8c43)))) (q (q (q (w 0x1eee18d80ac8d27 0x12b23dfc09f0a7d 0x32a41128327065e 0x9bc02e809b0f8a) (w 0x284e0af8fba90d3 0x13ea510c53709a5 0x7cc05644fb8dee 0xf0c2e44a2f83ca)) (q (w 0x1eee0dc87ba8b93 0x30e17d82f30186 0x1f2a519c34916d1 0x4092211c4230c52) (w 0x1a51ecb0315ba 0x7c20f9c89903e6 0x184c4de46098c12 0x180c59149bd8b4a))) (q (q (w 0x29361b790008c07 0xe92528c899088d 0x21344bd43a586aa 0x13ec3d3879b109b) (w 0x13ec2fb890089f7 0x2a1401888b489f7 0x298e1e880319d82 0x1ab2532c3f7001d)) (q (w 0x1fba327c64f0282 0xbfc0fe8807004e 0x10ec5928bd501de 0xfb41af83e50872) (w 0x24447289e081df 0x277a0fec2911f0e 0xbfe1ce83a30802 0xf9608781031105))))) (q (q (q (q (w 0xe1223cc3d308f1 0x2b2015c02b0052 0x504081900f0296 0xae41a0811c8d5b) (w 0x2c03282f9046a 0x147a11ac24f07a6 0x2c5c28f48078616 0x19f458881af0616)) (q (w 0x11a426a8c0313ee 0xe524efc4950c8a 0x2b7454a8ef10cbe 0x23ac000898d079e) (w 0x130662e890b0982 0x2702533c24f1811 0x12ec0cf8b7d01aa 0xfdc19a83a1073e))) (q (q (w 0xdcc1b886f91106 0x8b41c9894506b6 0x4444d68215044e 0x23ac49c8b8d12ee) (w 0x24a43ef85ab0002 0x34b4002895f0982 0x5e43ef827102f2 0x220c1298582833f)) (q (w 0x21c440880fd01a6 0x4444a286e3158e 0x27d2116c95f11d6 0x1dfc249860d1fde) (w 0x9944f48335814a 0x364c2be816d051e 0x8b41968e03053a 0x1584231846f08e6)))) (q (q (q (w 0x1a944d688c70abe 0x44af84c11252 0x8b636089bf0b56 0x21bc2be81e70dc5) (w 0x209c55487e913d2 0x24a44d6822d1a0e 0x26fc2d5895f0982 0xcd42b1422d8d82)) (q (w 0x11bc23989e90632 0x5b414782030e9a 0x19943348d610afa 0x27fc360822d1646) (w 0x2e344bb89ad118e 0x16ac00088eb1272 0x130449486a50fbe 0x5e4696800512be))) (q (q (w 0x27a2101c19f137e 0x162c3d189f50932 0x191c23784730bae 0x358478f86430e9a) (w 0x1c8c59186650cd2 0x80c36d86e90e5e 0x25dc30389ad118e 0x44758939171a)) (q (w 0x24a435287df0b56 0x34b4002895f0982 0x80e0cf89bf02f2 0xe7c0b682650ad9) (w 0x1d6c1fb8b9313fe 0x80c10a839306b6 0x25dc5c6819f137e 0x447589390222)))))) (q (q (q (q (q (w 0x257c26089291a5a 0x67e7648179000a 0x181c2528b930d19 0x4475893912ee) (w 0x278469684c11252 0x257c0cf89f30c0a 0x27a2101c179000a 0x118c0f38c270afa)) (q (w 0x2fc45988215128a 0x80c4df86b7041e 0x23ac32f893912ee 0x278432880010902) (w 0x27cc378860513fe 0x257c2608929033e 0x5e60bc80051a5a 0x1e24256880f1055))) (q (q (w 0x2fea0cfc1350262 0x94c41c41e786e6 0x7ca101ca59111a 0x1f8c22341f38fc6) (w 0x7ce1e4835303e6 0x3802116c8e9088d 0x1468443198666 0x80e5618202866b)) (q (w 0x18f2240c0bd0c6d 0x18da058c0b10166 0x15ec185867b0852 0x1d243c8878f073e) (w 0x2b7c3db8b0d0272 0x1dcc47e8b1513f6 0x2ce30985a10aea 0x126603885cd030d)))) (q (q (q (w 0x2b422c1c7e11425 0x1faa2bbc3a30aee 0xa6419b82251952 0xcde361870c8533) (w 0x18e431b80bd13d5 0x12062408638817b 0x20f22ebc2511121 0x12042a18561189a)) (q (w 0x1c8e40787a28cbf 0x54e148817b02a5 0x1c1400c88df0149 0x37a40a98575093e) (w 0x1abc29b873282a7 0x19746b780050032 0x54e3828de902a6 0xcda397c78f1bd5))) (q (q (w 0x218c3f78a4710f2 0x1eb41cf43378ee6 0xcda324c2670c92 0x3cc39786490e12) (w 0x24042cd8543050a 0x1a945df8dd10bf2 0x1dcc0a98907132a 0xd7444588f71bd2)) (q (w 0x9ec48041538522 0x241c2e785370b36 0x19e432288fb0af6 0x1ebc2bb8f710e9a) (w 0x12c34f826f1472 0x37a42ba877302a6 0x4a20a9c9ab06ba 0x100c54188a91042))))) (q (q (q (q (w 0x222c6f4877311ea 0x2b9213dc35d06f2 0x37a4002827b03e2 0x54e0a988ed02aa) (w 0x3e3c44684c50129 0x2561e88a8511da 0x70c53b85cf0301 0x24020e1c395085a)) (q (w 0x70c07681191552 0x113c18a80950522 0xf440f887e30892 0x23c46f487a9072e) (w 0x91433041c382a6 0x464082888d005a 0x36d213dc155022a 0x6c30c87ed1976))) (q (q (w 0x1e4c5b081291356 0x4e409b826b04ce 0xdcc1d0839f0f02 0x23dc6d8839306b6) (w 0xb209bc4031116 0x55412a81398bf2 0xe1c13d813717c2 0x54c4788de90ee6)) (q (w 0x4de0e188f50806 0x99e23588ad0f01 0x2a54133824f0271 0x23d409b88ed07a6) (w 0x5540a988f10386 0x2d4446541379bd2 0x9fc46e4137826e 0xfb45324139851a)))) (q (q (q (w 0xcc4194878882a7 0x7bc29c80e88387 0x3a444a869281d3 0x70c4ed40e98c4a) (w 0x2c94453821d0fde 0x2dac0af802c8387 0x70a133c0010aba 0x177c31741c387e6)) (q (w 0x1c42e7818484d7 0x9fe35c895a84f7 0x45e08381171161 0x321a19bcce90b95) (w 0x17b21c3cdcf100e 0x10644c5442d8fc2 0xd2460482ce8a73 0x8fc63d81cd0622))) (q (q (w 0x7361e6837504fa 0x2b2167c1771369 0x1413143118502 0x7344358479129e) (w 0x1e4c1f3426380ca 0x41c537818906be 0xedc1f983f5059e 0x98c12582a7126a)) (q (w 0x5044a78777137e 0x1ac435847906ee 0x10b44be83cd00ca 0x2dc415e4263839a) (w 0x5f40da82a7915e 0x98c1e6810714de 0x253c0a083770d2a 0x25f434b89bb08f2))))))) (q (q (q (q (q (q (w 0xa9a2bbc42d0d3a 0x15dc16789bf157a 0xddc0a0894f07e6 0x24d4216897d08f2) (w 0xf3434a8263159e 0xa9e34e86971376 0xd040a2873f11f5 0xb3e43582f9115e)) (q (w 0x1a5c4dd81cd054e 0xa9e1e686950d3a 0xb3e1e681cd059d 0xd061a48bc71269) (w 0xad22bbc0651df9 0x15dc435827d0476 0xf341a08bc7126a 0xae2167c2cf1376))) (q (q (w 0x1f421a0c27d047a 0xf341a0886b022a 0x26fc4c3802c8af7 0x21ac3bb823d0c33) (w 0x15ec032806b04c6 0x554167894f06de 0xb3e216897d079a 0x1ac15887770c31)) (q (w 0x10b44be83cd02aa 0xf341c842b186de 0x1e1426d457b86de 0xb443584c104fa) (w 0x5542bd8119022a 0xdbc216897d079a 0x281416786b90562 0x24d41f98a1a8563)))) (q (q (q (w 0x10b44be823b0983 0x924260457b842a 0x253c10a857b10d6 0x1306216897d0562) (w 0x15ee2168f9d12f9 0xd2447d86f914b9 0x23ea2bdc57b126a 0x15ec52446198c0a)) (q (w 0xac44a78291059e 0x25ac1aa87768563 0x1864016457b86ea 0xac4435857b137e) (w 0x55416786b90982 0x1dda158c42d12fa 0xce442a42cf86ea 0x130658288fa8673))) (q (q (w 0xd7c1c0861981da 0x253c2ae8177137e 0x1926216897d08f2 0xeec3a187850e81) (w 0x72c0da843b07ea 0x26d40838a6f02fa 0x11e44a783f30c92 0xddc216897d079a)) (q (w 0x29644a741b58282 0x6d44dd83cd178e 0x1302324c76f0562 0x26ec5e3894f020a) (w 0x554324802d137e 0x10b44be876f036a 0x292413141b58562 0x6d41488bc71376))))) (q (q (q (q (w 0x26dc67a85ca8983 0x11e401681ad0226 0x1ddc4df84c1129e 0x25f40aa81b500d6) (w 0x44e1588377085a 0x6d61e6824708d5 0x10b44be861917a9 0x29241318ace8983)) (q (w 0x13044df802d0cba 0x25f41e681550522 0x1f044be4263885a 0x5045378189085a) (w 0x3ff2260c377020e 0x1ac2e5c3ed07ea 0x26fc3c287770776 0xf3413181070982))) (q (q (w 0x6d44a7814106ee 0x44c49a842d12fa 0x172c1dd41138562 0x5041bb83cd0f0a) (w 0x98e035902d036b 0x98c3a0901902f9 0x1dbc0358141079a 0x9c0e18fae84c7)) (q (w 0x231c0698bd5164a 0xddc1318777135a 0x27dc32687e68983 0xa0435645cb8daa) (w 0xddc1e686d10aae 0x1f9c4ef80fe8c33 0x1694324c5cb03f6 0x9c485861913d2)))) (q (q (q (w 0x26b42608bd5164a 0xddc1318777118e 0x1dbc0aa829101a6 0x1922131c113054e) (w 0x2f545928fef004e 0x12543b789ad118e 0x13060aa82910b4a 0x135460181af0275)) (q (w 0x8743f580ff102e 0x2f545928fef004e 0xe5c24a85a50982 0x1dbc4d688c702aa) (w 0x29c0e58cae8983 0x19439f900f02fa 0x1e2c558888307ca 0x242c26089e90292))) (q (q (w 0xb3c45843e5879a 0x2742167c06500d6 0x22a441044c18b8a 0x1e4c3b689e70f6a) (w 0x22dc324c35f07fa 0x5547f58957133a 0xfb4216898513d2 0x3fac4ab842d130a)) (q (w 0x3bd40678efa8cf3 0xf341aa87a4819f 0x1cfa397c25100ca 0xbe45a283130762) (w 0x23a3a4c765079a 0x1ae43a4408f879a 0x1cbc33c87771206 0x1d265068b048e5f)))))) (q (q (q (q (q (w 0x11e43a6c26312ad 0x10b44c2872f1162 0x127c35886790f52 0x8fc16784da8e5f) (w 0x1cbc009837504fa 0x8fe33c8785079a 0x1882397cb2512ad 0xd541dd872b0cd6)) (q (w 0x1ddc7478141013a 0x120c45c84c91162 0x250c1e686bb159a 0x1e14038864f0096) (w 0x175c45844c98cf2 0x1bc3bb876506ee 0x193c566804b0992 0xf3411f80710d76))) (q (q (w 0xc4c047423f8cf2 0x85448182bd0572 0x22c4025806f06fe 0xddc1ba86eb12ae) (w 0xf343b2835b06de 0xa0a264c0710cf2 0x1ddc4ba806f0096 0x132633c83cd0992)) (q (w 0xdbc4ab835b147d 0x15da335c23f13ca 0xf34335893d0692 0x15de1bb83751162) (w 0x19e43bb809d0d0d 0x45428189568cd7 0x338c042475b81da 0x22dc0aa850306fe)))) (q (q (q (w 0x26dc2168985133a 0x255c042c23f13ca 0x22bc15e82151d0a 0x1ac04e83cd0036) (w 0xf341aa8ad48a07 0x1dfe33c877700d6 0x29bc32d84df0321 0x7bc06685d10c42)) (q (w 0x4141dd8b0502fa 0x22c454b814113c6 0x22bc0358785079a 0x33633c8777013a) (w 0x1dfc06680090a05 0x19e43bb823f127a 0x91c3a640cd8cd6 0xd1c77f82bd1162))) (q (q (w 0x1ac33580cd105a 0x13242bb8777013a 0x1ea42168985079a 0x1d2433c40cd8cf2) (w 0x11c43ad8786857b 0x8c44ab879908d6 0x26141e6839719c6 0x23a264c679085a)) (q (w 0x22c4481803f00f6 0x45c238895704c6 0xabc15484c913b2 0x10b44c2828104fa) (w 0xfe4db86790f52 0x255c03dc2310109 0x69c35e801b0fa2 0x216066823f13ca))))) (q (q (q (q (w 0xabe10a8e850e5d 0x2ac21689850af6 0x137e1e686790f0a 0x137c45881170109) (w 0x69c35e803f0156 0x1e1411f89e5019a 0x1322042c3cd0cf2 0x2144ec8ce3042a)) (q (w 0x8fc4f2803f09be 0x33435e89b7034e 0x21611d857a807f 0x28340418063011d) (w 0xb3c45889030672 0x10b44c283cd04c6 0x21441d86790f52 0x2ac45840638cf2))) (q (q (w 0x21403182a90492 0x69c35e803f127a 0x19e43c283cd019a 0xce4514808e807f) (w 0x1b6c4818349079a 0x267c15386450cc6 0x27941e683490042 0xb3c01f8463047e)) (q (w 0x259422d893d0cf2 0x20417a4021807e 0x1242031c4ed0a1e 0x206004848d1d72) (w 0x141c03182a90c41 0x1ac1a380810a1e 0x50405587770776 0xf3449e802106ee)))) (q (q (q (w 0xfc11f86790f0a 0xaa415286208043 0x143c3c281410776 0x1ddc03580810a0e) (w 0xf3411f867906ee 0x41c5374063807e 0x2140c6848e810b 0x204275819100c6)) (q (w 0xaf43bb8abd00d6 0xf3400483770282 0x2601f823f0cf2 0x244b283cd0319) (w 0x19e43bb809d007e 0x20629e80d080c7 0x1ee11f807b13c9 0x18c03d839512ad))) (q (q (w 0x25941418021079a 0x2422d803b0036 0x1cfc4814021807e 0x2422d80210762) (w 0x2601f83cd0502 0x1cc444a87610f91 0x1e141aa84db0e52 0xb3c4b282b90566)) (q (w 0x1e141e680090156 0x136a004c03f0cf2 0xdd413e82cf055e 0x26141e680090026) (w 0x2633c8785085a 0x255c481816f1279 0x261400483ed07de 0xcfc8074009885a))))))))) (q (q (q (q (q (q (q (q (w 0x213c163401391e2 0x40c447c40218522 0x8481d8ad30c32 0x52455883ed07de) (w 0x245a010c3cd0f16 0x98449786192062 0x524558842d07e2 0x252401083cd0f16)) (q (w 0x840b98021085a 0x17a40c84021885a 0x1ab40758e9d037e 0xee1e681490aae) (w 0x5241e6873f11e9 0x9c44c4403f885a 0xc54159821504a2 0x27c05382810e86))) (q (q (w 0x17044be8983007e 0x1940c185c50b8e 0xfe2168149079a 0xa0c2e380410075) (w 0x2e3c1b38baf0502 0x10b401f891706ee 0xf343c581491562 0x10b408188f4807f)) (q (w 0x23d2031c009007e 0xfc0318917021e 0x1e2c0a48ab1085a 0x2b0201fc009079a) (w 0x18e446890704a2 0xbc40e1834f10f5 0x23e422d888512c6 0x18c39f8451108a)))) (q (q (q (w 0x22d439f890080c7 0x84558806300f7 0xd643b2878b06ce 0x6b41e683b70502) (w 0x240a4865714ae 0x175c4834063807e 0x9e42e3897f139a 0xa041ac876500e2)) (q (w 0x240a483cd076e 0x44c2da8062810b 0x240a48657010a 0xd9c558807a80c7) (w 0xedc0d682810f16 0x241e681490cae 0x1ac737863880f7 0x287431680ed0e86))) (q (q (w 0x1e2c1b3802107ca 0x182c2ca8155005a 0x171c089807b1e06 0x1d9c34084931706) (w 0xfc0d6865d06b2 0x1dbc1e683b704ca 0x52432b86970c8a 0x23c2031c0630012)) (q (w 0x2ac403188f90e7e 0xa043c5836714ae 0x240a483cd076e 0x189c0f7874280c7) (w 0x17144e6858d1d9e 0xf341ac876700c6 0x18e004878b0292 0x274c0f783ad1539))))) (q (q (q (q (w 0x1e2c0a483cd1d9e 0x1ee00485c500c6 0x21603581ef0309 0x3360e3804118c5) (w 0x21454e80ad04f6 0x273436882810506 0x5241e685c500f6 0x1ee03180090f16)) (q (w 0xa0414180cd0159 0x1c403589cd0da2 0x5241e681851d9e 0x10ea066c0630012) (w 0xfd401f81038042 0x18c06680090396 0x72c806817c819b 0xfd401f80210876))) (q (q (w 0xa0439f806500c6 0x1d7c45589cf0da2 0x1e2c1e681491562 0x43e00487670aae) (w 0x2403183f50205 0xf944af4103807e 0x94406b802d0226 0xaec15987650d2a)) (q (w 0xc5419186d11c12 0xf340aa82810842 0x17042e38063007e 0x5243c58065019a) (w 0x28c447841138012 0x72c0be80ed022a 0x194089873f0206 0x240a48021079a)))) (q (q (q (w 0x3b4518833e8207 0x18c44468895201e 0xf34558810309e6 0x164c0e3807b0042) (w 0x240a4878b021e 0x98c478407b80c6 0x3342e3803f0f52 0xec08282830c32)) (q (w 0xddc1e68b8f0502 0x40e03d800900c6 0x44e4aa817712bd 0x44c1318b0d0701) (w 0xfd401f80210206 0x43c2c9860b0b8e 0x3b414181490f16 0x2e3c140803b020a))) (q (q (w 0x1ec0318377079a 0x8600480cd0b82 0x2e3c22e81a70ca9 0x171c01080410506) (w 0x5243c58ab1019a 0x257a004c3cd0012 0xfd40048113066e 0x2252010c3cd13a6)) (q (w 0xf3400580210026 0xce439f903a8017 0x1940058ad30492 0x1d64356400b879a) (w 0x282010c3cd0156 0x2ac411d875710ae 0x23c401088f906ea 0x8ec1684021879a)))))) (q (q (q (q (q (w 0x3d0a01dc3751562 0x181c0c788510dde 0xddc055875901d6 0x2a0c01d88f9067e) (w 0x84210831b12be 0x2c569842d079a 0xee67a895e8043 0xf3455887850012)) (q (w 0x29bc0df842a807f 0x2ac3c28113020e 0xf3401f88f906ee 0x2e010800b085a) (w 0x2400584210075 0x5f403885d08017 0x25fc19f80218302 0x242ba83cd11e2))) (q (q (w 0xfe005827d0502 0x2b447c85530295 0x23c4009873f0216 0x9f401f8013879a) (w 0x82005c00b0502 0xcfc1e680090aea 0xa04478801312fe 0xf340058aa1076e)) (q (w 0x1d842ad8b128017 0xb44af87851d1e 0x2c09583cd02aa 0x243b889550b2e) (w 0x1e1451b895e8027 0x39fc358402192aa 0x1dc42ba849f129e 0x33c18882b8807f)))) (q (q (q (w 0x2b3402588f904a2 0xfc03886bb0c9e 0x4ac0048575079a 0x4a01fc1450282) (w 0x257c0a280ad112a 0x242cb803f005a 0x4e0aa800b12aa 0x1a1c158869913bd)) (q (w 0x15d41e683af12ea 0x1dc40a28141112e 0x242cb803f12b6 0x1caa031c95f0016) (w 0x277c4a7806f007a 0xf34343804b0d2e 0x1dc40a288970aea 0xfc016895f12b6))) (q (q (w 0x2c4aa80090b2e 0x23e4009809f02aa 0x840a083cd16ce 0x4e00580090256) (w 0xb400983b300c5 0x165c0058155007e 0x1dda009c00912aa 0x863c28895074e)) (q (w 0xe1c15986c31f49 0x185401080af00d6 0x321c2c087050c16 0x22bc4fb849504ca) (w 0x15d41e6894f0d0e 0x2c0a2812b112e 0x1dc434a87a912b6 0xfe35e80090b42))))) (q (q (q (q (w 0x134c47c827d15d9 0x1ac1e685cd165a 0x9941aa82ba80c7 0x12c031894f13ee) (w 0x2c0a08575079a 0x1ac4ad80090026 0x2c0a285750d0e 0x82009c03f0012)) (q (w 0x23e40328b0904d6 0x4c056889516ce 0x15d41e68785007e 0x2c0a281410012) (w 0x23e2009c0090076 0xf3445781cd05f2 0x5040a280130d72 0x1f7c684400b8016))) (q (q (w 0x1c42e78a208027 0x2c13f80128043 0x2c2fc40138cba 0x257c00587d48077) (w 0x4c0aa803b005a 0x1f2c31484d6807f 0x1ddc44a87610f92 0xb44af87850016)) (q (w 0xfc00981550076 0x61c0cd808a807f 0x18e0f7806b01a2 0x2ac447c82650155) (w 0xf340b5803313ee 0x2f8c0be40338012 0x166424a80630066 0x34401b806f129e)))) (q (q (q (w 0x22bc29e804b0ef6 0x256c2ba83cd0d0e 0x1e1400489550a86 0x55401d802d12be) (w 0x7bc035809d0026 0x20201bc00b007e 0x7bc0a088f900fa 0xf3404e882d1342)) (q (w 0xcc068406380d6 0x18c0be86870a7a 0x15d41e685cf129e 0x257c3c2800912b6) (w 0x4c0aa803b005a 0x268400581ef00d6 0x4e01f809d006e 0xdc00980630109))) (q (q (w 0x2e1e6800b007e 0x4e1e38a4d1fb9 0x9540188ca502ed 0x55408c802d0222) (w 0xf1c1b7885b071a 0x1e743d340138026 0xce3a081f68063 0x8201bc53b0641)) (q (w 0x15f434640218d7a 0x37a465b8f9f127a 0x24e42ff85f7125a 0x5dc0168ca50c0e) (w 0x12d201dc93b02aa 0xfe2a185970c26 0x18e47785311a95 0x71431840659256))))))) (q (q (q (q (q (q (w 0x1ae18483d714a6 0x24d203dc60511dd 0x16bc467893d0bde 0x3c43d1407d8b36) (w 0x118c1a88941104e 0x316c6838567042a 0x1b04498889301f2 0x27aa040c5ab0d16)) (q (w 0xbbc7b184810f9e 0x1e9a042c60f0f22 0x10b4467408b800a 0x181c2ff8cb70102) (w 0x24ac49d88ef0bee 0x2762ff88ee8103 0x24ac26e893911dd 0x2860d18138813f))) (q (q (w 0x1eda055c2451be9 0x9b42028ef70d36 0x5b446e40cd8e16 0x24ea068c287051a) (w 0x27e04f80eb80f6 0x258c07d81bd0b95 0x127c358837f17aa 0x2b4c4988893126a)) (q (w 0x27c1af8379125e 0x243426e80090aea 0x3c64a0807b1276 0x21ec14080cf011d) (w 0x8540768b050572 0x12c592838111de 0x1c435d864f159a 0xf341af894101e2)))) (q (q (q (w 0xde45698177128a 0x242ba892f013e 0x1ec49d890d09ba 0x1e543848800811f) (w 0x19143fa87530f2e 0x854110871112c6 0x1a4498889306fe 0x27c1af8543050a)) (q (w 0x33e26e80090b36 0x127c35189df05d1 0x166c04780cf126a 0x13744a280090aea) (w 0x2b4c03d893b02ee 0x27c03483791126 0x202a03dc90d125e 0x39a41b083630056))) (q (q (w 0x9da015c37f1d46 0x23e33e86810616 0x27c03d8ba7125d 0x33e6d689a680f7) (w 0x27c293815f0115 0x3ad203dc07b1282 0x112a04fc7db0f3e 0x16fc03540f190fa)) (q (w 0x357c03d406b8a9e 0x4ac0a48f248207 0xc4c45e410581d6 0x1ec00284470892) (w 0x2062ae8080820f 0x21f2085c07b01d6 0x32c223410f83ca 0x40e081810a8197))))) (q (q (q (q (w 0x1ea08ac87d089d 0x45e20c81150fc2 0x1f209cc1eb11dd 0x1ec2ca85b30b56) (w 0x43c223407d81d6 0x43e03d87e30892 0x106451787e30229 0x1ec087c10f082e)) (q (w 0x4e408b807a822b 0x23ba08bc07b1132 0xee41528281118a 0x74c4958b6f06b6) (w 0x854075807b121a 0x45c3c583670206 0x24ac1ad8b6e8273 0x3ac03d85e70772))) (q (q (w 0x125a0a0c103042a 0x250432286811086 0x5a417e810b0156 0x504132848b053a) (w 0x10bc09c82910d3e 0x1294081821500f6 0x45c3c583670aea 0x171c5d140ab8ede)) (q (w 0x5061b7810a8273 0xa2449b816d006d 0xc240a083b90776 0xbc09c88cf0156) (w 0xd9c105887b0072 0xde08b81030f16 0x184c4a287db0195 0x454075807b1ae6)))) (q (q (q (w 0x4ac01b893d022e 0xe608b807b0bce 0x1dc43c286851289 0x42a055c0eb0a86) (w 0x24f408a80ab0072 0x23ba01bc12b006e 0x45c01b83b7020e 0xdc1db820700ca)) (q (w 0xde08b810300f6 0x5fc3c589bd1279 0x42a01cc037126a 0x81c031c07b00c6) (w 0x50401c8103077a 0x2ae62d80ea80cb 0x24ac0e9814d1e49 0xa4421688cf0156))) (q (q (w 0x40c10a80eb00f6 0x1fca083c0650256 0x233c5ab8e7b1ba2 0x7e408287b31a32) (w 0x41c48680630d52 0xfd444c80af0f26 0x3ac03d89311126 0xdc49a8103042a)) (q (w 0x18e032812b0eda 0x21ec49582591281 0x233c1b380ab0d8e 0x243451b8105127a) (w 0x24d410a80eb020e 0x82c032812b006e 0xe403e810300c6 0xdc4938944806f)))))) (q (q (q (q (q (w 0xde03d810f00f6 0xdc03d83c30101 0xda46e9403781d6 0x1dcc34f8a548073) (w 0x1961b48a2680c7 0x1ee00f8027053d 0x1f63e481c70c5d 0x4f2040c7fd0725)) (q (w 0x18d432f856301aa 0x314c29140ab8e8a 0x1e2440c80ab0fa6 0x76420483a11726) (w 0x25142ff85ab03a2 0x99c427890d0076 0x224c49d800109ba 0xfdc1b2842f0ee6))) (q (q (w 0x32943028037125a 0xfdc4d7843f15a6 0xb201dc037125a 0x14dc39c40ab8002) (w 0x3f40fd8b2481d7 0x158c01480d50fde 0x204440c87450ac2 0x425d8dd90f12)) (q (w 0xe7c18081038b56 0x24c4449893b0742 0xec1fb83650ee6 0x181401b892d013a) (w 0xf4c24c403791de 0x8c0b2403b8232 0x6ca011c4750052 0xa609881ab0c2e)))) (q (q (q (w 0x334204ec6c91bd5 0x704035410589ee 0x29fc35e873480d7 0x2cdc13587cc820f) (w 0x1aa053c0a7083a 0x33443d3406b8be6 0x17dc3038cb70f36 0x1054014410b91de)) (q (w 0x1f840854029839e 0x68201bc037125e 0x8bc3f6410b8f26 0x34641bf80db0bba) (w 0x2c1c1f385850f6a 0x1e4c1f8835d00d2 0x260c3f084fa81b7 0x3ccc0c1410f8c0a))) (q (q (w 0x394429f41158302 0x109422184a0822f 0x1f4c12d87990a22 0x109447487348273) (w 0x12fc12d8051034e 0x1cd443e81b6827b 0x50625f825b00a2 0x1f6389807d1b99)) (q (w 0x147c43b86111005 0x19f41858cd70e1e 0x52e322883719b6 0x369447b86051331) (w 0x11020b5c5b5029b 0x199c0b7c2e305ba 0x60632286a30cc6 0x27d20c1c30d0ac9))))) (q (q (q (q (w 0x61e2b085470a8a 0x23820c7c5a71221 0x47c23841919366 0x68647088d11196) (w 0x20dc3f981830871 0x6de0ec81d10ede 0x247a0d0c0090341 0x271a0dec8ed0c0a)) (q (w 0x26bc47941bf8c0a 0x6f40d08191037e 0x68424a8bea8343 0x200c3f5854d0ac2) (w 0x5ac0c081d7036e 0xb7417186dd0dbe 0x89c1188233043e 0x20dc3338663042a))) (q (q (w 0x1914351876f0b6a 0x60678c89f082d7 0x21dc4f6870f087a 0x16ea0dbc8031002) (w 0x152c04c857f035e 0x20dc04789b9106a 0x1dbc24a867d0616 0xb7c16d8b22837f)) (q (w 0x1c3c46b8e96839b 0x200c400887713da 0xe6c5a387f2839f 0x152c3f589b913fa) (w 0x16d43b789b10b02 0x3c643f941d3892a 0x6fa0f2c30b0b6a 0x152c78c809d06d2)))) (q (q (q (w 0x74c30a81e50fd6 0x1b74591821f08da 0x2fac4fb830b039e 0x114c23384950cfa) (w 0x16d4322883702d6 0x73c6ed876f0d46 0x5ac2338453106e 0x125433e830b17d6)) (q (w 0x1a8c2da89f70c8a 0x14b442c41bf8ede 0x6dc43b83310e1e 0x6c421d41b79006) (w 0x23c253863d039f 0x1dbc2da81d11c42 0x14bc74580c083a7 0x2c419881d90183))) (q (q (w 0x219c0e9861f0fe6 0x1dbc2da88371062 0x246c06f809c8163 0x276253808f1c0a) (w 0x187c31c8637086a 0x1fdc3c4886d1066 0x20dc22987eb0e0e 0x73c31c40df9e32)) (q (w 0x9406f81d1039f 0x87c05887ff1e32 0x1c1c0df846d1646 0x114c23381b70d96) (w 0x1a8c322883702d6 0x6dc36e85b50ede 0x114c2338645106e 0x1dbc35185b502d6)))))))) (q (q (q (q (q (q (w 0x6c43fb8ee8804b 0x18da058c639087e 0x21b4419861f013a 0x10cc0e889ed0f12) (w 0x20dc3f58f190162 0x1fca04ec70708a6 0x23a058c1d103b2 0x6c4200863d094e)) (q (w 0x1fcc30f80c0811f 0x219c058843f011e 0x87c170809d1062 0x20dc36e87071646) (w 0x940e6846d0c8a 0x6fc3b786a30b6a 0x60421f408f82d6 0x200c43b80b10e1e))) (q (q (w 0x20dc01281cd011e 0x5ac22984670c8a 0x963b786a30b6a 0x23e2da86110c71) (w 0x20dc04788d70a3d 0x1a8c78c84e30c8a 0x10ea047c5b50ede 0x23e047843f039a)) (q (w 0x27630787911a1d 0x23c0e881d90a3e 0x191441b802509c6 0x147a012c76f0d46) (w 0x52c31e81d11aa6 0x328433d805b095e 0x89c6ed832d053a 0x1dbc2da8837004a)))) (q (q (q (w 0x119c22986450d46 0x183c71d402582d6 0x23e2ed863680b7 0x3061008e0504ed) (w 0x3ba206fc5d90c6d 0x18fc31b81d113da 0x23e04788030f1e 0xb5410a8d670341)) (q (w 0x1b340b18b2305b2 0x1d4c06f88030dba 0x136433f846d0182 0x19f4253808f0952) (w 0x11a423381bf004a 0x191441b816b08a6 0x23e2da876f0d46 0x18fc0e881d90f11))) (q (q (w 0x129c41b808f1066 0x5ac32280250cfa 0x23e3b786a30b6a 0x129c04780b10c7d) (w 0x16d441b80250cfa 0x5ac32286a30ede 0x63c1e98946804b 0x3814414408f91a6)) (q (w 0x9d41ce839f01ba 0xfcc0c88009011e 0x114c41b81bd0872 0x10fc0eb809308da) (w 0x9419486450306 0x1a8c0b58469037e 0x9b414e408f8ede 0x94194808f044e))))) (q (q (q (q (w 0x1b7c40140258d46 0x1814483408f8dba 0x5e4485409393ba 0x3761e489270183) (w 0x296426288391119 0x112206fc291152a 0x52e1e881f10fc6 0x25844c28de91319)) (q (w 0x5ae1ea81ec82c7 0xdea0c0c5970ac1 0x1ef20c7c4811ec6 0xd3401b41918dd2) (w 0x6c629a873c8343 0x12b20dbc00111a1 0x1df452a8a4b0c9a 0x37f426a41bd84de))) (q (q (w 0xda0dfc77b092a 0x12043f941d19146 0x103458741d39ec6 0x89c55741e586ca) (w 0x7be30a825c83db 0x23fa0fbc76f0b21 0x472100c5fd0bfe 0x92c01b420b95aa)) (q (w 0x238c00089d8845f 0x7428280788477 0x118200ec2e505ce 0xf644df4079851a) (w 0x29211fc9e913e6 0x26ec4f2830900a2 0x92e354869511ca 0x502128ca35006d)))) (q (q (q (w 0x239a12ec6d30eba 0x5422e42618002 0x2532131c017001a 0x1d9c2a985510a26) (w 0x14dc10942779e5e 0x9e602684ed0022 0xd3437c80c3088d 0x9f634a824284f7)) (q (w 0x1aa412589ab047d 0x279418480a50e0a 0x9bc13e8fdb0d4a 0x279213ec2650d2a) (w 0x9fe3528fdb0612 0xa0627c86f50d5d 0x26dc000868903f9 0x1bd40fe4289930a))) (q (q (w 0x15b44be800109f2 0x1a5414481c107b2 0x1ac11c41fd8d52 0x26244f280011f0e) (w 0x92c14881fd1fb6 0x994137827d0d4a 0x19c61280ac80d7 0xa3415b8885028e)) (q (w 0x2374052814307be 0x279413f85c70382 0x1a9434a8fdb11ce 0xf642b6828080cf) (w 0x2d8401b41438382 0x26144ab8403146a 0x50c68487e1000a 0x8fc0358067009a)))))) (q (q (q (q (q (w 0x1a5413782650496 0x302033c6a50d52 0x1b4c03387df1bd2 0x9bc02682650d2a) (w 0x9e412183e080d7 0x13e423f86f11bd2 0x1b4c033806b0182 0x9bc02682650d2a)) (q (w 0x294147828080d7 0x1a54132806b093e 0x1ae13780670aea 0x97429185df0985) (w 0x994369875d0fa6 0x296352869504de 0x4da0a3c0ab1f0d 0xa440a38de90bf6))) (q (q (w 0x1a9403580a513e6 0x17c47f4414780ce 0x26243f185fd1352 0x27cc6f48537028e) (w 0x19c0358fdb014a 0x19e13786950d4a 0x37640d581a50365 0x502035c617082a)) (q (w 0x2963cc8d750fa6 0xed20a0cd750f4d 0x104440441478ede 0x2d3a07bc0f71a0e) (w 0x2b0c01b41a59366 0x6ce1f686488357 0x7f61cf81030741 0x2d5211cc7d30fb9)))) (q (q (q (w 0xda0bdc25902f6 0x5b42c5423f84aa 0x32e06583ba8487 0x9411883f30055) (w 0x5b41fd402b8d2e 0x1e6411c424b8a6e 0x8e60d288eb1196 0x8da12ac59d006d)) (q (w 0x204a11bc7e1074a 0x9763f088cb0e76 0x8e611c827991aa 0x235207dc0fb1b7d) (w 0x99449f427d834a 0x4fa13fcc9f0f66 0xa2638187e1069a 0x162c132870507d1))) (q (q (w 0x28e18481c10146 0xa9603d806501fd 0x1ec6e283030959 0x386a0abc15902ae) (w 0x13ba0acc7c51ab2 0x279434987830c4a 0xfd409581350926 0x27cc7c183a30d06)) (q (w 0x1a7c3b9874f0c8a 0x3dc04942a984de 0x292c09884b3037a 0x14bc31f40f784de) (w 0x280418180f703aa 0x1fdc03d8cd481ef 0x6f642588530fd6 0xc0c0de80f7092d))))) (q (q (q (q (w 0x4c4326864b02b2 0x18c3418045026a 0x3e4c5008a4b09c2 0x16e4137869f0ee6) (w 0x18c64f82a881ef 0x8e407b87df04de 0x293c3ab821081ef 0x1ccc2fe85f10e7a)) (q (w 0x1f7c37886b70a6e 0x1f7c7dd421182be 0x36ca154c0f702be 0x4d452542af8132) (w 0xaba158c26f0d3e 0x4c402281570b6e 0x35e478941578606 0x21a410a852702ae))) (q (q (w 0x6f424b805d0136 0x190c32681590606 0x1a0c50080450262 0x3e4c52584e100c6) (w 0x3dc137869f0ee6 0x8e415882a90b72 0x296c797804081ef 0x55e2e0854f0f06)) (q (w 0x24740f18317014d 0x1f5c1e88449088e 0xfdc4c440a78f32 0x12cc07b80a702b3) (w 0x6f634f8a0107ea 0x6f4154cf9f13e5 0x12cc15441bd8966 0xd5c0d88fe88553)))) (q (q (q (w 0x286428587130986 0x15c4f28783166e 0x1e6414889bb0326 0x11f43d540578fae) (w 0x14ec0368fe9099a 0x2864285871314b6 0x1e643c18b370b8e 0x9ac38a406d8fae)) (q (w 0xa720d8c91d03c6 0x112c192834d1862 0x1a7c02b806d0362 0x138407b87d704de) (w 0x124c525812b008a 0xfd43b9826f0d06 0x6f44ad869f1402 0x12cc0ac82a90966))) (w 0x2bc69f1402 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,1315889624848402183258230679008083862689464324),(2,2105397),(3,1153027619761234080),(4,100616656592982),(5,6752319071829623316532),(6,128657491853445),(7,19949674379627129561587718),(8,9445791439210440949862),(9,824258248282677313),(10,128657491853459),(11,128657491853475),(12,15638241382),(14,1460482058776404747670351113224201),(16,905332388095271008),(17,802211744924353257518410235929),(18,3800484196077745479725),(20,572010482681241625),(21,255046177048780294421918097414),(22,1026937271796375576),(24,17181802715),(25,628931574336877928096916750433),(27,1409068),(28,4501537032622934777875),(29,7859218298442515480729),(31,4990047234985534171455083749498965),(32,13423403111),(33,954832945628586008),(37,14362927207),(38,15369789542),(39,15772442726),(40,17114718310),(43,68912830465654172898746409),(45,572022031244861531),(47,9740205143287027277828),(48,21762362033678585266511876),(49,495452590436704297),(50,531454995149791251),(51,57728051781671),(52,974901),(53,4686004472810475806751),(55,905332389907341457),(57,756688309946753156),(58,900803498022609028),(59,16118228248876286919139836039903985670),(60,124804368728166),(61,468396903785209861),(62,633902378359595184928595820641),(63,71335257226218820917772445),(64,8449559144798098718866),(66,314472436869243447633581899782),(67,85771571798148),(68,9076870068534930620518),(69,16779149365),(71,14499631789826468495405),(72,7822284248207340503081),(73,15301640276),(74,869294244355055656),(75,999917329072070758),(76,1823983139865886726),(77,3800358072196287201305),(78,572022030372397121),(79,140203504705719),(80,968384432145981542),(81,4706078641932123497665996790415415),(82,9408884411668313702452),(83,9408708776785706426465),(84,292763115857453076),(85,1026937271796539457),(86,11678236816),(88,14462684238689358585862),(89,572010484828979255),(91,141574580498257781551788840026116446011396),(94,240188780625039929755849392134),(95,31435650374669967808471057),(96,2080894),(97,8707723487088370548897),(100,7896035226495378194534),(101,633899656173319997991035486375),(102,4685941425712683933737),(103,89845346061669318563222427261487345090564),(104,968384433085505638),(107,9076870065234516426854),(109,314466088864861715728548864006),(110,106115154387070),(111,959367887847760028),(112,3984965150914137309189),(115,14631002263),(116,5192928283520696860209293913432160),(117,9445804952206467006560),(119,36874672761231983685869574),(120,1153027620230922398),(122,454892702778204165),(123,684607623412506665),(125,31435797948646747881676805),(127,207993875130454222513822023684),(129,1967604201310564925389048132067334),(130,15906725932),(131,77380034168475377247715372),(133,9076843043631986950199),(135,10536779840),(137,9371900851525863833652),(138,534850550051423518200377278596),(139,633897239908289924001361887329),(142,819750800901554279),(145,1062975417483559014),(146,7822162666963474751634),(147,64874877337622),(148,8523595831),(151,1315882817539224526187935760129796420176756740),(153,215421515808933400127878594564),(155,85770430505015),(156,9408902454659696107622),(157,10256632915856673923090),(158,9445881521099062452326),(159,9445795943907969073325),(160,1153058955640733748),(161,1044961022061101158),(163,60480052568134),(165,869299193835102304),(166,720963),(168,77378373718300618474578066),(169,297273313225777158),(171,631418638971776180257249460327),(175,2056421),(176,783718705347706983),(177,9371909865330040381504),(179,69218825335588534968811560),(180,468396903785332753),(181,1153061705292783769),(182,15638012006),(183,490928096531488800),(184,292763115857453088),(185,864790645600100416),(186,609132695986992818824632541237),(187,954832945695694908),(188,17046937726),(189,8449626709787826757734),(191,16577388646),(192,436896998315671620),(193,4353900032388126728239),(195,2150153321126469170057925523193860),(197,1062977070777671843),(198,7416419880579332604062),(199,1416263397510015100891965064611677453733314566),(200,130306759098420),(201,1049464070926041191),(202,584363618040370749687284850837),(207,10779734354274032176319467837779868041422905065476),(208,12953460780),(209,128106594902118),(210,83571407069208),(211,15637749862),(213,101167217795116),(214,7933059319032393703527),(217,4685770268035317432326),(218,5172467586068315656305367994343477),(219,810731501515186228),(223,42540468498610611526863061596970328137),(224,16577650790),(225,240180317295702859814524731396),(228,8191210140627843104791),(230,463926291050405933),(231,3579064702805016313887),(232,9445602261634724921388),(233,7951019038278024659525578971660294),(237,382838957232463877),(238,17181745353),(239,833265448208531510),(242,69823015346218),(243,9224480046622352777363),(246,463926291520135209),(247,35666890743346461774700575),(248,106113677860960),(249,106115154387040),(250,5940563246247708852321),(251,554003234286264358),(254,19608080542028819690256548135807860742),(255,10847144907794861588519),(256,15705260128),(257,959367887847792796),(260,828762399142387766),(261,4705974644994263388395753490677863),(262,125907236135075),(263,125909249630372),(264,8449514066465123541030),(265,71335183677961896250147016),(278,9445602264933326987422),(279,125905424130092),(282,70126146961678702662951015),(283,9371851319084708077713),(284,1245208),(285,963886878691082305),(287,125906229436460),(288,7822243745500729344044),(289,1071980970558169190),(293,905329638778912864),(296,1044961022799421484),(298,17114808364),(301,17114783846),(302,12953255960),(304,1026904284635766849),(305,128657491853511),(307,16845021249),(312,454916894383218724),(315,5071211539049734932918414081597588),(316,10201071640),(317,9445602261634053865633),(318,105563317854232),(319,4990032371242582009598177165426743),(320,128658230018150),(321,100616656707686),(322,454910295165779973),(323,100616522457190),(324,128656619348141),(325,819750800968704162),(326,15235047526),(327,16040943718),(329,15369511014),(330,1031423831544315944),(331,128657491558440),(332,35901523821778911651381551338553311685889191182342),(333,100617462063273),(338,160630558854513990077229373878108516687878),(339,7379521881134630510695),(342,64875347238950),(347,16040452198),(355,824258248080457768),(356,2251609940123301666887350513639463),(363,100617462030499),(373,31435797899093407749742628),(376,396363500479750149),(383,19607451737810179669983394804158087177),(386,116561655931021),(388,118210990497894),(391,4058562945784431878182),(396,31435871632023757810442248),(398,4685936918815998386249),(410,15571132469),(414,1031441426146500777),(415,729669461565677620),(416,70124486763725866201800840),(421,163421989087109479419942584324),(438,549504032302604307),(445,172881056634392521548083735157587268730886),(460,35667149065308140458106903),(462,34088551759894),(468,4989928379747691700901810431926308),(479,1044943977483362406),(480,131404995551334),(494,1049437675935301684),(508,35738154819629),(515,4501537035372787810354),(516,64874877411369),(521,1031441426146426982),(529,77380661420849018107584608),(531,139650863194294),(532,18445188629502782599727253331441336326),(534,12953510041),(552,89070240825411),(555,954846689792385077),(557,108312768168068),(558,109412279795844),(559,116009349562500),(560,124805442584708),(565,828761848245592211),(571,67103352950386161659338793),(572,1031423831812808851),(573,125909249663177),(580,17114808429),(587,179226167279687),(589,179227241136199),(590,40878588658308655252281199112474664996),(593,1062975419631042662),(597,100617462030484),(598,163424709612943488351884935172),(600,3837377684775725506565),(601,495452590638030889),(604,1108014715043725414),(605,436897546729144337),(606,1044961019779457172),(608,9408807860375689306208),(609,15906586724),(610,6678464537692285845544),(611,116558433886297),(618,463922444504834121),(626,1824016129241743426),(627,824258248618221716),(628,112710814679172),(632,125909249466537),(633,120407396073604),(634,129203489095812),(636,15369535590),(637,17181605972),(639,1639370194860777516),(644,140753461944496),(648,17114316902),(650,35738154885152),(651,815249400431665300),(652,130306759295132),(653,3726679198787327926313),(654,3726679198787327926297),(656,423386749323616326),(657,1153061709118423142),(658,3837386664484639416328),(659,15906676780),(662,572010484896112671),(665,828761848849571973),(668,7121271975399778410649),(671,941364485729419361),(676,129757741351014),(682,125906229469347),(687,3837377677628765667349),(693,69218862436267560658968708),(700,828761848581095557),(701,9408663729243419861145),(702,129207046316134),(705,1876161),(706,571991241563414563),(707,572022030372397118),(709,8781695138458540515430),(719,1062975421309165769),(721,572010484828733465),(724,3837377684225969954852),(728,9408825884121054503059),(731,3578997148809330630676),(734,396351403905458184),(737,55617340025843423485517960),(738,119311441272928),(740,9445602261084834996381),(743,119310501748832),(745,977398781111894113),(746,977397680794959969),(752,1108005919353659590),(753,58035154771594431362695316),(755,9076667383459068944550),(757,65289410742128094764662880),(758,140750441865369),(760,1794144),(762,8191322758109136601190),(764,1744992),(767,1286240),(769,1153058950473359396),(772,65894279507324980532838553),(781,396351403905458196),(782,9076766468696171503718),(785,140202699612256),(786,140202699579488),(787,122609976205408),(788,140202699120736),(789,77075773324007489383063655),(792,1144036915529629793),(793,786516),(800,125907236135081),(816,15369273446),(827,1144045712696664167),(836,125908377215078),(839,8449577170191993077862),(840,56627869065251),(845,4686026994657910317094),(848,463922444504809545),(851,21103887920844991481789430863065423878),(853,609136625364764877852272533606),(855,125908310098022),(857,6752323580378127450214),(858,9076870068531105128550),(863,1108014716520284262),(866,127558718431334),(867,30528956009983187666411556),(871,6752301057431114416230),(874,463924643527991334),(880,58035117806039891999981612),(882,1917141),(883,140199075274854),(885,1148542162075721830),(889,99516809453715),(893,1130473333378105406),(894,7822122132361630359602),(895,9224480048271284650086),(896,1031441426414936227),(902,1648378493627318318),(907,609115466211145302228626382873),(909,140204578537635),(910,9445881518899972260015),(911,9445602259984987791520),(912,1017922379719188582),(913,1472735358306844738),(914,729663412841750553),(915,48384216432691),(925,2097387),(933,77078245480459432440274966),(949,3800484190580187258921),(954,38385829990702727129333764),(955,9408663734191557648528),(960,729663412842258497),(963,77078245187710067458211894),(964,1783450743219552262),(976,1053962173263577112),(977,1783483732595408962),(988,140202632290487),(989,105014837387408),(991,941364485729673313),(993,8707894637617837539461),(994,3800358068347996520473),(998,1153061708313116862),(999,4686022498754461630495),(1002,17249067104),(1004,1751925545827958790),(1007,2105440),(1009,17248559200),(1010,12214337590),(1011,2028404381750012634529708617285636),(1012,1751958535203815490),(1013,14499438098204019703812),(1014,222849155601905810708910620676),(1015,14647012050793696116740),(1016,14794586003383372529668),(1017,1765436344710070278),(1019,1841997538375368710),(1021,7933059333877948137574),(1022,1031440325292630162),(1025,1769972933713297474),(1026,3219733),(1031,3252551),(1034,4686022498754864070703),(1038,3350807),(1039,35737819258921),(1041,8412580083309285474341),(1042,212945636025510547506212257796),(1043,454911946580926484),(1047,396363501016621075),(1051,531481937547378695),(1055,33551602663466231138893870),(1058,89070240825351),(1060,3252549),(1062,128657491918932),(1064,1053962173263904895),(1067,71032730632416633300484259),(1068,262470491963644309505084358662),(1069,100617461899412),(1070,14610393299268996825094),(1071,16845996188),(1072,1053962173263970376),(1074,572010484829167686),(1076,2109625636493197938334576721207319),(1082,8449631219985866236036),(1086,12953460894),(1088,756693807639068712),(1089,1144003375592931454),(1090,1026909785281298532),(1092,16577470637),(1094,89070912028804),(1098,140200551833744),(1100,106115691372688),(1102,70125667436400930001584260),(1104,106114751766686),(1106,1153027619761332384),(1107,53330676514847),(1112,963859390498111574),(1114,954852191243370580),(1116,108314177724548),(1117,815249400700018821),(1120,2056405),(1121,1785062508831926951238323734102020),(1124,869294245227561123),(1132,729666712316706840),(1134,8560307181928007909478),(1151,128657491853468),(1154,125909316288644),(1156,9445881521096176894135),(1162,128655746637888),(1163,864780198695960640),(1166,106114550341785),(1169,819752450236145829),(1177,819744202422255670),(1180,100617461932185),(1192,257522056795314166892698214405),(1193,69826907979841),(1196,1031448573777617060),(1198,117108861190276),(1201,46733271146515),(1202,108312969625746),(1204,65289927305007551975702583),(1208,1159728594007875671700569129997916985918373894),(1213,1053962173800874068),(1216,9224389968582357172326),(1223,160631556181250641397687499302824799502342),(1224,34088551882774),(1225,8449590678241492107427),(1226,1026913084486623269),(1227,1130522268021588116),(1229,549504032503906339),(1231,7416419876731041906841),(1233,9224480046622352793747),(1236,1153050712794071142),(1237,8523726903),(1239,35738154885168),(1248,163424709428498568361369796612),(1249,579426064126848921316006887557),(1250,954862638147510356),(1252,139652943749278),(1253,7084364964907732607040),(1255,815249400431583365),(1258,1031424932129874068),(1259,1058442681066487971),(1269,19344510362924130062434310),(1270,15089873537195483340806),(1271,14811038588914364519153670),(1274,262470491963644302907209203716),(1276,959382182840967301),(1280,4058752127206357917737),(1281,32039854998554296940249104),(1283,828761849185280169),(1284,262470492258837264976979705860),(1285,9224389965831564861542),(1287,9445602261634255102097),(1288,17046683673),(1289,2097381),(1290,138000857333781),(1291,32989040254996),(1293,4026966052),(1295,1026915284316102803),(1297,3984965149814423920681),(1298,486445391383207977),(1301,30240126844950),(1302,436884902144081945),(1305,9445795929614049452201),(1307,572010484829167638),(1308,463904850171019305),(1309,1130509621490065561),(1310,7822248249101431054420),(1312,130303402541096),(1313,270245118056177705),(1314,815244452293714068),(1317,4058752127205888016406),(1320,9445602261634725052560),(1325,9076770979996407218326),(1326,8707655931444424056965),(1327,17114693825),(1328,125906229551273),(1329,8449563654994997223508),(1331,1058473471150301353),(1333,1049449226176331828),(1334,141295700672576),(1343,97318120980524),(1345,105565197140029),(1346,101167217713299),(1347,3320801259330159706135),(1349,6789217063576871780484),(1363,30240126828564),(1366,905319193217540233),(1367,56631627382820),(1371,105563653046336),(1375,1153049061915730089),(1379,99517413482644),(1380,15906373696),(1381,9408812373323179147414),(1385,98967589756989),(1391,572024229395619902),(1393,130305013612608),(1397,7859128216003466666008),(1402,688330328327437770552456183826),(1407,8707908163813708046537),(1408,70124745022643749386526856),(1411,8523276310),(1413,141301472034900),(1418,7895778485578060464195),(1419,499958389490360388),(1420,35738288791561),(1422,1053962173935091798),(1423,14124386227962115924295612256487645190),(1425,59380540940324),(1426,4362510372),(1427,130306759295109),(1431,8449581680390569140357),(1432,129208187396292),(1435,9445881521099197046974),(1440,3800484189480675581997),(1443,436884902143959057),(1445,64874877435911),(1449,3557138473),(1456,35738289020969),(1457,3837138964855463813125),(1458,3557138468),(1461,2056318),(1463,382835108740366361),(1464,11073495093),(1470,454916894383218708),(1471,31435797948646748888268820),(1472,64080189707046046227693714),(1475,486445941273698372),(1477,3984965149813753159748),(1478,17047142519),(1481,56629211357225),(1483,1031423832416952468),(1485,81919522545746),(1488,64875548565542),(1491,55529699713065),(1492,292766964148150304),(1501,396363500009848852),(1502,486445391383535689),(1503,454893802491289620),(1505,67625871384596),(1507,6778429485),(1509,65289853454972069885542548),(1514,4362510356),(1516,869294245227561108),(1517,9445602264933327020201),(1522,108307801612370),(1524,14351864145614343290884),(1529,9224389968582155886770),(1530,4990007617582793082264600904409108),(1531,396363500479750164),(1537,4353827965997123420182),(1541,129207985578148),(1544,32989040255012),(1547,1026913077574344741),(1548,463904850170945558),(1555,5839167556),(1566,139650796011665),(1567,1153051262549622895),(1580,382838957366747161),(1581,46732801245209),(1584,1153061708850094270),(1591,292768064666443817),(1593,531476438982516743),(1595,486445941139071012),(1598,382838957232504857),(1615,8523276326),(1619,3763523139640452431888),(1620,3837170490052855488520),(1629,2251510887994791519974630409420804),(1630,999917878961684551),(1631,30528623955072464741277704),(1636,1053962173263904832),(1637,1053962173263806516),(1639,130307833151588),(1641,463895503181217827),(1643,2576128492272046993798200480104454),(1644,30528623955072462795079700),(1646,463926291654434857),(1648,2576128492272047016320048250077190),(1649,463926292661215268),(1655,1053962173263822902),(1658,69825498636353),(1667,50033685340180),(1668,17181769957),(1670,1053962173263708200),(1671,572024230804963393),(1675,302093036734689096261987229717),(1676,69826908004383),(1677,100063746375747),(1679,235228555994759613458237407236),(1685,292768063391211537),(1686,17248010304),(1687,35738154819625),(1690,35738154688537),(1691,48384216424468),(1694,10883876259756947587076),(1700,7084364968207005712532),(1701,106115154485396),(1711,106115154485412),(1712,486445941138989091),(1714,100067638698036),(1717,138002400968756),(1719,15906078820),(1720,15905620012),(1723,3837125451857222836232),(1727,64874877280281),(1733,8707894651364618567812),(1741,900805694293991495),(1744,100063477383175),(1746,5906276419),(1750,292766963879583761),(1754,4686022464116690862106),(1758,572024226576678938),(1762,2109588495269298967992738181750792),(1768,499956736397221924),(1773,481942341511651369),(1779,9224480046622621212819),(1780,69825498636343),(1788,1153027619828375712),(1789,572024230268117079),(1791,572024229194113079),(1793,3800484178484351311913),(1794,14499438109751106387972),(1801,38387305919409498479984711),(1804,215510050996295),(1806,160627567726412864958653021312499385942020),(1807,572010483352567839),(1808,436884902009823263),(1813,3726625139097782788121),(1814,17181802731),(1815,17181802707),(1816,436884902143983641),(1817,572010484896292944),(1835,65289853454972069885542553),(1849,436884902009708561),(1869,8560158544446459527332),(1876,4353900032388126613551),(1878,7969822189595405746312),(1885,32644834507274265884655636),(1889,140203102052525),(1902,7896071203610115440665),(1905,7084364974254185283648),(1911,1026920231715643492),(1920,8560118009301034123397),(1929,31435650374687562141933576),(1942,140754267496621),(1943,8449581680390569533588),(1954,463901001746030614),(1956,74356059205296692592320662),(1964,3246771085906261729288),(1966,819750800968704165),(1968,3579064689608527888401),(1969,572024230804963375),(1973,48384216080403),(1974,31435797948646747076239365),(1978,17181917389),(1985,54429986775078),(1986,35666558697448435058401305),(1990,1026919682362122292),(1991,106115020169379),(1993,531454995149824019),(1995,486445391383273517),(1999,69825901027369),(2001,83017289097254),(2004,100617462030500),(2007,17046683744),(2008,14227865684),(2025,1053968221517553861),(2031,954868679756455989),(2036,1053967671761666148),(2044,8707894651364685750405),(2045,9445795942808658911377),(2053,98966516015124),(2056,292763116193030185),(2077,98966516015165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481204 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e7c02b8d2d1425 0x15e34f8a0107ee 0x27944ec8959136d 0x190c31d860b08ee) (w 0x16ac2ca80630966 0x9bc34f829d042a 0x27b402b85b50b42 0x1a7c18c80b90666)) (q (w 0x100402483ff0fee 0x16d42d0849710a6 0x1a7c3b9868300ae 0x1b634f8a0104de) (w 0x45205cc69f1401 0x464797897d07a2 0x15ca08ac54f165e 0xf4408c8bcb0ffa))) (q (q (w 0x2a9c10a895882b3 0x26dc23f815912ae 0x16544f2898513b2 0x190c259806d0b56) (w 0x207457a80d501a6 0x16d4341849710a6 0x1d3c3b980f702aa 0x292c02b85a100c6)) (q (w 0xda0acc26f0d3e 0x85411185f31326 0x26fc4418aa708fe 0x296c597878312be) (w 0x3b0c01b41b18a9e 0x25544f08aa70446 0x4ac24985ab0362 0x207457a80d501a6)))) (q (q (q (w 0x16d4341849710a6 0x16843a780f702aa 0x1ec4137869f1496 0x16540ac84770c16) (w 0x18c3a3877300ae 0x260c565898c8363 0x6c408a8a62837b 0x6f42da80f70522)) (q (w 0x1d1c23b860b0f62 0x292c095815900c6 0x1a7c13786830926 0x16542d5806d0ee6) (w 0x2b2c4f9406d80ae 0x182c3d8806d13ba 0x124c095815908ee 0x12cc3418a4b0e8e))) (q (q (w 0x9bc34f877300c6 0x15e02b85ab0b2a 0x1b6115807b016d 0x19744be8ae30b3d) (w 0x15c2ff8902816f 0x15c2ff8906822b 0x8446cd868282b3 0x15c137869f0ee6)) (q (w 0x15c25981590bfe 0x27e443a4115822a 0x1f8c07841598ec6 0x1ec45c9898d03e2) (w 0x1d1c30586250c4e 0x2e41fa806308ee 0x15c08a85c50ee6 0x2284225405781ee))))) (q (q (q (q (w 0x232c09a890280c7 0x29b42fc84fa8173 0x64443e80ea81e3 0x52c4ab84d5129e) (w 0x3c431286290c16 0x1c1453687cd0c46 0xd9451c83f500ae 0x3ae5c9826f193e)) (q (w 0xda078c5ff11e9 0x1f345a9862900c6 0x7c41fa8a6d01d6 0x327c1b28a3901e2) (w 0x15c3828b9304de 0x18e1378c9f0182 0x1f3431285ff0171 0x1c140318faf14da))) (q (q (w 0xe8c64f8b9300ae 0x28e41fa877304de 0x1164340406386ca 0x2e4c69640eb88aa) (w 0xa62078c26f193e 0x1fcc150829f1082 0x18e40ea815b0132 0x16e407887cd0c16)) (q (w 0x2e4c02b87051f26 0xe5c6d083a30812 0xd9451c840b07ea 0x1a7c13780eb00c6) (w 0x2ec15040998ee6 0x9e205ac9eb016a 0x23aa04ccb930132 0x9bc64f80991422)))) (q (q (q (w 0x9bc64f81788133 0x2ee1378c9f1216 0x102c04c81550179 0xd941cb8da11472) (w 0x18c5c987730812 0x182c69687cc81d7 0x327c02b870501d6 0x9bc1b28a3907ea)) (q (w 0x2ada075c0bb1726 0x2e4c47a80eb0b56 0x18144ec40eb80c6 0x1e643eb8b371206) (w 0x15c38285ab0b42 0x3c61b28a3907ea 0x1f5c3e6860b0179 0x3c40aa80570e0a))) (q (q (w 0x18c04c80bb01d6 0x28e46d083f50816 0x1dcc1cb8b930812 0x24489406386ca) (w 0x1b45df409992c2 0xd740348b4b04de 0x2ee3eb816a80db 0x2f0a06dc40d01b5)) (q (w 0x196442b40eb81f2 0x1fbc2de878881e3 0x89460c832f064e 0x26c43487c51952) (w 0x25c204dc26f00ba 0xe8c09884ad065e 0x3e4c112830d06ca 0x125a07bc21704de)))))) (q (q (q (q (q (w 0x3e0c1ce8681026a 0x85c3f5884b01ee 0x3de1378f93044a 0x374402a819f024d) (w 0x26c07b829f02d2 0x1a7c7c980570b66 0xc3a02ac77304de 0x3744193826d0306)) (q (w 0x3de02c8d768137 0x30640958cbd0731 0x91c01b41159472 0x4c61a48036824f) (w 0xda0adc257006d 0x92401b416984a6 0x5e637c803682d7 0xda0c1c2fb006d))) (q (q (w 0x1c0c01b41b185e6 0x75617b8036837b 0xda0f1c2d304bd 0x20c01b4211868a) (w 0x91e37680368107 0xda124c2cd006d 0xb2c01b42538676 0x97e176803684af)) (q (w 0xda135cabf006d 0x228401b4279958e 0xa7e6fc80368533 0xda150ca07006d) (w 0x1c0401b42a997b6 0x6560ca8036855f 0xda158cb97006d 0xb4c569420d841a)))) (q (q (q (w 0xa6e14d80368567 0xda15cc4bd006d 0xcf401b42bd94ba 0xb3632080368597) (w 0xda03fc07f006d 0xb4c41142cf8bc6 0x3c6078803685a3 0xda169c2d3143d)) (q (w 0x3cb401b42d59112 0xb6e2b5803685b3 0xda16ec533006d 0x30c01b42df9176) (w 0xb867fc80368187 0xda171c5c9006d 0x28cc01b42e593ae 0x80e101803685cf))) (q (q (w 0xda09fc13f006d 0xa2401b427b84f6 0xa263cd82d8806f 0x2232130c2611311) (w 0x1c9446c42d982d2 0xbb600a800d05d3 0x2772177c47312a1 0x4469426184c2)) (q (w 0x1b62179c96112da 0xbb2124c6590492 0x82c15d42ed802e 0x236c00089b48417) (w 0x496169812485eb 0x1f92169c6770a11 0x6c217bc42f06ba 0x67c17f42f98dae))))) (q (q (q (q (w 0xbee3df8736833f 0xa8668683cf0541 0xbfe0bc88c10f4d 0x4fa150c0370541) (w 0xa8448988510262 0x1e6c3ce8b6b0ec2 0x1e9c17f84fb04ce 0x245447a42a182f2)) (q (w 0x33bc1718b808603 0x5c00680150e2e 0x1d540aa8301006e 0x99c3cd879d16d6) (w 0x5e43d382ff09f6 0x182414f42a18542 0xdc12e83d11476 0x5e43d3879b0f3a))) (q (q (w 0xe3a14fc2a105fe 0xc02150c1ab1396 0xbfc27d8267053e 0xa7e0bc87a70f36) (w 0x247420b8253088d 0x21ca129c3cb03a2 0x334c00186e309ca 0x86c2a28b7f0a02)) (q (w 0x345c6b0836b04d2 0xe32284b11336 0x8541158d5f11e1 0x352c2f681248437) (w 0x23c2092c7e11abe 0x86c148812516ca 0x316c12e42e3920e 0xb8c14f825311e2)))) (q (q (q (w 0x15747cf88f30436 0x23fa10dc7e1120e 0x27c3dc80370bbe 0x29c0a5409f85c6) (w 0x1dac09a806d11e2 0xfd459b89030172 0xd943828a390746 0x27c479826f00ae)) (q (w 0x157410d890b16d6 0x1f8448386970ede 0x7540b5808680db 0x113c61e87bb0186) (w 0x2f1c0bc82a90176 0x10b41ea809511e2 0x21e47683530fc2 0x8546da82bf0361))) (q (q (w 0x3d45b78bc70fda 0x80204ac79306ca 0x6e43ce879b03ea 0x1c7c22387a7187a) (w 0x151404a88f1079e 0x1e4c64f875304e6 0x191447b888b1216 0xd9447683530fc2)) (q (w 0x23cc7b5876f1afe 0x1b404388cb0b66 0x47204aca5f120e 0xf3c74d8447063e) (w 0x23ec47888c90d7a 0x2c8c5de8bc7042a 0x1f8404a86db02f2 0x1b448388ed06a6))))))) (q (q (q (q (q (q (w 0x9c411b88fa812b 0x242422382151132 0x1f844838d5f03e6 0x23b404a83c906a6) (w 0x8c45b7409f80da 0x217c04f88f106be 0x21c46586f702f2 0x742053c90700da)) (q (w 0x2dbc10a823104f6 0x217a061c7e106be 0x297c223879b05a6 0x29c06188f1013e) (w 0x21c46580950792 0x241c03688ed06a6 0x1bf2036c5830fc2 0xfc41af855d085a))) (q (q (w 0x193458f8562812b 0x1a840df8c03035e 0x222c47d8d9b054e 0x1e14133876f11ee) (w 0x150c2cd890b0faa 0x446588f30012 0x12c010806d11ea 0x446580090aea)) (q (w 0x23d42ae817711e6 0x1e14211402180da 0x1f2c3118200813f 0x1f543c284210e3a) (w 0x2ab45f285ea814f 0x166c2a180a7015a 0x173c07489030096 0x1f5404f80011196)))) (q (q (q (w 0x99c2ae81771216 0xe0204fc06d11ea 0x29e3a7864d163e 0x1a840df8c03035e) (w 0x130448185431b36 0x27c47d80410b5e 0x1f5401088ed0d3e 0x232c3b788f71116)) (q (w 0x23cc3c282670002 0x23d42ae81771216 0x1854053402180da 0x366c35081bf1806) (w 0x1dbc47b888b0a86 0x23cc3c282670002 0x23d42ae81771216 0x1a7401085ab00da))) (q (q (w 0xd841bf40a791f6 0x229c03b40c38432 0xd7c47b888b06fe 0x1de03688f512c6) (w 0x29c03b800911d9 0x1b447a80011196 0x1de002802111e6 0x1fca053c32b0a49)) (q (w 0x17c05380b1039e 0x30c5f487eb0ff2 0x16ac000869f1ce6 0xc0c0f787f280bf) (w 0x29e44584410876 0x5f40a2806f0159 0x2fdc61380ed08c6 0x29c0e580b105fa))))) (q (q (q (q (w 0x150c03883cd0ede 0x23b400485750096 0xbc403b84a500be 0x23dc4b180210b56) (w 0x446588f31116 0x1f0a025c06d11ea 0x6d4483888d0a4e 0x3b410a821d0442)) (q (w 0x7e41b0838106fe 0x22543a540a780e2 0x12c04680af0276 0x29c3f887eb1036) (w 0x129402f88ed0012 0x842d582f100ee 0x232c47b888b12c6 0x23cc3c282670002))) (q (q (w 0x23d42ae81771216 0xfe43f9402180da 0xdbc14d8777015e 0x39cc69787f28097) (w 0x229c445804b11da 0x139c07688c28097 0xea410a8225042e 0x232c1e3836f1116)) (q (w 0x1b447a85ab0002 0x6ac16c405f8d3e 0x39cc697805f071a 0xdbc3c288ed0c56) (w 0x446583c7114e 0x5dc485802111e2 0x1b447a88f30aba 0x11cc07e8d0680bf)))) (q (q (q (w 0x2c8c55780d3011e 0x93c11e8907098a 0x23c400088f7042a 0x201403688f50b56) (w 0x15ec3c340778522 0x273c14d807708d6 0xdbc133804b00be 0x23c400088cb078e)) (q (w 0x15740bb890b0042 0x12e479806d11ea 0x216a02fc3c70b85 0x130448185431736) (w 0x27c47d80410b5e 0x23cc01088f10096 0x5dc48580011196 0x8603688f50aba))) (q (q (w 0x242c3ea82670f4d 0x1b447a855d02ee 0x1bdc2f888fe8097 0x241a025c04b0dd2) (w 0x267c35c88fb1682 0x2c44f78077056a 0x3884445826504ea 0x12c0ec82910042)) (q (w 0x232c47883d3064a 0xab403688f50002 0x222c21d8439001e 0x23d4010876f11ee) (w 0xfdc010404b80da 0x12e025806d11ea 0x12c03bcb9311d9 0x8603688f50042)))))) (q (q (q (q (q (w 0x12e036807711e9 0xb7c54281ab1119 0xfbc541836f078e 0x12c479807791ea) (w 0x1b447a80011196 0xb74545404b8042 0x23609383d308d6 0x8402583ef1506)) (q (w 0x1b447a80011196 0x1e9c08187de8043 0x234476840902f2 0xfdc1b2839f0742) (w 0x2a0c03b88f30ee6 0x10bc47b888b07de 0x12e00088cb04ce 0x1e9c7ba85df0a31))) (q (q (w 0x242c036c7d30a46 0x1574133804b02ee 0x1e64036404b8042 0x3943fe406d8042) (w 0x357c6a58a0b00ef 0x1aca04fc04d02be 0xa7c5c0812501c6 0x157404f836f1a96)) (q (w 0x23d43f085ed0042 0x217c3d340a78096 0xa240d08179027e 0x25447840af8fc2) (w 0x12c47a80af014e 0xb0469e81fe812b 0x161452181db12c6 0x222c1f88c9f03ca)))) (q (q (q (w 0xd94206802111ee 0x6e40fa824a814f 0x1c7c22380c700ea 0xd4c1e78f010576) (w 0x1f844768087034e 0x270203ac293120e 0x35fc09680f71eda 0x21e11386a50b66)) (q (w 0x161c4d584290c7d 0x72c0f885ab1a32 0x23ea058c40d0eda 0x3b42ca85c719b2) (w 0xa8c029817d030a 0xf44058844f064a 0x89c6ed80871196 0x99403a86a50812))) (q (q (w 0x222c5838c9f0256 0x240c3f0876d11ee 0x23c41498907026e 0x2bc04a88f3014e) (w 0x12c47a806d1216 0x155c37f40218042 0x140bc813c8097 0x242c09b890280db)) (q (w 0x227203ac25b0382 0x68c03880a10c3a 0x8406f8900810f 0x4843928aea812b) (w 0xe3c050c119021a 0x23d40108901050e 0x96c1b783b906de 0xff41fb890b11e6))))) (q (q (q (q (w 0x23d41f78c6f07ea 0x2404101809511da 0x2b7c2fc40958042 0x8448080971206) (w 0x29e3b687b50c16 0xfbc1fb8a2d0c65 0x23cc1e988cb0042 0x144448540af878a)) (q (w 0xfbc63783f507fa 0x31e0eb88ca8163 0x25405780b111d9 0x42c48540af91ea) (w 0x69c16781390eca 0x23d4050809507a6 0x2bc0bc80211202 0x25a2058c8f300ea))) (q (q (w 0x240c053854f0b82 0x1f7c4858de90f26 0x240414f83f70fa6 0xe5c1ed87730042) (w 0xa44057809511ea 0xdbc25c86e4814f 0x153c0e080a711e6 0x1f4c4858cf51206)) (q (w 0x240414f87df11ea 0x2c2053c0af0042 0x2bc05388ed058e 0x1c1437d8980815f) (w 0x100c09b86b51206 0x23cc5c6890b00ea 0x23b41e281a70dce 0x2bc1468371014e)))) (q (q (q (w 0x23d40108901012a 0x1e4c1fe80ee80eb 0x1522053c1b3012b 0x3fa057c9950a4e) (w 0xa8c00f836302ba 0x88c054901102e2 0x23c414880ae8153 0x1b2057c21500ea)) (q (w 0x25448586eb0eba 0x4c415a83cd1196 0x23dc4458283034e 0x85447a807511e2) (w 0x54a036c0af11da 0x23c404ac8f71116 0x1b447988f500ea 0x1d447888f5164a))) (q (q (w 0x2be59288f080db 0x23b410a8d6f0245 0x2bc11889070446 0x1d4478806d11ea) (w 0x1d606180a880db 0x23ec23f8b310dc9 0x240403686950d3a 0xcb403a40a98042)) (q (w 0x2dc4605407587e6 0x1d447640af91ea 0x222c05486e5015e 0x23d4010890111ee) (w 0x2a6010863280eb 0x18ac02f80130065 0x2034080861a8027 0x2d8c3f78be90f12)))))))) (q (q (q (q (q (q (q (w 0x232c2dc80f71c62 0x9a402980d30026 0xa74151888d04da 0x222c10a824504b2) (w 0x2a43b7802111ee 0x1b434f807511e2 0xe4c47a88ed065a 0x1d4478836f13aa)) (q (w 0x16dc4ac88fa8027 0x284122865301da 0x240408c88cb11ea 0x2a403a88f10042) (w 0xf1435c834080bf 0x594029805f11da 0x28446581d70b72 0x240400980ed0232))) (q (q (w 0x1d447880a90042 0x1554476401391ea 0x8448080a100be 0x14e47a807511e2) (w 0x17e1278a610725 0x17402c830d033d 0x9bc7188b631b8a 0x23b434f832d00ae)) (q (w 0x222c0eb85b900be 0x2a4036876f11ee 0x23cc47a807511e2 0x1b202cc0530026) (w 0x4c47988f51726 0x23b41278a448027 0x14c02c88cb0026 0xae2009c07511e2)))) (q (q (q (w 0x23d2029c0130d72 0x14c4788059812a 0x1b542d8890280bf 0x9c48587e703f6) (w 0x34c5ea8b25014e 0x121c321865308c2 0x23ec020866f1fa6 0x149c35c8c0b059a)) (q (w 0x1b447b888b0596 0x23d401089010cba 0x23c4009822f0522 0x9e02f88f300a6) (w 0x8a41528dad0959 0x3c7a283ff0432 0x1dbc50b8c1104de 0x5240ab400f8d3e))) (q (q (w 0x34bc69a80ce80a7 0x17e59282290432 0x23ec6cd85a50afd 0x91c13b40758ede) (w 0x5642e689970ce6 0x364481807508fe 0x232c07f805301aa 0x8a4485878500be)) (q (w 0x2c9405382150432 0x222c00788f317aa 0x84480806d11ee 0x23d401388ed0026) (w 0xe4a007c8f507da 0x8fc03188f306de 0x9c476800f11e2 0x1da2007c01300da))))) (q (q (q (q (w 0xdbc16d82af0e36 0x402c3c2823f0142 0x3b4010890105c2 0x194c050900a804f) (w 0x23d40108901004e 0x9e00780ed0026 0x194c05080a711e1 0x8448088f71116)) (q (w 0x14e485800f11ea 0x23d447b888b014d 0x15c4339405f9216 0x14c02f88f1047e) (w 0x4c0108901004e 0x15bc4b44027801e 0x8fc2a7867308fe 0x17c09b88f11206))) (q (q (w 0x1b43b7890b00a6 0x3c00980211202 0x1da2029c02711e6 0x194c157871b0f06) (w 0x28405c82db06e2 0x8448081190242 0x23b41d0822f2016 0x1dbc031836507ee)) (q (w 0x3c076801300da 0x14c47a802711e6 0x10ea007c0130a4e 0x1f41fa81ad018e) (w 0x17e43c286e518c2 0x23b448585f316d6 0xfb40028ba7014e 0x241c03688f71116)))) (q (q (q (w 0x8448088f5001e 0x4e478805911e6 0x216c4768b9311e5 0x4c47a806d011a) (w 0x14e0668cd6804f 0x1e9c02987d31215 0x18e405f86c10f36 0x2abc36d85010dca)) (q (w 0xb1c1c982151646 0x1a5c47b888b06de 0x2404036800f120e 0x75c2dc80130042) (w 0x16647a80271196 0x2c64406810102c9 0x9cc00d84ad17d2 0xe7c446812d1d52))) (q (q (w 0xfdc1b983a1087e 0x222c47982cf06ca 0x191434b876f11ee 0xde4036800f120e) (w 0x16e4009802104f2 0x23d401388cb03ae 0xeac3b4401b80b2 0x1b943cd80f10cb2)) (q (w 0x15a410183890716 0x4c00d88f50142 0x3c2013c0211202 0xf6c37282e50556) (w 0x2841c58389004e 0x2404101801b0232 0x2a447a80130042 0x6e1e98e568027)))))) (q (q (q (q (q (w 0x232c2dc81d717e9 0x1e0c2b980ed0232 0x9e01089010a9e 0x18e427e860d1411) (w 0xec46540598c7e 0x8448081cb03ae 0x6e2e6801a80bf 0x16448185bf004d)) (q (w 0x17c00d88cb0b72 0x8cc23186e50d82 0x198c47888ed042a 0x23dc7cb8a250cca) (w 0x9447d86450d2e 0x241c00980a900da 0x8448088f5001e 0xca00dc7990912))) (q (q (w 0xf4c01d80711d5a 0x23ca013c1190b9a 0x9c4768e0310b6 0x240400d876f0232) (w 0x9447d802b11e2 0x23d4009888b0042 0x9e007890700da 0x1b7c011884910b9)) (q (w 0xcb40f68e3101ee 0x191434b82271446 0xce0eb85b9004a 0x23dc423809d0fd1) (w 0x1b400d890b0ede 0x4c36e86df11ea 0x2aba01dc00f120e 0x1b7c01d802302de)))) (q (q (q (w 0x241c03680250042 0x75c2dc8013001e 0x8e47a80271196 0x10fc20181df01bd) (w 0x75c01588f11202 0x9c465803311da 0x241c009801b1216 0x8447a806d001e)) (q (w 0x3d640b2402b9116 0x387c3f980610fd6 0xac0e683290662 0x8c33280e1043e) (w 0x232c2dc81d70066 0x23dc4458025004e 0x1b432286970042 0x242c009800f120e))) (q (q (w 0x3e05488f50036 0x4e01088c11201 0x6e3d386e90dc9 0x1f8401089010026) (w 0x4e08f800f801e 0x21a010c10f001d 0x962e380238382 0x270a013c3f30041)) (q (w 0x704184802302ea 0x171c03886bd0afa 0xae6f489208047 0x243a019c5f7001d) (w 0xa541c8403b978e 0x17e088800e80b3 0x3a030c0691ac9 0x8ec4c2406d8bfe))))) (q (q (q (q (w 0x1f617a897c80eb 0x21e4898001123d 0x6441bf8b6f004d 0x78c1138d5f18ee) (w 0x1bc436d87211a1a 0x11742308ccf02f2 0x1bdc0068017002a 0x256303800e811b)) (q (w 0x27632386dd0cc9 0x2772050c22719c5 0x2162053c9890156 0xb144fa40a9881e) (w 0x7a400740af8586 0x1d8c3c9827e8163 0x100c1cf40b98eb2 0x1a3c4b940bf80ce))) (q (q (w 0x1aa4148896712de 0x2722061c6a50d3e 0x153c3fd8097029e 0x25e06080a71376) (w 0xf44b288b90095 0x50c27c8661040e 0x10bc34a809702be 0x1a7c0bf86a50d52)) (q (w 0x1bfc03b885a8097 0x120c00288b912ae 0x83c0af823b1a12 0x5fc34a868909f2) (w 0x279402686a9136e 0x12e34f86a50096 0x16ac2318727017d 0x1a24048806d09f2)))) (q (q (q (w 0x1aa421789b713ca 0x1de3b686a50d3e 0x1abc026876d0145 0x24634f84030d2a) (w 0x248c7ae83c105f5 0x1bc433084850d56 0xa44036814309f2 0x104a04bc04d0382)) (q (w 0x24404b83090d56 0x1dc0e086950522 0x1a7c026804b0186 0x3e8c3fd40918182) (w 0x24405389bb0a9e 0x30c033840300ee 0x1a7c354842f0096 0x327a025c0c10d4a))) (q (q (w 0x3a033c97300ce 0x33d403640919272 0x30fa025c0c10096 0x2d4c6fd81a102f2) (w 0x25e3f086950f26 0x2d4c01b80331fd1 0x27942be86a51312 0x1aa44dd80c1012e)) (q (w 0x1a7c352804b1312 0x1f842f68066806f 0x12c352898911ce 0x3bbc6a540978182) (w 0x5542ba80c90147 0x34405140a78786 0x26ec34f80a713ca 0xa447c686a50d52))))))) (q (q (q (q (q (q (w 0x262401b809700ce 0x1b406086a50096 0x2192033c583006f 0x7040b140978926) (w 0x245c2ac8de71416 0x1b4378815f0316 0x13423d817b1992 0x1afc24985208147)) (q (w 0x3040b1861302fe 0x1b42be89850b36 0x2522051c9830146 0x19c4be80a3066a) (w 0x1a7c354804b0d2a 0x13405b4067806e 0x1343788afe8147 0xa3c08b8010814f))) (q (q (w 0x13e43788281090a 0x28c053806d0fc2 0x1aa434f803700ce 0x3fea008c04b0d2a) (w 0x1d841c940378a76 0x19e08b87328097 0x82051c24d17b1 0x2ec060402181f2)) (q (w 0x2de5168b0a814f 0x13fc38684fd170d 0x17dc17686c11006 0x5544cc89dd0c0e) (w 0x33844da40bb90fe 0x2ec00c86b70e0e 0x21bc31f85290e6e 0xcac3ec87f70fe6)))) (q (q (q (w 0x34ac7188705064a 0x343c3d98d190b0e 0x2c2c0bc81d70b72 0x1db427d89991166) (w 0x1ea400883fd0f26 0x13ec05b800f07de 0x79c45a40b787fa 0x276401e82450382)) (q (w 0x2cc27c8661009a 0x10a01ec15f00c6 0x10e1fe8fb1145a 0x17dc3038c0b10a1) (w 0x65c0e4807e80c7 0xb9412b8b07032a 0x37fc3c0860b04f2 0x5e40d88183057a))) (q (q (w 0x109c09387930262 0x1bcc3d4842f0536 0xa6c0938a3d12da 0x3f7c4aa80b7123e) (w 0x10c1f7800f085e 0x247c01e896c80ff 0xb44e282410bfe 0x2554007807f034a)) (q (w 0xff40218fdf07de 0x6a4543402d885e 0x10e02880c0807b 0x302028c11b001d) (w 0x13ec016807f8fa6 0x251c005803a805b 0x446885151752 0xfdc19481fc8077))))) (q (q (q (q (w 0x1844a389af06ca 0x101a030c8971296 0x15143cb83e30ede 0xfd442c801d0a22) (w 0x16a46ed82a305d6 0xcb41138b611a5e 0x184005890f1f1a 0x252c32e803b03b2)) (q (w 0x229c00088d1112e 0x1f4c15982670282 0x2e01682b30226 0x332a00ec26704a9) (w 0x44a01dc5f70c0e 0x186005802d003a 0x29ac0298465129d 0x252c231866d09f2))) (q (q (w 0x362a029c65d112e 0x6240ce808304be 0x14c2b0875107d6 0x1b6412482bf067e) (w 0x1b0432887050396 0xec3d984bb087e 0x2ac3b6879307fa 0x23440bc801d0182)) (q (w 0xb42d582670002 0x18481d890f0016 0x4434f80a480a7 0x1cda008c6950d4a) (w 0x1b043828ce107ba 0x1e4c32e803b0f66 0x14a406080ab0eda 0x10c431f8179003a)))) (q (q (q (w 0x14c19284370656 0xb42d588971296 0x44030903b0016 0x740604011921e) (w 0x743b68952803b 0x46005802d0022 0x304055816700c5 0x44148800f04aa)) (q (w 0xb421782670016 0x223c60180088017 0x11402488871b42 0x9545a98da50386) (w 0x258c1af800104ce 0x1a42d583ed05e2 0xb41f681770182 0x460bc87a68013))) (q (q (w 0x226a004c0090015 0x2e02280471456 0xf0c1b780cb0bcd 0xee004806c803b) (w 0xb4022c605001d 0xc1c65d40478002 0x14e01689828093 0xb2030c1770059)) (q (w 0xf2c29c40638156 0x29635c8a6680d3 0x202055c6b90469 0x15142b040818ece) (w 0x2de2d686c68167 0x263a05dc76d0f61 0x36940c340bf906e 0x1ae3bc806a8187)))))) (q (q (q (q (q (w 0x4ba063c77d0229 0x1f3c0e940c998e6 0x3363c280c08197 0x302067c25b0181) (w 0x1c6406040d58fae 0x37e20d80c081b3 0x302070c41d0181 0x1f3406040e3883e)) (q (w 0x3a63e480c081cb 0x18c2060c7c70181 0x42400740ef8f52 0x3d60f5800e81e3) (w 0x3a07ec199001d 0x66c00740838106 0x4060f0800e81ff 0x2612007c19d001d))) (q (q (w 0x3b7424983091f0a 0x3c448b41098612 0x150c0c0410d80a2 0x163c0e280ee821f) (w 0x182c09585f481df 0x16c05487b28223 0xfc4c2858b0e0a 0x346405b897d02da)) (q (w 0x27407b8979113e 0x1ed201fc6a50eda 0x16e3c983eb1a3e 0x14fa054c0951995) (w 0x5e41358183018a 0xd4c13882150462 0x25428d8d0d034e 0x3fa205bc06d0fc2)))) (q (q (q (w 0x1abc05b80c5812a 0x2182054c0a9109a 0x2852054c0a9012a 0x1e9c1388b7d042a) (w 0x89c5ec8d0c816f 0x3aec33480ed042a 0x1a8c2da80b70db6 0x2547f4886108d2)) (q (w 0x1b4054829f09f6 0x1f8439d87e10d5e 0xf54058844e8153 0x2a601980a8816f) (w 0x19a089c353016d 0x1bc400c86c5051e 0x2a208ac06d0502 0x6443d340a9808a))) (q (q (w 0x45e30085f31ad6 0x132c268853b00e5 0x33bc2f687210ba6 0x1b43f08b1d1bd2) (w 0x46602280a902da 0x133c080872d0895 0xdc44c8073015a 0x1e8468686a5011a)) (q (w 0x5b43f085ed0e42 0x6ec2254037856e 0x2b40a88593038e 0xa2c0378353004a) (w 0x90c46e82b7006e 0x13a444281190382 0x13d403c845d08b6 0x1f840ee816d08be))))) (q (q (q (q (w 0x25400640258152 0x963f080250e76 0x1f8439d8095002d 0x1cec04a8014806f) (w 0xcc01b80250fc2 0x1bdc29a8738804b 0x11a41138b7e806f 0x35c0d3828a80df)) (q (w 0x5400b80790112 0x177c374800d04c6 0x21f405680370f4e 0x30407180e101be) (w 0x33c5b5804301d2 0x282a006c7e1004a 0xbb46644015809a 0x38c07080ac806f))) (q (q (w 0x1e61b78bf280e7 0x2264b9881f1311 0x60d280010059 0x145a016c04500c5) (w 0x1804428408d86e2 0x2a63d385f30f36 0x3061ab80d50899 0x51a06bc04500a5)) (q (w 0x1fc00d40e1892e 0x1be354806e8233 0x3a606f80cd01d1 0x63a08dc5a11c65) (w 0x207457a411d8f9e 0x47e42588531c0a 0x1a043a7864d1c39 0x19403d811f092e)))) (q (q (q (w 0x14a032c69f04de 0x69c489851b0152 0x1b4374800500ce 0xa3c276898912fa) (w 0x2a62be802d00f7 0x144d485290235 0x1ec4c2816d00da 0xa7a03dc02d0152)) (q (w 0x46e01680a980fe 0x4e02f801304c1 0xdc41b985791109 0x4c02388e707a6) (w 0x2244924047885e 0x46c217836f008e 0x249442d8088808f 0x22608d842f0026))) (q (q (w 0x11c2178013071d 0x462009c08907a6 0x4c130802d16d6 0xa645284013885e) (w 0x11e0e8810101ea 0x7606f80cd0039 0x10a024c04900b5 0x21f2044c70500ae)) (q (w 0x2c4224844f01c6 0x283a08dc0d507a2 0x38c03983d110fa 0x22402a80e511ce) (w 0x25cc00689a5117e 0x17cc4ee85df003a 0x1f845b587a70986 0xa7a00ec0131312))))))))) (q (q (q (q (q (q (q (w 0x3f445240e38fc2 0x4c4c487e11a96 0x3e3c02a892481cb 0x22fc02f8eef11ce) (w 0xa7c049800d134a 0x25cc00989890fc2 0x154473411f81ca 0x3e3c1c7892507a2)) (q (w 0x344d288bf06e2 0x26243f0829f0126 0x47c07289730026 0x347cf801c8127) (w 0x4c4c487e1053e 0xe3c1b98884803b 0x7449283cf0146 0x3944b9811f0126))) (q (q (w 0x312009c0131312 0x35c400ece2d0062 0x4c4ad83f10127 0x3162f984c28147) (w 0x28c0498c171435 0x29c049c01312b6 0x256c0518c5881cb 0x39607288e70026)) (q (w 0x24c07280dd12e5 0x2774062801c81bb 0x31f44ee40c581ba 0x2dc7f488e70be6) (w 0x741088105037a 0x256c1ae80a30126 0x22fc06d401d8026 0x1b4009895b134a)))) (q (q (q (w 0x8b200ec01d018a 0x1c07a81011132 0x24c00e89730792 0x2dac00d401d8fc2) (w 0x4c0368009005a 0x256c002801d1312 0x14417440138026 0x761158bba8037)) (q (w 0x3d22049c27313e9 0x514034816106ea 0x34b456487a680d3 0xf1c15040a396d6) (w 0xec05140c586de 0x3c400d40db8aba 0x35c05480da8037 0x1b408c80088153))) (q (q (w 0x10c24e40db96d6 0x2c8c43080cf02da 0xcc36d86e904e2 0x14c03f8f750f4e) (w 0x1b408c86a516d6 0x89c051832d16d6 0x1b82021c0130152 0x4341c7839506e6)) (q (w 0xf6c71589490356 0x1e9a051c15512c2 0xcc68640a99482 0x1fc3d38f750dd2) (w 0x2612021c04316d6 0x3b8c1c940238046 0x11bc5c540cf811a 0x3965b5801081bb))))) (q (q (q (q (w 0x4162d584691715 0x25f2072c07f01c9 0xca408140238046 0x25ec5d083a1135e) (w 0x13d43b983f712ba 0x13cc422845109d2 0xfbc104835b049a 0x2341c78395150a)) (q (w 0x36c02f83d310b6 0x236072804300da 0x3940468bc71291 0x10c04681730026) (w 0xcc37480368087 0x2dac03f8f750f4e 0x82a021c043006f 0x9cc102408d9602))) (q (q (w 0x3961b8845a81b7 0x35435e808d0899 0xf5421680b106a6 0x1a2081c04300e2) (w 0x466226887d0686 0x8c45b580d50c05 0x1ca08fc0430026 0xc9422587390a76)) (q (w 0x9bc591829d0db6 0x47c48782270112 0x4c34b842f0fca 0x462090c04301aa) (w 0x48406680df0796 0x10c08180b101aa 0x30403480ac8207 0xf2c06f80cd123a)))) (q (q (q (w 0x46c021406981b2 0x1a407440ad8206 0x9c4013837e80d3 0x246448782f70462) (w 0x1b406a80a70bda 0x29e0218013015a 0x1a65b580d500d1 0x255436d860100cd)) (q (w 0x251c0508a250112 0x64c08f894f00d2 0x1b400980a70522 0x46c02180d5015a) (w 0x841c240678086 0x8c411c8c5b004e 0xcc0c84021885e 0x2dac06a80278f4e))) (q (q (w 0x10c00980670042 0x111c07a80728043 0x34341e783530e3e 0x1e9c3748f750066) (w 0x1b6c51280d516d6 0x4c06a8b6b0f4e 0x10a010c0210086 0x39a010c021001a)) (q (w 0xd40be800f0bca 0xe541b881e3005e 0xf44058805f071e 0x2dac06a8010801f) (w 0x2da008c0430042 0x8ac62d40218422 0xd65e38012805f 0x1c1431b8e13028d)))))) (q (q (q (q (q (w 0x1af439e87350a52 0x27436d86df129e 0x16ac3f08b2319c6 0x4c006869700da) (w 0x9a021c3530022 0x382033c7e10f1a 0x1fac4fa884b0e0e 0x225c03380398072)) (q (w 0x45c4aa86451296 0xb44a4800d0fc2 0x1b46f4876d0026 0x183c08e40678022) (w 0x225c03384e30f22 0x45c4aa85ab1296 0xb44a4806d0fc2 0x372033c0110eda))) (q (q (w 0x1b7406140698dbe 0x8cc10f8469177a 0xf24080818c80e7 0x253c0338947000e) (w 0x85410f823300e6 0x16ac03488970086 0x3434b811712aa 0x25243f0801300da)) (q (w 0x10e01a8011005a 0x23c6f48e1919b9 0x5542168085128e 0x89c671894b112e) (w 0x443b685ab1446 0x4c00686970c8a 0x1f84036811712aa 0x9a434d40679292)))) (q (q (q (w 0x1e4450189f50c6e 0x184c38580be80e7 0x1cc3e7811d06f6 0x19c4688f6b01ee) (w 0x89c6ed84b119c6 0x16ac0348043121e 0x45c322869712aa 0x252403687e1001a)) (q (w 0x443b68013005a 0xd601a894b112e 0x19424b8d070e45 0x10e2d58ce319ba) (w 0x10244d58587107d 0x16ac0348043081a 0x37a404e804500a6 0x244c16887e50d4a))) (q (q (w 0x227c02f817310b6 0x4c01a897904fa 0x10e008802d0eda 0x10c3f08113001d) (w 0x3e021825d006a 0xdb458380af00b5 0x10e3c98365081a 0xdb464f85870125)) (q (w 0xbbc02dc793081a 0x227c4bc876d013a 0x16e434b80690c8a 0x10a032c0130022) (w 0x87c119840d0b0e 0x191434b806900ca 0x227c4bc85b90eda 0x19600880130052))))) (q (q (q (q (w 0x4a458380b90221 0x1ce0848067881a 0x1db4039827112f9 0x440098de9130a) (w 0xa34085407380ca 0x37a44c281c1021a 0x1d9408540898022 0x1cc10a80890726)) (q (w 0x261403281c1034e 0x19606b80111bd2 0x25e42dc8f6d0ee9 0x1a9400882d101ee) (w 0x35c03289130026 0xbbc7b589f480cb 0x1a5c44f8979013a 0x8547d482d080e7))) (q (q (w 0x341c0fc80728113 0x2c8c36f80ed021a 0xdb41a540738b72 0x1e4c3488d190136) (w 0x1cc255891301ee 0x4c322869705de 0x25e42dc80110eda 0x1ce01a8089113e)) (q (w 0x3441df80971309 0x244c037897d02da 0x4c076810d05ae 0x13c180406f8022) (w 0x4c3c9803e809f 0x1a94034804f0022 0x5fc03784ab1226 0x2242dc801300e6)))) (q (q (q (w 0xb400780650fca 0xfe06b80350022 0x1d4405780db1265 0x158c00b88a513ea) (w 0x2543cd80fd1ed6 0x27436d87a70062 0x1a5c3228b2305de 0x34dc02880f10fc2)) (q (w 0x5e2dc80ed1a0e 0x357c3f280290085 0x5c10a821f0466 0xb40768d371a0e) (w 0x16e441b8069007e 0x443b68645001e 0x5e01a80130d2e 0x274557845300b5))) (q (q (w 0x16e441b806905de 0x1a5c008876d0c8a 0x2c9c44040318026 0xdc43d38f750066) (w 0x2f641c9804b06e6 0x1f940188215044e 0x4c3f080171a96 0xfc0078011005a)) (q (w 0xfc0088025006a 0x1f8402284fa801f 0x3e01f800f002f 0x1b2016c30900cd) (w 0x1f84010400f801e 0x2a43ce82968043 0x9cc02440318512 0x346c1b68b071a32))))))) (q (q (q (q (q (q (w 0x1e4c64f89ab081a 0x2c007876d0c8a 0x4c0088285072e 0x34011403586ba) (w 0x446f48063006a 0xc0410a82f88047 0x8840758038806b 0x3e45b788271a0e)) (q (w 0x37a43b686450472 0x4414283970016 0xe61ae80130b56 0x34008807b0601) (w 0x18c01184570072 0x1a9a011c5ab0022 0x3c4bc8b7d06fa 0x2c138835d0eda))) (q (q (w 0xe600983970022 0x264401e87931b79 0x11140d883f5057e 0x3c01c83d50162) (w 0x85423480b31bd2 0x4c2d5801104e2 0x1a8c082403982aa 0x1fb46de403f8026)) (q (w 0xafc11c802901d6 0x1b6c01c84570362 0x20bc10a8221007e 0x8c23482710166) (w 0xe5c1ae800b050a 0x18c53f85ab0026 0x2ea005c00f0022 0x1c1434b826503ee)))) (q (q (q (w 0x184c08386cf0576 0x1403886bd079a 0x25f44b0809902f2 0x8e0088013001e) (w 0xaa403886bd0119 0x10b44b387e1004a 0x3c008802307aa 0x41c01a8bba8047)) (q (w 0x9f40bc800501f2 0x29fc2d5801112fa 0x1e4c0084029801e 0xf240028046806b) (w 0x8c01480398fca 0x3c008806314fe 0x43c04c40238016 0xa421687e48053))) (q (q (w 0x9f2014c01308d2 0xe400880130a3a 0x3c00580230052 0xc2005c01100c6) (w 0x2c489800f0fc2 0x33a005c01100c6 0x49c0c1808301fe 0x3c53f894902f2)) (q (w 0x2546b580268047 0x9e00787e1053e 0x38c48740238046 0x3c00580231226) (w 0x25b2005c01100c6 0x18fc4d581cb000e 0x41c17387050a52 0x3c0bc801100c6))))) (q (q (q (q (w 0x1622003c0530fc2 0x742011c5e101de 0x168c4b681cb0792 0x38bc01189d91bd2) (w 0x238400380410baa 0x1f840128021098e 0x14c48f817905aa 0x1e008800f0016)) (q (w 0xe4a005c02f0025 0x36f2010c16900a2 0x4464f89ab0592 0x3cc1c14023801e) (w 0x1b2c6de402586c6 0x3e7c2c3803d0046 0x10244d5840d160e 0x446f4876d0f26))) (q (q (w 0xa6036855d000e 0xa4005c00b004d 0x1c00880630fca 0x8e2013c06d0aba) (w 0x1574003800b085a 0x2c5a005c02700da 0xf44be802308d2 0x3e7c204802d0b0e)) (q (w 0x1e4c4d5840d160e 0x25840518de9130a 0x1b400386a50522 0x18c005876d0026) (w 0x8e00780110aba 0x11bc4fa80350005 0x2142b086c100f6 0x9400e855f0602)))) (q (q (q (w 0x3144a4822b01f6 0x16ac00386a504fa 0x25e43b6801300da 0x1574031800b113e) (w 0x3e011800f0022 0x4cc234805d1e25 0x28dc4cd8f630192 0x1a947b685430c26)) (q (w 0x1db400985ab0f26 0x25e40368007001e 0x44005855d00c6 0x26142be8300803b) (w 0x1574031800b003a 0x2c5c3d940258022 0x14ac407840f0f46 0x3c4c25b849b194e))) (q (q (w 0x11a402e80b3197e 0x1a9400e802512fa 0x25e40078d190f26 0x1574003800b00c6) (w 0x1db4009806d0b56 0x184c065401d8022 0x3db4322836d0fd6 0x1a9444f801d0006)) (q (w 0x16ac003800f0f26 0x25e43b6801300da 0x442ae80630016 0x1fcc2078814804b) (w 0x1fac01288251ec2 0x74322800306da 0x3c7b687931a32 0x1c3528023072e)))))) (q (q (q (q (q (w 0x1db4009806d0b56 0x44031889f12f2 0x5c001c55d0016 0x93c001c00301ae) (w 0x2e3788002800f 0xa007c6b90005 0x1944001401184a2 0x5e32980028027)) (q (w 0xa00ec6750005 0x120c00140238ce6 0x9e35b8002804b 0xa014c2590005) (w 0x3424001402d8ce2 0xc627c8002805f 0xa01ac4f10005 0x83c0014039841a))) (q (q (w 0xfe0c58002807b 0xa020c2130005 0x128c00140198032 0x11e02680028087) (w 0xa024c6610005 0x2cc4001404b83ba 0x13e23c8002809b 0xa028c0a50005)) (q (w 0x160c001405b8156 0x18e0af800280bb 0xa032c0810005 0xac40014067847e) (w 0x1be0ad800280d3 0xa038c09f0005 0x54001405980b2 0x1ce4828002802b)))) (q (q (q (w 0xe03f81150005 0x10a015c02b1221 0x11c0b683090d56 0x1401740438382) (w 0x244a480058032 0xd2017c045001a 0x10c0204035808e 0xc400580190a1a)) (q (w 0x2702020c045008e 0x1d441cf82a3003e 0x2d1c03b832d01a6 0x15842b3852d0806) (w 0x2c544c2802b1162 0x118c01f82150052 0x6402480110082 0x16ac02380310016))) (q (q (w 0x14c6f4802f006a 0x663b68045001a 0x118c0208c2712dd 0xbc01a80190062) (w 0x66022800d00a6 0x6403f804b0005 0x660db89488007 0x7e1b980f100d1)) (q (w 0x1b200dc01b0219 0x1bc00e40038006 0x21c4664025804a 0x1401d89488053) (w 0xc2002c045001a 0x18c00a854117ca 0x1403880530b56 0xe03680450006))))) (q (q (q (q (w 0xfc00e802508b5 0x160338179004e 0x1d9400b802108c1 0x18c4d1400d803e) (w 0x2c04540158f16 0x114029801900c6 0x174180401780ba 0x400b80510033)) (q (w 0xe400d401d808a 0x3524076856708c6 0x9f42d9801700ce 0x1740228053003a) (w 0x309c00a80748037 0x13401f846312ca 0x2c0298027007a 0xa00ac05d0026))) (q (q (w 0x2e6c0324021863a 0x1e2c03c81e70a82 0x5403e802100ea 0x16cc00b80190026) (w 0x6c02a82f300c6 0x74014889f04fa 0x114000897900a6 0x42000c00300ba)) (q (w 0x40364011801a 0x554000c05d006e 0x164072802c8027 0x1c00783d300e6) (w 0xc000804f00b6 0x11402e8052800f 0x240458948801f 0x174031806d0016)))) (q (q (q (w 0x1744be4009808a 0x5e34f8002802b 0xa00cc05d1225 0x1744c2401b84de) (w 0x8602e889e803b 0xa012c5c70001 0x16ac00740278e16 0xa60228060801f)) (q (w 0x2f2015c05d10a1 0x114182402d8026 0x4e00980b4805f 0xa018c0570005) (w 0x17c0004003818e 0x60488000806b 0xbc0c18731053d 0x5e400280110046))) (q (q (w 0x24033800d003e 0xa4401a8006800b 0x9400a40078012 0x182c3d78ce10006) (w 0x74009802d0c7e 0x6c6f4806b004e 0x643f280170062 0x1b0400080070042)) (q (w 0xcc03f80950056 0x2403187a7029a 0x6036800f0016 0x1fc00083ef0051) (w 0x2c03180050f4e 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  intro h14 h28 h29 h56 h58 h60 h62 h64 h93 h94 h110 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481204 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z825 1),Z1559,(R u126 (R u110 Z2372 110) 126)⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,Z948,Z1753,(R Z2618 u179 179)⟩,⟨⟨(R Z465 u14 14),(R Z3971 u14 14),(R Z465 u14 14),(R Z465 u14 14)⟩,(R u7 Z1135 7),(R u37 Z1911 37),Z2798⟩,⟨⟨Z595,Z4069,Z595,Z595⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2195 u171 171),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R u1 Z38 1),(R u1 Z38 1)⟩,Z873,Z1597,Z2409⟩,⟨⟨(R u71 Z322 71),Z3910,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z995 u28 28) u148 148),Z1814,Z2657⟩,⟨⟨Z486,Z3991,Z486,Z486⟩,(R u71 Z1174 71),(R u101 (R u71 Z1988 71) 101),Z2858⟩,⟨⟨(R u7 Z707 7),Z4089,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2229 60),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,Z895,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486⟩,⟨⟨(R Z360 u136 136),Z3928,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u29 Z1025 29),Z1851,Z2700⟩,⟨⟨Z522,Z4011,Z522,Z522⟩,(R u120 Z1215 120),Z2064,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z746 71),Z4114,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1393,Z2253,Z3247⟩⟩,⟨⟨⟨Z164,Z3690,Z164,Z164⟩,Z915,(R u101 (R u65 Z1704 65) 101),Z2560⟩,⟨⟨(R Z410 u137 137),Z3951,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1093,(R u37 Z1883 37),(R (R Z2775 u56 56) u62 62)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4035,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u57 Z1244 57),(R (R (R Z2138 u46 46) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨Z787,Z4139,Z787,Z787⟩,(R u29 Z1451 29),(R u110 (R u101 Z2307 101) 110),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),(R u29 Z1564 29),(R u110 Z2377 110)⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,Z961,Z1759,Z2641⟩,⟨⟨Z472,(R Z3975 u14 14),Z472,Z472⟩,(R u7 Z1146 7),(R u110 (R u101 Z1933 101) 110),Z2821⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,Z1317,Z2217,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,(R u1 Z44 1),(R u1 Z44 1)⟩,Z878,(R Z1602 u93 93),Z2418⟩,⟨⟨(R u71 Z331 71),Z3915,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1000,Z1822,(R u60 Z2667 60)⟩,⟨⟨Z491,Z3998,Z491,Z491⟩,Z1184,Z2011,(R u120 Z2892 120)⟩,⟨⟨(R u7 Z716 7),Z4093,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1372,Z2234,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z902,(R Z1655 u94 94),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z367 71),Z3938,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1046 u5 5),Z1855,(R u37 Z2714 37)⟩,⟨⟨Z529,Z4019,Z529,Z529⟩,(R u120 Z1221 120),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z754,Z4118,Z754,Z754⟩,Z1425,Z2260,Z3259⟩⟩,⟨⟨⟨Z183,Z3754,Z183,Z183⟩,Z921,Z1726,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z428 65),Z3955,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1100 u150 150),(R u101 Z1890 101),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z575,Z4039,Z575,Z575⟩,(R u57 Z1251 57),(R u110 Z2150 110),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z796,Z4146,Z796,Z796⟩,(R (R u29 Z1471 29) u157 157),(R u101 Z2317 101),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z853 65),(R u29 Z1569 29),Z2386⟩,⟨⟨(R u7 Z306 7),Z3900,(R u7 Z306 7),(R u7 Z306 7)⟩,Z970,Z1763,Z2645⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,(R u71 Z1158 71),(R u101 Z1938 101),(R u120 Z2833 120)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4080,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R Z1338 u122 122),Z2221,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,Z882,Z1608,Z2432⟩,⟨⟨(R u7 Z336 7),Z3920,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1012,(R Z1839 u164 164),(R u120 Z2679 120)⟩,⟨⟨Z499,Z4003,Z499,Z499⟩,Z1196,(R Z2034 u56 56),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z725 7),Z4103,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1381,Z2238,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z906,Z1659,(R u121 Z2519 121)⟩,⟨⟨Z386,Z3942,Z386,Z386⟩,(R (R Z1075 u69 69) u93 93),Z1868,(R u101 Z2732 101)⟩,⟨⟨Z540,Z4023,Z540,Z540⟩,Z1225,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨Z768,Z4122,Z768,Z768⟩,Z1432,(R Z2270 u124 124),Z3263⟩⟩,⟨⟨⟨Z187,Z3813,Z187,Z187⟩,Z928,Z1730,(R Z2591 u122 122)⟩,⟨⟨Z444,(R Z3962 u14 14),Z444,Z444⟩,(R Z1123 u94 94),(R u101 Z1896 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z581,Z4043,Z581,Z581⟩,(R u121 Z1270 121),(R u110 Z2161 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z803,Z4153,Z803,Z803⟩,(R u29 Z1505 29),(R u126 (R u110 Z2358 110) 126),Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z866,Z1585,Z2394⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3904,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z982,Z1788,Z2650⟩,⟨⟨Z482,Z3987,Z482,Z482⟩,(R u71 Z1167 71),(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨⟨(R u110 Z691 110),Z4085,(R u110 Z691 110),(R u110 Z691 110)⟩,Z1355,Z2225,(R u126 (R u121 Z3132 121) 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R u65 Z69 65),(R u65 Z69 65)⟩,Z887,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z341 7),Z3924,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1020,Z1845,(R u120 Z2686 120)⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,Z1209,Z2055,(R u120 Z2909 120)⟩,⟨⟨(R u71 Z739 71),Z4107,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1389,(R u60 Z2242 60),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,Z910,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z396 1),Z3947,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1081,(R u37 Z1874 37),Z2748⟩,⟨⟨Z548,Z4027,Z548,Z548⟩,Z1229,(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨Z778,Z4132,Z778,Z778⟩,(R Z1444 u124 124),(R u37 Z2287 37),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3821,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z940,Z1749,Z2606⟩,⟨⟨Z456,(R Z3967 u14 14),Z456,Z456⟩,(R Z1127 u94 94),(R u101 (R Z1904 u69 69) 101),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z591,Z4065,Z591,Z591⟩,Z1288,Z2188,(R u57 Z3012 57)⟩,⟨Z811,(R u29 Z1555 29),(R u126 (R u110 Z2367 110) 126),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),Z1560,(R u110 Z2373 110)⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,Z952,Z1754,(R Z2619 u179 179)⟩,⟨⟨Z467,(R Z3972 u14 14),Z467,Z467⟩,(R u7 Z1137 7),(R u37 Z1912 37),(R u126 Z2799 126)⟩,⟨⟨Z596,Z4070,Z596,Z596⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2198,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3446,(R u1 Z39 1),(R u1 Z39 1)⟩,Z875,Z1598,Z2411⟩,⟨⟨(R u71 Z327 71),Z3912,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z996 u28 28) u148 148),Z1817,(R u60 Z2661 60)⟩,⟨⟨Z487,Z3992,Z487,Z487⟩,(R u71 Z1175 71),(R u101 (R u71 Z1997 71) 101),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1365 u28 28) u155 155),Z2230,(R u126 (R u110 Z3187 110) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3551,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z897,Z1637,Z2488⟩,⟨⟨(R u71 Z362 71),Z3929,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u29 Z1028 29),Z1852,(R u37 Z2703 37)⟩,⟨⟨Z523,Z4012,Z523,Z523⟩,(R u120 Z1217 120),(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z748 71),Z4115,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1421,Z2254,Z3251⟩⟩,⟨⟨⟨Z179,Z3691,Z179,Z179⟩,Z916,Z1712,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u65 Z415 65),Z3952,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1094,(R u37 Z1885 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4036,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u57 Z1245 57),(R (R (R Z2140 u46 46) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨Z790,Z4140,Z790,Z790⟩,(R u29 Z1458 29),(R u110 (R u101 Z2310 101) 110),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z845 65),(R u29 Z1565 29),Z2382⟩,⟨⟨(R Z298 u69 69),(R Z3897 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,Z964,Z1760,Z2642⟩,⟨⟨Z473,(R Z3979 u14 14),Z473,Z473⟩,(R u7 Z1148 7),(R u101 Z1934 101),Z2824⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4074,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1328,Z2218,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,Z879,(R Z1603 u93 93),Z2420⟩,⟨⟨(R u71 Z332 71),Z3916,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1001,Z1825,(R u120 Z2674 120)⟩,⟨⟨Z493,Z3999,Z493,Z493⟩,Z1187,Z2022,(R u120 Z2894 120)⟩,⟨⟨(R u7 Z720 7),Z4094,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1376,(R u60 Z2235 60),Z3225⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z903,(R Z1656 u94 94),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z368 71),(R Z3939 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1050,Z1865,(R u37 Z2716 37)⟩,⟨⟨Z531,Z4020,Z531,Z531⟩,Z1222,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z758,Z4119,Z758,Z758⟩,Z1426,Z2262,Z3260⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,Z922,Z1727,Z2586⟩,⟨⟨Z436,Z3959,Z436,Z436⟩,(R Z1102 u150 150),(R u101 Z1891 101),(R u126 Z2784 126)⟩,⟨⟨Z576,Z4040,Z576,Z576⟩,(R u57 (R u29 Z1253 29) 57),Z2152,Z2999⟩,⟨⟨Z798,Z4147,Z798,Z798⟩,(R (R u29 Z1473 29) u157 157),(R u101 Z2320 101),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,Z1571,Z2388⟩,⟨⟨(R u7 Z314 7),Z3901,(R u7 Z314 7),(R u7 Z314 7)⟩,Z971,Z1765,Z2646⟩,⟨⟨Z479,Z3984,Z479,Z479⟩,(R u71 Z1161 71),(R u110 (R u101 Z1939 101) 110),(R u120 Z2834 120)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4082,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1339 u94 94) u122 122),Z2222,(R u57 (R u29 Z3118 29) 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,Z1609,Z2435⟩,⟨⟨(R u7 Z338 7),Z3921,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1017,(R Z1842 u164 164),(R u120 Z2680 120)⟩,⟨⟨Z500,Z4004,Z500,Z500⟩,Z1199,(R u120 Z2049 120),(R u120 Z2906 120)⟩,⟨⟨(R Z728 u143 143),Z4104,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1384,(R u60 Z2239 60),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,Z907,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121)⟩,⟨⟨Z387,Z3943,Z387,Z387⟩,Z1076,Z1869,(R u101 Z2736 101)⟩,⟨⟨Z541,Z4024,Z541,Z541⟩,(R u120 Z1226 120),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z775,Z4123,Z775,Z775⟩,Z1434,(R Z2272 u124 124),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨⟨Z188,Z3816,Z188,Z188⟩,Z932,Z1732,(R Z2592 u122 122)⟩,⟨⟨Z450,(R Z3963 u14 14),Z450,Z450⟩,(R Z1124 u94 94),(R u101 Z1898 101),(R u120 Z2791 120)⟩,⟨⟨Z582,Z4044,Z582,Z582⟩,(R u121 Z1271 121),(R Z2167 u122 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z804,Z4157,Z804,Z804⟩,Z1511,(R u126 (R u110 Z2361 110) 126),Z3325⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,Z868,Z1586,Z2401⟩,⟨⟨(R u71 Z319 71),Z3905,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z991 u28 28) u148 148),Z1791,Z2651⟩,⟨⟨Z483,Z3988,Z483,Z483⟩,(R u71 Z1169 71),(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨(R u110 Z696 110),Z4086,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1358,(R u60 Z2226 60),(R u126 (R u121 Z3136 121) 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,Z891,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z342 7),Z3925,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1021,Z1847,Z2689⟩,⟨⟨Z514,Z4008,Z514,Z514⟩,Z1210,(R u120 Z2056 120),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z740 71),Z4108,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1390,(R u60 Z2243 60),(R Z3237 u191 191)⟩⟩,⟨⟨⟨Z160,Z3668,Z160,Z160⟩,Z911,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨(R u1 Z398 1),Z3948,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1087,(R u37 Z1876 37),Z2753⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,Z1235,Z2112,(R u121 Z2938 121)⟩,⟨⟨(R Z779 u14 14),Z4133,(R Z779 u14 14),(R Z779 u14 14)⟩,(R Z1445 u124 124),(R u37 Z2290 37),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z284,Z3823,Z284,Z284⟩,Z943,Z1750,Z2613⟩,⟨⟨Z460,(R Z3968 u14 14),Z460,Z460⟩,(R Z1128 u94 94),Z1905,(R u120 Z2795 120)⟩,⟨⟨Z592,Z4066,Z592,Z592⟩,Z1293,(R Z2191 u171 171),(R u57 Z3013 57)⟩,⟨(R u1 Z814 1),(R u29 Z1556 29),(R u110 Z2368 110),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z833 u145 145),Z1562,(R u126 (R u110 Z2374 110) 126)⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,Z954,Z1755,Z2630⟩,⟨⟨Z469,(R Z3973 u14 14),Z469,Z469⟩,(R u7 Z1139 7),(R u37 Z1915 37),Z2806⟩,⟨⟨Z597,Z4071,Z597,Z597⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2201,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R u1 Z41 1),(R u1 Z41 1)⟩,Z876,(R Z1600 u93 93),Z2414⟩,⟨⟨(R u71 Z328 71),Z3913,(R u71 Z328 71),(R u71 Z328 71)⟩,Z997,Z1818,(R u60 Z2662 60)⟩,⟨⟨Z488,Z3993,Z488,Z488⟩,Z1182,(R u101 (R u71 Z1999 71) 101),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z713 7),Z4091,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1366 u28 28) u155 155),(R u60 Z2231 60),(R u126 (R u110 Z3198 110) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z899,(R Z1653 u94 94),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z364 71),Z3930,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u29 Z1032 29),Z1853,(R u37 Z2710 37)⟩,⟨⟨Z525,Z4016,Z525,Z525⟩,Z1219,(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z749 71),Z4116,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1422,Z2256,Z3253⟩⟩,⟨⟨⟨Z181,Z3696,Z181,Z181⟩,Z917,Z1723,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z422 65),Z3953,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1097 u150 150),(R u37 (R Z1888 u5 5) 37),(R (R Z2779 u56 56) u62 62)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4037,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u57 (R u29 Z1248 29) 57),(R (R Z2141 u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨Z794,Z4141,Z794,Z794⟩,(R (R u29 Z1469 29) u157 157),(R u110 (R u101 Z2311 101) 110),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z847 65),(R u29 Z1566 29),Z2383⟩,⟨⟨(R u7 Z304 7),(R Z3898 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,Z966,Z1761,Z2643⟩,⟨⟨Z476,Z3980,Z476,Z476⟩,(R u7 Z1149 7),(R u110 (R u101 Z1936 101) 110),(R Z2829 u56 56)⟩,⟨⟨Z626,Z4078,Z626,Z626⟩,(R (R Z1336 u94 94) u122 122),Z2219,Z3105⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R u65 Z63 65),(R u65 Z63 65)⟩,Z880,(R Z1605 u93 93),Z2427⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3918,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1005,Z1830,Z2676⟩,⟨⟨Z496,Z4000,Z496,Z496⟩,Z1193,Z2026,(R u120 Z2895 120)⟩,⟨⟨(R u7 Z722 7),Z4101,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1378,Z2236,Z3226⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z904,Z1657,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z369 71),Z3940,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,Z1866,(R Z2722 u181 181)⟩,⟨⟨Z535,Z4021,Z535,Z535⟩,(R u120 Z1223 120),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨Z764,Z4120,Z764,Z764⟩,Z1428,Z2264,Z3261⟩⟩,⟨⟨⟨Z185,Z3757,Z185,Z185⟩,Z924,Z1728,(R Z2588 u122 122)⟩,⟨⟨Z440,(R Z3960 u14 14),Z440,Z440⟩,Z1108,(R u101 Z1892 101),Z2786⟩,⟨⟨Z577,Z4041,Z577,Z577⟩,(R u57 (R u29 Z1254 29) 57),(R u110 Z2154 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z801,Z4148,Z801,Z801⟩,(R u29 Z1501 29),(R u101 Z2322 101),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,Z864,Z1572,Z2389⟩,⟨⟨(R u7 Z315 7),Z3902,(R u7 Z315 7),(R u7 Z315 7)⟩,Z973,Z1773,Z2647⟩,⟨⟨Z480,Z3985,Z480,Z480⟩,(R u71 Z1163 71),(R u110 (R u101 Z1940 101) 110),(R u120 Z2837 120)⟩,⟨⟨Z683,Z4083,Z683,Z683⟩,(R (R Z1340 u94 94) u122 122),Z2223,(R u57 (R u29 Z3123 29) 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,Z884,Z1614,Z2444⟩,⟨⟨(R u7 Z339 7),Z3922,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1018,(R Z1843 u164 164),Z2683⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,(R Z1205 u56 56),(R u120 Z2053 120),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z733 71),Z4105,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1387,(R u60 Z2240 60),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z155,Z3661,Z155,Z155⟩,Z908,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z389 1),Z3945,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1077,Z1870,(R u101 Z2738 101)⟩,⟨⟨Z546,Z4025,Z546,Z546⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨Z776,Z4130,Z776,Z776⟩,Z1437,(R Z2275 u124 124),(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z189,Z3817,Z189,Z189⟩,Z935,Z1734,(R Z2593 u122 122)⟩,⟨⟨Z454,(R Z3965 u14 14),Z454,Z454⟩,Z1125,(R u101 Z1899 101),(R u120 Z2792 120)⟩,⟨⟨Z588,Z4045,Z588,Z588⟩,(R u121 Z1276 121),Z2170,(R u57 Z3010 57)⟩,⟨⟨Z806,Z4161,Z806,Z806⟩,Z1553,(R u110 Z2362 110),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3430,(R u1 Z36 1),(R u1 Z36 1)⟩,Z869,Z1588,Z2404⟩,⟨⟨(R u71 Z320 71),Z3906,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z992 u28 28) u148 148),Z1799,(R u60 Z2655 60)⟩,⟨⟨Z484,Z3989,Z484,Z484⟩,(R u71 Z1171 71),(R u37 (R u7 Z1973 7) 37),Z2847⟩,⟨⟨(R Z699 u94 94),Z4087,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1362 u28 28) u155 155),Z2227,(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R u65 Z71 65),(R u65 Z71 65)⟩,Z892,(R (R Z1630 u64 64) u160 160),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z343 7),Z3926,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1022,Z1848,(R u120 Z2692 120)⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,(R u120 Z1212 120),(R u120 Z2057 120),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z742 71),Z4109,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1391,Z2250,Z3240⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,Z912,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨(R u1 Z401 1),Z3949,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1089,(R u37 Z1879 37),Z2760⟩,⟨⟨Z557,Z4029,Z557,Z557⟩,(R u57 Z1239 57),Z2117,(R u121 Z2939 121)⟩,⟨⟨(R Z780 u14 14),Z4134,(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1446 u124 124),(R u37 Z2291 37),Z3300⟩⟩,⟨⟨⟨Z285,Z3824,Z285,Z285⟩,Z945,Z1751,(R Z2615 u179 179)⟩,⟨⟨(R Z461 u14 14),(R Z3969 u14 14),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1129,(R u37 Z1906 37),(R u126 Z2796 126)⟩,⟨⟨Z593,Z4067,Z593,Z593⟩,Z1305,(R Z2193 u171 171),(R u57 Z3014 57)⟩,⟨(R u1 Z817 1),(R u29 Z1557 29),(R u126 (R u110 Z2369 110) 126),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),Z1563,(R u126 (R u110 Z2375 110) 126)⟩,⟨⟨(R Z295 u69 69),Z3895,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,Z1758,Z2639⟩,⟨⟨Z470,(R Z3974 u14 14),Z470,Z470⟩,(R u7 Z1145 7),(R u101 Z1932 101),Z2817⟩,⟨⟨Z598,Z4072,Z598,Z598⟩,Z1316,Z2211,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3471,(R u1 Z43 1),(R u1 Z43 1)⟩,Z877,(R Z1601 u93 93),Z2415⟩,⟨⟨(R u71 Z330 71),Z3914,(R u71 Z330 71),(R u71 Z330 71)⟩,Z999,Z1819,Z2663⟩,⟨⟨Z490,Z3994,Z490,Z490⟩,Z1183,(R u101 (R u71 Z2000 71) 101),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z714 7),Z4092,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1368,(R u60 Z2233 60),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z901,(R Z1654 u94 94),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z365 71),Z3937,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u29 Z1041 29),Z1854,(R u37 Z2712 37)⟩,⟨⟨Z526,Z4017,Z526,Z526⟩,Z1220,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z751 71),Z4117,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1423,Z2258,Z3258⟩⟩,⟨⟨⟨Z182,Z3752,Z182,Z182⟩,Z919,Z1724,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z424 65),Z3954,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1098 u150 150),(R u101 Z1889 101),(R u120 Z2780 120)⟩,⟨⟨Z574,Z4038,Z574,Z574⟩,(R u57 Z1250 57),(R (R (R Z2143 u46 46) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,(R (R u29 Z1470 29) u157 157),(R u101 Z2313 101),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),(R u29 Z1568 29),Z2385⟩,⟨⟨(R u7 Z305 7),Z3899,(R u7 Z305 7),(R u7 Z305 7)⟩,Z969,Z1762,Z2644⟩,⟨⟨Z477,Z3981,Z477,Z477⟩,(R Z1151 u151 151),(R u101 Z1937 101),(R Z2830 u56 56)⟩,⟨⟨Z632,Z4079,Z632,Z632⟩,(R (R Z1337 u94 94) u122 122),Z2220,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,Z881,Z1606,Z2430⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,Z1006,Z1831,Z2677⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,Z1194,Z2029,(R u120 Z2896 120)⟩,⟨⟨(R u7 Z723 7),Z4102,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1379,(R u60 Z2237 60),Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z905,(R Z1658 u94 94),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z370 71),Z3941,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1073 u69 69) u93 93),Z1867,(R u101 Z2729 101)⟩,⟨⟨Z538,Z4022,Z538,Z538⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨Z765,Z4121,Z765,Z765⟩,Z1431,Z2267,Z3262⟩⟩,⟨⟨⟨Z186,Z3810,Z186,Z186⟩,Z926,Z1729,(R Z2589 u122 122)⟩,⟨⟨Z443,(R Z3961 u14 14),Z443,Z443⟩,Z1121,(R u101 Z1895 101),(R u126 Z2788 126)⟩,⟨⟨Z579,Z4042,Z579,Z579⟩,(R u121 Z1265 121),Z2158,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z802,Z4152,Z802,Z802⟩,(R u29 Z1502 29),(R u110 Z2356 110),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,Z865,Z1584,Z2392⟩,⟨⟨(R u7 Z316 7),Z3903,(R u7 Z316 7),(R u7 Z316 7)⟩,Z976,Z1787,(R u60 Z2649 60)⟩,⟨⟨Z481,Z3986,Z481,Z481⟩,(R u71 Z1165 71),Z1958,(R u120 Z2839 120)⟩,⟨⟨Z689,Z4084,Z689,Z689⟩,Z1341,Z2224,(R u57 (R u29 Z3124 29) 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,Z885,Z1620,(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z340 7),Z3923,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,(R Z1844 u164 164),(R u120 Z2685 120)⟩,⟨⟨Z509,Z4006,Z509,Z509⟩,(R Z1206 u56 56),(R u120 Z2054 120),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z736 71),Z4106,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1388,Z2241,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z157,Z3663,Z157,Z157⟩,Z909,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z392 1),Z3946,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1078,(R u37 Z1873 37),(R u101 Z2742 101)⟩,⟨⟨Z547,Z4026,Z547,Z547⟩,(R u120 Z1228 120),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,(R Z1442 u124 124),Z2276,(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z190,Z3820,Z190,Z190⟩,Z938,Z1735,Z2594⟩,⟨⟨Z455,(R Z3966 u14 14),Z455,Z455⟩,(R Z1126 u94 94),(R u101 Z1901 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z589,Z4049,Z589,Z589⟩,(R u121 Z1277 121),Z2185,(R u57 Z3011 57)⟩,⟨Z808,(R u29 Z1554 29),(R u126 (R u110 Z2365 110) 126),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3443,(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,Z1589,Z2408⟩,⟨⟨(R u71 Z321 71),Z3909,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z994 u28 28) u148 148),Z1813,(R u60 Z2656 60)⟩,⟨⟨Z485,Z3990,Z485,Z485⟩,(R u71 Z1172 71),(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,(R (R Z1363 u28 28) u155 155),Z2228,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z87,Z3548,Z87,Z87⟩,Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z344 7),Z3927,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1023,Z1849,(R Z2697 u124 124)⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,Z1213,Z2059,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z745 71),Z4113,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1392,Z2251,Z3246⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,Z913,(R u101 (R u65 Z1703 65) 101),Z2551⟩,⟨⟨(R u1 Z402 1),Z3950,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1091,(R u37 Z1880 37),Z2772⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4033,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u57 (R u29 Z1242 29) 57),Z2126,(R u121 Z2940 121)⟩,⟨⟨Z785,Z4135,Z785,Z785⟩,(R u29 Z1450 29),(R u110 (R u101 Z2304 101) 110),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨⟨Z287,Z3825,Z287,Z287⟩,Z947,Z1752,(R Z2616 u179 179)⟩,⟨⟨(R Z462 u14 14),(R Z3970 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u7 Z1132 7),(R u37 Z1908 37),(R u126 Z2797 126)⟩,⟨⟨Z594,Z4068,Z594,Z594⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2194 u171 171),(R u57 Z3015 57)⟩,⟨(R u1 Z823 1),Z1558,(R u126 (R u110 Z2371 110) 126),Z3373⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
