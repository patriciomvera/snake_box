import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2097872 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 12416524441) (lf 9371954918370892693662) (lf 3506539)) (node (lf 46730922074131) (lf 175926223028272) (lf 69826572574767) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 647239) (lf 14093884494345342271550) (lf 12483084346)) (node (lf 1062952877965025420) (lf 6241869851) (lf 3195179) (lf 16912449638))) (node (node (lf 40134926082057) (lf 106115557187741) (lf 892965) (lf 3539321)) (node (lf 117110136348821) (lf 13691846853) (lf 141303419363537) (lf 105564391079976)) (node (lf 123705863954585) (lf 132506252353737) (lf 141304224555201) (lf 14227767363)) (node (lf 62126769446953) (lf 68725987057749) (lf 3522875) (lf 62126769446953))) (node (node (lf 112160656195725) (lf 7084401006900703232156) (lf 991345) (lf 10469212167)) (node (lf 153933305790472) (lf 936859236700815496) (lf 8121147495) (lf 11543273516)) (node (lf 8265006124671490523280) (lf 1531274456545656852) (lf 3449251) (lf 14227767375)) (node (lf 132504104607913) (lf 139103053766813) (lf 3260747) (lf 132504104607913))) (node (node (lf 5435957257) (lf 12953575599) (lf 7315742765) (lf 94568200896536)) (node (lf 102265185861787) (lf 7315529805) (lf 1711436586065690716) (lf 116560312827956)) (node (lf 101166882300040) (lf 119311441764553) (lf 3227927) (lf 14227914836)) (node (lf 103916265447573) (lf 9298167940976408625308) (lf 3359067) (lf 103916265447573)))) (node (node (node (lf 4630585349) (lf 1531963) (lf 1585320401457348688) (lf 3408241)) (node (lf 29139004497941) (lf 9445602264933595545760) (lf 110620845065368920025317422) (lf 13892812828)) (node (lf 6375596059) (lf 1695943) (lf 140754603065534) (lf 139650460008506)) (node (lf 7449485359) (lf 14967087323) (lf 3178801) (lf 139654083887216))) (node (node (lf 110512261177481) (lf 139100906021045) (lf 7449927751) (lf 3391869)) (node (lf 47830433718291) (lf 98531217785703672605851654) (lf 1085498367919390896) (lf 13892911144)) (node (lf 123705863938201) (lf 5839167571) (lf 1157563658807279808) (lf 16107044931)) (node (lf 106114751783085) (lf 68725987057693) (lf 3350935) (lf 106114751783085))) (node (node (lf 647199) (lf 35738356244527) (lf 991273) (lf 12482723847)) (node (lf 7969822186296669536392) (lf 647245) (lf 7986798679) (lf 117659287601196)) (node (lf 3557105701) (lf 120960574849172) (lf 3211529) (lf 835663)) (node (lf 8855301943827497320592) (lf 139103322218701) (lf 3211601) (lf 8855301943827497320592))) (node (node (lf 11879456905) (lf 140200686117023) (lf 68727060930637) (lf 10201096216)) (node (lf 51129237069845) (lf 7315628109) (lf 208915598770268) (lf 131953475846196)) (node (lf 1342130966160048171) (lf 123709622493385) (lf 3424537) (lf 123159664394326)) (node (lf 12349513876) (lf 69825498701911) (lf 3318163) (lf 12349513876)))) (node (node (node (lf 73735) (lf 11585104749883086422042) (lf 141302345490641) (lf 3359091)) (node (lf 46732801155093) (lf 565315) (lf 1974385) (lf 10469818396)) (node (lf 14966595743) (lf 62128917192781) (lf 141304359002353) (lf 13893107776)) (node (lf 1450033) (lf 1810525) (lf 3195187) (lf 1450033))) (node (node (lf 1155085) (lf 139101174472885) (lf 843849) (lf 3539325)) (node (lf 10671562903) (lf 40136939708425) (lf 1007735) (lf 11275124776)) (node (lf 106113677861009) (lf 5839151123) (lf 3227907) (lf 116561655005256)) (node (lf 132504104607919) (lf 68725718491165) (lf 3473729) (lf 132504104607919))) (node (node (lf 1433745) (lf 69823350956063) (lf 8120770601) (lf 15033171975)) (node (lf 32437673631771) (lf 12175328519692063703106) (lf 8389615707) (lf 11543707692)) (node (lf 1324083581899038726) (lf 12618104422856248672278) (lf 3244301) (lf 983119)) (node (lf 3959840787) (lf 121510330736797) (lf 3391829) (lf 3959840787))) (node (node (lf 1543675923) (lf 17114325167) (lf 68726792233005) (lf 10201382936)) (node (lf 103914654638235) (lf 14832771277) (lf 140754468700348) (lf 105565599039546)) (node (lf 59926672416805) (lf 1008925627905638600) (lf 3244315) (lf 138552827412566)) (node (lf 12752191638) (lf 123710025195735) (lf 3440993) (lf 12752191638)))) (node (node (node (lf 1122313) (lf 104466222637210) (lf 9445746397716005126304) (lf 3408249)) (node (lf 83418980732527781374738436) (lf 5704851525) (lf 62129722499121) (lf 139648446742556)) (node (lf 12819095703) (lf 101553901283135817486237712) (lf 141304358904001) (lf 12885737536)) (node (lf 35737416605737) (lf 68725718605909) (lf 3473717) (lf 35737416605737))) (node (node (lf 9887797121270329483268) (lf 103915996946589) (lf 7584145449) (lf 3441023)) (node (lf 1253401) (lf 4899512329) (lf 1007667) (lf 139649252048936)) (node (lf 7084274890716363292816) (lf 1531274456545771588) (lf 3293443) (lf 131954818023496)) (node (lf 106114751766673) (lf 139103322218715) (lf 3260743) (lf 106114751766673))) (node (node (lf 1140957193) (lf 12953575611) (lf 13355992209000642732074) (lf 16912449543)) (node (lf 10404369013426501148690) (lf 14631420108) (lf 8523833403) (lf 105565196386356)) (node (lf 12349472937) (lf 122060287959190) (lf 3260687) (lf 17046683727)) (node (lf 169328347856916) (lf 8265136760400524181660) (lf 3359063) (lf 169328347856916))) (node (node (lf 3422740499) (lf 175926223028272) (lf 139104127393965) (lf 139648178307096)) (node (lf 103914654638229) (lf 15906611405) (lf 14093884496544902529118) (lf 13893058618)) (node (lf 103365905588364) (lf 1008925627771322520) (lf 3440925) (lf 138553498501216)) (node (lf 12416622761) (lf 140202699612375) (lf 3457381) (lf 12416622761))))) (node (node (node (node (lf 872488965) (lf 101716973658265) (lf 1843297) (lf 3211631)) (node (lf 29139004465171) (lf 21475369008) (lf 69826438324327) (lf 105563585773596)) (node (lf 8117414157133615890572) (lf 778319) (lf 115457101795695841518534718) (lf 131953878499386)) (node (lf 1433647) (lf 6376087579) (lf 3309867) (lf 17046683750))) (node (node (lf 79791760605864921497911300) (lf 139101174472891) (lf 565285) (lf 3187075)) (node (lf 98966516727957) (lf 14228750533) (lf 132507191877809) (lf 11274838056)) (node (lf 123708011454623) (lf 123709085524113) (lf 141303419248833) (lf 14362001475)) (node (lf 62126769446929) (lf 53332555767837) (lf 3244351) (lf 62126769446929))) (node (node (lf 112161730035853) (lf 9298023808194401632412) (lf 925769) (lf 11274616839)) (node (lf 153933305774088) (lf 972888033719779464) (lf 8121147479) (lf 11543371820)) (node (lf 29140078370853) (lf 120960776315076) (lf 3514795) (lf 14228774996)) (node (lf 132503030800529) (lf 123709890928845) (lf 3293515) (lf 132503030800529))) (node (node (lf 5436219409) (lf 12953575583) (lf 68726792478765) (lf 98966247473176)) (node (lf 119857371906203) (lf 6241755205) (lf 208915598884972) (lf 117659824472116)) (node (lf 32438747504683) (lf 119311441764505) (lf 3277079) (lf 131955623329876)) (node (lf 103366442524820) (lf 1826911) (lf 3277149) (lf 103366442524820)))) (node (node (node (lf 2483134469) (lf 11585104751532957909034) (lf 193520556818512) (lf 3441009)) (node (lf 46731190542357) (lf 9445602264933595480224) (lf 140203907735727) (lf 116558702215196)) (node (lf 4228112407) (lf 1827023) (lf 140754602934462) (lf 12885450816)) (node (lf 7449468971) (lf 14832853147) (lf 3244337) (lf 16912449656))) (node (node (lf 110512261243017) (lf 103916399599773) (lf 13208400242012120989734) (lf 3416479)) (node (lf 47830836387863) (lf 13826064583) (lf 9445818464107209818288) (lf 116559507521576)) (node (lf 106113677893777) (lf 6107603027) (lf 3162371) (lf 983107)) (node (lf 132503030849709) (lf 68725718556749) (lf 3375425) (lf 132503030849709))) (node (node (lf 647215) (lf 35738356244511) (lf 598057) (lf 12885426183)) (node (lf 7969822190145161576584) (lf 745551) (lf 25233924214) (lf 123156845821996)) (node (lf 29140078338053) (lf 1761367) (lf 3326217) (lf 1695846)) (node (lf 8855301943827363070096) (lf 123709890863261) (lf 3342673) (lf 8855301943827363070096))) (node (node (lf 11879587985) (lf 12819325103) (lf 68727060930605) (lf 10201194520)) (node (lf 1279038238836817932) (lf 6241755149) (lf 139104127525053) (lf 12080578612)) (node (lf 1417261) (lf 123709622493337) (lf 3490073) (lf 14362132566)) (node (lf 12617949332) (lf 53332690001951) (lf 3342687) (lf 12617949332)))) (node (node (node (lf 188423) (lf 105016045559963) (lf 9445746397716005191888) (lf 3391859)) (node (lf 29139004465157) (lf 581699) (lf 62129856946225) (lf 131951865233436)) (node (lf 10671579287) (lf 62128917192777) (lf 141304359002337) (lf 116561118134336)) (node (lf 35737416622125) (lf 53332555817045) (lf 3375413) (lf 35737416622125))) (node (node (lf 24740957921293) (lf 106115557073053) (lf 843817) (lf 3359103)) (node (lf 14429659287) (lf 44535120453641) (lf 974931) (lf 131952670539816)) (node (lf 123705863905425) (lf 102157552558725185994768402) (lf 3252619) (lf 117661166649416)) (node (lf 106114751766697) (lf 105180088500219139439820828) (lf 3506497) (lf 106114751766697))) (node (node (lf 1433759) (lf 69823216705583) (lf 7449976939) (lf 835591)) (node (lf 32437539397651) (lf 1695949) (lf 8389615675) (lf 138550008840236)) (node (lf 1384489) (lf 12618104419007622332438) (lf 3162383) (lf 1695864)) (node (lf 1378133375302656018) (lf 139103053717661) (lf 3424597) (lf 1378133375302656018))) (node (node (lf 1812111379) (lf 17114325151) (lf 139104396091597) (lf 131951596797976)) (node (lf 86322065875085) (lf 14832738501) (lf 1153060608667254972) (lf 12482797626)) (node (lf 59926672416781) (lf 1008925627905638552) (lf 3277083) (lf 15033221216)) (node (lf 1507478) (lf 140202833862875) (lf 3490145) (lf 1507478)))) (node (node (node (lf 22541666164741) (lf 12617998490) (lf 9445746397715736690848) (lf 3424633)) (node (lf 99516339658901) (lf 46734143692805) (lf 7583965233) (lf 94569274638376)) (node (lf 14966579351) (lf 123709085556937) (lf 141304358772929) (lf 12885884992)) (node (lf 35737416605713) (lf 51133398294557) (lf 3506485) (lf 35737416605713))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 8121016393) (lf 3506559)) (node (lf 1261021641035644936) (lf 5436416009) (lf 679987) (lf 98967589650476)) (node (lf 8265006124671624773784) (lf 1531274456545771540) (lf 3326211) (lf 13422755912)) (node (lf 132504104607917) (lf 123709890977949) (lf 3162443) (lf 132504104607917))) (node (node (lf 3288473613) (lf 106115691405487) (lf 1941613) (lf 17046683655)) (node (lf 102815008792731) (lf 1679437) (lf 8255266875) (lf 12080144436)) (node (lf 11812544648) (lf 118761685827734) (lf 3326223) (lf 17047347326)) (node (lf 1387137825643986964) (lf 9298167940976811344028) (lf 3408215) (lf 1387137825643986964))) (node (node (lf 5570224147) (lf 175926223028272) (lf 1957999) (lf 92369446043676)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 14093884496544902529086) (lf 116560715481146)) (node (lf 129754989985965) (lf 1794139) (lf 3490077) (lf 139653010145376)) (node (lf 12416622745) (lf 140202699612319) (lf 3424615) (lf 12416622745))))) (node (node (node (node (lf 1409359877) (lf 106115288604825) (lf 1585320401457348688) (lf 3244399)) (node (lf 46732801122323) (lf 7121298999747529801888) (lf 69826438324271) (lf 10469531676)) (node (lf 2080595991) (lf 909391) (lf 140203773386943) (lf 12483231802)) (node (lf 3288719403) (lf 6107586587) (lf 3326251) (lf 16107110512))) (node (node (lf 92919001391241) (lf 103916399665325) (lf 7315431461) (lf 3219847)) (node (lf 116558702772373) (lf 1630279) (lf 1153054011731837136) (lf 109962437656616)) (node (lf 88521223381137) (lf 132505178546321) (lf 1157564759124213952) (lf 15033172035)) (node (lf 91882494582086001678942224) (lf 68725987057741) (lf 3277119) (lf 91882494582086001678942224))) (node (node (lf 253969) (lf 9298023808193998979228) (lf 925737) (lf 11543085063)) (node (lf 84122774184073) (lf 972891882211819656) (lf 8523800679) (lf 13892943916)) (node (lf 3020234789) (lf 990910679573102740) (lf 3547567) (lf 14362001487)) (node (lf 132504104607889) (lf 139103322218709) (lf 3342667) (lf 132504104607889))) (node (node (lf 11879456909) (lf 17114341567) (lf 8389533805) (lf 102264782405656)) (node (lf 119859250970779) (lf 7315497029) (lf 208915598884956) (lf 123157382692916)) (node (lf 58827831877675) (lf 123709622509769) (lf 3375385) (lf 14228062292)) (node (lf 12617973941) (lf 53332690034775) (lf 3244383) (lf 12617973941)))) (node (node (node (lf 4630618117) (lf 11585104751532957909018) (lf 193520556802128) (lf 3457393)) (node (lf 29138736029701) (lf 9445602264933327044768) (lf 131957436039342) (lf 117658213859356)) (node (lf 6375596055) (lf 1958095) (lf 1153061708313116862) (lf 109964048269376)) (node (lf 7449600047) (lf 14967070875) (lf 3309873) (lf 17046683768))) (node (node (lf 92369178460297) (lf 139100906021037) (lf 925799) (lf 3441021)) (node (lf 10256524826167014998022) (lf 14362984647) (lf 1153054011731607728) (lf 117659019165736)) (node (lf 123705863938193) (lf 5704933395) (lf 3187075) (lf 16912449603)) (node (lf 106114751783081) (lf 51132995575837) (lf 3408193) (lf 106114751783081))) (node (node (lf 9961593105864873607174) (lf 69823350956091) (lf 8121098313) (lf 14227767303)) (node (lf 7969822190145161560200) (lf 876623) (lf 8523849851) (lf 11543560236)) (node (lf 3557138469) (lf 52232641470487) (lf 3178765) (lf 16107044943)) (node (lf 3959857203) (lf 139103322218653) (lf 3227987) (lf 3959857203))) (node (node (lf 14027071633) (lf 12819325087) (lf 8389501005) (lf 116558433779736)) (node (lf 1279072873654468628) (lf 7315496973) (lf 140754468831452) (lf 138550545711156)) (node (lf 26941055131661) (lf 119311307448473) (lf 3522841) (lf 131955757547606)) (node (lf 12752191638) (lf 69825498701855) (lf 3375457) (lf 12752191638)))) (node (node (node (lf 319495) (lf 12752224443) (lf 8302034753247350751392) (lf 3252619)) (node (lf 46732801187861) (lf 680003) (lf 7584210993) (lf 10469965852)) (node (lf 12819095707) (lf 53331750363153) (lf 141304359002305) (lf 117660629778496)) (node (lf 35737416622121) (lf 68725987057755) (lf 3391797) (lf 35737416622121))) (node (node (lf 24740957888517) (lf 139101174472877) (lf 8121098343) (lf 3383707)) (node (lf 14429708439) (lf 5436416069) (lf 974899) (lf 11275272232)) (node (lf 123708011454617) (lf 1744981) (lf 3260675) (lf 123158724870216)) (node (lf 97318390276241) (lf 105181121531399715726917660) (lf 3522881) (lf 97318390276241))) (node (node (lf 113261375897744) (lf 69823216705567) (lf 7315742763) (lf 16107044871)) (node (lf 50031738724379) (lf 1794253) (lf 8523833451) (lf 139649520484396)) (node (lf 26940786647049) (lf 12618104422856248573974) (lf 3211535) (lf 16912449615)) (node (lf 1482805) (lf 139103053652125) (lf 3490133) (lf 1482805))) (node (node (lf 3422724115) (lf 9371810785588751483038) (lf 139104396091565) (lf 10201530392)) (node (lf 103914386186381) (lf 15906480325) (lf 139104060407996) (lf 109963645616186)) (node (lf 11068532859376786292772) (lf 977398781112287384) (lf 3326235) (lf 131956428636256)) (node (lf 12752191638) (lf 140202833862871) (lf 3514795) (lf 12752191638)))) (node (node (node (lf 22541666230281) (lf 12752216218) (lf 9445746396616225063072) (lf 3449251)) (node (lf 117108525703317) (lf 5704818693) (lf 13577312605488510795824) (lf 98967321215016)) (node (lf 106113677910173) (lf 132506252353741) (lf 141304224686305) (lf 138551351017536)) (node (lf 62126769446957) (lf 68725718605853) (lf 3522869) (lf 62126769446957))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 8121016361) (lf 3539327)) (node (lf 153933305790484) (lf 119311039013063) (lf 1666398940255895602) (lf 102266124582956)) (node (lf 8265006124671624773776) (lf 1531270608053633044) (lf 3350935) (lf 138551887888456)) (node (lf 132503030833297) (lf 139103053766869) (lf 3195211) (lf 132503030833297))) (node (node (lf 5435957261) (lf 106115691405471) (lf 68727060930667) (lf 85772107743256)) (node (lf 120407194837147) (lf 5436448837) (lf 8255135803) (lf 12080242740)) (node (lf 12349415560) (lf 122060220711062) (lf 3178773) (lf 117661971955796)) (node (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3424599) (lf 1387137825643986964))) (node (node (lf 1220629) (lf 21475369022) (lf 69826572574827) (lf 94568469331996)) (node (lf 8117288054694580748428) (lf 8707854109071898083468) (lf 14093884496544902398014) (lf 117660227125306)) (node (lf 1062952877965025420) (lf 6376104027) (lf 3522845) (lf 16107044966)) (node (lf 12953526441) (lf 140202699579551) (lf 3359083) (lf 12953526441))))) (node (node (node (node (lf 2483101701) (lf 864792845361676440) (lf 193520556818524) (lf 3285391)) (node (lf 15944596496389) (lf 9445602264933595545776) (lf 69826438291503) (lf 10469629980)) (node (lf 4228112411) (lf 1712335) (lf 140754603065566) (lf 138550948364346)) (node (lf 4228259887) (lf 104576584825608357357961242) (lf 3391789) (lf 138554572243056))) (node (node (lf 110511187435657) (lf 103916399665309) (lf 195720318058532) (lf 3375485)) (node (lf 1237015) (lf 56630687899719) (lf 1153054011731837104) (lf 11274936360)) (node (lf 106113677893785) (lf 132506252353681) (lf 1157564758318907584) (lf 835651)) (node (lf 97318524526761) (lf 53332555702301) (lf 3326271) (lf 97318524526761))) (node (node (lf 647185) (lf 1564735) (lf 991305) (lf 12080021511)) (node (lf 119307280507017) (lf 972891882211803272) (lf 8523800663) (lf 116559775957036)) (node (lf 29139809902597) (lf 120960776315028) (lf 3178761) (lf 15033172047)) (node (lf 8855301943827497320616) (lf 123709890928797) (lf 3178833) (lf 8855301943827497320616))) (node (node (lf 10805715081) (lf 140200686117039) (lf 7584194605) (lf 105563317338136)) (node (lf 1286173) (lf 5167947789) (lf 1711436586065690716) (lf 12080431156)) (node (lf 58827831894059) (lf 119311441666201) (lf 3408153) (lf 138552693194836)) (node (lf 103366442524820) (lf 69825498701915) (lf 3277151) (lf 103366442524820)))) (node (node (node (lf 4630814725) (lf 11585104751532957843482) (lf 141302345490649) (lf 3482023)) (node (lf 46730922074117) (lf 9445602263833815416992) (lf 139654017433774) (lf 123155772080156)) (node (lf 6375858207) (lf 1712209) (lf 140203706269886) (lf 12885549120)) (node (lf 16040583343) (lf 122060556427418) (lf 3326257) (lf 16040583343))) (node (node (lf 109962438246537) (lf 139100906021021) (lf 991335) (lf 3506557)) (node (lf 10256777031044682629126) (lf 1646665) (lf 1153054011597390000) (lf 123156577386536)) (node (lf 123708011454621) (lf 6107619411) (lf 3195139) (lf 17046683715)) (node (lf 132503030849705) (lf 68725718556701) (lf 3440961) (lf 132503030849705))) (node (node (lf 1302673) (lf 69823350956079) (lf 8121098281) (lf 14362001415)) (node (lf 1269787) (lf 876635) (lf 8389615723) (lf 131952938975276)) (node (lf 3557072901) (lf 12618104422856248672326) (lf 3195149) (lf 16107823216)) (node (lf 3557187603) (lf 139103053717709) (lf 3277139) (lf 3557187603))) (node (node (lf 7674638256168252833928) (lf 17114325179) (lf 8389500973) (lf 123155503644696)) (node (lf 1279072873654419468) (lf 14027432133) (lf 140754468831420) (lf 139650057355316)) (node (lf 26941055082509) (lf 123709622395033) (lf 3195163) (lf 14362280022)) (node (lf 1556664) (lf 105785658223678075989245982) (lf 3408225) (lf 1556664)))) (node (node (node (lf 581639) (lf 104466222637210) (lf 9445746397716005191840) (lf 3375481)) (node (lf 46732801122309) (lf 1613893) (lf 62129856716849) (lf 138548935098396)) (node (lf 14966579355) (lf 62128917192721) (lf 141304358904033) (lf 123158187999296)) (node (lf 62126769446959) (lf 53332555816989) (lf 3424565) (lf 62126769446959))) (node (node (lf 9887797112474236461060) (lf 139101174472861) (lf 7584145481) (lf 3408255)) (node (lf 117658348617879) (lf 44535120437257) (lf 1007699) (lf 138549740404776)) (node (lf 123708011454609) (lf 51132995624981) (lf 3285391) (lf 13422608456)) (node (lf 132503030833321) (lf 123709890978005) (lf 3547567) (lf 132503030833321))) (node (node (lf 1187857) (lf 11732696719070832476190) (lf 7449960491) (lf 983047)) (node (lf 10404368998033204142098) (lf 1794255) (lf 8523833435) (lf 102266661453876)) (node (lf 101166882300040) (lf 122060287959238) (lf 3244303) (lf 16913129596)) (node (lf 169328347856932) (lf 9298167940976811344076) (lf 3539285) (lf 169328347856932))) (node (node (lf 1812127763) (lf 1581121) (lf 132507057627309) (lf 138548666662936)) (node (lf 121508719730843) (lf 13758931085) (lf 2089087) (lf 12482895930)) (node (lf 11068532859376786243596) (lf 1008925627905540248) (lf 3391773) (lf 15033368672)) (node (lf 1556630) (lf 140202833862815) (lf 3424613) (lf 1556630)))) (node (node (node (lf 40133852274697) (lf 106115557187757) (lf 892997) (lf 3506553)) (node (lf 117110136316053) (lf 117111747322053) (lf 132507192107217) (lf 102265856147496)) (node (lf 123705863954589) (lf 132505178579089) (lf 141304224686273) (lf 139650862661696)) (node (lf 35737416572945) (lf 53332555767885) (lf 3359035) (lf 35737416572945))) (node (node (lf 112711552966797) (lf 139100905906333) (lf 6912811049) (lf 10200743943)) (node (lf 1261021641035644936) (lf 114912455614601) (lf 8523817079) (lf 105564659515436)) (node (lf 8265006124671624741008) (lf 12544200348022960848916) (lf 3416479) (lf 139651399532616)) (node (lf 106114751733905) (lf 121510733455517) (lf 3244363) (lf 106114751733905))) (node (node (lf 3288473609) (lf 140200686117051) (lf 8389501035) (lf 92369177608216)) (node (lf 120409073885339) (lf 6241787981) (lf 2072701) (lf 13893009460)) (node (lf 101166882300040) (lf 123709622509781) (lf 3211543) (lf 123159530176596)) (node (lf 169328347742228) (lf 9298154428528259072156) (lf 3490135) (lf 169328347742228))) (node (node (lf 29138736029715) (lf 175926223028272) (lf 69826572574823) (lf 98966515908636)) (node (lf 8117414157133615939732) (lf 663631) (lf 14093884496544365527102) (lf 123157785346106)) (node (lf 129754989961356) (lf 6241869907) (lf 3227943) (lf 983142)) (node (lf 12953526425) (lf 8265145767599913156766) (lf 3391851) (lf 12953526425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df23c7c19d04f5 0x10323c8c441085e 0xb621d3c311074e 0x14223c9c3c107aa) (w 0x4bc14547958916 0x47c02a47978466 0x8ac0be411f825a 0x154c31185888f33)) (q (w 0x1e6e31585948b13 0x18ac30c479d8c32 0x12b23d0c6290f3f 0x165a3d1c3270386) (w 0xf1427645418a82 0x14c430a85be8f4b 0x7aa3d3c00105a2 0x18ac2e847a980fa))) (q (q (w 0x99413782408f57 0x16d62a285b48f5b 0x17e23d7c1cd03ad 0x1ec62cc85f98c1e) (w 0x14c600085330a61 0x3b401c80d30aa2 0x18942aa40d381de 0x14ce000804d0a5e)) (q (w 0x186c2a8c61d0b5d 0xe3a3dac27d0f67 0x940b047b781c2 0x27e04f81e88f73) (w 0x18a23ddc3270831 0x1efe2d687bd8c56 0x16b23e0c27d09ca 0x1efc13e47c38c56)))) (q (q (q (w 0xedc1e182d88f8b 0x1f260e681d88f8f 0x18b22eac5430ba9 0x5340eb47cb8a82) (w 0x1f3e01d806e8f9b 0x101a3e8c14303ad 0x14f42ad47d38752 0x89c0f5453d809a)) (q (w 0x154c31185468ab7 0x12f23eac04d0046 0x4cc02a46118c22 0x1f661d784e48faf) (w 0x159a3edc5d50b35 0x1f7e2ca87dd8c56 0xb623f0c5450b39 0x16aa3f1c3cb0776))) (q (q (w 0x18742ee47e58c6a 0x18e61a885dd8c72 0x186a3f3c3e9080d 0x29c0f8461b8c3a) (w 0x1fae12381ee8fd3 0x101a3f6c6350c65 0x18742fd47ef8746 0x1f963f286328bf7)) (q (w 0x17ba3f8c5ad0505 0x101c31487f38c56 0x17ce2fa85f28feb 0x1efc14147f78b66) (w 0x1fee1e283468ff3 0xd1a3fec3d309e1 0x46405b47ff878e 0x16f2400c1ef03e6))))) (q (q (q (q (w 0x13416885550c4a 0x20163f685ec9007 0x1dba403c7e504fd 0x7040af480986ce) (w 0x17de30e85f69017 0x1d92406c3210839 0x80c375480f86da 0x204619082c48407)) (q (w 0x18623e1c7c30aed 0x1e6c2d648138f56 0x1fce3f985d0902b 0x15ba2c3c62b0b0d) (w 0x205e2af856f8c4a 0xcf240cc3a30681 0xea4077481b8652 0xb0c17782a2903b))) (q (q (w 0x11d427742c3858a 0x5860d6816085df 0x15f240fc1ad00a9 0x9840f6457d8a8a) (w 0x208e2fa862e9043 0x56a12ec25d00a9 0x8040f9415b834e 0x209e25b84e4904b)) (q (w 0x1392414c3a301dd 0x11bc271482b89a6 0xa0a417c4cd105b 0x8040ae47b38f66) (w 0x158c30385b89063 0x165429f87f08b73 0x792419c1df0a7f 0xbcc27648358476)))) (q (q (q (w 0xa8e15182f385ea 0x104c20e81110271 0x6dc23a84ae906f 0x20ee40a81de9073) (w 0x1ac22bbc62b0aed 0x1f6c19e483d8982 0x99c1348054907f 0x9a612381ec84cf)) (q (w 0x2106190836f0839 0xd1a421c3cd0252 0xe04204484587a6 0xc6c20e48478706) (w 0x212e05081e89093 0x13c2426c23d09e1 0x9ac0f6484f879a 0x214e11784f090a3))) (q (q (w 0x15242ac09b03cd 0xfa427e41a7834e 0x96e12d825c90af 0x142a12ec09d1089) (w 0x216e289885987ea 0x86a3d9c7b30995 0x150c2bd485d81be 0x15ee1fb850a8a87)) (q (w 0x15442fc26b0429 0x85a430c21b01b6 0x8f40f24863844a 0x7e40f2486583f2) (w 0x21a62de82d090cf 0xcfe1958399067d 0x36e06d826d042d 0xbba435c4b909c9)))))) (q (q (q (q (q (w 0x8f40f542ef8a3a 0x174a04dc09b10db 0x21be31685d38c3a 0x21c624581af0959) (w 0x13f2439c1490dd5 0x82a43ac4b50972 0x12c427f487789b2 0x12ec19e44ff8a02)) (q (w 0xd42280c09103b2 0x13c0a048798652 0x454070413b8276 0x50630e862c822b) (w 0x138a43dc7cb09c5 0xe34287487d899a 0x1894297487f842e 0x11fc1f484fe9103))) (q (q (w 0x14b42dd82d09107 0x16ee23982d88a5b 0x6c60e281b100a9 0x1520e2c42f0d21) (w 0x4d420e41af835e 0xfc41ab48858a46 0x222625f84ca910f 0x1572445c3f10825)) (q (w 0x404c852b0c46 0x156430385a48133 0x17622aec04d04ae 0x2440ef45d98c6a) (w 0x223e3fc84e2911b 0x138c448c7bf04f5 0x22563ce81d89127 0x1f5a44bc0b303e5)))) (q (q (q (w 0x7343e847d78242 0x15462a885689133 0x17d42b5489b84f2 0x60244fc61f113b) (w 0x14dc2e04181807e 0x17062f1853785a2 0x2122450c4c10f05 0x225426548a386de)) (q (w 0x2296048833c912b 0xa0a453c0210185 0xa641a048a9833a 0x22b614c881a9157) (w 0xd6a455c3a31155 0x1f742e848af8166 0x16fe2df82d08fbb 0x1032458c3130819))) (q (q (w 0x188c2a948b38fee 0x22d618c804d0b8e 0x13245bc7df0185 0x16b413e48b98aaa) (w 0x15162a2856c9177 0x138a2b4c61d0ad1 0x208c2b5456d88ca 0x16262c4804c8ad7)) (q (w 0x139c411c86f0675 0x22f625d833a90df 0x22fe2ca85d103b6 0xcea460c23903c9) (w 0xe8419d48c3896e 0x231e04880c2918b 0x132a464c24703ed 0x1e7c26548cb8f6a))))) (q (q (q (q (w 0xef41c746298c52 0x1f7e3ef81d88f3f 0x233e04888cd8186 0x13922e2c5c505a1) (w 0x234e26988d18752 0x174404a88bd1129 0x235626586190c56 0x7643edc7db0675)) (q (w 0x20860fe882091af 0x14ae311852b0001 0x40e01d81250205 0x138246cc4cd09f9) (w 0xa40af48db8c5a 0xf8c1ac48dd8386 0xa5c16348df814e 0x12d4314886a91c3))) (q (q (w 0x165c0a084e491c7 0x22540ec84b10283 0x12cc44a48e591c6 0x18a427248e78976) (w 0x23ae26684bf11d3 0x235a0a0c14103b1 0x1dca476c4b50966 0x23c635788ef887a)) (q (w 0x7ba479c4c10ee5 0xb541ed48f584ca 0x12c427243db87c2 0x187430c862d0996) (w 0x75c2ca85970c56 0x2c40fa43e191c6 0xd4e194835283eb 0x165627284b70671)))) (q (q (q (w 0xf822cbc42f0e31 0x12b21f0c391029a 0x109a30ec30d060e 0x1e8441548e191c2) (w 0x176430b47a18996 0x9c4139805491c7 0x207e0df881e91ef 0x23e6352843d0e6d)) (q (w 0x23e4228843b0d61 0x98c130805491f3 0x98e25f88a084c3 0x228621a844d0e6d) (w 0x49e093813507b5 0x23ee25782f905b1 0x19c2405c02b1015 0xe4447548fd885e))) (q (q (w 0x2406194833a91ff 0x99c02a81a90515 0x1f3e19287ce84cf 0x1bfc38483e90df9) (w 0xb4c16b83d69207 0x241e1c58216920b 0x1562484c2fb02f9 0xb5c1ef45598c0e)) (q (w 0x133427242d385a6 0x71404a87c885af 0x20ac31885b70b3a 0xc2c183841a9217) (w 0x15ee28d857a860f 0x99a0a0c0950281 0x97c28d821f0af6 0x99e137821484bf))))))) (q (q (q (q (q (q (w 0x5e22bdc03b0f31 0x8ac43047998076 0x12cc3ed81da921b 0x18ac30c84cb096a) (w 0xbe40c048bf917e 0x8cc12c890707ae 0x21821ebc4df066a 0x8cc48283d70372)) (q (w 0x9821ebc4df066a 0xcd448287998f32 0x562430c23309be 0x244472490f83fa) (w 0x19ca33cc6791223 0x19e428c89139222 0xa2e145828503fe 0x245617882f90955))) (q (q (w 0x15448985190f29 0x49c095811d0cf2 0xcd448283910516 0x52445f428b89be) (w 0x19e61c886650122 0x19e409381ff0509 0xa2c25f87a10d3e 0xcd41c88861121e)) (q (w 0x165c1eb823309be 0x1e84260877c8517 0xf5c14581bb0e06 0x197a145c5970722) (w 0x7fc1ebc911089e 0x21840f7865f83fa 0x19e614585970722 0x98432f81f507ad)))) (q (q (q (w 0xcd4482839100aa 0x6e40d481b309be 0xa2e2cb828b0cf2 0xf5e14587110fc5) (w 0x96411986f90f31 0x984475875a8b2f 0x3ec01d82650722 0x8343e480cf00fa)) (q (w 0x18d42db859f0b3a 0x134c41586270c62 0x4bc1c88597039a 0x1aa207dc2470466) (w 0x165e3f1874f089e 0x1e5c142852303fa 0x3ee119812f01f6 0x3ec0dd81b30b2d))) (q (q (w 0x7ba07dc28b07ae 0x208c272412f8402 0x6ee04a88e48367 0x1a0a145c0b303ed) (w 0xf5e1c880fb0376 0x143a2cbc39111c9 0x23ac384465f87ea 0xe4413282591216)) (q (w 0x1c460dd86988cf3 0x241c1ef82f91211 0x19e426f8335043e 0x242c0dd8680843f) (w 0x19e63e581de87bf 0x87c1ef474f89ca 0x22f40ec421f8722 0x18ac2ce85d10f2b))))) (q (q (q (q (w 0x167631086190b6e 0x1522e8c3890a15 0x23540e241f583ea 0x1c423cbc391097e) (w 0x6e41c8879704be 0xcd41ed82d3043e 0x2d40f8425f89be 0x97c09180548e23)) (q (w 0xf6c0d481b905a6 0xf7c10f84df066a 0x3ee1c880fb07ae 0x1554312858102d1) (w 0x115c0c58109009a 0x21dc10684fb11b2 0x189c31a859f0c66 0x133425f81cd1056))) (q (q (w 0x98436a86bd00ae 0x1914123826504b2 0x7d2091c6c50d86 0x6a60ff81bf035a) (w 0x6a434d843d0d99 0x49c0ff828d0d8a 0xe44091833509be 0x198404885968247)) (q (w 0x47402a41238246 0x6fc0d68289024f 0x146447f86d48353 0x1b3c21a86cc835b) (w 0x3ec35f8123035a 0x1fb430b40fb87c2 0x16f431286028247 0x1f3a0d6c2d10912)))) (q (q (q (w 0x8ac0bd4027804e 0x7d606f82188373 0x8660de81ab00a9 0x104a10fc6350c21) (w 0xfd412fc32106ca 0x6ee1d781ba85a7 0x164a1ebc26b03dd 0x21621edc7c9043e)) (q (w 0xfcc28543df8a2e 0x155631484e087c3 0x16822c0c6350b3d 0x18a427145978b6e) (w 0x15561d085548b3f 0x1f22297c52f0001 0x51c29845a18122 0x5022dec1cf0b6f))) (q (q (w 0x22042af4141875e 0x156402646038002 0x99428c828c8ab3 0x184619180548a33) (w 0x1002247c30d091d 0xc2c1ff44018616 0xc36186848c8617 0xaa2057c013015d)) (q (w 0x4401142a9802e 0xfbe18183ee8047 0xc621ffc3050911 0xa54199431985fe) (w 0x2b600980ac8667 0x58200ac01502a1 0x130c265415183fa 0x122600887d482c3)))))) (q (q (q (q (q (w 0x23ea0d6c3050359 0x14ec000448d8c3a 0x14d629a80008a77 0x132000c5390001) (w 0x154c02645398aae 0x74e2c881d2809b 0xcca168c5c305a1 0x173419945538b9e)) (q (w 0xe1e2f083868667 0x11622abc5ff08b1 0x180422c45918bfa 0x12f630984bc88b3) (w 0x16421c3c635070d 0x183c30645918c6a 0x17362fa85de8b87 0x12f22abc62b0aad))) (q (q (w 0x188c02644bd8c56 0x153e312854e809b 0x21a2297c6250a5d 0x18940e945cf8c4a) (w 0x158630a856083a7 0xcca2bfc6150afd 0x181c29a43338c2a 0x62f480008a6b)) (q (w 0x152a168c5e905a1 0x16a42ba454b8b52 0x16162d485848aeb 0x169a2c7c5a90b1d) (w 0x16a429d45a78b52 0xc0414982a88a77 0xaae18482aa8553 0x16fa156c3090559)))) (q (q (q (w 0x16fa184c53108da 0x138c1ce83b1099e 0x73c29845a989d2 0x876137821c8bbf) (w 0x15401281b502ad 0x7cc0f780b104d6 0x69e0da81a684d7 0x9f22f0c53d0bd5)) (q (w 0x145c25745e98b6a 0x117440145f5864e 0x145c20e45fd832e 0xea407645ff864e) (w 0x15462a880c28c03 0x402303c19904f5 0x160c0b4410181ca 0xc44401460d8002))) (q (q (w 0x183e04881d88623 0x30a309c32d0675 0xfb44014615803a 0x11d4279461d87ce) (w 0x131423f84fa8c47 0x18ae26388568c4b 0x18ce1c9839f0b89 0xcea31ac4d90c49)) (q (w 0x159235fc08b0746 0x2f41a886c58bb2 0x1b7e36f82d88f2f 0x1e6626c824d0c55) (w 0x1e8618c852d0b8d 0x1f3e12782510a71 0x9f23eac1431065 0x208e3e487e3902a))))) (q (q (q (q (w 0x14fc3e44857849a 0x4c00880be90c3 0x21a619486be817f 0x220605580a90a65) (w 0x1b2245ec0a703ed 0x21a633e86cb10d2 0xdc0b2852d0a99 0x9f201bc17702ea)) (q (w 0x6641414177849a 0x1dba45fc6c70a5b 0x11d427a48fb898e 0x2416219877e91ff) (w 0x13fa484c0a70179 0x7a2485c40b092e 0x1f9413e491180fa 0x215a3f2c24d0f32))) (q (q (w 0x10b435849138122 0x1aa635482d8922f 0x14ba48cc9050d69 0x87a48dc081011e) (w 0xc0c27c491d852a 0x180c057491f860a 0x24861f480ae8c07 0x248e195837d0675)) (q (w 0x9f2086c10d0179 0xa4419e49258496 0x248c1c34927852a 0xe1e19580d50736) (w 0xed629b85e30769 0xb8e19d82e30679 0x178e17f83030815 0x9f2494c3ef0815)))) (q (q (q (w 0xd02495c89d0b66 0x1dd2496c2df05ba 0x302497c5130a22 0x302008c0130022) (w 0xe4c2034931815e 0x24d612686069267 0x12f21dac2e30769 0x1f3a49bc1d1065a)) (q (w 0x24e60e781470a62 0x106249dc5df0b7d 0x130c43c493d8642 0x250618e8418927f) (w 0xb623a1c74305b1 0x74429847578eae 0xbf601f82fc83a3 0x24624a1c4c10f01))) (q (q (w 0x14bc2a449458892 0x68c3d949478046 0x3ce07981789293 0x21624a5c42f0d61) (w 0x25144a5426584ca 0x200a4a5c919128b 0x1b0e36186450d82 0x253605f89271005)) (q (w 0x253e14a82910671 0x25461d5846909c1 0x15b21d9c5c10765 0x8e436545c18f7a) (w 0x8e436749538d1e 0x67c14149558d26 0x256624284fa92af 0x82a4adc45f09c5)))))))) (q (q (q (q (q (q (q (w 0x130437341d183a2 0x1fc046852e92bb 0x9ea4afc7c91172 0x9f24b0c195049e) (w 0x6240d6496384a2 0x259626987d88313 0x7da4b3c12309f9 0xe84474496984e2)) (q (w 0x118c1cc85c491d3 0x23aa4b5c53d08e2 0xe843e0496d875e 0x1f9e1d087e68f83) (w 0xa0a4b7c0d101d9 0x15d42e249718342 0x82c106845501ae 0x131c1f484f88aeb))) (q (q (w 0x196032810092e7 0x7ca4bac7f909d1 0x2240ec497783f6 0x6c04380c292f3) (w 0x10741fb8610810f 0xc7420e4611882e 0x12cc35f497b8786 0xe42a788b892fb)) (q (w 0x25fe07680ef020e 0x140241fc83f03b5 0x792280c79b0f56 0x70c0d74981844a) (w 0x1c004883e835f 0x76c00788a4907f 0x30c2b3879b0f56 0x154241fc08d107e)))) (q (q (q (w 0x2344198283000e 0x9f440a85a08aa3 0x26163df84e29307 0x2002179c2f30541) (w 0x1f7405e480183f2 0x63c18647dd8676 0x4ac0df828e831f 0x26263f480bc930f)) (q (w 0xcea4c5c5b50505 0x63c285498d8f56 0x12dc315498f8a0e 0xc5c188499186a2) (w 0x264e1de83468623 0xa024cac4d71005 0xd3a4cbc24f032e 0x13544ca49998652))) (q (q (w 0x1fce3f98338932b 0xa024cdc1a30505 0x18e427f4495892a 0x7bc0f98247014e) (w 0x1fde3fb840a8c73 0xd0a4cec3130815 0xfac2ae42f385e6 0x1e6c0ef499f87d2)) (q (w 0x1c603880ac9343 0x17ba4d1c42d0e01 0x1fd4272498d931a 0x77c2de81d8934b) (w 0x120423e88028b7b 0x65c055855c934f 0x133c27149a98346 0x65c2fe88031357))))) (q (q (q (q (w 0x26ae22e89aa935b 0x26be12782511005 0x139430784b70fb5 0x1e523edc09110d6) (w 0x18c431687e10ba6 0x7623edc0910fb6 0x14e429785df00fe 0x2342ef49b19172)) (q (w 0x26d60ef81d71367 0x22de04488b703bd 0xf961f583e51005 0x138c17483950b7d) (w 0x134427249b789ca 0x1ffe05087fe9373 0x101a4ddc3991005 0x101a402c4fd100a))) (q (q (w 0x17641aa49bd8742 0x27061538354937f 0x17f60d184690bf9 0x1eac1d088271189) (w 0x118c27148278f7a 0x3741c749c3899e 0x2716030840a81bb 0x1c024e3c43d0e01)) (q (w 0x12b24e4c705085e 0x4ac09349cb8642 0xf5423984f4824f 0x5240a681a48257) (w 0x273e04181d8939b 0x27460a785df0a5e 0x101c031810f0a71 0x32a4e9c187081a)))) (q (q (q (w 0x15724eac2010162 0x12d426549d780be 0x16bc3cd861b03b2 0xe8c46a49d98b5a) (w 0x276e123812e91ab 0x75c4eec4b909c5 0x26e24efc14d08de 0x22447249b9873a)) (q (w 0xf9c20349e18752 0x133c4ad49e3872e 0x20361b4880c92b7 0x10122ddc7530b75) (w 0x1a2416c44058fe6 0x1fce26688d08d13 0x5724f2c3a91349 0x1392034c15900d2))) (q (q (w 0x9a427e49e78742 0x1fee1af87fa93d3 0x59e2df81670a71 0x1c6a089c113016d) (w 0x8a41188705049a 0x27ae3d589008463 0x18e24c6c98d080d 0xca426483e908fe)) (q (w 0x1c540ce86c88c73 0x27be13781ee93db 0x26324f8c229042d 0x121c27d498d8746) (w 0x21f2243c4c5049e 0x9c40f749f388d6 0x56403481c893eb 0x726089821c80d3)))))) (q (q (q (q (q (w 0x16563d587bd0b29 0x20020c7c18f0a0d 0xf8c4c749f78696 0x27e61868506931f) (w 0x13e24fdc48f0959 0x4640f749fd899a 0x12dc1a7411983e6 0x26da4ffc3e90c56)) (q (w 0x6dc0ac4a0192b6 0x281618a840a9407 0x1642503c3150819 0x8a40f2459182ca) (w 0x22ae04588aa9413 0x9820d4c1a9050d 0x12320d4c1a9130e 0xc9c20d841300d6))) (q (q (w 0x261e1d087da80d7 0x2f23adc75b05b1 0x1f2c27447df8fbe 0x764049852e9417) (w 0x1f761d787dc941b 0xb62020c2f70081 0x1be416c42f78ea6 0x25e60e689788df3)) (q (w 0x6a2135c20104d5 0xc0c30e41a983fa 0xe1e26e83868c3b 0x2202183c3070c21) (w 0xc0c1f244dd8026 0xc4617f831087cb 0x267a308c305134d 0x131c4ff48818606)))) (q (q (q (w 0x267e2f189d2898f 0x1e9a4d3c1a31359 0x1440e549ad8522 0xfa43fa41c7838e) (w 0x72e1d084cd09ca 0x23d23eec08b0fb9 0x145c03547f583fa 0x274e028830c80d7)) (q (w 0x1d5a4ffc0df071d 0x122c2534a0f88ee 0x75c4d98a009423 0x26ce3cd87bd03be) (w 0x2ba010c0210181 0x302509c5590ac6 0x63427c401d803a 0x52c2ef418d89fa))) (q (q (w 0x184e0408612942b 0x177a42ec22b10b9 0x21ac0ec4a178126 0x286e3cd87bd1433) (w 0x1e343bb85170f09 0x287e25884e2943b 0xbe627782f909e1 0x762510c0891065)) (q (w 0xf441a149dd93ba 0x245c3594a23853e 0x10cc222877c922f 0x18943734917922e) (w 0x11e416c46258dd2 0x217401f82d8944b 0x28a6266862a944f 0x28ae3c284650f15))))) (q (q (q (q (w 0x36c516c1a702f1 0x289c0bf4a2f8d6e 0x28945074a318456 0x2142974a3382fe) (w 0x91c10a4a35929e 0x28bc2228786946f 0x21745138a31144a 0x21741158a330456)) (q (w 0x5243734a25944e 0x217642e82d8945f 0x289c06d8a2d122d 0x11dc0be4a2d8456) (w 0x1dd2518c21902fb 0x1d8c3748673130e 0x36c5188a2c8ce7 0x1d8e1158a2710ba))) (q (q (w 0x27fa42ec10b0179 0x1efc43e4a278782 0x1d2c2178752945b 0x1d4e0cd88028e97) (w 0x132a4c0c1f91301 0x9641444a318c36 0x28ce1d488ea84b3 0xd5a0f1c1fb03c5)) (q (w 0x66c1414a3986be 0x8a410a4a3b8f9e 0x28fe0318802947b 0x29061e6822f09e5) (w 0x9ea521ca310b5d 0x7ec0f24a45946e 0x292648d88b8948f 0x2632525c0a706a9)))) (q (q (q (w 0x852526c32907d2 0x285c0ef4a4f845e 0x21e61f48878942f 0x13a2528c1690421) (w 0x91c13e4a5388d2 0x295e153834e94ab 0x13d252cc1f91069 0xa644524a5b845a)) (q (w 0x1b4447f878494bb 0x158405748ff8f16 0x101c16f840a94bf 0x1a541e9878a94c3) (w 0x81c0f84a638eca 0x35c40b80ae94cb 0xee417b481780ee 0x29a62788a678792))) (q (q (w 0xbda535c4c50efd 0xbda536c3bf07a2 0x1a521e7c3bd079e 0x29be03e8089108a) (w 0x237e05e88df1339 0x2f2538c22f0ff9 0x12fc5354a738122 0x1a261dc868894eb)) (q (w 0x47a3b1c74b0ec5 0x1d2c02a411f8e96 0x96e3a5825a80ab 0x1f5a486c74b1219) (w 0x1d2c0d847d78e96 0x8663a582188363 0x98247bc74b11ed 0x1d2c16c42618e96))))))) (q (q (q (q (q (q (w 0x9ae3a5826a85b3 0x6ba0d3c74b034d 0x1d2c09341af8e96 0x6a63a581a8824f) (w 0x1f1a512c74b1449 0x1d2c40f47c78e96 0x1d2e3a58792903f 0x1c123c9c4b111a1)) (q (w 0x8fc3fe48d18ec6 0xfd40c7885894ef 0x42c0c3848894f3 0x9f44cd828314f7) (w 0x12cc46780bd107e 0x16bc2cd889d0122 0x29f625a860f0a82 0x15b253fc1871361))) (q (q (w 0x1d0a540c5410c5a 0x47c18347438782 0x2a0e258856c860f 0xff4542c48b00a9) (w 0x2a1e47b850b0a12 0x29d4131c2630f19 0x2a2e0fa82f69513 0x2a363b784c90efd)) (q (w 0x2a3e26084c30ed5 0x24121dec3bd05ed 0x20f435a4a918892 0x29c060483d9522) (w 0x2a4e2988a009523 0x104a54ac4450f09 0xfd451c4a9794ce 0x132454cc76f1473)))) (q (q (q (w 0x2a6e3b2877f0556 0x2a761e183b705ed 0x2a7e28985170f0d 0x13c420b80f90145) (w 0xfd41af83c50ff6 0xbe41de47fb8a26 0x112c39d43bd89e2 0x2a861b2841a8897)) (q (w 0xf0e1e183691091 0x288a424c8590edd 0x8bc10b4a2386c2 0x2a8e216877e842f) (w 0x16640a685f9084d 0x76422d82970da2 0x29bc25782c71072 0x12d41b08029064a))) (q (q (w 0x1cea537c83d0386 0x2a1c5378aa58862 0x1dbc55187850a22 0x2a243c5877f0992) (w 0x2a9e51584e294df 0x1dfc554c42d0f09 0x2ec40b8a509557 0x694022805f04ae)) (q (w 0x17142c2858f0b4e 0x61c174846f072a 0x138c272879312b6 0x16bc316828304fa) (w 0x166c2a08581113a 0x12c425a81d90b26 0x161641e815314ea 0x169e258862d1525))))) (q (q (q (q (w 0x288c1a383bf05ed 0x1f4044869506c2 0xd2c39587510b0a 0x8421dfc491151a) (w 0x1574401881708aa 0x42c0c382e9072a 0x9f427184e50f26 0x16bc31680bd0506)) (q (w 0x150400f8581113a 0x76446685930b36 0x1e4e53a84b1096a 0x694022801f1261) (w 0x15842e2858f1263 0xe54500895b08de 0x138c272818705d2 0x16bc316828304fa))) (q (q (w 0x12c42cd8541113a 0x1e4c03f883d02a6 0x1ddc546834b0e76 0x163e3a8872b0cae) (w 0xa0c13e81871261 0x280431885b50a8a 0x14d4298858d0ac6 0x1fc2c787cd0002)) (q (w 0xefc39d8793011a 0x2a341a58aab0922 0x195c38d877714de 0x12c425a87510e56) (w 0x7da1dfc83d02a6 0x1e441df456384de 0x1e4e28884f08b1f 0x75c3d8c7b1084d)))) (q (q (q (w 0x1b3414b845b029a 0xc9441c82c7095e 0xd8454381c30052 0x24c6288883d096a) (w 0x24c4511c4470e6d 0x2a242c787810ed6 0x163e1df84c30982 0xe5402280631251)) (q (w 0x9f40c3899f139a 0x18c431785b50be6 0x287c447858d0bce 0x108400085350a62) (w 0x1fc2d3854103ae 0x12c425a8585011a 0x1d24393865314ea 0x1dcc22084c30982))) (q (q (w 0x1c642c783bf0982 0x16ea000c3bf0982 0x2a3c54643bf87f2 0x2a243fa883c8b0b) (w 0x11bc43d40018002 0x142c1df84ae8b1b 0x144454381c3064a 0x54c1578a7d0f0a)) (q (w 0x20f44c3878b0ea2 0xaac1bc835a877f 0x29c2c280b9077e 0x183c2cd889d14e6) (w 0x43b284b51512 0x41440b435b8eee 0x91c1378705041a 0x160444e8a7306b6)))))) (q (q (q (q (q (w 0x164c2cd83a30726 0x12c425a860f11da 0x43b280910eee 0xd6e2c2834b1512) (w 0x1a5428a82370351 0x23b41d083a30f16 0x1d94048835b0e36 0x4544883d0eee)) (q (w 0xd6e087855c8353 0x9f415c805f14f5 0x29cc141883f0bc6 0x227441e8153119e) (w 0x22942a085af0be6 0x12d4307859b0baa 0x43b087190966 0x13043b981a90982))) (q (q (w 0x20f454487f50352 0x6a628985068003 0xae628687a311ed 0x2a5a1dfc3e105ed) (w 0x297439d83650646 0x23dc307859b0baa 0x144c3fd88590eca 0x2e40ea84b3096a)) (q (w 0x29d4131858507ea 0x6bc4e543238002 0xd6405a8aa90a2e 0x20f419a835f1536) (w 0x29d4131858507ea 0xae228ac77f0002 0x18b45418785143a 0x14543b2860f0a82)))) (q (q (q (w 0xfd4201883d096a 0x453a82630b0a 0x104a15cc3230f16 0xc8402a806b076e) (w 0x2aa405a85170916 0xcd41af8a9b06b2 0x29d4131858507ea 0x1ae15c877f0002)) (q (w 0x11bc25781b70da1 0x104c1c884e708b6 0x1e1450e83650642 0x18b452e8a830e76) (w 0x183c2cd85410baa 0xc8c3c5806b0eca 0x20f425984b1096a 0x98c2c283f50806))) (q (q (w 0x1e44035c00114ea 0x104c1db848c8573 0xae428b8321035e 0xd5c1ac82ab016a) (w 0x16141fa883d06be 0xae60008a7504c6 0xc8e2898a5510b1 0xc8c3c0841f143d)) (q (w 0x17542d7862d114a 0x1d84307859b0a82 0x1ac26087190572 0x12cc25a858504c6) (w 0x1612035c00114ea 0x1ac544851b04ca 0xf5427a40018002 0x40c486406b88f2))))) (q (q (q (q (w 0x62622981888207 0xb0a131c8c904f5 0x23dc09742658056 0xc8e1e082d88573) (w 0xd5e02a88f70e21 0x1b42081c22b0205 0x9a20fc69511a2 0x1612013c1bd024a)) (q (w 0x19d448c8201112e 0x12c44f344b58002 0x146e1fc85068a2b 0x101a01bc399006d) (w 0x266c401458f8722 0x179e04a898c8b4f 0x1304388c4490d61 0x80444b47f5896a))) (q (q (w 0x433887f50ff7 0x625a84c10b0a 0x211225ac8fb0f19 0x205449a47f58142) (w 0x16d40bb48178f5e 0xe842728631107b 0xfb446c4897899a 0x14bc29888b90f9e)) (q (w 0x75c0ef8075012e 0x18c43f086270fda 0x1d626683a109ca 0x1b4444b822b0e09) (w 0x258450380750286 0x18c431785b50be6 0x1d441d084cd09ca 0x205a44bc6570e56)))) (q (q (q (w 0x8bc36887050286 0x225c40bc78b047e 0x50425d81b2912f 0x1f520a0c095099a) (w 0x233e36887d58332 0x1c140a0878b045a 0x1a5404a83a310ae 0x27fc2dd4141912e)) (q (w 0x149c06d84f50802 0x179a44bc3d30ffa 0x13344f245e78652 0x177c18a87ce91a3) (w 0x17cc3e8840b10ea 0x16cc04987ed0f36 0xa0c41985ab0b5a 0x23fa18ac1990286))) (q (q (w 0xa0c0d088ed879e 0xe4447f48fb8f16 0x16cc2f98407133a 0x72c40b48fb91f6) (w 0x1eba40bc6eb0eca 0x72c3554815902a 0xfa42f348ff8d5a 0x179e35686ab0cf6)) (q (w 0x1c140cc88070f31 0x8c411d82290da2 0x24a626688e8900f 0x1c22228c4510de9) (w 0x98a498c6d51132 0x11d429342638332 0x29124e6c4f51397 0x37c3cf49e58332))))))))) (q (q (q (q (q (q (q (q (w 0x13d429384730d52 0xd8c1e987fd0802 0x5dc37d47fd8d56 0x1b243cc86bc93cf) (w 0x291444c8450948b 0x114649889e706c6 0x24c63b887990e0d 0xa024e6c9cd09e1)) (q (w 0x279e29c87cf032a 0x235434c81770d01 0x285e50b81d694a3 0x295646a89290d2d) (w 0x1bbc3768a330cfd 0x5c1a9864e94df 0x131c3914a758026 0x29ee3f685d90526))) (q (q (w 0x225253ec3e91331 0x1e603880ad00f2 0x29f449f82a90b72 0x169c0d640ad87d2) (w 0xaa61ca83a508a6 0x176446a80ad0d19 0x18842da89630c2e 0xe4c2e740ad8996)) (q (w 0x22521c9c40714c2 0x285a041c1cf0106 0x67c3e744538b6e 0x16e63d9827d0b4f) (w 0x22540eb81470131 0x18843f084bb0662 0x157c03840998996 0x12dc44a8a0d06a2)))) (q (q (q (w 0x1f8430b85d90972 0x1c604184cb0c42 0x1fb4038818d0a71 0x1f8404184530c2e) (w 0x23a2038c4cb0c42 0x21e43b348e989a6 0x294437d48798ee2 0x283613e824d0dae)) (q (w 0x1b7a528c36711f1 0x181c3644a8388e6 0x102c0cf87a08d93 0x9f23d0c28114c2) (w 0x258c03c85611476 0x2a2644486210b6a 0x135c180844f0f41 0x18ac26383e909aa))) (q (q (w 0x17643f68a7b0d92 0x188430f85b50be6 0xd42546c4cb0c2e 0xca4544888911c6) (w 0x1aac356869b07d2 0x2a3434e86a70c86 0x2e43b181f7048e 0x190e5288371055e)) (q (w 0x192437d8a89127d 0x1b5c37b89030dfa 0x16d430b85d9126a 0x1bf254bc4cb0c42) (w 0x18842da8a9b82ee 0x11fc3d04aad8996 0x1c0437b84d509ae 0xfa43cc862b09fe))))) (q (q (q (q (w 0x185c3f68a7b155a 0x187c2f986210b6a 0xabc464847f8996 0x48c4444aad86e2) (w 0x48e34f86ad0f32 0x190e5288643155a 0x1e840ca82a70359 0x18842da828114c2)) (q (w 0x135c180861f0be6 0x131c0d6c4ff09aa 0x29ec36483e90c56 0x16d430b87ed0bb2) (w 0x124423a8a370c42 0x8bc27a84f10a4e 0x24d436b44c787a6 0x2732228ca4508a2))) (q (q (w 0x131c22846c9847e 0x185c3f6836d066a 0x114631087e10b6a 0x190c3d0c36d11f1) (w 0x1a3446a875c8c87 0x2a2433e49358dc6 0x10f43734a7b91aa 0x24fc1808a7b155b)) (q (w 0x185c2ec8a7514fa 0x22fc49a83e90996 0x22fe26586210b6a 0x1fb444181ad0c55) (w 0x6b614983e90c2e 0x1b9a441c22d146e 0x176453e8883015a 0x185c31085b5141a)))) (q (q (q (w 0x2b645f89350996 0xa0c4b1819f00e1 0x1a2c3a0864d0e42 0x24d41f480ad0dc2) (w 0x132c15786210b6a 0x5c1aa40ad86e2 0x2641a740178026 0x1e8405646e1854e)) (q (w 0x2b63218a510172 0x2b434e87a10bcd 0x271a056ca510c86 0xdc4157847f049a) (w 0x16d450646438f42 0x1e0a441c4cb0c42 0x283635c89c7887a 0x98c35740ad815a))) (q (q (w 0x5dc37f87630d96 0x1dec44486210b6a 0x20c22985b884c7 0x16d43f082630d1e) (w 0x194435788890c42 0x1b943bd87470e4a 0x28dc54640ad815a 0x2a5c5224263845e)) (q (w 0x11441b882af04c6 0x222430b87ed0172 0x240c49f86fa84c7 0x1d8c23f824d0dfa) (w 0x185c2ec8371055e 0x2cc263864288a3 0x29c1318451015a 0x98e44480ad0166)))))) (q (q (q (q (q (w 0x1ff430b85d9127d 0x48c1f4822f1112 0x2cc05382630d5a 0x48e50680ad0162) (w 0x98e05c87a1117d 0xc04345896300e1 0xfa41aa893f0526 0x16d430b85d9126a)) (q (w 0x15402b88890c42 0xfa4116885f002e 0x17643d089351106 0x29c05c88890c2e) (w 0x2cc09182630162 0x26fa038caad015a 0x22243528617054e 0x1ab42f383e906da))) (q (q (w 0x29c03886b10d3a 0x283409180ad0166 0x10f438c407191e2 0x1c603880ad8d42) (w 0x21e454487630da5 0x2e449487551262 0x176453a83350fda 0x48e4e384cb0c2e)) (q (w 0x120c2e7855f00f1 0x25cc1d2839506a2 0xb5c1f4809912c6 0x1d743a08721099a) (w 0x1fb42ec87610ece 0x1ef431085b50c2e 0x1b8204cc4cb0c32 0xfa41a7426387d2)))) (q (q (q (w 0xa4e14982950e46 0x39c05c87a10131 0x2660388a510246 0x26432783e9002d) (w 0x294426586170bb2 0x158403c4099938e 0xa9c2418355136e 0x1ab435283e912e6)) (q (w 0x24a4355836306da 0x1a8c35b8963099a 0x26435c86b10d4e 0x17643f685b50f7a) (w 0x132c30b86210c32 0x1a7203cc0710172 0x1e603c86e7087a 0x2663458a330ecd))) (q (q (w 0x29bc5068a550f42 0x1e6478807100f2 0xdb438a82630e19 0x1764494871306c6) (w 0x1c7451984cb0c2e 0x1c7c35087170e32 0x1e436c870b0c96 0x1b32038c0b900e2)) (q (w 0xd9c22540798ec6 0x21d43e8412380e2 0x98e2d687ed0f36 0x2a521b3c33506e1) (w 0x16aa013c90d004e 0x28dc0cc827b04c6 0x20241f480270da2 0x98e3f28704804f))))) (q (q (q (q (w 0xd9c4048817004e 0x9e0918071066a 0x203c117889706e1 0x48c013876f04c6) (w 0x1eac3ca402780e2 0x50410a41238f36 0xfa440441418e76 0x9f420382470282)) (q (w 0x1c1409185ad0bde 0x1a541d1809510ae 0x1b4411688fa8283 0xfa418a436789be) (w 0xc541b38262862b 0x1cec1b1876f07d2 0x1d4439586570eca 0x9c0a08695101e))) (q (q (w 0x1e3403886b500e2 0xcb4462402780e2 0x14e40a385b7146a 0x258c50380751172) (w 0x16d42e985f3090e 0x18c4316862f0fda 0x202416b873b0c4e 0x1e2c26681cb0742)) (q (w 0x1cac32b877f0d6a 0x10fc39d40758ea2 0x203c3bf86b50283 0x1c4013878d00ea) (w 0xc8a013c0710dd6 0x9c3bb407585f2 0x9e038871b00e2 0x25da038c1fb1411)))) (q (q (q (w 0x1c454d80b38166 0x1c626586210b6a 0x8ec114852d1489 0x16d4038834b148e) (w 0x132c30b86210fda 0x51e059876e80e3 0x1c40a3880703c9 0x1dc2038c02703f6)) (q (w 0x51c01389290166 0x1e020a3c071004e 0x185c3f68a29035a 0x29f449f80a704d2) (w 0x7ec44486170bb2 0x72c3c541ad87d2 0x9c0388147035a 0x1e8421e876080e3))) (q (q (w 0x2ce0598026828f 0x51c3bf880f0281 0x8a434f407180e2 0x1f43f681e30f32) (w 0xca4203898d0bda 0xe8c05986ad07d2 0x1c4013809b0cf6 0x1adc05988fe804f)) (q (w 0x9e0388335004e 0x1c401387a10d55 0x1dda013c0710d6a 0x9e01386af11de) (w 0x9e013871b015a 0x1e0c35c843d0f19 0x132a013c02700e3 0x1c0426c824d12ce))))))) (q (q (q (q (q (q (w 0x120c30e40ad8efe 0x57a059c4fb090e 0x51e0158141835e 0x24fc0afc8e30995) (w 0x78e4948770835b 0x18842da826904f9 0x98e10084cb03f7 0x278c27c84830b89)) (q (w 0x193c34689950a7a 0x1882134ca610bc6 0xd4437e4315907a 0x1bf2191c4b709b2) (w 0x13f412686f51382 0x185c2ec87ed0646 0x1cca191c0ad0996 0xfa41b1c76b0876))) (q (q (w 0x93c13443238646 0x1ccc502896304fa 0x102c5308a3e84d3 0x121c12884830f66) (w 0xcbc18084fd09f2 0x5c1a88355096e 0x16d42f9829304d2 0x188430f85d90fda)) (q (w 0x14c2134c4cb0c2e 0x12ec3e788950126 0x17cc1a8827d140a 0x188430f85d90b6a) (w 0x1a4404184cb0c2e 0x1c9c3a487370ed6 0x20e13486e70ca6 0xe542418a051005)))) (q (q (q (w 0x27f42438963074a 0x193c39984cd11d6 0x13e2049c7450ee2 0xd441aa84b70852) (w 0x18842da87ed0126 0x1764149861f0be6 0xaa2049c4cb0c2e 0x27f443e8963031a)) (q (w 0x1d243c084cd11d6 0x1ef414980930ca6 0x18642ec87ed0b6a 0x24e26586170c42) (w 0x6362da89db04f9 0x17641a784b713d1 0x1c64217871a84d3 0x9a63f682688553))) (q (q (w 0x1543c788dd0ee9 0x9ac123826d0d96 0x9b6100885103da 0x55a1a7c43b0e69) (w 0x31c0ae4157834e 0x9e0138201104a 0x24ca063c81502ed 0x67c29c41a787ce)) (q (w 0xdb6031840a86cf 0x258c24188030506 0x16d42f9848713fa 0x187c1d283950fda) (w 0x58447586170c42 0x1aea1b8c4cd07d2 0x10a627884f51396 0x1b4221fc4330d69))))) (q (q (q (q (w 0x10f435b44518ec6 0x131e0cc86bc88ff 0x169e13e85a70505 0x114e22981cf139d) (w 0x89436945a78b4e 0x179e0cf87b28b73 0x1e022f6c1610ed5 0x181a321c7611252)) (q (w 0x169a350c1431076 0x1dfa2d3c5b50fc2 0x42c1a846a5928a 0x1b6619282c48d57) (w 0x1fb43cd887503ad 0x1b8613e85ab0b5a 0x9a62ec8a4b04d1 0x1bf4386c3151111))) (q (q (w 0x63431047158ede 0x7ea0c6c76f1112 0xfa40418161014e 0x1c8e552877e8e3f) (w 0x264238fc2010e3e 0x7bc123836307d2 0x9409280cb014e 0xf5c11780db00aa)) (q (w 0xa9c13443638402 0xfa43cc80ad0dea 0x17643f683630e2a 0x1c8c10088890c2e) (w 0x9a621786e6815b 0x22bc05643638dd6 0x2b64a580270556 0x22bc056871f0319)))) (q (q (q (w 0x2b64a580270556 0x1fec12e82ad04c9 0x6364a580ad004e 0x9f212ec7fb1295) (w 0x2c40a042658fd6 0x18842da82648283 0x996100842f0bda 0xf5c02a86d91551)) (q (w 0x22e40a7852e8bdb 0x3a40c2806303ba 0x21dc198840b01a2 0x12f42f9827f041a) (w 0x18ec2da87e10b2e 0x1e64402863d0c6e 0x272426c824d039a 0x195c39587510bda))) (q (q (w 0x8b41de40e987d2 0x2c407441dd8da2 0x1dfc3b78695104a 0x63412e82ad04ca) (w 0x252c10080ad0056 0x1cea056c363004e 0x2b415440e9933a 0x6360f1875c815b)) (q (w 0x21e41aa830106e1 0xa4c00b8825014e 0x190c44486170bb2 0x1e420c6c18d07d2) (w 0x1541eb8323028e 0x27410080cd024a 0x78e41280b1014e 0xac02a83d70645)))))) (q (q (q (q (q (w 0x29c05881e3004a 0x804013818d104a 0x636056825d1296 0x78e3b88a330d19) (w 0x1bb20fdc1fb1111 0x7ea132c67f11a2 0x125c45a41fb8402 0x1ecc2058a6100ae)) (q (w 0x25cc03e80cd027a 0x12ec25b830103b2 0x20c1a88355055e 0x8040fd80a70162) (w 0x17cc31087e10fda 0x1ed412782510c3e 0x222430b85d9002e 0x5e0f183e904ca))) (q (q (w 0xac13180a70125 0x6340f183e9002e 0x2b44a5802704ba 0xa9c0a3873a802f) (w 0x173443e83551456 0x1e6431b863b0f7a 0x49402a83d70e0a 0x2c405383e90402)) (q (w 0x28a2041c78b104a 0xa9c12383550bba 0x334015873b025e 0x2741f482010106) (w 0x209405381cb0eca 0x234434a40838f16 0x1fec3b783e90106 0x9c00b878b0efe)))) (q (q (q (w 0x5e15480ad1296 0x1f43e4826d0dfd 0x20e01582010192 0x2c40a3842d0ee9) (w 0x1f8421d87350106 0x9c44486210b6a 0x1ddc38b894b0402 0x5e00b86e50ee6)) (q (w 0x2092041c34f0ee5 0x5044bb40938282 0x10bc3b5409d8402 0x10ec3c240ad8ede) (w 0x18e439c40c9886e 0x1e02064c0c90e62 0xe8c1d086910136 0xca414c8313080a))) (q (q (w 0x3243b087370efa 0x5c04e80ad07d2 0x252c10082ab115e 0x20c3bb409b804e) (w 0x11043be40838136 0xb0a04ec77f0137 0x9c4a587fb055a 0x252c100809f0106)) (q (w 0x3140f44027802e 0x9c00b820103e6 0x9e03880179296 0x1eca038c14d03bd) (w 0x20c40134083833a 0x1cfc21d8782813f 0x1e34013809f0056 0x10bc3c14017802e))))) (q (q (q (q (w 0x23e422540278f1a 0x2b63e282d6813f 0x235a062c0610819 0x8fc35d40c9865a) (w 0xbe43a140cd847a 0x8fc311412589e2 0x18444ca84fa827b 0x51e1d480ac8283)) (q (w 0x13fa0c6c7b51111 0x10320f1c3050606 0x97614081fb80c6 0x101a064c0850191) (w 0x2154375426387da 0x109a101c2030d2a 0x9b631682658bee 0x22e429c89d1142d))) (q (q (w 0xa0c229836684ff 0x362149c5b50fc2 0x29cc31f42a98ae2 0x2892161c0130c9a) (w 0x2294334431389be 0xa5614a82910e42 0x114191c9211389 0x14bc2a4855f0046)) (q (w 0x73c52e88a5053a 0x66c3d943318976 0xd3e26587b50f9e 0xd3a1a8c3130cc1) (w 0x73c04b83510a62 0x18843f081d703be 0x132c33583150cca 0x5341a8434f802e)))) (q (q (q (w 0x5c18a8665069e 0x554198434f8996 0x183c4468a730f66 0x18842a287e1118e) (w 0x187c2f986190f56 0xd3c32e43518996 0xd3e00b88d506a2 0xdb42af89210181)) (q (w 0x2343e7852f00be 0x75c0ef89b5039e 0x53418986c686c7 0x17c00389b08627) (w 0x1a2c04483678186 0x93c37d83630626 0x1d0413e83150f66 0xa544b1834f0cda))) (q (q (w 0x15143d585f30586 0x186430f85b50fc2 0xb0e00b84cb0c42 0x1ecc061805f0f9d) (w 0x229400785df04fa 0x1eac44a81df0976 0x18642da87e10a8a 0x1d7c04884cb0c42)) (q (w 0x19bc3a387250ca2 0x322161c0170586 0x158405780c9839e 0x2f4203899f07d2) (w 0x17bc4b1827d0506 0x195c09185ad0ace 0x19d43bb87650122 0x2292189c0170586)))))))) (q (q (q (q (q (q (q (w 0x8bc4e6434f853a 0xf5e05388c886e3 0x22742d780bd04fa 0x2440ef859b0a82) (w 0x5341b886d0880b 0xe441d18695080a 0x1d9448987050626 0x5c16186750eee)) (q (w 0x19d449486768587 0x19641a8878a8627 0xd4618989870e5a 0x77c452842510f9) (w 0x18643f087ab0f7a 0x225426584bb0c42 0x19bc3bb87790122 0xd46161801706a2))) (q (q (w 0x116c0b881b90d8d 0x258c13e887d06c6 0x15143de85f30df6 0xc540c885b50fc2) (w 0x26431086190c3e 0x1d943b388890f66 0x1d7c32687210e82 0x5c16183510cda)) (q (w 0x6e609582d88133 0x242a161c3ed0c21 0x265c140814107da 0xc562c481a48283) (w 0xd463078a151119 0x4921b1c14d1441 0xe6449d4125845e 0xdc63cd8a1b03b2)))) (q (q (q (w 0x15ea00dc01b0185 0x2b2202c90d037a 0x52444640ad875e 0x10ee0a6888c885b) (w 0xeac241814f06e1 0x16b43f68a1b09f6 0xdc2225c4cd0b56 0x1d4a24bc7bd1386)) (q (w 0x2430144ff9386 0x22941f688c7017a 0x12ec0e788750c56 0x15143d581db0972) (w 0x188430c87ed0fc2 0x1c2c38d84cb0c2e 0x13f20edc0910c96 0x1c4a161c4fb0586))) (q (q (w 0x5c333871703b6 0xcc406141db8132 0x152c2e54331817a 0x24b415b83190046) (w 0xd0420680c300c2 0x22540a483308a93 0x187c2a287ab0be6 0x1c6c26586210c32)) (q (w 0x199c048864b0e16 0x5c38b81db0e26 0x1f8444641db8132 0x199c38d84cb0c42) (w 0xcc600b80990e26 0x16722a5c4cb0e35 0x293c341457b8122 0x91c333857b0746))))) (q (q (q (q (w 0x1c4c00b854b03b6 0x2f22bdc0990e2e 0x157c45c80c30646 0x9540a789370a5e) (w 0x15ec37884d904a6 0x186430f85450be6 0x1c2c387854b0c42 0x1c4c33380910c96)) (q (w 0x76c00b80990e2e 0x261c38e41db8662 0x76c00b87170cce 0x19d20edc0990e26) (w 0x2822129c01711fa 0x11cc279425583f2 0x246c05e432387aa 0x151436d86470663))) (q (q (w 0x22e42b080af0c42 0xa0412e819513ce 0x18842da86dd0c8e 0x17cc20383e904c6) (w 0x85436b41958c3e 0x65412ec247049a 0x132c30c87ab0c26 0xf560cc8428832b)) (q (w 0xe441ea825d0501 0x132c31085b5032a 0x76c37282530dd6 0x98c52f89e6832b) (w 0x185452680bd0c26 0x1b74323808b0746 0x1eac31085450b6a 0x132c30f85f30c32)))) (q (q (q (w 0x10a629680cc87ab 0x16d41ea867f032a 0x1b9437584cb0c42 0x1baa0cac25303b6) (w 0xf560ed825d031a 0x50614081a30281 0x30405e80050911 0xc5c3e78561015e)) (q (w 0x1034309844d07d2 0x18643d58545080e 0x16d44cb861f0be6 0x1612888890c42) (w 0x3bc0ce800d0a91 0x1aec04583a31032 0x1b5c117822d0cfe 0xf540c687b3049a))) (q (q (w 0x15142be87ab0be6 0x222431086190c3e 0x94c0ed86e50dd6 0x227c2654195832a) (w 0x25621eac6570022 0x171c2e7804d09aa 0x992226c3190b92 0x2412132c2dd05c2)) (q (w 0x9f42d7861b1112 0x13541c985c88a5f 0x178c20584fd0632 0x5940c5861c8a97) (w 0x33c26c820f09f6 0x1b44513838f0e0a 0xf8c27a89cd0b76 0x59639584910a96)))))) (q (q (q (q (q (w 0x62e297818d0d69 0x62a059c0b30efd 0x11320c5c19510ce 0xcc2107c2b70586) (w 0x1f3c45c8561015e 0x18842a2824f04a2 0x18643d58613129e 0x17cc20383e90bc6)) (q (w 0x1eca15bc4cb0c3e 0x17cc20682b700c6 0x3b215bc4cb0c3e 0x2722198c2830f86) (w 0x11361268247042a 0x62a0f3c1f903cd 0x219c35a418b889a 0x24b4148820e889b))) (q (q (w 0x78c06183411186 0x1fb43d585690022 0x69c2d585ad0b5e 0x1eac46141e3881a) (w 0xfb413188050bde 0xc5c4598280841f 0x31406142638346 0x16bc2d985690be6)) (q (w 0x18540cf889a818b 0x17cc10781e287db 0x9f406281e38b66 0x1a543868680841f) (w 0x1b4415b818c8a5f 0x22c107454b87aa 0x7e43f4455f8746 0x6642a2869f017a)))) (q (q (q (w 0x8c426587b30c42 0x152c2af8247049a 0x14bc1d1808b0476 0x62c129823d0452) (w 0x9341074253832a 0x230a107c3a30116 0x5dc37f43b5876a 0x18842da818b0452)) (q (w 0x94c0ca87771112 0x1bb449486ea8317 0xf9c4a882c2832b 0x201413187ed0f7a) (w 0x13341d085ab0b5a 0x684395878b0502 0x502129c3d5089e 0xf9c3f685b50be6))) (q (q (w 0x185c310861f08d2 0xe842658555100a 0x1ad435186a7099a 0x5061ea82530d6e) (w 0x11ec22d830f0949 0xe8427d84e1081a 0x22243c58785099a 0x1fb43de861b0be6)) (q (w 0x16ac2d685af0b66 0x1e2a0a0c14104fa 0x13343e04253831a 0x14940a0831284c7) (w 0x1e2a0a0c0170316 0x117418842c38892 0x2bc01083188623 0x1f3c29e85610b96))))) (q (q (q (q (w 0x72010c24f04a2 0xb841888021117a 0x184c4a781a7081a 0x1eac2f9891f0fce) (w 0x186430f87ed0a8a 0x132c2aa86170c42 0x13341278251048e 0x99446d401d8742)) (q (w 0x9b4270402188da 0x200c18c845f0532 0x13340d3840d0042 0x8629e85cb0742) (w 0x934161801d083d 0xadc3c5401d87aa 0x25c4010426587aa 0x1cac2d685ef12ae))) (q (q (w 0x9944b688270ea2 0x94400e808b0746 0x30200ec3d5049e 0x117c03085bf14be) (w 0x69c206802108da 0x1eac2f981cb0c26 0x188430c861f0a8a 0xe842658555000a)) (q (w 0x1ad435186a7099a 0x93c128801d0d6e 0x1ecc3c5401d87aa 0x1fe416b40218332) (w 0x860cc80210742 0x8435b89290d69 0x62c0a08313003a 0x1f40f3401d802e)))) (q (q (q (w 0x1863b186948043 0x98c12941418e0a 0x79e2bb8566834f 0x91c132c1f903dd) (w 0x62c0ca801d034e 0x23c00d401d83b6 0x4e0098a128037 0x720c5c8c10da5)) (q (w 0x7627b8277066a 0x18b42e984230681 0xe840f482d700fa 0x78c1404195803a) (w 0x1b420d3c3ed02aa 0x5c18941e380c2 0x9b626f84f704ee 0x184c0aa80130181))) (q (q (w 0x15142e989570506 0xb5c318862d0b6a 0x7e435a83a10396 0x93c1d088eb0ea2) (w 0x9b40ca801d04a2 0x23ac375419584c6 0xcd40ed81950742 0x1eca0cac27709ee)) (q (w 0x151406081cb82aa 0x1e2c3f484cb0c42 0x1af2131ca090cee 0x188441a85b50a5a) (w 0x98c38287070996 0x1ada131c24d048e 0xa66504826d84ca 0xa0c297816f1051))))))) (q (q (q (q (q (q (w 0x16d42be807d047a 0x18840f481e50d7a 0x1a7c38384cb14b2 0x91c13182990e0a) (w 0x28f433b41e5849a 0x30a131c277002e 0x132c31085450396 0x22c2ad86968397)) (q (w 0xa663c581cb00fa 0xade30f85f30bc5 0x91c1318a3d0531 0xa6627b801d032a) (w 0x1522161c1f90d6d 0x37c3544005800a 0x13d433d852708e6 0x141c883a309e2))) (q (q (w 0x1eac2f980c3000e 0x188430c861f0a8a 0x9dc35a86a70996 0x7e41ea801d09ee) (w 0x8a44f881eb00fa 0x91c13182990586 0x5c00e819503ca 0x1a02002c27709ee)) (q (w 0x1f404581eb0852 0x188434f85b50396 0x1c1438384cb03f2 0x9340f280050cca) (w 0x9dc19a81db002e 0x160ca801d09ee 0x8a4113855f0d2d 0x140c686748397)))) (q (q (q (w 0x79613b84f7002e 0x2224148892d0165 0x230c1a0840d080e 0x1fb43d585f10c3e) (w 0x15942b38569113a 0xfb41ea81a70186 0x22240b286948167 0x15a430d85f3114e)) (q (w 0x16bc2d985810fda 0x13c4293827d0b56 0xe8c1c883ed07aa 0x7ac03e80b3073e) (w 0x9dc27b819504a6 0x2ce00e800503ca 0x72c11e855f0a5d 0x140ca82530166))) (q (q (w 0x296436840b383ca 0x2cc22641658d6a 0x1c14107852e8167 0x63405981cb047a) (w 0x65400281e504a6 0x22c1d18330800b 0xcd40ed825c8167 0x69e00284f704ee)) (q (w 0x19fc0b7808b1051 0x8b411787b30d76 0x63412681a70dae 0x1bac26586210afa) (w 0x65400286ed0cc6 0xcd40ed8017003a 0x23bc002c4f704ee 0x1b9200ec0050eee))))) (q (q (q (q (w 0x9dc19a81db10ce 0x1400e86af09ee 0x18c42a28988831b 0x13341d7808b09ca) (w 0x89c0fc87790d1e 0x91c12686ff0452 0x64c27f41958d5e 0x186c2658776834f)) (q (w 0x740ca827d0b5e 0x76c37280170cde 0x63427b8277066a 0x8a42dc4005800a) (w 0xe1419680d8803b 0x6561cc84e4831b 0x4640e5c1af02b1 0x7961948a5683b7))) (q (q (w 0x24a0f5c2390405 0xee42dd40938056 0x1c1411484f109de 0x1dfa101c51d09b2) (w 0xac0ae420f8862 0x94e1e484ec82bb 0x29212ec5bb05ee 0x29a411e83350172)) (q (w 0x1a82052c1e90a3a 0x1efc3ec42638fd6 0x1ef44d583708533 0xc462b580bc85c3) (w 0x244280829b05c1 0x223214dc7db0756 0x1f844ab860f1272 0x286c31885ad0627)))) (q (q (q (w 0xcc604884cd09ca 0xcfc1c2c00f0bbd 0x18b43f085d30c1e 0x2441cc84e50c62) (w 0x16b42a882e0867f 0xcfc3a7439f8506 0x1d5a19fc0910732 0x1d8c34943e783ea)) (q (w 0xc4e2da831287db 0xc4604583110fb1 0x255c4b081d31171 0xeac4dd41d38b6a) (w 0x944198895712b6 0x1f8c2d7862d049e 0xcc60a4888d0a82 0x13ca20fc3cd10a5))) (q (q (w 0xb62214c3cd047e 0x13c417c845d8772 0x11e4279445f8452 0x125427d44698792) (w 0x189c31887ed0b6a 0x52270c56d092b 0x266c4d840158afe 0x20bc0a6867889ff)) (q (w 0x9343b187028a03 0x14be21c877e8a4b 0x135426b84b70769 0x11ac1d78974876b) (w 0x89c3688695033a 0x1bac3828867044a 0x4bc33844d7849a 0x91c26b812f886a)))))) (q (q (q (q (q (w 0x12543ec44d7922e 0x7ac3754495899a 0x27cc36841eb8d2a 0x7ae33a87c503d6) (w 0x15260ce889113e5 0x135c24a844103d5 0x269c3d941eb922e 0x18643de86450d82)) (q (w 0x23ac1cc89810996 0x185c3f6891f04a2 0x18643de895113e6 0x1aea24ac4cd0996) (w 0x125426bc67f0ec6 0x18643de89f312da 0x125648b8aa30996 0x1af42a5c1f91181))) (q (q (w 0x27cc24a86d70d02 0x25b426586190f7a 0x125648b824d1546 0x1bac368854b0d29) (w 0x12540568549122e 0x15260d18280815b 0x43608689231299 0x1f448b81f903d1)) (q (w 0x12042da8549021a 0x1ef44a884fb08fa 0x1fb448f849511b2 0x18643d584cd0c2e) (w 0x2b426586210a8a 0x185c3f6862503d6 0x133424a80ad0996 0x245c123812e815b)))) (q (q (q (w 0x3c1b8410d9546 0x2fc14a833d1356 0x1eac3de891f111a 0x18643f687e10a8a) (w 0x12ec1d586170c42 0x24444a87db0996 0xcd4551810d0172 0x133427080ad099a)) (q (w 0x149441786ce815b 0x132c34986190f7a 0x232c056878512da 0x1e02056c0ad0f0a) (w 0x2b43c3878b086a 0x43604580bc815b 0x4be50b838503b1 0x804107815d0e75))) (q (q (w 0xf2422e415d8d6a 0x83e21a86e683d7 0x93c0a486a304fd 0x2543f081df04a2) (w 0xa560e781d88293 0x11045514085810a 0x10d629786b486e3 0x27a23ec475141d)) (q (w 0x8940bd409f82a6 0x120601486d882f7 0x1aa0f2c4c903c9 0x29c4092406b847e) (w 0x125628e8a68824b 0x117a264c0011129 0x130c3d9445f8a3a 0x149600088ca89c3))))) (q (q (q (w 0x4ba1c9c5e30725 0x13341da412f8522 0x8bc116867c8523 0x3ac067821a876b) (w 0x86e11480330f52 0x95612682550e09 0x1dfc31a8a090e09 0x152e1b282aa8a93)) (q (w 0x16ac3f681f90a91 0x2964368819d0502 0x95622286b504aa 0x7c2140c229146d) (w 0x1116053824703f2 0x152612688650d01 0x155637588cf0d69 0x3bc2adc39b01b1))) (q (q (w 0x15c43e7803301d6 0x944042808b06a2 0x157e25c891e8067 0x159608280770025) (w 0x15ae015836f1021 0x15d22b8c3bb05ed 0x16ec3d2457585d2 0x1c8a2bdc9930a3a)) (w 0x19d421f82010126 0x2bfc3710f0a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,974901),(2,1008876143438897217),(8,18790686727),(9,25994783020972103023345680),(10,218256145448999),(11,1144037463540572278),(13,1261054627659587589),(14,851283146057941036),(16,103366241099797),(17,9740205152083120300036),(19,2080894),(25,230498905270809719188605846238921938650452162144051206),(27,1839088195010028960161074107965155197638063948340117241860),(32,108312365498509),(38,14351918195407746891782),(42,11678236816),(48,102815948013596),(50,4462669911486872426976348044763281),(52,8855301947675788017833),(53,139101979648157),(56,169328347815956),(58,1153060607660359837),(60,102814874124332),(65,545000433681702957),(66,169330495365139),(67,1261030437598470149),(73,1085478023464296601),(76,628941247625155847090751414325),(77,16107118694),(78,1966182),(79,1638441),(82,626470505960897795521323376665),(86,9298239946887090839617),(87,1252047977422446610),(89,29319587364907654114918425),(95,153933305774087),(98,11843246595064599838737),(99,571992890763812900),(100,50583239565331),(102,1139514620110077996),(105,386576056485764176822923853649611845582852),(109,103366643671197),(110,999920078253449373),(116,12987408613795280199774),(121,6936768500367501779093),(125,8154023897059201384501),(128,544759510679549847462653173900),(129,8117409660680814141588),(134,1261054626854281238),(137,117658147291287),(138,105015843979419),(140,1507487),(143,123706736386205),(145,1878051627853062164),(146,1153060605378404436),(147,106114550341789),(149,1139543210634739869),(151,119997251101878863966404614),(157,1008911880453062808),(158,9445872508950931677341),(160,95115809341468),(163,4686035998006323953693),(164,589396975871053394998788301478888871165958),(168,106114617516168),(171,828757450534666376),(173,96218878648456),(174,10268639272),(175,23019331702),(176,25233924183),(178,1139510219580473384),(179,65798611401359282513404559324264660998),(187,175930383802427),(189,1062952328544780461),(190,8892253984817520418956),(192,8707786544080424902813),(196,277332120513269112250800029745),(197,9297987774997389606956),(198,10404346509174138716187),(199,1153061708447334591),(202,1711436586065551445),(211,517249968732870609721648218416342255255558),(212,1148557009174143198),(214,4464643542276626882582),(215,132503030800542),(216,132504104607902),(217,4612235508165166907412),(220,1139543211507155101),(221,563016479579480093),(226,10469974044),(227,1080969475564863656),(228,1148535565274251415),(229,132503500562590),(232,8052894075869057124839230208524292),(233,589390162583687403079327636014438803456006),(237,16174743721),(238,9445872493555553861676),(241,102812390621212),(242,12618036868861838139465),(243,2335001),(245,16980386013),(250,986392784616775837),(253,1585320401322778641),(257,76473450434678253788553336),(263,98964167598132),(267,1139515171880018074),(268,132503030833310),(269,85843068087412607577989137),(270,17114292378),(271,1860053724232826930),(280,9334903781140932263999),(297,1153060608667295949),(298,9334867722656629530689),(300,9445602263834016809120),(301,106115691405456),(302,9445872508951267590264),(303,77380144799411771899830473),(304,12953575568),(305,6788694582240972447764),(306,12752167081),(307,17114300603),(308,12080586804),(309,102815948415129),(310,1135011571849723944),(319,6247175296520074595593909734342662),(320,139100771754047),(325,14429962393),(328,6896333739189557541592742880313364),(329,71946047463235388637012618972120719366),(330,169328347611155),(332,1445724208050642973),(333,69288544861289337764097563979617083398),(337,140754468634821),(340,14610226662232278917138),(341,1638599),(342,1753287),(347,25300836431),(348,140199075192976),(353,1135008823070654504),(360,14942340130748496445506),(361,77380661380305079072645321),(363,208915733127260),(364,1786060),(368,567611759503682254963597924585465068961796),(369,1531270608053706772),(375,1139543211976917165),(377,9445872497405791477960),(379,14631403640),(380,140754468577468),(382,71334740861516989100040349),(387,633902377437140877206304964765),(388,2535571103424878000931331295461380),(389,1008928926708973726),(390,16108085422),(392,4612235504313117646870),(393,589390162725696459164242057494185073909766),(394,2271823009066154195719340926566406),(396,12396716465226405969936),(401,9445872508949925167261),(408,21104029944759379108411043335368810502),(409,14647120165776485146642),(415,8052426134535129691885644275720198),(423,12544168821174355304453),(424,983017481616946023962465476614),(425,12618104419007823659030),(427,1148536114828918928),(429,311989604766107510881617313798),(433,2398315446753791549465),(435,3434695889785979144048805567415963417177128966),(438,1585320401456996369),(440,113),(450,119988433544700833395154950),(451,124834135071054884078067732),(457,118789948762400101063368770),(463,1393950396662641881882119462975989572933156870),(467,1585329197751574557),(473,2150173130585465956269840052797468),(474,1139514622123278364),(478,1153060607123488888),(479,9445881507353019793528),(481,9445746392767196111008),(487,139103053717624),(490,7919050759),(491,516119),(493,36876591299175193877299220),(495,1148550411231879358),(496,1153061707440677054),(498,2150175607069896720337866078683142),(499,76169853763091007347597436),(502,1080966726516867100),(503,12913288357382577635358),(511,13503521126143666995246),(512,1144037465621446814),(514,1085497265119142045),(527,1153060607928787101),(532,9445872506202488152221),(534,1387155418031398937),(538,11275272305),(541,1387155418031431705),(543,11275272295),(546,99517144227863),(549,29322792866432138153736636274582676391440756670470),(550,103366240698408),(552,102814874271788),(553,119997251088368065889673222),(556,15790962426730303545386),(558,139103322218700),(559,1139543211976908981),(564,9445872500153832145069),(574,1085497816955330684),(575,1134999473396588647),(576,8892303531561723437201),(579,14093884496543895527471),(580,193140408490553001469529890820),(582,9445818454760153022640),(583,17047609518),(586,1139543211976917112),(587,567611758935757454295969254151111464501252),(602,139652339007607),(606,1878068122742308914),(611,6862963450293881544745),(612,66524010659860),(619,842272089854803996),(622,215425143324316050159313223684),(624,66526292484144),(639,3568538478417873930671455522000424292650631172),(640,572025875709927444),(650,1711436585864274005),(652,9408924951217289167008),(653,1153061708313092311),(658,66524816064565),(661,1751936540138848260),(662,175926222889001),(663,8053989417),(664,1787965337157812228),(665,193138595101778536932424335364),(666,1805979735667294212),(667,14794766178158820032578),(668,14610172612439680614406),(669,1842008532686258180),(670,15089787958356128956422),(671,20737171504),(672,3449141),(673,3514653),(674,3547417),(676,626453881607497032198814949404),(677,123709622509767),(679,3219725),(680,292763116058648581),(681,14757800630218742456338),(682,6641602578038376636436),(683,15385134057108693409834),(684,14794640053176776130566),(685,698226292818468232975050039314),(686,311984466277949301900057903110),(687,1720444884563386419),(688,3252503),(689,17114292374),(690,3173191286739557343248),(692,3449113),(693,8892344063958369771673),(694,208915598884977),(695,3219739),(696,1013431425884725368),(698,28683330126454646216349121162268064532652305383442),(699,3416349),(701,76473450434697501013606520),(702,3547421),(703,8053907480),(704,3383611),(706,1753207),(707,3416365),(710,169882936098861),(711,193528878342238),(712,124826092376219787238793261),(714,1878069770264944708),(719,563017031751745644),(720,1387155418434150425),(723,8782597818727640525625098340900870),(724,119697676230353639839383581),(730,3547457),(731,119988322805682997972582406),(733,1139543212782469240),(734,119997251088368065889599494),(735,14610298737421724516418),(736,229256563998833),(737,3481969),(738,15053020595190753755202),(743,14499618272979467206722),(744,1153061707172241598),(745,3449173),(746,3514709),(748,3383639),(751,14647012061241271173124),(752,12949965645805820968966),(753,23623114831),(755,545000430460280849),(756,29058670654),(761,3514721),(762,9408924974859540627601),(763,3449189),(764,3481957),(765,3449191),(766,20771479616322655426023469252228661254),(767,77077913344507014825640081),(768,10478313637148706947092),(769,25994340227052891329839108),(771,1441187619047579689),(774,262463237301822896465588043780),(775,1387155418031472665),(777,1531274456545304595),(778,1261030437329993745),(781,3449209),(788,25569468534),(793,123314344747336099095494722),(794,14093884491596093177915),(815,1148548761964437694),(825,72543814273084859612110960),(828,209460522156052),(836,9335065932722917834780),(850,1376358),(853,103367511432038389123637279),(863,12544222866021097381913),(865,425883413369146834369548369936),(866,2810137),(868,76776124606957525323325597),(879,119860459110452),(880,4685896368825488023588),(892,119860459159610),(904,11275280486),(913,1638520),(933,16980353181),(939,138553096503420),(941,139652608131198),(945,12550774941),(967,1441214007528112173),(968,1966201),(969,1148557009375428796),(971,35666780058375667285409812),(973,3416373),(974,3088693),(975,1139532766214004890),(977,9445818464106471301265),(978,1153060608667295957),(979,262470492037476332790507159556),(980,12617949205),(981,3416405),(982,9408699769036628918428),(983,169328750534692),(984,169881794805796),(985,66528372858928),(987,8191345281054069211292),(988,828759099802067089),(989,77380144799411771899379857),(990,3416445),(992,4612235510913945837630),(994,25569009726),(995,15101305045),(996,169328750534676),(997,3121461),(998,169328347856941),(999,119688341966159519812812806),(1001,1585335794821480477),(1002,292763115857453076),(1003,123706736386201),(1004,1711436586065502237),(1005,563000536660877337),(1006,4612068869477637496854),(1007,238718269719232532),(1008,3547445),(1009,20737171518),(1010,572010484829003835),(1013,1507391),(1014,3383679),(1015,1585320401457291293),(1016,27917819952),(1017,1711437685778554909),(1018,1139529467276206237),(1019,176478126587984),(1020,25569009712),(1023,1013428677709832349),(1024,117659892261016),(1025,2150158270771006118235229424582662),(1029,8892235973168326844569),(1030,77380144799410671918325920),(1033,3088725),(1034,176475576115236),(1037,1531271707766587412),(1038,10478313637148706897932),(1039,106114751733918),(1040,106114617516182),(1041,292768064599400468),(1043,1878069770600488980),(1045,208915598639163),(1046,208915598884909),(1047,208915733127213),(1049,292763116058738708),(1051,5192853998051396058752934149816464),(1052,9445872508950126370985),(1053,176475173322772),(1055,3136315816840481939461),(1056,77380144799410671112683673),(1057,77380587593328782958895257),(1058,1139529467276009620),(1059,1585320401255923739),(1060,9445881507352079695958),(1061,117110337872029),(1062,1153060607593193629),(1063,1153060607928795293),(1067,571992890763812884),(1068,1153061707440644286),(1069,1148557008301646014),(1070,1261042532360593428),(1071,12617998511),(1072,292766414929264660),(1073,855786745685713050),(1074,139100369002653),(1075,12617949353),(1076,841866934455938174616395415577),(1077,208915598639155),(1078,139100368904340),(1079,37783433354950489835978772),(1080,9445881516149381128361),(1081,98964099899429),(1085,169882936098924),(1086,208915733127276),(1087,9408911454712460968123),(1088,240189082819596848264240037894),(1090,72846082657525256311808153),(1091,1013430327178879174),(1092,25233973369),(1093,77379554481081765521449168),(1094,1387155418031357977),(1095,563017030878896176),(1097,4612235516959917588528),(1100,1387141124380270633),(1102,3514649),(1104,13422764145),(1105,77379554481074067932971161),(1107,1261048030589820948),(1108,175929444278317),(1109,12544222866020493402137),(1110,1531271707766628372),(1112,1585329197751697481),(1114,2271830445472209030955562512285702),(1115,238710573406298120),(1116,14462598659850004201478),(1117,27917819966),(1118,1556503),(1121,1531291499445788692),(1123,1261054628464893960),(1125,66528372858942),(1126,238718269719216136),(1129,1711436584387567645),(1131,3394583760614417907732),(1132,14093884498194169839678),(1134,1085478023464296593),(1135,7140101492197314670285135609536532),(1136,107602367876001071614492708),(1138,563016480049242132),(1139,66526023950356),(1140,4612231018859996028987),(1141,69827377963100),(1142,76472417250345603289710636),(1144,123156577591392),(1145,123153423458400),(1146,17114341560),(1147,17114325136),(1148,13423149177),(1152,1531274456680013844),(1155,995415926924345531),(1156,153941761531924),(1158,102815948316816),(1159,12953452713),(1160,12349513749),(1162,9445818464106203160752),(1164,1376376),(1166,1860053724232704050),(1167,1720444884832141391),(1170,175926223003679),(1171,186922681524244),(1173,18858123326),(1175,1157565308946219104),(1182,77380144799411771899715744),(1184,77380144799411771899748512),(1185,138546787590263),(1187,178283314408939000453610389508),(1188,545000433681702929),(1189,168),(1190,3791507817615253956627998588333557120564887568),(1191,186923151433795),(1193,8264992624863697272860),(1194,8855288435223476666396),(1195,175926222856209),(1197,25502392427),(1198,98964167647284),(1199,51176860029094264734161205663828672518),(1200,1441221704109383721),(1202,1711436583582261277),(1204,17114194070),(1205,170159296078386367733228142054230097788934),(1206,572025880273657885),(1207,10478164997470417035284),(1208,175929444278313),(1210,563009333223759920),(1212,1387141124380139545),(1213,77380144799408472895103136),(1214,12544321951810170626073),(1215,3166831055063889969479783024663517798005260292),(1217,3136239260595223175193),(1218,176480005865580),(1219,563003285439946777),(1221,29058670640),(1223,140754603081823),(1225,1139531116745236628),(1227,1441221707330756655),(1228,12618104422856248696902),(1229,175929444278289),(1230,1585329197751713865),(1231,119696643086575925438324742),(1232,229251731456020),(1233,12483174458),(1234,563017030140936284),(1235,517249969199395741771411336494911381028870),(1236,171521090038356221333438534353362356461574),(1237,208915598811243),(1238,262470492037476334439774601220),(1239,21103644591356310488466182758950109190),(1240,51176860029092451087105306344711831556),(1241,69288544883575885248661720469967413254),(1242,119997251088368065554096134),(1243,980563363679120083354257047618),(1244,208915598630941),(1246,1585335794821480533),(1249,208915598762029),(1252,1523770),(1254,76776124606957525323448493),(1257,16108085393),(1258,7969754636151153696904),(1259,2555776747748960694684870256959494),(1260,176479736864788),(1261,11342651455),(1262,14020912673431214268436),(1263,1711537191580508205),(1264,4612231007312170688537),(1265,1585336894333083677),(1266,11806762986712758329385),(1269,1878051627987542036),(1270,7896071249241727221809),(1271,17114292408),(1272,1139515171880214682),(1274,17114267823),(1275,99517144957015),(1276,1153061708447334574),(1277,9445877012549753766062),(1279,999920078253678749),(1280,119697676230361337695944770),(1281,132503500595369),(1285,169882935984220),(1288,9445881516151260184751),(1292,14020912673430140526612),(1293,1878069770264682516),(1294,1157494381520748640),(1295,208915598860396),(1296,2398315446753187569689),(1297,13422764134),(1301,138554572210285),(1302,176480140107884),(1303,98962891939877),(1304,28253823094),(1307,12617998399),(1308,1148541614467752134),(1309,980545229865414659285600018438),(1310,139100973129909),(1312,9445872506202488266909),(1313,21542936694),(1316,1724197954905493764576297409970182),(1321,1711436585461579853),(1324,139100369035433),(1325,1139540462862295213),(1327,1787976333079535634),(1328,193520556818509),(1329,995363695423553564),(1330,7084405507200990249110),(1331,139103322218616),(1333,8523808887),(1334,121510330343544),(1336,1153060607123480733),(1338,1540348728224423943),(1339,1153060607123366045),(1340,1153061708447359191),(1343,419240837358350120222673560304725935570948),(1344,169882936098929),(1345,9335137999113988505652),(1346,1148550412170936464),(1347,1153061708514386064),(1349,7527127369369341108344),(1351,14362288247),(1352,153941761531912),(1353,7707625171273272624082225777917956),(1356,9408852904619306582102),(1358,123709890928760),(1359,1157565307067269232),(1360,77379554490086765215948960),(1362,13422755943),(1363,14020660535075141533816),(1365,1966200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2097872,get4 s2097872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2097872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa214c4750851 0x804049457f8afe 0x48609089d48127 0xbf618e847705f9) (w 0x11962328a2d12e1 0x9f22c4c0b91001 0x26ba2cbc0891076 0x169c0cf86311372)) (q (w 0x73c184419f9442 0x76443e895b1372 0x16b42cec79b0f7a 0x169e0a7808904fa) (w 0xc522dcc477095d 0x53c2ce45c786da 0x14e43f089b48b3b 0x1736417819b0c62))) (q (q (w 0x1776128824f1361 0x7d41f3847d0301 0x16dc03f85bc8303 0x255c3e783e7936a) (w 0x269223ec5b50fc2 0x1fc2ba45b78742 0x21f441581090706 0x1ef410688d90f92)) (q (w 0x16b42c087ed0f36 0x93400084cd0b56 0x22442b4109839a 0x16ac48e81088707) (w 0xe0c0e68001099a 0x74e0e9821e8213 0x262a1c1c2250429 0x20bc0a686310b9a)))) (q (q (q (w 0x165a2bac24f04a2 0x8ac54545a78b4e 0x17363e2882e8b7b 0x6ca2f6c1f91095) (w 0x14ea0d9c3990656 0x14ee453801b0102 0xb5c174837d0311 0x6741b1418990fa)) (q (w 0x184624a8aaa86c7 0x9340a688150f1d 0x188e0a686e08c3b 0x16ac3f686350efd) (w 0x8a4382823104fa 0x18ae53580048c4b 0x19f231ac3cf1399 0x1aea31bc227044a))) (q (q (w 0x18de31b867f0456 0x170626c85c10b59 0x121c043816903a1 0x5a6236819e810f) (w 0x265c12881a304fd 0x1f842da85a70506 0x67e266856d0c62 0x5a643e895b02d1)) (q (w 0x7461908481106d 0x121e3f980890cf1 0x3aa2c7c3e30b1d 0x8bc051463981b2) (w 0x18fe02d80ee8c77 0x1f842be85dd0506 0x286c318814f0b5a 0x1fcc1d48089090e))))) (q (q (q (q (w 0x10cc13286b4890f 0x1b422eec2470efe 0x1ad40fc85cd1406 0xdc43c2877f0866) (w 0x1c12219c78b0bba 0x16f6123824d0b7a 0x15f4141863f04fd 0xebc31885b50fc2)) (q (w 0x5f22eec0910fb2 0x1a542de822b007e 0x94412787050bba 0x1b440db84cd049a) (w 0xdc43c280910a02 0x195c2bf83310d6a 0x26820bec72b0ea2 0x195c39585ad0896))) (q (q (w 0x15fc04880010ea2 0x1bac3bf817d04fa 0x5f63b2878b0866 0x1e120acc19102b1) (w 0x56414143319406 0x16d429686b503f2 0x5663c5882f0c62 0x1c12225c7ff0d29)) (q (w 0xe0e123824d0706 0x5fc0168041058d 0xc8422d817b037a 0x11943de878510fa) (w 0x39c13e86b50b5a 0x2e411281e310ce 0x1e2c39183690afe 0x5f40ac86d10706)))) (q (q (q (w 0x160c043877e805b 0x256c1d885bf05a2 0x1ef42b482d71372 0x16b42d785810fda) (w 0x1cac2bf81770b56 0x1c1426687510cae 0x5643688383005a 0x1c8c1b4844b0f16)) (q (w 0x1704198404182fa 0x10435a81f902ee 0x1b443c5802d0e0a 0x15d42e6402d82b2) (w 0x11f431881688083 0x195c395857f10e6 0xaa2043c6eb0ea2 0x53c0e7839d0bbe))) (q (q (w 0x77c0ec80ef01d6 0x123a0acc7e10afa 0xf8c20a813900a6 0x116c254847b09f2) (w 0x18f416b887d0722 0x15c02d81590c62 0x2e427b8277062a 0xc840448001099a)) (q (w 0x67c3c281b70e46 0x1d4402086d10d2a 0x1ad42bf872b0cae 0x28842ce85ac82b3) (w 0x22404381590506 0x93c38287630d2a 0x5f41b4824d04a2 0x1bac02086d10e46)))))) (q (q (q (q (q (w 0x195c3a8878b005a 0x9f2043c57f0e56 0x1a543b187050212 0x10436880870b4e) (w 0x1d443c5802d0dd6 0xb62bf872b0cae 0x1ddc12684870281 0x1bac02086d1005a)) (q (w 0x195c3a8878b0866 0x502043c57f0e56 0x21c13e81470212 0x10cc37580410da2) (w 0x1e2c3a886570e56 0xb62bf802d0eee 0x8c4043c4950c55 0xb43b283710f0a))) (q (q (w 0x26b4241877e8283 0x2a4171839b053a 0x13ec19489011036 0xd94101876f096a) (w 0x22c3a8865709ee 0x120a3c7ab0fda 0x2f40a3877712fa 0x16b42d787ab0ad2)) (q (w 0x15fc045827d0b56 0xdc43c2802d0e46 0x1a5411e8086828f 0x1e140168141028e) (w 0x1222043c76506e2 0x166c0cd85d5069e 0x1f544468a21116e 0xbda0a3c091029a)))) (q (q (q (w 0x8b423484f3120e 0x16ea0acc51d08ea 0x5a61178a4103ea 0x56436881470d2a) (w 0x934128824f0e0a 0x1c8c157857f048e 0xdc43c2851d0ea2 0x20e43684147805a)) (q (w 0x1bac439814d0d6a 0x5ec3f1888c82f7 0xd943b78329028e 0x404c851d0642) (w 0x13dc13b80870dd6 0x1e1401687230afe 0x155a043c76506e2 0x26b40b18461090a))) (q (q (w 0x185400d80a909ba 0xcf41718387021a 0x16b42d787ab0ad2 0x1cac0cc82790b56) (w 0x22c19487510cae 0x7e405241478afe 0x1b4434a81470d6a 0x8a411d823d0e0a)) (q (w 0xb42bf8203092a 0xab2052c3710f0a 0xee420981d107e2 0x15540c884af0b76) (w 0x2e413b80e71442 0x564190851d0dd6 0x56628e8168828f 0x5ec0ac81470d29))))) (q (q (q (q (w 0x264048851d0642 0x1bac000827709ee 0x91c12687050282 0x1d941b88785010e) (w 0x5062bf8723005a 0x13b20a3c191095d 0x147420983f10b76 0xc84052876f14ce)) (q (w 0xdc43c280870282 0x18ac391802d0eca 0x116c47040a58eca 0x9e445b8019028e) (w 0x16642fc8141010e 0x5ec44685410b5e 0x1e14391851d0642 0x13dc016809906e2))) (q (q (w 0x294375800104ee 0x140a0acc57f0eca 0x644256847b0522 0xf3420983e304f2) (w 0x17542d781590d2a 0x164c2cd85410fda 0x1474190817b111a 0x404c80910806)) (q (w 0x21c0a080a50dd6 0x1c8c2bf84f704ee 0x1e1401687510e56 0x222a043c76506e2) (w 0x26628e85bb09d6 0x10d2052c22909e9 0x6740b2414190ce 0x95401641598342)))) (q (q (q (w 0x59601486b482c7 0x11e417b80a31325 0x215c368870514b6 0x58c375808906c6) (w 0xf142bf80e70172 0x1c8c016808706d2 0x8a413a81ec82c7 0xb427b827703c2)) (q (w 0x5a62bf80b9016e 0x1bac0bd87b103bd 0x1441a1829702d2 0x104c04c845b0222) (w 0x1f43d2880d106e 0x15ec28e8321092a 0xf141b481630f0a 0x21c39180b904ee))) (q (q (w 0x2662bf80e7005a 0x5043c286250059 0x115c27c41638f0a 0x173c22d84d502ea) (w 0xc641c885c9014a 0x102c4f18a61080e 0x15dc2c385f30436 0x16ac2d685b30fda)) (q (w 0x1ad40cc81450506 0x1f94382822910ce 0xd843b784b507d2 0x1cac39182af09ee) (w 0x124401680870ea2 0x5d614f82f682d3 0x1e7c1e7817b8686 0xf8c1ac80b501c2))))))) (q (q (q (q (q (q (w 0x1dbc3bf84c509fa 0x16ac26c87e50fda 0x8c4114827d0e0a 0x1ddc01680870e46) (w 0x384433891881c3 0x58c3bb80e702d2 0x1b4411d863481c3 0x21c27b827701c2)) (q (w 0xd8c0ee40e1805a 0x13dc13b87850a4e 0x58e01680870afe 0x122405480350c71) (w 0x22dc4f180bd0ede 0x21c39182af06c2 0x150c44e87d510ae 0x15bc0ef859b0be6))) (q (q (w 0x1d442cb82511172 0x20cc0cd86570326 0xd1a01ac57f0112 0x53401a83cf0c76) (w 0xb405c822d0da2 0x22442b8705010e 0x38437587770afe 0x28dc2cb40358132)) (q (w 0x22442b8705029a 0x26407086eb0afe 0x124401a88ed006a 0x22442b870502c6) (w 0x15fc04c80e10dd6 0xd6043802d09be 0x1c8c04383690896 0x147407c880c8133)))) (q (q (q (w 0x1b4430e87850af6 0xb4117823f0e0a 0x1844391808706d2 0x298c34a80990dd6) (w 0x21c26f8335006a 0x5340634099805a 0x8f411786eb0e0a 0xd8420040e1805a)) (q (w 0x149c2dd899313fe 0x28453880db014a 0x1dbc1b087f48143 0x9dc05087050fca) (w 0xcd4531872309ee 0x1ddc01684df010e 0xd434a809901c2 0xf8c12386228143))) (q (q (w 0x149c2dd89ff03ea 0x31c3828a7109ea 0x38405086eb029a 0x298c34a84f704ee) (w 0x137c0438335006a 0x1b42050c099005a 0x298c04c80a10d92 0x13dc13b80350d2a)) (q (w 0xb4043833509be 0xd60cc86b4805b 0x1a32043c42f0059 0x288a04cc6fd044e) (w 0x21c33840a1885e 0x12fc314882e810f 0x31e473833c814b 0x8bc52081f51505))))) (q (q (q (q (w 0x36e374867f0a3a 0xb2070c51d1085 0x10bc3c040f98882 0x1ac404980a082c7) (w 0x24e21784490f22 0x1a22043c02d010e 0xed423484f31482 0x24e049802c82d3)) (q (w 0x147434d84290cf5 0x1aea0bfc6b302fb 0x67e28e867f0852 0x25604a812f018d) (w 0x1ba2097c1cd07b5 0x11d40b4419f833e 0x107c33e41698a3a 0x4f20e8c51d02d2))) (q (q (w 0x6454841dd8a3a 0x78e43386b683c3 0x772101c02900dd 0xbbc38141dd879a) (w 0x3b417580388437 0x22e4067854f01d6 0x6c123825113e2 0x255c4b0808b04fa)) (q (w 0x1d343b186b30d26 0xdc40b582ef0caa 0x15f42a285b5000a 0xb425f84cb0c42) (w 0x279435942258452 0x89422f82290d9e 0x18842da800506e2 0x89601684bf0996)))) (q (q (q (w 0xdc43a681490dd1 0x44061805f05de 0x14045827d0506 0x132c31085450b6a) (w 0x8b4112802d097e 0x67c216817e8463 0x141b8816b0462 0x12fc26586210fc2)) (q (w 0x1aea0bfc225005a 0x1f840cc8155111a 0x22c06185b50506 0x12fc26586210a8a) (w 0x1a9c0a44155805a 0x30c02f81550d3a 0x22c13e82830022 0x132c31085450b6a))) (q (q (w 0x5fc112802d097e 0x1acc0a1888c8293 0x19fa0a1c6e90d9e 0x1a1c34286410626) (w 0x50c28e8149083e 0x18843f0822502fe 0x12fc00283710996 0x18842da827d005a)) (q (w 0x55601684bf0996 0x55434e843b02f9 0x8940bf81490286 0x18843f0800506e2) (w 0x50e01684bf0996 0x52611d81770435 0x5dc14184c70d3d 0x1bdc189869e82ab)))))) (q (q (q (q (q (w 0x9f400889270dae 0x15142da808b02ee 0x132c30c87ab0c42 0x1c0a0bec02d097e) (w 0x67c2d0868103ba 0x5540b5814902fa 0x16d400283710286 0x12fc26586210fc2)) (q (w 0xa0413e4143805a 0x12fc26586210b6a 0x25436e4149805a 0x17c0d283150b16) (w 0x440618251049e 0xdc4045827d0506 0x18842a287e10b6a 0x12fc26586190f56))) (q (q (w 0x5a41f64095805a 0x141b8816b012a 0x50c0a9802d097e 0x223413441558292) (w 0x5a604580eb02de 0x1fb4307855f0065 0x9f42be87e10c2e 0x18842a280110b6a)) (q (w 0x18643d5808b124e 0xce01684bf0996 0x15942b7855b1201 0x1dc01986dd1172) (w 0x944127805f02d2 0x9f414180110186 0x16d4045810d012a 0x18842be85450fc2)))) (q (q (q (w 0x12fc26586190f56 0x8240a18153005a 0xd4451d41698292 0x19543a686e90d9e) (w 0x1f842da83710e52 0xb425f84cb0c42 0x74421d80da82df 0x141b8824702de)) (q (w 0x12fc26586210fc2 0x5a40aa8149005a 0x132c31085b504fa 0x9f206dc02d097e) (w 0x15142da810d088a 0xb425f84cb0c42 0x152413e41498286 0x16d406d81430292))) (q (q (w 0xb425f84cb0c42 0x25401986d68293 0x132c31085b502ee 0x50c0a9802d097e) (w 0x1af2019c14901b6 0x1b5c0ee888d029a 0xcc0bb87030d02 0x141b880db0292)) (q (w 0x132c31087e10b6a 0x362019c02d097e 0xe41cd80eb00ee 0x15342ac857312fe) (w 0x634076404d809a 0x13204ac3ad05c6 0x254086852d0036 0x30c02f85590ae6))))) (q (q (q (q (w 0x25b43aa824f0506 0x9442a280110066 0x1eac04585b504fa 0x132c310857d0c32) (w 0x7b2026c02d097e 0x29c123804d0586 0x16d44b6810d04fa 0x12fc26586210a8a)) (q (w 0x1b4a026c033005a 0x75431b86970302 0x6cc4ad894c812b 0x94400284030522) (w 0x17c3d58927049e 0x16d414185450186 0x132c30c87bd0c42 0xb447583ab097e))) (q (q (w 0x14266891e800b 0x2b430b87ed012a 0x91c104804d0066 0x18842da82830322) (w 0x36601684bf0996 0x94401684bf03a5 0xdc418a81d50412 0x4412782510c2e)) (q (w 0xcdc26680810a8a 0x64406c809511d6 0x91c31085b50506 0xcc0568209009a) (w 0x36e01684bf0996 0x255c33d890d0d35 0x247c06d414380ae 0xa0c0c88095099a)))) (q (q (q (w 0xcc05686170fda 0x82402682470286 0x12fc26586210b6a 0x25ac43e4095805a) (w 0x1adc35386a311d6 0xa0c008852d0336 0x1ef431085450b6a 0xb425f84cb0c32)) (q (w 0x25412782510066 0x247c2668754812b 0x25401080d8815b 0x754104804d0c6e) (w 0x84052802c8043 0xcc04a815304da 0x24426b4021848e 0x1fb401980ad000a))) (q (q (w 0x12fc26580210c2e 0xe14446404d805a 0x69c44686da812b 0x16d4141801102e2) (w 0x2b431085450fc2 0x21f430b87ed0066 0x12fc26586190f7a 0xb447583ab0732)) (q (w 0x1360108251009a 0x26c4141805f118d 0x24444680c7001e 0x16d432c86ed0e5a) (w 0x1eac31085450fc2 0x1fb401980ad0c32 0xb425f84cb0c2e 0x93c010804d014b)))))))) (q (q (q (q (q (q (q (w 0x84052896d04a2 0x9f40168251049e 0x12fc26586210b6a 0x256c3d34021805a) (w 0x18643de8081011e 0x132c30b87ed015a 0xe643798649097e 0xcc38388eb0756)) (q (w 0x14010824d005a 0x132c30b87ed015a 0x1c1c016896d097e 0x9f40198021049a) (w 0x12fc26586210b6a 0x13440ca4005805a 0xce1d58a528043 0x253c26782e50a6d))) (q (q (w 0x1eac27284e90b2a 0x13a2026c7bd0042 0x256c40183ab08da 0x17bc4de40818042) (w 0x17c2ac408f904e 0x1342b380110186 0xebc04582570b4a 0xc4425b87dc814b)) (q (w 0x36646187d8815b 0xa0c2d687ab0f7a 0x33c43186d081b7 0x50e1d7857701da) (w 0x526083805b0ab9 0x8520aac4c30359 0x91c0e28169844e 0x5f6113869482df)))) (q (q (q (w 0x28da0bfc47109d1 0xd6c4de417d82fa 0x18bc2a285f30022 0x5bc0be41818c62) (w 0x5f650e884882df 0x6363bb865f0edd 0x61c056810b0149 0x36c0b78209000a)) (q (w 0x2960b783af0116 0x132a056c3ab02fd 0x57c4cc40db91e6 0x287c265415f8986) (w 0x182c0b7c7bd0c36 0x674235849d0c12 0x174c31780d882ff 0xebc07685790a86))) (q (q (w 0x218c34380cf0116 0x1d340bf86c302d2 0xc1417f88590a2e 0xb240258049008e) (w 0x57c3a282cd0596 0x143ac83010606 0x186c28a84ca808f 0x178c2f785f10f7a)) (q (w 0x29412380470e8e 0x402023c0a50ea2 0xbdc024c3cb007a 0x12e245811f00aa) (w 0xc32052c8010d69 0x10d406cc1f913ea 0x21640c6817d0a2e 0x5fe20181018696))))) (q (q (q (q (w 0x6440cc816500dd 0x6560d7820282cb 0xf420e8375087e 0xbdc02a831d0796) (w 0x122c1fb877f023e 0x1e14285850907c2 0x223a0cfc403143a 0x5fc0cf846b033a)) (q (w 0x1419a80b90da2 0x14080417f89a6 0xfdc02541018806 0x1e14285850907c2) (w 0x292025c403143a 0x8e4080804b0a5e 0x1c1400280b902fe 0x255c00d85328203))) (q (q (w 0x174c30982650d6a 0x18c431685b50a8a 0x4043bb83a109ca 0x195c395870509a6) (w 0x36435a41018ea2 0x5f40c6849112e2 0x1742f040d98806 0x1ddc047840d07de)) (q (w 0x3b448080d501b2 0x15f42e985f301de 0x18c4316862f0b6a 0x1a540458965075e) (w 0x1432b87510202 0x92c12482470e0a 0x2da02ec0470e0a 0xfdc0fb808f8172)))) (q (q (q (w 0x1e32080c50b01b3 0xa0a02ec05d000a 0x840bec033134e 0x188430c85b50f7a) (w 0x14241fb8a8482ff 0x5520cfc5170a16 0x69628583e3117a 0x16b42f781fb0505)) (q (w 0x157412b85a5009a 0x1452026c3a1000a 0xa0c3d985ad0f7a 0x145451885f0834f) (w 0x1140878181137a 0x140d38187009a 0x11e02389c8808b 0xa0c1938517028d))) (q (q (w 0x16d43de84e308b6 0x161426586210c32 0x134c28b819f10b2 0x18c45a404d8f22) (w 0xce420682dd056a 0x174c2f983030022 0x18b431789a50a8a 0x14541d081a70c62)) (q (w 0x4626580db0966 0xe8422482650d5d 0x4430c87bd09ca 0x36a008c49109a6) (w 0x1c94328877502fe 0x142c1f185b70e8e 0x92c02680110a52 0x9dc02384d30492)))))) (q (q (q (q (q (w 0x4602e84df048e 0x1422482650d71 0x46123805d0022 0x11e08f83cb0f75) (w 0x143420c848b023d 0x12ac23b86d0809b 0x13202ec1910332 0x202026c31d0796)) (q (w 0x20636e86470db6 0xeac04881a3073d 0x42c3cb417f8fb6 0x1bac4c387768303) (w 0x6b600886ea834f 0x14220d7c0a70ac5 0x61c04041b3861a 0x18643de87b300ae))) (q (q (w 0x130c0aa84cb0216 0x216428586e307c6 0x441238517033e 0x83c0d64081835a) (w 0x20600880810dd2 0x6b6085810f02a9 0x17fc1ba819514c9 0x67c08f831d007a)) (q (w 0x2e417b808f0d2a 0x21641f0833504ee 0x1424245850b07ee 0xe441d7808f8a2e) (w 0x20400882470fb6 0x24241ae41d18f0a 0xaac14d85670122 0x20432b8751055e)))) (q (q (q (w 0x18b44d341d387ea 0x218419f854103ab 0x14e42ae84d30b42 0x1b420f6c091000a) (w 0x1e6c48685a306a2 0x21842d6870504ae 0x140f681a30506 0xb6c3a886570122)) (q (w 0x1c140d1886083f7 0x7ec071821d03da 0x195c0e880810122 0x7b616d82d50ea2) (w 0x38c07b80f10829 0x92c3828215043a 0x60c028805303da 0x91c16a831b061a))) (q (q (w 0x5f2071c1d10922 0x168a07bc5af0c5a 0x168412b842b002a 0x1407b85410bf6) (w 0xafc0ad40158002 0xe2c09c8245082a 0x1c1410a821d01be 0x14c15280150496)) (q (w 0xdec443818300a2 0x9dc05c82f7061a 0x20400884df048e 0x11ec3a886570922) (w 0xd94071877f02a6 0xfd40e881d30e76 0x14e50d85ac802b 0x6343b7872b0029))))) (q (q (q (q (w 0x1faa00ac2470806 0x9dc00880b9040e 0x15042d04015802a 0x38e002855d01ee) (w 0x3de14d85db03c9 0x3dc39d80290589 0x604071818300aa 0xf8c1fb8411081e)) (q (w 0x4123850f0a12 0x1f6c1cc83290122 0x1cac0e8875102fe 0xd2c15680810cae) (w 0x60207bc77f002a 0x8ac368415b821e 0x1ad41038263042a 0x91c13b80b901ee))) (q (q (w 0x1c141d786950022 0xca40ad80e30492 0x1d440bf80010122 0x1f6c1cc872b0cae) (w 0xc3404081d1002a 0x5fc07181830922 0x56c32b872b0ea2 0xca43ed83990122)) (q (w 0x20400081d1002a 0x29d436280be802b 0x109427140bf8696 0x1eac3de888d018e) (w 0x12e431086190fc2 0x54071c4c90996 0x5604080910002 0x4ba040c5630e09)))) (q (q (q (w 0xc24440f789a6 0x191c36e8044825f 0x11600880150dca 0x1b94022895d11d1) (w 0x443758011002a 0x1b2c2028672808b 0x3c22d849705c2 0x1ef444680c709c6)) (q (w 0x1bfc34787e10f56 0xeac1d786210c32 0x239426584b9039a 0x419a80b90992) (w 0x194439287470122 0x6f42dc417d930e 0x21742ae417f863e 0x1140be81a68307))) (q (q (w 0x132200ac011002a 0x7d43ad40458122 0x1e2436a82fd0456 0x3c14b82e1092e) (w 0x1f843d5888d018e 0xebc31086190d32 0x239426583910756 0x439787590cb6)) (q (w 0x144c3877b0122 0x1bbc12387090f1a 0x63600280150022 0x6340e680450f19) (w 0x1400880150dde 0xbe422e87928023 0x1b8c3b686fd0452 0x5654f88590ee2))))))) (q (q (q (q (q (q (w 0x1161fc874b07b1 0x1e4c17c890705b1 0x1b8c37e85110452 0xbe4022418d8ee2) (w 0x1444114850b09e2 0x6f619186de808b 0x443c5844904d9 0xcd402281d1848e)) (q (w 0x15140c14045848e 0x132c3d98621030e 0x2a1c37380570982 0x1b7432386eb0a22) (w 0x1400880450dda 0x28f40b48696808b 0x8bc0fa81bc82d3 0x5a4376867f0a22))) (q (q (w 0x4412380450116 0x17cc3f78680808b 0x132c17c861f047a 0xf8c1fc84c10df2) (w 0x1c14288850b0e02 0x11437f87070dae 0x1160088247031a 0x1c0a0b4c3a301d9)) (q (w 0x1143c386e9147a 0x561238011002a 0x1eca022ca3d0ee1 0x85400e819d1286) (w 0x11442c85130f16 0x872022c011048e 0x67434b80b3019e 0x1de410a801d044e)))) (q (q (q (w 0x1aba00ec011048e 0x33e3bb80b3889e 0x5402282810039 0x1baa00ec0151346) (w 0x5400e8045841e 0x76008878a802b 0x60e00881d10dd9 0x132a0c6c7a90179)) (q (w 0x74606d81bd92fa 0x4ac3c985d105b1 0x7440e2412b8a22 0x17bc2f887ab0c36) (w 0x91c132894a83a3 0x102c218831883a7 0x1304265861f0be6 0x1b7c2e582db0dd6))) (q (q (w 0x15c1f183f90a7a 0x1444543850b0dce 0x1b7412582490dd2 0x91c42d86e50c8e) (w 0x60c00a81d3008a 0x11611e812a802b 0xb64095c47304a5 0x1fba0e9c51107c2)) (q (w 0x1a340e9876903a2 0x142c1f1876f008a 0x144c42741d18a22 0x1ab452c89ec83a7) (w 0x1dbc547844f0f66 0x5437181d10eda 0x5612382770306 0x17fc1ba819508fd))))) (q (q (q (q (w 0x1d5c3c083cb007a 0x13c096832707c2 0xd2c19a819f153e 0xa9c39e403d8f0e) (w 0x143c25082c50f02 0xf8c15280190a16 0xf5c0aa83530182 0x185c31085d90a8a)) (q (w 0x2e401e837302c2 0x130c1a58247066a 0x1e5a01ec0110f0e 0x13e28583e3117a) (w 0x204c35f4155953e 0x5543bc818382c2 0x91c01e86970116 0xf600884c30652))) (q (q (w 0x1ecc161819d0315 0x22f40868697089e 0xf40b086210a8a 0x91c376801d0986) (w 0x1e5a00ec0150022 0x161434a83e30116 0xd2c28880450a16 0x7dc05387850652)) (q (w 0x79c0b4403d848e 0x21b20aac08b021a 0x43405e869500fa 0xa0c2d7856907ae) (w 0x292201ec03d02b2 0x22f405e80c100be 0x1ca43a687b3030e 0x29d43108545035a)))) (q (q (q (w 0x11426586170bb2 0xd2c01e84c3048e 0x8f403a884c808b 0x24456848880eb) (w 0x61c3d480c31036 0x2cc14185e3089e 0x91c05381f103f2 0x18842a285b5035a)) (q (w 0x187c2f986190f56 0x63426189490996 0x132c3108545008a 0xf4261823d03a6) (w 0x174417c82d8808b 0x60c34940b389e2 0x6941948511125e 0x144c0d24159848e))) (q (q (w 0x33c35f867a8307 0x1ecc0ce886914b2 0x18643d58183089e 0x130c022815902c2) (w 0xca41a58247007a 0x11622086e8807b 0x144c27686df08e6 0x144c1f086eb079a)) (q (w 0x144c09586de819f 0x24227848882b3 0x61c061881b0562 0x57c27085450f56) (w 0x5844a486210c32 0x130c194808b0302 0x240ac86e88013 0x142c1f180cf0cfe)))))) (q (q (q (q (q (w 0x1b74123851307c2 0x5400e803d0dd6 0x33422d85908013 0xe4c26d84f109da) (w 0x101c2ae88b90722 0x14241f1847b06da 0x191c36e82470a16 0x185c0c381ad0db6)) (q (w 0x1bac0b0861f0be6 0x3342888044819b 0x18643d586bf0cfe 0x2437281610f66) (w 0x7401e86eb0986 0x2600280150652 0x142a00ac5e107dd 0x7628887930b1e))) (q (q (w 0x13c427783c10b75 0x275c463403d8a22 0x7340c3854510ba 0x132c26487b30c42) (w 0x223421180c6819b 0x188430c87e10f56 0x443c580010996 0x52008c0090122)) (q (w 0x33200ac99d003e 0x7e0488001000a 0x1dca066c8bd0179 0x4442d8777085e) (w 0x21430140cf848e 0x154414185ad0f36 0x18cc26d821e82b3 0x73c19680c90b26)))) (q (q (q (w 0x14f4009855d010a 0x30c0ac818700be 0x244002885d017a 0x1d44004800107aa) (w 0x8bc13340138e56 0xe8c38286950193 0x159c3cd81230b42 0x2400880910026)) (q (w 0x132c15b801e8023 0x2400083d50022 0x6bc05e4011819e 0x193c00f80088027) (w 0x46008876f0e8a 0x24009c0910025 0x20fc02f84dc819f 0x1c1412481cd10c2))) (q (q (w 0xca405e80c3019e 0x1d4400480910022 0x168c12b40cf8e56 0x206c1418095030e) (w 0x1eac2d7860f0b42 0x33c2b385690f36 0xca40ad80bf000a 0x2400880910002)) (q (w 0xc0c0af40958e56 0x24405f801f0602 0x4400480950002 0xf2423c84ec8013) (w 0x3bc02c85648023 0x15142be810d01da 0x22c2a280c30116 0x9e0028026803f))))) (q (q (q (q (w 0x73446b40098012 0x1e2c413877680b3 0x1b440ce8a1c812b 0x9f42588a42817f) (w 0xf2c4a040cf8f82 0x5bc2d7415985b2 0x674235827b0b5a 0x24f41ba841682bf)) (q (w 0x1eec023857082c3 0x1ef45534047823e 0x1e140d0827b0b5a 0x134c133870482df) (w 0x60600487770f82 0x5ba025c4910095 0x17417b416f8012 0x194255405d84f6))) (q (q (w 0x138c272845b0722 0x141402e85ad0f7a 0x47c023832707e6 0x12c139827111ee) (w 0x145c38284d3089a 0x99c38284d302de 0x113400480050302 0x12416c404b8d2a)) (q (w 0xfdc133819f025a 0x1ab2024c50b07c2 0x1761fa88010892 0x47c3dd83bb02b1) (w 0x174032c27111ee 0x1ab2024c0b90092 0x176400876d089e 0x63a096c8670d65)))) (q (q (q (w 0x29e402e415987ea 0x4b2024c0b90092 0x10f43be405d8882 0x12428b805d089e) (w 0x240674049838a 0x12443388f080bb 0x130c465404980ba 0x12c0248009019f)) (q (w 0x1e2c22481e28093 0x57c38140498092 0x145c023404b8d7a 0x674235889282bf) (w 0xfd41ab815f0f0a 0x27d44fb86950ede 0x1b4405c86b503f2 0x134c3e087770472))) (q (q (w 0x2434a82270e0a 0x97c29d873a82df 0x11ac1c88785143a 0x2b427184e50b8a) (w 0x1ef42b480211386 0xfd430385ad0b5e 0x1cac3a880050ede 0x134c3e087770cae)) (q (w 0xd2c06c40058012 0x8e4368816f000a 0x1c1426987c10eee 0x160048695044e) (w 0xf84002804d05ed 0x134c3e087770a2e 0x2434a82270e0a 0x6c01b84e6800b))))))))) (q (q (q (q (q (q (q (q (w 0x16bc2c387bd0ad2 0x134c00482790b5a 0xb6c23781450332 0xb6402b872b0ea2) (w 0x9c447b815f07e6 0x134c3e08777000a 0x8e4368816f0012 0x1634a82270e0a)) (q (w 0x1e1423589850c0d 0x1b44269816f000a 0x1a5411382390e0a 0x19428540058012) (w 0x1bfc04c851707ea 0x2da00dc22700ba 0x7e428581f107ee 0x145c05c83df0d5a))) (q (q (w 0x14143d186ac806f 0xdc03288f707ea 0x243e240378a2e 0x254c026c4d3105a) (w 0x1402e801b006e 0x24026804a8037 0xdc2208954806f 0x8e411380050036)) (q (w 0x11240028009019e 0x1600281c5000a 0x16bc30d89430995 0x14004878b04fa) (w 0x2413e40058092 0xc841fa8aa08037 0x130446540378a2e 0x12600486eb0dce)))) (q (q (q (w 0x23a025c51705a5 0xe44265870504de 0x1e6c50d861b0b42 0x400d85ad0b5e) (w 0x1baa026c0490122 0x52c2284045808a 0x1684019870505c2 0x16b43cd87bd111a)) (q (w 0x1cac3a880910036 0x38c34a87850cae 0x13402280010122 0x5f43724033800a) (w 0x1401981a700ba 0x11601482c08067 0x2443c589d904f9 0x2400280330dda))) (q (q (w 0x14440a08784800b 0xce002823d00ea 0x4b2026c0750009 0x1104288823d0892) (w 0x160028033009a 0x12400281c50d29 0x260c4ec8704800b 0xce048800904fa)) (q (w 0x126117826f0165 0x9f42d785690025 0x1600480050066 0x232a009c29904f9) (w 0x152c1ac40338012 0xcac52f8166809b 0x4343d5833b0c26 0x15dc2b4820b12de))))) (q (q (q (q (w 0x16ac2d685af0b02 0x134c1d7808b0012 0x1961fa87b680bb 0x1ef407782ed09cd) (w 0x22c2d6805d0aee 0x82a02ec4d3075e 0x18c42c0801f030a 0x51c22d84e70c4e)) (q (w 0x195c004805d04f2 0xd2c1d7872b0ea2 0x1e2c38284d300ae 0x29c026835c80bb) (w 0x1402e84bb0fba 0x216413783f50f16 0x1f72026ca87064e 0x1e2c3b78329035e))) (q (q (w 0x1763c2804d000a 0x134c437817301a5 0x195c16d805d0e0a 0x9e402f83290e56) (w 0x30c00180090b6a 0x175c2be80ef0a8a 0xebc045876f1202 0x1e1402680050f16)) (q (w 0x1d613783be80bb 0x21bc0b982ed01a5 0x17403a870509a6 0x17c194872b0cae) (w 0xc00485b504f2 0x15f407785450186 0x1343b789010bae 0x1e2c1d7808b0f0a)))) (q (q (q (w 0xee4032404d800a 0x216c139825d00bb 0xb02032c12b00ea 0x104c1ba808f8546) (w 0x141c47b849f00ce 0xfcc1f084ed02c2 0xab419a80b90772 0x1e14026825d00ca)) (q (w 0x4a026c00501ce 0x19600480330962 0x58a048c8f7033d 0x14026809980ca) (w 0x9bc139805c8167 0x17609582d910b6 0x1eec1ba8067011d 0xb641dc83f30826))) (q (q (w 0x2e41568091064e 0x2cc02e812b066a 0x216a02ec00501ce 0x1743c8406782b2) (w 0x9bc424404d809a 0x134c3d587051202 0xebc13e80130b5a 0x26404580090f16)) (q (w 0x4c24880668027 0x13a02ec005009a 0xca42c280050116 0x251a027c05d0ede) (w 0x206c21c80c3053a 0x16bc05487ab0ad2 0xf8c13c87970b5a 0x1b442838437033a)))))) (q (q (q (q (q (w 0x22c0048011061a 0x1402680130922 0x16143bf872b0cae 0x9c402e876f0652) (w 0x4e02788f700ae 0x4c4fc83f305ed 0x13c138804d0922 0x22ea009c04d0882)) (q (w 0x1360458009012a 0xe3c28582130229 0x13c427685bb07f2 0x99401a86d0809f) (w 0x159c09186eb0476 0x1bc28280190186 0x13bc17882fb122a 0xcd41fc85bb07b2))) (q (q (w 0x39c05c813b0116 0x2a1c3bb83a304ee 0x14009804d0f0a 0x116440140358322) (w 0x1b440c9817302da 0x1bac06a805d8476 0x5a4077896f1186 0x22742bb87ab0246)) (q (w 0x1bc00c80c30ace 0x22c16d82f105f6 0xe8c39587510cae 0x12ba033c19100ae) (w 0xd641ae8379057a 0x1bac173805c811f 0x48c07788c30682 0x227406885770f56)))) (q (q (q (w 0x29c08681550ace 0x19c17b837b011e 0x4ec045833509de 0x1d4432b82770172) (w 0x15c3bb83a30e56 0x644073804f150e 0x9bc382850708f6 0x14009804d0a16)) (q (w 0x1cec021816480bb 0x64c00f85d71156 0x11d4239849f0da2 0x4ec01a850700ba) (w 0xe8c3a882770172 0x13c543834b0eee 0x39c009804d0f0a 0x34301401f800a))) (q (q (w 0xd04086810500ee 0x1eac2b4816901de 0x9e42d685af0aee 0x22c004834b003e) (w 0x1ddc1d1872b0cae 0x4ba006c0050026 0x30c07784310156 0x175c2a2857d021a)) (q (w 0x24040cc81930336 0x22c27684750da2 0x1343bb83a30ea2 0x7da00fc0050026) (w 0xe2418582730236 0x1b440cc80a4806b 0x1c1402c86eb0476 0x13bc01a850b04de))))) (q (q (q (q (w 0x1ddc1d180b90116 0xca40028013009a 0x1dfc006876f003e 0x120455240358f0a) (w 0x17440cc88f70d6a 0xd423a85bb0da2 0x1e14002804d003e 0xcd405c83730efe)) (q (w 0x34156876f0026 0x9e44f585ac803f 0x24006876f003e 0x4c3bb83a30116) (w 0x263c3f7400d800a 0x124413e85b30be6 0x4c0048777001a 0x1eac0de400d800a))) (q (q (w 0x7e2d7861b0b5a 0x16bc00f861b01b5 0x4c00680050036 0x144428b8094801b) (w 0x1bac13781428027 0x13a450d870508d6 0x144c3c583af12ca 0x16b400987850f7a)) (q (w 0x6e045800904fa 0xd635a81f903e5 0x1bc0e3816b01a5 0x7dc13788f70e0a) (w 0x195c13b803502a6 0xc01880190e56 0x9f42d6857701de 0x48c20686eb061e)))) (q (q (q (w 0xe9c1d180c5014e 0x4ec3bb810d0186 0x15a42f987850036 0x16b42d785b30026) (w 0x2413b80b904fa 0x14006808b01ce 0x1dcc28987808007 0xcc13e84c1003e)) (q (w 0x24006800300ca 0x14c13e4003800a 0xe0018026800b 0x14c2004c3fb01b9) (w 0x21c4183400d829e 0x6e14b84268027 0x7e0ec807f0a61 0x12e426780278b7e))) (q (q (w 0x15443cd83a5072a 0xc62d68975111e 0x223c3cd84b90f99 0x11bc454819d0b5a) (w 0x12e41d280268067 0x9e4e184e309d2 0x17b43b2403589a2 0xb7c1d940438006)) (q (w 0x138c4d5849d09a2 0x16b42d887bd0b86 0x9a026c9750506 0x1e6c3de81d9011a) (w 0x223c2d684b909a2 0x9e235819d1152 0x16d43f0892512bd 0x223c318819b0326))))))) (q (q (q (q (q (q (w 0x8a029c4d309c6 0xd54060840b0566 0x18bc2ec85450be6 0x138a011c6270c62) (w 0xfac2a38023006a 0x1fc26e89b10a56 0x8e00081d9011a 0x9f444086ab0ab9)) (q (w 0x189c31885d90b6a 0x425c84bb09c6 0x157425b86aa806b 0x18b413e84e31102) (w 0x164c2a085d90b5e 0x66c0c980350046 0xc414140238002 0xe544d240238046))) (q (q (w 0x75c4da84b90b7e 0x30415983188063 0x173c08585c906aa 0x101c13e83950aba) (w 0x22742f985af0816 0x164c2cd85410bb2 0x64c0b883e50062 0x118c01380010336)) (q (w 0x177c00f402788e2 0x16bc4928802803f 0x1ebc4d28541072a 0x66c0c9817107ca) (w 0xc6238846309a6 0x1dfc08f83c31549 0x14243c2848b00ea 0x1b4427b80bf033a)))) (q (q (q (w 0x277a01ac26f0eee 0xd429f80598ff2 0x10c37580030eca 0x1eba01ac78b0da2) (w 0xd438284d310f6 0x10c375814d08de 0x1cea01ac6d10f16 0xd84060840b0576)) (q (w 0x42c0878297068a 0x17cc4d8827d084e 0x64c2da85450bee 0x18bc03e808d0336) (w 0x77c02c86310c5a 0x1cac3a8865713be 0x53423780030eca 0x102c15d831880b3))) (q (q (w 0x42c2e785c90182 0x157408784d1074a 0x270c274819b0326 0x18b4141827d09c6) (w 0x150444e85f30b5e 0x8c3b780590b36 0x13dc01a803300a6 0x11bc39587510cae)) (q (w 0x1b443c580430dd6 0x29b43b240338d6a 0x11a019c0330006 0x2442dd805107e6) (w 0x144c3d28aab0a26 0x11201ac0030eca 0x10c4213873b052e 0xfe43bf82ad00aa))))) (q (q (q (q (w 0x1424285848b093e 0x1cea021c5bb0a22 0x3d4078843102ca 0xfe424f879f0efe) (w 0x13b42dd803d0a36 0xbca01ec3d30a22 0x6c160404586ee 0x1140148325055a)) (q (w 0xf413c401b8a22 0x10c12388f70036 0x144427685bb0012 0x17e42d788a90f0a) (w 0x1c143d785990a82 0x5341e980b90192 0x1d9443286eb006a 0x14443c2401b8006))) (q (q (w 0x6c22d846709da 0x1d94368803307a6 0x8a00dc0030d6a 0xc4013402380a6) (w 0xa654c8764804f 0x90a018ca9d0095 0xce43381f913de 0x1d9401480310555)) (q (w 0xbc424640298696 0x162018c5d107ba 0x644018846f1416 0x142d682470506) (w 0xcc37580891436 0x1ddc1d486d104ee 0x1e2c00187850052 0x1b409c40318d2a)))) (q (q (q (w 0x104c1ac8417016a 0xea43bb835f07ea 0x16b43de84e90722 0xc40ce846b0506) (w 0x1a5436882770172 0xc63c580030eca 0xd641587cb0f91 0x150c2a0862f1431)) (q (w 0x157408386010af2 0xa0c0cd8193006a 0x22450d80050b5a 0x28741d480330dd6) (w 0x1d4432b84f704ee 0xc43c586950da2 0x1bac04489dc8063 0x16b43cd87bd0066))) (q (q (w 0xc40ce846b0506 0x1a5436882770f16 0xce1e7804e8063 0x27d41fa830d0351) (w 0x146a01ec6b503f2 0x1cec1e7817b061a 0x15a4001876511be 0x22a42d985f30b5e)) (q (w 0x7e44fa89110f0a 0xd84221873a8087 0x1e1401e87770086 0xc3b280310066) (w 0xf6368801b0d6a 0xf4021c3630dd5 0x1a5436880330f0a 0x1ad401880030eca)))))) (q (q (q (q (q (w 0x27d403440338036 0x10c288827703f2 0xc401985110f0a 0x6c34a86d10d6a) (w 0xa8417a85f48063 0x5d2019c0910686 0x104c1a1803307e6 0x2440e18327153a)) (q (w 0x286c01387f08067 0x8e04483a90046 0x1d9401983690e45 0x7c2d440278006) (w 0x16b40a5879b0f7a 0xce23582831442 0x1ddc0138785033a 0x2e440086eb0046))) (q (q (w 0x1cac3a8865709ee 0x6c34a86d10d6a 0x9e3c580310ede 0x8c50e80bf0065) (w 0x1e2c01388010dd6 0x1d4432b84f70172 0x1a5436886b50e56 0x8e018876f0036)) (q (w 0x13b42dd838d0439 0x1eb4120850b079e 0xd8c3c24027877a 0x9dc2c486eb004e) (w 0x1a5436880030eca 0x1e142c48042804f 0xc401180270a22 0x6c35a86d10d2a)))) (q (q (q (w 0xda41e380128037 0x24ac05d40138642 0x29c12381570032 0x1f40f981ef0232) (w 0x233200cc1f903d2 0x5ac430831500be 0x12443a886570036 0x8e1258249039a)) (q (w 0xec013c0e501f9 0xf1c08f83e107ee 0x1424245850b0122 0xbdc01f80fc8063) (w 0xce1fd81170222 0x16ac06b85810421 0xa0c447857308aa 0x15c18a85591006))) (q (q (w 0xe541d2803300aa 0xc43bb89a50722 0xf8c011807d00fe 0x5ac284850b0916) (w 0x1d9439587510cae 0x73426984910006 0x92412380190dd6 0x1a543b187050496)) (q (w 0xc22018c01b0d6a 0x11540398381011a 0x8343e4882b09c6 0x16043cd87bd0416) (w 0x134c13e85ab0b5a 0x1c140188033839a 0x1d4432b86950ec6 0x1ad400c86eb0e56))))) (q (q (q (q (w 0x5fc17b40318036 0x91c2858a8707f2 0xa43bb83a9000a 0x286c2f787d28053) (w 0xf8c08087770752 0xc404480290a16 0x6c35a80190dd6 0x1dda01ec2470006)) (q (w 0xf43c540438202 0xea41378042807b 0x195c01980050e0a 0x224014872b0ea2) (w 0x1ad400c86eb0062 0x1e2c01e80030036 0xe941ca81d48053 0x1f2401a88610a82))) (q (q (w 0x274c09f80268063 0x1f417b83d1007e 0x1d8c382824b0062 0x21641fc83fd0eee) (w 0x9dc05c85090a16 0x1bac39587510cae 0x1d9412387850032 0x1802013c78b0006)) (q (w 0x13a408386310afa 0x10240cb84990aba 0x16b42f7899b0506 0x1ddc1d48a1b006a) (w 0x13dc285885907c6 0x22412387510cae 0x6437580270d2a 0x3da013c78b0f0a)))) (q (q (q (w 0x18b427185fd065e 0x43e488610a82 0x68c299403189a6 0x1d4432b8a2b009a) (w 0x1e2c23d87850e56 0xf620180e70a12 0x14cc4cd83170fed 0x23403f803d0eee)) (q (w 0x1c14124824b0062 0x1cac3a886570ec6 0x1e1400c86eb0006 0xf8c013876f0f16) (w 0x20201ec2470a16 0x18e201fc7050392 0x14dc3d385730016 0xfe05c803e8087))) (q (q (w 0xc2022c1c912d1 0x1a54044803f0496 0x1cac3a88657007a 0x1e2c3c280190dd6) (w 0x1f22013c0270ede 0x12018c4d31502 0x1ddc002c0890752 0xf63b183f50d2a)) (q (w 0x142c01e80450365 0x2e4019870504de 0x1bac39587510cae 0xa4013878b0032) (w 0x13b2013c01b0d6a 0xc3b28475079e 0xf8408a879e8053 0x29dc00882f707e6)))))))) (q (q (q (q (w 0x102a008c3bd045a 0x21842cd85f30936 0x29dc34a80890f92 0x296437580290f0a) (w 0xf8c1de822d0e0a 0x1ddc35a82470a16 0xc3b280270022 0x22438288230036)) (q (w 0xef43758695045a 0x6c0138a5914ee 0x4600187650d6a 0x9e3b180310e09) (w 0x18c42da87e109fd 0x134c124824b154e 0x9c04687630e0a 0x1cac3a886570d2a))) (q (q (w 0x9e3c580190dd6 0x3b407583b10071 0x157429581070a9a 0x65c0d181cf000e) (w 0xa0c0ef81d90176 0x16d43f085450afa 0x12e43ef40298112 0xa431880890ada)) (q (w 0x1e2c32b87510e56 0x64375816b0412 0xec41ce81d48063 0x92c01a88610a82) (w 0x29c01840398f92 0x13dc1af83f506b2 0xe438280030eca 0x6437580270112)))) (w 0x195c3a8872b0f16 0x63 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,974901),(1,5704785945),(2,37782510824075525559132185),(4,1148538865956675741),(6,14647012061240331747334),(8,9445881449619329974297),(9,633902378027459203913879986333),(10,32154441122051120193081874252568022363613501136902),(11,1144037463540572278),(12,815246651651792921),(13,9408614162702839119897),(14,106394881105108168873574497),(15,119997251088368064815742980),(16,208915598630997),(17,42374030723483930298996519839035760660),(19,41875550073908061533719483123409059865),(20,2654376572592588633816178164624696592768992783061336899590),(22,8523808833),(24,2843688057319914704591782144278399168631267353),(25,2535494339052261701942870345457670),(26,563000534916046868),(27,9408924968811555791008),(28,170159960388101070485777157487311362097158),(32,2576175528250072234376140119285766),(33,25942836124633662527265212443860345770115313319942),(36,1153061709319463069),(37,9408924968811891450057),(42,11678236816),(48,102815948013596),(53,139101979648157),(56,169328347815956),(60,102814874124332),(65,545000433681702957),(66,169330495365139),(67,8523358232),(72,140203907621008),(73,10268696641),(77,16107118694),(78,1966182),(79,1638441),(80,1638521),(86,1711436583582408749),(87,1252047977422446610),(99,12544330952411214946324),(102,153944378777620),(112,9335137992515777699993),(116,12987408613795280199774),(121,6936768500367501779093),(123,4612217488267354218516),(124,8523751489),(125,8154023897059201384501),(129,8117409660680814141588),(132,794795893228024235897945235481),(137,117658147291287),(140,1507487),(144,8302007703608214364296),(146,1153060605378404436),(147,106114550341789),(158,9445872508950931677341),(164,2555776747748960694684870055665670),(168,106114617516168),(171,828757450534666376),(173,35666521781430192257048596),(174,10268639272),(187,175930383802427),(196,7707630123940677681275092622393393),(212,1148557009174143198),(216,132504104607902),(220,1139543211507155101),(221,563016479579480093),(229,132503500562590),(237,16174743721),(238,1139543211976794269),(240,153941762449433),(245,16980386013),(267,1139515171880018074),(268,132503030833310),(271,1860053724232826930),(300,9445602263834016809120),(301,106115691405456),(304,12953575568),(307,17114300603),(309,102815948415129),(319,6247175296520074595593909734342662),(325,14429962393),(329,71946047463235388637012618972120719366),(330,169328347611155),(341,1638599),(342,1753287),(348,140199075192976),(364,1786060),(379,14631403640),(390,16108085422),(394,2271823009066154195719340926566406),(409,14647120165776485146642),(435,3434695889785979144048805567415963417177128966),(438,1585320401456996369),(473,2150173130585465956269840052797468),(487,139103053717624),(499,119997251088368065889640454),(503,12913288357382577635358),(511,13503521126143666995246),(527,1153060607928787101),(553,119997251088368065889673222),(558,139103322218700),(564,9445872500153832145069),(606,1878068122742308914),(612,66524010659860),(624,66526292484144),(652,9408924951217289167008),(658,66524816064565),(664,1787965337157812228),(666,1805979735667294212),(668,14610172612439680614406),(670,15089787958356128956422),(672,3449141),(673,3514653),(674,3547417),(681,14757800630218742456338),(686,311984466277949301900057903110),(688,3252503),(693,8892344063958369771673),(699,3416349),(702,3547421),(704,3383611),(710,169882936098861),(719,563017031751745644),(730,3547457),(735,14610298737421724516418),(739,479136183784248833236111253771605218934790),(748,3383639),(755,545000430460280849),(756,29058670654),(761,3514721),(768,10478313637148706947092),(774,262463237301822896465588043780),(850,1376358),(853,103367511432038389123637279),(904,11275280486),(945,12550774941),(968,1966201),(973,3416373),(974,3088693),(975,1139532766214004890),(979,262470492037476332790507159556),(981,3416405),(983,169328750534692),(985,66528372858928),(988,828759099802067089),(989,77380144799411771899379857),(990,3416445),(995,15101305045),(996,169328750534676),(998,169328347856941),(999,119688341966159519812812806),(1003,123706736386201),(1007,238718269719232532),(1008,3547445),(1014,3383679),(1029,8892235973168326844569),(1038,10478313637148706897932),(1039,106114751733918),(1040,106114617516182),(1041,292768064599400468),(1045,208915598639163),(1056,77380144799410671112683673),(1058,1139529467276009620),(1059,1585320401255923739),(1070,1261042532360593428),(1071,12617998511),(1072,292766414929264660),(1077,208915598639155),(1086,208915733127276),(1087,9408911454712460968123),(1088,240189082819596848264240037894),(1090,72846082657525256311808153),(1092,25233973369),(1100,1387141124380270633),(1102,3514649),(1104,13422764145),(1105,77379554481074067932971161),(1112,1585329197751697481),(1126,238718269719216136),(1129,1711436584387567645),(1132,14093884498194169839678),(1134,1085478023464296593),(1141,69827377963100),(1146,17114341560),(1147,17114325136),(1148,13423149177),(1159,12953452713),(1170,175926223003679),(1188,545000433681702929),(1189,168),(1197,25502392427),(1204,17114194070),(1212,1387141124380139545),(1213,77380144799408472895103136),(1231,119696643086575925438324742),(1236,171521090038356221333438534353362356461574),(1237,208915598811243),(1240,51176860029092451087105306344711831556),(1241,69288544883575885248661720469967413254),(1242,119997251088368065554096134),(1243,980563363679120083354257047618),(1244,208915598630941),(1249,208915598762029),(1261,11342651455),(1263,1711537191580508205),(1264,4612231007312170688537),(1277,9445877012549753766062),(1280,119697676230361337695944770),(1288,9445881516151260184751),(1293,1878069770264682516),(1294,1157494381520748640),(1296,2398315446753187569689),(1297,13422764134),(1303,98962891939877),(1307,12617998399),(1308,1148541614467752134),(1313,21542936694),(1324,139100369035433),(1325,1139540462862295213),(1328,193520556818509),(1329,995363695423553564),(1343,419240837358350120222673560304725935570948),(1353,7707625171273272624082225777917956),(1363,14020660535075141533816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2097872 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xf60cb81a30ab9 0x16d401489a90505 0x10a014c0890072 0x16b42bb8a1b0762) (w 0x2ac01e82831442 0xe604480390152 0x1e2c01ec4b9154d 0xfc04487de807f)) (q (w 0x18c44d589b90072 0x1cac3c5816b0052 0xc43b786570ea2 0x100c28b8a1d004e) (w 0x4400c86eb09ee 0xcca013c01b0d6a 0x2ec50080f700f6 0xc5444e862d00be))) (q (q (w 0x21842cd8541072a 0x195c0b587c9006a 0x4001872b0ea2 0x6c35a80190dd6) (w 0x9dc29484910eee 0x9243c584d30022 0xfba014c34b0496 0x10342b0837d0bca)) (q (w 0xc603180af06da 0xe629a8553043d 0xb3c423860d0421 0xa0c18a80630072) (w 0x18bc2c085b50be6 0x195c0b586270c62 0x4001872b0ea2 0x1fc04681cd0922)))) (q (q (q (w 0xa4046807f1526 0x1cac3a886570696 0x134c3bb80190dd6 0x1c1412582490f16) (w 0x9c29486950ec6 0x6c35a801104ee 0x3041a6821e8053 0xa0c18a805f06da)) (q (w 0x18bc2da85450be6 0x195c0b586270c62 0x6437580010ea2 0xe6248801b0d6a) (w 0x1cac3a886571525 0x23403f80390eee 0x92c014876f0046 0x1c1426981cd0492))) (q (q (w 0x6437586950ec6 0x1ddc3c5801b0d6a 0x4413b80270a52 0x16c08389b08047) (w 0x77c40e86010016 0x61c04487e10afa 0x20740a486008017 0x21ac0ec859b0a86)) (q (w 0xa0c0c3800b0c62 0xea450d80350b5a 0x9c3bb80230112 0x1cac3a8865709ee) (w 0x6c35a80190dd6 0xf40ec400b8f16 0x22403040238f16 0x16b43cd87bd0046))))) (q (q (q (q (w 0x195c019827d0e0a 0x64375872b0ea2 0x2c3c5801b0d6a 0x1a52011c0110a2e) (w 0xcc3828763000a 0x1bac00580230eee 0x195c00d878b0032 0x1635a872b0ea2)) (q (w 0xbda005c3f90f3d 0x296400d401988f2 0x99a011c0050d6a 0xd840744027845a) (w 0x17ac1f780f3068e 0x68c2cd853d0be6 0x2c43087c90322 0x8fc27a801906f6))) (q (q (w 0x195c27b869514c6 0xd2c3c284df0ea2 0x2e12582490eca 0x17cc45883970029) (w 0x7343e488cd0b36 0x39c05c80a2802b 0x1bac01387050016 0x1cea014c0030eee)) (q (w 0xa41a38361002a 0x1e143a8865709ee 0x2c12582490696 0x1bac3b280270e0a) (w 0x144428980030eee 0x208c0018765079e 0x2e37580270e0a 0x21141a483610541)))) (q (q (q (w 0x22434a8a6300d6 0x1d9426f800b00fa 0x21fa005c6eb0006 0xf3c52d8019061a) (w 0x33200ac22d10be 0x1bac3e4859b113a 0x1d9412380150e0a 0x1428880230006)) (q (w 0x52013c01b0022 0x208c382401584de 0xc3b28027002a 0x6c01186eb0a22) (w 0x25a200ac011000a 0x4fc02a80ff0226 0xec0da8178804f 0x13d400c8009004e))) (q (q (w 0x22434a8a63047e 0x1bac005801500fa 0x1426f85130046 0x9dc05c86b50022) (w 0x1e9a002c01b0006 0x101c046807f072a 0x26087885d14c2 0x157400f808d0f91)) (q (w 0x9f44e180090a72 0x1f842a287bd0be6 0x187c0cd81930b6a 0x132c3d986210c32) (w 0x12c15540098002 0x26d2005ca390f8e 0x242008c01f0296 0x560e08519026e)))))) (q (q (q (q (q (w 0x661f983b90f75 0x6a200dc9c3136d 0x7343e6401f87e6 0x21f424981888047) (w 0x1ef446c84fb04f6 0x188430c87ed0b6a 0x133401684bf0c2e 0xa6130828c804f)) (q (w 0x32c05881b10519 0x96a017c02f04c2 0xce14782870262 0x270c05680210b7d) (w 0xecc1bf821e8043 0x20ac4ad84e305d2 0x185c26981cd0002 0xa5201ac6190f7a))) (q (q (w 0x1f3c13e403980fe 0xf600689b48077 0x16d44a480390076 0x1474092403b8fc2) (w 0x30c02f87b2807f 0x10e000808904fe 0x1334500800d1365 0x37c0dc400d8f7a)) (q (w 0x343c08217045e 0x1c0412380390c32 0x401d877d049a 0x94412780430d22) (w 0x222431087e10a8a 0x3632987270e92 0x13e41ff803d0c09 0x256c23683b306fa)))) (q (q (q (w 0x1e04266887d11d6 0x1a440068773007e 0x194c01d877d0086 0xc00087490e4e) (w 0x1ef42a286170fda 0x18843f080390c32 0x1c0412782511112 0xd9c0ef400d849a)) (q (w 0x94412787e10a8a 0x222429287b30c42 0x1c0201ec0890002 0x9ac358403f8ec6) (w 0x419b821e808b 0x18643de84e50c2e 0x18843f087c9039a 0x12e1db82d8808f))) (q (q (w 0x13610087b90571 0x1dfa027c8f703dd 0x76c3c840538892 0x1563bf86a503f2) (w 0x1cda02bc4470efd 0x112422386b10ad6 0x16e3ce84ca80b3 0x15437380011485)) (q (w 0x1b9c00084ca80bb 0x1c53f406180aa 0x9f43d9810b00be 0x77c00080bd0186) (w 0x1c04137828a800f 0x1f400386710f92 0x1c9c3a480550dce 0x53436640638ca6))))) (q (q (q (q (w 0x154373876300cb 0xa4c44086aa80cf 0x61c02686b10bce 0x1a44141827d0322) (w 0x19c4031876b00ce 0x77c25d8701000e 0x194c03e81d90f92 0x1b9c00087490e4e)) (q (w 0x185c2ec805d00aa 0x18431085450fc2 0x1e04116801c80c7 0x6644cf86cd0752) (w 0x194c4ed86b108a6 0x17cc31087e10e4e 0x9f412380610c3e 0x17402a86e70506))) (q (q (w 0xf8c0b585c680d3 0x144400e850b0482 0x234c12587810526 0x91c0c380690e02) (w 0x194c348828304fa 0x9dc24887490e4e 0x188402e80550dce 0x187c2f986190f7a)) (q (w 0x4f4032401d80c2 0x154373851107a6 0x28bc02686b080d3 0x1f8438087af0322) (w 0x15437380610c42 0x1b32026c05d0506 0x21ac1c8810313be 0x154373806703ae)))) (q (q (q (w 0x1e04288804880cf 0x7402680670093 0x18643de86210fc2 0x12200ec06300c2) (w 0x1c9c32980790012 0x1e0c02a86e70e92 0xf9c29c40498ce2 0xd3425e404d862a)) (q (w 0xdb402f80c10062 0x1e042698009009a 0x73449287af00d2 0x61c34880490e02) (w 0x1d8413e87b30112 0x19c40018039000e 0x1c9c3298783003a 0x1b9c24880010e92))) (q (q (w 0x15143f0805d00aa 0x187c2f986190c42 0x3413e400780c2 0x1c27b80170ce2) (w 0x9dc201800100ba 0x1e3bf80550dce 0x1b3426980110035 0x194c11082330e02)) (q (w 0x15437387490e4e 0x1c640fe880a8013 0x288c3bf400d800e 0x982006c00d0023) (w 0x1c38c81fd11ba 0xc9402889fa802f 0x7f408e81ca8037 0x1dfa00ec0070e32))))))) (q (q (q (q (q (q (w 0x1b9c00e869113c2 0x76006867100aa 0x1a443f087bd0011 0x22244f086210c32) (w 0xa3428f877f0f02 0x1b9c0038719050a 0x7840a8400980aa 0x1a442a281271042)) (q (w 0x1e0444489e10c42 0x1c38c851f0efe 0x3433880550dce 0x734264877e8063) (w 0x88c34887010112 0xa1c00e8781046e 0x1b9c00b80090062 0x1c640fe81c100aa))) (q (q (w 0x260068671000e 0x7f400488f50f05 0x1a9400880070e32 0x11043bf40078f22) (w 0x3629880208013 0x25c063800f03bd 0x804012804e801f 0x5e01187008023)) (q (w 0x1dfa00ec26103dd 0x1843bf4007800e 0x9622e84f08043 0x1dcc00a801b0039) (w 0x1cdc04e81c1000e 0x1c6400ac77f088e 0x1e4200dc6710006 0x1dfc00387730a46)))) (q (q (q (w 0x19c40018719003b 0x11a4012401b8036 0x960038773046a 0x1e4200dc01b0ec1) (w 0x7400a40318922 0x1a440ee8064802b 0x1c3b989790f5e 0x7602a86e70ce2)) (q (w 0x8b404480710d99 0x1c0420f84f10d22 0x8431087e1003a 0x19c402a86e7013a) (w 0x760038773078a 0x1df428980f90f05 0x7400387730a3a 0x5600d80150e32))) (q (q (w 0x19c43a4810902ed 0xd201cc0550dce 0x1c9c26584c90112 0xcd433880010e92) (w 0x6c00381cd0efe 0x543c080550dce 0x1b9c000859e8037 0x1dfc00a878100aa)) (q (w 0x22421081de806b 0x1b343b1869100b6 0x19c4000803508de 0x543c080550dce) (w 0x5600d87010efe 0x1f8434887cd00f1 0x132c26486210112 0x19c400080150972))))) (q (q (q (q (w 0x1c043bf80550dce 0x148401240158036 0x1a9200dc0070ee6 0x7f43584015802a) (w 0x1c6400a80258892 0xe3bf86710006 0x9600a80250efd 0x1e0c28b80131445)) (q (w 0x1c9c32980410027 0x19c400387730e92 0x5410380030ec2 0x1b9c01287190efe) (w 0xd6004877d00aa 0x1c3b980390025 0x5410380030ec2 0x15401287190efe))) (q (q (w 0x1b3401f80090efa 0x15140214013806a 0x12ec310815b0fc2 0x13242658525030e) (w 0x56044800109c2 0x1df4005803d0f05 0x1dac00387730012 0x1c640098691002a)) (q (w 0x1b9c338877f004a 0x194c393874900aa 0xea004c0030ec2 0x43a487270ca6) (w 0x144c3c186e70ce2 0x1dfc01086210efa 0x1d8438c801d0a3a 0x1dcc02a80250006)))) (q (q (q (w 0xe0048781000e 0x6ac50840098126 0x6dc19088f88017 0x106a009c4a7094a) (w 0x128c47c83f706de 0x1c3b981b70432 0xaac02c40158006 0x542578321003b)) (q (w 0xc00587d70026 0x1c3b9851308ea 0x243c186cd0efe 0x1f5c20c4009813a) (w 0xfcc00f848b093e 0x21c3c1400b8772 0x11cc16c800b0027 0xc05c80070ee6))) (q (q (w 0x13ca005c77f0f22 0xc070824103d6 0x154004816b04ee 0x1c3b980570e6e) (w 0x263bf800b0f22 0x1c3b9851d0f21 0x282004c0090efe 0x6416c83c91146)) (q (w 0x144c00180910266 0x21c3c180070ee6 0x1df2005c0030172 0x1b9c000800b0106) (w 0x17a2005c77f00aa 0x2c366822d146e 0x400484cb0c42 0x263bf80550dce)))))) (q (q (q (q (q (w 0x1e0439380271111 0x91c13787830012 0x112005c77f042a 0x2c122800300a6) (w 0x2e13b800900aa 0x16439b80370559 0xc0038773088e 0x2743bf800b0252)) (q (w 0x4c00180070ee6 0x8a005c0030172 0x134c02a86e70b1a 0x243c0800b0e02) (w 0x4409081568013 0x1c3b980030402 0x111c39b836f0e22 0x1dcc04387830efe))) (q (q (w 0x1b3400180b9000e 0x134c02340098012 0x36042800c8017 0x1b343b1800b0e01) (w 0x194c0dd8691001a 0x3c3de87490e4e 0x1eac3b086210fc2 0xdac3bf84cb0c32)) (q (w 0x400180070ee6 0x1c62005c0550dce 0x2c3c080090036 0x88c0ff8258801b) (w 0x15437388990e02 0x1c642908003026a 0x3e00387730012 0xcc14481bf04b5)))) (q (q (q (w 0x1ac400b82050446 0x148400686cd001e 0x18843f0800b0f02 0x4d437380010996) (w 0x1dcc3bf80090e32 0x602a8003000e 0x1ac440f802b0241 0x2438c844f1142)) (q (w 0x400387730006 0x210404f86b08017 0x1c6409a85230382 0x1c3b980030012) (w 0x34005877c801b 0x1b9c004877f01f6 0x814014400b80aa 0xc0048719026a))) (q (q (w 0xc9c47c80070ee6 0x26c44285231082 0xc38c81350016 0x3ec00080070ee6) (w 0x2402a86e70efe 0x25ec025400b8f02 0x2c3b080010a46 0x1c6409a80310efa)) (q (w 0x1c3b980030012 0x8140e080288017 0x2c0008885064e 0x2438c81350a46) (w 0x1df400180070ee6 0x7fc017400d8062 0x22144208327001a 0xc43be85230016))))) (q (q (w 0xc0048719026a 0x1dfc00080070ee6 0x1484420801c8003 0x1c6400181350002) (w 0x1e4400387730012 0x1c3b981eb0efe 0x1e32000c42f0002 0x57433a802d000a)) (q (w 0x7f408c40038e36 0x1ad4001881f0d6a 0x54c00186b5121e 0x94b0002) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h44 h50 h52 h58 h64 h81 h91 h105 h122 h123 h124 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2097872 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u91 Z1428 91),Z2433,Z3808⟩,⟨Z444,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2815,Z3964⟩,⟨Z702,(R u37 (R u7 Z1971 7) 37),(R Z3236 u64 64),(R Z4060 u115 115)⟩,⟨(R Z1128 u82 82),(R u37 Z2285 37),Z3519,(R Z4160 u115 115)⟩⟩,⟨⟨Z161,Z1529,(R u52 (R u50 Z2554 50) 52),Z3864⟩,⟨Z485,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2893,Z3984⟩,⟨Z791,Z2054,Z3306,Z4085⟩,⟨Z1200,Z2341,Z3596,Z1200⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1547,(R u52 (R u50 Z2658 50) 52),Z3897⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z1867 u116 116),(R u57 Z3001 57),Z4003⟩,⟨Z810,(R (R Z2143 u44 44) u58 58),Z3333,Z4114⟩,⟨Z1226,Z2365,Z3666,Z1226⟩⟩,⟨⟨(R u7 Z341 7),(R u91 Z1584 91),(R u50 Z2760 50),Z3941⟩,⟨(R (R Z646 u69 69) u73 73),(R u37 Z1908 37),(R (R Z3179 u58 58) u64 64),Z4025⟩,⟨(R (R Z1022 u82 82) u116 116),Z2251,Z3425,(R Z4135 u115 115)⟩,⟨Z1326,Z2381,Z3733,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1447,(R (R Z2459 u16 16) u64 64),Z3827⟩,⟨Z452,Z1655,Z2829,Z3970⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1997 71) 101),(R (R Z3259 u123 123) u125 125),Z4064⟩,⟨(R u7 Z1139 7),(R u101 Z2304 101),Z3545,Z4164⟩⟩,⟨⟨Z186,Z1533,(R u52 Z2600 52),Z3874⟩,⟨Z497,Z1788,(R Z2908 u116 116),Z3989⟩,⟨Z797,(R u57 Z2067 57),(R Z3316 u124 124),Z4095⟩,⟨Z1210,Z2345,Z3613,Z1210⟩⟩,⟨⟨(R u7 Z315 7),Z1555,(R u52 (R u50 Z2662 50) 52),Z3907⟩,⟨Z596,(R u37 Z1873 37),(R u57 Z3013 57),Z4009⟩,⟨(R u50 Z879 50),(R (R Z2168 u105 105) u122 122),Z3352,(R Z4122 u115 115)⟩,⟨Z1232,Z2369,Z3690,Z1232⟩⟩,⟨⟨(R u71 Z366 71),Z1589,Z2767,Z3946⟩,⟨Z659,(R u37 Z1913 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4030⟩,⟨(R (R Z1046 u5 5) u17 17),Z2260,Z3434,Z4140⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2388,Z3756,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1472 u30 30),Z2469,Z3833⟩,⟨Z456,(R u37 (R u1 Z1666 1) 37),Z2859,(R Z3975 u115 115)⟩,⟨(R u71 Z740 71),Z2025,Z3292,Z4069⟩,⟨Z1182,Z2329,Z3555,Z1182⟩⟩,⟨⟨Z247,Z1539,(R u52 (R u50 Z2650 50) 52),Z3879⟩,⟨(R u91 Z525 91),Z1822,(R u57 Z2919 57),(R Z3994 u115 115)⟩,⟨Z801,(R u57 Z2080 57),Z3321,Z4105⟩,⟨Z1217,Z2349,Z3617,Z1217⟩⟩,⟨⟨(R u71 Z321 71),Z1563,(R u52 Z2667 52),Z3925⟩,⟨Z602,(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),(R Z4014 u124 124)⟩,⟨(R (R Z938 u17 17) u27 27),(R Z2193 u44 44),Z3375,(R Z4126 u124 124)⟩,⟨(R u57 Z1254 57),Z2373,Z3708,(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z389 1),(R u91 Z1597 91),Z2773,(R Z3955 u115 115)⟩,⟨Z681,(R u101 Z1933 101),(R (R Z3207 u122 122) u125 125),Z4050⟩,⟨Z1089,(R Z2270 u124 124),Z3445,Z4145⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2409,Z3760,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1497 u85 85) u125 125),Z2485,Z3859⟩,⟨Z462,(R u50 Z1726 50),Z2875,Z3979⟩,⟨(R u71 Z748 71),Z2034,Z3299,(R Z4074 u115 115)⟩,⟨Z1193,Z2335,Z3568,Z1193⟩⟩,⟨⟨(R Z270 u5 5),Z1543,(R u52 Z2654 52),Z3883⟩,⟨Z546,(R u52 Z1834 52),(R u57 Z2925 57),Z3998⟩,⟨Z805,(R (R Z2138 u44 44) u58 58),Z3325,Z4110⟩,⟨Z1222,Z2358,Z3647,Z1222⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1580 91),(R Z2722 u49 49),Z3935⟩,⟨(R Z625 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3118 57),Z4019⟩,⟨(R (R (R Z1018 u82 82) u83 83) u116 116),(R (R Z2219 u105 105) u123 123),Z3386,Z4130⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2377,Z3716,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z1627 u16 16) u28 28) u30 30),Z2799,Z3959⟩,⟨Z690,(R u101 Z1939 101),(R Z3232 u64 64),Z4055⟩,⟨(R (R Z1123 u82 82) u85 85),(R Z2275 u124 124),Z3454,Z4151⟩,⟨(R u91 Z1422 91),Z2420,Z3780,(R u91 Z1422 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1434,Z2435,Z3820⟩,⟨Z446,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2817,Z3965⟩,⟨Z704,(R u37 (R u7 Z1973 7) 37),Z3237,Z4061⟩,⟨Z1129,(R u37 Z2291 37),Z3524,(R Z4161 u115 115)⟩⟩,⟨⟨Z164,Z1530,(R u52 (R u50 Z2557 50) 52),Z3866⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2895,Z3985⟩,⟨Z794,Z2055,Z3310,Z4087⟩,⟨Z1202,Z2342,Z3609,Z1202⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1550,(R u52 (R u50 Z2659 50) 52),Z3899⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z1868 u116 116),(R u57 Z3002 57),Z4006⟩,⟨Z875,(R (R Z2164 u105 105) u122 122),Z3337,Z4115⟩,⟨Z1227,Z2366,Z3668,Z1227⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1585 91),Z2762,Z3942⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1910 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4026⟩,⟨Z1025,Z2253,Z3427,Z4136⟩,⟨(R (R Z1335 u82 82) u89 89),Z2382,Z3746,(R (R Z1335 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1469 u30 30),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3828⟩,⟨Z453,Z1656,Z2841,Z3971⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1999 71) 101),(R (R Z3260 u123 123) u125 125),Z4065⟩,⟨(R u7 Z1145 7),(R u101 Z2311 101),Z3547,(R Z4165 u124 124)⟩⟩,⟨⟨Z187,Z1534,(R Z2620 u49 49),Z3875⟩,⟨Z500,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2909,Z3990⟩,⟨Z798,(R u57 Z2070 57),Z3317,(R Z4097 u124 124)⟩,⟨Z1212,Z2346,Z3614,Z1212⟩⟩,⟨⟨(R u7 Z316 7),Z1556,(R u52 (R u50 Z2663 50) 52),Z3909⟩,⟨Z597,(R u37 Z1879 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4010⟩,⟨Z881,Z2170,Z3359,(R Z4123 u115 115)⟩,⟨Z1234,Z2370,Z3696,Z1234⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1590 91),Z2768,Z3949⟩,⟨(R (R Z673 u16 16) u30 30),(R u37 Z1914 37),Z3204,(R Z4031 u124 124)⟩,⟨Z1076,Z2262,Z3437,(R Z4142 u115 115)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2389,Z3757,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1476,Z2482,Z3835⟩,⟨Z457,(R u37 (R u1 Z1672 1) 37),Z2863,Z3976⟩,⟨(R u71 Z742 71),Z2028,Z3293,Z4070⟩,⟨Z1184,Z2330,Z3563,Z1184⟩⟩,⟨⟨Z261,Z1540,(R u52 (R u50 Z2651 50) 52),Z3880⟩,⟨(R u91 Z529 91),Z1825,(R u57 Z2921 57),Z3995⟩,⟨Z802,Z2086,Z3322,Z4106⟩,⟨Z1219,Z2351,Z3618,Z1219⟩⟩,⟨⟨(R u71 Z330 71),Z1568,(R u37 Z2703 37),(R Z3929 u115 115)⟩,⟨Z605,(R u101 Z1889 101),(R u57 Z3112 57),Z4015⟩,⟨Z970,(R Z2194 u44 44),Z3382,(R Z4127 u124 124)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2374,Z3710,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z392 1),(R u91 Z1598 91),Z2793,Z3956⟩,⟨Z683,(R u101 Z1936 101),(R Z3208 u125 125),Z4051⟩,⟨Z1092,(R Z2272 u124 124),Z3446,(R Z4148 u115 115)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2411,Z3762,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z155,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2486,Z3860⟩,⟨Z478,Z1727,(R u52 Z2878 52),Z3980⟩,⟨(R u71 Z749 71),Z2048,Z3300,(R Z4076 u124 124)⟩,⟨Z1196,Z2336,Z3569,Z1196⟩⟩,⟨⟨Z287,Z1544,(R u52 Z2655 52),Z3885⟩,⟨(R (R Z567 u16 16) u28 28),(R u52 Z1837 52),(R u57 Z2928 57),Z3999⟩,⟨Z807,(R (R Z2140 u44 44) u58 58),Z3327,(R Z4111 u124 124)⟩,⟨Z1223,Z2359,Z3661,Z1223⟩⟩,⟨⟨(R u7 Z337 7),Z1581,Z2753,Z3937⟩,⟨Z628,Z1905,(R u57 Z3123 57),Z4020⟩,⟨(R (R (R Z1019 u82 82) u83 83) u116 116),(R (R Z2220 u105 105) u123 123),Z3390,Z4131⟩,⟨(R (R Z1312 u28 28) u58 58),Z2378,Z3718,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2806,Z3960⟩,⟨Z699,(R u101 Z1940 101),(R Z3233 u64 64),Z4056⟩,⟨(R (R Z1124 u82 82) u85 85),Z2276,Z3456,Z4152⟩,⟨(R u91 Z1423 91),Z2424,Z3787,(R u91 Z1423 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1437,(R (R Z2456 u44 44) u64 64),Z3821⟩,⟨Z450,Z1653,Z2821,Z3966⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1974 7) 37),Z3257,(R Z4062 u124 124)⟩,⟨(R u7 Z1132 7),(R u37 Z2294 37),Z3525,(R Z4162 u124 124)⟩⟩,⟨⟨Z184,Z1531,(R u50 Z2560 50),Z3868⟩,⟨(R (R Z488 u66 66) u73 73),Z1765,(R Z2906 u116 116),Z3987⟩,⟨Z795,Z2056,(R Z3313 u124 124),Z4089⟩,⟨Z1205,Z2343,Z3610,Z1205⟩⟩,⟨⟨(R u7 Z304 7),Z1552,(R u52 (R u50 Z2660 50) 52),Z3901⟩,⟨Z574,(R Z1869 u116 116),(R u57 Z3010 57),Z4007⟩,⟨(R u50 Z877 50),(R Z2165 u105 105),Z3339,Z4116⟩,⟨Z1228,Z2367,Z3670,Z1228⟩⟩,⟨⟨(R u71 Z363 71),(R u91 Z1586 91),(R u50 Z2764 50),Z3944⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 Z1911 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4027⟩,⟨Z1032,Z2254,Z3432,(R Z4137 u124 124)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2383,Z3753,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1470 u30 30),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3829⟩,⟨Z454,Z1657,(R (R Z2855 u115 115) u117 117),Z3972⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z2000 71) 101),(R Z3262 u123 123),Z4067⟩,⟨(R u7 Z1149 7),(R u101 Z2317 101),Z3550,(R Z4166 u124 124)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1535,(R u52 (R u50 Z2648 50) 52),Z3876⟩,⟨(R Z514 u27 27),(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z2910 u116 116),Z3991⟩,⟨Z799,(R u57 Z2074 57),Z3318,Z4099⟩,⟨Z1213,Z2347,Z3615,Z1213⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1557,(R u52 Z2664 52),Z3921⟩,⟨Z598,(R u37 Z1880 37),(R u57 Z3106 57),(R Z4012 u115 115)⟩,⟨(R u50 Z882 50),Z2183,Z3372,Z4124⟩,⟨(R u57 Z1242 57),Z2371,Z3701,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1591 91),(R u50 Z2770 50),Z3951⟩,⟨(R (R Z675 u16 16) u30 30),(R u37 Z1915 37),(R (R Z3205 u122 122) u125 125),Z4032⟩,⟨Z1079,Z2264,Z3439,Z4143⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2392,Z3758,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2483,Z3854⟩,⟨Z459,(R u37 (R u1 Z1677 1) 37),(R u52 Z2866 52),(R Z3977 u124 124)⟩,⟨(R u71 Z745 71),Z2029,Z3294,Z4071⟩,⟨Z1187,Z2332,Z3564,Z1187⟩⟩,⟨⟨Z264,Z1541,(R u52 Z2652 52),Z3881⟩,⟨(R u91 Z538 91),(R u52 Z1830 52),(R u57 Z2922 57),(R Z3996 u124 124)⟩,⟨Z803,Z2117,Z3323,Z4107⟩,⟨Z1220,Z2353,Z3619,Z1220⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1569,(R u37 Z2710 37),Z3931⟩,⟨Z609,(R u101 Z1891 101),(R u57 Z3116 57),Z4016⟩,⟨Z982,(R Z2195 u44 44),Z3384,Z4128⟩,⟨Z1288,Z2375,Z3713,Z1288⟩⟩,⟨⟨(R u1 Z395 1),Z1603,Z2794,(R Z3957 u124 124)⟩,⟨Z686,(R u101 Z1937 101),(R (R Z3209 u122 122) u125 125),Z4053⟩,⟨(R Z1098 u30 30),(R Z2273 u124 124),Z3449,Z4149⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2414,Z3763,(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2487,Z3861⟩,⟨Z479,(R u50 Z1732 50),(R Z2883 u64 64),Z3981⟩,⟨Z787,Z2051,Z3304,Z4077⟩,⟨Z1197,Z2339,Z3570,Z1197⟩⟩,⟨⟨Z288,Z1545,(R u52 Z2656 52),Z3886⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z1849,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4001⟩,⟨Z808,(R (R Z2141 u44 44) u58 58),Z3328,Z4112⟩,⟨Z1224,Z2361,Z3663,Z1224⟩⟩,⟨⟨(R u7 Z338 7),Z1582,Z2755,Z3939⟩,⟨Z629,(R u37 Z1906 37),(R u57 Z3124 57),Z4023⟩,⟨(R (R (R Z1020 u82 82) u83 83) u116 116),(R (R Z2222 u105 105) u123 123),Z3412,Z4132⟩,⟨(R (R Z1313 u30 30) u58 58),Z2379,Z3719,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z440,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2808,Z3961⟩,⟨Z700,Z1957,(R Z3234 u64 64),Z4057⟩,⟨(R Z1126 u85 85),(R u37 Z2278 37),Z3458,(R Z4158 u115 115)⟩,⟨(R u91 Z1425 91),Z2427,Z3801,(R u91 Z1425 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z1446 u124 124),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3823⟩,⟨Z451,Z1654,Z2824,Z3969⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1988 71) 101),(R (R Z3258 u123 123) u125 125),Z4063⟩,⟨(R u7 Z1137 7),Z2299,Z3528,Z4163⟩⟩,⟨⟨Z185,Z1532,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3873⟩,⟨Z493,Z1773,(R Z2907 u116 116),Z3988⟩,⟨Z796,Z2057,(R Z3315 u124 124),(R Z4093 u115 115)⟩,⟨Z1209,Z2344,Z3612,Z1209⟩⟩,⟨⟨(R u7 Z306 7),Z1553,(R u52 (R u50 Z2661 50) 52),Z3903⟩,⟨Z581,(R Z1870 u116 116),(R u57 Z3011 57),Z4008⟩,⟨Z878,(R (R Z2166 u105 105) u122 122),Z3351,Z4118⟩,⟨Z1230,Z2368,Z3689,Z1230⟩⟩,⟨⟨(R u71 Z365 71),Z1588,(R u50 Z2766 50),Z3945⟩,⟨Z652,(R u37 Z1912 37),(R (R Z3183 u30 30) u58 58),(R Z4029 u115 115)⟩,⟨Z1038,Z2258,Z3433,Z4138⟩,⟨(R (R Z1337 u89 89) u122 122),Z2385,Z3754,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1471 u30 30),Z2467,Z3830⟩,⟨Z455,Z1658,(R (R Z2858 u115 115) u117 117),Z3973⟩,⟨(R u7 Z725 7),Z2011,(R (R Z3263 u123 123) u125 125),Z4068⟩,⟨(R u71 Z1175 71),(R (R Z2325 u105 105) u125 125),Z3551,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1536,(R u52 (R u50 Z2649 50) 52),Z3878⟩,⟨(R Z519 u27 27),Z1818,(R Z2911 u116 116),Z3992⟩,⟨Z800,(R u57 Z2076 57),Z3319,Z4101⟩,⟨Z1215,Z2348,Z3616,Z1215⟩⟩,⟨⟨(R u71 Z320 71),Z1562,(R u52 Z2665 52),Z3923⟩,⟨Z599,(R u37 Z1885 37),(R u57 Z3110 57),Z4013⟩,⟨(R u50 Z884 50),(R Z2191 u44 44),Z3373,Z4125⟩,⟨(R u57 Z1245 57),Z2372,Z3703,(R u57 Z1245 57)⟩⟩,⟨⟨Z386,(R u91 Z1592 91),(R u50 Z2771 50),Z3953⟩,⟨(R (R Z678 u16 16) u30 30),(R u101 Z1932 101),(R (R Z3206 u122 122) u125 125),Z4033⟩,⟨Z1088,Z2267,Z3443,(R Z4144 u124 124)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2408,Z3759,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1496 u89 89) u125 125),Z2484,Z3858⟩,⟨Z460,Z1712,Z2869,Z3978⟩,⟨(R u71 Z746 71),Z2031,Z3298,Z4072⟩,⟨Z1191,Z2333,Z3566,Z1191⟩⟩,⟨⟨(R Z269 u5 5),Z1542,(R u52 Z2653 52),Z3882⟩,⟨(R (R Z541 u67 67) u73 73),Z1831,(R u57 Z2924 57),Z3997⟩,⟨Z804,Z2124,Z3324,(R Z4109 u115 115)⟩,⟨Z1221,Z2356,Z3620,Z1221⟩⟩,⟨⟨Z334,(R Z1579 u27 27),(R u37 Z2716 37),(R Z3933 u124 124)⟩,⟨(R Z621 u5 5),(R u101 Z1895 101),(R u57 Z3117 57),Z4018⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R Z2217 u105 105) u123 123),Z3385,Z4129⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2376,Z3715,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z1606,Z2795,Z3958⟩,⟨Z688,(R u101 Z1938 101),Z3211,Z4054⟩,⟨(R Z1102 u30 30),(R Z2274 u124 124),Z3452,(R Z4150 u124 124)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2418,Z3778,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z159,Z1528,(R u52 (R u50 Z2553 50) 52),Z3863⟩,⟨Z482,Z1749,Z2888,Z3983⟩,⟨Z788,Z2053,Z3305,Z4078⟩,⟨Z1199,Z2340,Z3589,Z1199⟩⟩,⟨⟨Z293,Z1546,(R u52 Z2657 52),Z3895⟩,⟨(R (R Z570 u28 28) u44 44),Z1851,(R u57 Z3000 57),Z4002⟩,⟨Z809,(R Z2142 u58 58),Z3331,Z4113⟩,⟨Z1225,Z2362,Z3665,Z1225⟩⟩,⟨⟨(R u7 Z340 7),Z1583,(R u50 Z2758 50),Z3940⟩,⟨Z635,(R u37 Z1907 37),Z3158,Z4024⟩,⟨(R (R Z1021 u83 83) u116 116),Z2250,Z3424,Z4133⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2380,Z3722,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z443,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2811,Z3962⟩,⟨Z701,(R u37 (R u7 Z1962 7) 37),(R Z3235 u64 64),Z4058⟩,⟨(R (R Z1127 u82 82) u85 85),(R u37 Z2281 37),Z3501,(R (R Z4159 u115 115) u124 124)⟩,⟨(R u91 Z1426 91),Z2430,Z3803,(R u91 Z1426 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
