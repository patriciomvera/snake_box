import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (lf 286725) (lf 7449600047) (lf 123709622509781) (lf 3178833)) (node (lf 927837191354318982) (lf 9076653869361651925158) (lf 1843297) (lf 13087473688)) (node (lf 1269787) (lf 869299194036617376) (lf 62129722499121) (lf 123157516910646)) (node (lf 11476983971) (lf 15906480269) (lf 141304359002305) (lf 138552693194836))) (node (node (lf 872488965) (lf 62125695672361) (lf 14967070875) (lf 3285391)) (node (lf 369322658980085779) (lf 11946770586) (lf 1594332548849745954) (lf 1597480)) (node (lf 4228128799) (lf 46734143692805) (lf 16510501042) (lf 139650862661696)) (node (lf 11611185285) (lf 53331750363153) (lf 3178761) (lf 139654889193596))) (node (node (lf 581639) (lf 3557187603) (lf 68725718556749) (lf 12885426183)) (node (lf 116560313335940) (lf 69823350956087) (lf 15906726059) (lf 11543314476)) (node (lf 14966841503) (lf 43985364631560) (lf 8389615707) (lf 1597560)) (node (lf 26391030841352) (lf 14698602707) (lf 3195163) (lf 26391030841352))) (node (node (lf 83572078723204) (lf 3557179428) (lf 69825498701911) (lf 15033171975)) (node (lf 118209782161559) (lf 12819292335) (lf 16980484301) (lf 13893009460)) (node (lf 53330676293657) (lf 5436448837) (lf 2089087) (lf 14362001487)) (node (lf 59927477723173) (lf 990910679573217476) (lf 3244351) (lf 59927477723173)))) (node (node (node (lf 9518817198302440767492) (lf 11745452199) (lf 119311374647448) (lf 3162463)) (node (lf 2214731785) (lf 9076653868811560468630) (lf 53332622934048) (lf 116558433779736)) (node (lf 14698111123) (lf 9445602264933327044768) (lf 62129655382064) (lf 139650191573046)) (node (lf 29139809902627) (lf 778319) (lf 141304291885248) (lf 14362280022))) (node (node (lf 4630618117) (lf 35737416572945) (lf 53332555817045) (lf 3187075)) (node (lf 1728659) (lf 68723839311925) (lf 1958055) (lf 14227767336)) (node (lf 4228112407) (lf 14295801989) (lf 8121147447) (lf 1695811)) (node (lf 30239321546787) (lf 101553901283135817486237712) (lf 3195149) (lf 30239321546787))) (node (node (lf 1630343) (lf 1482931) (lf 123709890978005) (lf 1105987)) (node (lf 30238650343447) (lf 69823216672799) (lf 68727060930667) (lf 117659287601196)) (node (lf 6509830175) (lf 876635) (lf 68726792364093) (lf 17047249022)) (node (lf 1342130966160039970) (lf 1744981) (lf 3178789) (lf 1342130966160039970))) (node (node (lf 112159850864772) (lf 12416622757) (lf 69825364418591) (lf 983047)) (node (lf 7895918115861830975622) (lf 9371810785588483047582) (lf 1957999) (lf 12080513076)) (node (lf 123708011454623) (lf 7315497029) (lf 572024230805094462) (lf 917583)) (node (lf 3984766960640735870988) (lf 531476438915366982) (lf 3195205) (lf 3984766960640735870988)))) (node (node (node (lf 1597573) (lf 1450033) (lf 6376104027) (lf 3318163)) (node (lf 5436088337) (lf 106115288703129) (lf 141302345490653) (lf 10201530392)) (node (lf 6241345549) (lf 581699) (lf 1007699) (lf 12885549120)) (node (lf 29139809902597) (lf 1827023) (lf 3187075) (lf 15033368672))) (node (node (lf 1155205) (lf 91880723694654925561987088) (lf 6241869909) (lf 327687)) (node (lf 14295441555) (lf 4094074925) (lf 1925227) (lf 983080)) (node (lf 10805829787) (lf 12027664488512300269574) (lf 2089207) (lf 14228676692)) (node (lf 12282290339) (lf 5839167571) (lf 3260687) (lf 12282290339))) (node (node (lf 22541666230281) (lf 12282388643) (lf 139103322218709) (lf 647175)) (node (lf 47832446984211) (lf 12953575599) (lf 68727060930605) (lf 138550008840236)) (node (lf 2214797329) (lf 1925325) (lf 563017030879117372) (lf 14362001480)) (node (lf 15772000427) (lf 50583239802948) (lf 3227943) (lf 15772000427))) (node (node (lf 9961593105864873607174) (lf 34638307680279) (lf 123710025195735) (lf 17046683655)) (node (lf 17593863946248) (lf 35738356162593) (lf 13503521126143666798638) (lf 105565330604086)) (node (lf 123708011454609) (lf 7315496973) (lf 141304358887615) (lf 16912449615)) (node (lf 1062944631225090188) (lf 122609976631495) (lf 3227975) (lf 1062944631225090188)))) (node (node (node (lf 1597587) (lf 62125695688745) (lf 14967087323) (lf 3178861)) (node (lf 11879587985) (lf 12013887643) (lf 8302034753247350751392) (lf 12080021544)) (node (lf 50579682574348) (lf 1630403) (lf 549504032302579762) (lf 123158187999296)) (node (lf 11611185315) (lf 62127843418185) (lf 3285391) (lf 16912449648))) (node (node (lf 1105927) (lf 106114751766673) (lf 6510321749) (lf 12080021511)) (node (lf 14295670937) (lf 11658900736126696718380) (lf 8255299691) (lf 100067101294636)) (node (lf 10671579287) (lf 44535120453641) (lf 2023607) (lf 15033983072)) (node (lf 22542605918217) (lf 5839151123) (lf 3211543) (lf 22542605918217))) (node (node (lf 79790579942186610048679940) (lf 1482805) (lf 1135028616763703500) (lf 14227767303)) (node (lf 84023517546408279781031942) (lf 106115691372703) (lf 13429788191944845393964) (lf 12080144436)) (node (lf 6509830161) (lf 1925315) (lf 17181941996) (lf 16912449608)) (node (lf 1417261) (lf 14295916741) (lf 3178801) (lf 1417261))) (node (node (lf 1433735) (lf 531458844581576726) (lf 140202699612375) (lf 98966247473176)) (node (lf 14563877015) (lf 35738154827808) (lf 1144045712696787118) (lf 12214460470)) (node (lf 3615787041520735256611) (lf 15906480325) (lf 1153061708849987774) (lf 117661971955796)) (node (lf 4228259887) (lf 9076798002144061571222) (lf 3244363) (lf 4228259887))))) (node (node (node (node (lf 548869) (lf 11879702699) (lf 119311441764505) (lf 3211601)) (node (lf 1187857) (lf 9076653869361651925142) (lf 53332689952801) (lf 10201137176)) (node (lf 1270064574955216914) (lf 1153027620231119024) (lf 62129789829200) (lf 12214730806)) (node (lf 801734203301724323) (lf 1695823) (lf 141304358772929) (lf 139652204838996))) (node (node (lf 2483101701) (lf 35737416605713) (lf 14698569883) (lf 3309935)) (node (lf 1237139) (lf 104465551409306) (lf 1941669) (lf 589864)) (node (lf 6375612447) (lf 11953832472922519257092) (lf 2023543) (lf 589891)) (node (lf 12148056197) (lf 62127843385361) (lf 3227913) (lf 12148056197))) (node (node (lf 1122439) (lf 3691405347) (lf 6241820749) (lf 12886007872)) (node (lf 1237015) (lf 69823350956079) (lf 16040943787) (lf 11543371820)) (node (lf 1318945) (lf 43985364615176) (lf 8523833451) (lf 16912449603)) (node (lf 26391030824968) (lf 14430134419) (lf 3244315) (lf 26391030824968))) (node (node (lf 3020005381) (lf 4026966052) (lf 53332690001951) (lf 15033491552)) (node (lf 118209782145171) (lf 12819292319) (lf 16980484269) (lf 116560312827956)) (node (lf 53330676293649) (lf 6241787981) (lf 69827243663423) (lf 14362992726)) (node (lf 2213825486369090469900) (lf 1761367) (lf 3277119) (lf 2213825486369090469900)))) (node (node (node (lf 1106053) (lf 12819226795) (lf 123159866687640) (lf 3211615)) (node (lf 3288473609) (lf 106115288719541) (lf 436900847076114464) (lf 117657945423896)) (node (lf 119857371898002) (lf 1153027619828400288) (lf 1007735) (lf 12885450816)) (node (lf 29140078338083) (lf 909391) (lf 141304291655872) (lf 138552827412566))) (node (node (lf 4630814725) (lf 62126769446953) (lf 68725987057755) (lf 3219847)) (node (lf 10403111059) (lf 4362575917) (lf 1630375) (lf 14362001448)) (node (lf 6375596055) (lf 954875284410613892) (lf 8523800663) (lf 1597519)) (node (lf 30239724216359) (lf 123159329751244) (lf 3162383) (lf 30239724216359))) (node (node (lf 22541666164741) (lf 12148170915) (lf 139103322218715) (lf 1597575)) (node (lf 47830836387863) (lf 11732417495893667069982) (lf 62129722712109) (lf 123156845821996)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 68727664902236) (lf 647240)) (node (lf 11745468587) (lf 50583239802948) (lf 3195173) (lf 11745468587))) (node (node (lf 112161729912964) (lf 101167217918116) (lf 105784551419033653416149022) (lf 1106040)) (node (lf 1253401) (lf 1581121) (lf 69826572574827) (lf 12080578612)) (node (lf 106113677861009) (lf 5167947789) (lf 572024230804963390) (lf 1695856)) (node (lf 3984766962290204639244) (lf 531476438915366934) (lf 3227973) (lf 3984766962290204639244)))) (node (node (node (lf 1204359) (lf 26941189365801) (lf 6376087579) (lf 3342687)) (node (lf 5436219409) (lf 101717040857240) (lf 123710025179297) (lf 138548666662936)) (node (lf 6241624091) (lf 680003) (lf 1007667) (lf 13893107776)) (node (lf 29140078338053) (lf 1958095) (lf 3195139) (lf 138553498501216))) (node (node (lf 13221601413) (lf 91882494582086001678942224) (lf 8389369947) (lf 1105960)) (node (lf 14295670931) (lf 68723570810925) (lf 7449976939) (lf 16912449576)) (node (lf 10805829783) (lf 963883583311200390) (lf 17114783959) (lf 14362001475)) (node (lf 12282355879) (lf 6107603027) (lf 3293455) (lf 12282355879))) (node (node (lf 40133852274697) (lf 12282388627) (lf 139103322218701) (lf 1695751)) (node (lf 47832447049751) (lf 12953575583) (lf 62129722466349) (lf 139649520484396)) (node (lf 4362346521) (lf 1794255) (lf 68726725247036) (lf 15033172040)) (node (lf 11745452195) (lf 6174711876) (lf 3309863) (lf 11745452195))) (node (node (lf 1187975) (lf 34638307581975) (lf 140202833862875) (lf 17046757502)) (node (lf 2147688456) (lf 35738289143856) (lf 13503584176538449985582) (lf 12214362166)) (node (lf 1335331) (lf 14832771277) (lf 140203773386943) (lf 16913129596)) (node (lf 1062946280693858444) (lf 118211661586583) (lf 3342663) (lf 1062946280693858444)))) (node (node (node (lf 1597603) (lf 62126769446959) (lf 14832853203) (lf 3309933)) (node (lf 14027071633) (lf 12752142506) (lf 9445746397716005191840) (lf 12214255656)) (node (lf 50581561671706) (lf 1728707) (lf 2023635) (lf 12885819456)) (node (lf 12148056227) (lf 62128917192781) (lf 3293443) (lf 17046683760))) (node (node (lf 73735) (lf 1466419) (lf 68725987057741) (lf 12080701492)) (node (lf 14295670917) (lf 1564735) (lf 7449960491) (lf 105564659515436)) (node (lf 12819095707) (lf 44535120437257) (lf 16577650871) (lf 917571)) (node (lf 26940786647049) (lf 14430150867) (lf 3227927) (lf 26940786647049))) (node (node (lf 79791760533807327459983364) (lf 33538661834789) (lf 1826911) (lf 14228185172)) (node (lf 100615582834835) (lf 140200686117047) (lf 16980484331) (lf 13087703092)) (node (lf 6510092321) (lf 1925339) (lf 17181941980) (lf 17046683720)) (node (lf 33538393350181) (lf 121510599237829) (lf 3309873) (lf 33538393350181))) (node (node (lf 1433759) (lf 531454995955236886) (lf 140202699579551) (lf 100065759117336)) (node (lf 12416458905) (lf 141300197744825) (lf 62129856946257) (lf 13893025846)) (node (lf 11208532131) (lf 13758931085) (lf 1153061708313116862) (lf 123159530176596)) (node (lf 7449485359) (lf 9076770979996205891734) (lf 3260747) (lf 7449485359))))) (node (node (node (node (lf 286739) (lf 11879702695) (lf 123709622509721) (lf 3244369)) (node (lf 1140957193) (lf 9076626847213796245654) (lf 53332555735073) (lf 10201194520)) (node (lf 10671579283) (lf 1153027620231119008) (lf 62129789829168) (lf 12214796342)) (node (lf 1351717) (lf 663631) (lf 141304224555201) (lf 123159664394326))) (node (node (lf 4630585349) (lf 62126769446957) (lf 999920078253867162) (lf 3342703)) (node (lf 1269907) (lf 35738221977645) (lf 15839297700) (lf 647208)) (node (lf 2080595991) (lf 11953868503918561476612) (lf 8523817079) (lf 1597512)) (node (lf 810742502000967812) (lf 62128917192721) (lf 3326217) (lf 810742502000967812))) (node (node (lf 1237127) (lf 3691405331) (lf 8389369941) (lf 548871)) (node (lf 17044108140563) (lf 69823350956063) (lf 130857723322538) (lf 13892943916)) (node (lf 2214846489) (lf 647245) (lf 8523833435) (lf 16913031292)) (node (lf 1400875) (lf 14698569875) (lf 3277083) (lf 1400875))) (node (node (lf 5167751181) (lf 12416622771) (lf 69825498701855) (lf 917511)) (node (lf 118209782210711) (lf 17114325175) (lf 15906480301) (lf 117659824472116)) (node (lf 106113677910169) (lf 7315529805) (lf 69826438225983) (lf 15033172047)) (node (lf 3984766962290204688420) (lf 52232641470487) (lf 3350935) (lf 3984766962290204688420)))) (node (node (node (lf 1204357) (lf 16040452267) (lf 123159866671256) (lf 3244383)) (node (lf 5435957257) (lf 101717107974297) (lf 53332622835744) (lf 123155503644696)) (node (lf 4093911067) (lf 1597507) (lf 974931) (lf 13087801408)) (node (lf 29140078370853) (lf 1712335) (lf 141304157438144) (lf 139652339056726))) (node (node (lf 306264566675865605) (lf 62125695639569) (lf 6510321755) (lf 10200743943)) (node (lf 14161240211) (lf 68723839311917) (lf 16040648871) (lf 15033172008)) (node (lf 6375858207) (lf 1630279) (lf 8523800631) (lf 1695939)) (node (lf 10846892702916925472774) (lf 114912791199888) (lf 3211535) (lf 10846892702916925472774))) (node (node (lf 40133852209157) (lf 12148170899) (lf 139103053766869) (lf 589831)) (node (lf 47832447000599) (lf 11732696719070564040734) (lf 68726792478765) (lf 11543642156)) (node (lf 53328528793625) (lf 1695949) (lf 68727664902204) (lf 1695816)) (node (lf 11611234467) (lf 6174711890) (lf 3309861) (lf 11611234467))) (node (node (lf 385041) (lf 1499191) (lf 105785658228184424664121374) (lf 16912449543)) (node (lf 2147688470) (lf 35738356260913) (lf 69826572574767) (lf 138550545711156)) (node (lf 123705863905425) (lf 7315628109) (lf 572024230268092478) (lf 983119)) (node (lf 130304007577771) (lf 531472590289027094) (lf 3342661) (lf 130304007577771)))) (node (node (node (lf 1335431) (lf 35737416622125) (lf 6107586587) (lf 3228003)) (node (lf 14026940557) (lf 105565532897432) (lf 141302345474265) (lf 139648178307096)) (node (lf 6241624097) (lf 811075) (lf 811091) (lf 116561118134336)) (node (lf 10773096719422698307588) (lf 1712209) (lf 3227907) (lf 139653010145376))) (node (node (lf 1351813) (lf 91882494649641645491191824) (lf 53332555767885) (lf 11543085063)) (node (lf 12147957893) (lf 8389107765) (lf 7315742819) (lf 17046683688)) (node (lf 12819112095) (lf 44535120453701) (lf 17114783927) (lf 14362894422)) (node (lf 819750800901554310) (lf 5704933395) (lf 3326223) (lf 819750800901554310))) (node (node (lf 40134926016521) (lf 1466531) (lf 139103053717709) (lf 1105999)) (node (lf 84022336846697872777953286) (lf 17114341567) (lf 68726792233005) (lf 100067638165556)) (node (lf 6509830169) (lf 1925327) (lf 141304224653533) (lf 917576)) (node (lf 15771984035) (lf 121510599237843) (lf 3195179) (lf 15771984035))) (node (node (lf 1695889) (lf 279253416822489110) (lf 140202833862871) (lf 10200875032)) (node (lf 10805780631) (lf 35738289143840) (lf 17114718443) (lf 13087719478)) (node (lf 2617548835) (lf 14027432077) (lf 1153061708850118878) (lf 17046683727)) (node (lf 1433647) (lf 9076798002144061571270) (lf 3162443) (lf 1433647)))) (node (node (node (lf 873787397950718084) (lf 35737416605737) (lf 14832853147) (lf 3162479)) (node (lf 7674638256168252833928) (lf 12752142490) (lf 9445746397716005126304) (lf 12885426216)) (node (lf 50581561622540) (lf 1613893) (lf 2023603) (lf 12885884992)) (node (lf 99517413499013) (lf 53331750395921) (lf 3326211) (lf 16912449656))) (node (node (lf 188423) (lf 3691421747) (lf 6510321741) (lf 12214255623)) (node (lf 98966248243332) (lf 35738356211759) (lf 4501501009324950700074) (lf 11543273516)) (node (lf 14966579355) (lf 43985364631620) (lf 8523849851) (lf 1597552)) (node (lf 26391030841380) (lf 14698586323) (lf 3277079) (lf 26391030841380))) (node (node (lf 79791760605864921497911300) (lf 32988906012708) (lf 53332690034775) (lf 14362001415)) (node (lf 100615985504407) (lf 140200686117039) (lf 15906726061) (lf 12080185396)) (node (lf 35736342700049) (lf 1053962173398220994) (lf 16980476124) (lf 14227767375)) (node (lf 59926672416805) (lf 14832836821) (lf 3195197) (lf 59926672416805))) (node (node (lf 1695903) (lf 531458844581478422) (lf 8265145767599913156766) (lf 105563317338136)) (node (lf 14564139161) (lf 141300197695665) (lf 62129856946225) (lf 116560447045686)) (node (lf 11476967587) (lf 15906611405) (lf 1148553160883421374) (lf 14227996756)) (node (lf 4228243495) (lf 9076798002144061472918) (lf 3293515) (lf 4228243495))))) (node (node (node (node (lf 548899) (lf 16040468655) (lf 123709622493337) (lf 3342673)) (node (lf 5435957261) (lf 9076653869361651826838) (lf 53332622934096) (lf 13892780056)) (node (lf 14698143899) (lf 1153027620231053472) (lf 62129789599792) (lf 138550679928886)) (node (lf 24741763391523) (lf 647239) (lf 141304291885280) (lf 14362214486))) (node (node (lf 2483134469) (lf 62125695672337) (lf 1810525) (lf 3252619)) (node (lf 1466515) (lf 4362575925) (lf 2023663) (lf 1695784)) (node (lf 6375596059) (lf 14295867589) (lf 8121147479) (lf 647235)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 3178765) (lf 1368103))) (node (node (lf 1368199) (lf 12282405043) (lf 8389369933) (lf 1597447)) (node (lf 30238247673875) (lf 69823216672815) (lf 1941613) (lf 116559775957036)) (node (lf 4362346527) (lf 876621) (lf 2072701) (lf 17046683715)) (node (lf 1342097980676988962) (lf 8043744303020015894674) (lf 3326235) (lf 1342097980676988962))) (node (node (lf 9887797121270329483268) (lf 12148170917) (lf 69825364451415) (lf 1106032)) (node (lf 6715326495144419672198) (lf 17114325167) (lf 139104127393965) (lf 123157382692916)) (node (lf 123705863954585) (lf 6241755205) (lf 572024230805094494) (lf 15034081376)) (node (lf 3984766962290204688396) (lf 47834326425623) (lf 3178821) (lf 3984766962290204688396)))) (node (node (node (lf 1335429) (lf 16040583343) (lf 1794139) (lf 3277151)) (node (lf 3288604689) (lf 106115288719513) (lf 53332488618016) (lf 10201464856)) (node (lf 6241394715) (lf 565315) (lf 974899) (lf 12885491776)) (node (lf 24741763391493) (lf 1695943) (lf 3162371) (lf 15033303136))) (node (node (lf 1122437) (lf 62126769446929) (lf 68725718605909) (lf 10201653272)) (node (lf 12147957907) (lf 8389140541) (lf 135255903748262) (lf 917544)) (node (lf 3468267126628559306774) (lf 12027628456416746422278) (lf 7986667575) (lf 14227767363)) (node (lf 10846928735012479320070) (lf 1728595) (lf 3244303) (lf 10846928735012479320070))) (node (node (lf 40134925950981) (lf 1499315) (lf 123709890928845) (lf 1105992)) (node (lf 30238650327059) (lf 12953575607) (lf 68727060930637) (lf 11543707692)) (node (lf 53330676293663) (lf 1679555) (lf 68727664771132) (lf 14227767368)) (node (lf 129204227498147) (lf 5704925252) (lf 3211559) (lf 129204227498147))) (node (node (lf 647215) (lf 34638307680295) (lf 105785658223678075989245982) (lf 16912539772)) (node (lf 1677901832) (lf 35738356260897) (lf 69826438324271) (lf 139650057355316)) (node (lf 123708011454617) (lf 6241755149) (lf 572022031244836926) (lf 1695864)) (node (lf 1062946280693907620) (lf 531476438915268630) (lf 3211591) (lf 1062946280693907620)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 4501428942933745877018) (lf 3342691)) (node (lf 11879456905) (lf 105565532881048) (lf 9445746397716005191888) (lf 11543085096)) (node (lf 32987496529932) (lf 1614019) (lf 679987) (lf 117660629778496)) (node (lf 99517413499043) (lf 53331750395977) (lf 3252619) (lf 983152))) (node (node (lf 1613957) (lf 106114751783085) (lf 68725987057749) (lf 11543830572)) (node (lf 14295441541) (lf 8389107757) (lf 7449960547) (lf 98967589650476)) (node (lf 14966595743) (lf 40136939708425) (lf 2023639) (lf 15033172035)) (node (lf 26940786663461) (lf 6107619411) (lf 3162391) (lf 26940786663461))) (node (node (lf 40134926082057) (lf 1466515) (lf 1008927827197329612) (lf 1695879)) (node (lf 84023517438318590189256710) (lf 106115691372719) (lf 13429734148749316948012) (lf 105565196386356)) (node (lf 4362346513) (lf 1794243) (lf 140754468831452) (lf 983112)) (node (lf 1053937981860438178) (lf 121510330785989) (lf 3309867) (lf 1053937981860438178))) (node (node (lf 1302663) (lf 531458844581576742) (lf 140202833862815) (lf 94568200896536)) (node (lf 12416393367) (lf 35738289045536) (lf 17114718383) (lf 12214403126)) (node (lf 6644080675) (lf 14832738501) (lf 1153061708850118846) (lf 17047347326)) (node (lf 3288719399) (lf 8191327264458147414166) (lf 3195211) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 26941055115281) (lf 14967070931) (lf 3211631)) (node (lf 1204243) (lf 12752076954) (lf 9445746397715736690848) (lf 548904)) (node (lf 2214846487) (lf 46734412161093) (lf 1728691) (lf 138551351017536)) (node (lf 12148121765) (lf 62128917192777) (lf 3350935) (lf 17046683768))) (node (node (lf 319495) (lf 3557187619) (lf 8389402717) (lf 12214919222)) (node (lf 116558434287748) (lf 35738356211743) (lf 16040960235) (lf 13087637548)) (node (lf 14966579351) (lf 40136872591368) (lf 8389615723) (lf 983107)) (node (lf 22542538801160) (lf 14295916691) (lf 3326231) (lf 22542538801160))) (node (node (lf 79174032212100) (lf 4026966066) (lf 69825498701915) (lf 14362402902)) (node (lf 118208171548823) (lf 140200686117023) (lf 139104127639725) (lf 12080242740)) (node (lf 53328528744465) (lf 1679437) (lf 140754468831452) (lf 14228774996)) (node (lf 59927477755949) (lf 14832804037) (lf 3211583) (lf 59927477755949))) (node (node (lf 1695919) (lf 7010591510958326464662) (lf 9371954918371161129118) (lf 10201096216)) (node (lf 7969822190145161576584) (lf 141300197695649) (lf 62129856716849) (lf 117659958689846)) (node (lf 12013838499) (lf 14832738445) (lf 141304359002337) (lf 14228062292)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 3342667) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9e23d1c22505e5 0xafc3d2c3eb0a2e 0xfb23d3c0d308c6 0x723d4c52f019a) (w 0x18a42ec435986b2 0x189c2fc47ab8b56 0x1eb6004834b0b2a 0x16523d7c23d04bd)) (q (w 0x16b22cac0090b2e 0x2403885930c56 0x1ec61e285208b2f 0xf3a3d9c16105e9) (w 0x5c404047b5863a 0x63412e47b782d2 0x1eee21f84888f73 0x167e038859f0b69))) (q (q (w 0x18a42d045b58be6 0x1ef6038805d0b56 0x153a0b6c16d0101 0xeec1fa47bf888a) (w 0x1f0e0a982f88f83 0x118424447c5843a 0x4e405580e68f8f 0x1f2e29b85208f93)) (q (w 0x12223e6c3290949 0xfea3e7c43902b6 0x18ac2fb47d18776 0x1c41a585ad0fa7) (w 0x1f5e09e810a8fab 0x1c622dbc6290b6d 0x1d7c04047d98afe 0x1cc400e47db8cb6)))) (q (q (q (w 0x175631585d48e63 0x17023eec4e30ab1 0x10e41e945c18c56 0x1f8629983f88fbf) (w 0x9aa3f1c3b1079d 0xb5414e47e58496 0xa1e28e82868fcf 0x15da3f4c2d30101)) (q (w 0x9823f5c2db0a6a 0x12b42be47ed847a 0x1fbe288854e895b 0x155a3f8c53b07f1) (w 0x1fd626387f3884e 0x1b423fbc19704d5 0x7ba3fcc2a50552 0xaa434947fb839a))) (q (q (w 0x1ffe16782828ffb 0xa0a400c437091d 0x1ffc35d480385ca 0x11842b548058d72) (w 0x1fa616887e8900f 0x15e2404c2bb0539 0x15fc405c4750a66 0x203e170829a901b)) (q (w 0x1562408c5f70695 0x72c40748138b02 0x2056289854e901f 0xfe240bc23d0d35) (w 0x144c2b54819875e 0x142c2b6481b8a1e 0x145c1e7456d8ade 0xec41f5456f84be))))) (q (q (q (q (w 0x207e29e854c903b 0x8bc410c3a50a11 0x209631585929047 0x16462c885f50695) (w 0x152c2fac5110799 0x2641038080904f 0x20a616082f2840f 0xf82415c0dd0101)) (q (w 0x264040482d864e 0x16c431085e2905f 0x20c603882cd0bc7 0xa44419c24904d5) (w 0x29420e810a906b 0xdf4260835c906f 0x20ee159825c9073 0x20f612782cf0539))) (q (q (w 0x20fe01e803f04f5 0xd02420c0cd0f19 0x59c0b64843873e 0x5b60e881f082cf) (w 0x3ba422c32d095d 0x16642fd484780ae 0x63c0e145998696 0x212619384a48bf7)) (q (w 0x12922afc4e70abd 0xc74252484b86f6 0x3ca427c185109b 0xc741e9485180ae) (w 0x21560aa885090a7 0xfea42bc16101d9 0x54c17a485981c2 0x17e62fc834a90b7)))) (q (q (q (w 0xa1242ec5290e11 0xe7c247485f81c6 0x218e10e82f890c3 0xbe2432c3b10799) (w 0x18a42d5486782b6 0x219a434c0710c02 0x16b4038486b844a 0x21b611282f88b5b)) (q (w 0x1c2437c155091d 0x8c611887ab8f56 0x21c611c82370101 0x21ce066852f04f1) (w 0x98443ac5170799 0x21e626384a490ef 0x21ee1e9854b063a 0x21f602b839f0685))) (q (q (w 0x21fe06480c70b2d 0x21ea440c23d1075 0x10dc1e6487b8bea 0x22161d083409107) (w 0x1572443c23d04f5 0x17fc1a54889898e 0x222e15487208bff 0x97a446c43f0a9d)) (q (w 0xdfc034487590ea 0xff41e0847e911f 0x106c41c489187f6 0x20e618d855b0ab2) (w 0x168a449c5310a41 0x33407745a38c4e 0x17ae31385ea912b 0x163e314858f0011)))))) (q (q (q (q (q (w 0xfa244bc53d0ad5 0x75a44cc3b708ba 0x116c1fc489b8986 0x205412f489d8186) (w 0x228629e854e913f 0x1ee2451c50f04bd 0x142240ac2b3102a 0xec41f648a5873e)) (q (w 0x153c28883ca914f 0x154c26886ae9153 0x22b6127829c9157 0x205a457c4d10aa5) (w 0x205e131825f031a 0x202458c23d0f71 0x152a16bc2d905ae 0xb5418342d98a22))) (q (q (w 0x22d615a88749167 0xaec44b86730fd1 0x149c29486fe916f 0x22ee20e829c9173) (w 0x16c242ec52510b9 0x178c03845b18c42 0x172e31585ca8bc7 0xfde1fb851b07f9)) (q (w 0x22ca1fec2b504bd 0x13d42bb46218b06 0x22f629b84ae9167 0x22fe32f845b07ed) (w 0x2306243833507d1 0x220a461c4e90a05 0x13740f848c58a1a 0x23260d388bc918f)))) (q (q (q (w 0x1f52465c3b30799 0xfe2233c46908ce 0x14c42bc48cd8a6e 0x234621388b4919f) (w 0xa6a469c10b0539 0x12fc26085770a3a 0x235e43286c891ab 0x152a46cc2b50f5d)) (q (w 0x74414d48db8a7a 0x9fa46fc24f11bb 0x23861278045008e 0x227a471c0e107ed) (w 0x10642bc48e5856a 0x93c29c828291cf 0x14ec072828291d3 0x23ae26486cc81cb))) (q (q (w 0x9b429d80e11009 0x201612786bb051e 0x187a476c1850fd9 0xd2c27885f70c56) (w 0x23be0e781828bef 0x185a478c1cd0535 0x24250859d0bca 0x10dc16c88828c2f)) (q (w 0x22d622288b485b3 0xa0a256c4ad0511 0x10dc43b48f381c6 0x23de11e827691eb) (w 0x15f247cc4370a95 0x131c16c48fb88b6 0x23f621b886485b3 0x1f5247fc1cf03dd))))) (q (q (q (q (w 0x140c28484eb045a 0x240e18a85189203 0x22482c5390a41 0x1f4c30545938b26) (w 0x21e447c47d38696 0x220c1e98511063a 0x178c1654907886e 0x1414096822d0bc7)) (q (w 0xed428c49098ace 0x141410c89089217 0x6442ca49098ad2 0x15f2486c241047e) (w 0x20942dc490f8a6a 0x16c403848258012 0xec406683ea8b63 0x244e2fa854e9223))) (q (q (w 0x226a3e4c0450f91 0x10c030420d841a 0xcce18c833280c3 0x13e223ec39108f9) (w 0xc6c1e344f98726 0x11fe1c8847e878f 0x39a0dac0470369 0x11407440e7808a)) (q (w 0xeae1c683aa81d3 0x17a1d6c38d0759 0xc5c195405f8086 0x1fde12587f68657) (w 0x243a103c393040d 0xf406b489b85ca 0x36601e80d881af 0xcba1d3c385074d)))) (q (q (q (w 0x104198432f8082 0x16601d80588663 0x17202dc03b00b5 0xc3c192405d8076) (w 0x11b61c4846c864b 0x11ba235c38908d5 0xe2c279446f8712 0x13c61c584f089e7)) (q (w 0xea2191c30f0645 0xc5425043a9870a 0x6b601f81ac862b 0x6ba06ac03d01a9) (w 0x93c40741af807e 0x5b626f816c8943 0x17da3dec03b0f79 0x14bc3d345f78716))) (q (q (w 0x203e01e887e8f4f 0x222cec59d0011 0x16bc03840098b36 0x16ae2d580708b37) (w 0xd2a038c5b300e1 0x185418a434b8bfa 0x16be3148608862b 0x16aa2d9c6290c39)) (q (w 0x18ac2d445ab8c52 0x177631585dc8b53 0x164a2f4c62b0bd1 0x18ac40845938c56) (w 0x17c631385f08bfb 0x17422ddc6270b75 0x189c18a45d18c4e 0x263088008862b))))))) (q (q (q (q (q (q (w 0xd2a038c61100e1 0x17942d2434b8c22 0x16fe2f285be8b4b 0x16722e3c5e50b8d) (w 0xc5c00e459d8bca 0xd3e1a7801c862f 0x7218dc31b0039 0xc6400e430d861a)) (q (w 0xd5e1ab801c8633 0x722f2c6470039 0x1cb400e46098e56 0x1856392801c8c23) (w 0x7230ec6bf0039 0x1d2400e46278d42 0x18ae39a801c8c53 0x72323c6db0039))) (q (q (w 0x1bd400e46a18e1a 0x1b6e3a0801c8d7f 0x72340c6810039 0x1ce400e46f58e8a) (w 0x7639e801c8e1b 0xd7200cc01906b9 0x6c1ae40118022 0xd76325835c8037)) (q (w 0xcc2197c311065d 0xe1c19743318622 0xcc61c38330865f 0xcca308c6570c21) (w 0x19241864333871e 0xc660248318861b 0x18222f2c0390bc9 0x195c1ae46098caa)))) (q (q (q (w 0x1856327861486bb 0x189a30ec6370c39 0x19cc31446278c66 0x18ae32f862a8c53) (w 0x191a31bc65b0e61 0x190c35046478c76 0x196e31f86be8c97 0x1a02350c66b0db5)) (q (w 0x19bc37a46818c5e 0x198e331870c8d7f 0x244200ec6670039 0xcc03446db8a5e) (w 0x734308808080d3 0x6431b46f58396 0x1c9608483568e1b 0xd5c39282570541))) (q (q (w 0x1cb611e82788e57 0x107439582550541 0x111c29f85f88e57 0x1cc62a9854d0866) (w 0xa6a39ac51d0539 0xa7239cc24f05ca 0x41c41e47258e4a 0x8fc12085948e7b)) (q (w 0x95c12a83568e83 0x42423884248e8b 0x20461df83e08e93 0x21fe12b88dd0031) (w 0x21c4488c0dd11d1 0x2456167828f0602 0x184a48bc4f50989 0x13243ea49198b3e))))) (q (q (q (q (w 0x19842cb491b8436 0x165a48ec7370eca 0xcc248fc6a50d3e 0x6fa2dac3870b6a) (w 0x702490c1a9030e 0x248e40781ab0426 0xf4a492c2210a11 0x6a440749278642)) (q (w 0x6c00c86a09253 0x24a60d589289257 0xc84027818f0059 0x6c386492d80c6) (w 0x210e02b88428e1b 0x1872497c4c70a11 0xc6a498c0190036 0x1241e083c30036))) (q (q (w 0x1f52499c3f707f2 0x92c35f49358736 0x1c431184f0926f 0x24ee11587969273) (w 0x6c00c80110c95 0x640088646927b 0xed41e6493f8036 0x24c600889309283)) (q (w 0x250e1da80c70141 0x70a4a2c8550ead 0x57c079494780ae 0x11943ea494980a2) (w 0x44495494b88be 0x156a4a6c4e11257 0x17c4197494f8b02 0x14ac40349518b36)))) (q (q (q (w 0x254e27585fc900f 0x17fa4aac4e90a09 0x9aa4abc429086a 0x3c05f4959848e) (w 0x10e41e6495b802e 0x257e0b082f692bb 0x6c00880190cb5 0x30c07749618df6)) (q (w 0x91c0e081a7050a 0x24fe370893e92c7 0x166a4b2c4e109b6 0x3624b3c2c3058a) (w 0xec077496988ca 0x1c4c49e496b807a 0x25b60618288927b 0x10c41e6496f834e))) (q (q (w 0x25ce0c6826292e3 0x1572386c0110e19 0x14ac3c4497589b6 0x25e60cf826a92ef) (w 0x25f6123897b8516 0xbe24bfc0a90a41 0xbec14449818456 0x10a41e64983850a)) (q (w 0x30c07649858766 0x123427f856c930f 0x262e0b082f89313 0x131c461498d8456) (w 0x6c00c86269187 0x10324c7c6a70022 0x13b42b449918902 0x14141cd89529327)))))) (q (q (q (q (q (w 0xc4c48149538a12 0xe2c1c485669207 0x265e0d781c0932b 0x266609081230ad5) (w 0xf341e783670645 0x16b42f38593076a 0x209406c499b8b56 0x26761d883b5104b)) (q (w 0x15844cfc4810b15 0xecc20883cc9343 0x52c09580ec9347 0x269e305846a934b) (w 0x1b4c4d4c4e30ab9 0x26b64d486ba9357 0x1c6c4d7c5810f35 0xc4c18783ce9363))) (q (q (w 0x12c0d781be9367 0x268e4d1846a936b 0xf324dbc19f0d95 0x16143c749b9822a) (w 0xf341b383ce9377 0x1dd42c08710937b 0x141c1cf8322937f 0x12c01581c29383)) (q (w 0x271644485049387 0xe7c0e081ff0a0d 0xf4a4e3c21900ae 0xe2424649c986d2) (w 0xc6c29049cb870a 0x273e0b089ca939b 0x1b324e8c22b05ed 0x12c07949d389c6)))) (q (q (q (w 0xd8c1b083d293ab 0xe141c5850693af 0x276e2bf878e93b3 0x1f6439049dd8f36) (w 0x16042c287948fb3 0x27860ae80f293bf 0x278e01e803b01e1 0x12224f2c2eb0b15)) (q (w 0x15c0df49e78852 0x6f401181c093d3 0x27b60ad82f493d7 0x14244a983a50b59) (w 0x69c0c281bc92a7 0x27c60ac848e93df 0x27824f9c4e30949 0x16544b349e180a2))) (q (q (w 0x27d611f82410322 0x5344fbc12901d9 0x91c145826a93f3 0x27f63a085f893f7) (w 0x27fe16482c70b59 0x2806110822b0d75 0xc1a501c5290da9 0x1440e14a058422)) (q (w 0x2076293881c940f 0x6c00880190039 0x282e2708a098ed6 0x3ca506c4e71411) (w 0x1c32507c05102a2 0x6435f470d8ebe 0x28463b9801b0022 0x702434c869074d))))) (q (q (q (q (w 0x5d40e0496f92de 0x25bc0784a138386 0x285e0ae859a942b 0x9e250cc0570eb1) (w 0x6f2494c2771252 0x17ea50dc1870352 0x286c2ca85fb8096 0x287e1e08520943b)) (q (w 0x202a510c19b0c4d 0x1af43ea4a2385b6 0x1292512c6c30c6a 0x131c2a48a2790a6) (w 0xe141c585029453 0x28b630083a69457 0xc8a41fc83f0c79 0xc3c1e549c39386))) (q (q (w 0x93432d4a2f8626 0xe141c484869463 0x1104267854a9467 0xc040728870946b) (w 0x28e62758568946f 0x28ee10c81ab0381 0x1d3c18e8057067d 0x3240784a3d894a)) (q (w 0x57417c4a3f829a 0x1f52521c2291483 0x1f52522c6610e6e 0x15a2523c6710e8e) (w 0x186c26b44ef89de 0xe7c341434b8696 0x85c16182f289af 0xed412285188c37)))) (q (q (q (w 0x27fc4c987d49493 0x10dc45049938bfa 0x1c42e981ae9497 0x69c1404a4d807e) (w 0x47c4284a4f837a 0x7ec2fb4a51908e 0x2956019832a94a7 0x12222dfc5bf0c25)) (q (w 0x244a52bc11f0256 0x1d945224913888a 0x296621b854e948b 0x148252dc4451141) (w 0x14621e2c3c5049a 0x57c4004a5d896e 0x8ac3e14801874a 0x29860d1861c94bf))) (q (q (w 0x1f52531c42f0a9d 0x29961e98985063e 0x299e29584610acd 0x29a612182450b25) (w 0x29ae1288253062d 0xa120eac1d50305 0x20aa536c247051a 0xb5c14082830366)) (q (w 0x144c2b442d7851e 0x29be09980e69057 0x2276076889d0911 0x2fa3ffc24f0ffd) (w 0xce42834a71806a 0x29d60c081d694e7 0xf3a478c25511e1 0x82453a4a778056)))))))) (q (q (q (q (q (q (q (w 0x29e60a782f494eb 0x104c08d4a7b857e 0x29f602b83428827 0x29fe0cc81a106b1) (w 0x3b2540c22b128d 0x56c2474a8382aa 0x8844a34a85873e 0x2a262888a66950f)) (q (w 0x141a545c44d0ab5 0x16742f64a8d873e 0x145c28689288bdb 0x21cc28b83ea9253) (w 0xe9449a4a8f819a 0x2a462a287d4926b 0xbda549c3bb07c1 0xfa254ac2c30436))) (q (q (w 0x150c5484a978762 0x147c0a080e49523 0x5061fb83fb1122 0x254c49a836d090d) (w 0x13b427585450faa 0x15b4403814f02c6 0x150c2b44a9985ee 0x123254dc4ff126a)) (q (w 0x6c41444a9d873e 0xbca54fc2510a72 0x6145404aa1855a 0x2a960aa87ba9547) (w 0x98c486c90d04bd 0x13b427587d4954f 0x2aae29f854c9553 0x246e10d891b0faa)))) (q (q (q (w 0x20c2555c4c91555 0xbe417981fd0296 0x15e2556c1c11486 0x1d0412f4aaf826e) (w 0x3a41444ab18b36 0x8a40b182f89567 0xaf40b187d4956b 0x2ade17982f914f6)) (q (w 0x6de13b81b704b9 0x15341b6842b0bf1 0x15042a74ab98a9e 0xbca55ec42b1577) (w 0x9ea0dbc23d036e 0x29a42d64abf94d2 0x2b0e21b84889583 0x6e40774ac582c2))) (q (q (w 0x6ac0d48596958f 0x11a623488968b2f 0x1fbe21b87ef1105 0x2b2629f84cd0a99) (w 0x2b2e04680890919 0x81a566c0250649 0x14d41828303155e 0x14cc1fa4aaf85b6)) (q (w 0x22c4184acf88ea 0x2b4e21c887495a3 0xb742bb4ad5854e 0x14e416b42dd89ee) (w 0x117622e88c085af 0x2b5e216845f090d 0x2aea56cc5130a99 0x14c416e4abb8866))))) (q (q (q (q (w 0x239621f88e485bb 0x38429d84030fa1 0x2b761cf848695b7 0x2b7e216845f0911) (w 0x972563cac704f5 0x63434d4ae1847a 0x1f960cd87e495c7 0x287a1c0c3811095)) (q (w 0x138c409484b8a66 0x20be098882e95cb 0x25363b784db1299 0x2b9e29282c10ad5) (w 0xbca13fc28704fd 0x2ba615482878456 0x217a575c2490539 0x14f4446485f84a6))) (q (q (w 0xad4153871e911b 0x2bbe128831895db 0x3fa578c44510c9 0x6c4142402f805e) (w 0x11cc2bc4af384a2 0x13602680f295eb 0x214209cc13901d1 0x13fc25e4af782c2)) (q (w 0xe442ba44bd926a 0x11942b54af98726 0x82e10581d695f7 0x2bf61f080b3062d) (w 0x115a57fc4270ab5 0x2ac09c4b0186b6 0x2c0e268881e8273 0x2c160aa843f091d)))) (q (q (q (w 0x2c1e02280470509 0x15da580c3511601 0x14f42b34b0985ca 0x2c3601b832a9617) (w 0x123a587c3a10919 0xffa1d0c3a102c6 0xa0a588c3c301c6 0x2c4e127883d0272)) (q (w 0x2c4a199c0490665 0x136c2ac4b13859e 0x2c5e29d8138962b 0x2c66167824f0501) (w 0xd6c392820b0541 0x42412b8017001a 0xa840be81d68417 0xeec3c442d185a2))) (q (q (w 0xaa444f47258efe 0x140425e4b1b886e 0x6c00c8628897b 0xe7c19e45018eee) (w 0x2c7e0668a82963b 0xa82590c4df0ab1 0x109c1e54b2383a2 0x1440258ac0964b)) (q (w 0x1ddc00885009583 0x23fe0cc88fe8a03 0x24aa034c37b00d1 0x1b14498492b8ede) (w 0x1f664ef87d89263 0x28324efc4db1415 0x14ec5884a0b89be 0x217e29d885e941b)))))) (q (q (q (q (q (w 0x1d22505ca0b0d99 0x1042da47498786 0x75612a81d48b6b 0x23fa42cc53b10b1) (w 0x9144a148ff89ba 0x298e2a08a629287 0x291a48fc631123d 0xf44ce4a478eea)) (q (w 0x252e1c4894a933b 0x2a3a233c38908cd 0xc4c4944a8f8a5e 0x165e01f85969253) (w 0x24d23d2c52f0f49 0xe2c5544935870a 0x2b0601d8ac09553 0x1172588c2a710cd))) (q (q (w 0x28bc532445d876e 0x12f61c284bc94cb 0x264a480ca2b1201 0x26cc4cd4993932a) (w 0x246e117891a9337 0x2a62484c9951211 0x4c1054a9988c2 0x2676189899c8417)) (q (w 0x2a6a4c9c52d1325 0x101424d4a9b870a 0xa3c1414b2788ea 0x6440c485949653) (w 0x2cb602b80f09657 0x362597c43b0aa5 0xa6a598c5b10b7a 0x1440784b338982)))) (q (q (q (w 0x159a59bc15f166b 0x28c259cc56b0402 0xebc1e64a318496 0x2cf616a829a9677) (w 0x6be2c985cf035d 0x117c2b384fb090d 0x57c4a545cf8a8a 0x13ec276848f090e)) (q (w 0x237612488dc967f 0x2d06226845512c1 0x156a442c0551109 0x6a5a1c55906fa) (w 0x3345964b4589ca 0xbcc3fe8678968f 0x13745a24b4982c2 0x2d265a482f6968b))) (q (q (w 0x21260cc84e51091 0x2d2e374822b0d31 0x28b25a6c2a9103d 0x6ac2794a2d8b22) (w 0x2a7c07b8280969f 0x1f525a8c5390362 0x26cc3974b53823e 0x9f4287827496ab)) (q (w 0x1ba458d878e84eb 0x16042bd427d8efa 0x14c457c457b85aa 0x914063827a95f3) (w 0x2cc05d861096af 0x2d6e15d857c96b3 0x1f025aec2230fa9 0x2d1c34347c18a76))))) (q (q (q (q (w 0x100420381430ec6 0xe341c88497093a 0x29c44fd449d88a2 0x2d1e0c686c494e3) (w 0x18460cb819d0c21 0xe3c1c988c904ed 0xb2456080ee96bf 0xe0c13d8275058e)) (q (w 0xc40f94b618e52 0x2d8e15a888c8063 0x9d25b2c1630b3d 0x10141fb80c31192) (w 0x23261c783910726 0x1f025b3ca0d0ec5 0x1f061c783910802 0xa725b4c1d70535))) (q (q (w 0x2dae124807d106e 0x98a5b6c0b908ad 0xa9c4f64b6f85de 0x2dce15586c496e3) (w 0x1bd41504b758e26 0xe441c98b5a96ef 0x2de615b88a096b7 0x5540794b7b887e)) (q (w 0x2d7c439876296fb 0x2dfe0c081b490e7 0x9545c0c1b5095d 0x2e0e1c7807f0726) (w 0xe4c123824b1701 0x2e0628e838f00fe 0xfaa5c2c4610f9d 0x14c42574b87875e)))) (q (q (q (w 0xe4c13b8b89834e 0x1dbc2948b8b871e 0x14c45ad4b8d847a 0x1d8a5c6cb8d16b7) (w 0x1ddc1608b5f1532 0x1ca43298383171a 0x1dac294823d0456 0xa9c4144b8d8ede)) (q (w 0x2be25c7c76b0456 0x2e3c3bb8af98afe 0x2e363b98b8d0ece 0x42c0ad880913a1) (w 0x1f41358295015e 0x8ec13682eb0ed6 0x2e3e5c686e106a6 0x2e3c0c28b890379))) (q (q (w 0x1dac115838f0726 0x14a457c87671716 0x2be65ad87730ede 0x219434388c90ec5) (w 0x9aa5c4c42702a6 0x8ec3a68aa39546 0x23245af8687052a 0x14a413682eb0ed6)) (q (w 0x128c2ae48c98ede 0x20742a28b528947 0x13b4275846715ce 0x142428280910732) (w 0x8ac39486530706 0x1d34444876f0ed6 0xbdc5c488c90ec6 0x2326160876b0456))))))) (q (q (q (q (q (q (w 0xa542518b8104d5 0x1d7c2288499080e 0xe4417b81431192 0x1dac11582eb071a) (w 0x2742251c2c104da 0x1d9c3b588c982b6 0x2be43bb84a30582 0x128e3b98b8d0dc2)) (q (w 0x23a257ccb6b0ab5 0x243a5a9c297130e 0x1562487c3910726 0x24345b74b81898e) (w 0xa9c17c816312ce 0x8ac39486530706 0x243c3bb876b0ece 0x2be4370490d8576))) (q (q (w 0xaec487858b121a 0x162c3ee490d85d6 0xe4c44d8b7516df 0x243417982eb0722) (w 0x238a486c76b0456 0x1d7a471c38f0722 0x1d8c213845110ca 0xe341c888e30932)) (q (w 0x109c432438d8286 0x1d8c5c4c9a911c7 0xe3420384050ebe 0xbac4e882f316ea) (w 0xe36486876b0456 0x1a1c5bac15313a1 0x128c37d876b071a 0x2cac131438d8ee6)))) (q (q (q (w 0x23a414686e11717 0x259c085809f0156 0x1ca4329838300fa 0x2e3634383530576) (w 0x7040d38539095d 0xe4c17c8b8d0112 0xa743b5822b071e 0xaec4878777049e)) (q (w 0x1b8414688e8921f 0x1f408582a70156 0x243c127829d06a6 0x12ba487c2bb0d0e) (w 0x6061c783930302 0x1dac37d8a5f121d 0xbac12c8b52971b 0x2a7c5ac4b5381d6))) (q (q (w 0x93c14e87c10272 0x1d8c506810a8f83 0xe3c03e83911712 0x2d4c37087c10ebe) (w 0x3ac127829d05de 0x243415d8353121e 0x1bec1c68b8d16e6 0x12221c6c7730946)) (q (w 0x1d9c23084a382aa 0x109c432875f08a2 0x23a414786871352 0xe3c50680ab0ec6) (w 0x1ddc12782cf053a 0x1dcc1c983910af6 0x1f4085838d0e26 0xb3c127829d06a6))))) (q (q (q (q (w 0x9fa055c38d0e26 0x6023e0c281162e 0xa6c05581d70a72 0x1fc1aa82cf049e) (w 0x21d2055c38d0e26 0xac43dc4181884e 0x1fb42718b46921b 0x2ac37d87730ab2)) (q (w 0x28362138888921f 0x1d341cf84870a12 0x69c45e876308c2 0xe3c110818d037a) (w 0xe4c1c8857b0eee 0x243c2c287670ed6 0x2c5e3b9838d0e26 0x22f415d88f10369))) (q (q (w 0x121c230876316be 0xe3c03f874d073e 0x15ec3bb823d0a52 0x1bec3b583930722) (w 0x16143b3876f0156 0x109c1c68713121e 0x1dcc58b86c51352 0x1bec24e874c921f)) (q (w 0xe3438985850156 0xaec5af449d8ee6 0xf343b18b6b0a2e 0x2ac37d852910ca) (w 0x1d7c2ad84270ede 0xe343898585093a 0x12763b9890f0dc2 0xd361a9834d16d9)))) (q (q (q (w 0x254c11087dd0d89 0x15a4232845f09da 0xe0c43985131036 0x1d9c29487290ca6) (w 0x1dbc05586fb0ed6 0xe4c1c8857b0eee 0xd343438559098e 0x1b843b9849d0ab6)) (q (w 0xd361c68713121e 0x1dcc1a682bb15f1 0x2d821a6c90f0dc2 0x1bec294826f04e2) (w 0x15ec3bb876f0156 0x1c4c3b983930722 0xe4c45e474d871a 0x3343b18af9871e))) (q (q (w 0xfbc423832e962f 0x166c3b185f108c2 0xe0c1398b3715f2 0x12743b385290ca6) (w 0x1ddc16382c90ede 0x1c4c1c983910af6 0xa6c5bf86fb071a 0x9243b982bb00fe)) (q (w 0x2d1e055890f0dc2 0x1d345a38b1704f5 0x2dfc3b786fb0a52 0x1b8412482bb0536) (w 0x1d3603f80ab121e 0x1d3434380af0215 0x92403e82bb053a 0x1d3648786e106a6)))))) (q (q (q (q (q (w 0x1844168c2d10539 0xa4405788330216 0x9241a9807d06aa 0xa6c17d883286ab) (w 0x2be40da8b7f02f6 0x21cc28988070ec6 0xd343a683550d0e 0x1d9c2bd82490eee)) (q (w 0x14a448786e1093a 0xe3438980ab0df6 0x1fc1c883930ee6 0xabc52f407f8ede) (w 0x5ee22288268157 0x29408541b580fe 0x226c44086fa869b 0x634159881f0eee))) (q (q (w 0xd5603f83910726 0x2821c6c3af0a41 0x165c13d40c5818a 0x15ee0668846893b) (w 0x1fc3b584d106a9 0xd4c03e834c86ab 0x1bec2938b66869b 0xd4e1c783910a52)) (q (w 0x133c1c8c4470aa5 0xaec14387128c23 0x1ddc12b829d0fce 0x1fc3b5834d103e) (w 0xd3412b829c8e9b 0x1dac11582f30576 0x10445c585f88ecf 0x1ca432983830ad6)))) (q (q (q (w 0x1d342678aab013e 0x1f9c3bb88a10a7a 0x1d9c389834d04ae 0x1dbc03f876b06a6) (w 0xd4e1a682571012 0x1b8405984450ebd 0x1f9c3bb88a106a6 0xd343b3871304ae)) (q (w 0x6d43af435380fe 0x1fc2a4874d8166 0x21323b3c6e106a6 0x134436283d3033e) (w 0x2cc3a6875f098e 0x1fc3b586e10ece 0xd4e03f8353056a 0x2ba23a6c34d1079))) (q (q (w 0x1fc1a6824f1012 0x1d9e3b5874d0e26 0xbcc3b9c2bb15d5 0x2026389822b069a) (w 0x1d9c370876b0e9a 0x1fc3a68713055e 0xa7439a8b828e9b 0x185a3b3c74d069a)) (q (w 0x1bec0d487290ca6 0x14745bb46178e9a 0x185c0d384af003e 0x3441f284eb0a32) (w 0x1d8c29e856b0ad2 0x9dc5af872d0eee 0x1b143b382bb05aa 0x1f403a839306aa))))) (q (q (q (q (w 0xd4c1a68657071e 0x1fc3b7876b0a52 0xd563a686fb047a 0x1b84124834d0541) (w 0xb244c9438f86aa 0xf3426483b31252 0xe0c2228a0f036a 0x1bd400f87290ca6)) (q (w 0x28d432b807500fa 0x9243f387770a7a 0x1dac3a686fb069a 0x7345ac875f00fe) (w 0xd4c1aa86e1071e 0xe3c37a80b50d0e 0xd4c32b807d00ea 0x153203ac3550dc2))) (q (q (w 0x14f4268807d856e 0x9243f38777036b 0x1dac1a683550dc2 0x1d603a86c500fe) (w 0x1fc157876b1012 0x1dda1a6c0750e26 0xaa4574882916b6 0x1c4c115834d0dc2)) (q (w 0x1fc3a686fb00ea 0x133c2a940758ed6 0x1d603a86a680ff 0x1eba1a6c98707ed) (w 0xe944f843538562 0xe0e11782f886ab 0xa121c7c2a50f45 0xd8c2464285849e)))) (q (q (q (w 0x138c36443938912 0x185e4e9879887cb 0x1e5c329c2a714bd 0x94429046578a4a) (w 0x1a9e12985208d0f 0x3ba362c15301e5 0xad445146e192de 0x1dfc286895c8deb)) (q (w 0x243436746fb8a4a 0x112c590892a8e27 0x1c4c2c2855b08a6 0x1c7428786fb0f22) (w 0x149437a879d0cae 0xcc1c0832a8caf 0xe0612785208067 0x14b438286fb8a46))) (q (q (w 0x14ac32b83c90e4a 0x6c447746578a4a 0x1ca628683cc8e27 0x1d3622684551255) (w 0x1ac23afc03707c1 0x273232bc5250cae 0x22ec00c801106ba 0x222c3d0476380ea)) (q (w 0x1c7c15986ba8ecf 0x1d4040476b8ff2 0x1dbe03a87e88103 0x59a3bbc0750f6d) (w 0x1d441c416780ea 0x1fa603a88908f6f 0x24523fcc075116d 0x1d400d480980ea))))))))) (q (q (q (q (q (q (q (q (w 0x20e603a89328037 0x21fa426c07510e1 0x1d400c487180ea 0x4603a80108033) (w 0xb5a439c075146d 0x1d40a042d780ea 0x20be03a882e8283 0x11ba03ac0751689)) (q (w 0x11ba43fc48f0822 0x95c33147a98f52 0x22461eb84a49117 0x19c06c85b70b4d) (w 0x16de22a893c8b4f 0x226e3c087dd0d8d 0x23ea45bc1390539 0x7e4558490f8576))) (q (q (w 0x195c3948782922b 0x25be55787ea9267 0x261e022804907f5 0x1ad432b86530f35) (w 0x1e5a4f8c6570e42 0x1c743c882a7131a 0x194c57b8754946f 0x2be61dd8380955f)) (q (w 0x148c55787170de2 0x28de51b85290a4e 0x1d4c362c0570d89 0x1a6a51bca370e32) (w 0x1aac1dd85290df6 0x28dc37dc6b10a4e 0x2abe0c284a4946f 0x1e1258bc01b0c29)))) (q (q (q (w 0x245a5a2c70115f2 0xa9c12f491783a2 0x1c745a9c50f168f 0x63421389ac96b3) (w 0x14342878261079a 0x220e441871e935b 0x2d4c38a869d135a 0x97a4d6ca370a1a)) (q (w 0x2d4c38c4a378552 0x15fc3cc49ad935a 0x2d7e228855a96b7 0x202a5b0c9a90d71) (w 0x14a43818b6785ca 0x27c4293878716b6 0x28dc4d68b590ca6 0x93c40146538a1e))) (q (q (w 0x148c42380c31007 0x194c38785290de2 0x27c40758259052e 0x15fc5b3465396b2) (w 0x14a434d86b316cf 0x26b44f885270d56 0x1a7451b8b590ca6 0x1482329c50f0ca6)) (q (w 0x25143c848919122 0x1f7415886ce935b 0x16d24f8c8a30b02 0x210c4a48851029a) (w 0x2dae29389c7938e 0x155a5b6c4f50fd5 0x2be43a84b7389c2 0x2dde2938523138e))))) (q (q (q (q (w 0x14a45bb8b6b0ded 0x93c3814b6b935a 0x148c3c383bb0a42 0x2dde4d685290a4e) (w 0xd7400c801b062d 0x2dda5c1c329064e 0x149c2918b4516d6 0x121a5a2c9ad0a52)) (q (w 0x271c3a74b6b8752 0x2d143bd877d0a4e 0x440d24b45935a 0x2df650c8b7c96ef) (w 0x24ca4e3c9c71361 0x1d6c4e3855b084e 0xf24293865305d6 0x2d1432b8795135a))) (q (q (w 0x2a1a499c6570f42 0x109c39449c7831a 0xf32394c5810ab6 0x1ca45be4b8d884e) (w 0x1ca64998b450ca6 0x64008801b0cc5 0x13d423c8b43168b 0xb6c2c087eb0af2)) (q (w 0x1ca43c287010f26 0x14a429386530a46 0x143c1fe8933135a 0x195c4f8879e8e53) (w 0x8843cd49338f3a 0x1f74369818d0386 0x1e842c2875b00ae 0x6c31549ad8cae)))) (q (q (q (w 0x1e2a5bec0110032 0x2dca511c7071446 0x13d45be4b7388a6 0x22e416d87eb15ea) (w 0x2e3e2c185270a46 0x2dcc5c782d51015 0x14a42938a230b06 0x194c49989ad0b06)) (q (w 0x263a394c6f50e52 0xb6c2bc84791686 0x2db429386ab0a46 0x14a434d86b30b02) (w 0x194c32b86b50d62 0xcc419e49338e52 0x1bee39486fa935b 0x1ca435688c51265))) (q (q (w 0x231437d86a8918b 0x160c40546fb8e52 0x1a6c16d86fb118b 0x1ad429385290d56) (w 0x195c32987290d62 0x195e1298aee8ca7 0x140237dc3c30a41 0xa22394c455089a)) (q (w 0x2d12499c2e5049e 0x136c2524a2388aa 0x2dce2c0896e95df 0x15e25c7c57f0ae9) (w 0x1ff433e4b9188f2 0x2e4e287825c8ffb 0x294a5cac4530ec5 0x8ac5464a538966)))))) (q (q (q (q (q (w 0x2c9659289a8972f 0x2e5a5ccc4810b19 0x142c52c4b9b89d2 0xaf410d82f2973b) (w 0x2e8600c8680973f 0x2e8e27284dd1255 0x2025d2c0e10ffd 0x2e925d3c16b02ca)) (q (w 0x1c143c48ba9851e 0x148c3cf852d0a56 0x2eae329869116b2 0x2eb619481a10949) (w 0x2eac2c083fd0f39 0x153a1fec50f16b2 0x2ebe21b850b056a 0x2d642968ba90e09))) (q (q (w 0x2ec629587890a46 0x2d6213fc4a904fd 0x7aa4f8cbab13e2 0x2eae26981eb80ca) (w 0x2ec63298bb10d21 0x1b3c3cb82b3115d 0xc1c5d9c66b109a 0x27c43ce83fd087e)) (q (w 0xfe423a879108f6 0x2ec43cf85230e4a 0xa3c382852f0f12 0x3dc5ac86530d22) (w 0x1e7c16a86530d22 0x15e207bcb591762 0xacc367884d08f6 0x10dc5d947258cd6)))) (q (q (q (w 0x15e4405847b0f22 0x27c43ce83fd0a46 0x14bc3c48bb10f3e 0x194c348828f0e0a) (w 0x3dc5ac830716b2 0x1c9418340f787fa 0x1e7c16a80f688f7 0x153a07bcb591762)) (q (w 0xff4285852308f6 0x1e4421b8bb10f3e 0x1dfc4f8879d080a 0x14bc3c480f70806) (w 0x1a445ac828f0e0a 0x2ec43cf82d50ca6 0xb6c18240f796b2 0x1e24297870507fa))) (q (q (w 0x2d645d8879f01ee 0xbc04b805e8a17 0x1ac2017c30901fe 0x37c42686cf0f72) (w 0x1a44335850f005e 0x11ec07b83090ca6 0x142c5ac89f10f3a 0x148c1fe8bb10f3e)) (q (w 0x1dfc5d78790805f 0x1a440178403080a 0x142c4f8879d0ca6 0x2ec43cf8b5905aa) (w 0xbc16e8ba6805f 0x19ac5ac8bb10f3e 0xbe1fe86530d22 0xbc2928b530e41))))) (q (q (q (q (w 0x17c14787fe80bf 0x1e3442e80e10a46 0x149432986950a4e 0x8ac588405f805e) (w 0x194c346868f012f 0x3de26e84a481bf 0x1ff433b857f0fb9 0x37c451867d054a)) (q (w 0x37e329867d00be 0x2dc56d86570a41 0x1bc438a82dd8776 0x149c2918b530e2e) (w 0xff606f802f0a52 0x131c2718a010a11 0x11ec5c6855c88f7 0x220c38d850d073e))) (q (q (w 0x2d4c38c870f0a1a 0x1f7436443fd87fa 0xbc2938b93031a 0xff4153805f0afe) (w 0x114c008883888f7 0xf040248167164e 0x11d42bf87e107ee 0x112c22989608a17)) (q (w 0x1140708167164e 0x15d427a84f70a16 0x148c2bf847b08ea 0x37c02f802f0a52) (w 0xb94256416787fa 0x11ee3f083f70a3e 0x228a286c47501c2 0x142a0b3c16715da)))) (q (q (q (w 0x142e23a8b8f09ea 0x59c38b850d0de1 0x149c29180df07fa 0x37e017805f0a52) (w 0x149c2878b470e2d 0x16d419e4167805e 0x1c9621389a88a1b 0x19ec5b387fd04bd)) (q (w 0x37c0b383fd080a 0x17c29486530a1e 0x23844b740df805e 0x22e434582db051e) (w 0x160401785270ca6 0x2e820b3c05f01be 0x2d0c1fec0110036 0x19ec16d8b6d1722))) (q (q (w 0xbc29486530a46 0x59c02f80df0b02 0xa3c4708b7282cf 0xac435c450f85b6) (w 0x59c28787e18fba 0x37c2c0802f0a52 0x2a34341416780be 0x59e0b388a28a1f)) (q (w 0x1a4a13fc0e104fd 0x20e632981670dea 0x2e92441c2b50f15 0x59c14788830a46) (w 0x37c01788390a4e 0x1bd438340df9146 0x59c017852901be 0x59e22a83fc81bf))))))) (q (q (q (q (q (q (w 0x1bd606f86530ce9 0x37c01785270d55 0x37c5a9869c9073 0x2b6c05b83189107) (w 0xa3c13f86aa9147 0x220c2c082db0fd6 0x37c01785270dea 0xbc294869b00be)) (q (w 0x2e74354427f81be 0x19d4154852305ba 0x1a7216ec0df0ca6 0x1acc35682dd1752) (w 0x37c32985230cea 0x14a434d883904fe 0x11ea13fc0df005e 0x1aac0708475080a))) (q (q (w 0x149c32985230cea 0x9fc06f805f005e 0xbc29480df0d36 0x17e4bb879e805f) (w 0x37e05980bb1399 0x9fe152821d05e5 0xa2216ec2a704c5 0x6ce29c81b305c2)) (q (w 0x11ee21b82a91141 0x218a1eac3d50a41 0x1bd60ad8653854e 0x1fae59c85f70acd) (w 0x20e63558b850d51 0x1a82441c8610f2d 0x122245cc0af016a 0x162c2ac496f829e)))) (q (q (q (w 0x1aca4f8c4db12ef 0x273256dc6990552 0x93c1428b070362 0x14e45794b278a72) (w 0x2d4e5cd877c95e7 0x156a5acc2a512e5 0x2db62138b678b16 0x56c4318b6f0d8d)) (q (w 0xf545b34b858d52 0x2b541538b8507ab 0x2e364c0879a970b 0x1ba25c8c2a702b6) (w 0x1b740ad843910c2 0x2e4c1ea86e29727 0x2e1629c824f170a 0x1e625cdc15b10c5))) (q (q (w 0x2e765b1815b1302 0x2e865ce888d0d65 0x4b41d082171061 0x1eec21f886705ea) (w 0x1ad43ad87a102b6 0x2bb45d086710eea 0x219e15788a08743 0x2e963768ba1887e)) (q (w 0x9b45c283a10dde 0x104453865c8743 0xe1c4a84b85807a 0x2ebe2308a9692a3) (w 0x1b9a53cc2c514f1 0x26a43654bb1854e 0x11141318793031a 0x1ab45d88875084e))))) (q (q (q (q (w 0x93c1ea4bb18dce 0xf5629c82a90f26 0x166a5d9c24104bd 0x259a5dac14702ae) (w 0x2ed417c82f50452 0x186c5d98b8b176f 0x2ec43bd83d51773 0x1d9439b86610d5a)) (q (w 0xe861d086e70f2a 0x1c7a1eac8610e35 0x2ec6213843716ce 0xac45ddcb6f0d75) (w 0xe8436b8aed177b 0x2f06289825e977f 0x166a587c159161d 0x2ecc5c58bc11672))) (q (q (w 0x4a41c683ea9787 0x17e41278543100e 0x2f0c0a48adf0726 0x1c5c3878461161e) (w 0x2e2c56987150806 0x1a7438c8bbf1766 0x1c4438586410e42 0xe8629c83a10dae)) (q (w 0x27325c5c43910c9 0x2c1c5dfc0af016a 0x296a583c28d048e 0x2bcc5834bc3855e) (w 0x3e45e2c28d0a72 0x27b615789ec81f3 0x207207cc0f90741 0x55c2cf43a188c2)))) (q (q (q (w 0x2b2443185ff028e 0x192a5e3c2af1576 0x259a5e4c0af016a 0x8ac54c4bcb8b76) (w 0xe4c10b85f69533 0x1041f74bcd85ee 0xaac5cd4bcf807a 0x1ccc23083e89737)) (q (w 0x70a5e8c3110626 0x2d8c3c04bd39596 0x2f5e1cb848697ab 0x18ac15587f70d91) (w 0x2f6e4dc848897b3 0x21625eec2a70dc9 0xbd232bc51f0cae 0x117c4f34859854e))) (q (q (w 0x2f7e114859a93cf 0x123240cc8190799 0xaac4314be18126 0x1fdc43186c897c7) (w 0x2f965ec862b02b6 0x2ee25dbc61b176d 0xeec2904bb9854e 0x19643978bb897cf)) (q (w 0x14e457c4be98eba 0x19743998bb895f3 0x2b545f48af90ec2 0x2e941538b9c97d7) (w 0x11845b68488973b 0x2e4c1f18bea974b 0x2fb45f586e297db 0x195c2904bed87c6)))))) (q (q (q (q (q (w 0x14ec5f680b70776 0x2fa4371465781f2 0x56c4e58bb897d3 0x2fac2308bcf17a2) (w 0x1b940ad8ba497d7 0x195e5ce865717d6 0x2f942908461170d 0x14e459380c301c2)) (q (w 0xc62593c28d048e 0x14e4070814115e6 0x2bc05a8b26970f 0x2b5434c46578cae) (w 0xaec17a4b278cae 0x56c153825116a2 0x1aa405b80b10c4e 0x2c9e32b8699164e))) (q (q (w 0x2d405c8b871071 0x195c593828d015e 0x108c1e3465781f2 0x2e1c29082a1078f) (w 0x9ac00b800f02fa 0xa341238539160e 0x2c9e21388769073 0x195c36b8bbd15a5)) (q (w 0x2e1e5b1871e96a3 0x2d4632b86d716a2 0x1c525cecacb0381 0xfaa5a8c65716a2) (w 0x2ce41658bbd8252 0x2f042f085171036 0x11841588aa70f72 0x9b457c87171776)))) (q (q (q (w 0x2d445c386410e16 0xb2e32b869d0dae 0x2bcc05780b50631 0xa3429c80e10282) (w 0xfac0618bc48283 0x16da2f0c3b108c2 0x2e438a45b7889a 0xb2c0a087170bc2)) (q (w 0x2ee2165c0f90cae 0x1ab433087370eca 0xb2e16586e70e32 0x3e416580b91071) (w 0x17861d783e88597 0xa1232bc0110655 0x1e52142c045008e 0x20e6165872115aa))) (q (q (w 0x1bbc0a08b8b0f19 0xb2c3ca80f91072 0x1e5207cc2cb0f06 0xb2c35a87211722) (w 0x3e405c82cb0dde 0x5060d1865a81f3 0x17da165c1a31441 0xe2c49c48398356)) (q (w 0x206c2b68543107e 0x23c5f0493995ce 0x28861248520811f 0x6da57cc21d1541) (w 0x6343f64b518552 0x2e465b786ca970f 0x3e438082c104fe 0x58c5e64bbb8e32))))) (q (q (q (q (w 0x50249cc1ab1272 0x162c5a141418336 0x27443664bc588ae 0x9d25e6c2c102b6) (w 0x725f0c03d007e 0x27443be4be58fee 0x53c5b24beb82b6 0x1c3c21c83d496cb)) (q (w 0xe5c41c43d58e2a 0x2b742a1854504ee 0x15ac40d856d090e 0x14242698aa89073) (w 0x1c2c35d8a01151a 0x117c38d8b6f0c82 0x3e4378870f1072 0x52441c84830e16))) (q (q (w 0x1c2c38783d502b2 0x3e438a84390de2 0xf341da8b2a87ab 0xaac179448390ee) (w 0x55c17b4839843a 0x9245df4b6f8452 0x151449c8276977f 0x201c40d856d0a86)) (q (w 0x24e62308a990f4e 0x2c3c1c981f71521 0x144c13b87a705ee 0x1184160815b15ce) (w 0x2e436b47a78d46 0x25de26f89769533 0x1e62511c44d1445 0x27ac02d4ae793a2)))) (q (q (q (w 0x68c3504bed8382 0x27443814bef8336 0x22ec5e24bf182b6 0x196a5e2c24916ce) (w 0x2f125f9c0af016a 0x2f0c3838bf10576 0x3e437e8ad50daa 0x2fa456a8b9297e3)) (q (w 0x56c5f18bcc9727 0xc744f94bcd97e2 0x2f340cf87df17d3 0xb045f54b939726) (w 0x2b9a5c9cbf11726 0xb040ad843910ce 0x2f344f68780979b 0x2e4e5f882c11726))) (q (q (w 0xf4a49dc93b05ed 0x65c3fd4bcd97d2 0x2bc05a86268ff7 0x8ca5f4c4e30ff6) (w 0x24c0388a9b0bb6 0x20ae41582768bb7 0x11942ed81f703f6 0x1f3c56f848f0556)) (q (w 0xb0421c82f705ea 0x1a7c318869b0d52 0x3e40ad8b930d4a 0x1aec0cf89069537) (w 0x1c7c5b18b7b0dae 0xd2a1eac71507aa 0x13ec1b284b30766 0x23e45bd8b0b17b6)))))))) (q (q (q (q (q (q (q (w 0x2f1438f853d1496 0x166c24186d7090e 0x10e4388848902b2 0xaec38a86410e16) (w 0x1bc41ea82c70592 0x21c08c4b9381f2 0xed40ac8103091e 0x120c1e685c30b36)) (q (w 0x2cec51040878872 0x21c36b85370872 0x2e4c22f84610e2e 0x1c541ea82c9058e) (w 0x1c2c32086f10d3a 0xf5607c8a9b0e22 0x1ec22e1c2c116a1 0x5f432d47b184ae))) (q (q (w 0x4ee09d810a9537 0x148414d82a10782 0x9245df826b02fa 0x2bc05a801c9677) (w 0x15ac2a28aa896a3 0x2a442b44b938ada 0x5c5df4bc59552 0x1be45dc4b3b9676)) (q (w 0x2dc25edc63d0de6 0x3e45ed8beb8582 0x2f6c5f5869a97b7 0x9245f34bdb81f2) (w 0x9243e54be78a6e 0xeec0ad82f71696 0x2dc51887ca97d7 0x2faa5f8c3bb0daa)))) (q (q (q (w 0x2f6c07c8bf10582 0x2e436a4beb87aa 0x2fc65ed83d501f2 0x1b6436f89390dc9) (w 0xf5405c82c10c72 0x3e45f88beb17b6 0x18941ce859e9273 0xe7649a84f10bee)) (q (w 0x24e40ad82c11275 0x1e9c35545f797e2 0x1a9434f86310d62 0x17de5f58bf10bee) (w 0x14823d3c2af05e9 0x4ec150493984aa 0x14f4481413b8536 0x113409d49038e86))) (q (q (w 0x1aec12a8b67039a 0x2dc325825f0562 0x3e4378823d0162 0x2f6e29b89389277) (w 0x2a641ea85f71275 0x2a6249dc3d50bee 0x105a54cc71f16c6 0x24ec54c4beb876e)) (q (w 0x2b721eac5f707aa 0x2eec35645f788c2 0x20e438c493b87aa 0x1ab438082c11722) (w 0x2a661ea80f90e32 0x1dec56ecbc30f25 0x2a661ea87191532 0x1c0449d85c30f25))))) (q (q (q (q (w 0xf5438c86ad01f2 0x170c05c86e68b87 0x15b21eac3d51532 0x123a2e1c38b0712) (w 0x24ee0b182f70126 0xbdc24781fb0bb5 0x25be232896e8bb7 0x46a0bac1750359)) (q (w 0x24c2d885c50206 0x2bc33145c5891e 0x2eee15387209533 0xaf417c8aa717bd) (w 0x19c40ad81b7057e 0x1ad438487750e8e 0x1c843ca80f91776 0x1542cb41b787aa))) (q (q (w 0x138c15586d29777 0xf54390858b0ab2 0x2fc605a862897bf 0x40408d4bf5815e) (w 0x2fde17a82bb15d6 0x1e0c5ef843902b6 0x1c843ca81b70dde 0x6dc37780b907aa)) (q (w 0x1f945f84bdf87aa 0x2adc10b8a4697e3 0x154c29f854106d2 0x29644548ab514f6) (w 0x1d1c33886b5055e 0x1e843c184370eea 0x3e4384879517be 0x1bba07cc3d50e42)))) (q (q (q (w 0xf5407c81b70172 0x6de0c4899c81f3 0xf5615d82ed149d 0x291e01e88570c59) (w 0xcdc2468baf12d1 0x16e42f383230676 0xf3c01285930b1e 0x25a628b823f0482)) (q (w 0xbe456f82c30b89 0x1a240b087b31766 0x29e45238a3310ea 0x25a22e2c0f9054e) (w 0x1ecc12f88570582 0x2ac2523c16101e6 0x1712527c08b0046 0xa945c845c596da))) (q (q (w 0x29645b6887494b3 0x15a22e2c5c50ef6 0x10d44b445db8bb6 0x215c3f6887704c2) (w 0x2b6a4b4c16101e6 0x3cc12c8b490376 0x6244cd4a5982c2 0x29e6011805100ae)) (q (w 0x296416282c315b6 0x19b43b8896904b2 0x58407982a90e86 0x3e43fe82a90f26) (w 0x11ec34949698b8a 0x291c21a887488f7 0x11ec58d87430cda 0x15a4521896688f7)))))) (q (q (q (q (q (w 0x172456484b3032a 0xac3a0858f0bf2 0x110413183cf169a 0x145c11f8241085e) (w 0x1e4c12f853d113e 0x1a343b287370cc2 0x171407c896908f6 0x11ec5ea877a88f7)) (q (w 0x139c2ae447b8b8a 0x17262328aa88b8b 0xbdc5e284651311 0xe6c2474969952a) (w 0x1eac1194989886a 0x1eae53a896c8467 0x7ba4b6c8bb08ad 0x25b2523c4df03a2))) (q (q (w 0x27f24b6c55b1686 0x27f644f825f085e 0x11843f183930645 0x164cd800501b2) (w 0x3c21c9cac913f9 0x2b245ae4a599596 0x15a42e4856a94f7 0x57c532870e8b93)) (q (w 0x13b4275839d091e 0x14442b5856908ca 0x19043858711079a 0x16943034ab5930a) (w 0x275c19d83a900ba 0xf4c24780f3011a 0x11ec43b87148b4b 0x2b6c5d8871895b7)))) (q (q (q (w 0x1aea56dc47b0e2a 0x162c34e818d0fba 0x2b0a56dc47b15b6 0x2daa561c4650242) (w 0x252e2cf894b0c0e 0x23d638c88f50e3d 0x1c7c38d84371569 0x17ac0fc89c0956b)) (q (w 0x2b0c2fc802b0faa 0x2cfc2e783d31002 0x1c4447c84c9099e 0x10dc29e86410e16) (w 0x200655485028b9f 0x23d455a85cf0e3d 0x19f438c871515b6 0x11ec38d847b01f2))) (q (q (w 0x172418f868288f7 0x26141e683d30a22 0x1726316867f1276 0x2d0c20e8b3307f9) (w 0x93c57585590ab6 0x173e15d82c10cf6 0x162c2e78aff0b91 0x11ec07c868d0cf2)) (q (w 0x1a2c29d8a208b17 0x17261e683af0762 0x162e07c858b0d1d 0x173e17b822f12d1) (w 0x259c2dd80d901d9 0x123c4a08461074a 0xb1416081610912 0x16ac2a184ee91eb))))) (q (q (q (q (w 0xea430186010bfa 0x1f7c4eb80f30676 0x28bc4b7848f1276 0x25a60b089e70b86) (w 0x123c4b4839b0b9d 0x5844f385c3145e 0x173e0b089e30872 0x2345e549698b16)) (q (w 0x118407680f301b2 0x25044e58489091e 0x25a416282c102c2 0x2db42c5816113c6) (w 0x270615582f892d3 0x11aa55ac24d0c39 0x15ac10b89a51232 0xb0406c49a585ee))) (q (q (w 0x269416289670b76 0x1ab40a980ed141e 0xf342fa88650766 0x1d945b384271282) (w 0x162e4b4858b0cc2 0x1a4a2edc96f0bb5 0x162c2e789699742 0x2bdc3ac45cf81f2)) (q (w 0x2696264893492df 0x181c06c8b2d0751 0xb044b3859f0b76 0xa22561c2c3058a) (w 0x281c5614adb8a72 0x279c2478365134a 0x265447e8941145e 0xb1452588f905da)))) (q (q (q (w 0x10dc29e81610586 0x25be0b089e312de 0x162f585bb0009 0x25a44b78bc30d65) (w 0x173e07c858b0b9e 0x117c1c48a2f0bb5 0x38c1fc45db8ad6 0xf459840e38786)) (q (w 0xbac1e485ce87f3 0x6ec4af45cf8ac2 0x17224afc16101e6 0x3e4349867b16da) (w 0x144b345c985d6 0xb0442888571292 0x5844ea82c50586 0x278c002c1611396))) (q (q (w 0x2f0c16085c902c2 0x23d42d248578ac2 0x3cc0118b6d02c2 0x173c2b082eb0d4a) (w 0x215c359816113c6 0x15845e182c10b92 0x215e01583d28b93 0x17240ad89d10d1d)) (q (w 0x19d4175856101f2 0x23d62b082eb01f2 0x257e2e785c912be 0x58421c85f50bb5) (w 0x1ecc0ed82f68bb7 0x5844f185db02c2 0x173c2e488f512be 0x173e2f589c28b93))))))) (q (q (q (q (q (q (w 0x3e433c86390009 0xbac1e4847b0b92 0x2d2c17b40058ac2 0x172433c8161000a) (w 0x158407c83c908f6 0xf2423d869905d6 0x162e4856105d6 0xbac1e4858b15b9)) (q (w 0x16b2002c0050ac2 0x65c313447b82ba 0x40a2c5c697033a 0x234a20ac415076a) (w 0x722e4ca7506b6 0x1efa2edc19b0346 0xab458145eb855e 0x43e08783cc8f67))) (q (q (w 0x234e257832d07d9 0x27f22c5c0af0b15 0x15c43448f59556 0x27d4131486980a2) (w 0x1d024afca4304be 0x15c0e049698056 0x269606686c892df 0x285a4cbca13132d)) (q (w 0xaac49849c38296 0x156c5a184db0896 0x112c1fe49e78ab2 0x157e229855e93eb) (w 0x27f600c8011162d 0x263a503c4e11261 0x157c26f855b0896 0x270c1c14a178ab2)))) (q (q (q (w 0x11ea561c7411562 0x54c17b447b8296 0x20a6155882895bb 0x2b7e27284dd127d) (w 0xa344ac818507a9 0x25421eac2470a72 0x229c044856514e6 0x69c3c581c1103a)) (q (w 0xa0417c80c301c2 0xa3429c83d50506 0xb0c16287070492 0x8ac33682bb0582) (w 0xdcc22c43d58f3a 0x11ac24d849f081e 0x167c3c58613080a 0xf2408a8b6f10ca))) (q (q (w 0x50c3b8866d0902 0x15ac4cc84ed08b6 0xbcc34980050ad2 0x26e21b9c22b05ee) (w 0xbcc17b83730a22 0xbac2c4869307aa 0x1e6411586ed0ac2 0x265a1b9cbc30d66)) (q (w 0x290c4b385d11432 0xb0c11587710cda 0x286450a43d58582 0x92429c83d505de) (w 0x1bb415d82c10e0e 0x8ac1b98add0456 0xdce5e186b30f32 0x19b43a187711771))))) (q (q (q (q (w 0xdcc5e183d58d66 0x116629c828086e7 0x127e0ae822f05ed 0x3b22b2c0af0d7d) (w 0x26f454848a782a6 0x2e4c22185f494e7 0x16c430789a30ad6 0x229c54a80cd0192)) (q (w 0x127c002848102a6 0x98c0118ac295ef 0x54c15380f304be 0x145c53b8ac295ff) (w 0x141253bc25f04c6 0x54c42c4ac3898e 0x29ce2888a7290b3 0x97a1b5c36b0239))) (q (q (w 0xbe24b4c26312d2 0x2cb61178b1782ae 0x105e1d98431082d 0x2aa4221836b07a5) (w 0x29cc4d18567082e 0x18b41b5c5b10c1e 0x141a598c6850cfe 0x26f4218833b1552)) (q (w 0x27ac02d88650fc6 0xec409c8289034e 0x19fc3168b3107c6 0x265c29c86750202) (w 0xbe42d185d102ae 0xb040028481176e 0x1a1431682c50586 0xaec1278aeb0456)))) (q (q (q (w 0xdc42844b318cea 0x2aa422189d70232 0x29cc4d18567082e 0x2b0a1b8c5b10c1e) (w 0x109c218855d1552 0x105e1d88865137a 0x1a1433f862d06e2 0xb1416180050902)) (q (w 0xaec57581010456 0x27d622989f494e7 0x41c05f800b0101 0x157427383fd0212) (w 0x1284539808313ea 0xbbc155867711be 0x19d433c8aeb1662 0x42615d80050792))) (q (q (w 0x5f41ab89110215 0x2bc4708833016a 0x93c575828d0536 0xed4087836a9223) (w 0x6f44f581870b2a 0x38429d8289034e 0x1b7c31c86d90dca 0x1f542658504830f)) (q (w 0x21944de84311552 0x18e436c81870762 0x12041b541878dbe 0x40436f86390db2) (w 0x1adc5c4824f053a 0x1424082f9030e 0x61e4888699049e 0x18e436c848106e1)))))) (q (q (q (q (q (w 0x93c14e81010dbe 0xbbc15586b71712 0xb0c0028967030e 0x244436f8639058a) (w 0x17120c3c2bb0212 0x41c323801108a6 0x23c414e8081020a 0x2f8c35b88df0942)) (q (w 0x2d2c0c3808302ae 0x42448886990c76 0xaec1b98005049e 0x141c1b283a6820b) (w 0x2c9435e41098a0a 0x61e5dc818d061e 0x64c1e887250d2d 0x61c34f891f12d2))) (q (q (w 0x98c16282c312ce 0x97c120823f0a2e 0x8ac0e04187854e 0xdc601d803f0c62) (w 0x26541b88b2d030d 0xa9c1b9825f0a26 0x105c1b54105820a 0xb1416180050902)) (q (w 0x1b5457581010456 0xaec379869b1772 0x61e16086f90c7a 0x61a1d3c8f117e5) (w 0x1ae41558be302ae 0x1a6c5dc86d5074e 0x1bcc37c867b0576 0xdcc08282c10c7a)))) (q (q (q (w 0x61e4448508820b 0x15721d3c4e107f9 0x275c5e2441792ca 0x14241fe84ed081e) (w 0x131c27384df0a0a 0x1a1433f862d0aba 0x125424880e2923f 0x137c0e885590276)) (q (w 0x14ec48f844b13ea 0x4540a388650d16 0x20e417982f70cee 0x93c002822b16de) (w 0x162c41940e38cea 0x145c592458b851a 0x162c5a5896904be 0x86c34f8697176a))) (q (q (w 0xbcc17a83710456 0x1e8e1b987a30b86 0x1b2400a853b1675 0x45405a88650c3a) (w 0x8ac14682f7015e 0xaac15386970d6e 0x4544328bd8923f 0x2d458382f70a76)) (q (w 0x162c05787f70456 0x20da2c5c2ab051a 0x74446f82a105c6 0x26a4229844b127e) (w 0x1e8c153891f0b16 0x38c1278373000a 0x28c2071c373020a 0x8245bf42e3848e))))) (q (q (q (q (w 0x1e8e29888b28b17 0x24ca401c5351005 0x93c0d948b38a6a 0x247e2288a228367) (w 0x1cb247bc02f11ed 0x14d41c0472d805e 0x254602089509267 0x296a4acc28d12b1)) (q (w 0x1f744f34969856a 0x21ce470887293cf 0x142a256c5350959 0xec434450b880a) (w 0xe761c5839c90d3 0x29e2470ca2f0905 0x149c46949f58076 0x288e2e18bc491a7))) (q (q (w 0x252a518c2ad14f5 0x14ec5d4494b9466 0x27ce0cc89f294e7 0x142a53cc24912f1) (w 0xe14434450b8a6e 0xe4e159839290d3 0x1a5a518c2151461 0x8ac108869917d2)) (q (w 0x19d453dc373044a 0x2b0e08282f30456 0xd429b86fb0d01 0x219441987f70d16) (w 0x92407182eb052a 0x19dc08282f7022a 0x2c1e33c8ac30556 0x2c1e583822b0ce9)))) (q (q (q (w 0x2c964d185f50ad5 0xf44235830f0fa5 0x14442a1854506ca 0x15b42b485050a0e) (w 0x184c59243d18b86 0xdc41e884ed0b3e 0x170c002848110ca 0xbdc08a8147020a)) (q (w 0xbdc0ab8ac3020a 0xf460828b0714f6 0x38c3e9c7af0d35 0xf441538287054e) (w 0x110c51140e3820a 0x7240f341058862 0x1961a384d300ca 0x49c092881b04f1))) (q (q (w 0x13b40d5882a824b 0x72615387ae824f 0x47c4cc851304f1 0x38c292869087a3) (w 0xa1459d805e9057 0x14942918561051a 0x14b4382882b01c6 0x149437580e30a4a)) (q (w 0x1e7202fc0e3005e 0xdcc292805f0156 0x38e1b985250d62 0xf3c4de85cf12cd) (w 0x6c4e6428593c2 0x2b41e345238022 0x265c2e889c2815b 0xa121e3c26d142a)))))))))) (q (q (q (w 0xf1c02b8a21075e 0x17c115837113b2 0x14e416182bb048e 0xf1e19984ae850b) (w 0x17a2e7c56909d2 0x2a6a142c28516ea 0x20cc14d8035014a 0xaec1608aeb0492)) (q (w 0x8ac142829515ba 0xa1602f80eb05d6 0x125440c482b8d62 0xdaa40cc4270922) (w 0x14240822f05da 0x26cc0a989e3152a 0xdae162852500be 0xf244cbc0ad1441))) (q (q (w 0x237c5ca89a8942b 0xdac17c82ab0d2e 0x2a7c29c8a1507c6 0x1414286a50d36) (w 0x149445380c302a6 0x924160805f1056 0x38c15d8aeb0202 0x32c082886486d7)) (q (w 0x1aac40c89a8820b 0x1a6c34b8539142e 0xbdc57b8225020a 0x30c1b585c3093e) (w 0x229c54a89e31366 0x17c002828502a6 0x38e071882b0a4a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1008876143438897217),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,89070240825456),(23,974901),(24,1062946280693858437),(25,116561454334093),(38,40134322102277),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(47,572019280787808280),(48,10201669764),(50,737846418409559586834343108642),(52,13221625997),(56,14942214005766452543494),(58,130306759041187),(62,68727664902189),(63,563012082002927676),(64,95668115996806),(67,16118715076229816776502881661703405574),(71,53332622581777),(75,508960088569323561),(85,563012080190693401),(86,117661972979867),(98,3025491225113910255635),(106,10256632915856673923090),(107,10256777031044749778962),(108,10256777044239291965458),(111,9076757450503478329478),(113,815221359126421569),(114,7932955736791659724959),(115,819742003801809042),(116,963857191877664914),(123,129205771018404),(124,1144037463540572278),(132,101553938307238249435103248),(135,46734747377691),(146,4686004453566807531547),(147,38387748713306718195802153),(156,117658147291287),(157,119858714198162),(160,819754649057902646),(179,76473192162267170082062360),(182,1139539909952176268),(186,1324083581899038757),(189,8389492821),(192,121501739614261),(195,1139531659587747888),(214,1324083581899038754),(215,163424407381511107640194809860),(217,12282355862),(218,69827377897517),(219,1724210330679367463498384385695748),(228,4362526773),(234,129203757678755),(245,3984843530081141104676),(259,1076457628526428294),(261,14698250387),(262,131403183644834),(280,1582186420220897410657437207363590),(281,2271823009066154195719340926566406),(314,34088551759894),(318,8265096207107317694529),(319,292768064196681769),(323,508942496182009897),(357,99516876472360),(360,8633945519092231610522),(363,7121267469050499432582),(364,130300517294165),(366,4362510372),(369,99517815881782),(390,89070240825411),(394,218260172464162),(395,887298196832829572),(396,109412279795844),(397,950348591616016516),(401,1459208065542299652),(402,1459212463857246212),(405,116561924366468),(407,21878079559),(408,21878194247),(409,1753287),(421,277331515939624790701357154348),(422,8191327264457340747801),(423,923326993851793540),(425,3691421741),(426,62128917282833),(427,986377388634980484),(428,1058434982672908420),(430,128657491853447),(440,7583834119),(441,1134976933005271105),(448,16510501047),(449,508942496047562769),(454,16510238803),(455,508942496181952557),(456,68726725124156),(457,2535511673839995002491327505022980),(462,2251609938613435822092305500979206),(464,4686017983609291055126),(467,9335119983066211352600),(468,12396716465226405969936),(469,15034097868),(470,14027423888),(482,135254628540563),(483,135255903879334),(488,4686004453566807547935),(490,1134976933407760437),(498,1139541012214628396),(507,999917878962077846),(508,212949262803023434589264822288),(510,1053962173263577112),(521,427892548242472992),(522,1270061829732941851),(523,1139531666634997812),(556,855785096552530086),(558,35666890761363059643064389),(563,2576128491667288936085706539925510),(564,4686036009552672440351),(565,12913153249393756520478),(566,12913288357932669026334),(567,12913288357382577635358),(573,118477608307068424572575750),(574,1008928926708973726),(575,1144037465621479582),(577,119989282180503763914399750),(590,160626238498417080042890779954383341879300),(591,508942496181723153),(592,12282355885),(593,53332622934041),(598,77077212251122128662184086),(606,1360499281025226840769628169463433708523732998),(619,684609272277508120),(631,4686022498755132506159),(632,1648379043718709294),(633,1648386740300103726),(636,139654017663150),(640,1144042962843959422),(645,77078356066362032257179798),(646,25994856929566480065085456),(647,5608319165645246038040),(657,74357571964423071213961350),(687,1153060607928934573),(690,9297974253752878661756),(694,69826371108926),(695,46733808074805),(701,391853303446970393),(709,12215214247),(711,14351864145614343290884),(712,14352044320389790793794),(713,14499438098204019703812),(714,14647012050793696116740),(715,1582191373794258791636246970105860),(716,14794766178158820032578),(717,14610172612439680614406),(718,15089733908562725355524),(719,15089787958356128956422),(721,3252489),(722,277327888645634573858154684420),(723,14290742551528546694413213609819742212),(724,3219725),(725,14351918195407746891782),(726,14462598659850004201478),(727,3187039),(728,14794640053176776130566),(729,3187055),(730,387348603703902224),(731,9335106465120168443968),(733,3252503),(735,2875671),(736,3219739),(738,139102986543277),(739,3350811),(740,57430544247298281759293586),(741,3219749),(743,74356833860430607252635710),(744,3252519),(746,3219755),(749,99516876472432),(750,3219773),(752,950324398870159430),(753,193137991266166129909121024006),(754,89070240825351),(756,3219781),(757,68727664713793),(758,11990680904179520684036),(760,3252551),(762,8255144021),(763,4685981954812607651913),(764,14610298737421724516418),(765,216197523877076997),(766,14499618272979467206722),(767,15053020595190753755202),(772,89070240825423),(776,68727060668476),(778,89070240825416),(779,130300450308140),(781,571992890830872617),(782,774708206148550700),(784,1148541612991053984),(787,89070240825384),(788,1144003375592931454),(789,963859390498111574),(795,954852191243370580),(803,810737003167514676),(805,864780198695960640),(809,292763115857453088),(811,1053962173800874181),(813,819744202422255670),(817,1008895386771816544),(832,729666712316706840),(835,135254024577187),(848,89070240825464),(851,135254024577171),(863,1134996176338190460),(866,40136536825881),(877,423386199433338905),(880,609123930057148788238566236168),(890,436884901539979305),(893,135254360080531),(902,1053962173800874068),(905,8670793971243444109475),(914,16979959901),(916,9372085528807870210174),(917,995415925581725828),(918,34088551882774),(920,14610384315710249123900),(922,16577446042),(924,17114259626),(926,120409476751519),(928,14647012061241271173124),(930,120408536825988),(932,1013430877136019603),(934,1139539363417989240),(943,990910679573217413),(945,74357571977933870901641378),(947,9372081002112122069045),(949,1135012670756855861),(951,106115691053190),(953,12147966015),(955,1013416030708703366),(977,140754603040958),(978,423386197889835030),(979,68723839320096),(980,7099155350883293563325179190558745),(981,609137228499441555666606841879),(982,2150158270771006118228631549427716),(983,4026982453),(984,16510574739),(985,572025879736623149),(986,13221142610),(987,140754468626603),(988,270245118056177705),(989,68725987065888),(990,193140408490553001469529890820),(991,68727664713788),(992,57430765657770610398552216),(993,35738154827801),(994,292766964148150297),(995,572010485164728352),(996,100065961246871),(997,14430126258),(998,129756667609221),(999,53332622876737),(1000,9076770979996407218326),(1001,100059585093672),(1002,2150158270771006118235229424582662),(1003,122610177499282),(1004,1157564200911634496),(1005,954858789118541908),(1006,17181941933),(1007,6510256196),(1008,9445872476504667373621),(1009,5839167556),(1010,12349513891),(1011,140200686010522),(1012,628947897159993720095179522198),(1013,2576168112700792003365691481227330),(1014,3691421732),(1015,68725986992188),(1016,8191327264458147291286),(1017,140754468831325),(1018,140754467790941),(1019,101167217877155),(1020,76773910849008106535305310),(1021,1062949029674328227),(1022,9298023787845046935576),(1023,1107991623554752662),(1024,21103786612793004389510673307093041158),(1025,140200082071702),(1026,7932924204995184164908),(1027,572024229395619902),(1028,7121267466302190198918),(1029,1153061707440644286),(1030,1148557008301646014),(1031,1582191373794443236556237485244420),(1032,990910679573102739),(1033,140204713017537),(1034,563000534513328169),(1035,100059585093677),(1037,69825297104947),(1038,544987237797502998),(1039,69827377856572),(1040,508966138030718993),(1041,508966138030858257),(1042,1744450650320982405170890815881220),(1043,68726725247061),(1044,571992890495336493),(1045,6678293377813815402561),(1046,990910679573217485),(1047,797232802361991302),(1048,311984466277931287501548421126),(1049,12349513892),(1050,106115020128409),(1051,14832353435),(1052,35738289020969),(1053,562979093835259940),(1054,12953510042),(1055,100063477383175),(1056,9371909829037633249303),(1057,4169401049959085973529),(1058,135255903486023),(1059,40134926082070),(1060,117111747092643),(1061,140202431144114),(1062,869292046472691846),(1063,15838257189),(1064,40134926139417),(1065,13221199957),(1066,53331213230105),(1067,50583239434245),(1068,35738289086489),(1069,35738289143833),(1070,139650191532151),(1071,968375087236694163),(1072,508960090381426720),(1073,292766964148150304),(1074,6174728277),(1075,69827377725505),(1076,237708971094752496350132379657),(1077,508960088569380909),(1078,508942496047669280),(1079,53332488618009),(1080,981896881704902803),(1081,532372554574101435022629511328),(1082,50583239622709),(1083,50583239565348),(1084,13154680941),(1085,90168342839381),(1086,4169401049958951755801),(1087,866596112242180292797012377630),(1088,562980193548214308),(1089,540485287773020192),(1090,436889300727308305),(1091,531454996156563478),(1092,16980344941),(1093,1008904733694394464),(1094,69827377766460),(1095,121505699700868),(1096,9076861055287489347748),(1097,17114480818),(1098,47832447000584),(1099,572025880072405054),(1100,531478088451285062),(1101,1153038061161578540),(1102,609131789255712046175146475545),(1103,68725651243061),(1104,69827377725500),(1105,7933059319031923941522),(1106,508966138030923824),(1107,4362280982),(1108,563000536661000252),(1109,563000534983090216),(1110,12752183450),(1111,563012082002788397),(1112,270246217769132073),(1113,140200014823574),(1114,8389304373),(1115,963874785808547991),(1116,99516675203192),(1117,121510733267122),(1118,130856313733286),(1119,7969885235041178214486),(1120,292183169190877664491053064261),(1121,131407545245776),(1122,1148541614467588286),(1123,1058441031597719692),(1124,508960088569397289),(1125,6174761045),(1126,999917878962176150),(1127,140754602934462),(1128,121504424173621),(1129,74357719304142844427124758),(1130,1153061708246114494),(1131,963864884431986732),(1132,8389058613),(1133,69827377856604),(1134,129205368430765),(1135,129205368447149),(1136,14647129172423903354886),(1137,14831771733),(1138,8389402677),(1139,9445881518899032973502),(1140,104465954168982),(1141,774687862700204076),(1142,11073413173),(1143,8670771450496058425507),(1144,12752101539),(1145,74356870862036485904154771),(1146,20771479556897906689079393126197542916),(1147,34088551882790),(1148,563017030879158357),(1149,1148553160883159135),(1150,68725987008597),(1151,129204428841123),(1152,172882219932000291958871435740503964106758),(1153,1134976933005123634),(1154,14094360754),(1155,90168342880341),(1156,21103969179245190470663636960839802886),(1157,4501537032622934736915),(1158,29140413947945),(1159,1148553160882380863),(1160,104465887043737),(1161,8389304380),(1162,12961311753935351563887798119930314756),(1163,140203572158637),(1164,12949965645805820968966),(1165,170159960631519699615196763131395841441798),(1166,554626153516774707917492453380),(1167,1139539363417989216),(1168,247722721268752392),(1169,106179065725941981353646033718396168765444),(1170,508966136889843753),(1171,50583239729157),(1172,205521622862499596563317391364),(1173,128657491853432),(1174,382846103521140741),(1175,130299711848496),(1176,1053962173263740972),(1177,17114480823),(1178,2292174757820739162940200003551238),(1179,9297974263098257735804),(1180,16510501027),(1181,436899745752399889),(1182,1053962173263904832),(1183,1053962173263806516),(1184,6174711827),(1185,382836206641291283),(1186,65977207562265),(1187,328789163828871193),(1188,53329065615377),(1189,1416249784221313715604778705854924835998793734),(1190,139104127500408),(1191,140204712886465),(1192,324298208920715280),(1193,172882219932017626141809767078320173989894),(1194,131399223705648),(1195,123314344747336099095494722),(1196,100617461989529),(1197,14228414616),(1198,6510256210),(1199,21103076624462356867439937383179689990),(1200,1053962173263822902),(1201,609122116668432877093686288392),(1202,1139541012483833908),(1203,119688341966159519812812806),(1204,69827377668149),(1205,204807),(1206,9445872499604546109618),(1207,328789163828887577),(1208,6107603026),(1209,32988905971753),(1210,16980467932),(1211,9372085529357827178669),(1212,101167217918125),(1213,869295345544609965),(1214,106115154485421),(1215,16510238867),(1216,508942496047636512),(1217,77682560577619534917451926),(1218,6510305365),(1219,1108004270019068039),(1220,508960089911697440),(1221,436884902009765913),(1222,4169401045560368373785),(1223,128657491853352),(1224,119311239938145),(1225,172883715414947215111058485853499808677894),(1226,69827176611919),(1227,1108003170305876123),(1228,572024230804463647),(1229,1724197956718882512015388124954628),(1230,25692736069540179337207812),(1231,141304291393633),(1232,141300130111585),(1233,12913153249393488076830),(1234,7895981112923118575639),(1235,14462679751585358856222),(1236,16980345005),(1237,1144053408338001964),(1238,1468220762892083268),(1239,1157564205408174192),(1240,1157564200911765568),(1241,696387),(1242,727925065295653521294035722245),(1243,1008905833407053868),(1244,46734747607073),(1245,1157564205408059488),(1246,5704925261),(1247,1157564200911495232),(1248,35737349496864),(1249,119686534126683053747281926),(1250,1139531659587993648),(1251,4169292952571235082265),(1252,59929558425677),(1253,6510207008),(1254,9076599814069012185220),(1255,53331616079897),(1256,508942496181854240),(1257,139104126631980),(1258,22542136057861),(1259,5704917069),(1260,7583948848),(1261,1157565308946219104),(1262,1157564200911765600),(1263,139104127500400),(1264,35736879570961),(1265,2147688455),(1266,141304291655745),(1267,1153060607927787581),(1268,328785315336847385),(1269,26391030841349),(1270,68725986828350),(1271,91820294275113),(1272,1144053409345437888),(1273,139101375668387),(1274,1724197950976484900374946167070729),(1275,34636764012569),(1276,53330542059545),(1277,106115154485412),(1278,128657491853384),(1279,118479416146543790589607942),(1280,864785694038827049),(1281,819754096349077556),(1282,1153027620230922289),(1283,9335119983066211516460),(1284,128657491853424),(1285,1139541012483276844),(1286,16979435613),(1287,2751668241),(1288,1135035763589218428),(1289,26391030816776),(1292,1134975278569955337),(1293,247724370804678691),(1294,8052280037359399938320097612021766),(1295,135254628819122),(1296,16510501045),(1297,172883050800909704340255580229150282219526),(1298,425883413369146834369548369936),(1299,129753378685013),(1300,738659065681059901),(1301,7584186447),(1302,2150173129678439523142843855552528),(1303,6174711875),(1304,20771013044145257318815120054573842438),(1305,6510313551),(1306,563017031214604365),(1307,68723839246386),(1308,4686022498755535527998),(1309,508936997617082376),(1310,71334445515386897232633881),(1311,436879402505281544),(1312,292766964349345809),(1313,292766963879583761),(1314,554629177676250378731163729936),(1315,1139539910153576612),(1316,4501537032622934777875),(1317,572025878663045180),(1318,23576045938032255156076560),(1319,12961311746505595560403731330151555078),(1320,40134926131225),(1321,33854018617335822919680049),(1322,116561924366477),(1323,53332488216599),(1324,3579091706258489786385),(1325,69827377668156),(1326,4501537039771236974642),(1327,508942496047636505),(1328,6678496064539347533868),(1329,68725584339004),(1330,17614238565688349308204211445759606790),(1331,572024230268117079),(1332,14499438109751106387972),(1333,887309743919513732),(1334,9076622342513851834518),(1335,819743653069250706),(1336,7822288782598394282130),(1337,118210453495961),(1338,128654404575399),(1339,153821754477910777033869305515987261661190),(1340,12349513901),(1342,360328106927792153),(1343,1058441031262027910),(1344,4169292959168036372505),(1345,6509764630),(1346,508960090381426753),(1347,4169292948172920094745),(1348,572017632325853267),(1349,140754468692181),(1350,508967237542551600),(1351,423386197889835033),(1352,2576170576490284032236265043787782),(1353,990910679707459780),(1355,531476438915391558),(1356,8264956585625143771232),(1358,508960090515644448),(1359,104465886896278),(1360,562985691710357549),(1361,455616644917907340268063236121),(1362,68725987065881),(1363,14647012065089696374790),(1364,2576145827663652890332513010057222),(1365,68727060914236),(1366,20936923122511850815386239543933992966),(1367,15839297573),(1368,1582191375305858819537499725021188),(1369,4990002658265853808806547877462162),(1370,6678527593585029709868),(1371,144295842289536806560234485352461299482630),(1372,980486294547367123758996799548),(1373,8389353532),(1374,68725987041340),(1375,973056536625205464232729034756),(1376,1582191373794627758048966672064521),(1378,4612122919273994133529),(1379,35665341045682192544636950),(1380,68726657876013),(1381,53332622319625),(1382,1459212463857246217),(1383,9408852906269715611846),(1384,2555776747748813120732280580546566),(1385,53332018692149),(1386,53332018733109),(1387,69825498669136),(1388,68726724984883),(1389,855784546461073558),(1391,1067472970535247924),(1392,32989040255012),(1393,819684822552518693),(1394,140204712665261),(1395,9297717495241696944160),(1396,4612194960923569856553),(1397,12752167066),(1398,138551350501429),(1399,139103993102500),(1400,8389320789),(1401,101167352012950),(1402,9445881518899301408958),(1404,562985691710332969),(1405,4686022498754461417503),(1406,544758907139085341769740632196),(1407,2292105423808441616315958314606598),(1408,129207650459860),(1409,572025879736582189),(1410,68725986951193),(1412,1153061708850118839),(1413,572025880072536158),(1414,14228750533),(1415,53332622778385),(1416,53330676457520),(1417,9076761960700578291864),(1418,17181941995),(1419,35738154827793),(1420,1107991623554752678),(1421,563003285440045109),(1422,508960089106333764),(1423,53332152868889),(1424,140754468823213),(1425,129204563058842),(1427,121501739556900),(1428,74356059205296692592320662),(1429,119988322805682997972582406),(1430,62126769537041),(1431,563009333559402556),(1433,130307900031154),(1434,184665178586136593),(1435,436871705521209361),(1436,572024230804963375),(1438,140200686010538),(1440,9335106465120168362038),(1441,17181941965),(1442,1053965472738410592),(1443,4362510386),(1445,98960409002033),(1446,572025879401078837),(1447,110621361574202980738342951),(1448,99516675203184),(1449,72241139578356694281363497),(1450,1736771),(1451,531454995149824019),(1452,35737685041193),(1453,1157565307067269232),(1455,140754468741333),(1456,1139531664218046508),(1457,69827377766453),(1458,123616244075262640916799494),(1459,1144053408607207616),(1460,8633932008293483774114),(1464,53330676531253),(1465,9408978994412817670278),(1467,70730204146705235658973346),(1468,69827377725485),(1469,69827377766445),(1470,1053962173935091798),(1472,17181941869),(1473,128657491927237),(1474,117655663714311),(1475,30240126902313),(1477,6510272597),(1478,9371513478735655673888),(1479,9408979023553500029150),(1483,4169459609948582846505),(1484,141304157175905),(1485,53330676391977),(1486,3579091715055656681489),(1487,508942496047751215),(1489,130306759041144),(1490,628950012780069910919888166944),(1491,869290396399902854),(1493,4169310970818236620836),(1494,129756667682949),(1497,4026966035),(1498,14610172622886114959366),(1500,38386272762113288078434310),(1501,12961453738228705761251635348446978052),(1502,4353854987594686259231),(1503,1107985025008345222),(1504,8254881845),(1507,2535494342074613157971242221117446),(1508,864790645130338368),(1510,1139505824487145557),(1511,64877494984711),(1512,963840147165290563),(1513,3579091715055656665105),(1515,436900847076089929),(1517,14430126243),(1518,963869282075680829),(1520,4161200135),(1521,35737148137504),(1522,6789217065775223832688),(1523,14430150837),(1525,4501428942933745917978),(1526,79791760641907464358526992),(1527,99516876472440),(1528,9371774751291959558270),(1530,1144013822027309182),(1531,815202114451505184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac35886530d9d 0xa9c47486d4820b 0x1a9457f42859302 0x26cc06182850d32) (w 0xb0c14b80ed13c6 0xbac15d82c1058a 0x17c071815301d6 0x21644e88698850b)) (q (w 0x17c0a980e3050a 0x1a02142c79701c7 0x1dfa1b5c0bb0166 0x1a4414285c38172) (w 0x206605b801c8ca7 0x6a474c04f1775 0xef405b831b1092 0xa16142877e942b))) (q (q (w 0x19a439f8bb90d61 0x194e32986eb0eda 0xa1a50bc229162d 0x2cc00e4a7b8582) (w 0x1d7c57e4a958176 0x10401d83409537 0x106154895e8077 0x198a4afc2a9154d)) (q (w 0x194a561c0bb0166 0x1a8256ec21d0f86 0x2bde05d80b311e2 0x1b3c3ce82af15b9) (w 0x1baa56ec2bb15ee 0x1cfc1428add0082 0x1ac43ce876d0cd2 0x13342ff40418ca6)))) (q (q (q (w 0x216c329466989aa 0x106020879d055e 0xe4e2b783210725 0x1a823b6c42b0cd1) (w 0x294a42dc0bb0166 0x207c450836d0822 0x1f263e4842494a7 0x148456ec2570631)) (q (w 0x2bf626082a095ef 0x270257bc93915ed 0x1b3c57fc22502a6 0x20ac3bf84511352) (w 0x20ae02086530f2e 0x1c14583c24f1209 0x15744a683bd0582 0x1e5c071877f08a2))) (q (q (w 0x26a4367838f0082 0x1e5c071877f08a2 0x20ae020882b0dd6 0x20ac3c881611749) (w 0x1e242b0804105d6 0x2fbc135482b8ca6 0x148429d82950166 0xbac14283bb0492)) (q (w 0x2c96329882b01d6 0x1d7c4a687490179 0xeec22884010aba 0x5840ec81048e93) (w 0x2c9414287490f22 0x194c07580411056 0x2d9c4bb874c820b 0xbac3a481050d9e))))) (q (q (q (q (w 0x20ac32980eb0ac2 0x1060208285164a 0x1faa082c461151d 0xa164ca85fd134e) (w 0x194e009800b0d01 0x18da3a4c2a70dd9 0x62c41d474d81b6 0x98a0c5c5950e82)) (q (w 0xabc34947eb8326 0x25de071868e9057 0x269e020852506e5 0x1c0a547c0e30d5d) (w 0x244615d82c11222 0x274c36687fb16a1 0x244417988390422 0x19943b48bb90dd2))) (q (q (w 0x38c4d38a8f0e76 0xdec52a491192ee 0x1e1c1d787f086f7 0x124414a8865079a) (w 0x157453c8427092a 0x274c36680c313ce 0xbac07582ab114e 0x104292800501c6)) (q (w 0x124607182a70dd2 0xdca24ac2af0e91 0x124602085250922 0x46c1b7c36f00cd) (w 0x16b408085a9022e 0x275415d82c515d6 0x290c30d815305ea 0x76433287690d5e)))) (q (q (q (w 0x1aba3a4c49101c6 0x38c0a986cd10c6 0x21d23a4c7490922 0x124407186e90e4a) (w 0x25cc35747258e92 0x1c9437486cd0fe3 0xdcc24880e30e92 0x1dc21b9c0410a4a)) (q (w 0x1fa248c9950a7a 0x874357407f8882 0x13542a94725844a 0x290e10085048e93) (w 0x29f252ac4c314e9 0x18404e4a7d863a 0x2ab402b810880c3 0x2a3e06680ec813b))) (q (q (w 0x2c9622d858d0af1 0x1f5a598c8610eb5 0x149c54b47d78842 0xabc222811a9677) (w 0x2cfe575810102a6 0x2cfa4e7c9cf0ec9 0x29043ea4b3f8576 0x298c555891b1483)) (q (w 0x28c45204b4980fe 0x2c945624a419592 0xe1c54b8760958b 0x2c965d186ce952f) (w 0x18e436c8b490dd1 0xaf415f87af0dbe 0x23d43814b49967e 0x1104131856f0056)))))) (q (q (q (q (q (w 0x1be4379863d113e 0x2cfc5a486d516bb 0x2cfc3754b49855e 0x2db659f8b4a96d7) (w 0xdcc036809d0d31 0x17f4301863904da 0x1b7c36c807f1556 0x17f423d8b3f14c6)) (q (w 0xbe45318aab00fe 0x11d42be84e916da 0x2d2429a82bb0dca 0x1b6431c86df0902) (w 0x207204ecb3f0dd2 0x200a23dc129025a 0x20740618b6d852e 0x17f4305847b08da))) (q (q (w 0x2745318aab00fe 0xdcc17580eb0dd2 0x1b6436f84811692 0x2761578b6b167e) (w 0x2ef2236c12113ed 0xf8c5c2447b825a 0x2a5e1c48a9693ef 0x7e41c9896f0329)) (q (w 0xb34191806f03fa 0x163c2ef85cd0bce 0x15bc01585930012 0x98c236896b16aa) (w 0x227c11f82410882 0x9b41b983c904be 0x2604e82a91692 0x151c15d82eb1589)))) (q (q (q (w 0x243738b490a6a 0x23d413e406f967e 0x1104131856f0056 0x1d9415483c9113e) (w 0x1bc58d86610e6e 0x11f2004cb3f0012 0x1e6a037c13d0842 0x98c2b7802b11ea)) (q (w 0x1dd4338889f0882 0x151c17587670e8e 0x2459f86ef06e6 0x112c5be400986e6) (w 0x2d6c4058786813b 0x19840b089e284fb 0x130c00d8762859b 0x15dc5a1855b08f2))) (q (q (w 0x46a1c9c29b0af2 0x1e3c0b0811b8872 0x9f43748aeb0202 0x1aca23cc2bb0012) (w 0x1d6417582951546 0x202c2bf80eb0492 0x2722e6c2bb0012 0x15642ad829b0982)) (q (w 0x9243c5857f1686 0x8ac50c8aac813b 0x1dc4336826d0d66 0x202c2e6857f0983) (w 0x2415d8373013a 0x144428a84bc8b9b 0x2a743de8025079e 0x3cc4d9846f091a))))) (q (q (q (q (w 0x12f62d8860f130a 0x40408d89810d59 0x17340a982bb15d6 0x402e411b88f2) (w 0x12f423781c7153a 0x166c2d180f3130a 0x1c42eb85b10c1e 0x71e4c0869880bb)) (q (w 0x1b9440686e702c2 0x2415d811b0dda 0x243cc411b88f2 0x12f6406878e88f3) (w 0x115a2e6c0190a45 0x20342998b4311ce 0x177e4c0869a8baf 0x1ba23b3c8610d45))) (q (q (w 0x71e3738161038e 0x1c1c44fc0cd114d 0x5741c148f58012 0x241b984c08707) (w 0x11e608d88f508f2 0x177a260c35d0b99 0x116c36d870302a6 0x15622e6c2bb0af2)) (q (w 0x14c42e645df93be 0x1b6e4cb8aea8b9b 0xec444f895d0e01 0x13022e6c5cd0afe) (w 0xf2436d48f5897e 0x173415d853507c6 0x2d0c47a85588b9b 0x1b6e2bb855b11ce)))) (q (q (q (w 0x23d61d8895d13b5 0x1ef244fc89f0235 0x1f8c19b80251302 0x2cec3e181f901e6) (w 0xec45de81530706 0x15e422d86e90a4e 0x14d436f82bb0afe 0x1734375889f0daa)) (q (w 0x17340e3811b08f2 0x1f3a08dc11b08f2 0x15e43c981c788b6 0x14cc00482bb1016) (w 0x11d43e78792866f 0xe341e7447988b6 0x9f43ac85070676 0x15f427486ed0492))) (q (q (w 0x246213ec78b0a66 0x1f3c247846f011a 0x1e4c21c838d930a 0xafc079847904fa) (w 0xbb41b98707057a 0xaec3b8866d05de 0x11e608d80090f16 0x14cc23a827d0dc1)) (q (w 0x163437682490f16 0xbb417584790d66 0x243c583370576 0xe34079427d8236) (w 0x245478706866f 0xa740568932871b 0xaec1e4838d048e 0x1bb408d83e305de))))))) (q (q (q (q (q (q (w 0x27213ec27d0012 0x165c0de409d901a 0x20cc0c289b313c2 0xbac07589d5052a) (w 0x208c506848e871b 0x15c3604479874a 0x11bc04289188b1b 0x1f3c1d980f30232)) (q (w 0xaf415f895d0872 0x1c0c25e87690b9b 0x1b864f183730576 0x250c4ec838d0d59) (w 0x11ba1c6caeb0202 0x167c30987cf130a 0xaf415f838d08f2 0x40437089d913c6))) (q (q (w 0x2741768aeb05de 0x9f41b982bb0012 0x16fc23742ed8236 0x27e44c2894101b2) (w 0x1c0421c88a70f9e 0xdcc004809d05da 0x1bfa176c2bb04fa 0x19743b087850b9a)) (q (w 0xbbc575810105da 0x9f41b98009013a 0x2572176c2bb0236 0x12b41ff838d875e) (w 0x1f3c22d80ed0186 0x1d4a23cc535097a 0x27417786ad10a2 0x148204ec2bb0012)))) (q (q (q (w 0x9f429a809d071a 0x27612482ed0236 0xaf415f8439066d 0x1b9c31c86df05de) (w 0x9f41b986e5101a 0xbb604e82bb0236 0xcde284839f0db9 0x141c24684e911f5)) (q (w 0xa404285a6895b 0x4643ef89411312 0x1ba4453846d01e6 0xaac21c829d0202) (w 0x1b9c08d82ef05da 0xaec13e86e5101a 0x175c2ad4029813a 0x11bc1d2891885db))) (q (q (w 0x1ba44c287cf091e 0x93c36a82bd057e 0x203437380290872 0x27436f86390dca) (w 0x9f408d82ef0576 0x14c4510402986e6 0xf8c1e48aeb015a 0x224a04ec2bb0052)) (q (w 0xf8c14e827d815a 0x12f615d80290792 0xa41278a8f0da9 0x27408d82ef097a) (w 0x3cc4fa86b28053 0x1dc412f82ef0fda 0xa411e82bf057a 0x141a04ec0090e0e))))) (q (q (q (q (w 0x36419180ef0676 0x163c0fc85b90bce 0x11b40158a770b26 0x9041e789bd04c6) (w 0x97c2748517047e 0x202c23a8b5b0afa 0x1dc433680290576 0x1e2c29a826d0e86)) (q (w 0x2b44079411b8012 0xbe40fc846d097b 0x46c3c981610b4f 0x243b8866d06e6) (w 0x7e425e411b84da 0x1dc433683730f86 0xec423d81530012 0x9b4576811b005e))) (q (q (w 0x27601482eb013a 0xa9c08dc7af0051 0x27440680290e02 0xdcc2d3447b8576) (w 0x20343b28661097b 0xa9c13682bb013a 0x12f223dc02908f6 0x11ec08d89e31396)) (q (w 0x12f208dc029054e 0x1d8432e80290f5e 0x96408d8bdd0236 0x21e4521411b8052) (w 0x98c18e81850f1e 0x145c11e83cf1062 0xa4330876504be 0xbbc0b0815d0296)))) (q (q (q (w 0x52e1b9811b05e2 0x2df4144855f14e9 0xa6c14e84c30272 0x8ec29a8af50aee) (w 0x20343d7825f0dfe 0x46c177814b0afe 0x27401482bb01d6 0x52e0758b6c8237)) (q (w 0x1ebc382825905d6 0x57601480ed0186 0x12f41c383891675 0x5743d7802f13ee) (w 0x2720aec11b0052 0x219421382a516c2 0x30c066814b0052 0x964175815d01da))) (q (q (w 0xa60a980290236 0x15642258b330a01 0x276124855b1686 0xaec04e81c90ddd) (w 0xdcc38480090f42 0x9244b6411b8052 0x52c3d786ee8297 0xaec00487a10236)) (q (w 0xdcc01487090792 0x46c0a586ef054e 0x243d082bb0792 0x1ad208dc3730052) (w 0x2720aec153171a 0xdcc00487a10576 0xf2415d814b0052 0xdcc01480090f42)))))) (q (q (q (q (q (w 0x19c40a984bc813b 0xdcc08d826d0eea 0x93c3b1414b8052 0x156436988f109be) (w 0x52c152855b1686 0x1e8415d809d0dde 0x1e3408d853b0012 0x1ad204ec02906e6)) (q (w 0x243d089dd14be 0x267c04e802906e6 0x46e04e82eb0052 0xaac28088dd0da5) (w 0x15743ca844b08a6 0x12044f2809c8297 0x243d0811b0296 0x52e1b982bb0052))) (q (q (w 0x52c37782a70235 0x57208dc02906e6 0x26aa0a5c3730052 0x27408d85550556) (w 0xdcc00480290f42 0x238c2ae409d8296 0xa6c5998a748237 0x46c27186d282bb)) (q (w 0x2401487a10556 0x260a5809d06e6 0xb94140402985ea 0x46e3d78702813b) (w 0x1fb2014c1530051 0x211c3ac414b8322 0x1d425242ef8186 0xfe652b83f885e3)))) (q (q (q (w 0xa223dcae70d65 0x54c23d44bd855e 0x279a23dc009097a 0xa6014847b0afe) (w 0x24ec01289290b49 0x10e4079895d07a6 0x2438187690f1e 0x89417b44bd8052)) (q (w 0x244e886ac8aab 0x1722afc029097a 0x273c07680c9019a 0x244e88373059a) (w 0xfe2166c22f0436 0x10e407688651282 0x8bc2af82cd0df2 0x12f400485550436))) (q (q (w 0xa600482f70052 0x8be15582a70d6d 0x1e1a014c1530051 0x14d436d88f508f2) (w 0x11ec014824f05ca 0x295c10d805c859b 0x219407682f7093e 0x1ab435286310872)) (q (w 0x2416689d10aaa 0x93c29a86db0afe 0x11ec1b9802905ca 0x274435a402982a6) (w 0xa40a980090f36 0x2e0c252400986e6 0x17612988f28053 0xb3628f83bd0981))))) (q (q (q (q (w 0xaf615e82151541 0xc4e188831307d9 0xdce1cc83a31445 0xfe6123828b0501) (w 0xc6a23cc12b0e59 0x1ea223dc1a30336 0x16c441883110c1e 0x14fc09680930faa)) (q (w 0x123c4e583650a22 0x2aec2a9854f154a 0x22844c581f913c6 0x24e0b082af087e) (w 0x2a42189c0cd0625 0xd962b3856d03f2 0xfac1f480d312a1 0x127e2008a92891f))) (q (q (w 0x29e05280a71645 0x212c25284e10a45 0x56c4e044bd95de 0xbd40a3891a8a47) (w 0x17e22aacabb05e6 0x10ee56485530876 0x2720b3c44d02cd 0x93c22c409d8a6a)) (q (w 0x157e4bb868888b3 0x294a2d2c46107dd 0x15a4179881f09fa 0x14f40208525112e) (w 0x16fe15b85528b4f 0x6340de45cd89a2 0x15411681c08baf 0x5d60dc81748cbb)))) (q (q (q (w 0x6418b831b07c1 0x1b861ae801b0022 0x1b923d4c2250a11 0x23da293c02f0a4e) (w 0x28c53747bd834e 0x246c58b40a381ea 0x2aac55d86110faa 0x3d415f855481eb)) (q (w 0x35a2aacb9f0c22 0x1f8e13d82770252 0xc2c181816b0edd 0x208e21f85cc9017) (w 0x16c610c822d0b61 0x6342688ad91075 0x12d428c483b8566 0x77c0f0894690f3))) (q (q (w 0x98c52780f2913f 0x216417c82c50586 0x1db42a648a782a6 0xbc418d476d8a9e) (w 0x248449148dd877e 0x2aa41d9897091c7 0x1424048811f0732 0x47e07980ef0a0a)) (q (w 0x14f444b8a530ad1 0x24e04989ec91e7 0x23761de83d911b9 0x21ba47ac58516bd) (w 0x524244486f8872 0x11bc16384ee91f7 0x179c2d785ab0b22 0x32401283610646)))))))) (q (q (q (q (q (q (q (w 0x1224437833b011a 0x3b43ef89850bea 0x9621c852901e6 0xb4c41b8afd05a1) (w 0x1732046c2491066 0xb5446242d1884e 0x3240a280ec85a7 0x17bc0d58abe828b)) (q (w 0x1272277c32f12a2 0x13bc1f685170772 0x51442380ef0096 0x12760668529141e) (w 0x2cf2277c1511669 0xb1c09345af8492 0x20de11085fa824f 0x152a437c4d11249))) (q (q (w 0x1552462c5410856 0xaf45e34555855e 0x22c01189149233 0x3cc17a82f90252) (w 0x2456131816101da 0xc2c18282390edd 0x2aa41b285048617 0x23ee21c88fa9237)) (q (w 0x141a491c02b04c5 0x2c3c0a48aa906ca 0x17dc230843d091a 0x210a492c39f15ae) (w 0x93c14d493b8b6a 0x2e9c4044943859e 0x20242508ba692db 0xb6c2c085789013)))) (q (q (q (w 0x2a9c2fc49718a6a 0x9543eb829c92ef 0x95c3eb4989802e 0x2624106829b053e) (w 0x25da4c5c5770af2 0x25de55d8aab0c22 0x199a4cbc2a7114d 0x2c009863701c6)) (q (w 0x14e431f49ab802a 0x18ec5dc86329383 0x192432a803914da 0x93c14482cf0c96) (w 0x19cc00a80130016 0x273e02280471166 0x54c31989d10ccd 0x192c15d89cf0ca6))) (q (q (w 0x2c1278289059e 0x11402380150026 0x24460048910939f 0x18fe31f89c1139d) (w 0xd724e0ca9d0ccd 0x14dc3e844e789ce 0x19ba3e8c049008a 0xa9c15a8643129e)) (q (w 0x1604590835c939f 0x19bc30e8455089a 0xad415889cf0c86 0x2c009825f054e) (w 0x18fc31d823d002a 0x223c0b6835c939f 0x2746039800b08aa 0x27442ae84df09cd))))) (q (q (q (q (w 0x139c22689a889cf 0x1fb415881850c3a 0x54005801304be 0x19bc273c63f047a) (w 0x18ec4e7867316c6 0x5400580130cc6 0xfdc32f49cf8172 0x1f3c21c845b10ca)) (q (w 0x198c02480450c96 0x4c00589cf0c6e 0x22fc24449d1802a 0x10e4024804510ca) (w 0x274414880ff0286 0x18dc3318043008a 0x54009800b139e 0x27464d4861c917f))) (q (q (w 0x2c4e788bf0181 0x253c3f440c18026 0x1dc02480450a36 0x22fe58f863e8fd3) (w 0x19bc3f48537130d 0x18dc00484370c86 0x2c00986630fa2 0x197a3e8c427002a)) (q (w 0x4c33187d1117e 0x5406086530016 0xd7626d835c8fa3 0x128a3f4c4eb0ccd) (w 0x22fc32f83f708b6 0x4c3318049008a 0x5406086530016 0x57c52c40c18fa2)))) (q (q (q (w 0x3041f1840a8fa3 0x4c0aa86628817 0x22fe00a86530016 0x270207bc19f01ed) (w 0x11429b83ff08b6 0x2c00986630092 0x193c45f83bb002a 0xffa205c40b0cbe)) (q (w 0x102c20643ff8a66 0x102e05c80c18182 0x102c206c7af0c75 0x102c31d82b50c7e) (w 0x102c273863a917f 0x6fa205c8bf0cde 0x198a273c1bd0116 0x2c20586370fbe))) (q (q (w 0x197a45fc0150026 0x1141d783b107fe 0x1f3c22d83cd0092 0x18fc294864b01f2) (w 0x18dc33184390182 0x54009800b0816 0x16f40d487e287ff 0x195401c85990f5a)) (q (w 0x15a23e7c63f0c92 0x19cc14d82bb0fd2 0x1f3c25881d70b5e 0xc8441a82cb033e) (w 0x145c1da864f063e 0x261443283cd0bea 0x10e406080eb00f2 0xffc45f840b0c6e)))))) (q (q (q (q (q (w 0x4c331863f0a52 0x1fa612480150016 0x12c457284f91179 0x193c319831f0f9e) (w 0xac4337802b0c3a 0x22d44c287ed0cbe 0x8f45c587af1282 0x12402387e90c76)) (q (w 0x3ac31f852900f2 0x18dc33184390182 0x54009800b0816 0x156a023c3ff117e) (w 0xf3433784270b0a 0x3061d8804715e2 0xc7c1a589190c65 0x22a453185530a7e))) (q (q (w 0x155415785eb088a 0x193c32486550072 0xdd41d6434b8c7e 0x3041a5864a86eb) (w 0xd2e00a80130016 0x156c5a1844b06b9 0x11c314857f0ab2 0x19bc00a80130016)) (q (w 0x17c333434b8696 0x30432580090696 0x17e00a800b0026 0x10140b7829101fd) (w 0x2fa021c043008a 0x10c00583c90026 0x190c023805f0cbe 0x11d44d586728087)))) (q (q (q (w 0x24317840507ee 0xf2402f865f0086 0x10e0238049008a 0x9b417582e915d5) (w 0x1141fb87d70c7e 0x261c29980130092 0x10c3ed84010776 0x11c039807900ee)) (q (w 0x19bc3fc873480bf 0x1f5c02f864311ea 0x261c1fb853308b6 0x11400983bb0802) (w 0x11c31f85290092 0x1e403b80430fb6 0x1274329404580e6 0xe400a86330172))) (q (q (w 0x1f6c31f86490caa 0x1cc03c80770086 0x103401cc0450cbe 0x10bc46540438c7e) (w 0x18742c287dc808b 0x10c15a82b10cde 0x5400580130c86 0x2d1c01c863b008e)) (q (w 0x18fc01c863b047a 0x4e12487e68017 0x19aa00ac5250081 0x17d42a8400b8016) (w 0x247c43386be8073 0x12041ac8a9b084e 0xc6c2008acf0c52 0x1412021c00b0632))))) (q (q (q (q (w 0x1ebc32d40478442 0xa9c45386291266 0xc6c30485e5061a 0x12600586470c96) (w 0x1204203891f0dc1 0x1ce12480bc80bf 0x14cc32d8a8f0c55 0x2f40a980df1266)) (q (w 0x18dc03986290636 0x1ce00586810012 0x3d430a80570465 0x7e4065808b1482) (w 0x2aec07680f305ea 0x207c1b681530f86 0x18242f2830d1142 0x24c3314077855e))) (q (q (w 0x18ac00486370086 0x198a021c6bf00ee 0x2284213849f122a 0x18ac02186470552) (w 0x1794186831700ee 0x1afc00486370c12 0x27541b740438016 0x189c2d4811717c6)) (q (w 0x22c57585ad0202 0x3cc0fc82bb058a 0x17940a982f905ea 0x1de17580490c12) (w 0x12403b815317ed 0xf741a6404985d6 0x12243e3845b0c56 0xd6418c891f02c2)))) (q (q (q (w 0x1de00580090c6e 0x1da03cc2ab13a1 0x10c0248079084e 0x10c07580728087) (w 0x18dc071801c8087 0x158400a80f900be 0xbac1a7835706b2 0x12600580430d02)) (q (w 0x17e23289990911 0x3ba039c03d1049 0x1de507805711c6 0x127a03cc2b112e5) (w 0x8244b6408b88a2 0x274599873914ea 0x276005824f051e 0x4e429a85810725))) (q (q (w 0x2ccc53a88b3013a 0x27641e8739049e 0x1e641598ad904b9 0x1ba4357818d013a) (w 0x131c3668a7507f2 0x1ce41278b330a6a 0x2c3bb8620813b 0x23944bd86e8817b)) (q (w 0x128405e878f049e 0x1c6c39c809d03da 0x25c42108a0a8183 0x2740ec80c10f32) (w 0x154a04ec71b107a 0x160c3c780c1887e 0xad415886168197 0xb5404e87030f5e))))))) (q (q (q (q (q (q (w 0x10dc2a9409d8e36 0x1e3c16c879881f3 0x72c05e40ff8efa 0xb4c13e40bd83da) (w 0x3fe124801301fe 0x253c1be88bb1411 0x1ba41248b3301fe 0x27638d82d5013a)) (q (w 0x3fe1be88e71411 0x1e6405e88e50f1d 0x954374855b041a 0xa74009857701fe) (w 0x3fe16a88d50e6a 0xa6403783bb1125 0x1be38d809d01fe 0xc1c101898903ad))) (q (q (w 0x235403780bd0926 0x1f5a037c71b05aa 0xdf41bc806f1022 0x3fc46a84211412) (w 0x233c38d82d5013a 0x15e2037c71b05aa 0xa7c28e82570fae 0x1c6c16a806f167a)) (q (w 0x1ba415a80ca80df 0x16043cc84c70b5e 0x2ec47286e8817b 0x16fc36640cb8f32) (w 0x1e6421f84c7039a 0x40615a80c081ff 0x3fc06580a50039 0x2c04040cb8f1e)))) (q (q (q (w 0x3fe005876e8103 0x1caa0ebc00b040d 0x2c18d41ed8016 0x8260058358840f) (w 0xc5a106c00b06ad 0x2c426427d8016 0xb6600587448533 0xb5a174c00b1399)) (q (w 0x2c53f42d78016 0xc6e0058a6a862f 0x37a1a5c00b105d 0x2c5d340df8016) (w 0xd3e0058b72869b 0x28521abc00b177d 0x2c40543598016 0xdbe00584bc86bb))) (q (q (w 0x23721bcc00b08f5 0x2c185437d8016 0x2e00588088617 0x32c00981010dd1) (w 0x160c3cc878f017a 0x1c6c04e806f0b02 0xad440f406f898e 0x2f63cc809d898e)) (q (w 0x1e6c05e8a950dd1 0x207c3cd40bd801e 0xacc40f40cb898e 0x11542268a088203) (w 0x1b3403c86ae8727 0x2f454a86e909c6 0x26ec5af400f801e 0x95c00e40bd8f1e))))) (q (q (q (q (w 0x1f436643dd84aa 0x137403ec799098e 0xffe3cd87990a7a 0xffa205c3bb0f95) (w 0x1d521adc35b13be 0x1c0c3c380cd108e 0x2041d5806087ff 0xa7403581d3020e)) (q (w 0xbec17f82fd0536 0x12041ee80b90fca 0x82c00e855b017a 0x1ae158811a80c3) (w 0x2ce41f581290bc5 0x20c28985170ad6 0x1e1c040846104be 0x1cf429d82b103a6))) (q (q (w 0x1ba4035826d1286 0xef400e852100c2 0x138c4ef84e10416 0xf743b4866513a6) (w 0xe4c3cb8525017a 0x1e6c38d800f06b6 0x2cc2ed406180de 0xad408d406b84d6)) (q (w 0x2f615a80ca8107 0x3c1ee806b0dd2 0x73409d406b8f32 0x2f43cc40cb802e) (w 0x148429b83fe817b 0x1f435783dd06fa 0xa2c148868f04d2 0x1e6429e80bd0dd2)))) (q (q (q (w 0x1c6c007806b0f36 0x702007c06f00c2 0xa62030c1bf03b6 0x1ae185835d02ca) (w 0x81409980990101 0x8ec5a3406f860a 0x23c41bb876280fb 0xaec25289a9122e)) (q (w 0xa9c16e8287030a 0x138c00287950a62 0x1f603e802f0d5a 0x26636580790d59) (w 0x1e4c00289dd00fa 0x1ef203ec77b005e 0x95444540bd8576 0x8442eb86ca820f))) (q (q (w 0x3b40a1830110e6 0x14e458982830186 0xb3c07587c1034e 0x175a08dc24f107a) (w 0x211c3a941338442 0x7cc1bf876282cb 0x76e0c284e31352 0x2474236812b0ad5)) (q (w 0x144c11f82410096 0x98427381bf0432 0x76a102c02f037a 0x237c0b2820511e2) (w 0x1c6416781330d96 0x98a0b2c539049e 0x3bc0dc8877022a 0x69c56d80c301da)))))) (q (q (q (q (q (w 0x93c38c82cf02ca 0x26ec380811b05fa 0x1c643c987d90d5a 0x203a08dc77b00fa) (w 0x6240c88ac7141e 0x46c11e81270fda 0x26ec01787370eca 0x1f43ec86ad0e32)) (q (w 0x109c513411b8f26 0x63436589a909c6 0x69c22c4165830a 0xb3c00586cb0266) (w 0x6e63f68701051e 0x6e20edc6030211 0x1dec08d868d02ca 0x1f435687191376))) (q (q (w 0x1f74365407d8f26 0x80c1a5411b831a 0x138c03c86ca82cb 0x80e3f988768373) (w 0x1ab403e811b0f25 0x46c0dc82028237 0x1ab43bd807d0f26 0x46e29a8b0880fb)) (q (w 0x1e520dcc91f1351 0x138c0dc8bb9122e 0x1b2c33087370eca 0x1f43c986ad16b2) (w 0x80e48f855c8373 0x291c3e68239111d 0x8160e8855d03e2 0x80c10280a7062d)))) (q (q (q (w 0x14e4343420389c6 0x3bc0a8880e840b 0x80c03e424181e6 0x1f60dc87190f26) (w 0x1b2c3568b870e01 0xb3c22c420380fa 0x1c641478133034e 0x80c3c786ad0d96)) (q (w 0x1d4a0dcc07d0372 0x634346878f150e 0x1f436581b90d5a 0x1b9c05a8a9880fb) (w 0x1f9433141b980fa 0x2434680b5051a 0x80e03e86e70ef6 0x14d4101801706ad))) (q (q (w 0x24346807d0dce 0x1ed41b742038ef6 0xebc12483c306f2 0xf1a134c5311442) (w 0xa843db858b0ae2 0x288413480ad053a 0x1f437385310492 0x80e101877b0f26)) (q (w 0x1a32134caff0f1d 0x1b9c10182690172 0x27c448f420380fa 0x1dec175879316ce) (w 0x80c3ca8525000a 0x32c0f689a8800b 0x2bc331824b039a 0x1e4c03e86e7016a))))) (q (q (q (q (w 0x1b2c3bd80090d1a 0x1f437380b9000a 0x14362868c800b 0x1e12002c6ad0ea6) (w 0x1cdc3b2840b093a 0xa2c3f241ed8cc2 0x1c6403e86e71586 0x92c0f64203800a)) (q (w 0x7b605c868d1586 0x1c04356807d0dce 0x136c48f42038406 0x1e4a134c55b0ab2) (w 0x253c3ca42dd8aba 0xbee00287190f26 0xb763c984e105b9 0x1b9c14887e50371))) (q (q (w 0x15c08f41b980fa 0x28b208fc6610e6e 0x1d94507811f13ae 0x141427585090e6e) (w 0x1b2c11081b90d1a 0x103c2ae89a9098e 0x1c643568975168a 0x80c3bd8793000a)) (q (w 0x1c6208fc2dd05f6 0xbb20dcc0050372 0x1e4c00287950fb2 0x26dc37342dd8406) (w 0x1e4c3658bcd00fa 0x80c3bd811f084e 0x7d415d8b6885db 0x17ec1e6891d1252)))) (q (q (q (w 0x1d9450781451436 0x27bc42f41f583b2 0x7d4380828b13f6 0x1c6458088650f0a) (w 0x1dec08f8427000a 0x8840dc868d0406 0x27c00b86ad05da 0x7d603e86e7049a)) (q (w 0xbee0c2885315dd 0x164c15d89ff05b9 0x17ec4a083cd1252 0x21943c28a0f1436) (w 0x8840fa8a710e02 0x109c0dc868d05da 0x198439b8765023e 0x1c64356807d0dce))) (q (q (w 0x1e3c101877b000a 0x17244a140058f22 0x1b2c15b800480fb 0x6e62238748823f) (w 0x111408f88af0d95 0x1b9c00280b90ef6 0x31208fc78f0132 0x144c2888a450222)) (q (w 0x153455581e70f5a 0x71415b85cd1576 0x7fc1d183990306 0x7044378505034e) (w 0x8844a38185031e 0x1d9439b866100ae 0x1b2c268811f0d1a 0x1b9c1258173000a))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c3a986ad0132 0x1114561877a818b 0x31404c86e70b9a 0x2663c786cb000a) (w 0xadc01cc4450071 0x4460e888c6818b 0x1208fc1311159 0x29e43734131916a)) (q (w 0x143bd8099116a 0x5144658a4483cf 0x1a343808a0f024e 0x132437382910516) (w 0x111445088db056a 0x28d429280e30e32 0x14f43c7877b0d5a 0x79e3c881e7000a))) (q (q (w 0x7d600288b50ef5 0x233c04c82fd14f1 0x1e5416a8013027a 0x80e04c829903ce) (w 0x80c0fac1f50dcd 0x209c26380308407 0x26410181f5033a 0xc6002877b088a)) (q (w 0x41c33180a50fcd 0x26416a88f10062 0x29e2018c1e70f2a 0x1c0409886e7051a) (w 0x1d9439b86610aaa 0x2434680050132 0x1e3c3bd80310e32 0x2e44bb86e68063)))) (q (q (q (w 0x19841578a5f0d1a 0x1401887650e6e 0x19844bb41078d5a 0x1ab400287650e6e) (w 0xc2002c005056a 0x4c600286e70166 0x65c4fd81ed0e01 0x41c38c80990062)) (q (w 0x1437387910d5a 0xc405d81310cc6 0x119a002c0050dce 0xc62b48567058e) (w 0x2bea002c0050f1d 0x2ce42f1409988da 0x1cc23088071596 0x144c11f80230132))) (q (q (w 0x97c07982630f5e 0x2ecc0178a8302aa 0x41e26f89168133 0x5844e589e31229) (w 0x45412f41318552 0x6762f68324832f 0xc1a0f3c0570681 0x8ac388816f0b06)) (q (w 0xaec3b489d90422 0x30c07086f90e5a 0x1d841dd8475119a 0x1d842f083e083db) (w 0xe1c203808b08a2 0x144c0cb408b8712 0x144ca84871396 0xe1401784910116))))) (q (q (q (q (w 0x109c519408b8712 0x272a0fac4031526 0xe241c28487032e 0x7d43b083e90a2e) (w 0x65e0178389070e 0xee413081890339 0x101c0f683e90a2e 0x22c3ba8197000a)) (q (w 0x19441c483870792 0xbc18e8727068a 0x1da411589d88117 0x12443ba82d30e22) (w 0x1cb437c4197805e 0x83c28580c301c2 0x11d44068b8f0576 0x2e020cec5370eea))) (q (q (w 0x38c38885030b0a 0xe140cb8769033a 0x6ec13041978716 0x26543b48513151a) (w 0x2a5c0cb80050716 0xcf4027808b0eba 0xe1c0f386850682 0x1fd20cec02f070a)) (q (w 0x2e5c2818487137e 0xe241c583850ed2 0x1dc421b8a3283db 0x65c002819d03da) (w 0x13c045875d152e 0x79c3428341067a 0x1a941c38385005e 0x65e2c280048117)))) (q (q (q (w 0x120cec5830009 0x114400241ed8afe 0x80e203800483eb 0x12107c4530009) (w 0x11d400242d3889e 0xbb6239800485bb 0x1217ec4770009 0x100400242ff880a)) (q (w 0x5be0b78004864b 0x121a2c4490009 0x11c4002434b8896 0x5a60b4800486b7) (w 0x120b8c1710009 0x126c002435d892e 0x1624c800486df 0x11fa1bfc48108f9))) (q (q (w 0x120422b43898902 0xeae24085868717 0x169208fc135023d 0x14b409241358a56) (w 0x49e2968126824b 0x123a1e8c12107a1 0x55401243dd8a5e 0xc62968030804b)) (q (w 0x1a921f0ca2b1235 0xffe3b489d90456 0x182405789470d09 0x1b0c0c281a30442) (w 0x1da43f28a791066 0x1d2c04586df0d4a 0xa440f386848803 0x1a941c383850802)))))) (q (q (q (q (q (w 0x1c443a5808b0dbe 0x26c1ae408b87fe 0x2435d409b86de 0x108c29043858cee) (w 0xffe20f8520870f 0x122200c01b16ed 0x24f400c801b0022 0x1b1a202c4e10093)) (q (w 0x101e38a86890f8a 0xcf41a180550b69 0x10438e4055873e 0x107e0578140881b) (w 0x26cc1d889bd08cd 0x3400b81a4885f 0x5e0458830801b 0x1cc2224c08b101d))) (q (q (w 0x22c2cd444b8116 0x114604585f8889f 0x1c2229c08b0b55 0x22c2d640718116) (w 0x119e045859e88af 0x17f2238c08b0bfd 0x22c2cc44738116 0x11de045859088eb)) (q (w 0x27fa23dc08b0fa9 0x22c4b3447d8116 0x1206045899a88ff 0x2992247c08b12a5) (w 0x22c55b44918116 0x125e0458ab08927 0x2ae224cc08b0b2d 0x22c4ab449b8116)))) (q (q (q (w 0x8c60458230893b 0x2ed224fc08b1581 0x22c04344a18116 0x12f60458b64810f) (w 0x2a42273c08b1771 0x22c119450b8116 0x14760458a308467 0x23a2295c08b1385)) (q (w 0x22c3d6452f8116 0x15c604586688aa3 0xd9207ac08b01e9 0x22c2d843658116) (w 0x10ee045843a8aff 0x922c1c08b1499 0x22c03b40258116 0x1556045855480ef))) (q (q (w 0x265a2c2c08b1249 0x22c3b645878116 0x90604582408b23 0x29b2045c08b0131) (w 0x267c2ac409981b6 0x80407a459789b6 0xbe409084d10a0a 0x91c4824599855a)) (q (w 0xb4c1a285008b37 0x16961a5870c8b3f 0x16ae1a5820f0091 0x8b428483a30e9d) (w 0x16544ea86888b5b 0x90c122819f106a 0x9e438a86e30d8e 0x4ac15782b5056e))))) (q (q (q (q (w 0x1cbc228847b1332 0x225c208853d0cb2 0xb742bc412b8a5a 0x1f9431b42458a66) (w 0xa4413cc0af016a 0x26629c80988823 0x7b42ad8b430b49 0x29605287d68b4b)) (q (w 0x196439785550ef9 0x2d0c26f870c8b5f 0xa722d8c7810ab2 0x15ce2b98249014a) (w 0xaec22d88970f05 0x1e0c16786fd0a5a 0x156a009c0a50026 0x16c63c085b10832))) (q (q (w 0x2060b481710101 0x9242d880130539 0x5444b4013814a 0x16c43b987150f06) (w 0x5622d80a50026 0x4c2d885af0e29 0x542b9811b0dfa 0x1c542aa86fc8027)) (q (w 0x196439782d505ca 0x1df43ee8781002b 0x3d2009c013119e 0x169c16180a5858a) (w 0x1964397877d055e 0x1e0208dc0130f06 0x46e08d81698fba 0xc2c181811f0531)))) (q (q (q (w 0x21a4079411f8516 0xb3c08f41719202 0x1ae148806a823f 0x15a427585ad0255) (w 0x236c296881f0a7a 0x4ac16481708257 0x111c21f8433022a 0x1964397881f11b6)) (q (w 0x129453e874e8257 0x14f42b4817189f6 0x131c0b842c5898e 0xc42da8a3c82e3) (w 0x19643978a0f02e2 0xb2426386a90efa 0x4ac26484cf058a 0x49c296853d033e))) (q (q (w 0x47c37e87830efa 0x1c5403586890d52 0x4e0b480130236 0x1292018c22b0d51) (w 0x69c42240338066 0x46e107855680d7 0x47e1a5820f0e19 0x2cba07fc0ff0535)) (q (w 0x22943a7412b8ae2 0x1b1c1108559098e 0x5a63be86a90026 0x5c626882211149) (w 0x1aa40b487810e9e 0x5a63be80130d8e 0x1c34162c34b0ab5 0x156c107855909b6))))))) (q (q (q (q (q (q (w 0x6d43c0430b82d2 0x1df400986c70616 0x46e270811a8617 0x15ce2ac84db0b49) (w 0x4c3be80151315 0x4e18587830a62 0x1e0c00985730f01 0x1412009c1690616)) (q (w 0x1124077401589a2 0x1664550416980ae 0x15ce215847a8617 0x169612882530c51) (w 0x7d22d6c1f50aad 0x16c63ee89a9133e 0x221a2dfc7291351 0xf7c07b45c9805e))) (q (q (w 0x3de271855d0e52 0x7bc252823900d1 0x1a60e884dd0222 0x169a2ebc24d0df5) (w 0x118404745e18582 0x178e2308b9d011f 0x12322f6c091090d 0x7fc1ce85f982b2)) (q (w 0x1e94069881b04ee 0xf8c5e8856d0a86 0x14a4403854517c2 0x40d645fd88c2) (w 0xd9c1a1852f00b2 0xf7428585a10ba6 0x121c2fe845300e2 0x150c13b81ff073a)))) (q (q (q (w 0x34c06885110a8a 0x1e94403856d1036 0xf8c2948be117a2 0xfaa000c10508c2) (w 0x104202cc51704e2 0x161435741058172 0x1f444a883e317a2 0x416382c9179e)) (q (w 0x1184066852907de 0xfbc3e88951108e 0xb242308529019a 0x12320d6c001058e) (w 0xcd4138c487022a 0x8d403181e9005a 0x23c22984990bb2 0xb04230852f0386))) (q (q (w 0xb600082c70592 0xcd6230808f17a5 0x254427884bb0059 0xfbc28883b914ce) (w 0xf8c5e8827307d6 0x2f3c19a80710c46 0xb1c16484610a52 0x29741b2402d8002)) (q (w 0x2b5c21e850b08e6 0x2f441f38339090e 0xd9e2308bcf07c6 0x299c0bc84bb09e1) (w 0xd9c1f485110a2a 0xf8c5e8804f0b26 0x11845e780710c46 0xea413881e882f3))))) (q (q (q (q (w 0x299c27883470976 0xf7402d85110042 0x6f4068823502f2 0x188c016827b037e) (w 0x1c42d085d90c02 0xb0419a847d08a6 0x2f3c0d682c70592 0x14a4230800100b2)) (q (w 0x63c49085928043 0x2fb4016c1bb046a 0xf7409a83b904e6 0x11f4160846112a2) (w 0xb1c22985d90b42 0x121408b405b8592 0x19c19e811d823a 0xf9c50d8acd0572))) (q (q (w 0x14bc011827b0b26 0xec42ee85e90b52 0x17041db81031656 0xae408e40238772) (w 0xac0c780270686 0xd1c01181c10932 0x2cac016810309e2 0x14441dc83b714ce)) (q (w 0x17642ee85c1089e 0x8e038862308a6 0x121c28c843d0a15 0x7042c9833902ee) (w 0x344139802d13d6 0x16c01183eb07d2 0xb0423e84530bb2 0xf8c5e882c70592)))) (q (q (q (w 0x8e2308059179e 0xae42fc8091022d 0x40c0c780270322 0x9e2e085dd0b26) (w 0x9c2f78b0f065d 0xfac1f783b9076e 0x8c2f182730352 0x151c00082c90582)) (q (w 0x2f3c1f18bd1035a 0x13c2011c4610a52 0xdb45eb40278966 0x299c288850b07ba) (w 0x840388623004e 0xb1c1648023066a 0x2f3c1f18bd10002 0x1612010c4610a52))) (q (q (w 0x11845e783e317a2 0x24d421e84868047 0x2a24013c4eb1552 0x8c4a883dd1132) (w 0x11845e783e317a2 0x8c1d285f88047 0xb1c16484610042 0x1222010c5290002)) (q (w 0x23c0c340598bda 0x8c02c8427074a 0x118429482c9058e 0x23041ee40238002) (w 0x16e02c83b10796 0x8e01080230d5d 0x12cc1cb8beb08f5 0x2c3c46d8487021a)))))) (q (q (q (q (q (w 0x118421f87bb111a 0x10fc2fb40678a7a 0x8c37686dd0dd2 0x19e0338b0a811f) (w 0xf8c2948bd1179e 0x416382c908c2 0x2e442a86928123 0x24601180910d66)) (q (w 0x158404883ab0025 0x2f4403340918046 0x19e2308bcf07c6 0x24421c85f70f31) (w 0xb2429480670046 0x16a033c001058e 0x118400082c70872 0xb244a840918a52))) (q (q (w 0xd1c1ce4103858e 0x40c44c80270752 0x121c1f18bd100ce 0xb1c02c84530c02) (w 0x1184294808f179e 0x1e02013c0010592 0x9c58586930172 0x8c230848902aa)) (q (w 0x9e04780910a52 0x1e0405c8b1f0d25 0x8c0488027087e 0x17c42284027811e) (w 0x19e28c84b7065e 0x174c3f6817501dd 0x3343e885c900e2 0xb1c16484610d26)))) (q (q (q (w 0x14a441f80230002 0x2d8c013826d047a 0x6343544071804e 0x2465b18026811f) (w 0x11ca033c56300cd 0xcbc53385ef0a86 0x2974533406780ce 0x197435941038a86)) (q (w 0x10a4033847b0f32 0x118459d8903086a 0x9cc02d83b10206 0x11840488781103a) (w 0x8c00082c70592 0x9b411e8529107e 0x16143ac4001804e 0x14a441f89030f32))) (q (q (w 0x8c013826d047a 0x60a011c02716c6 0x65c2ad405b817a 0x2062048c1f500cf) (w 0x85422740bd8162 0xd2c50441038446 0xa9c43a410d841e 0x244208bc55b084e)) (q (w 0x2b544ee411d854e 0x1e6208bc117023a 0x1aba08bc117116a 0xefc103411d96b2) (w 0x1df40cc80bc826b 0x66438940bd822e 0x131c05e84a482eb 0x1cec3328aa70896))))) (q (q (q (q (w 0x5d41ac40bd8552 0xc6c29083bf040e 0x1e6c29a80bd0652 0x1c0c08e86cd09ce) (w 0x1cec33286af0392 0x5a05ec1170efa 0x4a42c38229042e 0x1d5442382f90f4e)) (q (w 0x724154873b0cca 0x1abc05e868f02a6 0x26a446f8392817b 0x7243818b710576) (w 0x45c3be811d0d9a 0x26a2094c0bd0f32 0x2f43cc812903ea 0x2f636681170efa))) (q (q (w 0x2f208bc46d002d 0x2dc35f40bd823a 0x69c04c411d8f02 0x1b4c314821d037a) (w 0x2d40c2819f0336 0x187204cc6b512b2 0x5d605a819f0336 0x5de21684130911)) (q (w 0x281a0bcc3870849 0xbec43b418789b6 0x109c107834b1262 0x2a0a0d6c8d10da2) (w 0xe2c33b83510f56 0x1b2445d88050a76 0x219412782cf1286 0x1b1c1758427035a)))) (q (q (q (w 0x2bc0ba41ad8d6e 0x5d6146824704d6 0x29820ddc6b7070a 0x2e436341e98336) (w 0x1a5a0ddc6b70376 0x54c360821590a2 0x6ee0dd86770d76 0x85e10081fb05e5)) (q (w 0x163a114c3251525 0xcec19185e71766 0x1414283818906d2 0x248c0fe8201037a) (w 0x2241438121002e 0xfb436442359302 0x93c499840b075e 0x9c42b786c684e3))) (q (q (w 0x2ecc2c985b901aa 0x1af411a86d30672 0x624100850713d6 0x18d400b81fd037a) (w 0x2604044812104da 0x1aec0178a01050e 0x35636081bb0d2e 0x263402b859303b5)) (q (w 0x27ac0c480d51766 0x5c0fe8201037a 0x280413686bd0c6a 0x260404482870242) (w 0x35634b81bb0d76 0x22406a8aa708fd 0xa1c4c086bd0c6a 0x22635d81bb0d2e)))))))) (q (q (q (q (q (q (w 0x18d40d78bb30375 0x7f4509826d0d7a 0x70c0c882870382 0x1a5c35d8a010112) (w 0xef458340898376 0x6ec153808881ab 0x1142044c6cd0d76 0x2aec0d7caa71556)) (q (w 0x160436d41bb856a 0x76e30881ba8387 0x70c3688235856a 0x1af431a8697049e) (w 0x1b3429a808905b6 0x1b240ce82448387 0x57401a84a4848b 0xa040d8861d0652))) (q (q (w 0x6fa138c521077e 0xca425281850b1a 0x69c0d8815d0c3a 0x130c151415d877e) (w 0x3a4469807b09f2 0x57414480c30272 0x9c414786970cee 0x102c1d783bf0d92)) (q (w 0x1ee04486cf0a42 0x3a629e802f1211 0x1b1c127853900f5 0xb3c044407b8386) (w 0x2cc0f4407b80f6 0x1adc04486c713f6 0x27ec044407b80f6 0x2c64072807c82bb)))) (q (q (q (w 0x2e2c364853b049e 0x22445a86d1032e 0x5944a1407d80f6 0x1f41818305107a) (w 0xc0a03ec0890d6e 0x57403e406f80de 0x1bc1d0819681cb 0xa0414186c90186)) (q (w 0x94c03d86cf00ba 0x176044834f0da6 0x156c3648b8b032d 0x22d4368805d0a76) (w 0x6b404486b700f6 0xf2404480e513f6 0x17604482cf00f6 0x1be10889470d2d))) (q (q (w 0x39636081430429 0x224072806f0601 0x1be360805d030a 0x1f602e800d00f9) (w 0x1f402e80af03d1 0x224167806f0cee 0xa2c45a86b680bb 0x1be03d805d0112)) (q (w 0x1b4203ec8eb08a1 0xf240d6855b00de 0x22402e807b0516 0x61c211890480df) (w 0x6b4127883d0aba 0x174145807b0792 0xc5448540e58112 0xbc13081891656))))) (q (q (q (q (w 0x96c4da87408287 0x11442e88143047e 0x207c29e84eb09da 0x67436686d301d2) (w 0x18d44138441086e 0x1bc175826d0d7a 0x39436880450d2e 0xa2c35b828f0cee)) (q (w 0x1be03d808900ba 0x3a655385490905 0x3a403e84411391 0x394368804500de) (w 0x17414586970d6e 0x1af431a808900f6 0x15a4164846a80bb 0x133c366406f8ace))) (q (q (w 0x2bc4012824480f7 0x1ae4367863505aa 0x1af4075838500ba 0x79c360407d8da6) (w 0x11f2044c4fb0662 0x2242b4806f1292 0x14a431a86cd15e2 0x183c22885f108e6)) (q (w 0x14f435e807b08ea 0x1b3c02e86b900fa 0x1ee47580450d2e 0x6a436083210aa1) (w 0xf4c28b83b50fc6 0x14a431a8865079a 0x16ec367805d0d72 0x11422286bd08a2)))) (q (q (q (w 0x1b3426484cf0d2e 0x27a203dc17b00f6 0x1504228407d830a 0xd1449840898a7e) (w 0x236435b40e585a6 0x3a602e86b90172 0x2f6a0a1c7af0d6d 0x2dc058861d0776)) (q (w 0x1ae405c814282bb 0x59605c822f00ba 0x1b4a0bdc1970d76 0x59401186bb0b02) (w 0x1ae4367855b02f6 0x5760ae86c900ba 0x3a60ae80e90da1 0x2ad20aec2d90a41))) (q (q (w 0xef40ae417b8496 0x211c34b415d8652 0x6b602e86b9019a 0xd0c1e883a31449) (w 0x14a402b812701e2 0x3c6367805d0d72 0x57429b81ad0d91 0x57607486771706)) (q (w 0xc941ad87c91199 0x8a44d241ad877a 0x19dc34b8855108e 0x6fe02e86b901d2) (w 0x454076415d82ba 0x85649784a48387 0x130c257422f873e 0x96e4ba815c848b)))))) (q (q (q (q (q (w 0x218436042718d82 0x1740e486b88547 0xb6605c86b68573 0x109c0fa81610545) (w 0x1b1c13881650cee 0x494232812e82c3 0x58436640c98192 0x7b42138a8482c3)) (q (w 0x1b4c36085590aba 0x5960b086cd01c6 0x25042c988570fd9 0xa8e162818684e3) (w 0x1b3407186d303da 0x2972162c16102ca 0x10e446b42fb8972 0xae435b82491096))) (q (q (w 0x1b4c0b282c5030e 0x5860b086cd01c6 0x1af431a85550d99 0x584368805d0d72) (w 0x1743d786b882c3 0x108409e837e82cb 0x58416a86ba827b 0x396072815c8573)) (q (w 0xd0c06684fb00dd 0x11cc18e860b01e2 0x1a5c21981bf00ae 0x14f4450881f099e) (w 0x1ae429484b10d7a 0x1b44074867700ba 0x3940b086bb0122 0x3c636086cd0d9e)))) (q (q (q (w 0x58435d819d0f45 0x3c436982b902bb 0x572078c6c101ca 0x109c45086d305aa) (w 0x39404886d101e2 0x39636081610d76 0x1adc05c8b050ced 0x1b04072839f02ca)) (q (w 0x96c36840f18d9a 0x2182078c6c101e2 0x2e433b415d82aa 0x1b34078842702ba) (w 0x59435b86c101ca 0x9ac05a817a81cb 0x7a40b086bb0522 0x59633b80f1815e))) (q (q (w 0x1aec0cb82a30ab1 0x2c7c012417b82c2 0x1b1c35e8635037f 0x5ec02e86b90d9e) (w 0x3220b2c0e502ca 0x1b42064c14d0592 0x394363816500f6 0x39602e86b90286)) (q (w 0x5ea0a1c49904f5 0x53602e86b9163e 0x106416a87350af1 0x58435d838b083a) (w 0x176427e802c82cb 0x11f422989e90382 0x15ac59c856704e6 0xb74369853d11b6))))) (q (q (q (w 0xeec19288cd08b6 0x30c06680c70d92 0x21440a280ef022a 0x215429480570c6a) (w 0x1adc0b080b90cee 0x1ae407286c1056a 0xb635e86cf00ba 0x13bc066840b0d91)) (q (w 0x19dc02e86b9005a 0xad435b82490172 0x96a016c69701ca 0x5ec366815d084e) (w 0x39601686d10d82 0xcf401181270b69 0x2bbc409831d0da6 0x1ae43f68185030e))) (q (w 0xe7c0b086bb00ba 0xb6436786c10d2e 0x24c4430814902b2 0x7d422684550d9a) (w 0xb436880e9084e 0x2d8d82 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7821991510932489691191),(2,8191345279406278180960),(4,5704785945),(5,106115154419865),(6,98967590576275),(7,130306422997056),(8,128657491853445),(9,140751716917332),(10,563012083210649645),(11,38083487850833777065590790),(12,128657491853459),(13,128657491853475),(14,89070240825456),(16,76469244108608904590975017),(17,572023679639806007),(18,299610809131410504217018966022),(19,4686017983609290809396),(20,1062978169551364260),(22,117109532336172),(23,974901),(24,954825249047191601),(25,129756600500365),(28,68726725189692),(29,5369307143),(32,8523808833),(33,729663412841750553),(34,8389353557),(35,508967238280519721),(36,9335106463470297022591),(38,40134322102277),(42,279803768502790377722012311582),(44,53332622934033),(45,57732775693190891238252597),(46,12282331180),(47,4686022498754461663263),(48,274744319032999944),(50,737846418409559586834343108642),(51,139102986444896),(52,129205569691812),(53,135255902707751),(55,7099157834924654560267689219768375),(56,5608382222087343497271),(57,212945636025510547506212257796),(58,130306759041187),(59,22065331425907433367871492),(60,3557138473),(61,94566389293100),(62,743134073442320409),(63,563012081533165628),(64,106114550341728),(65,100063947653173),(67,1967616586453392275317036610207750),(68,1783494180170465346),(69,314466088864870725676582510598),(70,71637009142347102015627436),(71,954809304048050213),(72,139102516682848),(73,68725986828313),(75,508960088569323561),(76,9371770247692332023873),(77,9445732885817342435424),(78,130300651741237),(81,12215132311),(82,2576175538828173156009643962908678),(83,15772000403),(85,563012080190693401),(86,117661972979867),(94,7516725301),(96,68726725287996),(98,68726725189677),(100,572010482681241625),(101,119858714222755),(106,14698586295),(107,10256777031044749778962),(108,10256777044239291965458),(111,1108002618469662882),(113,69826572361793),(114,117109531443225),(115,819742003801809042),(120,99517346291756),(122,309519164411012166692842487814),(123,9372085517260313436286),(124,563009333559468092),(127,106114818850960),(128,572025879400980525),(129,14610114067294798987270),(130,106115020038228),(131,140204713009325),(132,101553938307238249435103248),(134,1139539363417161824),(135,46734747377691),(136,129204227440780),(139,38083487850833776730046470),(141,140754468577376),(142,9297888680411686469716),(143,9335106465120100548692),(146,571991241227755547),(147,572019278774394921),(148,61579161247797),(149,1010196854567806978081138638893),(152,4612122903879489069081),(153,508935897971236902),(154,117112149655684),(156,117658147291287),(157,119858714198162),(158,122609909063777),(160,819754649057902646),(161,19607451713049867542484281890147794948),(162,3691241497),(165,30240126869509),(166,1139505269563555865),(174,508960090381426713),(176,11543257132),(178,633902377289530889220593033260),(179,9335106465120168116248),(180,1480779325776184915966646556950532),(182,1139539909952176268),(183,106113677860960),(184,4612194978516494032937),(186,100617461899308),(187,53332421345312),(188,9076798004343353262258),(189,139099764424748),(192,121501739614261),(195,1139541012483768364),(197,982962172559663828681745285124),(203,141304224292960),(206,141304358510688),(214,66499000721099919480520800),(215,2535581002108972442634458207952902),(217,12282355862),(218,69827377897517),(219,1724210330679367463498384385695748),(220,68724644610093),(221,37783101169427679189213190),(223,36573585094535088089276422),(225,51131384537110),(227,122602056753217),(228,4362526773),(234,129203757678755),(235,131403519107230),(237,37783101124388384380624902),(243,360328107062009881),(245,3984843530081141104676),(246,141304359002208),(250,139103053717600),(257,119311307055200),(258,14094360739),(259,116009349562500),(260,129203489095812),(261,14698250387),(262,120407396073604),(263,139103053652064),(266,882795694502051888),(267,61027257909295),(276,990910129817288800),(279,7231862329361950122032),(280,158471136067117589551607054342),(281,277313379838514095941922979846),(282,4612194961472721592326),(288,19949305372673765667831812),(290,1108014714238361766),(308,140754468642912),(312,973048679308403792887886921734),(314,34088551759894),(316,954864288220258388),(318,108312768168068),(319,292768064196681769),(322,172883715516374123246229518861436510027806),(323,508942496182009897),(332,106114751766686),(350,562985691240587309),(357,99516876472360),(358,1108014165489508556),(360,121504424402989),(361,121510330736736),(363,869295345343078544),(366,140202699579488),(369,99517815881782),(372,1107983375740846212),(374,140202699612256),(375,1134990127547097113),(376,981892482517467299),(381,531485786106380338),(382,140202699120736),(383,119311441272928),(389,37783101124391132824182790),(390,89070240825411),(393,531472589282271257),(395,129204227448978),(396,109412279795844),(397,108314177724548),(402,119311441764448),(405,116561924366468),(407,21878079559),(408,21878194247),(409,1753287),(411,6641336832673469333552),(418,121510733455456),(421,139103053766752),(422,106114550341785),(425,3691421741),(426,62128917282833),(427,135252078248089),(429,122610245099616),(430,9445732885817342951520),(434,21103888029793991583204930840321720326),(437,959366237305110552),(439,9445732885817342558304),(440,7583834119),(441,172883050800909705851671127187664360685574),(442,14026932365),(444,116010624786578),(445,14228693133),(446,959382730717823108),(447,1004422578033639521),(448,16510501047),(449,508942496047505425),(451,135254628515995),(452,1144036915529629793),(453,995415378645057633),(454,14160765013),(455,508942496181952557),(456,68726725124156),(457,1139539363417989232),(467,9335119983066211352600),(469,141304291885153),(470,14027423888),(482,135254628540563),(483,135255903879334),(488,572022027553349663),(490,1134976933407760437),(496,172883050800954275622721548961805894811654),(498,1139541012214628396),(507,999917878962077846),(508,9076667383459068944550),(510,1053962173263577112),(511,135254897287346),(512,8634058123377103962277),(514,9335119983066211680383),(515,64080152764002355156320297),(517,14430150834),(518,12885942392),(520,954869236022583380),(522,1270061829732941851),(523,1139531666634997812),(527,819754649057959990),(535,314468810017979611402234626054),(541,980486294030817753449386967085),(548,163424709612943488351884935172),(549,1783494179163750460),(551,1783450743219552262),(552,1783483732595408962),(555,1765436344710070278),(556,104465954168998),(558,35666890761363059643064389),(563,1841997538375368710),(564,4686036009552672440351),(566,4228112409),(567,12913288357382577635358),(568,1837526928123854914),(569,1769972933713297474),(571,1751958535203815490),(572,427876053152079903),(573,262470491963644309505084358662),(574,14462819345579271913478),(576,210471569040521303720353382404),(583,21103786612795120378584834491535310854),(584,2150175606163128555128804287315974),(585,17614238560733868625210678562731196422),(586,138550545227837),(587,163426221028526469614124711940),(588,163424709428498568361369796612),(589,119688268377364150849388604),(590,15053020599040051159106),(591,163424709797464981081071755273),(592,1783461189653897222),(593,53332622934041),(598,631423775983721947992003313696),(606,15089873537195483340806),(608,1108014165824995506),(619,684609272277508120),(627,4685770268035317571590),(633,1648386740300103726),(636,139654017663150),(640,1144042962843959422),(646,25994856929566480065085456),(647,5608319165645246038040),(654,2535524052635556007099489067450374),(657,53330676416557),(659,117659824758903),(661,14610114065644726198278),(680,262470491963644302907209203716),(682,4612194961473527013382),(687,954846692409614360),(690,9297974253752878661756),(696,15053106174029839482925),(697,20771337609745775542059099254297853958),(701,391853303446970393),(703,14794797680813739851782),(705,1992455546986249306128),(707,4685770268035317440518),(709,12215214247),(712,123315045836203088490758189),(713,14499438098204019703812),(714,14647012050793696116740),(715,1144053409345175649),(716,309519164411012168342244270086),(717,14094360757),(718,15089733908562725355524),(719,9371999953267587006560),(721,3252489),(722,1144014922679615614),(723,4686035980963893723196),(725,9335106465118758625376),(726,1153060608667197536),(727,954831846116958263),(728,1144053407868780717),(729,3187055),(730,387348603703902224),(731,9335106465120168443968),(733,3252503),(735,9372085528807333011582),(737,99516070953044),(738,139102986543277),(739,3350811),(740,30240126844950),(741,3219749),(742,68727060791341),(743,74356833860430607252635710),(746,3219755),(747,135254360105107),(749,99516876472432),(751,140754468683888),(752,4686035980963893706807),(754,89070240825351),(757,68727664713793),(760,3252551),(762,8255144021),(763,4685981954812607651913),(765,216197523877076997),(776,68727060668476),(778,89070240825416),(779,130300450308140),(781,571992890830872617),(787,89070240825384),(788,1144003375592931454),(789,963859390498111574),(803,810737003167514676),(805,864780198695960640),(811,1053962173800874181),(813,819744202422255670),(814,508946892819054609),(832,729666712316706840),(848,89070240825464),(851,135254024577171),(863,1134996176338190460),(880,8634067138275356352716),(890,436884901539979305),(902,1053962173800874068),(914,4362477613),(916,9372085528807870210174),(918,34088551882774),(934,64079820677573586363383892),(943,990910679573217413),(947,508960090381156384),(949,1135012670756855861),(980,508966136890007597),(983,4026982453),(984,16510574739),(985,572025879736623149),(986,13221142610),(988,270245118056177705),(991,68727664713788),(994,292766964148150297),(995,572010485164728352),(1001,100059585093672),(1004,1157564200911634496),(1006,17181941933),(1007,6510256196),(1008,9445872476504667373621),(1009,688330328327437770552456183826),(1010,12349513891),(1013,32988905971717),(1014,3691421732),(1015,68725986992188),(1016,61576678121517),(1019,101167217877155),(1021,1062949029674328227),(1022,9298023787845046935576),(1023,1107991623554752662),(1024,21103786612793004389510673307093041158),(1025,140200082071702),(1027,572024229395619902),(1033,140204713017537),(1034,563000534513328169),(1035,100059585093677),(1039,69827377856572),(1040,508966138030718993),(1041,68727060832301),(1043,68726725247061),(1044,571992890495336493),(1045,1134990673343651864),(1046,990910679573217485),(1049,12349513892),(1050,106115020128409),(1051,508931499656159237),(1052,35738289020969),(1053,563012079385419817),(1054,12953510042),(1056,9371909829037633249303),(1057,4169401049959085973529),(1059,40134926082070),(1060,117111747092643),(1063,15838257189),(1064,40134926139417),(1066,53331213230105),(1068,35738289086489),(1069,117110136389752),(1070,139650191532151),(1072,508960090381426720),(1073,292766964148150304),(1074,6174728277),(1077,508960088569380909),(1078,508942496047669280),(1080,981896881704902803),(1082,50583239622709),(1083,50583239565348),(1084,4501537038671725346866),(1085,90168342839381),(1086,4169401049958951755801),(1087,866596112242180292797012377630),(1088,562980193548214308),(1089,540485287773020192),(1090,436889300727308305),(1092,16980344941),(1096,9076861055287489347748),(1097,17114480818),(1098,47832447000584),(1101,1153038061161578540),(1102,609131789255712046175146475545),(1103,4021719004379605180441),(1104,69827377725500),(1105,7933059319031923941522),(1106,508966138030923824),(1108,563000536661000252),(1109,563000534983090216),(1111,563012082002788397),(1112,270246217769132073),(1114,8389304373),(1115,963874785808547991),(1116,99516675203192),(1117,121510733267122),(1118,130856313733286),(1121,131407545245776),(1122,68726725288027),(1124,508960088569397289),(1125,6174761045),(1126,999917878962176150),(1132,8389058613),(1133,69827377856604),(1135,129205368447149),(1136,14647129172423903354886),(1138,8389402677),(1142,11073413173),(1143,8670771450496058425507),(1144,12752101539),(1145,314474553264285587827851755569),(1147,34088551882790),(1148,563017030879158357),(1149,53332622876703),(1150,68725987008597),(1151,129204428841123),(1153,1134976933005123634),(1154,14094360754),(1155,90168342880341),(1156,21103969179245190470663636960839802886),(1158,29140413947945),(1159,1148553160882380863),(1160,69824693149756),(1161,8389304380),(1171,50583239729157),(1173,128657491853432),(1174,382846103521140741),(1179,9297974263098257735804),(1180,16510501027),(1181,2292152471574858675216783537020944),(1182,1053962173263904832),(1183,1053962173263806516),(1184,6174711827),(1185,12953510058),(1186,65977207562265),(1187,328789163828871193),(1189,1416249784221313715604778705854924835998793734),(1190,139104127500408),(1191,140204712886465),(1194,131399223705648),(1197,14228414616),(1198,6510256210),(1199,119990499580043686068953094),(1200,1053962173263822902),(1201,609122116668432877093686288392),(1202,1139541012483833908),(1204,69827377668149),(1205,204807),(1207,328789163828887577),(1209,32988905971753),(1210,16980467932),(1212,101167217918125),(1214,106115154485421),(1215,16510238867),(1216,508942496047636512),(1217,77682560577619534917451926),(1218,6510305365),(1220,14966833315),(1223,128657491853352),(1224,119311239938145),(1225,172883715414947215111058485853499808677894),(1230,25692736069540179337207812),(1231,141304291393633),(1232,141300130111585),(1233,12913153249393488076830),(1235,138546988621889),(1236,16980345005),(1238,1468220762892083268),(1239,1157564205408174192),(1240,1157564200911765568),(1244,46734747607073),(1246,5704925261),(1250,1139531659587993648),(1251,4169292952571235082265),(1257,139104126631980),(1263,139104127500400),(1268,328785315336847385),(1273,139101375668387),(1277,106115154485412),(1278,128657491853384),(1280,864785694038827049),(1281,819754096349077556),(1282,1153027620230922289),(1287,2751668241),(1288,1135035763589218428),(1289,26391030816776),(1291,35738154770449),(1293,247724370804678691),(1294,8052280037359399938320097612021766),(1295,135254628819122),(1296,16510501045),(1297,172883050800909704340255580229150282219526),(1300,738659065681059901),(1303,6174711875),(1307,68723839246386),(1308,4686022498755535527998),(1309,508936997617082376),(1311,436879402505281544),(1316,4501537032622934777875),(1317,572025878663045180),(1320,40134926131225),(1322,131403183644839),(1323,53332488216599),(1325,69827377668156),(1327,508942496047636505),(1329,68725584339004),(1332,14499438109751106387972),(1337,118210453495961),(1340,12349513901),(1341,4685981937218273861673),(1344,4169292959168036372505),(1345,6509764630),(1346,508960090381426753),(1347,4169292948172920094745),(1349,140754468692181),(1350,508967237542551600),(1354,117110136389744),(1358,508960090515644448),(1359,104465886896278),(1360,562985691710357549),(1363,14647012065089696374790),(1364,2576145827663652890332513010057222),(1365,68727060914236),(1367,15839297573),(1369,4990002658265853808806547877462162),(1373,8389353532),(1374,68725987041340),(1375,973056536625205464232729034756),(1380,68726657876013),(1382,1459212463857246217),(1385,53332018692149),(1386,53332018733109),(1390,109413420777604),(1391,1067472970535247924),(1392,32989040255012),(1393,819684822552518693),(1394,140204712665261),(1396,4612194960923569856553),(1398,138551350501429),(1399,139103993102500),(1400,8389320789),(1401,101167352012950),(1403,135254024708228),(1404,562985691710332969),(1407,62126769414169),(1409,572025879736582189),(1411,1720503),(1414,14228750533),(1416,53330676457520),(1417,9076761960700578291864),(1418,17181941995),(1420,1107991623554752678),(1422,508960089106333764),(1423,53332152868889),(1426,130306758606892),(1427,121501739556900),(1428,74356059205296692592320662),(1429,119988322805682997972582406),(1430,62126769537041),(1432,9371513505126418186272),(1435,436871705521209361),(1436,572024230804963375),(1440,9335106465120168362038),(1441,17181941965),(1445,98960409002033),(1446,572025879401078837),(1447,110621361574202980738342951),(1448,99516675203184),(1449,72241139578356694281363497),(1450,1736771),(1451,531454995149824019),(1452,35737685041193),(1454,6715177839516969254965),(1457,69827377766453),(1468,69827377725485),(1469,69827377766445),(1470,1053962173935091798),(1473,128657491927237),(1474,117655663714311),(1475,30240126902313),(1477,6510272597),(1483,4169459609948582846505),(1484,141304157175905),(1485,53330676391977),(1487,508942496047751215),(1493,4169310970818236620836),(1494,129756667682949),(1497,4026966035),(1502,4353854987594686259231),(1504,8254881845),(1508,864790645130338368),(1512,963840147165290563),(1521,35737148137504),(1522,6789217065775223832688),(1523,14430150837),(1526,79791760641907464358526992),(1528,9371774751291959558270),(1530,1144013822027309182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb601680e50ced 0x39603d817b0da1 0x5240ac831f1001 0x103c1cf88610fbe) (w 0x131c0c389d30da6 0x15642ad8b4302ca 0x39421c86bd0c6a 0xb4363807b0da2)) (q (w 0x21c11840e98d82 0x2aa42b48507058e 0x5644c285f5063e 0xe7c43087df0292) (w 0x3a42c086d30d9a 0x1af431a80e50872 0x1aec02e86b90a52 0x1ec36886cf02c2))) (q (q (w 0x396360802d0d8e 0x19dc0a6802502f5 0x1b4407286b701e2 0x18d401686c700f6) (w 0x17435c86cf0d7a 0x1761d18508805b 0x1ee257840b0665 0x1b92072c185150d)) (q (w 0x1bf2013c6d5004e 0x1a2a000c7790002 0x3a634a807180e2 0x1422078c2271041) (w 0x9140c1414d86e6 0xca410483330362 0xef41bc84a51706 0x91c28d83bb077e)))) (q (q (q (w 0x144c0c9825c82c3 0x59621d854d0316 0xf2c1da83b30aa1 0x1654069844e82f7) (w 0x5bc0cb8304830f 0x5cc2ce41938522 0x21843a841e988e2 0x2ce44a542278f0e)) (q (w 0x2433c405980b2 0x916267847a8463 0xb2423e8499157d 0x1664374425b8a5a) (w 0x18e434c8af9043a 0x11c213dc6d70db2 0x119c55d85710722 0x2a8411182ad1592))) (q (q (w 0xa8e2318bbc8447 0xae634580090ef1 0x16442a0812b0925 0x22e2095c2ad1592) (w 0xb1e14882c58fca 0x6c00880190631 0x6660cc802c85b3 0xc564d78023032d)) (q (w 0xc6614887e516a1 0x119a191c1a30c51 0x156219ac465110a 0xf440974339897e) (w 0x11941648a57024a 0xd04566833c8687 0x14240fd85028683 0xd1e0fa855c83f7))))) (q (q (q (q (w 0x157c175859702cd 0x267c2ad434f8d2a 0x59a1a7c2eb069e 0x22820b3c55b162a) (w 0x58c0a7861b0ae6 0x207c17c84cf0992 0x18b433f86931056 0x1a3c1a786750456)) (q (w 0x26a4016414f8ac2 0xd3e3fb802c82c7 0xef41a8c4db0809 0x157a1acc59b02c2) (w 0x8944144367868e 0x19ec1b384e3005a 0x157c34782eb06b2 0xb04583867a86b3))) (q (q (w 0xb4024838f077a 0xbac26d84e309c2 0xd6433c855f0d1e 0x1a3a024c55f068e) (w 0xd6602486930f66 0x19fc0a380f50d1d 0x3d602486930c5a 0x139c33c87fb06d5)) (q (w 0xb42af862d0cfe 0x84433a84c706b2 0x1a4c40f80f505f2 0xb0c2d340f58092) (w 0x1a4c33f80f50587 0x12441540f58092 0x3d60a7804981ea 0x12940a7c19f0059)))) (q (q (q (w 0xd9e26384d106b3 0xda61a5820f07f9 0xda206fc8f101bd 0xb21b4c55b162a) (w 0x26c1d6437389c6 0x12433e409b86ba 0xda40f681970d2a 0xd760fe80168093)) (q (w 0x1a5417284d70959 0x19d4347822b01ea 0x58a1b4c04902b6 0x69c2fb8133084e) (w 0x4e414582890cf2 0x20f4205868b1626 0x1a3c33a82cf049e 0x59c2c086950092))) (q (q (w 0x59e34183690cfa 0x19e21c2c1350d4d 0x26a4213897d10ee 0xfcc45e43918cfa) (w 0x4e428784e90a42 0xb3c127883d0512 0x88433e8133034e 0x1a240248391005a)) (q (w 0x1a3c33a836902ce 0x68c4bf86808723 0x91c4fd828b0fca 0xda433e83910cf2) (w 0x17dc1cf89ac8723 0x17bc2528683063a 0x1a5421389410b26 0xb42718ae51352)))))) (q (q (q (q (q (w 0x19e40c8818d0312 0x19d41c8818513f6 0xda433e862d0cfe 0x12434781670d12) (w 0xda607a867c82cf 0x28821c8c41b1441 0x253c34880e90782 0x59c33d80490722)) (q (w 0x157426d83a68723 0x1ed434443978722 0xebc1bc83bb15de 0x1a4407485d71442) (w 0x59c33d84db1026 0xe461c883fd0092 0x175c0cd81a30d01 0x204c34880e9094a))) (q (q (w 0xe5c1c884e106ee 0x3a602481670cf6 0x138c28282210059 0x9f42524391898e) (w 0xe7643f848c872f 0x1b8a178c2f10059 0x2c5408643a18026 0xf940cb85588747)) (q (w 0x28e21d2c78b0e2e 0x186426c43a78a86 0x4b423c43a988ee 0x72e0e5802c825b) (w 0x1ba21d6c7dd0059 0x2f438d41298252 0x8c01243b38dd2 0x13540c58088876f)))) (q (q (q (w 0x131c18e83588113 0x244c41383d3056e 0x15321acc77d088a 0x27a40e0806103ba) (w 0x25e4016406180ae 0xd44bf801c83bb 0x27ec29c819b0797 0xf76004871b048e)) (q (w 0xc541d1c3a30ab5 0x14dc3cd87870042 0xf2a010c6af0a62 0xf2e3f285db049a) (w 0x12943aa807713a5 0x2fc01bc01f006e 0x841e5826b049a 0x1c6c35780eb0e76))) (q (q (w 0x1e641ee87030012 0x721e5c77d06b2 0x99429080a9006e 0x1f7201bc6af0e76) (w 0xda132c02d1362 0x841e580eb12b6 0xd643cc83dd0e06 0xde3be80090e36)) (q (w 0x1e1c4ef83150ab1 0xdc2ed85d7078a 0x1c0c004871b0042 0x1df41ac879907ba) (w 0xde0f683a28043 0xb40cf80330221 0x4362ae810d0556 0x244408682ab0c2d))))) (q (q (q (q (w 0xc6438d80370f36 0x151c010868f0efa 0x4363928522806f 0xd6601b819f805a) (w 0xd641d1c3190e35 0x2f921acc0210d1e 0xf2e14880af016a 0x74125838d1125)) (q (w 0xd66271835887bb 0x267c05a80af07b9 0xe8c0cf83cb0ab2 0xdc010868f06b2) (w 0x17d42f5419f8efa 0xc6618c868e86b3 0xc6438d844506b1 0x1df4010819f0f32))) (q (q (w 0xb20cfc7970043 0x68401642398472 0x7ce0f9802c8343 0xb20f7c1ef0059) (w 0x7c4016431989ca 0x6960ec81a483e3 0xb20e6c1cd0059 0x137c016435989ba)) (q (w 0x73e0e7802c8747 0xb20e8c1d10059 0x5b40164237846e 0xf7646f802c82db) (w 0xb214cc2990059 0x76450043e590e2 0xc5e18b802c87cf 0xb2105c1d90415)))) (q (q (q (w 0x23c401643e99092 0xfbe47f802c87d7 0x1daa03ac0750059 0x27cc01643f383b2) (w 0x101653c802c87fb 0xb2209c1d914a9 0x29c016441d91de 0x2e005802c814f)) (q (w 0xb2046c1d90119 0x764006437d86fa 0x10060ec8400801b 0xb2065c0cb0059) (w 0x4440164107820e 0x7660ec84068223 0xb207bc0f70059 0x2eb401644078b62))) (q (q (w 0x108e2df802c8843 0xb2034c0690059 0x2b7c01644258b8a 0x37e06f802c8853) (w 0x67a016c3cb0059 0x2e41b543cb8792 0x10d60218680885b 0x4d221dc0190022)) (q (w 0x1292229c0bb0196 0x1312230c14f06e6 0x6c21d41cf839e 0x1a0c004874e8877) (w 0x1a4c004878088cb 0x4ae25e812a88d7 0x8ca23ac23d0e05 0x2144079846d00a6))))))) (q (q (q (q (q (q (w 0x22424d405383f2 0x2260b28ac90316 0x23120b2c2ad10c5 0xbc20c5cabd03be) (w 0x2a41bc41df8332 0x6ba054c9fb0b36 0x23e203fca6300fe 0x16620d7c53f0992)) (q (w 0xdaa119caf9043a 0x2e405980bb0086 0xab6112830a8087 0x114a178c4670c25) (w 0x1fac044430b877a 0x92c29040899766 0x114e0e6818286d7 0x95407f823903dd))) (q (q (w 0x65c2d640ff839a 0x1e6c26880c483df 0x1e84145824703ba 0x11de1078424818b) (w 0x9241a580cb17e9 0x45608a885088f3 0x14041a581551661 0x156c5a18b15084e)) (q (w 0x3da23fc6950f36 0x1c84004878315fe 0x65a07bc6950f36 0x1ad434a80f710aa) (w 0x2fc207bc75b08fe 0x120e148847f815e 0x11fc07b448581ee 0x3dc23c816288ff)))) (q (q (q (w 0x18c0c781e288f3 0x115c14d8593038a 0x2cb45cf82bb057e 0x109c4a082ab1072) (w 0x18e11587470ce2 0x1441c82bb1311 0x82c31480fb01fa 0x13843d48501072a)) (q (w 0x18c4ba855d1112 0x92405a84791436 0x1ad423f879b0456 0x121439080990e12) (w 0x267c1d6406381ee 0x1c8435a815b17c6 0x3da031c063090a 0x18e03187830172))) (q (q (w 0x59415e821d0255 0x2e4483878281ef 0x26438480f7029e 0x18c3d087470ce2) (w 0x24c34a40f78d6a 0x3de03187a101ee 0x3de07b84830e41 0x1ad407dc8550eb5)) (q (w 0xc8a07bc0f70d2a 0x1e0c41987e50166 0x316031828b018a 0x18a4225809f1439) (w 0x68c15b84d10442 0x1d1c338814f0336 0x1a543cd80630f42 0x31438486b50906))))) (q (q (q (q (w 0x187c5a78b56813f 0x112c2828473143a 0x8843088aab1576 0x211a07ec2b709a2) (w 0x1d43ad81ad1082 0x2ec2cf862901fe 0x217407e80f700d2 0x314384809f0166)) (q (w 0x1e8424186950f36 0x1d1c35a879f00c6 0x111443d40758ce2 0x27c03a8783018b) (w 0x1e6a03ac0630f42 0x1c843a386710aaa 0x27e03187a100ea 0x26434a80ab0f35))) (q (q (w 0x1d4390809f0e12 0x18e35a80630f42 0x19c415a81db0f35 0x1d603186ef0e8e) (w 0x8ac1b981ef0e41 0xd8c3c185090442 0x266221843d06da 0x131c110818d03d5)) (q (w 0x27e0cb81ef075a 0x3de110818d1755 0x13a40e781351209 0x10842d2839b0a0e) (w 0x118c3c640fd86e6 0x524290848b0a76 0x8b41f7844f026a 0x169407e82110432)))) (q (q (q (w 0x27c1cd84230842 0x2643a38671154e 0x18c37780f706e6 0x1e0a04fc0750f42) (w 0x1e8404c809f10ea 0x26603186ef00ea 0x80408483990a0d 0x285c11589810942)) (q (w 0x2643908097050e 0x1d1c3388aa70c0a 0x140204cc0630dde 0x93c0b188bb08ee) (w 0xaec25081fd0266 0x2a9c04b82871302 0x18c37787470ce2 0x250a04fc0750f42))) (q (q (w 0x63426581e5038a 0x3de03186ef0442 0x108c0b181810f05 0x12c404f872101ee) (w 0x1d43d080630dde 0x554005869481ef 0x1e841d6819702ee 0x2a9c07b845100ea)) (q (w 0x1d1c03186ef0ce2 0x18c37780790132 0x7f409983dc8133 0x260404f82bb0942) (w 0x2a9c04c8721050e 0x18c37787470ce2 0x3ec0cb40998e12 0x1c840058695075a)))))) (q (q (q (q (q (w 0x1bbc04c82a70562 0x1c2403a87a100c6 0x236403ac6b50f36 0x101a04cc0630dde) (w 0x614034409f85d6 0x18c377823d04ba 0x27c390842300ea 0x1bbc45880990f42)) (q (w 0x3de35a807500c6 0x1c8403480b1062d 0xac40b1809f0e52 0x1e8403186ef01ee) (w 0x1fb403a40698132 0x18c37786b5031a 0x2641d687a0813f 0x7243ec40f7813e))) (q (q (w 0x1d407b80990f42 0x98207bc0630dde 0x3dc1b987df109e 0x1e840348783013e) (w 0x18c377823d0132 0x3ec34a406380ea 0x6243f6406380c6 0x3dc03186b480d3)) (q (w 0x4b41e88a9c80c7 0x8c3554075805e 0xbd40a382228133 0x18a04fc2af057a) (w 0x14c403140f79006 0x2aec0dc851c81f7 0x27e04f82bf05f2 0x1aba07ec0930ce9)))) (q (q (q (w 0x92095c6b31046 0x596318869f15e2 0xb540b280df0d51 0x1ac433a869b0492) (w 0x3f434e828b0256 0x53a06fc5310d66 0x131c07f40fd96f6 0x2ec34e88db0c4e)) (q (w 0x24c5bd843f0166 0x19d407e89070d52 0x37e35980df00c6 0x1bc437e80e30e05) (w 0x4ae0178a0281fb 0x420b2c27b0dd9 0xf9c38d41778632 0x5c43744181843a))) (q (q (w 0x63444041718dba 0x6e61cf8758835b 0x1df20e2c4d10dd1 0x9720e7c6a91076) (w 0x540dc408f811e 0xc543c341b98a0e 0x28144aa41db8e06 0xd2c1078b7c83c7)) (q (w 0x7ae15c871683cb 0x24f2105c4650e1d 0x1aa210ec34b041e 0x792111c69d0012) (w 0x47e213811f10ca 0x7960fa82030dc1 0x1c7a13dc2910609 0xb4c41642b988d6))))) (q (q (q (q (w 0xafe18d8520857b 0x16b427084db03c9 0xbd601083b283cb 0x1c1a18ac3bd0b35) (w 0x131218dc78b0046 0xd6421043238b16 0xdb61a788b886c7 0x53c0f881cd1171)) (q (w 0x7c60a783c90066 0x22e4150c1cd0541 0x7c45928249070e 0xa4420680630a62) (w 0x152a0f8c5c306da 0x18a1b6c44109aa 0x7f422742dd85ba 0x7f44b781088737))) (q (q (w 0x257c302852b042e 0x8ac143898106e2 0x115a10bc2a90706 0x11b40fc81950b96) (w 0x216417c886d04c6 0xaa41c181530156 0x1cec00380030c8a 0x1e115877c8007)) (q (w 0xaac05787c50091 0x4c1758561133e 0x29c2d541958f02 0x267c3c0819502c6) (w 0x29e00982eb0ac2 0x16ac1a581d10275 0x76209dc24902c6 0x29c09d82ab016a)))) (q (q (q (w 0x1e040098561133e 0xaac53d419585d6 0x65414680be83b3 0x29c09d81d90dfa) (w 0xbd40098561133e 0x2fe3c082eb0082 0x9ac3f281a30869 0x92405380bf04f2)) (q (w 0x2fe1e08380814f 0x196405384e70dc5 0x74426240a78e5e 0x29e05386a88277) (w 0xb0c01880a505e5 0xbac2c483a10552 0x151c2b0872f0cb2 0xbac02082f5014e))) (q (q (w 0xa0c0d8874c8063 0x29614680b50502 0x138425283770ab9 0xbac0de81851732) (w 0x179c2d984f2814f 0x22941a081ff0966 0xbd4196839f172e 0x14c417581a7095e)) (q (w 0x6563bf803100c6 0xaec0e8cae91135 0xe842bb818d05ea 0x1c0ca80a7037a) (w 0xc4031853105d6 0x742003c35f0efe 0xe842bb82bb16b2 0x29e01880630a62)))))))) (q (q (q (q (q (q (q (w 0x2c443718b0d08c1 0x29c5cc822b000e 0x1dfc3a78b5305ea 0x243c243400785d6) (w 0x15740f0842705e6 0x1c2698195037a 0x229426380a71732 0xbac17a839f0456)) (q (w 0x1dfc01880630a62 0x1e354874f16a6 0x2cb40a38aa70735 0x63417c827f037a) (w 0x1e02053c22b054a 0x29c1d081ed0466 0xc4031872f0cb2 0x1bf412380a4814f))) (q (q (w 0xa1c15d85310b5e 0x18c17a86a9055e 0x296175877f0062 0x2b629080ad0539) (w 0x1a2405282350dc5 0xbd4354872f0cb2 0x1aa4055877f05d6 0x2963bf82eb05ea)) (q (w 0x2943c081ed0759 0x18c00382f5014e 0x1aa4175877f0062 0xc61c382a0800f) (w 0x7ca052c8e50dc5 0x2a1436e40a78422 0x10e417582f50157 0x6560038ad5000e)))) (q (q (q (w 0xf401f85c90c79 0x7460f68062807b 0x2402481950d21 0x115421241d9800e) (w 0xbac083899e83c3 0x10ec1d183470ab2 0x11340b1410783c2 0xd6421d4107820e)) (q (w 0x86c08b41ed8632 0xbe41c1858710b2 0x45e15381c902a6 0x2400380eb020d) (w 0x7e61ec84a483e7 0x1a8a0ffc2ed00c5 0x84600180bd042e 0x40a10bcbc10a99))) (q (q (w 0x45c11f80530b2a 0x28dc17c804d08da 0xc0a9885912d6 0x4c410882a71766) (w 0x7cc35940038006 0x54c00182a710da 0xe05e82a714be 0x1c07581ed0841)) (q (w 0x251c3ab404d8012 0x2f61538ae080a7 0x47a081c0370dd1 0xabc2a9411783ea) (w 0x1c38a411f884e 0x7ce48880068263 0xc2a04ac09506e9 0xd2c03342118492))))) (q (q (q (q (w 0x86e208813080cf 0xa1a065c2550195 0xb240924279854e 0x3fe0cc80fe824b) (w 0x22a13fc52d07a1 0x14b4037408b8006 0x5ee517817a80df 0x18a150c52d0685)) (q (w 0x14cc03142a58a6a 0xb0e2c080628553 0x18a172c2e500c5 0xb5403142db85b6) (w 0xbb627b806285ab 0x18a16fc2df00c5 0x13d403142e785ce 0x6760ce806285e7))) (q (q (w 0x18a17ec2fd00c5 0x15e4031430b8aee 0xd062ba8062865b 0x13e2031c57d00c5) (w 0x15841c443438ac2 0xdd62b083aa86bf 0xd0425782dd0665 0x4fc1af438385e6)) (q (w 0x116c1a0413f87f6 0x109c0ae435f89d2 0xe261728062870f 0xc2a1cdc8950e2d) (w 0xdcc44843ab85ca 0x190411a43d182c6 0x21d409843d98e16 0x1c7c0b183d1084e)))) (q (q (q (w 0x63412f823b07b2 0xf4629c8263030a 0xf461e887af0de1 0x1c2c32082350e3d) (w 0xf461e8871a87b3 0x123a1f3c1350a41 0xb7446643ef930a 0x2712203c3bb064a)) (q (w 0x22240a64411844a 0x104427682f704fe 0xb0402082250a4a 0xef42268b070daa) (w 0x1b6431c80e3000e 0x10636e86e9081e 0x53615282db0659 0x2332112c43b1279))) (q (q (w 0xb0616c83330836 0x7ca16cc8db0e3d 0x2416c42f78556 0x3ec18542d986d2) (w 0xeae15283aa8823 0xd0616e82a90681 0x3d4003c009000d 0xf461e8869c81eb)) (q (w 0xa6a211c3df1619 0x1f942b244258396 0xa3c21dc0b5086b 0xb6c0ce8308887b) (w 0xb5e12782d68613 0xb5c0b582390601 0x12ba0b5c2db051e 0x8e607d82f30646)))))) (q (q (q (q (q (w 0x1b6416bc5550765 0x93c36a86ed0c72 0x191a180c2eb0006 0xc02191c25704aa) (w 0x1134026444182c6 0xc0400183230882 0xc0617580090262 0xbac1808aff0765)) (q (w 0xb7419643018492 0x112e12689368883 0x6642108385062d 0xf5c19482be862f) (w 0xb6c152830a857f 0x16602f80588653 0x10921c2c3bd127d 0x8dc04042e785ce))) (q (q (w 0x46211bc303060a 0x171c0798415010a 0xf344c9847102a2 0x13242678145008a) (w 0x21629e844511b6 0x146028849f0285 0xcb2079c24905cd 0x62c23d411981f6)) (q (w 0x31c59b4143843e 0x162063c47b0aa2 0x16629e842b08be 0x50c2fd8a1b018d) (w 0x6ac5ab8a1c818f 0x14a422880c70426 0x50e0b48480818f 0x2362ad808d0ab1)))) (q (q (q (w 0x23ea0a8c1ff0299 0xc2a043c087025a 0x17c0db412d85aa 0x10e44ae88770bea) (w 0xbe541802f076e 0xa620b4ca8b0bbd 0xcb4183818b85fa 0x84e1728458836f)) (q (w 0x121c306814908dd 0xb9e07d8382843f 0x1b721c1c0490d25 0xede00183b31502) (w 0x9a220ac2e507d5 0x7c4348442583a2 0x9ee16a827a83e3 0x204183818b0231))) (q (q (w 0x3ce0ce82d501e6 0xb7420380a306dd 0xb6c18240a3864a 0x62e0ce816f051e) (w 0xbf40ff83bf0215 0x9241968521053a 0x7fc49f410b833a 0x3ec179830a853b)) (q (w 0xc1e17e814c85bb 0x1042154c2a90881 0xf6434e436f85da 0x1c7c15a8ad287b3) (w 0xaec0e38118880f 0x1b5a08cc1311192 0x10e443b41c7880e 0x1046179813a880f))))) (q (q (q (q (w 0x140a152c2a502cd 0x10ae1cf8a9d06be 0x75a1d1c3a30821 0xcb41828303026e) (w 0xe2209bc2d5025a 0x1a420ebc37f0826 0xd3c2b2405380a6 0x78a181c0b50522)) (q (w 0xb541b7812d069a 0x2dc32341e381f6 0xb434743058162 0x2f244c281e8805b) (w 0x64a0f4c6410e16 0x2360cb8291011a 0x192a09fc13f07e9 0x4e414f40438086))) (q (q (w 0x4e60e581b305c2 0x1c1c02b81270481 0x61a0c9c7430eb2 0x8b402e40d181a2) (w 0x61e048879c80bb 0x25ac093814508f5 0x8437441b3941e 0x11f40d588f68397)) (q (w 0x6a412187e2853f 0xcfa170c5bb0b2a 0x6ac13a404f809e 0x2c457988a28357) (w 0x207a070c28f01c2 0x3fc26388db0386 0x1aac06680bb0c4e 0x6d434d80b317ce)))) (q (q (q (w 0x208c20241c38d32 0x37e075869901be 0x1a64085c2d50215 0x1abc0e180fb01be) (w 0x57c306839c81bf 0x57e19885b50be2 0x10a41df84210c8d 0x28ec44a815e8387)) (q (w 0x210c1cf815f947e 0xc8c205434d80ae 0xc941dd875f069f 0x10fc0ae86dc86ff) (w 0x14841b18322873b 0xdfc15e8345127e 0xfd619283bb0a6e 0x2254372837f05a2))) (q (q (w 0x1ba41ce86dd00ae 0x3fc13e42d18daa 0x2cc26384a50842 0x10fc5bd88db029e) (w 0x2a540be81f884fb 0xb5400785210536 0xbac13e80fb0492 0x7e65f3875082fb)) (q (w 0x5f443086f7163e 0x3fa0bec155087e 0x9f61758a95001e 0xa1423d80cd0355) (w 0x25ac507814508fa 0x2b2455d844708e6 0x14f413e82b71142 0x6ae381817d0a4a))))))) (q (q (q (q (q (q (w 0x6ac13ec0fb0215 0xac4f441ab82fa 0x60c120833f034e 0x16d40e6805702e6) (w 0x51450787510c56 0x1441dc83ec8057 0x211c077832f0096 0x102c015404b819a)) (q (w 0xae0a780bb0492 0x51422785f10096 0x1494093896b141e 0x207a028c1b50166) (w 0x3fa066c8db022a 0x2ec32d80cd098e 0x6d405980510dee 0xb440be827d0356))) (q (q (w 0x22943ab405181be 0x3363cb84d10442 0x102a08ac8830ead 0x15ec3c4885b0496) (w 0x1bac38281738eae 0x1782028c0df00a2 0x37e36b86d5055e 0x191c20883e90449)) (q (w 0xefc1de804d03da 0xc0406f80fb0a42 0x37e07586d702ca 0x3ae07582950809) (w 0x55421f88610e1d 0x24e049871b0126 0x1a6c3188153013d 0xe6a04fc2b70d3a)))) (q (q (q (w 0x1bc4387805717ce 0x3ac15b809f0f8a 0xaa028c05101be 0x2cc3838127112a) (w 0x1bb43ac80570f32 0xdf422585208057 0x1acc01580fb0176 0x702015c6ed029e)) (q (w 0x15c42184e900d6 0x1ae11087590372 0x1e64543818f00ed 0x27e3ac86b30e0e) (w 0x7fc1a283bd02f1 0x14404f802a81bf 0x1b9405b834e8057 0x1482028c6eb0046))) (q (q (w 0x3fc09d8135094e 0x12945c1809f8842 0x11a451140eb8852 0x236c02e82bb088e) (w 0x3fc26383eb0277 0x18e4075840f060a 0x1ba41fa86e5024e 0x1bac36e812b0d32)) (q (w 0x66418240eb8daa 0x59605b832282a7 0x1b54028815301d6 0xfac1de81c280a3) (w 0x3ae07d82d50a42 0x116c21088c300c5 0x10fc243832305aa 0x3ec374839f01d6))))) (q (q (q (q (w 0x12ac17340eb8dba 0x12945c1823902a7 0x5e40cc83e682f3 0x3ec06f84290842) (w 0x144075819d02ca 0xadc0e2881e80a3 0x5c434c40df80a2 0x1ba426881e281d7)) (q (w 0x14406f80eb033a 0x14416b86d680a3 0xac31c86790daa 0x924108852080a3) (w 0x103c263813a81bf 0x32c07f83eb0d16 0x49c06f842d0a6e 0x19ec31686830cea))) (q (q (w 0xb405c81f10a4a 0x3ae0da868e805b 0x144015802d0172 0x4ee07d80de805b) (w 0x4ec34788230215 0xac01680b901f6 0xda409d402d80a2 0x19d4119868e8277)) (q (w 0x2e433e862d0276 0xb601680510056 0x2e0a028c0b90d25 0x1bb209dc4a50472) (w 0xae015802d00a2 0xb633c839d0dd1 0x2fc19282bd127d 0xef41c040bf8776)))) (q (q (q (w 0x594214802882cb 0x12bc0d389e9030a 0x2fc19981390686 0x1a6429c82cf07ba) (w 0xa601686dd0cf2 0x1b7403081a700f5 0x88400a84e9049e 0x1a6429c853d0052)) (q (w 0x1482014c6790dd2 0x93c0b284150386 0x2fe0ce8150805b 0xb601485390059) (w 0x102c0ce813d1079 0x13a412783ab0712 0xa40168221002a 0x5634c85390dd2))) (q (q (w 0x6c414082bb0b9d 0x2c405b864704a2 0x149c14785390a7a 0xcda014c6eb01c2) (w 0x1344016c6990442 0x2c01486e90316 0x56376802b002a 0x69c29084530269)) (q (w 0xedc02b81850382 0x1a640268b4b0dba 0x19e4180853902ca 0x8cc34c40298dae) (w 0x1b5c31c80290766 0xfa40ea801a8053 0x2c432381990362 0x14e40b284290842)))))) (q (q (q (q (q (w 0xac00a86ed0052 0xa411983b28053 0x1bb400a86d70d32 0x2cc16540158c72) (w 0x23ca026c9fb0053 0x69c4b183f90576 0x13443aa806100ae 0x77415b8539103e)) (q (w 0x149429e82470516 0xa2c0ee80eb009a 0x1f9442d4061848e 0x5405c80610516) (w 0x30c54140618056 0x3ae14582470506 0x10fc07588af0d1d 0x91c14581dd056e))) (q (q (w 0x14e416d810b01d7 0x36e06d82e88217 0xa0c0d8810b016a 0x14e403082db07f2) (w 0xac00a82470516 0x14402b896280c3 0x14e43cc82210eb2 0x134123828b03ba)) (q (w 0x136015801500c2 0x2ec021c0b30085 0x102c1a183c680a3 0x6c40c181d503a6) (w 0x91c29c80510336 0x2ce18c84a480c3 0x148205dcb83044a 0x2ea085c1ed02c2)))) (q (q (q (w 0x22dc54f40bb883a 0x2e0c169822905ca 0x4e612383150036 0x24c09c82f300f5) (w 0x1ee12381b10a72 0x18b434782ad0cf9 0x66c0d880bb00f6 0x1840288247062a)) (q (w 0x91c08540518172 0x2bfc34940618172 0x1c7c18a80610f32 0x13402880b90a72) (w 0x1a6a00ac02b002a 0x111c04181bb11b2 0x5415a803d1142 0x1a40a581928057))) (q (q (w 0x5434987990d66 0x1ee2015c02b0e0e 0x1aca01ec6af08ea 0x8c3c5853700d6) (w 0x1464e386b2809b 0x402030c8d90029 0x8d434d406989a2 0x5403087030c7a)) (q (w 0xd6412b809e80c3 0x1ae1b180cb0d7e 0x1ac5088b830165 0x95402d83ea80d7) (w 0xf24058811d039a 0x1c1c00a88ed002a 0x16c1a9870680b7 0xae00a802b00c2))))) (q (q (q (q (w 0x1a6a02dc3f307a1 0x72438f407b89ce 0xacc55e80888107 0x1862a380608113) (w 0x1c8c19f80570d3d 0x24e33f830f0622 0x21f4374406180c2 0x27e34c86790dba)) (q (w 0x2ce1b983df0ab9 0x55411385371139 0x2ee21383db07ae 0xe7c09383550a19) (w 0xa8433a86830d1e 0x8c0b184270176 0x21f438140bb863a 0x2ec33d869b0dee))) (q (q (w 0xd1c1b984a5063a 0x251435840bb86e6 0x103434881870203 0x2ee03080bb0217) (w 0x1ba40fb822d1275 0x8c06489e9128e 0x4e636a86990dba 0x1fb434d88550ded)) (q (w 0x1fb433c41398272 0x53c0c281390cf6 0x42c1b983470176 0x1c433d40bb80c2) (w 0xc74110822e80e3 0x27c36e86e90d32 0x1a6c54386f68217 0x1ebc09cc70315c6)))) (q (q (q (w 0xac05d810b0562 0xeec1b58a94827b 0x1aaa0a5c7870a6e 0xc7410a415197ce) (w 0x5c61cf887d0442 0x8c0a581f902a2 0x1bdc0b887028297 0x2ec09e814b0d36)) (q (w 0x2434085413d8056 0x14dc20580e90476 0xda433a80230d16 0xac05d813d0cf6) (w 0x5fc01a81a4827b 0x1b941588ae0806b 0x8c0c280350816 0x1bdc5438702806b))) (q (q (w 0xd433d814b8d36 0xac09e81850176 0x1d44126840a806b 0x99c20541518c2a) (w 0x1aac543878682f3 0x614011815102f2 0x2ec0a581a30336 0x14dc074414b830a)) (q (w 0xd40a5836900e2 0x1b5a01ac02b027a 0x10420b413d8122 0x52e1a981f5027a) (w 0x1240a581390da9 0xa5441941398176 0xac01a81390122 0x66c0d180428297))))))))) (q (q (q (q (q (q (q (q (w 0xd409c80910296 0x88402940358056 0x1bac3cb86b1031a 0x10e01a802b0176) (w 0x1c1402181730d61 0x57a01ac0350d22 0xe7c359884300ae 0xd43ac87070f32)) (q (w 0x8da021c0610d26 0x67412c829305aa 0x18434980030e3e 0x14c028879880a7) (w 0x1a4c00a80430eb2 0x1182021c03500c2 0x4a413240518166 0x1b741a6869880a7))) (q (q (w 0x2ce02880530daa 0x58a094c2c30759 0xc094870f070e 0x14e02880530166) (w 0x1c6a059c2c302d1 0x1abc02980b31736 0x1a64072810a8273 0x39609c80530dba)) (q (w 0x131c0aa842b13f9 0x156458a8b431516 0x5c4387410b8586 0x52e57f810b0d3a) (w 0x14844a383010e1d 0x68c01481350442 0x42c0a581850336 0x4e402980fb01ca)))) (q (q (q (w 0xa415888168053 0x2e6c33a402980a6 0x19e407480510cfa 0x19f2029c02901f6) (w 0x19d44868129020e 0xa433d8053047a 0xd402184250053 0x1c8c58e873a806b)) (q (w 0x10e01a830f0622 0x24439d8aff0e15 0x1843a180bb0086 0x1cca021c0350cfe) (w 0x7d40e880a30626 0x1bcc29480430052 0xd439f87430cfe 0x271c3cc402980c2))) (q (q (w 0xba201ac6b30eb2 0x59416780ff07ca 0x98c0c284a5064e 0x14e4210824f056a) (w 0xad41e84043813a 0x5400180290086 0x69c03e84a48087 0xb3c1ee82891706)) (q (w 0x211c061824f02ca 0x1c7c35985390eb2 0x59450840538006 0x10c029831906b2) (w 0x10e00a80290a72 0xd415980690fe1 0x1a3a021c0150086 0x1a4c33a862d046a))))) (q (q (q (q (w 0x10e00a804300a7 0x1863ab89c70f2d 0x14e409a86a70c8d 0x1a61b9842100a2) (w 0x66420e83850409 0x1a41f482510362 0xe1c357405180a2 0x27f2034c6a302c6)) (q (w 0xafc42a84a5062e 0x58c1b9844d08aa 0xdcc1a3853900d2 0xc745578a8680d3) (w 0x1a6436e809f0dd2 0x1f629c81670152 0x1b5a04ec1610b35 0x1f404e86991736))) (q (q (w 0xa429c816700d2 0x28e0b2896480fb 0x28c12383150981 0x14e403e84e109b6) (w 0x1b5a03ec0290086 0xef418a85210602 0x136c04880a3844a 0x59c03e834709c2)) (q (w 0x1f601480430a72 0x22e0f7896b0115 0x25cc05dc165131d 0x22c26d84e10a72) (w 0x1f4158800307a2 0x10c29c816700d2 0x6a021c0930052 0xfa40d88199083a)))) (q (q (q (w 0x1484034c3bd026a 0x108429c807d849e 0xb3458380288117 0xc641ac80290a72) (w 0x1932045c0290116 0xfc318818d13d2 0x22c00a80350112 0xbf42548ab2807f)) (q (w 0x8ec114814d0652 0x34200825d05a6 0x96429c84a5030a 0xb6c0ce82dd1706) (w 0x360148043017e 0x3426382b3042d 0x5401f80350566 0xc045805b0116))) (q (q (w 0x108403e400d802a 0x540068052806b 0x2a3436e400d8126 0x1a64194822109d2) (w 0x14405482c30166 0xc745578a80807f 0x27c34c86d70dd2 0xa9401f809d0dba)) (q (w 0x1460148043001a 0x14427084db0145 0x341528539007e 0x130201fc0290086) (w 0x1092028c4e109b6 0xfe021800d007e 0x14e2ab84270945 0x13840b480470175)))))) (q (q (q (q (q (w 0x13a422d8053098e 0x4a416e830b065a 0xa9429c82db0586 0x11e0148043001a) (w 0x16dc15f831715dd 0xf44158816306e6 0xb0c13440538a72 0x14c023800300a6)) (q (w 0x34152803f0006 0x1b62001c0290086 0x240c11e800d8172 0xa629280030de6) (w 0x1cfa01fc0b90005 0x52014c02b0052 0xa006c003001a 0x10e014802b8016))) (q (q (w 0x74023c1b11631 0xacc29c881f09a2 0xc05b828f0162 0x76014800d0086) (w 0x1afa021c3af160d 0x7405880b7008e 0xc014828f0a72 0x16e36c8014803b)) (q (w 0xf445a684c70069 0x16c00e853915da 0xa600180290172 0x1d0c38f84e70d65) (w 0x2e402d80290cda 0x2d32014c01d0006 0xf4412c83b309a2 0xf441ea800d07e6)))) (q (q (q (w 0x74014800d07e6 0x3ec06f805a803b 0x1ec41064029803a 0xd607d84210276) (w 0x97202dc4c70181 0x4d40c285210476 0xfac02d8421006a 0x102a01ac0fb05aa)) (q (w 0x16c199842115ba 0xad416a83eb006a 0x67416a81b6806b 0xd403ec16f00b7) (w 0x1f4a01ac0fb0006 0xecc1ec82a7012e 0xa400e803504b2 0x24e405b820c8113))) (q (q (w 0x2582045c3bd0f62 0x61409a80bd057a 0x10445c184a503be 0x3ec101808b0842) (w 0x47c37040938006 0x24c263831906b2 0xc10180fb0116 0xd40448aed07a2)) (q (w 0x47201ac029003a 0xb541f583c90f62 0xc130818500d6 0x20c07d8707047a) (w 0xd400e87070052 0xc641ac8a108053 0xf441d87d2806b 0xf6014800d0566))))) (q (q (q (q (w 0x1d0c00a8b870d65 0x56014803d0e0e 0x52014c69f0559 0x75c14d402b8056) (w 0x59410987ff01ba 0x38414780fb049e 0x5401582db0006 0x74001818b003a)) (q (w 0x5dc210402b802a 0x594290806906c6 0x7401ec0fb049e 0x20ec0144069802a) (w 0x285c1ae81328053 0xdc409080290d66 0x9b41d982f9071e 0xfcc1e882590e4a))) (q (q (w 0x540158069001a 0x2bdc09f400d803a 0x5600184030a6e 0x2c432d80230c55) (w 0xc07f8135002a 0xdcc0f781290842 0x1a8200ec163089a 0x108400180ff0162)) (q (w 0x76006801d06e6 0xdcc1d689a1068d 0x26841d64029801a 0xdcc1a3801d001a) (w 0x21844fe402b801a 0xe4c213844d02b6 0x58c0f083470b6e 0xdcc015801d0746)))) (q (q (q (w 0x17dc4fe401d801a 0x129418b839316fa 0x109c2268455057e 0x4a4070816303de) (w 0xdcc00e85390006 0x7401e8029001a 0x22c05b8014803b 0x5600185370776)) (q (w 0x1bfa014c0990d35 0x109c45886f70bee 0xac42ac855d03b6 0xf240828027003a) (w 0x24400a80290006 0x13b42c1402b801a 0x4cc07888070546 0x8f431e86ff1212))) (q (q (w 0x1ee42898517047e 0xa401584c7001e 0x24400a80270562 0x7400183c9020a) (w 0x3e292800d05d6 0x2d044b28b87131d 0x156c19c8a8b1686 0xf240828559025a)) (q (w 0x7400780fb0586 0x1562007c003001a 0x344d08a8b06a2 0x10409e4015801e) (w 0x18f4379807a8057 0xac15887af07a2 0x3c0068015003a 0xf61a883468057))))))) (q (q (q (q (q (q (w 0x3400a800f0056 0x21aa00ac0030172 0xc8c12b864b0562 0x741d9802b84aa) (w 0xc05b840b001e 0xaa020c0030172 0xc1de8521016e 0x3c1d980fb003a)) (q (w 0xac412f4069802a 0x148411d841700d7 0x5400680fb003a 0x1384260407b80d2) (w 0x147c041c55d12ea 0x5400680fb00f6 0x136c11c407b80d2 0x4401584c08113))) (q (q (w 0x1a403d84550112 0x7400683330766 0x10400a80fb001e 0x22c0f2400f807e) (w 0x5407d800f03a2 0x20a007c00d0006 0x34007853901aa 0x2dc0358646802b)) (q (w 0x5411d825104a6 0x56007801d0006 0x2c405b80470411 0x14e400a84550982) (w 0x3c147800d01aa 0xae007824f0006 0x14c04b815b0ecd 0x5401583b3084e)))) (q (q (q (w 0x1b5a020c00d001e 0xac1d980410156 0x27200ac015084e 0x35429c824700a2) (w 0xf40e8402b801a 0xac00a81e5032e 0x34001800f01aa 0x3603c86b08007)) (q (w 0x72007c6f50e39 0xfc00186eb001a 0x1b7442a86988007 0xac4569400d8cf2) (w 0x49c1aa8244802b 0x17c37489850992 0x18e434c843711f2 0xc37186d50db2))) (q (q (w 0x765b1853d0a4a 0x21c138806d053d 0x101c21c89850312 0x1d0c38386ed0d66) (w 0xc00e87810cda 0xae1ba83a0803b 0xf6001801d04b2 0x67a01fc14f120d)) (q (w 0x23e401f804189a2 0x14f400e8003007a 0x53c05a8396807b 0x1acc18e887c808f) (w 0x53c3ac83cb094a 0xf2a029c0030f02 0x1e043838053009a 0x9fc54e404d8006))))) (q (q (q (q (w 0xcc4442833508ae 0x114423884730be2 0x141c28484eb09a6 0x884093898500a7) (w 0x1d6435983cb073e 0x1c1c02686930606 0xf43c0866d0e86 0xf61f1801d0006)) (q (w 0xc29e88f90055 0xf4263801d04b2 0x19b41f180248057 0x13600187810e86) (w 0xe7c28482210d65 0x1a4c18183cb0eb2 0xac3c08707009a 0x74001803d098e))) (q (q (w 0x1bfc02c80c68057 0xdb426684d1113e 0x292c038803f11fa 0x14f402f8b8517a2) (w 0x10dc46d80290a4a 0xf600180010636 0x2bc3f28b7b008d 0x236c263803d0522)) (q (w 0xac000831b086e 0x71a000c01d0006 0x760018131032a 0x74001803f0261) (w 0x269c38f402b96f6 0x4098802b007b 0x2abc3f640018006 0xd542da833d063a)))) (q (q (q (w 0x1574213802b873e 0x1d3c03a86a9024e 0xc37e80230efa 0xdcc158808e808f) (w 0x1bf4371823d008e 0x95c29040478006 0x684323804d8786 0x15418e84a507fa)) (q (w 0x8c0b184270542 0x15637481270a6e 0x49c02a822100a5 0x1b7434c8985073e) (w 0x8c36c86390dd2 0x1561bb842280a7 0x23b402cc55d094a 0x1d42029c04700a6))) (q (q (w 0x157421382a10056 0x9c0148787024e 0x1572013c02300a6 0x1b5402c8185164e) (w 0x9e0008047004e 0xdcc263802d0dd1 0xa400a83728053 0x9e0008027008e)) (q (w 0x1574213815d0e9d 0x103c24740298006 0x136c1b9870d0442 0x32401484c709c2) (w 0x196434486a9024e 0x1182014c0030e5e 0xb2a015c55d00aa 0xc742528185150e)))))) (q (q (q (q (q (w 0xb62ae842707a6 0xac016864d037d 0x842ae8427145e 0xb629b85d70006) (w 0x1c8c093822107dd 0x1242023c6a30c9a 0x13ac233869f093a 0x142428181fb0442)) (q (w 0x3c4023839f0076 0x32401684c706e6 0x84014853701d2 0x2e14012402d8006) (w 0xa4016807117a2 0xc01085250046 0xa61b9802a804b 0x175c0a081710ded))) (q (q (w 0xc010869b0a6e 0xac5c586fe8057 0xc01286fd0cf6 0x9600080270052) (w 0x18ac3f2853706ad 0x2d432d87e50046 0x9414880af0fca 0xa842474023804e)) (q (w 0x109c0c08127081e 0x190434e84c706a2 0xeb42ac855b0e16 0x4c417a89a101c6) (w 0x3f400180230002 0x1242000c0030046 0x18c2748a8d0432 0x116c091835505aa)))) (q (q (q (w 0x21841cf81af090e 0x10dc31c80fb0dba 0x1ba400186e30d32 0x1cbc11a40238dda) (w 0xc3be80030cb2 0xc01180258d52 0x401188b50002 0x261410f8860804f)) (q (w 0xe7c5c5843911c2 0xc3c0866d0f32 0x8c01386b30eb2 0xd7c24340238002) (w 0x88436e839f151a 0x1ba409480fb0d32 0xc37182c30872 0x23a013c0010046))) (q (q (w 0xae158823d002a 0x9a016c18d080d 0x8c09480030056 0x1f8456940278002) (w 0xb0c01386fd0daa 0x8e00080030046 0x86c344834d0041 0x9e00186a90e9e)) (q (w 0x19b418181bf0d25 0xae21c8a2f007e 0xc15b804101f1 0x117406b82748077) (w 0x16e4238817b0402 0x126426984cb089e 0x14242ca85930b3a 0x24b450d89410372))))) (q (q (q (q (w 0xe7c430814902b2 0x1d643cc88550442 0xec33687430d66 0x14a401384390056) (w 0x19ec20f8834804f 0xb8a015c6f710aa 0x1a6a01fc1dd016a 0x8c00080270056)) (q (w 0x5545c58226804f 0x3a44c882c107f6 0x83416f80b501ce 0x106c20c836b065a) (w 0x2d0c213838b078a 0xb0c009855b162a 0x3ec0018023004e 0x7600e80238002))) (q (q (w 0xdcc3f6884f0fbd 0x1b5c378801d002a 0xc0118131032a 0x2e6408c82f4803b) (w 0x53c483871e804f 0x155401386b28057 0xbd4517802b06e2 0x4c421c801d0002)) (q (w 0x1c7a000c0030046 0x401d86b31736 0x7400180230262 0x56c4c0819e8003) (w 0x1c1c378869b055e 0x7400180230002 0x134c26581e88003 0x19f449689410a12)))) (q (q (q (w 0xbd40c0839f02ba 0x4c421c869d0e1e 0xa408680290006 0x6000801d0046) (w 0x438288d90f39 0x1baa00ec0010dd6 0x7c2011c70511b2 0x33400086b1128a)) (q (w 0x43ce86b1003a 0x68402686a0803b 0xdcc29b80590332 0x9c2fb8788804f) (w 0x1d5c0b184270f2e 0x1ac2013c001003a 0x9c3758705170e 0x14dc50f40278002))) (q (q (w 0xee08086908057 0x42068027058e 0x1c744868128804f 0x1bac11e86b10392) (w 0x9c00e80010e0a 0x7c03b87568083 0x106c1e2836b0d42 0x15642ad8691129a)) (q (w 0x1cfc09482c3058e 0x56c08a401f81f6 0x10e4358801f0e3a 0x1c1400e80270082) (w 0x600180010efe 0x1ba00ec2a703e5 0x8c436b401f89d6 0x106190804e804f)))))))) (q (q (q (q (q (q (w 0x6a432e847d04ed 0xb2417840478486 0x13ac1d3805d00de 0x13629e83490992) (w 0xc09889a70dad 0x14e57683d0809f 0xf4c228832105c1 0x1542022c445008a)) (q (w 0x112023c473008e 0x1324267808510ca 0x1b7446d89410dd2 0x1b6436a812b0d32) (w 0x1b8c37684450c72 0x20402d40458006 0xb542e6836f00ab 0x3ec00186e3088a))) (q (q (w 0x16600181cb033a 0x16436b855505e9 0x1b6431c86ed008a 0x11600180010daa) (w 0x16600188b50049 0x9c41da81130141 0x8f4396847d04b6 0xd6c1e088cc80b7)) (q (w 0x30c068878b05fe 0x131c01a805d00b6 0x49c03c87430cda 0x2cac30640358eb2) (w 0x12cc25a806f1492 0x142202fc3a90a86 0x18e1ca8095014e 0xb2406783a7008d)))) (q (q (q (w 0x18c002845b07c2 0x110c02f805d00b6 0x1ebc03c84270862 0x9840c48191030a) (w 0x7c0234005847a 0xf4c4a0860d063e 0x1446585f511c2 0x9840c883e305fe)) (q (w 0x150c43c4005847a 0x34402d401f8752 0x26f4218801f00ba 0x141d283b110ca) (w 0x64c349816f006a 0x6440c48799024e 0x1d6403c87af04c2 0x1c1c38f86b3047a))) (q (q (w 0x1643c0866d0e86 0xc0958001003a 0xc0124005808a 0x7c46c8b5c803f) (w 0xbb4096401f856a 0x3ec576819d00aa 0x243400f87070f5e 0x7c38386b3047a)) (q (w 0x160008045000a 0x6cc1b3843311b5 0x79c19f8361063a 0x51444a85b5009a) (w 0x1cbc3a78057141e 0x49c10d86890cb2 0x1aa429280030042 0x28a42a7401f8006))))) (q (q (q (q (w 0x53c01ac53d11b6 0x8200fc01f088a 0x7c022c2b71606 0x7e0018001000a) (w 0x53c37e84450069 0x1bf42228b790006 0x7e0028003003e 0xe6450984ff06c9)) (q (w 0x211c0f380410892 0xcc44d1875900ae 0x119c2f986130096 0x840938a0f028a) (w 0x1d0c33685250706 0x1c1c35980030f02 0xd4148843a806b 0xc00f8781007a))) (q (q (w 0x3ca00fc0050002 0x67400984450b9a 0x101201ac0030042 0x4c414a84450b9a) (w 0x400f8021006a 0x9ea01ac003000a 0x32a01ec19d02de 0x2d405782070062)) (q (w 0x3ec018c2490a42 0x1734002801f006a 0xd401e8131088a 0x14000801f0042) (w 0x7c07940358006 0xae201ec001000a 0x7c07d803d0062 0xc60018035000a)))) (q (q (q (w 0x92416a82a90159 0xf60ce80fb0006 0x42413782fb09e5 0x1ea2020c52917da) (w 0x11c40e084cb0676 0x28421883cf04e6 0x43c2ca8a691282 0x18940328041125a)) (q (w 0x119c2d185d50c0e 0x2e7c0a384a108ae 0xaac5f18839165a 0x286c1248521075e) (w 0x88401e871f0012 0x1d0c38380310d66 0x8401a87810cda 0xc002801f01f6))) (q (q (w 0x65c1d640058002 0x16ac1bd816c803f 0x1fb40c28163094a 0x3f417a80e30dae) (w 0xc1b9801f0262 0x156c1a589648063 0x259201ac1970ab2 0x106213834b10ea)) (q (w 0x11e3718b870d51 0x156c01a82b10081 0x11c01ac1970ab2 0x10401a86fc8083) (w 0x400280310006 0x1b5c5c3869c8083 0x4c407e82f501c6 0x400280310082)))))) (q (q (q (q (q (w 0xaa408b40318006 0x74416a855b162a 0x10600080050062 0xcb416e81ff0981) (w 0xcb416e829c808f 0x1b5c15582870576 0x1a6a025c0fb0d32 0xac41e887af16b2)) (q (w 0x74408d83ad0096 0xc4020800305ea 0x50a018c001000a 0x5145078a1b106e) (w 0x17940468049024e 0x4400c801b061a 0x2c544c7822112c2 0xf403381970236))) (q (q (w 0xdc0cb80290026 0xd2c02840118006 0x195a00cc2490ab6 0x11dc01981110696) (w 0xdcc0a7846102c6 0x494097401b8006 0x10bc164827f01a6 0x17427583991552)) (q (w 0x222438b83910a12 0x103c1a5802b0aba 0x4c407186410e16 0x88412481270006) (w 0x12940cd8bc88053 0x1dc1c180b50656 0xd442ae820f125a 0x3f42a3801b0052)))) (q (q (q (w 0x38c387869d0e16 0xc0088131006e 0x4600080050062 0x22200cc0190ab1) (w 0x6200dc1d102a6 0xc400880fb03a2 0x1e5c002c001000a 0x1e7400280228023)) (q (w 0x111446d4023800a 0x441e9831d06ce 0x1e74001877f088a 0x1562008c0050046) (w 0x440cb8067129a 0x460028001081a 0x3ec0ce8293026d 0xcb2011c0110002))) (q (q (w 0x67407d81ff05aa 0x1f2014c0010022 0x6b4000801101f6 0x8c38286eb0d62) (w 0x8e002879d000a 0x8c00080110079 0xc60e486ea8047 0x111401885cd03e1)) (q (w 0x1dfc00487970e0a 0x1e74011871d0006 0x72438e4023800a 0x1438286eb0052) (w 0xa400d892a8053 0x440e8811b000a 0x74400c80010046 0x400880fb0046))))) (q (q (q (w 0x1605287808003 0x1acc43b8191005d 0x10e433686ed0d26 0x10e4517800d16c6) (w 0x1b8a002c003000a 0x1ba2008c003004a 0x36450985bd0afe 0x2944578894100e6)) (q (w 0x1a644938057108e 0x1b6431c86790dba 0x9b4008844512d2 0x26744dc84968023) (w 0x7040c881890432 0xa240d3879913d2 0x214452880ef0186 0x15c12782cf141e))) (q (q (w 0x1bb41c187590d66 0x443c0866d0e86 0xc000853904da 0x25a436b4005800a) (w 0x3d400281310e3e 0xaa437240058006 0x1114006819d10ca 0x416d80030dc6)) (w 0x8c00500b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,182),(1,213),(2,1135006072345452665),(3,14227611673),(4,5704785945),(5,106115154255916),(6,98966247841844),(7,7084090209589623365673),(8,9298028306843944591481),(9,140751716917332),(10,53332018634797),(11,38083487850833777065590790),(14,116556755902517),(15,139101173710892),(16,116560380239984),(18,116556621840437),(19,864790094702878772),(21,14698602674),(22,436895896656257065),(26,9334921794987605270573),(28,68726725189692),(29,10201530465),(31,828761847506583596),(33,1499219),(34,7822234708612781908013),(35,77380329172259321815220320),(37,5192801996105936800567072894910509),(39,1135012671294267444),(40,1139545961561538738),(41,138551350526005),(42,9076667374659150020652),(48,540461095362830361),(60,3557138473),(63,309519165111992945093902671878),(77,9445732885817342918752),(84,12953510069),(86,1108003170305949874),(98,11006877781),(109,74355690216360476323012740),(117,609124837009790507365490991201),(123,101167351906430),(129,9335007330946006122548),(132,101553938307238249435103248),(138,65977207980064),(141,140754468577376),(148,139101173956652),(152,14228652116),(167,12148056108),(177,16980344876),(179,1139545957937119256),(181,869295343665135660),(183,106113677860960),(186,100617461899308),(192,105556404969513),(197,869295343665135712),(202,954862085170012225),(206,141300197212256),(207,14228562032),(231,954831846116859949),(232,141304223744096),(236,1139527266038120513),(238,101167217917996),(245,963886881375977558),(249,116556755902524),(255,122610244370528),(261,116561118691400),(269,116560380502100),(270,9335106465118758371392),(273,116561117773849),(275,963823652745953312),(316,508942496181952553),(323,508942496182009897),(332,106114751643692),(348,1135023667216056444),(354,101167217713272),(364,76169410870062912071499861),(365,106115691372670),(366,140753260494974),(370,12819292286),(374,16040452222),(375,1134990127547097113),(377,16040943742),(378,116561118437488),(379,116556755902509),(387,9445602261083358216288),(388,58337460022480482365063264),(406,1153056759436787838),(409,1753287),(416,1153052360919990368),(441,16980484140),(444,116010624786578),(452,1108016365116514430),(454,14160765013),(456,1139541005436829737),(469,140753461764222),(470,17181941804),(488,105557411725365),(507,999917878962077846),(508,9076667383459068944550),(511,135254897287346),(518,12885942392),(538,9297987774997121237116),(542,9298028308495158419580),(560,139101375733804),(586,138550545227837),(717,14094360757),(742,68727060791341),(991,68727664713788),(995,572010485164728352),(1015,68725986992188),(1022,9298023787845046935576),(1034,563000534513328169),(1059,40134926082070),(1066,53331213230105),(1074,6174728277),(1104,69827377725500),(1108,563000536661000252),(1109,563000534983090216),(1111,563012082002788397),(1114,8389304373),(1126,999917878962176150),(1173,128657491853432),(1201,609122116668432877093686288392),(1217,77682560577619534917451926),(1224,119311239938145),(1232,141300130111585),(1287,2751668241),(1300,738659065681059901),(1320,40134926131225),(1325,69827377668156),(1337,118210453495961),(1347,4169292948172920094745),(1350,508967237542551600),(1363,14647012065089696374790),(1364,2576145827663652890332513010057222),(1398,138551350501429),(1428,74356059205296692592320662),(1445,98960409002033),(1450,1736771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373421 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xeac03c82ed00a9 0x1d643598855033a 0x14e400886ed0d26 0x19d2008c0050002) (w 0x30c07b40198446 0x18b403f401b908e 0xa5c00c801b0ffa 0x410582f516aa)) (q (w 0x4c401382b9000a 0x22aa002c0030022 0xacc0e78437102a 0x228415b800a8023) (w 0xc37186ed088a 0xc3df80248037 0x8e00d853d056a 0x8c35980790015))) (q (q (w 0x6e00280010036 0x2c15b88af0dd1 0xc37186ed088a 0xc2418382988047) (w 0x943f7819d02de 0x9615a828f0006 0xc01280110315 0xb40c540118046)) (q (w 0x443c086b302d6 0xc000801b0046 0x740294005800a 0x460028003009e) (w 0x7f4283833b0381 0x55c0a380170402 0x1b7417c82871152 0x111424a82f51696)))) (q (q (q (w 0x18e437686d70d32 0x6e001813104da 0x4240e0833b079d 0x181410081fd0a0e) (w 0x51c13c8aa7002e 0x97c17c851702ae 0x19b43a186b30456 0xf440ca82f5116a)) (q (w 0x4c4008801b15da 0x41368003000a 0x7740018044800b 0x67a008c28b048e) (w 0x1d6402b89630442 0x77400886930d66 0x91c29c80030516 0xadc0a78a288023))) (q (q (w 0xae422282d91142 0x4600180110262 0x5e29c82db01d5 0x67c00984d10071) (w 0x77415b8017033a 0x4412380030516 0x17340a780c48027 0x4c0988445033e)) (q (w 0x4e00080050006 0xa2c16d82ef0505 0x4c15c86930d66 0x91c29c80030022) (w 0x86a008c001000a 0xadc52d40138006 0x4c146826d007e 0x2ca40d880da8027))))) (q (q (q (q (w 0x10f400982db07f2 0x4e05a82470a72 0x11140ba85cd0041 0x4e00180130262) (w 0x4c05a828d0869 0x1600080050022 0x4637180790d51 0xfdc28f84ab1305)) (q (w 0x1f1c22d8227119a 0x109c07680c30912 0xeb40b181551322 0x14e40b38129003e) (w 0x4e00280010006 0x4401a80150019 0x3600280130006 0x109c0b182b107a1))) (q (q (w 0x93c29083af079a 0x76400681310dae 0xc00280010a72 0x29cc16780ac801b) (w 0x4629c8003049e 0xf32006c001001a 0x4c42ae84270086 0x400283730006)) (q (w 0x26841c44013801a 0x12bc2ac833307e2 0x142429084e9098e 0x6f40d3824f151a) (w 0x1c3c0c68181073e 0x4c29c81950d3a 0x14001800d05ea 0x46c02540158002)))) (q (q (q (w 0x65417b810303a2 0x11a00bc0030dae 0x97c08d823b05ca 0x541e881f303a2) (w 0x3400980170562 0x1400085390006 0x9ac0578378801b 0x4c41c6859a8027)) (q (w 0x400680030152 0x2aa41c884a4802b 0xf345438431030a 0xc7c2308a51141e) (w 0x26a00bc3cf063a 0x14401583ff0812 0x74408d82470aae 0x1c3858641002e))) (q (q (w 0x14e40b380190416 0x166c1d782590206 0xc00080a90262 0x6e00a8005001a) (w 0x2194179834103d5 0x74400d8427043a 0x1c3858641002e 0x14e40b380190416)) (q (w 0x166c1d780a90262 0x5412c80030206 0x16000800d000a 0x166c002828d0025) (w 0x16000800d048e 0xc37588b50efd 0xea003c0050f3a 0x2e000800b000a)))))) (q (q (q (w 0x1c740ad84390229 0x14001877f0016 0x10340e885588017 0x141b9800b003e) (w 0x1ac4030800b800e 0x4400286910dd6 0x1ac4007800d8002 0x2e00580050dd6)) (q (w 0xb7419681ff1255 0x10340e8811b05ca 0x14e4003800b001a 0x2003c001000a) (w 0xb12005c0070152 0x1c740048691051a 0xc002877f0016 0x1000e))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h58 h64 h74 h84 h93 h94 h100 h116 h120 h122 h124 h125 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1149 7),Z2250,Z3689⟩,⟨(R u71 (R Z333 u69 69) 71),Z1389,Z2435,Z3947⟩,⟨Z599,(R Z1653 u94 94),Z2875,Z4043⟩,⟨(R u65 Z849 65),(R u101 Z1941 101),Z3294,Z4138⟩⟩,⟨⟨(R u1 Z36 1),Z1195,(R u101 Z2317 101),Z3823⟩,⟨(R (R Z410 u10 10) u137 137),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z2511 u50 50) u51 51),(R Z3986 u84 84)⟩,⟨(R u7 Z713 7),Z1727,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z4078⟩,⟨(R u114 Z909 114),Z2029,Z3351,Z4167⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1245 57),Z2346,Z3909⟩,⟨(R (R u74 Z491 74) u78 78),Z1560,(R u101 Z2736 101),(R Z4005 u100 100)⟩,⟨(R u71 Z751 71),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3111 57),(R Z4098 u124 124)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3443,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2388,Z3925⟩,⟨Z529,(R u93 Z1590 93),(R u114 Z2796 114),Z4024⟩,⟨Z777,(R u37 Z1906 37),Z3211,Z4116⟩,⟨Z1094,(R Z2164 u122 122),Z3609,Z1094⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1167 71),(R (R Z2273 u100 100) u124 124),Z3750⟩,⟨(R u7 Z339 7),Z1393,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3951⟩,⟨(R u93 Z644 93),Z1657,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4049⟩,⟨Z866,(R u37 (R u7 Z1973 7) 37),(R (R Z3312 u120 120) u124 124),(R Z4144 u124 124)⟩⟩,⟨⟨(R u1 Z42 1),Z1199,Z2330,Z3866⟩,⟨(R u74 (R u65 Z422 65) 74),Z1513,(R u116 (R u115 Z2627 115) 116),(R Z3990 u84 84)⟩,⟨(R u7 Z722 7),(R u114 Z1758 114),(R u57 Z3003 57),Z4082⟩,⟨Z919,Z2034,Z3373,Z919⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 (R u93 Z1268 93) 121),Z2356,Z3913⟩,⟨Z499,Z1572,Z2755,Z4009⟩,⟨(R u14 Z762 14),(R u37 Z1885 37),Z3178,Z4102⟩,⟨(R (R Z1049 u5 5) u29 29),Z2117,Z3488,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u74 Z1328 74),Z2401,(R Z3933 u124 124)⟩,⟨Z541,Z1604,Z2806,(R Z4030 u120 120)⟩,⟨Z794,(R u37 Z1911 37),(R (R Z3233 u64 64) u191 191),(R Z4124 u120 120)⟩,⟨(R Z1101 u150 150),(R (R Z2191 u44 44) u171 171),Z3633,(R Z1101 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R u37 Z2278 37),Z3756⟩,⟨(R u7 Z343 7),Z1432,Z2464,(R Z3957 u124 124)⟩,⟨(R u14 Z661 14),(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z4068⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),Z3318,(R Z4150 u124 124)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1203,(R u14 Z2336 14),(R Z3899 u84 84)⟩,⟨(R u74 Z470 74),(R u14 Z1517 14),Z2700,(R (R Z3996 u84 84) u124 124)⟩,⟨(R u71 Z733 71),(R Z1791 u51 51),(R u121 (R u115 Z3036 115) 121),Z4086⟩,⟨(R u115 Z958 115),(R u57 Z2067 57),Z3386,(R u115 Z958 115)⟩⟩,⟨⟨Z158,(R u121 Z1276 121),Z2367,Z3917⟩,⟨Z509,(R u93 Z1581 93),Z2768,Z4015⟩,⟨(R u14 Z769 14),(R u101 Z1892 101),(R (R Z3183 u58 58) u190 190),(R Z4106 u100 100)⟩,⟨(R u93 Z1058 93),(R (R (R Z2142 u10 10) u58 58) u170 170),Z3501,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1353,Z2409,Z3937⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1614,(R Z2829 u51 51),Z4035⟩,⟨Z804,(R u37 Z1915 37),Z3246,Z4128⟩,⟨(R Z1127 u94 94),Z2207,Z3645,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1189,(R u101 Z2304 101),Z3810⟩,⟨(R u71 Z368 71),(R u93 Z1490 93),Z2483,(R Z3981 u84 84)⟩,⟨(R (R u14 (R Z674 u10 10) 14) u142 142),(R u101 (R u65 Z1698 65) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4072⟩,⟨(R u114 Z897 114),Z2023,Z3324,(R Z4163 u120 120)⟩⟩,⟨⟨Z88,Z1222,(R u14 Z2342 14),Z3903⟩,⟨(R u74 Z482 74),(R Z1522 u29 29),(R u37 Z2714 37),Z4000⟩,⟨(R u71 Z742 71),Z1825,(R u121 (R u115 Z3040 115) 121),Z4090⟩,⟨Z973,(R u57 Z2080 57),Z3424,Z973⟩⟩,⟨⟨Z162,Z1288,(R Z2380 u78 78),Z3921⟩,⟨Z519,Z1585,(R Z2778 u50 50),Z4020⟩,⟨(R u14 Z773 14),(R u101 Z1899 101),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4112 u100 100)⟩,⟨Z1076,(R u74 Z2152 74),Z3545,Z1076⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1364 u28 28) u155 155),Z2420,Z3942⟩,⟨(R u74 Z576 74),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2856 u120 120),Z4039⟩,⟨(R Z833 u145 145),(R u101 Z1937 101),(R Z3260 u125 125),Z4132⟩,⟨(R u7 Z1137 7),Z2219,Z3665,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1158 71),Z2253,Z3690⟩,⟨Z334,Z1390,Z2444,(R Z3948 u100 100)⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1654 u94 94),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4046 u120 120)⟩,⟨(R Z859 u113 113),Z1958,Z3300,Z4139⟩⟩,⟨⟨(R u1 Z38 1),Z1196,(R u101 Z2320 101),Z3824⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R u93 Z1499 93) u125 125),(R u116 (R u114 Z2580 114) 116),(R (R Z3987 u84 84) u100 100)⟩,⟨(R u7 Z714 7),(R Z1735 u50 50),Z2999,(R Z4079 u100 100)⟩,⟨(R u114 Z910 114),Z2030,Z3353,(R u114 Z910 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1250 57),(R u14 Z2347 14),Z3910⟩,⟨Z493,Z1562,(R u101 Z2742 101),Z4006⟩,⟨Z758,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z3116 57),Z4099⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2106 121),Z3445,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u14 Z264 14),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2389,Z3926⟩,⟨Z535,(R u93 Z1591 93),(R u114 Z2797 114),Z4025⟩,⟨Z778,(R u37 Z1907 37),Z3226,Z4117⟩,⟨(R Z1097 u150 150),Z2170,Z3610,(R Z1097 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u71 Z1169 71),(R (R Z2274 u100 100) u124 124),Z3752⟩,⟨(R u7 Z340 7),Z1421,(R (R Z2459 u64 64) u176 176),Z3952⟩,⟨(R (R Z647 u69 69) u78 78),(R Z1658 u94 94),(R u57 Z2919 57),Z4065⟩,⟨Z869,(R u37 (R u7 Z1974 7) 37),(R (R Z3315 u120 120) u124 124),Z4145⟩⟩,⟨⟨(R u1 Z45 1),Z1200,Z2332,Z3868⟩,⟨(R u65 Z424 65),(R u14 Z1514 14),(R u116 (R u115 Z2630 115) 116),(R Z3991 u84 84)⟩,⟨(R u7 Z723 7),(R Z1760 u100 100),(R u57 Z3011 57),Z4083⟩,⟨Z922,(R (R Z2058 u100 100) u120 120),Z3382,Z922⟩⟩,⟨⟨Z155,(R u121 Z1270 121),Z2358,Z3914⟩,⟨Z500,(R Z1574 u29 29),Z2757,Z4010⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4103 u100 100)⟩,⟨(R u93 Z1051 93),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3489,(R u93 Z1051 93)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1336 u94 94) u122 122),Z2404,(R Z3934 u124 124)⟩,⟨Z546,Z1606,Z2808,(R Z4031 u124 124)⟩,⟨Z801,(R u37 Z1912 37),(R (R Z3234 u64 64) u191 191),(R Z4125 u120 120)⟩,⟨(R Z1102 u150 150),(R (R Z2193 u44 44) u171 171),Z3635,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1183,(R u37 Z2291 37),Z3757⟩,⟨(R u7 Z344 7),(R (R Z1444 u84 84) u124 124),Z2468,Z3958⟩,⟨(R u14 Z662 14),(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),Z4069⟩,⟨Z881,(R u101 (R u71 Z2000 71) 101),Z3319,Z4151⟩⟩,⟨⟨(R u65 Z68 65),Z1205,(R u14 Z2339 14),(R Z3900 u84 84)⟩,⟨(R u74 Z476 74),Z1518,(R u37 Z2703 37),(R Z3997 u84 84)⟩,⟨(R u71 Z736 71),(R Z1813 u100 100),(R u121 Z3037 121),Z4087⟩,⟨(R u115 Z961 115),(R u57 Z2070 57),Z3388,(R u115 Z961 115)⟩⟩,⟨⟨Z159,(R u121 Z1277 121),Z2369,Z3918⟩,⟨Z512,(R u93 Z1582 93),Z2769,Z4016⟩,⟨(R u14 Z770 14),(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4107 u100 100)⟩,⟨(R u93 Z1060 93),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3505,(R u93 Z1060 93)⟩⟩,⟨⟨(R u71 Z319 71),Z1358,Z2411,Z3938⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2832 u51 51),Z4036⟩,⟨Z811,(R u101 Z1933 101),Z3257,Z4129⟩,⟨(R Z1128 u94 94),Z2211,Z3651,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1191,(R u101 Z2307 101),Z3816⟩,⟨(R u71 Z369 71),(R (R (R u93 Z1495 93) u94 94) u125 125),Z2484,(R Z3982 u84 84)⟩,⟨(R (R u14 (R Z675 u10 10) 14) u142 142),(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),(R Z4075 u120 120)⟩,⟨(R u114 Z899 114),Z2025,Z3325,(R Z4164 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1235,Z2343,Z3904⟩,⟨(R u74 Z486 74),Z1553,(R u37 Z2716 37),Z4002⟩,⟨(R u71 Z745 71),Z1831,(R u121 Z3041 121),(R Z4095 u120 120)⟩,⟨Z982,(R u121 Z2093 121),Z3425,Z982⟩⟩,⟨⟨Z163,Z1293,Z2382,Z3922⟩,⟨Z522,Z1586,(R u114 Z2784 114),Z4021⟩,⟨(R u14 Z774 14),(R u101 Z1901 101),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4113 u100 100)⟩,⟨Z1087,Z2154,Z3550,Z1087⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1365 u28 28) u155 155),Z2427,Z3943⟩,⟨(R u74 Z584 74),Z1639,Z2862,Z4040⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),(R Z3261 u125 125),Z4133⟩,⟨(R u7 Z1139 7),Z2220,Z3666,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1161 71),Z2256,Z3691⟩,⟨(R u7 Z335 7),Z1391,Z2450,Z3949⟩,⟨(R u93 Z637 93),(R Z1655 u94 94),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4047 u124 124)⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z3306,Z4140⟩⟩,⟨⟨(R u1 Z39 1),Z1197,(R Z2325 u125 125),Z3825⟩,⟨(R u74 (R u65 Z418 65) 74),Z1511,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z3988 u84 84)⟩,⟨(R u7 Z716 7),(R Z1737 u50 50),(R u57 Z3000 57),(R Z4080 u100 100)⟩,⟨(R Z911 u84 84),Z2031,Z3359,(R Z911 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1251 57),(R u14 Z2348 14),Z3911⟩,⟨Z494,Z1563,(R (R Z2748 u113 113) u125 125),Z4007⟩,⟨(R u14 Z759 14),(R u37 Z1873 37),(R u57 Z3117 57),Z4100⟩,⟨Z1023,(R u121 Z2109 121),Z3446,Z1023⟩⟩,⟨⟨(R u14 Z267 14),(R u74 Z1317 74),Z2392,(R Z3931 u120 120)⟩,⟨Z538,(R u93 Z1592 93),(R u114 Z2798 114),Z4026⟩,⟨Z790,(R u37 Z1908 37),Z3231,Z4118⟩,⟨(R Z1098 u150 150),Z2183,Z3613,(R Z1098 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1171 71),(R (R Z2275 u100 100) u124 124),Z3753⟩,⟨(R u7 Z341 7),Z1423,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u14 Z655 14),Z1659,(R u57 Z2921 57),Z4066⟩,⟨Z875,(R u101 (R u71 Z1988 71) 101),(R (R Z3316 u120 120) u124 124),Z4146⟩⟩,⟨⟨(R (R Z61 u10 10) u130 130),Z1201,(R u14 Z2333 14),Z3895⟩,⟨(R u65 Z431 65),Z1515,(R u115 Z2639 115),(R Z3992 u84 84)⟩,⟨(R u7 Z725 7),Z1765,(R u57 Z3012 57),Z4084⟩,⟨(R Z940 u51 51),(R (R Z2060 u100 100) u120 120),Z3384,(R Z940 u51 51)⟩⟩,⟨⟨Z156,(R u121 Z1271 121),Z2361,(R Z3915 u100 100)⟩,⟨Z503,(R Z1579 u29 29),Z2762,(R Z4013 u120 120)⟩,⟨Z765,(R u101 Z1889 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4104 u100 100)⟩,⟨(R u93 Z1054 93),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3495,(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z305 7),Z1341,Z2406,Z3935⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1608,Z2815,Z4032⟩,⟨Z802,(R u37 Z1913 37),(R (R Z3235 u64 64) u191 191),(R Z4126 u124 124)⟩,⟨Z1106,(R (R Z2194 u44 44) u171 171),Z3641,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1184,(R u37 Z2294 37),Z3769⟩,⟨(R u71 Z364 71),(R (R Z1445 u84 84) u124 124),Z2473,Z3959⟩,⟨(R u14 Z668 14),(R u37 (R u1 Z1678 1) 37),(R u57 Z2926 57),Z4070⟩,⟨(R Z887 u50 50),Z2011,Z3321,Z4152⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1206,Z2340,Z3901⟩,⟨(R u74 Z480 74),(R u14 Z1519 14),(R u37 Z2706 37),(R Z3998 u84 84)⟩,⟨(R u71 Z739 71),Z1819,(R u121 Z3038 121),Z4088⟩,⟨(R Z964 u84 84),(R u57 Z2074 57),Z3390,(R Z964 u84 84)⟩⟩,⟨⟨Z160,(R u121 (R u93 Z1279 93) 121),Z2372,Z3919⟩,⟨Z514,(R u93 Z1583 93),Z2773,Z4017⟩,⟨(R u14 Z771 14),(R u101 Z1896 101),Z3198,(R (R Z4110 u100 100) u120 120)⟩,⟨(R u93 Z1067 93),Z2144,Z3519,(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1362 u28 28) u155 155),Z2414,(R Z3940 u84 84)⟩,⟨(R u74 Z573 74),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u115 Z2843 115),Z4037⟩,⟨(R u1 Z814 1),(R u101 Z1935 101),(R Z3258 u125 125),Z4130⟩,⟨Z1129,Z2217,Z3661,Z1129⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1193,(R u101 Z2311 101),Z3818⟩,⟨Z386,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2485,(R Z3984 u84 84)⟩,⟨(R (R u14 (R Z677 u10 10) 14) u142 142),Z1712,(R u121 Z2938 121),(R Z4076 u124 124)⟩,⟨Z907,Z2026,Z3327,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1239 57),(R u14 Z2344 14),Z3905⟩,⟨(R (R u74 Z487 74) u78 78),Z1558,(R Z2722 u181 181),Z4003⟩,⟨(R u71 Z746 71),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z3106 57),(R Z4096 u120 120)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u121 Z2096 121),Z3427,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z164,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3923⟩,⟨Z525,Z1588,(R u114 Z2786 114),(R Z4022 u100 100)⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4114⟩,⟨Z1089,(R u74 Z2156 74),Z3599,Z1089⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1366 u28 28) u155 155),Z2430,Z3945⟩,⟨(R u74 Z588 74),Z1650,Z2863,Z4041⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R Z3263 u125 125),(R Z4136 u120 120)⟩,⟨(R u7 Z1146 7),Z2221,Z3668,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1165 71),Z2262,Z3696⟩,⟨(R u7 Z338 7),Z1392,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3950⟩,⟨(R u93 Z641 93),(R Z1656 u94 94),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4048⟩,⟨Z865,(R u37 (R u7 Z1971 7) 37),(R (R Z3311 u120 120) u124 124),(R Z4143 u120 120)⟩⟩,⟨⟨(R u1 Z41 1),Z1198,Z2329,Z3854⟩,⟨(R u74 (R u65 Z421 65) 74),(R u14 Z1512 14),(R u116 (R u115 Z2625 115) 116),(R Z3989 u84 84)⟩,⟨(R u7 Z720 7),(R u114 Z1755 114),(R u57 Z3002 57),Z4081⟩,⟨Z917,Z2033,Z3372,Z917⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1265 121),(R u14 Z2349 14),Z3912⟩,⟨Z496,Z1571,Z2753,Z4008⟩,⟨(R u14 Z761 14),(R u37 Z1876 37),Z3158,Z4101⟩,⟨(R (R Z1044 u5 5) u29 29),Z2112,Z3449,(R (R Z1044 u5 5) u29 29)⟩⟩,⟨⟨(R Z270 u5 5),(R u74 Z1322 74),Z2394,(R Z3932 u120 120)⟩,⟨Z540,(R u93 Z1594 93),Z2799,Z4027⟩,⟨Z791,(R u37 Z1910 37),(R (R Z3232 u64 64) u191 191),Z4119⟩,⟨(R Z1100 u150 150),Z2185,Z3632,(R Z1100 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1175 71),Z2276,Z3754⟩,⟨(R u7 Z342 7),Z1426,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3956 u120 120)⟩,⟨(R u14 Z656 14),(R u37 (R u1 Z1666 1) 37),(R u57 Z2922 57),(R Z4067 u100 100)⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),Z3317,(R Z4149 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1202,Z2335,Z3896⟩,⟨(R u74 Z469 74),(R u14 Z1516 14),(R u115 (R Z2646 u113 113) 115),(R (R Z3995 u84 84) u120 120)⟩,⟨(R Z728 u143 143),(R Z1788 u51 51),(R u57 Z3015 57),Z4085⟩,⟨(R Z943 u51 51),Z2064,Z3385,(R Z943 u51 51)⟩⟩,⟨⟨Z157,(R u121 (R u93 Z1274 93) 121),Z2366,(R Z3916 u100 100)⟩,⟨Z505,(R u93 Z1580 93),Z2767,(R Z4014 u124 124)⟩,⟨Z768,(R u101 Z1890 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4105 u100 100)⟩,⟨Z1056,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3500,Z1056⟩⟩,⟨⟨(R u7 Z316 7),Z1352,Z2408,Z3936⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1609,Z2821,Z4033⟩,⟨Z803,(R u37 Z1914 37),(R (R Z3236 u64 64) u191 191),(R Z4127 u124 124)⟩,⟨(R Z1124 u94 94),(R (R Z2195 u44 44) u171 171),Z3644,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,(R Z2299 u173 173),Z3774⟩,⟨(R u71 Z366 71),(R (R Z1446 u84 84) u124 124),Z2482,(R Z3980 u84 84)⟩,⟨(R (R u14 (R Z673 u10 10) 14) u142 142),(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z4071⟩,⟨Z895,Z2022,Z3322,(R (R Z4162 u120 120) u124 124)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1210,Z2341,Z3902⟩,⟨(R u74 Z481 74),(R u14 Z1520 14),(R u37 Z2712 37),Z3999⟩,⟨(R u71 Z740 71),Z1822,(R u121 (R u115 Z3039 115) 121),Z4089⟩,⟨Z971,(R u57 Z2076 57),Z3422,Z971⟩⟩,⟨⟨Z161,(R u121 (R u93 Z1280 93) 121),(R Z2377 u78 78),Z3920⟩,⟨Z515,Z1584,(R Z2776 u50 50),Z4019⟩,⟨(R u14 Z772 14),(R u101 Z1898 101),(R (R Z3205 u122 122) u125 125),(R (R Z4111 u100 100) u124 124)⟩,⟨(R Z1072 u69 69),Z2148,Z3524,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1363 u28 28) u155 155),Z2418,Z3941⟩,⟨(R u74 Z575 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u115 Z2850 115),(R Z4038 u100 100)⟩,⟨(R u1 Z821 1),(R u101 Z1936 101),(R Z3259 u125 125),Z4131⟩,⟨(R u7 Z1135 7),Z2218,Z3663,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨Z35,Z1194,(R u101 Z2313 101),Z3820⟩,⟨Z387,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2486,(R Z3985 u84 84)⟩,⟨(R u7 Z710 7),Z1723,(R u121 Z2944 121),Z4077⟩,⟨(R u114 Z908 114),Z2028,Z3328,(R Z4166 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1244 57),(R u14 Z2345 14),Z3906⟩,⟨(R (R u74 Z488 74) u78 78),Z1559,(R u101 Z2729 101),Z4004⟩,⟨(R u71 Z749 71),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z3110 57),(R Z4097 u124 124)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u121 Z2100 121),Z3430,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2385,Z3924⟩,⟨Z526,Z1589,Z2788,Z4023⟩,⟨Z776,Z1905,(R (R Z3210 u94 94) u122 122),Z4115⟩,⟨Z1091,(R u74 Z2161 74),Z3608,Z1091⟩⟩,⟨⟨(R u71 Z332 71),Z1388,Z2432,Z3946⟩,⟨Z597,Z1651,Z2869,Z4042⟩,⟨(R u65 Z845 65),(R u101 Z1940 101),Z3293,(R Z4137 u124 124)⟩,⟨(R u7 Z1148 7),Z2222,Z3670,(R u7 Z1148 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
