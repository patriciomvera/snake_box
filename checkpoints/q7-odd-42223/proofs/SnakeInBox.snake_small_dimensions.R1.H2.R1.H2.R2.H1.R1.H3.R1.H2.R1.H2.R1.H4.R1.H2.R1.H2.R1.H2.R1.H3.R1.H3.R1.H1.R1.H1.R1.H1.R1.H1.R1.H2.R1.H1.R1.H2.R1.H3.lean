import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2451551 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2031823) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452267) (lf 12839492372788972978204) (lf 3440955)) (node (lf 14026940557) (lf 106115557187741) (lf 1062977070777794724) (lf 3285391)) (node (lf 1286173) (lf 811075) (lf 909393) (lf 17046683655)) (node (lf 11208532131) (lf 13758931085) (lf 1157564759124213952) (lf 102266795671606))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 1387137825643986964) (lf 52232909938719) (lf 3424585)) (node (lf 99516339658901) (lf 139100905971869) (lf 130857387475110) (lf 3219847)) (node (lf 8117414157133615890572) (lf 1026932878649892996) (lf 8523849851) (lf 16644243480)) (node (lf 125905692565637) (lf 6510223433) (lf 3383707) (lf 12482895930))) (node (node (lf 1677795333) (lf 1396149973036613654) (lf 12986944728738600452128) (lf 3490135)) (node (lf 47832447049751) (lf 106115691372719) (lf 16040943787) (lf 10201653272)) (node (lf 14966579355) (lf 128107132035271) (lf 141304224522429) (lf 16644276252)) (node (lf 819750800901554310) (lf 1540282755513507910) (lf 3490073) (lf 15436611686))) (node (node (lf 95118293049477) (lf 136902151184565) (lf 6913024035) (lf 3228003)) (node (lf 88520954929289) (lf 106115691421857) (lf 1135037413930598604) (lf 647175)) (node (lf 88521223381137) (lf 15705161932) (lf 140754603065566) (lf 16912842876)) (node (lf 102816082649251) (lf 16711884953) (lf 3522857) (lf 13422477384)))) (node (node (node (node (lf 10872733828) (lf 17047347326) (lf 10872733828) (lf 10872733828)) (lf 3691421747) (lf 139103322218701) (lf 3309887)) (node (lf 1543675923) (lf 139100906021045) (lf 1612349146651181094) (lf 3457393)) (node (lf 85837127537679366701088780) (lf 55530505150469) (lf 1007667) (lf 98966247473176)) (node (lf 1351717) (lf 663631) (lf 3227907) (lf 12214460470))) (node (node (node (lf 11074183301) (lf 16644882534) (lf 11074183301) (lf 11074183301)) (lf 103915996881045) (lf 140202833862815) (lf 3162443)) (node (lf 12147957909) (lf 1564735) (lf 136904835899593) (lf 3441021)) (node (lf 2080595991) (lf 98531217785703672605851654) (lf 8523833451) (lf 98966515908636)) (node (lf 1026915284114751620) (lf 1008921229322191048) (lf 3244303) (lf 125356808634426))) (node (node (lf 9740205143286557491204) (lf 855785096552431766) (lf 123710025212065) (lf 3178845)) (node (lf 86871620378758) (lf 140200686117023) (lf 8389501035) (lf 1409159)) (node (lf 1318945) (lf 8560262142083443769540) (lf 1153060608667254972) (lf 12215222326)) (node (lf 2617548809) (lf 1540282755446259734) (lf 3391773) (lf 13422362691))) (node (node (lf 148439304486918) (lf 1116994424628740248) (lf 59930162520133) (lf 3424613)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 7449960551) (lf 704519)) (node (lf 123705863938193) (lf 7315529805) (lf 140203706269886) (lf 12886376500)) (node (lf 1053944579064422562) (lf 136903761928345) (lf 3424565) (lf 16644636744)))) (node (node (node (node (lf 1409392645) (lf 2031702) (lf 1409392645) (lf 1409392645)) (lf 3959873587) (lf 1135030266232406172) (lf 3195205)) (node (lf 15944596496403) (lf 106115557138605) (lf 131407277777095) (lf 3359091)) (node (lf 10478164982626875768844) (lf 125907840344261) (lf 141303956185273) (lf 10201096216)) (node (lf 6778429477) (lf 1712335) (lf 3293443) (lf 125356540198966))) (node (node (node (lf 188423) (lf 17047683198) (lf 188423) (lf 188423)) (lf 101167217803412) (lf 53332690051161) (lf 3293515)) (node (lf 810733705035423876) (lf 69823216672799) (lf 136355080077512) (lf 3359103)) (node (lf 6375596055) (lf 126457663250566) (lf 2072701) (lf 10469531676)) (node (lf 3691307043) (lf 1810629) (lf 3358995) (lf 139650460008506))) (node (node (lf 110511187435657) (lf 104465886920854) (lf 8302034753247350751392) (lf 3318163)) (node (lf 13745439023113) (lf 140200551866543) (lf 8389501005) (lf 12214919222)) (node (lf 53328528777241) (lf 8560262142083443753096) (lf 69827243663423) (lf 13423181896)) (node (lf 58827831861283) (lf 48934106505241) (lf 3522847) (lf 15033172035))) (node (node (lf 1695889) (lf 11585104749883086422042) (lf 1603340847750348836) (lf 3359079)) (node (lf 1269787) (lf 869299194305118368) (lf 13503584176538450182222) (lf 15301640199)) (node (lf 123708011454617) (lf 7315628109) (lf 141304358969569) (lf 13893009460)) (node (lf 846771849111306380) (lf 68725987057755) (lf 3359031) (lf 1695830)))) (node (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 69825498701911) (lf 3227975)) (node (lf 29139004497941) (lf 139101174472877) (lf 130857454854310) (lf 3539315)) (node (lf 6936696433977169445004) (lf 15369609413) (lf 140754200363192) (lf 10201251864)) (node (lf 125905692565667) (lf 1712209) (lf 3449251) (lf 139650191573046))) (node (node (lf 1237127) (lf 34638307581975) (lf 53332689952801) (lf 3359063)) (node (lf 30238650343447) (lf 106115691405495) (lf 7449960491) (lf 3473791)) (node (lf 12819112095) (lf 12101424440460528091144) (lf 1711436586065690716) (lf 10469687324)) (node (lf 10847144912192639614982) (lf 14832836757) (lf 3375385) (lf 1695936))) (node (node (lf 1155085) (lf 106115288719513) (lf 6913040483) (lf 3473761)) (node (lf 10330573015638421454868) (lf 7084410014100092207262) (lf 139104127590605) (lf 1572999)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 1720444884831944766) (lf 15033794656)) (node (lf 129204361732267) (lf 16711950553) (lf 3375401) (lf 16912449603))) (node (node (lf 1695903) (lf 103366643761306) (lf 129757943210180) (lf 3506535)) (node (lf 10404368998033204142098) (lf 1153027620231119008) (lf 1076488969238724782) (lf 2031623)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 141304224751809) (lf 126455917625396)) (node (lf 8707709974640019669132) (lf 53332555702301) (lf 3506487) (lf 15302516836))))) (node (node (node (node (node (lf 1106053) (lf 16912449615) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 15101305037) (lf 3522875)) (node (lf 10805715081) (lf 139101174472891) (lf 1892455) (lf 3375473)) (node (lf 18143888236565) (lf 1613893) (lf 893009) (lf 17046757502)) (node (lf 11476967587) (lf 15906611405) (lf 3162371) (lf 12886392886))) (node (node (node (lf 10000375941) (lf 16644866148) (lf 10000375941) (lf 10000375941)) (lf 169328347742228) (lf 69825364418591) (lf 3457353)) (node (lf 10537345173) (lf 139100905906333) (lf 136904835916005) (lf 3375485)) (node (lf 2214846487) (lf 1630279) (lf 8389615723) (lf 138548666662936)) (node (lf 125906229436549) (lf 123709085556937) (lf 3227913) (lf 13893058618))) (node (node (lf 40133852209157) (lf 11437260579116744491030) (lf 12986944728738332016672) (lf 3539287)) (node (lf 84022336846697872777953286) (lf 106115691372703) (lf 130857723322538) (lf 10469212167)) (node (lf 12819095703) (lf 128107132035269) (lf 140754468831452) (lf 138548935098396)) (node (lf 1035923583015338118) (lf 1540282755513507862) (lf 3522841) (lf 2031808))) (node (node (lf 112711552966797) (lf 136901614280857) (lf 7181459491) (lf 3342691)) (node (lf 88520954912905) (lf 106115691389089) (lf 1135037413930598572) (lf 1695751)) (node (lf 106113677893785) (lf 1679437) (lf 140754603065534) (lf 17047060606)) (node (lf 129205167055019) (lf 136904298930377) (lf 3309867) (lf 123158724870216)))) (node (node (node (node (lf 1089541) (lf 15033172054) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 16980353229) (lf 3350935)) (node (lf 1812127763) (lf 103916399599773) (lf 1612345298024710182) (lf 3482023)) (node (lf 10478164982626875818004) (lf 11953832472922519257092) (lf 811059) (lf 100065759117336)) (node (lf 3557072931) (lf 647239) (lf 3252619) (lf 13893025846))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 846777897163456660) (lf 123160269275294) (lf 3195211)) (node (lf 10537312389) (lf 34638576148511) (lf 136355080093924) (lf 3473789)) (node (lf 4228112411) (lf 98531217821735768159698950) (lf 8523833435) (lf 100066027552796)) (node (lf 1026919682161262724) (lf 941365585509941392) (lf 3260687) (lf 126456320278586))) (node (node (lf 84122371432581) (lf 104465954168998) (lf 123710025113761) (lf 3277149)) (node (lf 100066162565254) (lf 105015911309487) (lf 68726792478821) (lf 12080021511)) (node (lf 18144022470681) (lf 7969930299079227113608) (lf 139104060407996) (lf 12483657786)) (node (lf 319497) (lf 1777753) (lf 3440925) (lf 647235))) (node (node (lf 1187975) (lf 1116998273120764056) (lf 1603340847750594628) (lf 3457381)) (node (lf 7969822186296669536392) (lf 141300197728441) (lf 8523735147) (lf 1106006)) (node (lf 123708011454621) (lf 6241755205) (lf 141304359002361) (lf 12080144436)) (node (lf 103915460059301) (lf 6376104027) (lf 3473717) (lf 138551887888456)))) (node (node (node (node (lf 4630618117) (lf 16912449622) (lf 4630618117) (lf 4630618117)) (lf 3691405347) (lf 1826911) (lf 3227973)) (node (lf 29138736029715) (lf 106115557138589) (lf 131407277777063) (lf 3391859)) (node (lf 88521223397525) (lf 15369576645) (lf 141303956054201) (lf 109961363914776)) (node (lf 6778298373) (lf 1695943) (lf 3326211) (lf 126456051843126))) (node (node (node (lf 319495) (lf 139654889193596) (lf 319495) (lf 319495)) (lf 103366241058964) (lf 53332690051153) (lf 3342667)) (node (lf 1237015) (lf 1432179320012849182) (lf 1925227) (lf 3383707)) (node (lf 6375858207) (lf 1646665) (lf 1711436586065690716) (lf 109961632350236)) (node (lf 6912532515) (lf 1810581) (lf 3391763) (lf 1572931))) (node (node (lf 684626317392527492) (lf 106115288719541) (lf 9445746397716005191840) (lf 3375457)) (node (lf 18143619768329) (lf 140200551866527) (lf 139104127639781) (lf 12482723847)) (node (lf 1297054836638056472) (lf 647245) (lf 69826438225983) (lf 1409103)) (node (lf 163834346430498) (lf 53332287234073) (lf 3178785) (lf 15301640259))) (node (node (lf 1302663) (lf 104466222637226) (lf 130307766132933) (lf 3408231)) (node (lf 32437673631771) (lf 1153027620231151800) (lf 140203773485287) (lf 15301927012)) (node (lf 123708011454609) (lf 6241755149) (lf 141304358969537) (lf 12080300084)) (node (lf 1062952877763674276) (lf 53332555816989) (lf 3408183) (lf 15033172047)))) (node (node (node (node (lf 9463472261) (lf 16644833376) (lf 9463472261) (lf 9463472261)) (lf 169328347856932) (lf 53332690001951) (lf 3342663)) (node (lf 29138736029701) (lf 139101174472861) (lf 1071984270166769830) (lf 3252619)) (node (lf 8117288054694580748428) (lf 13758931077) (lf 140754200232120) (lf 123155503644696)) (node (lf 125906229436579) (lf 53331750395977) (lf 3482023) (lf 12886425658))) (node (node (lf 1368199) (lf 1396149973036711974) (lf 53332555800657) (lf 3408215)) (node (lf 47830836387863) (lf 106115691405487) (lf 109412288176133265261609002) (lf 3506559)) (node (lf 14966595743) (lf 12101460469257547055112) (lf 208915598770268) (lf 123155772080156)) (node (lf 100617059360931) (lf 14832672917) (lf 3408153) (lf 1572950))) (node (node (lf 42333143932933) (lf 136902151184567) (lf 7181475939) (lf 3490145)) (node (lf 10330573011789929414664) (lf 9371810785588751483038) (lf 139104127590573) (lf 1105987)) (node (lf 106113677910169) (lf 1695949) (lf 1720444884026638398) (lf 15302230116)) (node (lf 102815948431523) (lf 15101272217) (lf 3408169) (lf 17046683715))) (node (node (lf 1695919) (lf 104466155389082) (lf 129757943210148) (lf 3539303)) (node (lf 102815008792731) (lf 1153027620096901280) (lf 1144045712696787118) (lf 2031751)) (node (lf 1335331) (lf 14027432077) (lf 141304224555201) (lf 16644472884)) (node (lf 1062952877763625100) (lf 68725987057693) (lf 3522871) (lf 15435874383))))) (node (node (node (node (node (lf 1335429) (lf 16913129596) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 16980386013) (lf 3211583)) (node (lf 14026940553) (lf 103916399665325) (lf 61029808365639) (lf 3408241)) (node (lf 18143888187405) (lf 55530505183301) (lf 202317522370640) (lf 85772107743256)) (node (lf 11476983971) (lf 14832738445) (lf 3187075) (lf 12214362166))) (node (node (node (lf 11074117765) (lf 138553766936676) (lf 11074117765) (lf 11074117765)) (lf 103916265447589) (lf 105784551419033653416149022) (lf 3490121)) (node (lf 99516071190661) (lf 7084401006900703232156) (lf 128108608659657) (lf 3391869)) (node (lf 4228128799) (lf 56630687899719) (lf 8389615707) (lf 139648178307096)) (node (lf 810742502000967812) (lf 123709085556881) (lf 3162383) (lf 12482953274))) (node (node (lf 4899020805) (lf 105015777091751) (lf 12986944727638820388896) (lf 3211609)) (node (lf 84023517438318590189256710) (lf 140200686117047) (lf 1941613) (lf 10470088732)) (node (lf 14966579351) (lf 114912455598217) (lf 140754468831420) (lf 139648446742556)) (node (lf 1035927981531652230) (lf 1540279456911376406) (lf 3326235) (lf 16913006716))) (node (node (lf 918828891648401540) (lf 136902151184537) (lf 106993846205060452603936802) (lf 3375461)) (node (lf 101715631349909) (lf 141300197744825) (lf 1135037413527748780) (lf 1105999)) (node (lf 123705863938201) (lf 5436448837) (lf 140754602934462) (lf 100067638165556)) (node (lf 129205167022243) (lf 123709622395033) (lf 3375413) (lf 125357748158536)))) (node (node (node (node (lf 1409359877) (lf 15301640278) (lf 1409359877) (lf 1409359877)) (lf 3557187619) (lf 14832738461) (lf 3547567)) (node (lf 10109040946669330530323) (lf 139100906021037) (lf 1612349146650951718) (lf 3506545)) (node (lf 10478164982626875817996) (lf 11953940561512599404548) (lf 203417839222834) (lf 102264782405656)) (node (lf 6778298403) (lf 778319) (lf 3260675) (lf 12214517814))) (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 103366442524836) (lf 139652943691934) (lf 3244363)) (node (lf 12147990677) (lf 69823216705591) (lf 128108541542600) (lf 3506557)) (node (lf 6375596059) (lf 113263121064070) (lf 8523833403) (lf 102265050841116)) (node (lf 1026919682631049348) (lf 1008921229322190992) (lf 3293455) (lf 16644522042))) (node (node (lf 110510650499205) (lf 104465954168982) (lf 141302345474257) (lf 3211615)) (node (lf 1253401) (lf 105015911309471) (lf 8389501029) (lf 12080701492)) (node (lf 53328528793629) (lf 8560262138234951729288) (lf 2089087) (lf 1573036)) (node (lf 162730271342600) (lf 53332287348809) (lf 3490077) (lf 1695811))) (node (node (lf 1302673) (lf 11585104751532957909034) (lf 1603340847750594596) (lf 3506533)) (node (lf 7969822190145161576584) (lf 141300197728417) (lf 8523735143) (lf 15033171975)) (node (lf 106113677861009) (lf 7315497029) (lf 141304359002337) (lf 109963242962996)) (node (lf 130304812884133) (lf 12765696389844770185242) (lf 3506485) (lf 139651399532616)))) (node (node (node (node (lf 2483200005) (lf 17046683734) (lf 2483200005) (lf 2483200005)) (lf 3691405331) (lf 53332690034775) (lf 3342661)) (node (lf 29139004465171) (lf 139101174472885) (lf 128108608413863) (lf 3424627)) (node (lf 88521223397517) (lf 13490495621) (lf 136904835801273) (lf 10201194520)) (node (lf 55528894275589) (lf 1827023) (lf 3350935) (lf 16644489270))) (node (node (lf 581639) (lf 1499191) (lf 53332690051105) (lf 3457357)) (node (lf 30238247673875) (lf 1432213954964701214) (lf 7315742763) (lf 3408255)) (node (lf 86441664369572614550798358) (lf 44535120453701) (lf 208915598884972) (lf 10469629980)) (node (lf 6912663591) (lf 1613973) (lf 3178773) (lf 13423345736))) (node (node (lf 900799099506311300) (lf 101717107974297) (lf 9445746397715736690848) (lf 3408225)) (node (lf 18143619751945) (lf 140200551833775) (lf 130307900350637) (lf 12483354682)) (node (lf 1297089471455674396) (lf 745551) (lf 1720444884832075870) (lf 1695916)) (node (lf 96218878664867) (lf 1549291054346862616) (lf 3211559) (lf 15435874371))) (node (node (lf 1433735) (lf 104466222637210) (lf 130307766132901) (lf 3424615)) (node (lf 32437539397651) (lf 9445602264933595545760) (lf 140203773485231) (lf 15435874311)) (node (lf 7084274890716363292816) (lf 100344827939109294114897932) (lf 141304358772929) (lf 123157382692916)) (node (lf 1062944631225090188) (lf 68725718605853) (lf 3424567) (lf 15034081376)))) (node (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 169328347856916) (lf 69825498701855) (lf 3375433)) (node (lf 29139004465157) (lf 103915996946589) (lf 127558852591782) (lf 3449251)) (node (lf 8117414157133615939732) (lf 125907840311429) (lf 136904768684216) (lf 125354526933016)) (node (lf 99517413499013) (lf 5436448841) (lf 3514795) (lf 12482797626))) (node (node (lf 1630343) (lf 1396149973036711958) (lf 12986944728738600517712) (lf 3424599)) (node (lf 47832447000599) (lf 106115691405471) (lf 16040960235) (lf 3539327)) (node (lf 10671579287) (lf 12101460473106039095304) (lf 141304224653533) (lf 125354795368476)) (node (lf 127005875298467) (lf 120960776175764) (lf 3424537) (lf 15033958496))) (node (node (lf 86321394720901) (lf 136901614297241) (lf 6778806307) (lf 3514795)) (node (lf 10330573015638421454856) (lf 9371810785588483047582) (lf 130307497500845) (lf 13422362631)) (node (lf 123705863954585) (lf 1925325) (lf 141304358887615) (lf 15436447846)) (node (lf 129204227498147) (lf 16711885001) (lf 3457321) (lf 13422420040))) (node (node (lf 927837191354318982) (lf 106115557187765) (lf 127558718357668) (lf 3359083)) (node (lf 10604478619) (lf 565315) (lf 1144045712428351662) (lf 16912449543)) (node (lf 2617548835) (lf 14832738501) (lf 141303956119745) (lf 138550545711156)) (node (lf 11745452199) (lf 68725718491165) (lf 3359035) (lf 15436734566))))) (node (node (node (node (node (lf 1335431) (lf 17046683727) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 15101304989) (lf 3277119)) (node (lf 936836693155217544) (lf 103916399665309) (lf 1612349146651181126) (lf 3441009)) (node (lf 51129505521685) (lf 55530236715013) (lf 1007715) (lf 11543969816)) (node (lf 93469629776035) (lf 1695823) (lf 3195139) (lf 109963377180726))) (node (node (node (lf 13221601413) (lf 139653278580836) (lf 13221601413) (lf 13221601413)) (lf 103916265447573) (lf 105785658228184424664121374) (lf 3539273)) (node (lf 10268876933) (lf 9298010295745849426076) (lf 136904835915977) (lf 3416479)) (node (lf 6375612447) (lf 98530627489893313900199942) (lf 8389615675) (lf 11544002588)) (node (lf 1026919682631049378) (lf 123709085524113) (lf 3211535) (lf 123157785346106))) (node (node (lf 4899151881) (lf 105015642742935) (lf 123710025212113) (lf 3391835)) (node (lf 100615985504407) (lf 140200686117039) (lf 7315742821) (lf 1409031)) (node (lf 14966841503) (lf 128106595131529) (lf 140754468700348) (lf 12081004596)) (node (lf 319525) (lf 12617996333166656798742) (lf 3375389) (lf 17047224446))) (node (node (lf 647199) (lf 864792845495992472) (lf 1876069) (lf 3391845)) (node (lf 7969714099905612644488) (lf 141300197744801) (lf 1957999) (lf 1695879)) (node (lf 106113677893777) (lf 6241787981) (lf 1153061708313116862) (lf 102266661453876)) (node (lf 1053944579064430763) (lf 136904298930329) (lf 3391797) (lf 126457259802696)))) (node (node (node (node (lf 4630585349) (lf 15435874390) (lf 4630585349) (lf 4630585349)) (lf 3557187603) (lf 16980353181) (lf 3178821)) (node (lf 1220629) (lf 139100906021021) (lf 13208364209366475784230) (lf 3539313)) (node (lf 10478164980977407000588) (lf 13758963909) (lf 141303956185305) (lf 12886147096)) (node (lf 3557072901) (lf 909391) (lf 3285391) (lf 123157516910646))) (node (node (node (lf 73735) (lf 16913465468) (lf 73735) (lf 73735)) (lf 103366442524820) (lf 1843297) (lf 3260747)) (node (lf 12147925125) (lf 69823216705567) (lf 136355080093896) (lf 3539325)) (node (lf 4228112407) (lf 1035941177416278150) (lf 8255135803) (lf 12886179868)) (node (lf 1368103) (lf 1777861) (lf 3326223) (lf 138550948364346))) (node (node (lf 110511187370117) (lf 101167352037526) (lf 9445746397716005191888) (lf 3277151)) (node (lf 18143619768341) (lf 140200551866551) (lf 7315693645) (lf 12214255623)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 69827243663455) (lf 1409091)) (node (lf 1400875) (lf 53332287348761) (lf 3522845) (lf 704579))) (node (node (lf 1433745) (lf 11585104751532957909018) (lf 1603336999258325028) (lf 3539301)) (node (lf 7969822190145161560200) (lf 141300197695649) (lf 69826438324327) (lf 15033491552)) (node (lf 123705863905425) (lf 5167947789) (lf 141304359002305) (lf 12080242740)) (node (lf 130303739076749) (lf 1810525) (lf 3522869) (lf 704591)))) (node (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 3959840803) (lf 69825498701915) (lf 3211591)) (node (lf 15944596496389) (lf 106115557073053) (lf 130857454854342) (lf 3506547)) (node (lf 121506840682651) (lf 125907571875973) (lf 140754200363224) (lf 13892780056)) (node (lf 99517413499043) (lf 1958095) (lf 3416479) (lf 138550679928886))) (node (node (lf 1122439) (lf 34638307680279) (lf 53332690018385) (lf 3539277)) (node (lf 47830433718291) (lf 1432213954964668446) (lf 7449960547) (lf 3441023)) (node (lf 10805829783) (lf 12101460473106039095364) (lf 208915598884956) (lf 13892812828)) (node (lf 56628540137507) (lf 14832836805) (lf 3277079) (lf 1572943))) (node (node (lf 900803497552822404) (lf 136901614297269) (lf 9445746396616225063072) (lf 3440993)) (node (lf 10330320810210796666888) (lf 140200551833759) (lf 139104127639725) (lf 1572871)) (node (lf 106113677910173) (lf 876623) (lf 1720444884832075838) (lf 1409110)) (node (lf 102816082665643) (lf 15101272265) (lf 3227943) (lf 2031683))) (node (node (lf 1433759) (lf 855787295844155546) (lf 128108474179749) (lf 3457383)) (node (lf 50031738724379) (lf 1153027620231151776) (lf 140203773452463) (lf 15436144742)) (node (lf 8264866511433774596240) (lf 14027432133) (lf 141304224751841) (lf 125356405981236)) (node (lf 1062952877763674252) (lf 68725987057741) (lf 3473719) (lf 15301640271)))) (node (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 1387137825643986964) (lf 69825364451415) (lf 3408201)) (node (lf 10182728842672787832836) (lf 139100905971885) (lf 1071984270166769830) (lf 3187075)) (node (lf 8117414157133615939724) (lf 15369543813) (lf 1153058409375531192) (lf 126454038577176)) (node (lf 125906229502117) (lf 6510223437) (lf 3547567) (lf 109963645616186))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 12986944728738600517664) (lf 3473751)) (node (lf 47832446984211) (lf 140200686117051) (lf 15906726059) (lf 10200743943)) (node (lf 12819095707) (lf 12101460473106039078920) (lf 141304224653501) (lf 126454307012636)) (node (lf 127005875364007) (lf 52232641372183) (lf 3473689) (lf 15302393956))) (node (node (lf 95118293082253) (lf 106115288703129) (lf 7181492323) (lf 3539297)) (node (lf 10330573015638421438472) (lf 106115691421881) (lf 139104127393965) (lf 13422878792)) (node (lf 123708011454623) (lf 1925327) (lf 141304358756543) (lf 2031788)) (node (lf 129205167038635) (lf 14564270233) (lf 3506473) (lf 13893173320))) (node (node (lf 9731940489) (lf 106115557187757) (lf 129757741613220) (lf 3211631)) (node (lf 12483543195) (lf 581699) (lf 909421) (lf 16912539772)) (node (lf 2885984291) (lf 15906480325) (lf 1157564759124410592) (lf 139650057355316)) (node (lf 12819226795) (lf 12839366271999406604316) (lf 3391803) (lf 2031695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d61f98415087d 0x20de1cf83f90889 0x20e605e83cf0789 0x122441dc50b0475) (w 0x56403e483d836a 0x1a9c2f3415982d2 0x42ca859282d3 0x21062938534907f)) (q (w 0x150a421c5990bd1 0x1a6c3164845880a 0x211e00083590b12 0x212616282cf0549) (w 0x872425c40b06c1 0x82c10d484d8412 0x2146345866a909f 0x162c2c448538bd6))) (q (q (w 0x1a842d3458b8002 0x215600080690b0e 0x19c242bc6b30be1 0x216e33288598d66) (w 0x21760ce81970011 0x97442fc3e10a35 0x218e35386a490c3 0x7a2432c40306c1)) (q (w 0x7a60fd81f70306 0x1aa2433c20b0439 0x64410d48699086 0x21b6131885e90d7) (w 0x165e2cb86930a19 0x1a4e0af817300f9 0x10fa437c16700f9 0x16542d7487187f6)))) (q (q (q (w 0x16be30d859580d2 0x8fa439c05f03f5 0x8ca43ac4890a16 0x2b41194287850e) (w 0x1684348850c90ef 0x21ee132851890f3 0x8c243ec16f00f9 0x1acc351487f8152)) (q (w 0x143429b86911103 0x220e16285648d23 0x179e2f386a70b75 0x167c2f7488581b6) (w 0x66c0d180088bdf 0x222634e863c910f 0x22361e1888b8d6e 0x1adc2fac69d0be9))) (q (q (w 0x224620c843e911f 0x224e2d086390785 0x1ada44ac3b108fd 0x1ac244bc6750d3a) (w 0x226e33288998d66 0x17ea44ec8870461 0x1a7433a45fb8b3e 0x227e44c86828ceb)) (q (w 0x11fa450c8630d09 0x1a9c32a48a3876a 0x229621f86a58d4a 0x196a453c3e10a39) (w 0x128c28c465b8cba 0x22ae20785469153 0x18aa456c3af08f9 0x1a41ac85a70d42))))) (q (q (q (q (w 0x17c435985b8915f 0x22c615685588be3 0x1762459c6b30d05 0x22de11f88b590ae) (w 0x194a443c8870465 0x22ee2aa88b99132 0x146a45ec4a30a2d 0x15e43bd48bf84ae)) (q (w 0x3aa460c7690efa 0x3b2461c0a907be 0x151a462c3e502e2 0x1b5400448c7852a) (w 0x19a634e86689193 0x11e2465c6d90011 0x15e428f48cd8626 0x147e1f4851e919f))) (q (q (w 0x11f2468c2910459 0x1b2400448d38626 0x235e254851c91ab 0x2246cc6cd0011) (w 0xfa446b48db8df6 0x23762cc865691af 0x199a46fc3e90a39 0x167c2e746678d4e)) (q (w 0x233e1f488ce8b9f 0x23861c88393069d 0x1f2471c13900f9 0xb142b142bd857a) (w 0x5c41f380ec91cb 0x23a62bc851a91cf 0xeb2475c209043d 0x23b61a7834d061e)))) (q (q (q (w 0x1aaa477c3dd0a39 0xb1412648f18d16 0x23d6293853691e7 0xd341a783110759) (w 0xdf42a148f791c2 0x4ec0ba437d86fe 0x172247cc44f08ae 0x65c11945c98d4e)) (q (w 0x151a47ec29f11f7 0x17ac11148ff8532 0x3aa480c66b0b36 0x15ac28b49038146) (w 0x240e1f08902920b 0x19c2483c2b90499 0xb2403e46719166 0x226435148b3858e))) (q (q (w 0xa6c2a349098ab2 0xe8c22b490b881e 0x6bc0e78186921b 0xef2487c23b04da) (w 0x28c07349118626 0xa3c2a3491387be 0x10642ac4915881e 0xaf615d82bc922f)) (q (w 0x16862d085fd04dd 0x1f248cc4190ee5 0x151a169c2d105a6 0x137c1b0491b8ad6) (w 0x103c2a5891d89ae 0x16762ce85cc923f 0xd622e6c2cb04e5 0x15bc2a2462b8c56)))))) (q (q (q (q (q (w 0x248e262854a9243 0x23a2492c4ed0a09 0x75c2e6492784ca 0x3ec16682748b9b) (w 0x24ae2e6807d1253 0x8f2496c5090a6d 0x5943de492f855a 0x644411416582c6)) (q (w 0x214c10d49318ef6 0x24d628485589267 0x122249bc52d04d9 0x804139493988b2) (w 0x24ee25e84fb040e 0x14d249ec69d0d51 0x24fe105822110d2 0x11b24a0c5210a69))) (q (q (w 0x10642ad494388b2 0x18a41ac494589da 0xb1c2b145858b0a 0x1ac435985e48c53) (w 0x251e43489408d63 0x1f2440c8810bf9 0x12944694949818e 0x253614a89209297)) (q (w 0x27c2c1869f0b69 0x1a04303409f8002 0x140d645b58b56 0xae413a41a7834e) (w 0x181e3598638835b 0x14d231cc1b50399 0x21ba4a7c46d0a0e 0xa5c17982fb0592)))) (q (q (q (w 0x25460c8847090df 0x149c15689090a69 0x254e0da823a9213 0x21f24aac3a10679) (w 0x77c0fc415d82ba 0x141c236487d851a 0x1aa433589578a72 0x17a42f585990b36)) (q (w 0x170632e85c08b33 0x7ea4acc13d01fd 0x163c317495b80c6 0x18be325858f86b2) (w 0x482325c31908fd 0x3fc08e495d80c6 0xa642bc854892bf 0x9741f3851a92c3))) (q (q (w 0x259602380de92c7 0x25924b3c4a90a2d 0xaa4125496582a2 0x18b6316835892d3) (w 0x207a4b5c3a10889 0x98428c496d8aee 0x25c62bc851892df 0x145a2cdc59b0bb9)) (q (w 0x50407f45dd894e 0x25d6056822e92e7 0x217a4bbc0a9045d 0x1164243497984ca) (w 0x25f62f380de92f7 0x146a2d3c5a700d1 0x167c2e1497f844e 0x170e34e85bc8b3f))))) (q (q (q (q (w 0x25924c0c4cd0a69 0xf4c4b5496587a6 0x16f434e865712d7 0x19ae478866a8b7b) (w 0x11aa478c1510889 0xc942454983899a 0x261e05e823c930b 0x21524c4c19111d5)) (q (w 0x5524c5c0b9016a 0x16242e980010122 0x16a42d2869b0d3e 0x82410d458980d2) (w 0x117c2308846931b 0x2646335846c931f 0x264e284850b0a72 0x238a4cac6570889))) (q (q (w 0x238e127824d0406 0x265e20383d70779 0x8724ccc209047d 0x146a4cdc0df0bce) (w 0xa14119499d8b02 0x8742f380d6933f 0x18ce31983589343 0x149c4d1c3fb0a6d)) (q (w 0x261c2f880dc934b 0x18f646e863c934f 0xf0446ec6070c39 0x168a4d5c3371353) (w 0x2f406d45a38d36 0x184e34d8612935b 0x160e34f85830001 0x26be02f81610241)))) (q (q (q (w 0xf024d8c5210ab1 0x82c11049b3882a 0x17a449e8536936b 0x24f636a807c8bd3) (w 0xb5e16a82d700f9 0x26de4c985990435 0xb0616182c100f9 0xb0e15484e70aad)) (q (w 0xbda2f4c5210bd1 0x1e924dcc27f057e 0x26ee3d387b10832 0x1d6a4dec20912a5) (w 0x139c24f49bf8322 0x16ae34085aa893f 0xad42dac5b500d1 0x2cc01f80e69383))) (q (q (w 0x271629085369387 0x271e0da84ed0919 0x231601c80371189 0x27261ca839108a9) (w 0x174a4e5c4f30ac5 0x54c2d2c5a50d3e 0x139c250415380d2 0x10f419a83c08ba7)) (q (w 0x16962d280688d3f 0x2736211841f115d 0x1c724e7c4bd0ac5 0x77c13949d18322) (w 0x24f63d1893c93a7 0x7da4eac8690445 0x61a4ebc383070a 0x76c13949d983ba))))))) (q (q (q (q (q (q (w 0x164c305866293b7 0x8fa2c9c00108ca 0xde40434663835e 0x11b4285821e93bb) (w 0x17f635985fc93bf 0x9bc301c60d0c05 0x13ac45749e18d5e 0xd424f2c50513c7)) (q (w 0x161c00049e78956 0x6bc05e823e8b0f 0xace2da82b293d3 0x16d62ab85550266) (w 0x83c106818f0b15 0x16ae2d5806893d7 0x24e24f6c0bd0785 0xe9c03e49ef89da))) (q (q (w 0x15e01b805693e3 0x10b2215c3950855 0xe5c27e442d872a 0x13ee1cb84fa89fb) (w 0x13e20e0c03b0381 0xec0e144f9872e 0x71601d81c48387 0x322065c0390195)) (q (w 0xe441d440c98072 0xeb61c883ac8753 0x14a1d5c3910755 0xdc02a4053806e) (w 0x27ce167856880ab 0xc9a062c0310189 0xd41944327806a 0xcae01a832a8653)))) (q (q (q (w 0xc2a024c02f0091 0xbf4186430b85fa 0x109e1c68426861b 0x13c2212c38d0849) (w 0xc0423244f1871e 0x30e01880c288cb 0x239a0dcc0330371 0x84449748e784ca)) (q (w 0x21f626b887c925f 0x24ea467c265119d 0xc044c7493b872e 0x262e018898a931f) (w 0x13ea34fc3cd0d3d 0x22aec55d097a 0x1644000458d8b1a 0x16462d480688003))) (q (q (w 0x232034c5ad00d1 0x16c404645a98b66 0x4d62e88134811b 0xdd21acc63106b1) (w 0x18dc1ba45ad8c6a 0xfb632383ec86eb 0x12ea232c66108c9 0x1a5428644bb8cfa)) (q (w 0x16ce34c850c8b63 0x232286c6970a19 0x1acc25d408d8d66 0x174634586228977) (w 0x1a22311c68b0ced 0x1a2c2d646318d16 0x189632e86248b5b 0x17fa31ac65d0c81))))) (q (q (q (q (w 0x1a9c2d445ff8d4e 0xfb635383ec8b53 0x16c2310c69d0c41 0x18342f045b18d3a) (w 0x4d630681348bc3 0x161a306c6a10c21 0x1a8431545878d42 0x186634d86188c23)) (q (w 0x11922ebc69b0bad 0x1a042c644658d36 0x632880008b1b 0xd62034c65100d1) (w 0x182c2e243598ca2 0xc9e17f83268b8b 0xcaa194c2ff0651 0xe2c193432b85fe))) (q (q (w 0xca61c58328864f 0x22195c38b0655 0xe4c197460b8dce 0xcb61c9832c865f) (w 0x1572198c3930661 0xf4004455d840e 0x18de37383608c57 0x22320c6df0011)) (q (w 0x1bcc00446478e06 0x197636280088ca3 0x22330c6f70011 0x1b4400446778dd6) (w 0x1a0636080088cfb 0x22344c6ff0011 0x149c49f468b8dde 0x1a5e145892a8d2b)))) (q (q (q (w 0x1a663dc81df06c1 0x8f234dc2090475 0x64439e469d8412 0x1f407d82768d43) (w 0xb3c13946a7857a 0x3ec16682768d67 0x834107858a8d8b 0x1bbe0b485f28dcf)) (q (w 0x24ae104869d043a 0xbc249fc3a7010d 0x27d615c827f04b2 0x157e22b855f08a1) (w 0x21524fbc4f30985 0x27e63e887f30dda 0x27ee145805f03e1 0xcaa4fec13d0195))) (q (q (w 0x8fa4ffc38b0b5e 0x170c4ca4a01836a 0x36c2f8892e932b 0x28160d8898a9407) (w 0x1ef2503c0bd0f75 0x1592504c5790aee 0x193c2124a0b8826 0x11c1e98954941b)) (q (w 0x42f181d2941f 0x22ba25cc4b90003 0x17442df4a11873e 0x28560cb822c9427) (w 0x155a012c02511b5 0x17843134a17911e 0x15e42b587c69433 0x287602081cc9437)))))) (q (q (q (q (q (w 0x287e20b841d115d 0x1ada510c4a70931 0x28964aa8a238c42 0x122a513c1af0399) (w 0x18843434a2988b2 0x28a60da8a289457 0x28b62c886190651 0x36c15581b5008e)) (q (w 0x17044c3823f078a 0x17942f688570c0e 0x155a517c0bd0422 0x222c1e04a3189da) (w 0x81427d4a338aaa 0x8b251ac497093a 0x14b45184a3784ae 0x28ee12b851c9473))) (q (q (w 0x245a51ec4a308f5 0x196c3464a3f8a5a 0x232601488c89483 0x290e1e186070b71) (w 0x322522c78b06c1 0x291e125824f0286 0x187a524c77106c1 0x188c2f54a4b8cce)) (q (w 0xc8c2738496949b 0x28965128554949f 0x1462528c7b906c1 0x1d343a48a5384b6) (w 0x295e12d82fa94ab 0x296615484e70ac5 0x11b252dc2af0ab1 0x155252ec4c708b6)))) (q (q (q (w 0xf8c4b34a5f89da 0x6740cb868894c3 0xaa42ab4a638ec2 0x299e2d886b694cb) (w 0x1262534c4db0a95 0x107452d4a6b89ce 0xc0443c4a5b8a5a 0xe3c1c6855494db)) (q (w 0x5562d2815494df 0x49e09281270ab1 0x16961c4838d0885 0x122a538c253045d) (w 0x8443c24a7388c2 0x94c1164a7594da 0x29e60c6846c94ef 0x158a53dc2b10b4d))) (q (q (w 0x2cc1264a7d8552 0x2a06402836094ff 0x13c2541c2c50495 0xaac11e44f18cfe) (w 0x8ec502823c8cff 0x2a1e30383c4950b 0x1fdc3e986f1115d 0x29e622e8a789513)) (q (w 0x2a2e1c4838f0a09 0x68c0cf819b11a9 0x68e26885328337 0x1c9a546c12904dd) (w 0xffa547c2930522 0x2e406e43ff8c5e 0x62c2c3462f829e 0x2342549c5a71523))))) (q (q (q (q (w 0x6f424c48d1833e 0x1b0c39888ae952b 0x18b422e858a952f 0x84405c867e9533) (w 0x2a6e22d846a8cff 0x85e10b845d0b2d 0x164254ec14f01b9 0x223c51c42ab8556)) (q (w 0x2a7e10882ad12a6 0x2a863b684a70ef1 0x2a8e27681c70911 0x261a552c5730a31) (w 0xab41088a3f111e 0x2aa612b8230954f 0x1d1a555c57114c1 0x1cea556c729052e))) (q (q (w 0x10f2557c759052e 0xa4417d48bb9176 0x3e42e286329563 0x22c136826f096a) (w 0x8140e0408b84de 0x12d624e849701f3 0x23d22e2c293045d 0x293c2aa4ab390d2)) (q (w 0x293e30388990782 0x64429a88690435 0x22842824ab5899a 0x10642aa48a18a6a) (w 0x21443558534956f 0x2aee2e186569573 0xf0446ec8dd0679 0x2a8e551846c957b)))) (q (q (q (w 0x8ea558c2611561 0x6d424484e714fa 0x2b0627a8562957f 0x155444fc89f0a09) (w 0x2b1613088d09587 0x2b1e33c86350781 0x17e4564c6350785 0x84c10a85869597)) (q (w 0x2ec05b88548427 0x18b42108590959b 0x2b3e0f281868843 0x92c12681bf1291) (w 0x37a4a4c2590582 0x27c2568c041012e 0x27c622984570852 0xc9a569c6230bed))) (q (q (w 0x98428d45af8b5e 0x16be2d7848695ab 0x2a4a4b4c1af12d1 0x96c28d4a93831e) (w 0x6560ca821e95af 0x158a56cc617064d 0x31256dc203040a 0x8ec2c6812f0b6e)) (q (w 0x16c435440c5847e 0x9cc14080fc8b63 0x26ec21f427b84f6 0x2256ec7a70796) (w 0x196256fc1990342 0x15ac28d4ae18ba2 0x8bc2a0851a95c7 0x15dc2a3454184ae)))))))) (q (q (q (q (q (q (q (w 0x223c5184ae5880a 0x2ba62b5856295cf 0x212a575c15101b1 0x2b4c244484b8f46) (w 0x2bb60da84ed047e 0x1e7a577c3dd0a2d 0x167c4b24af187ba 0x215c42c8abe95e7)) (q (w 0x151c26b884a95eb 0xecc2a1484b8a8a 0x2be61ec851a95ef 0x179257dc5771089) (w 0xc945434afd90f2 0x2bfe2f280bd07a2 0x17b2580c3d90a2d 0x15e44b74b038c6a))) (q (q (w 0x8fc2f880da92df 0x2c1e0d7849c960b 0x11b2584c209160a 0x2164428848909fe) (w 0x26240c885e50bd6 0x2b1c2434b0b88b2 0x2c3616384f8958f 0x1d2a493c3e1124d)) (q (w 0x19c42434b0f8532 0x2c3c425874a8ce3 0xf742ee484b8af2 0x2c46104886a961f) (w 0x15842b181470855 0x2c5630383c09627 0x6444a14b178ca6 0x2c6e04c89649633)))) (q (q (q (w 0x11e24cac99512c9 0xf3c1e14b1d875e 0x1552590c0bd163f 0x22e42214b238a56) (w 0x27fc1828336964b 0x22ba593c419143e 0xa8c2a54b298a56 0x2ca62948b289657)) (q (w 0x1e92596cab70f49 0x2322597c79f079a 0x2bc428e48c9832e 0x2cc446855a95e3) (w 0x2236125824f0552 0x1e6a598c3250919 0xe84221484b9096 0xb142b982f29667))) (q (q (w 0x6241194b3584b6 0x2ce60de8250966f 0x148419e8a23156d 0x1ec41e683a109da) (w 0x15f42b9803f0f4e 0x212c3d78ad701da 0x1e7c1f0832504b6 0x5b44714a238f4a)) (q (w 0x96c3d186d51446 0x199c3118aa291c7 0x14842aa86b50d72 0x15cc3d889bb09da) (w 0x2b5c22c84cd0afa 0x238c25483e90f52 0x29da471c84b0f5e 0x6443b38a238522))))) (q (q (q (q (w 0x2a8e236874b0312 0x2cee27685210b69 0x1ec459ec57312f1 0x2a8c33288991676) (w 0x116436987a10f36 0x1ebc25487a9099a 0xf1a59dc2351096 0xc941e68ab71116)) (q (w 0x13b405987a51376 0x10bc2b988e30f62 0x2cfe0a480ec91c7 0x9842be8a6505e5) (w 0x299459687a694cb 0x2cb6284853294cb 0x15525a0c26311bd 0x13342768aa31136))) (q (q (w 0xf3c3d24aa388b2 0x14844c04b438f4e 0x2d1e12d879a968b 0x2d0e3cd857d1685) (w 0x2cee2538b3b0f55 0x1c345a383cb0a3a 0x2cbc3d34b439686 0x2cbe3cd8b430afa)) (q (w 0xb5a4bdc4ed12f5 0x240c12680e90106 0x187430383c50166 0x238c19283370b02) (w 0x2cbc3d186d50742 0x28c1de830304ba 0x212c3d783fb0e5a 0x2cfa16bc3ef0f4e)))) (q (q (q (w 0xcf422280b3007e 0x181c310865b078a 0x14dc35186a90d5a 0x2cbc42587af05ae) (w 0x1e7c19283a104ba 0x97428e87a71676 0x1ec42b9879a85af 0x1ebc16b88e38a42)) (q (w 0x1eba16bc7a51096 0x2792471c84b11c6 0x10f409283f707e2 0x1ec44dd89171666) (w 0x18c432d879b0ae6 0x1a8c35586ad1132 0x1b4c3ce87a10a6a 0xe843d2884b0f5e))) (q (q (w 0x1a9421e49038f4e 0x238c4814b3b8a66 0x128c3cf87a9099a 0x1ebc16b87ab094e) (w 0x97428e8b2f1096 0x238e192833c85af 0x123216bc3e105ad 0x1e6a59fca31112e)) (q (w 0xb5e16b8b438afa 0x13343a58ac50f51 0x21c2562c84b0f5e 0xe84492487182a2) (w 0x2b743528536968f 0x212c3d787b10a42 0x14842768a2495bb 0x1ebc2b987b11376)))))) (q (q (q (q (q (w 0x86a512c42f1096 0x2a8c3d54b498bde 0x148425484a70f52 0x2892551c84b0f5e) (w 0x229429b4a25864a 0x88c4f5821c914b 0x96c55188ee93d7 0x2d2e2908a5e9547)) (q (w 0x2d362b987b11376 0x2d3e26485230a69 0x1ea42518b1d0a39 0x1eac48184c5099a) (w 0x2a8c3cf8047144a 0x96c16b870d165e 0x1ebc290842f1376 0x1e6c2b987b11096))) (q (q (w 0xc9451942d78f4a 0x1e9a512c41f09da 0x18b216bc2d71686 0x141c2994aa38996) (w 0xb041794b2f88d6 0xf6456e4b5182ce 0x2d4e09b824c95bb 0xfec56e82c505e5)) (q (w 0x1e8c36a8b510e5a 0x1e9c12d884b0f5e 0x52416b8ad707b2 0x2d4c215856496ab) (w 0xa5c39683fb15ba 0x212c3d78b5505c2 0x2b5c1ec87a704b6 0x2b763a5814905ae)))) (q (q (q (w 0x2640a883a11329 0x295c14b872d07f6 0x1e7c3d38add0e96 0xf2c1ee83d90e1a) (w 0x212c3d78ad712f2 0x133458c42d785ae 0x1b9c049821c932b 0x2b762d385910b0e)) (q (w 0x1e6a4bec97d0445 0x232453b42d785ae 0x1d9c3a5829114e2 0x22ba16bc79b05ae) (w 0x10f220ac41b082a 0x218c31d48c9962e 0x146a5a9c533162f 0xfc0774b558ae6))) (q (q (w 0x2d6642c848c96af 0x217a5adc57d10bd 0x13b45194b5d8ae6 0x2d743d889bb0a42) (w 0x1ebc5ad87a7079a 0x2cfa5adc3251096 0x2d6c3cd4b3f89da 0x2d7e251851c96b7)) (q (w 0x14844814b6187c2 0x133442f83cd0f62 0x2d843d4884b0f5e 0x240e3d38b5b0f56) (w 0x240e4818b5d0f35 0x1e944818b4310bd 0x133423849038e1a 0x2d6e0e3821a9687))))) (q (q (q (q (w 0x1c3448182650f35 0xdc41f8862c9207 0x14ea5b0c5370a6a 0x14da5b1c3f709a2) (w 0x2d9e1f88b658a4a 0x2da618183ef0779 0x2dae0b180a301d1 0x14944d98b170a6d)) (q (w 0x11ac5258336962f 0x240c46f879e9497 0x14d246fc70d04ca 0x12243398b6d90c6) (w 0x13340da84ed08b2 0x12a425387a90f56 0x212c3d7852111be 0x240c3cf82d70f02))) (q (q (w 0x237c5ae87b091bf 0x14ea46fc70d04ca 0x28c1de490387e2 0x139c50b869a96bb) (w 0x285e24e8497035e 0x8fa46fc8df0f35 0xa7443b4b6f8426 0x2dc6048858a90ef)) (q (w 0x9025b9c5710a2d 0x167c35e4b75911e 0x1aec31a8b1e96ef 0x2f43d389bb122e) (w 0x153416b878111be 0x2c7e42587af0a42 0x2dd60da8b751461 0x188c11f850b0915)))) (q (q (q (w 0x2de6321863f0bf6 0xf125bdcad30915 0xf445bcc32516f2 0x1e7c3d28b7d817a) (w 0xb5c3c081b511be 0x1ebc2be8b4c96ff 0x1ea425485171096 0x17d433386b7132a)) (q (w 0x1e9405e823f0be6 0x1e6c46f884b0f5e 0x1e041048b7f036a 0x98428e4b4d85ae) (w 0x9845aa4b818f36 0xa4435b8a6496ab 0x13b4244874b0cea 0xb5c3c081b50f36))) (q (q (w 0x116442587af0a42 0x2e045bf84a90f52 0x2d343b38b550f62 0x17143964a658f36) (w 0x2dfc1ee8a648b8b 0x23c0a885c494cb 0x16ea2e2c0db01ba 0x11c56285c516da)) (q (w 0x1ebc2b98b0f0f3e 0x29943d588df1096 0x8243b382610a12 0x2d363cd82d70f02) (w 0x1714020821314f5 0xf0c58f86430b3e 0xf3c5a687b11376 0x1b4c3ce87a10f4e))))))) (q (q (q (q (q (q (w 0x1e6c104876704c2 0xb5c3c088df017a 0x1042be8af88083 0x1e04104876704c2) (w 0x1063d2879b05ae 0xf1a5a6c57d1601 0x36c19185b90c0e 0xb5c3c080bd1612)) (q (w 0x1eac5a687a7079e 0x1e9446f879b14ca 0x87c0e4823e96db 0xf1c32185ef0bf6) (w 0x11c2c886190652 0x10436987a116da 0x26ec3d383cf017a 0x15cc3d88b1f0562))) (q (q (w 0x1e6c5328b4d0f4a 0x2db616b878111be 0x3725bfc3cf1595 0x161c53d4b819576) (w 0x24c5bf823f0362 0x26ec58f8b6d0136 0x1e743d085730f62 0x1e0405e80410da6)) (q (w 0x1e6c5a687a705ae 0x2c1a58fc7a511be 0x2c7c58786d5065a 0x8fa583ca650f56) (w 0xf3c0208b071596 0x2f43cd8b4d0f4e 0x237c16b87810f4a 0x104583823e96db)))) (q (q (q (w 0x1e0446f87a5017a 0x6c442a4b0785ae 0x7340c58adc90ab 0x17dc0b4859b10aa) (w 0x2db420d8b070be6 0x11c584809b0126 0x2c7c587879f065a 0x1e845a687a7079e)) (q (w 0x1e6c36a86d30f3a 0x1e9405e8a650f56 0x2c1e16b878111be 0x1e9c4dd80bd16fd) (w 0x14642be87a5154a 0x1e6c583876704c2 0x2c2616b878111be 0x2c1c3b3826115e1))) (q (q (w 0x127c5614af18f36 0x2bc419983a1065a 0x2b14584823f035e 0x1ec44dd87a70a42) (w 0x98428c8aa50afa 0x1ebc36a8b070ece 0x29943d5879b1096 0x237c3d280bd0082)) (q (w 0x270224fc2d70f02 0x141459985530836 0x215c3188657130e 0x3742dc85bf0b86) (w 0x2f402383d10742 0xf0c20c89c09377 0x2f442b8607130e 0x1d9c13085c4958b))))) (q (q (q (q (w 0x2b142dc80db0126 0x29e418385a70b0e 0x1e742e88851067e 0x11c1e883a10f36) (w 0x13344dd814f017a 0x128c3d4884b0f5e 0x29943d584a70f3e 0x1e0402087a5093e)) (q (w 0x237c3d086d305ae 0xfc41fb86108b8b 0x1064561853309d6 0x261c2d389c10a42) (w 0x53c2e285f70d56 0x1e743d083a11376 0xb5c3c080410da6 0x237c3d284a70f3e))) (q (q (w 0x127c25187a9099a 0x212c3d78a650f56 0x162404b81548b8b 0x8fc06d80dd0362) (w 0x2b162fb85bf0b13 0x24c442c8851311 0x161c28d82610ece 0x29e418385a707b2)) (q (w 0x2b142e88851067e 0x104369879d0f42 0x11c16b8781017a 0x1e7c46f87a507a2) (w 0x128c3d484cd094e 0x1ebc53287ab093e 0x17143d3857d1096 0x4944c34ac58f36)))) (q (q (q (w 0x2f42cf85fb01ba 0x11b42838ab495e3 0x146c13087670322 0x2b14578866f07b2) (w 0x11c16b87810082 0x1e7c46f87a507a2 0x128c3d484cd094e 0x1ebc53287ab093e)) (q (w 0x17143d3857d1096 0xcd41e24ac58f36 0xf4416b8781017a 0x1e7c56288df0f4a) (w 0x1eac24f8643094e 0xb1c349433594ca 0x108c17982fb0f62 0x1d9c1e182610522))) (q (q (w 0xcd423881910e96 0x1e0405e87a30daa 0x129c3cf83d105ae 0x1ea426688df0f4a) (w 0x29943d5849f0946 0x1e9c2be884b0f5e 0x19bc321879b0b8a 0x109e32684268dab)) (q (w 0xf0c326c3eb115d 0x11ac54d85070a66 0x1abc36a8335099a 0x1e743d086430cde) (w 0xb5c3c080bd0da6 0x1ea446f87a507a2 0xe7442587af0946 0x127c253879f158a)))))) (q (q (q (q (q (w 0x162219aca650f56 0xcd42cf85fb15e2 0x104369879d0f42 0x11c16b8781017a) (w 0x127c253879f07a2 0x237c3d28a650f56 0x290c06e40418b8a 0x238a16bc14f0836)) (q (w 0x19ac4a043359426 0x162619283c0893f 0xc322e2c0410f59 0xe14032400f801e) (w 0x1f2032c11d0232 0x8721c2c16702ae 0x175c2c846d3812a 0x10fc09985908baf))) (q (q (w 0x3bc09b80ea8dab 0x1e9626288448f3f 0xc2a314c4f70c51 0xdb42c1c5830c1e) (w 0xfcc20b843c8f5b 0xfd41fe8aa28f5f 0x834496858b0a6a 0x86c04a809d0a12)) (q (w 0xfd45b2484b8446 0x284e276848891bf 0x10f222dc45b1531 0x105c21f4a658742) (w 0x24c10f4a9987e6 0x2df2551c191041e 0x1d443ab8ac5836a 0x2482578c7070eba)))) (q (q (q (w 0x80c0c3492189b6 0xf4c06f4b0783fe 0x141c5194b09808e 0xc941e68419158e) (w 0x2b1e01580089467 0x86a39bc73706c1 0x2c7e0b48863165a 0x22924d1c5211345)) (q (w 0x19a44ef4b6587f6 0xcbe24a832e93bf 0x13b449284370aa9 0x1aac31886a31132) (w 0x26c02180de886f 0x28c1ef83bc8087 0x4f609e80c896db 0x13b449c8ac90cf1))) (q (q (w 0x216449c4b7f8832 0x15925c1c4ed0d46 0x1f445982f90276 0xe5c1ca85608277) (w 0x14845c18532970b 0x140c21e4b83899a 0x1aec431865b0a66 0x13fc59d4b878d6a)) (q (w 0x10645c38ab70a02 0x10742ac4b878a42 0x2e2e53d85a71713 0x14625c6c4cd1285) (w 0x282440e4b8f8ad6 0x93415489449723 0x2dfc33a80b30d6e 0x2e325c9c4ed1272))))) (q (q (q (q (w 0x29c224fc4cd093e 0x6bc4464a718526 0x223620c8b9309da 0x2e325c9c13d0499) (w 0x14ea5cac4cd1572 0x5441fd84450d4a 0x225cbc3a107a6 0xec1274b99815e)) (q (w 0x19c42824b9b8072 0x2e7605786808ce3 0x1d5a5cfc3250e31 0x90a5d0c739052e) (w 0x18d4286424396f6 0x2dee42d84868a1b 0x92a5d1c5210aa9 0x211a0a1c24f0286))) (q (q (w 0x2612127c305060e 0x218c29c498588b2 0x28ce2768a32974b 0x226449c89691289) (w 0xf7456b496990b2 0x2ea625488ee974f 0x6b25d5ca330ee5 0x2cca5c9c2831726)) (q (w 0xae41254bad8cb6 0xcb601e832c975f 0x2b0a5c9c2b91725 0x13341fb83f113c6) (w 0x13ac5934bb18a42 0x107431086310a0a 0x14cc59d86a90d56 0xe841e98521099a)))) (q (q (q (w 0x2ece2698544964f 0x174e31885d30a09 0x204244fc89f0ab5 0xddc1d54bb5879a) (w 0x2ee65d5876c976f 0x18e25ddc80906c1 0x2745484bbd808a 0xcda548c21d0436)) (q (w 0xf3c5754bbf8742 0x135c2a24bc1817a 0x2f1650d85469787 0x11bc236809b0f59) (w 0x5a433389891546 0x8240bd823f0be6 0x1c043ed877f0356 0x9e23d6c8270312))) (q (q (w 0x20c02a4bc783be 0x1e7e3cf80ca9793 0x3aa5e5c8790cc9 0x2f36059803f011e) (w 0x286631c8a190679 0x261c5e7c5fb0b65 0x2f4e0c281c297a3 0x191a5eac05f127d)) (q (w 0x2f5e145812100c2 0xcba198c03d0661 0x20041b0432f8076 0x1e8e3d1836097b3) (w 0x2ab25edc75506c1 0xd44ff4aad951e 0x21ce14b887293ff 0x1a9a49fc173127d))))))))) (q (q (q (q (q (q (q (q (w 0x1cd454b46a78502 0x2ac62b98ab0952f 0x2cd2512c52b1449 0xbf42c14b35852e) (w 0x23b647088ec8b07 0x27c250fc38d143d 0xe344e649f19392 0x10861c68420939b)) (q (w 0x2152566c0311599 0xe3420a48558066 0x28461c48a10882b 0x2d424f1c38f13c5) (w 0xbf41274b51852e 0x1b562d286d4849f 0x279209dcb850275 0x29bc2da49e59516))) (q (q (w 0x138c1ae84e48b6b 0x13960d78a6a89c7 0x254a535c5fb0cdd 0xf5c2af4bdd926a) (w 0x9641264bdf880e 0x63c0c5858a97c3 0x15f41ec8ad697c7 0x2f9e02380dc97cb)) (q (w 0x2fa60b3805d0241 0x7c25f5c4bf04e5 0x78c1394bed83ae 0x168607885a083c7) (w 0xef20f1c2bb03c5 0xaec13b437786ee 0x2fc615f827297df 0x2fce2c385d50371)))) (q (q (q (w 0x2912373c09d0dcd 0x24b410e4bf58816 0x8ea5fbc16910c6 0x15c43de4bf9855a) (w 0xe0c2a34bfb8f8e 0x2ffe2b58bfd8a8a 0x30061048a6b12a5 0x20943cb882b08e2)) (q (w 0x26f44104c038efa 0x19a423887770f22 0x14cc35186a910ae 0xd82602cc030a42) (w 0x65c43b4c0789ba 0x7dc1bc83a89813 0x302e15e805f010e 0x1c3a606c28b05ce))) (q (q (w 0x1ed43c18c0f958a 0x60424e87bb0f82 0x30342c082d313f6 0x1402b81db000e) (w 0x247a606c519065a 0xb8c605491f8516 0x1c1458c0d04ce 0x15c48f8c0903b6)) (q (w 0x28cc3e04c0b800a 0x30363de87b50f8e 0x2034407849f1029 0x12746068c119026) (w 0x6240c08199065a 0xae4165807d13f6 0xa2c60586b30d8a 0x1b1648f81db000e))))) (q (q (q (q (w 0x2c1c10381ef0985 0x9e409f869705ba 0x17c1b082bd05a6 0x76c003828b00c6) (w 0x81e19684a083df 0x24ec10342dd897a 0x2f9a4fdc2d30d2f 0x167c3878783017a)) (q (w 0x1ef41d085050d1e 0x1eec1e581490f6a 0xef419684a109ce 0x9e434b8113059e) (w 0xde40378087070a 0xd84206837f13f6 0x11d40c084ad05ba 0x15c0fb81f1098a))) (q (q (w 0x1c002828b0d8a 0x261a362c1ef03b6 0x135460349fb8412 0x301e290891697cf) (w 0x192e0cc84dd0c95 0x1b1614586c513b5 0x218435982b90b01 0x147413285809817)) (q (w 0xf8434b84ad0a2e 0xe841928a189827 0x1ed43c187c1079a 0xfc16e87bd0f76) (w 0x58420680e706c2 0x304c16982bf135e 0x6240c08c0b13fa 0x7bc0fb81f117ce)))) (q (q (q (w 0x28c1f0827304f2 0x76c003828b0d8a 0x226c4ca42dd923e 0x1f042908a310d8b) (w 0x1da43e287c70f7e 0x302e2908a309433 0x12b45b98b4d1431 0x1a5a5a6c2a907b2)) (q (w 0x76c0fb81f10302 0x28c15f826696e7 0xb3c28d81590242 0x101c1ec857105a2) (w 0x6645f381f89827 0x304c5b98b4c83f3 0x7bc0fc8c09123e 0x1c0ed82dd04e6))) (q (q (w 0xec409042dd8516 0x7bc0f84b4d876a 0x2dce14581db04e6 0xd441a584a70661) (w 0xd0424c83309827 0xaf41698a188683 0x26243c94c158552 0x249460bc8210ef2)) (q (w 0x14cc1f78121011e 0x1ae42f788630c62 0x148448b86bd0d6a 0x2f41048aec9833) (w 0x1dd440c878f08b2 0x306660c88170e36 0x2e3410484591795 0x1e343b9880d101e)))))) (q (q (q (q (q (w 0x1eb260cc5211832 0x20b40da8459017a 0x1e6441388150e4a 0x1064276889e8f5b) (w 0x2074409882b113f 0x30660c487ad1832 0x1efc3c18c011329 0x1f14600c7c10ed2)) (q (w 0x244c60c82bf1837 0x244e154833313fa 0x1ef43e3889f0f81 0x244c35982b91822) (w 0xd042508c1517aa 0xe641bc8361097a 0xaa4604891f1826 0x6040c4800503f2))) (q (q (w 0x9e40fb84c516e6 0x9cc0f78b4d000e 0xa2c16e83dd03b6 0x1f043628c068683) (w 0x1ef43b487c70f7e 0x251444d8b188d67 0x1b163be88251056 0x1ace359881d1066)) (q (w 0x21460a489f8552 0x2f5620384509227 0x207244fc89f1821 0x6d43c846c58d8a) (w 0x199c60b81cd171a 0x1af435a85ef0bc2 0x301c5188818982b 0x305e3628521182a)))) (q (q (q (w 0x203c2908c151461 0x23c3d68c171026 0x624199812116da 0x203c0da8b8296db) (w 0x3056409878d101a 0x22642c2841f0ab1 0x14cc18586a30c1e 0x1b1460b8521002e)) (q (w 0x301417e8365182a 0x30643d684b30712 0xfbc206805106c2 0x227c15c8b6d057a) (w 0xfc26282a90666 0xd04489842d17aa 0x2dcc0c481f7169a 0x9e409f81ef03f2))) (q (q (w 0x247c0ed828b04e6 0xf7400380051812 0xb3c60d434185ba 0x302448f8341057e) (w 0x9cc0f781f90552 0x12621a0c1db0516 0x15762538b0f0aba 0xb4c167816104cd)) (q (w 0x7e41548a188d8b 0x7dc2ae834105ce 0x9cc0f78b730302 0x302448f81db0516) (w 0x300460147ad85ba 0x247c17387ad059e 0x7e426281890552 0x44c1de83031812))))) (q (q (q (q (w 0x7dc2ae8341022e 0x9cc5b9818103de 0x76c16e83dd04f2 0x113c35947ad8516) (w 0x1b141a1842d1822 0x1eb428d851705c6 0xd0408b8113077a 0x6040fb84c50aba)) (q (w 0x4fc0fc8b730312 0x9cc13c82a903de 0xa2c48f82dd07ba 0xb7660481db000e) (w 0xd0641184cd105d 0x1e544088ac50e41 0x7bc4ed455d8fd2 0xa2c4ed41ef8516))) (q (q (w 0x23c1f781208d67 0x5a443189890a66 0x1c8405e84248d8b 0x48431980a307ee) (w 0x1ffc3eb83ef07d6 0x22442a44258262 0x19a44c48951002e 0x14cc35786a90bde)) (q (w 0x16ac2ca864f084a 0x15642ab813109d6 0x17cc35a869b0d3a 0x1e540b385210d8a) (w 0x2fc415c82bd1062 0x1ffc37c877b0f86 0x131415488230fae 0x302416e86b303ee)))) (q (q (q (w 0x1c0ed81ef03f2 0xb7448f882f0516 0x7e612d8bae83df 0x1aa4285866908d9) (w 0x10962f380d885bb 0x253a2d5c6b50aad 0x17ac42188510d52 0x20840c887788bcf)) (q (w 0x26f460587988c9f 0x362359c89910ae 0x23bc19646c5825e 0x1d5c51987508f5b) (w 0x6444998b18913f 0x2c64429884e9227 0x2e14404491f8322 0x1fc405e8716929f))) (q (q (w 0xe5c1c984969433 0x85405a823e969b 0x8b6130822c96db 0x213a5b9c93308d9) (w 0x125c3fe4b858bde 0x2f56044823e975f 0x14843d189f31011 0xe541ad83970a4e)) (q (w 0x2f943dc47a386be 0x238418a805293e7 0x1c41c883dd0692 0x6440e64bf18726) (w 0x300e10489129803 0x21e2602c26105e5 0x1f7a605c52d0416 0xf841ee8717158a))))))) (q (q (q (q (q (q (w 0x30560b889c89823 0x182a60bc1af0941 0x29c2305c197033a 0xa0c2a24a71815a) (w 0x306e5f18b609833 0x9025fcc21117f1 0x2b41434c1d836a 0x1242d18590850f)) (q (w 0x168e144822e8093 0x14a12ac255045d 0x1e2a60fc3490042 0xf9c60a4c2197ca) (w 0x308e2518b4c982b 0x2722610c2091841 0x11c06e814907b2 0x1ee460a871707a2))) (q (q (w 0xfc25488e09393 0x2644c480d70ff2 0x11540a4816b0e6e 0x17044e487df07c6) (w 0x2f42f985f902d2 0x30844f9878b130e 0xe541ad8c150e2e 0x1fc43dc835f0722)) (q (w 0x2c3c4a287fc872b 0x8244c385f50d6e 0x20145c985c491c3 0x25163f88c07147e) (w 0x23843c58ba70f71 0x1fc41ca87f5129e 0xbec14b873691c3 0x2ccc0a481510eaa)))) (q (q (q (w 0x96c4a286bb0cb6 0x10643dc835f06b6 0x23843ef83cf019a 0x253c3f883950fea) (w 0x18bc04d8854928b 0x17044c48aa31802 0x17dc2fc81690b36 0x1e2c10489870be6)) (q (w 0x1ff461187f9128a 0x23843ef8a33008e 0x253c3e68387079e 0xe561ca87f50fe2) (w 0xe5438b89790f71 0x17e60c281c0872b 0x1f7c22c89670ff1 0x238605e8ac515da))) (q (q (w 0x1ff425085f904f5 0xab42e287f111c2 0xe5c56b878b0412 0x1ee41c9807b00f2) (w 0x1ee1ca82a9129e 0x22d611f88b50399 0x33403c80c90499 0x1ee412d83950552)) (q (w 0x64460b88b4872b 0x30443fe8c230ff2 0xe4c1cb87f1017a 0x1f7a470c78b0412) (w 0xe54470804707ba 0x25e438b407b80f6 0x288a03dc7b900f6 0x60452343958c16))))) (q (q (q (q (w 0x1dc41ca875491c3 0x5dc17d439580f6 0x2a9c2e2827d12ea 0x1c43fa894f0fe2) (w 0x1ec3b8826100f2 0x25e438b83950f16 0x1ec3b8826115f2 0x1ee305822c80f3)) (q (w 0x1ee20bbc2630a35 0xa4403d407980f2 0x98c44e407b8eaa 0x1ec3dc43958152) (w 0x182e2bc87b880f7 0xb7410d475580f2 0x64426685e71096 0x20143e686e3070e))) (q (q (w 0xd6c1af87370eaa 0x1fc216ec07b0ee2 0x1ff4276889d956e 0x148416e87f91846) (w 0xfec4e286a31132 0xd7c39b857d0fea 0x1ee42b9880906b6 0xb763aa880500f2)) (q (w 0x181c3ef83cd0785 0x25043fe86a3094e 0xd6e20c84cd093e 0x12a43fe8a330fbd) (w 0x6441ad435f9846 0x1474059835f0ff2 0x1e42be87f516d6 0x1ee403d877105ba)))) (q (q (q (w 0x182c402435b84ba 0xd6e03c835b0c17 0x20244a2c5730f71 0xf8403c835b129f) (w 0x25164a2807886b7 0x1e44e4c57d0f71 0x1d545c3880493e7 0x1c5c4a28809079e)) (q (w 0x27243fa475586b6 0x1d5603c8755128b 0x2eba4a2c94500f1 0x143c5f887df1466) (w 0xd6c03c8393072e 0x2ec54e49c9928a 0x1b8c1c3859f0b4e 0x279254ec047079e))) (q (q (w 0x1a3c35e8443024e 0x13ac3088a9d0cbe 0xfc41fb84cd1586 0x15e43fc88050f46) (w 0x28cc3fe87b91846 0x1f3437183870742 0x1c5c1e7875500f2 0xe1e4a2841906b6)) (q (w 0xe441af8c1f11ed 0x1c6217839300e2 0x1444253888d0ff9 0x1f7c03887f917e2) (w 0xf3c03c89c9070e 0x1fc41ad8717128a 0x2272038c079129e 0x14844f987f51132)))))) (q (q (q (q (q (w 0x1ee42b9880909da 0x58c178435b80f2 0x286416e826506bf 0xaa43dc80710f16) (w 0x24942688a1e870f 0x1adc52f84171422 0x8fc57685f508be 0x1f3437182b1070e)) (q (w 0x6d44f987f50412 0x2a7c2e282810a42 0x1c43c585731012 0xb7403c807b0ee2) (w 0xd6e1ad86830f72 0xd6c1c3cae71379 0x1ee42b988090a42 0x1e2c03d877100f2))) (q (q (w 0x2dac38b435b80e2 0xe4605987f1017a 0x1ff41c98397182d 0x23c4c4439386b6) (w 0x1c5c0b4816301de 0x8fc01f80470be6 0xb741c88393116a 0x143c288878b0412)) (q (w 0x1ec3b8819100f2 0x129c3ef8c230ff2 0xd6c3fe8071169a 0x1c603c860b0f72) (w 0x6e203cc0a104a9 0x1b9c111407b8bae 0x95608080fc8143 0x2c4216ec25906bd)))) (q (q (q (w 0x6d44f7435b8bde 0xe4612f897686bf 0x14ea1c9c855047d 0x20021cbc4d107fa) (w 0x5f411f407180e2 0x182e22c846a8baf 0x1b8e049809b107d 0x2efa373c619064d)) (q (w 0x1d561818717864a 0x152a03cc2a100f1 0x15dc28d42a1851a 0x15e460c477187ce) (w 0x1e8e20c8aca8f17 0x1ee6207840b0e6d 0x1ee43a1840d1501 0x10fc1b384428f9b))) (q (q (w 0x1f7e2c088bc86cf 0x2c22f4c5e90435 0x102c5ec47f18006 0x1fe618183bc8feb) (w 0xd823fec07106c1 0x12021b0c071139e 0xef218ec1a1063a 0xc7218dc0ab0636)) (q (w 0xa4090431d89ba 0x120603181f113ae 0x2eea400c0ff0231 0x20165fe854509ae) (w 0x1f20acc07102b1 0x1c415e407d80e2 0x2026038886e857b 0x572349c0710d25))))) (q (q (q (q (w 0x1c4459415d80e2 0xb4e03882d290df 0x1a9a160c0710581 0x1c44a446a780e2) (w 0xe160388384911b 0x7ba44ec07116a1 0x1c443241ef80e2 0x22ce0388be690cb)) (q (w 0x1ff2038c0711239 0x22cc23d48b58632 0xef4239854291ef 0x25162098b32923b) (w 0x1ff2455c2a31155 0xedc23c49498816 0x1f9c1e8880e876f 0x1ef412d878e929f))) (q (q (w 0x275e2058a509393 0x7024f9c1811159 0x15c440e4a198302 0x25b44194a818ad6) (w 0xc0c19f496d9502 0x15f42b9881e9503 0x2b2e0478b68953b 0x146a54eca9d17f5)) (q (w 0x227452b4ae787ba 0x2d360ac89f0913b 0x1d7c26f84d717b1 0x2ebe18a83bc96a3) (w 0x2efe26e84d517b1 0x86a5f3c1bd148d 0x103418d4bf18bce 0x2fee2b7890a8637)))) (q (q (q (w 0x304620584d90a85 0x1ff260acb4f1835 0x134c3fe4c1789be 0x243260dcc11108a) (w 0x3fa60fc40307ae 0x3086090811b0502 0x2eea1bbc37708ad 0x6244274c238816)) (q (w 0x309e26b87fc984b 0x1282614c0710a95 0x5840774c2b89e6 0x30b6028807c82c3) (w 0x3ba0b0c05102c1 0x1bc0bc4c2f8096 0x30c61ec88bc82f3 0x1272619c8610e1d))) (q (q (w 0x2efc23f4c35837a 0x30e62018bd8986f 0x292a5aec40f16b9 0x128c24e4a4b8742) (w 0x30f614685449877 0x3ba55cc4cd1571 0x1440764c3f80a2 0x5b40ad807c9883)) (q (w 0x310e0d0847e82b7 0x6f41254c45863e 0x264429a4c4791b6 0x312626a847e9323) (w 0x1d3203dc03300f5 0x103c59544db89b6 0x1d8414b87429657 0x31362068a489897)))))))) (q (q (q (q (q (q (q (w 0x2d92045ca8d0115 0xf843e14a8d8a42 0x29605288da96cb 0x28b2050c0a10435) (w 0x2f8c0504a2d8716 0x313e09783c28143 0x94413981fd0385 0x200409f81188387)) (q (w 0x9440c2827298a3 0x30b601b8c2c84a3 0xb2c12481fd04e5 0x70e12881c28597) (w 0x2f4a061c5b70185 0x9cc125825183fa 0x2f4e1f087408b6f 0x117c27785970b55))) (q (q (w 0x141c2a7848889df 0x16ae51987e88a9f 0x4e609c817905b5 0x268a0bcc4191695) (w 0x20c03e4b4b90c6 0xb2e07580e90596 0xfec29084191149 0xd9c41a88ae914b)) (q (w 0x31561fd8bf698a7 0x286050820f0da5 0xaa425084e70ab5 0x1cfc51987328da7) (w 0x25a6276896898af 0x1ff262cc28d0e8d 0xdfc34b824717d6 0x2d74494854b0596)))) (q (q (q (w 0x229c25380a3081e 0x91e147825d1736 0x130a165cc0d0f75 0x13f42058a510d32) (w 0x1d3414685cd0a96 0x25a43328943098a 0x297a494c7c10322 0x14b4105896994ce)) (q (w 0x1efc22c89290f36 0x1da43e082cb0952 0x1eec20c825d0a3a 0x3f2494cb650f86) (w 0x1a644e98279059a 0xa342a5840b14a2 0x135c5284a678e9a 0x316e3a68b5d89be))) (q (q (w 0x2caa123c24714ce 0x314a533c74d16ba 0xf0c0a486070ca6 0x1f4053804b01de) (w 0x31c0df81bd1196 0x1edc126824b0166 0xf3436c86d70f66 0x97428e84a70f6a)) (q (w 0x28fc2aa82a909d6 0x2d76296841914b6 0x2994629c1071665 0x1aec2f7865b0442) (w 0x299c3978b5d0d7a 0xf34123879b0416 0x129c3df87b50322 0x1eec20c892916be))))) (q (q (q (q (w 0x1f0c12e8b650a3a 0x160443042478ed2 0x152123c7c3048e 0x4e403780ef068e) (w 0x6040a1824b05b6 0x8c41de802b0012 0x28ec05485410b46 0x91c03c825d1736)) (q (w 0x146c2c087c316ca 0x1e63e1825d16ca 0x4e6284850716e5 0x236a03cc0790f79) (w 0x224c3294143814e 0x12242838a5e848f 0x1f1a16dc8591132 0x22645ee407980f2))) (q (q (w 0x11d42a2454190ae 0x125c0c080f888eb 0x9c19040f9893a 0x6061d089e4804f) (w 0x26122d1c2630b45 0x6d45fc4893836a 0x24e60da89389253 0x13b42fa86b70ab5)) (q (w 0x129c5a04985937a 0x6d42a78a309477 0x17d435b85f70c46 0x153c44b883c8a9f) (w 0x254a41ec4ed1462 0x153e2a7883d0a12 0x278a41ec13f01f9 0x225e2ad85590a56)))) (q (q (q (w 0x2d064f18b290aad 0xb6a2a7c54f1309 0x134c51e42db89da 0x128c07c8985946a) (w 0x2dce25488cc96bb 0x9e2595c0711655 0x152a41ec273107a 0x168a5eec949182e)) (q (w 0x288434b45a38152 0x81e51082068d2f 0x9cc18d81df0ff9 0xc6e0f7828b0012) (w 0x81a62ec28d0e99 0x1a6c2ad81af09ce 0x20f2103c8571132 0x1a66205874d0d32))) (q (q (w 0x11c262fcc5d081e 0xef42a58303098a 0x81c3328c5d18be 0x31860c8854f0f82) (w 0xc4c466853d0779 0x22f42518b5d065a 0x2d763c1854f0f82 0x1e6c51f835b0d79)) (q (w 0x2d945ae87bf18c2 0x1eec20c87c30f06 0x136c23c4b5d80f2 0x153e2a787c10946) (w 0x179410385410f81 0xed42a787bf1312 0x1f0c3c18b5d011e 0x81e03c87bb0832)))))) (q (q (q (q (q (w 0x216443c85511271 0x248c58c454188b2 0x15043328c5d18be 0x153e156879b0412) (w 0x248e20c83cd14c9 0x152c1bf8beb14a1 0xaa462f83bd18ba 0x2d763c182ad0f36)) (q (w 0x303425484db1199 0x1eec3e0854f0f7e 0x24ec0c286968a9f 0x153c62e82730a96) (w 0x2d7405383b31196 0x81c15482ad0f36 0x1f0c03c878316ca 0x8bc14f874c830b))) (q (q (w 0x6143b480a904c6 0x223c4de41858f86 0x259c6064207980e 0x212c397454f8b02) (w 0x1d342f286a30636 0x1ecc3db81910a82 0x1f1410486d90dae 0x1506156879b0552)) (q (w 0x81c2a0854f0f7d 0x1e43c187c10f76 0x6143e18b650f8a 0x8c442e874c840f) (w 0x150613180a90db2 0x81e3e182070ed2 0x1efa2a7c5e51621 0x82429087df156a)))) (q (q (q (w 0x267413187690f8a 0x254203cc0790f06 0x133429986978cd6 0x61403c82068fbf) (w 0x11ba03ccb650f86 0x1ef20c2c5f30cce 0xe342ad407980f2 0x28cc3c34207871e)) (q (w 0x315c39c484b8f1a 0x223e241833090bb 0x11c249dc0790f8d 0x152a4cec36b06e2) (w 0x77c0f94b5d89be 0x84c5424b6589ae 0x222e4458934981b 0x22645fc84e50aad))) (q (q (w 0xc0424344e590ae 0x31c6164c5785fe 0xf940ae80e901de 0x6740cb88da87cb) (w 0x31861ce89cc98bb 0x11aa631c0f5108d 0x122a632c2fd0602 0x6744cf483b9076)) (q (w 0x31a6562877298cf 0x2912635c25d0a35 0x13645ed4a4589be 0x2f6e1f185dc89b3) (w 0x872522c4d71489 0xa2462c420f841e 0x7f60fe85f898b3 0x2482013c381004d))))) (q (q (q (q (w 0xa4c4ba43818532 0x17e601a8a2c8527 0xdda490c28d16c9 0x7bc5eb43778806) (w 0x116e180845a945b 0x2c5a16bc0bb05ad 0x81c5a04b1787e2 0xb5e1e782d6840f)) (q (w 0x1c9a277c52909dd 0x8f25a0c28f051a 0x215c0968129126a 0x14b453a49359132) (w 0xcc245479d8f3a 0x19ac29b4035806a 0x9ba335c45908de 0x2f3c4a94a758bfe))) (q (q (w 0x8140e24b6588b2 0x7960f28acf0986 0x692567c1370191 0x1a020d2c479063e) (w 0x15dc28b4bcf8156 0x30be0538c2e97af 0x46a3fcc08f0ff1 0x1bbc4de4c6d804e)) (q (w 0x163406146ef9622 0xc7c05383bc8187 0x31be0538bae8b1b 0x39a638c58d11b5) (w 0xfac1e04c738196 0xf4c1e8880a98eb 0x110c570833c98ef 0x31ee01383bc98f3)))) (q (q (q (w 0x2ac3454c7d8242 0x3206055812098ff 0x24aa641c0bd1025 0x24c4f54c858132) (w 0x117c24349eb97c6 0x128c07c88ac990f 0x1e3c56288189913 0x1f82645c7e31016)) (q (w 0x31dc3f18c77079e 0x3236057868a98ef 0x323e4098a330fd5 0x236a648c9871021) (w 0x15dc60d4c93815e 0x2c8431e8b329837 0x2644be463d8832 0x1cac562873e92fb))) (q (q (w 0x6444274c958e72 0xede1db8542992f 0x1e8c4c3888b1641 0x2c8625488d29117) (w 0x2752577c4a915dd 0x234a4eac9a30132 0xd240428053003e 0x1982029c313069a)) (q (w 0x32663ae834d83de 0x14e1ee84a900a5 0x222a64dc6430781 0x25242a3488b8832) (w 0x2f41e7888a993b 0x327e301826c9117 0x30dc0d0819911b5 0x2042650c75f186f))))))) (q (q (q (q (q (q (w 0x2f0c3fa4ca3817a 0xf3c4484ca58a8e 0x324642b8c909123 0x8ec11e81b71315) (w 0x329e0018680836f 0x200a654c1ef0e91 0x22ba537ca6f0a42 0x7d2655c7cf0dd2)) (q (w 0x1d7a0fac4bd0982 0x2f42124bbf977e 0x32ae3f78caa995b 0x13e2362c1250d89) (w 0x1ff2100c4c10402 0xe9c22b4caf897a 0x137c2a14cb187c6 0x2b4c51444098812))) (q (q (w 0x99c28d4a2992a6 0x1e02569c57107c6 0xd22659c2090416 0x22cc23f4cb58662) (w 0x7a402f807c996f 0x32b6656884c83d3 0x27ea65cc57115f1 0x14945b04cbb90ae)) (q (w 0x2e143574cbd8c5a 0x10343fe4b858312 0x8fc285848e997f 0x190c31f85fb0c46) (w 0x2dc604b8b70891f 0x330604c8bc11021 0x23d4434c86910cd 0x33162668b969987)))) (q (q (q (w 0x1a8a663c0991099 0x132423181d10976 0x22bc2c38527169e 0x22542a141d18b4e) (w 0x1096212884c88c7 0x12ee3208cc50ca1 0x1a2a664c4d508f5 0xf3c2124ccb83de)) (q (w 0x25cc2294ccd817a 0x22cc4514ccf8236 0x81e1ce82069147 0x1f1234ec1310d39) (w 0xe9c5ef4cd18572 0x2412b8b9a97bf 0x12fc0f34cd391b6 0x335616a8245030e))) (q (q (w 0x1d323cfc79f01d5 0x1eea66bc75f0af2 0x2ce266cc1511122 0x2f43c181bd0da6) (w 0x2ac1e188cb0166 0x1b4e35e8643077a 0x189c44b836b067d 0x150c3e2436b8d7a)) (q (w 0x28d427384bd1746 0x9342898515092e 0x34c3c1836b0552 0x1ecc1e180b3017a) (w 0x1af4321854d0dae 0x53c49183ef0742 0x106432f83cf1666 0x1b4a1b5ca330f82))))) (q (q (q (q (w 0x34c1b5833f0606 0x1f040a8872f0786 0xe845198b3307de 0x189c3da832d1246) (w 0xf3c20c865f0c86 0xdae594855481a7 0x215c27681b510e9 0x65c3a646d390b2)) (q (w 0x1a5244bc0291196 0x30a43cd87c5099a 0x1da404783b3107a 0x336e2938ab49673) (w 0x82c1d98c290f8a 0x60c59c81ef0f36 0x6243df81a70356 0x2ce644b87690052))) (q (q (w 0xa446581990e99 0x1eea59ccb3919bb 0x134c5284cdf9466 0x338e27f893899c3) (w 0x27b2672cbc10f75 0x2b8a4f6c3cf0832 0x1aa45a24ce787c2 0x88c15188430f8a)) (q (w 0x33a63b4808f0162 0x26042f389df0d51 0x2bda2f3c521099a 0x4e429a4af78ad6) (w 0x88c42184cd0d52 0x1da404781890f8a 0x69c0f687c715ee 0x2bde59c889708ce)))) (q (q (q (w 0x24ec57d85e70f89 0x7b457b854d19d2 0x23c0c48467034e 0x2ce444b87690052) (w 0x7b466e87be83db 0x15ac03c8a1a83db 0x7b60f687c280f3 0x42c297801318c5)) (q (w 0x54404c88790222 0x1e0c3e188610e1e 0x1674428893908de 0x17942f685eb10b2) (w 0x244c273821b099e 0x6643df84c308b2 0x1b5c3db87b302f6 0xfbc42287bd0312))) (q (q (w 0x12cc2a1840f0e5e 0x1da4146879b0416 0x7ac4fb87c1053e 0x3d42c145e78a8a) (w 0x5444b2810b15ef 0x1e0c0d988610e1e 0x116436b89390912 0x1e0c04c8c3295f7)) (q (w 0x130c273893915f6 0x1674428846f0f86 0x17b42f588590b82 0x86c267800b0bca) (w 0x119c22c89130356 0xfbc42287bd0312 0x1e6c105840f0e5e 0x1f0414f8769051a)))))) (q (q (q (q (q (w 0x179c2a281eb13ee 0x1f1c2a1840b14a2 0x7ac56f87be83d7 0x1cba0f5c74d0db2) (w 0x150a2cec099081e 0xc3c3fe45e789b6 0xe140eb8bee95f7 0x77c0fb4b398516)) (q (w 0x21bc02e8c5097df 0xaf45f5405d857e 0x13a62748c8697d7 0xabc137812d0ab1) (w 0x7bc0308008825b 0x180c2fd890e9867 0x15f461846038422 0x30c620c83c6921f))) (q (q (w 0x158a628c1ef0e0d 0x14ca631c2730402 0x3072265c5230996 0x267c3a6452394fa) (w 0x2cb455f4a7d8312 0x19a442b88590d52 0x11642668b8d0cca 0x16c62d88538965b)) (q (w 0x15dc202891d0a2d 0x30761238890923b 0x321e3dd8aa70f05 0x2c62546c1511519) (w 0xe4a5bdc45916f6 0x7321c9c2110cfe 0x1784475823f179a 0x2f3610485ef0bf6)))) (q (q (q (w 0x19ea66ec3af1179 0x2645e04ce9979a 0x1ac63588ab699d7 0x33b6055831f0779) (w 0x33be26e84d514a1 0x1da43c186ef0f7d 0x27de26289f699e3 0x1274513c5e1144d)) (q (w 0xb2c3dd832d01a6 0x1c3c02387bd0f8e 0xef2069c7b51276 0x234c26981ed13ae) (w 0x2612679c313119a 0xb2c069832d0312 0x34e4828cf317ae 0x34c25184a90595))) (q (q (w 0x33840f5846281a7 0x34c2a6856b1822 0x10142bb85e681a7 0x142c4c840d381a6) (w 0x1cba09ccbf10272 0x82c04c879b051e 0x2b720f5c21b0446 0x15dc4bf428f802a)) (q (w 0x118e1eb883115ca 0x1ff403783a311f1 0x10141eb84bf03ce 0xd2c24a833083cf) (w 0xe8c47c808306a2 0x279a24ac37d121a 0x112c0ba8be70106 0x15844f8814705b2))))) (q (q (q (q (w 0x10142b68adb0ac6 0xed400383d715c6 0x12543fe84d3097a 0x10142b68845030e) (w 0x2b8c0f388db07ae 0xa7c14482270452 0x15b44228547118e 0x2a405680af08c6)) (q (w 0x309a041c40507ae 0x1d340bac56d0812 0xd820f3c56d108a 0xba617482df183e) (w 0xba40f343619972 0x10142b688450a8e 0x15b44e7884485d3 0xd2c31483308813))) (q (q (w 0x2c4001801d0276 0xdf448683a302e6 0x2fec202856d07ae 0xb843f889f08277) (w 0x4ec3fe8409058e 0xf5c0f38bfb05d2 0x4ee202856d0a8e 0xe9c462886f0ac5)) (q (w 0x5c4202856d08ae 0xb7c2b141e787ae 0x307c3fe84bd03ce 0x15b4422854702e2) (w 0x1b2416941e7880a 0xba622b83a7139e 0x2b8c4e786fb05a5 0x15b417480e502de)))) (q (q (q (w 0x1244169856281cb 0xd2c1a8803d0662 0x24341d1816f01c6 0xa9407287fd06fa) (w 0x5d409d80a303ce 0xf5c2b688450a8e 0x20c3e380e5880a 0x5be2bb88308277)) (q (w 0x15ec2a382990ec5 0x101404180e50276 0x1ff426b87628107 0x20c20283bd061e) (w 0x5bc42240e587ae 0xb545a640e581ca 0x2209dc8491736 0x8c45cd83e511c2))) (q (q (w 0x5be1eb83bd062a 0x61c1128ae30f85 0xb6403a82030012 0xf5c20283bd062a) (w 0x89466a41e78512 0x79c16a8cd302de 0x151c18a88c70512 0x10a42b184bf02ea)) (q (w 0x1ff442284bd0ac2 0x10141eb83bd061e 0x247c330416f8ada 0xf436686f31856) (w 0x17145a68245000e 0x212416782d50276 0x69c583815c8277 0x2414569834701ce)))))))))) (q (q (q (q (w 0xf5c20283bd0626 0xc5446a875f000e 0x69e1eb8405077a 0xb1c17086fb13e1) (w 0x4ec06581a706c2 0x15842b1842902de 0x151c2628175097a 0x1ff4072856d108a)) (q (w 0xef41898315061e 0x20e1eb84050106 0x1c82072c0bd1909 0x1d0440880e5187e) (w 0x1bec3ca886f17be 0xb8416f8cb90ef6 0x31ca09dc2a907ae 0x2044072872100a2))) (q (q (w 0x21bc3498bdf0e82 0xf5c3bd86fb0f2a 0x5be16482c70552 0x5d638f86ef0e39) (w 0x39640680e50e79 0x2c444078cbb0bc9 0x39607281a78dde 0x5d20f3c40712bd)) (q (w 0x133448940e581ca 0x1e443c9879702eb 0x17ca072ccb301ca 0x8444a983ef174a) (w 0x1de44f88527099a 0x1b343be87770eca 0x2cf417181e701ca 0x5bc65c8bdb14c2)))) (q (q (w 0xb1c16485c50276 0xaa41eb8575057e 0xaa467887c081cb 0x1f0c2b88bdb01ca) (w 0x1f0a09dc08301ca 0x20c09d80e51556 0x5ac14082f681cb 0x15d426085628277)) (q (w 0x1594214827a82df 0x307c5ec816f0aea 0x215c500416f8aea 0x264414821d0bca) (w 0x1a4c39086291946 0x4ec3a0816f02e2 0x82437d857501ca 0x9dc77b0f2a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038969383678879673139204),(7,1459221259950268425),(18,136350516134029),(19,125357748953229),(26,196819494387719),(32,16711630906),(33,84628054328772927114387461),(36,23576709948753066646880260),(41,1121522214787137688),(42,109960827576452),(43,109961364447364),(46,5172492351519484697925179998781573),(50,465517444485211665817465389188),(52,222656339361798),(56,16980484269),(60,9482766001496665882777),(61,3763487101497114902558),(62,95668115996806),(65,139103322054782),(69,3501383072076922303766703468608220092350824471),(70,15237235799160585879571),(79,163418362088262686699541282820),(80,14648101939498054819846),(82,1116992224263086229),(97,1338772741642229448518014897012740),(98,421964425521693604898524719820097372340228),(100,10604445847),(101,12215107735),(105,1139547610292093120),(114,631417429529348668317337026686),(124,1044962120432009381),(147,1720444884831445023),(150,115464000900499602628034591),(154,130869688240410236721250326),(156,563009333827641380),(157,42374172960359672385216233435233943678),(158,10403119255),(161,136350314733717),(169,2877840710780946939910),(170,3542126161067124162566),(172,1013405584475791494),(173,869290396399902854),(174,1013405584475758726),(176,65289410679056260041703569),(178,88521223381088),(180,3416373),(186,563006585048571954),(187,1153058408301502617),(188,14093884498193163231319),(192,61147063939550162173243007185509924870),(194,1400675016026652708),(202,11363649242107861958661),(205,15369412773),(209,1711436586065559629),(210,71335183677936604798034082),(211,8485957171557310046233),(214,869298094726373530),(219,6287802016356599351716692508221444),(220,1324114369164140578),(224,100067236438178),(225,8486358061202238005398),(226,126456052433063),(232,170159462171021280271744397165655717101572),(241,1058452027922145455),(242,71335294362908495644491939),(244,4787228079226556272424648780783750),(245,93096623027622779346518041),(246,12886253717),(247,102815948365981),(250,1076489515168989324),(252,1121502422638190758),(254,12215214247),(256,16040902827),(259,7748194932568736231205832589819910),(263,169328347611155),(265,14499438109751106387972),(267,1878068121601269795),(278,1121502422705283236),(289,255045269358192318780159606806),(291,1589822351414583318),(295,2150185509078721673959301611405318),(296,15436439719),(298,10604470301),(317,869299194237894814),(323,102816485245085),(327,51176860029092450755081930165832556550),(329,106115221594269),(336,1139540462862295213),(341,14610172621787475927046),(345,2877975834164675723270),(350,869299743993495686),(352,869299743725060230),(353,1720506462113882234),(357,1144040764223324352),(363,436896994691325960),(365,1860056472005361702),(366,7121298999747462537369),(389,1459208065542299652),(390,1459221259950268420),(397,7969849226587675009158),(398,1044961021390069893),(403,179226167279687),(404,179227241021511),(405,179227241136199),(406,1638599),(407,128106528039079),(408,1884359),(410,84930839253571485024460808),(416,138555109965933),(422,8486344542155005001830),(428,14942340130748496445506),(429,238051045859381),(431,1612358492500041783),(435,12986944728738331992096),(437,7748194938613844967148390875119622),(442,130567973429475023482552332),(443,9445746394416463216788),(446,140754468577477),(448,1148557008569901229),(450,869290396399935622),(451,4686022490505775341621),(456,106115490029721),(457,6287740115727599337900336149053444),(458,1121522213444591750),(459,208915598516253),(468,123159329734856),(469,114912656949392),(470,123159329734800),(475,9445872506202958373081),(502,15385134048311526514714),(511,262472305979671133941301526556),(522,32040113316027771239546886),(528,119687567279481713177673734),(530,26598397412078324008796180),(531,14462814860124271362078),(533,15034212510),(534,17047478430),(539,115154870340786686196981849),(557,250093812170447533423001124868),(562,14647192232167689969698),(570,9445872504553489268901),(576,61964385010237664757260421),(583,103669447779559916049842198),(591,572025879065829412),(602,1044962120432009378),(604,33550126658197166141521924),(605,564561110182453760571430117401),(613,1711436585059000412),(620,1139541013557977260),(621,139104127590592),(625,138554371768492),(626,1022608598670229541839668994103),(628,196819762864198),(631,572015983460859954),(632,1765480330611736678),(636,131407344877742),(637,139654017663150),(638,139654017630382),(646,188574432247858),(655,9445854489603344892057),(657,93701196901648254106001430),(672,136902084042905),(679,226506173767733),(686,1117002670965719143),(687,77077323026176458423263392),(705,22972247214591635689095172),(706,14352044320389790793794),(707,14499438098204019703812),(708,12618036868861905264713),(709,14647012050793696116740),(710,1031445275443667077),(711,14794766178158820032578),(712,217708537036806),(713,2150187987981889525463080228667396),(714,224855362617350),(715,229256362475570),(716,11400650846886330859556),(717,3481897),(718,9335047902371355238421),(719,3547417),(720,15237708729900702588978),(721,1139547607473234073),(722,1585320401054588960),(723,215509513781254),(724,15384809751750262292499),(725,9150485850311313072215),(726,128452353245149422426816524),(727,7261375016049396599701195827953670),(728,4612235516962132426802),(729,237502699683890),(730,115457101795691439982034950),(731,8486358061202238013623),(734,10367507069171057033241),(736,3514649),(737,3449113),(738,1523770),(740,3416349),(742,846779546565206189),(743,3547421),(744,3481929),(745,15680772903029833564240),(747,11437229051169701388310),(750,1153058409308422345),(752,3547433),(756,4686035995256739479588),(759,3547445),(760,2547993),(762,3449143),(764,56079925436446),(765,3547447),(766,3383611),(767,3416379),(769,130872271239493598526791735),(771,3383639),(773,1603340847884836932),(774,3219781),(776,14499618272979467206722),(777,3252549),(780,3252551),(784,3449161),(785,3481959),(786,3514697),(788,1153061707843117231),(789,13355991172),(790,14610298737421724516418),(791,84628386437721347741392904),(792,3481969),(793,15053020595190753755202),(794,3514711),(795,15705145479),(796,1333122118241779720),(798,314466089676631054858192158745),(800,109962035494984),(803,139648849444990),(805,125907840114851),(806,262472003748162185988296392710),(807,1035953270701211685),(808,125355198283876),(813,3514721),(814,89070911914012),(816,126454709911654),(817,1396207697397170198),(819,3416421),(820,3449189),(821,37783433332437439971098660),(824,4058770141607283523654),(826,3449191),(827,10872717398),(830,100066430844982),(831,1396148323769114649),(832,89070643478552),(836,138549337817212),(837,123156175028320),(840,563017030208028722),(841,1013416030708703366),(842,4612172439626294001684),(843,1715930838434611253),(844,9335047902380416262300),(845,1396149973036736550),(846,11437409201753074081823),(847,871613154393576503571420618821),(848,1026906480504512540),(850,3121505),(851,58337570662409229239976070),(856,11400659861782771015767),(857,124830962640923765311520821),(866,10330573032681254363156),(873,1860056472005042198),(874,980554900165229994935591370758),(881,123615100264523036400721926),(883,218258830065735),(907,99135717674576324699168836),(923,128656551936028),(938,99139185689488727728644169),(952,1139547610023395481),(965,1139547610761666747),(974,1860088912900251715),(975,7969822202239789465736),(977,11474446824332237398038),(978,140754468741229),(982,136904768544952),(983,106390158035981287140491293),(988,139103926198300),(998,128657692524572),(1007,4612235513113438879797),(1018,139104865829085),(1020,120960775135253),(1022,1917132),(1024,56826376431345803499569292),(1026,9445877019145481330814),(1028,633902376256387103810684952710),(1050,106389051204313617468227613),(1051,12986944725439058542621),(1052,12618009843414642122777),(1053,108210298300744259745538086),(1054,103366643761308),(1055,15089733908562725355524),(1056,208915598770235),(1057,3449141),(1059,2150158270771006118228631549427716),(1061,7379517354441903448118),(1062,169328482099220),(1063,169328750534692),(1064,3481957),(1065,2924853),(1066,23576488700422420563116036),(1067,3383607),(1068,3383655),(1069,2941285),(1070,8486403079602298429468),(1071,140754199969945),(1072,140754199961753),(1073,3416445),(1074,15705317597),(1075,169328750534676),(1076,209460924948500),(1077,169331569106994),(1078,140754199945369),(1079,1148524020670529670),(1080,106390084249006641569308697),(1081,8707732492637753811089),(1082,108210298332287598609088534),(1083,99517413490845),(1084,227057339220018),(1085,1153058409375342745),(1086,9335110950025413558412),(1087,101167217803417),(1088,3121467),(1089,1153061707239137463),(1090,250090486333058890005139849224),(1091,1031427680908771462),(1092,3449175),(1093,4685909891718998056985),(1094,8523265057397478129798),(1095,1630311),(1096,106390158035981836828803097),(1097,13208332683068834390071),(1098,129757741818020),(1099,105565264322709),(1100,3383679),(1101,3137893),(1102,5192913411011999348847916925296774),(1103,900814491997757537),(1104,563017031013466192),(1105,125905692557461),(1106,38388006895680451890118685),(1107,136904768422041),(1108,1153058409308528824),(1109,140754468315293),(1110,127558718529700),(1111,32039854985043497655189510),(1112,14093884496543291498551),(1113,15906676909),(1114,15705350341),(1115,1337599329254555670),(1116,3137889),(1117,314473646274705433077383626832),(1118,1153058409308528856),(1119,1153058408301519029),(1120,141299324780596),(1121,7416419879478747119752),(1123,1153060607593291957),(1124,29319919527920164951162950),(1125,12886229124),(1126,129757943210185),(1127,9335174025161087656089),(1128,1031430429889437869),(1129,127558718398628),(1130,11544051844),(1131,1121522214787023001),(1132,98966919217204),(1133,16644325508),(1134,12654862795317325643784),(1135,208915598630941),(1137,99135717634043377827258376),(1138,1153061708312879287),(1139,9187491964736656031880),(1140,1139547609419489464),(1141,1387138925356941332),(1142,70125962651881547731435656),(1143,136904768561336),(1144,106389051208817216625811481),(1145,1148524020201087126),(1146,208915598639163),(1147,127558718169252),(1149,846776247359135892),(1150,1139510223138218132),(1151,1153060607593291949),(1152,196266382622740),(1153,1711436585126076507),(1154,1148557009912398040),(1155,869297544769233046),(1156,4686036004055584038967),(1157,140754468479133),(1158,77379554481080115515695264),(1159,1121523316178034881),(1160,1031445275444060308),(1161,486445391383273522),(1162,140754468429981),(1163,14093884496543493054526),(1164,810717758425391156),(1165,1148557009912299708),(1166,9335174023513431015572),(1167,486445391383322677),(1168,1139539910891774116),(1169,12987079838376689066057),(1170,1657394489109307472),(1171,139104932602009),(1172,1396185710385913911),(1173,279253417023684628),(1174,208915598639155),(1175,1396185707433091094),(1176,136354744139813),(1177,196266382737444),(1178,15237582596125317390363),(1179,11585127269531094761514),(1180,1612349146651205687),(1181,139653010686105),(1182,837765198806908986),(1183,8301940162807003709576),(1184,208915733127276),(1185,1603340847884836900),(1186,12987512183940648083488),(1187,169883070341228),(1188,16980459741),(1189,127008962584740),(1190,1148557009039663285),(1191,1035937872303824921),(1192,1603340847750348853),(1194,12101501009900731940872),(1195,114861087508179586625798180),(1196,12483518615),(1197,8707786544080223502493),(1198,66498484090646673965162644),(1200,9335174027361385980077),(1201,1153058408905498777),(1202,10330613570575324618772),(1203,1153058409174204617),(1204,4686022490508191580210),(1205,12986944727637813362713),(1206,1157562001888608352),(1207,1139547610493231285),(1208,1139547610493231288),(1209,14966800539),(1210,103366442524829),(1211,103366442524825),(1212,140754200043673),(1213,1612358492500041798),(1214,26598323548540835773751304),(1216,208915598884965),(1217,1603350193599430724),(1219,11437373172956055093273),(1220,1387164214258737172),(1221,23576488700419671448543236),(1222,169328482099236),(1223,255045572327589054522597621764),(1224,4612235516962333802532),(1225,4612172462718655553572),(1226,1603350193733673013),(1227,1013420430231576724),(1228,1396146124611698710),(1229,26598323611591230288461832),(1230,1603336998922854436),(1231,842272647731773588),(1232,16020111928430140967780360),(1233,1711437685778554909),(1234,1711436584387567645),(1235,1785067465428562224547626051878920),(1236,1481735960357691462),(1237,28413003779757911432544324),(1238,84628054391824420939399176),(1239,66497856833785376866992273),(1240,1720444885033271358),(1241,12618009845614873600070),(1242,1387141124380196884),(1243,4612172462718655569956),(1244,9445881489759692759200),(1245,147018101164057084549996913282427081924614),(1246,1396172513494884405),(1247,125355868725285),(1248,4648930821984250740742),(1249,7969714099905477402633),(1250,208915733127260),(1251,1612358492499787831),(1252,1121519464933490742),(1253,1153061708111863998),(1254,38387305910397901178683398),(1256,1026904281481256984),(1257,1058450378654703789),(1258,38388006895661207014055961),(1259,139103926198464),(1260,1058441031329284259),(1261,855787295844180131),(1262,8744680016832600572040),(1263,127250806195233414371901460),(1264,14056968457410037825562),(1265,38387490355314592152010758),(1266,7464241203558111106460424348090374),(1268,11437733474670140080153),(1269,119997251088368065621204998),(1270,12618144956902162227225),(1271,1612358492500041766),(1272,5192928275965058066074050271379590),(1273,1044961022195327139),(1274,7121285486199130292377),(1275,1148547113099280493),(1276,8264573709279817777156),(1277,11437373172956055117849),(1278,12215083159),(1279,56080864960542),(1281,314463368523481624088825462792),(1282,23576488700422420227612676),(1283,105556807458839),(1284,141304224751712),(1285,140754602672223),(1286,14757827656764711682078),(1287,1477234008990990361),(1288,32040113293506473896427526),(1289,1612358492500017190),(1290,846777897163530403),(1291,574474000999981869804061909045),(1292,100067236438181),(1293,141304224751742),(1294,1333086382838718469),(1295,38387305919409498479935494),(1296,1121527164602753190),(1297,869295345544568996),(1298,4685936915517530628169),(1299,238055474888712),(1300,3800484181233600225330),(1301,3023177),(1302,628940037776913478527738871934),(1303,6267482471272294922364382395662342),(1304,1720444884832018494),(1305,572013784035156041),(1306,1144042963783704774),(1307,1121499673590669476),(1308,1720444883556614203),(1309,1121523314298626201),(1310,1121526065091354788),(1311,14093884482798926413883),(1312,3023201),(1313,1265563178243907606),(1314,1139541010067857462),(1315,101167352037528),(1316,128656552132660),(1317,267425577478586144759210360900),(1318,2941237),(1319,1022608598670229541841816715351),(1320,15705145536),(1321,1153058409375342775),(1322,1153058409375170614),(1323,9445854468161995727008),(1324,140754602025023),(1325,1720444883153936415),(1326,195720251220004),(1327,1720444884832018526),(1329,138550613155964),(1330,12986944728738600517705),(1331,16980115613),(1332,1139536614571606189),(1333,2924855),(1334,227057338966066),(1335,210023633379407),(1336,106115154485405),(1337,1612345296145399843),(1338,15385134030717125541914),(1339,869298094457921700),(1340,195720318328867),(1341,14462819353826146312198),(1342,864793944940249125),(1343,104465954168855),(1344,12101951369863938777096),(1345,1148524020201087142),(1346,767546400845667726852846985220),(1347,1860035030454681622),(1348,8412192734153678618654),(1349,24696946767),(1350,38388006895683750492086297),(1351,106115557138460),(1352,973113960601628158516812464134),(1353,23576488691414121796747270),(1354,1071984270166646947),(1355,5755861582041005146140),(1356,106390158035981287140098077),(1357,1603340848153272388),(1358,141303955308640),(1359,69825901060151),(1360,9187527986383426224180),(1361,1387164214124290067),(1362,1148554809747972280),(1363,4685909891718796730393),(1364,1121496924677243028),(1365,1148554809546907849),(1366,106115556081692),(1367,1008912432087433244),(1368,9408960980014106779808),(1369,169882935853115),(1370,563017030409035826),(1371,14093884496544365551703),(1372,196271215165541),(1373,2892057),(1374,28413003779757911432544264),(1375,886458769325233850864508526642),(1376,1153061708111528111),(1377,4686022494357153366096),(1378,463918595274367001),(1379,108312969625734),(1380,1932095923094741014),(1381,118753497489429),(1382,26297014565949952021946372),(1383,10805772439),(1384,10330573015638689914885),(1385,631424683969755113124410065048),(1386,1153058408301600949),(1387,1153058408301600951),(1388,215510050996295),(1390,6247175296520074541550713937379332),(1391,125905692565638),(1392,2892105),(1395,140754200109240),(1396,1148557009912447166),(1397,84628386437707053687554068),(1398,4685936919363606429718),(1399,140754200338633),(1400,1035937877001961527),(1401,15975317257130447413268),(1402,124831036756650737984266290),(1403,1541641414099331304270959623585796),(1404,140754200305848),(1405,15705120965),(1406,169882734575666),(1407,11400551756147777265689),(1408,140754200363233),(1409,2810165),(1410,217894071489092187435565219848),(1412,10330613570575525945364),(1413,3800484172986658897940),(1414,9408915966561109942463),(1415,140754200355017),(1416,169331569123381),(1417,140754603065568),(1418,1860038329056813126),(1419,4612122917624928198726),(1420,1603340847884836917),(1421,10330613570576935264281),(1422,129757943210201),(1423,15385147566806989709348),(1424,136904567234724),(1425,1720444884026638427),(1426,14130642861308324216864),(1427,172884213652326751530160130504031968894982),(1428,38387933023129165652803590),(1429,16979959965),(1430,633902373747265078078757855268),(1431,114861087508179586625798212),(1432,13208364209365737611302),(1433,12986944728738331959328),(1434,9408960980014240997533),(1435,103366240927781),(1436,58337570657900681810362502),(1437,309521886043776935682948923472),(1438,140204444229785),(1439,4686022490506312269862),(1440,139100906020892),(1441,1603350193599184932),(1442,208915733127269),(1443,13577375654783446949961),(1444,238047824592932),(1445,1878070871991263261),(1447,25502392427),(1448,16980574445),(1449,1544803399852982364),(1450,1148554808674230453),(1451,7969822190145161560073),(1452,1860047126156328998),(1453,169328347856935),(1454,1139531665762648237),(1455,1121523316177961144),(1456,980563363679120083354257047618),(1457,208915598680141),(1458,4501469480276248158258),(1459,208915598680155),(1460,118757188673605),(1461,7969862735736215904406),(1462,1396146123604959251),(1463,973114565064546966433114931204),(1464,119988322720108007177494534),(1465,136905037226185),(1466,4686022490505775341590),(1467,3137817),(1468,31133086873886977576714262),(1469,4058770141607484768309),(1470,3800421132487614578713),(1471,314467903545020866963161006102),(1472,13023797650400015990792),(1473,4686036001307275001894),(1474,209468038537269),(1475,4686035998008136106071),(1476,14093884496543492849695),(1477,970660447901533819815412031494),(1478,1603350193733672996),(1479,1148557009912398008),(1480,1157562008465277024),(1481,9334921798841802350744),(1482,563017030543646756),(1483,4612172460518357049369),(1484,99516675170438),(1485,12349530247),(1486,815240603197677592),(1487,684603773108674584),(1488,106115556360220),(1489,1720444885033402462),(1491,1153058407294967991),(1492,136904567234744),(1493,6641399880319473623092),(1494,15827743316089602908192),(1495,990910678767403141),(1496,172884213632034437499536714825009096540166),(1497,1153060608600219836),(1498,136345952133193),(1499,114912388489360),(1500,7379508347242648707124),(1501,139653681873022),(1502,10920936402533539414021),(1503,16644940005),(1504,84628386433217747979804692),(1505,1153060608599883949),(1506,1139547609687883902),(1507,1058449279075852442),(1508,109961968427140),(1509,196271013642290),(1510,1072121362804489408146305237028),(1511,729669461498568728),(1512,36875853451931893033746457),(1513,119307481849884),(1514,11437229051169768382483),(1516,16644915404),(1518,139103925928109),(1520,869299193969320086),(1521,14647012061240331747334),(1522,136904298733751),(1523,1040432681274597528),(1524,66498041368780108037496965),(1525,71637525651179516816654470),(1526,6936818041063988297868),(1527,8707921652069984215180),(1529,252559717282665236499808698372),(1530,1139539363417735222),(1531,1878069770264682516),(1532,1396185707433091110),(1533,140204712665245),(1534,140754468577468),(1535,1148557009912176828),(1536,1333121018595950600),(1537,486445391383289909),(1538,9445854468162129985717),(1539,14093884498192760496190),(1540,99517413482653),(1541,1860056471669530677),(1542,7971754520635952144338120924512260),(1543,7084234328078516035639),(1545,9187451440589568508040),(1546,63140865403070649336481612816237871110),(1547,139104127631533),(1548,1153060608667033787),(1549,139104932896993),(1550,2576106208444534865832577618616342),(1551,1153045213423935648),(1552,66498041242679868830941324),(1553,1144053409278304382),(1554,169335864123445),(1556,139102986404013),(1557,1148547113099509926),(1558,905319193217540233),(1559,7969822190145161535621),(1560,103367843486943064869093398),(1561,842268248611332230),(1562,1044962120432017571),(1563,136354811379885),(1564,136355147161821),(1565,1121523316177813670),(1566,1153060608666984621),(1568,65289410679057909309161617),(1569,1062975419295572101),(1570,129757741424773),(1571,9150625496539814355076),(1572,1058471819668201636),(1573,1135013221654036508),(1574,1053963820920447028),(1575,12617996333166656741407),(1576,842262751053283352),(1577,871539107576440137292622045205),(1578,15385147560757058314260),(1579,196819964190787),(1580,139100906020916),(1581,16980484288),(1582,136351589965989),(1583,139103053545659),(1584,314468810017979609205023719430),(1585,9445881510100859322555),(1586,195720318328899),(1587,842272647731642501),(1588,6641291777432923570201),(1589,1153058408301519001),(1590,564567156213797136540489695380),(1591,990910678767444101),(1592,9150616505835381342361),(1594,12617991831216364118086),(1595,123158724812825),(1596,240188780625112002195978715144),(1597,8412706208290255831181),(1598,564567156804106473091441598612),(1599,1008895387510153312),(1600,8117414157133615825029),(1601,1134975279509479447),(1603,7084369449262147657753),(1604,9187519006129924915382),(1605,8486511190186302111769),(1606,1008905833206161504),(1607,9298059802902398820449),(1608,15238127531680229376025),(1609,136351589875861),(1610,8486322014805381316633),(1611,169331569156149),(1612,1035930729169584230),(1613,1945606721976852550),(1614,140754468815036),(1615,15975429841075831193642),(1616,16644874436),(1617,136343133036567),(1618,1153060609472299181),(1619,89070643503128),(1620,842273196816441398),(1621,477431044296507422),(1622,26599578012717786016718868),(1623,16040960204),(1624,77380439947315850465509521),(1625,102266795630643),(1626,8560325196876743254212),(1627,125907236135076),(1630,980563363679048020811141709890),(1631,15705284765),(1632,84633957394964006148743193),(1633,563000534916046868),(1634,4612140935320965455897),(1635,1387138925356883993),(1636,1058473471150235812),(1637,8264983613270490382432),(1638,29319661106850701659807764),(1639,5192853998051395959656150228697228),(1640,1135012122008674428),(1643,17249050796),(1644,106392556247822157006217241),(1645,563005482718371890),(1646,1153058409308528837),(1647,864760954356506697),(1649,1612348596895391799),(1650,84631891359627749068316692),(1651,1148557009912004761),(1652,888906236990253127461234851876),(1653,84628386433217749590450201),(1654,1031445275443699845),(1655,130307497394349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451551,get4 s2451551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a4181860b1051 0x208c29c83ef077a 0x159a0b7c82f0682 0xef461c844909ea) (w 0x2144354816f0626 0x26443385eb1086 0x5ac34987210e82 0x1bec2ba83d702e2)) (q (w 0x5be41785270ef6 0x265c61b82a705ed 0x16c20f3c5750626 0x8241eb89f107de) (w 0x208c56084590a4e 0x272c41481e70682 0x17140b78c1f17b2 0x1dec37d87950276))) (q (q (w 0x15d404180e5105e 0x2bec43283bc8277 0x32cc10d416f87ae 0x1d945968aa083cf) (w 0x20aa101c77d0eee 0x23d441287971272 0x179442188590d52 0x61c0c4820303ce)) (q (w 0x13413d80090b8a 0x80427383331826 0x111c1d88b0f0ac6 0x10a44f8807d07de) (w 0x2b042b28693038a 0x2c3c55583d702de 0x1334601404d8aea 0x1bfc36886f70407)))) (q (q (q (w 0x134122c6cd0de6 0x4ec5558b01161e 0x13604180e50aea 0x30b422383b10695) (w 0x15940ae842913e2 0x9141eb816f1582 0x2aac5878ad30662 0x15c43e1413b8f86)) (q (w 0x13404180e50276 0x30405f8a92809b 0x215c2cd823f039a 0xfc42685e50bd6) (w 0x12ac0da83130696 0x1be43eb808f07ae 0x20a43ca82090ffe 0x12aa072c77b0662))) (q (q (w 0x204407283431942 0x4ee198834e81cb 0x82465189a1007e 0x4ea0aec77b0f2a) (w 0x574390413b87ae 0x38e047814901c6 0x38c22b83bb1969 0x1f0a071c3d70276)) (q (w 0x27c209dc6fb10de 0x5762b28ac1088e 0x2f641d386fb0276 0x39407183a307ae) (w 0x13d42b0413b809a 0x1a4c3e1416f97b2 0xe8c09d844b02de 0x1bec02680e501c6))))) (q (q (q (q (w 0x38c2ba87c281c7 0x2434314869281c7 0xf5c4e58c3917b2 0x14e2072c5750df6) (w 0xfbc61c81cf13ee 0x17142af852704da 0x21bc15f83a702e6 0x1aa43e180e50552)) (q (w 0x21342f288430bfa 0x82437d808f07ae 0x20bc3bd80e30f2a 0x1efa071c04d0106) (w 0x1f143b487c10406 0x13340c8813881cb 0x1d940b7c7970277 0x2c3c55580e50f22))) (q (q (w 0x24044ca40e58ae2 0x1d943c987970322 0x2c18541cf8f22 0x26742c2860f0162) (w 0x1cfc283853907ea 0x31942368a5d0ff6 0x2144354899512a2 0x6444c485eb1086)) (q (w 0x2032005c08f099a 0x215c11f8203817a 0x1c740da884d0bca 0xccc00582091042) (w 0x2cf42b88b0f011e 0x320c11f400b9556 0x26240da85e510ae 0x2c39188251056)))) (q (q (q (w 0x73c0728b3d0412 0x38c5558571161e 0x2e041804d011e 0x1ff4560869302b9) (w 0x24fc609886f0746 0xf5c18a8023003a 0x2c36680b10ae2 0x38c04180e5167a)) (q (w 0x69c653400b809a 0x1c36686f30da2 0x26520e7c2a910de 0x1b4437b898910a6) (w 0x57436686f30dfe 0x32c422b87fd039e 0x2c203816b183e 0x15c458780e5167a))) (q (q (w 0x13404780e31556 0x12e2005c08307ae 0x24dc2ab808902fa 0x54156892f17f2) (w 0x301c5a586b4809b 0x396049820e81c7 0x576333886312ad 0x175a0e7c15112f9)) (q (w 0x824426828f019e 0x916005882c841f 0xcfa144ccc91169 0x246c49d42a5807e) (w 0x1592153c5790aee 0x18464042d38ae6 0xb860f7866105ab 0xba613788810a69)))))) (q (q (q (q (q (w 0x8aa187c2910eb9 0x2bc117422b815e 0x28543ae434f8cc2 0x103c39f434f869e) (w 0xd861ee8b5486a3 0x20a2187c30f069d 0x22c2187c30f04c2 0xc3c3e0434f8a5a)) (q (w 0xf4c023897c861f 0x9c610582708747 0x8fc04d809310a9 0xf5e317820901b6) (w 0x2ce40eb811503ed 0x18433043e5870a 0xa0415c82dc8813 0x11264bc871e888f))) (q (q (w 0x2fba1ebc0bd07ad 0x103433087fd00c2 0xd32225c1ef052e 0x96c53f434d8156) (w 0x16ec3c980d90572 0xc3c3bc8bf7195a 0x203c1e787c108c7 0x12460a883fb1052)) (q (w 0x20ac150887d182d 0xa4011871f0922 0xd3439f808f014e 0xa3415385468047) (w 0x17bc3278222814f 0x119c266853b0d5e 0x228a248c30f0ef2 0x23c24888210332)))) (q (q (q (w 0x29c41583fb0cc2 0x1cfc18780230162 0x9ca011c829069a 0x15e42a340b18572) (w 0x1d72248c283069b 0x1a9453240238046 0x20aa24ac3fb134a 0x106424a84ab924e)) (q (w 0x1cfc3e08b3d105a 0x20a401187ab0146 0x15842698b0c892b 0x1064416854305a6) (w 0x197a25cc5790826 0x54425c8b3315e6 0x1a944b544b98e3e 0x20ac1fd84c1934a))) (q (q (w 0x20a40a887c10972 0x11c54044b98e3e 0x1d740cc847f09eb 0x18943548535098a) (w 0x149c10e85ed1086 0x157e18787790416 0x20ac3e0829b0699 0x1cfc05586610abe)) (q (w 0x23c24a871f0972 0xe8441480230f56 0x52412d82f4869b 0x28fc59987930552) (w 0x15e45e28419154e 0x226432d87c10536 0x1c7c10e85e50bda 0x1eac105808f0146))))) (q (q (q (q (w 0xc3c3bc88290046 0x1064441882c85eb 0x17b432d8b330826 0x544656821d0f26) (w 0x15e4224830f0ef2 0x23c17a873f0f82 0x1de401187ab0416 0x20b217ac829061e)) (q (w 0x21a44c04449967a 0x208417a882b0a4e 0x23c1878779069a 0x284217ac0230f56) (w 0x2adc21e89b309d6 0x181c44c865b0bf2 0x38c35186ad055e 0x106429683fb134a))) (q (q (w 0x2cf439f882d0956 0x1eac3ea86f50146 0xd3641482f50046 0x2fec39f81511959) (w 0x2b5c3c98aa7105a 0xf7418787790af2 0x13145b98820892b 0x210c35485351302)) (q (w 0x1254415852710ce 0xc3c3bc834d0e3e 0x20a401187ab011e 0x330a17ac2f50fce) (w 0xbd43e0434d87f6 0xf3c40742f5901e 0xbd4255c71f092b 0x12e44bc87c08973)))) (q (q (q (w 0x15e403c44b99052 0x1e41a6882a80f3 0xc3c3bc80a30e7e 0x8c3d5808f085e) (w 0xbd425584b91052 0xbd612d889c8047 0xdaa1a6c1131671 0xa6453444ab93c6)) (q (w 0xb822afc75d0973 0x184427842e18516 0x2d3c4a0853b07ee 0x6411044f19206) (w 0x9ea00cc30d002e 0x534255427b83ae 0x248c20c83f90886 0x4e2186c3a10f5e))) (q (q (w 0x119c18787790c9e 0x159e1e6880e8273 0x99409c88e91055 0x15b63e083cb1052) (w 0x16c648288cf1275 0x8c2b689111041 0x15b61e585670fce 0x159c3f380231221)) (q (w 0x1e42a145678796 0x159c41084cd1056 0x20a4217856d098a 0x6ee0dd824a8acf) (w 0x159e24a85670e3d 0xae413f825104e5 0x6ec03e425183f2 0xb0402780c70cc2))))))) (q (q (q (q (q (q (w 0x58c0b080ef01d2 0x11945b041618dee 0x21e44318b4f168a 0x5ec19f861d0c3e) (w 0x843f386610742 0x1e7c104803f068e 0x159c3fd87d50f26 0x148445383bd0606)) (q (w 0x1e44158b3d105a 0x1de421783e112f2 0x8c4148265061e 0x2cc1548be0807f) (w 0x181c44c83c3180e 0x21cc02a41bb8832 0x1d74676847701de 0x1314410816302c2))) (q (q (w 0x268c4a08b450e7e 0x20ac01f81bb0d46 0x2cf44538079105a 0x159c217826512f2) (w 0x8c1f083bd101e 0x2c4a01fc7c11052 0x2a9c3c941618ad6 0x15e42488ad70f56)) (q (w 0x20a401f871f0f82 0xdf465785428377 0x6ec416856b02c2 0x8c21783bd101e) (w 0x157c32740239052 0x1de4485873f039e 0x1c7c0238567061e 0x8c1ee87e7007e)))) (q (q (q (w 0x1f02011c7c11052 0x8e41480230af2 0x1d7417088b307c9 0x2a3439f82810dee) (w 0x15cc416880f0832 0x1c7c2b388290f82 0x586011882b007e 0x60209cc4cd0271)) (q (w 0xfc444c863114b6 0x2cec35186ab07ee 0x6061d085210a6a 0x74435d814f1759) (w 0x2e1c27f83f1156e 0x60426884190a42 0x14c0b087e70f56 0x1f5437a81391042))) (q (q (w 0x203c20c85670ff6 0xcc43e08573105a 0x26c41480231056 0x1c7c18787790126) (w 0x53c4f14181807e 0x73e4f18ab68377 0xfc42f2814f1132 0x330c433899b07ee)) (q (w 0x1f9c3d580470416 0x604410805302c2 0x1bd440783310272 0xfc38f85670faa) (w 0x20b4290830f0ef2 0x20ac41487c10ae6 0x7bc20441618046 0x68409c88208303))))) (q (q (q (q (w 0xe1433081d703e2 0x1bdc0f7818105c2 0x8c415875d0502 0x2640a884628303) (w 0x159c0c0873f07f6 0x20ac1878779101e 0x20a401f871f0046 0x305442741818f82)) (q (w 0x149c0b4886301ca 0xbd41eb879283a3 0x16ec58d873f052e 0x11c3ae81d10be6) (w 0x2ad441080530fce 0x1fec3ea86f70dea 0xcc440781610ace 0x82c414803f0e3e))) (q (q (w 0x1eac293830f0ef2 0x1f04011882b0302 0x1eac262844a8047 0xfe1f788f50a76) (w 0x25ac21e8133041d 0x17bc32d89fb0436 0x1a8c35786ad10ae 0xbd43c98209007e)) (q (w 0x1f5437b86f5052e 0x1de401183ef0ff6 0x1d741d08829061e 0xa645e1403f901e) (w 0x102c3fe875d02c3 0x2c6a0c0c7c10046 0xd420e8c96b1576 0x83e18787790132)))) (q (q (q (w 0x2084577803f0fcd 0x20ac41487c10272 0x2bbc3f383d30302 0x20ac41481391042) (w 0x2bbc3f3403f8302 0x16ec09c8b091042 0x1cfc04c815117ee 0x6044158829007e)) (q (w 0x8c1f7830f0ef2 0x9ac0588268807f 0xb86448880e84d7 0x54439f82810b6d) (w 0xae448380b301b2 0x17bc426879304b6 0x27142dd87ab0d5e 0x20ac4168bf71986))) (q (q (w 0x1de441485790ae6 0xfc01183ef061e 0x8c1f782e081b3 0x248c40742e1905a) (w 0x8c1f787e706a3 0x203c2fc8c3086fb 0x53c067837d0666 0x1ab4303865b05c2)) (q (w 0x15cc41689c50d46 0x364107882b1052 0x125401f802307de 0x1e442f403f8f82) (w 0x17340ad40d9885e 0x602107c29913ea 0xfc38f842f00f2 0x2cf43e041819052)))))) (q (q (q (q (q (w 0x1f9c4078923105a 0x20a401f871f1642 0x1ab432d81391042 0x1abc2f7821b0312) (w 0x20ac01183ef11ea 0x1de43d5820b0302 0x196c1a84181861e 0x1f9c41689c50d5a)) (q (w 0x86c0c48b21167a 0xfc38f802307de 0x208418787791052 0x112209cc82b0272) (w 0x4e442186a9138a 0x20a401183ef1056 0x99406c803f0e3e 0x824414803f0e3e))) (q (q (w 0x8e3e0830f0ef2 0x1e4c3ae82510f81 0x8e41481810046 0x208201fc0790a35) (w 0x20c02982ad034e 0x1e4c38f830f0ef2 0x101419884910f56 0x1e6011881917ca)) (q (w 0x69c047891d1041 0xc3c3bc82ad1406 0x1e4c05e84910f56 0x2f94202880f129e) (w 0x1c7c03c87e7008e 0x20e011881907b2 0x20b448d829915e1 0x2f943c980790106)))) (q (q (q (w 0x1f040118819080a 0x86c58183c280f3 0x104c10480bd129e 0x115c22987930686) (w 0x203c1de816b17ca 0x1cfc20383d90a2e 0x23c01188190132 0x1f0438f830f0ef2)) (q (w 0x333c02f83aa8107 0x130c102815908ae 0x198464c81dd13b2 0x11cc18c8ced116a) (w 0x6243278b210eba 0xef437b85170106 0x26439f840707b2 0x1de404780231032))) (q (q (w 0x1f02041c71f061e 0x36601188190afa 0x1c7c407894f1359 0x170438f87e7008e) (w 0x2f943c9884d0bda 0x20c01188190f82 0x4e6187877901b2 0x208426689410489)) (q (w 0x4e4011881915de 0x1e4c42688430d52 0x1e441580d90106 0x1f045f2830f0ef2) (w 0x8e41480231032 0xcfa03cc0a10c59 0xe5c03c40838ff2 0x5a443188df169e))))) (q (q (q (q (w 0x20a406c897880f3 0x1bda011c7c10046 0x96c37d40d98942 0x4e636c86d11736) (w 0x232a0acc40b0c6d 0x6520c0c0070006 0x67c62441958136 0x69e0238638833f)) (q (w 0xeaa122c40d0c6d 0x2b1437542e186f6 0x11e218ccca7061f 0x8b436643118622) (w 0x1bfc5c689950312 0x235449e878b04fe 0x1ac003800317f2 0x17ec37d807500e6))) (q (q (w 0x27bc33986670cf6 0x1bcc198c139036a 0x126c01187030622 0xd7427d803d0076) (w 0x28cc375431180ea 0xc01c88e70d16 0x1c0c37d8037000e 0xc4436f83190687)) (q (w 0xec003849b0046 0xd7427d8139007a 0x1e2c37f431180ea 0xc3c36f4319927a) (w 0x4e419886f30952 0xc621a8c7030df6 0x106435b834f1746 0x1bcc4f786eb0cea)))) (q (q (q (w 0xd0c34586df0952 0x6d41a886c111ce 0x1c001803909da 0x1d4039806b006e) (w 0x36409c87030df6 0xf401d84fb0622 0x197206cc35d00ea 0x23c04c837702d6)) (q (w 0x1bdc45e86f3110a 0x1bac56283d1017a 0x15cc09c80070006 0x1bec5aa86cd008e) (w 0x3fc4ad80648623 0xb4c15f82e305be 0x221404780990cba 0x146c375842b017a))) (q (q (w 0x1cc03586f30356 0x1b3402385730272 0x1a2c1e986fb16aa 0x1c00180d90622) (w 0x22f4187802280cb 0x3642b9813900ca 0xa5c4ae40658df6 0x544047865d048a)) (q (w 0xc06e80db0292 0xb4a0d5c35d000e 0x16e442b823d0552 0x11c37d86c90356) (w 0xb4a122c139017a 0x914108893d057e 0xc1ec868b0856 0x1d4039806b000e)))))))) (q (q (q (q (q (q (q (w 0xf2c06c86fb0272 0x2c4a032c6eb00ca 0x2c3c1b084f90016 0x15341ae823500ea) (w 0x4e437d80d90ae6 0x1bea032c0650dbe 0x36403286c1167a 0x19600380031196)) (q (w 0x1c0c0a488a50dfd 0x99459e80ed007e 0xc34580370072 0x232c37d83e1000e) (w 0x28c36f83cd0cba 0xf841de8c130dd6 0xdfc1c186fb006e 0xc345806506f2))) (q (q (w 0x30ea01fc6c1000e 0x1d637d803d0076 0x4e403a8ac50045 0x3b6562813881b3) (w 0x11c0d585d30b7d 0x36427180ed0dee 0xf4c262803d0076 0x4e403286eb017a)) (q (w 0xc34583a1007e 0x137c364403f800e 0xfe0328181007e 0xfc36f83dd0695) (w 0xdfc37d803d006e 0xd2a01fc06506f2 0x1bec01e803707c6 0xfc032837906fe)))) (q (q (q (w 0x1b7c188842c81b3 0x239c653844f01b2 0x15f40038039006e 0x1941bc83830df6) (w 0xc4658073007e 0xfc37d83d9000e 0x1964548022807f 0x13f206cc483095d)) (q (w 0x125c01140ed8906 0x91624e80228357 0x8a171c4990045 0x1284011430f8936) (w 0x71624181c48623 0x8a18cc4a50045 0x128c0114343894e 0xd4624184ac869f))) (q (q (w 0x8a1bbc4f30045 0x124c011437b89ee 0x6f60de802286fb 0x8a0dfc1bf0045) (w 0x252c011437f917a 0xf5e54a80228757 0x8a1f2ca3d0045 0x12d40114409911a)) (q (w 0x11265278022885b 0x8a225cb5f0045 0x28d40114463961e 0x124e50b802288cb) (w 0x8a24ac6290045 0x30d401144979442 0x126e61580228933 0x8a24ecc470045))))) (q (q (q (q (w 0x2f9c01144a19396 0x3e607c80228947 0x16da0e1c4830385 0x120c42e44a58906) (w 0x12b62ee8022894f 0x8a0f2c48303c9 0x322401144af89ca 0x138e2418c94896b)) (q (w 0x318a272c4831915 0x337401144f38906 0xb2e24182ca89ef 0x8a27cc90f0045) (w 0x120c10044fd9476 0x94624182508403 0x8e37980750045 0x2a03ac49b0c6d))) (q (q (w 0x4e411a854d16aa 0x250a005c6fb0302 0x2364142822d0312 0x2fe458c85c511aa) (w 0x19ec33985fb0cce 0x1bec198835f098a 0x4e40da80070006 0x239c01e80528663)) (q (w 0x1bec01c80370302 0x194419884628907 0x1c00586470906 0x1bec0c0857d0006) (w 0xef4203865c8017 0xf44442808f0132 0x2b5446c8677017a 0x4e401f86510642)))) (q (q (q (w 0x2c32080470afa 0xdc0c088e70d02 0x1c00186fb0072 0x13e456286768643) (w 0x4e400586410642 0xdc0c088e70d02 0x1c00186fb0072 0x19da005c6fb07b2)) (q (w 0xc005868b079a 0x139c1884321800e 0x106401184cd1586 0x15cc32385211466) (w 0xf401d83a11196 0x19dc37d800b0d16 0x602198c003000e 0x1bec19886890af2))) (q (q (w 0x1d20c0c0070006 0x191c59e8681158a 0x4e401e803b00eb 0x232c33b86fb007e) (w 0x9da198c0070006 0x24540ac80fd097e 0x171460c82830922 0x1a044458aa70552)) (q (w 0x1cc465833112f2 0x19dc37d800b0d16 0x60409c80070006 0x13ac15888ae80e7) (w 0x2b0c44583f107ee 0x25e426686811676 0x148451984190046 0x1bec36d86e5005a)))))) (q (q (q (q (q (w 0x60419081390cee 0x1cc34488cb0742 0x1c001800b0d16 0xf401d88cb00ea) (w 0x19dc37d803f0272 0x232a011c003000e 0x1c37d8647167a 0x15cc465402d8006)) (q (w 0xc00386fb0c8e 0x6440c2823e8077 0x232c1b088d90412 0x11641d6834b0606) (w 0x194401d8463036a 0xb43408053017a 0x1ac01e80370c8e 0x4e433b800b007e))) (q (q (w 0xc011864107ba 0x1942016c6fb000e 0x14c05e83cf16fe 0x1a2c01e803b8d02) (w 0x8c32086770016 0x1c0da802d0df6 0x33a201fc1390006 0x12a4328835f0322)) (q (w 0xf7401f887b04ca 0x232c37d80230c82 0x1c09c81b5005a 0x230c01d403f8006) (w 0xe401f88d904c2 0x2c345803d006e 0x1bec01186410cee 0x4e40da802d1196)))) (q (q (q (w 0x27ba01cc003000e 0x12a435c86510c46 0x13b434488ed1746 0xdc0da80390af2) (w 0xf7409c806b007a 0x106437d80230c82 0x232c005868b0cee 0xb60038003005a)) (q (w 0xf74016834311d9 0x1c00180230c82 0x1bec035803d006e 0x1e00480038016) (w 0x1192004c09915d5 0x49c21f400b8a1e 0x32a43954023883a 0xc9c539402d8f02))) (q (q (w 0xe61a7847c806f 0xaf201dc00300f9 0xc404403d8006 0x1ae001886e807f) (w 0x1a9a039c0030581 0xc20440758006 0x3f60018ade80fb 0xe52093c0030709)) (q (w 0xc5cc41398006 0x56e001815a82b3 0xc6a0c0c003110d 0xc0f441858006) (w 0x176001805c83d3 0x30ca15ec003158d 0xc59c42c18006 0xc860018bea8637))))) (q (q (q (q (w 0xd3217ac00305e9 0xc10743318006 0x83e5f483208007 0x20f2190c4191519) (w 0x30021a6c1db03de 0x8fc4de812f0092 0x283a024c1b50412 0x92a1c2c96b15c2)) (q (w 0xb0e0de83d70586 0xe563de81610eb1 0xe544a488ff0eb1 0xe5640e87bd1722) (w 0xb621d6c03d04e9 0xe5440d42d983fe 0xf5e18c88cc872b 0x1d62204c1611939))) (q (q (w 0x120e3de826111a2 0x126e118819d0eb1 0x126c0d482910f79 0x120c6468231045e) (w 0x6a63de8291142a 0x1d640d482610f79 0x120e13189768353 0x2d6224dc5990441)) (q (w 0x91225fc6a3038e 0x198c12244f9835e 0xd0c28e455f817a 0x15b6192880a8acf) (w 0x1f22dbc0730499 0x6a440d416d82da 0x332c3ac41a98eea 0x3c44f088f48ba7)))) (q (q (q (w 0x149c090811907de 0x226402645d78416 0x17a435188570bfa 0x82c29388f51986) (w 0x210c61281f2809b 0xec262860103fe 0x3c409f82e904de 0x1e3c02683ef023a)) (q (w 0x17c0358073103e 0xa5c3e886ed0bae 0xe5429382a90eb2 0xb1417c413f8416) (w 0x264c24d42e98ae6 0x175e13282fa8937 0x177613f8bed024d 0x1f8a2f3c27f03e1))) (q (q (w 0x2a7c4e44601864a 0x4fc17b82f1153a 0x4fe3de8aaf0e76 0x1af2272c23509c9) (w 0x13bc2ab8001193e 0x2cd440f84ed055e 0x1c6c07284e50f1e 0x1f44376813f02ca)) (q (w 0x62c00a87bd0eb2 0x213c0c48b210e76 0x149c1058ab5102e 0x5961ca8867011e) (w 0x4fa147c18b051d 0x1bb4147871b02c6 0x1cec3de87f30fa2 0x594433808f109e))))))) (q (q (q (q (q (q (w 0xabc4fc413f9036 0x206c59e881f1472 0x26404a86b50e36 0x1f44376813f00f2) (w 0x219c00a87bd0fe6 0x4fe1ca884f0316 0xe20b2c265114d 0x4fc3ac834f0512)) (q (w 0x149c1058ab5102e 0x206c1ca884f0312 0xce41918244827f 0x11c0e68503035e) (w 0x11e40b283030e36 0x13141f2834f0312 0xa3e1e888e28513 0x1ef414485031016))) (q (q (w 0x13145b987e3008e 0x297c096864c855f 0xabc38d8b3d103e 0x206c5b987e30512) (w 0x14dc29a84c509a2 0x18942cd86a9169e 0x17ac42185fd1132 0x205c09f85e50bda)) (q (w 0x1bb4293820b156a 0xe543de87f30fa2 0x16341a6868a827f 0x1e3a144c3e10eb2) (w 0x7e60d781b503f2 0x6244058b210c01 0x1224246850b0bd2 0xfbc4e286a310b2)))) (q (q (q (w 0x7e43ac827f0512 0x13b41ca813f0f4e 0xa263de8b3d103e 0x205c272c191093d) (w 0xe5459e881f0512 0x15b43f142898f7a 0x14d2277c32300a6 0x17844318625055e)) (q (w 0x123433d86730cf2 0x13b4272881709de 0x1e9c0fc83950a42 0xa2438d87bd027e) (w 0xa2615f84f283f3 0x9fc0fc881f153a 0x1ef43ac813f0f4e 0x6842ee41f99036))) (q (q (w 0x9fc16081210ba6 0x13963ac81ef18fe 0x32fc277c0fd1991 0x1d6440d834f09ca) (w 0x7e409f87a70f7a 0x1aa41578940827f 0x1eb44e4884d1086 0x1c6c04c84ef08ca)) (q (w 0x187c40d834f02ca 0x4fc39d80790bb6 0xe543f987d10dda 0x15340fc87bd0eb2) (w 0x294c19684b480f3 0xd3c54e837f15de 0x4ec40b80791036 0x1e63de839503f2))))) (q (q (q (q (w 0x2a8c2c38a7b1509 0x9ec093413f8412 0x6a20fcc2d502ae 0x2bc633407980f2) (w 0xd3c52980f88353 0xabe27b803884f7 0x15521cac2ad0c05 0x1b145c444e5939a)) (q (w 0x103c66c872e89df 0x2cac66b44f387de 0x335c2a14557922a 0x21f43a642a18542) (w 0x88c088818900b2 0x10fc32f85ef0b9e 0x316c15083ef13ae 0x155c397809902a2))) (q (q (w 0x1c3c3dd83cf0832 0x16603c87c71276 0x2adc54c836713c5 0x54429683cf0832) (w 0x226452d85ed0cb6 0x264105821d0bca 0x1ecc36b87c70f76 0x1714533872f0e1e)) (q (w 0x16603c893b00b2 0x1ed21b3c2ad095d 0x4ec3e244af99be 0x13dc23c455780b2) (w 0xd3c196846509aa 0x1604577874d0596 0x1643e185570f7e 0xb2e09d883280b3)))) (q (q (q (w 0xe6e1cd83f70889 0x6ac23284bd08f1 0x209c29882ca89ef 0xcb22abc34f0597) (w 0xe3c243456d88c6 0x142c5ad45d38716 0xe3c1c585d3091a 0x180612d8a828bbb)) (q (w 0x162301c3c10fdd 0x1d4a305c5790ad6 0x183e217860b1156 0x1cd210ec1070439) (w 0x16943ff821d0c1e 0x8761c68389087a 0x16961c6838b0c05 0xe2c2f78c9b0fdd))) (q (q (w 0x12443db4603871a 0x180c10e820b0b8a 0xe341c4843d07de 0x169210ec7ff1006) (w 0x87610e86530c0e 0x1fdc2d2c4590ce1 0x10142a184c51836 0xe2410e80790aee)) (q (w 0x1ffc401838f0716 0xe240238abc843b 0x1fba301c38d0716 0x87403c860f879e) (w 0x1fdc3d28b7a8c53 0x15dc1c7838b0952 0x18a42bb85170ffe 0xf2c3ff88030e2a)))))) (q (q (q (q (q (w 0x145c3ff4629843a 0x190613287b68c6f 0x1fdc33d8191179a 0x6d431b84a9091a) (w 0xe2c2bb89630f12 0x18a410e83cb071e 0x1e8231bc7ff1006 0x1d4c2f78c3d109e)) (q (w 0x6442e984c50cf6 0x12a43fb845916f6 0x18a431b860b0b62 0x1ffc401838f0716) (w 0x1fba2d8c21d0796 0x1f7410e8079079a 0x306c3fb46298b62 0x123433d85ef1622))) (q (q (w 0x15dc4b18789036a 0x200c1c5838f0ffe 0xf443f746298c52 0x1f7431487150c6f) (w 0x1fda10ec21d0b62 0x2f43f745b18276 0x123433d85fb047e 0x1e241c7838b036a)) (q (w 0x123c1e4462995ae 0x82431443c9836a 0x1ffc3db8ad70f12 0x15f43db46298e2a) (w 0xf643ff464d8ffe 0xf1a314c64d0c52 0x13342d2464f817a 0x2f424783c68b4b)))) (q (q (q (w 0x1fbc1c6838f0716 0x23bc12d8789036a 0x123e38a860f0e2a 0x12a43fb84cd16f5) (w 0x123c3ff838f0716 0x87431480790ffe 0x201c3008788891f 0x12345d181af036a)) (q (w 0xcf430e88591132 0x123c3ee83d3008e 0xe341c7838b0712 0x1e438a821d0ffe) (w 0x147a247c7b70c52 0x24e228fc2650ae6 0x123a300cb11149a 0x123e3db87ff167a))) (q (q (w 0x1772307c53114dd 0x1af435c85ef0c46 0x123c403821d0c1e 0xe2c1c485a4843b) (w 0x2f9403c448f871e 0x201c2b987b68b4b 0x177644486b714de 0x25c428c857700b1)) (q (w 0x112c2d84059971e 0x15de320821d07c2 0x200c3b8860b10bd 0x283a2bbc6410aee) (w 0x1e43f78c771352 0xe2c1a187dd15f2 0x8742bb8715071a 0xf8e1f180788b63))))) (q (q (q (q (w 0xf0228cc5b10a31 0x23bc3f78c770bba 0x1934305838d0716 0x16c62bb87150a32) (w 0x13345078a2b1515 0xd0c1a787dd0fee 0x1e430588030b62 0x8741c585190c9a)) (q (w 0x193a28cc5770e2a 0x1aec31a87ef079e 0x96c40387891746 0x182c40187b70ae6) (w 0xe3c1c5864d00f2 0x14642bb8715071a 0x16c410e84628b63 0x2f446e83c68b63))) (q (q (w 0xe341c5838907a2 0x16c43ee80470f12 0x96c3f785770e2a 0x18dc19e45198a32) (w 0x1eda2bbc38b0712 0x16c63ff85198a32 0x1e22bdc57b00f1 0x5ac03c45718ae2)) (q (w 0xf661ec807882d7 0x1e22bac57500f1 0xf9c03c457d8afa 0x1016202807887cf) (w 0x1e21edc3db00f1 0x100c03c4407880e 0x10a621480788807 0x1e21d3c3a700f1)))) (q (q (q (w 0x113403c43a5874a 0x5c60b88078889b 0x1e20afc15f00f1 0x115c03c417382e6) (w 0x113e227807888af 0x1e2229c45300f1 0x115403c445188a2 0x10ae217842a80f3)) (q (w 0x10421d4c42f0751 0x10bc2bf4411885e 0x10be217858088ab 0xba22bfc3df18dd) (w 0x15cc13d42e984b6 0x4b6296812c84f7 0x12aa005c5730015 0x10142a344ab9516))) (q (q (w 0x1ffc1a1896e8b03 0x17763db85b10ede 0x11c63c814905f5 0xf2c1ec885f0e2a) (w 0xa542bc82610a36 0xe2c1c487ff0f6e 0x1f742d8876f071a 0x134c64e45dd8bba)) (q (w 0x182e3db8295129a 0x183e1c6838b1629 0x1e2438a80bd0791 0x28241ec88bf02ee) (w 0xe341c7838b0ffe 0x1fbc2ee821d0ede 0x1edc46787dc8793 0x98c5c788071466))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc2ee821d0ede 0x231a314c7ff0792 0x1edc21e857907de 0x8743b7838d0712) (w 0xf3c30786530ffe 0x1fbc1e486290e2a 0x15ac305460f8bba 0x12a43ee8a33100e)) (q (w 0x1fbc2ee821d0ede 0x182e30787ff0792 0xe3c1b084e5100d 0x1f2c1ab83530dc2) (w 0x19d435b821d0ede 0x1fdc22c85d30ffe 0x1edc3f785dd0c16 0x1774305860f06a2))) (q (q (w 0x1e84296880686c3 0x1c5413185a319ce 0x18d41b083c1079e 0x1fdc22c85d30cf2) (w 0x1fbc1e487ff0c16 0x8743b7838d0716 0x123c401421d8bba 0x2d543db4263843a)) (q (w 0x19d435b8a6f100e 0xdfc3c481b5091a 0xe3c1c583d9117e 0x1ffc2d8876f043a) (w 0x1f74023857686c3 0x5dc38a893908c6 0x1a0c34388590c42 0x22fc3c484cd0a0a)))) (q (q (q (w 0x1ffc28c83d90ede 0xe3c1c483610fee 0x1eda0bbc21d1006 0x5de0bb87ff0afa) (w 0x1ffc1ee82630acd 0x1dbc13087b6843b 0x14a1b0c7ff0a32 0x2a24225838f911e)) (q (w 0x19c0668361043a 0xf741ab835506a6 0x98c3fb40678ffe 0x19c38a84fd0272) (w 0x19e3ff85190ede 0x2a44d58b691191 0xe341c5838907c2 0xf343ff85190ede))) (q (q (w 0x5dc03387dd0fde 0x1fbc1e686028153 0x1c540bb80670fba 0x2a7455f40678152) (w 0xab42fd86730f8e 0x11645b285b30b2e 0x30a054c7830422 0x29da061c0310252)) (q (w 0x9943c14129852a 0x876635851b02ef 0x263a131c0671315 0x19c4e0435380ce) (w 0xd5e033859086ab 0x28121b0c0670c59 0x19c517438980ce 0x1a603380688717))))) (q (q (q (q (w 0x16521c6c0670b4d 0x19c31943c980ce 0x123e0338610891b 0x1612272c0670b1d) (w 0x19c1ac451980ce 0xffe03383fe86b3 0x29ea2bbc067115d 0x19c542458580ce)) (q (w 0x55603381548b1f 0x16ba155c0670555 0x19c566459180ce 0x22e033808a8b2b) (w 0x21522d1c06715b9 0x19c5b045a780ce 0x16c603389ba8b5f 0x2ec22e9c0671715))) (q (q (w 0x19c59345dd80ce 0x93e033824e8c07 0xaca0a9c06702a5 0x19c22d42b380ce) (w 0x182e0338b2888b7 0x6da307c0671819 0x19c42341b780ce 0xdae033836a8c23)) (q (w 0x1ea1c9c0670725 0x19c278407b80ce 0xc36033830c89e3 0x4fa024c0670091) (w 0x19c65e413f80ce 0x144c28a83b680cf 0x139c0d543b781a6 0x18b62c583568c53)))) (q (q (q (w 0x145a1dbc4db076d 0x282428b44db87b2 0x184c1b0463387b2 0xd3400346358616) (w 0x14403e46378352 0x60e0c182bc8c83 0xbec17981730079 0xfec2f4464d84fe)) (q (w 0xbd614b82f48c9f 0x198610488b71801 0x100620085190c91 0x57e0af81730075) (w 0x5ce0b9806b05e5 0x184228cc32d0355 0x10aa324c0f501ee 0xf413941418282))) (q (q (w 0x104c1cc844e8cc7 0x13b452f8505089f 0x19de20285428ce3 0x151a345c4070e89) (w 0xd3c17146939846 0x1a960c98a1c85c7 0x1f1c50d81610d25 0x1a9e2068bba8d27)) (q (w 0x49c15d81f90c8d 0x1a9c0f7827f145a 0xde4043803a83f3 0x120400e81fb03ae) (w 0x47c07d86470052 0xcc45dd81ef00c6 0x3ee13f86a703f2 0x9fc5f78029041d)))))) (q (q (q (q (q (w 0x191c0ef80610bce 0xc6a014c1ef01f6 0x1acc33241f9822e 0x125c0c289950552) (w 0x286404383a907ba 0x101c41881e300ea 0x135c419801f097a 0x2c45f784d5104e)) (q (w 0x179c0ce877f04fe 0xd7432381df00c2 0xa40fc81ef01f6 0x1d62cc8b108053) (w 0x73207dc62f0b4d 0x25c06a814b0b4e 0xda06ac10f021a 0x2e41ab82630c32))) (q (q (w 0x26c4754037817a 0x144c02c410d831e 0xd0c28f410f8a1e 0x1d94149872a8297) (w 0x19740ce822a83c7 0x7ee2728a0c83f3 0x2ada0fcca1503f1 0x10641e08507090a)) (q (w 0xd82107c8990c0e 0x8ae25b83290c32 0x1c343828c51179d 0x21e4107822a8527) (w 0x14a4247420f8aa2 0x83c1948ab70c2e 0x54c21f420f9132 0xaee5f183568457)))) (q (q (q (w 0xc6e202857b0a8d 0x1a0fcc1f90e4d 0x282c1e14331862a 0x39c12c80ca86bb) (w 0x2edc036808501de 0x27bc4064085877a 0x129c3a24379902a 0x28cc24f8812887f)) (q (w 0x121607a85a88903 0x12de0b883db01dd 0x13961f3857118d5 0x13342938ab908d5) (w 0x141c137451f88b2 0x123c21345518a16 0x6740cb8006884f 0x179e19683108b53))) (q (q (w 0xc820fac1f509f5 0x16ac4084321879e 0x191e567824c8b57 0x128a0a2c14511e5) (w 0xf8c256465d9466 0x264430870687c7 0x1d244df875f0446 0x1d2a256c75b1622)) (q (w 0x17bc2568b41123e 0x14fc2628b190cde 0xa6c3a646a78eb6 0xe2c3ab46b38e4e) (w 0xe2e28b8a550796 0x1b062f5885112a1 0x36a1c5c6c70715 0x1d5c2ca86c587a2))))) (q (q (q (q (w 0x29e43a88047060e 0x264360838b0686 0xa0c3a589790e0e 0x17ac2e088510e9a) (w 0x1a9c35984ad0bda 0x1d7c29f84c50e9e 0x227c3b1438b8eb6 0x15f44bc44ad8ae6)) (q (w 0x1a9e55b87568a7f 0x1d6a359ccd70ec1 0xf8422586c18276 0x226435346c984ca) (w 0x12a425646a789da 0x26543ad81650afa 0x148436486a70cca 0x296c2c846a78afa))) (q (q (w 0x13b422c8b47156e 0x1a8c44c8859099a 0x14844c086ab0c62 0x1d4449187568d93) (w 0x1ab432d86c909fa 0xfec09c875b1302 0x120c13e8a8f0e96 0x1d342be86a70e8e)) (q (w 0x1acc3af86c70a42 0x1d8c59e874c8273 0x4e63af87070272 0xc9459f82a905f1) (w 0x25e43a6427d8a42 0x4e638381390ebe 0x19c2169c2c505a5 0x19d41f786830d6e)))) (q (q (q (w 0x14841af8b8310b2 0x10aa27ec1b5099a 0x2b5a338c561028e 0xf641bf46a787b2) (w 0x145a368cac50d9b 0x1d7c3a686d98afa 0x2040368c208db7 0x101c22b83bd176e)) (q (w 0x23c04c872702d6 0x1d5c05e83d1110a 0x11c19987470eb6 0x1b7c36887568dbf) (w 0x1d24130857d0272 0x1b7e3af874d04b6 0x26543b18af50cc9 0xd0c3ad84fd08b2))) (q (q (w 0x1b6c36f87510952 0x9843a382090afa 0x1d7c3a6825b0e92 0x1d7a36dc75f07b2) (w 0x15f428d46df87b2 0x1b6c3af874d0dc3 0xe2c33b46db8dbe 0x1b6c3b0857d0b02)) (q (w 0x1d34130874708ce 0x2df43ab46df8ebe 0x134c26c46e58ea2 0x1d6c25486e489a7) (w 0x145c28d81b50dbe 0x15f456b87490272 0x1d7c1ec874d0ebe 0x1d342be867689b3))))))) (q (q (q (q (q (q (w 0x1b7e3af86db0ec2 0x2b543a3838b0b01 0x1b6c3b084d906fe 0x1b7c3af874d0afa) (w 0x4a21c5c75f07b2 0x1512094c29508ea 0xa6e14d847589a6 0x16fc2e888e30ead)) (q (w 0x11c09487471636 0x12a41e587510742 0x96c5298ad700ca 0xa6c393838b0272) (w 0x4a63af85310d66 0x2d42cd82bb0c71 0x2c6c58285bf0172 0x1d440da804707a6))) (q (q (w 0x1d3c36384a9069e 0x4e404c838b0ebe 0x63c13144d38412 0x6d431c8b050316) (w 0x13661e980470412 0xc8c18180f908f9 0x13641d08955067e 0x2c6c2df859b0ba2)) (q (w 0x1d3c3a8804707a6 0x134c09c80990716 0xa6c3938aef0e92 0x4a43af85310d66) (w 0x1d1c14a84748253 0x4a629886b30252 0x2641c581511999 0x242a14dc7570272)))) (q (q (q (w 0x1c9c23ac5310d66 0xf743a8429b8536 0xa6c3a48ad70746 0x26fc3af85310d66) (w 0x4e41c581510252 0x8ba094c4750e4e 0x1acc56a85470772 0xa543af82610a62)) (q (w 0x4a63a681290e8e 0x157a14ac34f08f1 0x29542b687570412 0xa6e3af8139069e) (w 0xb4a1dcc1b51331 0xba432b8149128a 0x238c3b187490c42 0x1d7c3ab889f158a))) (q (q (w 0xe2c1d083d30e9a 0xa6c1998139008e 0xdfc12d84b48537 0xc8c3ab832500ca) (w 0xa6c2fb85d112aa 0x11c1c583d30e9a 0x93a14dc75f0272 0x29e44a88a5d1206)) (q (w 0x5a433388631546 0xe2444242e9899a 0x1d8223ac5a70126 0x134e3a381290d82) (w 0x25d214dc7470536 0x54426cc727155a 0x8641c5813912d6 0x1d343af829b04c2))))) (q (q (q (q (w 0x157c1fd84d88abf 0x86409487610716 0x1d7c14d874d04c2 0x1334278850489b3) (w 0x18c447180650eb6 0x19643ab88630c42 0x1d3c26c86550cae 0xe841e981290ec2)) (q (w 0x98409c80470716 0xa6e3af829b0e9a 0xa6c3a88ae70ebd 0x2654535899889b3) (w 0x2bbc231875b036a 0xa6c3a881290ec2 0x9843a3825b0e92 0x2f43a6875f09b2))) (q (q (w 0x136412d87490272 0xa6e3ab874d0ebe 0x1d6c24f81c71705 0xf7447785670952) (w 0x13663af81290ec2 0xa6c3af84ad0715 0xd3c27a847889e3 0x195c262862109e2)) (q (w 0x33144b58b970eb6 0x13643a883d30742 0x4e439383fb02a2 0x96c09487610716) (w 0x1d7c14d85730ec6 0x12f40d283e489b3 0x1eb400581ab0932 0x12b412d834f0896)))) (q (q (q (w 0x29c43af829b0716 0x136453887470d82 0x1b020d2c1290ec2 0x1d1c0d288ef0952) (w 0x1d8412d84d914e2 0x6963a6875f0252 0x29e42c1850b0329 0x199c174846d08e2)) (q (w 0x12d422541959546 0xe2c3af889f065a 0x1d7c5d48763034a 0x265442d89ee895b) (w 0xf742b344b5836a 0x15cc25684d289b3 0x2b0a256c29b0ebe 0x14c44f44f18c52))) (q (q (w 0x1d7c25a875b111e 0x4a43b0838b019a 0x13d60d287490272 0x119407c84bd07c9) (w 0x24c2d344658356 0x17ec08688eb047e 0xeac32181890bde 0x1194191832d1862)) (q (w 0x2f444582b109a6 0xe2c3a78757079e 0x1d2409c87470412 0x1d7c2b98763034a) (w 0x1d8c3a384f50536 0x12b414d85110ae6 0x3072256c74d0ebe 0x1d5c1e780bd0832)))))) (q (q (q (q (q (w 0x1d8409c83fb02a2 0x1d243b181290716 0x25d43934139834a 0x10bc1308139151e) (w 0xa6c256875f0716 0x89447741298252 0x4e62548b210302 0xa6c09485730e99)) (q (w 0x60c13941298ebe 0xcc41de4181877a 0x2845a783608307 0x13340ca41a591be) (w 0x6961cb81a4832b 0x213a14dc4b10a31 0x4dc01d433193d6 0x85610a8bd4826f))) (q (q (w 0x3600680150399 0x2e449a841d0269 0x13144a3821a826b 0xe2e1d588cd0312) (w 0x4d2256c3fb11e1 0x141209ac14f0562 0xb2421544d38866 0xd9a27ac5610ac6)) (q (w 0xf4c390455f8a5a 0x18a60d789988acf 0xe5231cca3f0f75 0x2f2407543958a5a) (w 0xfac22140eb81d2 0x1b0620b8b228d67 0xd5a359c6b30889 0x1ee2363c58b0182)))) (q (q (q (w 0x1b6e094854702c2 0x4a236fc3d90a35 0x15f436f46e58532 0x1bb655b87728dd7) (w 0x27ba377c25b0a39 0x199c3118b8d038e 0x1dcc55b86b50d72 0x15f43bf852109da)) (q (w 0x96c474877d0ae6 0x2a84254877715ae 0x13f2377c76d0dde 0x1adc2768521156e) (w 0x1dda379c35f0cea 0x188c28e84a906be 0x1db43b98ab70d72 0x14842be86ef0eca))) (q (q (w 0x15cc3bf84ed1182 0x1bd63b684d90a36 0x14cc48183f70955 0x222443186310d6e) (w 0x17e41e3863b0c7e 0x222c20c83cf0562 0x133436c8521017a 0x2a843b9876b0d96)) (q (w 0x99438486ef0eca 0x230428b44ab8dea 0x125c0fe82728bf3 0x222435b8ab709ce) (w 0xf3c05e85c5078e 0xc8c3b98aa70832 0x11942be82eb05ca 0x1484255877706fe))))) (q (q (q (q (w 0x1bbc3b2876d0a9a 0x17e437a82650e12 0x15cc28b43c79542 0x2a841e384978efe) (w 0x139c01b8522878f 0x19cc2ed89390d4a 0x1dfc2b981b50be6 0x1dac365867306be)) (q (w 0x149c1088596806f 0x1dfc37987728957 0x61439442898512 0xb943bf8b8307f6) (w 0x9fc14485730afa 0x1c2401b84ab0b8a 0x4a422c81b504ca 0x1bd41e386ef0eca))) (q (q (w 0x5845fe8a48806f 0x24a42e2812918b2 0x6161af867b0bf6 0x584144cbff1491) (w 0x6143bf81290532 0x1d9401b877d1182 0xd5a01bc3c70dde 0x21d405c80bd0dce)) (q (w 0x61627681b5138e 0x61433a86b70dd9 0x616365852109da 0xc9c20e861906ad) (w 0x1adc4e38ba3156e 0x6142fb85f50c46 0x1b2c460857d0a42 0x1bbc3b282650e12)))) (q (q (q (w 0x12a424b84ed0dea 0xf1c01b87770eda 0x1db401b877712ce 0x61661e8128806f) (w 0xdc3b4435f898a 0x1da21e3cbab006f 0x292224bc51b04ca 0xef2291c4570806)) (q (w 0x2dac05189fd18da 0xfbc1fd872902c6 0x1dcc1e684191676 0x1dfc217852104ca) (w 0xe8426685310666 0xdc3bb84971182 0x17e62b987688b2f 0x1da22cbc4970b2e))) (q (q (w 0x125c2cb863b8afa 0x12c0de88d8892f 0x28c077831100fa 0xfec273872902c6) (w 0xf3420c8b3b1586 0x14841e38773065a 0x974199877f085e 0x18ec1d084cd0a62)) (q (w 0x17e401b8c6b1182 0x125e3bb849718d6 0x167c31080831611 0xe84599865f0cae) (w 0x2b0a041c04707a6 0x1b2c48c80830376 0xfbc01b83a10ed6 0xf1c30183f707e2)))))))) (q (q (q (q (q (q (w 0x1da42b9877f0a42 0x125c384876b0d96 0x1ddc01b88c1099a 0xfbc22740838c76) (w 0x1adc29985050aaa 0x6ee29086a90d0e 0xac40aa8b7106ad 0x142c0e3846c82ab)) (q (w 0x3740aa89870482 0x11c1e880bd01b6 0x1a94131415594f2 0x9fc09443c78472) (w 0x1dca227c2f704ff 0x170c2fa866902aa 0x1c243b586cb0376 0x6ee3bb84cd0eca))) (q (q (w 0x2f406e8149089d 0x11c3b4877307a2 0x165e3b282a90e12 0xef41f78b530785) (w 0xf4405e80db011e 0xcfc1e889fe8bf3 0x19b431285010672 0x11c0c983071686)) (q (w 0x1dcc1e883c28673 0x29e41e387090aa6 0x16fc30386670b36 0x17142cb85b90b76) (w 0x1d94384876b055a 0x14060dd8777099a 0x14844d88b770bf1 0xc0c2668047139a)))) (q (q (q (w 0x1dac3658773060a 0x163a2a9c7770e12 0x260c238850b0326 0x1af435a85fb0cce) (w 0x183c1c64597899a 0x81c19f861d10ae 0xf44211841f0672 0x154c2cb89b10ee6)) (q (w 0x13f40dd84eb0a02 0x1ddc3b2876b0d96 0x11c041876915ae 0x6ee24b8709006e) (w 0x81e09482990635 0xda19cc7690efa 0x1db220fc76d07ba 0xc943b9442387ba))) (q (q (w 0x9ee13d8038892f 0x1dcc1928625141d 0x154e2b988e48a03 0xafc11e82110ecd) (w 0x294c3b245978552 0x140433c83511126 0x1da419985730ee6 0x5444d3450188ce)) (q (w 0xfc3b387290422 0x158c15482c7057e 0x14542a98765017a 0xf2c3b9832d0356) (w 0x15cc09480470666 0x154e280803f8ed2 0x7a402f89dd09c1 0x26e403582c900ae))))) (q (q (q (q (w 0x313409382f705aa 0x1412270cbfb052e 0x17e626684ad1482 0x17e43be82990511) (w 0xdec1bb84e10e52 0x1404094855309ce 0xf2c2b980cd08ce 0xa263b483a10666)) (q (w 0xcfc181849704f5 0x195c1c286210646 0xf2c0a884ad07f6 0xe043be80470742) (w 0xa243bb87690252 0x15c00e805c84f7 0x17c26e83a9010e 0x26e403582c903d2))) (q (q (w 0xdec1bb812705ee 0x1d9419980cd18d2 0x1ddc556812905ea 0x15cc13d87290512) (w 0x1d94634803f0ed2 0x4a413d872905ea 0x10aa00ec7690ae6 0xfe12d82d3028a)) (q (w 0x761ec801d0845 0x16e416f860706b9 0x54452480dd17fe 0x2fec27a872906ee) (w 0x2f41e8877d0672 0x1d9428d8ac5008e 0x1da42b9803715ae 0x2e5c5564057803a)))) (q (q (q (w 0x52463e405d899a 0x1ae06d80dd011e 0x141427385970ac5 0x16e42df88570c62) (w 0xddc27a40878742 0xccc043806b189a 0x12b2043c777099a 0x21c39481511702)) (q (w 0x1ddc02383a100ba 0x12540af8522810f 0x165c1ae41458942 0xf442dc88570c0e) (w 0xe9452441e9817a 0x15940a284290076 0x29d20a2c4950942 0x1d9c2f982110a4e))) (q (q (w 0x51415482bf0b2e 0x7a406d80dd0206 0x11c05e83d10e52 0x17c403541e9958a) (w 0x101c0a282df0b2e 0xdfc02b808703d2 0x1d9405e8047158a 0x15cc1e88ad70a36)) (q (w 0x7401b83330ed2 0x2cf4384401d8ee6 0x3aa00ec769003a 0x2dba01bc3c50166) (w 0x15e15885850b4e 0x180a035c34f08c9 0xac43bb80878bba 0x2ee4445841900d6)))))) (q (q (q (q (w 0xccc3b586cb0ee6 0x1dfc20f83a1046a 0x133427840eb803a 0x1dfc290841f0742) (w 0x12f40d54145803a 0x13dc0a2877683d3 0x3aa0a2c3af003a 0xfc44f140eb8646)) (q (w 0x1adc4918ab707ee 0xac430388890ca6 0x3ac3b9888b1862 0x107c1e9876b0d96) (w 0x230400e877f0a42 0x2454043877c81d7 0x1b2c06e81510e52 0x11c1d083d30ed6))) (q (q (w 0x290c20f801d0efe 0x1064158806b0eee 0x1dcc1968bb91116 0x107c1e982350666) (w 0x21e075801d0efe 0x512041c44b0105 0x1da412d80830a1e 0x107c1998bb9065a)) (q (w 0x1dfc46087730832 0x21c2e240eb803a 0x743bf80bd154e 0x1743be40878ee6) (w 0x33415c8b9305e6 0x3ac12d80650eee 0xccc5dc80870eca 0x743bf8769083e)))) (w 0xbb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32038969383678879673139204),(1,9334921798841735159961),(3,1327236),(4,84628386437720248095547414),(5,77682671442750254937022566),(6,162730271219717),(7,1459221259950268425),(12,97934355033536117044846642),(14,140204444123188),(17,945892580172179104599559045151),(18,136350516134029),(19,125357748953229),(20,9371815286988483043454),(22,819744746271850524),(26,196819494387719),(27,56828878315511174274673999208596037702),(28,1121522214451314790),(29,11678236816),(30,106115691405456),(31,1148554807130644577),(32,16711630906),(33,84628054328772927114387461),(36,51513588684954347095780491720474542084),(38,314474552304847726563335512070),(41,1121522214787137688),(42,109960827576452),(43,6287861433851596879118216403664900),(44,1139547610493157429),(46,9187320820800231473177),(50,1153058409173942374),(51,119697676230352541602906178),(52,27179335686),(53,9372067511659037900902),(56,16980484269),(57,106115691372688),(58,37782916814591226563436580),(60,9445732883617782431840),(61,459396851423264798),(62,869295343665283174),(65,77682671361667318493790260),(66,544758906991466359780726218900),(67,9187289249970288754713),(69,427414925790639929054189556803002207272983),(70,15237235799160585879571),(79,163418362088262686699541282820),(80,14648101939498054819846),(82,1116992224263086229),(83,9335174018563078201497),(84,616552174718625217716593360955),(88,869298094726373546),(97,163424406938735201178414628868),(98,421964425521693604898524719820097372340228),(100,10604445847),(101,12215107735),(105,1139547610292093120),(106,402941511894386613499321285442430080008204),(108,136355079848039),(113,4686035998007800348701),(114,169328347652115),(117,9482747950811319115828),(118,139654017171559),(124,1044943977416269926),(125,46524947464101005983232441995436818436),(126,15369347237),(134,1387138925356851205),(135,1157564209167015989),(147,106114550341789),(148,172),(150,14094726672420039966751),(154,130881457555898974932819993),(155,95668317380752),(156,1121522214786998420),(157,8389435445),(158,10403119255),(159,422001312835917517456694504643006971297796),(160,14966546529),(161,136350314733717),(165,9408960984412958433382),(169,148635282256887814),(170,32521868427255716813253420282477251564859063214086),(172,12148031637),(173,106114550341785),(174,15385147566807594008612),(175,106114550341728),(176,1153060608599924909),(178,136904768495769),(180,3416373),(181,106113677893728),(182,869295344202227814),(183,1135007168433930293),(184,106113677860960),(185,77380661164111953577386080),(186,563006585048571954),(187,1121498024255889462),(188,14093884498193163231319),(192,66498889928031742979252372),(193,990910678767517844),(194,140754468831419),(202,69292256571962203366902509892758872070),(205,15369412773),(207,1058471819668267181),(209,1711436586065559629),(210,114859316620725417542918150),(211,10920936402533539414041),(212,102816485318789),(213,130857454583910),(214,869298094726373530),(219,767553956632040318285188898820),(220,1324114369164140578),(221,616563056305641568365552861236),(222,100616522457190),(223,100617059360870),(224,100067236438178),(225,7010609527556194615399),(226,100067236438119),(231,63473212966836086050864858483344523270),(232,29319845655356232048025625),(241,7121271974842505527324),(242,71335294169250961680523367),(243,1387210952025743396),(244,1067482319873949798),(245,93096623027622779346518041),(246,12886253717),(247,102815948365981),(250,9372022445424516563084),(252,846777897163391004),(253,262472306053458114634186244126),(254,12215214247),(256,16040419431),(257,1026875694313054231),(259,16980123744),(263,37726427249775362689528655533120538207825244446770),(265,14499438109751106387972),(266,1396146123604926483),(267,1878068121601269795),(270,1153058408301273142),(277,7139648369266160711189372808134662),(278,1121502422705283236),(289,255045269358192318780159606806),(290,127556637737062),(291,1589822351414583318),(295,262473817026188621641226010630),(296,9187347846252058746983),(298,10604470301),(305,2435217934402541772804),(309,74960337634153570848030872),(312,11585104749883287748634),(318,42539210825781108881154175384670511142),(319,12953559227),(323,102816485245085),(327,99135717629535929439035400),(329,684629060869128216),(330,1121526064956866662),(333,1117023564774047846),(336,139104060407995),(338,12101681153886296547396),(339,9482766001496397414553),(341,1783460091014864902),(343,1153058409173778534),(345,283758665985671174),(349,2435208928852889976838),(350,13221798050),(352,102815948316813),(353,945856314500794245990709149798),(357,1144039658134413365),(362,8117414164280642871429),(363,436896994691325960),(364,7084410014100092182686),(365,1860056472005361702),(366,7121298999747462537369),(368,114912388055181),(369,1121527164468248678),(372,8458074320261523854266327153975302),(378,9445854468161660100765),(389,1459208065542299652),(390,63477776521376307995777071419769462790),(391,1071984267951915110),(392,130855172620390),(396,128108474212454),(397,139101174464608),(398,1044961021390069893),(400,4686035998007800078361),(403,179226167279687),(404,179227241021511),(405,179227241136199),(406,1638599),(407,128106528039079),(408,119997251088371365229830150),(410,84930839253571485024460808),(412,98964368785460),(416,138555109965933),(417,136904835670118),(422,103366643785891),(423,136904835899494),(424,128108407095399),(425,31133492715769044853112836),(426,567488191557517318),(427,26575355910),(428,1824016129241743426),(429,238051045859381),(431,140754468429933),(432,1783483732595408962),(435,124830150736484893251297335),(437,945824577467510370866173296646),(442,130567973429475023482552332),(443,140203773485158),(444,13209012796432629547046),(445,140203772993638),(446,131407277252710),(447,1153058409174204518),(451,4686022490505775341621),(452,2435217937151320842244),(453,574473396647752528583683645490),(454,26306920454),(455,1121522214786760807),(456,106115490029721),(457,767542773809922924241444028420),(458,15975619047790081433655),(459,208915598516253),(461,106390084249003342296588320),(465,29319144589000092688818201),(467,114912455172192),(469,125907571605606),(470,869298094726135952),(475,1139547610291896505),(476,1396172513025105942),(483,732891031069144366871979696151),(484,27447771142),(491,129757741654118),(492,16711884896),(493,14563876960),(497,1153058407294222432),(498,1121526064956604518),(499,136903761535072),(502,15385134048311526514714),(511,32040076413534073833144348),(512,37480611536681379310354460),(513,14832738400),(514,16980353120),(515,14832345184),(516,1153060605781311661),(520,1135028615823720545),(522,32040113316027771239546886),(527,136901277843508),(528,119687567279481713177673734),(530,26598397412078324008796180),(531,311992929976338370547667189790),(532,140202699120736),(533,14966571105),(534,1044943977416245350),(535,1157564759123951713),(539,115154870340786686196981849),(543,9371846795138746294300),(547,869297544701911193),(548,1022608594833284245516976848983),(549,1121522215793655910),(550,141302076940384),(551,1153027620231143584),(552,8191345279406278180960),(553,9445732885817342558304),(554,1157564759124410465),(555,9445723876418527690848),(557,30529029805961730265759748),(561,140754200109158),(570,16783288462254394113628297625021251588),(576,76167012572642653699121188),(577,136901815607449),(578,126032693635821714953895955),(582,1837526928123854914),(583,1769972933713297474),(584,1139547609687924923),(585,574464024742509861653361123381),(588,1044943977483362406),(589,37782916814591226429079572),(590,9150440845656489754726),(591,572025879065829412),(592,1153061708111528038),(593,828762947690102886),(594,7010609527556261994599),(595,7379400260851591815196),(597,1878069770667384887),(598,106390084249003342497554457),(599,900825487114035297),(602,4686036001307274698805),(603,7121271958905895845984),(604,1139536614571647149),(605,564561110182453760571430117401),(607,1715931938080473125),(608,309514329667000428255363964953),(613,1711436585059000412),(617,13577299093589378981981),(620,136902688047206),(621,140754200363104),(625,6715317461001894592537),(626,1148554806459310176),(628,196819762864198),(631,7748573753404834130117799375478804),(633,106394807173989743696027673),(635,9371990950465372717158),(636,127556637212711),(637,139654017663150),(638,633890586794409892031060770871),(646,188574432247858),(652,130857454600294),(655,563006585048694843),(671,136902150922336),(672,136902084042905),(679,226506173767733),(680,1414184712981143578),(683,76775977073485650749866037),(686,1117002670965719143),(687,15238055509823473541175),(691,1116976276981882953),(694,140754200092774),(696,141304358969440),(698,141304358510688),(699,3911115109378759573510),(701,141304224292960),(702,141303955857504),(703,120959769190533),(704,140754468438112),(705,22972247214591635689095172),(706,1765480877145907206),(707,14499438098204019703812),(708,12618036868861905264713),(709,14647012050793696116740),(710,1031445275443667077),(711,93694186269604907522924548),(712,886398317388842358361559384070),(713,2150187987981889525463080228667396),(714,3210030725094244016132),(716,11400650846886330859556),(717,3481897),(718,9335047902371355238421),(719,3547417),(720,15237708729900702588978),(721,762591013431325901414138429444),(722,136902151168096),(723,2435217937151656345604),(724,12148121765),(725,1117002667274330209),(726,128452353245149422426816524),(727,119697676230361338300080194),(728,17946545552251550368166691031797145606),(729,237502699683890),(730,115457101795691439982034950),(731,869295895434412176),(734,10367507069171057033241),(736,3514649),(737,3449113),(738,1523770),(740,3416349),(742,846779546565206189),(743,3547421),(744,3481929),(745,118488824206730202613997574),(747,9445854468161995538585),(752,3547433),(755,130855306838118),(756,4686035995256739479588),(759,3547445),(762,3449143),(765,3547447),(766,3383611),(767,3416379),(768,495452590638030901),(769,21104029986856292911396497556418797574),(771,3383639),(773,4686026979262263967750),(774,3219781),(776,262470491963644302907209203716),(777,3252549),(780,3252551),(784,3449161),(785,3481959),(786,3514697),(788,1396207697397194774),(789,13355991172),(790,2435123356610873835524),(791,84628386437721347741392904),(792,3481969),(793,139104932921440),(794,32039854976034099578814468),(795,103366643851437),(796,14094177233268051001403),(798,314466089676631054858192158745),(800,7416460412974904975462),(803,855785096552390808),(804,2150123604822501335320604474130436),(805,125907840114851),(806,9445602263284059578464),(807,38388006895661207953637405),(808,125355198283876),(813,3514721),(814,455617248827590495445793300553),(816,3726490030008443256840),(817,869298094726267024),(819,3416421),(820,3449189),(821,37783433332437439971098660),(824,1153061708312862817),(827,140754468831328),(830,100066430844982),(831,1396148323769114649),(832,89070643478552),(836,138549337817212),(837,1144035809843478556),(840,563017030208028722),(841,9372085537051992498302),(842,4612172439626294001684),(843,1715930838434611253),(844,9335047902380416262300),(845,1396149973036736550),(846,11437409201753074081823),(847,871613154393576503571420618821),(848,1026906480504512540),(850,1333121017589211141),(851,1153058406758015072),(856,11400659861782771015767),(857,12986944727089064575008),(864,1720444884026663003),(866,84628017435269385861365768),(867,215421516140974792354803269636),(868,38388006922709197151232006),(870,1153058409173270624),(872,633900564195426890571334475801),(873,1860056472005042198),(874,980554900165229994935591370758),(877,1153060605781311516),(879,140754199969888),(880,1121515067424571488),(881,123615100264523036400721926),(882,16980123837),(885,136902151176288),(907,99135717674576324699168836),(923,128656551936028),(938,99139185689488727728644169),(974,1860088912900251715),(975,7969822202239789465736),(977,11474446824332237398038),(982,136904768544952),(988,139103926198300),(998,128657692524572),(1007,4612235513113438879797),(1018,139104865829085),(1022,1917132),(1024,56826376431345803499569292),(1026,9445877019145481330814),(1050,106389051204313617468227613),(1051,12986944725439058542621),(1052,12618009843414642122777),(1053,108210298300744259745538086),(1054,103366643761308),(1055,15089733908562725355524),(1056,208915598770235),(1057,3449141),(1061,7379517354441903448118),(1062,169328482099220),(1063,169328750534692),(1064,3481957),(1067,3383607),(1068,3383655),(1069,2941285),(1071,140754199969945),(1072,140754199961753),(1073,3416445),(1075,169328750534676),(1077,169331569106994),(1078,140754199945369),(1080,106390084249006641569308697),(1081,8707732492637753811089),(1083,99517413490845),(1087,101167217803417),(1090,250090486333058890005139849224),(1092,3449175),(1093,4685909891718998056985),(1095,1630311),(1096,106390158035981836828803097),(1098,129757741818020),(1099,105565264322709),(1100,3383679),(1101,3137893),(1104,563017031013466192),(1105,125905692557461),(1107,136904768422041),(1109,140754468315293),(1110,127558718529700),(1113,15906676909),(1114,15705350341),(1116,3137889),(1117,314473646274705433077383626832),(1119,1153058408301519029),(1124,29319919527920164951162950),(1125,12886229124),(1128,1031430429889437869),(1129,127558718398628),(1131,1121522214787023001),(1133,16644325508),(1135,208915598630941),(1137,99135717634043377827258376),(1140,1139547609419489464),(1146,208915598639163),(1147,127558718169252),(1149,846776247359135892),(1150,1139510223138218132),(1153,1711436585126076507),(1155,869297544769233046),(1156,4686036004055584038967),(1160,1031445275444060308),(1161,486445391383273522),(1163,14093884496543493054526),(1165,1148557009912299708),(1168,1139539910891774116),(1169,12987079838376689066057),(1170,1657394489109307472),(1171,139104932602009),(1172,1396185710385913911),(1173,279253417023684628),(1174,208915598639155),(1175,1396185707433091094),(1176,136354744139813),(1177,196266382737444),(1179,11585127269531094761514),(1180,1612349146651205687),(1184,208915733127276),(1185,1603340847884836900),(1188,16980459741),(1192,1603340847750348853),(1194,12101501009900731940872),(1196,12483518615),(1200,9335174027361385980077),(1202,10330613570575324618772),(1203,1153058409174204617),(1204,4686022490508191580210),(1205,12986944727637813362713),(1206,1157562001888608352),(1209,14966800539),(1212,140754200043673),(1213,1612358492500041798),(1216,208915598884965),(1217,1603350193599430724),(1219,11437373172956055093273),(1220,1387164214258737172),(1222,169328482099236),(1224,4612235516962333802532),(1226,1603350193733673013),(1228,1396146124611698710),(1229,26598323611591230288461832),(1230,1603336998922854436),(1231,842272647731773588),(1233,1711437685778554909),(1234,1711436584387567645),(1238,84628054391824420939399176),(1239,66497856833785376866992273),(1240,1720444885033271358),(1241,12618009845614873600070),(1242,1387141124380196884),(1243,4612172462718655569956),(1246,1396172513494884405),(1249,7969714099905477402633),(1250,208915733127260),(1251,1612358492499787831),(1256,1026904281481256984),(1257,1058450378654703789),(1258,38388006895661207014055961),(1259,139103926198464),(1260,1058441031329284259),(1261,855787295844180131),(1263,127250806195233414371901460),(1265,38387490355314592152010758),(1266,7464241203558111106460424348090374),(1268,11437733474670140080153),(1270,12618144956902162227225),(1271,1612358492500041766),(1273,1044961022195327139),(1274,7121285486199130292377),(1278,12215083159),(1283,105556807458839),(1284,141304224751712),(1287,1477234008990990361),(1289,1612358492500017190),(1290,846777897163530403),(1293,141304224751742),(1295,38387305919409498479935494),(1297,869295345544568996),(1298,4685936915517530628169),(1299,238055474888712),(1300,3800484181233600225330),(1304,1720444884832018494),(1305,572013784035156041),(1307,1121499673590669476),(1311,14093884482798926413883),(1314,1139541010067857462),(1315,101167352037528),(1317,267425577478586144759210360900),(1320,15705145536),(1321,1153058409375342775),(1323,9445854468161995727008),(1324,140754602025023),(1325,1720444883153936415),(1326,195720251220004),(1327,1720444884832018526),(1329,138550613155964),(1334,227057338966066),(1340,195720318328867),(1342,864793944940249125),(1344,12101951369863938777096),(1347,1860035030454681622),(1352,973113960601628158516812464134),(1355,5755861582041005146140),(1357,1603340848153272388),(1358,141303955308640),(1359,69825901060151),(1361,1387164214124290067),(1362,1148554809747972280),(1363,4685909891718796730393),(1364,1121496924677243028),(1368,9408960980014106779808),(1369,169882935853115),(1371,14093884496544365551703),(1373,2892057),(1375,886458769325233850864508526642),(1377,4686022494357153366096),(1378,463918595274367001),(1380,1932095923094741014),(1381,118753497489429),(1384,10330573015638689914885),(1387,1153058408301600951),(1388,215510050996295),(1396,1148557009912447166),(1398,4685936919363606429718),(1399,140754200338633),(1403,1541641414099331304270959623585796),(1405,15705120965),(1406,169882734575666),(1407,11400551756147777265689),(1412,10330613570575525945364),(1413,3800484172986658897940),(1416,169331569123381),(1419,4612122917624928198726),(1420,1603340847884836917),(1421,10330613570576935264281),(1422,129757943210201),(1423,15385147566806989709348),(1424,136904567234724),(1426,14130642861308324216864),(1429,16979959965),(1431,114861087508179586625798212),(1432,13208364209365737611302),(1433,12986944728738331959328),(1435,103366240927781),(1437,309521886043776935682948923472),(1438,140204444229785),(1441,1603350193599184932),(1442,208915733127269),(1443,13577375654783446949961),(1444,238047824592932),(1447,25502392427),(1448,16980574445),(1450,1148554808674230453),(1451,7969822190145161560073),(1454,1139531665762648237),(1457,208915598680141),(1458,4501469480276248158258),(1459,208915598680155),(1461,7969862735736215904406),(1462,1396146123604959251),(1465,136905037226185),(1466,4686022490505775341590),(1468,31133086873886977576714262),(1470,3800421132487614578713),(1473,4686036001307275001894),(1474,209468038537269),(1475,4686035998008136106071),(1478,1603350193733672996),(1482,563017030543646756),(1483,4612172460518357049369),(1486,815240603197677592),(1487,684603773108674584),(1488,106115556360220),(1491,1153058407294967991),(1495,990910678767403141),(1497,1153060608600219836),(1498,136345952133193),(1500,7379508347242648707124),(1502,10920936402533539414021),(1503,16644940005),(1504,84628386433217747979804692),(1507,1058449279075852442),(1509,196271013642290),(1512,36875853451931893033746457),(1513,119307481849884),(1516,16644915404),(1518,139103925928109),(1521,14647012061240331747334),(1529,252559717282665236499808698372),(1530,1139539363417735222),(1531,1878069770264682516),(1532,1396185707433091110),(1534,140754468577468),(1536,1333121018595950600),(1538,9445854468162129985717),(1539,14093884498192760496190),(1540,99517413482653),(1541,1860056471669530677),(1543,7084234328078516035639),(1556,139102986404013),(1559,7969822190145161535621),(1568,65289410679057909309161617),(1569,1062975419295572101),(1570,129757741424773),(1573,1135013221654036508),(1575,12617996333166656741407),(1577,871539107576440137292622045205),(1578,15385147560757058314260),(1579,196819964190787),(1581,16980484288),(1582,136351589965989),(1583,139103053545659),(1584,314468810017979609205023719430),(1586,195720318328899),(1588,6641291777432923570201),(1592,9150616505835381342361),(1594,12617991831216364118086),(1597,8412706208290255831181),(1601,1134975279509479447),(1603,7084369449262147657753),(1607,9298059802902398820449),(1608,15238127531680229376025),(1609,136351589875861),(1611,169331569156149),(1614,140754468815036),(1618,1153060609472299181),(1621,477431044296507422),(1625,102266795630643),(1627,125907236135076),(1632,84633957394964006148743193),(1633,563000534916046868),(1634,4612140935320965455897),(1635,1387138925356883993),(1636,1058473471150235812),(1640,1135012122008674428),(1645,563005482718371890),(1649,1612348596895391799),(1650,84631891359627749068316692),(1651,1148557009912004761),(1653,84628386433217749590450201),(1655,130307497394349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451551 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16520a2c2f50251 0x9240d781cd031a 0x37456882a90166 0x22642cf85e10ab2) (w 0x54422186530cbe 0x1d9c29681450e52 0x1943bb804700ba 0x21c3b2825b01d6)) (q (w 0x1dac3b98bb90832 0xf4c1d083330ed2 0x17600e877f083e 0x1da402e89790e11) (w 0x21c1f08082810f 0x1da402e870904ca 0xccc00e877f1772 0x249c3be405d883e))) (q (q (w 0x1dcc3b281b504fa 0x9941f3817115ae 0x1dfc3b4805d0afa 0x4a2041c41f003a) (w 0x31a43b240879886 0x1742be83d915ae 0x20c384841f0ed2 0xce41ec81ba8107)) (q (w 0x1b3400e877f00ba 0x1da402e857d0106 0x11840d98a128107 0x6ce041877a81d7) (w 0x6ee10882ad126d 0xf020d1c3f70345 0x1b042ad8509041e 0x106444c8607156e)))) (q (q (q (w 0x9266278576841f 0x313a13dc88f0691 0x494221427d8836 0x56411742898836) (w 0x8be1308291142a 0x1c3a169c1bf0075 0x24422d42df8a82 0x8445e08691106a)) (q (w 0x1e0c0a8836315a2 0x2aa43978411079e 0x196c1d988770f76 0x14cc35786ad0b3e) (w 0x1b5c2d483ef099a 0x1f1429385410e1e 0x33bc44a42f5845e 0x16a417a87bf0673))) (q (q (w 0xd340ac422f845e 0x10217ac285133e 0x8be2d482f5045e 0x160217ac45912d1) (w 0x1a4c2b58ae90ce2 0xa441794349853e 0x743dd857304c2 0x2f4094823702ea)) (q (w 0x8241a4801c846f 0x215c2b58129157e 0x27bc233837908b2 0x216449c84e7036a) (w 0x7414286368693 0xd7610882090b8a 0xd7411d82a9046d 0xde41a488130252))))) (q (q (q (q (w 0x119c05e885710b2 0x29e41314237836a 0x8ee0da86a5099a 0x28a43b982a91809) (w 0xc9c2bc82991312 0x7340d387bb01a2 0x98c1098619031a 0x8ec409838d06ae)) (q (w 0x179433286a50252 0xc40da82370bb2 0x2e605e87cf0172 0x84e3f0857908c5) (w 0x26243b9826109b1 0x1334236866f0bde 0x63422e82131026 0x3443dd88110fc2))) (q (q (w 0x98c0c681cd008e 0x34605e87cf0d4a 0x213a0c6c22f0251 0x66409442139566) (w 0x24bc1fb808a8333 0x148415688f51082 0x17942fe88570412 0x193a045c8430d52)) (q (w 0x14841b3422f8412 0x22a11bc8410d46 0x22e427804d07e2 0x8ee0f782d511b5) (w 0x20e2131c22f0115 0x136a16ac7cf0a1a 0x3c19b43498afa 0x75c331400f867a)))) (q (q (q (w 0x287a093c167024e 0x106420e859108be 0xcde27683a1073e 0x121c247827d15b1) (w 0x155428385290c16 0x226436083370ab6 0xe841cf860710b2 0x5fc0e9427d89da)) (q (w 0x17f442182710446 0x14bc08585c70b96 0x15dc2f183f301ee 0x2ecc4a4417f80d2) (w 0xfac1ff42718a8e 0x67e0cf8128867b 0xd76262819b08fd 0x4a420280710a85))) (q (q (w 0xbca038c7211412 0x10ac2b2437980e6 0xe1659581288703 0x70a1d2c9d317b9) (w 0x12e409443a9827a 0xe961d2812887d7 0xd4214fc29f0251 0xa64204435187ba)) (q (w 0x85406242998252 0x3410a809e818b 0x69643181a4813f 0x4a210ac8f70251) (w 0x340244409996e 0x17bc2fd85e11312 0x1260da89390cf6 0x31220dcc4500a9)))))) (q (q (q (q (q (w 0x82410d884d031e 0x3140c5821a818b 0x2f439c40c58412 0x1b41d6441f8e0a) (w 0x4a21d6c9fd0196 0x4cc34e41f183e2 0xa0c0f086628847 0x75e0eb812883c3)) (q (w 0x902141c1510745 0x12921d1c5a700ae 0xa44094442b8572 0xa7614e81288523) (w 0x4a2145c28b0251 0x6840944297852e 0x6760ce81288343 0x4a20cbc1970251))) (q (q (w 0xa340944285850a 0x7ce0f98128851b 0x4a2232c4df0251 0x18c094449589ba) (w 0x7de0fb812880c7 0x4a2151c2a30251 0x18409441db83b6 0x125e26a812880c3)) (q (w 0x4a225cc4d70251 0x77c09441dd83ba 0x7560ea812883bf 0x4a20ecc1d90251) (w 0x23f4094405f80be 0x135e2e6812889ab 0x4a226dc9610251 0x26bc09444dd933e)))) (q (q (q (w 0x13864e9812889bf 0x4a2278c9f50251 0x234409444f590e6 0x143655881288a03) (w 0x4a207ec0fd0251 0x192c094450f9446 0x14be4ed81288a47 0x4a22a9cc090251)) (q (w 0xc7409445599166 0x7be0f78128863b 0x4a22b5c8ab0251 0x317409445919242) (w 0x165e5e381288b2b 0x4a22e5ccc90251 0x23ec09445cd994a 0x17c64ec81288bbb))) (q (q (w 0x4a22fccc290251 0x33bc09442c18582 0x94612881288c17 0x4a2001c0030251) (w 0x58409440a7814e 0x183e50a812882c3 0x4a231bc8a30251 0x6a4094434d869a)) (q (w 0x18ee40281288353 0x4a231fcc450251 0x2d74094464b8c9a 0x193e52281288c9b) (w 0x4a2336c6930251 0x7d409440298052 0xce619c812883eb 0x4a22d4c5a90251))))) (q (q (q (q (w 0x49c094423b8476 0x4a620d8128824f 0x154c1de82bd0465 0xf6414e8407015a) (w 0x19c60cb82bc8837 0xcb43df851f0859 0xc0c0038315063e 0x1f1c1ca8782862b)) (q (w 0x1efc4c083958d5e 0x14442938315042a 0x13741188aa90b8a 0xf642be83bd0ce2) (w 0x149c1ca8534862b 0x20f21cac1970afa 0x2a7228fc28503b6 0x128c0d7885913de))) (q (q (w 0x14d412b8a470d46 0x171429384cd072a 0x65c20487bf0a3e 0x106c2be8159076a) (w 0x2aa41ca85c4876b 0xd9a1cac1970a3e 0x215c3e387831252 0x1444293853b0d46)) (q (w 0x6a41188aa90b8a 0x13341ca8007033a 0xec43fe819f0f7e 0xed418a83ef0806) (w 0x15043e2841b0afa 0x1a0cfca090afa 0x1eea0d4c1a9069a 0x259c0da87b516fa)))) (q (q (q (w 0x1e0c16f837f062b 0x1eea1b3c26104ae 0x133436b87b302aa 0x13f423187b505be) (w 0x1abc2cf86a310ae 0x1efc5a286a90cd2 0x1e0c0cf83d906ce 0x55613087c704ae)) (q (w 0xa7c2028c5b0a91 0x9840cf81550f8a 0x1e64562881482ab 0x55436f43678fda) (w 0x5cc2864155833e 0x5542b882610522 0x5542b886de82e7 0x90452c8938833f))) (q (q (w 0x2f40da885710b2 0x171429380a88483 0x8cc05788cb069a 0x67c12b8b8d0312) (w 0x9043dd40a982e6 0x5542b880a90cca 0x67c12b878305be 0x1b443dd40a982e6)) (q (w 0x2a43df89670f6a 0xb7c1ec81550ae2 0x5cc0cf82570f06 0x29f41c985c48153) (w 0x23c04b809101aa 0x36c0838103020a 0x167c2e785e101ba 0x95c3c187b305be))))))) (q (q (q (q (q (q (w 0x8cc0ce80068483 0x12141aa43938bba 0xf0c21081330b16 0xc1c182850b047a) (w 0x29e45a1846d14ba 0x71c11f4395899a 0xe541a685c50422 0x2bc06d88cb0b76)) (q (w 0x9043378393011e 0x1ecc2a688570c0e 0x11c20d872f0dae 0x2f41ec837f0f7e) (w 0xf440cf82570f06 0x118c0b987b505be 0xe560aa85710152 0x23c0488b3701a9))) (q (q (w 0x36c0838103020a 0x16e42e385d901ba 0x1ecc05e83d1072a 0x106c39782570f06) (w 0x2a423187b5008e 0xb7c0cf81550ae2 0x5cc3e287bb02e6 0x16a40ac84dc8153)) (q (w 0x204c56287ea81ab 0x15c42c080a88207 0x19fc21340a982aa 0xc0c3dd8a9b0786) (w 0xfbc1fa83fd077a 0x181c33388630a72 0x36c2dc85bb10ae 0x149c3c187b307b2)))) (q (q (q (w 0x215c1204105899a 0x16ca0cfc6a30d5e 0x41c22d80dd0b3e 0x67c29c83f507fa) (w 0xf4408280970122 0x1efc02384cd0f76 0xf64231837f0f6a 0x84429386d70a9a)) (q (w 0x1b7c12b8783140e 0x12aa082c2df0ae2 0xc543df419f88b2 0x6d411f85f3033e) (w 0x1e0c1088a07020a 0x95c16f87c50e5e 0x89c2b883d90dbe 0xa7c14e85c50dbe))) (q (q (w 0x15c40b980a9050a 0xa140d440a982aa 0x1c0ac8bae820b 0x138c382415587ba) (w 0x40c39141738e66 0x12e43fe41038f2e 0x6a60568392833f 0x676057819d0465)) (q (w 0x2a02120c34d0b89 0xe8432b835d0c42 0xf4c023896b172e 0x10bc0a88aef0f6a) (w 0x8b212bc3fb05be 0x1b24231422d8522 0x95c3df8cc50f6a 0x10bc36b82df0f8e))))) (q (q (q (q (w 0x154c11687c50e5e 0x2aa464342578152 0xb7c2e287c702b2 0xc8c30e895482b3) (w 0x95c0ac80a8862b 0x2f020acc22d0b8a 0x95e0a888911576 0x1f143c183fb0f76)) (q (w 0x1cbc04787c705be 0xa1c26e822d146e 0x16a40548159050a 0x56414f819c82b3) (w 0xecc26a419d800e 0xa7c2fc8159033a 0x12ec5ce415982b2 0x183c0fc850114c6))) (q (q (w 0x120c0548261045a 0x6761ee80ad015e 0x12b40fccabb1611 0x1cbc3da83a102a2) (w 0xf740ce82df0f8a 0x2b404780a90796 0x7e60fc896a833b 0x16ec43189a50481)) (q (w 0x1cbc51b878319ca 0x1c16f87c5112e 0x2bc056819d16aa 0x56448d80a9011e) (w 0xecc1c941598726 0xdbc57b415982b2 0x19a4088810b08d6 0x1abc35481930b9e)))) (q (q (q (w 0x13344c08b9508b2 0xccc26c86370f7e 0x44604785270dae 0x33140cec6370f7d) (w 0xb7c14f87c50152 0xa44114829d0e5e 0x4442e2422d82b2 0xfec16f8151050a)) (q (w 0x1f14054829d0e5e 0x5ec1148227053e 0x8b43da80af1196 0x17c2057c1590522) (w 0x55457d87bb13d2 0x215c1ee82df077a 0x4e43df89810d46 0x84414f87c50a4e))) (q (q (w 0xa440578aa90f06 0x6340ac82850b8a 0x4460ac829f0152 0x6241128b8d09b1) (w 0x260435486690222 0x171429381390f7e 0xa4414f87c5050a 0x1ed2057c0af02b2)) (q (w 0x5441fd80af0982 0x17143e282df0e5e 0xa1414f8291053a 0x1faa054c0a902b2) (w 0x130a057c7b50af2 0x167c58d411183ba 0x5560ec84c28273 0x190a0acc09918a9)))))) (q (q (q (q (q (w 0x2d920c6c3c51692 0x20a0ecc2ad0a5a 0x2b143f641dd8152 0x11c44242258f32) (w 0x1f82113c099017a 0x17b42e08ceb12ca 0x2fd2114c0991312 0x1a2c1de422d82c2)) (q (w 0x1ec2120c08f0132 0x1022142c8670052 0x6440ca42878332 0x2a409d805c832b) (w 0x17611a821d0afa 0x264216fc16d09e1 0x16f406f435d899a 0x29e431640df87a6))) (q (q (w 0x17bc334810d1546 0x1a8c35786a9026a 0x15f439886c30a66 0x15e43a184cd0a42) (w 0x199452e41358e5e 0xac44f18a97041e 0xfdc39c83cf1116 0x1b0c0c8813507e2)) (q (w 0x15f419987050e62 0x118c39785790e86 0xe2c39e41358e56 0xd0c2bc8743026a) (w 0x984041820908c6 0x1d14397825b0e56 0x83e196806a826b 0xfc41fb862f13c9)))) (q (q (q (w 0xba430185bb0d0a 0x133402383a107a6 0x2544565853286df 0x5a43338863043e) (w 0x1abc2f7813e872b 0x14843ef8533060e 0xf4444243b1899a 0xef41c48739011e)) (q (w 0x11c3988303060e 0x17bc086813e8767 0xfbc1d989510cde 0x176c0e681b10762) (w 0xdbc1ec83950be6 0x1cc43618521099a 0x1cda09fc0470412 0x101426d84b908ca))) (q (q (w 0xec637286da86df 0x4fc3a183b58af2 0x1ccc107873d0d42 0x9840418705026a) (w 0x1d14397825b0e56 0x12440b087b8826b 0x1cbc2bc8a9f0e5a 0x12d41c7873c827f)) (q (w 0x984041813f0e86 0x1cbc12d872b026a 0x96c09a81730e8a 0x2bbc0b941358e5e) (w 0x1d0a0b9c573027f 0x83e3728913099a 0x824107813f0e79 0x1cac10c82670ae6))))) (q (q (q (q (w 0x5d439e413f826a 0x5ce395820902e6 0x1d0c5fe81610e6d 0x99c2b9813f02e6) (w 0x7209fc1350432 0x7609a813f0152 0x4d409fc5730e5d 0x15b407c82ae82e7)) (q (w 0x5ce00e8173069e 0x100c15484a10e6d 0x254418383b30b1e 0x215c2cd88511802) (w 0x133458885e50bd6 0x1cc41b783d90e86 0x118c39980470e7a 0xc1c23a41758412))) (q (q (w 0x166c317833f1802 0x17b42f585c10c4a 0x83e1e983a1008e 0x255419582d70b4d) (w 0x186c1e980470ba2 0x43455181b1107e 0x16fc07d42af841e 0x4341e98047055e)) (q (w 0x1982107c20f1546 0x99c0ba820f083e 0x4d439886c30106 0x11c0b9873d0e56) (w 0x1c1400e84630e66 0x7609a813f0152 0x1cba09ac13b0e85 0x1cba00ec01d04b6)))) (q (q (q (w 0x13da00ec01d04ca 0x15cc0b9c7ad075e 0xd3c00e844b00ca 0xe3c21f41758e5e) (w 0x83e00e86eb02ea 0xabe2b9801d0dbd 0xabc382803f09c5 0x83c55284a90e66)) (q (w 0xfe3978175003a 0x7401f8bd30a35 0xf9c370413f827e 0x1cbc00e88d7094e) (w 0x5d409f8745007e 0x1adc50f836a803b 0x17d422f82b10346 0xee45768b750d46))) (q (q (w 0x13b429082090da6 0x7409a873c807f 0x5ca00ec1dd0a62 0x1cba09ac44b069e) (w 0x4fe00e87430af2 0x743a183b10e5d 0x5c4278401d827e 0x5ce31f8006827f)) (q (w 0x18da0bac17d0c21 0x12540b9417d8336 0x7ca0cdc411050e 0x19da0f9c27f03b6) (w 0x743a0420f8af6 0xabe64b85c4803b 0x1aa195c2610dbd 0x89640a832d044a)))))))) (q (q (q (q (q (q (q (w 0x721b7c0a91061 0x6a400e416b82d6 0x2b6056801c8353 0x6921c7c66d1061) (w 0x1d541de41a582d2 0x1fb440a83e1079a 0x2640c48b210e4a 0x82c661821b011e)) (q (w 0x1aa431086af0bde 0xfec1b7877f11ea 0x96c09a842b0082 0xebe41987c7153a) (w 0xc0c1d8c3cd0e2d 0x2c843f6819b102a 0x82c080821b0312 0x1aa431086af0bde))) (q (q (w 0x20cc1b7877f11ea 0x4d4215804107de 0xebc3e38a9d04b6 0x1c920cdc831071e) (w 0x16ec43086df1636 0x294c25487ed034a 0x1dfc3ed870104b6 0x20c40cd87c706de)) (q (w 0x20cc165838f1066 0x66e1b7877f071e 0xb2e1b7813b0efd 0xbb41e68b5712a9) (w 0x205419287c7153a 0x97446b844b0fda 0x264392886107c2 0x209c1b7877f011e)))) (q (q (q (w 0x20c43cc819b0596 0x102176c6a90c42 0xbb43e38cc304fe 0x66c1b7877f0a76) (w 0x18221c7c8310f32 0x42c09282b700d2 0x63c0c5864904de 0x17f42f785cf136a)) (q (w 0x23d435186af05da 0x9fc020820b0a4e 0x66c3ed87010f8e 0x13441b7877f0f32) (w 0x1a61c788310992 0xf643e38a9d15ad 0x20c403483fb0217 0x1b943e340698f32))) (q (q (w 0x66c0348833031f 0x286c0a240698f32 0x17c03941458f8e 0x3a4063880105ba) (w 0x58c12d80a307c2 0x743e38029052e 0x6600c833e80e7 0x18541e983a1008e)) (q (w 0x62c590883f0fda 0x17bc310884f0312 0x1abc354809b0126 0x1f6c38088f51986) (w 0x1dfc105813b104e 0x188400c40c786de 0x6635786a90bde 0x17b431288e31029))))) (q (q (q (q (w 0xf4c1d080470662 0xfc45b983610fda 0x13240148041018e 0x1f6c38084c509a2) (w 0xdbc3bf813b104e 0x640a7839a818f 0xf4c1d0804706ae 0x2c8441f87ed0c2a)) (q (w 0xcc404d81890316 0x196c0728285109e 0x210435786ad0bde 0x31c3ed87010416) (w 0x209c3cc825b026a 0x741b7877f0276 0xa04215401980d2 0x7409a80190082))) (q (q (w 0x209c3cc825b00d2 0xdbc3bf87250276 0x51441980730216 0x1f1c034801d0f32) (w 0x97446b40199062 0x1ce372863a80d3 0x1952063c4070039 0x72085c4ad02b2)) (q (w 0x17bc062414583de 0x31635186af10ae 0x259c46b8265085d 0xd0a0cdc83107d2) (w 0x1fb400c82091226 0x20c4266836f0efe 0xa1614b801c83df 0x160215bc465033d)))) (q (q (q (w 0x20c4419896d031e 0xe243628814831f 0x2d0c18183070482 0x17042cd88511802) (w 0x64458885ed0bd6 0xdfc3f68827008e 0xf6400c87db08c6 0x9061b7877f1062)) (q (w 0xb7600c823506cd 0x7bc41342ed8e4a 0x904176833315de 0xf6428b818f0e4a) (w 0x17bc050418f9062 0x25e43e341ef8d5e 0x20c454e8831031e 0x1f1c50d8978831f))) (q (q (w 0xb2c41982419062 0x7bc4d242ed904e 0xee4097835506ae 0x1f1c0b28557137a) (w 0x90441981a50be6 0xdbc3bf87db0e02 0x7be0c788310032 0x62426284f50251)) (q (w 0x218c3d8821b1082 0xee42f9802902d2 0x2dac2ab80ef0166 0x8240b2826502c6) (w 0x1dfc05188310032 0x20cc0cd87c706de 0xbb40f7801d031e 0x1cc3e340298482)))))) (q (q (q (q (q (w 0x209c4b3822480e7 0x8d403988330596 0x1ce39288310032 0x1c9400c82350449) (w 0x286c41982cb104e 0x596418802900e6 0x6241e780bd0319 0x6410483ab102a)) (q (w 0xc8c447836f0efe 0xb2c413816500a6 0x1cc50d88330e4a 0xa6418818f0052) (w 0xf8439283dd05b9 0x19a029c0291062 0x2d3c5b1806797c6 0x13e44cc85f310c6))) (q (q (w 0x8243ed87010436 0xdbc3bf85570032 0xa242bb40739062 0x261c5a78b6716c6) (w 0x210c42b865b0d52 0xe8410485e50bda 0x594072807282cb 0xdbc3bf87db0e02)) (q (w 0x1092039c019017a 0x15ac00e81510132 0x6405e836f0efe 0x14c0398833021e) (w 0x1fb43928815065a 0xa41e583dd07c2 0x20c41b7877f031e 0xa6051801c8033)))) (q (q (q (w 0x14e1f783fb077a 0x218c4c185330606 0x14845a386850cce 0x1b52039c459099a) (w 0x141419384390c32 0x2e1c24385551462 0x216444c86310cb6 0x1aac35684370066)) (q (w 0x14c2998b830d46 0x133427685210606 0x14ca039c07308b2 0x1aa4343855509a6) (w 0x11ac33286691132 0x1484266845900e6 0xb044ac407389da 0x287a087c11d0242))) (q (q (w 0x1ba43e784d10992 0x3bc31082a482cb 0x28c0b187e10d0e 0x741818313124a) (w 0xfec02984330862 0x18c419b8504831b 0x14cc35186ab10b2 0x1f3c2908165031a)) (q (w 0x99422584ed0dd2 0x14c18987e082cb 0x6362908533168e 0x16345b984df00a9) (w 0x58c07789c507de 0x268c00e8ba10146 0x218c318818d098a 0x59452f86b50d72))))) (q (q (q (q (w 0x994290880d0896 0x2dac14b810e82cb 0xfec00e80a302c6 0x13643f2410f87de) (w 0x196c0bc8923026a 0x6435186ad1132 0x64290810f0a6e 0x111c4ac410f84ca)) (q (w 0x1b403f80cb0236 0x84453834700aa 0x28c0b18b6b01de 0xfec00e402184ca) (w 0x14e1f780530042 0x8605180210779 0x10bc00c810f02c9 0x7d4188407f8a62))) (q (q (w 0x1400f801b0382 0x126c04780ef00aa 0xcb403b806d0322 0x6403984cd0196) (w 0x3a4047849a800b 0x133426c80050322 0x2a4041826500a6 0x14c4217801900e6)) (q (w 0x6e5888786800b 0x2544367830513c5 0x110420e84171622 0x52400d83a11142) (w 0x1abc2f784d9000a 0x19a463286ad0cb6 0x148402985330d52 0x2a40418265099a)))) (q (q (q (w 0x14c4217801900e6 0x1fc298842f00ba 0x145c25484ae800b 0x1cc42f82650f7e) (w 0x4ec3df401b8032 0x21b44bc8769003f 0x16002801b06fe 0xefc4e3401b8a7e)) (q (w 0x2cc43da40538772 0x97412588d7035e 0xaa43dd80530f06 0x1da42768a5f1462) (w 0xe2c19640538a82 0x9743c1806b0412 0x1ad4029844b069e 0x14840d285f30ce6))) (q (q (w 0x1da400e86d70f66 0x1a029c0190a82 0x182c31f88950332 0x1da4029801e80ab) (w 0x1a5c5a240538a82 0x1762a08769099a 0x4441f2820501d9 0x1c30580fd0be2)) (q (w 0x1743df858d116a 0x101c05183bd0606 0x64002801b00a6 0xc4024400587c2) (w 0x116410484ed15da 0x14b410582f48037 0x106412885c50093 0x1e5c56b857d1026))))))) (q (q (q (q (q (q (w 0xf840028019124e 0x12620c804880a7 0x1e6c02ecc5f014d 0x1263dd8a090092) (w 0x14c3e2878310c2 0x6400280cd0036 0x136412e81768037 0x14e1f0821d015e)) (q (w 0x1a62035c9fd04f1 0x172036c0a7051a 0x1ed202ec4d904ca 0xa9a039c97908c6) (w 0x18e203bc40f0546 0x153c03fc2ad1132 0x32e50480a38f36 0x9943e2805d80ba))) (q (q (w 0x14c03980af09b2 0x6e00280190036 0x1ce3e280d30f7d 0x249c3f588d71049) (w 0x1400d807304ca 0x28cc409401b87c2 0x99400c88250896 0xf8400280730a7e)) (q (w 0x1cc13288e90036 0x29a039c3e1000a 0x196c3cd843d07de 0x1e0c2f285ed00fe) (w 0xf34588826504ba 0x1cc1d087bb0832 0x97413287830036 0x316c33b407f8032)))) (q (q (q (w 0x1fc076ca09015f 0x41c110407f84ca 0x11b449184430a16 0x1a342f786670cb6) (w 0x10641d0868f0d0a 0x2c9452d410f879a 0x29c4f2879b029a 0x1ecc1f783f907e6)) (q (w 0x30c1f640a78dae 0x245c1e180950492 0xc1c28585070442 0x25442368a79060a) (w 0x181c44c85ef0cce 0x248c329865f0caa 0x43c28284eb014e 0x1b5c3d98191019a))) (q (q (w 0x29e1e684190742 0x2adc4f180f707d9 0x194c32a889914b6 0x30e29684191246) (w 0x194c44c8a5b039d 0x43e06183f30a5a 0x5344da89e30d61 0xfcc0878443020e)) (q (w 0x64405384cf0186 0x10641d086d70f66 0x1b43cd852d079a 0x32a053c01d0f76) (w 0x282403b80a700da 0x6403f88e910be 0x1b6039801b07c2 0x17b444c865b0619))))) (q (q (q (q (w 0x1fe1e680778bca 0xeb40eb815b01d1 0x8d44c4808f107a 0xb7c3cb40a784fe) (w 0x204c519807f014e 0x9943ec86fd00e6 0x1403687c50a7e 0x7400d83e10032)) (q (w 0x194c35b830c814f 0x2cc1e186071112 0x1e5c047816d01d2 0xf3403f8b11136a) (w 0xf8440984810832 0x9943ec86fd0322 0x7405385c50f8a 0x6c3e2853f00e6))) (q (q (w 0x1ce002806d0032 0x10641e682471245 0x2dac1f780b31026 0x1f1413283e10042) (w 0x1b43e2853f00e6 0x77400280190036 0x6e011822a800b 0x178a010cc5b0a89)) (q (w 0xc4c143402386b2 0x9340df813680db 0x3dc01140738496 0x8e136826f03a6) (w 0x122a03fc317010d 0x26c268821b02ea 0x14ec49685070a4a 0x2d3c072853717ee)))) (q (q (q (w 0x30bc03e408790c6 0x7f426140a784b2 0xa5c11d85c48187 0x7437c87d70116) (w 0x125c31f40e9845e 0x41e07e83aa81ef 0x43e20c83cf0891 0x22c07481270b89)) (q (w 0x1be43eb81b31262 0x22e00e82970f2a 0xac432988570745 0x222c43880970122) (w 0x10641e780bd04ae 0xd9459d409187f6 0x15f41f1409786da 0x49e1db80588237))) (q (q (w 0x7209ac27f04e5 0x29411841218242 0x236c027879e814b 0x2940cb887e809f) (w 0x27f407340a58b2a 0x29412f87c2826f 0x5961c2801c814b 0x208c0bacb3d0009)) (q (w 0x21041b883fe82ef 0xbc01981cc82f3 0xd941b48470831b 0x65e0ef84c2831f) (w 0x720cdc4350679 0x266436741bf8516 0xbca0e0c0310066 0x102c32641cf84a6)))))) (q (q (q (q (q (w 0x5e60bc88f483a7 0xb820f7c3810031 0x2a405240818102 0x7d63728c4a814b) (w 0x120fecce70009 0x1394002414b8296 0x78603781e0800b 0x18d210ac1990429)) (q (w 0x6640f9421d85fa 0x8961058cda83e7 0x164a113c3d1044d 0x8440ec422b8602) (w 0x25e1fb809683b3 0x62117c1910729 0x15bc00c42318ae6 0x90616780188477))) (q (q (w 0x62123c2c50031 0xdec00c4249857e 0x94e163801884a3 0x6212bc2c90031) (w 0xddc00c425f85a2 0x9b62ba801884cb 0x62137c4290031 0x159400c42798ac6)) (q (w 0xa2e2b080188513 0x13ea00cc5690031 0x153422a42978a9a 0x45608a801c854b) (w 0x7208bc1170039 0x18c00e42a7881a 0xa06140801c80c7 0x7215fc40f0039)))) (q (q (q (w 0x59c00e416382c6 0x44e089801c82cf 0x72055c0ab0039 0x17c00e406180c2) (w 0x55e0ab801c80bf 0x72151c2a30039 0x47400e429d853a 0x47e08f801c823b)) (q (w 0x104200ec1190039 0x316c2a541018202 0x179a160c2bf0233 0x1fc46542c584ca) (w 0x259a03fc60b042a 0x234c0f683bd089a 0x9ec254831307ba 0x9ee254831307ba))) (q (q (w 0x275a163c25d03f9 0x286c120854709c2 0xa3410f85090b6a 0x19bc2f782af109e) (w 0x1ad40c886d71632 0x1e0c163870f0132 0x1104098817e8593 0x5441f7879b01ae)) (q (w 0x286c33b8543030a 0x19542dd87b30dae 0x14b457e40d78132 0x11643cd82af0416) (w 0x54450f84408263 0xd7c1508a0907de 0x140c0e580d70262 0x131432a87b30dae))))) (q (q (q (q (w 0x122416484cf098e 0x1e0c163870f08b2 0x244a06bc6731272 0x9043cd820b09fe) (w 0x9e415489bd0f06 0x35c27384ed1436 0xa8c2a540d78be6 0xafc15181188263)) (q (w 0xd7c0248a1a8233 0x199c2368169055e 0x11640c8811901ae 0x3c400981088093) (w 0x7e410685970b06 0x2645518151043e 0x29441f780490e1e 0x133c50481d30a96))) (q (q (w 0x11bc1af828d098a 0x5a433382af08da 0x1b5c08c80d70b92 0x82009c19108b2) (w 0x51c16c40219436 0x99414582790986 0xa3462d854313ae 0x8450d8013046a)) (q (w 0x1ed460787ba8093 0xedc1ee83e100ca 0x286c02487bf01a6 0x4c3b4404983ba) (w 0x259c45f80138f7e 0x1e0c50d846307ba 0xa0c05740d78092 0x1efc0c880210546)))) (q (q (q (w 0x1e0c163870f1436 0x8606b87b50092 0x189c13881390545 0x1943dd83a1051e) (w 0x8406983b707b2 0x1ed40238a1b0ed2 0x1e0c163870f01ae 0x49a010c0a90092)) (q (w 0x1260548769069e 0x1e6c032cc5b0541 0x1da41148aa7057e 0x2be3dd80210152) (w 0x144462d81850145 0x84057870f03fa 0x2a43b480490f7e 0x28e3c180ed0686))) (q (q (w 0xafc2ce815103f1 0x117460540af87de 0x166c27781cd00f6 0x17b42f588990b82) (w 0x11c0c8821f0bca 0x1ee296820b07a6 0x1e6c03d80990261 0x1efc01080af0542)) (q (w 0x8d405487690092 0x1ed405182c70e1e 0x282433b40a38686 0xa0c15140a38146) (w 0x28e62d80a2815f 0x195c52e8a1f1665 0x16ec2e183f90cce 0x2640a88b1b03f2))))))))) (q (q (q (q (q (q (q (q (w 0xb0406bc3d30322 0x843d986d7015e 0x1da402487bf0322 0xcb421640af8152) (w 0x1e0c065828d069a 0x1c3c1f082c70a2e 0x2a43b48333015e 0x8405180490f7e)) (q (w 0x14c402e8052815f 0x1da402487bf0042 0x14e3da84630152 0x13842cb82cd04a9) (w 0x19414682bf13ae 0x14c051805904ce 0x1660548769015e 0x1da402482af0f7d))) (q (q (w 0x13cc2a5405d8152 0x1742f6865b18b6 0x16405780530e1e 0x43c3dd405d8042) (w 0x14b402e81eb0bca 0x14c38780590f36 0x1243df8191015e 0x8405487690146)) (q (w 0x14e30389ec8093 0x12605180490c65 0x12406980a90025 0x4c1ee84ae8027) (w 0x4e010804901da 0xf2c543861d141d 0xc941ec83e10e1e 0x863dd83dd0f6a)))) (q (q (q (w 0x2d8a024c2410031 0x1b5c2bb861f10c6 0x181c4d980bb0f66 0xc9430e885909d2) (w 0x4c3e283cb0f76 0xf743da83e10e1e 0x1c3c0108a0f07b2 0x1ed419283d907c2)) (q (w 0xe2010c7bb07ba 0x166010831f0342 0x841a789f30489 0x232a02ec3dd065a) (w 0x291a02cc05d00b2 0x139c3c1830f0a2a 0x24c0a781af0b4e 0x73419f8505002e))) (q (q (w 0x187c34280db01ba 0x64417485bb0bb6 0xcb41e587b30dae 0x133401083d90742) (w 0x4c3e280590f7e 0x1c3c1ee87b5008e 0xa2202ec1dd07c2 0x93413a85130282)) (q (w 0xacc6038241037e 0x1a1444c81a500cb 0xba43df40a38d06 0x1940d786b505c6) (w 0x167c2f08b1b039a 0x139c1ab8be3008e 0x2dc3cd80a30a0a 0x1b5c3d980b30176))))) (q (q (q (q (w 0x17405e87830742 0x841f0870f0f76 0x1f141ec83dd0f6a 0x50413a40218026) (w 0x301c0df82410092 0x8432f86bd095a 0xacc051850509ce 0x1f141e587b30dae)) (q (w 0x4c1ec80bb0742 0x2cc3cd83dd0f6a 0x1eec02e80bd0f06 0x1efa010c3e10e1e) (w 0x84266804980b2 0x122010c0130f8a 0x4c3e28021044a 0xf444d6402183ba))) (q (q (w 0x2a409d87688093 0xa3a02cc0130f8a 0x1541de405d808e 0xa406383bc80ab) (w 0x2c7c0c4833880cb 0x1eec192848b0ce6 0x2a43b48021077a 0x1643df80130f8a)) (q (w 0x7b431b40a3836a 0x1643df802100aa 0x672057c30300ab 0x145a05dc1ed00b2) (w 0x13445b18941153a 0x104c0a784408197 0x90427380190b46 0xfdc1cf89250a0a)))) (q (q (q (w 0x90413c401989a2 0x134445084e709da 0x14241ce80130f8a 0x8243c1820b0f36) (w 0x2282069c0a90ed2 0x13440698a9d09da 0x14241ce80130f8a 0x36e1d887ba81a7)) (q (w 0x34c0d186a90c42 0x2bc00987c50a12 0x1643df84a90f6a 0xe7c13d87b481bb) (w 0x3b602c87bf073a 0x1e6c27385271141 0x294430581450222 0xff41de831f000e))) (q (q (w 0x1643df802107de 0x4c3e284d106c6 0x14ea078c0ed0176 0x134407885ad0d56) (w 0x3b405780130f8a 0x1344356853a81e3 0x3c41b980130f8a 0x29440f280068213)) (q (w 0x28c18f847708e6 0x1ed405d83630f06 0x32c02c87bf04f6 0x149c3cd85070042) (w 0x134407883730a72 0x1eea051c0130f8a 0x1402ec70f00ba 0x9ec3da80ed0146)))))) (q (q (q (q (q (w 0x42431280590f7e 0x9ec02e87b48147 0xaea02ec0590f7e 0x31410d812f017e) (w 0x1e0c0da89990d36 0x17bc02e80cd000a 0x28c35186af10ae 0x1ed406981090c4a)) (q (w 0x1da43d986d704f6 0x3b402c87bf0152 0x4bc04482ba80bb 0x266434d884d0436) (w 0x1b5c3c18209036a 0x22605487690f66 0x62459080db0f69 0x28e05780590f7e))) (q (q (w 0x147412e80190e1d 0x83406e879b0022 0x1b5c10d884f0446 0x1ab432d80210f66) (w 0x22405186ab0c62 0x1a8c42b86af0bde 0x1da429d86a90c42 0x134407883730152)) (q (w 0x4602e80130f8a 0x297c51881330aed 0x8140e240198a42 0x3dc00385f10222) (w 0x1643df860b01fa 0x181c07b803680bb 0xd84309800f0c3a 0xe8419283cd162e)))) (q (q (q (w 0x1a412e87b50f76 0x843d9805d000a 0x1643df80130f8a 0x1625980bb0022) (w 0x3e19283d10675 0x66c63a80430c21 0xf040bd808701ca 0x21642f7859f034a)) (q (w 0x189c30f80070c0e 0xc0c18f800f0c3a 0xf4419280470966 0x15418987b50f76) (w 0x1ecc36b80050e1e 0x2a43b480130f8a 0x1600880590f7e 0x4602c88b50f7d))) (q (q (w 0x29441c1852302e5 0x1efc0108011077a 0x1600280bb00b2 0x1a008c19100e9) (w 0x1643df4037828a 0xcb424c80f88087 0x141a783e5000e 0x15425e851880ab)) (q (w 0xc7c1898005069e 0x254202ac8b50086 0x133402ec1911266 0x82c3df80130f8a) (w 0x10a034c0a90ed2 0xe400f404380aa 0x1fc3df405583da 0x1d6002834300b2))))) (q (q (q (q (w 0x2a43b480f7003d 0xa9c52880130f8a 0x7e0218021077a 0x1efc1a781e90529) (w 0x64452e841480ff 0x1ab4334865b087a 0x1efc266853b0d52 0xf341b18383052a)) (q (w 0x1ecc36b81010742 0x4c3e280a90ed2 0xfbc03a87b5000a 0x10c01087bb077a) (w 0x294402c807e810f 0x7c04380598806 0x8419683bd000a 0xef200fc0750086))) (q (q (w 0x10c010832d00b2 0x105202cc075000a 0x149c0348b3b060a 0x1efc3cd84b3099a) (w 0xa9c143814514a2 0x1641d083cd010e 0xfbc3dd801f000e 0x843d986d7077a)) (q (w 0x1ed402180130f8a 0x14021805500ea 0x4c3e280a90ed2 0x17c2009c7c3000b) (w 0x47a00fc11106fa 0x3fc00e402180be 0x10e1238288803b 0x15612b82530075)))) (q (q (q (w 0x1662f986731075 0xe4a013c0270241 0x1a22034c0ad053a 0xd9410e40758a5e) (w 0x9e013806480ff 0x168a043cc7b0241 0xf403a4089825a 0x1d60fa805f00c2)) (q (w 0xbe2051c1d704e5 0x20ba057c24704da 0x30c18840bb82ea 0x18432840c384ca) (w 0x97c05140cb8242 0x34e4b9811e8147 0x36e17d816706f1 0x73a06ec3211019))) (q (q (w 0x18c09040ed848e 0x2a44114063854e 0x4065e0880c81e3 0xa22084caa71019) (w 0x15417b410f8492 0x46612482788223 0x402093c25102bd 0x15e441141018132)) (q (w 0xbda098c7bf0532 0x5ac17b41338492 0xd343284139837e 0x115c04081210156) (w 0x6fc0b580c707b2 0xf4227414f8f7e 0x31c22b814f074e 0x53e3df816b07b2))))))) (q (q (q (q (q (q (w 0xd340b9c061000d 0x53c41141858242 0x31c07f8020829f 0x131404081f681ff) (w 0xe1c48481ff0236 0x51c07f80550076 0x3c43bb85270552 0x295c3c88131104a)) (q (w 0x114c2098457050a 0x1ea41ec816b018e 0x1efc142816b05ee 0x1efa08dc823029e) (w 0x46e411811b0afa 0x31c1ed8029004d 0x32e0df80ca804f 0x32c0a3c0ab0ca1))) (q (q (w 0xa140b185d68197 0xa1417b414f8462 0xea0cec7bf0337 0x6740b381570146) (w 0x6fe3df82850492 0x720bbc1770f7d 0x8200ec7bf050a 0x219c1f785e50b42)) (q (w 0x17c00e808f1986 0x82c154825700aa 0x1ddc0df87a90a4e 0xa14098882501e2) (w 0x1efc14282f70f7e 0x55c0f7811a803b 0x1efc00e816700aa 0x741188822803b)))) (q (q (q (w 0x222c406401d8f7e 0x8600e811b0552 0x1c741428a570f22 0x208c3df819d02ee) (w 0x426084879080ab 0x1f920bbc0530ca5 0xf743c8880d0c7a 0x60413583cb04b6)) (q (w 0x45c08a811303e2 0xf40eb82f304ee 0x74142811b01e2 0xec0b1871d0292) (w 0x1efc02a816702ae 0xa1412d80da833b 0x7408d8109037f 0x1efc02a81630e3a))) (q (q (w 0x184202ac19d0f52 0x208a084c18b169e 0x8438e405580aa 0x77c09a87bf02ea) (w 0x1efc14280630ffa 0x77c0588791028e 0x51406582a70ffa 0x4c415287bf050a)) (q (w 0x8602a801d0236 0x241c59981770f21 0x203406487e50832 0x6041e582a507ba) (w 0x45c08a811303e2 0x1c7401d81d704ee 0xbbc173816702ae 0x4c4010814902c6))))) (q (q (q (q (w 0x743df82850236 0x62c044402180aa 0x26c2fe88990bde 0x330c10986a30d5e) (w 0x1f4c37883ef11ea 0x843d4820b003a 0x4c441280f10eee 0x2263df81750e3a)) (q (w 0x2a9c3c8825b0b6d 0x47402f880d027a 0xa1408d80890242 0x1c7401087a9003a) (w 0x15da02fc7bf02ea 0x1aa40968089969e 0xfdc1f885fd1132 0x219c66185e51086))) (q (q (w 0x1f4c378805f011e 0x1ea4105801d0236 0x209407887770042 0xa9402a405f8262) (w 0x4c408d801d00be 0x2a9c323879080bf 0xb9c177871d101a 0x1ea402f81630f7e)) (q (w 0x1efc08d80550042 0x49c099401d803a 0x86136827f0232 0x15623182030771) (w 0x12602380491019 0x12202fc4130085 0x5d42dd871d0132 0x743e986f1034a)))) (q (q (q (w 0x1efc09888250eee 0x208c3f280f10f22 0x17cc02a871c8093 0x1bc42be81a502ea) (w 0x7407887770fa6 0x208c3df8131104a 0x208c2d287910092 0x5d43df40498f7e)) (q (w 0x1c740a881d080ab 0x3c43bb87e500aa 0x209400e804907f6 0x40438e40b18262) (w 0x1e440d285bb02ea 0x3c43bb87d30de2 0x4c4412801d0092 0x8c40588ba70f7e))) (q (q (w 0x1c72058c8230f7e 0x124058805501ba 0x208c00e8131104a 0x1260388722803b) (w 0x1c8202ac13b0365 0x36a038c0a9014a 0x9b409940a584b2 0x20bc0df87968163)) (q (w 0x9bc07f81108193 0x9b41ec80b108a6 0x2c60b58285018e 0xd1409b40cb8026) (w 0x9c0328457023a 0x5ac13683db0052 0xbea013c0c70026 0x9b4065802704d2)))))) (q (q (q (q (q (w 0x4c0b5828500d2 0x9c12382f6804f 0x4c0b5826d050a 0x78c1308794804f) (w 0x32e136832a80cb 0x1714247867f0719 0x29744ce802107ea 0x13345c689b718ca)) (q (w 0x7042f588510322 0x8d458885e510ae 0x3760af82f681b7 0x28e13682490146) (w 0x4ac15a40f18522 0x234302892b01ea 0x1c64047848f017e 0xef452e830708b6))) (q (q (w 0xc0c428871308da 0xfbc1fa83fd08c6 0x244c02e85e50bd6 0x82458884cd136e) (w 0x1c2c38886bf13a2 0x9b41ec86a702ea 0x4c06581b3003a 0x17406d801c80bb)) (q (w 0x36e00980cb0366 0x1e3405b80f50119 0xfd43c385c5049e 0x29e428584630042) (w 0x11b452e89950b32 0x214406d84cd1686 0x179442b81c10bd6 0x26400e81910446)))) (q (q (q (w 0x1a9c06581b300ba 0x176013801304da 0x8c1e3808d0b4d 0xc1c33f8c010c92) (w 0x1fac2e28047060a 0x29e428384630042 0x1bf42368b1912a2 0x17f442b82090fb2)) (q (w 0x214452e859b0bca 0x1a9c3cb89890bd6 0x5d4024809904da 0x8606581b30322) (w 0x1fac046c2271025 0x7401381750092 0x1743cb80cb0366 0x2de009826d0d4e))) (q (q (w 0x2dc23184ff0c01 0x9b435387970042 0x4c06581b3004e 0x18a2010c01d00ba) (w 0xcb41278245017e 0x1be400e87e90962 0xf541e0405d9022 0x204402e83330652)) (q (w 0x123c20986170c8a 0xfbc1fa83fd08a6 0x2d0c52e801114f2 0x1c840b887d704da) (w 0x179430388570026 0x2c442f588511632 0x1c40d98931003a 0x1c841ed801d099a))))) (q (q (q (q (w 0x1760138021105e 0x1e54057c259015d 0x4c390817100ba 0x19fc2e2405d8042) (w 0xfd41fe85770c96 0x4c1368a5d0022 0x9a40c886f90fae 0x215c06682350432)) (q (w 0x331c2f588510bca 0x20bc01384cd003a 0x46010805d003a 0x324c0c381d501b9) (w 0x9b414885a90466 0x261c11f82a9035e 0x171410886a310ae 0x210440880bd01e2))) (q (q (w 0x133400980f10b8a 0x20bc00e80110366 0x732008c05d0042 0x1a9205bc0470372) (w 0x175405b821d0372 0x254453c8a5d091e 0xff42f5859b10a2 0x2644db822307ea)) (q (w 0x743eb81b31262 0x32e14880ec816f 0x214400e8b19016d 0x6cc04c82230bd6) (w 0x9b43ca80cb1262 0x17400883410026 0x46010882f004e 0x1602010c16b0335)))) (q (q (q (w 0x1b94008801304da 0x72008c0130022 0x18c5ec40279286 0x18e02a801c80bb) (w 0x1114265807f165d 0x48c11e407f9206 0x2de1048153024a 0x1e1a065c1750fd1)) (q (w 0x19206dc713198e 0xaac0db40658432 0x8ec41740dd8422 0xa1405240ed8462) (w 0x3c611d8298814b 0x6d458540f58026 0x188c671846c81ff 0x11642f985f70cce))) (q (q (w 0x40405c83b88203 0x320c44240b98322 0x1fac02383d3003a 0x5a443541018e46) (w 0x2f433080fb0b76 0x404049809b1026 0x118c3f583d3008e 0x1f6406482090172)) (q (w 0x1c8c00e801101da 0x1df4009882f02ea 0xd4456b40c981ea 0x7407f879714a6) (w 0x118c14187ea81f7 0x644064809901f6 0x3b441781750e46 0x3d43be80130022)))))))) (q (q (q (q (q (q (w 0xa4464e40c9803a 0x20bc009823b02c2 0x4ec064c0c90152 0x236a07ac1b3003a) (w 0x45413b40fb8156 0x17b42e08cc081ff 0x1a603480f48203 0x3d2088c2910721)) (q (w 0x64c03f411380e2 0x199c431815d0cae 0xf3c5e085bb0b86 0x133404781f91022) (w 0xa441c9815107f6 0x7407a80a90026 0x4408980690192 0x1a62d4850e8023))) (q (q (w 0x3d405480110f2a 0x106434f40118026 0x107452f407f9022 0x186c24783c90a52) (w 0x5b407740c98c2e 0x16144d840ef811e 0x245c45c892281eb 0x456273829a8227)) (q (w 0x2494193839f0191 0x25ec62b80350d82 0x19a442c88990d0e 0x4427689430cca) (w 0x198a01ac01d08b2 0x2ac33e40c983ae 0x48e0b981208237 0x482092c0ab0d11)))) (q (q (q (w 0x81c417412780ea 0x4c605f86c68257 0xc6c3f5808d0f2d 0x236024801d04fe) (w 0x1e5c099c64f09b5 0x16c1ba41378f2a 0x133c184899d031e 0x2d40d880010046)) (q (w 0xab44978bf90376 0x64452e80110a5a 0x101409b4001803a 0x1e7400040238f2e) (w 0x21440e0808d0b8a 0x17ac2f788570bfa 0x8c4c482090bca 0x12404c801d0022))) (q (q (w 0x2040a280d28003 0x115c22980ab000e 0x31c142816b010e 0x16941ec857d0002) (w 0x2e41f140018256 0x15f4024801d0002 0x77409585a50046 0x7409d80018256)) (q (w 0x210464886a28047 0x16e2e28211055a 0x21e01181050365 0x16a046c34d11b5) (w 0x2a40388795010e 0x4426680230366 0x6ca000c01d0002 0x600080690046))))) (q (q (q (q (w 0x5d4095811100c5 0x232000c0130002 0x277a011c12100c2 0x14cc35786a90bde) (w 0x44290801d099a 0x195435a801a80b7 0x22c00dc22f07de 0x400e83df0296)) (q (w 0x148403881b30412 0x612030c0cb0022 0x118c1ee82ef0036 0x1c8438984d90526) (w 0x429084cd00c2 0x8242e28011050a 0x6e00e80710366 0x22a030c0bb0e45))) (q (q (w 0x18e008800102ea 0x15dc35d80c11591 0xfdc275848f01ea 0xe8459d8ac307e2) (w 0x1064290801b099a 0x6cc00e819104c6 0x184000801100e2 0x1e540ba870a8037)) (q (w 0x39c028803c810f 0x77c152806b05ee 0xa415387e917b2 0x40b1806302ea) (w 0xc2a028c011050a 0x18342208017073e 0x3d405b805b0fbe 0x195435a818507de)))) (q (q (q (w 0x136411782ef0be6 0x1c4c1498463099a 0xf2c1e680510e42 0x148414284190036) (w 0x64413185c50412 0x4403881b3003a 0x5e0308001010e 0x5c38c81751021)) (q (w 0x1be40ba86be802f 0xa142fc4017802e 0x5e00b801b857e 0x4405281750549) (w 0xfbc09140518002 0x106432e83cd1676 0x7426680110a42 0x92a031c0010742))) (q (q (w 0x55c0b382e705a6 0x6fc142871900c6 0x1c8412d84d90e26 0x23c34a829280c7) (w 0x1c40d9819100c6 0x144391801d099a 0x7200bc01b002e 0x21c00881b3096a)) (q (w 0x18e00b807100c2 0x18a035c41905e9 0x1c62028c0510036 0x26543328899156e) (w 0x6cc0008521003a 0x1c8c00884ed00e2 0x5e00d801700a2 0x163c02b8a79078d)))))) (q (q (q (w 0x1aa42f985db0cd2 0x14cc0ae80930136 0x740c884cd00b6 0x14600885210412) (w 0x21442e98a5d091d 0x742f285eb1132 0x632031c0010022 0x644028815d0bb6)) (q (w 0x702028c01d099a 0x14842f2806310ae 0x8e406840638022 0x17cc2ed858f00ae) (w 0xfdc0088209032a 0x2a8c086800100a2 0xcc3304057803a 0x18c02b8031005e))) (w 0x64402883f107ee 0x17c001003a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867872),(1,1139516821147672729),(2,2040000),(3,1327236),(4,84628386437720248095547414),(5,77682671442750254937022566),(6,162730271219717),(7,99135717629532080812793864),(8,1867902),(9,192),(11,1026926822341967896),(12,7748194943147759625158707246546950),(13,16980123676),(14,1867876),(15,8707921676807452254310),(16,1153027620230397980),(17,74961518230278986055974940),(18,136350516134029),(19,1603406818918064164),(20,10268876828),(22,819744746271850524),(23,564555668651071292858404610073),(26,68912756678677877926461476),(27,12550438940),(28,1121522214451314790),(29,11678236816),(30,106115691405456),(31,2576175535807002309604842129244166),(32,16711630906),(33,1153043563351040126),(36,83571205996568),(38,314474552304847726563335512070),(39,614083548896227686354506686612),(41,15237582615368918556697),(42,12080619621),(44,15348154978575034277926),(45,8412278298146068791316),(46,9150639006237573939228),(47,1153027619760881759),(48,138551418126360),(50,869294795787780124),(51,63140865363456568005562467724627689478),(52,12953510069),(53,38387896242244754894151730),(54,15369576611),(56,1482776),(57,7010591510957185433702),(58,9298028310691497082908),(59,6267579033618042792054559577710598),(60,9445732883617782431840),(61,21103563488958319032994026818671681556),(62,869295343665283174),(63,871613159964641835368523046981),(64,14027391117),(65,16711581748),(66,544758906991466359780726218900),(67,106115086336024),(68,114852564954773951319621638),(72,2576175533993244645301422565564422),(75,37783433305411993647816773),(79,51513588593332880287263596794110713862),(80,14648101939498054819846),(81,869298094725906528),(82,1153027619761102876),(83,65289115526649130328825958),(84,2039989),(85,10000310300),(86,12147925020),(87,7121267459154894635104),(88,1121502418543837212),(97,8707921657567206424678),(98,943336304275799428849163501574),(99,14831845404),(100,869298094726307984),(106,12550840482),(107,2576116112870842438213064028528646),(108,136355079848039),(109,93094667627694630170435613),(110,8032601757002693514690596138172420),(111,29319845655344686706098184),(113,4686035998007800348701),(114,169328347652115),(116,41210530477338412310488656547676594212),(117,196821105041443),(118,141300197212284),(119,534848434431306746592792199189),(120,16980123774),(123,15772459141),(124,1044943977416269926),(125,136350314700828),(126,1876133),(127,57430913249733200202276892),(128,93398669587170067665362969),(129,9298059833140847804519),(131,15369576550),(132,63140865323836139518883885057973469188),(133,37782510927668212593303577),(134,1387138925356851205),(135,1153043563351072894),(137,38387896215218208656400446),(138,1117018065336131686),(139,121506840666140),(140,1153052359444095102),(141,819744202622943260),(142,8117414157133414563868),(143,8117414157133414498332),(144,8117414157133011845148),(146,1134996176539451420),(147,5111711972075114128594336591347740),(148,1062975419563769993),(149,136352394870880),(150,14094726672420039966751),(152,26296571794552586957275140),(153,9335174018563480928310),(154,106115624296618),(156,9445602264933527715868),(159,869297544701878368),(160,14966546529),(161,136350314733717),(167,1121502420356022300),(170,130857723322543),(171,106113677910044),(172,15385147560757058314265),(173,106114550341785),(174,15385147566807594008612),(175,106114550341728),(177,106113677860892),(178,2072604),(179,106113677795356),(180,3416373),(181,106113677393948),(183,1135007168433930293),(184,106113677860960),(186,16711688345),(188,940872212699894104758149406748),(190,15369412757),(191,144295842005553356409753752947229638950918),(192,66498889928031742979252372),(193,990910678767517844),(194,8117414171977224192028),(203,130857723322555),(204,15369281699),(207,16980484300),(208,15369281669),(209,1711436586065600589),(210,15385147543714628083718),(211,10920936402533539414041),(212,12617949212),(213,130857454583910),(214,869298094726373530),(217,1474612),(222,100616522457190),(223,1153058406758015004),(225,7010609527556194615399),(233,16980222140),(235,12550791339),(236,572013784303362103),(237,12550758563),(238,2039860),(239,15772115115),(240,1139516821147607203),(243,1387210952025743396),(248,103365502861452),(249,1062975419094360227),(251,129754989936780),(253,262472306053458114634186244126),(256,16040419431),(259,16980123744),(263,139104060186720),(265,563000534916046884),(266,15571132579),(267,1878068121601269795),(274,68726255214645),(277,262474119626695481120495026180),(278,9445872497954003533878),(280,141303955857534),(283,70122383573652548253868087),(289,255045269358192318780159606806),(291,106115691372670),(292,106115691405438),(310,141300197212256),(318,1022576859644963048274944081926),(319,12953559227),(320,106115557187612),(322,12953559068),(327,99135717629535929439035400),(328,12953559221),(330,1121526064956866662),(331,131407344418943),(332,17181941953),(335,16980091061),(336,139104060407995),(338,1157563659343356001),(341,1783460091014864902),(343,169337273753653),(347,2072813),(349,2435208928852889976838),(350,13221798050),(351,16980353052),(353,945856314500794245990709149798),(354,1058455874735947878),(362,302086991847196984601066487833),(363,436896994691325960),(365,1860056472005361702),(367,869297544701878374),(378,4686022490508392906802),(392,130855172620390),(394,15201013386394737385480),(396,128108474212454),(398,127558718431365),(400,4686035998007800078361),(406,1638599),(407,128106528039079),(410,84930839253571485024460808),(420,136904768495712),(422,12617998499),(423,136904835899494),(425,31133492715769044853112836),(426,567488191557517318),(427,26575355910),(429,238051045859381),(430,563017030409404452),(437,945824577467510370866173296646),(451,4686022490505775341621),(454,26306920454),(457,12617949332),(459,208915598516253),(466,139100973138107),(468,57430913249740346625294439),(469,125907571605606),(470,869298094726365335),(474,139104932601884),(476,1396172513025105942),(491,129757741654118),(492,16711884896),(493,14563876960),(498,1121526064956604518),(501,139103590645953),(512,37480611536681379310354460),(529,1396168114978594847),(533,7121289991998519304295),(534,1044943977416245350),(551,1153027620231143584),(552,8191345279406278180960),(553,9445732885817342558304),(555,9445723876418527690848),(582,1837526928123854914),(585,574464024742509861653361123381),(586,15906676941),(590,9150440845656489754726),(591,572025879065829412),(594,7010609527556261994599),(602,4686036001307274698805),(603,7121271958905895845984),(607,1715931938080473125),(618,139100368953492),(619,103366643867823),(620,136902688047206),(624,129205368488123),(628,196819762864198),(632,869297544701935769),(657,15369609379),(663,104466222637219),(671,136902150922336),(680,1414184712981143578),(684,1941733),(686,1117002670965719143),(687,15238055509823473541175),(691,1116976276981882953),(694,140754200092774),(699,3911115109378759573510),(702,141303955857504),(703,120959769190533),(705,22972247214591635689095172),(707,14499438098204019703812),(708,12618036868861905264713),(709,14647012050793696116740),(712,139103993028772),(717,3481897),(719,3547417),(722,136902151168096),(724,1482917),(725,1117002667274330209),(727,119697676230361338300080194),(728,17946545552251550368166691031797145606),(730,115457101795691439982034950),(738,1523770),(741,129208187396260),(742,140754468929724),(750,103366241050772),(752,3547433),(756,4686035995256739479588),(759,3547445),(760,129203757678755),(765,3547447),(766,3383611),(767,3416379),(769,21104029986856292911396497556418797574),(771,3383639),(776,262470491963644302907209203716),(784,3449161),(785,3481959),(786,3514697),(789,13355991172),(790,2435123356610873835524),(792,3481969),(799,15839568005),(800,7416460412974904975462),(813,3514721),(817,869298094726267024),(819,3416421),(820,3449189),(821,37783433332437439971098660),(831,1396148323769114649),(832,89070643478552),(842,4612172439626294001684),(857,12986944727089064575008),(864,1720444884026663003),(872,633900564195426890571334475801),(881,123615100264523036400721926),(882,16980123837),(977,11474446824332237398038),(982,136904768544952),(998,128657692524572),(1007,4612235513113438879797),(1018,139104865829085),(1022,1917132),(1051,12986944725439058542621),(1056,208915598770235),(1057,3449141),(1061,7379517354441903448118),(1062,169328482099220),(1063,169328750534692),(1064,3481957),(1067,3383607),(1068,3383655),(1069,2941285),(1073,3416445),(1075,169328750534676),(1080,106390084249006641569308697),(1093,4685909891718998056985),(1095,1630311),(1100,3383679),(1101,3137893),(1104,563017031013466192),(1110,127558718529700),(1114,15705350341),(1117,314473646274705433077383626832),(1124,29319919527920164951162950),(1133,16644325508),(1135,208915598630941),(1137,99135717634043377827258376),(1155,869297544769233046),(1160,1031445275444060308),(1163,14093884496543493054526),(1169,12987079838376689066057),(1170,1657394489109307472),(1175,1396185707433091094),(1184,208915733127276),(1209,14966800539),(1213,1612358492500041798),(1220,1387164214258737172),(1222,169328482099236),(1229,26598323611591230288461832),(1233,1711437685778554909),(1234,1711436584387567645),(1246,1396172513494884405),(1249,7969714099905477402633),(1250,208915733127260),(1251,1612358492499787831),(1258,38388006895661207014055961),(1295,38387305919409498479935494),(1298,4685936915517530628169),(1299,238055474888712),(1305,572013784035156041),(1311,14093884482798926413883),(1317,267425577478586144759210360900),(1321,1153058409375342775),(1325,1720444883153936415),(1326,195720251220004),(1327,1720444884832018526),(1334,227057338966066),(1340,195720318328867),(1352,973113960601628158516812464134),(1359,69825901060151),(1363,4685909891718796730393),(1371,14093884496544365551703),(1378,463918595274367001),(1387,1153058408301600951),(1407,11400551756147777265689),(1419,4612122917624928198726),(1421,10330613570576935264281),(1422,129757943210201),(1443,13577375654783446949961),(1447,25502392427),(1448,16980574445),(1457,208915598680141),(1459,208915598680155),(1462,1396146123604959251),(1468,31133086873886977576714262),(1474,209468038537269),(1487,684603773108674584),(1498,136345952133193),(1502,10920936402533539414021),(1503,16644940005),(1509,196271013642290),(1512,36875853451931893033746457),(1516,16644915404),(1521,14647012061240331747334),(1529,252559717282665236499808698372),(1541,1860056471669530677),(1568,65289410679057909309161617),(1577,871539107576440137292622045205),(1584,314468810017979609205023719430),(1586,195720318328899),(1592,9150616505835381342361),(1607,9298059802902398820449),(1608,15238127531680229376025),(1621,477431044296507422),(1625,102266795630643),(1633,563000534916046868),(1635,1387138925356883993),(1640,1135012122008674428),(1653,84628386433217749590450201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451551 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1aa42c1866914f1 0x180c049809b012e 0x148402d87df0a66 0x13340c880010022) (w 0x32401d4031803a 0xfbc0c2815702ce 0x1e341e784190062 0xbc367802d0236)) (q (w 0xa1400e82250b8a 0xb600b80010022 0xec0eb80ff03ed 0xa140ab8167007a) (w 0xa142ee80d4805f 0x6a40d94031815a 0x42016c285005a 0x16d2019c01d096a))) (q (q (w 0x894276846d1136 0x64401986cf099a 0x7400884590a42 0xc40ec85c48067) (w 0xb401981b300ca 0x204a016c011003a 0x77c09a82a91116 0x400881270f9a)) (q (w 0xd340924031850a 0x16c41ee87ea8067 0x9dc08b88130302 0xec26281d703e2) (w 0x55c0b3802f007a 0x1d401980310292 0x437e82850b8a 0x20bc05480830412)))) (q (q (q (w 0x2a9c40940318f2e 0x4400087970062 0x7da016c017005a 0xbc090812503b6) (w 0x1362017c28500ea 0x59c039403184b6 0x1a402a403385e2 0xcfa01dc02d003a)) (q (w 0x177c605862508d2 0xf600e80110bb2 0x2fcc1b582170d69 0x26c01e81cd09fe) (w 0x204c03d82d70126 0x1fac1e980470742 0x437e82350062 0xbd400e81910022))) (q (q (w 0x105c01780410416 0xdc426384010a56 0x5c0088001098a 0xec034882f0106) (w 0xf61f7801d005a 0x20bc12d8cd10065 0x11745e58a788067 0x7416b838d0b0e)) (q (w 0x1ec049809b0002 0x104296820b1026 0xc43f580470066 0x437e8235050a) (w 0x20c01e80170022 0xb401d8069105e 0x10ec13e4051803a 0x19943348687124a))))) (q (q (q (q (w 0xf40c88051004e 0x20c37e80010022 0xb401d8069105e 0x13843e6403d803a) (w 0xbe1428cd1005e 0xaa432f8a270495 0x4440981131246 0xcc020852d0002)) (q (w 0xa1401887eb008e 0xf40c8801104b6 0x1a44178083002e 0xce00e802d0076) (w 0x13b40008a1f1175 0x131c26785030022 0xf3c4094051803a 0xbc020852d00a2))) (q (q (w 0x4400086fd098a 0xec4178017007a 0x9f2017c033005a 0x2d1c4928035079e) (w 0x9c33286690d0e 0x20c0c88033005e 0xec37e882f00d2 0x4008801d005a)) (q (w 0xa8200bc01b002e 0x11c18a401b96a2 0x9e249855f07a6 0xb52016c1330f29) (w 0xc0417f87d90a42 0x82438880110002 0xbe05480830f0a 0xc43e483d31495)))) (q (q (q (w 0xc0417e82ff0002 0xce00e81750e22 0xcc4bd885b18c9 0xed43ec802f099a) (w 0x5c17f87d702ea 0x5e0098011003a 0x5c37c80911021 0x4403880a90002)) (q (w 0x74c0ef8bd8805f 0x222c2e282a904e6 0xbc4178811154e 0x4400982910002) (w 0xbe054879500e2 0x1aba019c9230e31 0x5c00089a306b6 0x16e201ac01d0022))) (q (q (w 0x262201dcceb00a6 0x400e80990202 0xf601781b3002e 0x77c2c8802503ed) (w 0x50c0c187f50a7a 0x1b942e682e50a5e 0x13a012c3df0026 0x13e01283df0286)) (q (w 0xeb40ad8c410cc5 0x9402781e103b6 0x9600986e507be 0x74c1f7819f0541) (w 0x15da027c0130dca 0x1b0428282b1099e 0x29740cb84e70ab6 0x199c31887f50a7a)))))) (q (q (q (q (q (w 0x248c32a86590036 0x1be40c88899009e 0xe8420c85cd003a 0x4c01a882f0dca) (w 0x263200dc0010022 0x943f4801b0bca 0xd441781911022 0x1c8400e802f0366)) (q (w 0x245c408401b807a 0x179429682ad1132 0x7400d82af0b8a 0xbc0d980110002) (w 0x179402988128037 0x7439180991312 0x4c0ba80170002 0x15e414c40258022))) (q (q (w 0x92027c013007b 0x4c01a801b007a 0xb200dc02f0366 0x1e540098579045a) (w 0xbc0d9801b02de 0xae41d2401b803a 0x5fa012c0130dca 0x214452d883714ba)) (q (w 0x17b42f588990cb6 0x64415785c50bca 0x6cc00b809902a2 0x44000801300d2) (w 0x94016c01b003a 0x27544178811079e 0x6cc0c880170002 0x74008801300d2)))) (q (q (q (w 0x18b2012c6f90036 0x27404a835d08ba 0x22642f78a5b0442 0x44d186a30d5e) (w 0x82c29686f90322 0x9439082df0b8a 0x1a40d9801d002e 0xbe00880130036)) (q (w 0x29c3fa815502b5 0x139c154849d0afe 0x17142968ab7147e 0x964000881105be) (w 0xf7c5a880110026 0x17bc0778220806b 0xf7c32080350d7a 0x171410582590322))) (q (q (w 0x1a40d9801d05be 0x1dc00840358026 0x14600083cd002e 0x14b40008115156d) (w 0x248a029c8110022 0x14c35d865b18a6 0x1fa41e680510442 0x20bc4088419006a)) (q (w 0xb7c2e2820b005e 0x437c80250e42 0x1a40d98191002e 0x7400880130036) (w 0x1bf406b87ea805f 0x64400b800113aa 0x4c00d80690366 0xca01ac01d0022))))) (q (q (q (q (w 0x13341fd815d0caa 0x401a871300c2 0x1a40d98191002e 0xbc0188175003a) (w 0xf400880130036 0x42017c013005e 0x64400b800113aa 0x3841264031803a)) (q (w 0x52422083990696 0xf7c00982590002 0x13c460585c48067 0x106407182a90066) (w 0x1a8c22c8811111e 0xfec290866b0606 0x1ab432d801d0322 0x1c8400080171346))) (q (q (w 0x4c03481b30062 0xce00d802f0022 0x196c019807f0fd1 0x19ac35186ad0c0e) (w 0x429083fb1346 0x1a40d98191002e 0x7400880130036 0x1ac4084017805e)) (q (w 0xc2e2852d0416 0x400e80690366 0x1c82001c0110026 0x5c4178003004a) (w 0x1292001c02f0036 0xf3c016827f19a2 0x401886fd1026 0x96c01780690366)))) (q (q (q (w 0x600d80030026 0x4c00e849f00c1 0x6cc0c880010022 0xbc00e801b00d2) (w 0x6001804f0026 0x2a404180310fb1 0x4c3eb81750e22 0x43eb803d0002)) (q (w 0xe23380018026 0x4631f81f3000d 0xa441c9817d0001 0x6e3e181b3002f) (w 0x6144b9808508a1 0xa414280c7023a 0x200ec17107b6 0x3f400040118022))) (q (q (w 0x30c19782c4804b 0x423f847b116a 0xbe14b8310805b 0x2018c47f0001) (w 0x11e4000403388f6 0x13e18f8000806b 0x2028c4950001 0x148c000405388fa)) (q (w 0x15e18e800080ab 0x202dc8b50001 0x31c40004061915a 0x1962e5800080c7) (w 0x2034cb1d0001 0xd3c00040398072 0x1c61f2800080d7 0x2039c9110001))))))) (q (q (q (q (q (q (w 0xc6400040758756 0x1ee368800080ef 0x203fc3d70001 0xa54000408587d6) (w 0x2360cc80008117 0x2048c2150001 0x18fc00040938ab2 0x2b65df8000812f)) (q (w 0x205bc1a10001 0x1b400040b98252 0xe001822a80db 0x205dc1f30001) (w 0x3dc00040c1820e 0x30e2f887fc8003 0x1a00dc1dd0035 0x16c02940c9816e))) (q (q (w 0x25c46d405380ca 0xab464840cb815a 0xc5e8881081a3 0x1a8c08680e5169e) (w 0x171415680d10bca 0x1c8437c85210176 0x2b40bd801b0412 0x236a001c7950196)) (q (w 0x20ba05dc0970176 0x23400340038006 0x2fc3d1892e8197 0x8c4088be30b8a) (w 0x27142d783ef01d2 0x58c01486f90a42 0x72404f40d1850a 0x86c426833f0316)))) (q (q (q (w 0x215c2f785e10c42 0x34435186af0d52 0x2ed410486f9019a 0x131426480310606) (w 0x34603a87e90742 0x21340c581c7013d 0x215c2f785e10436 0x3444a086a30d5e)) (q (w 0x27e10486f9019a 0x1ab432d89231021 0x1fa404f89a307f6 0x236a04fc01b00ea) (w 0xc04f808d016e 0x1cc00e409f8f2a 0x761ed8029018e 0x171200fc01f00c5))) (q (q (w 0x7c1f7804d0022 0x2b4029803100b6 0x18a008c3db0df2 0x62404685e907de) (w 0x6c1ed82090022 0x20bc0018795013e 0x18ac07c40038026 0xb2008c0b7011a)) (q (w 0x940018075015a 0x135200dc7d70a62 0xa7c2a580070776 0x26406f401f856e) (w 0x11c1f782bf02a2 0x1c8409587e9010a 0x7c026c1b30f86 0x25c03f801b0062))))) (q (q (q (q (w 0x16a4026401f856e 0x6c15b807f003e 0x3b414c401f8006 0x6c00f882f0f86) (w 0x234061401b8fae 0xaea00fc055037a 0x7c003403181ca 0x136049801f812e)) (q (w 0x7a028c0510ff9 0xaf200dc01b015a 0x7e038808b011a 0xe2029c06b046d) (w 0x10b201cc04f016e 0x1ac13f834d0c56 0xc40f340398072 0x17f444c85ef025a))) (q (q (w 0x1a8c35786cf0f0a 0x1714262884100a6 0x9a018c0831966 0xc43cb87eb055a) (w 0x1400f806b0692 0x171429680a90106 0x6c00280c10072 0x15b407c8060803f)) (q (w 0x7c11880278a2e 0x7e00d800500d6 0x6ac00584bd00d1 0x96c52987ad0a3a) (w 0x234340400b80d6 0xac002800b003e 0x24c00d808b00e2 0x2c2bc8026803f)))) (q (q (q (w 0x1400f801b00d6 0x1f5c001400b8036 0xa944d180a48007 0x1d416180c88037) (w 0xfec49187e900ee 0x1ab405288990cb6 0x96400d82a50d46 0xc00588110a42)) (q (w 0xcb4017401b905e 0x1b40de808d0be2 0x29c03e88db00de 0xc00d83db02e2) (w 0x1d2001c7c30016 0x113a008c0770022 0xb200dc26d0492 0x4405680970196))) (q (q (w 0x5341ab40038006 0x62c04a84450b16 0x84c6618655002a 0x25a008c3fb034a) (w 0xa000c00100a2 0xadc05d4003809a 0x44c40840158006 0x542e2852d055a)) (q (w 0x83c1f787950fd2 0xadc03f80f1010a 0xe02687c30006 0x2c00181750009) (w 0x160af801a8007 0x2e0a0820104ed 0x1b4000c001000d 0xa041d481ac802b)))))) (q (q (q (q (q (w 0x91c010401b8006 0xbac021401f84da 0x2cc20989070386 0x19542e2800910e2) (w 0xfec0ac8cc30b76 0x2600182470132 0xc123827f0949 0x9e05e83b88043)) (q (w 0x16002827f09ad 0x16aa015c171015d 0xca016c003002a 0x91c00d402f811a) (w 0xc00a855c8037 0x189447188108063 0x1fa41d08567008e 0x86a019c0030e42))) (q (q (w 0x2d8c5a780e500ce 0xcc35685ed0073 0x1be400d85c50416 0x1c842b3810b0fae) (w 0xc400a87e90742 0x3c40d9802d105e 0x94032401b805a 0xa140b1802900ba)) (q (w 0x4c40bd8000804b 0x2de41d088e3008a 0xd4a000c003036a 0x122c426800d16c6) (w 0x21642f785e110c6 0x430e86270c3e 0x6d45bc8b17017e 0x61e68003064a)))) (q (q (q (w 0xc00a80d90049 0xd545da8010801b 0x17cc1dc89bd025e 0xe843eb86f9034a) (w 0x543f48003105e 0x842e24025801a 0x1e545da82590022 0x1f5c37c800d004a)) (q (w 0x20bc00a87e90742 0x3c400d81b3005a 0xe5c0fd400d805a 0x1a00dc8df169e) (w 0x3182003c05700aa 0xc0c01a402189d2 0x297c211801a804b 0x210c42b88990d52))) (q (q (w 0xc2908cc70bca 0xc6638aff0053 0x1945c28178805b 0x8c2e28bd90966) (w 0x1e00380c70fae 0x2894003809101f5 0x1fa4142881107a2 0x5ac00a80d90e42)) (q (w 0x8414740078006 0x1ad42aa8811064a 0x1c0d286730c3e 0x1fa402387d70df2) (w 0x13b42908721002a 0x4ac0d9800d0006 0x31400d4007801a 0xac44e38555064a))))) (q (q (q (q (w 0x6941c386730d6a 0x81c4178521036a 0x543f487d70df2 0x13b400e8795019a) (w 0x3400381b30006 0x12c01788da8037 0x5425b80ad0172 0x210425f8694803b)) (q (w 0x23c0a1802f098a 0x17144088325003a 0x1fa4103813f105e 0x5406c84ed04b2) (w 0x34003801b0006 0x9400740078366 0x189400180471022 0x142e288670bda))) (q (q (w 0x36400f8099015a 0x1fa40d987210062 0xc0068007002a 0xee44e181cc800b) (w 0x17942f588570b36 0x16c03281890436 0x3640178143006a 0x5c41ed80ad036a)) (q (w 0xc00a87950412 0xac00281b3001a 0x160068007000a 0x2adc35e85fb0771) (w 0x5438987e1017a 0xc27680050106 0x3ac3608610800f 0xc27688591132)))) (q (q (q (w 0x194c3598576801b 0x2d404d80cf001a 0x179450f82da801b 0xfc158800d109a) (w 0x132426881b5070e 0x13b400a884b1142 0xe8400280830a42 0xf4c51986e90f9e)) (q (w 0x18c45a3400d8006 0x14840d184d10d56 0x3438c400f8006 0x323c29080071466) (w 0xc00a884b02ca 0x1c4c01d87e0800f 0x42c01e8c8e801b 0x28cc1d0871907a6))) (q (q (w 0x212c0418007001a 0x1e0018015000a 0x2d9c5a786e30919 0x10ac020400d90ce) (w 0x188c0d180eb001a 0x1ad435c85ef10c6 0xc8455b82850d7a 0x1c4c3e486dd0fc2)) (q (w 0xf4647852109da 0x20c00a800704b6 0xa00dc003000a 0x296c655401d8856) (w 0xc27688990d82 0x213c0c5800c803f 0x132400f85e50d46 0xa1400e80411142)))))))) (q (q (q (q (q (w 0x1f3c37483d30216 0x28cc1d0800f0e32 0x13b464785210036 0x1c12d8083007a) (w 0x1e0018015000a 0x69401485f3004d 0xe1c02082a90272 0x15f42d28787153e)) (q (w 0x20c29086dd0f92 0x1400a82070fd6 0x5438980070006 0x3e42b83b8801b) (w 0x47c055803712e5 0x114c22b80810242 0x540b58285018e 0x1ec3e7802c8037))) (q (q (w 0x238c1ce8018803b 0x187c35a84e9144a 0x69419283d10ce6 0x7436787850f1a) (w 0x540818003008e 0x1694103800d0106 0x1c2be83d90036 0x271a00cc003000a)) (q (w 0x21c0d28673173e 0x6402487110d7e 0x20c2d283d90036 0x3400280070afa) (w 0x1e00281750006 0x3945b38b630211 0x2c087400d8436 0x32005c2490232)))) (q (q (q (w 0x17cc0b48863021a 0x8243f080bd0772 0x1c4c3e486dd0f0e 0x8c40df814f002a) (w 0xc0028083000e 0x1a8c42b80dc8033 0x86c072800d17c6 0x360018209021a)) (q (w 0x19fc5b38b630111 0x179442188570d52 0x8c4005400d801a 0x2e0018005000e) (w 0x2b143e786e90019 0x218c01c400d8006 0x238c313861f0bde 0x3436787850f1a))) (q (q (w 0xc1d083d3008e 0x1afc3888000801b 0x32cc006870b0e32 0x20c00c800b0082) (w 0x8c414281bf029e 0x540818007000a 0x8c40df814f01e2 0x60018007000a)) (q (w 0x400280070161 0x2e13f800a8003 0x1afc38c83cd0021 0x167c06d83a11636) (w 0x1a8c3578a6d0bde 0x10465989a50a4e 0x20c00080150016 0x2e0028175000a))))) (q (q (q (q (w 0xf2c00080090105 0x1c118800b15ae 0x17c4644009800a 0x1c4c38c83a1064a) (w 0x41fd80150012 0x8c40058ad70796 0x5d40018005000e 0x3c40814009800a)) (q (w 0xc0048007002a 0x1faa005c00502ea 0x54003800901e2 0x11c19a8b1a801b) (w 0xc39188130742 0x4041800d01e2 0x2c56b83cb0012 0x5d400280070462))) (q (q (w 0x3c2f24009800a 0x1e1c3f080db017a 0xd52005c0030e26 0x69c0978be30556) (w 0x166c4de83b916da 0x6d42f285eb10ae 0x1f3c374878d198e 0xa3a006c0030e32)) (q (w 0x52431280790732 0x32cc433899b0bda 0x11c04c810f0082 0x8c4005800d07a2) (w 0x4004853f002a 0xc0028083000e 0x1c13f80a2801f 0x104c00740118012)))) (q (q (q (w 0x1794303858907b2 0xf44008804110ce 0x1c005800d0132 0x20c00080090a7e) (w 0x3e0018015000a 0x16412185ff0aa1 0xe34155813101e6 0x2540c58a910006)) (q (w 0x213442780a1013a 0xc1928209036a 0x162c5f18bbc8033 0x122c05f84610556) (w 0x21642cd80590772 0x17942f5816910ae 0x6d400880410032 0x3c38886bf0e16))) (q (w 0x20c005800d064a 0x54004853f0002 0x16940018005000e 0x4c00b80050012) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h30 h52 h56 h58 h59 h60 h64 h73 h105 h107 h109
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2451551 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4127 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1171 71),(R Z2354 u42 42),Z3593⟩,⟨(R u71 Z364 71),Z1529,(R Z2593 u122 122),Z3823⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),(R u56 (R u24 Z2869 24) 56),Z3937⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),(R Z3314 u120 120),Z4034⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1313 u30 30) u58 58),Z2395,Z3654⟩,⟨Z478,Z1545,(R (R Z2646 u113 113) u123 123),Z3868⟩,⟨Z704,(R Z1761 u97 97),(R u57 Z3106 57),(R Z3957 u60 60)⟩,⟨Z909,(R u56 Z2028 56),Z3341,Z4054⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1366 u28 28) u59 59),(R Z2459 u64 64),Z3722⟩,⟨Z512,Z1584,(R u101 Z2742 101),Z3896⟩,⟨(R u71 Z746 71),Z1850,Z3200,(R Z3977 u60 60)⟩,⟨(R Z964 u84 84),(R (R Z2191 u41 41) u59 59),Z3437,(R Z4074 u32 32)⟩⟩,⟨⟨Z290,Z1433,(R u57 Z2503 57),Z3769⟩,⟨Z577,Z1635,(R Z2800 u120 120),Z3917⟩,⟨Z795,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z3258 u123 123) u125 125),(R Z4015 u22 22)⟩,⟨Z1060,(R u106 Z2265 106),Z3515,(R Z4106 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4131,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u57 Z1239 57),Z2369,Z3611⟩,⟨(R u1 Z389 1),Z1533,(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨Z674,Z1731,(R u57 Z2925 57),Z3942⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z3321,Z4039⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4159 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1331,Z2418,Z3661⟩,⟨(R u106 Z482 106),Z1553,Z2687,Z3876⟩,⟨(R u7 Z716 7),Z1788,(R u57 Z3116 57),Z3962⟩,⟨(R Z913 u84 84),(R Z2058 u120 120),Z3385,Z4059⟩⟩,⟨⟨(R Z163 u8 8),(R Z1388 u89 89),Z2465,Z3742⟩,⟨(R (R Z541 u73 73) u107 107),Z1589,(R u56 Z2755 56),(R Z3902 u22 22)⟩,⟨Z758,Z1865,(R Z3208 u125 125),(R Z4000 u22 22)⟩,⟨(R u20 Z973 20),(R (R Z2196 u41 41) u59 59),Z3452,Z4079⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),(R Z1444 u84 84),Z2547,Z3778⟩,⟨Z595,Z1644,(R u56 Z2807 56),(R Z3923 u107 107)⟩,⟨Z799,(R u37 Z1908 37),(R (R Z3263 u123 123) u125 125),(R Z4019 u32 32)⟩,⟨(R Z1075 u69 69),Z2269,Z3566,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4144 u60 60) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1248 57),(R Z2379 u109 109),Z3633⟩,⟨Z441,Z1537,Z2626,Z3833⟩,⟨(R Z678 u30 30),Z1750,Z3096,Z3946⟩,⟨(R u20 Z879 20),(R u101 (R u71 Z1988 71) 101),Z3325,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4166 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1338 u89 89) u122 122),Z2436,Z3668⟩,⟨(R Z487 u73 73),Z1572,(R (R Z2699 u84 84) u120 120),Z3880⟩,⟨(R u7 Z723 7),(R (R Z1817 u97 97) u107 107),Z3158,Z3966⟩,⟨(R u20 Z919 20),(R u106 (R u105 Z2148 105) 106),Z3401,Z4064⟩⟩,⟨⟨Z185,(R (R Z1393 u89 89) u123 123),Z2483,Z3756⟩,⟨Z548,Z1594,(R u56 Z2767 56),Z3906⟩,⟨Z771,Z1870,Z3226,(R Z4005 u22 22)⟩,⟨Z1041,Z2232,Z3467,Z4089⟩⟩,⟨⟨(R u71 Z322 71),(R Z1472 u30 30),(R (R Z2567 u52 52) u58 58),Z3784⟩,⟨Z599,(R Z1653 u88 88),(R Z2832 u23 23),Z3927⟩,⟨Z803,(R u37 Z1913 37),Z3296,Z4024⟩,⟨(R Z1123 u88 88),Z2332,Z3572,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,Z2388,Z3645⟩,⟨Z452,Z1541,(R (R Z2642 u113 113) u123 123),Z3841⟩,⟨Z699,(R u106 Z1755 106),(R (R Z3100 u122 122) u123 123),(R Z3952 u107 107)⟩,⟨Z897,Z2011,Z3333,Z4049⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1358,Z2444,Z3716⟩,⟨Z499,Z1580,(R u37 Z2716 37),Z3884⟩,⟨(R u71 Z739 71),(R Z1841 u52 52),(R (R Z3183 u30 30) u58 58),(R Z3972 u107 107)⟩,⟨(R Z943 u23 23),(R u106 Z2156 106),Z3432,(R Z4069 u32 32)⟩⟩,⟨⟨Z247,Z1426,(R u57 Z2490 57),Z3761⟩,⟨(R Z569 u28 28),Z1600,Z2796,(R Z3910 u32 32)⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),(R (R Z3234 u59 59) u64 64),(R Z4010 u22 22)⟩,⟨Z1053,(R u106 Z2261 106),Z3508,Z4099⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1498 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3791⟩,⟨(R Z621 u5 5),(R Z1657 u88 88),(R Z2855 u120 120),(R Z3933 u60 60)⟩,⟨Z808,(R u101 Z1934 101),Z3303,Z4029⟩,⟨Z1127,Z2344,Z3578,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1172 71),(R u106 Z2366 106),Z3596⟩,⟨(R u71 Z365 71),Z1530,Z2594,Z3826⟩,⟨Z653,Z1712,(R u56 (R u24 Z2875 24) 56),Z3938⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),Z3317,(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4155 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2401,Z3656⟩,⟨(R u106 Z479 106),Z1546,Z2675,Z3873⟩,⟨(R u7 Z710 7),Z1765,(R u57 Z3110 57),Z3958⟩,⟨Z910,Z2048,Z3353,Z4055⟩⟩,⟨⟨Z156,(R Z1367 u59 59),(R Z2460 u64 64),Z3724⟩,⟨Z514,Z1585,(R (R Z2748 u113 113) u125 125),Z3897⟩,⟨(R u71 Z748 71),Z1856,(R (R Z3205 u122 122) u125 125),Z3978⟩,⟨(R Z966 u84 84),(R (R Z2193 u41 41) u59 59),Z3439,(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨Z293,Z1436,(R u57 Z2506 57),Z3774⟩,⟨Z583,Z1638,(R Z2801 u120 120),Z3918⟩,⟨Z796,Z1905,(R (R Z3259 u123 123) u125 125),(R Z4016 u22 22)⟩,⟨Z1064,Z2266,Z3524,Z4107⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4140 u107 107),Z35,Z35⟩,(R u57 Z1242 57),(R u106 Z2372 106),Z3613⟩,⟨(R u1 Z398 1),Z1534,(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨(R Z675 u30 30),(R Z1734 u42 42),(R u57 Z2927 57),Z3943⟩,⟨(R u20 Z866 20),(R u37 (R u7 Z1971 7) 37),Z3322,Z4040⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1335 u89 89),(R (R Z2430 u107 107) u109 109),Z3663⟩,⟨(R u106 Z484 106),Z1565,(R (R Z2695 u84 84) u120 120),Z3877⟩,⟨(R u7 Z719 7),Z1791,(R u57 Z3117 57),Z3963⟩,⟨(R Z914 u84 84),(R Z2060 u120 120),Z3386,Z4060⟩⟩,⟨⟨Z178,(R (R Z1389 u89 89) u123 123),Z2470,Z3746⟩,⟨(R (R Z545 u73 73) u107 107),Z1590,Z2758,Z3903⟩,⟨Z759,Z1866,(R (R Z3209 u122 122) u125 125),(R Z4001 u22 22)⟩,⟨(R u24 (R u20 Z976 20) 24),Z2223,Z3454,Z4081⟩⟩,⟨⟨(R u71 Z319 71),(R Z1446 u84 84),(R (R Z2562 u52 52) u58 58),Z3780⟩,⟨Z596,Z1645,(R u56 Z2808 56),(R Z3924 u107 107)⟩,⟨Z800,(R u37 Z1910 37),Z3291,Z4020⟩,⟨Z1107,(R u37 Z2278 37),Z3568,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4145 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1250 57),Z2382,Z3635⟩,⟨Z443,Z1538,Z2627,Z3835⟩,⟨Z679,(R u106 Z1752 106),Z3097,Z3948⟩,⟨(R u20 Z880 20),(R u101 (R u71 Z1997 71) 101),Z3327,Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4167,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1339 u89 89) u122 122),Z2437,Z3670⟩,⟨Z493,(R (R Z1574 u23 23) u32 32),Z2700,Z3881⟩,⟨(R u7 Z725 7),Z1818,(R (R Z3179 u58 58) u64 64),Z3968⟩,⟨(R u20 Z921 20),(R u106 (R u105 Z2150 105) 106),Z3403,(R Z4065 u32 32)⟩⟩,⟨⟨(R Z188 u84 84),Z1421,Z2484,Z3758⟩,⟨Z551,Z1595,Z2784,Z3907⟩,⟨(R (R Z779 u8 8) u32 32),(R u37 Z1873 37),Z3231,(R Z4006 u22 22)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),Z2241,Z3469,Z4091⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1495 u89 89) u125 125),Z2579,Z3786⟩,⟨Z602,(R Z1654 u88 88),Z2843,Z3928⟩,⟨Z804,(R u37 Z1914 37),Z3297,(R Z4026 u107 107)⟩,⟨(R Z1124 u88 88),Z2333,Z3574,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4150 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2389,Z3651⟩,⟨Z454,Z1542,(R Z2643 u113 113),Z3854⟩,⟨Z700,(R u106 Z1756 106),(R (R Z3101 u122 122) u123 123),Z3953⟩,⟨Z899,Z2022,Z3335,(R Z4050 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1363 u28 28) u59 59),Z2446,Z3718⟩,⟨Z500,Z1581,Z2722,Z3885⟩,⟨(R u71 Z740 71),(R Z1842 u52 52),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3973⟩,⟨Z954,(R u106 Z2161 106),Z3433,(R (R Z4071 u32 32) u107 107)⟩⟩,⟨⟨Z265,Z1427,(R u57 Z2493 57),Z3762⟩,⟨(R Z570 u28 28),Z1603,Z2797,Z3913⟩,⟨Z790,(R u101 Z1889 101),(R (R Z3236 u59 59) u64 64),(R Z4011 u22 22)⟩,⟨Z1054,(R u106 Z2262 106),Z3509,Z4101⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1499 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3792⟩,⟨Z628,(R Z1658 u88 88),(R Z2856 u120 120),(R Z3934 u60 60)⟩,⟨Z811,(R u101 Z1935 101),Z3306,(R Z4031 u60 60)⟩,⟨(R Z1128 u88 88),Z2345,Z3579,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4129,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1174 71),(R u106 Z2367 106),Z3608⟩,⟨(R u71 Z367 71),Z1531,Z2606,Z3827⟩,⟨Z663,Z1724,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3939⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),Z3318,Z4036⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1325,Z2404,Z3658⟩,⟨Z480,Z1547,Z2676,Z3874⟩,⟨(R u7 Z713 7),Z1773,(R u57 Z3111 57),Z3959⟩,⟨(R Z911 u84 84),Z2052,Z3382,(R Z4057 u107 107)⟩⟩,⟨⟨(R u20 Z157 20),Z1372,(R Z2461 u64 64),Z3726⟩,⟨Z515,Z1586,Z2753,Z3898⟩,⟨(R u71 Z749 71),Z1857,(R (R Z3206 u122 122) u125 125),Z3979⟩,⟨(R Z968 u84 84),(R (R Z2194 u41 41) u59 59),Z3449,(R Z4077 u32 32)⟩⟩,⟨⟨(R Z296 u69 69),Z1439,Z2511,Z3775⟩,⟨Z584,Z1639,(R Z2805 u120 120),Z3919⟩,⟨Z797,(R u37 Z1906 37),(R (R Z3260 u123 123) u125 125),Z4017⟩,⟨Z1067,Z2267,Z3563,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4141 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1244 57),(R u106 Z2373 106),Z3620⟩,⟨(R Z410 u41 41),Z1535,(R (R Z2619 u52 52) u59 59),Z3831⟩,⟨(R Z676 u30 30),(R Z1737 u42 42),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3944⟩,⟨(R u20 Z868 20),(R u37 (R u7 Z1973 7) 37),Z3323,(R Z4042 u107 107)⟩⟩,⟨⟨⟨Z88,Z4161,Z88,Z88⟩,(R (R Z1336 u89 89) u122 122),(R (R Z2434 u107 107) u109 109),Z3665⟩,⟨(R u106 Z485 106),Z1566,(R (R Z2696 u84 84) u120 120),Z3878⟩,⟨(R u7 Z720 7),(R (R Z1813 u97 97) u107 107),(R u57 Z3118 57),Z3964⟩,⟨(R Z916 u84 84),(R Z2061 u120 120),Z3388,(R Z4062 u60 60)⟩⟩,⟨⟨Z180,(R (R Z1390 u89 89) u123 123),Z2475,Z3752⟩,⟨Z546,Z1591,(R u56 Z2764 56),Z3904⟩,⟨Z762,Z1868,Z3211,(R (R Z4002 u22 22) u32 32)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z2228,Z3456,Z4082⟩⟩,⟨⟨(R u71 Z320 71),(R Z1469 u30 30),(R (R Z2563 u52 52) u58 58),Z3782⟩,⟨Z597,Z1648,(R u56 Z2811 56),Z3925⟩,⟨Z801,(R u37 Z1911 37),Z3293,Z4022⟩,⟨Z1120,(R Z2299 u41 41),Z3569,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4146 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1251 57),Z2383,Z3641⟩,⟨Z446,Z1539,Z2630,Z3837⟩,⟨Z680,(R u106 Z1753 106),Z3098,Z3949⟩,⟨Z884,(R u101 (R u71 Z1999 71) 101),Z3328,(R Z4047 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1341,Z2439,Z3675⟩,⟨Z496,(R (R Z1577 u23 23) u32 32),(R u37 Z2710 37),Z3882⟩,⟨Z728,Z1819,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3969⟩,⟨(R u20 Z926 20),(R u106 (R u105 Z2152 105) 106),Z3412,(R Z4067 u32 32)⟩⟩,⟨⟨(R Z190 u84 84),Z1423,Z2486,Z3759⟩,⟨Z557,Z1597,Z2786,Z3908⟩,⟨(R (R Z782 u8 8) u32 32),(R u37 Z1879 37),(R (R Z3232 u59 59) u64 64),(R Z4007 u22 22)⟩,⟨Z1050,(R (R Z2249 u42 42) u60 60),Z3500,Z4093⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1496 u89 89) u125 125),Z2580,Z3787⟩,⟨Z605,Z1655,Z2847,Z3929⟩,⟨Z805,Z1931,Z3300,Z4027⟩,⟨(R Z1125 u88 88),Z2339,Z3575,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2392,Z3652⟩,⟨Z457,Z1543,(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨Z701,Z1757,(R (R Z3102 u122 122) u123 123),Z3954⟩,⟨Z907,(R u56 Z2023 56),Z3337,Z4051⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1364 u28 28) u59 59),(R Z2456 u64 64),Z3719⟩,⟨Z503,Z1582,(R u101 Z2729 101),Z3886⟩,⟨(R u71 Z742 71),(R Z1843 u52 52),Z3198,Z3974⟩,⟨Z958,(R (R u106 Z2169 106) u122 122),Z3434,(R Z4072 u32 32)⟩⟩,⟨⟨Z284,Z1430,(R u57 Z2497 57),Z3763⟩,⟨(R Z571 u28 28),Z1604,Z2798,Z3915⟩,⟨Z791,(R u101 Z1892 101),Z3246,(R Z4012 u22 22)⟩,⟨Z1056,(R u106 Z2263 106),Z3512,Z4103⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1527,(R (R Z2591 u113 113) u122 122),Z3801⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u37 (R u1 Z1666 1) 37),(R Z2857 u120 120),Z3935⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z3309,Z4032⟩,⟨(R u71 Z1167 71),Z2349,Z3589,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1175 71),(R u106 Z2368 106),Z3610⟩,⟨(R Z386 u88 88),Z1532,(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨Z665,Z1728,(R u57 Z2923 57),(R Z3941 u22 22)⟩,⟨(R (R Z859 u89 89) u113 113),Z1958,Z3319,Z4038⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4157,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1326,Z2406,Z3660⟩,⟨(R u106 Z481 106),Z1551,Z2681,Z3875⟩,⟨(R u7 Z714 7),Z1787,(R u57 Z3112 57),(R Z3961 u22 22)⟩,⟨(R Z912 u84 84),Z2055,Z3384,Z4058⟩⟩,⟨⟨(R u20 Z161 20),Z1384,Z2463,Z3735⟩,⟨Z525,Z1588,(R u56 Z2754 56),(R Z3901 u22 22)⟩,⟨(R u71 Z751 71),Z1860,(R (R Z3207 u122 122) u125 125),(R Z3999 u22 22)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z2195 u59 59),Z3451,(R Z4078 u32 32)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1441 u84 84),Z2541,Z3776⟩,⟨Z594,Z1642,Z2806,Z3920⟩,⟨Z798,(R u37 Z1907 37),(R Z3262 u123 123),Z4018⟩,⟨(R Z1073 u69 69),Z2268,Z3564,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4142 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1245 57),(R u106 Z2374 106),Z3632⟩,⟨Z440,Z1536,(R Z2620 u59 59),Z3832⟩,⟨(R Z677 u30 30),(R u106 Z1749 106),Z3095,(R Z3945 u32 32)⟩,⟨(R u20 Z878 20),(R u37 (R u7 Z1974 7) 37),Z3324,Z4043⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4165 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1337 u89 89) u122 122),Z2435,Z3666⟩,⟨(R u106 Z486 106),Z1569,(R (R Z2698 u84 84) u120 120),Z3879⟩,⟨(R u7 Z722 7),(R Z1814 u97 97),(R u57 Z3124 57),(R Z3965 u32 32)⟩,⟨Z917,(R u106 (R u105 Z2145 105) 106),Z3390,Z4063⟩⟩,⟨⟨Z182,(R (R Z1391 u89 89) u123 123),Z2482,Z3754⟩,⟨Z547,Z1592,(R u56 Z2765 56),Z3905⟩,⟨Z765,Z1869,Z3225,(R Z4003 u22 22)⟩,⟨Z1023,Z2230,Z3458,(R Z4087 u107 107)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1470 u30 30),(R (R Z2565 u52 52) u58 58),Z3783⟩,⟨Z598,Z1651,Z2817,Z3926⟩,⟨Z802,(R u37 Z1912 37),Z3294,Z4023⟩,⟨Z1121,Z2329,Z3570,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1253 57),Z2385,Z3644⟩,⟨Z451,Z1540,(R (R Z2641 u113 113) u123 123),Z3840⟩,⟨Z682,Z1754,(R (R Z3099 u122 122) u123 123),Z3950⟩,⟨Z895,(R u101 (R u71 Z2000 71) 101),Z3331,Z4048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1353,Z2440,Z3679⟩,⟨Z497,(R (R Z1578 u23 23) u32 32),(R u37 Z2712 37),Z3883⟩,⟨(R u71 Z736 71),(R Z1839 u52 52),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3970⟩,⟨Z932,(R u106 Z2154 106),Z3427,(R Z4068 u32 32)⟩⟩,⟨⟨(R Z191 u84 84),Z1424,Z2487,Z3760⟩,⟨(R Z567 u28 28),Z1598,Z2788,(R Z3909 u32 32)⟩,⟨Z787,(R u37 Z1880 37),(R (R Z3233 u59 59) u64 64),(R (R Z4009 u22 22) u107 107)⟩,⟨Z1051,(R u106 Z2260 106),Z3501,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1497 u125 125),Z2583,Z3789⟩,⟨Z609,(R Z1656 u88 88),Z2850,Z3930⟩,⟨Z806,(R u101 Z1932 101),Z3302,Z4028⟩,⟨(R Z1126 u88 88),Z2343,Z3577,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1312 u28 28) u58 58),Z2394,Z3653⟩,⟨(R Z462 u42 42),Z1544,(R Z2645 u123 123),Z3866⟩,⟨Z702,(R u106 Z1758 106),(R Z3104 u122 122),Z3955⟩,⟨Z908,(R u56 Z2025 56),Z3339,Z4053⟩⟩,⟨⟨Z141,(R (R Z1365 u28 28) u59 59),(R Z2458 u64 64),Z3721⟩,⟨Z509,Z1583,(R u101 Z2736 101),Z3895⟩,⟨(R u71 Z745 71),(R Z1844 u52 52),Z3199,Z3975⟩,⟨Z961,Z2188,Z3436,(R Z4073 u32 32)⟩⟩,⟨⟨Z287,Z1432,(R u57 Z2499 57),Z3764⟩,⟨(R Z572 u28 28),Z1633,Z2799,Z3916⟩,⟨Z794,(R u101 Z1896 101),Z3247,(R (R Z4014 u22 22) u60 60)⟩,⟨Z1058,(R u106 Z2264 106),Z3514,Z4104⟩⟩,⟨⟨(R u71 Z361 71),Z1528,(R (R Z2592 u113 113) u122 122),Z3820⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u37 (R u1 Z1672 1) 37),(R u56 (R u24 Z2863 24) 56),Z3936⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),(R Z3311 u120 120),Z4033⟩,⟨(R u71 Z1169 71),(R Z2351 u42 42),Z3591,(R Z4126 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
