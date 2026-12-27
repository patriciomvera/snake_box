import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 4362346527) (lf 15436734566) (lf 4362346527) (lf 4362346527)) (lf 69823216705591) (lf 1062975421309026468)) (node (node (lf 24740957888517) (lf 3391851) (lf 24740957888517) (lf 24740957888517)) (lf 1368103) (lf 1630279) (lf 7449927727)) (node (node (lf 945840594210685075) (lf 92369177608216) (lf 945840594210685075) (lf 945840594210685075)) (lf 11068262641749675245580) (lf 663629) (lf 17114833147)) (node (node (lf 119307280507029) (lf 12080144436) (lf 119307280507029) (lf 119307280507029)) (lf 864788446912544912) (lf 6241869853) (lf 3227913))) (node (node (node (lf 873787397950718084) (lf 3473729) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893777) (lf 17047519358) (lf 106113677893777) (lf 106113677893777)) (lf 105015911309487) (lf 1908841)) (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (lf 127005338427555) (lf 647245) (lf 7449747505)) (node (node (lf 46732801122309) (lf 92369446043676) (lf 46732801122309) (lf 46732801122309)) (lf 1062944631225090188) (lf 51132995624981) (lf 141304224768237)) (node (node (lf 102814874558611) (lf 116560447045686) (lf 102814874558611) (lf 102814874558611)) (lf 1387137825643986964) (lf 139103053766813) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 1441187619047604256) (lf 7181459499)) (node (node (lf 1140957193) (lf 10469212167) (lf 1140957193) (lf 1140957193)) (lf 10920688686960707141640) (lf 1925339) (lf 811091)) (node (node (lf 117110136348821) (lf 94569274638376) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 52232641470487) (lf 14093884496544365527102)) (node (node (lf 121506840682645) (lf 139650460008506) (lf 121506840682645) (lf 121506840682645)) (lf 93696104730988573316399126) (lf 105785658223678075989245982) (lf 3522845))) (node (node (node (lf 22541666164741) (lf 3277149) (lf 22541666164741) (lf 22541666164741)) (lf 99517413499043) (lf 1630403) (lf 68726792233005)) (node (node (lf 14027071633) (lf 1695751) (lf 14027071633) (lf 14027071633)) (lf 58826892337187) (lf 14832738501) (lf 2097384)) (node (node (lf 84023517546408279781031942) (lf 100067101294636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288703017) (lf 8255168603) (lf 3162371)) (node (node (lf 6375858207) (lf 1597526) (lf 6375858207) (lf 6375858207)) (lf 104466155389082) (lf 6913024035) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3506487) (lf 286739) (lf 286739)) (node (lf 2214830097) (lf 17047347326) (lf 2214830097) (lf 2214830097)) (lf 69823216672799) (lf 56631493189671)) (node (node (lf 9887797121270329483268) (lf 3441009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628003282983) (lf 14564253893) (lf 69826438291503)) (node (node (lf 29139004465171) (lf 102264782405656) (lf 29139004465171) (lf 29139004465171)) (lf 11068532859376786243596) (lf 1728595) (lf 17114816747)) (node (node (lf 972861642219094152) (lf 116560312827956) (lf 972861642219094152) (lf 972861642219094152)) (lf 3557187619) (lf 8389369941) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (lf 864779649611399312) (lf 140200551866527) (lf 1908967)) (node (node (lf 9961593105864873607174) (lf 3473789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8486285992611741450374) (lf 876623) (lf 1657385143260479568)) (node (node (lf 117108257235091) (lf 102265050841116) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 12544200348022960848916) (lf 140754468946156)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 1482900) (lf 139103053652125) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 141300197630113) (lf 16040943843)) (node (node (lf 5435957257) (lf 11543085063) (lf 5435957257) (lf 5435957257)) (lf 10920940892388331913224) (lf 6241787981) (lf 2056419)) (node (node (lf 7822230218758660702340) (lf 105564391079976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 103367511432038939215052822) (lf 141304358887615)) (node (node (lf 990879889489084564) (lf 13893107776) (lf 990879889489084564) (lf 990879889489084564)) (lf 12282282134) (lf 6376103969) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552453) (lf 46734412128261) (lf 139104127590605)) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 15906480269) (lf 17181769944)) (node (node (lf 711652314142883974) (lf 13087637548) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362477609) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 14966595743) (lf 15436636262) (lf 14966595743) (lf 14966595743)) (lf 1126004372998013082) (lf 15772475619) (lf 3375405)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 138552693194836) (lf 4362346521) (lf 4362346521)) (lf 106115691405487) (lf 108203214755541699262988326)) (node (node (lf 95118293082253) (lf 3359091) (lf 95118293082253) (lf 95118293082253)) (lf 56628540203047) (lf 14564237449) (lf 1144045712696983758)) (node (node (lf 29139004497941) (lf 10201194520) (lf 29139004497941) (lf 29139004497941)) (lf 130303739125901) (lf 6107619411) (lf 16846119099)) (node (node (lf 32437673631771) (lf 138550545711156) (lf 32437673631771) (lf 32437673631771)) (lf 3691405331) (lf 8389369885) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (lf 6644080675) (lf 9371810785588483047582) (lf 15638241449)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 1384489) (lf 1695949) (lf 1657384043480219696)) (node (node (lf 86321931657349) (lf 10469629980) (lf 86321931657349) (lf 86321931657349)) (lf 4228243499) (lf 121510330785941) (lf 2089087)) (node (node (lf 10478164982626875817996) (lf 13087752250) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1499191) (lf 1135028616763637916) (lf 3473689))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (lf 29140078370853) (lf 1153027620231053472) (lf 9224444023324234498218)) (node (node (lf 82209907429036952849055752) (lf 12214255623) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8560081976655523119240) (lf 7315497029) (lf 8523800679)) (node (node (lf 47830433718291) (lf 13892911144) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 5973401625) (lf 1153061709118423230)) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (lf 34638576050203) (lf 5973352481) (lf 3211559))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (lf 125905424130181) (lf 15369674949) (lf 1135037413930598604)) (node (node (lf 1812127763) (lf 1867911) (lf 1812127763) (lf 1812127763)) (lf 129204361732267) (lf 647239) (lf 8389615707)) (node (node (lf 1253401) (lf 11543429164) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 14832853147) (lf 3326211)) (node (node (lf 12819095703) (lf 17047249022) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 128108474425509) (lf 3522861)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 16912449622) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 1071984270166999206)) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774371) (lf 1044949476048404616) (lf 7449976937)) (node (node (lf 46732801155093) (lf 15302066200) (lf 46732801155093) (lf 46732801155093)) (lf 130303739076749) (lf 14295916691) (lf 208915598884956)) (node (node (lf 10404368998033204142098) (lf 12214362166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140480991253) (lf 68725718491165) (lf 3457297))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 1441187619047604256) (lf 7315742763)) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (lf 57727649128487) (lf 1794255) (lf 974899)) (node (node (lf 117108257235077) (lf 15302098972) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 990910679573217428) (lf 69826438225983)) (node (node (lf 121506840682651) (lf 12482953274) (lf 121506840682651) (lf 121506840682651)) (lf 11437512784544503578662) (lf 8523604059) (lf 3244315))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (lf 10773096719422698307588) (lf 581699) (lf 68726792478765)) (node (node (lf 10805715081) (lf 12885426183) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 7315496973) (lf 7986798647)) (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 3288719401) (lf 14564368537) (lf 141304359002305)) (node (node (lf 4228112411) (lf 1695939) (lf 4228112411) (lf 4228112411)) (lf 11585104751532957843482) (lf 1585318751787155488) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125906229436549) (lf 117111747289221) (lf 7449960551)) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (lf 129205167022243) (lf 1695943) (lf 8523833403)) (node (node (lf 10330573015638421454868) (lf 139649520484396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751766673) (lf 9224371956933029675162) (lf 3514795)) (node (node (lf 1318945) (lf 1695830) (lf 1318945) (lf 1318945)) (lf 69823350956087) (lf 128108474179749) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 16912449615) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705583) (lf 1062977070777794724)) (node (node (lf 42334217674757) (lf 3285391) (lf 42334217674757) (lf 42334217674757)) (lf 30239321546787) (lf 12027664488512300269574) (lf 8523735087)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (lf 11068532859376786292772) (lf 5436448785) (lf 16980599019)) (node (node (lf 720660063086346376) (lf 13087703092) (lf 720660063086346376) (lf 720660063086346376)) (lf 864788446912512144) (lf 68725718605909) (lf 3326217))) (node (node (node (lf 1089541) (lf 3506497) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 138553901154406) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309471) (lf 7047274537)) (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 127005875298467) (lf 630851) (lf 7315726417)) (node (node (lf 83418980732527781374738436) (lf 94568469331996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1062946280693858444) (lf 12544200349672429731908) (lf 139105067180253)) (node (node (lf 120409073885339) (lf 12214517814) (lf 120409073885339) (lf 120409073885339)) (lf 1387137825643986964) (lf 139103053717709) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 175926222913568) (lf 109412288176133265261609002)) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 811059)) (node (node (lf 117110136283269) (lf 98967321215016) (lf 117110136283269) (lf 117110136283269)) (lf 16040468655) (lf 103367511432038939215151174) (lf 14093884494345342271550)) (node (node (lf 121506840682637) (lf 12885450816) (lf 121506840682637) (lf 121506840682637)) (lf 104465886920854) (lf 140202699612319) (lf 3178785))) (node (node (node (lf 22541666230281) (lf 3277151) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 1728707) (lf 139104127639781)) (node (node (lf 14027202705) (lf 1105999) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 15906480325) (lf 2097368)) (node (node (lf 100615582834835) (lf 102266124582956) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605713) (lf 6376087579) (lf 3187075)) (node (node (lf 10805829787) (lf 1867843) (lf 10805829787) (lf 10805829787)) (lf 137451705688234) (lf 15504023779) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 4362346525) (lf 14227783764) (lf 4362346525) (lf 4362346525)) (lf 96114251527134608856825886) (lf 61029808136231)) (node (node (lf 9887797121271134789636) (lf 3457393) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 56628540153895) (lf 14564335815) (lf 140203773485287)) (node (node (lf 46731190509587) (lf 105563317338136) (lf 46731190509587) (lf 46731190509587)) (lf 97318390292645) (lf 5839167571) (lf 17114816731)) (node (node (lf 972865490711134344) (lf 12080300084) (lf 972865490711134344) (lf 972865490711134344)) (lf 3557187603) (lf 6241820701) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 140200551833775) (lf 15638257833)) (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (lf 8486322021408760414342) (lf 876611) (lf 1657385143260479536)) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (lf 4228259887) (lf 12544200349672429617172) (lf 140754468946140)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 12148048020) (lf 1135028616763703500) (lf 3375385))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (lf 24741763391523) (lf 106115624206496) (lf 16846282987)) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (lf 128104447402149) (lf 7315529805) (lf 2056403)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 1777753) (lf 141304358756543)) (node (node (lf 990879889489084556) (lf 116561118134336) (lf 990879889489084556) (lf 990879889489084556)) (lf 104465886920854) (lf 6376005665) (lf 3195173))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (lf 125905692598437) (lf 1459208065340948484) (lf 139104127590573)) (node (node (lf 1812111379) (lf 704519) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318601250) (lf 8707854109071898083468) (lf 2056315)) (node (node (lf 819738705199775878) (lf 11543371820) (lf 819738705199775878) (lf 819738705199775878)) (lf 3288670225) (lf 14967087323) (lf 3260675)) (node (node (lf 10671579287) (lf 16912449603) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 15504007331) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3211583) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 139652204838996) (lf 4362346513) (lf 4362346513)) (lf 106115691405471) (lf 108203214782563847118569510)) (node (node (lf 112710479126669) (lf 3391859) (lf 112710479126669) (lf 112710479126669)) (lf 88859811084653856798556166) (lf 15637979273) (lf 1076488969238724782)) (node (node (lf 46731190542357) (lf 13892780056) (lf 46731190542357) (lf 46731190542357)) (lf 97318390243469) (lf 5839151123) (lf 2072701)) (node (node (lf 32437539397651) (lf 139650057355316) (lf 32437539397651) (lf 32437539397651)) (lf 3959840803) (lf 68725718556749) (lf 3260687))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 9371806279240076607646) (lf 15638241449)) (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 26940786663461) (lf 1679555) (lf 1007735)) (node (node (lf 99516339658901) (lf 13892812828) (lf 99516339658901) (lf 99516339658901)) (lf 7449468971) (lf 117112149942421) (lf 69827243663455)) (node (node (lf 10478164982626875768844) (lf 12482895930) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 34638307581975) (lf 1135028616360984732) (lf 3490073))) (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (lf 24741763391493) (lf 140750441808032) (lf 1941613)) (node (node (lf 10805715085) (lf 12214919222) (lf 10805715085) (lf 10805715085)) (lf 1044928033423917192) (lf 5167947789) (lf 8523800663)) (node (node (lf 30238650343447) (lf 116559507521576) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 5973385241) (lf 1153061708313116862)) (node (node (lf 2214846491) (lf 138551351017536) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 1585318752055656528) (lf 3260711))) (node (node (node (lf 10268844169) (lf 3539297) (lf 10268844169) (lf 10268844169)) (lf 99517413499013) (lf 14295801989) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 15435874311) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 778319) (lf 8389615675)) (node (node (lf 18143619768341) (lf 15302230060) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 14967070931) (lf 3350935)) (node (node (lf 14966579351) (lf 14227767375) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 130307497681061) (lf 3457327)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 106113677910169) (lf 17046683734) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 1044962122311188646)) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059377319) (lf 1044953874094915720) (lf 7449976913)) (node (node (lf 29139004465157) (lf 126454038577176) (lf 29139004465157) (lf 29139004465157)) (lf 792728653582860428) (lf 14698569875) (lf 1711436586065690716)) (node (node (lf 10404369013426501148690) (lf 13087719478) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387137825643986964) (lf 105181121517887267174711324) (lf 3490065))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 175926223028272) (lf 7449960547)) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 57727112241161) (lf 1925327) (lf 1007715)) (node (node (lf 117110136316053) (lf 126454307012636) (lf 117110136316053) (lf 117110136316053)) (lf 91277957943850287122169894) (lf 972894631594852500) (lf 14093884496544902529118)) (node (node (lf 121506572230805) (lf 15302344762) (lf 121506572230805) (lf 121506572230805)) (lf 11437512784544503578646) (lf 8523604055) (lf 3277083))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (lf 95119098552483) (lf 680003) (lf 8389501005)) (node (node (lf 11879456905) (lf 12886007872) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 14027432133) (lf 7986667575)) (node (node (lf 47832447049751) (lf 138549740404776) (lf 47832447049751) (lf 47832447049751)) (lf 4362477615) (lf 1777817) (lf 17249067201)) (node (node (lf 6375596059) (lf 14227767363) (lf 6375596059) (lf 6375596059)) (lf 11585104749883086422042) (lf 1585317652275527712) (lf 3457321))) (node (node (node (lf 1155085) (lf 3506535) (lf 1155085) (lf 1155085)) (lf 6641602578041397330052) (lf 125907840311429) (lf 8523735147)) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 1827023) (lf 8255266875)) (node (node (lf 10330573011789929414664) (lf 100067638165556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751733905) (lf 1810525) (lf 3547567)) (node (node (lf 35736342749213) (lf 1867855) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956079) (lf 1062977070778040516) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 16913129596) (lf 2214830105) (lf 2214830105)) (lf 69823216705567) (lf 1892455)) (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (lf 56627600613411) (lf 12027736546106338197510) (lf 69826438324327)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 90673421184014633310388236) (lf 663569) (lf 16980599003)) (node (node (lf 7969714099905612644488) (lf 12080242740) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691421747) (lf 68725718605853) (lf 3178765))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 864779649745649816) (lf 139653412798566) (lf 864779649745649816) (lf 864779649745649816)) (lf 140200551866551) (lf 15638257893)) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 127005875364007) (lf 876621) (lf 7315529777)) (node (node (lf 86321931657363) (lf 98966515908636) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 12544200349672429731860) (lf 141304224653533)) (node (node (lf 120409073868947) (lf 15302311990) (lf 120409073868947) (lf 120409073868947)) (lf 169328347742228) (lf 121510330736797) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (lf 15235113123) (lf 141300197744817) (lf 16040960235)) (node (node (lf 2214731785) (lf 11274616839) (lf 2214731785) (lf 2214731785)) (lf 10920940888539839889416) (lf 1679437) (lf 679987)) (node (node (lf 6641530511650192507012) (lf 100066832859176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 103367511432038939215151126) (lf 141304358985967)) (node (node (lf 720662262378037388) (lf 13087801408) (lf 720662262378037388) (lf 720662262378037388)) (lf 12752183462) (lf 122610177917086) (lf 3391779))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229436579) (lf 1859779) (lf 130307900350637)) (node (node (lf 7674638256168252833928) (lf 1695879) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831861283) (lf 15906611405) (lf 1900760)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (lf 4362477613) (lf 6107586587) (lf 3195139)) (node (node (lf 10805829783) (lf 1867971) (lf 10805829783) (lf 10805829783)) (lf 137451705688218) (lf 15772459235) (lf 3260715)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342700049) (lf 15302557780) (lf 35736342700049) (lf 35736342700049)) (lf 96114251522628260181950494) (lf 108203214782563847118798918)) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (lf 30239724199971) (lf 15638077639) (lf 131407411994799)) (node (node (lf 46732801122323) (lf 10201096216) (lf 46732801122323) (lf 46732801122323)) (lf 97318390292621) (lf 6107603027) (lf 17114816699)) (node (node (lf 972865490711117960) (lf 15302295604) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959873587) (lf 8389369933) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (lf 2617548835) (lf 140200551833759) (lf 15638257833)) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 8486322024707362447494) (lf 876635) (lf 1657385143260282928)) (node (node (lf 117108525670547) (lf 10469531676) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 119311307530389) (lf 139105000063196)) (node (node (lf 51129237069845) (lf 105565599039546) (lf 51129237069845) (lf 51129237069845)) (lf 12148048020) (lf 995415378645057692) (lf 3408153))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (lf 29139809902627) (lf 140750441922736) (lf 16040943787)) (node (node (lf 5436088337) (lf 12080021511) (lf 5436088337) (lf 5436088337)) (lf 792726454291169416) (lf 5436448781) (lf 1859795)) (node (node (lf 17044108140563) (lf 13087604776) (lf 17044108140563) (lf 17044108140563)) (lf 16040452263) (lf 5973401685) (lf 1153061709118554334)) (node (node (lf 990878240020267148) (lf 12885606464) (lf 990878240020267148) (lf 990878240020267148)) (lf 104465886920854) (lf 6241853521) (lf 3227941))) (node (node (node (lf 10268778629) (lf 3473761) (lf 10268778629) (lf 10268778629)) (lf 99517145063557) (lf 14295867589) (lf 130307497500845)) (node (node (lf 3422724115) (lf 1106006) (lf 3422724115) (lf 3422724115)) (lf 96218878664867) (lf 1695823) (lf 8523849851)) (node (node (lf 819742003801809030) (lf 13892943916) (lf 819742003801809030) (lf 819742003801809030)) (lf 4362477585) (lf 14832853203) (lf 3285391)) (node (node (lf 12819095707) (lf 16913031292) (lf 12819095707) (lf 12819095707)) (lf 35738356244535) (lf 15772442787) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 1867862) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117051) (lf 131407277777063)) (node (node (lf 112711552868493) (lf 3539315) (lf 112711552868493) (lf 112711552868493)) (lf 96218610196643) (lf 1044953874766020804) (lf 1144045712696787118)) (node (node (lf 29138736029701) (lf 116558433779736) (lf 29138736029701) (lf 29138736029701)) (lf 130304007577765) (lf 102157552558725185994768402) (lf 1711436586065690716)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 51132995575837) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (lf 6644097059) (lf 1581121) (lf 1908905)) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 22542605918217) (lf 1794253) (lf 974947)) (node (node (lf 117108525703317) (lf 116558702215196) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 121510599237781) (lf 69827243663423)) (node (node (lf 88521223397525) (lf 13893058618) (lf 88521223397525) (lf 88521223397525)) (lf 65425170161703) (lf 1826911) (lf 3522841))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (lf 29139809902597) (lf 1597507) (lf 8389501035)) (node (node (lf 11879456909) (lf 12482723847) (lf 11879456909) (lf 11879456909)) (lf 1044931881915957384) (lf 7315628109) (lf 8523800631)) (node (node (lf 47830836387863) (lf 11274993704) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622125) (lf 1777877) (lf 1148555359906676926)) (node (node (lf 4228128799) (lf 139650862661696) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957909034) (lf 1585318752055656480) (lf 3309863))) (node (node (node (lf 11342585993) (lf 3359079) (lf 11342585993) (lf 11342585993)) (lf 125906229502117) (lf 15369543813) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 129205167038635) (lf 909391) (lf 8523833451)) (node (node (lf 13745439023113) (lf 126455380754476) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 14967070875) (lf 3449251)) (node (node (lf 14966841503) (lf 14228774996) (lf 14966841503) (lf 14966841503)) (lf 35738356211759) (lf 125909316706469) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 15436906598) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117039) (lf 1071984270166769830)) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 127005338443943) (lf 1044953874766020744) (lf 7449944145)) (node (node (lf 46731190509573) (lf 138548666662936) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693907620) (lf 981901281160872082) (lf 1711436586065690716)) (node (node (lf 102815008792731) (lf 12214460470) (lf 102815008792731) (lf 102815008792731)) (lf 169328347856932) (lf 139103053766869) (lf 3358995))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 175926223028256) (lf 8255299691)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 26940786647049) (lf 1794243) (lf 1007699)) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (lf 11879702699) (lf 990909030104334484) (lf 14093884496544902529086)) (node (node (lf 121506572230797) (lf 126456320278586) (lf 121506572230797) (lf 121506572230797)) (lf 11437512780695877238806) (lf 6376054815) (lf 3326235))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 99517145063587) (lf 811075) (lf 8389500973)) (node (node (lf 14026940553) (lf 1105987) (lf 14026940553) (lf 14026940553)) (lf 58827026571307) (lf 14832771277) (lf 17248887001)) (node (node (lf 84022336846697872777953286) (lf 139649252048936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605737) (lf 6241869851) (lf 17249050817)) (node (node (lf 4228112407) (lf 14228676692) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 1859683) (lf 3506473))) (node (node (node (lf 15944059559941) (lf 3539303) (lf 15944059559941) (lf 15944059559941)) (lf 8412490009117514285188) (lf 125908377182341) (lf 7449960495)) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 1958095) (lf 8255135803)) (node (node (lf 10330573015638421454856) (lf 102266661453876) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 864788446912544936) (lf 6241869909) (lf 3178761)) (node (node (lf 35736342749209) (lf 1867983) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 1062977070778040484) (lf 3506485))))) (node (node (node (node (node (lf 286727) (lf 3473719) (lf 286727) (lf 286727)) (node (lf 35736342732817) (lf 17046683727) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672815) (lf 61029808365639)) (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239724216359) (lf 1035941177349128326) (lf 69826438324271)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786292748) (lf 114912791199888) (lf 16980598971)) (node (node (lf 972865490711134356) (lf 13893009460) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959857203) (lf 6241820749) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 139654889193596) (lf 864779649745617040) (lf 864779649745617040)) (lf 140200551866543) (lf 15638257893)) (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 6715398561535624495238) (lf 745551) (lf 7047094321)) (node (node (lf 99516071190675) (lf 100066027552796) (lf 99516071190675) (lf 99516071190675)) (lf 3288719403) (lf 12544182333624451366932) (lf 1153060609606910172)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 1482916) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3277139) (lf 13221798021) (lf 13221798021)) (lf 1017906985415508131) (lf 141300197744801) (lf 15906726059)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (lf 10920940892388331929608) (lf 5436448837) (lf 13651140118577370775602)) (node (node (lf 7822122132367603810436) (lf 102265856147496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 103367511405016791359471638) (lf 141304358985919)) (node (node (lf 8117288054694580748428) (lf 12885549120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12752183446) (lf 6376104017) (lf 3424547))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413531813) (lf 1613893) (lf 139104127639725)) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (lf 10994520702001000833058) (lf 14832738445) (lf 17181769944)) (node (node (lf 100615985488019) (lf 11543273516) (lf 100615985488019) (lf 100615985488019)) (lf 35737416572945) (lf 8255135771) (lf 3227907)) (node (node (lf 12819112095) (lf 15435874371) (lf 12819112095) (lf 12819112095)) (lf 137451504222362) (lf 15369789603) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 126458065109076) (lf 2214797329) (lf 2214797329)) (lf 106115691405495) (lf 108203214782563847118798886)) (node (node (lf 95117487743109) (lf 3539313) (lf 95117487743109) (lf 95117487743109)) (lf 56628540137507) (lf 14564253833) (lf 140203773452463)) (node (node (lf 15944596496389) (lf 13087473688) (lf 15944596496389) (lf 15944596496389)) (lf 130303739125925) (lf 5704933395) (lf 16846250171)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 3691405347) (lf 6241755165) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (lf 2885984291) (lf 9371810785588751483038) (lf 1908965)) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 1657385142991847472)) (node (node (lf 117110136283283) (lf 13087506460) (lf 117110136283283) (lf 117110136283283)) (lf 3154468903) (lf 121510330785989) (lf 140754468831452)) (node (node (lf 10478164982626875818004) (lf 12482797626) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12148048020) (lf 1135028616763703452) (lf 3424537))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (lf 29140078338083) (lf 140750441922720) (lf 15772442795)) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (lf 1044931881915957412) (lf 6241755205) (lf 16779067602)) (node (node (lf 30238247673875) (lf 11274936360) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 48934106603545) (lf 1153061709118554302)) (node (node (lf 990879889489035404) (lf 15302393920) (lf 990879889489035404) (lf 990879889489035404)) (lf 1531963) (lf 6241787937) (lf 3162407))) (node (node (node (lf 11342520453) (lf 3490145) (lf 11342520453) (lf 11342520453)) (lf 125906229469349) (lf 15369609413) (lf 139104127393965)) (node (node (lf 5570207763) (lf 1867783) (lf 5570207763) (lf 5570207763)) (lf 102816082665643) (lf 663631) (lf 8389615723)) (node (node (lf 819742003734659206) (lf 116559775957036) (lf 819742003734659206) (lf 819742003734659206)) (lf 97318524526761) (lf 16846135515) (lf 3293443)) (node (node (lf 14966579355) (lf 17046683715) (lf 14966579355) (lf 14966579355)) (lf 35738356244527) (lf 8634112179769926238370) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 15435874390) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 1071984270166999238)) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (lf 100616656707747) (lf 972891882010476680) (lf 1144045712428351662)) (node (node (lf 46730922074117) (lf 10201251864) (lf 46730922074117) (lf 46730922074117)) (lf 130304007577741) (lf 14698586323) (lf 208915598884972)) (node (node (lf 50031738740763) (lf 105565330604086) (lf 50031738740763) (lf 50031738740763)) (lf 1482805) (lf 68725718556701) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (lf 6644129827) (lf 35738356162593) (lf 1925227)) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (lf 57727112241189) (lf 1925325) (lf 974931)) (node (node (lf 99516071190661) (lf 10469687324) (lf 99516071190661) (lf 99516071190661)) (lf 7449468967) (lf 990910679573217476) (lf 69826975096895)) (node (node (lf 88521223397517) (lf 116560715481146) (lf 88521223397517) (lf 88521223397517)) (lf 11437260579116744491030) (lf 6376087639) (lf 3195163))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (lf 29140078338053) (lf 565315) (lf 7315742765)) (node (node (lf 14026940557) (lf 12483354682) (lf 14026940557) (lf 14026940557)) (lf 1044931881915941000) (lf 6241755149) (lf 7986798679)) (node (node (lf 47832447000599) (lf 15302197288) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 14564368537) (lf 17249067261)) (node (node (lf 2080595991) (lf 1695811) (lf 2080595991) (lf 2080595991)) (lf 11585104751532957909018) (lf 1585318752055590944) (lf 3375401))) (node (node (node (lf 11342651529) (lf 3424615) (lf 11342651529) (lf 11342651529)) (lf 125905692565637) (lf 125908377247941) (lf 1957999)) (node (node (lf 10403094675) (lf 16912449543) (lf 10403094675) (lf 10403094675)) (lf 102816082649251) (lf 1712335) (lf 8523833435)) (node (node (lf 48930482233365) (lf 138550008840236) (lf 48930482233365) (lf 48930482233365)) (lf 97318390276241) (lf 14698569883) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 704591) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211743) (lf 130307766132901) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 106113677893785) (lf 16913301628) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 1071983720075411622)) (node (node (lf 385041) (lf 3277179) (lf 385041) (lf 385041)) (lf 127005875314855) (lf 1044953874766004360) (lf 7449944113)) (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (lf 1062946280693907596) (lf 1744981) (lf 208915598770268)) (node (node (lf 120407194837147) (lf 13893025846) (lf 120407194837147) (lf 120407194837147)) (lf 169328347856916) (lf 121510733455517) (lf 3490067))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (lf 15235063971) (lf 1441187619047604256) (lf 7449960491)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 57727112224777) (lf 1925315) (lf 1007667)) (node (node (lf 117108525670533) (lf 139648446742556) (lf 117108525670533) (lf 117108525670533)) (lf 11879702695) (lf 990910679573102740) (lf 14093884496544902398014)) (node (node (lf 88521223348365) (lf 138550948364346) (lf 88521223348365) (lf 88521223348365)) (lf 11437512784544503480342) (lf 8523603999) (lf 3391773))) (node (node (node (lf 22541129293829) (lf 3539291) (lf 22541129293829) (lf 22541129293829)) (lf 125905424130211) (lf 1614019) (lf 7315497005)) (node (node (lf 11879587985) (lf 1597575) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 15906513101) (lf 17181769944)) (node (node (lf 84023517438318590189256710) (lf 98967589650476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941055115281) (lf 6376087635) (lf 141304291885248)) (node (node (lf 6375596055) (lf 704579) (lf 6375596055) (lf 6375596055)) (lf 138001528610971) (lf 7181492323) (lf 3522857))) (node (node (node (lf 24740957921293) (lf 3359083) (lf 24740957921293) (lf 24740957921293)) (lf 8412526040113556504708) (lf 8412670172895966150788) (lf 8523735143)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (lf 26941055082509) (lf 1712209) (lf 114248139091603012690067514)) (node (node (lf 10330573015638421438472) (lf 105565196386356) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 797232803100295312) (lf 8389369947) (lf 3211529)) (node (node (lf 2214846489) (lf 15435874383) (lf 2214846489) (lf 2214846489)) (lf 34638576148527) (lf 1044961022799544484) (lf 3522869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14da514c3650875 0x163c2ed4a2b88e2 0x1b141dd4a2d8a02 0x56c2de83f70a8a) (w 0x55c2a88546945f 0x1b0c1dc4a318db6 0x82519c28b0c1e 0xf7418f44bf897e)) (q (w 0x28d613383a687bb 0xf9a51bc8a50fed 0x1bcc38b4a398346 0x28f63ba87f89477) (w 0x12bc3b38897107d 0x22944254a3f801a 0x2092521c81d1483 0xe141cf4a458ef6))) (q (q (w 0x1d9e3b48766948f 0x22743c74769801a 0x292600680a90eca 0x6bc04081930322) (w 0x226440f4a4b8366 0x293e11f85ee949b 0x2946008801b04f9 0x206c529c8b11001)) (q (w 0x21d252bc3b914ab 0x146c36748759162 0x296e2ac86e294b3 0x207452ec8a51145) (w 0x298621e871914bf 0x2982531ca5f0879 0xe1c1cf4a618422 0x1de63bc885094cb)))) (q (q (q (w 0xea2533ca3d114d 0x290c2924a698206 0x29b612082ae94d7 0x1752537c2510739) (w 0x1dcc3cb4a718b22 0x1e5e41c87738152 0xef2539c0910645 0x29d636c860f0d86)) (q (w 0x1df253bc1410759 0x2a4033878d1136 0x29e644886c68efb 0x14e253dc5970e31) (w 0x1ff253ec1290a32 0x22c44504a7f8ef2 0x224636387191122 0x1fdc540c8a50f59))) (q (q (w 0x1ffa541c17b0fef 0x22c440d47ff8ef6 0x2a1e28b86ce950b 0x22d4544c89910b1) (w 0x201644c88049517 0x169c3964a8d916a 0x2a463bd88ba951f 0x1752549c2030885)) (q (w 0x19fc3554a958b76 0x2a6638386ce952f 0x2a6e43b88991169 0x175254ec8b1115d) (w 0x17f254fc58b0416 0x1dec4054aa18c62 0x21de44c88769017 0x20964128a910e7d))))) (q (q (q (q (w 0x1104542ca85115d 0x2a8e542873c9523 0x2212552c12f0751 0x1aac39d8aa7953a) (w 0x2aae52e88869553 0x228c556c8a510d1 0x1b92557c5d51147 0x17e429d4ab18ab2)) (q (w 0x21c443745f98dba 0x10ea559c82310df 0x2ad61fc8a5794ae 0x1b8255bca5f0885) (w 0x1c043944ab98c4a 0x2af62d3872a9577 0xf141e481f102d1 0x1e3c44e883c957f))) (q (q (w 0x19e4560c0a9095e 0x22c43d54ac38d02 0x294c3eb48019002 0x2b1e54e8866958b) (w 0x189436f4ac98e76 0x2b36551843a9597 0x1ba23e9c8830fa5 0x1d744c84acf8ab6)) (q (w 0x220c3f24ad192fe 0x18bc37447e58f76 0x26c446b802095a7 0x2b5628c81009363) (w 0x2f256bc1290041 0x1ba256cc8e913ea 0x27740104adb8eba 0x1ba631a86e893bb)))) (q (q (q (w 0x1e8c3f0c89d0fc1 0x2b7e51b881c95bb 0x1ca2570c62f0dc9 0x49c1d44ae38cd6) (w 0x2ab6556884a95cb 0x1fb2573c55b0315 0x152c3724ae99132 0x2ba657487f895d7)) (q (w 0x1eda3f5c8a50fd5 0x2bb63d187b7913a 0x149a577c55b15c1 0x2b5c29d4af18a16) (w 0x1b9256bc6cd0bce 0x1dd44354af38ab6 0x126c26d847e8eeb 0x145c29c44db893a))) (q (q (w 0x2bde31a86e495eb 0x10541f24af98ab6 0x2bf612e83a695f7 0x1fba57fc3730179) (w 0x2c0645487ef911a 0x2b6a3e0c77b0f81 0x13e424e4adb8ab6 0x1ddc3fd4b0389ee)) (q (w 0x2c1e0f380bc960b 0x21c44554b098682 0x104e20980bc9617 0x2c3622f84610935) (w 0x127424d846d0a0d 0x2c4623885fe961f 0x1b92589c75d0dc1 0x2c5e31a8b158aaa)))))) (q (q (q (q (q (w 0x2c661848b010e2d 0x1c62587cb0f09b5 0x1bcc38c4b1b8d7a 0x20d64418834963b) (w 0x126c24e846f0a0d 0x1c043934b1f9606 0x138c27087269643 0x2c9656f83a49647)) (q (w 0x22943df4b278886 0x2ca613083a68f7f 0xeb2595c66b0bf9 0x178c2fd4b2d84c2) (w 0x2cc63ae86e2965f 0x2b7c2214b3392b6 0x2cde1a380bc966b 0xc7259cc26b05ad))) (q (q (w 0x1d5c36f4b3b85e6 0x2cfe53f8526967b 0x176a5a0c40f078d 0x8ec16b4b438b12) (w 0x107c05e4b4585aa 0x15742eb4b47883a 0x1c142614b498ac6 0xfac21f4b4b8e06)) (q (w 0x2d3e3668538969b 0xc04184863905d5 0x155c09a818496a3 0x2b3e31a8ace96a7) (w 0x2f25aac425078d 0x79c59b4b5786de 0x78c59bc3e507ce 0x2d6e2dd873e96b3)))) (q (q (q (w 0xf1a209c4110825 0x1c345134b5d8846 0xbcc1f34b5f8e0e 0x2d8e20089d496c3) (w 0x2d9621384290179 0x1caa5b3c26f0755 0x10841f14b698eae 0xe341f683d696d7)) (q (w 0x20f641e84ae96db 0x2aea5b7c5e70bf9 0x19fc35447598eb2 0x2dc623885fa9577) (w 0xf925b5c2ef16d5 0x2f45b9c19d0846 0x1afc38c4b7596d6 0x1b5420083ba96ef))) (q (q (w 0x213644c884c96f3 0x297c21f4b7b914e 0x2df637983ed0e32 0x2dfe1a6834305a9) (w 0x2e0635c86bf0e7d 0x1d025c1c6f907a9 0x15123a0c7430d66 0x2b411447438a16)) (q (w 0x188c5194225844a 0x8a636a83f90cfe 0x1a541a7834907c5 0x22644534b858c8a) (w 0x2e263768716970f 0x2e2e1b685050d61 0xe725c6c89d0ec9 0x16ec3a04b8f870e))))) (q (q (q (q (w 0x20ec2574b918cfe 0xd0c05e47638ec6 0x192c3674b9381be 0x2e5652988a08c97) (w 0x22be45788b10fe9 0x17fa5cbc3f90875 0x17fa5ccc27108fa 0x2e6e2f184710c4e)) (q (w 0x205a5cec0df0179 0x2a420687931106 0x3dc2b881a6902f 0x139432384c2973f) (w 0x2e8e20783e49743 0xe9242ac8b110a9 0x226c3c24ba58232 0x141425780871076))) (q (q (w 0x2adc38b483b8a02 0x7ac0d34ba78422 0x2ea61f183e10e22 0x186255ac3851569) (w 0x19dc33f893b0c4a 0x1afc35c8acc9757 0x13c02883bc959b 0x1c5c52f843a975b)) (q (w 0x19745d7c6f307da 0xa2c1dc4bb186ca 0xe1c5374bb38db2 0x2ede17a8320976b) (w 0x2ee633b84810c3d 0x10e45ddca4d0f5d 0xfac5dfc179177b 0xf241e2814b1783)))) (q (q (q (w 0x2f1623a85fe9787 0x6a25e3c8710f65 0xffc1dc4bc983d6 0x2641914bcb850e) (w 0x12bc3b68840979b 0x210612982c88edb 0x149a5e7c2970789 0xd3434a4bd18232)) (q (w 0x2f5612483a097a7 0x110a5ebc75d0e5d 0x18bc2fe4bd98416 0x2f7631886e097b7) (w 0x110a5efc3690885 0x156c3714be186ca 0x2f2607d8bc897c7 0x2f962a9821102f1))) (q (q (w 0x5e25f3c2810585 0x2f4c30d4be98b92 0x1c0c38086c90c2e 0x212e540884a97a7) (w 0x80c21e4a8182fe 0x20fe41f84ae97d7 0x176a526ca4d0fb1 0x9d41d64ab39566)) (q (w 0x2fbe13783a697db 0xea23ecc8990fb1 0x17ea5f8c3c901ea 0x1b24334846f0c5e) (w 0x27c45048b4b17e7 0x2d2e3808a210e02 0xf125fac23b157d 0x29ac2214bf7853e))))))) (q (q (q (q (q (q (w 0x2882535c3690b16 0x2fee3728bf98c5e 0xc823bbc7770fb5 0x18a436f4bfd8132) (w 0x207c4028bb297ff 0x300e0a083a89803 0x14da602c13b0751 0x1e3c0544c078aaa)) (q (w 0x1dee3bd87b48f1f 0x1eca3d7c8990f5d 0x8142ed47b39616 0xde41b880bc8f6b) (w 0x302e31885fe9813 0x30360ab86db0775 0x1ac2607c297157d 0x304e38b8c119556))) (q (q (w 0xb1a60ac6311441 0x2dec2924c178502 0x1f6e58287da9833 0xe84582c6c50a49) (w 0x307614083c89837 0x292260fc3850741 0xe72610c153029e 0x1af42924c23870a)) (q (w 0x305e02e8c16984b 0xe3421c8a551819 0x16242924c2787da 0x177c2f08a3e9853) (w 0x18d403b849a8bc3 0x21ac2ed4c2b8ab6 0x30be3878ba2985b 0x30c66148b7b0e31)))) (q (q (q (w 0xf241e3834b160d 0x30ce2d38538960f 0xe7a61ac3850779 0x110a61bc17f0fee) (w 0x30ee0be8c399776 0x30da61ec75f0dc5 0x10f261fc5530232 0x21142574c4194aa)) (q (w 0x310e2c88718908b 0x29fc2924c458de6 0x26aa623c39f14ff 0x2e82624ca1b0db6) (w 0x118c39587290ada 0x1dd442c4ba18d96 0x151442cc5d50eeb 0x127a625c157040a))) (q (q (w 0x31362ad863500ee 0xf123c0c8970f01 0x313e14f86190e92 0x32416c8971059) (w 0x1cfa628c89b0ec2 0x16dc2a14c538dda 0x1d416a4c558a22 0x3166179824698af)) (q (w 0x316e12d82f30635 0xbea62ec2710bf9 0x2e1c38c4c5f8c9a 0x235c05e47f98ff2) (w 0x16cc25a85ae970f 0x16ce2f186168b5f 0xa7614e868f0c31 0x1492347c50b0a8d))))) (q (q (q (q (w 0x1af42914c618d6e 0x2c2c38f4c638e32 0x10b405e485190a2 0xdec57f4b0b8856) (w 0x319e1c28a6e98cb 0x31a602c805b0c39 0x1252635c25112ad 0x105c05e4c6d88ce)) (q (w 0x1bb43fc4c6f8832 0x31b62408c6c8ff3 0x31c627e84f90c39 0x14a2639c50b0a49) (w 0x11fa63ac4670206 0x16ec4dc447f88be 0x15c41f24c779382 0x120424c4c798ade))) (q (q (w 0x2eca63dc46709fe 0x220c3c94c7d870a 0x1f2e44e87ca8f27 0x1f0a63fc6ed0e31) (w 0x2a410a878d1136 0x1f0e0d383e4842b 0x320638782f507c5 0xf0a5c3c9b5170d)) (q (w 0x2f41e1c05700b2 0x1394273831e9907 0x321e582839e990b 0x32262b7856b0ea1) (w 0x322e0cc800905d1 0x66400687670f71 0x323638783e28ecf 0x2922647c2f307c5)))) (q (q (q (w 0x6641ed4c91821a 0x29e64588a789927 0x1f2264ac3770179 0x3412c87611136) (w 0x1f2606f8b088ec3 0x2042406c8b11019 0x40c0e44811904e 0x1d963b2800c9613)) (q (w 0x325e07b80430291 0xe2c1c482550ed1 0x326e38687549933 0x1e8a64ec6770ea9) (w 0x57c5c6c00d171a 0x1e4e3c980a8993f 0x328628581570a89 0x2e7a651cc250e31))) (q (q (w 0xd2462f4b9f8376 0x5ae02b816a98bf 0x121a155c0590555 0x13ec2e2448788c2) (w 0x17be23285ee8b8b 0x1a5a527c465149d 0x13f434a469789fa 0x1a4627e86908d2b)) (q (w 0xaba28ec4630a39 0x16415342af80b2 0x1a4e27e8692854f 0xab2154c0590551) (w 0xd1453642ad80b2 0x5b602b816c94db 0x5a20b7c05702dd 0x13dc283416980ae)))))) (q (q (q (q (q (w 0x1e602a80788a0f 0x326a5c9c4fd1725 0x13c0af4c9b884a 0x586027816082bf) (w 0x1212241c0530905 0x134032448580a6 0x19e026806680cb 0x11aa2e0c4f30b81)) (q (w 0x116c28a446b88ae 0xa4e02882928a2b 0x2de20aec04f02b9 0x199c5db4b79871a) (w 0x32862a78ca0976f 0x136a3bec04d0ef9 0x119456b44db961a 0x2d6605c8b5895af))) (q (q (w 0x17825c2c4fd1709 0x1b6c51745e188ba 0x2ad636a8ab4945f 0x308241dc4ef1075) (w 0x2c345874c21809e 0x1d243228694961b 0x1dc63b8800c961f 0x323b5c76b0019)) (q (w 0x1e44054400d8ede 0x1e363c680a88edf 0x342054c7950151 0x1e6406847918f36) (w 0x1e563cf80f281a3 0x8e2079c79d01e5 0x1f1c11c47998f8a 0xcee3f9833a8473)))) (q (q (q (w 0x1452257c843095d 0x217c2b44515908e 0x1e6e44086428ad3 0x1b1a321c87f0c85) (w 0x2254363479d9126 0x1bfe44f86fe8d8f 0x190a079c8b101e5 0x223443c46439162)) (q (w 0x1f16446888a8f3f 0xcea068c88d01a1 0x21c442d433b911a 0x1e4643887908f8f) (w 0x203a3cac8710f29 0x22943cc47f3914a 0x1e6e452879a8f33 0x8e23cec8a50f39))) (q (q (w 0x209c3f842399132 0x1f7e41387de8fe3 0x1e323e7c89b0f9d 0x22743c3478d9136) (w 0x203e44e882a8f0f 0x20f23b2c89d0ec9 0x225c4194827913a 0x1e8644b87a09057)) (q (w 0x1f323d2c8970f49 0x220c3b547cd912e 0x20ce43288368ed7 0x2a2006c8650019) (w 0x219425740a990ca 0x1e0e40c8782895f 0x1ea23c5c8190f15 0x20643de47a99032))))) (q (q (q (q (w 0x1dc640c87708f7b 0x82232c4650041 0x12cc010445f88be 0x118e23180208967) (w 0x8222ac4550041 0x12f4010446188c2 0x20664ec8020897b 0x8241bc9690041)) (q (w 0x27c4010483d929a 0x211e4f280209087 0x8242dc92f0041 0x2784010485f93d2) (w 0x21c64c1802090cb 0x8243cc9c50041 0x243c010487f9336 0x864f680209103))) (q (q (w 0x130a00ec01d0985 0x7c2614015802a 0x130e46f84c2803f 0x1212241c4590905) (w 0x13c4241448588b2 0x121627884848907 0x121a40cc8e51031 0x164536448789f2)) (q (w 0x222e1a78b0e9107 0x118222ac8dd08a9 0x2394261446180b6 0x20de46588368987) (w 0x210a41ec8c71079 0x23c4423484391fa 0x216e461885a908f 0x219242fc8f510bd)))) (q (q (q (w 0x23a44ee486591da 0x21c64678870911b 0x21fa43cc8db10f1 0x22fc440487f91a6) (w 0x8647c80209103 0x2d62449c6db1941 0x2c7c58648958166 0x226600e8878912f)) (q (w 0xbbc17988190179 0x227622f853c9137 0x5444fc01d1119 0x22964fa82f305ea) (w 0xee2458c1a50979 0xe141dd48c3870a 0x15c438883e69197 0x2f40ce83e091bf))) (q (q (w 0xdc41bc88e98826 0x24be3868afa921f 0xf8a4a6c06b01c9 0x260e21289698e1a) (w 0x266e0ce842307c1 0x22c638888b107c9 0x27161c4838b0ed1 0xc46188830f0091)) (q (w 0x200a4ecc5e50d9d 0xe14465839f146e 0x2786640801c93bb 0x27961798c8d003d) (w 0x320a4f4c3750895 0x19424f6c37706de 0x2b024f8c68b0bd2 0x14e2536c35b0caa)))))))) (q (q (q (q (q (q (q (w 0x24418d4afb8d96 0x7ac07d816e961b 0x253c4a58a48961f 0xee435983d496b3) (w 0xe3414382db1907 0x329636a83b89943 0x80c1ae8c271415 0xdfe056837e994f)) (q (w 0x1c04654c3410866 0x32ae395844f08a6 0x329c4e58cad8eba 0x28444d0893512de) (w 0x329e4db891512a6 0x5fa3ccc6b50f31 0x16544224caf9776 0x159c35e86fb0a4a))) (q (q (w 0x308416d83d307aa 0x53c089838d0ee2 0x13bc22b8c208acf 0x44c2c585db0a56) (w 0xee435a82389963 0x32c4141824b05be 0x2034529838d1942 0x21bc40e8a411036)) (q (w 0x18c03081791046 0x110c40f87af02fe 0x8e6101811306ba 0x44c1dc86b714d5) (w 0x16542354a6b8406 0x29ac36285250a4e 0x308462882871052 0x26cc4d7814f0226)))) (q (q (q (w 0xe3c1418a6a8b2b 0x206c52982390b2a 0x184026881d1482 0x1ebc0bc817f00c6) (w 0x80c1ae8443103e 0x188416142398226 0x30843ab824b0dbe 0x26fc4d789b31382)) (q (w 0xfb41fc83f50766 0x18c03087d90472 0x207c3d7817902fe 0x44c101835d0886) (w 0x294c60689708473 0xe341f68beb1036 0x2b0211cc23912c6 0x16e439e85050c7e))) (q (q (w 0x1b5437c8b830b7e 0x28b448f85db0baa 0x1b7c3ab858b0416 0x2ecc650891b0c52) (w 0x294c4068a9d10de 0xfb421d881b1046 0x22f4488835d071a 0x240c48e8909121a)) (q (w 0x162c0d942398472 0x165236fc07f0b2b 0xa3464145958102 0x16542b3877d05be) (w 0x5e40bf81530dbe 0x20343df8a410f5e 0x206c40e881f14a6 0xfb45f581130406))))) (q (q (q (q (w 0x23144a58901071a 0x8e44a08947129e 0x294c60689368473 0xfb421d828d9036) (w 0x24841ae8595871a 0x8e4491892911fe 0x1b7e3178a1c8473 0x153448b4a6b8c52)) (q (w 0x8e611c85531907 0x2a52659cad31349 0x32cc3ab89ab0b16 0x110c411886f1346) (w 0x249c2a9835d0406 0x25844d48945120e 0x159a11ccca70472 0x13bc0278cb107fe))) (q (q (w 0x162c29584570bb6 0xd8435845678226 0x30b63d78c2c9963 0x32ce40487c70a8d) (w 0x32d64d68b31137d 0x32de0bd880116f1 0x1884163828b14d5 0x32ee1418c209973)) (q (w 0x294c40683b91942 0x32f60318061071a 0x176c23384ff093d 0x32fe42488670a56) (w 0x32fc5298cbd16f1 0x330620086d500ba 0x32de65b81571399 0x3304661c62f139d)))) (q (q (q (w 0x44c2c58205196e 0x270c4e3892b13aa 0x1b92662c75d0eae 0x5fc3d887771972) (w 0x32e63178a1e8f63 0x8141b087b11982 0x44c3ad8a270b16 0x24f44f58a0313a6)) (q (w 0x1ec665a86e3198a 0x6cc141807f1495 0x1efc1dc8ca1196b 0x1eac3d68a53101a) (w 0x2cc44854cc1871a 0x2cc44b24cc5923a 0x2ccc4a44cc792ee 0x1ec62a987b09667))) (q (q (w 0x1ec44d48b31132d 0x8e46628cc71666 0x158c3b34239994e 0x2e0c1eb873f05be) (w 0x1ec61c686d50df2 0xa0c12582df0f31 0xe341f68567197a 0x55c4dc89df13ee)) (q (w 0x5fc0bc806100c6 0x203452087af10de 0x206c40e881f1046 0xd7408982030886) (w 0x159c2ca89288acf 0x27322b3c35d0a96 0x32b44df45959956 0x32ac4954799935a)))))) (q (q (q (q (q (w 0x32ae5a5872a9667 0x1b6c2c58c4b0b76 0x16ec6254cbd8a16 0x2ccc65e85949897) (w 0x32d41de45958a96 0x330452987bf07fe 0x55c0bc87ab0f5a 0x28642c582050db6)) (q (w 0x23dc4f58a030226 0x1e641c6854b127a 0x27342858c4a9667 0x162c4ea86d51897) (w 0x16543ae87571256 0x32ea2cac54b1666 0x159c2ca4b33850e 0x4743b44567994e))) (q (q (w 0xa0c282876f1496 0x176c1dd83b902b2 0x162c1058a2f0db6 0x22f4486854b122e) (w 0x20743df88551222 0x2034650882310de 0xd7421d881b14a6 0x242a08ec3ed071a)) (q (w 0x242447f811d195a 0x8e46538567123a 0x268c2c58c72823b 0x80c221881d1482) (w 0x159e089854b06ba 0x249c2b38cad132d 0x329c08e89a9120e 0x55c5f2411d8472)))) (q (q (q (w 0x2fac40f89710f5e 0x248c089896307da 0x8e465689648473 0x4744bb890312c2) (w 0x30344aa411d994e 0x8e65f5881b14a6 0x159e480838d07da 0x256c2b38cad1291)) (q (w 0x4744a389451242 0x159e00f889e823b 0x1cbc38187050cde 0x3034505489f8e56) (w 0x2fac40d8a531497 0x245449a838d07da 0x31841dc4ca1936e 0x14ac27784571666))) (q (q (w 0x184031858b0bb6 0x3186089817f02f2 0x21bc40e8a410aa6 0xe3440d8a531046) (w 0xfb45f5881f0f5e 0x7442d4ca78406 0xa342204cb5803e 0xa36653821106d2)) (q (w 0x26c265dc38d07da 0x19bc65ec01f003a 0x1cac39787030e0a 0x21bc63b85d49983) (w 0xfe41b484411046 0x1d5c4e085530b16 0x24a44df82031982 0x744404cbb9976))))) (q (q (q (q (w 0x1c0c382866f003e 0x57a662c72b0e5e 0x18fc17485bb15ba 0xa1c14181930322) (w 0xf5c1ea873d0e7e 0x203454e8b790772 0xda45cb881b14a6 0x1d5c48f86d50df2)) (q (w 0x23fc1c683ed198a 0xbf465d891d1212 0x21bc6304add9942 0x208c5298a410f5e) (w 0x2fac40d881d103e 0x32861f6838d0406 0x294c65dcc0d1431 0x2ccc1dc4cc79036))) (q (q (w 0x100436a838d16f2 0x2ecc56282c29993 0x162c2a58c4a958b 0x1d743ab89d50daa) (w 0x4761d8811c9897 0x2072665c35d0875 0xd7421d83d70fe6 0x1fac03d8308999b)) (q (w 0x10ec0c7881d0396 0x1102667c35d199a 0x334e1088cd186d2 0x18c106850501a1) (w 0x66403d87bb0f26 0x33340c785630396 0x13d437c81ab06ba 0x54c143897119ab)))) (q (q (q (w 0xee439e873f029e 0x1b5437c8b79175a 0x286c1f6838d181a 0x20845298a9d181a) (w 0x26e266bccd31036 0x31dc5c04cd9981a 0x206c5298a9d19b2 0x2bb40af4cdb8882)) (q (w 0x16ec2dc80f10332 0x2de439f8ccd03be 0x1d5c48f86d50df2 0x337e12483a699bb) (w 0x2a7439e8cd50e7d 0x25c4665881b1042 0xee40a78153050e 0xe346068b79175a))) (q (q (w 0x20da66ac6d507da 0x334a670c01d003e 0x3354671ca531036 0xfb439586eb1696) (w 0x33543ab8cd699ab 0x1ec266ac3ed071a 0x333c07881d704a6 0x2d2c3298ccd16f2)) (q (w 0x6ac395872f0dd6 0x2a744068a53071a 0x33741f68ccb1036 0x332c40d8a53153a) (w 0x3354481890d117a 0x1ec60d5838d07da 0x206c54e8c770e7d 0x2d2c36a82110882))))))) (q (q (q (q (q (q (w 0xd7439586eb0e02 0x27041088cda999b 0x33361ae8ccd0eae 0xfe44e08b4b16d1) (w 0x1ec44b18909199a 0x19bc00a411d823a 0x1cac39787030e0a 0x27d465089328f63)) (q (w 0x32843d88adc9943 0x328608e86e30a96 0x329e4fa8ca71265 0x3600687e705d1) (w 0x27c1418ccd8c7e 0xee45c1873d029e 0x203454e8b791992 0x1b5437c881b14a6))) (q (q (w 0x27cc49a8a1317d6 0xfb41c688e713b6 0x329c56e8023051a 0x1d5c1f6838d05fa) (w 0x327a04fc11d1942 0x77c07882830b76 0x2de41dc83d70e7e 0x206c529880d153a)) (q (w 0x1b5437c8369172e 0x8c3d88757123e 0x243445e891315ba 0x4741c683ed013e) (w 0x21bc5828c60813f 0x208c5298a410f5e 0x110440d881d103e 0x162c2a983f906d2)))) (q (q (q (w 0x2b743d887571382 0x26dc48482030226 0x47404f8929136a 0x77e1088440813f) (w 0x2192146ca531036 0xda4146838d181a 0xa361f6801d003e 0x206c5298c0d13f1)) (q (w 0xe341b482110882 0x1ec41464add87da 0x1c0c382866f15ba 0x2b02146c72b0e5e) (w 0x19ac50a4add8a02 0x327e3148618960b 0x2c1439686c9142e 0x206c54e873d0cee))) (q (q (w 0x1be41dc828119a6 0xe345d98c0d0daa 0x19ac5104b0587da 0x2c145a58ca18e5a) (w 0x53c0bc4b058eae 0x338a653c19901d6 0xea2582cb0507da 0x33564328ccf8256)) (q (w 0x3312582cb050519 0x333c4404cc58f62 0x4f40e74cd79652 0x241466b8cdd812e) (w 0xda466d4b05960a 0x1d5c4e0821107f2 0x33063d88cc099af 0x2c144da890919ae))))) (q (q (q (q (w 0x8204fc11d013e 0x33741d4812b1652 0x24f46638bea823b 0xfb41c6891d023a) (w 0xe346638cca823b 0x4744bb891d07da 0x27e04f89bf1322 0xf5c1cf818f1611)) (q (w 0x206c40e880d146e 0x247c37c8369172e 0xfb41c28cc50eae 0xda421d411d9226) (w 0x2c2651b881d160b 0x47447f811f073e 0x4761f68385122a 0x2074663c2110879))) (q (q (w 0x46466dc39f146e 0x33961f68cdd870a 0x158c0cc87e505d1 0x54c14382830c7e) (w 0xf5c39f873d029e 0x2a745bc88c31706 0x1be440d8a53101a 0x33945098cd30daa)) (q (w 0xe140d5828d0eae 0xa3608e82fd07da 0xe7a3f2c3ed1611 0x4441cf4ce58232) (w 0xa343f28ce5126a 0x29ba08ec385023a 0x332c146c81d146e 0x25ba674c90319cf)))) (q (q (q (w 0x33a43f28ce514de 0x4761c283ed023a 0x2c9a3f2c9b51981 0x33061ae82510422) (w 0x46466b87e512c6 0x47608e89b71212 0x4641f68b0914c9 0x474508891d137e)) (q (w 0x244c662409f813e 0x13a400e8148823b 0x63c0e481cb007e 0x1bac381870507ae) (w 0x32b201fc72f0e56 0xec4485875d023a 0xee4546873c823b 0x2c2636a82870d06))) (q (q (w 0x1db428285870bb5 0x16fc2dc867b0f26 0x21bc45a873f0e7a 0x2732662c809100a) (w 0x19fc4e84cd7981a 0x32fc45a86290e7a 0x18c6648a53100a 0x162c65b805d00c2)) (q (w 0x322a625c1131896 0x1cfc39e85630c7e 0x1fcc45a83d71706 0x322e37c8803100a) (w 0x2a43dd87e719ae 0x8140ff820f0f26 0x2c2436a89c711b2 0x329a65bc38d0df2)))))) (q (q (q (q (q (w 0xf5c39f81db0ac6 0x1fcc5e388b50f76 0x200c4048805198a 0x1be436a8553071a) (w 0x271c4e188d919ae 0x312c1c686f91612 0x275436a86f9196e 0x1d5c4e189c70aa6)) (q (w 0x7c44c4c4b8eba 0x19bc33389c90f62 0x329e39587050e5e 0x329c2298315074d) (w 0x312c4e543158e5e 0x312e17e83150eba 0x32de00f801d10e1 0x1ec4333866f0e0a))) (q (q (w 0x2b444c38bd70e56 0x1d5c5b14cbf92fe 0x32fc18a8c4b0eba 0x312e2dd89cc96c7) (w 0x335c40288b50e7e 0x275436a86f9197f 0x33161c6875d0eae 0x7c00e801510f1)) (q (w 0x1b541c68cbe9993 0x32fe6628cab0df2 0x7c00e801510e1 0x32fc1d88cac99d7) (w 0x1d5c4ea4b6396c6 0x33b66558cbf8eba 0x2d8e5b18cef8802 0x335a678c50f0a49)))) (q (q (q (w 0x272c67287f514a6 0x744234cd7871a 0x1c144fe87b1003e 0x19bc3358cf38e56) (w 0x33825ebcbd70cce 0x8146304ce1802a 0x2eac49c4c618aa6 0x63c03d81cb18c2)) (q (w 0x9441b083d70612 0x1cac32986c912e2 0x1de45e3880d0e5e 0x1fec3f787fd10de) (w 0x230c1408c0d0e7a 0x33943fa8a9d14a6 0x2f5c37c86d5071a 0x27d43d8889e9757))) (q (q (w 0xfc0888934913f 0xe5c51b87f30736 0x200c525403f93ea 0x227c4b78251007e) (w 0xc2201fc38d1756 0x32aa1cdc35f00fe 0xfe6628cd7007e 0x3ce287814f01e5)) (q (w 0x4745b18cef007d 0x1414560403f813e 0x22d439e867b0b7e 0x17542ed88050b72) (w 0x21244338c61145a 0x2c242a986d50f56 0x5fa08ec58b040a 0x2b0244fc063041e))))) (q (q (q (q (w 0x32f25b1c5b90b7e 0x1f943cc4bab802a 0xec401f89ad0eba 0x1eec645403f813e) (w 0x16fc05487930fce 0x47445a889f0e7e 0x20245298805178e 0x1be458485530daa)) (q (w 0x23dc65d838d0802 0x10041c68a0313d6 0x1e662dd8a18823b 0x32ec40288b50e7e) (w 0x289c20086f90daa 0x2f5e4e9838d0eb6 0x113a630c041039d 0x47417e84531952))) (q (q (w 0x26fc39889d30762 0x322e11f86ce823b 0x6a43858577074e 0x72c09e812b0042) (w 0x3544bb8595039e 0x113c5a3841f06f2 0x23e450283b108a6 0x29a408e8a270dc6)) (q (w 0x149206ac9d31322 0x55c08ec89317d2 0x2f1c3e38a190a16 0x46440188091482) (w 0x1de408e41a98aa6 0x1fd43fe8855178e 0x4760ab850b0aa6 0x178c2ff84890c35)))) (q (q (q (w 0x92450f8acb0c4a 0xa2c511811d0742 0x1b6c0ab83bd0502 0x4641c681a91432) (w 0x6a64df891d1422 0x16563b7882b0909 0x26fc5eb81a901a9 0x27c01f8a11123a)) (q (w 0x1b4433f873c807f 0x35631486e4813f 0x209a0d4c6d316b5 0x18bc48c4b478cf6) (w 0xf5a5ebc6e516b7 0x1dba5f4c39501e2 0x20d42424ca98d06 0x1be45f4815d0f4e))) (q (q (w 0x8ec1d3483587e6 0x20d43028be98552 0xf241a5842f03a2 0x1d0c2a1814b078e) (w 0x22ec45c88110f8e 0x1b4c2a685bb0e7e 0x1be41f989170a16 0x1d743ab890b123e)) (q (w 0x1b8241ac9071212 0x6c5fa4b5b96b6 0xe9c02185f704fa 0x2d6a5fac3a90e5e) (w 0x2caa41ac905106a 0x2464595c5e30c4a 0x27c5c7891b0492 0x206c40e8a9d146e))))))))) (q (q (q (q (q (q (q (q (w 0xfcc1b4843b19d2 0x1d5c485891f0df2 0x324265dc3870eba 0x3246109824d04aa) (w 0xfcc21d8a85013d 0x161c4224cbd8df2 0x2a2c2a14cc58afa 0x1b82674c73b19af)) (q (w 0x32ec5ad4cef8c5e 0x1a5241ac909106a 0x32ee30b861b069a 0x206c54e81a91345) (w 0x84437c83f30882 0x33d61b487571356 0x17ea67bc275074d 0x32f44c74cf988ea))) (q (q (w 0x33ee1b487571326 0x2f9267ec6f9013d 0xa041e4814b14d2 0x207c3d787d90586) (w 0x33ee67d83690876 0xb0c3bb88210885 0x6c009814699ff 0x16ec412843a9a03)) (q (w 0x262c37c83f30da6 0x26a412c7571326 0x340e09581cb0966 0x1c845e984890bf5) (w 0x340c0a380f90d9e 0x10bc05c80ad03da 0xf1c1e4834b00b2 0x9e40818be50296)))) (q (q (q (w 0xe9c1d4826504ea 0x1d7431286e50bc6 0x207c3d787218eae 0x2f125e9c8250876) (w 0x1b3c07e846304f2 0xf145a588fd0546 0x2f4c1f583f3078e 0x20943ab85e30c4a)) (q (w 0x340e5f88abe97a7 0x2884682c6f90351 0x10ec40d8a9d142a 0x2882683c3690eae) (w 0x1d5c5e98d0707e6 0x18942fe4bd386d2 0x34145124d078bc6 0x206c3118a9d142e))) (q (q (w 0xda43ab843b19f6 0x8443118cfe99f7 0xfcc1e28a250502 0xda43ab8cfb07d6) (w 0x33d44128bd319be 0x1492412c83506d2 0x2f4e2a981130b16 0x10467ac12b10f1)) (q (w 0x24ac0e583a70752 0x10bc15181ed17a6 0x52c1e383c90696 0x22e452087c70e86) (w 0x154c3ab875d1166 0x32fc2dd86d30a16 0x10c07a88788083 0xf1415183a70752))))) (q (q (q (q (w 0x1040d483eb078e 0x10665f875d139a 0xf1c1e4834b17d1 0x22e43e387430296) (w 0x19fc4e685bb0e76 0x1be402089d10da2 0x265c65f8ad10aa6 0x1d7401f8835104a)) (q (w 0xd2c11d82a88083 0x30e439048258792 0x1c863ae89ad0422 0x15145f4c8550f55) (w 0x142c2a98be51873 0x110452682c299f7 0xf1c1e483eb0502 0x9240818cfb0296))) (q (q (w 0x293610883a70752 0x207467fca4117a5 0x342e43785d49a13 0x1c844de86231499) (w 0x26e463b86d31376 0x26b44be89c106d2 0xfc41a8041132a 0x21fa020c7570eba)) (q (w 0x267c00f8015003a 0x206c54e8d048e43 0xfcc33789611996 0x1c0c3828b4b0e42) (w 0x29364d1872f0e56 0x1cbc3d8866f196d 0x261c39587050e06 0x2d2c1f98cd28f63)))) (q (q (q (w 0x3d40b44cb78e56 0xf141e481f119a7 0x1f6416182811a1b 0x9243108cb7103e) (w 0xda41d386e10752 0x206c54e81a8996f 0x262c3d8895f1996 0x1bac5a583f3196e)) (q (w 0x191434947b18e56 0x18a40d48a16996f 0x33ae4c38cea9a1f 0xda4688c2110885) (w 0x1be41f981a89a27 0x19a43318cea9a2b 0x20d43d88a4c9a2f 0x235c3f28bf48f63))) (q (q (w 0x2f4c4944a4d8dc2 0x2654526897c97eb 0xc5465647b18f62 0x32b64bd8997149b) (w 0x51c1e48bc90395 0x9f4274801b0476 0x1c142fb80430ce6 0x1cac1d383a90e06)) (q (w 0xc5618a86e10e5e 0x26323d8c7b1195a 0x1cac3828cad9a2e 0x10401f87b10e5e) (w 0x28dc40e8d108083 0x11bc5d547b194ca 0x1b2438187050bf6 0x34664da866b0e5a)))))) (q (q (q (q (q (w 0x346e1fd83fd0edd 0x258c68ec251164d 0x348631789ba9a3f 0x348e40d8a9d0e81) (w 0x347c4dd862f1a31 0x4641b487b10422 0x1abc2e5873a9a33 0x2a74311867f0da2)) (q (w 0x172e3fd87c50fea 0x11c23782631131 0x1c0c38285fb0bfa 0x1d744e4872d0d92) (w 0x19dc30b48998cd6 0x1cec2ee8d1f8902 0x2a7453c89d10a86 0x2ed43fa85cb10aa))) (q (q (w 0x154c3ae889912ca 0x1b4c28583870df2 0x17622e5ccbf0b76 0x21bc2a18bd118f6) (w 0x1ff402e88550ef2 0x25945da8c3f0fea 0x1b4c2dd85cb1132 0x32fc3ae89cd0a16)) (q (w 0x1d744e783870aa6 0x273a2e5c75d1986 0x172c1b089651132 0x34644d68cc30eba) (w 0x2b7c21e45cb8eba 0x31ee59a8a649133 0x2f4401884d3010d 0x13c026817a9a4b)))) (q (q (q (w 0x1ff43bc8bd09a4f 0x34ae12889729a53 0x2f4a65ac0151969 0xfcc44c4d2d8a16) (w 0x2c4c653489994ca 0x199c3378cf2994f 0x172c653862f0e5e 0x33264e48cc8994f)) (q (w 0x143c0c9814d0f29 0x20fc42287690ee6 0xe1c16f82db05c6 0x2a5c5a541938232) (w 0x1e56397872b0ca6 0x343a54bc5cb19dd 0x1bac5a5844f07d6 0x33ce310872b0f2a))) (q (q (w 0x273a687cd2d142d 0x1fd43708a9d19e6 0x34ac1d287fb0f8a 0x172c68c8ca7152e) (w 0x259254bc8350232 0x2a5c1a9836108a6 0x20d468c85cb194e 0x113c20c8c088b97)) (q (w 0x1d8c3c2483588a6 0xc24181808705c6 0x2140408192952f 0x1ff41cd83090606) (w 0x9445d287fb0fde 0xfc2e580408327 0xe6e68a8a0a8083 0xda4220881b153a))))) (q (q (q (q (w 0x272c509821107e6 0x17622e5c75d0eae 0x542b34ca78a0a 0x33ce56f839c8acf) (w 0x1b8468cc62f1419 0x26dc48a85cb1a5b 0x198c39640418082 0x2a9c35545cb8e06)) (q (w 0x188c33f8aa89a5f 0x11bc31385fa9553 0xc2403d80e49a63 0x34d6202873e9a67) (w 0x34de286857d0a49 0x176469cc6a10e81 0x34f610888989a77 0x34fe33f86d10e75))) (q (q (w 0x100c2c3863b1581 0x1494363873b080a 0x142c3698d050b76 0x227c50c8d370df2) (w 0x1ffc54e8bc70ef2 0x27ac47b87f50ffa 0x154c1c381191406 0x350600981488d8f)) (q (w 0x26441c386c719c9 0x1b1e508891d137e 0x274c3d8c3690f61 0x26fc3638a270eb6) (w 0x247450889910232 0x350e1c38ce48d8f 0x1b1c6a2ccef143d 0x1be40d48a188d8f)))) (q (q (q (w 0x35261f583c69a8f 0x1d0c6a38d4b8296 0x16ec3698855153a 0x353609580209a8f) (w 0xe9c1d4827904ca 0x8ec0218d4c9a9f 0x219c2ea4d4d8752 0x162c50c85bb1a8e)) (q (w 0x287c6a7893d040a 0x34ca6a3c91d0aa6 0x9d4329897706fa 0x122c24485ff0bf6) (w 0x188c51185e30c2e 0xdf64e983690586 0x4f42ff85e70041 0x149c49e84670256))) (q (q (w 0x9241d5855317a6 0x10ac3a48b0b06fa 0xa040a5805d078e 0x28145e18be502fe) (w 0x274c108836911f2 0x18bc37285530eb6 0x122e50f8a190a16 0x15e404985e50039)) (q (w 0x3ec07e81c70d9e 0xf243a3874b1616 0x1d141be4093878a 0x59c07e80bd0d9e) (w 0xb0402e88f9140a 0xb0c3118a230bc6 0x2c2a0e3c9d306d2 0x71c1e3874906fa))))))) (q (q (q (q (q (q (w 0x1743118a23054a 0x24c14082c10586 0x92413c82650042 0x40c08983ab127a) (w 0x287c31786e50916 0x1fac52087af0fb2 0x844221881d103e 0x289c3ad89d306d2)) (q (w 0x23e448e8a051a8e 0x26fc50886c71a8a 0xfe01f80411352 0x1063fd87c50f29) (w 0xe8c020835308a5 0x18bc3148c6b12b2 0xe1c310875d0232 0x1d7441a89410dc2))) (q (q (w 0x2572020c8c712a2 0x32aa049c7571a7a 0x1fd454e89551a2a 0x24e08c809314ca) (w 0x25220e3c3f319f9 0x20f2020c0410126 0x24e00a801f003a 0x1064a980411201)) (q (w 0x8ec021812b1079 0xf2449083a70752 0x15142ea814b0b16 0x1b4c45c87c710de) (w 0xdf62858d150b76 0x2574108855312aa 0x251c3ae87571292 0x8441be8caa8917)))) (q (q (q (w 0x254c371854b12aa 0xc5402089431202 0x250c4a989010916 0x2262020c9470082) (w 0x1f4c3dd43158232 0x8cc2b181990526 0x1cf40a78153066e 0x2e0c1eb81c70e7e)) (q (w 0x203454e8b790772 0xe3421e881b14a6 0xdf637c86d507da 0x1b540ab85bb19f5) (w 0x4f413983ae8917 0x18fc0618b628d8f 0x6cc51685db066e 0xee45c1873f0e7a))) (q (q (w 0x203454e87bf10de 0x206c40e882314a6 0xe34089858b17d6 0x1b54108855307da) (w 0x19dc30c474b8df2 0x8443a5837c8f2b 0x1d743ab894912ba 0x24044a588c5129e)) (q (w 0x27740ab89548e97 0x254c48089430232 0x293465584010daa 0x1044a2874b1292) (w 0x24a3e9c94712a6 0x8e41be409392a2 0xfb41c689010422 0x1d2c3e98cab128a))))) (q (q (q (q (w 0x254c4ad8041128a 0x1cf201fc03f128e 0x10637c84030d06 0x1ac43558501168d) (w 0x1be42df8d348473 0xdac28287908e97 0x117453c479180c6 0x13cc39d445d88b6)) (q (w 0x133c23547d389ea 0x1d9428785250a4e 0x27763c6878f1052 0x1e42526cb8d02c1) (w 0x19ac3964791841e 0x2d1e65089789617 0x2e361ab83ef0875 0x32ae22d84570a4d))) (q (q (w 0x133e29284cf0a4d 0x34ce28085870ba5 0x34d603080370591 0x34f627784f30bb1) (w 0x351623184650d9d 0x351e26484c70a55 0x353e27784f50d5d 0x3546027804d02f9)) (q (w 0x332a6a9c57d0ba9 0x19f441f4d5587e6 0x355e3b287690f1e 0x3566095813d1101) (w 0x1e3a6adc20b0879 0x8e635882390a0a 0x357614082490585 0x357e031820d02fd)))) (q (q (q (w 0x9546b0c7691a35 0x4ac09e89b09ac7 0x1024203878e9acb 0xd841b489649acf) (w 0x19bc3338cea9ad3 0x35b60a583c69ad7 0x159a6b7c657104d 0xfcc582456793ea)) (q (w 0x5400e80209ae3 0x1aaa6b9ca05003e 0x357430c467d8cfa 0x35d604b80489abb) (w 0xeea6bbc5e708c9 0xb0a599c3b91666 0x21026bcc24b0506 0x35e43b4884180c2))) (q (q (w 0x35f611d83c49af7 0x2b026bfc20d18f5 0x36064fd89e311de 0x349e6938cab1581) (w 0x148a69acd3508d5 0x174a6c1c45b08ae 0x1c526c2c4ef09e6 0xf5a6c3c5930cb6)) (q (w 0x54c0be41d783ae 0x8342214d8983fe 0x1cf26c5c367041b 0x9343b24d8d8802) (w 0x10ea6c8c78f1b1f 0x324a1abc35707f6 0xf6a649c6c50a1e 0xd6433e43938726)))))) (q (q (q (q (q (w 0x2f2e1c68bca8cfb 0x29ea0e9c1d307ad 0x4ac4464d938de6 0x7541dd4d95827a) (w 0x3666030817a9b2f 0x10f26cdc24b0601 0x217a0e9c3f103a6 0x148a6cec93b0256)) (q (w 0x1c626cfc8a7109a 0x1bcc1088369156e 0x2ecc5468cfc9b43 0x298267ec38d0802) (w 0x154c6144a618b12 0x3696314898e9b47 0x33d26d3cc6f089d 0xe9c1d4804304c2))) (q (q (w 0x36a63ad86e099eb 0xe346828a8d1819 0x5cc2ea4dab8802 0x1b4c2dd8c290a8a) (w 0x36826d6c5890a16 0x14045614daf8b12 0x2b0e35886ab0a0a 0x154c282820f1685)) (q (w 0x36ce2a78c729b63 0xeb2549c3691525 0x153c5784db58256 0x249c09e887e95e3) (w 0x24ec09e8d9c9b6f 0x248c66788369b3b 0x9d413c82651b73 0x36b408c89929b77)))) (q (q (q (w 0x2154426886f0a4a 0x1c5445088a71156 0x36f6285854f0b12 0x2022564cac90ba5) (w 0xd846094dbf8f8e 0x367c38c4dc18cba 0x21126cfc50d0b06 0xf5c31c81990f7a)) (q (w 0x370e1eb80f107aa 0xa9a6e2c84b02f5 0x371e30d8617069a 0x350c6e4ca671639) (w 0xa0412482c09b97 0x52c08183c90756 0x1cea6e6c17d02fe 0x215454e85431a3e))) (q (q (w 0x299c1ce4dcf8da6 0x16ec39d4dd18e2e 0x9846ca4dd38da6 0x35926eac3a9074e) (w 0x375e1d383a904c2 0x21aa6b2cd650751 0x2aac3554dd98f5e 0x1aa26edcb891557)) (q (w 0x2adc38f4aa7954e 0x154c42c8892956f 0x1bbc378884490b3 0x1b3429d4ddd8e2a) (w 0x378623885ff1bbf 0x378e1c783910ec9 0x201a6f2c2f9048d 0x20941e34de78f3e))))) (q (q (q (q (w 0xa243cb8482904b 0x20fa306c60f0c1a 0x1e3a6f4c4831056 0x6cc0ec80890f0e) (w 0x2cfc1d04deb835e 0x364612a8d90967f 0x37b61c283f90775 0x224a6f7c24105f5)) (q (w 0xf926dfcc0d1b7e 0x323c0104df18342 0xac59f4df39be2 0xdc5e84b3f8052) (w 0x1eb451b8a410742 0x37d608a8b3f02fe 0x32ba6f7c3451bdd 0x45459384430052))) (q (q (w 0xd2c1a6874e995f 0x33d667a89649bef 0x37e621e8adf1a85 0x10fc6fdca5f0e2d) (w 0x364a6fec3650cba 0x306608985971832 0x30fa6ffc7c51041 0x290c6144c3f8422)) (q (w 0x8442a98119087a 0x380e100843c9c03 0x11c429d4e0587ee 0x38262aa853a9c0f) (w 0x12fa705c5e31b8d 0x1b8a706c26304ee 0x15543714e0f8eae 0x384e2aa853e9c23)))) (q (q (q (w 0x1d3a70aca8d013d 0x1d5c3704e178eae 0x386e27086029c33 0x145c603c471180d) (w 0x387e10281789c3b 0x26da710c7010d9d 0x379c3074e23962a 0x188c145867f077a)) (q (w 0x15145f481789bcf 0xfe46008b969c4b 0x29e43fa4c0186d2 0x149442581789c4f) (w 0x28dc6724e298406 0x38b63bc88089c57 0x215a717c7c70ff9 0x14942a18e319482))) (q (q (w 0x15644844e338a16 0x5ea71bc9b71c6b 0x1ca271cc3bd1002 0xea44be4e3b8e06) (w 0xdec2294e3d8232 0x2bfc2264e3f8442 0x38fc6d38c6f0432 0x369e2ad8b3095ff)) (q (w 0x2cc2720cd211625 0x34843704e438aaa 0x391e52085249c8b 0x2ffa3f2c7e512c5) (w 0x16743954e498aaa 0x2b7c1cf4e4b8e0a 0x82c08f84431c9b 0x39462ad8ad29c9f)))))))) (q (q (q (q (q (q (q (w 0x394e2358771105d 0x339272ac62b0dc1 0x395e1c28119023a 0x371a72cc6350dc1) (w 0x1adc5994e5b8476 0x12042a44e5d8d8a 0x151435e81a89cbf 0x206c42a8a9d1cc3)) (q (w 0x1512731c551198e 0x39962a88c0d0d8a 0x141456e4e6782ae 0x39a6239853695bb) (w 0x14e2735c6f70e75 0x34843724e6d8b3a 0x1b3a738c54b1cdf 0x4cc1d44e738bd2))) (q (q (w 0x39de522843a9ceb 0x2d8a73cc6f71581 0x19fc04f87410dea 0xfec1ad84409cf7) (w 0x39143ab8c769cfb 0xb5c13589ba9cff 0x24246b6817c9d03 0x258c740805d0ab6)) (q (w 0xda41b28995128e 0x1abc1f583f906a6 0x1dec4338a9d0e82 0x1764439886d0f8a) (w 0xfe45c083b890db 0xa0414f89950daa 0x3a0e28585429d03 0x15544dc89b70da6)))) (q (q (q (w 0x3a1e30e84811d0b 0x3a1c7408bdf128d 0x21b433b867f137a 0x294c42a8a9d148a) (w 0x21b62ec886710e6 0x1dcc68d86830e81 0x39e2740c8391056 0x374c1fd8e798dea)) (q (w 0x3a04242867f1722 0x2a74742874302aa 0x23544d789b310aa 0x156c48485010a0a) (w 0x26e43698555136e 0xff437a8ac09d0f 0x3a2633f8b911ba6 0x2b042ef8c1d0c1d))) (q (q (w 0x1d0c4ca814b02aa 0x22dc3e3879f1126 0x26cc33f8e891172 0x307636988d5135e) (w 0x1d0c24281550f2d 0x242446a89b31d0a 0x1b4c2aa89b70ab6 0x19ec67447979372)) (q (w 0x3a0456084850dea 0x34e42204e898da6 0x2a2445a8e8907fa 0x17542be8c1d0f2e) (w 0x3a1c40d88671cfa 0x24244dc89b70a16 0x1414280855b0aaa 0x23544d789b310da))))) (q (q (q (q (w 0x8442ad890890db 0x1d5c4e08e7f10da 0x1b747388e41135a 0x1ab2436ce451cde) (w 0x1dba60ec4411bfe 0x20ac73e85d90a0a 0x22e42428a4510de 0x19ec6e98ce91176)) (q (w 0x176269cc6d30dea 0x29144338e7d15ba 0x1214742885d10aa 0x26cc69c883f1056) (w 0x242410888d5135e 0x26dc4dc850b0ab6 0x206c73e4d398aaa 0x26bc4d98e8715ba))) (q (q (w 0xdb42214e7f91aa 0x291473e878f1d0b 0x209c73f85d910e6 0x84446a89af1366) (w 0x1a9c5a683c69cff 0x224c2ec814b132a 0x29143e3886f0e86 0x1bd46e988bb1172)) (q (w 0x1b4c69c867f1cfe 0x26e463b89b70422 0x27042ad85551212 0x39044d68e450eae) (w 0x2d364368e6f1ce2 0x24244db82111aa5 0x3a1c433855b0aaa 0xf1c4ca4d398b72)))) (q (q (q (w 0x6a40a583eb07f2 0x1bdc42a8a9d0a8a 0x39fe28886d30b72 0x174c108857d1c6d) (w 0x119c2fd4e378bb2 0x219c73f89b89d13 0x27042dc8d391c6e 0x39c472089ad0eae)) (q (w 0x242269cce451cde 0x133c081855b1c7a 0x39bc73889b90a16 0x26da71bc8691482) (w 0x39bc71b8e7f8aaa 0x26dc1088e349c6f 0x26b471b8d330bb2 0x14047378e711c82))) (q (q (w 0x38d6722875718ee 0x29143a0869f0881 0x1a7e4338873153a 0x1a9c743881b0881) (w 0x16fc100869f0bb2 0x34e471a8b4d07fa 0x26b47388e6f10da 0x39143ab89c11c82)) (q (w 0x1e343c280868d3f 0x21b655685d48d4f 0x20143e388b51cc1 0x13542e94aad9012) (w 0x1bdc560823915ba 0x80410986830cf6 0x22d422087410352 0x222640f886b1112)))))) (q (q (q (q (q (w 0x2a2443388b51a75 0x1bd439e4b4d90aa 0x17f269cc6a115ba 0x1b8a71ac72d0d92) (w 0x16f440b4e378eb6 0x1afc38a4e418b76 0x1b4c6a585449c8b 0x31dc4db850b0352)) (q (w 0x21542a585551372 0x26fc4e086ed153a 0x2e6c4dd4d4b8d3e 0x21546b685449cc3) (w 0x2a740d483eb0da6 0x3a1e34f89bf0dda 0x2ada3bac7750a85 0x3a40ae4e8b86d2))) (q (q (w 0x3a362ad8e6e82bb 0x1afc747ca370739 0x391c4344e91903a 0x3a4e2848c289c8f) (w 0x10ba74aca5d0e3d 0x1872217c749069e 0x9bc4dd4e978c56 0x2afc07a83ab1d33)) (q (w 0x29c274dce8d11ae 0x4fc4d84e9d840a 0x155429c4e9f825a 0x18c413582ce9d43) (w 0x3a961f583c49d47 0x1b4c34f89bf18a6 0x3a6e74d83c89d4f 0x38062858ea51c01)))) (q (q (q (w 0x26fc74d897d1cfe 0x26e474689090d3e 0x39fa74dc6350dca 0x29043e3886f1b5a) (w 0x31dc75388b31172 0x3a6c4d6875b1382 0x2424738869f137e 0x18d437289b91d1a)) (q (w 0x3a6e2f486949cff 0x27043768d031b79 0x3a9648489bf11ae 0x36a44d682111d15) (w 0x26e474689091d4a 0x26dc2c48e7f128e 0x1a7c4df8d21162a 0x375c5208bf49d4b))) (q (q (w 0x3804221897d103a 0x3a34484821106d2 0x26dc2858e7f128e 0x258c4dc8d21162a) (w 0x1a7c4df8ea50cba 0x30a4743884897eb 0x270463b897d0232 0x2fd44d6875b1a06)) (q (w 0x39c434f89bf11ae 0x26dc2858e8d1212 0x235e4dc8d21162a 0x30a2557caaf0e31) (w 0x30c25fac50b0232 0x375e2858d038b12 0x32661d28c99073d 0x3806341867b1581))))) (q (q (q (q (w 0x26dc73fcd211629 0x1f1c4378dad1d0f 0x1cec45988b91482 0x1bb474689091ce2) (w 0x16ec369869f137e 0x12147194ea59372 0x20ac73f89b70b12 0x3a9433f867b107e)) (q (w 0x26bc4d986d30b76 0x26e4738869f137e 0x26f41248e609d4b 0x162456182c3136e) (w 0x17642ea869b0d3a 0x398646a89af1366 0x14e423985191361 0x16444948e9f0a7e))) (q (q (w 0x1a6c2ed49b18af6 0x26dc2aa89b1156e 0x8ac73085411852 0x23544d789b31aae) (w 0x2074520869f137e 0x20843e2881f0fb2 0xda4221882310de 0x188c2f0860e8a83)) (q (w 0x3a4c4db45e18dae 0x1b943a385550d9e 0x18a44dd85e3078e 0x5442a085e1137a) (w 0x5e4030814b02aa 0x29043d78d5f02fe 0x206c40e881f10ea 0x26b41b482110886)))) (q (q (q (w 0x26cc75289c10eb6 0x39c434f89bf11aa 0xa044dc8e8d1212 0xd6c720415191ae) (w 0x84421e84430baa 0x39c41d888d51366 0x15064dc8e8d1212 0x31dc376867f0e75)) (q (w 0x15044d6875b1382 0x2a74522886b1b62 0x30a44248853109a 0x1a7c4df850b0b12) (w 0x1b5c74689091ce2 0x1bbc38b45419372 0xd6c5368ac10bc3 0x178632a85e08e8f))) (q (q (w 0x26f42a08b17136d 0x235c0a88947053e 0x26f46a580d482a3 0x174c56488670cfe) (w 0x1b922a0c9c11ce2 0x1c5431488a11a96 0x26fc33f869b137a 0x3a1a46bc9c10d3e)) (q (w 0x374c4598a411852 0x2704369854111ae 0x16dc3788e710eb6 0x26fc2bf89b90a22) (w 0x84455745418d3e 0x1bc42db8541135a 0x39c434f89bf0afe 0x15064dc8e8d1212))))))) (q (q (q (q (q (q (w 0x26fa46bc75b1359 0x235a4d8c69f0e3e 0x174c2ed8c770422 0x14044d888ab10de) (w 0x1a7c4df858d0cb6 0x235e74689091ce2 0x26c61fd83fd1581 0x40c73f8e3d136d)) (q (w 0x3a3448481511593 0x2b242a0415191ae 0x546746890902a2 0x29fa2a0c4ff0929) (w 0x2ddc38c8ce50d7a 0x213464348d78232 0x235c45688a70ffe 0x54467748d78232))) (q (q (w 0x197438f41519376 0x2b26608871e94ff 0xe7a608cc2d02fd 0x1d94616c9c5020a) (w 0x27126a5c78f0ede 0x355e1d2839d022a 0x38f62de85b71581 0x296a3bac7750ba5)) (q (w 0xda45664e418eb6 0x39861fc8c010cfe 0x3a4e1b382130885 0x2b0274fc6250dc9) (w 0x110c70283f50426 0x29042914ea58876 0x1bbc5228ea49d4f 0x304c447857f0b1a)))) (q (q (q (w 0xe72564c6b11592 0x20fa609c3b90566 0x1c6438b84d50afe 0x3aa6378871889ab) (w 0x3aae10f8135030d 0x14fa756c6310dc9 0x3a344844eaf826a 0x202c609843a9d1b)) (q (w 0x304e1c28a450ffe 0x34ba600c3851801 0x1c5a697c09f0cfe 0x45c3b24eb18d7e) (w 0x2b1c2ea4eb3820e 0x1f1c7324ac78e7e 0x6a445d88b91016 0x3a340ab86db18ee))) (q (q (w 0x1bb43988151132a 0x1e3a732c69f137e 0x178c4dd4eb59bc6 0xa0414589bd0c36) (w 0x55c36d8d21077e 0x338c0a889951d1a 0x16242ea4ce39d1a 0x338c4dc4eb78aa6)) (q (w 0x3ae61088eb699c7 0x20745208db31371 0x1a7c4df858903be 0x3aee73f89b71d1a) (w 0x45c72e8a311371 0x21544378db11d76 0x77c40d882314a6 0x1a7c4df89af1366))))) (q (q (q (q (w 0x12047468151132a 0xda473f89b719c6 0x1845408da29463 0x1b141c78de31d66) (w 0x157c2914a818aa6 0x195435188271a6a 0x203c1b485011bba 0x2974520878f0ee6)) (q (w 0x3ae440387771006 0x1624404886f0bb6 0x21bc6d882110aa6 0x23544d789b31012) (w 0xfdc1fa869f137e 0x3a340a889951462 0x338e0ab89b88abf 0x36c4439877b02fa))) (q (q (w 0x84434f89bf00c6 0x3a340a889950aa6 0x1a3c7188db29a6b 0xa2c14184851d66) (w 0x26e46eec157077a 0x2a042af85890aa6 0x26fc74682110f1e 0x1dcc41c89af0d3e)) (q (w 0x28c41fb83f51a6a 0x23544d98151132a 0x157c36d89b88abf 0x34847118151132a) (w 0xe9c1328d648abf 0x2a0612485fe9463 0xe145fa8e2d0779 0x28c44dd4d3582ae)))) (q (q (q (w 0x200c5208bd31252 0x26e469a897d0a16 0x39bc2a58555136e 0x265474686d90516) (w 0x24a634f89bf02a2 0x29d2518ca690a49 0x36a43a986210cee 0x15142da8c770eb6)) (q (w 0x28c4424885510ea 0x25f449483bf07d6 0x142c2c481571a6a 0x152c2aa89b71372) (w 0x26fc36c828b1cde 0x3a340a889950d3e 0x36a23a9c55f135a 0x21542a28c770c52))) (q (q (w 0x26fc2c48a311092 0x1ae43a989bd0d3e 0x26b41c2897d0d8a 0x5444ca81570abe) (w 0x5ea494ce8d0aa2 0x1d6c7244a3194d2 0x157c4d68753137a 0x18c6f18d669a6b)) (q (w 0x21743bd8a3100c2 0x270463b85451cca 0x154449489b71a6a 0x1ae446a89af1366) (w 0x55c1c2897d0d8a 0x26e40a889951d1a 0x28c615a817a9253 0x380456e858d0ba5)))))) (q (q (q (q (w 0x374c10785110cf6 0x21bc45a817d0a8a 0x20244028bc70f8e 0x292269ac6ed0aa2) (w 0x1e5a6b2c2870506 0x202469a87c700c6 0x26fc46a89af1366 0x152c0ab86db0d3e)) (q (w 0x10242038c770dca 0x26e46d489c11cca 0x3a342af89ad0ea6 0x37723cbc151132a) (w 0x26bc2aa89b70b12 0x1b6c494869f137e 0x359c3cb86e50a96 0x23544d9876f1056))) (q (q (w 0x27047328409080e 0x157c4d689b91b52 0x1e5e0a889951d1a 0x83c4db858910b1) (w 0x36a463b87970aaa 0x26b434f89bf0dca 0x265474689b90abe 0x1634413455f82a2)) (q (w 0x75460647978afe 0x55c3bd880b02fa 0x26f4314855e9253 0x30e40be455f8ea6) (w 0x29b23a9c1ff0b7a 0x30e61b68a6d8cb6 0xe1408c8a8319c9 0x26fa541c54f02ae)))) (q (w 0x142c746869f1b46 0x25f45348dc514d2 0x26540ab854f1506 0x2a0e7438e8d02a2) (w 0x29042c48b1b1b45 0xb1b94ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,2150098839976533167854894152990724),(10,1053962173398220933),(14,1053962173398220947),(15,1053962173398220963),(16,1134996176338190460),(31,66498742336053757865033852),(32,1720444884563222575),(50,1188963496839159812),(51,1188972292932182020),(60,756688309946753156),(73,1053962173263708200),(79,1720444884832018494),(84,14942214005766452543494),(104,128451320029296518781566984),(106,1892568),(121,1022564164152757960321387364371),(142,11400479697453019504660),(168,12483747898),(174,10256632915856673923093),(175,10256777031044749778962),(176,10256777044239291965458),(180,86871620378770),(181,100065759912082),(182,100066162573463),(183,100066162565266),(201,9866139701226494640779349021149481066978768789510),(212,1720444884831887422),(227,1720444883556638779),(233,96725650673923516201844767),(235,94905178124557991190716439),(239,1441187619047604249),(262,1441187618107891729),(266,1582186419313723367543556622385158),(274,105563922071704),(276,108210298408848792945614889),(284,500916747792812259683830465628748808175622),(326,1445684620799877161),(329,10847144907794660253730),(334,9408884439714182324393),(339,819750800968704162),(340,1035923583082487970),(341,1035927981128999074),(342,1035927981531660455),(343,1035927981531652258),(392,71636086715060426458071173),(394,38386531012023421849829401),(413,128452426897000134244384806),(427,1441221704109383721),(446,314456417200018848218079264793),(447,797232803100295327),(457,11585104749882549493786),(461,14094267305259726020667),(481,12752183431),(494,71333670855769177309012108),(521,7600927858112328761478),(535,9482702919763586662558),(554,89070240825411),(558,1860053724232704050),(559,887298196832829572),(560,109412279795844),(561,950348591616016516),(562,1022406185653944452),(565,178125984538628),(575,1026937276964839556),(577,21878194247),(578,21878325319),(579,15436669062),(581,38386604889075007904489492),(599,14942340130748496445506),(601,923326993851793540),(606,986377388634980484),(607,1058434982672908420),(609,128657491853447),(615,12544182333624451440660),(618,119697676230361338299924546),(621,70126110225840184721735812),(643,14027423888),(650,14757800630218742456338),(654,119860996235410),(672,1044953874094915665),(687,12482723881),(691,1053962173800874068),(692,130568489947322884614144026),(714,30830486412029406969200646),(727,138553297895580),(729,1071984270167023814),(736,12913288357382577635358),(738,14967062686),(741,139103993372892),(752,25502392427),(759,1053968771944571042),(764,77682081124419699876339860),(774,3991994022093162792976291258330381132134219782),(801,124826092376219787239112746),(805,131407411953874),(830,13577290085840837795881),(839,103367511405016791560798230),(840,139654017663206),(841,131407344877742),(842,139654017663150),(843,139654017630382),(847,16980066362),(851,1582216129874555527191914881269764),(867,99517413433477),(879,15638249574),(884,17181638825),(895,120897231099483473150951482),(912,1053962173263822902),(928,1720444884026638398),(929,103367511432038939215175702),(931,517249968732870609721648218416341248507910),(933,1720444884563222559),(937,292180448849484047757051346952),(940,140204713017537),(944,163421384845592134983488684036),(945,14352044320389790793794),(946,14499438098204019703812),(947,1825580282690812405835944039596036),(948,14647012050793696116740),(949,14794586003383372529668),(950,14794766178158820032578),(951,14610172612439680614406),(952,15089733908562725355524),(953,15089787958356128956422),(954,292182262422707962825824403526),(955,3481897),(956,3514709),(957,3547417),(958,23575750763100529028571140),(960,3252489),(961,3350793),(963,3219725),(965,3350797),(966,14351918195407746891782),(967,14462598659850004201478),(968,1932066781808173068),(969,14794640053176776130566),(970,1044962122310926447),(971,14499703850169486917698),(972,138546988941407),(973,126035018195834416413818922),(974,15385134061506068627506),(975,3481959),(976,3252501),(978,3252503),(980,3350807),(983,3449113),(984,2398342471100066373652),(985,3121433),(986,12986922207441122992153),(987,3219739),(990,3350811),(991,3416349),(992,3547421),(993,75565907362117204925710482),(994,3481969),(995,3514711),(996,927846538478362758),(997,3219749),(998,3252517),(999,3186983),(1001,1720444884832141391),(1004,3449129),(1005,2531625),(1007,3547433),(1008,3219755),(1010,9445872497403776942124),(1013,3416365),(1015,3481901),(1016,3547437),(1017,3416379),(1019,2531609),(1020,169883070341212),(1023,3547445),(1024,2547993),(1026,3449143),(1029,3547447),(1030,3383611),(1031,3219781),(1032,3547451),(1035,2555776747748960717202868393869318),(1036,113810326306948),(1042,1035928530884796566),(1043,14499618272979467206722),(1045,3252551),(1046,3252549),(1049,3318087),(1050,77378853383189980524052614),(1051,774708206148550700),(1053,32039854998548796428886020),(1054,756693807639068712),(1055,14610298737421724516418),(1056,89464347790447414392070149),(1057,1144003375592931454),(1058,15053020595190753755202),(1059,125355198398596),(1061,2793753),(1062,3449173),(1064,187475122028636),(1066,3383639),(1068,28413151353713248679755801),(1069,729668911339962396),(1071,1035916984536039526),(1074,89070240825430),(1078,1535779156154581024),(1079,3514721),(1080,810737003167514676),(1082,3383655),(1083,3449191),(1084,864780198695960640),(1087,819744202422255670),(1088,729666712316706840),(1089,126456052408487),(1092,4683329372415697406072333765118969458953945094),(1093,141303285129407),(1094,954852191243370580),(1096,37783433399989785114329138),(1097,12617996332616766644249),(1098,1126002721985650832),(1099,70125667458938719213518980),(1100,4685765761137155244052),(1101,463041867043928677747883294852),(1102,544758000333823975430472908932),(1103,10330573020586223763473),(1105,3121505),(1106,65894279507321682803384404),(1111,3137845),(1112,8080529691029193932932),(1121,11437512784544503603238),(1125,11437512784544503603222),(1131,4612100397977322299417),(1135,121510733242538),(1140,510089633756239082487679156358),(1159,510089633756252594936701231238),(1172,1072082673599152034199323746312),(1175,140200686084250),(1190,62870636635070970534658181),(1204,140200484757674),(1217,140200283398314),(1229,842273747042033821),(1240,21103644591356310488466182758950109190),(1250,14647012061241271173124),(1260,137454725931218),(1262,3791246477267991750986016281217535858960285700),(1264,65894058146394448495747219),(1266,65894058146394448495747235),(1268,869299193298362528),(1270,62266690297157462326059166),(1272,9408965507256858501290),(1300,175926223028269),(1301,1031445275444158674),(1302,1585315452513681437),(1303,103374594954741094686318623),(1304,693273019880653150557646798868),(1305,7261870196599025378302320429162537),(1306,12148121769),(1307,3416373),(1308,1126020315916615837),(1309,208915598770235),(1310,3449141),(1311,2150158270771006118228631549427716),(1312,3416405),(1313,2793793),(1314,3547457),(1315,169328482099220),(1316,1582191371073917402547305542893572),(1317,93699572817957471140593689),(1318,1744450650320982405170890815881220),(1319,1053968771944571045),(1320,1026915284316102803),(1321,3383607),(1322,2629943),(1323,35665710034614559718113318),(1324,137454121869459),(1325,17181614233),(1326,3416445),(1327,3121473),(1328,4612235504315533869081),(1329,209461327675424),(1330,169328750534676),(1331,3121461),(1332,1482773),(1333,1908838),(1334,20771398439638892106312108963507863558),(1335,1387137825644060713),(1336,12987070829527897997341),(1337,8707655931444088512657),(1338,886458763938104537794700689430),(1339,117110136406173),(1340,15237560108916392214578),(1341,1711436586065502237),(1342,990910679572750483),(1343,208915598639149),(1344,1044961022799544357),(1345,102260420329480),(1346,3137857),(1347,137454121869525),(1348,3449175),(1349,3137879),(1350,3137847),(1351,1139548160517644445),(1352,1724914395571945504),(1353,1441187617638162457),(1354,12987079835627641561120),(1355,27404360062709763976092039114932252269254893764612),(1356,139103389237435),(1357,3137895),(1358,3383679),(1359,12986931214640713572381),(1360,1062975421308805284),(1361,11843381719552337231934),(1362,14295670931),(1363,1724939137671037008),(1364,314473646569902882800573743145),(1365,1715931938416295984),(1366,770037092184134283608329797654),(1367,4612235509265148346400),(1368,15571001497),(1369,1445706063827042336),(1370,4685765758938132119590),(1371,4612172457769041264672),(1372,17181761765),(1373,13577375654783514107984),(1374,1153060609606721693),(1375,824250001475649670),(1376,2150158270771006118235229424582662),(1377,61146678563865985865960335282060640262),(1378,2109625633168246083508376011325476),(1379,314473646569839826358074064928),(1380,20771378191892214460268510194447024134),(1381,140752992379096),(1382,4685968426419525935152),(1383,17181253785),(1384,1157524068602740788),(1385,17181745368),(1386,959351393092796563),(1387,567045152502920110435027959940),(1388,954858789118541908),(1389,139103791751321),(1390,262470492148165804433898455046),(1391,2629941),(1392,1876184),(1393,1153060609606852781),(1394,12147957907),(1395,87971199107208),(1396,2531629),(1397,1900633),(1398,2318615),(1399,1876121),(1400,12544177830023884120084),(1401,1900697),(1402,990912329042010260),(1403,1769641),(1404,1384601),(1405,1130524467246309524),(1406,12148088995),(1407,77378853383189980255592582),(1408,3121453),(1409,127557846032520),(1410,175926223028265),(1411,7600882805620897611910),(1412,38387896057571878250078249),(1413,1139548160047939757),(1414,6494033130150792765585),(1415,12215083159),(1416,1044961022799683748),(1417,16980443329),(1418,1900757),(1419,1745065),(1420,37783433354926297895436300),(1421,1878069769794691092),(1422,208915598639163),(1423,8560320693276444328072),(1424,1153061709319864540),(1425,1153060609606656197),(1426,176475173322772),(1427,2398315446753187594260),(1428,12148121763),(1429,1139537714687090852),(1430,99517413482644),(1431,1062977070912282820),(1432,16980312257),(1433,421969742677092898114105378711087295365124),(1434,169878908960800),(1435,75565464626734343094665350),(1436,8560320671284534255752),(1437,8707705472689861066915),(1438,140204712984792),(1439,217903139613398485609958416389),(1440,106115422937238),(1441,12987070826229162180640),(1442,1044931881915932808),(1443,9372085537603895410732),(1444,1585317101982449691),(1445,16980598910),(1446,103670074928335921602764832),(1447,1022438076189417620),(1448,6085460710890110692861538700902412),(1449,7859033637662579933320),(1450,140200283398294),(1451,62266210636771150550663302),(1452,3407558715987607596069618431606788),(1453,17181114392),(1454,102816619421846),(1455,138001259675772),(1456,1126002722790989978),(1457,2576128491666956894692379767996422),(1458,9408767324131020636294),(1459,125906229469332),(1460,140204713132252),(1461,1126002723462176941),(1462,11585104753182225391642),(1463,1062977070777532579),(1464,1062977070778040533),(1465,1126002723462045853),(1466,619032286222306828269533659270),(1467,208915598639155),(1468,1396185707433091094),(1469,3121493),(1470,37782326356633139330547744),(1471,1076487866035806344),(1472,1720444882952634419),(1473,11585127269531094761514),(1474,1144051760346538171),(1475,837765198806908986),(1476,208915733127276),(1477,1657384043480096785),(1478,1441187618846269481),(1479,169328750534692),(1480,1720444883556819006),(1481,1076457628526428294),(1482,3121463),(1483,1441221704109449264),(1484,8560320698775009304709),(1485,127008962683044),(1486,7600855791170697281670),(1487,121506639339669),(1488,1153060606989418667),(1489,1126006022265561242),(1490,1387155418031357977),(1491,4612235516959917473817),(1492,7010605014608906477714),(1493,8634058124478226317370),(1494,1396180759362289671),(1495,4612172442925231693872),(1496,562985691509088301),(1497,11437445230550093021225),(1498,1387141124380270633),(1499,9335110950025413558412),(1500,1040455769877504071),(1501,2629913),(1502,1265547233580154912),(1503,217897094246408121622296969236),(1504,472919693773339706811528429588),(1505,453136228046882905062916694036),(1506,1044961022799282309),(1507,3514649),(1508,119859250946199),(1509,11437512782895236112425),(1510,8707786537483153735837),(1511,104465886945443),(1512,102761941677051505598177305),(1513,1531270608053313561),(1514,1387199398496583700),(1515,14496759832),(1516,175926222913565),(1517,129757741858980),(1518,17181745321),(1519,175926222856224),(1520,175926222888992),(1521,2097305),(1522,10330559522981481201684),(1523,10921224649951651635236),(1524,2810137),(1525,1441187619047448601),(1526,125906229502100),(1527,15369412777),(1528,100617462005907),(1529,139105067114701),(1530,102763306749626508907028505),(1531,127006345191593),(1532,17047560318),(1533,17047421054),(1534,8707786535833684967581),(1535,17181761752),(1536,4685936901221664596009),(1537,14295670941),(1538,14295670937),(1539,125908847075538),(1540,7600927850414807957638),(1541,1031448572636504228),(1542,11437373172956055093273),(1543,6752269528935120912518),(1544,27808540838399007952896008),(1545,130870573697653067947089961),(1546,139653614477438),(1547,10921224668097351647273),(1548,37782178872765186853543961),(1549,841892317396766186440424194068),(1550,33249444896445932046254112),(1551,1387138925356941332),(1552,1582191373794443236556237485244420),(1553,169328482099236),(1554,12544339963460102823956),(1555,26296534919090384597680153),(1556,12544348968460132958228),(1557,108864805871769),(1558,983017480915911186971438923780),(1559,1058452027855003802),(1560,37783433282890696774795284),(1561,9335025395928627650708),(1562,11437512780696078565398),(1563,26598323611591230288461832),(1564,2535571098588731946571302363709446),(1565,26598766324441800062976008),(1566,139654889930944),(1567,3136239255646816641032),(1568,170978420703264),(1569,208915598884893),(1570,208915598368797),(1571,27808540860944495759736852),(1572,139650191573111),(1573,105561639870528),(1574,114362364010649),(1575,77682892794679638657261737),(1576,14351864145614343290884),(1577,14093884498194169839678),(1578,12618104421207048380486),(1579,1044931881915957393),(1580,8338770589565932830883),(1581,6899875012220888047756),(1582,8707908163813707686021),(1583,131403183644834),(1584,8117310574342186369157),(1585,114860497212360430954651716),(1586,7600927850414539522182),(1587,1387138925357015081),(1588,130857454854279),(1589,1026913077574344741),(1590,1044953874764980293),(1591,7600927858112060326022),(1592,127558852665510),(1593,12544200349672563974164),(1594,12544673261168878067794),(1596,121510733267131),(1597,2398342471100536193044),(1598,11437445230550093045801),(1599,208915733127260),(1600,129205368479917),(1601,83568857096216),(1602,995408229403304106),(1603,102770058275972434868215828),(1604,1153061707172241598),(1605,137453047685283),(1606,129205368479914),(1607,1126004372998037667),(1608,947887850003480269401210233474581643500101638),(1609,52177918776150751335428420210790744092),(1610,62266210641276949939601542),(1611,7822230225905888985237),(1612,119997251088368065889599494),(1613,1148548761762881719),(1614,1148555358832672879),(1615,130857387704486),(1616,9372085537603895795838),(1617,114860497212360430954651668),(1618,11437553316941149913126),(1619,1585318751786762257),(1620,119688342114785452127027206),(1621,1531272257522393108),(1622,1139541012483833908),(1623,26598766346968594762637317),(1624,13577290084189959725097),(1625,93998336303003415255498774),(1626,8634058124478226071580),(1627,131407546204334),(1628,16913342588),(1629,9371999959316109738182),(1630,572013781887442992),(1631,141304223744064),(1632,2398315445104255639572),(1633,15637938240),(1634,15053020596840490975298),(1635,175926223028249),(1636,1053962173263904832),(1637,1441187619047579689),(1638,2251510887994791519974630409420804),(1639,12147990675),(1640,1441187619047546912),(1641,86871620378773),(1642,815240603533082710),(1643,115759001083088888255889478),(1644,93698613488184247418503193),(1645,2398355981899552464916),(1646,3136239260594954739737),(1647,1482789),(1648,8634058124478226202668),(1649,837701420219310103),(1650,1387155418031472665),(1651,2398355981899552628777),(1652,2576168112700718162342902378414150),(1653,1053962173263806516),(1654,139102985896000),(1655,2097381),(1656,12544200349672429223955),(1657,176475173437476),(1658,864790644794064940),(1659,15369412781),(1660,1062977070778040453),(1661,292182262238226999191393189908),(1662,572013781484757033),(1663,1878047779360841753),(1664,954852741670437013),(1665,4612235505966143651860),(1666,1720444882482872379),(1667,129757876101284),(1668,1445702215133274137),(1669,1932095923363184672),(1670,100616455258261),(1671,12544821854117587820569),(1672,175926222913561),(1673,175926222856217),(1674,1720444882482896955),(1675,9335119980317432512564),(1676,15638102100),(1677,119688341966159519812812806),(1678,19647000139807061178581012),(1679,1044962122310475847),(1680,15637889082),(1681,1445725306757038142),(1682,56497625724535842859483891440925409293),(1683,31060032041904160473561125012703293039438213578768),(1684,93392766575038129494204441),(1685,1026915276597567525),(1686,17181605972),(1687,38387896264764402700894256),(1688,1062976521022226637),(1689,1585318751787196493),(1691,1531273906991308820),(1692,4259615215969683412034462213009279427889315846),(1693,945892580172052998860176760864),(1694,193519952715808),(1695,1720444884832018526),(1696,7822230224806176006290),(1697,1387155418434150425),(1698,1125988977083465860),(1699,12544182333624384331796),(1700,12282150975),(1701,419240837358325359305714266051415610802180),(1702,9297974256502463242364),(1703,202317119479856),(1704,1261056276323049479),(1705,12986931216290182504480),(1706,11806488200064876781609),(1707,119997251088368065554096134),(1708,6678451024144356253720),(1709,175926223028253),(1710,6004182572265815237814016784334889),(1711,84628054292737532555853841),(1712,21103076624462356867322824549736693764),(1713,1416203499172623380134376723092128883114377222),(1714,12961311734122568021084135179107221508),(1715,118479416146543790589607942),(1716,105564659392553),(1717,9335119974267568365620),(1718,12752183319),(1719,118780983572712237614776365),(1720,1441221704109482025),(1721,1135035763589218428),(1722,59243748473242993550229637),(1723,1031449119036588164),(1724,89464347821974261319671843),(1725,540417582215828345356596821566431277760518),(1726,104465886912675),(1727,19647221523255592023654417),(1728,68912682833143240375648272),(1729,1531274456747122755),(1730,193520221225039),(1731,1711436586065502285),(1732,10330573028283207852040),(1733,1441187617638129681),(1734,115457101795695841518247991),(1735,973040820109872077192202076164),(1736,12961311729172319095035640455412973574),(1737,1711436583582261277),(1738,7822234727856383107156),(1739,93696104699460626004828182),(1740,84628054184642345204613125),(1741,90671207561213339947524108),(1742,8486317514509389709340),(1743,4612235507615612444740),(1744,4612100385331193651225),(1745,12544348966810663723028),(1746,128105185067060),(1747,16980123801),(1748,17114661057),(1749,572004985391734809),(1750,7140255034235639892574003301883929),(1751,4612068860133802057753),(1752,1585335794015608849),(1753,12544200349122673451028),(1754,99516809453715),(1755,55012803243485373355442204),(1756,6678496062888065990684),(1757,1031423831543480348),(1758,628927946231091354923011055641),(1759,28412966877252667945926681),(1760,4612235514761900826665),(1761,28683330126454147512456834814838538996538088325143),(1762,12581075788782494711816),(1763,70126220951332925597876386),(1764,169882935853115),(1765,4612100396326310027289),(1766,49187115371871671283789461341098680328),(1767,68626101373420936270873794360755544146),(1768,4612235516959112183844),(1769,1720444884832075863),(1770,954862638415978580),(1771,4612235505966277894164),(1772,2892057),(1773,4686036005156035559472),(1775,1022435876964696212),(1776,8560320693277451124884),(1777,14499438109751106387972),(1778,8670987630974753603747),(1779,314472437090635883572606869526),(1780,32039855021073394857205826),(1781,25942680003083386629978382538154258800297690316804),(1782,93696437024588977114882070),(1783,128654404575399),(1784,1126004372997906579),(1785,623997344674162589130818617468),(1786,217903139613398485610763853829),(1787,1153061709118038183),(1788,25692072022796068251238425),(1789,176480005865580),(1790,4612235493320216125472),(1791,3023169),(1792,2576140869556192473976841217114118),(1793,175926223028255),(1794,175926222970911),(1795,1031443076219551892),(1796,117112082825364),(1797,70126220964843724479987874),(1798,8671001134076987064454),(1799,17114833112),(1800,2097365),(1801,120960574849172),(1802,1400689311288713278),(1803,1148557009979556030),(1804,17114833128),(1805,8707908163813372436644),(1806,125908847124693),(1807,10330573013989154013204),(1808,140204712935634),(1810,2393557092557860895820887300947988),(1811,11400637341584805478450),(1812,1866199586675567131520408068734996),(1813,1878047777414856729),(1815,2810165),(1817,292182262422707962826025648148),(1818,9335115478367811109028),(1819,17114529985),(1820,2393542227302386202213211216969736),(1821,140754468831467),(1822,2150170652891555898194181360844806),(1823,1153027618821611665),(1824,140202028310681),(1825,16980287681),(1826,1711436585126035507),(1827,13023815695588878073876),(1828,17181761749),(1829,140754468692181),(1830,176475173437460),(1831,3136239255646816829469),(1832,17181745305),(1833,22972136520616394549673988),(1834,17181761705),(1835,391859900516835353),(1836,2097321),(1837,574474002033319326497803395237),(1839,103370499912668569821437974),(1840,572013781887410217),(1841,314472436758544956148297179158),(1843,846844682976075229385384714265),(1844,990910679573217413),(1845,14093884494345342271579),(1846,9335038908376978964628),(1848,12482977850),(1849,137454725947602),(1850,12147990681),(1851,238048629997616),(1852,2576170576490284032236265043787782),(1853,63473212919788621643773821194632036358),(1854,1441221704109383712),(1855,14295711802),(1856,7748690119767493852614474787323910),(1857,103367511432038939215175750),(1858,175926222782481),(1859,12482936890),(1860,1062977070778040389),(1861,4612172457769041207328),(1862,12482723864),(1863,229251731570724),(1864,176479871082532),(1865,175926222856209),(1866,229256563884124),(1867,1071983718196125862),(1868,837769047835975738),(1869,1144045712495632558),(1870,12987070829527897972761),(1871,15504023768),(1872,120960574963860),(1873,1031421083302305958),(1874,53171269989667405922270528087676813318),(1875,15384998937023700680772),(1876,208915598639195),(1877,7969952812676565639318),(1878,15369699497),(1879,8117540287062857719961),(1880,208915598770227),(1881,118780098020886115820675078),(1882,1582191373794627758042918418432004),(1883,12987070829527696670745),(1884,12987070829527696941081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a541ca831371 0x34846d448d78b12 0x34866888e8c98ef 0x3241fa83f70ef9) (w 0x45c0ba86b30776 0x2c6c38c8b770bb6 0x39fc4db85530b12 0x294c52e886f0422)) (q (w 0x348440d881d1046 0x265434f89bf1366 0x2a0c2af8e8d02a2 0x1c7c3788a6c9a43) (w 0x196438b4d358e32 0x16343a34ddd8dde 0x34d61fb8d350afe 0x23544d789b319b2))) (q (q (w 0x26fc0638151132a 0x33667468a830d3e 0x381421e83f50ef9 0x26cc66c88ad148a) (w 0x31c2af8151132a 0x9c74682111a42 0x34d421e4cd99506 0x200c5298a5d1036)) (q (w 0x207458d8e869c47 0x26fc7468211087a 0x18d416b4e2d8d3e 0x25f41b2896304ce) (w 0x22b43ff839f1c63 0x251c66c8e2d1a6a 0x844711835300ba 0x348454180c71d1a)))) (q (q (q (w 0x26fc0a889950abe 0x26cc4d788d50d3e 0x23541c28e3091ab 0x157c4a38151132a) (w 0x34841a98a8300ba 0x235463b89ac91ab 0x36b44dc48d59382 0x3a347388e7f136e)) (q (w 0x229c42688a110aa 0x1bb438b88ab10de 0x26be34f89bf11aa 0xa044618e9912f9) (w 0x157c4a382d705aa 0x235436a8a8300ba 0xefa4dbc151132a 0x235436a8e8d19c6))) (q (q (w 0x251a4dcc151132a 0x25f263bc55f1d32 0xb4c1248c771846 0x207451b89b90502) (w 0x294c4db8353172e 0x2a0c02e855f128e 0x23540a8899507f2 0x26e640d8cc6936f)) (q (w 0x5444ca83f9136e 0x2ce246ac8d51d1a 0x19744b189bb06ea 0x26fc4d788d5135a) (w 0x1742af89470d3e 0x157c4a386351506 0x1a7e015877c8abf 0x5ea46ac67b0d59))))) (q (q (q (q (w 0x67c2bc49478ef6 0x32406285d8833f 0x714273809a8af3 0x86405e44e78392) (w 0x4241cf49638442 0x26de1fa876e935f 0x175406781e10edd 0x622541c32b0bb6)) (q (w 0x62a59cc18d03ca 0x16147544c7782ca 0x338e0b283ca99b3 0xdec1b98c6f017a) (w 0x145437a8a789a43 0x309438a4515907e 0x28c651883bc9c5b 0x7400a84c31a89))) (q (q (w 0x7400a81449c63 0x38c600f8e309cbb 0x39965d98c0d1235 0x91a737c265074d) (w 0x35ca738c3470696 0x2e7273fc7070e22 0x1af439d41e383c6 0x3a1e31586e4973b)) (q (w 0xe72499c9331969 0x32d651b8a5d1c8a 0x2afa5f8c29f17e1 0xf2402b862b15e6) (w 0x2fc65f8829f1c8b 0x7c41a7806b0179 0x17ac1e483c51a8a 0x31c474b861b0d92)))) (q (q (q (w 0x3a3602a829f0c56 0x17a41e287490d29 0x3a6432586949d33 0xd3c3a483c901fa) (w 0x1bb4621464b878a 0xa7c3258e549887 0x9fc1a08c949d33 0x123c2f182d305aa)) (q (w 0x7c474c8e970c32 0x5c00d83c9078a 0x1b9414f8c710022 0x24525f8cbf10c56) (w 0x391264ac11f0222 0x9fa5f8c29f17e2 0xb54008801b06ee 0x16c2478abf05a6))) (q (q (w 0xb3c06d82d284ff 0x39162cb8db285a7 0x28f43bc88a71945 0x15344aa4e998ffa) (w 0x7ac0b44ea992a6 0x66437d83d69d77 0x3af63c987bb1582 0xf5411783271491)) (q (w 0x190a193c213086e 0xb5a21bcadd0d42 0x1dc16b464380ea 0x152c57b46a18c6a) (w 0x1c6c0ca8a6c9d7f 0xf1a38dc36d035e 0x320c48a4a6d82ce 0x154c2a88a0a9907)))))) (q (q (q (q (q (w 0x10041e04c839906 0x162429143c1871a 0x16441028aae9d83 0x31bc53680bc9d87) (w 0x3b163af86e094db 0x24d42dd8591158d 0x1752763c6d31422 0x16fc39f4e479c8e)) (q (w 0x359e36a8d670f1e 0x3b0e37685bb1d85 0x193c764c34705f5 0x14dc097845e9d97) (w 0x1d745084ecd8a72 0xd444b14ecf9396 0x3a641d14ed18896 0x18743258e8c9da7))) (q (q (w 0x1b9414f82d5091e 0x1b14769464b8c6a 0x3b564b1844a9d1b 0x3b5e4e7836512e5) (w 0x3b664e5836512dd 0x3b6e4bb875712f1 0x3b6c1b28cbf13a5 0x3b7e271847e9dbb)) (q (w 0xe9c1d4825d1b6d 0xeba770c927199e 0x1c1c1f24ee384da 0x211c09589389dcb) (w 0x165c42885249dcf 0x9746dc48518226 0x28d41d483a70086 0x37566ea896e9dd3)))) (q (q (q (w 0x3b8a775c4c10b59 0x8147634eed827a 0x38644e94ec7926a 0x174c34d8dd29ddf) (w 0x229c43588b50e2a 0x15342c485bb0dda 0x82c2c58e468d37 0x3bc626f85069c8f)) (q (w 0x11aa779c1a107d1 0x1cf277ac5230242 0x1a2636883fb0d12 0x23a40f58c2f05f5) (w 0x3b541ba837b017a 0xf1c1e2829b052e 0x7c421741eb881e 0xa7c30c83c50792))) (q (q (w 0x4642c48ed2885f 0x3ee07d8eba9da7 0x3aee27f805d0931 0x19745c44ef788ce) (w 0x3bee12787689df3 0x3b4e2a983871da5 0xf22746ce8d1861 0x11d424c4efd853e)) (q (w 0xbec51c4eff80de 0x3c0e07a83c69e03 0x2e6409f86cd0a79 0x3c1e13482d69e0b) (w 0x3c2614d842b0789 0xe0616782d30701 0x228e2ed88a30e3d 0x15e02b80590791))))) (q (q (q (q (w 0x17942d2859f0029 0x2e665cc847d1e0a 0x318e5208a5d18c5 0x228e2c8820b1145) (w 0x1d3c3a681f50b89 0x3c1628e86ce83eb 0x1ca2775c4b71dd5 0x1d341a786930c8a)) (q (w 0x3b9a785c7010ea2 0xf12786c939027a 0x7320f8c3c903e2 0x6c6074f0f8342) (w 0x113c1b98962981f 0x1d7457f4f11889a 0x3c4e07d83c695ff 0x3c5614d84210789))) (q (q (w 0x1ca255fc057157d 0x16e46f44f178cc6 0x2a9c3a04de98b76 0x3c6620783c4954f) (w 0xf9a321c37b0c85 0x4426088b11d92 0x36fa0d2c1a50036 0x6e40d348b18b76)) (q (w 0xc3c1f280e509d6 0x44023803b0616 0x3bb4421430f811e 0x11026dfcccf15fa) (w 0xb543d78353103e 0xfac03a821117ca 0xf1405e814b13aa 0x28240f883c91e32)))) (q (q (q (w 0x73a764cf1511fa 0x3840e582d7192e 0x137c28380d701c6 0x59c5ae40d78932) (w 0x1bc03a8843017a 0x2d7c2bd872d01ae 0x149449f8467144e 0xe5c5e98bd117ea)) (q (w 0x153c08c851f0c6a 0x23f46078a090a16 0x331a06bcf1502e2 0x5e40a583c707d6) (w 0x35c4298a450ef6 0xa7c47e8553090e 0x84431a81191d92 0x289a06bc9d51436))) (q (q (w 0x35c5aecb1311ae 0x2d7206bc5530c6a 0x37e25aec5530c6a 0x2f1c0bc814b1a92) (w 0x27541088d430ffa 0x46406b815116ba 0x395c50d40d78aa6 0x235a06bc0d71356)) (q (w 0x1a9421b41518aa6 0x7c00e8842886f 0x197474a46a59412 0x1c40b7818a96bb) (w 0x299c38f4b5f815a 0x310662088c2992f 0xe7c1ce811b1b1d 0x55c2a88e1e9b1f))))))) (q (q (q (q (q (q (w 0x3a5617a83e69c3f 0x3b8a59ccb3902dd 0x1f6c1ce4ec9826e 0x38a278dc2c30fb7) (w 0x18475a4e298b2e 0xda41614eb580c6 0x9041544f1d8c46 0x282400a86a49e3f)) (q (w 0xfbc109876e8d4b 0x210a790c43b0886 0x73c0e480970342 0x121e02d84869e47) (w 0x2eaa73fc70f1cfd 0x25b46704bab936a 0x27c638489f099c3 0x36526acc1331ab1))) (q (q (w 0x2b444a4d958282 0x34c62f18d30912b 0x3bfa1e0c6d50781 0x1c440d24eff8c66) (w 0x3ce1c880f2834b 0x2fd26cfc6f11b3d 0x646074bf58aa6 0x2c1e02b8b06981f)) (q (w 0xfa5acc8c516b1 0x15346eb4f258562 0x29b600b8a6c9baf 0x225a6f4c4f31bd1) (w 0x13cc5b148979606 0x33a63698ce896c7 0x2cfa554c6d11551 0x1b546f34b3f8242)))) (q (q (q (w 0x28ce36c8a329bcf 0x3592733c6db1ccd 0x13cc71e4d6580a2 0x2b762778adc9c7b) (w 0x3ad2700c4f51c01 0x1af46494eb5809a 0x36b62a68dac9927 0x2a0a731c5bb1cc5)) (q (w 0x353c5614a839a7a 0x10de27784369587 0x1d1a4eeccab13b9 0x16ec444474786da) (w 0x20ac33f84849113 0x17542e980cd0ede 0x1d0c0ee84f5009e 0x22ac43781a90672))) (q (q (w 0x142c36985bb0a86 0x2a746e9854d10aa 0x162437687191142 0x1c243858baa9a9f) (w 0x17b46f24f278e1a 0x69600b81a49bcb 0x37a2079c10701e5 0x1434649445988b2)) (q (w 0x37a63698e629927 0x34e2714c1131c51 0x1bcc38d44ef89de 0x11c42ab8dde8e37) (w 0x377c2fd455796e2 0x377e36685fa9a73 0x47c285854d188d 0x68c0e64e638b16))))) (q (q (q (q (w 0x1e5614087949e53 0xb426f6c6d51bd9 0x20041df4f2b81b2 0x96c62c480182fa) (w 0x2e045d94c598bd6 0x2bf477680209e5b 0x9343b44f2f999e 0x163438f4f3184aa)) (q (w 0x3cd61fc89a49e67 0x1e9c0b04f379442 0x191c64647a78f26 0x3ce60d183e4991b) (w 0xbbc18d4f3b8e22 0x3cfe38783e69e7b 0x38b65208a5d1c59 0x3d06107806302f9))) (q (q (w 0x3d0e39f83390e75 0x14aa7a2c0970645 0xbe479f4f478b12 0x372e2c48dca9e93) (w 0xea46db8e6f1349 0x1caa7a5c1ab199e 0x10544b44f4d8eba 0xdcc326869492d3)) (q (w 0x18b412382cf0c32 0x19a43904f4f8532 0x3d4638385cb0e5a 0x3d4e1b5835916c5) (w 0x1492678c10719e1 0x1c445b04f558232 0x1c143964b618346 0x46c4e24f578cd6)))) (q (q (q (w 0x29745bb839e9eb3 0x10046524f5b946e 0x734069809a9ebb 0x1acc38b409b8392) (w 0x1ca4272872a9ebf 0x3d8e3ab87011ec3 0x3d960888203164d 0x9041508b0d11d1)) (q (w 0x169429b42a18476 0xe944c64f6788da 0x243c2184f69946e 0x255c3118a1c9ed7) (w 0x3dae1a08f6a9edb 0x269450e8c01139d 0x1c3c3674c01931a 0x2d847b3801f0bda))) (q (q (w 0x3dbe336801e9ecf 0x2f27b8c26114ed 0x2afc210823b161a 0xbcc00c801b1336) (w 0x19bc333801e9ee7 0x1c1c2d3872d1eeb 0xc643284f7796c2 0x2dd42188e71069e)) (q (w 0x17b479f870f03da 0x24400f841316ca 0xbcc00c8b610132 0x3de61c28c0c8633) (w 0x6a27b7c6651edd 0x103c3af4f7b8dda 0x20727beca5b1306 0x287c4c6843b196a)))))) (q (q (q (q (q (w 0x3e061b489429eff 0x3e0e1ce83851349 0x3e1638f88ad0ffe 0x3e047c2836912b5) (w 0x1bb404f4f7f9efe 0x2c1440d8a9d1442 0x98c7b783209f0b 0x14cc29781ce9f0f)) (q (w 0x18a424384971f13 0x2f406d80e3162a 0xc6c73887c901c7 0xc641f381ed0032) (w 0x1b3417986cb07c6 0x121a7c5c5551ece 0x127e24f84970c52 0x15543e4834101c5))) (q (q (w 0x123430c848681c7 0x1ac473b888e891b 0x1f1455d8a1c9cef 0x285437681a9116e) (w 0x16ec33f8aa69f1b 0x28847c68a191446 0x273c1b48e76954f 0x8447118c0c9cef)) (q (w 0x251448083851592 0x2554462895b1292 0x39dc4a7894b1286 0x2c3c5a98aa7082a) (w 0x3df47b94aa787d6 0x188477880bf154e 0x1914246849b0c3e 0x127c27f84df003e)))) (q (q (q (w 0x2d847c38f711eee 0x3e2c11d86cd162e 0x7b4071831f0ca6 0xc647c4801907ce) (w 0x3d9c17986cb07c6 0x207c21d448d8aaa 0x273c1b482c90fb2 0x2a9e7b683eb0c3f)) (q (w 0x2874162828b1349 0x3dec162c8bb0fbe 0xb1404f4ac9943e 0x2b2450c8a170dda) (w 0x103c7b682491442 0x123402e83eb154e 0x3e1c58b8f8b0492 0x1b2c17983e30632))) (q (q (w 0x15545b08f771ece 0xc647c38b1712ae 0x3d9c36582f307c6 0x255a162cb610aaa) (w 0x3db416284150c3e 0x2c5c5b08f8707d6 0xf8c18c8f8b0492 0xbcc2aa8f670d96)) (q (w 0x1862162c48d00ba 0x12363148e491116 0x123416284470ebd 0xf9c0f680e3063e) (w 0x1b3418c8f8b0476 0x15547b386cb07c6 0x2a9e00c8f7705e6 0x21547b481750a89))))) (q (q (q (q (w 0x10ec36b881b103a 0xda42e685c7142a 0x39dc4e78f7f1232 0x28747b689570c3e) (w 0x2a9c5b28425043a 0xfac2848f77088e 0x2d847c386530492 0x12341628f71162e)) (q (w 0x640f680e3063e 0xf8c7c5823b0632 0x3d9c36583e70d9a 0x155437182f30aaa) (w 0x34bc1b489ce81c7 0x1c1c55e42c58dda 0xb147c289d4891b 0x14262d284ea858b))) (q (q (w 0x6462d837716ad 0x187e14c8c588b9b 0x2d8404c831913c9 0x360c08687648633) (w 0x2af600d8f04954f 0xc8411f80e316c2 0x287c17983190e0e 0x2d8417983191f0e)) (q (w 0x1b0c35a83b89593 0x2d5e27281ca96a7 0x287a62cc75f17c5 0xc647c38ac91eea) (w 0x3daa697cb6105e6 0x2d8400f89e513e2 0xbcc18c831f0032 0x388e369898a93e3)))) (q (q (q (w 0x39de78c86291d89 0x28523fbc7f702f1 0x1bac50689191b7a 0x87c4b18411191e) (w 0xc7c32989691a5e 0xc6c1308f8701c6 0x2d84179890f0632 0x222c64f49638032)) (q (w 0xa842f584530896 0xbcc18c890f063e 0x39da150c9630032 0xa8c4c18d2f0e26) (w 0x2a8c582488b85e6 0x3d7c1dc49638dda 0x206c40e8a5314ba 0x91c1a982810876))) (q (q (w 0x187c4ab4aa38636 0x2d8417983191f0e 0x3e1c15089ce9cef 0x3d9e5b082f30632) (w 0xfac79b870d191d 0x28f440f8b051ed3 0x3d9c4d28385073a 0x2d8417983191f0e)) (q (w 0x2a8a73bce771116 0x269432983851ed2 0x39dc1248321139e 0x2d8417983191f0e) (w 0x222c15085eb1a5e 0x3e1c594898c9547 0x2a8c5b082f30632 0x39de52281de9547)))))))) (q (q (q (q (q (q (q (w 0xc6c123833f0705 0xefc35c83b69ecf 0x3dfc2c48a0c876f 0x98450e82c51306) (w 0xfac38980e30492 0x34bc21a865313ca 0x17347c38aa31eda 0x2d8400f8f3f033a)) (q (w 0x28721dfc31905e6 0x2872162c435058a 0x260c1624f699f0a 0xefc1238e71055a) (w 0x17b47c38aa31eda 0x6742e689e507d6 0x194c18c82f31e7e 0x255c6978b61003e))) (q (q (w 0x3cfc0ce85cd1f0e 0x2d8400f831905e6 0x31f43768e14855b 0x26344d28a1d1442) (w 0x3e1c4b482a1081e 0xbcc4f283eb1a5e 0x3e1c4e78b610632 0xab45b082f30632)) (q (w 0xc6c48789ce8543 0x2ca415042ad8492 0x6742e68f8712ae 0xbcc5b0801f1e7e) (w 0x3e1c4ab42a18632 0x3cfc0ce83190b9a 0xb161798b61003e 0x3cfc0ce888b13e1)))) (q (q (q (w 0xa841798b61003e 0x207451b8f82877f 0x260c4e7898d160a 0xd0416283bf0d2e) (w 0x19441248261121e 0xfac1508321063e 0x7c4f285ed0e1e 0x2d8417983191f0e)) (q (w 0x1f6c78e42a18032 0x269450e828b070a 0xc647c389cf131a 0x31f2162cb6105e6) (w 0xfac1dfcb0514aa 0x2694510870d07c6 0xab450e8c01131a 0xbcc18c8f87058a))) (q (q (w 0xab6594801916c2 0xf840ce85cd12ad 0x2d8417983191f0e 0x316c4ab42c5855a) (w 0x222e56f8a468fb7 0xbcc7c382ad12ad 0x2d5a4f2c31916c2 0x96c2e68321033a)) (q (w 0xb143ed87c913ca 0xbcc18c8f87055a 0xab6150801916c2 0x243c18d823b1da1) (w 0xb1617983190032 0x3940e780730291 0x1a4416284130442 0xc6c64284df04c2))))) (q (q (q (q (w 0xab44878969063e 0x4c17983190036 0xa8425b80e30032 0xb1620782c4855b) (w 0xb144ab8f69139d 0x34bc5b08f870d22 0x17344c182a1096e 0xc6417982ad1336)) (q (w 0xfac6be831a8fb7 0xbcc18c82ad0fb6 0x283408c8918921f 0x78c19f83c493cb) (w 0x36042c18a0c93e3 0x1c642f080c5066a 0x1ddc45382c90586 0xe940ea87fb147a))) (q (q (w 0x27c40e78103164e 0x273c4c683eb0032 0x27c67b6895706a6 0x5241e38181093d) (w 0x137c06d80df039e 0xc847b38edf09ca 0x323c364801b0492 0x1a4416287db07d6)) (q (w 0xa8448780e3096e 0xab44c1899b0b9a 0x4c5b083191f0e 0x35f41904b5785e6) (w 0x38c5ab89f109ca 0x2d847c385cd098a 0xfac64786eb07c2 0x1a44162890f0fb6)))) (q (q (q (w 0xc64150899b096e 0x34bc17982ad1306 0xab60ee81788543 0xa865518b290541) (w 0x1a341f1819d0861 0x7c17c8f3f0ca2 0x1b2c396856d0b52 0x162455b42c58bd6)) (q (w 0x8f41bd88e88633 0x123c7a78b4516fe 0x186c30c8c710032 0x36a437285eb0532) (w 0x464245448f8c56 0x156c13f891d1352 0x26444e98a270dca 0x2afc72b89a884ff))) (q (q (w 0x2d7a2e6ca19123a 0x1734567855b189e 0x28645a28b9304fe 0x97c12e899100ea) (w 0x6400d80ad05a6 0x17ac31586190c36 0x8f41f4427f8532 0x2d9405e8381033a)) (q (w 0x17ac00c870d053a 0xa7614c8c710c3e 0x9fc14e875f1ca9 0x9fe508848f0c56) (w 0x2afc14ecb850589 0x1b3c72a855b0eae 0x2c5413f87070dca 0x18ac30c8c710036)))))) (q (q (q (q (q (w 0x9fe24785eb0532 0x12d40d1856d0135 0xa66383829c8137 0x1cac5d088df003d) (w 0xa643ab8f630d16 0xa662f587070d9e 0x221454e8b911431 0x2a8214ec67f0d56)) (q (w 0x194c50f82c584be 0x32341f5829c891f 0x17fc2fe84e30cea 0x123c50f825f0c62) (w 0x38fc2098f10853b 0x104c6468674891f 0x17fc321846f0bfa 0x643108a1f04be))) (q (q (w 0x1c3c348456d940a 0xa5417b83e306a2 0x190a2e6c0191daa 0x104c50f825f0c62) (w 0x15b414e83530b9a 0x64247875b144e 0x2814150827f1446 0x97c3188380853b)) (q (w 0x17363188ec48adb 0xd942b6828114ad 0x1b6414e89d30d1b 0x39c414b89a9070a) (w 0x19d46468de507d6 0x18c42fe85ff09c6 0x9fc5118a1f04be 0x264450282a112ee)))) (q (q (q (w 0x179c50f429d95fa 0x17b4782429d853a 0x237e3ab8e588fb7 0x13ec50487570e99) (w 0x1f6c00f48e989fa 0x3d8c246872b0b42 0x1c1c474801b0eae 0x26c57981488fb7)) (q (w 0x19a4331801f150e 0x97c31886cf0bfa 0xa843ed8a210bce 0x2bf4009801b11d2) (w 0x19ca04dc29d0e0e 0x90417b856d8ada 0x68c2d083e70e5a 0x243e1508707003e))) (q (q (w 0x266e00d8b170a39 0x73c11387c91e55 0x6c31a8c4d0292 0x52621a80190026) (w 0x52429b86dd1629 0x9141f183e7033a 0x266c3678243047e 0x1cb427484e309be)) (q (w 0x2bf425a8f610b52 0x15640c641498e0e 0x1b3c260899a848b 0x52448787070bda) (w 0xd3c34b4149886a 0x15b614b856c89d3 0x27f234bcb1713e9 0x12ec05d856d0cd6))))) (q (q (q (q (w 0x1a34339456d8962 0xfe41c28c8f12da 0x10d42b687210862 0x2e425d84b10e62) (w 0x2bf44c384b90176 0x52450086d10e0e 0xb162f382c48293 0xbe432884e907c5)) (q (w 0xb144fe890f0bda 0x1c1c0a4872d0b52 0x9fc04d8731086a 0x1d74247409b853a) (w 0x123e0ab89468293 0x16a43968669139d 0x194433189ce8adb 0x17b417c83e309d2))) (q (q (w 0x243a274c7310e0e 0x52438384e90ada 0x1f6c4ea44e98032 0x52600c814909d2) (w 0xdd41f381b908a5 0x1cac5ee867305e6 0x12ec4e4875d0e52 0x1c1c04d81490962)) (q (w 0xef204dc27f053a 0x2e220a4c391029e 0xc0a13fcb9714be 0x206214ec35d04a2) (w 0x309a274c3c901ea 0xd8c3c7456d8406 0x1d521aac82706aa 0x17b61f583ed1e4e)))) (q (q (q (w 0x1a361c283f91949 0x16ce27c84fd0b65 0x1bb45d58c9b1411 0x13ec25884fd0de6) (w 0x1e23e4c4b90976 0x155424a8b0308e6 0x1f6e27c80b109ee 0x185c63885eb054d)) (q (w 0xa9e27c80bb09fa 0x3d72487cb1513e9 0x96c18e4947871a 0x2e405888191136) (w 0x9a47a2425b91ca 0x27c610987729337 0xeb252bc35d1a21 0xf9417d8b9f047a))) (q (q (w 0x2ec05c84bb07c6 0x24cc04b889a9543 0xd4c105831d0646 0x12ec258843b087a) (w 0x239425c80b90162 0x239612883a49137 0x13ec25884fd0bd9 0x125401e80788bdb)) (q (w 0x280431482a69547 0x1b825a2ce61054f 0x18942d94b578c52 0x2d866ff86ae8b67) (w 0x10ea5bfc65f0539 0x27f2146cacd051a 0x316e5898c018c5e 0x329626a81051e61))))))) (q (q (q (q (q (q (w 0x1e26f2cbe31225 0x2c0e24a8b0308ea 0x1c526ffc5b313f9 0x8ec55f4b7b96f6) (w 0x395660086e09c7f 0x206c52988551ccd 0x19746ed4e7183be 0x376e33f862306c2)) (q (w 0x25b4768ccf713f9 0x28243ae8a051bb6 0xac41538e550eb6 0xaa42744ed58762) (w 0x27f42d98e6f09d3 0x2ec1d383a90086 0x3b544cf82b11dbf 0x142c2dd8e469dab))) (q (q (w 0x2724730899e9e23 0x39543ab8a091daa 0x3cae4fe85b31402 0x39bc1d4827909d1) (w 0x27f42d98f2b074e 0x37f2274c2b10176 0x1c7c35886bf0b9e 0x294c52e87c51766)) (q (w 0x10ec40d881d1042 0x188c6ed8a090bda 0x3b7c4cf865d06d2 0x3b442748a0512da) (w 0x13a676a89c90562 0x13a46fecdff1401 0x37fe28c846289d3 0xeac2fc826504f2)))) (q (q (q (w 0x2b722fcc13b15e6 0xfec1fe86f50dee 0x1abc4fc8b911ba6 0x275c47086230cfe) (w 0x206c54e87571412 0xda422188210f8a 0x12e425d89330416 0x39543ae89c90962)) (q (w 0xfac4b14ed19bfa 0x326c50483c50cfe 0xa042af899f0d72 0x3c745c78c23073a) (w 0x13ec27e87d9147a 0x28144fe85b31402 0x258e27489871da2 0x24cc4b1881f17b1))) (q (q (w 0xda425884b90976 0x424798883e92c7 0x196c52e8f5b19b2 0x110c55b881d0caa) (w 0xda44b185910416 0x28144eb88e109da 0x12e425d89331da2 0x42627489870962)) (q (w 0x19fc4b1cdd313f1 0x27f42d98a011dab 0x31fc4508a9d0dda 0x12e425d89330b22) (w 0x27243ad8a090962 0x3b445028e550212 0x300660086e48213 0x3002768c06d0319))))) (q (q (q (q (w 0x36844da4c018ab6 0x1d6c64d8a051392 0x395427d84fd0eae 0x8443ae89c89b43) (w 0x21ac34d85d5140a 0x27d42858f55109a 0x368450485bb0aaa 0x244c27489871caa)) (q (w 0x2c0a6d0c54b1802 0x13dc4fe8da10c5e 0x300415884f90162 0x1d046af8e009607) (w 0x206c40f8a9d0f5e 0x5541e383eb03be 0x27241b48cfb0296 0x15f42c38a050eba))) (q (q (w 0x23844fa81190b12 0x13a44c38e5513ae 0x300448985511606 0x1b743ed85bb0da6) (w 0x1f6e6008e550562 0x13dc3178aa3163d 0x34fa058c4f90162 0x2c44fe44f78d7a)) (q (w 0x27e460082b10fb6 0x28dc7988d568163 0x195440e8105107e 0x8445d38d1118f6) (w 0x1f242bf858d06d2 0x326c50289c9136a 0x2c450487570eb6 0x27e460089131606)))) (q (q (q (w 0x238427684fb09fa 0x13a44c38e5513ae 0x1d7c2f683be8163 0x13a44c38e55086a) (w 0xefe38980b1133e 0x19fc3768a9d12c5 0xefc4e4875b1412 0x17457347c99caa)) (q (w 0x87c2258353058e 0x55c4fc41098212 0x267c0a581091226 0x4261f589c90162) (w 0x2aec357865b1ea5 0x22d469f85b915ba 0xef46f388050bbe 0x238420384090212))) (q (q (w 0x1b64311838513ae 0x282433f86ed0516 0x261c058899f0eb6 0xefc4e48e5509d2) (w 0x4263e488850fae 0x4243e4ce1518f9 0x27243ad8a090dda 0x13a44c38e55077e)) (q (w 0xac415380b1133e 0x2d1450441098162 0x28143ae87571392 0x3954058899f0212) (w 0x4341cf40b18562 0xe92084cf31138a 0x16ec3a142a79eb2 0x13a63298304877f)))))) (q (q (q (q (q (w 0x1e423d4c7a91989 0x197438b407b80f6 0x258e6b283bc8fb7 0x27d632d85990e3d) (w 0x732551c2e907b5 0x196c38f4abb812e 0x2c0e2f6843a95cf 0x20fc58fc65b1e65)) (q (w 0x8b43b484d50de2 0x13b446588c301d2 0xcc2f089d711c2 0x1b646fe4b458bda) (w 0x29746118a47168a 0x206c40e8a53146e 0x9a444d4b45933e 0x187c33888191137))) (q (q (w 0x12ec05889510b66 0x226c12d461f8962 0x3c1212dc0b112a2 0x3a8c2ac82af0486) (w 0x187c12d86711d5a 0x17b421e82111226 0x254425c80bb0976 0xf3c2588f270162)) (q (w 0x13f427d8c9b133e 0x12e61168a4884b7 0x25b41a9871304b5 0x267c5a28b0306ca) (w 0x96e27e84fb1936 0x2ec2d982af1d45 0xd4c4fe80b112a2 0x2d14581836512da)))) (q (q (q (w 0x326c12d801b133e 0x379212dc4fd09f6 0x10d438982110ebe 0xa7c3158c70855f) (w 0x10f22f6c0b112a2 0x206645d861f948a 0x226e058863112a1 0x10d444d87131d89)) (q (w 0x96e4c3825b13fa 0xfcc0e382af1031 0xabe12d89b51412 0x1a5a44dc55b1d59) (w 0x1a5e05889510b12 0x27e2524c5551bc1 0xc9c21d4b038dae 0x1d5407783eb087a))) (q (q (w 0x13f42ee86c91122 0x275c47084ed09f6 0x29140e982af1606 0xcc450880d0de6) (w 0x22b43ff839d14ca 0x26d41c38697163a 0x228a157c98704b6 0x15940cc843715d6)) (q (w 0x8c4117889107b6 0x1edc3e582590012 0x13b41b6835b0f1e 0x74c58189d711c2) (w 0x228440686f3148a 0xbf43298a650066 0x92415785fd0cea 0x2c7445687ff073a))))) (q (q (q (q (w 0x96c4da83870d2e 0x2c44a88631130e 0x1c4c25d84b113fa 0x48c649889089f7) (w 0x1edc0048231045e 0x1e843e6878f04b2 0x3c841f7820b0426 0x13ec21d84431a22)) (q (w 0x74c58188e109da 0x228440686f3148a 0x19d417e8a650066 0xe7412482af0bfa) (w 0x1a5c58e88ad0ffe 0x261c12d89b5070e 0x27f405889510c62 0x96e38984bb0962))) (q (q (w 0x27f412d85b31401 0xabe2f6899e84b7 0x27f40588bef12a1 0x2d9c4a8425b84b6) (w 0x2c44a844ed8162 0x13ee24882d68163 0x3ab22d9c75b159d 0xdd430182d70922)) (q (w 0x194c32e896d04d6 0x96c4e489fd0c62 0x2a7476a42d78162 0x1bb416b8b891142) (w 0x27f43188da91412 0x37f4058825b1392 0xb5e1098e8484b7 0x19ca248c3ed0875)))) (q (q (q (w 0x12c451a83a704de 0x23a225dc0b10976 0x96c5028a090e02 0x1f2e3ae87288d2f) (w 0x28d425d8aa10e59 0x2724218868d130e 0x281405880bb0172 0x12c473f86970e62)) (q (w 0x281205dc99f04b6 0x2f7212dc25b18b6 0x2d8422044b18eba 0x224c5458b908977) (w 0x2e42451c5bb07f2 0x244c40cc2111032 0x96c4e489f91802 0x4644c348e18d2e))) (q (q (w 0x52c6698e2509da 0x2e41f583c713fa 0x153428582110b76 0x300448988a3133e) (w 0x1a5c12d89c913f2 0x2c431a890f11c2 0x13b62dd8aac8173 0x13b405d83c11369)) (q (w 0x13f474b828113f2 0x267c1fc80b109f2 0x1a5c05c8a010bda 0x2ac2058c25b1392) (w 0x55c05840bb8c56 0x17b44cf89f90aa2 0x244a058c0b91402 0x2802058c0b11802))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c36886d5055e 0x119c54040b18162 0x96e1f9843c8173 0x169c2ce85a31265) (w 0xf06383872c855f 0x13262ea84c90bb1 0x13e650a866b12e1 0x155427ec4710a7d)) (q (w 0x1a5e67984428bdb 0x1cdc22048a38d72 0x18a458a48e18baa 0x26842d3892691d3) (w 0xda4451490f9352 0x21ac47049138422 0x3d54429884d148a 0x19f2470c2110d6e))) (q (q (w 0x2774343833b0c72 0x1d8c6288d1b029a 0xafc15a8829105a 0x5fc44f8d3d08d6) (w 0x32ac5e88d5102f2 0x29043d787c510de 0x207440f88211046 0x23842c3857d1a22)) (q (w 0x244c12682550d6e 0x5361b482110232 0x25bc6708705150d 0x138c50c866b0cc6) (w 0x18942f18d070bfe 0x1b4c50a82510492 0x1b4450b814d1226 0x341c50b414d8da6)))) (q (q (q (w 0x5345d38653142a 0x1acc489824906d2 0x3a7a0a6c6d30da2 0x1b4450b814d0a96) (w 0x5363698a150da6 0x2a4a15fc0d5141d 0xcee35c81111c9a 0x3c40cc8aed02c1)) (q (w 0x19f63ae8b568c73 0x2732470c14b1681 0x28520a6c14d0da6 0x2f542ff49138da6) (w 0x3a7c42984890ffe 0x1adc35c8a191b46 0x19f431285e30232 0x34a41d0467d8da6))) (q (q (w 0x341c2fd824908ce 0x19f465d86170c8a 0x244c2f186250aa6 0x1cc435b86b90232) (w 0x1b4c505414d829a 0x1b4450b814d0cfb 0x111c1e3414d8da6 0x1b444748a1692a3)) (q (w 0xe720a6c6d3029a 0x3a1c50b47f98ff2 0x18944ab496d92aa 0x5344b649878c56) (w 0x285a4b6c6d10da6 0x172c65d499f8da6 0x2cd467249b58bc6 0x25524ebc3651393))))) (q (q (q (q (w 0x2f20a6c14d0da6 0x3c541bb805703e2 0xc544eb855f12e2 0x1ae44e6864b0422) (w 0xa7c3708b151416 0x1b4c0a6862b1626 0x2c5450541f18162 0x5360a6862b0da6)) (q (w 0x1adc3598d031431 0x4644b6854b0da6 0x1b444cf814d03e2 0x1b5436989a2829b) (w 0x2f920a6c14d03e3 0xbd4491464b8232 0x24fa4b6c5a7055e 0x35124fccf630b52))) (q (q (w 0x2c464089e1002a 0x9dc23d860293fb 0x1b6c50c447b8cda 0x1b6c4e64a019352) (w 0x33945094a05932e 0x20745a38a370b4e 0xda419d8443127e 0x2f219dc6b90422)) (q (w 0x2c420940bd8162 0x28260588b748827 0x2e82540c0b1166d 0x2c45834aa18162) (w 0x2ac60588b64955b 0x7a576c0b118dd 0x2c44f6401f8162 0x2c0e0588c0893db)))) (q (q (q (w 0x724f0c0b113c1 0x2c400a401d8162 0x20d60588834802b 0x29b2583c0b11731) (w 0x2c40f54a6d8162 0x2cd60588e3083d7 0x2bfa59bc0b11cb9 0x2c46904aff8162)) (q (w 0x78e05881e2968b 0x34ba071c0b101c5 0x2c45644b478162 0x2d860588f869593) (w 0x3dd25b2c0b11edd 0x2c46324b758162 0xa8605882a09733 0x301a058c0b10531))) (q (q (w 0x272214cc4711bbe 0xe7a4e4ca1106d2 0x207451b8a5d194a 0x2e9c68888a30caa) (w 0xda44f988e713b6 0x1ae410889c902a2 0x5444a948a38d66 0x1802451c8a312b6)) (q (w 0x2502297c6cd0a5e 0x288a4e4cc6b1a56 0x28725d0ca190dae 0x27425eaca150dae) (w 0x3322600c9cd0dae 0x19a46644c098b46 0x25bc3808ae298a3 0xcac3be4ae39422)))))) (q (q (q (q (q (w 0x10f416b844303ba 0x154c61f8be51bea 0x2f1c08c86b70422 0x339451e881f0ffa) (w 0x1b5c5054c5b8d72 0xd946884c65941e 0x284c3ab8a1098df 0x324e0a68a2098e3)) (q (w 0x18bc6498757143d 0x324e0a68c71162a 0x284c6d488a31395 0x326e389814d162a) (w 0x326c317862917a9 0x275c19d4c939926 0x289c65f8b4b0422 0xcee0a686b912ba))) (q (q (w 0x274a64dc0fb07c9 0xcec3ab875b1146 0x154c6818c930a3e 0x1adc3598c930232) (w 0x228e36b8a1a8677 0x35a649cb170675 0xac462d40d7829a 0x1d6c3ab89d31406)) (q (w 0x324c638833b01ae 0x54450940d7829a 0x53606b814d1926 0x313a451c8a31449) (w 0x31943158a0d0bc6 0x53406b8c9302a2 0x1b6c505414d8676 0x544649833b9342)))) (q (q (q (w 0x2d5c06bc0d7029a 0x2f5406b8cee829b 0x18d44ae40d7829a 0x9243298dd0829b) (w 0x189c2f18b9b16e2 0x1b3a627c6b30d72 0xa8c55f4c5b8e1a 0x11dc33686028547)) (q (w 0x324e2f386ce98cb 0x2c862d186691641 0x7400f801510bd 0x7400f845e994b) (w 0x11f423b8cfb8986 0x340e00a827a88ef 0x211a690c45f0bfd 0x2dd65ba801d002a))) (q (q (w 0x7c4324d298cde 0x1caa695c015003a 0x34c1134d2f8b42 0x36860e481cd03ca) (w 0x7ae0f580591e31 0x1c862d085a90e41 0x247c6f2c6d3122d 0x1b444cf4de781ae)) (q (w 0x156c6f348a39146 0x3524cfc8a31d3e 0x379e6f38dfd8ab6 0x379c50e86d11441) (w 0x156c74f499f933e 0x226610588989bcf 0x312270ac55b1d0d 0x2e429141f183e2))))) (q (q (q (q (w 0x229c3ff884d073a 0x320c2c48719115a 0x1ae448e8c4f122a 0x178c06b86b70d66) (w 0x35c48c40b99bce 0x1c5a05cc0b915e6 0x17143aa4aab9556 0x267c70c80b89893)) (q (w 0x267e10e818c8173 0x267a193c201064d 0x199c5ba407380e6 0x2e631480b8933f) (w 0x1b5e48b86d71235 0x1b5a5bac55b1c1d 0x2f5431780d715e6 0x327435640b98172))) (q (q (w 0x1c24385847681af 0x313e2d38eae8daf 0x26da64ec7011c2d 0x199c59a49b79e62) (w 0x38c62cf84769c2f 0x5400e801f108d 0xfd41ad843a9c9b 0x397600e88809cab)) (q (w 0x37aa6bac1311ae9 0x1b4c50c4e858062 0x86c05e4e97944e 0x1c346f84ea38446) (w 0xa7c5a282d49d5f 0x27f626189fc968b 0x194c3358d690d61 0x1c24385801e8d63)))) (q (q (q (w 0x5400f8e5c9d8b 0x3b5608f8e469cbb 0x388e05c8e231325 0x3b7e42186d310c9) (w 0x3c1609781431a89 0x333c1d4813d1dbd 0x1b4c49b4f279c46 0x6c1514f2b927e)) (q (w 0x19f633e8a128547 0x2aba739c7031ce5 0x154c2c48a610e6e 0x370a39bc2110d66) (w 0x43419341d783ae 0x346c2df8c52864f 0x4843b287690f1e 0xe741d280ed0712))) (q (q (w 0x22b43ff88a1153a 0x370e37685890e32 0x358268ec35d1a39 0x3b607683890242) (w 0x34526b0c50b1da9 0x3312542cd5b150a 0x2b7c5c74f3f8cf6 0x353c4a94f459ae2)) (q (w 0x1c1c3944f4f92aa 0x3d7610085d49eb3 0xc9a648cc9114c9 0x2e3c532843b04aa) (w 0x286468a89be864f 0xa9e153839c9ecf 0x3a0a2cac4f10b29 0x3dae2ca8f698b76))))))) (q (q (q (q (q (q (w 0x1f527b7c3fd1c05 0x3cc415347d59066 0x7ec103876e9067 0x81e1b38d1a83f7) (w 0x31ce2c5811f18e5 0xea409381371a89 0x248a7b8c0570e0e 0x10ec21e835d0416)) (q (w 0x3dd61ae84429ee7 0xefe50c83bf1421 0x3dde132827910f1 0xf341f183450551) (w 0x3df62d081c89ef7 0x3dfe1e6824107c5 0x10841e5834507c5 0x3dee7bf8f7a8797))) (q (q (w 0x194210ac0cd0429 0xd1478f4f7f85ea 0x29ba1a2c3e3078a 0x207454e8a371702) (w 0x3e0e1ae843b1036 0x321e51b8a41190d 0x47c73186bf1bad 0x1aec399860e9f0b)) (q (w 0x1a243428b628e67 0x1bdc4d846858e7a 0x118c44e49b18dea 0x3e1e08183aa913b) (w 0x3e2612e826d1119 0x144e28980e90a8d 0x2e3a7c5c5b91aa5 0x96c1ab8f6f1922)))) (q (q (q (w 0x345445d8a450ffe 0x2044193843c9923 0xc9e1c38a450ffe 0x271434485bf0edd) (w 0xe9401786bf1702 0x1efc51b81b3073e 0x206c40e80bf153a 0x108c210843d017a)) (q (w 0x1cb2211c20b07d6 0x26b2344c5a715f6 0x35544b84f6f94ca 0x3e3e2c88f5a9f1b) (w 0x7ec21e82070885 0xe2c4d741fb86ae 0x7ee0fd82079066 0x29144f988e713b6))) (q (q (w 0xfcc19348338ffe 0x25f468a898a864f 0x9445928cca935f 0x29143ff81fa9f23) (w 0x3e4e2bb851c83f7 0x3e5611e86cf07ce 0x30227cbc1dd0a89 0x15c6a24c098b3a)) (q (w 0x2f27ccc7070542 0x2dcc1a2842100e6 0x3e6e02b870700e7 0x3e647cec62f12e5) (w 0x40c09881251f22 0xd141f586e51f36 0x18bc4c64f9b8e0e 0x3e6e3728f9b1f3f))))) (q (q (q (q (w 0x157c65ec3691979 0x162c21183449f43 0x27dc47589df023e 0x15c38389371416) (w 0x3b5431789388847 0x3e8e2dd854d0a16 0x374c28284cb1361 0x22ec35586af1722)) (q (w 0x19fc1b48833111e 0x239c4ed89f3126a 0x3e7c31084231f46 0x108e3728fa11f36) (w 0x52c1e48c170315 0x1f64544821d0e86 0xfac2108889017a 0x24ec02b8b73068a))) (q (q (w 0x16ec2af8ed50e0e 0x32442a6850b06d2 0x27fc4c78a0f142e 0x188421188f313ce) (w 0x156c37286290dca 0x108631789568317 0x30f42ad818b0dca 0x1de445c418b8ab6)) (q (w 0x1abc2828d1a8847 0x28dc3e28b91040e 0x206c40e8821153a 0x1a22419c20b0886) (w 0x4d40394689826a 0x24e2039c0570e0e 0x27ec47789e31066 0x20ce50e867f06d2)))) (q (q (q (w 0x2a7451b8b810739 0x222621e881b103a 0x188450a80731065 0x285a039caf30c5e) (w 0x29146b84833997a 0x34144d8c8bb111f 0x1cc2af83f31066 0x20ce7cf8af280e7)) (q (w 0x2bcc2ad862900e6 0x17a47bf40738316 0x10862108af28bd3 0x62c52d875f00e6) (w 0x156c66186e480e7 0x296a039c0730317 0x8fc7ca4c178ebe 0x3dc4383801b074e))) (q (q (w 0xda41058a90847f 0xfcc50b8937038e 0x153454f41c792aa 0x2a441b489529523) (w 0x21bc49c820b087e 0x6a445d88b9148a 0x18a431781c70b76 0x8fc2af86f907e6)) (q (w 0x156c0398e750dca 0x1cc3728c051986 0x156c371875f0ab6 0x71e09a8c3280e7) (w 0x8fe23886330935 0x1ca27bc4f70a89 0x34fa039c55b15ee 0x21d454e860f0d76)))))) (q (q (q (q (q (w 0x11d413b8d749867 0x35d65c68d909923 0x1cc5fdc55b17f5 0xac40a686e480e7) (w 0x3c7e1778f1e9b23 0x1e3a6ffc47d1bfd 0x53457947978f2e 0x3ddc1d64f718562)) (q (w 0xfe41f989949eef 0x3e5613c887e9eff 0x3e6e13c82651079 0x3cb27cfc0ad0861) (w 0x3592796ca53153a 0x3e8e1dc83bb02b2 0x186a7d2c5f70e51 0x68c7be4e5b9cb6))) (q (q (w 0x79e0f384309efb 0x361e3768d871c01 0x8562ea82150ba5 0xe741d2821301d9) (w 0x3b652287ff1eea 0xeda7cac2651f29 0x27c27d3c04f00a2 0x47c52349f18402)) (q (w 0x33461058cd09f53 0x3cc27d5ca691c8d 0x47c60d85250a1e 0x4dc11e88789837) (w 0xea41d383e3024e 0x3242ed4fad8e0e 0x32460368c909f5f 0x2aea5dcc2811771)))) (q (q (q (w 0xcdc1dc4abb8262 0x3da45dc87409f63 0x294c42a8a9d1186 0x217a5dcc54d0b76) (w 0x126a7d9c26504f2 0x10f27dac4db008e 0x342445c11f1116 0x16ec548405f80be)) (q (w 0x2a461308b3a81a3 0x1c8413b8097176d 0x1cfc19388ba9677 0x3a2429143278df2) (w 0x1d044598a410c5e 0x179417a86510cee 0x268c2bd87210a16 0xc9c2af87070e5a))) (q (q (w 0x23447c189610cd6 0x3e52193c99d1332 0x194609983af199e 0xc9e328832712f5) (w 0x314c4598a5d18fd 0xc9e19389a90b12 0x314e2bd8f391ea1 0x3a265208ef5190d)) (q (w 0x22cc7b48d3f0909 0x20e44178e8910ae 0x175410989f11cf2 0x142c1fd83fd1a66) (w 0x258459d8b0a9073 0x8ac126887f01da 0x4840ae87a30eca 0x29043a18525021a))))) (q (q (q (q (w 0x219c439886910aa 0x26744cc88d11072 0xfac3838df107fa 0x268c629850b1efe) (w 0x5c4328870712f6 0x311a076cf7f07d6 0x2714553815d8a1e 0x370c12682551e62)) (q (w 0x84c4268d1b0f1e 0x234438c8aaf114e 0xfec1fe899d1332 0x19464d485890dda) (w 0x3b43288e7512f5 0x3b42076c073064e 0xc9e09885d503f2 0x3b603980ed1349))) (q (q (w 0x1cc076854d1345 0x20fc1758b7e81db 0x19ec3f586518fc6 0x4841c489c50d06) (w 0x3e44673828d103a 0x268a41cc3691996 0x4246e14b3b8b76 0x29141ab87ff0ede)) (q (w 0x1bb42c48719115a 0x3b40398b3a8213 0x3b603989a1124e 0x19fc40288b50e81) (w 0x9dc5db801486af 0x2c2c2d085a9012e 0xd5c63e4b7f8e0e 0xfe47c1897286af)))) (q (q (q (w 0x199c0d18014976f 0x15ec3968abb0cde 0x13b2193c707064e 0x1b47d181850296) (w 0x28e20c2c0230262 0x1b3c64f851d0482 0x1c1c41b851d8162 0x7243928d069473)) (q (w 0x6c09281a104f6 0x80410981851472 0x2ee440d844103f2 0xd5c4ba8acb0bc6) (w 0x259c4b5897106d2 0xfe47c18385072e 0x1184705885e830b 0x68474a801c9473))) (q (q (w 0xd5c3178a389577 0x2dfc2d485a11576 0xfe40c282a11616 0x168455d41858e0e) (w 0x2b241e088650b52 0x153427c89711922 0x3e0c3838713030a 0x616039855b07f2)) (q (w 0x28bc22082131f45 0x21cc5298855148a 0x211c011832710ce 0xfe450a82a113c6) (w 0x1d02011c369070a 0x13d44fb8f691516 0x168400e432789e2 0x79c0e281c90132)))))))) (q (q (q (q (q (q (q (w 0x37c41f382f505de 0x79e38381250342 0xfe45db83270046 0x8c2a68a148047) (w 0x8e2ad8073030a 0x22dc405879f0451 0xfe433f87411176 0x3bc40708c60830b)) (q (w 0x2cbc24f85ff0e4a 0x2b2c098847500da 0x21c2036c6250bc6 0x341a114c7070a3a) (w 0x6c0d2827b1a2e 0x178c036822903ce 0x6144c7898d1cea 0x156c03980231cea))) (q (q (w 0x26c439f402381da 0x8c2af83f90df2 0x2dfc50a402381da 0x25c415081e710ca) (w 0xe1467385bb00e6 0x3c4006422987f2 0x3e9c5bc83d707aa 0x954529880d08ba)) (q (w 0x2c2433d881b049a 0xe146738d711e8a 0x22ec39e86f907f2 0x157c37c80f19826) (w 0x8c07683f90452 0x188c399809e8453 0x22d4403879f0516 0x39d44c54327900a)))) (q (q (q (w 0x8e11480230b76 0xa3444681e712dd 0x39d44c486770162 0x18641408ab48453) (w 0x178c312806d0452 0x283473a898907f2 0x1cc1b48357141e 0x39d44c483f90ab6)) (q (w 0x282a114c0ed0046 0x8a601182290b76 0x157c44788bb0735 0x1cfa011c0230452) (w 0x8a637c8947151a 0x27c1938a9b1465 0x31621cdc67f0c46 0x35449d40238046))) (q (q (w 0x8c076855b030a 0xe6c35f8bb281db 0x16ec49b4327864e 0x8e01180ed0737) (w 0xe241c58d631701 0xda42828e4f164e 0x7ec43988bb0bae 0x2664468820b023e)) (q (w 0x1102076c58b133a 0x7ee1b4867f1a46 0x3544d3445d8416 0x8f443f445d88ba) (w 0xf8c1d38127026e 0xfac7bf87070752 0x30f4076897b08ba 0x1a12076c0730ab6))))) (q (q (q (q (w 0x21d454e860d0d76 0x12ec40d85050a02 0xda42dd85bf0882 0x7b40d3445d8cfe) (w 0x268459d80ec834f 0x3102076c02300e6 0xe1472788890566 0x192159c3f90416)) (q (w 0x115c01588450f06 0x40c12485290592 0x14044c583a9074e 0x1a7435e86f70a0a) (w 0x3442eb84f50cf6 0x1f6443787410e7e 0x207c4118a9d1482 0xda4220881b103a))) (q (q (w 0x162c1fc820b02e2 0x3cb415f40d18566 0xfe40688cd11036 0xace1fc832681a3) (w 0x16ec3728629142d 0x8c07680d10566 0x143c0af40238ab6 0x96460f40d18a16)) (q (w 0x3b60af8001021a 0x34cc3048e790f39 0x344076854d1ed2 0x84c3b787a50f9a) (w 0xa44147843d0402 0x21bc5148ded0d1a 0x29143ff880b0f8e 0x1d0445d88b31172)))) (q (q (q (w 0x252c4a781710cfe 0x25141c283f9118a 0x3b6011895300e6 0xa3e2ea861f10e5) (w 0x3daa159c94507f2 0x110473e8b4d06da 0x17642828e00857f 0x208c54e886f0e82)) (q (w 0x25540ad82bf1036 0xfe4462894b1bda 0x22d469d8440857f 0x294c402886f1036) (w 0x161c2be82bf1012 0x3aa44a283f90566 0x8c076895300e6 0x1cfc37b8e008567))) (q (q (w 0x31b47b442bf8e82 0x22e452087c70a46 0x174c27f82bf1166 0x121224fc50b1a66) (w 0x215454e8f691d02 0x186c1928e9a8977 0x3da424085950c3a 0x34cc15f88b90f8e)) (q (w 0xa044aa84bb10ce 0x23144a5894f0d1a 0xc964ac862907f2 0x21bc45a8d33057d) (w 0x252c1928809100a 0x84c75483f9118a 0x254c07682b30402 0x3b60118073128a)))))) (q (q (q (q (q (w 0x24840768e751285 0x39e439e40ed8046 0x16ec4aa42b39c02 0x3b601180ed064b) (w 0x82c56386bd1f55 0xfe475484bb8b16 0x222c4a1832512a6 0x254c1fc80ed0416)) (q (w 0x8e0398023128a 0x19dc2408cd70e81 0x3b63148c9f0c36 0x22d47b48d1f0e81) (w 0x230c40488050f8e 0x142c2a680ed0502 0x178c4e740ed8c52 0x25241ab89d101da))) (q (q (w 0x312c4e689971396 0x25fa076c02300e6 0x8c49580ed1cea 0x202c3cf8a3281db) (w 0x2e4431188bb116e 0x18bc24f43258cfe 0x17540ad8209139e 0x22e43e3886f0e86)) (q (w 0x23644e189d11722 0x273406a854d0b16 0x3b46258073132e 0x3b601189cb0ab6) (w 0x30ca104c32706ad 0x306c3b743278cfe 0x1fd42e982150a0a 0x180a10ac8671092)))) (q (q (q (w 0x35a411c435788ea 0x273c3968b0b0ca6 0x221410a857b0afa 0x271c1458623064e) (w 0x16ec38388d91386 0x198c68342398a9a 0x18942f18e5b1976 0xf942bb8cc8893f)) (q (w 0x172c39686690d9e 0x150c42a82150af6 0x5c42f1849f0902 0x1c1c46c89c3138e) (w 0x25240398fad12fe 0x272c4e6850b0a9a 0x5c411c89d1139e 0x25fc4a484070812))) (q (q (w 0x265c20089ad1f5a 0x16ec07683eb00e6 0x30f401189cb139a 0xe446b240238ab6) (w 0x92459589a481db 0x8567c1888912c2 0x2a6211cc62f16e1 0x3e0422044f98bd6)) (q (w 0x118a28ec9250416 0x313c07181e708e6 0x82c49380e3838e 0x3e842dd88d303f6) (w 0x16ec105821483cf 0x19bc70b42159346 0x71c3448afb0a2e 0x854493890f026a))))) (q (q (q (q (w 0x3e0c4b081e7134e 0x268c2dd87130a3e 0x3234271867283cf 0x38c28b872d1ea2) (w 0x234c0e38c4f0b4e 0x194c46a42158e0e 0x16042c7872d107e 0x346c28285d70af6)) (q (w 0x26744cc88d1040e 0x28dc1058f7f0e0e 0x208c3e2886f06d2 0x82c5ef881d1042) (w 0xfac7bf8215124e 0x1cc4d185bb03ce 0x25ca0f3c0230ab6 0x130a10acce10b96))) (q (q (w 0x71c28b80e30cce 0x1c1c2d3872d09c6 0x339c10a40e3989e 0x145c39684e301c6) (w 0xfe40e38c4f0b4e 0x272210ac707070a 0x22244ba82491736 0x82c40d85bb1e5a)) (q (w 0x339c4918f7312e2 0xf9a239c38507f2 0x24ca0d3c3e3034e 0x25b417a872d0cde) (w 0x1c1c28b8519034e 0x160473982ae8b03 0x39a4094885a855f 0x160427c82af0a72)))) (q (q (q (w 0x24dc2dd81851276 0x1c942978e4c855f 0x34a2297c5170b46 0x2a84297872d1616) (w 0x145c28c81a705ea 0x17a450b452f8e0e 0x2e6c4f145819a56 0x16040ad8add13ce)) (q (w 0x175c37a86f70cee 0x1e8a2c0c73f0e82 0x16ec0af89df1b1e 0x19ac4cf45e98b7e) (w 0x16742d185e90b02 0x92429785390af6 0x291c1ce80e90206 0x22ec5298a371bda))) (q (q (w 0x144143828b10e6 0x3104609881b103a 0x11cc157820b1ab6 0xe141fc817119ce) (w 0x3c210ac2150e0e 0x8542af86f907f2 0x8c2ad807303ce 0x10c41a58c9e81e3)) (q (w 0x323432383e703da 0x138c0c28673131e 0x145c3968d17170a 0x313c2d380e30d9a) (w 0x30144bd8707038e 0x1da403e805e830b 0x175c2c78e01107e 0xa0c0ac815b15ba))))))) (q (w 0x1bd437b868306d2 0x6a43a083b90776 0x294c54e886f1702 0x206c41088230416) (w 0xfe40c2851d124a 0x23344c089850b76 0x17e602898b12f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,2150098839976533167854894152990724),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1134996176338190460),(17,76774611829799703144292470),(31,66498742336053757865033852),(32,1720444884563222575),(43,1499271),(47,190088477335019991532135999843051510615608588629344297),(50,1188963496839159812),(51,1188972292932182020),(54,76473081517830421574000773),(57,1144019870750548086),(60,756688309946753156),(61,1932121758463369233),(73,1053962173263708200),(77,842266049990860924),(79,1720444884832018494),(84,14942214005766452543494),(88,626469901719384949190965878941),(92,974901),(93,127007888580761),(94,95668115996806),(104,10256772556582583205911),(106,1892568),(107,911200947159412255368548057136),(113,42208120850655282192883888080406421657),(118,1582191373794627735529869023510532),(120,42208120791220558452598681388425060393),(121,15237393441090730926099),(125,10403119255),(132,11602063203516351893517640644956026186711219355652),(142,11400479697453019504660),(164,11437512780695071825939),(166,139653614125096),(168,68725181423641),(174,27808540860928552639561747),(175,10256777031044749778962),(176,10256777044239291965458),(180,86871620378770),(181,100065759912082),(182,100066162573463),(183,100066162565266),(197,12886155328),(201,9866139701226494640779349021149481066978768789510),(207,75566055071195379098968221),(210,120409074008211),(211,9224353924389289558162),(212,1720444884831887422),(227,9335025395928627650713),(233,96725650673923516201844767),(235,3501383072076922303766703468608220092350824471),(239,1441187619047604249),(241,797232802361991302),(245,869297544702009501),(248,17047142519),(250,1153061709118554330),(253,38387195225417763726368800),(259,119997251088368065889673222),(260,38387748668270721922146345),(262,1441187618107891729),(274,105563922071704),(276,38387748627738325544263718),(284,129757741859029),(287,8449581680389763965064),(290,959354691829006472),(301,1441221704109482016),(319,4686036004053637849136),(326,314470017836881974026100383785),(327,3468402265405987995680),(329,10847144907794660253730),(332,1062977070777991381),(334,90673421260580225223573545),(336,102815948365981),(337,127005875265688),(339,119997251088368065554128902),(340,1035923583082487970),(341,1035927981128999074),(342,84628054283725385901482004),(345,4259615215969683404606217514387188813565919238),(351,63473212956931658525613687957230845958),(354,129757741392035),(361,1044928033423917201),(363,21475368977),(391,2787889910604369205882404728529762579614146693),(392,71636086715060426458071173),(394,38386531012023421849829401),(396,4612172453920750567456),(402,4685936913316762279977),(403,124826276879687122061869094),(413,116560447332436),(418,9224407969235226517672),(426,17614096554156082120668578286408024070),(427,1062977070777532549),(446,314456417200018848218079264793),(447,797232803100295327),(448,70124781871093701105991844),(457,11585104749882549493786),(461,85770430570524),(475,1396149973036613654),(479,846827157019827342252173885462),(480,139104060407995),(481,12752183431),(485,1126002723462176918),(494,71333670855769177309012108),(521,869299743993495686),(528,11275542568),(529,3137877),(535,636371306413636790925481402537),(539,562166742868225056456674742646906604994566),(554,89070240825411),(556,572015433168289863),(558,1416257950665934521067539245898760393544957958),(559,887298196832829572),(560,109412279795844),(561,950348591616016516),(562,1022406185653944452),(565,178125984538628),(571,1053968221517553861),(573,1044961021390069893),(575,1026937276964839556),(577,21878194247),(578,21878325319),(579,1884359),(581,38386604889075007904489492),(582,1153060607123480733),(583,130869466992083986871910408),(584,1441187618846335024),(591,76776124638487670919970984),(599,14942340130748496445506),(600,139103590424745),(601,923326993851793540),(604,12961311711839042777250506621497425924),(605,3671430610697710896205195725226013),(606,986377388634980484),(607,1058434982672908420),(609,128657491853447),(612,1585318751787130912),(615,12544182333624451440660),(618,119697676230361338299924546),(621,70126110225840184721735812),(627,51989713908682455394680964),(628,90678180443985650374705164),(630,93998668479505280939835414),(631,519972560543174244632670323232169739403270),(635,7748727257969557970344197315289110),(636,1139537713412137123),(637,8560266639634079228068),(638,1031445275444158612),(643,14027423888),(644,71334482607099957166186636),(649,103367511405016790553763859),(650,309079832180097112404193527695052926491999105427324946),(672,1044953874094915665),(683,8707908163812835139732),(687,1523770),(691,1053962173800874068),(692,130568489947322884614144026),(694,26296534919090384597655577),(700,1585318751786639369),(714,3763455571901072670726),(727,138553297895580),(729,140200685936793),(736,12913288357382577635358),(738,14967062686),(741,139103993372892),(742,1144052859186708649),(752,25502392427),(758,125908847075476),(759,1053968771944571042),(764,9482657895311513690246),(774,3991994022093162792976291258330381132134219782),(796,27204004024520708905459735),(801,1044941227764777105),(805,10330559522983360274454),(808,36175510780014305790634295596710496401726823014434),(830,139652204781652),(836,9335115469570643828889),(839,103367511405016791560798230),(840,139654017663206),(841,131407344877742),(842,139654017663150),(843,2398315447853504561184),(845,1891581670873292885),(847,23576599340355015929888777),(848,96768365985945),(850,1144042962843959422),(851,1582216129874555527191914881269764),(856,911200342216918628434147147817),(867,99517413433477),(875,1148555909058437317),(879,15638249574),(884,17181638825),(895,120897231099483473150951482),(909,284375701607084907073009647046406994147816392953593862),(912,9335106465118087782454),(923,4686036010102294061081),(928,1720444884026638398),(929,103367511432038939215175702),(931,63140865323836744350787136037151031302),(933,1720444884563222559),(937,292180448849484047757051346952),(940,140204713017537),(944,163421384845592134983488684036),(945,14352044320389790793794),(946,14499438098204019703812),(947,1825580282690812405835944039596036),(948,14647012050793696116740),(949,14794586003383372529668),(950,14794766178158820032578),(951,14610172612439680614406),(952,15089733908562725355524),(953,15089787958356128956422),(954,292182262422707962825824403526),(955,3481897),(956,3514709),(957,3547417),(958,23575750763100529028571140),(960,3252489),(963,3219725),(965,3350797),(966,14351918195407746891782),(967,14462598659850004201478),(968,1932066781808173068),(969,14794640053176776130566),(970,1044962122310475815),(971,2535563671855190598990178214346758),(972,138546988941407),(973,126035018195834416413818922),(974,15385134061506068627506),(976,3252501),(978,3252503),(979,1744480360882367976155257424183302),(980,10293760625823426658370),(983,3449113),(984,2398342471100066373652),(985,3121433),(986,12986922207441122992153),(987,3219739),(990,3350811),(991,3416349),(992,3547421),(993,75565907362117204925710482),(994,3481969),(995,3514711),(996,38387896242223311598559273),(997,139105000063169),(998,3252517),(999,3186983),(1001,1720444884832141391),(1002,2679079),(1004,3449129),(1005,208915598884909),(1007,3547433),(1008,3219755),(1010,9445872497403776942124),(1013,3416365),(1015,3481901),(1016,3547437),(1017,3416379),(1019,11400484171913575448596),(1020,4686035995256739479588),(1023,3547445),(1024,2393542229418190853983397860261896),(1029,3547447),(1030,3383611),(1031,3219781),(1032,3547451),(1035,2555776747748960717202868393869318),(1036,4685936913316963663897),(1042,1035928530884796566),(1043,14499618272979467206722),(1045,3252551),(1046,3252549),(1049,12080848948),(1050,9445602261084298018950),(1051,774708206148550700),(1052,1416219835883415753925913422964301362488483846),(1053,32039854998548796428886020),(1054,756693807639068712),(1055,14610298737421724516418),(1056,89464347790447414392070149),(1057,1144003375592931454),(1058,15053020595190753755202),(1059,125355198398596),(1061,2793753),(1062,3449173),(1064,37782916756040584928665625),(1066,3383639),(1068,28413151353713248679755801),(1069,729668911339962396),(1071,1035916984536039526),(1074,89070240825430),(1078,1535779156154581024),(1079,3514721),(1080,810737003167514676),(1082,3383655),(1083,3449191),(1084,864780198695960640),(1088,729666712316706840),(1089,126456052408487),(1092,38386863053418397889232928),(1094,954852191243370580),(1096,37783433399989785114329138),(1097,12617996332616766644249),(1098,137451504148639),(1099,8560262136582059917444),(1100,4685765761137155219476),(1101,15369314457),(1102,66498779121444518171295876),(1103,10330573020586223763473),(1105,17047535735),(1106,65894279507321682803384404),(1111,3137845),(1112,38386604889073358637252633),(1121,11437512784544503603238),(1125,11437512784544503603222),(1131,562998337637621785),(1135,17114833065),(1136,106115422937111),(1138,1387137825308483604),(1140,1892565),(1161,15301861495),(1172,1072082673599152034199323746312),(1175,140200686084250),(1187,1396185707433091110),(1190,62870636635070970534658181),(1192,1157531219388539030),(1201,3456776132010745004018079223040450416768843780),(1204,140200686084266),(1217,140200283398314),(1219,15638257704),(1229,8707655931444424056965),(1239,14094150240809358204980),(1242,76776124642992372139655366),(1243,869818908088816824021142967411176926896848902),(1244,226503757905945),(1250,14647012061241271173124),(1252,1026915284315185189),(1259,25692071982258723265708057),(1260,137454725931218),(1262,462798642244627893245213352627501243875332),(1264,8043699254927503499411),(1266,1026937273473998869),(1268,869299193298362528),(1270,7010587004059828691102),(1272,15089787968802563301382),(1274,208915598516253),(1276,1139532215517954076),(1278,619040749846836848183785922722),(1280,138550679928951),(1282,105565331054656),(1284,75564763632451740893315206),(1300,175926223028269),(1301,1031445275444158674),(1302,1585315452513681437),(1303,103374594954741094686318623),(1304,421996660355358394052522362193109764456468),(1306,12148121769),(1307,3416373),(1309,208915598770235),(1310,3449141),(1311,2150158270771006118228631549427716),(1312,3416405),(1313,2793793),(1314,3547457),(1315,169328482099220),(1316,1044961021926867092),(1317,93699572817957471140593689),(1318,1744450650320982405170890815881220),(1319,1053968771944571045),(1320,1026915284316102803),(1321,3383607),(1322,2629943),(1323,1441187617906696217),(1324,137454121869459),(1325,17181614233),(1326,3416445),(1327,3121473),(1328,4612235504315533869081),(1329,209461327675424),(1330,169328750534676),(1331,3121461),(1332,1482773),(1333,1908838),(1334,869295345074593936),(1335,1387137825644060713),(1336,12987070829527897997341),(1337,8707655931444088512657),(1338,886458763938104537794700689430),(1339,117110136406173),(1340,15237560108916392214578),(1341,1711436586065502237),(1342,990910679572750483),(1343,208915598639149),(1344,9224214298506116071558),(1345,980554899980744526055151501318),(1346,4685864843628096479261),(1347,137454121869525),(1348,3449175),(1349,3137879),(1351,1139548160517644445),(1352,8707705475438841536675),(1353,1441187617638162457),(1354,12987079835627641561120),(1355,27404360062709763976092039114932252269254893764612),(1356,139103389237435),(1358,3383679),(1359,12986931214640713572381),(1361,52178243294709244506054344116218904602),(1362,14295670931),(1363,65305221540006800557070358328972984324),(1364,38387896264763852340985897),(1365,4612235518062315241520),(1366,100616119697552),(1367,4612235509265148346400),(1368,1148522920890466438),(1369,1445706063827042336),(1371,4612172457769041264672),(1372,17181761765),(1373,75565907425167600715538579),(1374,1126024166288031907),(1375,100616455258258),(1376,2150158270771006118235229424582662),(1377,7464194160628172102771762962612230),(1378,2109625633168246083508376011325476),(1379,314473646569839826358074064928),(1381,140752992379096),(1382,4685968426419525935152),(1383,17181253785),(1384,1157524068602740788),(1385,17181745368),(1386,959351393092796563),(1387,567045152502920110435027959940),(1388,954858789118541908),(1389,139103791751321),(1390,32039854998548797636984838),(1391,2629941),(1392,1876184),(1393,77380661326254730275094572),(1394,12147957907),(1395,208915598639181),(1396,2531629),(1397,1900633),(1398,869299743725060230),(1399,1876121),(1400,12544177830023884120084),(1401,1900697),(1402,990912329042010260),(1403,1769641),(1404,1384601),(1405,1130524467246309524),(1406,12148088995),(1407,9334921796641772249222),(1408,3121453),(1409,869292046472691846),(1410,175926223028265),(1411,8560320691625230835845),(1413,1139548160047939757),(1414,6494033130150792765585),(1415,12215083159),(1416,1044961022799683748),(1417,16980443329),(1418,1900757),(1419,1745065),(1420,37783433354926297895436300),(1421,1878069769794691092),(1422,208915598639163),(1423,25502392397),(1424,9445881522747860492493),(1425,1153060609606656197),(1426,176475173322772),(1427,2398315446753187594260),(1428,12148121763),(1429,1139537714687090852),(1430,99517413482644),(1431,1062977070912282820),(1432,16980312257),(1433,421969742677092898114105378711087295365124),(1434,137454658732236),(1435,70730204146705234585125013),(1436,65288709563166571759812744),(1438,140204712984792),(1439,26599504347338682325344261),(1440,106115422937238),(1441,12987070826229162180640),(1442,574474000815766656490729963654),(1443,842268249014116476),(1444,1585317101982449691),(1445,16980598910),(1447,1022438076189417620),(1448,6085460710890110692861538700902412),(1449,1396170314471628838),(1450,140200283398294),(1451,2097383),(1452,415961757322706005379592093700),(1453,17181114392),(1454,229256563753005),(1455,65288709635229113935610001),(1456,8449590665596907053196),(1457,314468810017930061360973086726),(1458,1067479020399337635),(1459,125906229469332),(1460,140204713132252),(1461,1126002723462176941),(1462,11585104753182225391642),(1463,1062977070777532579),(1464,1062977070778040533),(1465,1126002723462045853),(1466,17114833049),(1467,208915598639155),(1468,1396185707433091094),(1469,1535796200598241372),(1470,37782326356633139330547744),(1471,9335083928427649278085),(1472,1720444882952634419),(1473,11585127269531094761514),(1474,1144051760346538171),(1475,837765198806908986),(1476,208915733127276),(1477,1657384043480096785),(1478,1441187618846269481),(1479,169328750534692),(1480,1720444883556819006),(1481,1076457628526428294),(1482,3121463),(1483,1441221704109449264),(1484,869292046204256390),(1485,127008962683044),(1486,14093884494345342271571),(1487,121506639339669),(1488,138553901154423),(1489,1126006022265561242),(1490,1387155418031357977),(1491,4612235516959917473817),(1492,7010605014608906477714),(1493,1053962173263855674),(1494,1396180759362289671),(1495,4612172442925231693872),(1496,562985691509088301),(1497,11437445230550093021225),(1498,1387141124380270633),(1501,2629913),(1502,1265547233580154912),(1503,217897094246408121622296969236),(1504,472919693773339706811528429588),(1505,453136228046882905062916694036),(1506,1044961022799282309),(1507,3514649),(1508,119859250946199),(1509,11437512782895236112425),(1510,8707786537483153735837),(1511,104465886945443),(1512,102761941677051505598177305),(1513,1531270608053313561),(1514,15436906615),(1515,14496759832),(1516,175926222913565),(1517,129757741858980),(1518,17181745321),(1520,175926222888992),(1521,2097305),(1522,10330559522981481201684),(1523,10921224649951651635236),(1524,2810137),(1525,1441187619047448601),(1526,125906229502100),(1527,15369412777),(1528,15503646889),(1529,139105067114701),(1530,12544348967910376906777),(1531,127006345191593),(1532,17047560318),(1533,17046904958),(1534,8707786535833684967581),(1535,17181761752),(1536,126456723071040),(1537,14295670941),(1538,14295670937),(1539,125908847075538),(1540,9335106465120168443968),(1541,1031448572636504228),(1542,11437373172956055093273),(1543,100616656674968),(1544,27808540838399007952896008),(1545,130870573697653067947089961),(1546,139653614477438),(1547,1144052858112966809),(1548,37782178872765186853543961),(1550,33249444896445932046254112),(1551,1387138925356941332),(1552,1582191373794443236556237485244420),(1553,169328482099236),(1554,12544339963460102823956),(1555,26296534919090384597680153),(1556,12544348968460132958228),(1557,108864805871769),(1558,983017480915911186971438923780),(1559,1058452027855003802),(1560,37783433282890696774795284),(1562,11437512780696078565398),(1563,26598323611591230288461832),(1564,2535571098588731946571302363709446),(1565,26598766324441800062976008),(1566,139654889930944),(1567,3136239255646816641032),(1568,35665710034614559919357984),(1569,208915733127197),(1570,208915598368797),(1571,27808540860944495759736852),(1572,9408965508355228942494),(1573,105561639870528),(1574,114362364010649),(1575,9335025395927688126617),(1576,76473302901284455145013312),(1578,12618104421207048380486),(1579,1044931881915957393),(1581,140202900865211),(1582,8707908163813707686021),(1583,131403183644834),(1585,15385147558010628513860),(1586,8560320691627646886052),(1587,1387138925357015081),(1588,130857454854279),(1589,1026913077574344741),(1591,175926222888985),(1592,1157541660923494484),(1593,12544182334724164198429),(1594,12544673261168878067794),(1595,7969817686545936883848),(1596,121510733267131),(1597,2398342471100536193044),(1599,208915733127260),(1600,129205368479917),(1601,14228324441),(1602,995408229403304106),(1603,15384998937023700443156),(1604,1153061707172241598),(1605,137453047685283),(1606,130307900031163),(1607,1126004372998037667),(1608,1031419432960991365),(1609,137454323122339),(1610,954846687443263509),(1611,169882935984220),(1612,119997251088368065889599494),(1613,1126004372997865623),(1614,140204713033918),(1615,130857387704486),(1616,9372085537603895795838),(1617,114860497212360430954651668),(1618,1053968771273293926),(1619,1585318751786762257),(1620,119688342114785452127027206),(1621,1531272257522393108),(1622,1139541012483833908),(1623,26598766346968594762637317),(1624,13577290084189959725097),(1625,93998336303003415255498774),(1626,15385147566806989709348),(1627,131407546204334),(1628,16913342588),(1629,9371999959316109738182),(1630,572013781887442985),(1631,141304223744064),(1632,2398315445104255639572),(1633,15637938240),(1634,15053020596840490975298),(1635,175926223028249),(1636,1053962173263904832),(1637,1441187619047579689),(1638,2251510887994791519974630409420804),(1639,12147990675),(1641,86871620378773),(1642,815240603533082710),(1644,208915598630941),(1645,2398355981899552464916),(1646,3136239260594954739737),(1647,1482789),(1649,855784545655709849),(1650,1387155418031472665),(1651,2398355981899552628777),(1652,314473646274691918979631038534),(1653,1053962173263806516),(1654,139102985896000),(1655,2097381),(1656,12544200349672429264915),(1657,176475173437476),(1658,864790644794064940),(1659,15369412781),(1660,1062977070778040453),(1661,1053962173263945860),(1662,572013781484757033),(1663,1878047779360841753),(1664,954852741670437013),(1665,579421832369809290518511001762),(1666,1720444882482872379),(1667,129757876101284),(1668,1445702215133274137),(1669,1932095923363184672),(1670,100616455258261),(1671,12544821854117587820569),(1672,175926222913561),(1673,175926222856217),(1674,1720444882482896955),(1675,9335119980317432512564),(1676,15638102100),(1677,119688341966159519812812806),(1678,2398315445104255696916),(1680,574473397570256385799292502148),(1682,56497625724535842859483891440925409293),(1683,31060032041904160473561125012703293039438213578768),(1685,128657491853398),(1686,17181605972),(1687,1153060609606770845),(1688,129757876101325),(1689,1585318751787196493),(1690,63140865294122556224637279633997430790),(1691,1531273906991308820),(1692,71335183677956398759051412),(1694,193519952715808),(1695,1720444884832018526),(1696,7822230224806176006290),(1697,1387155418434150425),(1698,1125988977083465860),(1699,12544182333624384331796),(1700,12282150975),(1701,419240837358325359305714266051415610802180),(1702,9297974256502463242364),(1703,69827377684565),(1704,1261056276323049479),(1705,12986931216290182504480),(1706,11806488200064876781609),(1707,119997251088368065554096134),(1708,815240603533221912),(1709,175926223028253),(1710,6004182572265815237814016784334889),(1711,84628054292737532555853841),(1712,28413003779760659674603549),(1714,1582191373794258791636246970105860),(1715,7951650389209364966346817454342150),(1716,105564659392553),(1717,9335119974267568365620),(1718,12752183319),(1719,118780983572712237614776365),(1721,1135035763589218428),(1722,3568225410830828503389053222119651370225238022),(1723,1031449119036588164),(1724,89464347821974261319671843),(1725,540417582215828345356596821566431277760518),(1726,104465886912675),(1727,19647221523255592023654417),(1728,68912682833143240375648272),(1729,1531274456747122755),(1730,193520221225039),(1731,63140905975321728558710826870551740422),(1732,10330573028283207852040),(1733,1441187617638129681),(1734,115457101795695841518247991),(1736,139652473626750),(1737,1711436583582261277),(1738,815240603533221972),(1739,93696104699460626004828182),(1740,84628054184642345204613125),(1741,90671207561213339947524108),(1742,8486317514509389709340),(1743,562999987106652228),(1744,66498004335678723170951316),(1745,12544348966810663723028),(1746,128105185067060),(1747,16980123801),(1748,17114661057),(1749,572004985391734809),(1750,871613163358842760323907887129),(1751,4612068860133802057753),(1752,1585335794015608849),(1753,12544200349122673451028),(1754,99516809453715),(1755,55012803243485373355442204),(1756,6678496062888065990684),(1757,1031423831543480348),(1758,628927946231091354923011055641),(1759,1144013822497103998),(1760,4612235514761900826665),(1761,1416267480897992174501665117792486414551744518),(1762,12581075788782494711816),(1763,70126220951332925597876386),(1764,169882935853115),(1765,562996686625349657),(1766,49187115371871671283789461341098680328),(1767,68626101373420936270873794360755544146),(1768,4612235516959112183844),(1769,1720444884832075863),(1770,954862637341638700),(1771,563017029469773844),(1772,2892057),(1773,572025879065370665),(1774,208915598762029),(1775,1062977070777917636),(1776,8560320693277451124884),(1777,14499438109751106387972),(1778,83571407511576),(1779,15504023705),(1780,4685864843628096200726),(1781,25942680003083386629978382538154258800297690316804),(1782,11437553318590417379350),(1783,128654404575399),(1784,1126004372997906579),(1785,623997344674162589130818617468),(1786,217903139613398485610763853829),(1787,1153061709118038183),(1788,25692072022796068251238425),(1789,176480005865580),(1790,1892505),(1791,8449568168491303059590),(1792,314470320990737138909272211462),(1793,175926223028255),(1794,175926222970911),(1795,1031443076219551892),(1796,117112082825364),(1798,8671001134076987064454),(1799,17114833112),(1800,2097365),(1801,120960574849172),(1802,15503532185),(1804,17114833128),(1805,8707908163813372436644),(1806,125908847124693),(1807,10330568524683446263828),(1808,140204712935634),(1809,17047126135),(1810,2393557092557860895820887300947988),(1811,11400637341584805478450),(1812,309511609325692414002767011862),(1813,1878047777414856729),(1814,126035128867282862048190484),(1815,2810165),(1816,8634107672321068671133),(1817,292182262422707962826025648148),(1818,9335115478367811109028),(1819,17114529985),(1820,2393542227302386202213211216969736),(1821,140754468831467),(1822,262472003526792244405626601478),(1823,824249452458082450),(1824,140202028310681),(1825,16980287681),(1826,102763306745121806009704468),(1827,28413003770751811152224276),(1828,17181761749),(1829,140754468692181),(1830,128658163056844),(1831,3136239255646816829469),(1832,17181745305),(1833,22972136520616394549673988),(1834,175926222970927),(1835,391859900516835353),(1836,2097321),(1837,70126220951332925597876389),(1838,1053962173263577112),(1839,103370499912668569821437974),(1840,572013781887410217),(1841,391859900382593053),(1842,767592343199765657278839406633),(1843,103374594981762692249215001),(1844,990910679573217413),(1845,14093884494345342271579),(1846,9335038908376978964628),(1847,15369412771),(1848,28412966787180675398500377),(1850,12147990681),(1851,1950094376940470297),(1852,2576170576490284032236265043787782),(1853,63473212919788621643773821194632036358),(1855,138002401026172),(1857,103367511432038939215175750),(1858,212522434585259104270048712509895716488465103276056582),(1859,15503917225),(1861,4612172457769041207328),(1862,309521885453440587977176940564),(1863,229251731570724),(1864,176479871082532),(1865,175926222856209),(1866,1126029112009662618),(1867,139654889177207),(1868,11400650838089365364756),(1870,12987070829527897972761),(1871,15504023768),(1872,120960574963860),(1873,869290396399902854),(1874,53171269989667405922270528087676813318),(1875,15384998937023700680772),(1877,7969952812676565639318),(1878,15369699497),(1879,1148522371134759059),(1880,208915598770227),(1881,118780098020886115820675078),(1882,1582191373794627758048966672064521),(1883,12987070829527696670745),(1884,12987070829527696941081),(1885,1044943978355105801),(1886,234970917046957106232311787439121556788302328103043078),(1887,1384537),(1888,12544348968460132958276),(1889,4686035993059997753369),(1890,140204578537635),(1891,41874982124336504303813128047659827225),(1892,99517144965253),(1893,1022422130317680802),(1894,544758907139085341769740632196),(1895,1157541660788949056),(1897,4612068856834864480281),(1898,28413003770751811152420893),(1899,125357211877425),(1900,954868685662224433),(1901,1157519670690938924),(1902,9482491239581621387313),(1903,1144003375592931447),(1904,819754649325584412),(1905,99517144924293),(1906,139100973129882),(1907,8412530538214551748636),(1908,99517144072220),(1909,129207449059484),(1910,99517144998021),(1911,1148545461214216256),(1912,15906513040),(1913,9224227823599723192467),(1915,1044943970637488137),(1916,208915733127213),(1917,982944340424173133789904551940),(1918,127005875314838),(1919,1031438677166071941),(1920,619040749883653766340439982237),(1921,104465886781587),(1922,9224331403092080894086),(1923,8560081978854747472005),(1924,140200014897321),(1925,1153061709319815390),(1926,1026920231715643420),(1927,8117409651884117090444),(1928,38386641791581350365732884),(1929,104465886830744),(1930,102816619552937),(1931,1153060609606901989),(1932,106115422937254),(1933,31434026890058544154198052),(1934,10920936398134553395236),(1935,8486344542155944820903),(1936,980545228057575189967366504454),(1937,5152276789468475225108085965226110),(1938,66498742336049359281422377),(1939,139648849649783),(1940,8117553783565471350924),(1941,139648446685212),(1943,1135006623242363004),(1944,119988322805682997972582406),(1945,208915598770253),(1946,1026920779121958975),(1947,1144039661892018239),(1948,1126020316118081693),(1949,120409275457693),(1950,6899875013320668119180),(1951,123315119573637589679849538),(1952,10330573020586223779857),(1953,14093884496544902397999),(1955,12544348968460132843540),(1956,129205166956698),(1957,100067706118198),(1958,139104999932097),(1959,954855488503128104),(1961,314468810017930061361174618118),(1962,102762089264516544363667481),(1963,1139536614571860141),(1964,140754468831419),(1965,1878069770264682516),(1966,12986931216839938154527),(1967,208915598860396),(1968,140754468946125),(1969,17114833101),(1970,2398315446753187569689),(1971,14094447481683300024385),(1972,103367843581518657043996742),(1974,126459139391593),(1975,11364059142792415715348),(1976,139649319379070),(1978,1441187617906696224),(1979,8449473576403165397056),(1980,11437373172956055117849),(1981,75566350083974975632769174),(1982,9335038892430503157908),(1983,837769594772398143),(1984,810740296265924657),(1985,38386863053418397889306665),(1986,562997787881807901),(1987,12148047893),(1988,7822234731705210650708),(1989,12987079835077885730848),(1990,96720411821136126100856873),(1991,1878069767647240212),(1993,116562393784466),(1995,846786653651262990050518360095),(1996,76471457997162712774361220),(1997,8449424029661579591720),(1998,15637774380),(1999,9371810785588483047569),(2002,9445872513899606876325),(2003,170428463505415),(2004,1387155418165714973),(2007,12986922207437901668361),(2008,93696104951668803683893295),(2009,8486533697737938059366),(2010,70126110225840184721973384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ec5428e75124d 0x206c7c6407d9346 0x2ecc1148a530b76 0x1a220c2c38d0516) (w 0x29146aa895f1ad6 0x145c73a89af1176 0x285a0f3c55f038e 0x29146aa42159bfa)) (q (w 0x345454288bb1246 0x21920c2c185042a 0x2cb41d78aa504e6 0x216a114c98b0276) (w 0x2cb41d78aa504e6 0x8a454289250276 0x3dfc03e81e7030a 0x1cc078805f0abe))) (q (q (w 0x3a3a02fc0230ab6 0x28a42e5881d1392 0x1cb44a084e30126 0x313c4a2838501c6) (w 0x71c28b86cb0b4e 0x7e40c781c880fb 0x2914408825b07ae 0x157c37c8d151176)) (q (w 0xfe409a85a700fa 0x175a03ec945070a 0x2d6441f858f0a06 0x291c11680330ed2) (w 0x1bd437b83371846 0x6a43a0815902b6 0x2a7451b886f1bda 0x206c40e882314a6)))) (q (q (q (w 0x24841058d5b1882 0x23144a5894f00fa 0x1f62dd894507f2 0x255403e8c051285) (w 0x1cc02f80230ab6 0x8a02fc55b187a 0x3e6c1d5407d982e 0x11c44e740e38a32)) (q (w 0x179c4e740f18a76 0x4a409c88791532 0x616392853e82b3 0x2b2c31284710aae) (w 0x25244cb820913a2 0x8c2ad81c7939e 0x31420f3c07300be 0x27443128b2f0cc6))) (q (q (w 0x79c29989cf0412 0x145c02f8949132e 0x2dc20f3c0730046 0x2b4c238862f030a) (w 0x8264e781858d9a 0x18bc14c85410d61 0x273c3118327110a 0x8a64e884870516)) (q (w 0x1cb45c28241193d 0x14cc43c822907c6 0x26b410481390a62 0x156c0f383eb0802) (w 0x16ec4a48073132e 0x1b2c366805f139a 0x25fa0f3c0230a32 0x17c01181e7180a))))) (q (q (q (q (w 0x273419289d083cf 0x273c1248b9a8413 0x341445d87ff074a 0x4e443c84f9135a) (w 0x8240e381030252 0x71e4e68949132e 0x156c01181e701e1 0x10044d6815900be)) (q (w 0x156c01181e7038e 0x56602f8073132e 0x5644bf813b01e1 0x8c02f855b03ce) (w 0x17e5338a468047 0x3cf2011c02300f9 0x2bdc011407d86de 0x15346b040f18ab6))) (q (q (w 0x13cc3a041598b76 0x22bc68a41c789ea 0x4340ae41e7971e 0x8262df8f5c82bb) (w 0x17f2114c22d0525 0x1492120c5e50cc6 0xbfc044425b9f0e 0x6bc0d8811b099a)) (q (w 0x1e343dd87850336 0x2a0c06782a70f26 0x145c736411b8bb6 0x17943318c5c8363) (w 0x32c19484b8854f 0x32e21d843d1186 0x37ba157c28b1e39 0x2c41f1861905f2)))) (q (q (q (w 0x127c2f1806d08c2 0x37c431782af144a 0x28a41f583ed1382 0x25e412889d51356) (w 0x393c49f406d92ba 0x1ddc40f8a2100da 0xd7453787fb147a 0x26ac4ea838512f2)) (q (w 0x1242036c95d1696 0x2aec51e89c1103e 0x17f41248e0d1846 0x168435285e50c5e) (w 0x23f4585866b13f2 0x28845a583690356 0x393a058c9ab13aa 0x1b4058893f06d2))) (q (q (w 0x26ac4ea838512ba 0x1cc2ad8d911426 0x11c4627406d81e2 0x61470340b18ab2) (w 0x24fc1058b270206 0x15641288a210162 0x2b5a058c95d06d2 0x11c45b885570272)) (q (w 0x25e4510866b0c5e 0x15644ea88fd0162 0x1b6078806d1ee2 0xeba058c1371085) (w 0x210c09b818584f2 0x264c5728a211cde 0x3a92036c0f100da 0x3a406542af8cc2)))))) (q (q (q (q (q (w 0xaba065c0331196 0x1c6438f8ddd0de2 0xd7451e881f114e 0xabe1c2858914de) (w 0x198417fc3551d49 0x38142c4871f1bba 0xca644d895c864b 0x281c4f788fb055e)) (q (w 0x381461c8ea4855f 0xd564db8c12866f 0x32c2d583eb18f1 0x1ffc0fc8c231e46) (w 0x200c43488530bb6 0x13442658c630a46 0x24fc1508337098a 0x1bc46238103023e))) (q (q (w 0x1c7c4e086bd0dde 0x27bc47d8b1d0e32 0xe145098589140e 0x32e5138e0512f2) (w 0xca47028e9306a9 0x32c45687ff1846 0x57450389ef11f6 0x288415783850b12)) (q (w 0x26ac0368a271426 0x32e07889d500e6 0x20fc3018f310299 0x92437786f10ca6) (w 0x1c6438f846709a2 0x28dc52e8c631846 0x57450389ef11f6 0x2074065414d870a)))) (q (q (q (w 0x284c2c48a21029a 0x3c44d5806d144e 0x11d46bb40cb80e6 0x53631786030bfa) (w 0x284c065854d1435 0x2c41d440cb81e2 0x25e41a98a9115ca 0x27bc47d83250886)) (q (w 0x1c7c32986f1140e 0x162438c86f31382 0x29045348c288163 0x1c6435e80b1103a) (w 0x39d449f820b0b12 0xabe1058be08163 0x33dc4bc8e75127e 0x2c451088ad148a))) (q (q (w 0x289c50980cb1326 0x275403989ab00da 0x13fc62640b181e2 0x2c42a58c3c8197) (w 0x381417f40b180da 0x1b460b80b081e3 0x239c32588bc80db 0x2f4448640b1809e)) (q (w 0xbfe22d845713b6 0xc9637b85b90e7d 0x394a194c80f08d5 0xe241c58bd10056) (w 0x1a1c3c943378d8a 0x1bd439f873d0b7e 0xc942cd88610eda 0xd564e2839c864b))))) (q (q (q (q (w 0x5840aec38b02b9 0x18c12689dc88e7 0x2202248c0290232 0x2dfc2d485a11576) (w 0x1c1c3898b471616 0x12e657b8900893f 0x132e2d4866f0e59 0x39742638637107d)) (q (w 0x16a42d085db0a46 0x13e648689110af6 0x19ec34182eb0605 0x13e4396865306ca) (w 0xe244e2873d0fc6 0x21bc1ce86bf0d8a 0x2a743f58a371482 0x206c40e88230b72))) (q (q (w 0x22f4486843d1112 0x2b3227cc707079e 0x28dc1ce89c51952 0x140e1b28a29103a) (w 0x244427c82010426 0x13e609088bd121a 0x2204046800f1501 0x68c0d28f7d039a)) (q (w 0x1cb42e586691cba 0x17942fe408d8e0e 0x16841208e5c8a3b 0x18c404d808d0b52) (w 0x92412889011232 0x240c389810309f2 0x95c3b88f3e811b 0xe941c4838b159a)))) (q (q (q (w 0x24440468c87073e 0x28dc1b288bd121a 0x2364818a29103a 0x246c41c8e871201) (w 0x1afc5c0809f0b72 0x22f44868911073a 0x207451b881b153a 0x94425c42419452)) (q (w 0x240c046854b0482 0x56448b408d879e 0x1b4046824191fe 0x2a746828916811b) (w 0x2344848a291036 0x2462046c06d1206 0x127e036808d093e 0x16e433d84d31089))) (q (q (w 0x2e0439e85290ee2 0x1afc36283890716 0x6cc1d2839f005e 0x2a743df8a371482) (w 0x162c6ad881b103a 0x127c47f8c950416 0x1b445e890d1222 0x79e0f38916893f)) (q (w 0x32f43358d071235 0x12e612489011232 0x13e62d485a11cb9 0x18c42fe8e350bca) (w 0x92425c89190cd6 0x325444c41e783ce 0x12e40f388fe8973 0x234036849f1212))))))) (q (q (q (q (q (q (w 0x79e0b483c6811b 0x157c3838b731be2 0xfac1fc890707e6 0x1efc40e8be0893f) (w 0x82c297c58b035e 0x240c24f88ff192a 0x1c1c1f583e5031e 0x397224fc3f30abe)) (q (w 0x90438384cb0346 0xfac1f2849f1902 0x2341f9855f0e0e 0x16fc700408d80da) (w 0xd6c2e38c1c8483 0x19fc73d8741093f 0x18ac14f83808a63 0xacc24f82be8a83))) (q (q (w 0x14042ed449f9c02 0xdc52645578b0e 0xbfc0588be50b7e 0x6a439f8bd1174a) (w 0x2a7451b8a410f5e 0x1b141c283890716 0x206c40e881f0d7e 0x154c08c843d19b6)) (q (w 0x23403685818422 0x25845b981e68b1f 0xc542af87071be2 0x68c4fe41e78422) (w 0x132c1508c8107ca 0xfe40f384cb8e0e 0x84418a855f07d6 0x166e33d879a83cf)))) (q (q (q (w 0x2342c7806d03cd 0x175e1e3896083cf 0x5fa2f4c3c7124d 0x207c3d780b1066e) (w 0x339417f858718de 0x28dc5208c8703ce 0x8442a9811900da 0x132c2eb41e7811a)) (q (w 0x1eb46378be50296 0x157c08c81e7103a 0xfac0468211062a 0x20fa0f3c58f07f2) (w 0xb6401b89c50b36 0x24c41f18bd10ca6 0x1b0c362872d1182 0x15ec2c585870d7e))) (q (q (w 0x33945d282ff1a6e 0x46451b8a41190e 0x11ca01bc7070aa6 0x1e942f481590b16) (w 0x2f9469e8d1b0296 0x1eb443482d70162 0x1b40f38037103a 0xc542af85530232)) (q (w 0xfe41f5808d0422 0x12fa01bc58f07fa 0x35b40bc408d96fe 0x143428781988163) (w 0x944592843882b3 0x16e432841e786ba 0x339c7c18d570712 0x944146867b0d06))))) (q (q (q (q (w 0x3b644f989db11ce 0x31bc40e8a370fd6 0x140460e428d92de 0x1aec37b85150cbe) (w 0x283c33f809f1722 0x93c2a087690ed6 0x276c473839d0492 0x2a744b78ed913e6)) (q (w 0x2e042df8502862b 0x239c08283150732 0x2a7410889f313b6 0x31bc40e8a371036) (w 0x27c507431592de 0x336c14f83378d7e 0x84465783151786 0x31bc40d8a9d1db2))) (q (q (w 0x2b6405f8ebf12de 0x2dcc14689531e2a 0xf3c0368037122a 0xe14525428d8e0e) (w 0x2454637881b14a6 0xdc4b7828d1342 0x3414505428d80da 0x206c54e828d0abe)) (q (w 0xdc48a896f18de 0x3c4c1f2428d80da 0xe662af8707062b 0xfac1fc83f31342) (w 0xa3601b806d051a 0x2a7426483250ba9 0xc96411886f1036 0xc9222ec62308b9)))) (q (q (q (w 0x320c50585bb194e 0x1c4c663882310de 0x8444f989db11ce 0x6ac01b806d122a) (w 0x9245958a0c864b 0xfcc265855e88e7 0xa36146832507d6 0xe7c507867f1599)) (q (w 0x356c40e8a3717e2 0x291c4d04325926a 0x34744a983250a07 0x444108896f1db2) (w 0x24d46ad881d146e 0x7ee22e81fa864b 0x276c4738473141e 0xcdc1cf445d93e6))) (q (q (w 0x28dc40d8a9d17e2 0x140c49a8d5b103a 0xe94192845d12a6 0x8446ad881d146e) (w 0x2682192c9350222 0xc941f583f9062a 0x157a192c9150e0e 0xa3449a83250972)) (q (w 0x245a01bc03700da 0xc9648e828d9a9e 0xcde01b806d0b02 0x2462084c2550211) (w 0x4246e1445d97ba 0x291422e890105ae 0x24742c48c7f115a 0x1b4488890d117a)))))) (q (q (q (q (q (w 0x227c6a541098ebe 0x207c1268a370f5e 0x34445938caf103a 0x287a22ec21106d2) (w 0x280c22e895b17ba 0x5442a989eb11ee 0xfec08481190ebe 0x42601b833707fa)) (q (w 0x20fa19bc06102fd 0x174168445d8d0e 0x132423542d18502 0x240b085bb15e2) (w 0x1352239c55313ba 0x195451b8a5d1aae 0x12e66888ba7103a 0x13264a98bdd1419))) (q (q (w 0x276c47384b906d2 0x3cc225cc6ed13e6 0x28dc52e84d5185a 0x34445d3881d0caa) (w 0x12e4264836904aa 0x27cc4ed88e70ebe 0x1b448a8a110dda 0x5f201bc109006e)) (q (w 0x36cc4e641098af2 0x1cf4120873e84ab 0x12e60d489cc8483 0x172c3348f011991) (w 0x14564e785038e0e 0x19ac4b28d690611 0x1e2c3298d25139e 0x1bd44d68cc50782)))) (q (q (q (w 0x227c12086bd0df2 0x2f1c46c89c3138e 0x154c69b87fb0fde 0x9542c585870af6) (w 0x1ff43fa8a9d0ef2 0x1b44858119174a 0x1c1c58589ce8a83 0x1ff43bc82550af6)) (q (w 0x1b44858119174a 0x160668289cc8af3 0x1c4c04d8f150a29 0x265c72b89cc8a2b) (w 0x26b41e085790a2a 0x162c495857b0b02 0x1fd454e877904aa 0x242c08c8ba50ffa))) (q (q (w 0x14562a0894900da 0x1caa25cc6bf0971 0x14544e545418e0e 0x16846644515806e) (w 0xd1c1f245798b52 0x1c1c58583e70a06 0x198c3348cc90346 0xcf406f8382868f)) (q (w 0x33247928bfd179a 0x19ac2e58f570e0e 0x9444e789651616 0x140e12487130562) (w 0x163e318866b1c69 0x214c3ff84b919c9 0x46464388b304aa 0xd1c4e744b98aa6))))) (q (q (q (q (w 0x1c4c383809b0e5a 0x12e42c5892b0af6 0x2a742c0459b9292 0x166c4d68d430fea) (w 0x15ec2c5892b0a06 0x145448589cb0972 0x242a25cc06d006e 0x19a4396451584aa)) (q (w 0x15e41a3872c8b03 0x37c404d8879054e 0xa9e31887130e0e 0x14521a3cc4b0ba9) (w 0x4645d287fd0ef2 0xdc4e5806d1216 0x19a479c8cc88a2b 0x172c1f587070782))) (q (q (w 0x184239459b939e 0x30dc0bc882f0f4a 0x10140fc87730ede 0x3c941c384010806) (w 0x271c44f859b135a 0x1c4c2a9811911b2 0x162c495857b0972 0x21bc3bc8bc70a2a)) (q (w 0x242c4e58ba50ffa 0x273a239c06d006e 0x178c21742a7854e 0x34fc2e480b0885f) (w 0x18c45ee842f13a2 0x273c217c9ad0df2 0xa9c4d68401132e 0x2a745e384731292)))) (q (q (q (w 0x24ac5d287f50ffa 0x154c08c85150b16 0x1b401b89cb1216 0x232239c4b907d6) (w 0x273c4b285790542 0x23646d82510a06 0x37c404682a71291 0xd1a046c70707d6)) (q (w 0x8142c58c8710d2 0x154c08c808d1256 0x2f6a046c90b1396 0x19ac28185790bca) (w 0x273c124825112ca 0x1ff43bc8490854f 0x24ac7b78205186e 0x46446c89c7054e))) (q (q (w 0xe1c4e5890b0aa6 0x10bc12a42a7935a 0x1ff454e8bc70ef2 0x154c08c8d430fea) (w 0x26b4200899707d6 0x252448589cb139e 0x26b42018405054e 0x12e40368037011a)) (q (w 0x235c4e9408d88e6 0x242c4e5808d0aa6 0x241201bc03700da 0x23601b806d0752) (w 0x23fc25d85bb122d 0xe9c03682651ab2 0x24640368037120a 0x1b4641808d00da)))))))) (q (q (q (q (q (q (q (w 0x8ec0218880811b 0xf141d483a701ea 0xfac1fc8907078e 0x1b401b8905011a) (w 0x9562dd898a811b 0x208c43782a78baa 0x3e04108855303be 0x193c67c43478562)) (q (w 0x16a411e8ceb10e2 0x18bc68b872d029a 0xf8c0d1898d119e 0x157c3838df107ca) (w 0x2341a383eb07e6 0x3da44c5442f806e 0x26d44c644738902 0x263c6d2849188e6))) (q (q (w 0x77c40d885503f6 0x154c4c28981119a 0x15ec1588f810422 0xf940d18cac8973) (w 0xfcc2af87070782 0x10bc2bd84b907d6 0xd1a1e0c08d006e 0x3c444c54347806e)) (q (w 0xf0449281130aa6 0xa9a1e0c08d006e 0x331a217c2110aa6 0x10bc25cc873148a) (w 0x12ee135858e885f 0x19fc4c784731369 0x206c42a8a9d0e82 0x9544af83650882)))) (q (q (q (w 0x18d410885530976 0x1a0c56e44739286 0x17643a081550dea 0x16ec28585450352) (w 0x206c42a8a9d1316 0x154c4c088cd198e 0x234217857d0422 0x12ec4c641a9806e)) (q (w 0x2914220836512be 0x10bc2bd81a910e6 0x2341e089430422 0xe644bd41a9806e) (w 0xe661f583f907e6 0x6a601b806d0352 0xf0639587070fc9 0xf8c39682d909d1))) (q (q (w 0x94353442f8e0e 0x13a66f18b328977 0x30946a384570481 0x140e2a98d510a56) (w 0x154c2ed8f8b14d2 0x324534817e8a2b 0x1ebc43785db0a2a 0x207c4118a9d1482)) (q (w 0x154c220881b103a 0xda44a240c98422 0x13402888008a2b 0x1ebc2814579809e) (w 0x207440f8a9d1482 0x154c2ed8f8b1036 0x250413a89568a07 0x37ba2c7c3a706d2))))) (q (q (q (q (w 0xf241f38a990c9e 0x351407a80f701f2 0x10c2c78afd146a 0x1c1c1d483a700ae) (w 0x13a4033458f8192 0xcb43b7878f0f02 0x14aa196c02b0e7a 0x1dec520817f0d3e)) (q (w 0xd6c27788bb1166 0x3e2c2ed83691296 0x13be10885531a7a 0x14ac61284570659) (w 0x1dec52081c702fe 0x21cc4348a53153a 0x154c28a84ef10ce 0x3b2c54c432d8422))) (q (q (w 0x3dc07c8ee507ce 0x28d41d38043106e 0x163c1d4832d15fa 0xcb60648a690e0e) (w 0x21a4277ca411849 0x8262df8209158e 0x232451a83691189 0x33c0638c108a2b)) (q (w 0x29a41048515065a 0x32610885530192 0x16e42ab8d830481 0x21bc6a886f9158e) (w 0x208c54e8a410f5e 0x154c40d881d103e 0x844064855f198e 0x28d40218db88193)))) (q (q (q (w 0x3352104cafd074e 0x90657e89371dda 0xdb42828ab30881 0x14562a98211065b) (w 0x1ebc4378faf02fd 0x3222c7c81f1046 0x29a40d440c98a2a 0x25040958f988a2b)) (q (w 0x8ec773459b9242 0x1ebc0bc814b0792 0x166c1b48441103e 0xe9c77480431b76) (w 0x4f441e459b8752 0x24844a082a10256 0xea41b482090b93 0x3512104c55f0b16))) (q (q (w 0xa8409585d7827a 0x17a64b0892711a6 0x122c0a989df093d 0x161c2c582110bd2) (w 0x5e41d481c70afa 0x207c54e87af1aa2 0x166c10484411036 0x194c2c582110aa6)) (q (w 0x15ec2af87070e5a 0x4ac09e84548413 0x19ec6934455925a 0x1d2c39e80410b37) (w 0x2a7452087af038e 0x331c40d881d103e 0x145410486f90aa6 0x6a4064857d0b0e)))))) (q (q (q (q (q (w 0x9044aa4209811a 0x17642dd8a69113e 0x207c41187af10de 0x154c1b685050882) (w 0x2ef2120c58b0422 0xd9e108889f06ce 0x6a406482410411 0x8f46a240c9811a)) (q (w 0x8261d380570086 0x8244b08c8f1b6d 0xf8c77283a901ee 0x9cc1d342418e0e) (w 0x3dc104814712c2 0xf8c12081ab0752 0xfcc2af87071dca 0x1b406483eb07f2))) (q (q (w 0x1afc6b340c98352 0x9060e38b3309d2 0x208c43782110a05 0x19a40d2801c89d3) (w 0x8ec13e8d450cc6 0xe9c1e480570086 0x5544d145038e0e 0x8442818999093e)) (q (w 0x1cb4329814b038e 0x367228ac7070af6 0x3b8429883c9053e 0x194c28a8afd08aa) (w 0x1c1c274857b0e5a 0x354440d8a9d038e 0x208c43785571f16 0x207c3d781790296)))) (q (q (q (w 0x145610885530206 0x36da281c5031289 0x140c57e8d9d1dfa 0x19fc16c83e701ee) (w 0x1cb43298c1d060a 0x14141b380c10af6 0x5e40a58515065a 0x207c3f587af02fe)) (q (w 0x154c1b28441103a 0x40c38382fd0422 0x32ac24f45038752 0x13a42bd872d0ca6) (w 0x207452085790e0e 0x3e2c40d8a9d038e 0x54c411886f0aae 0x40c40f87af02f2))) (q (q (w 0x255224fc2110aa6 0x10c41a5834105aa 0x188416c83e703da 0x1cb43298b8b060a) (w 0xd9c060857b085e 0x5fc02e849f065a 0x20843f587af0f8a 0xd94220881d103e)) (q (w 0xec438382110aa6 0xea408185030916 0xdf4770894483db 0x155c534859b06ce) (w 0x71c40e8a410082 0x206c54e873d0e96 0x3e2c40f87af0df2 0x154c21e882310de))))) (q (q (q (q (w 0x1ea40b042d58422 0xe5417184550a4a 0xf5c1ec823b0d8a 0x5e40a586390792) (w 0xec41d483a70206 0x1d2c6828f8b05aa 0x29043d7886f038e 0x207c411880d153a)) (q (w 0x1be421e881b103a 0x8442a981ed0abe 0x356c2c784e883db 0x7b4089858b05ab) (w 0xe9a0f6c2110aa6 0x3dc1048db7047a 0x1c1c1f18ee50752 0xea407b820885b3))) (q (q (w 0xb64089852e8413 0xfcc2af8ee5031e 0x3240f683eb07f2 0x23604682110352) (w 0x326108855305a9 0x3220d4c58b0226 0x3262c5811307e6 0x7b63478be902f5)) (q (w 0xf8a16ac5a90b01 0x8263838ee50412 0x4f401042d98abe 0xdf63df87ac860b) (w 0x1bb44348a5d0e31 0x10be4c883958b12 0x241421782551d71 0xc92217c06d1322)))) (q (q (q (w 0x1172218c08d00da 0xe441c7873d0ed2 0x294c59982410d7e 0x45c19b4241953a) (w 0x207c12087af066f 0x2e02120c5531036 0x39dc42943919516 0x10c43768a608883)) (q (w 0x115639884350a3e 0x117638c8a5f1a21 0xfac79b8f03108d 0xe9c021827504c2) (w 0x16ec4b887310752 0x45c033448b9d72 0x1e940b08be502fa 0x33c41ae8d1b0f02))) (q (q (w 0x1dec4268d111aa2 0x1c6445688a7148a 0xff41fc86ed0916 0x154c2c482111a7a) (w 0x11720b0ceb90b76 0xe542ed8161019e 0x23421782110aa6 0x11542c486ed006e)) (q (w 0x10c439884350a3e 0x58639884350a3e 0x1752218c04f0f4d 0x11562a982110f32) (w 0x115222ecd4d074d 0x44c2c58be51bb2 0xf140a5845d127a 0xfac1fc89a9078e))))))) (q (q (q (q (q (q (w 0x1b422a891c8917 0x10d428f808d02c2 0x247424584b90e62 0x234217816100da) (w 0x1cc421a851f006e 0x52c1e489a888ab 0xd740ef8bbf0482 0x841b38b4712ee)) (q (w 0xe9c1d480430206 0x161c49e845d199e 0x23dc22a858b0afa 0x154c1088a0313d6) (w 0x584036891d0916 0x147c0468037085e 0x82120c731086a 0xea4667804304c2))) (q (q (w 0x2a747b34455874e 0x122e2458ccb1036 0x24f4245845512ed 0x2474120855f0192) (w 0x23401b842f02c2 0x1cc421a806d0a3e 0x1eac42a83be8193 0x117449e811317ca)) (q (w 0x26a41e383c50296 0x24742a983eb07f2 0x23401b842f00da 0x58439884350a3e) (w 0x2474797893d0352 0x256c0368037085e 0x147c04681610192 0xa32046c731086a)))) (q (q (q (w 0x32621a873100da 0x34445f280cf0861 0x30c440e87ad0a1e 0x176c08185bb1636) (w 0xe541d58d3d1d72 0x1bb41fc83fb07fa 0x29842a982110b12 0x1bb404682490192)) (q (w 0xaf4218817c8193 0x21346c58d1119e2 0x22b44538a450ef6 0x8442c48d4f18fe) (w 0xff41fd89850aa6 0x10d42e6416187f2 0x250c4c687130e62 0x234036890502c2))) (q (q (w 0x10d428f80370192 0x95456341618e62 0x2414108855302c2 0xdc2c486ed00da) (w 0x32439884350a3e 0x23666f808c8193 0x12420b0c3051279 0x206c1a388550af6)) (q (w 0x7ec0ef898f1b4a 0x26144c088cd1f02 0xe6415885530422 0x3244c8806d120a) (w 0x1cc421a851f006e 0x11cc4c641a9811a 0x208c43782a70af6 0x26441cc81a9198e))))) (q (q (q (q (w 0x241410885530192 0x1b428f8037011a 0x2aea046c4350e62 0x40404c86cb0a36) (w 0x3260d08da11e1e 0x1cf2080c26516dd 0x294c54e89470f2a 0x9cc130883c8353)) (q (w 0x9b441b41fb9282 0x7ee0fd826704ba 0xbea120c26f1f35 0x2b844c64255816e) (w 0x130438787c2854f 0x10c07a8146857b 0xd1e2c18718860b 0x125a038c0710319))) (q (q (w 0x297c53d439588fe 0x36741328a1c8733 0x5e21dfc3a70752 0x39bc6ce43fb8f66) (w 0x721fec275075e 0xe0a217cabb0e1e 0x299c1d2438385de 0x39fc79c8d7288bb)) (q (w 0x178c6ae8d0688e7 0x17241d6447f8c4a 0x24f409581608917 0x44c1fd8a7a82c3) (w 0x3c7c6f743fb8406 0xf141a283e10e1e 0x13d42798ce88923 0x127e4fb850b09e2)))) (q (q (q (w 0x339225cc653165d 0x148452344e9870a 0x140e4578d4289eb 0x14561018113177d) (w 0x2f21fec3fd12e9 0x44c0bc451b86de 0xe2c1cf45218406 0x1f2a298c10d0a5f)) (q (w 0x2e446145798e0e 0x163e05c88ca8b03 0x165214cc62f0531 0x1b4c7b4405380a6) (w 0x12ee06084ba8b2b 0x1d4a193c6d1064d 0x2e4620459b82aa 0x2b6056830e8b93))) (q (q (w 0x46a0e3c1c70565 0x15342ca411b8656 0xc3e2a68c728567 0x166a25dc04d0975) (w 0x84c19645958aa2 0x166e0908aa6865b 0x69a056c4b50159 0x379404645cd85e6)) (q (w 0x17ae3af8ab88bd3 0x18264518bf112a9 0x10d445185eb1225 0x8522f5c08d0e62) (w 0x2342f486d30da2 0x17a63988e22842b 0x154c5df814b1049 0x1c1c1a283eb0422)))))) (q (q (q (q (q (w 0x2f4c1f584408c3f 0x3c9c07a8f2b078e 0x1adc0b882a31dbe 0x187c1d383a90086) (w 0xac41d383a90206 0x34245f5444186d2 0x5c41518f271e56 0x157c1f988a30d6e)) (q (w 0x8542f5808d0882 0x3fc7c942158e62 0x1cc40f8808c81ff 0xb6210ac2150883) (w 0x182216cc3eb07e6 0x854398808d0da6 0x10c6a242158882 0x1cc4711808c8883))) (q (q (w 0x155461e4215842a 0x182639885eb886a 0x85448a855517ad 0x8c602867c8c3f) (w 0xac410a8731086a 0x2c5c48040238c3e 0x8c10a89150c4b 0x283c36880728c73)) (q (w 0x301439889531c2a 0x18e40118215086a 0x268436a806c8047 0x18e40118731086a) (w 0x8e31c8c05042a 0x1ce2d2859f085d 0x4fc44040c98192 0x179411c4639825a)))) (q (q (q (w 0x8544c442398cc6 0x10d42f4806c8c8f 0x8e011861f0e62 0x3d0a2f4cadf1845) (w 0x1a6423f461f953a 0x1cf433b827f0ca6 0x206c40f8a9d0fb2 0x9fe37683f9172e)) (q (w 0x117a23fc4770a6d 0x1c1c5854047808e 0x1cc410a867c8ca3 0xfe40ab8de88cd7) (w 0x39a4096845e8cfb 0x4fc0e746838a6e 0x1a0e34185388d0b 0x3262248c0fb0921))) (q (q (w 0x1a1e6ab8f31020a 0x6a2344c0b9006d 0x12441e341a98daa 0x160c2868c308923) (w 0x1a3638789d88b07 0x196633086591089 0x1c1423f469d8afe 0x399a23fc6cb0e06)) (q (w 0xe462768c0d0722 0x13b6329857b0531 0x1cdc046469f98fe 0x284474b808c8d63) (w 0x2b7c7ba46b78e62 0x310c088845c8e67 0x1d4e3178b148e6f 0x191a3b5c21512a5))))) (q (q (q (q (w 0x1cc421a8e23006e 0x255433e8944806f 0xd2c66983c68c8f 0x35221a5cd0d016e) (w 0x36544468ec701ea 0x8ec64186b11416 0xe9c1d480431a1a 0x1adc376802302e2)) (q (w 0x9fc0468a0c8cfb 0x254c1b48e61141e 0x1cc40f8808d1342 0x1cc42f586b70cfa) (w 0x9fc304803684ff 0xec01c8de084ff 0x126c24a80dd00f2 0x11b467d403988e2))) (q (q (w 0xafa03cce690a6e 0x55454e886f145a 0x16ec49a881b1046 0x276c6ca81df177e) (w 0x2341b48a0b11ce 0x34341b3823b0cd6 0xe9c16c83a90206 0xafe108876b02e2)) (q (w 0x16ec1fc83691ce1 0x7c40468a0b1342 0x1cc401b8c83057e 0x8c13f876b02e2) (w 0x15543178038857f 0xf9407d8f7a8073 0xfac1f9855f0e0e 0x287216cc02302e2)))) (q (q (q (w 0x206c54e8a151722 0x77e011836903be 0x77c4aa881912b1 0x5c4243803905b2) (w 0x23a413f82bf0046 0x3cd40ef427f857e 0x9fc32384870072 0x35415f802302e2)) (q (w 0x3c1206ac2bf0aaa 0x2fbc50641df8bce 0x1cc4451808d006e 0x2afa01bc0d5162e) (w 0x2fc401b427f999e 0x16ec1c8403781aa 0xfe40ab8c83057f 0x8c0b889a11416))) (q (q (w 0x1cc401b81f1011a 0xdc58b80d4806f 0x55c2a882be806f 0xafe0898e4681ab) (w 0x343216cc5511529 0x3c44043678476 0x93c1ce4391802e 0xe921f9c769138a)) (q (w 0xfcc1fcc12104ae 0x1826150885e8bd7 0x191e1c38e2714c9 0x10be7878099085d) (w 0x280a335c70f1d29 0xd1a33ec7d30dda 0x164c57343478de2 0x3abc0fd848a8d63))))))))) (q (q (q (q (q (q (q (q (w 0xeba0fdc92112ba 0x122e1d982c10492 0x1ade6af8bbb1b15 0xd1c2f086b11a4d) (w 0x207c5208a5d0f5e 0x1adc1b48443103a 0xdc1f58ee903f6 0x3ada0fdc55314d2)) (q (w 0x7843b5cb1b10d2 0x2c6a0fdca6903f6 0x1e0e40e83a90206 0x7ee0fd832b0886) (w 0xfee1fd86bd1c51 0x31c01284d91bd5 0x1dec3e0817f0366 0x29ec38f8c2510a6))) (q (q (w 0xfec02785970226 0x942698dea8f1b 0x5fc0d9852b018e 0x229c3bd87c1109a) (w 0x165c089878d115a 0x29ea027c3fb009e 0x20745208a5d184a 0x165c089804f0886)) (q (w 0xfee0fd8553009f 0x110a269c1131635 0x134c40e83fb0656 0x8d41de41fb83f6) (w 0x198438f42358d6a 0x134e1b281fa87f7 0x1adc61d81030915 0x18c221881f0fb2)))) (q (q (q (w 0x134c32e83188917 0xbc04341fb83f6 0x7ea183c3070606 0x164c1fd41fb8422) (w 0x134e09e818487f7 0x4f46db83c31a89 0x8f413c8d448cc3 0x1dac08183ad13f6)) (q (w 0xf8c10888e309e6 0xdc503870d1be2 0x24c4089876a8d6b 0x7ec27982110d6a) (w 0x28d44a241fb87d6 0x110c1b28daf12c2 0x162438c88ad148a 0x1ad61f686f30422))) (q (q (w 0x2f3c6a286611dc5 0x1a4a1e1c1ab0786 0x7cc30a85c50982 0x1d443a786e11bee) (w 0x312230ac3c5078e 0x9bc2f784c10c92 0x3f40b38db50d9e 0xf1c5fb8bcf0786)) (q (w 0x2b043a3820c81fb 0x13c474189f682cf 0x7ec35a855e841b 0x2c6c3d68be483f7) (w 0xf1c0a583a90206 0xe4a0fdc3eb03f6 0x1fda172c19905ca 0x774712439382ae))))) (q (q (q (q (w 0x8d43ce43c383aa 0x59a11aceb31bc6 0x25ea0b3c6f10dde 0x1bc783464982a2) (w 0x18d41508df110e2 0x3e044af804f124a 0x29146888c6f06a6 0x154c2c48719115a)) (q (w 0x1c341f589850422 0x7ec32483f50abe 0x1ac40b3404f82a2 0x21cc4348a4514ba) (w 0x154c2c48add0bb6 0x261446689810422 0x13c0a886f10dde 0x7ec32483f707ea))) (q (q (w 0x1d1c6bf8ac0809f 0x2c741a385930bc2 0x4644688999133a 0x25ec6a18a3d114e) (w 0x13c1f783f107da 0x52c5aa404f83f6 0xab60ea82ac82cf 0xf0a2c9c8a70e8d)) (q (w 0x7ec4c543c383c2 0x266c26f894c8c93 0x192204ac09513da 0x5c418a464982a2) (w 0x7ec02783eb12fa 0x1dbc416846a862b 0x148c2ed84c71b62 0x229c455884d10de)))) (q (q (q (w 0xfc46eb8719022e 0x162418a86f307de 0x7ec4c288cd0422 0x544324854f0a16) (w 0x45c6d7877c862b 0x33c218817902fa 0x10c62a982110886 0x306475987bb05c9)) (q (w 0x16dc3c9878f1c7a 0x10c4067850b1bae 0x21bc67885db0886 0x2034522877b109a) (w 0x228445688a71156 0xfc42628aaf0e32 0x8442a9858907de 0x23344c0897d19d6))) (q (q (w 0x1bac02783b1130a 0xc5438687090e16 0x264a027c15103f6 0x13c0fd82e582a2) (w 0x1c344df404f806e 0x162c0d741fb8e02 0x1af43608436835f 0x17643be802b0a4e)) (q (w 0x34dc0bf8cab0b82 0x34aa015c79310c6 0x3d8c395864d18f2 0x28641f18757193a) (w 0xc5602781fb07d6 0xac173800300cd 0x1f9c3b7878102fe 0xc542af402b8152)))))) (q (q (q (q (q (w 0xc560278a1885cf 0x89611285af007d 0x268c218c7570c29 0xfac01b83151696) (w 0x258a173c2e707da 0x18475a8a5301e6 0x344461d848b1036 0x256c1f28369031e)) (q (w 0x27ac50183eb1e5e 0xfb44df83f707ea 0x3a12030c211009e 0x14ac63782d7145a) (w 0x290440f886b0366 0x162c3d687af0f7e 0x3ce49e81130a42 0x55c0fd821100c2))) (q (q (w 0x26a450083ed07ea 0x13c50188f70a9e 0xc561f583e480c3 0x3acc25d82df1b35) (w 0x21bc3c78be50aae 0x208c03187eb0f5e 0x31bc61d881d103e 0x3f44bb8edd12b6)) (q (w 0x23dc21a81ab08aa 0x8441d889eb1406 0x26fc1f883ef0c2a 0x52c0b880fb062a) (w 0x13c1f58037078e 0xc544df83ef01e6 0x52c50188f70422 0x13c1f583c701f6)))) (q (q (q (w 0x16dc2b440f382e2 0xf4416f8a3f0afa 0xeac124830105c6 0x2f940818107022e) (w 0x30ec3f587af0976 0xd9440e881f148a 0x6ac22a897718de 0x280c47b854f0a16)) (q (w 0xf1c0a5804f13d6 0x8441f883ef07d6 0x31bc16b8e8481fb 0x290440f81b30a56) (w 0x162c3d687af0f7e 0x3f449e81130a42 0x35cc1f784c50422 0x1bac385870903f6))) (q (q (w 0x1841e3814b01e6 0x23dc173854f07d6 0x18602789911406 0x1c82079c2431579) (w 0x3f639587290c8a 0x16d407e82bf124d 0x55c3ab8c9d0ea2 0x2d2c2a7850b07d6)) (q (w 0x193459a4243806e 0x3b941f185751ec2 0xc5667f87ac857f 0xfb407e89270a42) (w 0x1d443a782bf0abe 0x2d2c2a7850b07d6 0x6ba07ec243006e 0x844089852106fa))))) (q (q (q (q (w 0x10c43ab80fc8487 0x3f601b8b4b07d6 0xafe32683490d25 0x3d8439486451669) (w 0x1d3c3958c890693 0xb9c07e806086fb 0x3f62f786ce80c3 0x176a173c75706f9)) (q (w 0xda4015437d8a0a 0x30fc22180c713ae 0x280c47b81190422 0xfd41f68037009e) (w 0x2f1c3fa838507ee 0x207c3fe886f0ef2 0x395c03084e9147a 0x2c2015c55300c2))) (q (q (w 0x13c4d4811907d6 0xc440da809487a3 0x266c1f183e508e6 0x28240e8846700d6) (w 0x2f444ad8df31902 0xd4c1b48977102e 0x110c63782d70d8a 0x28dc520881f19ca)) (q (w 0xf3c1e887ad0f5e 0x23e447b83eb006e 0x84402789a91406 0x1ff45e380b0812b) (w 0x2c608c83eb1a86 0x33940bc83891499 0x207c51b87af0a62 0xcac6578443103a)))) (q (q (q (w 0x27ac47b81190146 0x162c6434437809e 0x2541e8893d0f5a 0x46405889bf086e) (w 0xac4d4855300c2 0x38aa04ac04f0422 0x205440e8caf138a 0x205c20682d706da)) (q (w 0x27ac50188f7006e 0x20a423543d1809e 0x133c1c48e52881b 0x29042988ce515e2) (w 0x32bc221881d146e 0x23dc05883d10656 0xf0c01589a913d6 0x13c2a980b90a16))) (q (q (w 0x8440308119012a 0xfb405889a88057 0x13c030802b03f6 0x192a015c2110aa6) (w 0x2d2c173406182ce 0xae01b83eb0056 0x25601580371435 0x8f442184d31441)) (q (w 0x3b946f881bb075a 0x1982058ca2707c6 0x28820b3cccf0476 0x311a16ac6a505aa) (w 0x3cc25f43d1870e 0xea413f8ccf0086 0x1a941f689ab074e 0x16a405885a11382))))))) (q (q (q (q (q (q (w 0xfac28f81710e5a 0x13c5138b4b11fa 0x205a058c0370056 0xe1c16b8d110656) (w 0x15ec6438c47103a 0x46472b83c30e5a 0x23ec05889931c46 0xac5138b4b140e)) (q (w 0x153c2858037009e 0x68c16a40b1812a 0x9fa079cee5191a 0x26ac1d383a902ce) (w 0x5c407989c107da 0x37ba079c93f07d6 0x5a41e683e3191a 0x59e6f88b730996))) (q (q (w 0x37d406383690ef9 0xfbc1c38c7b187e 0xf0c4d581671382 0x264c71181191cae) (w 0x5c4058821101e6 0x289c5a58a0707d6 0x2542a7850b009e 0x2c60158037127e)) (q (w 0x63c4d581570485 0x289c1f58ee50412 0x153c01b804f0056 0xea2027c0b1012a) (w 0x26ac1e383a7060a 0x5c402789c107da 0xac1f580370a3e 0x110a027c0b10356)))) (q (q (q (w 0x16dc3ff87c10236 0x214c40e8869070e 0x321c6238ed50786 0x264c7118f5502ba) (w 0xac4f78a0711f6 0x2542a7850b006e 0x13c2c581130406 0x298c38b402b8162)) (q (w 0x2565ae881c809f 0xac10887830879 0x29747588c0c8163 0x10ec40d881d14a6) (w 0xf12063c3650cba 0xd2c15440f3884a 0xea411e85d68237 0x10941f18df1074e))) (q (q (w 0x256a0b3c0570e1a 0x826058893d1e5e 0x28bc1db8f4101d9 0x2864076c157181a) (w 0x294c42a87af066e 0x82421e881b103e 0xac4d482110aa6 0x90e05889eb1406)) (q (w 0x40216ac0bf00cd 0x10ac56182a90ca6 0x5d41e383c91a6e 0x5562a9814b02aa) (w 0x195c78e8285147d 0x16f41d58ac30492 0x1d0c08181070b6e 0x8441ae802b177e))))) (q (q (q (q (w 0x2e840aa86230aa6 0x188c50f862f1432 0x27ac50188f71446 0x290440d88550562) (w 0xcdc41087c5103a 0x207c3ec87af1b9a 0x208c43785530aae 0xac1ae82110872)) (q (w 0x119c25c8a96820f 0x2a5a0aac5271a6e 0x12142db88311ade 0x1e3a142c68f0e86) (w 0xb6c7598a3f032e 0xf541eb82e305be 0x5d414286b90d66 0x8407381550aa6))) (q (q (w 0x27ac50188f704f2 0x92428586050aa6 0xa8c0b083ab143e 0x155c08386291432) (w 0x21bc19b8dcd00c6 0x1fac52087af0fb2 0x207c411880d10aa 0x154c21c881b103a)) (q (w 0x25dc104835d0422 0x90c0b38455137e 0xac0b880b1127a 0x13443b1840c81cf) (w 0x2c6c631871f022e 0x1bbc378881d14ba 0x154c2c48a61087a 0xac4c289810422)))) (q (q (q (w 0x5563798646820f 0x41e0738151020d 0x1820b0c02b19b9 0x37e440f855f0f5e) (w 0x8440b089a9087a 0xac07381071322 0x1ca43318b3480c3 0x2d2c39585a11ec2)) (q (w 0x16d468540e7806e 0x191421e874d1046 0x39c72682110aa6 0x15ec7b087290056) (w 0xdc5a5872b0b42 0x39e030875700c2 0x16b42b586291e15 0x147c370872b1ec2))) (q (q (w 0x1d5c01b80611696 0x3862030c06101ce 0x37e42af40e78c5e 0xe1c4ca41078056) (w 0x10941734161870a 0x65e1cc843c82eb 0x10f40cb84ef1039 0x8264ad81978b2e)) (q (w 0x4c11d81470755 0xf2421582a90036 0x44c7224013878e 0x3c2c2da828e8487) (w 0x2eec21e42858eae 0x80c4d48a191c3e 0x65c2c58285051f 0x18410181130aa6)))))) (q (q (q (q (q (w 0x290c66342858056 0xda428a42db861e 0x1d5c5ab42df8296 0x80c0158197051e) (w 0x154c14280610226 0xa3e2bd83d0850b 0x14ac0bf8ef70bb5 0x208c52087af10de)) (q (w 0x32e421e881d103e 0x80c0898553032e 0x3882182c58b0056 0x13042b9801b0bde) (w 0x4c31785c502d2 0x237c70c8f0b085a 0xc145a587570862 0x6ac28f8171090e))) (q (q (w 0x4e142803700c2 0x89410482df16a9 0x4c5f88b570eae 0x6ac28f843502e2) (w 0x44c2a98197050a 0x4e01580610406 0xac50c82db1321 0x89610181068413)) (q (w 0x3e042858d090871 0x237c0ba82251316 0x65c00982091696 0x80c01582850aa6) (w 0x4e01b80610226 0x1c4c3af8c150dc1 0x18601b8013086a 0x9403383290efd)))) (q (q (q (w 0x6cc0bf832d0a56 0x29043df81130b16 0x155c40f87af103a 0xac21e882310de) (w 0x2f20bac5530422 0x2dcc1e5877f05aa 0xa44d5814b0eca 0x13a4325817f0712)) (q (w 0x41c6728ba50a62 0x24fc6df89930232 0x1845138b4b02ea 0x27bc47e88fb0562) (w 0x207c3d7881d146e 0x154c108802b087a 0x286a030c0370026 0x27bc50389ab01da))) (q (q (w 0xcdc40d885514a6 0xac21e881f0f5e 0x1844ae82110aa6 0x1102076c0370026) (w 0xe9c1d4827f0476 0x2f4c49f4175999e 0x3b450d850b02ea 0x5c40588a271696)) (q (w 0x10f440e8a4111fa 0x4c01b82110056 0x1c1c2bd8ca08163 0x41c6438a2712f2) (w 0x264c08c815103ce 0x2074030895d0162 0xac1088553087a 0x122009c013006e))))) (q (q (q (q (w 0x38b2015c06b04d2 0x34c0e440618ca6 0x2d94300406b839a 0x34e2e1819e8163) (w 0x3b609e812b1085 0x41e21e8a550b1d 0x3e220bac393148d 0x67e66783a71806)) (q (w 0x93c61182571a95 0xd8c69a8a671846 0x2ada0f3c3f707ea 0x1bc432c8a3f0b1a) (w 0x4143b4877109aa 0x291c6ee824f04ae 0x207451b8a5d1846 0x254a104c2111a22))) (q (q (w 0x254a112c19f1806 0x1bcc3ed419f833e 0x4c112427f8abe 0x79e0f38208844b) (w 0x79a04ac09518dd 0x27dc4ef898b11d6 0x16d42e380d683cf 0x1f1438b86bd0a8a)) (q (w 0x19741b2885514ba 0x25440d881d1042 0x157c38683eb18de 0x15440ab86db07da) (w 0x31c4c540d783ce 0x277c1b28208818f 0x3e9c0638f7913ee 0x84421e881b14a6)))) (q (q (q (w 0x92416840c781ae 0x308c0be83bd06a6 0x1ffc3bd880b0886 0x35e1c280b9148a) (w 0x1a341f4825502d9 0x146409681a115aa 0x18c4583809b0042 0xfb42af81fb143e)) (q (w 0x4c508817107d6 0x5b60ab81068137 0x26c4c882111432 0x26e11280c712b6) (w 0x31e68882d71a69 0x454082822d0ec1 0x28dc1de8a471846 0x31c40d881d14a6))) (q (q (w 0x55c2a880d7115a 0x2504108863112e2 0x2e44b589671192 0x25dc112895f070a) (w 0x79e04d89730136 0x79c083815712e1 0x844112809b12be 0x268458b89448137)) (q (w 0x4141f941e78026 0x1afc2c6883f073e 0x8266ee87170e3e 0x67a04dc09b03cd) (w 0x2f720cfc72b0b4e 0x26c4a98a0d0eae 0x387459a41e78026 0x2c8438087270cc6)))))))) (q (q (q (q (q (w 0xd9461342258eae 0x157c1128211142a 0x1d5c0f385a7091a 0x155459e41e78136) (w 0x269400989a10c62 0x79e04d81e7128a 0x5b64b8821102d9 0x5b2112ca531371)) (q (w 0x257c246855f07da 0x67c0f3896f12c2 0x4c04d87010eae 0xe7c08a82088137) (w 0x1afc3788a3714ba 0xd946378ba7103a 0x1bc426a416d8cba 0xa5c6ca419f907e))) (q (q (w 0x9bc78483ab0702 0x5b44c441e78c62 0x239c4f9843503ce 0x28320f3c01313b6) (w 0x284404d81e70026 0x14f204dcb170026 0xeac07186cf0bea 0x1b5c29e41e78282)) (q (w 0x250c0a080e303ce 0x297438f857b02da 0x252c4a78c6f103a 0x19740098953118a) (w 0x26e04d895b12ae 0x2504071cb1712dd 0x24a04dc09b0026 0x254c59086631c3a)))) (q (q (q (w 0x1c043ab87270026 0x237c4a985a712ae 0x24d204dc0130136 0x38a0f3c013162e) (w 0x38e2c880950026 0x8260098b171421 0x82212ac4e50ce9 0x237c04d81e701c6)) (q (w 0x79e2aa8ad281c7 0x82658e8a6714c9 0x1322142c5910129 0xa1463842d18026) (w 0x4c4b7893505a2 0xb46708809b0e62 0x24844a0828512b5 0x26c168875701c6))) (q (q (w 0xb4c28d82ce8137 0x15942b1854481c7 0x3ac08a8760850b 0xf5c5328b8f045e) (w 0x20744068a3707aa 0xe1c379843d1036 0xf6c11b82e885a3 0x30e4288855d02aa)) (q (w 0x2a42f087170fce 0x28f41b6880d114e 0x29941048c7b0fea 0xfc41c386f30172) (w 0x1fdc52340a987de 0xf6c288819882ab 0x1edc118822f14f2 0xe741b6878f1a96))))) (q (q (q (q (w 0x203452287ff0886 0xe1c05c88a1115a 0x16642c2859285a7 0xfc41048c7b147a) (w 0x89460642d594ca 0x207c38d8442844b 0x1eb43d787bf14ba 0xfc41e3814b02f2)) (q (w 0x262216dc20307d6 0x10f216fc013146a 0x239c4f98211018e 0x28f4453881f13b6) (w 0x254c16f89a1148e 0x4c508809b0026 0x2a605482d0860b 0x1c342128c9b16a9))) (q (q (w 0x844054855f065b 0x5c416f83051416 0x239c4f9809b05fa 0x4c508895313b6) (w 0x2c3427188a485bf 0x9a41bb8a730056 0xea44c44305812e 0x22b438f43378026)) (q (w 0x734318857b01ae 0xbd427181a30ce2 0x2c3401583050ca6 0x4c508837714e6) (w 0x38f2015c09704d2 0x17542f085050a02 0x35c43988ad0bb6 0x7a43aa86930c56)))) (q (w 0x7340e282f50af6 0xac56c819d07c2 0x2234134809700fa 0x320c1f583f51be2) (w 0x276c4738171020e 0x2844505833702ae 0x844150870d0026 0x57))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(6,2150098839976533167854894152990724),(9,5704785945),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1134996176338190460),(17,8523358232),(21,347129889241558335423762836578567306272793),(27,1040449),(28,1031441425945133208),(31,66498742336053757865033852),(32,1720444884563222575),(35,887299847174111366),(39,4612235516959917588512),(41,459406197741830160),(43,1499271),(47,209460656513044),(48,126039261014516566653050900),(50,1188963496839159812),(51,1188972292932182020),(53,990878240020267153),(54,139650862882934),(56,7969754636150751002769),(57,8154420250116200046739),(60,8634067138275356352722),(61,1932121758463369233),(70,69826907906113),(73,1053962173263708200),(74,563000535318634521),(77,1148512467341869081),(79,1720444884832018494),(84,11418951730242881059373687897750011184657872355334),(86,41542594117089027558991259578693460101),(88,69219342083151319486726307),(92,974901),(93,127007888580761),(94,95668115996806),(99,63144820480365258807557038821163081734),(100,527420492074774991932184756371),(101,107763482173521),(104,10256772556582583205911),(105,77078245363381793302241437),(106,4686004467311172837401),(113,70124080872297603135684742),(115,17114833125),(118,9371761230047985442942),(120,53171269989667405922270528087676788742),(121,140200283398310),(125,10403119255),(126,9224426005626720239778),(127,14228807835),(128,1062977070777671843),(131,2398355982999265476630),(132,871594415932664957789681139729),(141,69519986892868712733540501),(142,11400479697453019504660),(164,11437512780695071825939),(166,1062975417147867270),(168,68725181423641),(170,26598397412078324008796180),(172,10404346509172259651611),(174,414379549934395411),(175,10256777031044749778962),(176,102266795630643),(179,1148520721599078557),(180,86871620378770),(181,100065759912082),(182,309508586310090534839205961734),(183,100066162565266),(186,26599578012717786016718868),(194,125906229297285),(197,12886155328),(201,9866139701226494640779349021149481066978768789510),(203,309511609325615851160035631124),(207,119697676230352540327837762),(210,120409074008211),(211,9224353924389289558162),(212,8377209640310172884628146577956919),(215,10478133457429484224532),(216,1139531116745236628),(227,519972560543174243121513048712232929722374),(233,96725650673923516201844767),(235,3501383072076922303766703468608220092350824471),(239,75566313357134307943161990),(241,797232802361991302),(243,17181745365),(245,869297544702009501),(246,2393542236975084175330592359088136),(248,17047142519),(250,1153061709118554330),(253,140204577882170),(259,119997251088368065889673222),(260,563000534916046868),(262,12618104422856315805775),(266,8523522113),(274,3210026236889792921625),(276,10847144907794660253733),(282,312072347167445620126229055127102607996859571918389252),(284,139103993372885),(287,8449581680389763965064),(288,1031423831544315944),(289,12544348967910376710169),(290,959354691829006472),(298,1135037413930541228),(301,102765373127239085037625426),(319,208919692550189),(322,103367511418528140332589078),(326,684616970737983512),(327,66796398543516287046688788),(329,10847144907794660253730),(332,129757741809877),(334,90673421260580225223573545),(336,102815948365981),(337,127005875265688),(339,14496989236),(340,1035923583082487970),(341,1035927981128999074),(342,10330573032681254363156),(343,175926222888989),(345,1540300897388240966),(350,8670825501387631329426),(351,16040902827),(354,129757741392035),(360,170152150909944603923480117202759767498758),(361,19133354012390800011697167546518954933318597382728429336576004),(362,170154144772228119750324076690458921828358),(363,21475368977),(364,12987079835627574001689),(365,16717318898785644407951356703093412455969026375686),(367,77078319114244617316540436),(370,9371756706655000764441),(371,140204713132222),(383,12544740816812287483957),(387,6085386449600359341903236829511696),(391,1531271707766464541),(392,71636086715060426458071173),(394,1265558230038454297),(396,4612172453920750567456),(402,1134990677504598040),(403,15237582619218283315238),(404,216059135696900),(406,140200283398296),(411,954844489225502745),(413,116560447332436),(418,9224407969235226517672),(419,208915598630997),(420,1153060609606934746),(426,119997251088368065553940484),(427,1062977070777532549),(435,824249452458082453),(446,1585317652275134481),(447,797232803100295327),(449,58035339221018021035573392),(456,89070643503128),(458,564565947730748943468252430468),(461,85770430570524),(475,1396149973036613654),(479,126455984734236),(480,1153060607592185900),(488,27808540860944496162414612),(494,71333670855769177309012108),(505,983017480915911197966488092676),(508,1387155418031431685),(509,1711436583582408749),(510,8486533697733709365276),(521,869299743993495686),(528,11275542568),(529,3137877),(535,66498963701488990584733843),(556,572015433168289863),(558,209460522156052),(559,887298196832829572),(560,109412279795844),(561,950348591616016516),(562,1022406185653944452),(565,178125984538628),(571,1053968221517553861),(573,1044961021390069893),(575,9335183030712350212309),(577,21878194247),(578,21878325319),(579,1884359),(583,130869466992083986871910408),(584,8486358060652213633176),(591,572024228791623759),(599,14942340130748496445506),(600,139103590424745),(601,923326993851793540),(606,986377388634980484),(607,1058434982672908420),(609,128657491853447),(615,12544182333624451440660),(617,125906229371013),(618,119697676230361338299924546),(621,70126110225840184721735812),(627,51989713908682455394680964),(628,1387155418165714969),(630,125908376461405),(634,11363613230905243918389),(635,7748727257969557970344197315289110),(636,9335106465116410019864),(637,8560266639634079228068),(638,1031445275444158612),(641,1724925390486937625),(643,14027423888),(644,71334482607099957166186636),(649,103367511405016790553763859),(654,1062978720246833316),(663,169328347611155),(664,169330495365139),(672,140754468700347),(683,1585315453050920992),(687,1523770),(691,1053962173800874068),(694,26296534919090384597655577),(700,139104060186811),(704,1396149973036736550),(705,4612235507615612444692),(711,1396149973036736534),(714,4353823459645092732936),(717,7971828801270361396126752725704710),(727,138553297895580),(729,140200685936793),(738,14967062686),(740,2398355982999265525792),(741,139103993372892),(742,75565907348598709797748882),(752,25502392427),(756,176475307679780),(757,983017481616946023962465419270),(758,125908847075476),(764,9482657895311513690246),(772,69520134489333801914761318),(774,3991994022093162792976291258330381132134219782),(783,15237582629114894598191),(786,117108189233176),(796,7859042644861767557144),(801,1044941227764777105),(808,1139536614571597997),(812,123315045777652445849600045),(821,129205167038618),(830,1720513604644421711),(833,66498890031626627358892166),(834,8117526747124300087429),(835,119997251088368065889640454),(836,1144030866470592565),(838,129207985914043),(839,103367511405016791560798230),(840,139654017663206),(841,131407344877742),(842,139654017663150),(843,2398315447853504561184),(845,1891581670873292885),(846,123315045777654095117041709),(847,14020556937440439279725),(848,96768365985945),(851,1582216129874555527191914881269764),(856,208915598581837),(867,99517413433477),(879,15638249574),(884,17181638825),(895,120897231099483473150951482),(921,1391648022005620768),(923,4686035973815121715225),(928,1720444884026638398),(933,1720444884563222559),(937,1876181),(940,140204713017537),(944,163421384845592134983488684036),(945,14352044320389790793794),(946,14499438098204019703812),(947,1825580282690812405835944039596036),(948,14647012050793696116740),(950,14794766178158820032578),(951,14610172612439680614406),(952,15089733908562725355524),(953,15089787958356128956422),(954,292182262422707962825824403526),(955,3481897),(956,3514709),(957,3547417),(958,23575750763100529028571140),(960,3252489),(963,3219725),(965,3350797),(967,14462598659850004201478),(968,1932066781808173068),(969,14794640053176776130566),(971,2535563671855190598990178214346758),(972,138546988941407),(976,3252501),(978,3252503),(983,3449113),(984,2398342471100066373652),(986,12986922207441122992153),(987,3219739),(990,3350811),(992,3547421),(994,3481969),(995,3514711),(996,38387896242223311598559273),(998,3252517),(999,3186983),(1002,2679079),(1004,3449129),(1007,3547433),(1008,3219755),(1013,3416365),(1015,3481901),(1016,3547437),(1017,3416379),(1020,4686035995256739479588),(1023,3547445),(1029,3547447),(1030,3383611),(1031,3219781),(1035,2555776747748960717202868393869318),(1042,1035928530884796566),(1043,14499618272979467206722),(1045,3252551),(1046,3252549),(1049,12080848948),(1050,9445602261084298018950),(1053,32039854998548796428886020),(1054,756693807639068712),(1055,14610298737421724516418),(1056,89464347790447414392070149),(1057,1144003375592931454),(1058,15053020595190753755202),(1059,125355198398596),(1061,2793753),(1062,3449173),(1064,37782916756040584928665625),(1066,3383639),(1068,28413151353713248679755801),(1069,729668911339962396),(1071,1035916984536039526),(1074,89070240825430),(1078,1535779156154581024),(1079,3514721),(1080,810737003167514676),(1082,3383655),(1083,3449191),(1084,864780198695960640),(1088,729666712316706840),(1089,126456052408487),(1094,954852191243370580),(1096,37783433399989785114329138),(1097,12617996332616766644249),(1098,137451504148639),(1099,8560262136582059917444),(1102,66498779121444518171295876),(1103,10330573020586223763473),(1112,38386604889073358637252633),(1135,17114833065),(1136,106115422937111),(1138,1387137825308483604),(1172,1072082673599152034199323746312),(1175,140200686084250),(1187,1396185707433091110),(1192,1157531219388539030),(1204,140200686084266),(1217,140200283398314),(1219,15638257704),(1264,8043699254927503499411),(1266,1026937273473998869),(1268,869299193298362528),(1272,15089787968802563301382),(1274,208915598516253),(1282,105565331054656),(1300,175926223028269),(1301,1031445275444158674),(1303,103374594954741094686318623),(1304,421996660355358394052522362193109764456468),(1306,12148121769),(1307,3416373),(1309,208915598770235),(1310,3449141),(1311,2150158270771006118228631549427716),(1312,3416405),(1314,3547457),(1315,169328482099220),(1316,1044961021926867092),(1319,1053968771944571045),(1320,1026915284316102803),(1321,3383607),(1323,1441187617906696217),(1324,137454121869459),(1325,17181614233),(1326,3416445),(1327,3121473),(1330,169328750534676),(1332,1482773),(1333,1908838),(1334,869295345074593936),(1335,1387137825644060713),(1336,12987070829527897997341),(1338,886458763938104537794700689430),(1339,117110136406173),(1340,15237560108916392214578),(1341,1711436586065502237),(1342,990910679572750483),(1343,208915598639149),(1344,9224214298506116071558),(1347,137454121869525),(1348,3449175),(1351,1139548160517644445),(1353,1441187617638162457),(1355,27404360062709763976092039114932252269254893764612),(1358,3383679),(1359,12986931214640713572381),(1361,52178243294709244506054344116218904602),(1362,14295670931),(1364,38387896264763852340985897),(1365,4612235518062315241520),(1366,100616119697552),(1367,4612235509265148346400),(1368,1148522920890466438),(1371,4612172457769041264672),(1372,17181761765),(1376,2150158270771006118235229424582662),(1377,7464194160628172102771762962612230),(1378,2109625633168246083508376011325476),(1381,140752992379096),(1383,17181253785),(1384,1157524068602740788),(1385,17181745368),(1388,954858789118541908),(1389,139103791751321),(1390,32039854998548797636984838),(1392,1876184),(1393,77380661326254730275094572),(1394,12147957907),(1396,2531629),(1397,1900633),(1398,869299743725060230),(1399,1876121),(1400,12544177830023884120084),(1401,1900697),(1402,990912329042010260),(1404,1384601),(1405,1130524467246309524),(1406,12148088995),(1407,9334921796641772249222),(1408,3121453),(1409,869292046472691846),(1410,175926223028265),(1411,8560320691625230835845),(1415,12215083159),(1416,1044961022799683748),(1417,16980443329),(1418,1900757),(1419,1745065),(1420,37783433354926297895436300),(1422,208915598639163),(1423,25502392397),(1425,1153060609606656197),(1427,2398315446753187594260),(1428,12148121763),(1431,1062977070912282820),(1432,16980312257),(1434,137454658732236),(1435,70730204146705234585125013),(1436,65288709563166571759812744),(1438,140204712984792),(1439,26599504347338682325344261),(1440,106115422937238),(1441,12987070826229162180640),(1442,574474000815766656490729963654),(1444,1585317101982449691),(1445,16980598910),(1447,1022438076189417620),(1448,6085460710890110692861538700902412),(1449,1396170314471628838),(1452,415961757322706005379592093700),(1453,17181114392),(1455,65288709635229113935610001),(1456,8449590665596907053196),(1457,314468810017930061360973086726),(1458,1067479020399337635),(1459,125906229469332),(1460,140204713132252),(1461,1126002723462176941),(1462,11585104753182225391642),(1464,1062977070778040533),(1466,17114833049),(1467,208915598639155),(1468,1396185707433091094),(1469,1535796200598241372),(1470,37782326356633139330547744),(1473,11585127269531094761514),(1475,837765198806908986),(1476,208915733127276),(1477,1657384043480096785),(1478,1441187618846269481),(1479,169328750534692),(1480,1720444883556819006),(1481,1076457628526428294),(1482,3121463),(1484,869292046204256390),(1485,127008962683044),(1486,14093884494345342271571),(1487,121506639339669),(1489,1126006022265561242),(1490,1387155418031357977),(1492,7010605014608906477714),(1493,1053962173263855674),(1494,1396180759362289671),(1495,4612172442925231693872),(1496,562985691509088301),(1498,1387141124380270633),(1504,472919693773339706811528429588),(1506,1044961022799282309),(1507,3514649),(1508,119859250946199),(1509,11437512782895236112425),(1510,8707786537483153735837),(1511,104465886945443),(1512,102761941677051505598177305),(1513,1531270608053313561),(1514,15436906615),(1516,175926222913565),(1517,129757741858980),(1518,17181745321),(1521,2097305),(1523,10921224649951651635236),(1526,125906229502100),(1527,15369412777),(1528,15503646889),(1529,139105067114701),(1530,12544348967910376906777),(1531,127006345191593),(1532,17047560318),(1533,17046904958),(1534,8707786535833684967581),(1535,17181761752),(1536,126456723071040),(1537,14295670941),(1539,125908847075538),(1540,9335106465120168443968),(1541,1031448572636504228),(1542,11437373172956055093273),(1543,100616656674968),(1551,1387138925356941332),(1552,1582191373794443236556237485244420),(1553,169328482099236),(1556,12544348968460132958228),(1557,108864805871769),(1559,1058452027855003802),(1562,11437512780696078565398),(1564,2535571098588731946571302363709446),(1565,26598766324441800062976008),(1569,208915733127197),(1570,208915598368797),(1578,12618104421207048380486),(1579,1044931881915957393),(1581,140202900865211),(1583,131403183644834),(1586,8560320691627646886052),(1587,1387138925357015081),(1588,130857454854279),(1589,1026913077574344741),(1592,1157541660923494484),(1594,12544673261168878067794),(1595,7969817686545936883848),(1596,121510733267131),(1597,2398342471100536193044),(1599,208915733127260),(1600,129205368479917),(1602,995408229403304106),(1603,15384998937023700443156),(1604,1153061707172241598),(1605,137453047685283),(1606,130307900031163),(1607,1126004372998037667),(1608,1031419432960991365),(1609,137454323122339),(1610,954846687443263509),(1611,169882935984220),(1612,119997251088368065889599494),(1617,114860497212360430954651668),(1618,1053968771273293926),(1621,1531272257522393108),(1623,26598766346968594762637317),(1624,13577290084189959725097),(1625,93998336303003415255498774),(1626,15385147566806989709348),(1627,131407546204334),(1629,9371999959316109738182),(1631,141304223744064),(1632,2398315445104255639572),(1633,15637938240),(1634,15053020596840490975298),(1635,175926223028249),(1636,1053962173263904832),(1638,2251510887994791519974630409420804),(1639,12147990675),(1641,86871620378773),(1644,208915598630941),(1649,855784545655709849),(1652,314473646274691918979631038534),(1654,139102985896000),(1655,2097381),(1657,176475173437476),(1658,864790644794064940),(1659,15369412781),(1662,572013781484757033),(1664,954852741670437013),(1665,579421832369809290518511001762),(1667,129757876101284),(1670,100616455258261),(1671,12544821854117587820569),(1672,175926222913561),(1673,175926222856217),(1676,15638102100),(1678,2398315445104255696916),(1680,574473397570256385799292502148),(1686,17181605972),(1687,1153060609606770845),(1688,129757876101325),(1689,1585318751787196493),(1691,1531273906991308820),(1692,71335183677956398759051412),(1695,1720444884832018526),(1696,7822230224806176006290),(1697,1387155418434150425),(1698,1125988977083465860),(1701,419240837358325359305714266051415610802180),(1703,69827377684565),(1705,12986931216290182504480),(1714,1582191373794258791636246970105860),(1716,105564659392553),(1722,3568225410830828503389053222119651370225238022),(1724,89464347821974261319671843),(1725,540417582215828345356596821566431277760518),(1726,104465886912675),(1728,68912682833143240375648272),(1730,193520221225039),(1731,63140905975321728558710826870551740422),(1732,10330573028283207852040),(1734,115457101795695841518247991),(1737,1711436583582261277),(1738,815240603533221972),(1739,93696104699460626004828182),(1740,84628054184642345204613125),(1742,8486317514509389709340),(1743,562999987106652228),(1745,12544348966810663723028),(1747,16980123801),(1748,17114661057),(1749,572004985391734809),(1750,871613163358842760323907887129),(1753,12544200349122673451028),(1758,628927946231091354923011055641),(1760,4612235514761900826665),(1762,12581075788782494711816),(1763,70126220951332925597876386),(1764,169882935853115),(1765,562996686625349657),(1767,68626101373420936270873794360755544146),(1768,4612235516959112183844),(1769,1720444884832075863),(1770,954862637341638700),(1771,563017029469773844),(1773,572025879065370665),(1774,208915598762029),(1775,1062977070777917636),(1779,15504023705),(1783,128654404575399),(1784,1126004372997906579),(1789,176480005865580),(1790,1892505),(1791,8449568168491303059590),(1792,314470320990737138909272211462),(1793,175926223028255),(1794,175926222970911),(1796,117112082825364),(1799,17114833112),(1800,2097365),(1801,120960574849172),(1804,17114833128),(1805,8707908163813372436644),(1807,10330568524683446263828),(1808,140204712935634),(1810,2393557092557860895820887300947988),(1814,126035128867282862048190484),(1815,2810165),(1816,8634107672321068671133),(1817,292182262422707962826025648148),(1819,17114529985),(1820,2393542227302386202213211216969736),(1821,140754468831467),(1823,824249452458082450),(1824,140202028310681),(1825,16980287681),(1828,17181761749),(1829,140754468692181),(1830,128658163056844),(1831,3136239255646816829469),(1832,17181745305),(1834,175926222970927),(1835,391859900516835353),(1836,2097321),(1837,70126220951332925597876389),(1838,1053962173263577112),(1839,103370499912668569821437974),(1841,391859900382593053),(1842,767592343199765657278839406633),(1845,14093884494345342271579),(1847,15369412771),(1850,12147990681),(1852,2576170576490284032236265043787782),(1859,15503917225),(1861,4612172457769041207328),(1862,309521885453440587977176940564),(1864,176479871082532),(1865,175926222856209),(1868,11400650838089365364756),(1870,12987070829527897972761),(1871,15504023768),(1872,120960574963860),(1873,869290396399902854),(1874,53171269989667405922270528087676813318),(1875,15384998937023700680772),(1877,7969952812676565639318),(1878,15369699497),(1879,1148522371134759059),(1881,118780098020886115820675078),(1885,1044943978355105801),(1886,234970917046957106232311787439121556788302328103043078),(1888,12544348968460132958276),(1889,4686035993059997753369),(1890,140204578537635),(1892,99517144965253),(1894,544758907139085341769740632196),(1895,1157541660788949056),(1897,4612068856834864480281),(1899,125357211877425),(1900,954868685662224433),(1901,1157519670690938924),(1905,99517144924293),(1909,129207449059484),(1911,1148545461214216256),(1912,15906513040),(1913,9224227823599723192467),(1916,208915733127213),(1917,982944340424173133789904551940),(1918,127005875314838),(1919,1031438677166071941),(1922,9224331403092080894086),(1924,140200014897321),(1926,1026920231715643420),(1929,104465886830744),(1931,1153060609606901989),(1932,106115422937254),(1933,31434026890058544154198052),(1936,980545228057575189967366504454),(1938,66498742336049359281422377),(1940,8117553783565471350924),(1944,119988322805682997972582406),(1945,208915598770253),(1949,120409275457693),(1952,10330573020586223779857),(1955,12544348968460132843540),(1956,129205166956698),(1957,100067706118198),(1958,139104999932097),(1959,954855488503128104),(1961,314468810017930061361174618118),(1962,102762089264516544363667481),(1964,140754468831419),(1965,1878069770264682516),(1967,208915598860396),(1968,140754468946125),(1969,17114833101),(1970,2398315446753187569689),(1974,126459139391593),(1978,1441187617906696224),(1979,8449473576403165397056),(1980,11437373172956055117849),(1986,562997787881807901),(1991,1878069767647240212),(1995,846786653651262990050518360095),(1998,15637774380),(1999,9371810785588483047569),(2002,9445872513899606876325),(2004,1387155418165714973),(2008,93696104951668803683893295),(2009,8486533697737938059366),(2010,70126110225840184721973384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9a03ec3ed05a1 0x1f40fe8177050a 0x308c1ea83d7045e 0x202451b87f30f8e) (w 0x1bcc1f68f791006 0xe1449a802b0abe 0xcdc64a8115020a 0x2684505833b02ae)) (q (w 0x239c04d82fd02e2 0x4c508895313b6 0xeaa015c2df0206 0x3c2456c407d84ce) (w 0x34c2378b3481af 0x1b2436685e501ae 0x18c42fe8603017e 0x194c5068ac104d6))) (q (q (w 0x1c5c2bd858d0afe 0xfc416985e1163a 0x239c4f9809b07de 0x1bcc49a895313b6) (w 0x844009855f1416 0x34c10882d081a7 0x157c4ed88e705fa 0x26c03e8989065a)) (q (w 0x4140b8801312a6 0x1f44c48c95022a 0x40c0b8809b12a6 0x284416f802b0026) (w 0x1f658b802b8026 0x9ac58384651a41 0x35e332851c81a7 0x5de29d8e310a71)))) (q (q (q (w 0xb420f4c59f1e51 0x77c5f641fd85aa 0x3c1454385cc83bf 0x2fb40ef8a77025e) (w 0xac04d895704ea 0x77e03e870d118e 0x1ebc52e881f018d 0x12402e817d0f5a)) (q (w 0x255c108827708fa 0xa84064883d012e 0x55408181111242 0x25540ab8551020e) (w 0x25140ef89430422 0xac04d843502e2 0x256c462894b129e 0x31e0b8832d00fa))) (q (q (w 0x25141c683ed0449 0x1f44aa80c70abe 0x5f4087877c8193 0x33c1e3814b05b6) (w 0x34442ed83eb07de 0x29143bd886f198e 0x2abc45688ab0b7a 0x8442a88591188a)) (q (w 0x253c0158c031242 0x157c37988c51296 0x1f44aa895b018e 0x8ac6ff40c98192) (w 0x255c51f85390a7e 0x17842bd857f0b1a 0x253c46382d30e32 0x6ac37988c51296))))) (q (q (q (q (w 0xfbc1f885550422 0xb440818115020a 0x26c17e82110152 0x23144a5894f0056) (w 0x250c4aa80c70abe 0xae03e895b0192 0x2484101811103f9 0x157c06489430056)) (q (w 0x252c462895b018e 0x26c17e807d129e 0x24a03ec8df0057 0x1ca439586670b3a) (w 0x254c3ab87011ec6 0x4c04d802b00fa 0x289c01b89d28057 0x5a203ec425081e))) (q (q (w 0x3b14645409b83ca 0x31e2aa81768153 0x2592064cb390311 0x2dc2067c0370eba) (w 0x332466189cf0bca 0x1d7c39285a30b3a 0x14d44e78ad30e62 0x1d041958e78820f)) (q (w 0x1304339410f8e76 0x9944e74155896a 0x4be021812f10f2 0x11fc2fd86dd0e5d) (w 0x11dc66485a30cd2 0x5de36487030e0a 0x2594096826310f1 0x1c5c2c8865d1256)))) (q (q (q (w 0x92422e80430e32 0x1bac097897f0206 0x5de4e7817713a6 0x3e436785f11629) (w 0x3a7c09a8e648313 0x14b40d383eb139a 0x2a1c1f18a53132e 0x26b43fa89830d9e)) (q (w 0x1bb437983a313aa 0x77e4a481030d7e 0x77c081845d0e2d 0x98c11e89650cba) (w 0x274c0c488790bce 0x4bc4bf80430492 0x1b9a097c177139e 0x1cac39485350bee))) (q (q (w 0x17cc5438cc88313 0x41c2e5872d0cd2 0x5dc4e78189197e 0x3dc3354107825e) (w 0x5de3108b14825f 0x2e22083cb17020d 0xccc39e418988ba 0x383a0efc40307aa)) (q (w 0x4c48f41fd8ab2 0xf8a112c0371426 0x44c70f422b85f2 0x46e08d8d0c84d3) (w 0x1cfa142c4131919 0xb4620283d703b6 0x104c44e8f3b13c1 0xa8404c8091012e)))))) (q (q (q (q (q (w 0xe141458f1a85a7 0x16ec2a442d584a2 0xb7e150890285b7 0xbe638684250689) (w 0x1c341f182bf0e9d 0x82c0cb8020857f 0x219442d872d0a9a 0x1b3c0548a4f0be6)) (q (w 0x2e7c25a84c10aee 0xf9c0d383eb0852 0x2b9473a870d07c6 0xea408183a70086) (w 0xbec67b8a4e8153 0xf9436784270c9e 0x8f46a280f701f2 0x297465141978e1a))) (q (q (w 0x90c4e642fb9482 0x432e8088860b 0x21143c587bd0336 0x76c06184cd0dde) (w 0x364c1a3871f0e32 0x1f0445381af0366 0x29c41828853109a 0x270c17d88690bb6)) (q (w 0x154c2cb8113138e 0x17e452d4001840a 0xdac1ac8ac08113 0x368c08b82348187) (w 0x215c3c7880b1482 0x1024203820f10ba 0x3540ab88591126 0x1b5437685bb0a16)))) (q (q (q (w 0x3dc1f241178b12 0x6be000892a8337 0xb620d9c68913a9 0x155477541db90d6) (w 0x142c18a8268846b 0x44c3bc852a860b 0xc562cb87151156 0x79e3af81e70365)) (q (w 0x3632195c2510585 0x302429f432d8df2 0x2dc45888663020e 0x3024603410788e2) (w 0x18bc08386cd0bca 0x1a041448612820f 0x1cc42aa81b28513 0x215454e84f68667))) (q (q (w 0xad411443378da6 0xad60d88b348453 0x7422f84630a6d 0xcee261801f002a) (w 0x33320b5c0f502d5 0x2e0c39e80e9045a 0xcc2008b79128e 0x3ac00640e983be)) (q (w 0xf5c39e863f045e 0xd2e0ef80331706 0xef41dc81dd02bd 0xd663808b6883bb) (w 0x104a1b1cb951639 0xdae229844d0446 0xc221b6c59114fd 0x9441b083a315d2))))) (q (q (q (q (w 0xa4062877c8703 0x5e415683351462 0x3de41de83a102f6 0x214c52987ff0ef6) (w 0x4641c280b91092 0x18cc1ab42ad82ae 0xfec1a3883e86af 0x41429743939bba)) (q (w 0x1c6434e87168733 0x146405884628787 0x187c45040b18d9a 0x29221e5c6ed18fe) (w 0xac48d43cd8c5e 0xdc0158a2487d3 0x1c443878ca487f7 0x10163ad87508807))) (q (q (w 0x217a206c0970d09 0x285a216c3af026e 0x2092218c6f31bae 0x10c0c0885f15fa) (w 0x6061d383a915ca 0x10de764825d10bd 0x246c01b8b751449 0x384221cc9d10026)) (q (w 0x39bc50e443d8eae 0xea40218aa510be 0x353c50b4441874e 0x1d745118441141e) (w 0x36746678e3e88ab 0x6041d483a71276 0xb2c41244738dc6 0x6ac0a380f50792)))) (q (q (q (w 0x1b84371818108e6 0x11041d383a90086 0x1d6c22a8a248597 0x10c44de42cb8596) (w 0x383c17c8a230863 0x246c5728181086e 0x274401b8013144a 0x40c2208a0f0596)) (q (w 0x2c20c0c3a70752 0x76a058c5170a66 0x8142c581db909a 0x10b2165ca171a1e) (w 0xeba17ccfb31cde 0x212c13443af8286 0x2872134ca171a1e 0xb2c512442d99de))) (q (q (w 0x1104507842d0eb6 0x2b9417c43bf877e 0xbe650e83bf1236 0x1bb44de84151449) (w 0x1c0c65243bf8de6 0x18bc2ff442d8e0a 0x1cbc334842c886f 0x39601d80e488ab)) (q (w 0x32c2239c3611081 0xbe421c448b8cba 0x64461c8b7c8873 0x28741fe820b032a) (w 0x228440683d70cba 0x288c37985890e32 0x27fc4f388f30872 0x269c4de83ed071a))))))) (q (q (q (q (q (q (w 0x64617c89d10302 0x291457c8b0512b1 0xfb43798717115a 0x246c0c089a7137a) (w 0x64417c89d10026 0x10e45114191941e 0x285a0c8ca0f0322 0x331c40d8a531cca)) (q (w 0xfa44de83ed071a 0x274448d8037144a 0x6060c089a705f2 0x64452d85f91439) (w 0x2a20c0c18111ea 0x6041d38137032e 0x283c009891b11ea 0x274401b8a250882))) (q (q (w 0x35d2054c3a905f2 0xe1c1ed41819d26 0x4fc09686088323 0x291c5a089a6832b) (w 0x263c62188ad0ffe 0x1d741e041978152 0x24bc51281971446 0x3dc17e83cf0206)) (q (w 0x65e0ca893b01ea 0x1c1c328812f01f9 0x207454940fd8a32 0x1644097c3fb1eb6) (w 0x65c4e880fd1446 0x2a44c781291236 0x3f60ca893b0206 0x2a44c7812f13a1)))) (q (q (q (w 0x269c4708178825f 0x263c7ad81750f5a 0x285c2a8812f0152 0x2892097c2050b22) (w 0x1d744e880370eae 0x4bc51183c102eb 0xf3c08181391236 0x4be0ca893b05fa)) (q (w 0x28aa07ec01b01f9 0x23d450e82630162 0x3f40a2855910be 0x2c60ca80a9025e) (w 0x10442098ea316bd 0x1a441a840fd8ab2 0x86c14a82f7057a 0x19d2097c44b1d46))) (q (q (w 0xb142ff828509c6 0x287412485e70c62 0xdb445687ff0746 0x86c227875d1446) (w 0x23d40978b9906f6 0x25d4054898f1276 0x3cc78c806c825f 0x2742079c0b9052e)) (q (w 0x288c52d875d17b2 0x28f440f88a706da 0x263c1b08251074a 0x3cc4ac41458152) (w 0x40c054898f028a 0x4a442f81351276 0x3f409740f38272 0x2e447a81fd00da))))) (q (q (q (q (w 0x263c4d3838510be 0x17c1b640fd8152 0x4be3838f4c80bf 0x4bc4e8820b1ee9) (w 0x9441d28a3d103e 0x17c51180fd12b2 0x4e449d80f3134e 0x2a44c781350252)) (q (w 0x17e05889750206 0x27441088d1d07f5 0x40c054898f025e 0x17c48d80b112ea) (w 0xefc3ad82be81e7 0x229c5c48717144a 0x291c0b68a3d13a2 0x40c4ff89e711e6))) (q (q (w 0x288c32e805f1236 0x263c058897501e6 0x2f3c24840fd8152 0x3ec6174139881e) (w 0x217c09f8ba91bde 0x3d478c840f0272 0x23cc0b689d11682 0x17c48d89ff13ce)) (q (w 0x2c44ba80f31446 0x3f44d380a9131e 0x1d7422a872a80bf 0x3ce68983fa8163) (w 0x287207ec75d14b5 0x229c38b86530532 0x288c3798a65147a 0x40c054898f1c86)))) (q (q (q (w 0xfa209cc05f137a 0x2a44c7891b0f62 0x24ec2c88208828b 0x2a44c78145026a) (w 0x383c51141458206 0x274401b8a25028a 0x17c4de85550272 0x1d743ab806c80bf)) (q (w 0x1a6c4268bf48273 0x288c3ad8a25142e 0x51600989d10eba 0x263c02f8a0f1236) (w 0x1bc42c1416d8152 0x4940988608832b 0x2a47c2898e832f 0x4e4511893b142e))) (q (q (w 0x283c054898f0172 0x94422e871e83fb 0x7f40cb89750cba 0x288c50785890206) (w 0x2a44c780b90272 0x288c081843112b2 0x2a44c780b90272 0x3ab426d4139941e)) (q (w 0x1dc243849b008a 0x5b42ad81390c6a 0x104a09ccbe300be 0x5b6229844f06f2) (w 0x246c0548151131d 0x65e02f8a0f0272 0x65c51180b11439 0x4e448d801313a2)))))) (q (q (q (q (q (w 0x1aaa02fc05f141e 0x2f62058ce01021e 0x1e5c58e410f86d2 0x1b209cc3f107de) (w 0x65e05c8b3d15b6 0x13f4507854d142d 0x7f62a5805f143a 0x2872142c5891639)) (q (w 0x291a14ac55b15c2 0x191415a42979d32 0xad6591872703ea 0xdc15ecb3113a1) (w 0x28943ab82b4857f 0x6c429f8afb057e 0x4c15e405f80be 0xa5448d805f141e))) (q (q (w 0x16ec3a580b080bf 0x1cbc44f8b4b0ca6 0x2bfc31089590e56 0x133c4d3893b0dc2) (w 0x285c285811d1cc6 0x2f1c3bc87c51a6e 0x1fd43fe87fb153a 0x4bc4de83871a86)) (q (w 0x23cc009811913a2 0x2e44ff89e711ea 0x246c0fe80a9131e 0x155450740b1852a) (w 0x17e0ba805f0162 0x283a058c0391439 0x2a44c78151162e 0x17c51182951236)))) (q (q (q (w 0x54450784870162 0x2a44c782951236 0x1ba202fc05f1446 0x1b7c37340b18aaa) (w 0x263c0a88a0f0aaa 0x169c49d41758152 0x198c50e41b1941e 0x16a42168ca50e52)) (q (w 0x5d4511805f0b42 0x101420d89a683fb 0xb2c1348a251696 0x274443485d50b6a) (w 0x15ec2a98013190e 0x4440ba8a2300be 0x24ec10280a9131e 0x8d4371426983fa))) (q (q (w 0x168c2ce8ca503fa 0x283c02f81751446 0x4640d8417584d2 0x6c6054898f0222) (w 0x263a0fec40f07c5 0x5160ba80a9028a 0x16940f584030689 0x52c0bc82051276)) (q (w 0x291c4d3840f1682 0x1eb44de88ad0ffe 0x28947ad820918fe 0x263c3ae875b1446) (w 0x5d402f857b0152 0x285a0a2c145141e 0x289402f857b05b2 0xb6c1e5805283d7))))) (q (q (q (q (w 0x7fc0b98a170b76 0x215443781eb041e 0x289463f88a11156 0x5140d88a230eb6) (w 0x15ec054898f0172 0x20fa0a2c17500be 0x196c32a87190de2 0x2974511871f0d0e)) (q (w 0x289440e8757146e 0x23cc01b83fb01e6 0x2a44c789ff13ce 0x27440ba805f0af6) (w 0x5142a88a1680bf 0x1be41a5405f80be 0x17c2ad891a8153 0x234a02fca1d15c2))) (q (q (w 0x18bc478405780ae 0x3d0431688c681e7 0x19dc47a805318d2 0x1af41de8dd30c16) (w 0x151420384090d8a 0x55c2dd80d505b6 0x83c084414580ae 0x12143ea82928213)) (q (w 0x156c009839082e7 0x187447a4175911a 0x16c02c86210c46 0x1f1c45a81448363) (w 0x21ec43b877b1016 0x183c476839110fa 0x126c2ee854b0ab6 0x15400c846f0bf6)))) (q (q (q (w 0x23f433f81b10daa 0x16430e805f0516 0x2d425b869500b6 0x23e202cc8f100ae) (w 0x1620a2cb870af2 0x1b240fa405981e6 0x18bc23786930bf6 0x12d405a88f11a62)) (q (w 0x16602c875b096e 0x1d520d8c55b1c6d 0x1b2c08182111782 0x171434981570aa2) (w 0x18a447685370a7e 0x155424b849b09ba 0x1540098ad908da 0x2d405980ab00b6))) (q (q (w 0x210c25b84b500ae 0xdc00c800f002e 0x154079889683d7 0x22fc2ad80ab00b6) (w 0x3c43c836903d6 0x16602c8019002e 0x23f408b8dab0289 0x156c44683911b52)) (q (w 0x23b431a88970aaa 0x15446e88e30096 0x2d405980ab00b6 0x5c02c88c700ae) (w 0x5d20a2c019001e 0x3c00b88970aaa 0x2ac02d80550032 0xdc015884282eb)))))))) (q (q (q (q (q (q (q (w 0x7ae00c800f002e 0x21e40f58af9117d 0x5c02c88c7028a 0x126202cc019001e) (w 0x138c02d805501e6 0x17a02cc05909be 0x181415540f39572 0x7ae3028486828b)) (q (w 0x1a420fac5e300bd 0x185c02f41ff8c0a 0x9a630d805e846b 0x17a14ac61900bd) (w 0x181415442ab8c3a 0xad630288828553 0x17a15ec62700bd 0xa7c02f42bf8c5a))) (q (q (w 0xb16345805e853f 0x17a152c2a500bd 0x2e6c02f42cb9596 0xbde683805e85b3) (w 0x17a17ccd3100bd 0x373c02f43459b8e 0xe4674f805e8697 0x17a1d1ce4900bd)) (q (w 0x32ec02f43bf965e 0xf2e5f8805e8783 0x17a1f4c6051ed9 0x261c02f43fb9d0e) (w 0x2ee05d805e87fb 0x17a201cb4500bd 0x181460044059bce 0xa8e151805e8823)))) (q (q (q (w 0x17a20dc60517a9 0x2fdc02f442d9cb6 0x10e677e805e8863 0x17a220cbff00bd) (w 0x181424841a98352 0x11763028cb688ab 0x17a08dc6050235 0x5c423405f9bfa)) (q (w 0x121e6778019001e 0x141c1cac62f0729 0x4c440855b02ea 0x15400c800f002e) (w 0x2cc56c805900b6 0x225a0bac0ab016a 0x16c02a800f072a 0x16602c80ab0a0e))) (q (q (w 0x156c43281171101 0x1d74421802100b2 0x12c0ba88790eb6 0x5c02b88dd11c6) (w 0x2cc56c8019001e 0x12e24380ab016a 0x15444b862f108d 0x12c2aa80ab00b6)) (q (w 0x3e00c8017001e 0x15ec1048c5b1755 0x12fc29d833b0206 0x1194259845f097a) (w 0x210c009888d08c6 0x22342aa800f006e 0x36542d840178026 0x117c25e8ecd0a76))))) (q (q (q (q (w 0x5c43887130966 0x3c2318013111a 0x5e009888d0aaa 0x118c00b8e210041) (w 0x3c01b884308ca 0x660078d44802f 0x1422025c6dd0781 0xaf42ff405588f2)) (q (w 0x3c05e405783ea 0x16e007841280b3 0x2e4a055c00f1501 0x3c55840b3801e) (w 0x2f60078aec816b 0x118a0bac00f0965 0x3c25f4395801e 0x118e00784bc8827))) (q (q (w 0x2c0a22fc00f08bd 0x3c41a4465801e 0x78e00781e288f3 0x100a243c00f1731) (w 0x3c7514403801e 0x536007814c891b 0x38a248c00f0d05 0x3c06940e3801e)) (q (w 0xdae007836a81a7 0xb4a023c00f008d 0x3c04442d3801e 0x3e007816c8113) (w 0x6c17982a1034d 0xdac10d846482db 0x37c02c41a7801e 0x37e227833f03ca)))) (q (q (q (w 0x121a10dc55b0881 0xcaa19fc44519c6 0x1e1c3bf432b86c2 0x1b82043c065010e) (w 0x11163ae836b94d6 0xe224bc2b10055 0x29ac372449983d6 0x2dec12144b38aaa)) (q (w 0xc2c62f44b98b2e 0x1c34226874f047a 0x12ee1d3841512d2 0x5ba25ec62f1b51) (w 0x1b3a0b7c18303e6 0x1dc20141f383ea 0x88c0384403857e 0x12fe15483c480e3))) (q (q (w 0x35ec16380630edd 0xbd43328320858f 0x1ac05581c88983 0x203454e80e880d7) (w 0x8243fc88a114a6 0xe1c37980b9163a 0x3a62a58eac8157 0xdbe1bb836f00b1)) (q (w 0x3264798812106a9 0x130e32982f686ab 0x273a263c2bd1629 0x6cc4ea8333020e) (w 0x6a620081a88367 0x6ce0d981e7139d 0xdc2aa8ad31441 0x6cc05c806d044a)))))) (q (q (q (q (q (w 0x168c2ce8b3683cf 0x155414c8d39151e 0xcce11c84710c5e 0x19a460385170675) (w 0x155411c83330e4a 0xe5c3af8b4b1442 0x2e4036822503ce 0x1d5c036c1b3006e)) (q (w 0x2b4c4fd41b38eba 0x6ce50181b30aaa 0x4c5038b751221 0x350c4d9408d811a) (w 0x24447aa857b025e 0x142c04689c71b4e 0x290442e87ff13ee 0x2e4279820d10ae))) (q (q (w 0x18d42ad8196811b 0x83658989c683cf 0x280c0d9808d13e5 0x2342a889f6811b) (w 0x18bc4fd41b39222 0x280c0d981970473 0x27da046c08d0a96 0x154c2c481191c66)) (q (w 0x27cc27984f10172 0x2344888239162a 0x23457789fa811b 0x281c54e867c811b) (w 0x271c6c2875b10ce 0x65e38980130b12 0x6ce503875b138d 0x1b20cbc553032d)))) (q (q (q (w 0x86a036ce191626 0x194c51d421b8eb6 0xcee2728e1a8667 0xb6a196c6d50659) (w 0x188c14442db8da6 0x12ee3ad84ba8513 0xb4206ac6db01a9 0x1be40ef42d18df2)) (q (w 0x12e3ad804a83bf 0x386450380370419 0x1262106c9fb0c5e 0x5c46c08391162e) (w 0x128405380a50142 0x2862aa84a9094e 0x284488808913f5 0x1b82044c08d130a))) (q (q (w 0x127c0d9408d8472 0x1b94488854b0026 0x2244f986b315e6 0x2442050c239011a) (w 0x8e4050819715e6 0x27cc1068a03011a 0x4c4b240898112 0x2ca4440408d9206)) (q (w 0x4cc009813d0256 0x21e2050c133011a 0x4cc04680a11652 0x34fa050c12b027a) (w 0x7c68140a58b76 0x1c8c2aa847e814f 0x11dc364862f0bf6 0xdfa0cbc7030e0a))))) (q (q (q (q (w 0x2b445ee40b7816e 0x8363648bda8367 0x7c00a845f086d 0x1b241068669003a) (w 0x2c4a106c7050e06 0x7c43c820d0bee 0x65c2b38215002a 0x1c0c334801d1696)) (q (w 0xa2c56241978e0a 0x9ea10ac38d0802 0xaa2008c0110036 0x22440b42398476) (w 0xdfe0448c2084f7 0x20fa21bc0890edd 0x2243c744778112 0x127e044879288ff))) (q (q (w 0x2112250c0890ee5 0x22441344a78112 0x1326044876c8953 0x12ba265c0890ec5) (w 0x22454b44af8112 0x13460448ac0899b 0x18320c9c0890325 0x2240eb44db8112)) (q (w 0x137e0448ea483af 0x352a277c0890d4d 0x2246b244f18112 0x135604484d489e7) (w 0x331227bc0891d79 0x22479044fd8112 0x144604489f08a13 0x3c228ac0891cf1)))) (q (q (q (w 0x22451f40f18112 0x147604486588a37 0xe4a061c0890185 0x22415643938112) (w 0x45e0448116855b 0x4e20c0c0890301 0x2241e141398112 0xb1e04482c68787)) (q (w 0x29a044c089033d 0x834382870317e6 0x17ec00e8046814f 0x1c0c364862f17e6) (w 0x65e0cb820d0e0a 0x29e10680a704c6 0x8340538265032d 0x18c403681b2814f))) (q (q (w 0x83401b80a704de 0x10da053c7131696 0x1a402441978ed2 0x32653e80c880d3) (w 0x11a0cfc82d08ed 0x1c442b341b3847a 0x68c035420d8e1e 0x16443fc406b8e22)) (q (w 0x14860fa81a8847b 0xbda1f8c3f11c05 0x1474799452784ea 0x32446f8888c8a3b) (w 0x55c505452f8542 0x14de29885ea8a67 0x30d229dc6331621 0x7d414a45498172))))))) (q (q (q (q (q (q (w 0x2fe45894563857a 0xad417b4565944e 0x18c4135831d059e 0x614421431d86ea) (w 0x3b67378ccf01da 0x249a0c2c29f1e31 0x3342e945679e96 0x1aec3038dd2819b)) (q (w 0x21542dd86c10a86 0x7d42fe4569953a 0xecc72f82aa8ae7 0x3342ea42ab8502) (w 0x12144158476819b 0xb7c31c45758c76 0x15d216fc90911fe 0x15a639a8a790ad2))) (q (q (w 0x374c41886f50951 0x121654e8569090a 0xe0a1a7c34f08b9 0x1545fe8bcd01ba) (w 0x7a426080150cda 0x15623e80970092 0x37652e85370725 0x17120f4c5190729)) (q (w 0x1dc16643838ad6 0x31dc24342cd867e 0xa6c24680770d42 0xc9a166c55b059a) (w 0xb3456743278b76 0xcfe6a78a1e859b 0x2bbc2ad81eb1f69 0x100c03b8635162e)))) (q (q (q (w 0x1bb474642cd859a 0x24fc6a7893c8727 0x2bbc50a4395926e 0xf4c35f83d88807) (w 0xf6601b8bfa87a7 0x117633486630039 0x106405e848718ad 0x121e2a88ec288fb)) (q (w 0x26e28c809b078d 0x142c2a685bb0695 0x130657789728953 0x33e4bb80cf1db5) (w 0x240a29bc34d0789 0x33c67744c18982 0xefa067c9730e26 0xa2c2a44569857a))) (q (q (w 0x15de67789728aeb 0x15f62a982ad17e9 0x1d6c4bc8d4f12e1 0x33e06789770aee) (w 0x33c4b78f9d1629 0x2343a9896e819f 0x25cc06784c102e2 0x10b432282f6811b)) (q (w 0x33e0fa82350782 0xf8a1e0c10509e5 0x2bec29f85190366 0x97c29d41b38a72) (w 0x178423b425f8bce 0x81e4fa8cd9040e 0xa7e14f82bf08f9 0x11320f2c1e500b1))))) (q (q (q (q (w 0x29c0f940df81be 0xafe053872a83e7 0x10b637786f108ed 0xeea1bec21306f9) (w 0xfd47d8447d87ee 0x146623885688983 0x171229cc5910f69 0x14ee3a6874f083e)) (q (w 0x6a2115c70f0455 0x29c4dd41a98df2 0x7643b345778e0e 0xb8c37d819107aa) (w 0x3c5a0ecc387095a 0x155403c42e38e06 0x804109847e80f3 0x160e2dc8e6a895b))) (q (q (w 0x2c122c2c6211b51 0x2ada2c9c71f14be 0x109c1f145998416 0x176c23380ca8b3b) (w 0x32e285854d0a46 0xc1a2ccc5910b31 0x155415345b185d6 0x12f44bf80131312)) (q (w 0x20cc48244bd931a 0x2a7469f44bd897a 0x194c2338867077e 0x2a246de85231b5a) (w 0x1a6c3768589109a 0x152c01b86e115a2 0x264c2dd8833120a 0x26244c5850b097a)))) (q (q (q (w 0x263431782a70aaa 0xefe2c48714854f 0x33a18ec31d0119 0x191411a44bd857a) (w 0x11e623c808c8b6b 0x1afc35e84850a85 0x21546e985830e82 0x3e5a242c5bb153a)) (q (w 0x118c2d545438b7a 0x333c363817582ea 0x211a231cb290b5e 0x2a941d3827304ea) (w 0x242a231cb2908c6 0xac48045838316 0x9ae135808c8b5f 0x1c2187c86d061d))) (q (q (w 0x141c1118b5f0252 0x30ac03b846d093a 0x374a038c5550c6a 0x22d469981090a2a) (w 0xcdc54487ab10ce 0x16ec33f854d1126 0x354203840902ae 0x245c0098a0a8213)) (q (w 0x88e2ad85550253 0xc0c01284d9010d 0x377409c40878602 0x28f43f788a716a2) (w 0x9c01283a50ff6 0x1602680050006 0xf0c378851d09bd 0x1f840028064804b)))))) (q (q (q (q (q (w 0x1e04128843b08fe 0x110c100804d086e 0x16749835d1a22 0x21e12887ef010d) (w 0x146c4ed82451219 0x2ddc2bf858d0b12 0x40c013838b0712 0x1fec6ee88e5073a)) (q (w 0x94419880871152 0x3444749843b17b2 0x1341ae844303f2 0x9ea002c00500ba) (w 0x1463382c100a2 0x1f7c3ff8bb504a2 0x110c1008e930876 0x92013c35d148a))) (q (q (w 0x4c48c40259bba 0x4c02f8918809b 0xa2c259828b141a 0x21c6d489ce810f) (w 0x118c04640878c42 0x4642a781ec8273 0x1afc6cb424582ae 0x297443387150baa)) (q (w 0x215c42a86a31016 0x16f4347877510ba 0x162428586db02b6 0xd43b4842c84f7) (w 0x38b429187150a26 0x221c42a8a4114ba 0xcde28586ad110a 0x308a1d2cdc9171d)))) (q (q (q (w 0x11821e1c65d192e 0x10b600f8015003a 0x11b631085851ddd 0x15c2b482750ce9) (w 0x1624753885689b3 0x272c2a7850b0d1e 0x55c26c846708e2 0x136638984810b06)) (q (w 0x156c4e582451215 0x136415386e50aaa 0x11fa26cc481096a 0x7b419b8eb30a0a) (w 0x15544e5858904f6 0x160c0ab86e50a96 0x332426282f90ca6 0x270c50289cd09b2))) (q (q (w 0xa0c14380510762 0x9a424082bb0572 0x7d414a82c50cee 0x11b414586210502) (w 0x3d0408a83c084f7 0x9ea19bc2bb02f6 0x9ee31080871b52 0xe141f68cf30875)) (q (w 0x1a3c1d9843a8783 0x1fd451e8855103e 0x2864236c0b91846 0xa5a262c2a718e2) (w 0x23214bc5890b36 0x276c49a80250a5e 0x2f6423f84a1052e 0x207c4538e931c0a))))) (q (q (q (q (w 0x308c3fe8a3d0ef2 0xa0c1438051098a 0xa0e15382b9056e 0xa0c48b846d1229) (w 0xa0e15382b9056e 0xa0a131c2630119 0xadc1e0855f15d6 0xa9c24087310572)) (q (w 0x3cc3a287490eae 0x7d414a826904f6 0x18841458281010e 0x17a4221428382ee) (w 0xae415b82830422 0x21a141c27b054e 0x23fa14bc28b01e6 0x2ebc2cc855f1de6))) (q (q (w 0x9943298c5f1102 0x15c2b4827504f2 0x156c009891d0912 0x8442998c3a8783) (w 0x156c58a83c1122a 0x2321e0c6210a96 0xf04372446d8a4e 0xa5c3ab87490e8a)) (q (w 0xa5415d82b90506 0x188404381f504d2 0x21e13d828b0502 0x75a13dc65d1ba1) (w 0x2c7451d8b790b1a 0x294c1c286ed0802 0x28f445387f5101a 0x8f61c2823c8507)))) (q (q (q (w 0x55c2a78dc51b65 0x2ac2bf8282852b 0x153c65940ab971e 0xa5e2858157181a) (w 0x1bb42dd854d19d1 0x2fec48f42b98a16 0x160a262c0870783 0x33226cc4c5006e)) (q (w 0x102409784a10af6 0x34cc3a0855f094e 0x22d437c86f50dee 0x21545448ce910ce) (w 0xacc2dd854d123a 0x245448b850b0572 0xec425e8481121a 0x3362b1867715e6))) (q (q (w 0x13640668af31231 0xa1c14080510562 0x131414580870c42 0xdc4e740cd82ee) (w 0x8920bbca21025f 0x3e7a159c9d50966 0x317c27383e1015e 0x3ddc269801b0342)) (q (w 0x2de40fc89ad17da 0x24ac3bd880b02fa 0x151c081811310ba 0x142c2a781ed054e) (w 0x55c58a89cb048a 0xacc36a8037139a 0x5dc2b184bd0902 0x188414083b10562))))))))) (q (q (q (q (q (q (q (q (w 0x5c414580870576 0x8f405540af819a 0x21743bd83368157 0x154406a82db0812) (w 0xa2c259417d82ae 0x1dec4948336847b 0xaec0ab82db10ba 0x47450d42b3870a)) (q (w 0x8f40438a13019a 0xadc5098119183e 0xae611e80cd010e 0xb6e0ab854f02f5) (w 0x279219bca0d142a 0x2f1c19b440982e2 0xaec15b8c1f0ffa 0x1cf219bc23d019a))) (q (q (w 0x12f605c8bd10d7a 0x34dc25e8469038d 0x13cc50581c78172 0xbfc1d98157029e) (w 0x1de40bd8d89113e 0x1fd43fe8a9d178e 0xadc1438051183e 0x8f406681710576)) (q (w 0xa042b186770572 0xa2c19b82cb0a96 0x12041598a0a85ff 0x276c16580cf0a96) (w 0xae417f81190812 0x21c31083b10562 0xace11e80cd0516 0x33c240817d1415)))) (q (q (q (w 0x4642048a1313b6 0x21c31083b10562 0x5f611e80cd0516 0x1bb433b8dd31415) (w 0x28345098ecf0ac6 0x28646c381c68573 0x154c6558d371436 0x227c1d9814f09e6)) (q (w 0x154c655817b1b12 0x1de445382b905b6 0x1ff451e8a9d178e 0x1d740be8c1f0fea) (w 0xa1c14080510566 0x21c15d82b70516 0x8f40578435019a 0x317c07b83e080a3))) (q (q (w 0x33dc1d4827908c2 0x157c1f583a71cde 0x3de36a832d0e7a 0x3dc2b480611165) (w 0x158c06786770912 0x28642c486ed142a 0x21c14083b10562 0x2bc372854b1626)) (q (w 0xa2c02882a70c42 0x7b4107805280c3 0x16ec28585951c4a 0xaec143806102ae) (w 0x1b940f8854b019a 0x21c1d8828b0c42 0x286c2c4829480a7 0x21c15d8053144e))))) (q (q (q (q (w 0x2bc3108b13019a 0x282c24788ba80a7 0xaec14080530572 0x8f421a80cd010e) (w 0x2bc372854b0dc2 0x2882029c28b0c42 0x14a030c93f01da 0x14602882a714d2)) (q (w 0x177c5b184590511 0x14042dd85bf09b6 0x14e311867f0a0a 0x20342c0832f07a5) (w 0x1502043c3ff14a6 0x3d6c15340af89f2 0xa6469c84630206 0x194c389862f08e2))) (q (q (w 0xdb404685910e3e 0xda4221881d14ba 0x180a066c90b0416 0x9d45f6862f18ea) (w 0x393c53d82a70d7a 0x1c7c3298b771482 0x29741b6808d0b22 0x33e1058443103a)) (q (w 0x33c48a85550199 0x1894066c90b06d2 0x3de51a808c81db 0x3e1415380cf06ca) (w 0x2402067c915122e 0x3b448580cf019a 0x33e594808c819b 0x3b613c82bd1789)))) (q (q (q (w 0x10c20a7c2750119 0x2f4226417b853e 0x14241ad843682fb 0x46a0e3c2d707e2) (w 0xe9c1d481ed86ce 0x247c01b890a83e3 0x8f65ad87570eba 0x3932103ca5d040d)) (q (w 0x3d843948c79191a 0xc6c04642758a82 0x162c2dd830e850f 0xa56177808c8513) (w 0x822038c1eb00e1 0x1c14697429f8b12 0x1ce40f0840a8567 0xe3430884831126))) (q (q (w 0x204c41880130d86 0xd7c16342b78672 0xadc1de815306fe 0x52412987650672) (w 0x120a0a9c24b0516 0x2d4c1db861102ae 0x92c3b2883102a6 0x54e145814904a6)) (q (w 0xadc7598d990ec9 0xa2c0a483bd071e 0x92e2d0806a8293 0x232129c3790119) (w 0xddc046426784ce 0x9de13b808c856f 0x232139c2730119 0xf74046426184c2)))))) (q (q (q (q (q (w 0xaee191808c8573 0x232163c66f0119 0x26404642cb8cda 0xb6e18f808c8133) (w 0x9f2177c3210119 0xdd4046427d85fa 0xbce179808c85ff 0x23204bc0970119)) (q (w 0x199c046430f8cca 0xc7e17e86748637 0x23217ac2f50119 0xc34046432186e2) (w 0xc2e185808c861b 0x232189c3130119 0xbb40464317862e 0xbc6178808c85db))) (q (q (w 0x232047c08f0119 0x2dac04640918122 0xcb6640808c8647 0x23219bcc850119) (w 0x27a4046435b88ca 0xc46188808c86bf 0x2321b3c2fd1ad1 0xbf476b437199ee)) (q (w 0x69617e81a486eb 0x2321bbcb610119 0x323c04640ad815a 0xdfe5b2808c86f3) (w 0x2321c6c47b0119 0x319404642a18542 0xece335808c871f 0x23206bc0d70119)))) (q (q (q (w 0x34c04640e381c6 0x1ce039808c81a7 0x2942169c2d30119 0xbf412a43d385fa) (w 0x3e007808c84ab 0x421eec40d0119 0xdbc046401185fa 0xfc617e8ed886df)) (q (w 0x2320b6c16d0119 0xbf405b41a7834e 0x15602a808c816f 0x552046c42f0119) (w 0xd3c3a6415585fa 0x5542b58c8901e6 0xd647b187290b5a 0xd3e11289ca85fb))) (q (q (w 0x5da1acc37f0bf9 0x1ac046437f8ea6 0x13602689ce80d7 0x2202046c13b0755) (w 0x7400a813b802e 0x9845528846802b 0x9861d3814f04e6 0xffe24b8af91229)) (q (w 0x102e48e80cd11fd 0x2852206c04d1419 0x28844f188ef022e 0x13208bc75b06e2) (w 0x5c408b842f86e2 0x1d741b88a1e822f 0x45e0b88117085e 0x98408b83711419))))) (q (q (q (q (w 0x6be00981ae822f 0x211a217caef143d 0x33c139891915ca 0x45c218c371074e) (w 0xdc40678846822f 0x49e1d48137024e 0x265c4d08013120d 0x274c67a81ae88b3)) (q (w 0x6be13085831396 0x53c38f811b0985 0x2a4c40e8a0d14ba 0x375468089350b22) (w 0x9840098a1112a6 0x375c48b44638752 0x66c00c44658de6 0xe9c386842504e6))) (q (q (w 0x28468084650abe 0x6bc2318915123a 0x1d6c3ab845901ee 0x45c1d4810304c2) (w 0x121c50a40a1824e 0x6be5108f0d0337 0x3d45a08951007d 0xdc413981af0042)) (q (w 0x2841d483a701ee 0x33c09c8431024e 0x269201fc75d04c2 0x45c01f83a7029e) (w 0x3de0ed8db2807f 0x24ac2c58205139a 0xfc4ea834f19ea 0x49c05082250862)))) (q (q (q (w 0xfe1d4810304c2 0x2692050cbe31231 0x18bc7868a15060a 0x34b41d483b10dc2) (w 0x45e0678261007e 0x99c4d2811b06d5 0x5c408b83a706e2 0x10c4067803f0752)) (q (w 0x143c0858524807f 0x5600f8014819f 0x203453c86410321 0x12fa00fc3870172) (w 0x395c48c410b8036 0x15f44a24117942a 0x46e480895512b6 0x49e48e80131421))) (q (q (w 0x2e3a09cc1111f1d 0x43452287ff0302 0x16241428209115a 0x1600282c8829f) (w 0x1fec51e8777103e 0x646128835d073a 0x22b452287df0009 0xd74128819116ee)) (q (w 0x1bcc2c48890800b 0x28820d7c3870172 0xcc414e41db867e 0x99e01f82a684c3) (w 0x11f2012c5110049 0x1edc23f415b82b6 0x15e40d2845c84e7 0x125c57c88fe834b))))))) (q (q (q (q (q (q (w 0xa764958037127e 0x18c46d487130729 0x16d417b433f853a 0x7d41c880f30096) (w 0x2c5c19f8934869f 0xcfc258893c867f 0x24d214ec939053a 0xaf40a8833f962a)) (q (w 0x23fa1b8caef11fe 0x126449a439582a2 0x2bbc1b8829d072a 0x17c47f43719272) (w 0xec65778938872b 0xd84376839b1551 0xfc32e829d1242 0x24d214ec371054e))) (q (q (w 0x1d6c49580130ea6 0xec447f829d127e 0xdc495429d9272 0x33bc49c439b927e) (w 0x12a449b429d853a 0x131c49a83bf1142 0xfc32e893f0dda 0xaf40fa8371054e)) (q (w 0xe521b8c939053a 0xdc43ad892b0026 0xcfc49c829d01e6 0x3ce49c829d057a) (w 0x24f43ae87570735 0x3ce49c8cef01e6 0x123420b83210899 0x16dc6a9429d88f2)))) (q (q (q (w 0x66437e83d4867f 0xa4c0518087065e 0xe1c05c83ed0772 0x11da043c80d14a6) (w 0xd1c35885e106aa 0x2409140a38a62 0x1bb4052412384b2 0x6661218a1a814b)) (q (w 0x18bc0cc8b151425 0x289c1b688a7109a 0xfc5108cef0eba 0xdfc112406180c2) (w 0x18603089d502e2 0x247a0ccc7531441 0x186510806115de 0x81a112c3d90315))) (q (q (w 0x20740874207946e 0x29740514207840e 0x178458f808884b3 0x207451b8a5d0d0e) (w 0x9ea044c3691a22 0x122149c3870de6 0x184172432f812e 0xf0400989d50aca)) (q (w 0xb960f4849080c3 0x1860cc80611425 0x14fc0ccc13501e5 0x1c21a3c57b0b22) (w 0x1aba038c0bb059a 0x22a443a87c500a6 0x188c33f86d11142 0x2bd41698bc88177))))) (q (q (q (q (w 0x31fc2bd81c9039e 0x3cc09a8eab043e 0x19547a980bb1886 0x23ac4ef865d0cb6) (w 0xb4e23883468177 0x21d43e280530d51 0xb4c38a88a11152 0x23ac4ef86ed0176)) (q (w 0xe44311867f0da2 0x1bb4169871480a7 0x34fc4598a5d0d3e 0x255450a839100a6) (w 0x5b45e440538dda 0x2bd457d81c905ca 0x4d410f8eab07ba 0x2ee2bd859101e6))) (q (q (w 0x228454e80a50965 0x2ec38c80a580c2 0x2ee03086ed0cba 0x18437680a50e29) (w 0x6342498af2814b 0x3ca09ac135043e 0x4d61a381350b22 0x14c09a80bb0149)) (q (w 0x1c4c3af807100c2 0x1c620087c880a7 0x14e0298aef1419 0x296c0298d190dcd) (w 0x2f8a029c55b00a6 0x14c03080371d9e 0x2ee58783e6814b 0xdc4e9810702ed)))) (q (q (q (w 0x3f4217410780c2 0x2942ac8053020e 0x2cc40ed8a1480a7 0x28a029c05315de) (w 0x1482051c7f51142 0x14c11240a599fa 0x162438f40538ab6 0x41e0d8805281fb)) (q (w 0x1d7403080371291 0x255c05387290eae 0x4d6329865d12b6 0x39bc12083af1079) (w 0x255a0bbc957154a 0x12e44aa41b19cde 0x3cc4ad86ed03b7 0x20f413e8ccf034a))) (q (q (w 0xea41d380430362 0x5dc4a9803f026a 0x69639880531202 0x20f466781db01e5) (w 0x1cc40298901026a 0xfc0d2855f0df2 0x255a09ac17712a6 0x4d61d3813504f2)) (q (w 0x255c37080a71f49 0x4d44ad875d074e 0x375c4aa41358362 0x5dc4a983a90206) (w 0x18425d855f0de6 0x191429d41a5826a 0x3d8c17e82b30126 0x6944ad8b4b0eb2)))))) (q (q (q (q (q (w 0xfc09a80610eb6 0x2dd4030409382ee 0x4c2108900826b 0x5dc4a980931292) (w 0x1ae039806a8127 0x14a0a0c14101e5 0x1ccc53741778e62 0x39542988b58834b)) (q (w 0x22b41278a450ffe 0x1c7c1e182130402 0x254c32e85890632 0x6c61b2894512b6) (w 0x1fc401382610875 0x1c7c65a88ad103a 0x94432e83650b12 0x110c35f8dfa804f))) (q (q (w 0x28dc06e41db834a 0x80632e80fc81bb 0xce418385010d59 0xb5c112c4370662) (w 0x14c41f987890b32 0x22b43ff87f107f2 0x10ec22181d50402 0x22f406e881d110e)) (q (w 0x247432e8365121a 0x4a609489cc8403 0xf141e382a503c9 0x282c0ab89a083cb) (w 0x224c7178c1e8483 0x24744d4811904a2 0x986508895b1432 0x3ca093c12713a5)))) (q (q (q (w 0x168407942798b3e 0x119c0818f46854b 0x9ea159c5ff0756 0x15bc54342d384a2) (w 0xc3c0f4842d180e 0x146413182770596 0xb6601c81f505b2 0xd2a17ec6ed05a5)) (q (w 0x1b1445085bb0aa2 0x7260e480f28633 0x135c3fd87ef0999 0xf445da81930702) (w 0x6220c9c361070e 0x3aec29c41898cba 0x119c3d6886902fe 0x154c08983151c5a))) (q (q (w 0x73c0794331840a 0xce679d80f2839f 0x1821a3c11111c9 0x12720bbc1770b66) (w 0x18d41e5807703d6 0x43c4d289570ab6 0x2be4206410f9f52 0x19743108ac28697)) (q (w 0x78401f8af300be 0xd2c4ab8369087e 0x2a7c27f810f131a 0x207443488871686) (w 0x278c17d81951d32 0x1034506859111de 0x1672087c9cf0416 0xffc0304195852a))))) (q (q (q (q (w 0x2bbc48a41e1806e 0x283440e8a5705f7 0x16c21a5c1e112a6 0x1aac5c58d790982) (w 0x207c3ec881b14a6 0xd5668988210f8a 0xd5402882410779 0x132c25787850fce)) (q (w 0x2ebc38b85e10d7e 0x3d7c3f5843507e2 0x1c7c2bf8b1f06da 0x294c4ed865d14ba) (w 0x2bbc48a8d131036 0x7844a98a0d0696 0x59c13f40519342 0x2454044898900a2))) (q (q (w 0x28344ed88e715de 0x7844a9803700c2 0xd2c52e836d01e6 0x28440738a0c80a3) (w 0x14601b805100c2 0x2240308c7115c5 0xdc50689db11ce 0x254c028803f1312)) (q (w 0x14650682fb03c2 0x39e33c868115b9 0x127c264858706f9 0x2c00385610dfe) (w 0x59e0c089ba800f 0xc1a0c0c70d05cd 0x162432e871f1602 0x1f84175818113d6)))) (q (q (q (w 0x110c1f584ad0f0e 0x2c5148e5505ae 0xd9472784ab0946 0x3b044f5400b870a) (w 0x18c47568e190a96 0x2904633894b13c6 0x78622b845b146e 0x28a41f6800b0abd)) (q (w 0xdc03081e1103a 0x29e451e84f48017 0x18ec18387e90fda 0x195c356863f0c7a) (w 0x2e42c384fd0b9e 0x3bec1ce41e1870a 0x13ba120c3f90a62 0x9fe18183010cbe))) (q (q (w 0x148c0038d3308d5 0x774068854d14f2 0x8cc17082370a92 0xc004824f04fe) (w 0x393c43480b90026 0x1e94416838506ca 0xe1fa83f7086e 0x9fc27784a505d5)) (q (w 0x1e23f87e116a2 0x195c183863f0d59 0x14a42e8850d01e2 0x48404180310a56) (w 0x7843f08b51000e 0x110c250847f0f0e 0x1ff43bc83651c9e 0x10dc12087fb0fde)))))))) (q (q (q (q (q (q (w 0xe141fa83f705ae 0x287c074815c800f 0x95c12887690362 0x78401b8003000e) (w 0x393c250847f0f0e 0x1ff43bc87f5110e 0x229c01287fb0fde 0xb5c21b8241147a)) (q (w 0x110c1fa838507ee 0xd9402882a70016 0xdc030855f0302 0xb5c21b400387d6) (w 0xfdc0018a370482 0xe1451483ed07ea 0xe02882a70016 0xdc0308181085d))) (q (q (w 0x1d5c17180ae800f 0x1c004c201009a 0x10d41f583ed0abe 0x18415380510026) (w 0x1d5c2a04031806e 0x1c2ed82010af6 0x14140af80b50a9a 0x4c04e80bf0426)) (q (w 0x1842af82a700a2 0x10d40044007806e 0x101450f40098026 0x20e15383fd00da) (w 0x92c1a483830e99 0x56c50c87570a82 0x20c148843703a2 0x157c0fd80070012)))) (q (q (q (w 0x40c01b80610172 0x93c3b287a3148e 0xc42c0858f0a62 0x3ea4079839d01ba) (w 0x319c1c2800b0482 0x14440e8a3707f2 0xa9c001882310de 0x39440f38c6a800f)) (q (w 0x32c50c40098eae 0xdc03080090362 0x13da004c051054e 0xdf45178557067e) (w 0x1d5c569854b0446 0x12b40048201009a 0x76404384fd0522 0x1f440188581000e))) (q (q (w 0x1ee43b2877101ba 0xe7412080f3049e 0x3ea41fc8c670a62 0x215451b8a4110de) (w 0x206c40e8823101a 0x18400984350006 0xa9c0058385006e 0x37c1e3400380a2)) (q (w 0x9dc02a4007878a 0x2e3ab80608013 0xdc018c43d00c1 0xb2c1878014809b) (w 0x4c026805080ab 0x4c2f68050809b 0xa6466080548107 0x4c02881710a2e))))) (q (q (q (q (w 0x18401580830206 0x4c0288c07006e 0x14429a8ae080ab 0x176a041c0550026) (w 0x21bc62a83091076 0x32bc31b88550fd6 0x95440d881d1046 0x3d942a882d90ca6)) (q (w 0x7ac6ef82111a26 0x382424082491432 0x2e401c83cd0c5e 0xac4009805102e2) (w 0x184015836913d6 0x20c02a857b006e 0x287c009805108e2 0x4fc15082e480ab))) (q (q (w 0x3d6c09c857b01e6 0x347463d881d0abe 0xda408182111a22 0x14401b80610056) (w 0x4c02885550026 0x5c02e832e8107 0xa842a5806b02fe 0x1ebc2bd80f30a7e)) (q (w 0x207c1248f5b0272 0xda46898b27103a 0x3474041801300a2 0x84401b80610056) (w 0x19740ed405d8abe 0xdc030802b06ba 0xcb400a40878422 0x13a04ec2b909d6)))) (q (q (q (w 0xf8c1f58cc71d22 0x92404e86530622 0x89c06c80e10092 0xf740e681e3112a) (w 0x10d428b81e9012e 0x654150821102e2 0x157c386811101e6 0x20c043803700c2)) (q (w 0x14f402e801300a2 0x126041801300a2 0x18401586531d15 0x29745bb404f806e) (w 0x344434b8087903a 0xb6c17783530492 0xbd400b8097009e 0x15ec10882a100e6))) (q (q (w 0x167c0b885a5002a 0x69200ac01300a2 0x15ec00a8a57010e 0x44407982110092) (w 0x184015855f00ba 0x29146894015806e 0xdc030802b115a 0x2c742bd8e12802f)) (q (w 0x1440418015002e 0x278c04440158026 0x11c4028401791de 0x5602a80150026) (w 0xdc03080170055 0xf8200ac01500aa 0x13400a401785ea 0x1843ab8e50802b)))))) (q (q (q (q (q (w 0x5411e80150046 0x12651b82588057 0x35c026cf3b1cb9 0x22043178277071a) (w 0x53c48482a11d5e 0x2c1422183eb03aa 0x22f41b48049103a 0x8c030840b121a)) (q (w 0xac48e84350402 0xe34026404f802a 0x18c406b8eaf1102 0xa84027890104d6) (w 0x184015840b0402 0x13600a84350046 0x308c11681210ec1 0x1ffc1dc8531148e))) (q (q (w 0x1c7c45088ad14a6 0x2441c282bb0ca6 0x10a405a845906de 0x2e402683eb084a) (w 0x184205890d117a 0x24742c4851f0046 0x804027890104d6 0x13600a84350056)) (q (w 0x6bc1f7827302b1 0x8bc11883d507b6 0x29143b081d305ae 0x22b4090810d101a) (w 0x1bcc1d282091142 0x1342af8285070e 0x22f41008589009e 0x247421a80cd121a)))) (q (q (q (w 0x48a026c0150056 0xe743d087cd0066 0x29143ff81c7073e 0x301a019c387002a) (w 0xe3c72e85170b3e 0x2404318826b01ae 0x13402884350816 0x1c62027c0150056)) (q (w 0x1340288a3b09da 0xac48e855f0de6 0x7c1744055802a 0x1f8407580ef07b6) (w 0xe7423f8f31049a 0xb5c0e38b8d073e 0x203452287ff03a6 0x13c02a88a1115a))) (q (q (w 0x22f42af83870de6 0x54015891d121a 0x2431880d2803f 0xa8416f806b0276) (w 0x334205801f079e 0x54015891d086a 0x31a004c04d00a2 0x10d420581e90d1a)) (q (w 0x54015804d00a2 0x10d42058b0704be 0x54015804d00a2 0x173c35f8dc0803f) (w 0x19740ed80050322 0x188c259400586ca 0x247400f85af000a 0x2402680510056))))) (q (q (q (q (w 0x7e00a802300c2 0x188431880050b5d 0xac48e802300c2 0x1b92002c009002a) (w 0x7c31c8c930a5a 0x184015840b0e1a 0x14400a84350046 0x1892002c005009a)) (q (w 0x157c1c386f305a6 0x1340288009000a 0x2bbc00a802b123a 0x261358c0a800b) (w 0x2e41cb8bad0005 0x196c0eb4003870a 0x2db451d83bb0aba 0x2e41f686f3074a))) (q (q (w 0x1fd44068a53070a 0x7e6118a3d114e 0xe141b280250d2d 0x28f440f8e55114e) (w 0x1444e540239846 0xae7208052804b 0xd5a026c0511d9d 0x86c029404f84e2)) (q (w 0x1560fa80ec80a7 0xd6202ec71114b1 0xaf41a7406b84c6 0x6009800080e7) (w 0x912041c54f0559 0x1b6c14b40878172 0x2762a682888113 0x292057c3b50555)))) (q (q (q (w 0x1c3403040a58df2 0x31e3848060816b 0x182065c70b00c1 0x109403040cd8eb6) (w 0x34e20a806081a3 0x18206bc42b00c1 0x107c03040d9883a 0x386214806081bf)) (q (w 0x182074c42700c1 0xb1403040ed8b86 0x3c63a7806081df 0x182086c75100c1) (w 0x1d5403041118e9a 0x486398869480c3 0x10ca091c73103fd 0x68407941398e62))) (q (q (w 0x56e0db80f282b3 0x3ca0afc19d01e5 0x6e40794171837a 0x6060d180f282ff) (w 0x3ca0cac5a901e5 0x264079419d8b4a 0x4ce09980f28133 0x3ca095c12b01e5)) (q (w 0x494079412d825a 0x6862d380f2824b 0x3ca0d1c21f01e5 0x88407941a5843a) (w 0x6c60e080f2835f 0x3ca0dbc1bf01e5 0x4f407941b5836a 0x27b)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,864759853636362265),(1,93699573259311883890368557),(2,15368462389),(3,140750441922743),(4,1031448572636504108),(5,17249050750),(6,2150098839976533167854894152990724),(7,1153027620029595692),(8,810740302977589293),(9,5704785945),(10,4362510361),(11,1058450378587324460),(12,137449826304132),(14,128657491853459),(15,309504959495711182306547105820),(16,1134996176338190460),(17,309504959495693166807989125126),(18,14228652116),(19,38085775386720952402681897),(21,14295769241),(24,16980287614),(25,8782491351954994760708736866811910),(27,1040449),(28,1031441425945133208),(31,1482796),(32,1720444884563222575),(35,108312969625746),(36,126035128763685774618337286),(37,77682118004399246631510118),(38,141301472264276),(39,129757741392005),(40,14227767361),(41,12953264230),(42,125906229174374),(43,125907236061286),(44,11678236816),(45,106115691405456),(46,124259512311955),(47,1253478),(48,1126030763626053758),(50,1188963496839159812),(51,1188972292932182020),(52,59243416382305122873606277),(53,8560320698775344799788),(54,16980443189),(56,38387896242221662331117609),(57,1031433179272347750),(60,1053963273715228882),(61,1932121758463369233),(62,1135012122008674428),(65,12581071318170431037465),(67,26297272838392929216307208),(68,26297272838396777641426969),(70,117110136406169),(71,79724056453164),(72,86321394720812),(73,12148080680),(74,563000535318634521),(75,86321126219820),(76,112709404557340),(77,7859263339387531042968),(78,4685864854622608556061),(79,1720444884832018494),(80,17181736984),(81,124523971489167488149954566),(82,124830151195854801136443433),(83,16980599013),(84,4259869748676089639589028280855962115845038086),(85,2576175524623036476079224320720902),(86,41542594117089027558982249079561560108),(87,56829324607725831969399522327527874599),(88,17181614249),(89,131403519107230),(90,16845856894),(91,97318054649901),(92,974901),(93,1126002723395027095),(94,106115691372688),(97,262470491963644311155090112518),(99,16846250110),(100,66498890031611233592049800),(101,16846119038),(102,17248559230),(103,12544200349672429297683),(104,105015911309438),(105,106115691405438),(106,572004985593061401),(107,105015642808446),(108,106115691307134),(110,126035128763685774618370054),(111,106115691176062),(112,105015911112830),(113,8560050449808729817132),(114,62870636617056572025176197),(115,33551491928953644879429638),(116,105015911243902),(118,122610244640894),(119,131407411134566),(120,1153058959533785214),(121,1277980),(123,38386789365533937827520532),(125,10403119255),(126,208915598770261),(127,14228807835),(128,1062977070777671843),(131,1581209),(132,314467903028457977606989619206),(133,7010587002410225524839),(134,1153058958460043390),(135,68916594002280969645826068),(136,1153058959534047358),(139,1026904283628888117),(141,76169042007252774269919272),(142,11400479697453019504660),(144,131407344418943),(145,131407344033895),(146,84122639949852),(147,1135023667216056444),(148,116561118691414),(149,99515802738716),(150,117107988783132),(151,15302393983),(153,99516071190556),(154,16979796094),(156,7047494005754975993983),(157,729666712316706881),(158,99515802624028),(160,117110136283164),(162,819747502366670951),(164,147289833931099961059681947413956466250448253939901368188847439878),(166,129757741351058),(167,2535511670212811683752620710936582),(168,68725181423641),(169,17979716056043937216930537374348428948037598641649522439299078),(170,130307430506541),(172,102814740275228),(173,88521089064988),(174,414379549934395411),(175,102815008776220),(176,102266795630643),(179,435599316429372717346893733341821726244870),(180,86871620378770),(181,100065759912085),(182,1126019766160744492),(183,67404329779018469718769800),(184,121506437898268),(185,3763455571901743947810),(186,9298154425226368270468),(187,12953395353),(189,106115154387046),(190,1153027619761291408),(191,121506840666140),(192,120409073868828),(194,869297544702009446),(196,4686035973815725752340),(197,12886155328),(200,37782769078487609489334313),(201,5423967663625986813393010859673603400420425723700597076574212),(202,139103053651996),(203,163421989087109479419942584324),(204,117108257234972),(205,1026890542417682457),(206,121510330736668),(207,1463728159052103746),(208,139103053717532),(209,106113677860892),(210,88520954880028),(211,1153027620029538348),(212,124830151182344005140045879),(215,106113677795356),(216,121506840616988),(217,66498890031615633920401556),(218,88521089130524),(219,88520686411804),(228,990879889287708700),(231,990879888884989980),(233,96725650673923516201844767),(239,115464000900497403604779055),(242,855784545320042598),(244,117112149655684),(245,1630311),(246,6752265026435005194343),(248,824258248886648935),(249,139103590563942),(250,15369789542),(254,1126006022265561258),(259,37781367125938006959300614),(260,563000534916046868),(262,1130520068394278996),(266,314468205850091591984893730852),(274,4416048494804656798564505025364077106463637510),(276,10847144907794593128457),(277,129205368479907),(282,1071984269831225446),(284,783718705347731559),(286,16979787800),(287,8449581680389763965064),(289,12544348967910376710169),(297,106114751537196),(301,102765373127239085037625426),(303,125908376952995),(304,5111692161709201531160977801125933),(307,426028),(308,1044959371652808806),(309,125905424130092),(314,9445872513899271012539),(315,125905155432492),(316,121510733455388),(317,4612235486722341052452),(318,8412471993069535789101),(321,6267579042080597221749969144684572),(322,208915598581819),(323,792727003912568876),(326,684616970737983512),(327,66796398543516287046688788),(329,562982392571469860),(330,102816082649132),(334,1153027619761102892),(335,562996686625349652),(337,100616253931622),(338,139103053766684),(339,1474612),(340,783718705347706983),(343,175926222888989),(345,6896593738639138277090156497010773),(346,100067035111527),(347,97318121644076),(349,1062946280089681964),(350,15638241382),(351,140754468774108),(355,139104127393836),(357,130307497500716),(358,106115154387097),(360,115464000900497403604779039),(362,31435871586986662495100969),(363,21475368977),(365,1062946280492335148),(369,140754468823269),(374,96218744381484),(375,1062942981554798636),(376,129204361715756),(377,102815814148140),(378,129205167022124),(379,129757741351014),(380,129757741686886),(382,4686035973816061370409),(383,106114751733804),(386,391859900516638745),(389,97318256025644),(390,97318255829036),(391,130307900350508),(393,97317853175852),(394,309521886043736398336889167897),(395,130304007315500),(396,7728172531478509678687962001727513),(397,139104127639596),(398,8707894633220663484460),(399,1135037413930401837),(400,106114751782956),(401,1126002723462176812),(402,1134990677504598040),(403,15237582619218283257894),(404,216059135696900),(405,10920940895137379459110),(406,129205368479788),(408,4706009290086177903895112187093017),(409,208923115102267),(411,995408229403279404),(412,120409275457564),(413,1044961022464073892),(418,70126036357782601903390822),(419,11363433064927097757721),(420,1153060609606934746),(429,106114751643692),(431,869299193029853228),(433,170982447480891),(435,105556404969513),(437,2097254),(438,208915598254109),(442,125357210869805),(443,8449590663947169660972),(444,1126004372997955628),(449,14967087262),(456,15369699430),(457,314474552304946820048654467092),(460,169328347652115),(465,17181614182),(466,563000534916046884),(473,129205166882860),(475,1396149973036613654),(479,1711436586065690709),(481,4612100379833232891940),(489,1026913085091373101),(500,125355600715879),(505,983017480915911197966488092676),(508,1387155418031431685),(509,14496899174),(510,15637200936),(513,1253462),(516,1026937266829991957),(518,125358554218648),(520,105561103065152),(521,129203489095812),(525,15301795943),(529,3137877),(534,128657491853511),(540,100616656568422),(544,17181638758),(546,16980123750),(554,7010605021756537372775),(556,954868686333870134),(559,108312768168068),(560,109412279795844),(565,178125984538628),(566,1062975418288357420),(569,10920940890739064381445),(572,1153027619761160236),(575,1765436344710070278),(578,8376949638745488793423362256371778),(579,572025877991497753),(581,13577366645383625023529),(595,1837526928123854914),(596,1022608598485762101105258061909),(598,1765446791144415238),(601,1744998),(607,7010587002410225647719),(615,12544182333624451440660),(616,262470491963644309505084358662),(618,14611532742964030554178),(628,1387155418165714969),(632,51176616607988650182734148460234194948),(637,8560266639634079228068),(641,1724925390486937625),(643,14027423888),(667,131404391702703),(672,140754468700347),(673,103367511405016791359414303),(676,1396146124611698710),(687,1523770),(689,130857252995174),(691,100067705274396),(692,129757741613158),(694,26296534919090384597655577),(697,1062977070777532518),(698,11437445226701668032534),(699,16980598842),(702,4612077878327904739353),(705,12885426200),(713,4612172457769041379369),(738,14967062686),(740,2398355982999265525792),(752,25502392427),(801,1044941227764777105),(839,103367511405016791560798230),(848,96768365985945),(923,4686035973815121715225),(937,1876181),(946,14499438098204019703812),(947,1825580282690812405835944039596036),(955,3481897),(956,3514709),(965,3350797),(968,1932066781808173068),(972,138546988941407),(994,3481969),(996,38387896242223311598559273),(999,3186983),(1007,3547433),(1008,3219755),(1016,3547437),(1017,3416379),(1023,3547445),(1029,3547447),(1030,3383611),(1031,3219781),(1059,125355198398596),(1062,3449173),(1064,37782916756040584928665625),(1066,3383639),(1074,89070240825430),(1079,3514721),(1082,3383655),(1084,864780198695960640),(1094,954852191243370580),(1103,10330573020586223763473),(1112,38386604889073358637252633),(1187,1396185707433091110),(1300,175926223028269),(1307,3416373),(1309,208915598770235),(1310,3449141),(1312,3416405),(1314,3547457),(1321,3383607),(1326,3416445),(1330,169328750534676),(1332,1482773),(1333,1908838),(1334,869295345074593936),(1338,886458763938104537794700689430),(1342,990910679572750483),(1343,208915598639149),(1358,3383679),(1361,52178243294709244506054344116218904602),(1362,14295670931),(1364,38387896264763852340985897),(1365,4612235518062315241520),(1366,100616119697552),(1399,1876121),(1400,12544177830023884120084),(1401,1900697),(1402,990912329042010260),(1404,1384601),(1405,1130524467246309524),(1406,12148088995),(1410,175926223028265),(1415,12215083159),(1416,1044961022799683748),(1417,16980443329),(1419,1745065),(1420,37783433354926297895436300),(1422,208915598639163),(1434,137454658732236),(1439,26599504347338682325344261),(1440,106115422937238),(1444,1585317101982449691),(1447,1022438076189417620),(1459,125906229469332),(1476,208915733127276),(1478,1441187618846269481),(1479,169328750534692),(1480,1720444883556819006),(1486,14093884494345342271571),(1489,1126006022265561242),(1490,1387155418031357977),(1496,562985691509088301),(1498,1387141124380270633),(1507,3514649),(1509,11437512782895236112425),(1512,102761941677051505598177305),(1513,1531270608053313561),(1516,175926222913565),(1521,2097305),(1523,10921224649951651635236),(1527,15369412777),(1530,12544348967910376906777),(1543,100616656674968),(1551,1387138925356941332),(1556,12544348968460132958228),(1589,1026913077574344741),(1610,954846687443263509),(1631,141304223744064),(1636,1053962173263904832),(1641,86871620378773),(1654,139102985896000),(1662,572013781484757033),(1670,100616455258261),(1686,17181605972),(1691,1531273906991308820),(1696,7822230224806176006290),(1703,69827377684565),(1726,104465886912675),(1743,562999987106652228),(1749,572004985391734809),(1750,871613163358842760323907887129),(1753,12544200349122673451028),(1765,562996686625349657),(1769,1720444884832075863),(1773,572025879065370665),(1800,2097365),(1810,2393557092557860895820887300947988),(1820,2393542227302386202213211216969736),(1821,140754468831467),(1825,16980287681),(1829,140754468692181),(1830,128658163056844),(1836,2097321),(1841,391859900382593053),(1847,15369412771),(1870,12987070829527897972761),(1872,120960574963860),(1897,4612068856834864480281),(1905,99517144924293),(1912,15906513040),(1916,208915733127213),(1919,1031438677166071941),(1926,1026920231715643420),(1929,104465886830744),(1932,106115422937254),(1938,66498742336049359281422377),(1944,119988322805682997972582406),(1956,129205166956698),(1959,954855488503128104),(1962,102762089264516544363667481),(1964,140754468831419),(1968,140754468946125),(1986,562997787881807901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478316 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ca09fc13f01e5 0x6ec07941318262 0x25e04b80f28373 0x3ca0ddc1c301e5) (w 0x86407940918122 0x6fe10b80f2837b 0x3ca0e0c1cb01e5 0x6ac0a340f3838a)) (q (w 0x52636c8148828f 0xd3409086450201 0xaf41348235068a 0xa94664410183ea) (w 0x29c15f8f6105c6 0x265c08489cc814f 0x4862c189c311b2 0xe9c0f68bef139d))) (q (q (w 0x4860c581210752 0x1aaa0d5c305132d 0x1f7c3e282c302a6 0x213c529885510ea) (w 0xa2c311884910a6 0x54c5348db282a7 0x273420881f1132e 0x32fc4e9865d0b12)) (q (w 0x160c0c589c311b2 0xfc1b382b10242 0xedc0a48a748387 0x294c42a8875178e) (w 0x52614587d70fba 0x162408181531b65 0x29c4e983ad0cba 0x5241618249139e)))) (q (q (q (w 0x265c0d5828b02ae 0x70c4e6841103e2 0x236415883670c46 0x154c01f818b1386) (w 0x4ac43c41ab8b06 0x41d481c3827a 0x2bf472c8cbf13a6 0x160c09081ab1292)) (q (w 0x51c053831e8243 0xd1411a801b0c8a 0xfc0c584410912 0x11427181f5057a) (w 0x32fc322831e808b 0xaf401f8101046a 0x12241c840a783ea 0x15c2718045014e))) (q (q (w 0x48428f82bd0ae6 0x2732022c9cf0752 0x11457e81c3060a 0x1162c189970752) (w 0x3e400081f313a5 0x613281c310f2 0x160c0228043139e 0x160a022c3a90242)) (q (w 0xe9c02181210002 0x3d421c40018752 0xa8c021827d10f2 0xea402283a70002) (w 0x6090803f0316 0x116000806d12fd 0xf92053c1511215 0xeca07ac6cf01fe))))) (q (q (q (q (w 0x18bc02240f982b2 0x62c0534045939e 0x1144e9800112fe 0x43a980248003) (w 0x35405785488003 0x215452981570b76 0x151433b8b9c808b 0x55c2dd8551008a)) (q (w 0x11654e88550172 0x29e05a80d100c1 0xbcc0b6818107cd 0x125403a8506815f) (w 0x44e740758936 0x3fe13c8af48003 0x4060e0830d07c1 0x1cba090c0910381))) (q (q (w 0x10c0a3418b832a 0x10e1d383a907a6 0x31e06580c71c99 0x32e06f80d900b1) (w 0x13c2009c01300a1 0x36605c81df05a2 0xe144df81851351 0x1f3c1144147870e)) (q (w 0x307c1de8829066a 0x2cfc3ff880b08d6 0x224347808710ba 0x21e08c850b02ae) (w 0x142c5e884cf0651 0x2c440338a110efe 0x5e41248029018a 0xe1450f8e39183e)))) (q (q (q (w 0x2f1c4018a41146e 0xa60ab85491012 0xaea033c29507c5 0x23c27284dd01ca) (w 0x23e04a8a1e8113 0x3d8418d82a51c99 0x103204ac7290e56 0x19a062c1330282)) (q (w 0xea2033c0b501d2 0x211a062c435018a 0xf1a072c26d04ba 0x43c50f417981a2) (w 0x144081800b0a9a 0x35f404683ab17c6 0x23601b80c5086a 0x23442381370751))) (q (q (w 0x10fc1f583c702c6 0xfc1b280c50416 0xdb409a8a1e811b 0xfc046881d14ba) (w 0x287a046c037018a 0xfc01b836d0062 0x110c40e8a5d018a 0x23448c840d0406)) (q (w 0xfc1b280c5086a 0x287c2c8808e8063 0xc60188a14811b 0xdb44568a4517b1) (w 0x31409a8365143e 0x287a047c03f006e 0xd24088413586da 0x150472580e10706)))))) (q (q (q (q (q (w 0x10d4206808d04ea 0x26942b6855f016a 0xd9404789190062 0xc601b80c5007e) (w 0x2852046c00b0269 0x207452e808d0062 0x246410183650886 0xfc0628037011e)) (q (w 0x188410a8a6a8063 0x269420b8006811b 0x6f40d78059011a 0x33b42bb8b131e4a) (w 0x924389872b0a82 0xd843ae81410266 0xea409580e512ae 0xfc01889cf074e))) (q (q (w 0x2366868138800f 0x2343ae83830221 0x2dc1a087290c8a 0x113c22987031e92) (w 0x6540dc81b11c9a 0x39411d8007054a 0xe9c099812b1e1a 0x273c3ae803f0752)) (q (w 0x52416140078062 0x29ac50a828b02ae 0x152c31089e311de 0xc408389ce811b) (w 0xc472189ce811f 0x23c003803f0086 0xc44e7875d1cb2 0x21442858a14800f)))) (q (q (q (w 0x283409580438aa6 0x287c32e8aa50752 0x5dc48c803f000e 0x2832047c031139e) (w 0x3b8c0a1813d0086 0x2bf40478919108e 0x197401889cf02ee 0x10e01f8007143e)) (q (w 0x1aac33f80cd0dc5 0x23e2aa84b30c46 0x23c50682431429 0x21343e281071232) (w 0x273c1b688a71152 0x255c1b0865d0062 0x1c50f803f0086 0x24646d68a14811f))) (q (q (w 0x2154426886f020e 0xefc45088a71156 0x197401889cf0dda 0x3160038a1f007e) (w 0x2340a9824904b5 0x7c420d850b134a 0x41c5358919142a 0x33437186e10a96)) (q (w 0x23bc5068589018a 0x255c1b0865d13c6 0x1c50f803f0086 0xea2003c031139e) (w 0x1e04780070282 0x5f2018c1af00b1 0x11e40de81af06b6 0x23604b88468087))))) (q (q (q (q (w 0x23e0ce8099039d 0x1ca204bce631429 0xe1c04b40c58e0a 0x62c7ac89bb01cb) (w 0x1c4c680c51c9a 0x1c072898c820f 0x1c9c365807881cb 0x39340838a0d0b46)) (q (w 0x36ca062ce3b018a 0xa2c19541078106 0x1c1404b80948223 0xb1c7268e4b141a) (w 0x26941c280c50636 0x25e003898d053a 0x4ce00381171319 0x26945d180e51375))) (q (q (w 0x1cac04a85710266 0x39347258a0d0e0a 0x25c062831b058e 0x1ddc08883a2812b) (w 0x1c4c683470ff6 0x1b2c3818078812f 0x283404b81a10e56 0x25e4ab89190266)) (q (w 0xfa41d181171419 0x25c072c007131a 0x254062815517c6 0x26ec2858192812f) (w 0xcac1408f19142a 0x1ddc44f8d3708e6 0x1ff43fd8bc70ef2 0x278c4778119174a)))) (q (q (q (w 0x1b8c2a58007131a 0x2832088c6e10c42 0x269437181110aaa 0x31ac0628653012e) (w 0x26345f18919012a 0x41a04ac957000e 0x34c07840978232 0x25672c8094818b)) (q (w 0x252083cb171419 0x5405040958eba 0xdc0058007131a 0x114a04ac095139e) (w 0x2072050c0df06b6 0x211a024cb050092 0x6040ac813f02da 0x4460488121039e))) (q (q (w 0x7240e781590119 0x4060af8100811b 0x16c08883df0241 0x4b409f88468223) (w 0x2852090c08d022f 0x263423c89a50afa 0x246404a8a1f000e 0x1132099c0cd034e)) (q (w 0x31409981bd0166 0x33450680b501a6 0x113c06f835a8167 0x31606681a308a6) (w 0x246427480431349 0x2c7445687ff018a 0x263406680b31376 0x287c5068589000e))))))) (q (q (q (q (q (q (w 0x273a059c9cf012a 0xd6c226400f801e 0x28346a78a14818b 0x25450f80b301bf) (w 0x22417981748167 0x6040ac85ab066e 0x22604881cf01e6 0xd6c726815f002d)) (q (w 0x11440908279033a 0x16200bc0b3139e 0x6bc0de806780ce 0x2d40698379002e) (w 0xac4e74017939e 0x2844e740d38166 0x15ec1b185748143 0x28540e480ef02ae))) (q (q (w 0x43407681ef1c9a 0x263404780c701e2 0x2cc04a8a1f000e 0x255c1ad80171376) (w 0x31e4e7845105fe 0x1e2c164802f0115 0x134425380630f22 0x1ddc4538bcb0bc2)) (q (w 0x1ff43fd8a3d14a6 0x29942c6857f0fea 0x74406381030412 0xbfc1ad895701ca) (w 0x2694050845106a6 0x2e44f188ef08f2 0x263400b89bb139e 0x246404a8a1f000e)))) (q (q (q (w 0x32c062401781a6 0x273c00b81af037a 0x285200bc9cf019a 0xbe00b83eb01aa) (w 0x18e4d28dab1429 0x246400b89cf08f2 0x3e00789bb01a6 0x6f41ad805b0899)) (q (w 0x22e4e7800f035e 0x393412482f1050d 0x9e40ce81bb074a 0x287c003898d0af6) (w 0x18a050c0b3012a 0x68c48c80170086 0x22c4dd89cf001e 0xac0178918801f))) (q (q (w 0x112a017c0b3139e 0xf84021c15f06b6 0x9e472682f5005e 0xbe4e780b3011e) (w 0x72411581811c99 0x23c01781210222 0x10a017c0b3139e 0x2640ce81c10222)) (q (w 0x2bc388870f1c9a 0xba021c0b3139e 0xbd40fe89a5022e 0x9e40ce8e4d0e1e) (w 0x2cc4e780430242 0xa1c2aa81b2805f 0xf840bf815b036a 0x6bc0de8059052a))))) (q (q (q (q (w 0x273c01784470892 0x1d9a017c00f0166 0x141410783db1692 0x255c12680d9001a) (w 0x2a402083eb06be 0x2a743ff886f05a2 0x41408a8637101a 0x393445088ad1156)) (q (w 0x9e458e8209074a 0x2e44f188ef0af6 0x26ec1c380170dda 0x287c003898d005e) (w 0x273c0158919012a 0x2f41e3400d8166 0x285407d8dab134a 0x340e781c90122))) (q (q (w 0xbc4dd8017011e 0x2cc4e7802b1232 0x255c03d81c0801b 0x2fc05e835f1e26) (w 0x1042f089a509a2 0x2a74453828305a2 0x15ec2c6857f101a 0x8243fa87fd147a)) (q (w 0x2464006810314ca 0x2e44f188ef0056 0xe1c00b80b3139e 0x1c4c6802f1376) (w 0x26ea006c095143e 0x3c224802f0142 0x340d781bd00b2 0x26c7504041939e)))) (q (q (q (w 0x246450a8dab134a 0x229c19982da8087 0x29944238a3d05da 0x40c096813f036e) (w 0x25450f8007131a 0x112401789bb0166 0x6bc0de8059001e 0x10a031c9cf001a)) (q (w 0x10403189cf088e 0xbc4dd800d0346 0x5c05989cf001e 0x255c15b8088801b) (w 0x384074804900b2 0x287c4f188ef07d6 0x144003898d012a 0x2c3c0c1400f801a))) (q (q (w 0x24404480f301b6 0x16414a8336802f 0xbe0c0815f0b56 0x184177803b02dd) (w 0xbc02c8343067a 0x5c40af8159002e 0xf940c085ab09ca 0x2b40344017816a)) (q (w 0x5c19183e300b2 0x16ac42384e109ba 0x6040ac815f02e2 0x254007808d07ca) (w 0x1c4c680151232 0x3e05a80af001a 0x3c0988125108d 0x5448c80b5015e)))))) (q (q (q (q (q (w 0x3e003898d001a 0x74c03b814f12ad 0x156c4068a45031a 0x82445088ad0206) (w 0x26ec1c386f3050a 0x23bc0288589001e 0x246404a8a1f13c6 0x1c4c6800d002a)) (q (w 0x2ec068832c801f 0x23c72682f5030e 0x15640cc80ff016a 0x3400a8919001e) (w 0x2a8a00bc007131a 0x93423f80eb0fc2 0x74c16b8167171a 0x18dc4068a450066))) (q (q (w 0xe9472688a1115a 0x15ec0ce8b1d0412 0x147c00689e311de 0x1bcc003898d070e) (w 0xbe04a8a1f1376 0x63401784930a7d 0x156407f801715e6 0x5448c800f0332)) (q (w 0x3e003898d001a 0x3c0d281bf00cd 0x263400680151232 0x1a844ab4017800e) (w 0x74c221814f06a6 0x22b4124880d148a 0x162414283a51142 0x5448c89e311de)))) (q (q (q (w 0xe1c00781f9001a 0x26ec3798007131a 0xce04a8a1f002e 0x211c14082ed048d) (w 0x7c01e85c90492 0x278c4d280c907da 0x2d3c53e8095143e 0x5448c81990a7e)) (q (w 0x7e003898d001a 0x7c06b853700c1 0x3fc0178afb0b8a 0xcc50681990ab2) (w 0x6fc02c80171376 0x246400781f9034a 0x1c4c6800d002a 0xf0a006c00d006e))) (q (q (w 0x342c4817718d6 0x1c4c68095143e 0x3e50689a5139e 0x23bc06e88030005) (w 0x269404a8a1f13c6 0x3c5068007131a 0x2be46354003801a 0x344f188ef0046)) (q (w 0x1c4c68095143e 0x2694001802b139e 0xd8416a83a28007 0x544506895701ca) (w 0x287c003898d1232 0x283406680b1012a 0x246400a89cf02a2 0x25450f800d0006))))) (q (q (q (q (w 0x3e4d28007131a 0x25450f82fd12ad 0x3be450f4017870a 0x5c4c6401f812a) (w 0x11450a4017800e 0xac4003898d07fa 0x19fc6e98a148047 0x7c4508a9d0046)) (q (w 0x3400b80031232 0x287c00786ed134a 0x3342274003812a 0x34401380010346) (w 0x5441d289191376 0xc04a8a1f0b12 0x1c4c68c6b12ae 0x1714053400f801a))) (q (q (w 0x5e455581650cee 0xa4c0c889bb0d7e 0x2bcc32e80ff0c42 0xc04a8a1f0ab2) (w 0x255c006835d18d6 0x263400a89190332 0x5e0078a0d000e 0x3c50680cd1c21)) (q (w 0x892007c017139e 0x1fc41fc83f30f12 0x57445685430ffe 0xdd438f8a2905ae) (w 0x273c285854d0cba 0x221c48c82cd0806 0x3740a8881d10ae 0x2e44f188ef0b12)))) (q (q (q (w 0x263404a8a1f001a 0x5e0078003000e 0x5c5068b17001d 0x19200bc12f001f) (w 0xb0425984090182 0x3c643b282810efe 0xe2c4dd802d0fbe 0xa4c58c88ad0712)) (q (w 0xbf46ed83610312 0x278c477865d003e 0x287c00786ed0006 0x26346358957012a) (w 0xe00b800d000e 0x3648c8151020d 0x287c01b89cf02ee 0x3c003898d012a))) (q (q (w 0x23bc10340038006 0x287c0018957139e 0x278c003898d012a 0x5e0668be2801f) (w 0x24640a88e111419 0x1c4c680cd002e 0x5e0078095143e 0x5c007802b01bd)) (q (w 0x2462007c095143e 0x287c00b800f0336 0x100a007c003012a 0x283408f810f0a9a) (w 0x25450f8003162e 0x273c00a8919001e 0x3a001c007131a 0x3c006800302ee)))))))) (q (q (q (q (q (q (q (w 0x25450f8007131a 0x6b42bd81c88007 0xf5c38e8103031e 0x28dc3f98a5d14ca) (w 0x6c6a040078de6 0x3e0de8030801b 0xf8200ac0cd0dc1 0x1b44ad401782b6)) (q (w 0x7e07b8a188037 0x7a011c04d1a59 0x282a013c2050226 0x65a015c915090e) (w 0x268a016c2dd05c2 0xa541f0402f9ba6 0xa541a8403180b2 0xde01b80008067))) (q (q (w 0x3c9201dc1e900f1 0xd6a01ec40f088e 0x24402d40418202 0xa5400b82da8087) (w 0x6bc1ad805b00b2 0x6bc0f24017837a 0xa022c07d0896 0x18cc00140498c5e)) (q (w 0x1462388002809b 0xa02cc46f0005 0x180c001406184de 0x196165800280c7) (w 0xa033c4750005 0xc3c00140698bfe 0x1de5f7800280db 0xa03cceff0005)))) (q (q (q (w 0x8fc001407b9cde 0x2260a6800280fb 0xa01cc0390005 0x13c001408b96ce) (w 0x23617c8002809f 0xa02bc0570005 0x7d4001408f85ee 0x26e19d8002812b)) (q (w 0xa050caef0005 0x11b400140a78ac6 0x2b63a980028153 0xa058c25f0005) (w 0x15a4001405580aa 0x1ae03580028167 0xa05dc3770005 0x9ac00140bf863a))) (q (q (w 0x31613b80028183 0xa052c0a50005 0x14001407380e6 0x31e1598002800b) (w 0x9ea001c0090005 0x1415340098dda 0xfc064c001000b 0x28ec0d488a08197)) (q (w 0x2862068ca6b012a 0xc2069c9a91b56 0xc60d781bd00b6 0x18a01ac03508d5) (w 0x194046405980b2 0x23604d85aa80c7 0x6041f2804301e5 0x16c02040438e22))))) (q (q (q (q (w 0x1974054404184a6 0x103c19c409b8ca6 0x19c06280688153 0x3e402e8b3480cf) (w 0x25410680af111a 0x92404740698966 0x157c06880ab0ca6 0x239c4d08a1100d2)) (q (w 0x19c03184b313b6 0x62047c09514d6 0xc1a24019815e 0x1c44035842d08be) (w 0x29ac04a80190e1e 0x3e402e801c8033 0x1b9200cc0950032 0xc17f80c109f6))) (q (q (w 0x34a001ca6b012a 0x28a00ec119053e 0x22f44808a6b014a 0x7448e8907121a) (w 0x23c00c855f0006 0x29ac04a806300ce 0x1b92001c0c9054e 0x6602b80730912)) (q (w 0x28441c280090492 0xa9c53584b31342 0x5cc043401d8192 0x101c2c383a1045a) (w 0x20c08e802915e2 0x28640a388b1012e 0x25408c81511352 0x152c15882a70172)))) (q (q (q (w 0xc9453580c90dca 0x1e641304029803a 0xe1417e405782a2 0x15c48e89071202) (w 0x12cc001801d0052 0x3245358015054e 0xea2001c0c900a6 0x1184025401d8256)) (q (w 0x1ec372801d0826 0x154535809506d6 0x1842a580c68053 0x2134535809507f6) (w 0x19742c4871f114e 0x2d407a4057807e 0x164c5d883eb0abe 0x162432e80570126))) (q (q (w 0xdc012812708b2 0xfc04a80290002 0xe02f84b30006 0x2f9a00cca6b0031) (w 0x2e2405380c30d32 0x229c33b867b05a2 0x12144068a9d0eee 0x16343fa87fb147a)) (q (w 0xe1c1d28b8f0afe 0x282c4a980690abe 0x2e44ed88e71422 0x3340bd84b3054e) (w 0x924372854b0dc2 0x19c03180030032 0x15e064809514d6 0x2a4196842d0095)))))) (q (q (q (q (q (w 0x1b943708095081e 0x3b4c146404b94d6 0x12a43fa83a080bb 0x1be448e8a190232) (w 0x12c2af838700ba 0xa9c04a806300ae 0x14c53586e1019a 0x32400180190492)) (q (w 0x2418c87168097 0x284448a8a0b0dda 0x262598a6b012a 0x15e6a78151122d) (w 0x2d0402280b702d1 0x1fd2022c00302f6 0x157c37c8bb50952 0x15c00d8a19008a))) (q (q (w 0x11c05986530012 0x64124804b0022 0xa9c04a80530546 0x29ac37080cd02f6) (w 0x4ea004c0c90006 0xa400082a3003a 0x24001805f00aa 0x284439b89148007)) (q (w 0x272004c0030966 0xe4c48e8a19040a 0x325412480090b16 0xc25980530032) (w 0x152c37080cd054e 0x2842004ca6b0dca 0x33400184b30056 0x4602f8a6b0dc2)))) (q (q (q (w 0x16fc235802d033d 0x33c74e83150a1a 0x245c475830317a6 0x1fc4426886f13be) (w 0x353c03f8081010a 0x2c6445688a71156 0xfc04d86ed06da 0x2472014c58b00be)) (q (w 0x442c58029004e 0x924030809306c2 0xfc001805f0032 0x1b942a586e1019a) (w 0x2004ca6b0012 0x29fc4568a45055e 0xc01285970196 0x12cc004805f024e))) (q (q (w 0x1b82004c4450007 0xc00480370016 0x19402c400394d6 0xca004c0c1009a) (w 0x6f4007805b06b6 0x3c1af400b835e 0xb3c321829b017a 0x4602682ff0182)) (q (w 0xa00cccfd0005 0x2403a402783d6 0x1442aa80270072 0x1c45940098092) (w 0x16c04f855f02c2 0xd7c321865307d6 0x12400880c1017e 0x16aa003c0030dda))))) (q (q (q (q (w 0x9e07980430132 0x1c014c11b12a5 0x1152015c2a70012 0xa7c2af802b081e) (w 0x1c48089530232 0x1e0018009054e 0xc2c0fb856b0119 0x57c01383e102d6)) (q (w 0x2682013c35b0082 0x1c4015c9071b96 0x12422580270abe 0x9e00186ed0012) (w 0x1a00cc0190055 0x2fd2013c2a7004e 0x26844d188b31482 0x1bb43e4809f120e))) (q (q (w 0xa9c01383eb0006 0x222013c0070012 0x12fa015c313062e 0xac78980f3001a) (w 0xc22583210216 0x23411c83c88057 0x3cc0e7857101f6 0xaa41e4402d8006)) (q (w 0x244016800d19a6 0xac05e84170832 0x12400382b1004e 0xba003c0030012) (w 0x22845298a9d128e 0x56c018855f1476 0x194c14082b5050e 0x12406080bf01c6)))) (q (q (q (w 0x19fc0de835b0dda 0x514005400d8006 0x6040ad80bb0246 0x5c018829500da) (w 0x3401480190abe 0x2e001800f0012 0xe742f08f3109a9 0x282c19387f51142)) (q (w 0x188c37688e713b6 0x372c146400d8006 0xc9c3fa8398801f 0x3c48a8a0b001a) (w 0x157c1c38f4f0c46 0xc1e284550502 0x6bc0058011017a 0x1e00482a7000e))) (q (q (w 0x26a4005c1091431 0x2450889eb11ee 0x360018007123a 0x2e442bd84231ea9) (w 0x28641f5803d0a16 0x1b84008801b0056 0x154c1538049001a 0x240038a11123a)) (q (w 0x52c556400d8006 0x142c4d4800f9c4a 0x6bc50c85bb0212 0x154c08c800d03f2) (w 0x23dc4f5891d1422 0xa9c05c8009000e 0x67401d40078006 0x2c403784b5096e))))))) (q (q (q (q (q (w 0x155401c807d00ea 0x282a004c04900a2 0x374c006c91702a2 0x197438b88a1153a) (w 0x1bb40f580090cfe 0x1e0018007054e 0x840278ef100f1 0x461b9837b14da)) (q (w 0x103c5c885030abd 0x5e00182a707d6 0x26a460780110895 0x7ac0048a110212) (w 0x28644f5891d11ee 0xa3c79240118006 0x256c22a82a70abe 0x142c08c85510022))) (q (q (w 0x23dc08489a9002e 0x7ac0048a1113d6 0x1c48e82a71432 0x6bc00740118006) (w 0x142c4d4801103f2 0x16ec50881190212 0x7ac50c80090aa2 0x1c47b89eb123a)) (q (w 0x5400182a70172 0x4f443240078092 0x1bb455483a90b76 0x24c00183610cba) (w 0x1ec00e803f00ee 0x7c2007c049002a 0x8a008c00300ee 0x23dc4f5891d0016)))) (q (q (q (w 0x540088567001e 0x12400381eb0012 0xe2003c0a10006 0x121c48a4009962e) (w 0x2b402480151f0a 0x2e00380ad001a 0x374c5058331122d 0xdb432e88a1153a)) (q (w 0x5400486ed0cfe 0x1644005826703d6 0x260018049000e 0x814024801f0029) (w 0x2b450881130b16 0x2840038009123a 0x4003c0491626 0xfc002c0050003))) (q (q (w 0x1604580048013 0x203c6cf80351a6d 0x110c0ea84ad01ce 0xc3408501160a) (w 0x2404311848b0d56 0xd9445e890d000a 0x229c42688ad148a 0x197407e88a90f8a)) (q (w 0x2b400980250012 0xe00380030002 0x40c614850b0251 0x3f4453884d0006) (w 0x2b401280090cba 0x4c11e4003800e 0x4a2000c001015a 0x409380030a9a))))) (w 0x28400380ad004a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h50 h56 h58 h64 h89 h92 h94 h100 h107 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 Z768 48),Z4123,(R u48 Z768 48),(R u48 Z768 48)⟩,Z1566,(R Z2592 u122 122)⟩,⟨⟨Z264,Z3803,Z264,Z264⟩,Z917,Z1765,(R u56 Z2813 56)⟩,⟨⟨(R Z436 u89 89),Z3940,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1097 u30 30),(R u56 (R u48 Z2025 48) 56),(R u121 Z3132 121)⟩,⟨⟨Z576,Z4020,Z576,Z576⟩,(R Z1232 u120 120),(R u48 Z2333 48),Z3353⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3617,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z798,(R Z4157 u50 50),Z798,Z798⟩,Z1590,Z2647⟩,⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,Z956,(R u37 Z1873 37),(R u56 Z2869 56)⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,(R Z1127 u94 94),Z2124,Z3186⟩,⟨⟨Z631,Z4041,Z631,Z631⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),(R (R Z1631 u28 28) u64 64),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z335 7),Z3897,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z991 u28 28),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z485,Z3980,Z485,Z485⟩,(R u71 Z1163 71),Z2183,(R Z3235 u64 64)⟩,⟨⟨Z691,Z4064,Z691,Z691⟩,Z1367,Z2408,Z3458⟩⟩,⟨⟨⟨Z155,Z3746,Z155,Z155⟩,Z895,(R u101 (R u65 Z1698 65) 101),Z2773⟩,⟨⟨(R u71 Z369 71),Z3918,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1030,(R u101 Z1936 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z519,Z4000,Z519,Z519⟩,(R u56 Z1195 56),(R u37 Z2290 37),Z3317⟩,⟨⟨(R u7 Z725 7),(R Z4088 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1494 u89 89) u94 94),(R u57 Z2503 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z773 48),Z4131,(R u48 Z773 48),(R u48 Z773 48)⟩,Z1572,Z2610⟩,⟨⟨(R Z270 u5 5),Z3828,(R Z270 u5 5),(R Z270 u5 5)⟩,Z924,(R u100 Z1846 100),Z2824⟩,⟨⟨Z446,Z3944,Z446,Z446⟩,(R Z1102 u30 30),Z2064,(R u121 Z3142 121)⟩,⟨⟨(R Z596 u92 92),Z4025,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1244 57),(R u48 Z2341 48),Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z810 u112 112),Z1595,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3877,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z966,(R u37 Z1880 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z470,Z3964,Z470,Z470⟩,(R u7 Z1135 7),(R Z2142 u58 58),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z651 u69 69),Z4048,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2375,Z3430⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,Z864,Z1652,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z341 7),Z3901,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z996 u28 28),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z490,Z3984,Z490,Z490⟩,(R u71 Z1171 71),Z2195,Z3246⟩,⟨⟨(R Z701 u94 94),Z4069,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u48 Z2439 48),Z3488⟩⟩,⟨⟨⟨Z178,Z3759,Z178,Z178⟩,Z902,Z1730,Z2796⟩,⟨⟨(R u1 Z389 1),Z3922,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R Z541 u107 107),Z4004,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u56 Z1200 56),Z2299,Z3322⟩,⟨⟨(R u71 Z740 71),Z4094,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1499 u89 89),(R u121 Z2525 121),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z777 48),Z4138,(R u48 Z777 48),(R u48 Z777 48)⟩,Z1581,Z2618⟩,⟨⟨Z287,Z3833,Z287,Z287⟩,Z935,(R u100 Z1859 100),(R Z2853 u120 120)⟩,⟨⟨Z452,Z3949,Z452,Z452⟩,Z1112,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨⟨Z602,Z4032,Z602,Z602⟩,(R u57 Z1251 57),(R u48 Z2345 48),Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z821 1),Z1604,(R u124 Z2688 124)⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,Z970,(R u101 Z1889 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z477,Z3969,Z477,Z477⟩,(R u7 Z1143 7),Z2150,Z3211⟩,⟨⟨(R Z676 u30 30),Z4052,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1341,(R Z2379 u112 112),Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z875,(R Z1656 u94 94),Z2748⟩,⟨⟨Z360,Z3905,Z360,Z360⟩,Z1019,(R u37 Z1911 37),(R u57 Z3010 57)⟩,⟨⟨Z497,Z3989,Z497,Z497⟩,Z1177,(R u48 Z2230 48),(R Z3260 u123 123)⟩,⟨⟨Z705,Z4074,Z705,Z705⟩,Z1461,(R u48 Z2453 48),Z3500⟩⟩,⟨⟨⟨Z184,Z3763,Z184,Z184⟩,Z906,(R u100 Z1752 100),(R Z2800 u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z3928 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1053,(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57)⟩,⟨⟨Z546,(R Z4009 u107 107),Z546,Z546⟩,Z1210,(R u101 Z2311 101),Z3327⟩,⟨⟨(R u71 Z748 71),Z4102,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1556,Z2571,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,(R Z4145 u107 107),Z787,Z787⟩,Z1585,(R Z2642 u123 123)⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,Z947,(R u100 Z1867 100),(R u56 Z2860 56)⟩,⟨⟨Z456,(R Z3954 u50 50),Z456,Z456⟩,Z1121,(R u121 Z2100 121),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4036,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1296,Z2349,Z3395⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,(R (R Z1627 u28 28) u30 30),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,Z977,(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨Z481,(R Z3974 u50 50),Z481,Z481⟩,(R u7 Z1149 7),(R Z2166 u122 122),Z3231⟩,⟨⟨Z682,(R Z4057 u107 107),Z682,Z682⟩,(R Z1363 u28 28),(R u48 Z2385 48),Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z887 u50 50),(R u37 (R u1 Z1672 1) 37),Z2762⟩,⟨⟨(R u71 Z365 71),Z3909,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R u37 Z1915 37),(R u57 Z3014 57)⟩,⟨⟨Z509,Z3994,Z509,Z509⟩,(R u56 Z1189 56),(R u124 Z2265 124),Z3294⟩,⟨⟨(R u7 Z719 7),Z4084,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1471 u30 30),(R (R u48 Z2460 48) u64 64),Z3510⟩⟩,⟨⟨⟨Z188,Z3789,Z188,Z188⟩,Z910,Z1756,(R u56 Z2807 56)⟩,⟨⟨(R u65 Z422 65),Z3936,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1067,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R Z569 u28 28),Z4016,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1222,Z2325,Z3337⟩,⟨⟨Z758,(R Z4117 u107 107),Z758,Z758⟩,Z1560,Z2583,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,Z4128,Z770,Z770⟩,Z1568,(R Z2593 u122 122)⟩,⟨⟨Z266,Z3823,Z266,Z266⟩,Z919,(R Z1787 u36 36),(R u56 Z2815 56)⟩,⟨⟨Z440,Z3941,Z440,Z440⟩,(R Z1098 u30 30),(R u48 Z2026 48),(R u121 Z3136 121)⟩,⟨⟨(R Z593 u92 92),Z4021,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1233 u120 120),Z2335,Z3359⟩⟩,⟨⟨⟨Z35,Z3618,Z35,Z35⟩,⟨Z801,Z4160,Z801,Z801⟩,Z1591,(R u56 Z2654 56)⟩,⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,Z958,(R u37 Z1874 37),(R u56 Z2871 56)⟩,⟨⟨Z462,Z3961,Z462,Z462⟩,(R Z1128 u94 94),(R Z2138 u58 58),Z3192⟩,⟨⟨Z635,(R Z4042 u107 107),Z635,Z635⟩,(R (R Z1313 u30 30) u58 58),Z2372,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2722⟩,⟨⟨(R u7 Z338 7),Z3898,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z992 u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z486,Z3981,Z486,Z486⟩,(R u71 Z1165 71),Z2191,(R Z3236 u64 64)⟩,⟨⟨Z693,Z4065,Z693,Z693⟩,(R (R Z1388 u89 89) u92 92),Z2424,Z3469⟩⟩,⟨⟨⟨Z158,Z3754,Z158,Z158⟩,Z897,(R u101 (R u65 Z1703 65) 101),Z2784⟩,⟨⟨(R u71 Z370 71),Z3919,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,(R u101 Z1937 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z522,Z4001,Z522,Z522⟩,Z1196,(R u37 Z2291 37),Z3318⟩,⟨⟨(R u71 Z733 71),(R Z4091 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1495 u89 89) u94 94),(R u121 Z2516 121),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z774 48),(R Z4132 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,Z1577,Z2613⟩,⟨⟨(R Z272 u5 5),Z3829,(R Z272 u5 5),(R Z272 u5 5)⟩,Z926,(R u100 Z1849 100),Z2843⟩,⟨⟨Z447,Z3945,Z447,Z447⟩,Z1103,(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨⟨(R Z597 u92 92),(R Z4026 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1245 57),(R u48 Z2342 48),Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1597,(R u124 Z2682 124)⟩,⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,Z967,(R u37 Z1883 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z472,Z3965,Z472,Z472⟩,(R u7 Z1137 7),(R Z2143 u58 58),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z652,Z4049,Z652,Z652⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2376 u112 112),Z3432⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,Z865,(R (R Z1653 u92 92) u94 94),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z342 7),Z3902,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1000,(R u37 Z1908 37),(R u121 Z2940 121)⟩,⟨⟨Z493,Z3985,Z493,Z493⟩,(R u71 Z1172 71),Z2223,Z3247⟩,⟨⟨(R Z702 u94 94),Z4070,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1392 u92 92) u123 123),(R u48 Z2444 48),Z3489⟩⟩,⟨⟨⟨Z179,Z3760,Z179,Z179⟩,Z903,(R (R Z1735 u36 36) u50 50),Z2797⟩,⟨⟨(R u1 Z392 1),(R Z3923 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1049 u5 5),Z1957,Z3105⟩,⟨⟨(R Z543 u107 107),Z4006,(R Z543 u107 107),(R Z543 u107 107)⟩,(R u56 Z1201 56),(R u101 Z2304 101),Z3323⟩,⟨⟨(R u71 Z742 71),Z4099,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1553,(R u121 Z2529 121),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z778 48),Z4139,(R u48 Z778 48),(R u48 Z778 48)⟩,Z1582,Z2619⟩,⟨⟨Z288,Z3835,Z288,Z288⟩,Z940,(R u100 Z1860 100),(R Z2855 u120 120)⟩,⟨⟨Z453,Z3950,Z453,Z453⟩,Z1114,(R u57 Z2080 57),Z3158⟩,⟨⟨Z605,Z4033,Z605,Z605⟩,(R u57 Z1253 57),Z2346,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),Z1605,(R u100 Z2689 100)⟩,⟨⟨(R u71 Z327 71),Z3882,(R u71 Z327 71),(R u71 Z327 71)⟩,Z971,(R u101 Z1890 101),(R u57 Z2919 57)⟩,⟨⟨Z478,Z3970,Z478,Z478⟩,(R u7 Z1145 7),Z2152,Z3225⟩,⟨⟨(R Z678 u30 30),Z4054,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1358,(R Z2381 u112 112),Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z876,(R (R Z1658 u92 92) u94 94),Z2753⟩,⟨⟨(R u71 Z362 71),Z3906,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1020 u92 92),(R u37 Z1912 37),(R u57 Z3011 57)⟩,⟨⟨Z499,Z3990,Z499,Z499⟩,Z1182,(R u48 Z2236 48),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z707 7),Z4077,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1468 u30 30),(R (R u48 Z2456 48) u64 64),Z3503⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3764,(R u100 Z185 100),(R u100 Z185 100)⟩,Z907,(R u100 Z1753 100),(R Z2802 u120 120)⟩,⟨⟨Z410,Z3929,Z410,Z410⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z547,(R Z4011 u50 50),Z547,Z547⟩,Z1213,(R u101 Z2313 101),Z3328⟩,⟨⟨(R u71 Z749 71),Z4114,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1557,Z2574,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z790,(R Z4146 u107 107),Z790,Z790⟩,Z1586,(R Z2644 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,Z948,(R u100 Z1868 100),(R u56 Z2862 56)⟩,⟨⟨Z457,Z3955,Z457,Z457⟩,(R Z1123 u94 94),(R u121 Z2109 121),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4037,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1309 u28 28) u30 30),Z2354,Z3397⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,Z980,(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨⟨Z482,Z3975,Z482,Z482⟩,Z1151,(R Z2167 u122 122),(R Z3232 u64 64)⟩,⟨⟨Z685,(R Z4059 u50 50),Z685,Z685⟩,(R Z1364 u28 28),(R u48 Z2388 48),Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z891,(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z366 71),Z3910,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,(R u101 Z1932 101),(R u57 Z3015 57)⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,(R u56 Z1191 56),(R u124 (R u100 Z2269 100) 124),(R u124 Z3297 124)⟩,⟨⟨(R u7 Z720 7),Z4085,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1472 u30 30),(R (R u48 Z2461 48) u64 64),Z3512⟩⟩,⟨⟨⟨Z247,Z3791,Z247,Z247⟩,Z911,Z1757,(R u56 Z2808 56)⟩,⟨⟨(R u65 Z424 65),Z3937,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R Z570 u28 28),Z4017,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1225,Z2329,Z3339⟩,⟨⟨Z761,(R Z4120 u50 50),Z761,Z761⟩,Z1562,(R Z2588 u122 122),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z771 48),Z4129,(R u48 Z771 48),(R u48 Z771 48)⟩,Z1569,Z2594⟩,⟨⟨Z267,Z3826,Z267,Z267⟩,Z921,(R Z1788 u36 36),Z2817⟩,⟨⟨Z443,Z3942,Z443,Z443⟩,Z1099,(R u56 (R u48 Z2031 48) 56),(R u121 Z3137 121)⟩,⟨⟨Z594,Z4023,Z594,Z594⟩,(R u57 Z1239 57),Z2339,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z807 u112 112),Z4161,(R Z807 u112 112),(R Z807 u112 112)⟩,Z1592,(R u124 Z2675 124)⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,Z961,(R u37 Z1876 37),(R u56 Z2875 56)⟩,⟨⟨Z467,Z3962,Z467,Z467⟩,Z1129,(R Z2140 u58 58),Z3198⟩,⟨⟨Z644,(R Z4044 u50 50),Z644,Z644⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2373,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z856 65),Z1641,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z339 7),Z3899,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z994 u28 28),Z1905,(R u57 Z2928 57)⟩,⟨⟨Z487,Z3982,Z487,Z487⟩,(R u71 Z1167 71),Z2193,Z3239⟩,⟨⟨(R Z699 u94 94),Z4066,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2430 u107 107) u112 112),Z3479⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z163 u36 36),(R Z163 u36 36)⟩,Z899,(R u101 (R u65 Z1704 65) 101),Z2786⟩,⟨⟨Z386,Z3920,Z386,Z386⟩,Z1041,(R u101 Z1939 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z525,Z4002,Z525,Z525⟩,(R u56 Z1197 56),(R u37 Z2294 37),Z3319⟩,⟨⟨(R u71 Z736 71),(R Z4092 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1496 u89 89) u94 94),(R u121 Z2519 121),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z775,(R Z4134 u50 50),Z775,Z775⟩,Z1579,Z2615⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,Z928,(R u100 Z1850 100),Z2845⟩,⟨⟨Z450,Z3946,Z450,Z450⟩,Z1105,(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨⟨(R Z598 u92 92),(R Z4028 u50 50),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1248 57),(R u48 Z2343 48),Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z814 1),Z1598,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,Z968,(R u37 Z1885 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,(R u7 Z1139 7),Z2147,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z659,Z4050,Z659,Z659⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2377 u112 112),Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z866,(R (R Z1654 u92 92) u94 94),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z343 7),Z3903,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1017 u92 92),(R u37 Z1909 37),(R u121 Z2942 121)⟩,⟨⟨Z494,Z3986,Z494,Z494⟩,(R u71 Z1174 71),(R u48 Z2224 48),(R Z3258 u123 123)⟩,⟨⟨(R Z703 u94 94),(R Z4071 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1393 u89 89) u123 123),(R u48 Z2446 48),Z3491⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3761,(R u100 Z182 100),(R u100 Z182 100)⟩,Z904,(R u100 Z1749 100),Z2798⟩,⟨⟨(R u1 Z395 1),(R Z3924 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1050,Z1958,(R u57 Z3106 57)⟩,⟨⟨(R Z544 u107 107),Z4007,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u56 Z1202 56),(R u101 Z2307 101),Z3324⟩,⟨⟨(R u71 Z745 71),Z4100,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1554,(R u121 Z2532 121),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z779,(R (R Z4141 u50 50) u107 107),Z779,Z779⟩,Z1583,Z2627⟩,⟨⟨Z289,Z3841,Z289,Z289⟩,Z944,(R u100 Z1865 100),(R Z2856 u120 120)⟩,⟨⟨Z454,Z3951,Z454,Z454⟩,Z1115,Z2086,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z609,Z4034,Z609,Z609⟩,(R u57 Z1254 57),Z2347,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z827 1),Z1606,(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u71 Z328 71),Z3883,(R u71 Z328 71),(R u71 Z328 71)⟩,Z973,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨⟨Z479,Z3971,Z479,Z479⟩,(R u7 Z1146 7),Z2156,Z3226⟩,⟨⟨Z679,Z4055,Z679,Z679⟩,Z1359,Z2382,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z878,Z1659,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z363 71),Z3907,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1021 u92 92),(R u37 Z1913 37),(R u57 Z3012 57)⟩,⟨⟨Z500,(R Z3991 u107 107),Z500,Z500⟩,Z1184,(R u124 (R u100 Z2263 100) 124),(R Z3263 u123 123)⟩,⟨⟨(R u7 Z713 7),Z4078,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1469 u30 30),(R (R u48 Z2458 48) u64 64),Z3505⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3784,(R u100 Z186 100),(R u100 Z186 100)⟩,Z908,(R u100 Z1754 100),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57)⟩,⟨⟨Z548,Z4012,Z548,Z548⟩,Z1219,(R u101 Z2317 101),Z3333⟩,⟨⟨(R u71 Z751 71),Z4115,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1558,Z2577,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,(R Z4153 u50 50),Z795,Z795⟩,Z1588,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,Z950,(R u100 Z1869 100),(R u56 Z2865 56)⟩,⟨⟨Z458,Z3958,Z458,Z458⟩,(R Z1124 u94 94),(R Z2112 u107 107),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z628,Z4039,Z628,Z628⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3401⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2714 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3895,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z982,(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨⟨Z483,Z3978,Z483,Z483⟩,(R u71 Z1158 71),(R Z2168 u122 122),(R Z3233 u64 64)⟩,⟨⟨Z687,Z4060,Z687,Z687⟩,(R Z1365 u28 28),(R u48 Z2389 48),Z3449⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,Z892,(R u37 (R u1 Z1678 1) 37),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z367 71),Z3913,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1027,(R u101 Z1933 101),(R u124 Z3095 124)⟩,⟨⟨Z514,Z3998,Z514,Z514⟩,Z1193,(R u37 Z2285 37),(R u124 Z3303 124)⟩,⟨⟨(R u7 Z722 7),Z4086,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1487,Z2488,Z3514⟩⟩,⟨⟨⟨Z258,Z3792,Z258,Z258⟩,Z913,Z1758,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z428 65),Z3938,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57)⟩,⟨⟨(R Z571 u28 28),Z4018,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1230 u120 120),(R u48 Z2330 48),Z3351⟩,⟨⟨Z764,(R Z4121 u50 50),Z764,Z764⟩,Z1563,(R Z2589 u122 122),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z772,Z4130,Z772,Z772⟩,Z1571,Z2606⟩,⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,Z922,(R Z1817 u107 107),Z2821⟩,⟨⟨Z444,Z3943,Z444,Z444⟩,(R Z1100 u30 30),(R (R Z2061 u112 112) u120 120),(R u121 Z3138 121)⟩,⟨⟨(R Z595 u92 92),Z4024,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1242 57),(R u48 Z2340 48),Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z809 u112 112),Z4167,(R Z809 u112 112),(R Z809 u112 112)⟩,Z1594,(R u100 Z2676 100)⟩,⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,Z964,(R u37 Z1879 37),(R u56 Z2878 56)⟩,⟨⟨Z469,Z3963,Z469,Z469⟩,(R u7 Z1132 7),(R Z2141 u58 58),(R Z3205 u122 122)⟩,⟨⟨(R Z647 u69 69),Z4045,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2374,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z859 u89 89),Z1642,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z340 7),Z3900,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z995 u28 28),(R u37 Z1906 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z488,Z3983,Z488,Z488⟩,(R u71 Z1169 71),Z2194,Z3241⟩,⟨⟨Z700,Z4068,Z700,Z700⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u48 Z2437 48),Z3481⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3758,(R Z164 u36 36),(R Z164 u36 36)⟩,Z901,Z1712,Z2788⟩,⟨⟨Z387,Z3921,Z387,Z387⟩,(R Z1044 u5 5),(R u101 Z1940 101),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z531,Z4003,Z531,Z531⟩,Z1199,(R u37 Z2296 37),Z3321⟩,⟨⟨(R u71 Z739 71),Z4093,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1498 u89 89) u94 94),(R u121 Z2523 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z776 48),Z4135,(R u48 Z776 48),(R u48 Z776 48)⟩,Z1580,Z2616⟩,⟨⟨Z285,Z3832,Z285,Z285⟩,Z932,(R u100 Z1853 100),Z2850⟩,⟨⟨Z451,Z3947,Z451,Z451⟩,Z1109,(R u57 Z2074 57),(R u121 Z3149 121)⟩,⟨⟨Z599,Z4029,Z599,Z599⟩,(R u57 Z1250 57),(R u48 Z2344 48),Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z817 1),Z1603,(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,Z969,(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z476,Z3967,Z476,Z476⟩,(R u7 Z1141 7),Z2148,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z675 u30 30),Z4051,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2378 u112 112),Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z869,(R (R Z1655 u92 92) u94 94),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z344 7),Z3904,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1018 u92 92),(R u37 Z1910 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z496,Z3988,Z496,Z496⟩,(R u71 Z1175 71),Z2227,(R Z3259 u123 123)⟩,⟨⟨(R Z704 u94 94),(R Z4073 u50 50),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1447,(R u48 Z2450 48),Z3498⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3762,(R u100 Z183 100),(R u100 Z183 100)⟩,Z905,(R u100 Z1750 100),Z2799⟩,⟨⟨(R u1 Z396 1),(R Z3927 u50 50),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1051,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57)⟩,⟨⟨(R Z545 u107 107),Z4008,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1209,(R u101 Z2310 101),Z3325⟩,⟨⟨(R u71 Z746 71),Z4101,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1555,Z2537,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,(R Z4142 u107 107),Z785,Z785⟩,Z1584,(R Z2641 u123 123)⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,Z945,(R u100 Z1866 100),(R Z2857 u120 120)⟩,⟨⟨Z455,(R Z3952 u107 107),Z455,Z455⟩,Z1118,(R u121 Z2096 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z615,Z4035,Z615,Z615⟩,Z1288,Z2348,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z830 1),Z1614,Z2700⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,Z974,(R u101 Z1892 101),(R u57 Z2921 57)⟩,⟨⟨Z480,(R Z3972 u107 107),Z480,Z480⟩,(R u7 Z1148 7),(R Z2164 u122 122),Z3230⟩,⟨⟨Z680,Z4056,Z680,Z680⟩,(R Z1362 u28 28),(R u48 Z2383 48),Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z881,(R u37 (R u1 Z1666 1) 37),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z364 71),Z3908,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1022 u92 92),(R u37 Z1914 37),(R u57 Z3013 57)⟩,⟨⟨Z503,(R Z3993 u50 50),Z503,Z503⟩,Z1187,(R u100 Z2264 100),(R u124 Z3291 124)⟩,⟨⟨(R u7 Z716 7),Z4082,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1470 u30 30),(R (R u48 Z2459 48) u64 64),Z3508⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3787,(R u100 Z187 100),(R u100 Z187 100)⟩,Z909,Z1755,Z2806⟩,⟨⟨(R u65 Z418 65),Z3935,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1060,(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57)⟩,⟨⟨Z559,Z4015,Z559,Z559⟩,Z1220,(R u101 Z2320 101),Z3335⟩,⟨⟨Z754,(R Z4116 u107 107),Z754,Z754⟩,Z1559,Z2580,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z796,(R Z4156 u50 50),Z796,Z796⟩,Z1589,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z305 7),Z3870,(R u7 Z305 7),(R u7 Z305 7)⟩,Z952,(R u100 Z1870 100),(R u56 Z2866 56)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,(R Z1126 u94 94),Z2117,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z629,Z4040,Z629,Z629⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2362,Z3408⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z847 65),(R (R Z1630 u30 30) u64 64),(R u37 Z2716 37)⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,Z986,(R u101 Z1899 101),(R u57 Z2925 57)⟩,⟨⟨Z484,Z3979,Z484,Z484⟩,(R u71 Z1161 71),(R Z2169 u122 122),(R Z3234 u64 64)⟩,⟨⟨Z689,Z4063,Z689,Z689⟩,(R Z1366 u28 28),(R u48 Z2392 48),Z3452⟩⟩,⟨⟨⟨Z153,Z3741,Z153,Z153⟩,Z894,(R u101 (R u65 Z1692 65) 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z368 71),Z3914,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R u101 Z1934 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z515,Z3999,Z515,Z515⟩,Z1194,(R u37 Z2287 37),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z4087 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1489,(R u57 Z2499 57),Z3515⟩⟩,⟨⟨⟨Z261,Z3801,Z261,Z261⟩,Z915,Z1763,(R u56 Z2811 56)⟩,⟨⟨(R u65 Z431 65),Z3939,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1088,Z2011,Z3129⟩,⟨⟨(R Z572 u28 28),Z4019,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1231 u120 120),(R u48 Z2332 48),Z3352⟩,⟨⟨(R u48 Z765 48),Z4122,(R u48 Z765 48),(R u48 Z765 48)⟩,Z1564,(R Z2591 u122 122),Z3570⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
