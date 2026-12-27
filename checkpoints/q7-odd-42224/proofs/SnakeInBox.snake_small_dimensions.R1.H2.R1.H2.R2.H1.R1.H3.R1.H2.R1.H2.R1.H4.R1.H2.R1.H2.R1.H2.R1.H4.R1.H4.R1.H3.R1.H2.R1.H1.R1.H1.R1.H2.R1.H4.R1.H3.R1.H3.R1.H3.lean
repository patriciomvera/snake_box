import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2475346 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 6644097059) (lf 8486466157489704943750) (lf 62129454243881)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372964) (lf 132506252353741) (lf 1080994217999302828)) (node (node (lf 83418980732527781374738436) (lf 13422362691) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 48933972287513) (lf 1108019663920054450)) (node (node (lf 14698127515) (lf 131956697071716) (lf 14698127515) (lf 14698127515)) (lf 1581231) (lf 15101272273) (lf 3260687))) (node (node (node (lf 4630683653) (lf 13422878792) (lf 4630683653) (lf 4630683653)) (lf 3020234789) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 1433735) (lf 123156577386536) (lf 1433735) (lf 1433735)) (lf 15772000427) (lf 14430150867) (lf 140203907735727)) (node (node (lf 47830836387863) (lf 1015875) (lf 47830836387863) (lf 47830836387863)) (lf 450611) (lf 1008925627905638600) (lf 17114783927)) (node (lf 2080595991) (lf 1581121) (lf 15772442787) (lf 3227943))) (node (node (node (lf 581639) (lf 1106044) (lf 581639) (lf 581639)) (lf 774711505958748292) (lf 5436448837) (lf 15906726115)) (node (node (lf 10805715081) (lf 125355869110316) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907596) (lf 9002984002601856041108) (lf 508966138500743216)) (node (node (lf 6715326495144419672198) (lf 14362001487) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 64874877435942) (lf 14295867549) (lf 69827176546398)) (node (lf 53328528793625) (lf 1859779) (lf 8707908163813707907236) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 1695943) (lf 62129722466349)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 9076798001593970114710) (lf 1007699)) (node (node (lf 101715631349909) (lf 126458065109076) (lf 101715631349909) (lf 101715631349909)) (lf 101717040758936) (lf 123710025195735) (lf 3219847)) (node (lf 123705863954589) (lf 117111478853765) (lf 131407143526567) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 10470088732) (lf 1335429) (lf 1335429)) (lf 15235063971) (lf 44535120437257) (lf 7584161893)) (node (node (lf 918828891648401540) (lf 10469998620) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335525) (lf 132505178546321) (lf 69826572574823)) (node (node (lf 86321931657349) (lf 1597519) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 6510288921) (lf 1040503)) (node (node (lf 1286173) (lf 15436054630) (lf 1286173) (lf 1286173)) (lf 12953510047) (lf 1859683) (lf 3211543))) (node (node (node (lf 11074084997) (lf 1695879) (lf 11074084997) (lf 11074084997)) (lf 55528088969221) (lf 12175328519692063703106) (lf 132506789388489)) (node (node (lf 1187857) (lf 11275305000) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 14430134419) (lf 8855513644349823500462)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 549490837693284378) (lf 1144050110474928310)) (node (lf 1319071) (lf 17248559289) (lf 59930430971973) (lf 3309873))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 15906513101) (lf 1071986469458690218)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 4353854988144777773126) (lf 141303419347153)) (node (node (lf 13745439023113) (lf 15302516836) (lf 13745439023113) (lf 13745439023113)) (lf 12416639127) (lf 123159531061404) (lf 1153061708850118878)) (node (lf 35736342732817) (lf 55531042054213) (lf 1892455) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 139648178307096) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 53331750395977) (lf 110016824881924623630434348)) (node (node (lf 1946329107) (lf 13087801408) (lf 1946329107) (lf 1946329107)) (lf 62125695672361) (lf 5973401685) (lf 679987)) (node (node (lf 119309428007049) (lf 123159664394326) (lf 119309428007049) (lf 119309428007049)) (lf 532525) (lf 140202833862815) (lf 3285391)) (node (lf 88521223381137) (lf 8412670172896167502018) (lf 9076870068535266394278) (lf 3195235)))) (node (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 3837319128084159971336) (lf 7047258153)) (node (node (lf 647199) (lf 105564391079976) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 1728595) (lf 69826438291503)) (node (node (lf 702645114753925252) (lf 14362001475) (lf 702645114753925252) (lf 702645114753925252)) (lf 132504104607917) (lf 119311441764505) (lf 8523800679)) (node (node (lf 10537361557) (lf 17046683772) (lf 10537361557) (lf 10537361557)) (lf 1499311) (lf 7181492323) (lf 3244315))) (node (node (node (lf 13221601413) (lf 14362402902) (lf 13221601413) (lf 13221601413)) (lf 6778298373) (lf 1925325) (lf 1080992019110461640)) (node (node (lf 5435957257) (lf 11543273516) (lf 5435957257) (lf 5435957257)) (lf 3020201997) (lf 48933972369429) (lf 1974385)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (lf 1466531) (lf 14967070931) (lf 8523833451)) (node (lf 14966579355) (lf 1597507) (lf 486445941139456036) (lf 3326269))) (node (node (node (lf 40134925950981) (lf 10201096216) (lf 40134925950981) (lf 40134925950981)) (lf 30239724199971) (lf 1941709) (lf 68726792478821)) (node (node (lf 5570207763) (lf 109963377180726) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 119311441748167) (lf 9445818464107209818288)) (node (node (lf 396334361072549908) (lf 16107823216) (lf 396334361072549908) (lf 396334361072549908)) (lf 135801968320663) (lf 69825498701911) (lf 141303419248833)) (node (lf 53330676293657) (lf 55531042021381) (lf 4353927054535982596134) (lf 3178833))) (node (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707362447494) (lf 53331750363153) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 53332287348761) (lf 2007251)) (node (node (lf 7969822186296669536392) (lf 14362312790) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389140525) (lf 9371950412022486253726) (lf 3178761)) (node (lf 123705863938193) (lf 1630279) (lf 9076870067985174806694) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (lf 55528088969251) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 1302673) (lf 11274936360) (lf 1302673) (lf 1302673)) (lf 1342130966160048171) (lf 6107619411) (lf 132507192090855)) (node (node (lf 17044108140563) (lf 15302418532) (lf 17044108140563) (lf 17044108140563)) (lf 132503030800529) (lf 123709622493385) (lf 7986798647)) (node (lf 10537312397) (lf 2089119) (lf 15772459235) (lf 3244321))) (node (node (node (lf 1105927) (lf 15435874311) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 1925315) (lf 7449976939)) (node (node (lf 2951695242168969035784) (lf 13892943916) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 130303739076749) (lf 48384216547348) (lf 62129722499121)) (node (node (lf 118208171548823) (lf 13422788680) (lf 118208171548823) (lf 118208171548823)) (lf 3355738132) (lf 14698586269) (lf 2089087)) (node (lf 1318945) (lf 811075) (lf 130307766132933) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 13892780056) (lf 40134926082057) (lf 40134926082057)) (lf 88859811084653856798556166) (lf 647239) (lf 62129722662989)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 1433767) (lf 8191327264458147414166) (lf 974947)) (node (node (lf 101715094462613) (lf 17047347326) (lf 101715094462613) (lf 101715094462613)) (lf 101717107875993) (lf 69825364451359) (lf 141303352131776)) (node (lf 87046201075363972919820312) (lf 117111747322053) (lf 135805726957799) (lf 3277139))) (node (node (node (lf 9887797121271134789636) (lf 10469629980) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 57727112241189) (lf 101553901283135817486237712) (lf 1080994218402152652)) (node (node (lf 1946329093) (lf 126456722931776) (lf 1946329093) (lf 1946329093)) (lf 91882494582086001678942224) (lf 53332287332425) (lf 2023603)) (node (node (lf 1270064574955216914) (lf 131956428636256) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1024029) (lf 53332622901280) (lf 3244301)) (node (lf 123708011454617) (lf 98531217821735768159698950) (lf 57731273498697) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3615787041520735256611) (lf 1646665) (lf 7047274569)) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (lf 468396903785332744) (lf 132505178579089) (lf 1957999)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 5973385241) (lf 16443547861)) (node (node (lf 10671579283) (lf 15301836900) (lf 10671579283) (lf 10671579283)) (lf 1581215) (lf 17248821465) (lf 3293455))) (node (node (node (lf 4630814725) (lf 647175) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 647245) (lf 132506789404873)) (node (node (lf 1433759) (lf 125355600674856) (lf 1433759) (lf 1433759)) (lf 15772016811) (lf 14698586323) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 1597564) (lf 47832447000599) (lf 47832447000599)) (lf 417827) (lf 1008925627771322520) (lf 16577781975)) (node (lf 6375596059) (lf 4362477601) (lf 1876069) (lf 3309863))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 1026913085091496068) (lf 7315529805) (lf 15906726059)) (node (node (lf 11879456905) (lf 126455380754476) (lf 11879456905) (lf 11879456905)) (lf 1062944631225090188) (lf 1761367) (lf 132507192107241)) (node (node (lf 7896026205551422750854) (lf 14362992726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 64874877435926) (lf 123159933780172) (lf 69826908110942)) (node (lf 53330676293663) (lf 1613893) (lf 9003056068993060733092) (lf 3342663))) (node (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 1827023) (lf 68726792429645)) (node (node (lf 1220629) (lf 12214829110) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 1777753) (lf 1007667)) (node (node (lf 101715094446217) (lf 131955623329876) (lf 101715094446217) (lf 101715094446217)) (lf 1466523) (lf 140202833862875) (lf 3227907)) (node (lf 106113677910169) (lf 125907571875973) (lf 135805726941383) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 11476983971) (lf 3837319128084159971396) (lf 62129454227529)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168335497) (lf 132506252353681) (lf 62129856897071)) (node (node (lf 117108525703317) (lf 1695939) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 5973286937) (lf 974951)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 17114341559) (lf 6913040483) (lf 3227927))) (node (node (node (lf 13221568645) (lf 14227767303) (lf 13221568645) (lf 13221568645)) (lf 3020201989) (lf 1695949) (lf 132506789388457)) (node (node (lf 5435957261) (lf 139649252048936) (lf 5435957261) (lf 5435957261)) (lf 7315234859) (lf 14698569875) (lf 9372026984762365821102)) (node (node (lf 84022336846697872777953286) (lf 13893173320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499315) (lf 1827035) (lf 8523849851)) (node (lf 14966595743) (lf 17248559281) (lf 57731139018789) (lf 3244349))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 1679557) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 4353854988144777773078) (lf 9445818464107210014928)) (node (node (lf 48929945346069) (lf 15435874383) (lf 48929945346069) (lf 48929945346069)) (lf 16577405111) (lf 1826911) (lf 141304358904033)) (node (lf 53328528777233) (lf 46734143692805) (lf 61029808365607) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 92369446043676) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446957) (lf 48934106603545) (lf 549504032302579762)) (node (node (lf 6789122479188201341064) (lf 125358687682646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 532509) (lf 140202699612375) (lf 3293443)) (node (lf 106113677893785) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 12214255623) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 3837319128084159954952) (lf 57731139051561)) (node (node (lf 647215) (lf 11274838056) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 954846693886673028) (lf 14362894422) (lf 954846693886673028) (lf 954846693886673028)) (lf 132503030833297) (lf 123709622509769) (lf 8523800663)) (node (lf 10537361549) (lf 1499295) (lf 6913024035) (lf 3326235))) (node (node (node (lf 11074183301) (lf 15033491552) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 1794255) (lf 1080992019110232232)) (node (node (lf 3288604689) (lf 13087637548) (lf 3288604689) (lf 3288604689)) (lf 7315234853) (lf 46734814781461) (lf 62129856946257)) (node (node (lf 100615582834835) (lf 125357748158536) (lf 100615582834835) (lf 100615582834835)) (lf 1466515) (lf 14967070875) (lf 8523833435)) (node (lf 1302679) (lf 565315) (lf 468429893160960036) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 1679501) (lf 59930565189677)) (node (node (lf 5570224147) (lf 12214460470) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 135804653084887) (lf 9445818464106941382832)) (node (node (lf 396330512580509704) (lf 1015887) (lf 396330512580509704) (lf 396330512580509704)) (lf 9076626847213796245654) (lf 53332690001951) (lf 141304291786976)) (node (lf 53330676293649) (lf 97926090784102505085681668) (lf 4353900032388126785574) (lf 3244369))) (node (node (node (lf 110512261243017) (lf 10469531676) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 62127843385361) (lf 132507057823917)) (node (node (lf 1677893637) (lf 117660629778496) (lf 1677893637) (lf 1677893637)) (lf 62125695639569) (lf 5973401673) (lf 2007219)) (node (node (lf 7969822190145161576584) (lf 139652339056726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389140509) (lf 1843297) (lf 3211529)) (node (lf 123708011454621) (lf 56630687899719) (lf 1908841) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 1105987) (lf 1409359877) (lf 1409359877)) (lf 3020202019) (lf 8560226109437932765320) (lf 7047028777)) (node (node (lf 1433745) (lf 13892911144) (lf 1433745) (lf 1433745)) (lf 11745468587) (lf 5839151123) (lf 140203907735787)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607889) (lf 123709622493337) (lf 7986667575)) (node (lf 720662262378037388) (lf 17114259631) (lf 15369789603) (lf 3277089))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (lf 125905692598437) (lf 1925339) (lf 7315742819)) (node (node (lf 9731940489) (lf 116559775957036) (lf 9731940489) (lf 9731940489)) (lf 792728653582860428) (lf 396363501956268052) (lf 508967238281003088)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 15101239501) (lf 572024230805094494)) (node (lf 18144022470681) (lf 1614019) (lf 130307497435301) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 116558433779736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811120685952352403462) (lf 778319) (lf 62129722662957)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 9076798002144061571222) (lf 974931)) (node (node (lf 119307817394327) (lf 117661971955796) (lf 119307817394327) (lf 119307817394327)) (lf 106115288604825) (lf 69825364418591) (lf 3162371)) (node (lf 87046201075363972919820304) (lf 125907840344261) (lf 131407277777095) (lf 3342675))) (node (node (node (lf 86321394720901) (lf 13892812828) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663433) (lf 123709085556937) (lf 1080994218402152620)) (node (node (lf 46731190509573) (lf 131954281152576) (lf 46731190509573) (lf 46731190509573)) (lf 91882494649641645491191824) (lf 6510288981) (lf 1859795)) (node (node (lf 10671595675) (lf 15033401440) (lf 10671595675) (lf 10671595675)) (lf 8388976669) (lf 436900846807679008) (lf 3162383)) (node (lf 123708011454609) (lf 127008023060679) (lf 57731273498665) (lf 3309935))))) (node (node (node (node (node (lf 1106053) (lf 10201653272) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 44535120453701) (lf 7047274537)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 468400752277372936) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 117108257235091) (lf 647235) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 6510288969) (lf 16443539668)) (node (node (lf 14698111123) (lf 139653278580836) (lf 14698111123) (lf 14698111123)) (lf 2089153) (lf 17248821457) (lf 3326223))) (node (node (node (lf 9463472261) (lf 1695751) (lf 9463472261) (lf 9463472261)) (lf 2751766533) (lf 745551) (lf 132506789404841)) (node (node (lf 1695903) (lf 126455112319016) (lf 1695903) (lf 1695903)) (lf 15771984035) (lf 14295916691) (lf 131407411994799)) (node (node (lf 30238650327059) (lf 17046683715) (lf 30238650327059) (lf 30238650327059)) (lf 417811) (lf 1794139) (lf 16577781943)) (node (lf 6375596055) (lf 4362469408) (lf 59930162520133) (lf 3260715))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 7315497029) (lf 16040943787)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 52232775720983) (lf 132507192107185)) (node (node (lf 1253401) (lf 15034081376) (lf 1253401) (lf 1253401)) (lf 531454995955236886) (lf 123159933780124) (lf 141304358887647)) (node (lf 18143888220177) (lf 46734412161093) (lf 9003074083391570215076) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 131951596797976) (lf 110510650499205) (lf 110510650499205)) (lf 127005875314855) (lf 1958095) (lf 59930162339885)) (node (node (lf 1677893651) (lf 139650191573046) (lf 1677893651) (lf 1677893651)) (lf 35737416605737) (lf 53332287348821) (lf 811091)) (node (node (lf 119309428007061) (lf 14228095060) (lf 119309428007061) (lf 119309428007061)) (lf 1400987) (lf 140202833862871) (lf 3252619)) (node (lf 123705863954585) (lf 125908377247941) (lf 135805726941351) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 12013854883) (lf 3837283095438648967176) (lf 62129454227497)) (node (node (lf 647185) (lf 94569274638376) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 117108257235077) (lf 14227767363) (lf 117108257235077) (lf 117108257235077)) (lf 132503030833321) (lf 123709622509781) (lf 974935)) (node (node (lf 2214830101) (lf 16107143280) (lf 2214830101) (lf 2214830101)) (lf 17114341551) (lf 7181475939) (lf 3277079))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (lf 6778363941) (lf 1679555) (lf 128108474212521)) (node (node (lf 2214731785) (lf 100067101294636) (lf 2214731785) (lf 2214731785)) (lf 3288703013) (lf 8043744303020015894674) (lf 9372026984762097385646)) (node (node (lf 84023517438318590189256710) (lf 116561655005256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388643) (lf 1794259) (lf 8389615723)) (node (lf 10671579287) (lf 17248559265) (lf 59930162274341) (lf 3277117))) (node (node (node (lf 22541666164741) (lf 100065759117336) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 15906480325) (lf 62129722712165)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 4353827965996922093590) (lf 9445818464107210014896)) (node (node (lf 18143619768329) (lf 15436734566) (lf 18143619768329) (lf 18143619768329)) (lf 12282290327) (lf 53332690034775) (lf 141304358904001)) (node (lf 35736342700049) (lf 55530236715013) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 94568469331996) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 53331750395921) (lf 132507057873069)) (node (node (lf 5704425491) (lf 12885549120) (lf 5704425491) (lf 5704425491)) (lf 62125695672337) (lf 53332287348809) (lf 2023669)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1024065) (lf 140202699579551) (lf 3326211)) (node (lf 123705863938201) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 3342691)))) (node (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (lf 24741763391523) (lf 128107668906181) (lf 7584161865)) (node (node (lf 9961593105864873607174) (lf 13087604776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 954848892909928580) (lf 15033983072) (lf 954848892909928580) (lf 954848892909928580)) (lf 106114751733905) (lf 123709622509721) (lf 8523800631)) (node (lf 10805813397) (lf 2089143) (lf 106993846205060452603936802) (lf 3178785))) (node (node (node (lf 13221798021) (lf 15301640199) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 1925327) (lf 1080992018976014504)) (node (node (lf 5436088337) (lf 109962706092076) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 48933972254741) (lf 62129856946225)) (node (node (lf 118207768879251) (lf 126457259802696) (lf 118207768879251) (lf 118207768879251)) (lf 417813) (lf 15101288661) (lf 8389615725)) (node (lf 14966579351) (lf 581699) (lf 486445941139210276) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 1695823) (lf 68726792478765)) (node (node (lf 3025491222364862709779) (lf 13893025846) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433771) (lf 122609976631495) (lf 9445818463007429755056)) (node (node (lf 396334361072549896) (lf 1695868) (lf 396334361072549896) (lf 396334361072549896)) (lf 106115288719529) (lf 69825498701855) (lf 141304291786944)) (node (lf 87045020344130017658339344) (lf 97926681079912863791333380) (lf 4353927054535982366758) (lf 3342673))) (node (node (node (lf 7379382255801213173892) (lf 13087506460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 62128917192721) (lf 132507057627309)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446929) (lf 48934106505241) (lf 2023651)) (node (node (lf 7969822190145161560200) (lf 125359358771296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 368669) (lf 53332689952801) (lf 3227913)) (node (lf 106113677861009) (lf 98530627489893313900199942) (lf 62129454243941) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 1597575) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 8560262138234951729288) (lf 132506789404901)) (node (node (lf 1695889) (lf 116559507521576) (lf 1695889) (lf 1695889)) (lf 11611234467) (lf 6107586579) (lf 140203907735783)) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497287824) (lf 119311307448473) (lf 17114783975)) (node (lf 2214846487) (lf 17114259615) (lf 15772475619) (lf 3326241))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (lf 125905424130181) (lf 1053962173398220994) (lf 7449960547)) (node (node (lf 10805715085) (lf 117659287601196) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907620) (lf 46734747664404) (lf 508967238281003056)) (node (node (lf 118208171532435) (lf 14227767375) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 15101239453) (lf 69827176611950)) (node (lf 53328528793629) (lf 1630403) (lf 9003074085041039229124) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100616656707747) (lf 909391) (lf 68727060930637)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 1958063) (lf 9076770979996205891734) (lf 974899)) (node (node (lf 101715094462601) (lf 123159530176596) (lf 101715094462601) (lf 101715094462601)) (lf 105565532897448) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 88521357631641) (lf 112713432342661) (lf 135805324288167) (lf 3162463))) (node (node (node (lf 95117487743109) (lf 116558702215196) (lf 95117487743109) (lf 95117487743109)) (lf 57727649128487) (lf 132505178579145) (lf 1080994218401956012)) (node (node (lf 5704491029) (lf 12885917760) (lf 5704491029) (lf 5704491029)) (lf 97318524526761) (lf 53332287332377) (lf 1859763)) (node (node (lf 10537361555) (lf 139653010145376) (lf 10537361555) (lf 10537361555)) (lf 1423205656265326620) (lf 53332220182560) (lf 3211535)) (node (lf 1335331) (lf 7896134315035445444742) (lf 7584161895) (lf 3342703))))) (node (node (node (node (node (lf 1204357) (lf 10469212167) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 918820095555379332) (lf 131951865233436) (lf 918820095555379332) (lf 918820095555379332)) (lf 468400752277356552) (lf 123709085524113) (lf 69826572574827)) (node (node (lf 117108525670547) (lf 1695811) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 53332287234073) (lf 2023543)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953510063) (lf 9445746397715736690848) (lf 3178773))) (node (node (node (lf 10000343173) (lf 1105999) (lf 10000343173) (lf 10000343173)) (lf 6778331173) (lf 876623) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 131952670539816) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 14698602707) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 6376087635) (lf 16577650871)) (node (lf 423355959239458838) (lf 12953526449) (lf 55531981545509) (lf 3178801))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 25841275035683) (lf 1712333) (lf 15772442795)) (node (node (lf 14027071633) (lf 11543740460) (lf 14027071633) (lf 14027071633)) (lf 3288719399) (lf 52232641372183) (lf 132507057856689)) (node (node (lf 18143619768341) (lf 15301640271) (lf 18143619768341) (lf 18143619768341)) (lf 64874877337622) (lf 119860996178076) (lf 17114718431)) (node (lf 53328528777241) (lf 55530505183301) (lf 9003074085041038983332) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 10201563160) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 1712209) (lf 110016382146554406048989228)) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (lf 26941055115281) (lf 48934106603593) (lf 811059)) (node (node (lf 119309428072601) (lf 139652204838996) (lf 119309428072601) (lf 119309428072601)) (lf 11946770586) (lf 123710025162911) (lf 3260675)) (node (lf 123708011454623) (lf 125908377182341) (lf 9076870068535266394310) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (lf 15235080355) (lf 3837319124235667931144) (lf 7047258185)) (node (node (lf 253959) (lf 100066832859176) (lf 253959) (lf 253959)) (lf 8560118009301034123428) (lf 8855446076609906966672) (lf 69826438324271)) (node (node (lf 117108525670533) (lf 14228676692) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766673) (lf 119311441764553) (lf 974903)) (node (node (lf 144131132739452940) (lf 139654083887216) (lf 144131132739452940) (lf 144131132739452940)) (lf 17114341535) (lf 6778806307) (lf 3326231))) (node (node (node (lf 11074117765) (lf 14362001415) (lf 11074117765) (lf 11074117765)) (lf 55528357404677) (lf 1794253) (lf 132506789159081)) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (lf 7315267629) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 84023517546408279781031942) (lf 117661166649416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388627) (lf 1794203) (lf 8389615707)) (node (lf 1302683) (lf 1153027619828400288) (lf 486445941139456068) (lf 3309885))) (node (node (node (lf 40133852209157) (lf 105563317338136) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 13758931085) (lf 68727060930667)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 1450159) (lf 4353854988144777674774) (lf 8892402629997261095088)) (node (node (lf 18143619751945) (lf 16107044943) (lf 18143619751945) (lf 18143619751945)) (lf 16577388695) (lf 69825498701915) (lf 141304358772929)) (node (lf 53328528744465) (lf 55531042086981) (lf 4353927054535982596166) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 1946361877) (lf 13893107776) (lf 1946361877) (lf 1946361877)) (lf 35737416572945) (lf 6510288983) (lf 2007267)) (node (node (lf 7969822190145161576596) (lf 131955757547606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362444829) (lf 9371954918371161129118) (lf 3350935)) (node (lf 106113677893777) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 12885426183) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766563) (lf 8560262142083443769540) (lf 7584161833)) (node (node (lf 1187975) (lf 109962437656616) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 5704933395) (lf 110621361574202983892762670)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 119311441666201) (lf 7986798679)) (node (lf 10805813389) (lf 2089135) (lf 15504023779) (lf 3211553))) (node (node (node (lf 7231862348606289805445) (lf 15301927012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 1794243) (lf 1925227)) (node (node (lf 5436219409) (lf 11543371820) (lf 5436219409) (lf 5436219409)) (lf 130304007577765) (lf 48384216547396) (lf 62129856716849)) (node (node (lf 100615985504407) (lf 131954818023496) (lf 100615985504407) (lf 100615985504407)) (lf 303125) (lf 15101288605) (lf 8389607532)) (node (lf 1826975) (lf 680003) (lf 130307497681093) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 10201194520) (lf 40134926016521) (lf 40134926016521)) (lf 88858040197222780681601030) (lf 663631) (lf 68727060930661)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 9076798002144061571270) (lf 1007735)) (node (node (lf 396334361072533512) (lf 17046683727) (lf 396334361072533512) (lf 396334361072533512)) (lf 106115288719513) (lf 69825364451415) (lf 141304291655872)) (node (lf 87046200935750735069642768) (lf 97926681115943859833552900) (lf 4353927053985891008550) (lf 3227987))) (node (node (node (lf 7379454313395251101828) (lf 109961632350236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 101553310987325458780586000) (lf 130307497500845)) (node (node (lf 5704458261) (lf 125357211287616) (lf 5704458261) (lf 5704458261)) (lf 91880723694654925561987088) (lf 5973401625) (lf 2023635)) (node (node (lf 1270064574955225115) (lf 126458870415456) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1024045) (lf 53332622901328) (lf 3326217)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 7047274597) (lf 3244399)))) (node (node (node (node (lf 4630585349) (lf 13422362631) (lf 4630585349) (lf 4630585349)) (lf 6778298403) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 102157552558725185994768402) (lf 132507192058031)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 123709622395033) (lf 17114783959)) (node (lf 6375612447) (lf 1144019870683611294) (lf 15504007331) (lf 3211559))) (node (node (node (lf 319495) (lf 1015815) (lf 319495) (lf 319495)) (lf 125905692565637) (lf 1679437) (lf 16040960235)) (node (node (lf 14026940557) (lf 123156845821996) (lf 14026940557) (lf 14026940557)) (lf 8707655931444491223180) (lf 48384216432660) (lf 508967238012370992)) (node (node (lf 118209782145171) (lf 14228774996) (lf 118209782145171) (lf 118209782145171)) (lf 30239925518358) (lf 15101173917) (lf 69827176611934)) (node (lf 35736342749209) (lf 1728707) (lf 9003074085041039229092) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 123155503644696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774371) (lf 1712335) (lf 68727060930605)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 9076798002144061472918) (lf 1007715)) (node (node (lf 119307280507017) (lf 125358553464916) (lf 119307280507017) (lf 119307280507017)) (lf 105565532897432) (lf 105785658223678075989245982) (lf 3195139)) (node (lf 106113677910173) (lf 125908377215173) (lf 131407143526599) (lf 3211615))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 26940786647049) (lf 114912724066449) (lf 1067481769849749676)) (node (node (lf 5704425477) (lf 139650862661696) (lf 5704425477) (lf 5704425477)) (lf 106114751783085) (lf 5973385289) (lf 1728691)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (lf 1581239) (lf 15101321425) (lf 3244303)) (node (lf 2617548835) (lf 8486430125394151096454) (lf 62129454243913) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2475346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd043718736960f1cac39f479b8e5e1cb4214479791ea13bc47688e711f61e5c32b879b08de11ac3048b0716221cda58ac8010eb6000a589c6e509912c4636f872f0e5a16c42d7842904621f241e98b0f8ffe1ee2583cb070f2d2c2e16386bc8f3723ec3cb865711ea1d6430486bb0d062c2c2bb479791ea23ec47b87030eb223c43cb879a961b01cc14a479b89261c34277881911de23b447388170aee15f425c85510aa603dc07680ff01fa23fc1cb8399072a029c46580a906420d040ea87990f361ffc3fc87630f02000c12880948f2f23dc38188f109de23b4473846f08d629c435c8797112223dc475862d0e0623c424984ef11da239c2358a710e0623c4377864b0cbe22bc11d85c1078612da3cbc8f70e0623c4249870d09de23b44738617158e03dc07f80fd096e2c24222864f0f2e153458584290d061f2435f87ff08de1ee41ea47978e8215dc2bc819d08de11d41ea81d50f6e200c3cb4b0b8dda152c2a8874911fd2c26360846f088229c2583c5a3095e1c12582c11b02a51dd63ff8774960712e4580c737066e2a8257fc19b0a5a114c2a14afd89ba137c253856e93cf279c04a4afb86da23fa57cc7cf08512bde113860d050d2bd62388410942b0d4c16c8a1495e71bec2f84af181ee055a577c49309ce0f2425d4aed80e61072575c5ff07962ba42e985cf04a61a144d54ae98b22164c4d54ae787f62a2c2f3859d08792b7e56f8ae58dc212e2571c11f023626c2570c22713592b7e25f87370786192c2e24add86721ba425c4adb8a96138256cc1230e360d0a56bc3f30ba51e9e18782ff014d0bde17b87a701292b560e3857c95a71a0c3684ad18a0e2b0a567c77d01292b362c585ce959702141614ac9812a1f44400877a958f124c25c4ac58c3a16fa561c46f0af92b0609f8352957f1c3c4724abd8f9210a255dc13b09b9182e1e4860b0b692ae62d986e509752ade27c8ab5879212fa280c50100b2055a559c70b13152ac631085be955f03dc25d4aad879216ba555c0f706711f2e31786d48ed310a43b487ca955302141624aa780b2142c0a94aa58ce62a442e04aa387c6170a550c6df0b612a7e546823d052616fc2e1844d00560faa4efc13b06a605bc0b9802713bd186630c8a9d88de104254dc5970e460fec30f85ec937f1c644df4a998c420a3a54bc03d007e0d1254ac5fb1527093c14040d981b214bc0c34787847a0a4a080c00302021d6c4008786952308fc11b8016951f165c1ef861f0b852a36381823d07ce170a545c561094e135a544c32106852a1e3258736860b0c140534a8591120db44384a838e561cda540c377111129fe3358a7d8b3216f253dc10d098129e603483e1083927ce1e189f294ef0c6c18380a694eb12240534a73818a0b440534a718e6e1b84397872d097212dc21480ff14df0f543e288010f691d763ae87c5085129b609d83fb09b929ae34485510dad29a62c585b094cf200c3af4a6588ea1b02531c63f05ba1aaa530c3fb144e1bec2f64a5f815e02b41d24743836214cc2b747418926132a36bc7430dae1d0252ec6dd0dc61cfa52dc1eb03da23d2521c309148528fe28f8a3e94b3192c1604a578ace029a52ac39114a70e4c05343038606294616c8294949f0f7c2de4a4d8d121aea525c3fb09c1292614d80a6948f05f44fa4a458f8e10a24d1c3971345277e19689de948708cc1464a41853a0d9a51fc1ed02d928f6214876f8ede1f3a50cc381143128ee2a8873e94730e341c780a6946f0a541028296946b0db44334a3386d20db44634a31861a08ec14b4a2f86660cc400b4a2d86f222a2515c5970b7928a61328292944f0fec39184dc944b1c0c1ef85c29447097419683529443005c1dd83bd0839287e3878a1d86420d0250dc42b1216117c23083ef083528661c180a6942f0b3c50ac1a9014d284e18180a69423196c3604a0f83f205b24fbc7030df6166c4fb84c0941b19cc1888a0b890a1d4436a4a098cb618242da4a078c1216ca502ca0506120c3447d4a05915e0c5c4624a03847618b41484a018a3a04140b849ff89f612fa487c90f002d27f6242841e93f7162c2fb85b293f320b449f80a693ef041400b49f3892627ca4fac4a501c127ce27484ba8f4b1fe43d249f18a3e07e40b949ef862e1b324f6c3170da527ae345868513d3025421489e78efa200c3e349e5894213724f1c5970c4217a24f0c5510af1277e197801693bb165c2f449db8ce60c4c16280bf0da9276629f85370879275e27b892e93ab128426b49d386da24e24e8c6051269273e04a805f0ef620043b849cd80fe0b124e5c7c3139302543b78784938f01fc06549c5826203824e1c20b04e527060f381fb014d26fe1278340937b0f0c25d49a18e3226824ddc6730b7d26e618c806d052926de02580ca895712ac38049b58b1626ce11185b09363000c04a875f10061df23b2c0030eca1d8a4d7c117068526b619083389357000c21487630ffe1f224d4c43b0a8d269e24583190da52696001876f0ed9268e1cc80a68f4f1dec40087a683e30d9416041e183e2078405344398872005a3b0c77d0efe1d843b2875f0f16000c124812a9343093c2e886e70681267e38d812309e213324cec2550d1617424cdc1290aa6266626586e90685265e235857c932b26542778505125d26564b484f31261264e4ad84ef12b9) (ReplayFast.packedGroup 6 0x1fc445e85130b0e2d262a5873e8fe3124c31d86eb097211142d280ff0cce0f5458787f0968f0de44364a3f808a010c4048a3f10092d16311869d0da52cee1bc886e965f089c5344aa5885610cc5528b238312151a552c4850622118c595887b0c5e07cc1d785870a3e0d82472c513167516a60fd8a388b0b0d6c1d742b581ee2b1a14fc377115e161444888cb06ba16a430888f70c2e23ec339860511f217cc190881911de23a425782b5053e14b4297852b11ca084c548823f14b70c84387881911d226b40718a2f135e0382472c5970e1e171c2df83c30dda18ec4798a9b07f609142708117068918ee24984e9096d0ad62c2889111960d742d4861111ee181447c859706ee22bc30b88fb0ce617cc38788190896111c47285bd046e1bb415a869d0d3e23fc1368a9b0bda23cc1f8849309d20de4438853f0992154447a42b58d9e17a4180826c853f165c3398543087a121434c86cf06020a7c008826d0bd21bb42df82b50c910a7e3398aa507c6005c14f86488b5316a407180fd01ee21c4427863b13be23d452d851f164518ee2d480f7109e03f443880e30c76147c0f68b2382de29c608b87b986421d6e38783428c7716a407e887101c60ddc457881911de23b44738403095e23d427d863b14e21cdc21f86e10e56150c25b88ff0a5e11042be81b90e6b066c03f89a28c7713ec47b85a901ee213c07680ff01c60c8438788e7102e100c1bb83370e6a12cc25b849311e6145c31d8245049e2a6c47c463b868a0a0c08b804b02e112ce25984450dd60f5431d87b70f6a1ee440188010ffe1dcc3ad87f10006199c124828105060bcc02e45a991ce205c20185a911ea13ec4ef89ad042e089425f84b90dc2125c39b8003088a1db41ea87b30f7916a61bb88af0b522c8c57088f69647114447788e90cde10f429b86c986f221c22d4c377164622ba2c2c8cb06ee22bc2d485850d9218bc313862d11f623e447b89df0cae23d4534833716451b2646585a90b0a0ddc45786c9165e2c8c47a4b2f935a084c27d89df097e23dc581c3c30b8d1b26465870f0b521b242c28377115e206447484af01c62c0c47a84fb13be23dc11d85c70786112c1f184b70a8628bc248852f06ce0a6c14e839f002e06cc07046c98e1e16141bb88af0d922c8c581c0f7109e01cc5814b23903223bc47489ad06f2084c438853f0a6e10f415082c31613020c0c98a2f06cd2c0e19080e301fa21c44d78a3e8d9316141bb88af11ea13ec4ef88f70476171c36483c3109e2a2e07b84be93bf13ec387832113be26b425f84b90b5a295e37087368d9312bc11d85c70786112c25b8543092214bc29586c893bf0cdc3cb8b03096e1cd42d286ea8f2f1b9425985b28d932064474823b0b8e0f0c1f184b7145e124c1b388f3053a145c38f80170d4b04d426d458586421c3c1bb88af11de23b447388e90c9611442c288f70c5a08ec339866f11f610f439b83790dc221c429b88f509f612e425b80f71612213c16f8073052219e612283408b0b11443258377115e206447784af0b461a9431786270cf223e421d89a90c7e150c2b9873714d21b84395833711fe12e4274850311e6213c38f856514b61d241cb83990b0a029c1858b228d4b114432588ef11d21cdc1bc86df0dc21cac43885b10b5e23fc19b83c30972138c27d84e90a0623d4479884f0a6e1c7c2b28073087a108431f85850e9116a646589df0be616a442780f7135a12e425f82130b561b841e188f70e6e192c2e345a99196277c1908377115e01cc2d488ff0d4a23e42fe85f711f623dc3398a568d4b01cc2f98377115e206447788e9095e1a944798493097212dc07e83c310e22a2c22886c90d62182447b823b0b2e19bc2e1843d0a6e1e5a364c4510e3a22bc40c88ef11d223ec502869d0cda10f42958749072e0e6436480a703d22c8e03f8b2e951717cc457881911de170447b860911f6281434e86cf0912268a2e0c23b0b2e17022d4c07311961c3c2f988af103223bc47484af0e561cdc3258a570d4a23cc24984b70dd60f0c2d4858911ee08ec2e046a58d4a2b9a52bc8af103223e42fe85f7140a23dc11d8a03057a0a6c4e149df8be60ddc457881911de23a427d84e90a0623d4479884f00e61a9447c85fd0bee23ec50288f7090a08ec33986d50d9e1d2c59148e5889611442e047078e0e1c24386870f15162564493884510d225cc47286231682145c57383fb02761a941ab89df09be01bc1358a5696871b4c36a84510c7e10f25a0c1eb03f21512598c6830e792b9e28b872307f62cfc2a18ab38a5a14ac26b4a8b8e122aca352c51f0e460fec5458b3f083e2b9c21e857f090e1a9459884de967f112c2238416967b0e241c380a696771d3c2b28587090e28e259cc89513b221aa4e8c9d10c36180c4524b3787760ef420b49d193a2225a59ac80d0c362082509c0fd158d0e7618a8a1287370e6c1ce80a6966704ec0b94b318272029a597c06d019526a621889a8965b010c0b54b2b88ca117c36945c78b8e1bbc2e04b2989261332593c42d086e150a592c46f0d81277631485bc8a9318744ee45458a9210bc2a2478780d61e1a591c8ef06ee22bc33982bd05360a843574b21822e152c26d4b1f8b2e16643574b1d84660a7415d4b1b853a084258cc6ed0dde098c34f85e8962f0c640388294893312642a684c89623)) (q (ReplayFast.packedGroup 6 0x201c439887910d603dc56e84b9044a085c3708497092a000c39b876d0c9e197451e44b38a060de442343ab86f2211c44380f715ba12e425f82130dc20f0c39b864b0cae27c444142ff85fe233c40a88d5109a276428180f715ba2cdc2f042ff89660c2417f83ab16be011440e80470092201440689d90a0603dc56389ad1062089c2898837054213642cc866f153619242b286ac96bf0c2459b83ab90b20eac28180f70a262b1c4a14b37861e2862259c4b3103a20a440289d90a0621a607b8add0bc30a8425c8213057a1b8454344b383e612cc1b083af0e9e160c2f083ab8642216444d850301ee0ad44d68943044e0eac4a445e183e6286403f85e10a0621a4429872b13b20a84506ca87058117865a9819b06ca07c415d864b04261cdc56e872b01ee21a2259c4af0bc212ca4f8c62d0b8d178622f846112a2216428180f7097212fc370849307861cdc4a186570a2625243168416896714dc0f98a19090e01c42f04199860612bc5a088e5033222b446284b30e5626be1c288c889670c844d7888d0c2e22c4407814508061cdc32b88c113e212cc45e49f1966e0d024d7c35b00e626bc4f84199895e2d040cc88e58e1e283442f881511aa2392259c4e909650eae230846309b2045c1a28245049e2a6c4a6419983320c3c28f84af16820eac1d38b5f1432118c22f858696bf011402189f096870de444344b3864212ca26fc3c30c75136626c86f709bd12ce31d8ac701fe03b419b84b28333147c2578b4116be066451f800d008a0014021811502d928fe2578b65143106660a281890a7e14dc5a1881d1052205451f843d01c606644d68213058a190c15d4b43895e2d0a5b3c72307f6137a5a1cb5f0a3e2d041c28a1912b22354395832116c61cdc07181990c962d0c19c4b65885610cc2a34b6388c6117c46a858706420d0c1d48b61822e05ba5afc51f1682121c03780cb0bc201fc03e852b0b0e0ea44f8817501ae0452258c377053e0c0c20184b10e0e2d7c45888b7115a231442580f7135a12e425f86e1092a008c39b85ad0c9e29be32e8a6f08512d7e3838b570db61c3c4268b5b81ee12e25acc75d0f692d5e38384af1436290c50c83850072209c40d8833107a2054402884506420d041a180f715ba12fc395873d004607fc39b86b30d1a15f40e78ae2948712bc2a281ef061e2d62258c377053e0c0c25888ad117e2314387832114852d4608b804b02d92cde122824f1536230a521cb4f070a0d0445e88c9048a1cac39e87370d12195c4618a9b118112c6258829e8f031fe43c048db898e174a258c4af168212c446d83a7166e0114021883302e605ac27d851701c62b1c41848db89622cdc02184b1095e15145a08a1b166e0114419881509f61c3c5a9816d0a2e20c41c288450aa21fc2258c4af0a8a2d04593809701360c3c037807f0196111c2a1852f0336040c08480170962038c257854516a613ec4b488db11420c844d68213044e0aec4ba89bf04162a6c4bb44b186b608cc51b8a430576189c4e1430389620c0c5ab8b51008612bc50d8b5b14312d760ff802315c52d6e258830316ae12bc2a283110e0e07bc5acc07f16a6066c2978b4b03e12d5e38388ad109603dc4d68213097212fc37083c30e6e192c2d688c10c52171a5a8c4b1060612bc50d8545157e2d425aac21315b92d4e071819915ba12e410986e1150e0b125a8c3110e0e2d4450c8815100a203407b89ad0426089c41b8b03897e19cc3148b0296a318bc50c8047102a201414880f715cf084c4d64abf862207bc4e3485f8e122afa383c4fb0a06217a181c4b10606010c0378b36860712bc25883030e0e22b445f888d0e1e2b9c5a788bc95cf0c842578ae7137e230a5a7c38511922d362a88b068e0f12bc2588303168215141888707169a011440a880d02da038c0cc89ad0426089c1628673106d2d362578b41062215144e38b36969711442a14b4384260b1259bc4af14362862573c62315cd2a9619089be92d313ec27489688e0f12bc258854516820c444e381451436145c3834a1b885610cc2a14a0d8e1a1c3c46c4707870a1c1c3f88a19108a20cc2a88830938f12244e34303968205145938545062e18bc1ad8295052e28dc1228047075e0c0c3a68707141a28744564a0d8c5e28c411c8a1b002e040c0b581b301ba029c2efc07f033512c62578751090a0e142588aa50bbe2cdc0a28b410a3e2834383858700de152c3f84b3786221d441b08b37168607cc1bc880914312d0e1888751075d2cde0fd83ae941b0c442428751028a2d0428f87070b0e152c29585e10fe32c1c4228a188bc72cdc5a145e18196114c03f85468bbf12bc3a88aa5062212143178a0d0daa1b4c382866d0bc2177c0218a188bbf12bc3a8848506222a9431786d50da62834382866d0bc2177c0028a188bbf121431786d508a212bc3828b4b0a260fbc2ef841a87df0eec1f745df8da60ef40248b43080214b42ef85e30fe12d2e59b83ef084117862288097013607ec03886af019601fc15c807d0a8e0a4421b852d0bca17843f8ca2f0e0112c61c284850ea212bc46488b3102222e4456872b0e120c843f884e309d2140c45e884b1682161c295856714ee2d0c31786230c52223446188c1044e162c4d684b10dd51fc6384872b117222cc45884850ea21ac4201837910da07cc4ec87370c6e) (ReplayFast.packedGroup 6 0x118c22a8461120e25444ac889b0c2a1cac39b865712921d844a1851509b2045c1a28245049e27144a647618e1e0c8454b84930c762b1c1e580ed066e0a1c1408057080e092c26681290ec20252263c3850e1e2d4c2c084af16821e744a8895911ca0d6c44d870f0e561cdc30a890708aa0c8454b814516c60d0c1a0873d160e145412586b3034a250c31d8127098e0f2c208876100ae0252472c3af0b062d8a3cecb53095e2d043b684b08efb27641508b09058112c62588a188edb192c39b86e10e5612dc49383c913b219bc4c245818e1e0de419084af16820c443a883850686045c3b6881d1052010c404884513b22d4c395873d0cda05b434185810da11db61888751070a1c3c1bc8633147e222c245872b0e7a1cdc341864b0da118ce2578b4106221d441c28b530eda192c33987370c661cac4ac476d86220eac03f8a1908ca117c368463386221d441d7835b1432122c03f80cb033601841b281f1057619b4121801513b10c0e09e819911d223bc40c88eb06f221c44ec81ed05422c2418182c30c9619b4337873711f623dc36f861515590c0e27f881911d2084c56e80e3033605f454888f70c1e0f240eac797096d04f60cc8377095e2c9c50d88e5027a22bc45688bf116a0c0c46081d50a46212c07b89ad097212fc10984910dc2124c1e18737117a192c2e386330e3e1df44468059154e1db408b88c509ba0fc430c477d916a20443158621118a0ffc23784d70edf152c2bb463391ca22fc456884b01ee12fc1e1870f135a084c45a8303118212e437087370c96171c24988bd095e148c464876f111a0164553876d022e231431986190e460e0c1f88afc8edf18ac31088c511861526344873c83ab0ddc457838511ca0ddc45f88b506062304190870f116e22c440788af11921cac39b89df117a075416f8549118a18542378ac30cba193c2bb86bf033e153c34186890d1a10a446183410f8e165c3918245100617c42f4877d07e2188404a841100ae22322a4c4af1022286c14fc38314ed07561bb88bf11ca23243958737095e22bc5a081450a8a22d418188c106421c3c40888b71162062450d829f111a1524462846f158619743278a190aee067c054854f03aa10a43b7879c8a930ddc45a88bf0e1e22bc18188c1064215224efc4930c7615444ce476d8c36192c18188c10e1e22dc458880f135a12e425f8213044a085c3728497092a0f0c1e280030b8e1db430e87b311861f3c12785d10c7210a22a4c72b169e0d044df873d117a091446186830e46152214fc35b075e1d4c50c862b068201b41228294827b0a7c42f838502791e563ca8094933b15dc20284c88607183c4ef429f833204f414f831106062d5a39ac8310a961362181c30906220b7c47284af16821cd402380491066208440a883d166a2034181832108de20dc35f8683133a27144df883a938b165c39185f0933b010c02288e5095e20c42908ac71263038c0b6429f8332239409e84af14360a7c2918735008a012404f880501ee12e424884931062136426e852b0e3e15ba14fc13d0332239439a829f1029239627f84fb12610a7e39a829f0e561fbe1c288448f8b0924101429f8e6a0a7c1ad8833060620dc2578b410a8a2d4c022804302da148440683210092011c1c289bf108a20ec39e85970e461a0c2f84735895e286c5218a188607277c308860f112d0a7e257854516a60c845a08a1b07060e045218343014e045c596413d83320ddc40b88e711da206446588eb11ea13fc14f884f01ee2adc4d684b9097e23dc10984910dc21b94249849507860f141e5873711e6192c2e385f3027a0b7c181889100b22a9c10b8af1050a073c1258ae2860717cc38788ed11ce205c50286211586193c47c81c1039e10a44ce89e6827b12bc2a28a1b164e2d4c16282bd00fe064c041829b053a28bc00b80a7027a038214fc8f509fe1c3c19084af0a8a062450d8145053e23ec30a846f1586277c2bb81b9033e23dc18182df0d7e1cd444888ed102e0b3c1a0831d049602a43cdc09503aa1e563bd88010f291cd6341881905fa0c2c053839911fe0d042a88689048a23cc47c85e18e46278a181c4af0a8a20645938b530bc20c0c109823f152205f457f8a5a8bc3151440c8a1b0c96114439b85430e5614bc39a88fe8607151450d8b2715520b1415e854300fe064c041829b053a14b45178017138a029a14fc4af11ea1c3c190881914360ddc358829f140a0c4c1808891014e186c4ef839911ee26fc1a088ff11f209143958b070aa21cf42cb861d11e61a0c39185e8853f1ac4257854511ea13fc3878321103223b4473881714360ddc5a9829f1122186c4ef88f70ce6239418186e10e5a12e425b80ff01da0f143cd87c90f8a1ffc40087630fde000c333824916210c0e2a28a1b0ce60c0c4df861d11f10a7e47a84af0a8a13fc3878b53053e178437084b707860f2447b89f18ce608ec2e345e18a8a206450d87370c961784472c19703d2077452482c08bc3151450d830390320c0c1cc8397014e12c603f83ab83e2066a181c8ff0eae0bfe39e86830d990a7e2f9862b13be23da0ccc37708060a7c18184b10332178417f88b1116e22cc45c88c51096140c07b83ab13b218dc56e84b9097e1b8424a80230e6e195c53745e18e1e23941bc81f310dd0bfe17f84b307570de41d58847110e))) (q (q (ReplayFast.packedGroup 6 0x1d7e401875e8f6f200c3db477b90021dea3ecc8010fb916563f585948faf1fb42ca47cd8fd2165224fc7d7093d1e0e3ed849e8eff1f6424f44298f9a10a204ac78301291dee3bd80948ed71dfc04a40038ed6000a3b3c76700052676276899c8bc72cac2f14a53807a2b8a524c00b153d266e38d899a88a711742294a4387722ba251fc4e9158d28f62328a6293ef0f044fb49b58bf626d24e7c03b139d28c62818af0945f1c8c5304a1b8c5e2c5a2e0c6210b81285e28e8a7893cf17dc53449df8c5628c212dc03f04b5095e01f8256825700f40954259807e096224fc3b7093d16561dc85948d2b117434a447988ae11e21eac3b307a91a4e22e86928d2f117434b455f88b6157a2aec45b0ab90f5e1d983d687a70ecc1e9405f8076017a02ec03b00b9016e01d805a87f301041fc43f780820fda1fac04107e911de22b8476825f00f4097412d807a04b24ecc6251631271e2328b1e9387119453949938e062a3a1f5c3bb07d501de021807680eb010c03a448d88be1232247c45f091d050e0228142828301140a0496985a6270a138c04704e109be023826e8d531194354426d808e09b2139c04704e51abe4b489928adf118c2b744ad877e12b21f4c3bb07d10fb61dd83ec8d57119435546ad88ca1ab22b8c4630ae110061de840087fb0ef41fe43ff88ca1aba0c8c3bd07fd03660c880d88e87118c3a149c18d1226a62c585d092630de443d48c58e460fec2f348b587f62bb23c0c781012922c60018a670f1121a61bc88808fdf125c37547cf82460d123afc75f00051f26031828c8f8f093c14147c587721baa14cc2990f891e76308861713011e161e4840a8efb0f242da40c5818a285a3b6c6e70b611d8e2d887618dce0ce2364c30b014d18ce52b84b886030c4c18080a6896b045c1228344896301bc4e3445388521a4c3e388030fe904f60718ae6818f0ddc09e80c706fe22ba063c13d06fe031a1d5c45108a60b0214fc503053d031e364813d06fe031a171c13b09b1031e47780c705c60b3c47489d9027a0eac189807f096223ea259c13b02d912c640c88e906560a841ca836711fe05f4541864b0cae0b0c54888f6875720644778a5302790c0e039817485c7031c09e82e30c962a0c1ca88fe85c7206447788e90ef9031e063837f02790a7e07b8adc841f089c4c040c7895e04f440c839511fe1c2439580c711ea23b4473881714361cdc32e864f0e560e441c98b070e7a029c2aa854f0d1a02a44f440c7827a23ec40c84af1436031c189830114a5031e47a820f11fe1cac27d87090e6e192c09e875711f620642578a1b16a60e441c9873d014e1a0c03f86d1018e0eaa107c3950279066633985c6827b0ddc1718b4703320ddc17188b5115a22e445988af027a2764107870f09fe18dc45c8811116e22c4407838511921cac39b865d0e560c8450c878506860d0439e80a901ee0b2c56e8b5d097d083e1bb82e3115e04f446288b9115a1c3c408838511921cac39b864b053e1d4450c873d09162b4a106c20f041a1c02171c13d03320c0c25a82e3033204f418184b1095e2d942598379108e21dc40480f715ba12e425f82130dc20f0c1e487371106192c2e38761110e0c4431982bd053627023b0c0f715ba084c25f83c30792220c32585c7078a12e424a8497004621e44398807095e2d944d483210e1e193c3ce842916721f2431087ff110a1d8c0018253068118ce3a8862b0b030d841d744b1896224ac42a88211206140c07b8b3713b20a845848b55057512c6190870f09fe2a5c258846308c2216407b8add097212fc10984910dc2124c24b849507860f2439b89431292192c2e38581022e138437a86ed15bd16061e48949078a241c22a84ff0e1e2a9c0a9889b080e18ac310895115d62532258c70f064213fc54b84b106122cdc406881d104e206c40289d901ee18dc25f83c50f3912c627f84b1103a201443489d8896313fc5a981f30b02214c07b84b90dc21cdc32584b08b031df41c2876c86070b8c09e819911d223bc40c88eb109e13fc07b837910e2276456e82a10972084c58486e1150e0b0a171c13d03320c0c17184b591a22cec46a8815166e235446789d9102a0a84584877d0576192c336866f0426238430588dc85c70c0c09e819905c613fc25a837910ed12d627f882112562cdc27f892b1206276441082a116121df415d864b0cda19bc1098937126618244d684b50b690b8e181813d03320de4171892b104221dc3198937166e24ac48189d910420a84584877d0576192c33782130e6e24cc36f86090b610b8e18182e30279131e5b0834285c70de42578b410b02131c40e8829101220f44ec863705c60b7c184880d0fde1854021881b104e01143878321152e051439587370ec21974418879d0a2a24c2171c82906f2202440e89d90c6e010c40d8827008a12bc5a0814516a605ac0b6835b0a2a203441883850c7621141e2872b05c61cda263c58106f2131c44387cf11cb0e1444547cf828a1c3c2578b6506f221cc43c872b0e6e193c32e87848f3b2b7425c8225042e125c24a89aa85c718543878321152e1d8417182f30d6a1cec2adc55b0aae27a23c2c72b06422a5c50c83430e7a2c1c054868d034a02543c2877f0f661ffc3e7878b085212542ab84b901da04b2263c385098e0c2416f85810e1e0c840a28b3708ca) (ReplayFast.packedGroup 6 0x2b9a604c73313d12f862d9804b17c1301e02582df0519301637285ce98071ccc39d4c0187c229ea548c47515212c9e1138b2697ff00d41f54bfd87e6173a5fdc9a50f792fe618a83ae8ec303dc3b04bf78896171a5fac237047e10e25f9c5970bd92fc608b854b12d12fbe28e84c097db05cc0b881e902292fae37884d697d31b6c24984970ba61d7c3df83f497cf08c419c43198e2a2a22182c31906092f861e184188ec3089c3b08be097cb0fd45f1c7c115792f8611385b297bf054459085788287121421040df81be050a5eec6e30e792f0e3298bc297b70a941084121865a0cbc1dd411d824204744d84bd984460ba454a4bd7864e0ca43af4bd58e060f7c2e18bd38dde1bec2604bd18e26154439d4bcf89f212fc59d83c513d12f3616d826c979716bc37284b6979304fc2548a26958f13ac563463d8c7a1baa4f5c6c10d7a11d423589ea978f1bc42de49cd861e27325e2c49709752f0e2c689b2978306740d28578977f0b2c1648280977b24dc4b78a9b130d2eee553819d0a012ee655e858f0ec92ede403887313d12ae65ae89e88fe71c942cf82690bd108a61e8822915710bee3d482fa8ccf199c214c4290fe52ed624a84b68d1f1a3c39e4bb38382047c0aa4bb18a1624b25d7c6870e792eb602c84109757197439b4ba9816a1b025d3c457174b116c2bb414982920a0a5d1c3b7076612da5d0ca9710251f463e88476973f115c22e86ba970b163c5c24b9d8b2e187c2df49bd81c626f25cdc947122e20d44f44a4b8e46292a10ac21504920a025ccc34114ce0d0a5cbc59b0b892e5604180369727071c0a84b9185960a125abcb4d16ae19643ed41198a06039c08c8150971f196432685ad15f2269424b80e709752b2635e86c105962b2423b4b8d8d0619225c5c955002a002c0098852921f24fc48742e785ce0a1a5c4c951002a002c0098016970f1c343a04763844e1d8a5c2c2190b612e0e02981cd02ad2e060e5857c95e71b045798475159d2dfe140801d05092df602c82828b27164c2e94b7b807a00ec0aa4b7988ae117435f4b77888212fa5bac2f107492dce1df83c10e011ebe00187ae96e3115c22d857a96df11ac2bb47e396761e043f18ac70ab92db6220857c96d70edc1d984ba96d30bbc0e683a4916306fc0d28150825f124c24b88b1025d2d965678aad0ebd2d8e0cf873e83b71e540ed4b5f88ba116c39d47c5876e1f12579c6c10d7a11ac5794b5d8d1a1cf25abcb4d0b6a0f3c3ed4b5391362d4a5aac65915792d4e005801500261faa5a7c6890e221cea5a6c64d0b1a16c259dc49509712ce635f85750dad27761ed89dc921f002c4874b3583820542596c3af07121e9a54fc8ef153d29be0058a6e965700f401d8152964f162c2fd85b0963f235400a800b002621d258cc4fd01e212e2137c2d904dd2c5e1e485b296231a0c35e4b0988e211a45734af38d0e1f6a578c5970d821afc32586830b7a179c576c3c315d70fc42054ae98e2628ea2a4c7110a912b9e2a7855513d12b8e02981cf02ad2b7e57984e095a7055c0a8805314a5035624b811b01a929e60058a789587014c1798286955b125c25c4a9f802a004c005882c8c17196c305474589b213743a28a9e955302543fd8692953f1bec2f34a9188d627a2547c54b07e2136253cc013002a1fa2539c6fb09ad29be00a80130ffd186602c85070c31243e00a890e94cf092c1248a52939711644e583f8835b1c7435185e681bb06b406e814294c701fc15d428b848a0d1408b816d051605ba530c6a30b3a192252dc32b053a08cc12e82110dea0d4c09b8391014e01b4185828c94af24ac282894489ef201427b880293af295c4eb885494af13cc285885c948b1424282885492d3136426d87230321249e38185990e01248e1998331086d247e037848901950c8e19183250ec91da62a7855115f21da43bf89a50b1e1baa48dc7030b89060e19984a50262060c070491986620d9a48ac17502d614440a1491390d6089c44145eb8bd61bd42f7490f80262022485c385169a2562484c29b053a1f7405349038062021a474c2c1057619b433980150016090a467c8ef0542002c477829d0542004c41648b38a0a2b0a00bc83d002d225641988ce90a721044594805900a214a43ac815112920b640c8874901320b448748039062200a400c83b10011ffe40487fe8ff320dc3fc47ed908a1fb23f5c80d0fd51fa640887e88fcb20843f2443d905210f23d9c8270f650ef602483bc8763206c1d8481d808e25a2200c46108010ff623083fc832311840c847dd90521f721fcc45907f10fde22c83f687eb11641fa43f9876a0fe21fbc3b507ed0fd61da83f4887b207421e4015802a10f2005c00b0879004e009843c802f247c00b48cf922a005a459c923002d214e4298016912b233c00b487591d2005a401c913002d200648d80168fff21d400b47f99232005a3f6c927002d1fae44a80168fd322cc00b47e59206005a3eec90b002d1ece4848016886f10dc00b43bd877a005a1d8c3b1002d0efe1df8016885b10b400b43bb8776005a1e0c3c1002d1ec63d987b08f271ecc3c9478f8f661e3a3bbc7b30eed10a63f28428812b1f9404a40038fca000a3ddc7e50f751d9e3fc87668b2b1ffc2ca449f8ffe127a3d0c7ff0f411e2e3ff878a8f831ffc3e047cd90061f323edc8031489)) (q (ReplayFast.packedGroup 6 0x168448c81af14aa0e7c63482dd05721922679c29d001e0024520833104662c745318085002a168448c8c69035e029a474c2c10cea23a2300c677002917ee1678cf28beb17d42fd897f0c0226022fdc5fb0c1a261a2fac8a3114e17d44524cf3966e0e7a678c6570b6933be1f0810f09812bd602b8af4987b05540a98c3d159d29060c089231481318e07b8be718c60ce207ac0f504511cee0738aac8d671ccc2a7873b0d6615da676c75f0f3e096a224c6d308921b32152c2a5123133ae30783c909fe12ea674c37711c5339e04182c499c7238c1d0881511aa031c46b8ce306ee22b4188866d05420b0403f8a1899cb19ac2df4ce38a8214e458f4ce18742031a66fc213053d337614d82ba8d4b12a43524cdb844a085c3b24cd98e3a17ac2f3859f07160e341364cd78ce219ac5c54cd5833a092c3cac79503ad334e09183f899a329744df4b1b8662167c1198b1a999f0c8438c824f0689333633a866d1715332e150866d0d3219225e3c6fb178d32be52783df0a3a2f4a625c6090d7d304e1ad806d02d51da63e287688d6f115c35b4ab98e2a2ae2564c03f15910556029815497d30edc5f4450780aa141a5f2c3b517c92f6e1868c4a825f0edc0974a49801e2922536c72714d9035607380d48d0316845ed467b8cf610c4340476988b61da25e7c55118252d965b58b6495732d7c55c44bd897a2f3a564cb7915911f8e22d87e293d72de44f54be98dca2fa2656c3211555141e2838af4984f0ecc6574b0988b62c22389c71319592a4622e8c269333115c548471b8e3626624d8c03f1361332627c8b6e823b00f408e455b88b6156a573c45b15cd301638b8c04891f08f42474c8b86aa322a5f2c45b17c9315e0068b3c965f18045974c4b8c3a312a5dbc3b318ad1d1638e8744825f00f40974a5b90f22eda524c35914b5285664e8a148f0f1e1c5244a6d8a2e29b2638c62118e1313630f8c4c81ab0ca406a47c986161f2253ec70314f932563168c9498871c7c6214abb8e4e2aea562c59715892f6e1988bda93bb19c44ee4b8789d22e1a4e5c04113952b063938ac0996b1c9c65a4c538c46314a0d6c59d035929e645c8a78830704140c14903889e240a200c049080106460248190997b25640058cbc998f0da44644b17822e06e40b745f98b1617e458b4cc585420d9a661c01b020133061ef84c0997f048c2788b928bff11bc2ff840a879b0f3411885b2997b256400a80130fd914c60db85310add32361c08367040e0a9a0c2c1850666004421d8c8d06cd301660284cc992f1bd437685be891f18b41f18c97091e171a65dc2650e4a2fca640c31519011f2611c87c89917322c18a8b3c97cb15442a78be48f0f18b43c34c8b84ca189c6454a7d87be18b453e4bf38c422fca631c21f18c50ff602483fc9973196c6424c6f8bfe1a246374cb78b3e097c2f44cb5895204fc2704cb388e2074c2be4ad78bf2162c56b4cb188e2104a657c3c7079a26aa656c55115d21b842644cab83660d4a654c1b709c1329e433836d109d3296395873a9947045c59444ad895a1c02650c65b045a321264fc07b03350fb6260844b07d93276022804706a5326e14780290529018e1858063193308e414b4c9780d60f8c20d4c8b99160a540388b3c992b01ac649c23d052d123e224848e99231cac2a44c8f87f61072646c2d5054d322e02180470529322632b8c84990f1c5456785550e7d32162c585f50b61270638889c0990718fc1ff44bd876e0ecc25e4c8180e20a5a63fc0f3009e055a63ec32d04d20d4a63dc07702e5009e0b7802702e531e601583ee89cb227445084e5113d31de19683bc8ec3184c3b04c7581fa03bc42d46c9859e1b22639c37906d623f2560c32f158131c62cb823d046a0ef42f64a6f90f629ba637c3f30e2615442e786df0e7531b6384873e8bdf1c8c31383fb0bdd31ae02c850702ad31a616a82d904210446009800b0221319e07e8a3e98cb089c19280e5067112ee25d86e50b5d318e2d68b8f092a12ea630c54f0af11dfe55e877f0e621baa62fc245051931762378576977316345dc4c5b82761c9c28889e498b306342be4c57962a1ed41e94a2986b228a22e8c2c9058e1742206c413081a13cc1fc4c55843e1d920efc1ef03bd314e34c859d1189314634c859d0bd1313e1f88c0c826304c40b541df83be029a626c59715362f344624c4b8b2e19cc11d85c10b7e0b140188703089e0faa53acb45188229d2624c0af01621b02623c1eb0b09311600f83d6988715943a58748949f1c0c5274c418d3a1c740db8748987f0c343664c3d81e603943af4c3b86422b6261cc09b00e905560e781549363092c12489b0986f06d40a044f58e32048c27a83f3186d1d161fd8744986f0d1437484cc986b14ac2b74c338e2a2872618c7150bda091450e4c2f8dee1302597c657165d1d861e48760985b089c2da4c2b8c1a30a61138280984f1a3434389e8984b009c0198292984711bc2ff8a4c9843071c2bc412b819e04aa60fc5ff07e6104260ec5f50e221a2456649c18bea270260dc6df0e6d3066237857a982f035c0a04c158a921b7c2e746b78d6e2a44398873c98270e9436b8ae903861a343438733152215da608c221050d303e26c81b715f92ffe5ff85bc98131cc46044c0d892613225aaca5d068119363268b5498171a242a486d70e62) (ReplayFast.packedGroup 6 0xd1c007800914820a740428cfd19ea07f21a3c00f0012290400a866d010a0a7448c817b0d920cfc67e820e867f003c0048a41002a19b4042829d123205ec36485a119fa07f419f821185a2228c452821104e3084c6444211853a0cc41088c6904e20e5467f433f85a20e84007800914820054336864b010a0a7448c817b0d9233f46798c84863b0d1c36e833e85a328340fe812506da0ade06388f08193346c0fe800f147a345c14e800f001229040428cfd141a07f46888393001e28f41808a0d03fa340c0fe8125001e0024520829d010a33f4198859f04d208443928a3d056e1c14064839306020b7c1ca80110fa216242f883fb0959032614e8393001e28f418083310b3e09a409280091482021467e8725072a283468d87550e0a18d43f985ed05a216244e183fd063a10c4064870109aa13442c38542947b0a741ca8d1b001e0024520808519fa0b044748a610c6a28f43f94a61801e0024520829d0b3e09a468d808511d20b043928395024a33f43828a6107f628f42f84a618662167c3928125001e002452080110959283614e8085001e00245208cfd03fa346c59b88e9141a0e1436f872b131e2614455860d19f126de44e861112bd1f463068657162219222fdc29d010a0b0400780091482005453085fa89d713ac249812309991ebe37386d906811e7e590873e8b130b44355420996720e920fec00f001229040fe8209199a2632104c1fd001e0024520829d010a33f416182c1046622a44c6830102f60e4c69080c501c6066a0fec00f0012290414e808519fa260c00781fd134602141cc86c9072a0e14092860901520a744b28953124223f445488e305e21c3c1d281b904121624161821316ae0a022c4c29d0662192c15b8227050216c412285890421082616082bb0c96084c360828708ce26da0fec00f0012290414e808519fa08240fe8b1d05820aec32582131306264445486090e1233e461686df159107f6007800914820a740428cfd130604944b28991171a185c16f87af04260824143803b16f20a0438481fd074a297c3e8868d0d1224843cf825b16af26b454480ff01da06744d8479f8f3e1e8c5ab80950e662d8a3e8cb79169a1c2435e8c4b0e7a2ce432c86df0e6616cc1d983c90eba1f425c6c2df0f5e08cc45447af8412003c0048a41053a021467e83310586192c4c189910f5e22a4364817b06cd1ebe38486091242254c41f86c10d7a1a3434489890b3e08441228269050a2dfc47180b106820d1c1d28bd7033a2b3a104c8fd024a003c0048a41053a021467e81fd03120e8459b8b1d0576084c160864b0552259441f8921130622a43088cf9185a1b9c1e8833906fa03b43d74125801e0024520829d010a33f4154833103fa062425782090b3e346c68c8c290422084c5c682c111d2192c687883f12a624844c1898d0c22330c4c8870919f230b437386df06721cf4010868d159223f41be837f14321eac3d688e301521d943c0812515112b2639f82f1074a30ac14386c1016a2d8c20484410aea2b22661c611124220fc1c2839511fa238c178870f135a0e945448287019e051c6614cf58f3a33d46814d0f853a02145c682c10c962a0c1048d1b010a34640078331053a00245208cfd0b3e30a41088213171a23a4160864b0f3a12bc0fe818919ea2bec1ca89a3015234441b6881711da239c465870f064226b45448c2d019e00845cc810099eb0e146874b8d86620a74104859f18520844042800f0012290467e8b37056e33d40d78301171a15046918a610029348e1b688ff11ee23ec67dc65715052e36007808519ea06bc1808331053a08242cf8c2904220adc59b82df1a3634640048a4119fa260c47e898d0c2233ec1ca8991074a14f42a0897b002a2e3459c4cfb853a003c67a81af0412002452083310b3e30a410882b70bf6298467d4c298412346c0428d19001e0024520829d19fa091410282bb05be2cdc67a81af060230a44c18c2b131930a66888611185134864c18d1f95c2238a68ec36d1195346e12f8b1a9a33003c4548d171152003c0048a41053a33f445182c1057623a43258213114e182468783851a15345e59b8d0a8d93003c3644cf985820aec32582130b610826042800f19ea06bc10486c98d922c72104c085001e0024520829d19fa082410982bb166e3434679c2271a25083e10788a684130214679800f0012290414e8cfd19f2192c1608b3704123456681898c8413003c0048a41053a021467e864b05822cdc1048d13930634461b688f68413003c0048a41053a0214679864b05820b3c16182090cae22a44c48aa511c60e54356864919f7150400a4cf99a263216688839519f2228c4538c85114933e667c8cfb165e23ea67cccf9115134466888d151302279c4c34d159a12324457d4d138bea0e146878d11931a260c64289889a1f1cdc36f872b0b622612686c8a91a170db44484d0986da23e2683cafb132134165ba898c9a070db447d4b2f91f22cbc47b4cf991fa26341788cf89a0325fc57088de99ff229c4558c91114933f611b8601058533ee67d836d11520bc44c64cfb86da33e645488e313062a544c44cf386620a741b381af010a003c0048a41060233cc4744cf78e562ba215cc2b9074933d614e89188c0319bc30042b983a228d2042c29d001e00245208331010a01fc00a8a191346)))) (q (q (q (ReplayFast.packedGroup 6 0x326c63b4ccb830231a2661c26518ee2fca647cc370b8531de1978c76822304442604c8b818e259a644c5130b0d32160058013002a200a634c0130016005444a4c47988e2622632c61b0c2224ca62bc00b0481312e1bc8964988f0de44424c4399c6238261ec541001530de1f383e5087a30a600980150775303e00980150016200242fc85f06fe2a625c6c3e50cee171a5c0c3fb0d3a188c66c4b5786d6221259ec69d18852ce629e8884966f0db44544b2f86da25ea596c36d13112bf64bd836d11e92a6657e8a98964300543f24afd8e1e0e544a44adf86561c0249bc61b0c2e24da564c36d13212a663848d068ec3260c3b08964952b165c11d85c294ef1a742f44a7587ce1ffa4ddcc3709ad0d1e11d85971375027604e8346867f027419f4085813a0212168c09d05a1032604e80c894e70274645439d813a0e72300c09d0c0123a604e88e883fb02740fe4125813a0492088c09d022129a604e8c5694c3027453a4a57813a303a0efc09d03bd0c1604e830494ab0274596400b813a002a009c09d00251e9e04e87a6949302745244a41813a2cda00ac09d002928f604e8b3c818b0274062439b813a0e6a4d1c09d134528e604e8a388b5302742d447f1813a1fc2180c09d0601285604e8a149433027457e4959813a29da4aac09d14a9254604e8a18814f027405341e1813a07824a6c5970ce6293a1eecd09131101ae03583dd191d252668e88e2928b23241bb899092871d0c26d447f946623f41bb88ae80cb01941ee847f084124fe6398a84926331c454c492b86f20ddc43888af0a72150444d8a9e921718342d8490987c60eea477c43b10f523564638673131922e64c488c7131a226e2ce8cca90f7259442cc8890a8214e45c547d1822e1ec619583528d930fcc2ff42f585ea0e9204ec09d12a917ee23a8b80895b1ec41be442b934a1f0a04ec09d12b20db41c288ee813b0274230893e813b0274358873908561d4c29e893088c703dc563442b885611861b680c6885724fc21587d111a910ae04e842b12861284384872b08c215244a6446188c2118c39184e1022e2a22215c70906da23bc215837706f222e443d8309188e1f4442c88d502462a22215c42b113510d603a828c88670fcc264442b895a10cc215843514de0de44aa44ad8d9225542fd88d506420db425688ef1286242c4a2853d147917ee1bf85fa8d931c2438786c912b120a60cd802500ed1ab607e84b889ab15443a044d18f560df2136c18d0971082e105826c88cb045c267445f844e0a1a04ec9550d5a254404e84d508be11943678955062213423eec19306cd027604e89548dbb089c14f409d86da027222aca730be102762f984d512a2117c23288ef08aa226c31586250c5e0c5c4a4894d12561b443a6875112b225144aa858b113610cc21a842b0dba0ddc1e688b906f229bc3ee809d104b08e467347dd8e1603343ee872b104a1c1654186630ca21c123eec72b08c2118c19088d5196a2902052c239005a0b1204ec829014a02743ee890904660af2382c769160d1b761e48ab7066e27ea22ac8ef09aa254422f846508aa25143a886dc88ab255422a8705143e235251ec0c7127d11564a888ef0e0a23542b985f3070a2564395824f129a187431189491256295c22a8859018e24fc51e8a4195d2250a51ec46108c61c8c483c51113a91156570824b049e0924483882508aa016463280f3176626944d88c3d0f86334c57a4a0d84420a02256c46108c611944df834106862534122811709591b7636883110db9270e1638282930f088456e467f855219fa48cc64b1505228e113828289ab254436e8433199a192c1b684d511dd1f461b6870586fe23ba36ec8b906ee2552364c39511a91ab61bb88b88bf723bc1b6895489ab0e1426a45a18652046c1a244d595062562268c36d11dd12b63918ade868f32ac1c880a6867f0b4404242718f3a229a108c95f01ee2182042c00f053a0214108827107260cfc180867505810cfe138839503fa0cfc1b688f911fe324447d42718422003c14e8271166e0eaa19fc29d001e2cdc1d5821084e3084414e808504e208cc22882c284e307f4685833f04e208440fe829d010a0b0433a8d02867f09c413a8211001e0024520829d010a33f416f833f058619d44c0898711c2083c54a433f801e0b7c0fe800914820a740428cfd04260db447b88f9152a232a138c00f0012290414e808519fa07f4597836d03f908460fe800f0012290414e808519fa00542d0891902f609c416182c10c92084c16f8b3706020b3c108833f0d5a0e541a3836d165d0d1e4c388e1152a260219fc271053a24640bd80c90bf5084614e800f0012290400a891902f6021413882c106021b242d081fd19fa08444534271810a0a740078009148224640bd86c903fa33f419f8347095a228c4488b37141a0aec13888a4895b021414e800f0012290400a891902f61b24336833f068e12b4007800914820a740428cfd0bea183450688f6895b0d1c19f800f001229040fe829d010a33f425682d1165d12b600780091482192c042829d03fa33f459b8a0d06fe12b446e8aa512fd12b660d8cf8868f0cfc007800914820054336864b010a0a7448c817b0d9233f44c088fb166e283415d85f5130e084c534433f801e002452080150cda192c042829d123205ec364833f114e) (ReplayFast.packedGroup 6 0x97605e819304d6064412e85211a6a35162a88d249a6b24fc1ac810b05b20e441c980a7160e210212ec25d0a22355a16cc06d03d205aa12ec3590e4e14445118d3706560b6205ec26b165a02f428b8d2f1a4a154412e8117170d34be1b58a1b86da222212ec1930a2e2d5c0398359072209746a1816b0b13077467f425d872209741c980a714361624583868913192d5e1b688408e87042416c45d58722029a05ec4af04d602f4071852102761c9c2718405832212e409fc4910dc22d2427040bd8656064c1ac84af0a4204ec393835304ba09141358191027e1d0c2718d3500ce05ac0dc8a15015202f45ab840506d621da202c6030af215f42a5854f0aaa11a42708491096e0f0c20283c9006e174c2ea823d0b221a445cd4743895e148409d819106b21d0c654c10302120cac3938c9d06a609741df843709c20e4c2b74743895e34bc29042d982761c9c1ac8c9d06a61d0c09f825d05b205ac033806d077e32a40534d2f865604ec3938359193a0d4c3a182d902d601b41c980a696970fcc6a4426f8ce60c04162424d84de1ec20c9c19311fe23d447e872b049a2b2e51d88f2849b144415b4193965e24fc59b8d070326138c135824d19a614741ee836d148725c449c83cb87e61c4a19ac3b5076e24442a884c8849b341c2718d45095e0cec0a2836d131225c426a812b1a91064e2888cd31a0e0db441f836d04d6145c4e88a3309c6254c28b893913120644288813b0e4e0cac0428d2f1a762e8c6598d5f0a96153c2aa84e10922129c57f84b70972150c5a5819306ca07c41e583c501da2b2c16f8a4304260a0419a824d18121baa6afccb30af215dc39f86d7038611a43488c089abb07740cd4d5b815a1e526acc03d0082133a6abc36b10f935562a88b87067604ae22c84930aa21b5c348812b0af1354e1b5887e8257070c0e9878109721e340954d5181c612e267ec04319f9353e1788bce8bbf00340be85df014d352e1b488ba9a830da445e488d810a0da44464d3586d61ffa64dc36906d621b23c3c551170d13564b884d512c9162639e86d70e5615444b8426b89c609ac1ac858911fe23d464d88710f0e1f46479855104ca1c9457486e10fa2132a3c3c35904ca1c9409d85110a2e0d4c47888eb0f0e03f455b88f69937162447f826b1a6a0d6413287250276144428b8ac106a631f447888eb105a1e1c002810900ce326c47b816b0c4a031447d828d042608e430588ae9a6b23cc47a8cf711f91626597826b0b122c6e1ac82650e4a0dac1b4886d06561ec458d8c9d013a04cc3e487fe9957033c080458984d60d64132872506d2162442288c90f622c6c4aa81330f921fb22c4c26b1a9616241b48d4b1956147469a4cab86b20994392852111762c6c3d880730c4e04cc514823910111626271835904ca1c942e4833b028a12bc290840300e6189c6a08a29052a08e418682fd061616240248c771956029a6a5c35904ca1c9409d87b084d709ac6a588f10a3a23ac28884e311ea23fc479855111fa24ac62e88fa9a9b15542bc4d4b84d629b23c7cb0711f909ae597826b0a3a145c20185c909c60cec0a28d0719a60db43c789709a9315446064d47876a1c4c4884d45807a0104594882e97c7154457487130c7615dc398873307ee11045f14d4186d222f43c7c55109262e1c26483f70f861e3c2bc8493038604ac25c426b927e09ac6838d35831217242718cd306da0da4288893912e2154443d8c5d117134ce0858d3684d712bc290813b04d6059463e8d4284d71c942578521027634cc3798d2f1a6a09aa699c4af0a4204ec6998165020604246a04d4386da34ea63ec72518f93506392832b0f6232741348b729a6734cc0b38d3582d234d419f8a329a6b1c942578d3509c62cdc257847f06da24e4429861b0106066c2978543089600dc109823f03aa260a69fc22703ab0f240ea8ab69053070c2bc426b895e148409d8725193a1d0c1a9816b04d609a441480a71a6a018469ec36d10a534ce257852102760cac3928c9d0e860d4c0b5826b04d234ca414c099035e20a2699c393014e018405d8d3316e516262f685eb0b3a16223a1c15b0e8534ee081810910a534e60818109100534de0818109101134d6195813302fa03846978afe9a6705f40cd4a47865604cc5234d3185be0aea697c1670e8707a450a413f895204fc07087431969250e19784a9027e250c0704cc382fa03823c3c6f30dfa09943c38cc280cb145c0324d09801600546844bc991e229b606388fc80cb04ec1fd8a6d1792187c54d8b67035a129c023826b04d215b41df80a700ca002a696c9551a5704240308d2983d205b2693cd2511e529ee3818a7a9a4b0db44b84d2386262552690c36b111534761ac826519362fcc63b835294f70f9c53d4d198896150a68bc3e7047e246a687c1f503c6029a61fc625187d24262b587488e8b188428b83fb00e62a6c3a2841d04be04d44844d0980262012681c16f02ea04e403680a699ff07a405344b18016004c00a87f886270c4c0f484b080f708f403d803699eb01bc67a4cfd80de029a67ac1e902e9326e033835904ca0d4c64d8c25018a05aa3c3c6210f0d33ce033802702e20314019828c99cf040c4164ce383d225525d8c50317613366351859d0be1334e4788a9986da2592547c117151d217e54c838510bd326e37e82650bda)) (q (ReplayFast.packedGroup 6 0x125c1a180cf09710d462a8888f113a0d3e63686e306823524196c5cd0dad04ae2a88d5915d21c4c52e86e1137e132c09588d684d70514135851711b2227c16cc60504b909ae468889713a2097612789bf199e26843d785d30652297401e845d0d220ed42aa812d0f121e345eb878105de2dfa126c4a91985036e1f68035098101ee0718b6080c70f2431d402d9a0e2bf4016835900c6036c40c85ff127e00b4031807b024314c4479407b8e4e01ea06dc02d06b2018c12e872504d6093420282d90e4a0d640858121022e04dc06d899519ea175206dc0db1a490b663578d2505b2045c06d42d984ca1c941ac8c7d06a633cc1978d3c84bb24fc3c7832d005a018c16c86ed0dee105408584c10a720d3c021806700e60fb461b825d02660d441dd82350d010d3e0858359069e05c220ac02d082a010c0368954882b1e3c6928415022e15445c38cd2882b00b41ac80630fa2003c24742d98f1e00b41ac806304d61354090813705b201b42ea42d9824204dc0858359082a05d2090c10b06b205c40b782d900ce285437986ff0242130226acd250aa20f746af89d300e6210c08b836d09a9210e1ac8a230fa3350c0b8478f805a018c393807b127d1d0e500810d077917fe12688f309de1f42298c5510f1d036e2a880da89b70994392862118e228a2202cb1b00590936132872506b204ec1268ac1144633cc1de407b86b201ec0818404883b01cc1ef862d083912660218170891f0e4c0b98415872233fa202c359027601ec1268a2302120ef2135c045008e1ec2133c489083d093609d8a56805b00b457e419390e203261bc88fc805b032401688f90e4a206403188fd0e561cfc49f847f0a96154419f88f30276136c2548d2d077d0326064816386d6286c0b0c36d1a8607f451940e186d2230a06cc493133a18ea064c93f01b200b403183dd09de1544064811701b7132c3708ae88193036c52380c881b70cac1b680c9108205f40708ce315fd036649f802d1a4a018c393813b12860f74064c39114660db4064884110a6020c69580a7018305ec6ae402d95fa05844488163005a23cc06080d911e1030627780db18ce21c2016c161005a172403187270276295c0c8813b0e4e20642e487b1049a099c1c980a719fa05cc0f4893e80f71c9c09d8a5700f605c4060819082c7064c0b0c16102c612bc135434d87be18a420b4161805a24fc031832b00f60584196c4ef1a490586031832b00f634942a885c902c2045c0228d5719ea25520b1c32d069a17241b5816310f90d3603185c9005a1014357832d067617240a2834d091e354a202c32b0e4e04ec52b8c9d049a1ec40c880110012099c1c980a719fa2fb2196c063005a0cec0a2832b00f61abc669834d1a4903060348c7680f71c9c09d817102de030450a402d805a01ec478840501b3042c086810510e220b4196837501b222ba202c07b032731cc47e872b0b92018c438819315950d2e3148cae86931c0c660407b805a01ec135c5c902c60cac1b58c9b10fa043408287ff01b30a741b3839301b1058e0858d37010a352a03dc349127e018c0b084ef1a4a172403d41618b92018c03d836d10821054521407b80f61c9c1c9841500922862016c26b02b200b444884fb01c6018c06d887118ce12e447984910e4e136c0db8c3481b7038c2e48109020620b40428987115d00b613585c9005a0dac4358109020622343f5402d89f609ac0b0816302b2018c19d814506d60d341a5887f06d61c9c30284fb01c612bc2e483930722326c2028a1907e201240af80a7110e0c0424480cb005a045406d8c3509b50d2e1b6826b0b920d2a247cd39010a35021a5cd3b010a28ca135c26b0696045c09d878711e50d2e13584fb00c60d2c247887101fa319c25c88f309221b845a484da891f20642e48063082a01ec4758b4b11e509ae27d826a882b0e4c1c880a719fa34a21a6cd490aa22e1c6ac812a84d709ac0a28d490aa235646aa426b9a4a34bc03185c9032701ec0c98393072233f20c9c727027605b40ee81e9143201242ea415f8d12305205ec36d130501ee09d8191157614c426c4063817a23fc4be826b0326123c4b98063069a138c4c589670a3a24ec1f984990c0621141ac8117026604dc0af84cf099a30142a986e50ba609142ff84150fda0da403d88c88bff262c49d83f30c0621144ab892510860a3414982df060a263c318846f13d617fc34285a3183e11145ac8c44882b08e4663434d9a42259c422825c84c3126c06784cc80c702f447f84e304d6064c24789730802262c257849306d614844458d5100c501ee119828d05fa0c2c053406391fe01cc3a1813300c61fb45248cc680c704dc039884506b201ec4c28415069a263c65088c900c608e4053826105250d3609b807306b20c141a68294882b18bc20a898f1942232411c8b948e8721141ac816b07221ab2247c517032204ec1ac836b111632a4393813b06b20b6419583910726327405340bd817a2bf203dc3e300f6123c1828c948d5b0b6469a40bd83260d6413584e3017a20646a2854b0aa223cc393813b0a22145c51188f10322138465a86ff09220efc3a186ac9abf0fcc26486e10e7d351605e878e9a6b077405346ad8d5a21c212ec35902160b644aa40bd817a09ac2718d3504ba045c09d8d451aaf0f7469284cf07e6274a69ac51d19a5) (ReplayFast.packedGroup 6 0x152c2aa868d0d0e23e41a8857d039e12f413f88eb02a6045c525446980020a7c42744158646127c375440580960a4213fc01d01ee12e425f86e1092a1cf43468a9104fe0f144e743e3879e12fa15cc5990b7d03866698001194e0db44bd819301c20a7a13fc01d01ee014c10b8b6481c30db407b81d102ae254c41f892106d20ae413f80f7167607445ad84690dc2038439e42d982ae301c1d2412f843e04ba119c73303a7153c39f41ab876e0ecc4868aaf10a1064e284870710b500060008d0682b704344fb412580ae26c2000c00115f900b6119825f0521000601680011196056c47e872b147606ac47984a111fa1cac09286ed0035049619088fd11e612840e98c0108fe04940c941d390320b620d5c8fd0e561444565412d934a1e0a000c02d000225241b681d309de25c2000c15b005a0f8c0008949094212bc1b6836b127e11fc420810b067e04b442980670472020c01b83e10632045c0b6896911de06aa1f1c51109c625240e9c36d03a625c20d5c1ab0add0d3e47088d918de23420e9c55106422a5c6a38c3308560f8c4cd87130dae074c1d185cd05962f3c20a42d185420b020adccd3000200b4536815b09f625241a78d4705a234921a7c949146624fc1b683191082139408b80670212020c11c8d2b095610120adcc7314da252450d8a33069e139400280670212020c11c815b09a90d3e271852108060d3c69244d5943628cc26a84e5873e0cfc69e44d584721012255c1b903ba0e9405382df19b9123e2fb8acc83ab13ec0ea42d18aa20b445aa446d89221b8400d44698aaa20a2070c3a50afa0b2407042d189f610ac090855107c60d3c4cd8d490dae074c1f982cb05a2105222ac0ff17cd0d3e2a8834f091d114e0768bc48857117422d86d683ab183c0ea41678476325a0adc15b02ce1ab406cc2fd19b900060008afc819f15442768c5c80371e7c5444001805a033c00d800111fa1cac56588911196128447e832110320b6455280d911f104961cf8125105910a6490872b0f89061e0c3836687c713bc2a88c6d0dc61b8439887330682266c26486d70af60b2c2e6835193321a4c22987fd08da272216cc34317e22c1a06cca2707f60362135c4430851033e01680cf08d205144a4826b06da248441f895312e21544277842a84d714c416c40cf805a006c0008b370942130c4a4826b06da0dac4448369095e0514490883f118e260c11389ad073e049418c8c3310a6033c1248019020109ae0a282d904d6042c49f426b8e0613041e183df06da248441f89531272141430d83191866092c13542f987c6171a177ca9118121cf2168c6d70e7e1a346648c0884f703b45564187835e061a137c8531716072e19984aa831f13e469f4179849232aa0b1c33302fa331400940ab81fa09ec25c87910ed6125c0e581790afa02ac0c7401b80362f220b0c2c7059204ae5ee834081c302dc04a86b70f520be200dc36b0036286a06cc11708a9006e016801b01c2227444f84e50aa20d4406c848e81c3006c26a802d06ba00040a286af01c234940b18551170e2c5c4f040e18242351c49e895b0aa2266c0958d4f05dd006e59b84d5005a0d74000826f05a2051426182d9000200b400d80e10e460fec22a8117143207740b0816e803713ec632801b09f60db469f898284df0d741b68369063221044638117067e0e7c0b1885302de020c11f81b903ba09bc68244558e460c741a182450dc6297439e854b0d061152070c0e11a020c641cf808501c6045c400806902e10b46090814509860b64486895f12c20c6450e8369073e2b8412488bb019e040416880191011006e0908901125224cc00d8a1c89ab00b43404429885219a21cfc10302590bbe52e839f0681072617781c9074909ee07e8add0972125c66d4001800224fa090c03d007e0c72000cafd0002144409080010a2200b413d8469913e33dc454427b929209ec28884e306422a5c2a88c6d0e56351c2988953085509ee2888d2480032bf40008d0c849b0424673412d866604d4126400189c600b40a2800111da239c46588f1154a04b4201851711e635241fb87bf0f821fdc26a412d89c628741258245154a23e454488f1102e239c47681890a4223ac30d8d3f11ee23f43958737160e1cf45e086390d062c244e2857d07e22bd43cd400189c600b409685c90002145c13d88d71056243449e895b0aa210ae6a78a1d13360e7e2bc824b03a6105213dc51709c609ea1a9c42b07ed09ee20185c9091e3492000c00119a509ae6598bc11396103c205827b08d20e9460485750e7d000601686810a42130c271814506420db44e98a89143a2e844a980008037089c570801b01da03fc17783a31a9a26c212ec1a9073d04b6271802d028a04b4201851704ba09ac095896084d704ac247425d84d625b2096c02d028a1484261868113a204b412e8960825b274401684e30d021484261814504ba20e44a5893515122874000c24b049232cc5e08acf0ed60d4c3c5800102591a061b688e28bff17b42f385d5840a2f3205ac0b50f2914c6127860519a2333c3d788da89ab15445748a5d0dae1cc439983410fb6092c5b78692891f130c6a38d4908b22f8a20acc6d14ba1b5c3988ba108ba2aa200dc611074a0a0414381c303a6092c3b5877500ba006c11444058106066c01b852f1a310d4e5d1875f17ae))) (q (q (ReplayFast.packedGroup 6 0x16241cb8000849b0cfc126861110be09d40638a0111e200042a085390e0e233c416839501060d740cd817b122a012c0148d3108bd2806063853d11e11d0e03986270525038619f8163119e0384416444f8b2e2ac20b2c0730a220d64393813b18b6288c3a1817082b305940ac84dc85f318b417c43ef8062113c1f749fd895204d426e49e1875e07d44a84027804e31ea4e9c6ff0fcd0f661f083d9185127465ab8818938b056c316841d151a08d41de499d912223e44da88f693370f4c3dd87a2932b19dc3378a9e930f03bc65f4967842608b45028296929b030c20d48258552281441247d38e5a194439b4685961e1f4a2c8c6850b21252e1508a410581077e1c081de92871c7453b435389d2124c1a98557157a26ac3e0812707ee13321a9c4e909262e1c264812706a524ae0878107105911a631584688933011424c49258e3a17fa484c1a50f7123be314826691b707dc6878000916b1c341f986030ba522c6019802f0335223633886d48f93015405c42b98cde0ae23bbc65712bd16b6317823b07be066227ccc370eed0b6656d8c188227150429c8c68813b02740898ac883c308c462a4113874224fc1ca8113166e0db449089530742252419080f710be078411289ac83c32da45cc411386da140c089897b03a20e5407b83a1028a25241af8a1f135a091410982d882270e541b683a108fe03dc257814512920d7c42089a307320e5c0a28a1f135a091410987c903c213e408941e1814e078418585ac9087306c2d8483989121f2a417c74b090a1594644482981e228fa3fec4750af91f9e21e80130d5d1f8e11182808fab222429f897a8fa307445b847c588b61ea22d2c9410b491ea622c8c0d12811a463868c0c8b4b244441789e88a032d7c3958952837f1bac2d2873681c3020c161409d837e1c2407083a1013a28cc59b836d127e140429b8ccc8a030cfc18688250d2106fe0df850306da260c07b83a3844e2b720dfc7090a0612bc04e8a33037e1ea459b823b01ee2c0a0dfc36d14661c2404e850301c215cc41f80f717062b9466f8b031272186c02c8501037e0e8c39e873f17221f8a3d4cb37146618ac339823b061a0b140cc83eb889e0faa3cfcbff0b7d1e5619f88ac806f00dc54c4791855228ca3c6c8b9171514c61e484ff0c1e14c419b84ba85a318bc369403786d628d438480370f1a0da41b688411112231c0f6833f1a7613e44298083033606040bd853f199a0c041688b8a8f1f003400288048f1b1c2439c83a10002038442d478b86820d0c12a825314a51e2627889e08efb230c19f8163100116b603f85ad14c51dde33885bc8b2316442e747758b3233920adc3df0c5a28940ad8bd4806b00d41dd4741894225a2092c05102491c4e2a087078a72058a1f6c07300ce0fb237bc6030bee24ca36dc041007e174a35bc3b30772281c48b46af801600545b946138e1202722aeccfd0831151e0ce8b630dc60d0a0d1c68d049604aa0d0c1a3034229741a145318c1e1df2236c72508d910ce313843285df10ac177401b90be006a0c7c613031d0d4622e8350827f1b6c09f44df86da24aa135c45704d5057e388815e89670ee45dc446d8c423472219c517116901ae313806a868f1c5c21942f58a3a3002169c71715ad091e30e83468417188454a41fd8c3a25320ebc1f51825064e2b98192839b1c7c48441c98e3a336205ac2d304150276070857306da20fc4c680370a0603dc0e68ae50e7e22c40e4408597ae0d0a01bc36d131a02d407083a110ce28cc49f81fd1a760214471809d12e213e442980670472020c26f8036813b34ec0f68515073e214c0338319022e05b2042c1fd10820d64195808513120994392809d09f21f2442940858b9217f404285150a3e25c449c83f302bd07360e682f4816b1ce41d0875501c215cc1b688a9107e263417883a5016a03dc28181bf039a2b940e4c73d0e7e1a343f140b591520dac4448a3303fa0bc41d281b90742219c69d80b509c613a427f897112720e7c429806902ea05b409d835c816b20fc4a989210c2e0dac44480e1146607f44338d3b05e20e940dc8573016a2b9407f80ed066e0a04143804b14be14c447181c9033e06743a089710a2a12ca0e4c6af03ae091c3b28798816b219c30b80e105e20e9441f895306d621042b985490e7a2d8c4c4868d0d5e1e5457b82870152260c19b80b509721bb4249895512e2238c28a846c816b165c30b82f1074a219c4a9883f01c215cc39e873f16c61a340e480b50d5e1b04143864b042617145ce83c3127213fc20941c98a9606e44a9883f0ae612bc0c4818d039228fc4e489710fce14542ae85870a4a111c2a346af8076356a356c64b0d9502160428d3b03da05d4033869189f2214a255c05d095611da334c01300162c8231cc061019516b61b2819a8af705ec1804531943a3354544452187660ee42d744f98a6e14fc0b144e780da05d2272c3cf096d135631789fc897b0ed41dc85ce8867124c273843288f3088c65c40e18e720e8425780e087d700c41f544698ce61b5213fc0590c360a1a070c0e10002213c47a88f108d213f447e837701ee09fc39588e711da1cdc39e8b3b097e18e42d684450ccd017e27e84bf0afa055c0588b77081211e402f84ab8eee1f5213fc4fd01ee2cec40b88e711da12e456384910dc223cc39f873d0a92) (ReplayFast.packedGroup 6 0x20840078005001a225419d809f012e0124023804306f21ffc08581eb122a0d6c40680e11076011401c81c90fe101160248047001e001400685510fda072401cc5390ce100763838321093220c4383870f0296003c3c78159000a003444a8039065a202429180f7146226b400e85790a961c1c40d8827008a15f45ad80b10922292c3c58312865b0cb401c8005001a003c44a878f10820de43ff849910620564287882113a20ddc3f485390a822b4421e883d0cda0a8418882bc865b00e4007878f093220c40ac850f10421c1c0a584a1000a003444a8049008a084c4d680ef0ffe274442083770fd214e42a0857915a210f42a5883d0cda0a8427083110df21f74160414d80b21f1a01cc00f0f1e13540a38005001a22540e88819039e1c1c3878159008e010c4d68213007220242918a1f09b220340a68293074e0a420a6c7071036209c313862d062620dc22a878a80731c1c387814b001e1e3c26a8147135a0534002800d112a1264418815900920114250850f104200e427087230e3e0c4c4228603039e1c1c40d8827143e1e2c0118413081e15d41964039893220c40ac850f10421c1c387814b001e1e3c26a8147135a084c0a6811b000a003444a81d11032073c023804309a6287c26c880d00720a4416f8317061220f4408846f0c2a0acc36040398e0e287c0ff881b104e00e42f985f5106e2f9c3c589a510761f0c31283f9153a20f22fac5f30e0e0124023881b104e2fcc189878b0046104c315846f10791366383881b104e089453344d58eb61c1a24cc00f093105660a5800f02b21e3c04f8049008a17d441884d909aa01240078005008a00344f284dd101212445ad45f5801e056424cc4990f1d13de0798be6893330ec3834195823e2cd20acc00509ee00340218045032a05b4071817302961c1c00788090e1e012451f84b915ca20c424884d902b2152c38f873f108906560a58707001e003400284f71012225419d8049008601140dc819509321cd42bc857d01fa152c23387ff09b207ac418882d06ba18ec1e1841910420f244598837107a18ac4f885f4832b003400284f7032a045239ac14b0092011451f87350af113de0078005001a13dc3bec7ff06f2210227bc043008a042c0b681eb13a1052e04f8049001e0014022800d09c61df40a5889509de20c44f284d909ab1c7c61a414b8efa210427187070e1e0124021800f000a011400687af0f1e13dc28584a113ca13644108a270e3e152c18988450e562d3c41e84d50d1e203441b8321049e2b840a583448f5f27443be84af1082138c021800f000a011400681f902da34cc1bc87fe8efb210427187070e1e01240078005008a003440484e909f620c441984d90a96159458388448e0f20540078005001a0dfc5ab882c87bb0f7442046718a8210f22fac36910210f76063853d13f10c4e1898977131219c44b08b2d018d0c4e1ee8313107626241bc8377110a230c3ec87af0c96114438389610a72303c3be86430cde29044bf82bb042608e42fa88428e0f1c1c1ee47af87ba26241bb88c306f222141d088010f5d218e23a82f30d811f6641d87d8870f0e1c687441d8a3a107214bc07306b60a5a3dac1e115791d0628b8b32891329041d74313965a23e43da8489114a089c4c4837706f2230c4428741126a07544b083130c96200619f883b0e26150429c8801181e020c4a54313965a23e418989890e9a2a0c4c54741965a23e418989890e9a262c3958a870f6a122459688f913120de4442837711860cfc2d1883b12a227341218029157d0c4e59688f910760e144c58489114a0c4c49a87b5044e217c1bf88df10c607544b089890f7233dc583811712da152c288874090c72cb447c837f1076311c431848906c1218e0ef883990720eba189cb2d11f220ec2448c470626254418d81ef075e0dfc1b04313965a23e4623883b0626286241cc31b12a10c4e1898950891320ec59688f910720c5c4318935070a12244a8486390762cb447c88390f6a0c5c503886314022214495896101ee2ada495c92b143326241bb88c2940f0d6c4f04a0186f22622495c33f12561c4c400492b8d62209433a866d0a72303a41ccb2d11f21d344c589890e561ac41bc8377110a230c19f883910022a1c412483986ee230c1bc888511f220ec0ef83810706031c2ef810712c11226244809b0c5e1b4c64188388f6b1ed44bf482f80ce324a3dac989165a23e441d837906ee221446187b50fb301fc4a847b5907623e4339831103be0cfc162823f100205f40cd81070f5f031c4b0441590be10523bdc72f0e6d1d7601480ca8d1f121428c834c8377047c0dd81508b5316a441743d58a061c3c078815702a227fc59d8ae50af22b5420480b1023e007c22083d50f6a1f643bd875d0d1e157a0dec1bd0af10e261d7838907391c1e67089888ce326241bc8b388c0319ac338800a8af718045cb41118a6a044215bc1cf00a615f405b8286849b188c34c86cc81c3093c3d788b4800311fc47e8001056e23dc19f80e1047e1c4c41640e18a8214e44ca80e0832f13a43484001844e184447e881906ee22bc19f8001109e0a7c478892b032e150429c8713119e20b442180830c96195c0cd82c10af623ea0cbc61106ee22bc113829f11e220640cb85410a72233c42180c514b1000647e885f06ee22bc40c824d03da)) (q (ReplayFast.packedGroup 6 0x10ac4ab81c90e96269c3d783fd0802098c33880a68b9f183c3c2441d8806186c42f845708b2173c42b88950822102c02580510d1e24f43e2841d174a00ca20ec11110be14044ab838511da1ebc20e894e8d1f217c48284231046116c22c84af0856255c5d380330a361f2426484cf12a61ba424d81171142089c10b868e91430ce41b680e3141e23b244ac85f08ae11642e788570806138c28284f309fe00cc49e87c9110314044ab47c9928212842b288c3022e04ec3dc88d28b9f186c2e7468f97f60f5a333c505174d175e27d85768b5313ec5d34243870a23b2088c11102871a3c476411190d2217c08886df16bd044642f8111128e17dc121411190be04444a785fd04850446333889908ba116442f82430bae180c12289290a0218ac42f89570f92050c42b8111127a027428187c50b5223b23e4c0330f92215c3e888ed10d30e144ab47d18a121f423e4c62b0f6a23b4434830d0f9121a60398a030f930da445b47b5862e27620a1c62b0a3e01cc0a1868f11da0c5c50585bb052d1a3e1b68952822314ec38183df0d1e146453f80a1094214f4088466790be181412145cf8a162eb220ec45d08ae0bc435f424388b211742e741f188e21f22089c7b50ccd00ce20e88c512f225ec01981f10e6a0de4089888080672bf420e88c512f20c444bd8895114221a44ba8379164e2204325833f13ca00cc121486992f622c4434483b87be147441d48f58dda30ba462cb2f11ea23141c2897c918b25ec1bc8881165e23d44588cfb12e922c60f8841d02261c4c150866f124a231415e41f195fa0e844ae41df918a0aea019c41d0066020c0ef88b103e2278a4f2c41d13ca0b124aec95d018e25ea4f2c41d00fe20f24f1c41d0336252c66542fd86160bf4053489592f621a4597897b083a0cfc47a8309018e257438988950472020c15d82a10225278611d86730c560af416b86cc8d0b0a8433782c288ef11041e9868508ed22fe3168aa289cf07d427346a9871a19c442286a8883b22fc1bb897a82b70f7c381807302b6107411a823d0142237c2508105098127661ad8b0c93a3011c058880c826f02c43804027826e009a136c26d074927361fd89fc938b07243a449bb8a1e17c24d1c22d14112676036817292a314744a849938d1a262e5858a1e9313055c0a981c514a505960b2804918b50e1e1c38357075e0c6c452497f81fa2b724bbc2e9141925b615982ad0d7913ae1f883fb09d625ba4b4c4891286078c3d3495985060ab4142418780220a7419f81868cf70aa433d4389871225624b0c4a10bb21c024acc64b131a2a0c4c74389870a23ea002c00507110e1e0028386891300142444839800a20e24aac005140d077e00281de8b5300142d448db800a236a4a5c00512950f6600283d88b1300142c44035800a00d24a8c0051389250e00289e08d5f0014357415b800a056a49ac0051a451d16002874492630014687492b800a340a236c00508d91d6e002875a873b00141ce46a9800a1aa2492c00517e90c1600283049247001452a48f9800a248a3d3c0050f4d0eee00283ba878300141e04437800a10da46fc005144110e60028438877f00141df48c5800a2902216c0050859230e0028968914b001451e40c5800a03121cdc0050735226e00289a2910b001451c4301800a0c02422c00512b121060028954907b00144a8483b800a27da053c005014d20de4b18833818e26322c9c3f50b2520c612f84008eef1ddc4b141f1800a1144041817b0f4e07c23cac79510dd209e4658c4310dd20862aa8b630af1207628784d6903703bc5c9481985d21af240ac3f30c06057a189c9bb09b90936126831290232494189444f889e0c4a2e4c5c913391d0e3a18312901b250c18945e18bc20c4a400ccb706251fce65d8312805b00b418944db89b60c4a2ffc5ff06251d163a2831280cb019418947f193c60c4a3eecc3f0625091e12383128fb328ac18947c797020c4a3d7cb3d0625082e1058312886710cc189446d88da0c4a035c06b06251e3e5b383128efb24c418941fd83fa0c4a26fc4df06251d6e53983128e6b226c18947299a360c4a2f7c5ef06251c965f983128e4731c4189471d97b60c4a383cc3106251aa653083128d4f231418946a3989a0c4a34fcc5306251a7662883128d332b14189467198820c4a318cb9d0625189e3f98312835b06b4189462595e20c4a311c9d9062517062e083128c432d14189461f93260c4a30eca2f062517d654d83128be3289c189426384c60c4a12fc25f062509a6134831287f70fec18945ed8d3e0c4a2f5c6a7062517a635183128bcf1a64189459f8b3e0c4a132c2650625176e2ed83128bbb177418945e58e3a0c4a2ecc7230625167631283128b2f188418945758c4e0c4a26cc7250625135630f831289a7188c18944998b922072248c5c90d5109ce2e48272887b17c418944018bd60c4a1ffc5e906250f762f68312865b179c18941c98d3a0c4a0c8c5d9062505662f283128297167418940b18b2e0c4a050c5c90801027e2e483fe812f172431840498b920642023c61d062500762e48728801f03dc11689ac801b19ac365400596ae003c002800d0efa007404b80a1013e0f7200ec00d001e00144e88841003a0116670880880870db44164039850202bc141401d90822744383870f02b2007428888310a3a) (ReplayFast.packedGroup 6 0x44a232c06513110f5603283d486a701941a9445d80ca193222dc065135511660328606824b0194092445780ca3022226c0650965112e032879a81570194055444980ca318a17bc06505ed10ce032877e88570194613442780ca321a212c0651815108e03289b0823b019408e441d80ca2e3a20cc06515e5076e03281da87eb01945cc43e980ca27a21f0c0650fb50f660328af8873701944e442eb80ca1e02171c065159d0256032809485c3019455e424380ca1daa0e6c06515a506b60328a52802301944e74007800e0044120414388de1a2461182af0d7d044600a8c56818b1b9c19e88b48127121c20c40918d160b8435f408d80ca1f843ef87c10fb60fd42c8406582220192035c48703f600ca032c95300d6251c310806b018a24f421384250846024c048808d00ca138c27484fb09fe169449483fb09a612140a18197883e112c63c406580d6251c062893d08b2115c03285cf125101960328ba7090901960e6806505d6065c494406584860734035894700ca031449e86d90e1206b44ab89290392183c1e486ad0b5d07365d381cd0487134c43441cd80d6031449e845b08b2112c1f48c790e32031449e845b08b2107c1fd841c835b134c0328427084a108c0498091011a1c24386870f12ae169446981c907f61a7c0e68785073611f44a684488287134c062893d084e109421180930122023427484fb028616920cbcba7090a134c062893d08b61ea40bfc3fb0a26105a0a1c3fb0a26121420b406b90d2065c44c80c5127a050c42b809d11da135421384250846024c048808d02fe16942ec83fb0bea1d6c12f88d305c6144c1218957035a159426b84a709520efc035878484871c3c2804197832e10ac4ab4197884e02340498091084610940a1885702fe16941fd85d904ea031449e809d11da140c26a845d08ae1f1c0d6894f0c2e2e9c35d85130aca192c26b8bc7094e0f6c3c24143828625040bfc0c5032e24f20a1c4d507f617d405886a705b6050c17185170ace029c67e8487083d050e28b83fb018a24f422d84570f1e04e40538cfd083e175c24340658286031449e806509f613fc494824302fd019642f82e300ca05fe3a7888080cb109c046809308461094048885f05c605fc4a7867117360bac49480c5127a23b43aa809d10ae147c03281970b4a159438f811107f62fac38f83fb0e8a135405881ad09ae204435185bf0b86129c226801480cb031449e809d10ae116c22c841d084e02340498423084a02443388b9b02220192171c0c50b5224f2121c70b084e023404980910846109438685a507f61c3c469870912ae031449e851310461d3c17187c882ff1d2c44040c590be21a412183e1018a17544a084ef08661bf44a9845b08b204442cf814b0f660f641bc8879020e05fc23289f4848710cc37d86ef0222167c12188570a3a0bd426081050f65175621987d10baa253c377850f0df6130437e86f5022222c40a583fb0be2134c2958b3f01ae1aba3e8c50f08661bd4088814b07f6236a219c433128e254c3e886218c42253a3e8c427011a024c0488423084a031445b84ef0b4a14143e8892891b72acc1ec47d18222134c35385010392255a2eac4330ce2251a121c50112ae03143e882428867254c22d845d086632944ab443385d624a41ef81110c3e135405880c5084e109421180930122023445b84ef0a12169442b86670d4e10cc03285d4916f2e9c062c0c50856255c3a588da8ce3254c310c45d08ae195c33840c5818a22dc4a782eb1252121408888230a02255c2b48621108a0c0423f4905890a14642b083fb0d3e0f6420b4823884e1094211809301220234384870d1046255a062c11111b6241443484d3090a00cc29a80c50bc5241628c886891b7253c45bc953084e109421180930122023417581111252236c5cf86170c1222645cd861f0a7a08ec52d837b116d236e17589290222254c21384250846024c048808d0c96195c5cd88c589aa02c452748b189420bac08889290bb222861fd881c912b121436a486985d624a2411c5650b491f26476809d10ad065e22d8459032d1e2e05388450bda1b4a38cc51308390f560e383d48c0f1c643c5414d8c0e05320d1c715034513e621784f883431c540d0415b8a3a056a3dac62f0f69139e1ad84e68f8b145c4e6400586aa00123acc09b11b51d4e31589f08ae715cc3a947578ae61d5a291c5730a45150e2b985428b0f15cc3ac448d8ae612322b7c5730add15162b985448067161c01941f783ee00ca0fdc1fb006507960f2803283cf079c01945618ac200ca29bc537006514d629a803283f307e4019450d8a1a00ca28ac5150065144e28980328a3f147c019448b891600ca243c4870065121624280328aff15fc01945678ace00ca2b4c5690065158e2b180328acb15940194481890200ca29dc53b006514fe29f803288f711ec019474b8e9600ca29ec53d006507b60f680328ea31d4401945838b0600ca28dc51b00651d3e3a7803283e707cc01945198a3200ca3d7c45117ed1e1600a801300161eca338c6090d75199e2ec83fb07b91076348894085d70bac476885f0a0221a2175c6670c2a107444c8111173e2de432582eb116e19c449e868f128e195c4a9468f8e0608ec227467188b2115c27f840b07860f242e089468ccf199c019841d1132100c088894f0b3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203c463846111760094425832102ee0f642d18385107a2b6450f8343119202a408d811f0e562c1c39e854f05960e6c3c186eb0202172c10087d687b3231c0bb87ed146622bc23088bb004a212c46087050fc223220bbc8c7110222ec29e8b4680bf071c07b832107aa0a7c0d88ae109ee087c4ff8b3b0e76017c2be841d0eca16ac23a89930485035622d83d901aa1e4c0bb415f8bfa1a2438785490dc6057c1a18a8f0dad139627285f09103118446341b1838206c243cc51f03f205d2438c1c7116521b61ef84d50fb11fa63588a050c5e1b323acc123199d0e7e2ec8758854b12842ec801a8363047c0d08555034d057604e803680df1e0441e80a907e90096438810b03d6009443c816c804b14f443685410a7229e408581eb073e01bc152819b004a1fa2037c4a11102057429e8871113201bc4618385036122660bd88958702029a440c1eb021621c40b78879822e1f7c3dc88ac90e3146c288886d917a1f7c4568351135d21a6538816a8a6701b441e41b1836214ca382c80f0fbe22b4230885706421c3c27b872b0e09215e08d87b88e5f1f4c39b866307b1166e2cd83310e011cb605885c30b8a011c33e45b791f21c02089c64b0b7216dc08986ba83eb07d418d80ca896b1cb439782e0816f1af405b86ba852718b403987bb096a0a4a411c123063920760598ba89023121428f80328fdf0c84375432986521fba3fdc61b16f9024e249851f013601bc04989bd02e91f7e1bf87de8bab1d442ea47598942143c3ac40b7816e0bda3f6c86d06f2231a3f0c3850fbf28cc45747db848a26a4132426984d2167c26986668c7b15d431e47d18b361d02181c3cf06051ec62ec850f0a721d661fd85f113aa06d42b7472786ee219a26dc0d30246127a0b2c14b0c91024e0538cfd03ee024c0b983f1194504fe699887c82771f443ed872702760dfc1ac885f06560e541c887b1072623fc13280a702ca01b43ac88f109b605ac0b9804901c6138c09f84b88fb70dac1b6835902760e4c1c880a700da0e5442f875902d622241ac87270276288c69d47d186fe349a3e5c06719311f261bb89708f8f0ddc49c47bb80e6147c0b947b780da317a3d9c38b0ae51ea64b2810d10a51e6e1f9815e8f1f0db44c641e583ee0794053478b894a0efa370c1f7090e00ca365c0830a721a1461e45df8206226c1cb839903d2177a326c245063918f62cf825f0ccd139608b831c895b14fc29b898d0bce2e2a031c0631876211a181c4ad07b104f628f830280c7018c4358889127e0ddc4368309027a20f2265c70f037d018e031870f111206fe395873c81a3193c5414063864226fc190880710e60d4438784cb1106034443e84e90926115408081bf09ca018a0dfc2490681018e387806306a50406398863c81a3220c57080e3127e07e4308827512260c840a2880710e61c3c257851b068a0924444872b06ee21b43268021020203440df464d8e5630b4678864b110e1d4432644cb927e132c43e8ce111111ad666d82428cf302c402386730d96121424083fd0f3e1bb4196455b890a1b2a265c6e110ee130c1fe868306421c3c2658887008e19e420044cb91120d441bb886d0996084c29d853514de1dfc49f44cb8346186c27984af028a1c3c4d68a830d0e201c439865d0d6a0a04143824900ae01442ad84cb02011b8605884d5149e192c54188888997126c09384ca8003000443845cd84be10da2a8c23d117d1326039851d02e90d462a884ef09861c3c09083350e362ba436b8a5d02521b8439987310682132416585cd06a215da002c75100091e163a889ee83bf0de44a281df11151e0611280f31359164e091811f048606b43e08592810b2f5c0428341023609243af413d86b601b43dc8a1f022e09140eb813d05191dfe150866f0e06166434282bd0b8a0c3c48141df867e1dfc218843b0542058c3f680831296077c337866d042608e44c28991131e1884455477f87421dfa1a2c32111462d441a2477f8f0232f42a0877e8f0314e43bfcc8b13211dae35f82af0d751d063168a24859b0b3413944db8e8204ec3ac8a14843b1994329821c81f712dc25f8495092e03ec3cb821d843a116a20cc659083111b6140824507fd04ce236813309b51d563018bfc8e8b14fc487471989161b4a280c5630a011ab65f082868d3f02a422c43cb89e60f2a34bc12709991a2e12283f1087911de5ec82e90446182432d84090d821af41438bbf178616d4237846b003e1a5c1e987bb0ff5109e17482230c12196c20481a30d820a1c4d985b508de11ac23a801f0dbe0f4c3db8426800b22940fd80048813182432d822305d20a1c2da86c11892007c20484768ceb0c343e546718bb20fec559464d870620f439e848b0d060c0436841e783ce07ec05346218cae1cdc36f890a8c0f122c01945d78cea19b448745d58c5e22522e7c0710521081e18286d2800f02c42f3877514fe19ac3248735000e081c01a411181621c0c1ef85350c3e07f44ee8a7f0221009e04c80268b5304ec1ab81f902e601bc45245338a6615ba0bfc48509a6144c1fd819702fd16963a881fb03ce1e2a2c8c7030eea323a2b3c4a10bb20fec40e84d3120900362f3800c8a0317944e244cf8bb2128445044b3961e0b8223ec65f1505013e1f9846f183e1334267804f0936154c3b2824282271a0c196406580ca) (ReplayFast.packedGroup 6 0x9234fc753004916b62d680248d273314012416382c60092348c935004911fe154847e8cfb2e340124247848e009219fc33f0049029605280248cf33334012467799f20092339c2a91919061615481848cdf2494012466d919e009232ac7a7004918ee524802487570eac012461d963a0092180c3010049174e4ef802480ff01fc012407d80fa0092045c2a901150a8615080248b4b0aa433e459f8cde0092041c08300490a7614e802486130c24012424185520902044c2a901110a9e15482a685870b0c01242bf857e0092160c2c10049164e33b8024857b0af401242c5858a0092187c66d004908e611c8024847f08fc012430b86160092186c30d00490b9e187802480a7014c173404d850600e45df804d0b26333a073c0e71609005e4c68017168515ee34f883c80bf140c1a8805e89230b7424840179a2a005c4b18ce1131915d607b8ae4802f34544c6859f07420e24389833f104a005a2b1c383073914ce299886883c70d6c05181e312550a6e14d80248aab0b2c50f415b8c5a056a2a7c37911c50aee15d802489d717643e283fb00e615d431e8a1711bd12b6465813b1121123e2a7873318d910863988bae83bf077c6834173876a0ee42e940d782e6035c0ba407780ee00ac5e98d1686a71c0c37d82f510750cf6337867717110bee2bd8024812b025417d43198c0a2682095c3fb0bb20f7435382450d0604aa114c0ff045101763b9805d05c6270c57b4311890a134c2d242c989fe216a14bc673004908ee4ed802484231b0416486ba82cf1c2c2474127890a1dea088c62b02cd0406316823b052d01ee2aa8bc10342151c0d3406b849e092401f82750be6186c3088211098601ac3ce8c65122e01ec4c28351090a040447b87510b4a260c08889b70a3214d401981b70ae104461a887510e1e2a0c31d864b088a1b5451f83110042009432a835282030844308806b00f6261413a810106a214f44c1837300c504060ae89b680f701ac632879d0c22093c689874d0d5101ae30b81110f1e084430b8111048a093c2f9807b126e0c644b184e90926247405886110e1e092412588fb020217941ee83ff07e201ac348863b0aa62ca425c81270042108c054888480d717ac2f488fb0e9e13ac43284210a3e01ac5c4410189d2124c38782450202263a18cc0b1149e1e3c1c4411180f6093c0588211098617cc122833b04ea203418c833d095a334c08881fd08ee0dc401244ad867a093c05882450be6203403d8afb042213a424986170c221c3c2f9824f0492092c12281018e56040459483f10ac50cf612780b1048a17cc406807b04220cf42568750899707f42cf433d8632093c05882450be6203403d82110996167a080c72b0e1e0cf439e86eb02021a4c3e687f48b3f0ddc01244cb862219cc36a8485095b0d440ef4319849e02c412285f3101a01ec10884c30c360ff449d84010d06132a13ec535186d09e6387873c80f7186c49c8617131a093c05882110be6091413a880d00f609e44c883510ea20444669809d11f909e603d824f016209142f9880d042209d44c88351022212144b2800d147e03c4136c88904cf14dc3ea407b849e02c412285f3101a084430b827500f6219c4c88351022225942748485001a259428f84c304ce1694019852b14261f52133c47f127e12b433c407b849e02c412285f3101a084413e8279067609d4433899106a21d4428f811119a623f424984e904da22240f68319135a0d7403d42118c36093c122821104ce1ec444042678c2217cc3ce8c6510c225ac45085170bb2199c20089fd0c3a167c2f687f9027201a413380a68f630db412786170c3609145de87b111e6186c4978377004a07f4670895a8f63093c30d82450bea23ac12782450bea091430d824f0c2e02c45de8377004a0de43398ce110ee24b4389833f1a2e1f922b1cb3108010846122824f0c22185c30d827904221764497896f12d622041bb89ad004a03dc0fe895a84230914127861b0c22185c407884b0e1e17cc2b1872b042202c459883fe8423091412786110c2e203c0a282790be61e74632896b135a199c07782110df6220c3d885668ac7186c44085631143184463283fb12d5158e30885f307ba02c44c1447b8d3a179c2ec83fd0801108628f81e507b611ec2b18420846f08dc01246af86921bfc25284a308a21aba44cc0150016004c1de4881927217d44b84563806615a467e406b8e9e158c035480f8c3617cc407893312d61e741fd81c90801212e4b989850bea24ea407c9d117791fb611d80248fc328dc139442d885a10dc2a147d58faa2e2a32fc65f0d791c6e30a8b24833f067c0ce871a8ef7079401946b38d661dea1f0c72b0e122d72056c46f07c20fa43df83f9082202b42be47df842606660cc802489eb248c012404f87e6141c38b84f50246094c12a804e8faf0c4401247d1860223a2035c06b11091e4e24984b688ef11dc46544b3876612cc1eb47838a1a27522bbc6530cca0f82293c5270aed1c162a78c028dc712dc24b849508b503ee33286530c1e0f245d180fa80b7312402d447791fe0d444794427884e11da36bc2ed14c9172e11a87d08b570d4442e447592b60d4446b446185d22842146c2630519107611685b487b311cc36042018a16112408f4177956e0cdc0ea411f81ee33aa012c7ed146622bc3ef88ad0e1e)) (q (ReplayFast.packedGroup 6 0x192647b837113050a8e0f5847e83db07ac0c487c503da07a444d41ed83da05140ef80370a7230f20f6c58903d606243a681ed05461cd43ea86f90dfa098c2ce83fe854707b42c482a30dfa1d3432486f90efe098c3f8867b08ef020c23b477f83d606e43bf47d58f221f123bfc1890efe1f1600088908eff1e3c5ba8b3683db07a40f687739136077a23bc23901b10d3e1bb88fc83db162415186fd0e9a19240f5814503da192c01b82f5950623f20f6c43b03ba07b439c856f0b120a8c37e874d0c9207ac19586ff0df21bcc17a8049120e1ce41a7830f0f2211da1a7c739069e0d443e2854912dd1d3616e85888e5f12842878348832f065c20b40fb81f614c238dc37711511bee1b888a8833b06741a145018a02077a364c351113d188642f89090a8e306206fc1ed00c5037606e83670366037a2dfc53d127d042e085806289db0bc41258c2a802306ec0e6846518920042100c19506420ce427b82010892087c0e683e1035a054e008815287c3073c6248a308293085c12489ad02920c721d6c70307be254408284a517dd0e7e19f8062863f01b443443198a7a018a02ec75f00b907ce27686c8833f13ec07e8b3a822707cc031c063111102be267852b073d018e0578063122621ac44181130c42221a031c113150a1f9443e8063108e0dfc1ad886f11120ddc3bd80e1870a20f41d687b90ae6045c07040638226221c05788830c12018c27b82310dce067c2d84063950a1f9443e8873070a0dfc18f888b10de018c190857b10fe0c64250850d00361cac444431f8226221c5408a85015e09d442f88830c120e843f2887d10e6201c1c2837f107a222c43780a900c606c42108233064215ec50f87b910fe045c08d84a1137621dc23781370cb20fa4128845a85371a1c05641cd8aaa262a0cfc657111104de4c982f70d81044e41c888b11121c2454287e510fa0dfc41e813710de152c031887f02261d4428681fb0c0d044e542883d01520dfc43788391116222438481371212201c395873d0aaa0e6c057888310e608cc39740e18a360d6c4ce40bf87862bac08940af91121f9443e8703150a217c0578377033e221c3a887d7052e03843f68773017d038640680e0833f038454283851922222a09bca85070a2c1c445410d8ea21f72070c3770fca21f407086ff0946129437d818714e9038641c888b0e5602c418c87e510fa1c0c2cd870106661ffc543879c815f1f9443e87030b462a141bb880f10ee04dc3bf80e110d60c2408682970b2629bc2518839015e0c6410580b107ce16da086c377150a03844358309026e203c43b87e510fa1c0c2d1868f057a0a6c05f8385015f221c23786030a0a2a143f28873100e222c2b9872b149a1acc5a7868907c225545d5864f0d7e2b9c42382e1039e02bc5878c7f07ae1fea05fc309058a1a7c3158903047616fc05f874d0fa90386070880f10ee0ddc542864b052e221c0868c2311c904361bb8297110e192c40788770e360bcc30d846f042204dc3f2887d150a1dfc2c98a6f09461c0c439831901621c0418f832b11f221bc00c810d07ea211a086c7e510fa141454283a1100e051453d851110fe22cc0cf844a81c304dc407887706ee2a140e682e710761f9443e80e10ffe1e2c199882481c31f9443e879d07ce04340588bd301c21fe2173c29d107a0b9c15e41cd826e203c43b8847109621bc0e680e502362a9a425c37f150920ee1bf886e839b016430d85050fca21f443987811766287c1278423016232c41e1891a826f0ddc54287e510fa1fb411f823710d61ffc3c58333039a04da412c321137e04de3f2887d0e060c6409b480f8fca21f43818377104a21b454288391116203c3f2887d0e06209443683df0b8e18a4648888690730e145424825904a2a1237dc7e510fa1c0c37d84a3094a0bec3ff879d0b26167c53748258c962a0c472480f8fda0734435480d90d6073454247fb88de1414209431989b20c6234cc2970d311fe6288887e86330c6443747f5894226ea080c30902011f9650d80c711110cde3a881f9075d0c662f285d91116018c43f42c793961864225427f84a6080a049c099012507361bf8aa510dd05ce23887fb04fe0b1c04a406590be08cc170832310be1cfc032829f0ed10136284860503a22dec127870f02e60c643c08555009a085c19b81cc829b0e140ef404d8e1e0c64302824f02e60534026478586f2000217dc23705f5157e2f38784834b06942af41df83be2642240c48111191f861d08321104d1f7641e81fb10711f564e386ce8fa304ec46c44838906150a24fc49f05c11f36433809d12c90a563f082948f97204c1bf88168f8b25c439589728f63005c45342cf802a0b3a371c62b0ee903ae24b80eb097113862b784e085ab2d342da85b30cb2163c37142cf8026002c69e407785aa0b3c15d402580ee009219ec33d0049044608880248203040401247a78fa20092396c7cb00490aa6154872c8baf175c01245df8bbe00923bfc77f004919d633a80248f3b345c01246cb8d960092342c68500491dee4b48024830f061c01242fd85fa00923b9c9e100491a3e34780248417082c01245c18b820092016c02d00491ca639480248e6b1cd401241fd83fa00923a9c7dd0049122624480248e3b1c740124713932a0092234c4690049036606c80248d531c4c01242b98572) (ReplayFast.packedGroup 6 0x106639c86aa875b1ce42b841df8e92077a1d2c56903bd0e663a781de872f17a40ef4395872e077a1c9c39903bd0e3e1c781de871b0e340ef438b8ad6077a1b5c56d03bd0da62f581de86bb0e2c0ef433f8d42077a19ec69b03bd07260e481de86631d1c0ef42f9872a077a178c5e503bd0b1e38f81de83b71c840ef4121858e076a03dc71500f50216090808485cf1c0c35742a38c2e2062138c7170ea90656284819484cf1c542a3417f8ace05fa12ec6150ff5083e11b82e68413183423041278a3e049a0c3c331030d074618b85d48387147c2d441638a3e1b82006c047001905761868468815f16640574111852e044209dc2970679028e11e82f880ef005c1384061802e083a026c50b0ffd010e0ae8a98806f0d4c1d6402982761fcc26183fc800f0db41b5800700c621640608266800f0dac031804d00860db41b4833f107e248442f843108760a84349816302f6214c04182a3166e1e9c4c682f1005202a401b88e3072a077c003861312ca13e429e83a51306082411981c30d1a1064548403786d20dac031833f06da10c421d816310a6020c150804d00861a4c0bd82a3005207a469d80610676238c1d0835d10d100a61b5806306d20e8419f836d086210ec0b1885305420134021869302f6020c1518b370f4e26341788d3b028a029c420889b00ee077c014803706ba0e940dc8914809b0dac031836907420cfc1b687cd09061aa44298083009a028c04c817b0726066c44d825c809b0da41d0836d0f9a12bc1b5887b054218dc653804d12e2018c29e84f103a20cfc3548853010614e441f892105462cdc3d3898d09f2260c2be87890af2077c2a68553072a266427688e289f308fc365404d86d6018c1d0836d06d20cfc3e686a910a6020c29c84af194e14f443d81d105420134379869302f60a8c3d38d05166d01361b483a106da1f34257836b10f60a8465380630a7a074419f84830d52214c25080830a72162401a823909822cdc27c898d11721e9c026839311c516260e884a101060b0c187898d09f233bc568893889f3143c45989388907043c083885286cb1c0c21884f8860300f401f831d1025030654c836b00c60db404e83a110ce030430981df06d20cfc2ef83971a76214c44d8399072a1624041806111c6066c434836505460d72060ca99013a219c1b5806306d2057419f8d3b03be177c1cb88530b12020c060819b014e0c040c084830c711f7e24c82be82cb0a840b244438882110c2da474b8e96077a1a6c7030a6a14641ef84850c520d3453f853b11311f6601d803f050515962b281de89d71474275478f80c614f44af4745862e1d440f644cb99c234421c4c72b0e121d4439e86831506192c3c7428188460a0213ec5130ac200ca057c59f0f3901ae38187d90bce09f2003c5f30c36181430b80af00d6001c49c81df0162293c05e85350712238c1a889710a1e19c21c4c4a30e0602c426c8ade817b335c4c64007817a24dc13a85f30c361814057806b0e0602c41bc8063000e13e429c8668817b1814057806b099617cc3028617015e01ac05e80b10712293a035c0bd00d62f22188c8fd04d30de43e2406b8be6186c3028617015e01ac13480bd106617cc30d86050c2e02bc0358269017a0c42270c375052d0c463a886050be6031c4038311090a0034133806301fa1384348c52b0066144c313ca3f12e113863a88485001a099c0318cd709c21b52134c92d12c612143a8800d1896018c29b874480d709a44b2826903be02bc30b898d0be6189c035468192e20d44471462789f603f44ff837515ba0f0c3ef406b8e12185c1bf88e30fc201ac1a04269815e185c302861b017a17cc06381df016224b44b1868104d2235c1a8895b0bb20fec38342698c4e09a4341880112b51a060ef82750d020dfc46b468186760d44351895a815f185c308861b017a17cc13a893311ee02bc4c186811302260c24287510a7a146403185350bc60dec3eb412b8dde04aa057c1df0c22260c0578cf712d51a0667089b6815f18444c180bd0c3624cc3028275015e031c4db40bd8c2202f430b83a11a2a1a041b686910c0a186c49c8703016213644368cd70f23128c56f46918c2e186c1d08cd31272027451a83a11a2a34bc3c8869090031cac5e846818d0220040ef48078c3624e2400c06b1865131629c8062863f1ffc42a837f11a2131444b835b06ee0de403181eb067e338441e8d33063d13161bf88d106421cac42f84e319c224b44df87b9160e0a94262892e8fff14245d889390ff314f41bc80628fcb0de449c47dd81de0c623eac7cd11f91e3e245831b0da11d363b68aaa823f1d340ae811f11d503ee27f80fa8eff200441885d907f90876117821c83cb079428a892a8e9b23dc0ae895e8b0b08844d644e186ea1f5a1c2c58d0ca616c20f6c1f90b0901163c7883680870cc419981ed10a6010c199833103da0e14429853d00890e16199833103da0cac43a838503be0d4440184e11a7a20b2270c333066207b41de8437065621d437f86f914e20e0c270438586660cc40f6885306da0e14416465f8f920d4467443638d7e197c1b142678312099a23bc37712c90d8e237893883db04240f6847706c620f233dcc11115111de23f847686c70d8c64f4477810604240f6836303350aee55288a885470bf411c82ba83db16240f682a308ed))) (q (q (ReplayFast.packedGroup 6 0xd6c039887906a225c428b817502e207ac08b8375063a09143bd87b5090506de03f883c832f0c840c4c37f11c505fe3a280e082c7144427381e31129052e26183210b160f3422c80550fba217c1198cb1078e10ca07dc6710369037e00a80330da214ac1d683308143211419b408b81161d4404e83870ab5022e43388a90b460dd418c89650ec224e405084e30a3e144c04540a1895e03ec218843b1646121404e85a3002a058c0cb80a101be07440a54163895e121431781630142052c06fc8fd0faa010c06f874b0aca00ca0b1c62f115212142c585f702c623f40a5c7511152088c25785f702960dfc36888e305be2a4a0b1c223090a0b94356414b867a156c021837f11f903ee1ba826c813b168c41f812712ca02742f3826d01f624e40bf8c6712e1027609389650b46248441f8015013a010c47e87510a6e24e40ff860f09fe0f2425b84bf092a125c10e8796813b049c4b280150e9614dc49c84ff07921e4c1178970802b005404e80c50cf2052c47e804306de0c620a5c14b090a114404e80c5171618fc35880bd130619e400a87090c961d4410388a90446058c18c811312ca0624433851f0066152c0db84e912e2279c0bf41b792ca260c24289b509a605fc20b8c4f12e1062606281630632259404e86790d6202f44c18451171618fc0a582071152088c308864b0e99058e062809d06ea19e20a5c09d018a1ac405e86790c9607fc093c3750631031648c8014813b005429a8043013a1d445e4409d802a192c541809d002a14d4021852b11fa03140fc8810818b00543258a8309e214d432580c4813b13c429a80150c96027454180c589c207fa04ec535002a192c04e80c39506259204ec0150a6a00c432582f5013a031c433409d890a13c400a864b01e22a0c0618207018a1b4c183809c818b140c54188a9107e121420185f309a618a44c1841f13ce09f407a82190372055c25c827717d1030e16e80150c962a0c27880f1090a02760f38690806328d404e8a98802b1d2c0628015067e00c4295853509e2049c06183730f99030e3a58015067e0314018852b024e13c429a8485179206dc13e803309c6312c063808b92e20ad44334031802a1b1431f86c3018a12143a584511716178c28c890f059e031a00ac74b045e005429a84f10062022c6338cd28117031400a874b0a56151410381b7071e153442281630b0100c64b8895b018e0dcc4b84015802a0314242874b018600c4369808b06361532045c30f0c96022c0a583770ad1052e06284850e961b4c16f8641061e0bc41ff824502961844324414b861e052c3f1898282970ddc187408b818a12143a5808b07260622045c8a906e22242018c0c3061e0054062864b09a618bc01885c90df60dc42b44031818a134c050862f0d8e030c18780150e9611440db814b0a3e0a0c1d2851f036e12142a6838d123e15741f7803101160c620dbc38d03cd052e1ae858081870054062874b08a219fc25880c309a618bc5a9864b164d030e24286d30fae151a00ac0c5090a1d2c228866b0c52180444c801500261b4c1dd841b018615342a340c5818a0a5c358814b06ee0a5a0a5c0bd06ea13c2062c4510c96052c0ff81b7018a18fc12b84b0818b06dc0a5895f1266192c0ff84ff122e20d43a5864b045e25ac3868a3f09261e4c01083c503920d1c1f9854b099a09842a288dd018a0d041298765096a1cda0e4c74b08a2140416984b0836f1d2c13886f70c1e31940e481b7112d09c6325814b03fe09c449682cb05a70c3c1b880c68597052c13884510c9607fc12b866885071d2c0fc828284e3192c0a581ff0e9609c4271804d09e613fc42d895b19a607e42b282838066122c2a6427185060f241bb82708507192c5e585b5045a09c62eb825786f213c20ffc939130614c44b2414b8e961144325853503fe31943fc8939171619e44c1863f044608bc4b8870d09e626d4178814b03be09142a58283136616d42038b12845f159416381de83ff0c6429a81ff06f219e20ffc31903fe0dec4c141ff8632114433f86370c7e0dec3a5864b0d6220fc4908939115206dc024858b0e1615ac4b884f305a60fcc13889e703fe0b2c34a822f0fee1e843b2825709361a5a2b5c565058e1e0a2b4c9b51305159e5d884ff10a90bd6653809d05e9156e4548553954a238a036c2dd013e0a54036854d871e0e3405342078c5e12143a889ec836f167417881df0afe06dc10345458e9615122a3c2cf153d15160ed81de8a831d441c3441f9506189a0acc7510bba056441e831b0e31105e20b8c79083d14fe37786ed07b906d63fa81b5099d14f61ad81eb075d14e61ba810a8a6f134c2ad450b8f0a23f226ec1f311e5124626e81b5836a1182243c29d105910f60be869280d301a408481748297052c1cb81df087a15941fe40cb835a1ee2038c071090e01fc06543058922077a168c109020620b20c4c30505a100460778010822b062408a419b83121512045c1890115021e0c4808680c7066c03144f98a7e018a278c53700c507760ee806280ff01fc03140838106018a084c10900c5043e087806283df07bc03141e983d2018a0f5c1eb00c5040e0818062820f041c03140818102018a276c54100c506060c0806282f705ec031417d82fa018a241c7390ae511a639c8756803b1ce400e44618e7215ba04fc739013d) (ReplayFast.packedGroup 6 0xba435880770cb60a8c104868d08d630ac57b8b850a42268c01f801f0ec6022c676825b01da266a045c00f05d20484615803f0116109a101c9390406087400781210cb608b44f388e30eb622a2101c939043a022c4b2823906a20cec00781210cb608b44f388a912e2058c13f408b8242003c32d86b100ee08e427d808b067608b419089ad08aa03b424782d883e31c5458341bd8d4e06f433382db083106ce0f581b283d30b2c1d7400f86ea003a04ec1cf03e1022e3328310801f0ddc007405390ce2aac1bf87e0801f001c007805311fa263413a808b0241014e04e821d047204843088007045a2484433805303d2075638483210f020fd204ec21d03d6051404e81210c2208e45e18007045a0dfc3f088270602248419c835112e2052c4b281b512720754157845f00a205e20eac239043a02740f58121045a18441bf87e10672001c413835112e22f0c180814b12ca144455082a4836b13140da414b84720d444b880e312421c24090861109f6075411480ed0f2e24e411984b70a2e0f3c1388344813b001c5528202801f1ec40a5800f013a0482007c14b067e001c007820383d20872007c2390f620484116870906760c841a8821d107e2484454886712e20c5c2ce85090362003c4d684f712ca039413f89390c1e0e14189864b0cca0aac10187330e0a0cdc34186eb0d9e119c293420382421994190822d047215dc170845b089a1efc20a820307f209442838456862704843078239045a1c2455085b1083a0f1c19b427f894217641fd850f036a0614189414b867e1ec400381210296219c47e88a904fe0014413427f845a0c8455581b882970cfc003821d029607a61bf8826829708e409085f70b1608b419d832106a2279c4d689fb0cca00841d98301055607a4433897112ca1424072827f176e1d9c3b2814a82e308e409081d502e224e219fc21d024208e41168163115107a6090822d04721c242fb89fb076607a42c586db13ce194c3328321135a03b4155823304fe116a19bc239024216343b4873e8507195c304884283df0a0c0f742d98eda16c436c8ba10899051e08b814705b1054e2848337039e06b40a9433d8c96073219bc1510ffa06b20bcca1f02f21ee2191c22705c90be61e882c386461342146c3090a79080618082008247045c09187f512e1036e28880db07da078c0ba839d051a24c20f7c3af03de153211cc14d047106ce08584c8835306cc0d4816a854f294414a41538a1206540a9423988fe0be20bec17d0e020d9c1ca8647054d077e163808304720b0c162864505fa0dac0ef433188720c76199843c84bb13ec30483c908de2ed412e840b00aa0fe44e587c108ba0842100c0f709f6182410041e987a208c44fd41dd83d20774053405b95de03fc02d4311879e2f2a02dc4fb0c120f240ea8453176a097410f81e1162a11743b8805a85f3001c17c430f858a0af403f8083093210d217cc12105ba23f41bc82f914da334c183ca05002e13b42628a9f0cda0c3c160807f0ee50be65368cd311fa0de432b86090ee613b4185807f098a19b460d867685eb0be4465419d864207340ce844a85cb13ec4bf42dd800e0c42169c07f123d01de090860900ed0b3e06388d6856b031c44e429d8fae1602117c35704bd07de0fb86068243260c1bc898306ee001c15a829d0242120c11788f709da13143eb84b1059b0a8418781b705810ad647b82b5059707bc41e42b5853a08bc47b8983091220f41d384c509da12c403f82a112320b0214ec14d11ed01f603f8063030205f42a183ab00fa0a72073c4fd01cd0a7614e842c81cf01645dd8cad01ce1ad2117c22f12bd0a0e1c78654845f031c4c141218f1e132c4c1411d8a122b8c1cd87bd154e08bc635811d07ae04842228c2284ef0fec2ec86ef0e0d06f6320863f0d4d02ae05589090379031606286d0812b058404a41d38e56074a138c24908b509960be806284c31c3c3e7425f89ea07bc45241fb83f62fe2019c1f90ea200ca12bc51512e1021609181171242093c04287bf12e21fd41fc8af5127108be02c825c80fb01f422884470eba0b12111cc6712c90866639893910e2219c1ad86b106ea1dec241814c840f1d042cc88588267002461282cd105d04c64548939130618b41038219026618b40984219816222a449c862d0cce25c4433800711fa1d6c0cb8ad911c5079e30485fd0c2e18544c180b1115224e40f3822310ce0864122825f04ca238c41189710a26139437884a90aa20efa111c615127218244c18617115217f40f385f302670874039813311c6147c1ad81f910f21eec06b81170c9a1d0c612823510a508662fe8609130602c42f986151272199c4b881e70c2e22a4433846312ca1c0c1ef81270415079e30a89390c2e22a430489830bfa02c42f982190cce25c409888670e1a13bc00388fd0eb6238c4c3835102460bc439287f107e20e5c594887a826302c43338971006e01cc099896511c603040f3835111fa0bc41ad893113b2319c3a1839d0e46040c098421d800e23f210cc5fd0c2e081e454826511c607fe1228a1e83cf02c4131866712e20d4417883690fe107261bf817f9876238a0b1c16303d605fa0dcc31912c905fe1bf88e3135a038c1ad853282c70dfc47189ad06b60dd407e89650ef605fc071837f11c60d440b1897082e30dfc47189ad01c6)) (q (ReplayFast.packedGroup 6 0x13ec02d85fb174612bc021819f01fa0f8c5728821029e0cec3e5814a829f048402d800f04721c2427d80fd15ca20841f1819f0bf62e8c180814b95221cf2050c1210646003a02dc0a1067608e4090800f095e010c00180c30f96052c4738891194e12b402d878711d6045c03983590c760e4416881dd02d5052e1bf80a08187048400784fb0c12089c11487d90185032e12483270681031619280ed0671030e00784fb0472048430486b7091e2d3400884af0086000c18182d48143004443388e300221ac400782390906000c257804311fa0a3445481eb107e0484304822715c22d340a5409581520bba030c24b143d005604a8280802308e42578170801f00440078015018608e2019c1cd0196312440e8156802b08e4008800f12ca334c3bb838910790046008814f04710046050800f002a058c0308045047200440018709021a20f4245807f03ea2c1c0b4854b006501860b18015018a018414f8864818b08e438480030fae1d4441e848b037e1a0c0624163842200560088113000600540908163031626343eb81b7107a089c48f89390bf222e4136418b8242005436e886682c7004409080150c2208e40078043044e1adc5a6837f0602238c0908227000608e457081a3064203b407f837d0f561eb43b287a50b1e0a6207ac121044e1844001850301ea03dc5558b2b0585005611c8015029f003c0b84015802a028611c800f029d008e28181210006112437482f9155d005667080110226000c09080230f621f5c3a888a903da219c07b8463002a25c449c8513090a18bc13e85e2804722a41bf82390006008c471805d82c6084c08c402390ce238c28181210c122e8c02e8bcb079e0f442818ba3107e008c24a8b5a80bb0c041908448802300440078c4a802b140c55a401186f2062c09088670a0603c41d180a10006093400887b10ea2121445480150ce9008e28182390e761c2401d829e8023062c433812101e2140c5958b6b0c12093420180a100ba1d341bf84bb0046087c00888e2849b062c43380f10a06048425f83c91271062e1bc81210316028407e8ae10311062e1bc800301420dfc47180fd135a084c454811986b60c2441e87b7143d00ee090821f007608e2070c81711ce09ec5638b3b08b623cc31b84190bdd028600782390086032202ec4490dd22d6a01fc1190077108422d400f86320de40074027807600fc451400f843a0c641bc805d01c2003c13a8003131a1f5c3a8853b004e14d400a8b8b049a15042ad402780ba263407081f90a36003c13a818b06ae009c050418b80ba000c29d800f04ea14d42ad878c80bb0de412c84030472003c09086110e1203840fc851b028a12bc41f8921044e0dfc4718aa5135a038c07c80e903160d1412489a50eca1ef412d83d30cb211042d886c10dbe0bcc02e89090e7d096e0908239044e24843088c2d0b66117436f86e50a52152c2ab84cf12e1096607086b1001e09d431a82390242184438481f90a36089c1bc837f11c620fc4908939154a26b45a680e301f203a40c58345048a09244d287650f8609641e1842b17a623d439983dd054a0ff212cc239154a04841138611185a16cc22e86df0dca14a42ac8423024a0956239840c84130bcc1ec41b9924224e4471805903461192070c7f906320dfc070886682471e5443a40e1801e04840778d1e801f003c0dc8239115233ec090400f8372003c09185bf01c2007a091c7f9043a06e4090820902450946541823882470dfc43381211242238c19084f70af6048a116cc3b02be25c2091c00f02461ee2007c5bf0372003c18c80e186f20dfc00183090d6207b407088e2801f001c11688fd10ce003c18c4097820e043c429400f84721c2409081b90c120134001837f06020c2407785350a76248449c88e3012e2e2c19089ad054213dc109821f057a0cf40dd846500aa003a04bc9210472048430486b1012e2704122858b01de013449c88e3079a095412989ad08ca084c202422d83720846090820999f608e20f0c107021e21d20e9cc91047106e63fc87b1000e23f44548745000a06e42ce80030a7614d40e986790abd074e29a8b8a8373219c47189210642048427b857a836700540e84177864208e439581210e12162c3758a830fa6198c0e982e109b60d0a09fc7b102ee227402f8cd300061f5c1bc81eb027d05de02f823902e3010c063405f80be259206acab30117124426b405f9152017c11c80430115017e3d8805f02ee048202fc321024213ec11c845506760c0400180430e1205c40d5886701ee017c0d889ad07c62cec10f837d01aa15d43d5858d065207820b8c239008606cc1ad8121127201cc317896702e106ce11c814f808623f209fc83d00fe01f430e813e803f0d6c0d9400386ee000a007c2e304861d7c3d082590b41000e001801f0242003c116860b06ea06e200fc007003e022e0c488fc803f003c3588077024208b432d82390e1216c437389a3078e11bc10886d7169a14844f3850506a226b454b83750c422b9c4e58c190822053c0ce40038116003c35880770242196c116800305d210243a6820908862bdc4d18c49003e12aa001c08b0006238c101c37f0439000e1ba81b90242003c3588077045a196c11c87090b62163c4d689a3004207342908321152e328407680030f4609641a0408b84060484007823908f2) (ReplayFast.packedGroup 6 0x8c0908301044e0de455289ad01f203a40018239001e0d444b8803b1271000e00f818d04721c2400781210c22000c28288b318b201ec2388014807729c43fa40238046007c2a7801f145a000c11c801f06f20172011c01f00460dfc6394023803e31cc00f802306f2219a011c00f04721c24090801f0006071c284837901de20fc4718ae1064222a419c815118c213dc184811b0046265c01d4023803e03bc00781c70a1208e40a8811b02420c8427b8379107e0ce410f8767002231844c3812d0eca084c0ab8ae111521c244c6803d0b1617dc37584330e62008a01ec04b0b3a07fc148402380462db42d74023801e142400f81c704723184001826b0af9007e00f8023000e239a01cc1730825008e00f8039000e0484011864b003e087432b8d15007e17dc2c58003001e1f1418680010cc6194411c872b08d20cec01e83cd0082329c1e584ac8083000c00f88170c96003c11c812100ca033419280e50672084c16282bd0106121a01fc003003e003c3e2823908d21d4c341801f043a08e438481be8047008c00f803984a20872011c01f0072007c10e81210cae008c2fb858b04721cac00784690e121ec4180800712921f1419086eb007a0f3411c800f06a21c240088a1f0f7208cc12980d3025900f609086630ca2192c11c8709001e000c47587e90d06059c5f28ca48047007c0118039800e0002011c01f043a003c11c87090022334c0118ca71a160db401c8817119623ec03b835111e613ac475850500b500e600f801119a6137c10e4023803e08740038301007e232a00fc01f12420dfc00f82390e56233411c870907720edc3f7401f86fe007c007823902421c24284803d0082238c19084f70046184411381d502aa021401c4023824200f4020800311520c24011858b0bee06dc33b82a110b1008e00f803d0082238c00188a9061208e4007812103620d444b8883f074206dc42c802311720a8449c860908de22cc16081cf0c9604da020c01f07420c0401f8211104d00fe01f800f002205da01fc03f024208e4007832109ee1cac0018a830fa6198c42b8064807f048411c800f064213dc1a8872b0a121c2430486570d662eac02d8283043e017a01ec01112ca007c46b803d02ee003a01ec011003e235c01e803f12c6000c44e830912ca010c16580408087000c008889d0242235c394832109ee010a02fc857002204842268bb70b5d010e11c872b002220ac007812100062a0c3e9864b0cc6019405280cd101100fe0088965001e08e41a8882b0a121c2409086090cae0c8402d81cd09ee0a0c580821f02a500f60908611003e003c2848239044e0adc0ea401f86fe007c001803f0086219c02f884903a6219401e83090599010e00f803f04721c4400781eb0216017c0218351011e0c84454897106b61444263404380060e8400780430471023e11c872b02421c442c583210dd60484007823906a2004454187d30cc60d0c11980d3093d017e00f8553003e0e84090822713ce2a9432b8826807f004442d88d7154a017a00fc37f0602217c00f8867109a08e4007835110ba000c008885b0242008c42a860f0a0a00fc02dc2390e56003c090865708de1acc0e68bab0c420a6c35d4023801e06d411c401f8472000c01183a1001e007c021c82700b6223a00fc05f021607ac001800f04720d4402188a912e2007c1ad828d0a221284241892b0c46036a021c239001e0d4402f8003011e227c14684830d62010a047c00309da003c11c85110942176426280d51132084439a87b080bf004400780030472227409f805b851a1ac42414027821e041c402402382421844013802310ce004442d8003042200fe4328735007b13b42628d08804700f40908611001e08e43848003074200440f5802312ca238c4b8810b0a2212842ec81b51272141406a834500f60fc41be824b15ea0bac3d64023807a04841d08239004600fc1088043800613b411c872b001e131402187351132321428884a10bb20352021c23912de1444152403f83d604843088011044e26b40718041007e258a020c003001e1f5c03e883c807f08e4395800f0242195c0d18b4d1756218c57381f0807b0484007823907420d44471802399f6209a008c011047212bc02188fd001e13ec5d1800f095e0044011805f014208e400784af0022008c02f8043007a03d4433403d8006008c008898d0fae00f4090800f095e017c0f588a500fe247c0c78938807b003c25780110046017c0508011107e12bc01182390086209c00784af0022008c02f812115c208e40078709024213ec25780110046017c3088043000608a4076837d0f56032c3b24023801e13ec090805b029e0cec07b8023163227fc40d829f07a22f040974023824208e4384800f09f6182402d8003095e00440a280c3029e06ac01e8043112203dc1f18817091e1ac401183e10e9a047c25d821f0462169c01f8391152202dc3ed86bd0ba2038201ec14f0186016c11c8121001e052c01e8041011e202c3c38c1d0eb6097440f414b80b608e4384800f09f6123c0b181c701e217ec57289971042052a01fc12104721c2400784fb07c6123c02d81c1007d058e001814f01861ac4008800f0472120c454835504bd053e0a7805b028a003c27d84af0355053e00781210186016c008820111c5030e05080c280b708e43848121001e)))) (q (q (q (ReplayFast.packedGroup 6 0xd8401e89ad000e1f74427403d87320de40f7402d802a00b4003814d119500b601e802d0426001c1bb89ad109e0a0c07787c4805b00f423f802c807b00540a6403980ba04bc260811f13a5005600a821d002a11fc0168283004b0de4012402d86f202c4262803b0462009600387c4804700546538007119616fc00388fd00ba0de41a8850906ee1f146938247002e09c410585d9007a23ac2378615017d005600a802311c6009409388e3004a07e428d80b100ba00b41098237047e26b4429878b01c60ccc0c1853b098214d44b086550026034c150883d01ba0b0405d816c805b00940588535005a2e2c0bb8132805b02c401d80af030e214c08f8333007d00961a889710a22176401280fb1272141401c898d03ce11bc29c802c807300e4012835112e21444250818b0bb201741ba825d0082090201cc0470162017411e811d023500961a889710a2212840c585d900ba12bc01e89390a0a00944c681e708de00b4082825d0f5100b628884a100ba130457680d4804b02c402e80470546021439a820f04dd008e3fc8025004600541bc837709da00b411f8123066610f42628012805b23840ff88d106f213b401c802d019e2362016c10b098a03e2011c7f9004a0054241802d06ee0de40f58351046e08fc27684c50046321418e8802804708fc11b878b0506042c02e85110bb200f404584c1077a034c011402d86f200b41bb8146829f141418f414783fe0de408583510e56217c05884ed098a00ec2f9830101f225bc497889f190a2eac28281a30c6e1acc31080ac81f3017425085110bb2022c26085db113203e40b2403b80ba046c0e08176805b0ddc146402586ee081a011c1050a22176409a86a5098a05b423080990049005600a802d11c600ec1ba8867028e0c644c681e700ba120c1a8850912e217640da8023127222a423782310ed6053c34182df04520a240f44147931a219c02e81ff0632013449c81e701620d4423789710bb2008c4548231021b089c05f811a807700b400a803b06ea011c05882a311c6051c14d810d06c20a2409680f508f6214c0c28b8a828f011c058805d095e0d444b884a10bb2258412e8333006a08d443d403b805a00541ba805d0076216208ec0cd094602c402e835112e217642db402d86ee005600a82a511c6263443381e7005a084c14188a915860752016c8e310ce26340f381ff009a00b408e80ef028e22a40a487810371051e058805d046204b4429833312c207244b8402d83fe24e44c681e710ce017401688a9041e192c10481d4823b219c0ff804d1272079c41f88e3074212bc0f688a9034605243c0831906a206c430c811d12e20fc44e584a10bb2051c0aa402d801208c418481c100590a961bc82a50506005415542a586f2005415282ab86320d8424182a98596122201cc0b100ba070401c811a854b0de40f6402d84621dfc0168c39083107b602e820b0462030e0e08039898a05da00ac3a101620174358804703da021414b82470186084c00a83c3040e238c41f8867127222a4026861b00b206c401c420780ba011c058808501860de4262873502ed04ce070812e800704cc0014131840e000a008c01102610476008811c85470d9400140af815e000a14dc34d000502f605e8002805300a4001420f841e000a05fc0bf00050a663718002852f1a640014037806e000a149c48100050a163978002804b0094001423f847e000a141c7ed00050406080800285030d4c001427f8cde000a13ec5c100050446088800284e31a3c001426b8cfa000a09dc13b000508de11b800284c70b9c001425f8692000a105c20b0005091e123800284bb166c001425b8552000a12cc5cb0005094e149800284a32314001424d802212ca125c741000508f62c88002801b0034001423b8d0a000a11cc82f0005056e0ad8002846b29fc00142338f5e000a118c597000508a62f08002844f113c00140b18162000a10fc6310005084600883d48403135400141ff8c3e000a0fec6a3000507c62fa800283db07f40014047808e000a0f1c2fb0005077638e800283a723bc00141cf8e26000a051c0a3000505760ae800283830ae400141998d3e000a0c8c5ad0005063e3cf8002831b0d2c001418b94f6000a0bbcc37000505ce46a800282e31df4001416b94fa000a0b4ccd70005059e64b800282c728940014157992a000a0a9c0110b29053e312800282970664001413f924e000a097c91b000504b654680028243174c001411f8b3e000a08dc5c3000503e62dc800281eb08d400140e9847a000a072c629000503862c9800281b70f9400140d38b76000a066c3e70005030e2de8002814b171400140a18b8e000a047c5990005021614b8002810718ac00140778476000a035c3db000501961ef800280bf18b4001405d8e06000a02dc0030e061e42021c6870c9e1aea020c0030bb214441ad810b03d6078c0b7892b073a04d4131877c807f000c058879d0e06083c0b2878b03221c0201ec0030162231426a81fd037900ee00180470ee9008e00182e9016224e41b180590c321a0c3458284803f000c058861f09aa084c236401580061d4402382970fae01ac36640118b46000e0038003003e0de4490400f919a1c24190842880070044001800f12c9000e0018c73003d000e1bf800311fa003e1bc801e8007007c1bc88e3003e) (ReplayFast.packedGroup 6 0xa72006c00100c2100c009800110be002c08980450076147c1bb8965107e248447188a9044200344c681e705d226b407180ff01da08544bb867b134a091402587c303e205b41fb8971022e13a4594400d8ea21214006826c80770114009800100750116009885f0016020c0008965022606dc022897104da28fc11d80e304ca09fa041c3a1018e000403e84f109f2243c0b28683037d01f6070811f09e2243a02cc751090a1f5c04286d4802b005441e401380d6053402c801308fe000466981dd0c262f22009c00b00b208c4000885f0162004c03e835b0e8a005c1bb88e3032e0e0404181e504da13e41fe808b031e190c06e81d71079022e089835b046214fc41e828b0b0607ea041c1e70462038c0818109135a214c4b686830efd020615989ac80fb002c02c80130002217c1bb89651242219c471856700f703dc4d68ae50456086c03bc83d0f721cf40548555035901c6343827880270e84000802301c2047c2788013001d01be18480710a99016602c806b800201860038bc880b3002c201805904ea0ddc0084059874209d4000805901c2047c00884f10027031c487400b8016004a02dc06b014101161cf81fc80873384471402f86420acc555400b80160532014c4fb00b5002e0058013800203045e4400b8026197c009800b074200a43258709000200bc0a2837712ca20fc49088e302d202f427d8375007a079c49c848f08de188436b8044805f192c000837712ca219c4718169017a03dc01e87c703ce11bc4d682ad0d8100a601485d90026002c000870906ee259447184fb06ea010c4548221135a031407180ff003e24e430d8061131a011c01740619152248417489770c420262017c939115207ac4718921000202c401780630a86111c0bd807b046621142ff86cf07e217b457a80a7084607d40258958805f00041f580a1005e0904102869d107a02045c5401f840204ac00f404384620d6c01684830ac6250a016c35b107a287c12289b8805300040c985d900260ddc4b2886711c603dc01d89ad0462084c11385750de209dc291801a8027002c000806f00ee00a4261800b0002004c011804312ca20fc49088e3115213ec016819f00c202aa016c939004622a4000896509f6248441f870903d600b44c6848f0c42068c2a1843f012a20f2021c0230e1200043958ce106f2243441588d7125a22740f5814f0c3600b44b186b31756188423781a3008602b2016c321005900a6005802900df192c541800e805300040c9800b0026008c014896510ce248447188a900b703dc57181d48053008c3848001032606ac67088d710b62274190806e804700041418309005209f2009c18703fa0a0c184827d01460af403583bb0542004a005c42f0876002c011864b00b6169404185d900020ddc4b2892111c613ec0c2807d115208844d680c501fe01ec41e80a90846287a03ec35b062e01f2041ca830d01011635d819d132e2a42011c00b00b6197c21d84a7004600041bb89651242238c49c84fb06ea07ac0c2818104f601ec04188a90442186c4d680e300c60fac0458047008a0ba44bb8099824a19ea045c43b085e0004058818f01421bcc33940838bb20d6c2b1807d846208e42e6817080ef11d4670868080b7002c0008b41033614bc1cf81b700c6040c0848436805b000402387d7006e084c41e833901c601f2011c0b10a2e080435383fb03e217c416d8139083233f40e980a6801710ec21780010742064c296852b0016192c54183010356259443388e301ee118c14f807b097e25c410983c30046169412d804704ee0614016402392e200044b280f70c9602140b9803d03ce24e40e683e108de039c09b400b8002002c32f852b0a5a061401d8023000200b629188c307060502011c001014618f4216400b8002066c295852d0e12064c1d082cb004600b419a805906c2002c24484830d62209c3f0806e80b30a0c1848025836e0b12011c2cb087600042ec802306c2009424485231186120c3eb883d0706305c03e403d816208040de403b86ee259443388e3115203dc2c24037829600a61f582c4804b02c410086a703e20b6c05882010d4e0fec0f884190bfe02d43eb82bc804710ec00080b104620a0c184827d058a0af41f586a705ae1064141883d00ee0ea4640401f8bb202c410083fb0bfe087a005c6c9111d0006005847f00020532007c0e1023e2e2a005c001029a0bc416e805d016208c4096828304161ca401d81cb07750006007821d001e0004005801f0052009200fc001006e0b7200ac0990ea2122c18d80de801f0dfc005c00f0029000600582030ff2007c522800b09b20174003802311fa23ac1bc83770f8a00041238283007a1ec2011c37f0015007e005805900ba0194128864b000e008c26c80b106ee22a402d80bd03ce007a02cc1ff0016136402e80b1046e08fc3c58ade8047082c3ad834e8017002c4908022807b11bc30a803c8047008c0058007029a23f2020c33302f900f611880b10219007e1748b11003d00b62d5884c80170ddc02082f1001600b4466885100b2084c141803c80b30ecc1da805d016207fc14b8901009a247430a840f00b2224c1188729007604b40e583b08083003c016400b805a233442883b7076a0174058899f12221764250870104ba0ccc1bc83b109da13140058377015d00fe0418016807b)) (q (ReplayFast.packedGroup 6 0x24e2008c0110002000c5228379124224e447188670642071c63f857a8023005c01f800b0e4e00041d088270e22000c3f08429002e00fc00583771272003c079857a801f00044d6822b05620ab404e84588017000418b8003010a066414182c5019a0af403f849900ea0a42001c001001e0074005802b06fe000a007c14d00020074433800b12ca003c4c6802b0002004400e85fd0d12140c1ba800100be09d400880ef107e0e8400f830906fe0a0c00c88e30376004c32580a3057a008c0434013839a02da007c01300420042005c001003a004c00880650a6a00ac02f8375001e0a0c05040038002004c0fc851f0022017c1ad8073027a000c005402186ea0102009c013003a0dfc0008403107e0044471802112ca13ec07e802f1152181412782e5044a085c5f484b8805f00441ba81008043238c000815b0575004e010801d10ce25c4009837f0065004e00882230022261c47183750025008600e837f0022219c490883f0986238c019802104222592010c0110a1e128443380ef038e14241ba828317be1bd4125401d86f20046000801100420c6400e89650e16044c01788a9154a238c1ab81c312e213a4049883c805f000400e870b0022008428f811306fe017c1ad807311c601a406b832111be03d4129402b9152009e5528188803b0ddc1bf802100560e841678021003a0ddc1d0810100560ad2010c0370022009c4c6802100660d7400088670e160c644b280f70a0600ba019c55b0001009e01088a90d620a6c02089650442014a010c00110ce1c2c01081b3131a0c644b2850301ee009c471835d005f1a24572873c804f00042fe80f70a0624841908aab043608ac01780328043009c0104037802200f4670831906fe00dc000403d80220ddc01e83a1004e0c6415a404181ca016201ec3770742031c18c889d0002044c01e87b1192201ba01ec03b010a0742008c37f000200f41bb855b0002004401e837700be0d6c0398041008a0e0414a838f07390116000898d11c60044340851702bd00f600080110202011401e855a808b004411787b303d61f5c16988a4807b338400081eb007a25940ad851d02160114454898d0c0a00ac11082e912ee0a1c127804b11c60d5c0ba403d86ee00f2022c0e500ba019428e810b031a08d447a826280830004072835b00e60c5c153403d86fe0004080802b0073227401bcaa511ad00ae02e80650a3a042c140825f11ea13b426286ff094a1f9c13f8038804f017c141835519022292008c37f004e00441bb892110ce238c000832101ee26b4115857a804f0dfc0008027036e156c00cc00100be0c24141861d01b20062013cce1002300441bf88d712ca0ddc00e889d00430e7c01040238932173a010c00105060c2402f83810033006441e401f8506017c070805a803b2a94000401984e6173a008c37f00020044032805d0032219c47188a90642093c1308971050a131407180970b0a078a00cc37700220d84032805d003213140f14019803a009c00c814c803b000400e810f03c2041c19089bf0fd5007614284ed098a007c05784390f16007437c843c803b017400e83330e01007e0008b1f190a1d645a9401d8dfa023c3f34019850a019402e872b09da1314154848301ca08d45748c848023000412c80110032025c142813112e203a442c84c50f1610e40b580bd065e04fc53581da80330ddc009c35504b2017c184828302ae058c6408a690781004600082590022004c04b8285003a0532008c01104b201740098097050a04c432f80e910a61e2c020401386ee004602f805d0506058c13581c10dea1bf426287e6801b0f0c545400180d60dfc000400b81ae0452000c00d000205346394001801a000442f800b000e00441bc8965107e248447188fd115203f4190801912720dd419c8213003e263419080fd0672089427f8b3b15ca12fc07583c500e2004a00fc001008e1f5c00dc085006d00661ba820106f2238c000896501fa001c47e8059135a084c00c803d0c4d0066100801f014227cc4b84011801a006447183750002259400388fd002224e4490883f04ea0a0c0ee80170c2a008c325800f039a149400d811910cd006e30a84ff01fa06ec05b8687097e2b941e28ab900aa0714518401184ea100c008401986f20032009c0cb08b50036035814d0002018400680130002217c005801908ee0ddc471893911520c8430d8221155626b407188a904420314433832112722484089801b131a0ba44bb867b024a012c48482670342069c08b812904ae05b200dc01b09860ff404185e704d9006e023897106821764122869d04d90066005801919c206dc136823b063a09fa00cc00b02260e8400680130002217c46b8965113a24b4395861b008a258c03e807700320344000882b0036051430d81a30642287c3dc82490252015c015401b89e6186c0288225050e26b401084130d722a0a00cc72b000220ac48680b112b614542ec80190035015e3e0861b0e560004415890d02a61d94375849d011609341f4805704a900ae3bc87990486076402b847305e6082405c865d00f1006e0a2817900361ee44d686f1012a045c109810902da00ac05240198bb2006400d809589520e7c1df408b8cba2a0a03bc89d11ae243442f885b0f02052403b4083808e02c419681590801011602387510fae021417f403b8ea2) (ReplayFast.packedGroup 5 0x861bf88a911c600761418118802f000428a801906fe057c47140138022004c0008c9112e1004e00980110006005c63a801d06f22594572854900010076026856710b5005e0008013001e0044286837910ce0dfc11688e28027003c008800100060c6400c886712ca013407b8ae50a910046007801100261ec43a2871a802700441ba8011001e1ec438d831900061f1c009804d0591004e000870b074206ac1bb886712ca001403d88268023000400787b10ea20e8404287d70022004c4b8889f018e00fc141837f06b6256c00b86cc802700043d887510e16145400988a90e5620f45a481f6802700043eb8003009200fc0cc811105060dfc1ad823913fa004c14783bb00ba1284106401180021ec43eb800f0ea2000c0248011009a275c42a884909fe00fc088828310b60a4c02e878305321584684400980021ec400189391152180c00440118002006c00787b10022180c516800980021f5c0428751007e06640ae82830d9a0a4c1e184670916104c025812105220d5424c82db04e60afc004808680371ec4007811300160dfc01d401780da017414c400b8ea20574245803f051a2294005401180061f92007c00f0299002e005801a801f00043888003002e1a242fe84bd001e11f441f801d1271003e00080170d62120c00780110056000c00f828c802333840084017801e005c1bf800106ee263447182bb007e00b200bc011001e0dfc00084af002633842ad40138002000c1ad8017007e0c5c1418199010a0a3c1f587de801f0dfc000801109f6000c1d0800f0d1217f40098301004211bc35f802300862a9400087110c42058417b402389f602cc2be400f802213ec25780030356008c1bb83750f8e238c43387e101ee003a011c4af0036338447184af09f606ac43380291151006e0018017062e006a010c00319c224e2008c37f00210076000868908de308c35f80910cc20bb421240118022007400083790ab500760008011007200042ad800119220ddc1d08827098a04ec00084ed041e2a945a980af063a1faa008c01112ca0ddc000896500061cac184854900370a0c00b803f0035004600e8021002200741ad8017007e0c5c1ba8022803b004400e86b109060a340f5810b06b614f41ce8315035206bc033806309da022200ec01d0021008e000808505060af424c828e803b00040f5835b0006012400e803f0216017434084a10a22131426080d502de02f40b3813501ea00d200ec017062e00fc1ad83a1104e287c122828f06ee0a0a008c011003a0086001801f86f2086200ec0010006004c1848283003224e4611864b004900666488000802700042fe83770286))) (q (q (ReplayFast.packedGroup 4 0x11bc35885870506213c284800b0022076c00a876f002500560ed811f0002000c047832b025e04fc1e184a109b9004e000800b06090046001800111d60a0c4278509001a17f4358881711ce002c1af88cb009e349c1638011060a0e2c1b581cf05fa0c3a008c39f023e077c198400f80060a0c032805f014213140e7400d801a000c1a7400d8006032400187c50006213c0078cd30a0623ec0068198801f000c3e2800300ba23ec01f828301860662002c3770009002e001800b1a2a0064002400b8006002c6698031018e0012005c0050ff2000c23483770012001c001826880130004358803f00ba02140ae819905060c340c880db05321b34246809b013d001610e8003829a000c0028027000100160008003001e2a941bf83790632338446b4003801e004400280090006002a004c00f00220024002400b8f6200243a288a880130ddc0048019004100263d8800911521ec400481f90986338444e851b0029002600087d7010a1d4401f815d00160dfc1ad82830e5a0a4c245828f010e1f7a002c011000a0024001c0010006205449c400986ee0022002c00900221ec438d800f000a0ddc0bf8866801300040018011001217f4009879b1271004e00c8009801e000c00884c313ae006c1bc80088023003c0088013002e227c3e887c90039) (ReplayFast.packedGroup 3 0x4ba007c00500061284288818b098a13b454f818706610026004800700061e12006c003000a0004448815b11d500260038003001222441bb800318e6000c183400980061ec42348007000622441bb8008800b001c00180c9000a0c64005c003179100160018001001a17f4385884f11ce002c284800519a6003c0e380f11052265c4598b3b02a202340d28c20801f000c3e28003000a334c427800d0016003c001881711ce0bd400085090bfa03dc59d8081135a065415689ea801f000c0028cd3109e002c28480f700060a0c47e86330c961dcc03f830b0589001600280030191001600187c5000a000c006800f11d6)) (q (ReplayFast.packedGroup 1 0x1c00188fd0002001c001850a80030ddc004800700060014000889102b6007c001800d11220a0c0008003001e23cc0f983c309da13140e78a9f011e) (ReplayFast.packedGroup 0 0x1c00580030b7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475346 : (runProg 6 (evenMask 217) (s2475346,get4 s2475346 0) p2475346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h58 h60 h64 h90 h93 h95 h110 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475346 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),Z1817,Z2654⟩,⟨⟨Z288,Z3973,Z288,Z288⟩,(R (R Z992 u28 28) u148 148),Z2051,(R Z2805 u126 126)⟩,⟨⟨Z462,Z4079,Z462,Z462⟩,Z1212,Z2238,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u93 Z635 93),Z4154,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u95 (R u93 Z1581 93) 95),(R u110 Z2472 110),Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3916,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z875 26),Z1870,Z2677⟩,⟨⟨(R u71 Z328 71),Z3992,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u93 Z1058 93),(R u121 Z2093 121),Z2841⟩,⟨⟨Z500,(R Z4099 u126 126),Z500,Z500⟩,(R u57 (R u26 Z1239 26) 57),(R Z2270 u124 124),(R u121 Z3038 121)⟩,⟨(R u7 Z716 7),Z1606,(R u121 Z2532 121),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3936 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z911 u90 90),(R u37 Z1906 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z365 71),Z4011,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1126 u94 94),Z2167,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z540,Z4116,Z540,Z540⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),(R u110 Z2373 110),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),Z2590,Z3645⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,Z948,(R u101 (R u71 Z1997 71) 101),Z2769⟩,⟨⟨Z436,Z4046,Z436,Z436⟩,Z1186,Z2222,(R u57 Z2924 57)⟩,⟨⟨Z584,Z4135,Z584,Z584⟩,(R (R Z1444 u90 90) u124 124),Z2409,Z3320⟩,⟨Z788,Z1753,Z2633,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z847 65),Z1831,(R u60 Z2658 60)⟩,⟨⟨(R Z296 u69 69),(R Z3978 u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,Z998,Z2056,Z2811⟩,⟨⟨Z477,Z4083,Z477,Z477⟩,Z1219,(R u60 Z2242 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z652,(R Z4160 u126 126),Z652,Z652⟩,(R u95 Z1585 95),Z2488,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,Z880,(R u37 (R Z1888 u5 5) 37),Z2685⟩,⟨⟨Z334,(R Z3997 u126 126),Z334,Z334⟩,Z1076,(R u121 Z2106 121),Z2855⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R u57 Z1251 57),(R (R Z2299 u46 46) u173 173),(R Z3050 u124 124)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1639 95),Z2553,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,(R u101 Z1934 101),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),(R Z2191 u171 171),Z2899⟩,⟨⟨Z548,Z4121,Z548,Z548⟩,(R u95 Z1373 95),(R (R u110 Z2381 110) u126 126),(R Z3258 u125 125)⟩,⟨Z772,Z1726,Z2594,Z3665⟩⟩,⟨⟨⟨Z182,Z3959,Z182,Z182⟩,Z958,Z2022,Z2777⟩,⟨⟨(R u26 Z446 26),Z4066,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1195,(R u60 Z2226 60),(R u57 Z2928 57)⟩,⟨⟨Z592,Z4140,Z592,Z592⟩,(R u30 (R u26 Z1511 26) 30),Z2418,Z3324⟩,⟨Z795,Z1759,Z2642,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,(R Z1843 u164 164),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z315 7),Z3984,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,Z2064,Z2824⟩,⟨⟨(R Z487 u90 90),Z4087,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1223,Z2253,(R u57 Z3010 57)⟩,⟨⟨(R u110 Z685 110),(R Z4167 u126 126),(R u110 Z685 110),(R u110 Z685 110)⟩,(R u95 (R u93 Z1590 93) 95),(R u57 Z2499 57),Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3924,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z884 26),(R u101 Z1892 101),(R Z2694 u124 124)⟩,⟨⟨(R u7 Z341 7),Z4003,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1093 30),Z2121,Z2859⟩,⟨⟨Z520,Z4107,Z520,Z520⟩,(R u121 (R u93 Z1279 93) 121),(R u101 Z2313 101),(R u57 Z3116 57)⟩,⟨(R u71 Z746 71),Z1659,(R (R Z2563 u58 58) u178 178),Z3604⟩⟩,⟨⟨⟨Z157,Z3946,Z157,Z157⟩,Z928,(R u110 (R u101 Z1939 101) 110),Z2758⟩,⟨⟨(R u1 Z396 1),Z4038,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1165 71),Z2198,Z2909⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4125,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1387,Z2388,Z3310⟩,⟨Z777,Z1732,(R Z2616 u179 179),Z3689⟩⟩,⟨⟨⟨Z186,Z3965,Z186,Z186⟩,Z968,Z2029,Z2791⟩,⟨⟨Z453,Z4070,Z453,Z453⟩,Z1200,Z2230,(R u121 Z2933 121)⟩,⟨⟨Z596,(R Z4145 u126 126),Z596,Z596⟩,(R u30 Z1515 30),Z2434,Z3351⟩,⟨Z799,Z1765,Z2646,Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z868,Z1866,Z2666⟩,⟨⟨(R u71 Z320 71),Z3988,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1047 u5 5) u29 29),(R u57 Z2076 57),Z2833⟩,⟨⟨Z494,Z4092,Z494,Z494⟩,Z1227,Z2260,(R u57 Z3014 57)⟩,⟨(R u110 Z696 110),(R u95 (R u93 Z1595 93) 95),(R u121 Z2519 121),Z3471⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,Z902,(R u101 Z1899 101),(R u37 Z2703 37)⟩,⟨⟨(R Z360 u136 136),Z4007,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1121,(R (R (R Z2140 u46 46) u58 58) u170 170),Z2875⟩,⟨⟨Z526,(R Z4112 u126 126),Z526,Z526⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u110 Z2362 110),Z3211⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),Z2579,Z3635⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,Z940,(R u37 (R u7 Z1971 7) 37),Z2765⟩,⟨⟨(R u65 Z418 65),Z4042,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u95 (R u71 Z1172 71) 95),Z2218,(R u57 Z2920 57)⟩,⟨⟨Z575,Z4131,Z575,Z575⟩,Z1428,Z2398,(R (R Z3316 u124 124) u126 126)⟩,⟨Z781,Z1749,Z2625,Z3703⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3969,(R Z272 u5 5),(R Z272 u5 5)⟩,Z974,Z2034,(R Z2800 u126 126)⟩,⟨⟨(R u26 Z457 26),Z4074,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1205,Z2234,(R u121 Z2938 121)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4149,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R u30 (R u26 Z1519 26) 30),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3375⟩,⟨Z803,Z1791,Z2650,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z833 u145 145),Z1818,(R u60 Z2655 60)⟩,⟨⟨Z290,Z3974,Z290,Z290⟩,(R (R Z994 u28 28) u148 148),Z2053,Z2806⟩,⟨⟨Z467,Z4080,Z467,Z467⟩,Z1213,(R u60 Z2239 60),(R u121 Z2980 121)⟩,⟨⟨(R u93 Z637 93),(R Z4156 u126 126),(R u93 Z637 93),(R u93 Z637 93)⟩,(R u95 (R u93 Z1582 93) 95),(R u110 Z2473 110),Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3917,(R u1 Z45 1),(R u1 Z45 1)⟩,Z877,(R u37 Z1873 37),Z2679⟩,⟨⟨(R u71 Z330 71),Z3993,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u93 Z1064 93),(R u121 Z2096 121),Z2843⟩,⟨⟨Z503,(R Z4100 u126 126),Z503,Z503⟩,(R u57 (R u26 Z1244 26) 57),(R Z2275 u124 124),(R u121 Z3039 121)⟩,⟨(R u7 Z720 7),(R u30 Z1620 30),Z2541,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z914 u90 90),(R u37 Z1908 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z4012,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1127 u94 94),Z2170,Z2886⟩,⟨⟨Z545,Z4117,Z545,Z545⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R u110 Z2376 110) u126 126),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z768,Z1712,Z2591,Z3651⟩⟩,⟨⟨⟨Z179,Z3955,Z179,Z179⟩,Z950,(R u101 (R u71 Z1999 71) 101),Z2770⟩,⟨⟨Z440,(R Z4048 u126 126),Z440,Z440⟩,Z1189,Z2223,(R u57 Z2925 57)⟩,⟨⟨Z586,Z4136,Z586,Z586⟩,(R u95 (R u93 Z1485 93) 95),Z2411,Z3321⟩,⟨Z790,Z1754,Z2637,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z849 65),(R Z1839 u164 164),Z2659⟩,⟨⟨(R Z298 u69 69),Z3979,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1004,Z2057,Z2813⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,Z1220,(R u60 Z2243 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u30 Z658 30),Z4161,(R u30 Z658 30),(R u30 Z658 30)⟩,(R u95 Z1586 95),(R u57 Z2490 57),Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3921,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z881 26),(R u101 Z1889 101),Z2686⟩,⟨⟨(R u7 Z338 7),Z3998,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u30 Z1085 30),(R u121 Z2109 121),Z2856⟩,⟨⟨Z514,Z4104,Z514,Z514⟩,(R u121 (R u93 Z1274 93) 121),(R u110 (R u101 Z2304 101) 110),(R u57 Z3106 57)⟩,⟨(R u71 Z740 71),(R u95 Z1641 95),Z2557,Z3601⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z922,(R u110 (R u101 Z1936 101) 110),Z2753⟩,⟨⟨Z386,Z4035,Z386,Z386⟩,(R u7 Z1148 7),(R Z2193 u171 171),Z2906⟩,⟨⟨Z550,Z4122,Z550,Z550⟩,(R u95 Z1374 95),Z2382,Z3298⟩,⟨Z773,Z1727,Z2607,Z3666⟩⟩,⟨⟨⟨Z183,Z3960,Z183,Z183⟩,Z961,Z2025,Z2780⟩,⟨⟨Z447,Z4067,Z447,Z447⟩,Z1197,Z2227,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z593,Z4141,Z593,Z593⟩,(R u30 (R u26 Z1512 26) 30),Z2420,Z3325⟩,⟨Z796,Z1760,Z2643,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z864,(R Z1844 u164 164),Z2663⟩,⟨⟨(R u7 Z316 7),Z3985,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,(R u57 Z2067 57),Z2829⟩,⟨⟨(R Z490 u90 90),Z4088,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1224,Z2254,(R u57 Z3011 57)⟩,⟨(R u110 Z687 110),(R u95 (R u93 Z1591 93) 95),(R u57 Z2503 57),Z3449⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,(R u101 Z1895 101),(R Z2698 u124 124)⟩,⟨⟨(R u7 Z342 7),Z4004,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1094 30),Z2126,Z2862⟩,⟨⟨Z522,Z4108,Z522,Z522⟩,(R u121 (R u93 Z1280 93) 121),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,Z932,(R u110 (R u101 Z1940 101) 110),Z2760⟩,⟨⟨(R u1 Z402 1),Z4039,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1167 71),Z2202,Z2910⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z4128 u126 126),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1391,Z2389,(R (R Z3311 u124 124) u126 126)⟩,⟨Z778,Z1734,(R Z2618 u179 179),Z3691⟩⟩,⟨⟨⟨Z187,Z3966,Z187,Z187⟩,Z969,Z2030,Z2792⟩,⟨⟨(R u26 Z454 26),Z4071,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1201,(R u60 Z2231 60),(R u121 Z2934 121)⟩,⟨⟨Z597,Z4146,Z597,Z597⟩,(R u30 Z1516 30),Z2435,Z3352⟩,⟨Z800,Z1773,Z2647,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3913,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z869 26),Z1867,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z321 71),Z3989,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1051 93),(R u57 Z2080 57),Z2834⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,Z1228,Z2262,(R u57 Z3015 57)⟩,⟨(R Z699 u94 94),(R u95 Z1597 95),(R u121 Z2523 121),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3930,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z903,(R u101 Z1901 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z361 71),Z4008,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1123 u94 94),(R (R Z2141 u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,Z1341,(R u110 Z2366 110),(R (R Z3232 u64 64) u191 191)⟩,⟨Z759,(R u101 (R u65 Z1692 65) 101),Z2586,Z3639⟩⟩,⟨⟨⟨Z162,Z3951,Z162,Z162⟩,Z943,(R u37 (R u7 Z1973 7) 37),Z2766⟩,⟨⟨(R u65 Z422 65),Z4043,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1174 71),Z2219,(R u57 Z2921 57)⟩,⟨⟨Z579,Z4132,Z579,Z579⟩,Z1437,Z2401,Z3317⟩,⟨Z782,Z1750,Z2626,Z3706⟩⟩,⟨⟨⟨Z284,Z3970,Z284,Z284⟩,Z976,Z2048,(R Z2801 u126 126)⟩,⟨⟨Z458,Z4075,Z458,Z458⟩,Z1206,(R u60 Z2235 60),(R u121 Z2942 121)⟩,⟨⟨(R u93 Z628 93),(R Z4151 u126 126),(R u93 Z628 93),(R u93 Z628 93)⟩,(R u30 Z1520 30),(R (R Z2460 u64 64) u176 176),Z3382⟩,⟨Z804,Z1799,Z2651,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),Z1819,(R u60 Z2656 60)⟩,⟨⟨Z293,Z3975,Z293,Z293⟩,(R (R Z995 u28 28) u148 148),Z2054,Z2807⟩,⟨⟨Z470,Z4081,Z470,Z470⟩,Z1215,(R u60 Z2240 60),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u93 Z644 93),Z4157,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u95 (R u93 Z1583 93) 95),(R u110 Z2475 110),Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3918,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z878 26),(R u37 Z1879 37),Z2680⟩,⟨⟨(R u71 Z331 71),Z3994,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u93 Z1067 93),(R u121 Z2100 121),Z2845⟩,⟨⟨Z505,Z4101,Z505,Z505⟩,(R u57 (R u26 Z1245 26) 57),Z2276,(R u121 Z3040 121)⟩,⟨(R u7 Z723 7),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2547,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z4013,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),Z2177,Z2889⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,(R (R Z1365 u28 28) u155 155),(R (R u110 Z2378 110) u126 126),Z3245⟩,⟨Z769,Z1723,Z2592,Z3661⟩⟩,⟨⟨⟨Z180,Z3956,Z180,Z180⟩,Z952,(R u101 (R u71 Z2000 71) 101),Z2772⟩,⟨⟨(R u26 Z443 26),Z4049,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1193,Z2224,(R u57 Z2926 57)⟩,⟨⟨Z588,(R Z4138 u126 126),Z588,Z588⟩,(R u95 (R u93 Z1487 93) 95),Z2414,Z3322⟩,⟨Z791,Z1755,Z2638,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z851 65),(R Z1841 u164 164),Z2660⟩,⟨⟨(R u7 Z306 7),Z3980,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1017,Z2059,Z2815⟩,⟨⟨Z481,Z4085,Z481,Z481⟩,Z1221,Z2250,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u30 Z664 30),(R Z4163 u126 126),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u95 Z1588 95),(R u57 Z2493 57),Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3922,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z882 26),(R u101 Z1890 101),Z2689⟩,⟨⟨(R u7 Z339 7),Z4000,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1087 30),Z2112,Z2857⟩,⟨⟨Z515,Z4105,Z515,Z515⟩,(R u121 Z1276 121),(R u110 (R u101 Z2307 101) 110),(R u57 Z3110 57)⟩,⟨(R u71 Z742 71),(R u95 Z1642 95),Z2560,Z3602⟩⟩,⟨⟨⟨Z155,Z3943,Z155,Z155⟩,Z924,(R u101 Z1937 101),Z2754⟩,⟨⟨Z387,Z4036,Z387,Z387⟩,(R u71 Z1161 71),(R Z2194 u171 171),Z2907⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,(R u95 Z1384 95),Z2383,Z3299⟩,⟨Z775,Z1728,Z2613,Z3668⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,Z964,Z2026,Z2783⟩,⟨⟨(R u26 Z450 26),Z4068,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1198,Z2228,(R u121 Z2930 121)⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,(R u30 (R u26 Z1513 26) 30),Z2427,Z3327⟩,⟨Z797,Z1761,Z2644,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,Z865,Z1858,(R u60 Z2664 60)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3986,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,(R u57 Z2070 57),Z2830⟩,⟨⟨(R Z491 u90 90),Z4090,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1225,Z2256,(R u57 Z3012 57)⟩,⟨(R u110 Z691 110),(R u95 (R u93 Z1592 93) 95),Z2511,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3927,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,(R u101 Z1896 101),(R Z2699 u124 124)⟩,⟨⟨(R u7 Z343 7),Z4005,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,Z2132,Z2863⟩,⟨⟨Z523,Z4109,Z523,Z523⟩,(R u30 (R u26 Z1294 26) 30),(R u110 Z2356 110),(R u30 Z3167 30)⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,Z935,Z1958,Z2762⟩,⟨⟨(R Z410 u137 137),Z4040,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u95 (R u71 Z1169 71) 95),Z2207,Z2911⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z4129 u126 126),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1425,Z2392,(R (R Z3312 u124 124) u126 126)⟩,⟨Z779,Z1735,(R Z2619 u179 179),Z3696⟩⟩,⟨⟨⟨Z189,Z3967,Z189,Z189⟩,Z970,Z2031,Z2795⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,Z1202,Z2232,(R u121 Z2936 121)⟩,⟨⟨Z598,Z4147,Z598,Z598⟩,(R u30 (R u26 Z1517 26) 30),Z2444,Z3353⟩,⟨Z801,Z1787,Z2648,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,Z1868,Z2674⟩,⟨⟨(R u71 Z322 71),Z3990,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1054 93),(R u57 Z2083 57),Z2837⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,Z1233,Z2264,(R u121 Z3036 121)⟩,⟨(R u7 Z710 7),(R u95 Z1598 95),(R u121 Z2525 121),Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z906,(R u101 (R Z1904 u69 69) 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z362 71),Z4009,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1124 u94 94),(R (R (R Z2142 u46 46) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,Z1355,(R u110 Z2368 110),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),Z2588,Z3641⟩⟩,⟨⟨⟨Z163,Z3952,Z163,Z163⟩,Z945,(R u37 (R u7 Z1974 7) 37),Z2767⟩,⟨⟨(R u65 Z424 65),Z4044,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u95 (R u71 Z1175 71) 95),Z2220,(R u57 Z2922 57)⟩,⟨⟨Z580,Z4133,Z580,Z580⟩,(R (R Z1442 u90 90) u124 124),Z2404,Z3318⟩,⟨Z785,Z1751,Z2629,Z3750⟩⟩,⟨⟨⟨Z285,Z3971,Z285,Z285⟩,Z977,Z2049,(R Z2803 u126 126)⟩,⟨⟨(R u26 Z459 26),(R Z4077 u126 126),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1209,Z2236,(R u121 Z2943 121)⟩,⟨⟨(R u93 Z631 93),Z4152,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u30 (R Z1524 u29 29) 30),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3384⟩,⟨Z811,Z1813,(R u60 Z2652 60),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1822,Z2657⟩,⟨⟨(R Z295 u69 69),Z3976,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z996 u28 28) u148 148),Z2055,Z2808⟩,⟨⟨Z473,Z4082,Z473,Z473⟩,Z1217,Z2241,Z2999⟩,⟨⟨(R Z647 u69 69),Z4158,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u95 Z1584 95),Z2486,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z879 26),(R u37 Z1880 37),Z2683⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3995,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u121 Z2102 121),Z2850⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,(R u57 Z1250 57),(R u37 Z2287 37),(R u121 Z3041 121)⟩,⟨(R (R Z728 u31 31) u143 143),(R u95 Z1637 95),Z2551,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z918,(R u110 (R u101 Z1933 101) 110),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z369 71),(R Z4015 u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1135 7),Z2188,Z2898⟩,⟨⟨Z547,Z4120,Z547,Z547⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R u110 Z2380 110) u126 126),(R u95 Z3257 95)⟩,⟨Z771,Z1724,Z2593,Z3663⟩⟩,⟨⟨⟨Z181,(R Z3958 u126 126),Z181,Z181⟩,Z954,Z2011,Z2776⟩,⟨⟨Z444,Z4065,Z444,Z444⟩,Z1194,Z2225,(R u57 Z2927 57)⟩,⟨⟨Z591,Z4139,Z591,Z591⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2415,Z3323⟩,⟨Z794,Z1758,Z2641,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z853 65),(R Z1842 u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z311 7),Z3982,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1018,Z2061,Z2821⟩,⟨⟨Z484,Z4086,Z484,Z484⟩,Z1222,Z2251,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R Z674 u46 46) u142 142),Z4164,(R (R Z674 u46 46) u142 142),(R (R Z674 u46 46) u142 142)⟩,(R u95 Z1589 95),(R u57 Z2497 57),Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R u101 Z1891 101),Z2692⟩,⟨⟨(R u7 Z340 7),Z4002,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1091 30),Z2117,Z2858⟩,⟨⟨Z519,Z4106,Z519,Z519⟩,(R u121 Z1277 121),(R u110 (R u101 Z2311 101) 110),(R u57 Z3111 57)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z1658 u94 94),(R (R Z2562 u58 58) u178 178),Z3603⟩⟩,⟨⟨⟨Z156,Z3945,Z156,Z156⟩,Z926,(R u101 Z1938 101),Z2755⟩,⟨⟨(R u1 Z389 1),Z4037,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u95 (R u71 Z1163 71) 95),(R Z2195 u171 171),Z2908⟩,⟨⟨Z557,Z4124,Z557,Z557⟩,(R u95 Z1386 95),Z2385,Z3300⟩,⟨Z776,Z1729,(R Z2615 u179 179),Z3670⟩⟩,⟨⟨⟨Z185,Z3963,Z185,Z185⟩,Z966,Z2028,Z2786⟩,⟨⟨(R u26 Z452 26),Z4069,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1199,(R u60 Z2229 60),(R u121 Z2932 121)⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,(R u30 Z1514 30),Z2432,Z3328⟩,⟨Z798,Z1763,Z2645,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z866 26),Z1865,(R u60 Z2665 60)⟩,⟨⟨(R u71 Z319 71),Z3987,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,(R u57 Z2074 57),Z2832⟩,⟨⟨Z493,Z4091,Z493,Z493⟩,Z1226,Z2258,(R u57 Z3013 57)⟩,⟨(R u110 Z693 110),(R u95 (R u93 Z1594 93) 95),(R u121 Z2516 121),Z3470⟩⟩,⟨⟨⟨Z87,Z3928,Z87,Z87⟩,Z897,(R u101 Z1898 101),Z2700⟩,⟨⟨(R u7 Z344 7),Z4006,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1115,(R (R (R Z2138 u46 46) u58 58) u170 170),Z2869⟩,⟨⟨Z525,Z4110,Z525,Z525⟩,(R u30 (R u26 Z1305 26) 30),(R u110 Z2359 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u37 (R u1 Z1677 1) 37),Z2573,Z3633⟩⟩,⟨⟨⟨Z160,Z3949,Z160,Z160⟩,Z938,(R u37 (R u7 Z1962 7) 37),Z2764⟩,⟨⟨(R u65 Z415 65),Z4041,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1171 71),Z2217,(R u57 Z2919 57)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4130,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1426,Z2394,(R (R Z3313 u124 124) u126 126)⟩,⟨Z780,Z1737,(R Z2620 u179 179),Z3701⟩⟩,⟨⟨⟨Z190,Z3968,Z190,Z190⟩,Z973,Z2033,Z2798⟩,⟨⟨(R u26 Z456 26),Z4073,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1203,(R u60 Z2233 60),(R u121 Z2937 121)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4148,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u30 (R u26 Z1518 26) 30),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3359⟩,⟨Z802,Z1788,(R u60 Z2649 60),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z873 26),Z1869,Z2676⟩,⟨⟨(R u71 Z327 71),Z3991,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,Z2086,Z2839⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,Z1235,Z2267,(R u121 Z3037 121)⟩,⟨(R u7 Z714 7),(R u95 Z1604 95),(R u121 Z2529 121),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3935 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z909,Z1905,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z364 71),Z4010,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1125,(R (R (R Z2143 u46 46) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z535,Z4115,Z535,Z535⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),(R u110 Z2370 110),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),Z2589,Z3644⟩⟩,⟨⟨⟨Z164,Z3953,Z164,Z164⟩,Z947,(R u101 (R u71 Z1988 71) 101),Z2768⟩,⟨⟨(R u65 Z427 65),Z4045,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1182,Z2221,(R u57 Z2923 57)⟩,⟨⟨Z581,Z4134,Z581,Z581⟩,(R (R Z1443 u90 90) u124 124),Z2408,Z3319⟩,⟨Z787,Z1752,Z2632,Z3752⟩⟩,⟨⟨⟨Z287,Z3972,Z287,Z287⟩,Z982,Z2050,(R Z2804 u126 126)⟩,⟨⟨(R u26 Z460 26),Z4078,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1210,(R u60 Z2237 60),(R u121 Z2944 121)⟩,⟨⟨Z632,Z4153,Z632,Z632⟩,(R u95 (R u93 Z1580 93) 95),(R u110 Z2463 110),Z3385⟩,⟨(R u1 Z814 1),Z1814,Z2653,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475346 ok2475346)
