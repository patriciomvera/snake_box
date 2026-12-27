import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2450098 : Store4 := (node (node (node (node (node (lf 155653) (lf 125906229436549) (lf 8560262142083443769480) (lf 17114783927)) (node (lf 5436088337) (lf 3288719399) (lf 123709622509769) (lf 3293455)) (node (lf 18143619768329) (lf 531458844581576742) (lf 1859683) (lf 3342703)) (node (lf 35736342749209) (lf 17114325167) (lf 1925227) (lf 138552827412566))) (node (node (lf 11074084997) (lf 127005875314855) (lf 15906513101) (lf 68726725247036)) (node (lf 12013707411) (lf 8781505959783715651750) (lf 68725987057755) (lf 3211559)) (node (lf 101715631349897) (lf 106115288719541) (lf 59930162274341) (lf 98967321215016)) (node (lf 10805780625) (lf 141300197744801) (lf 15906726117) (lf 139654889193596))) (node (node (lf 9740061028098951421956) (lf 97318121824421) (lf 123159329734856) (lf 141304358756543)) (node (lf 99516071190675) (lf 3557187619) (lf 53332690034775) (lf 3178821)) (node (lf 10805797005) (lf 104465551409306) (lf 4353927054535982596166) (lf 125356405981236)) (node (lf 3615787041520735256611) (lf 125907840344261) (lf 139654017630382) (lf 3615787041520735256611))) (node (node (lf 1187981) (lf 11745452195) (lf 6174687252) (lf 3195139)) (node (lf 87421443301523) (lf 33538661720085) (lf 1144037465621479582) (lf 3178845)) (node (lf 6375596059) (lf 69823216672815) (lf 57731273498665) (lf 123158187999296)) (node (lf 10773348921001831055364) (lf 44535120453701) (lf 1859763) (lf 10773348921001831055364)))) (node (node (node (lf 1204357) (lf 56627600613411) (lf 1794253) (lf 8523849851)) (node (lf 11879456905) (lf 4228243495) (lf 123159866687688) (lf 3211543)) (node (lf 17593863929864) (lf 105015777091751) (lf 7181492323) (lf 92369177608216)) (node (lf 53328528744465) (lf 9371810785588483047582) (lf 7449960547) (lf 1835104))) (node (node (lf 13221601413) (lf 819750800968704162) (lf 15906611405) (lf 17181941980)) (node (lf 14161240211) (lf 1369121227842846736) (lf 68725987057741) (lf 3178801)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 486445941139210276) (lf 117659019165736)) (node (lf 15100813457) (lf 869299194036617376) (lf 15906676941) (lf 15100813457))) (node (node (lf 92918464454789) (lf 6789194545579406164104) (lf 745555) (lf 1153061708313116862)) (node (lf 99516071190661) (lf 12282405043) (lf 69825498701855) (lf 3227975)) (node (lf 14832378005) (lf 11946770586) (lf 131407277777095) (lf 139650057355316)) (node (lf 11476983971) (lf 112163609419908) (lf 974899) (lf 11476983971))) (node (node (lf 253969) (lf 11879669901) (lf 47834326425623) (lf 3285391)) (node (lf 118208171548823) (lf 32988905898004) (lf 53332622934096) (lf 3244383)) (node (lf 3468267126628559306774) (lf 12953575607) (lf 7047258185) (lf 138551351017536)) (node (lf 125905424130211) (lf 57729796874249) (lf 1040503) (lf 125905424130211)))) (node (node (node (lf 1089541) (lf 30239724199971) (lf 5436448837) (lf 8523833435)) (node (lf 1204243) (lf 12819243183) (lf 14967087323) (lf 3326235)) (node (lf 88520954929289) (lf 105015642742935) (lf 15772459235) (lf 109961363914776)) (node (lf 10625756950164884619280) (lf 35738356162593) (lf 15772442795) (lf 1867876))) (node (node (lf 7231862348606289805445) (lf 1384489) (lf 1712209) (lf 69827243663423)) (node (lf 1677893651) (lf 106114751783081) (lf 15101305051) (lf 3244349)) (node (lf 7969822190145161560200) (lf 101716973658265) (lf 8707908163813707907236) (lf 1376296)) (node (lf 123708011454617) (lf 1153027619828400288) (lf 69826438324271) (lf 123708011454617))) (node (node (lf 92919001391241) (lf 8560118009301034123400) (lf 14698602707) (lf 141304358772929)) (node (lf 30238247673875) (lf 1499315) (lf 12913288357382577635358) (lf 3195211)) (node (lf 120957017735308) (lf 173731159212093) (lf 9076870068535266394278) (lf 123157516910646)) (node (lf 1351717) (lf 179226167279687) (lf 811091) (lf 1351717))) (node (node (lf 1433745) (lf 15906201741) (lf 531472590289027094) (lf 3178761)) (node (lf 118209782145171) (lf 101167217918116) (lf 141302345490653) (lf 3342687)) (node (lf 14966595743) (lf 106115691372719) (lf 128108608659657) (lf 126457259802696)) (node (lf 12148088997) (lf 468418346611146760) (lf 8523800679) (lf 12148088997)))) (node (node (node (lf 2483200005) (lf 100616656707747) (lf 7315497029) (lf 68726792364093)) (node (lf 3422740499) (lf 16040452267) (lf 14967070875) (lf 3178789)) (node (lf 119309428007063) (lf 9076653869361651925142) (lf 15772442787) (lf 126454038577176)) (node (lf 15100813471) (lf 35738289045536) (lf 68726792429645) (lf 138553901154406))) (node (node (lf 22541666230281) (lf 468400752277372964) (lf 1513254010118275088) (lf 572024230805094462)) (node (lf 3556974613) (lf 106114751733905) (lf 16980386013) (lf 3211583)) (node (lf 1269907) (lf 833265998702641304) (lf 1892455) (lf 105565196386356)) (node (lf 2617548835) (lf 4899512325) (lf 140203773452463) (lf 2617548835))) (node (node (lf 900803498022609028) (lf 1433771) (lf 6241804309) (lf 141304291655872)) (node (lf 47832447049751) (lf 1466515) (lf 140202833862815) (lf 3342667)) (node (lf 2214846487) (lf 35738356211743) (lf 9076870067985174806694) (lf 138550679928886)) (node (lf 29139809902597) (lf 14362935495) (lf 2023651) (lf 29139809902597))) (node (node (lf 2214731785) (lf 129754184630436) (lf 9076798002144061571222) (lf 3162383)) (node (lf 963870386419851410) (lf 1499191) (lf 8302034753247350751392) (lf 3244399)) (node (lf 12819095703) (lf 140200686117023) (lf 128108541542600) (lf 123159664394326)) (node (lf 125905424130181) (lf 128107668971721) (lf 7986798647) (lf 125905424130181))))) (node (node (node (node (lf 286725) (lf 8412526037914533249156) (lf 8560262142083443753096) (lf 16577781975)) (node (lf 5436219409) (lf 4228259887) (lf 123709622509721) (lf 3326223)) (node (lf 17593863946260) (lf 531458844581576726) (lf 6913040483) (lf 3252619)) (node (lf 53328528793625) (lf 17114325151) (lf 7449976939) (lf 139652339056726))) (node (node (lf 13221568645) (lf 100617059360931) (lf 14832738501) (lf 141304224653533)) (node (lf 14161191059) (lf 1450033) (lf 8389369947) (lf 3227943)) (node (lf 119309428072601) (lf 101717107974313) (lf 486445941139456068) (lf 100066832859176)) (node (lf 12953329817) (lf 141300197695665) (lf 16980484331) (lf 12953329817))) (node (node (lf 9740205143287027277828) (lf 101716168335525) (lf 123159329734800) (lf 1153061708850118878)) (node (lf 12147925139) (lf 3557187603) (lf 69825498701915) (lf 3195205)) (node (lf 14832378011) (lf 12752142506) (lf 4353927054535982596134) (lf 126455917625396)) (node (lf 11208532131) (lf 125907571875973) (lf 1007735) (lf 11208532131))) (node (node (lf 1155205) (lf 15772016811) (lf 5503483924) (lf 3227907)) (node (lf 100615582834835) (lf 32988906012708) (lf 1144036915530088606) (lf 3244381)) (node (lf 4228112407) (lf 69823216672799) (lf 7047274569) (lf 125357211287616)) (node (lf 10773348927598900822020) (lf 40136939708425) (lf 1728691) (lf 10773348927598900822020)))) (node (node (node (lf 1335429) (lf 30239724216359) (lf 1925325) (lf 8389615723)) (node (lf 11879587985) (lf 7449468967) (lf 123159866572952) (lf 3227927)) (node (lf 84122774184073) (lf 105015777091735) (lf 6913024035) (lf 98966247473176)) (node (lf 53330676293657) (lf 1581121) (lf 16040960235) (lf 138553498501216))) (node (node (lf 11074183301) (lf 1035923583082487970) (lf 14832738445) (lf 16980476124)) (node (lf 7748434236364146507923) (lf 1369129474381430800) (lf 8389369933) (lf 3211569)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 130307766132963) (lf 123156577386536)) (node (lf 15101075617) (lf 1153027620231119024) (lf 16980484301) (lf 15101075617))) (node (node (lf 92919001325701) (lf 8560118009301034123428) (lf 679955) (lf 1148553160883421374)) (node (lf 12147925125) (lf 1482931) (lf 69825364418591) (lf 3260743)) (node (lf 14832279693) (lf 104465551409306) (lf 131407277777063) (lf 105565330604086)) (node (lf 12013854883) (lf 125358017388676) (lf 1007715) (lf 12013854883))) (node (node (lf 385055) (lf 15906250923) (lf 52232641372183) (lf 3293443)) (node (lf 118209782161559) (lf 101716973740197) (lf 53332622934048) (lf 3277151)) (node (lf 10805829787) (lf 12953575599) (lf 7047258153) (lf 139650862661696)) (node (lf 12148056227) (lf 468418346611163204) (lf 974951) (lf 12148056227)))) (node (node (node (lf 1409359877) (lf 10846928735012546469922) (lf 6241787981) (lf 2072701)) (node (lf 1543675923) (lf 16040468655) (lf 14832853203) (lf 3178785)) (node (lf 101715631349911) (lf 135802505322663) (lf 15369789603) (lf 117657945423896)) (node (lf 10625756967207516225552) (lf 35738221944865) (lf 1071986469458690218) (lf 138553766936676))) (node (node (lf 1122313) (lf 26940786663461) (lf 53331750395977) (lf 69827243532351)) (node (lf 3556941843) (lf 12953460905) (lf 16980353243) (lf 3277117)) (node (lf 155037179559963) (lf 106115288604825) (lf 1044961022799544484) (lf 138549740404776)) (node (lf 123708011454609) (lf 1613893) (lf 69826438291503) (lf 123708011454609))) (node (node (lf 110511187435657) (lf 8560118009301034107016) (lf 14430134419) (lf 141304224555201)) (node (lf 30238650343447) (lf 12282388643) (lf 123710025195735) (lf 3244363)) (node (lf 120956615032972) (lf 173731159187508) (lf 8781695141208057757862) (lf 125356540198966)) (node (lf 29139809902627) (lf 179227241021511) (lf 811059) (lf 29139809902627))) (node (node (lf 1433759) (lf 11879620749) (lf 531476438915268630) (lf 3211529)) (node (lf 118209782210711) (lf 101167217918100) (lf 141302345474265) (lf 3178861)) (node (lf 10671579287) (lf 106115691372703) (lf 128108608659625) (lf 1638472)) (node (lf 11342749829) (lf 128106595147973) (lf 8523800663) (lf 11342749829)))) (node (node (node (lf 4630683653) (lf 127004935774371) (lf 7315628109) (lf 68727664902236)) (node (lf 3025491222364862709779) (lf 12819226791) (lf 999920078253867162) (lf 3195173)) (node (lf 88520954912905) (lf 9076626847213796245654) (lf 1053968771944571042) (lf 1245208)) (node (lf 106113677910169) (lf 35738154827808) (lf 1639370194860933196) (lf 139653412798566))) (node (node (lf 40133852274697) (lf 468396903785332744) (lf 1513262256791060496) (lf 572024230804963390)) (node (lf 3556941829) (lf 864788446912512144) (lf 16980353229) (lf 3277119)) (node (lf 1794203) (lf 864792845495894168) (lf 61029942616135) (lf 109963242962996)) (node (lf 6644080675) (lf 6778626117) (lf 139654017663206) (lf 6644080675))) (node (node (lf 900812294115631236) (lf 1400995) (lf 5570600981) (lf 141304157438144)) (node (lf 10256632915856673923090) (lf 1482805) (lf 140202699612375) (lf 3178833)) (node (lf 4228128799) (lf 69823350956087) (lf 1908841) (lf 139650191573046)) (node (lf 55528894308389) (lf 15436677319) (lf 2023635) (lf 55528894308389))) (node (node (lf 3288473609) (lf 129754184630412) (lf 9076770979996205891734) (lf 3211535)) (node (lf 1253401) (lf 34638307680279) (lf 9445746397716005191840) (lf 3260783)) (node (lf 14966579351) (lf 12819292335) (lf 128108541542568) (lf 125358687682646)) (node (lf 12148056197) (lf 7969930299079227113608) (lf 7986667575) (lf 12148056197))))) (node (node (node (node (lf 286739) (lf 1368103) (lf 876621) (lf 16577781943)) (node (lf 9731940489) (lf 7449485359) (lf 119311441666201) (lf 3195157)) (node (lf 13745371906056) (lf 531454995955236886) (lf 7181475939) (lf 3187075)) (node (lf 53330676293663) (lf 140200551833775) (lf 7315742819) (lf 125359358771296))) (node (node (lf 10000375941) (lf 127005875298467) (lf 15906480325) (lf 140754468831452)) (node (lf 10403111059) (lf 35737416622121) (lf 6510321741) (lf 3309863)) (node (lf 119309428007049) (lf 101717107974297) (lf 486445941139456036) (lf 105564391079976)) (node (lf 15100813465) (lf 141300197695649) (lf 139104127590605) (lf 15100813465))) (node (node (lf 9740205152083120300036) (lf 101716705222823) (lf 1728595) (lf 1153061708850118846)) (node (lf 10268876933) (lf 3691405347) (lf 69825498701911) (lf 3227973)) (node (lf 14832328853) (lf 12752142490) (lf 4353900032388126785574) (lf 1474612)) (node (lf 11476967587) (lf 125907840311429) (lf 974947) (lf 11476967587))) (node (node (lf 13758472325) (lf 15771984035) (lf 6174572564) (lf 3252619)) (node (lf 118207768879251) (lf 32988906012692) (lf 1843297) (lf 3277149)) (node (lf 6375596055) (lf 11732696719620923834398) (lf 7047274537) (lf 126456722931776)) (node (lf 11342749859) (lf 44535120453641) (lf 135255098540210) (lf 11342749859)))) (node (node (node (lf 1335443) (lf 56628003282983) (lf 1925339) (lf 8389615707)) (node (lf 14027202705) (lf 7449600047) (lf 1794139) (lf 3277079)) (node (lf 101715094462613) (lf 135802505339063) (lf 7181459491) (lf 100065759117336)) (node (lf 53330676293649) (lf 35738356260913) (lf 15906726059) (lf 139653010145376))) (node (node (lf 13221666949) (lf 1035927981128999074) (lf 15906480269) (lf 140754468831452)) (node (lf 1220629) (lf 11879702697) (lf 12839492374438441861196) (lf 3244337)) (node (lf 7969822186296669536392) (lf 106115288703145) (lf 1062977070778040516) (lf 125355600674856)) (node (lf 106113677861009) (lf 1153027620231119008) (lf 1957999) (lf 106113677861009))) (node (node (lf 110511187370117) (lf 8560081976655523119240) (lf 6107619411) (lf 141304359002337)) (node (lf 810731505810817156) (lf 12148170915) (lf 12913153249393756520478) (lf 3342663)) (node (lf 87971266199692) (lf 68723839311925) (lf 131407143297191) (lf 109963377180726)) (node (lf 15235113123) (lf 1630279) (lf 1007699) (lf 15235113123))) (node (node (lf 148437157003280) (lf 11476967565) (lf 531476438915366982) (lf 3326211)) (node (lf 100615985488019) (lf 101716973740181) (lf 53332622835744) (lf 3293535)) (node (lf 10805829783) (lf 12953575583) (lf 57731139051561) (lf 117661166649416)) (node (lf 15369281699) (lf 468414498119122952) (lf 974935) (lf 15369281699)))) (node (node (node (lf 2483101701) (lf 10847144907794660253730) (lf 7315529805) (lf 68727732019293)) (node (lf 3422724115) (lf 11745452199) (lf 14832853147) (lf 3244321)) (node (lf 119307817394327) (lf 7010591510958326464662) (lf 15772475619) (lf 123155503644696)) (node (lf 10805829785) (lf 35738289143856) (lf 1941613) (lf 139653278580836))) (node (node (lf 22541666164741) (lf 26940786647049) (lf 53331750395921) (lf 69826438225983)) (node (lf 29138736029701) (lf 11879653521) (lf 139103322218701) (lf 3309885)) (node (lf 10671579283) (lf 864792845495992488) (lf 1062975421309026468) (lf 139649252048936)) (node (lf 8265006124671624741008) (lf 5167980613) (lf 1648378493627318318) (lf 8265006124671624741008))) (node (node (lf 110512261177481) (lf 163834346455083) (lf 14698569875) (lf 141304291885280)) (node (lf 47832447000599) (lf 12282388627) (lf 140202833862875) (lf 3260747)) (node (lf 120957017686156) (lf 1564735) (lf 9076843046387410583718) (lf 126456051843126)) (node (lf 55528088969251) (lf 179227241136199) (lf 679987) (lf 55528088969251))) (node (node (lf 11678236816) (lf 15906152589) (lf 9076798002144061571270) (lf 3227913)) (node (lf 819742003801809042) (lf 99517749035156) (lf 141302345474257) (lf 3309933)) (node (lf 12819095707) (lf 140200686117047) (lf 128108608430249) (lf 138551887888456)) (node (lf 15369314469) (lf 119310502125705) (lf 8523800631) (lf 15369314469)))) (node (node (node (lf 4630814725) (lf 100617059377319) (lf 14027432133) (lf 68727664902204)) (node (lf 10134659219) (lf 16040452263) (lf 1810525) (lf 3227941)) (node (lf 101715094446217) (lf 9076653869361651826838) (lf 1876069) (lf 138548666662936)) (node (lf 123705863954585) (lf 141300197744825) (lf 1639378441399517260) (lf 2064508))) (node (node (lf 40134926016521) (lf 468400752277372936) (lf 123709085556881) (lf 572024230268092478)) (node (lf 10182836929063844724740) (lf 1466419) (lf 1135030266232520908) (lf 3309887)) (node (lf 10671579283) (lf 864792845361676440) (lf 61029808365639) (lf 117659824472116)) (node (lf 6644097059) (lf 6778560517) (lf 131407344877742) (lf 6644097059))) (node (node (lf 9731940485) (lf 15771984035) (lf 6241689621) (lf 3162371)) (node (lf 10256777031044749778962) (lf 33538661834789) (lf 140202699579551) (lf 3211601)) (node (lf 6375612447) (lf 69823350956079) (lf 7047274597) (lf 109964048269376)) (node (lf 55528088969221) (lf 15436792007) (lf 2023603) (lf 55528088969221))) (node (node (lf 5435957257) (lf 129753781928076) (lf 9076798002144061472918) (lf 3244303)) (node (lf 18143619768341) (lf 34638307581975) (lf 9445746397716005126304) (lf 3285391)) (node (lf 14966841503) (lf 12819292319) (lf 128108541313192) (lf 126458199326806)) (node (lf 15369412773) (lf 8560226109437932765320) (lf 17114783975) (lf 15369412773))))) (node (node (node (node (lf 141839281831940) (lf 30239321546787) (lf 181426532859980) (lf 16577650871)) (node (lf 10805715081) (lf 4228243499) (lf 123709622395033) (lf 3277077)) (node (lf 17593863946248) (lf 531458844581478422) (lf 6778806307) (lf 3219847)) (node (lf 35736342700049) (lf 140200551833759) (lf 7315742763) (lf 126458870415456))) (node (node (lf 11074117765) (lf 127005875364007) (lf 13758931085) (lf 17181941996)) (node (lf 14161207443) (lf 35737416572945) (lf 8389402717) (lf 3309867)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 468429893160960036) (lf 109962437656616)) (node (lf 12953329809) (lf 141300197630113) (lf 16980484325) (lf 12953329809))) (node (node (lf 84122371432581) (lf 97318121824393) (lf 712787) (lf 1153061708849987774)) (node (lf 12147957909) (lf 3691405331) (lf 53332690001951) (lf 3211591)) (node (lf 14832328845) (lf 12752076954) (lf 4353927054535982366758) (lf 138550545711156)) (node (lf 15235063971) (lf 125358017413317) (lf 974931) (lf 15235063971))) (node (node (lf 1679501) (lf 11879669925) (lf 1761367) (lf 3260675)) (node (lf 100615985504407) (lf 29140413874196) (lf 53332690051105) (lf 3211615)) (node (lf 6375858207) (lf 11732696719070564040734) (lf 57731273269289) (lf 1572928)) (node (lf 99517145063587) (lf 44535120437257) (lf 2023543) (lf 99517145063587)))) (node (node (node (lf 10872832132) (lf 56628540153895) (lf 15705260236) (lf 8523833451)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 6376104027) (lf 3326231)) (node (lf 119307280507029) (lf 105015642841255) (lf 15504023779) (lf 105563317338136)) (node (lf 10625612834976808763408) (lf 35738356260897) (lf 16040943787) (lf 126459138850916))) (node (node (lf 13221798021) (lf 1035927981531652258) (lf 8707854109071898083468) (lf 2089087)) (node (lf 29138736029715) (lf 12953460911) (lf 139103322218715) (lf 3195197)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 1062977070778040484) (lf 126455112319016)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 69826438324327) (lf 123705863905425))) (node (node (lf 110512261111941) (lf 8560118005452542083208) (lf 5839151123) (lf 141304359002305)) (node (lf 1237015) (lf 12148170899) (lf 12913288357932669026334) (lf 3162443)) (node (lf 120957017735316) (lf 173727132655668) (lf 9076870068535266394310) (lf 117659958689846)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 1007667) (lf 8338730055520019054755))) (node (node (lf 1302673) (lf 15906201765) (lf 531476438915366934) (lf 3350935)) (node (lf 118208171532435) (lf 101716973625493) (lf 53332488618016) (lf 3318163)) (node (lf 12819112095) (lf 17114341567) (lf 7047028777) (lf 123158724870216)) (node (lf 125906229436579) (lf 468418346611163144) (lf 974903) (lf 125906229436579)))) (node (node (node (lf 4630585349) (lf 10847144912193109426215) (lf 6241755205) (lf 68727732019261)) (node (lf 1812127763) (lf 12819226795) (lf 14967070931) (lf 3293473)) (node (lf 119307280507017) (lf 9076653869361651925158) (lf 15504007331) (lf 125354526933016)) (node (lf 12953329823) (lf 35738289143840) (lf 68726792478821) (lf 1884262))) (node (node (lf 40134925950981) (lf 216195324652584968) (lf 53331750363153) (lf 572024230805094494)) (node (lf 1677893637) (lf 12953460881) (lf 15101305037) (lf 3326269)) (node (lf 1302683) (lf 864792845495992472) (lf 1062977070777794724) (lf 100067638165556)) (node (lf 1335331) (lf 6778593349) (lf 140203773485287) (lf 1335331))) (node (node (lf 110512261243017) (lf 11745452195) (lf 119861130453138) (lf 141304291885248)) (node (lf 47832446984211) (lf 1466531) (lf 140202833862871) (lf 3293515)) (node (lf 2214846491) (lf 35738356211759) (lf 9076870068535266164902) (lf 1490998)) (node (lf 55528894275619) (lf 127008023060679) (lf 549504032302579762) (lf 55528894275619))) (node (node (lf 1187857) (lf 96768433094796) (lf 8191327264458147414166) (lf 3326217)) (node (lf 963857191877664914) (lf 101167217803412) (lf 141302345441441) (lf 3211631)) (node (lf 14966579355) (lf 140200686117039) (lf 128108474212521) (lf 139651399532616)) (node (lf 99517145063557) (lf 128106595147913) (lf 7986798679) (lf 99517145063557)))) (node (node (node (lf 10000343173) (lf 127005338443943) (lf 14832771277) (lf 68727664771132)) (node (lf 10403094675) (lf 16040583343) (lf 6510321755) (lf 3309861)) (node (lf 119309428007061) (lf 9076653868811560468630) (lf 55531981545509) (lf 139648178307096)) (node (lf 123708011454623) (lf 141300197744817) (lf 139104127639781) (lf 2080894))) (node (node (lf 40134926082057) (lf 468400752277356552) (lf 123709085524113) (lf 572022031244836926)) (node (lf 10268876947) (lf 3691421747) (lf 1826911) (lf 3350935)) (node (lf 14698111123) (lf 12819194011) (lf 61029808136231) (lf 123157382692916)) (node (lf 3422904355) (lf 11953940561512800755716) (lf 139654017663150) (lf 3422904355))) (node (node (lf 9731940485) (lf 1925291) (lf 6174687300) (lf 3187075)) (node (lf 10256777044239291965458) (lf 33538661834773) (lf 1008928926708973726) (lf 3342673)) (node (lf 2080595991) (lf 69823350956063) (lf 57731273498697) (lf 117660629778496)) (node (lf 55528894275589) (lf 1646665) (lf 1859795) (lf 55528894275589))) (node (node (lf 3288604689) (lf 129754184581260) (lf 9076798001593970114710) (lf 3260687)) (node (lf 13745439023113) (lf 279253416822489110) (lf 9445746396616225063072) (lf 3309935)) (node (lf 1318945) (lf 17114325175) (lf 128108407095464) (lf 1753174)) (node (lf 15369281669) (lf 8560262138234951729288) (lf 17114783959) (lf 15369281669))))))
set_option maxRecDepth 524288 in
private def p2450098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20740a6802d015a14d4464846108ca173430d85210f2124ee49f893b1283184c16d81a7056e01844a08942927f0db430981a7056e24fa4a3c5710a5925163b381a3128e25144a482af129d2276056889c929f01d44a6c137068e096c134894b91ae05324a4c7670c26068c4a3894510891aee1b286bb00d919fe37e867e928f0db44a2c61303460adc02980611287023c20f84bd092a052c0a64941834e015419c83a8927f01840a5814d092a24d43d7493d83a2232249dc613029624c64988143032e01d412c834682971274056814b119211840e885cd04fe24e62ca861a926f07443dc46d38bd21b4a422c931017e0514062800f103a2112498c92d126224d621484bc92670afc3e34931925a12f4215814d125f212c13d492d892a24a40a6892b80c62072494c4950689249e2f685ef0e9d249615f8300924701840a6492180c2023a48fc36f075d247615f87c292370dbc12f87ad068e0abc15b883892331c6c48bc0b908c12456287852e9227076c173491180c607cc13e490f80c6051c40e8348921b02e4232445b8ba2116c293453183ea143c298490b86320c5c07388229213087418b44938926124423a48998bd22262483c37306e201d23f8c5ef0ea91f363e6856f0ac61cba3e6c7cd0e4d0e1e15c87f0870b0e141c38074920b187c481c5cd08bd24062238470881b103425e421f843e16e42a848ff806608da43ac04f10e923f62e482e491f7182430f48f983ca096c13b48f784b6073a47ac84f05c9130622684c108d923ce304863a91e301840d0815491df1c1432e80068d8b1c0c36248ed81aa0412475c0d1020919d6381867491d3053c0a68493085612f23f9c3270fe5239e23d847d08a21382472c2b30755046e043801f02360162463c8c705c9238e19682f691c30d343b546d98db2101a46fc2bf0609237621b83ee8feb0c6c18c829b0fe9236e16582f487eb11e41fa847e91b302e408448d7818a235605f800e87ff015c1ff48d38a12142c3d948d1894e1182467c5cd08c1233606980d10cc9232e0ed87b891570edc45548c985ce231e2ea8460918b03542fd830291870f3c2a248c1856e22fe15780748cf719ec03648bd80ce09f245dc5ab111522e61108316916f111c23048b583fa0bd2459c4270a6922c6078831a8da717bc3ad46cf8da6101a2cec4070b3a1b3a457c1d1114122b6223845e9157140c29148a981d611ea453c4e70205229610282389147062c08148a18a4e1744231489f876e119244ec3b308c9226e01f8108913317ac3cd489781d60cac18c489583a20b9a449c0ad02a9224605c8462911f02e4173488d8222092236ac219062d19a620386690da9222e033827e911300fc0824887878614ca442c0cf0205109612f827c835f07e4127852f0a66109401183c8833b06740d748838a1e180c1eb85710aa91f1e2fc87c6910317cc304882c90ff1584107823890fb02e4174487b85a20da41a24879865e1f3a43bc06d06ce1aee33f86fd0d7521d60fc824e90e7022c03a487183fe07b4007486f89a621b6228847490d7039c03a486982fe0e5a149c08b052601d232fc65f0d9e101a433c5030a492196383866090c70f742ba83d890c3182430e485f8b1616fc14f885d85320d0a42dc07b00f20e6242cc1770932138242bc44708dd21561f6807d07d5214e0ca80748c7f0b942ea84628c7b18fc2e1863c90a317242e7863a9067121c419484f8b9e187a426c83100ea210612c88409097096441c48498c9e189a423c3d708fd211612d834090871b44203484186f60d0a41fc1f10f9d1ec61c087b0907b193441dc4d70bfe191a41cc13700e920de2538464906b096c1a44833834a04a2418c2d1105f04dc1be834486db0dac1b6482d898a18ea40cc345069205bc40c482b855a01d2414c37f0631206e1a383430272206a413c21d06f60c521bcc37706f201d2412c3690631208e10e807490430d3438e481f86aa0d1240ec2d910370b5c0074819852e01d240bc1e9049d2056287852c902707ac17a481183fa203e2d3852e8c4b165424e8624901b18041c383189017088412748098d1a1b2e37e86ca900f0f5c301847a900b173430f48038a9a192a400c21905a60c6a3ffc3750c0219123fec5030aba149a1b6c36d00e91fce10e87f306e21fee2ee831c8ff3086416983148fef0a443fac16f00e91fce1b883148fe30ac403a47ef83ce0bc23f6c36f06891fae16682f08fd3111c23147e78bfe11e23f2c3d70aa91f8e16787e181820bca3efc2b30ecd1f762d386268fb7178429947d980da101c33d87070da11f5e0b980a501e91f562ca86268fa7083c2a147d1896e12c420747cf85960bc20d7c1af00e91f362b287708f9701b402286790e0a19c23e4c13706891a0e2fc85430ba60c12337c6cd045f01b4337868283670724117419f833e06cc03a47c7841e0c023e2c1d105c51ea62fc87a88f87076c17147c1888e175a3dfc18b072d1ef606382f28de7018413f459d8cbe1bcc2ce4665800e01b433087070cf5198e00386650cc51eee15f82e48f730afc17347b788c202b417a47b587761ece00384070cc61c0c36947b1870601d2154c06d055219e438286a88f5f0cfc13d41998352066403a47ad83560eba3d5c3b708bd1ea610785430ba60c023d3c0d508e11e9606c84c706b21e8e23785d50605) (ReplayFast.packedGroup 6 0x2cc05d87b2936b0edc29349b3893e129436c495b83a607644ad49b1886e10cc4d4482d8be620b24d7c66b0d860f4a4d6c5f9041e15842818544935715b41db88a09353130c26487d8934f00e40c48108934b042408180391199026e22580d10135268e2258460934301b437f85b4933f0b34007499d859e030c1794999841626624cdc8c50d7e0d5425f86469333081c4664997877211924cac5fd0b6e153a4c9c7850ad61caa4c8c06104ed263e30488f3072e0e5430f815d091e133403f86f1845e1bc24c6c5b70a2a164a415c2b51055262e168825b03ca08640e785d906360c5c073837b00ea014415a824893130da4194898707520abc46080e71309261e1598333075126161688315063218141a1898384b608aa49cc2d91272103a4c0c33f073e09ea4bfc3fb08f2180c1ed497d827621ea4bdc2c10586198a4bcc13706fa0d1a4b3c2d106fe0d0a421c049011d1c1e15782b70e051c162ee83448e070db403a8137068d1bbe24a86ef0dfb0b5c1a446fb857e0c0a377c00f027e0b641a445538aa617642ab413f827e003a376c8ef0cc61a64367859903c11afe2fd8966805b00b41e4466d8d7e19b235bc6bf0d6d1a4635f86908d1f1afc34746778d7e19da203c6ef080d01b6377806c800f1bbc00346978dde1a5a36bc6ef0dd9199e37e86668d931bf437d46a38e061a8a34ec7030d391a2e381868a8d871c0c36446af8e0e210a330c7070cc11a1638386c28d031c1c357467d8e0e1a1233cc7050cf1101e36b840680db1a0403646798cf201b2335c67d00d9001e33580068ccf199c003466d8cda001a485c32b12151e962fd87a4843f17f410f45318ae614c24bbc5a30849219e2ae886690830b44420482785a2209a409c2cd102506ce14a81b292eb140c2a149738c060f5c2a74967888e035423743ff87ae0ffa4a4c68d0cff19fc0364865800e219434448fd85860b040ec86629097112c2eb4341817223f2070c84b01c21d9c07c82db06d20d02330c661000d212e070876701f20b6c4a483a90672212c4b381f303ca09b40078139068d25c6024824892a718244b6494992a60db2070c767129203824b7c20f047524de2b5879081c324dc07c80e092db129c30d496b876e14a249bc0f90ece0db449b87568fef129c464408b81161fda4b4c4a70c3d258628981ce92af174c292434185a224f4425896700ce09b4207813b0681212e4b089571095254e030895312cf05540a88965805604e4066465d803a001c0f0865d0e0a1a62401c803063d213616881a11099258e29289598ba60b9a070c0e112ae2562425c84b02aa054413b813b02721634066840f003e1084047496184f209fc12d806312bf003c40e895d82720d124acc95902a9256e059866492b302fc062892f801e207440dc25b068503860708959125e018c136881a925f24bc0a8495980c223c413d80bf018a13d24abc06304e2206a425c151109609da070c27f00c209fc13c888b00c6096412d825f103a01d4007840f026e02fc07084550155255612e81ce8def16a42d0840e89f312fc31d443f887e13e2368c4070b6a1b4438386f6926f01844788953015a24da4a9c151067e09da4a8c60701e60c624a7c429085609ea4a4c3290fa30da41d441498ad61d8a07cc0f902921d9c1b4893d0fa125161be8074927b0b4449cc25f068524c6304861a829303e43b3814912430adc48dc2d1109905263b3814901f1243e05c82e4917f02e447a48458172040a38fc0b91191080e0ed87908293184c1b482d1125212f4214849d05b6222c0e8814907520c9c10180ad1191080e0a484bd085610a413d888b038a107c49888bf08ee080a27ac25b001d11de13f80211241052e05c87ba81f3052c07c884508ee127427a871101721c7c3e8825f121e24f413b44f58e3e1f444a789490ca2246a23bc14b108a127438780b90fa2232412f846103a2243c2e6893904f9052e07c87730ece211423b81a308fa052c0d1894909ea25124a7c7d104be243c13d44f589ea0db24a4c49d0b2a186c2e6860908be0edc3e885a10f29250e22d845e8293069c0a489308d271a4c036493f89d20f8423648458ece1274422893f056e0abc03a8197128524b628786030ab121163b388450c26052c16d893f1262069c03083a9125a053419c84bd027223e4214888b03e6003a422c8450ecd24ee10381c0908b184c0a581a3127e21144968061097a053420f81391242011c214800f04b609ea48fc06d031e1a4e33c87050d2522fe0a6827f027221c227ac0610f5e053207cc767117e03e427a871f856e0abc03a836d026e0d1c12f87d089eb06ac16d84f506720ec41d4865103560db4030871e906724e413d471f893a052c0a6833f0f5e09dc2ca81d10c36232430480b90e3d13d60d584f506da1f4412f83470686051c40e81f304ed13d621f8055124111f6328891e81f303e423bc2af056e0db40d1894e81f3068c49d87ad09ea0ea419980f887f711dc2ed847c81f3052c24387d104be0d1c1a18147026e04e440e8277004221c4017883307f6100c07c83d70af5251624e879f0fa2182412f861b068e16540a3827a8d371c1c34d49418c060f5c23e493b86da068c21f8053124122fe3b38945127e25044a48197117e24ea4a4c93f1282127449d82af128701d409b8347068a099c13582690bc2)) (q (ReplayFast.packedGroup 6 0x10ba0bec17d092e1382544ca8908e1110e2bb83c315fa110c29b4a798442181453c4af38b4e09fa4b8c36905a20c5a4a8c1f312e11f9630380f68bb315d4302822107ae17642aa82b9056225422ecc2210aea17643f248758aee21d22ecc5e10bb208842ba8af294f315cc53c4b158b3e189a4a8c5e10497241c4a8807480b3092c02c824e96270b4410e837b062d2c462f18474961f114c078847e961b10dc0c684ee961704e40a948c38abe140c4614b09886e0fc2583c4c5105a17342364179863605e418b4b058c1218da581c3b107560ddc5694b0188ae179257fc2b5009207cc12946d585a61b5257ec04f07860ff207bc0a501ed2bce18b825100aa241a0b9c2d106d20c6418b821d15e60ae403a817310f52bee2f8835d0b6618e2406c0ed10192be602781f904a5110e210844283cf079c0fb800e8fdf0b343f74af7893a18a257ac6db08712bce56983a895e30ea41508ad295df0da41d54aed8bea283c33d8aeb899218ea07bc17301ed135626a864695d30b4c112831a803f04ac00f812e9163002c115424b84960224127487385aa22c20f4c1f903d2003a3fdc2cb06890c563fd831482d705ac43945578c0615d41eb855695cf11142e684f909350a5e14b829b039d2b962d38848944f17fc51348b3885a22ca3f5c1ef0fd51f86167832f0fc12b8e467861a95c3182c2cb861c94871414521431d86660ae4158890700ea039c18e4adf8bfa2b7a435c60510d525661d980ad12b2149a56fc5b906ee191256ec885063d202e195880a90ef01ec43b416d826205b40964adb850613bc275808302ce19aa56cc2850502150a56bc31b0bc61f9a3e1c5d30f852b560eb866295a7069c0cb80749557143c441829d12e50a4e1ba8601075a0eac555829295a301f403c84ec948b29142364acf879e11b2566c2bf05c52016253880511a12b2e15f88c495930624083417b8416081c33240f582f603d2563c1d10a652b1625384ea9587298c33d4ac18baa11c255fc59703aa1eca55ec105157702c405b8660947f28fc0834ab994c60c1255bc35b0bea2492558c2bf15620e5255ac61f0c3a106c559c4a10d9d2ac6180823305c52abe1ca839b14ee0d5c0c687d8955b0a9c0c6839a955705c43234a99834e065c4838a98953f2a7c2914aa992f6175a553c0b911a12a9600f802b049d2a8e10285469543024c06d4a9f8b96186a54ec2d30c0a089418f4a9b83a20bd254cc8c107552a5e21183ca952b0fec23d88e70bc605f44a84a7f94fe14b2546c60f15192a4e223846c952321441804a8f8132036a546c6110fb12816502867a951700cc1518248951317442a04a878a2a1792542c0d5118a175423749bf83b626fa541c3cd08e52a062ea85c7133126de24f84a5136d29fe01783c894fb062c1cc4a7b834e0ae41d849e793ce0d4253cc50f0aa929de1ac8a75830a0e5a539c0ad02fe04c2538c6610d8e0f42537c1df05cd24be4ae892e90370b5c40d495d85b22572536c5f5057e0d6c181482585a22092535c6c30d9d19be2a18541041a19bc1e84a698b9e18e2435c329120e0c5c18c822710d5299e1698a6585aa003a531c2c5058e1982530c20f0479297e3048a5d86b617d431d4a5b8be6131431b429d853a08a252cc5d108bd295e251861e94ab030c17a4a53894e111c2f984c511a211bc07e84ea94a325ec4e0839488ab115416785e4949f1e443b9879703fa28aa0b2c15902ca13aa526c0350209292e1458285047129260f1823a948f14242eb4a458ba21512521c6cf0a0e198a520c4a711f528fe17e823c947b0a941ae83949477181428b82250aa122861de81dd11411bd60e986608b37166c20386f494730bd44cfc2cf133d28de03f8108946b112422f4a33854e061c1cd427380c20c8448382729463060c069810684e70bdc13983a8945f0c8416489b8945b03fc11d4a0d8a0e2832515c50f0ae214ba514c355072d289e22885e4908f180c423450d8a1a175a512c6a90555266618089990605288e0c3866a9443144c29a4a1f80c600c250ec60114370b241908375062d28662d5840e8b4b16942074a178bda215a50ac5ab1427168c2074a118bde1cda507c36306c219ea506c1d50a49282e164832105e128260b18102940f0b0416181d90cc62702502c68106a527564ea84610dcb278c3724a038472005411e4a01818627fe065800e93fb0a1431c49fb807e08ea4fcc49f09d527de285854493eb0b2419082f293e70bd417b82c9067527c63cf89ef8c9a1e224f6c413082211924f5c5a70f2127a601a810893cf001c35a47e9877e1fa24f2c41908c9278e230841708c51b9633486e509591b864ea86790cfe1b8437584cd088e1fa423084170959194e32987888b7f180c2b885be93c31d9c4efc64f0f3d27763ca89db8b4e18aa373c6610dce13324ecc2a7030e0e624ebc18102ca040a4eac449091e11824e9c4c501bd2196223844b10ca037a4e8c6790cf61b04330844b08c2118c20b83be939f056c0ae863a83271a4c0c949cd819607ec17b49cb886213b24e4c449093e11824e3c31b073a0c7a4a3c3c1128d27161d883ad06e623024e1c4c901bd27061ae835f0cd526fe28185610a49197e21c865f0db526f62c585bc93770c5c18d8179013a03da4dcc1fd05e116fe1eb850f1106153c14e85bf0452162c0e1852e936f) (q (ReplayFast.packedGroup 6 0x51653d836d11c904065898074801704743e1857f06d623dc28b825b02ea051416b834306aa002c39887570ece1d140f5827704fa073c151808b0852081408083068017096c0ba811d11ee002c41a8b53126e1cc2183c71b018e055208ec95902390aee2d787d8852302e438b411d82ea096c148897916b6259c0a2840b0112184c005883516a616ec08e82bb03d609dc13e82a30b2a10a421086570ece1e443cb879f0be218244b68789060e05fc1cc42bb8576165413d82a316a21d9a15dc7310f221e5c4df8744823b0da408e4291828a102c005883504b605d45a982d705221c1c5a288f904ee253c0e881eb0b7604741b681a702aa02b43ab873105761ee43a042bb91961d1208ec25b02ea1c1c13b81eb0386051413d8421129e002c0068af105421c0c569808f02aa04740664291828a096c0ba829110360aec045830903ca2d6c13e81370f4d0c261488730857723e4398429185760a4440d42bb8112096c0ba827703a207ac3b38b010e890a461188145001620d412d817516a60a8c0458291057609f421481550f221e5c3ab80c7040621fa15dc2a3001620d412d817516a607442714291801620d412d817516a60a8c1aa8231169e1d9c3cb87570e36083c0804145801620d412d817516a6103c40d8519028a09f413d859303a20a8c14882bb061217044b384e38f2e1d5c43f87908613051412d86fd026e15fc5a542bb84b61bf409b817516b61cc20a2c833001620d4207859502ea096c37e813716b614645a982d70e62051449b82bb03d609dc0e782a311490aee005883504b605d45a987450f862d520a2c00b106a206c12d817503a209dc04582d7081e146437e813716b60e2c15d808d039e2d4c10180890b2a0d5430984e312ce0c243cf865705ee18242f481450f8a1e2427c84fc89c70b5c12d8175001620d420785190dfa04dc5ad81d1039e081440d827705462d4c10187910e620d543ab82f5018e1c6c2b58100860f13f427f84bf09c623cc240879b0abe1dda080c39905fe040411e42ff860e172417f47c58c261394253840d02aa02b457142bb84ee073c14782ba8f870dac044800b106a096c0ba8b530f8a2d5c0e881db0ec60d344ac87c296af02242bf883316030d34566875690670dac3b347c586d623dc2bf817501121c9439182bf069a096c16b834306aa1f143e1c27705460e522bfc8f70112096c16b857f10662d7412d800b106a05d45a987911066096c16b8517044a073c005883502ea2d4c0e8896706d602243b3879f069a182449b87c305d2149c22e861e94770d34520483384b60b5c28b8225039e07ac3a2457f85ae096c4b388f7001620d40ba8b5304f620cc2bf885f147520ce12d82d70a2e08940ba827b0c0a259c41983d710be1562419c2d70a2e18140058835001a2c02086c605044a2a74086831686d70dac1b4881a86d70dac12d870702ea09dc0f581d116ad0dae16b825b02ea02243838b6706d602b40aa849d10652d9e5a286090f3d2d96070873e86d72b4c1b5881a9697096c0ba827b001620d4207881b131a2d2a3d3c42902a110be22387a6838f174c2e28300836f02cc3304089801620d40448a150f3902265b3879d04b605d413d870704fa07940f581c703a2002c41a8b5305ae06dc1a1835501160a443988745057624dc044808d16ca259c3cf85e9085e103c2c085930b5a18e42e785cb0c220b9c2928527017602cc20c87b296cb1d143ab83350bde1ee405680b916ca1c6a5b3c00b106a096c0ba8b530f212d9609380cf0df52d8e32c862692b30d5440d442f897610bc4ac815496c3024c0bd4b5196a21d125afc34d0e9505d60ba881a91ef086c47b4b5d85461c1c392834d06860d541ca4b5b905623e25acc1d10a49080e39882030e892d5e3a287b90ead2d563c888670f2d21861a6886096a707b437b827c84eb09d41cc4b51869a0e5213ac18b072a2084385417584b6002c41a82d700ce0184207836d0f62146437e817512360e2414b829f04ea164a5a5c29116952d3e3988791169b15843cb4b4b8e0e0e225a4c627085218a246ec03d11b91036205840c968f0b2c17948358276207441a4b3d816e22824cfc0b1134526764ce8b3d133e2cce17980cb16652d161b7834296870dac1a34b41897218a259fc44508c1267e4ce8b3d03f6267a59ec2f705e20b344ff4b3b8276054259cc06304fd2cde31d828d0c6d2cd635b834e9667030c598c1eb001d2cbe12c8276965b04ec1a24b2b8b1a0d0a594c79506b61d4a593c03f020d1a4e0ec81d30cc506463498190964b07ac591c1fb001d2c8642887c691ef0b5c28b81e511ed2c7e15f85f9041e0c12583c38d10fd126e09d849a8a5b177c2964ac980722b2201dc03b11b9026e058809a95cf0afc4474aab8b8e2b9a544c5f3160d1e8e2fd87a2950b17ec542498b8bee2a22221c1f90885176619385d882e70c9c0b948758656262a0d7c875035d295e2b88aaa92a3183452b409b858e026a455c2b512a1157e2af88aa95f315dc57c48a98c0e22a252ac2cf14a9251e287894690e7181c4394b0f8c0e2c3a2d2c59f0b49265628a8994963b05540a78063163704e400749dd869a27743d04ac3807200d45614b19893a117a58bc5030abe26d257ec25f0691125e253834d117d099e2d1862c8287017c017802104ce09bc1a2808f0286) (ReplayFast.packedGroup 6 0x246c0d482b500c2054409d8139001e07cc4218977023710f4207404f89fe179c2f585ef009e046c0b98754849f193c149411b809e17bc2f684ff01f6046c3bc875104420c9c43985d90ede01645c6411b809e17bc27f85c70bce2d5408d8aa70eb1046e2f384ff16ca013c5aa836f0c9e2b7c49385e70c8e13741c380f380ea069c1d7404f8bde17ac5b284ff0b92013c3c380b905ca1d443b0834d0f160dfc04ec2d112ba23dc1a2893d0139013e1a085ef0bd62d9427f804f0eca1d545c0849701120dfc168893d12ba0d1404ec00f123604ec0f982b51176103a027c5ef09fe013c5af8221017217bc5af8b650b8e179c5c880b9049d013e2f78b6509fe03ec16d85c716ea013c0798337017223dc3d8809d0e9a046c2b98b5d0ea5046e3a68061056a2bfc00782d902720d2412f81cf13b62c2c0a88753023615a41db88af04a502763d88061056a23dc2ba83d700aa265457f8253039e027400740f3809e0dfc5b2404f8bde13fc07d82db0b8e03cc19b88f712ba003c03181f312ee073c4ed804f0ea62d743a6426f8976103a079cb6501f613fc5ba80f309fe171c137875d16ba25cc3b1426f817213fc1108b650bce093e0c58adc81e713fc1108b650bce15d41eb85570aaa16e42f08517063e03c4079800f00ea012415a80b909fe172444a824c813b114c16c8b0b02720d2404e826f108e1904316404f83e615d40278aff04a6093c1478075026e0d1c135862a973f167c29a4b9d8bd617b43be4b9b95a605525c1c5c30b920b8c5c1861c96ab08845aa4b758bda17ac5ba4b9386fe0b4418f4add86fe0b4456e4b758bce249c3be822106fe0b441a280f7063d2d9627f85e70da622641108b550bd21dac3c6818b16ca2dd43ca4b8f819e06ba5bac0b909fe17a444c86d30442171c2e482e711b22d7448d81d100661ddc15a857504992d9627f889912e715cc5c747ff88a6179227fc5e909fe1ffc39a85ed0bde1ca4391837512e6194441d49738ffe1cac5ce87ff09fe17a439a85ef0e4617ac39787330c9e2b1c2f687290bce0dd4490c64709b62d2420747ff89fe1ffc1b784ff12e61ffc32885e70c8e13640d588c1075d1ffe4b987ff09fe1b4c1c581ab124203824b9c97301722e7c5c9497389fe1ffc4b980b90bde0e2c16d8b9b0ea21dbc44d887b02fe2d924b9c4ff0ffe2dd41c585ef0bda17ac16d8b9f0f0e1de43a8850f0ae225cc2dc8ad310f62d9609b88c116c92e7e3ff8b9d81722e6e2e388d096eb02e42f485c711a21e323ffcb9d16ea2e7405c87ff12261e4a3ffcb9d173613fc32780b90bde17b42e385e712261dec3a983750ffe191c2db84db122e127450c862c973b2e6c27f8ae50f392e6e05c85e90f422e6c4898794973717a427f838b13c21f725ccc43909d12e5e1688756958f16dc3ff44ff8b9213fc5cb8724908b19345ca44ff89fe211407d82db067a2e6405c8ac70eba17bc3a585e71112033c414c2d110512b1e2f6875f0902179c26b85eb0eca0f5c23a85df0172244c5638762973317245cbcb97069a243a5cbc4ff108a17b43bf88850bde1d5c5cac37f10752216326879c89ff21142e484ff0ec202e4442878b069a0b92442c0b90e5622145c9c9130f0922162f781e90ea113fe2e384ff0e4a02e44428b9191a21da2442c0b91722244c3b144ff8bde211407d82db067a179c0c584ff0e4602e41688885105113fe5c9818b068217bc42280fb05b60cf45af80b909fd2e4e0c58b9117252dd62f58b750f1d2e4e42285ef01f60b6c19e80b912261d4c27fc37f108213fa5c8c5c713b6127448b41e993b60dfc25d84b303d12b1e2b88ac693bb15bc3b9484581f60b6c19e85e90b921dac39a88450172277447082e493bb13942f480b90b92244c1728b8b13b9211607d8845091617a444c80b912261e542b88b8f8a1e2b1a422c5e90ed61e340c588450eee00fc46c48458bd21dac3c6818b0bda1e0c44c86d30bce0f5c54a80cf10890a4e14987fe971b171c5ae8784971712e43c64b8982c6041a5c1c1d117052e1e1028355062903d607a8474970b13bc24784d0970716542974b818f320d343b247ab8b8e129c3d54b5f96be1d62509c4b314252dfe42c847896fb00ac0aa48e191c21e825bdc929081d07a649e840e835f02e445140598ae6143c0f481af00b10e861d283a10631244e2e4891296f312c45bbc45109352dd60ed85c9111d22ce01488b307912dce4f5879c96e319643164b6f8b4e1dea209c4eb082613b25b6c68b01bd2dae4f5862a96d3114c4124b6785a20c6a563c5c70b9202e444882e707662b1a5aec3b71121225e30382d1112d2d6e10280cf06292d5e33686cc930b068c4c341f783ee26125aac32712e12d4e15980e08ccb06e43324b5180c6054a3f2c3170fca0c525a7c3291697068c1d44b01898a215a578cabb0dc12a0605982e494f71a4c367498581920bda114c1c9045125e6067847291fb23f443e495985921f1247cc4b90c59238e24e862a914b076c38f483f808619d4335483592f60b8a419c1fd11b5209609c895d061602aa3e2c32505e51f0e10782fe8f4f0b2c19287bc8e0f07cc59c470383e2238a37ec661141e2a022ddc4690a8913fe08180cf1309138e1948607081703ac412430983b608ea183c323107d0b5e049830484b70b1c0688304839f12ec0bac4b3081d)))) (q (q (ReplayFast.packedGroup 6 0x97c32c85a300e2164a2e4c59f16c5171e1688b688b87061427545b9891203ac168860503d20c6c18c8127044e08941be8075008e0214205800e83d304540f4452d85a21814005891b11ae01840d088f1029a12cc25d813908ae2a1c20744dd808e01d220ec2d101c604e4055821f11d1102e09c814c86d706841b543c784de20bc03a436b808e0174149c155006212ec1e3426f8c0a089c133c37b063d087e09181e983421fd20a1c45301e202ac42c8b0e813b0b5422980f116fe02aa017c021005e0ff2038c85f0c4d012604e8b9d0bd617bc3aa80490e3203ac44c85e700e20cac4144071813a17ac5ce85ef0eaa012438c80eb1132179c5c9811d123601c4115409d8bde1d5c04e8b650bce050c110829309ae2e34075832b09062b5a0a1c09d02862d942f680490bce1c2439480eb09ae120c2dc409d8bde07a42f38b65124e012438681430e460dac10f8751013a22bc3ac421f8bde2d940f480490e1a050c39182670ae6143c10f819b06de261a133c5ef03d209bc1338752880304e4055426f8bde07a404e87510bce2d9449380490e1a050c391836b0e9a1eac3ac42678bde07a404e8b5f02861c8c3ac850f0ae62e0a0f4c293013a2d9402484010442099c1ba8327062a03ac0f4426788020a4c13780eb04ce2d52137c09d0092125c04e804904de1c72200c293013a050c02485e70e121ccc39584010e4a0ca42054401869a2082149cb6506fe01242f682930e25027604e85ef0ead0dae24283d700ae15d41ff89950802107420784db10d9099e1bf8b64813b2d941bf809d06d603ac54e82d1127a25741a2800f0276246c062826686d702745b2837f052717b40a1872904420cac5b285e716aa1b5407180e7001e22ac40b409d96ca0dfc0248143013a1c220cec4af081d050e0ce85ef052613743ac814307162d941b7836b0346257400780c500c603e40aa44dd8526050c21dc1a313110a4e02481430bde1c340ce81e983d21c72137c8210e2907a61c5887b108204dc56988c101c106760ce8b650286193c56f82310bde17142f381e904de1f743a9856b03b61374292874d0b2a0f5c31681cf131a08a40b9426f8652093a0f4c19d16ca050c32785ef0092179c3868375158e24820cecb650286193c2f68049124e1c4c194829282872d942f785ed0bd601242e185c9033a2e440a184e50906120438687110ade211424b843b0e39050e0f48143172206742f685eb0b8617245c6848504de1e2c3b7856f08770b94369861d0c3e1b1c36e841b08ba0f541f58855087509be0a18bad03d32e440ce85ef03d22e3413784850b8d09be5b281430b922e3417280ad04dd07a6287851d0c262c640a1cb650bde2e340f48b5f06fe0b444b3893d068a24bc48d813b008e018c062840f11e2107c2118143006107a65c8819d171a12140f485ef0a5a171e3a988f70e9914b65c8819d171a2d942e385e701d614b417084611052127408f83408a5b2e440ce8b8d090a17640f4c5ef16ca07a45d74267881e12ec478419d971a2d942f7819d1722099c5db85e70bde2d945c6819d12262e4413382310bda17ac16d85c30b921f9c19a87590f5a07640e9852d0e9a15bc17281a5015a02cc098866d0c3e00cc366845d07aa0fb2296c3d70a5a21bc37b452d89ae0f5c2b8886f08ea265429683c1081d1f9e2f38b651722135c07585b98fce0fec2f1837f1005099e5da8b5e833b2e344898b650c9a179c13384d70c8616dc2dc81cf033a13ea133c64d0bce249c25c826706fe23e426a8a1892271d9c2f78ba912261d445af8bb09227244c5d38b8c976b03ac5d24ba992262ea45c68b650bde17145da87530ad6076c292859510c6073c3154bb784620b6c2e4820305c52ed60758b650c260dfc044895d17472e8c0074bb3818a2e525d5c49d09d5244e5d48b8d16ca17b42e489270ef6076c48980ad05c60d343c0826f86fe0b4449e8345068204ec1374ba996ca17bc5d48751175e2eac5d8c8210eb12ebe5af85a713b6218c0e74bad90421e725d5c6130a1e147458cc5c70b920b8c0e88b730a6a0ecc58c89da97532e345c88ba781d62d945d2c37f125e2e8e48d8ba1818a011c5cac1a102512e462f6877e971b012438d4b7585aa1ffa5b2c5e90f3d2d56195822106292b7634983b50d9d2a9e1e48067084605524b9c4230979242e0ff8534833706b40cd807491ef076c26e48af8ea61eac3a64895818a287a407c1f5101d218e12f898c9043170c4b4481784420e1403a85e10b7206a23f8c5a70a691eb62e482e28e1f03140074385870a242a37ac219102d07e60fc805d00611b4e2e482e505c6006405986f48bb31e4426e87728ab3014c2a8455780a601d22a8c1a10261022e26f864a803f012c00f812d011600ac12444dd8b8a137227fc6291692284c31344dd876e15b4293449790421c3a1a0c8f11235013e2d584bb16e10126024804f068213fc328836f05661eb21a0c04909fe179c3698b55113106a62ac88630aa105ce2db85150ab101261a0804902e617ac3f84173809222645ce804f0bd621145c04049809205cc2f78b5e82e70124369804f023719345a04049809e13fc2f480fb0bce05cc4708b7506fe135c32585b70b720664168892f12360d140318049056a04ec08d808e82e7013c27f85e901f605cc3268b9516e905ce2728b8b11ee) (q (ReplayFast.packedGroup 6 0x118227cc4450b9a13e423f41e9817e0314168860706360864007417985a2050e075860706560c6c0f48143043205e2440c503136921be1e78802804f1e9c01348179482129c16f47938f322e04520431785a20d0c18b86dd852a260a017c2d111f1009e0388027005e1ce43b587610ed2182407d86dd0ebe131425382328dbb0474168860901f612141ed84a701f208cc25f8b0f001e20bc42080c511e201d2119cb3709d6087e27489cf012b020448f402f804e01c4017873f0f160d343c6872b0f0e03ec08e80950ef2182457d834d0c3a23ec20d82f9088e128c10f84cb0f2618d420e8afb0f2615944e087d9032214241cd85d70a8625ec11986dc8f270e541cb82a70321087e1a688fb09461824479863710ae0d7c10f409585a21e1c3c6860915f6119c30380eb131e0d54437402f804e01c417c80fb005e1d243a380950e7a103644083b5894e072204ac7430e8e182457d80fb0c0e03ac24283db0e7629042538b0d023a0b7c25f84c3099211fc587867b088a003c33e88d108be004405e83b5012a291c3ec42df91e60a7e1c784ea805f009c01787350da6290439941478d160262017c02700e200bc0a3421f8b5e083635786890131051e0a388e10f421e0c4b484a711ea173c305860d115a205c310414785f203ec51d87990f02215440183c50392047424e88d7068100be2428027005e23843d0877712d2129c47a85cf0c16183448280b315ba0b8a017c027147601c424287cd090a1dd42f387930f320f6c075860705a2047410f88d70286003c03181ff02aa0534206802f0276103c18f8935053e22f2017c355093a2c3401784bf0986132423f844508a223a422f8461097a24d40a3833f0f5e0ee41da80b3117a0a8c46981d1072a08e416f820d151a175a017cb0d09d613a431d863d030a10cc2d98a8c804f009c39280710eca159407d802f0ebe1a563b0876b098a0be450b8713021d172652d853d0bad043e45b84eb09d2059455080810d161a540c7402f8ec21c9439c84850eba179c0178762811b06540a6402f890a03ac168882f13b612cc270871109760f6c303847f08a21724207402780e2009c07580e3021e04541ee891b023a0184478800f029a12cc25d840f0912168c4bb893d03fe1ebc2bd808d005d009e013878891f309944374027804e1e7a47bc05d10dd009e1688026915f131450b82f9078a1c4c0e443c5888e1314416863d0c1e18442d988af0732104c1e282a5079e1b42457c185031a227a013c071023a009a132c34304ca073c388489f951a19fc4f1868d1541009e0138730853712ec5098b62804f20bc013848907be01c414d865f0456155c18a83550efe1314416860f0c220f140bf889991ae049a32fc37b062a0a541a143c58732104c27682a70cbd0a6e0388027023e048c14d8345027628545b1429b905e210422b830d078a0a6a22bc139124601d21e2c33f029a0dae031800e85370d2409d84570bca2d8c2d185a70a3507261af84c5116e285c2758aa1031a1a2c4e0402785a2181c013831b00e20c6414d811d0455009e168802700e2047202ec31f03920d0a013c11f00e21214092812307b6050c303882f10de0dec013800f07b601d41b5805d029a00c442c813b078a11fc20785df0b3e15f42974027804e003a437c31f06860a7e14a822a804f009c0a68155027612ec20785a316c506a614f81a890db07bc100800e90bf131450b485596021e02422c0c10192003a410c2c90f7901c63d380709017033c50b4251898a0884302882d0c6e0d542d683170bc206a20bcc1270096003a038c07110420cac11086050912015c2ba880b04a207cc15682b514ce05e403a48218656088430280eb16cd1c6624e84a70e221da2038c76700e21e2220ec077123501c629c82f901f601c41ef8485083a1d24390873d098a111c4018a1707a61b1c36686c30d1e1f9c4048185031a1c6451e89ae901313ac209849f0d5d1f9e3078a5b105a16241af8a8f0bad1076038848507be14e417c80fb0fce107440487350f42129c4b488f5120a213c310860b0c1a205e059841914f60b8a404c0db148220243c0441d8c0a14e417c80fb11c20d34168800b0f02235c2628803083a285c1e9800f019e1b343618063043e1a3c0aa8719175520262628803142e0f4c404809881b70d7c53a40999542036c04c82e49007131454947e780e2121429647dd85a20d1409d893d009f013c20747ad8b562dc23d5c4c5105a2a2445684e90c1e18441e9841114d51c662238185071e2a8441689c913c6183c3674713893a1c4632c862880e301c43cf46dd81760ba22dcc4e108fd01c624480eb00e2047c05f80c50b71171e3028ae88b7318145b38225001d01c62dc8123024a01c40058605083a122407582d10b8e29043a3800f078e004403b805d02aa053424a84bd0846107c018808f03a20a8c52882e28b8f181420e848901d6171c369c721069a1cca2e3c2d10b8e1cec00787470ade129c1e3805d11e205342068495081e108c01881d103fe17643a045c785a20d343ba800f0ade0f1c03188f1029a127424a84bd084600c40e881ff0bb21e4a032c4bb00ca0552038c6130b72048c24480eb0b8e0224038800e8bcf076c1db85270bb226ac2828507136d17661db8943113d145632c87dc80e30b441e3805d02aa12cc25d840f0a2a) (ReplayFast.packedGroup 6 0x1cea098c1f9013a04a401080270351040609881a1020106a619588f9098a07a43a180470e76015c589811d0352235c073855900e907a647c84c506561e4c023822b00ae06a40678855069a07a20d4c32b100206a2115ca3b0ee906a646b812c8253008401380878c0e021a088c4c508de1734128410d8a2e06a204ec02700420274296810b8442181419580eb10e62d54400801f001d021e1958087017e043204ec12900420cac30980270216021408e88d70139042e02885dd065620bc03a882706f6038c085811104c107e6010832b004e04bc0d085dd105e234a094c021004e0cac1688b13105e01d402881a1010a04c40628266821b0cac075808710021c3a02dc32b00ae02142bb86f5001e016c06283dd03f1021607180bf0259016e46b8086808f158c1e7804680a714442c9404792f2261a010c7a700421d8439f80470f16002c46b822a808f009c168882f1082002c48d88d7008e098a017cad10479008602d80210eca181401380fb005e1da430484a7046612fc262800b0ebe03ac23c8453174500be168805b00421d94013802f0ebe131450b80cf078e2e8402980ad017e003c0868355117a20b2029c1a1142e033c0948053010a1d740aa849d02f900be01780c5017e15fc007405b80b609be06280bf04cf002c00742658e2605f6223893f115902363f3880880b7256402d8021004e05f413284c510160b4404681390156213447442658f261d0a0bec02108ce05f4233852c82fb0b4441780271246033c08e8841123606845d08457001d043e0be834480b70084013810f00b5027648d82670aa1016e47c80270c0e03ac04e805b011b0b44137857f001e018c5d08075026e023202dc0eb00b5043e017852d0ef900be168882f0c26181c075809d005e09bc03a81a104ca04a2010c02700421d8408782d104ee1f1439f427785a214e408e822b0f16011c48d8841105e098e0d0845704c604c2115c34d11f612741a0404785a2246c420882f034223c422b84b30976003c207804717660c2c49e4021821e0082043c60701d62a54115812d051e0f6a010c277004e0084168822b0ebe1314168822b0ebe021c50b4277821e0084013827705f203ec168822b052e0b4411582f901f6256439e840d0e8d0a5e16d8a3b11f201cc3994087819e04ac0ca8086851f01345334277804e008413b408785a204b4095865f010e01d213bc613109a04ac09880e304cf246c132c08904c7011c007422b8c0e03ac096812b010e1fd20f4c609098a23ec25484a115f62c1406d85af0fb206341cd8147810613b202dc60700b6051c0f2402f8c0e016c0a3802e80430084087c539023a235a010c021021e033c075885f0ebd043e010853901f607a417c822b0ebe131450b8695021e129c3b4422b8c0e07920f4c539004e051c02d875d10de1d7a0f2c2d111ed051e1be837b00ea155c5ca402180420c9407d8803011e051c39088af0e8d051e04782f901f601cc399814385361c42039c803098a285c22383c506be0d740e48073094a127c0a18ad1113e259c3ec4143893e12942b283cf098a08fc11e81db03b214fc31b860f13661b3c34786c515421fa2039c35f054e0e340a389c080430c9429c80730e52159447c802106161f72010c32511f20b44417884d004e04a401085db061a2094132826109ba003a010c32511f21cf43948027025200840a1876d0afa179c3bd8b6f0a6e008c553414380660c9439e8557009a0dec0a18a67063d050e102828f052a08ec0ed8b6f04f10086010884108ae0474007407380e60c943a24121898627e2039c143024214e430380eb147601cc168837d063e02241154121804e14e402d81e9009a04840f28607013a03ac2ab8a67001e088c18f82970bbe0fd442c84e10922053a0f4c1e5004e14e402d8607013a03ac094817f032a068403a81e9001e299c111831f052e177c2898479097e138420483cb1396100a0f4c60700ea0dec168831f051e0a54031827683cb009c29c805b0c0e027407581e9009a0794533800f03860df418f41e5809a03ac30381e50aad07a6075884d0251050e013853900b6181c075814307ee22a447383fb0bc601cc42c817d063e260c1a54143804e14e402d8607013a03ac0948195034201d40a181e594ce003c11182668287181c47383f3143e14e40ff857a80b703ac30383db1152239c1fd85e300e601bc0ca817d02520c7c458805a822f0794415824880e303ac19581e901d601c2047c4c5102d01c61958927104e2514411402780e2009c0a180eb01c6045408b808f091105e63b0832b05f203ec48982310022098c1ae86350c6607e43c285030bae150c16082c302f107e61e181f90885098e1cb8395054601fc57c81910f0a140c56c408f865621d448d8061056a003c04783f915fd050e0a189210656122402b82628d43249c429421386aa18d4551831482f31984350821282870cac303848510020f6c0bc82d1028526360f382f690430cac410498788da17342e8863b170e151246ac04b018a249c42981268287050c46a49678b5e296a411c32b124e20c4411492780a2068409348f98e7a28ec3c0426391f2049a0a1c0c5028509861a2834302760984131840f00ca003a491c85f0ef9248606280bf122721d400748bd8b9a22f247cc1a1032a234e41380749047208c18a48bd8e26))) (q (ReplayFast.packedGroup 6 0xa9c42d823e82931224094c761003e1d443b7856f0016235c019800f002214543c281db076e25ac46585270166172c52e89430836123c521407380b6007c039872502921224094873314761c8406382f700662c92094c01f00e61c9409481498e460d6c1ef84850e52021c08e412989121c9c28a872d0016235c00585690066003c0318711093a12ec25985d9081e07444bb407380b601cc094814904561ce20a4c01f0e960d841b180fb029212143af84c50e320256275809509d10526244875d0ade179c3b182130ed2182407c896d0b2a002c46b800b0066003c0ff806304fa09fc0aa815304b205aa019c2d9006501ce02d801f02520d6c039822b0e6d02364ae8343038a2c8a039c01f06b60d741af80fb02920f7c242874f098a111c039808c82930d6c0a4412980b608ac094403381ca00ca115c0c7168d04a600f80fb02861d2c39c893304560f7c242875f10060f4c36186f9025108ae492820b040a24cc3b286fb09121d742b785e70ec6084c3b48609094e25b4479863902ca160c2d689b1125a13bc1e688dd123d084e3ae856f0bce14543b141f996ae0f4a0a1c1430e8a28ec3ce416f82de0e220e1c6670d0e02f20a4c74d147615bc2f387590a2a1d4a0a3c41108bd0216042811c80b7016c3c441198aaa153c0e1829c813b0b2c2f2405b823e007c19a805b0a7202743a58725023212243af83df098a215c40180d907a61b0c37c812906aa0d8417e89af15a204c4165895d047a02640a4413180fe051a094c4c5105a214431e860f0602082c2da41198232047c1658128821b045c133409d80b614e400f809d0e460d6c0868467023a0f7c244410d803e0cd4165809d0e521214393801f066a1c8c02d811f021a14e41ad872d0ad22a6c1db85290bb2149c20d849f0b96141428381c70d9e18e414586a30429043600f810d0669027602d853901f6027423384c509120f7c098835b06be0d74223808d90ae200c1e989af0d8e1b340c6868f011904c604e8467091204c402d41e986020c0c06b817a8223044423041a98b5a08142a941318a720f7c08ec803105a0f4c30786110f561b1c25286ae813b007c19a8119024a048c08f809d06b61d3c1658033090a20cc005800f03f6047204ec01f066a0b2c04e411d825a018c149409d80b6007c19a810d013a047c07d811d02621dec2b58aad072e061451e82f50cd6204c33d81d103f61a2c00780910351072652e863d0c1e268208ec09d0a72047c07d813109121dec1ef82f50ad60b6c0e8816d054e0a9408e81fb03d61324007866b0cf6024434581a981ba0c0c2e98a6302f30ef4293416d8ad60e6411c823f030a0634105866b0cea010c00988a08263046408f8128825b018c0aa814d006212544b9412985ea045c0f58033001d047652e863d11e6183c52583530d661b242da411783f60bd2088c85109d60c041818185031a2d82086c11f1169027608f874f090a1d3445a8753076e15bc04e8a9b0217132426183b70a4e17642e58505094a139c31c86af0732292c153867a813b18ec2e58a9b0a4d016e00f805b08ce131424483df013a1cbc3b2875506b629743d585cf0c1e1844252863d0602082c368409d80b6131400f8335023e02743a58725041e15942238b2110ae0d5417d82cb12ba02643b185030203175c3188542813b007c02d8087003e03ec04e835b03920ed43898758810f1314391835b010d027607d8084810f29742e78301100614fc31e4085898a20b454488510b9a1f1c1e2846e80b7007c19a811f00b61df424287710f9a0b2c45a878f05ea07444b585d90b2a1274253862b0f31016e00f805b010a1d74242875e810b03ec04284850e9e1ca42b2835b010d02163a6872706b61f34043405b803e0cd408c811f07be122404282cb0066026402d8762813321b417a4085803e03ec04285dd05ea074445a809d01322c5c396409d962e2ca204cc567010e2c5c3a9408587be0f6c00f8833010a1c8c396835b076e13e42af845f0b2a1274253862b0e650216165801f01320d6c0424099803e03ec2b38085010f083c3e387c30f520b1c42885b309920374344868d14c619fc1538a02810b1d4c02dc3b715361ff2019c4530801009e0568b3e803f007c3cf402183fe225200fc02110420084013801f0216016c11086050656027401980e7022e235a02dc2210c0a0cac025805100b6038c073800f00ea043436a405b8c0a171c532831a80670cac0b68100803f007c39f811d0f1618243c3876115f60d34010832b004e021c3bc83dd088e044426580330ede021402d87848067132c17c80fb0ac60f3c09489010066033c04c83ef04261a341cb80810cfd04a602383cf0ac604a406784711316175431a82e514e60e5a094c21310d204ba08ec0270042021c00f87790f0e0cac08e8128810b015c04e80e70656157404288d70432045a042c057065602140bc411d823a246c46b85588253009c010801f088e1dbc2b183cf08e2033c04e803307da0edc28a8784813b0cac04e41118656011c42b876f019e015c04ec9210259007e3b3809d0042009c094810b065623e400f80cf0221007e110860506562d542e3831b003e2992094c09d0252008419580270262014402b81a9019e209c03a819506fa04ac3fc88d68263027409488f9098a202c09841a991f2131449180470456) (q (ReplayFast.packedGroup 6 0xdac0aa40bd8c26022425d84b30286103c00785a304be244202dc6390b061b3a019c01f00b61c4c131803306b62adc536829d041619ac28a80bd1196024c05d817a817b1c5c148899f0d261ee2019c51500662294386405b85f21c4c02d861109860a7c31d405b803e098c28a803303b615ac02d83bb14b2149a02dc61300361c4425d84b30b3a1604207401b8ad6076c4b185290a4a006c0598a42806700cc38b404b897612cc08e40338e3e06bc48b81d903a62192010c0190df6024c02d401f80421dac00f875b0f1a012c3d081290e92129c1098735006625a44828aad14ee1884305860d08322abc15287d880671d241098735059603ec063800b05ea22d40fd8795001e15ac048803303861e0c22388b7115a006c05e86870cce283428386170bad04a63b587a1094e238415f8a81118e2b344b4890514ee188405d860b0c1a106402d86af155e0d5c1c8829b0cf5012e010804b0e92031c3888813096612ec46d812583f604760a1800e821f0494480404f807a05ea025c04b003e013a02dc395072e249403f82810cc9013e30980890292003c0f9806312ee0a3c027404b85b6007c19a80210e6a1dac3c6875b0c26016c3cd804b0252043c3c1808902920474007856f0bce04443ca4129857e2ac455682e514ee04a2087c78d057e184c0448033001e004406281110f2a15ac0ed85e711961ddc05983d70ab2043c06780e90df60c1403a835506b20e340bd8259047e2b441a184bf04ed012e010876b0f1a007c3ad82bf00961e0c24487a507be04745588aad05ca04a6566835712b504763b5875b00b6184c07d80890292003c00881110f2a15ac0ed88cb016604741c6823905fa081c0fc8900824b1b1c1e9411d83b61e9415f81e9054e05b202dc76b0eb6184c49980890292003c088879503b62c1c48e404b80421e3424287770ade179c28a8794804300840948761003e1d4402d878b01f6012c109873e80970d6c1a686fb00962ada039c511173d012e1ca8397050201fc0ac8190804304a402d801f023a01cc18680210392084c47c4021861a012c01083310249012e1ad8a6d04ce033c02580c500c607cc5d08195025901ce039811d8ed2129c30480fb12da16540058233098a1d7c0198113801e018c0f9815280e70c34089811d042601ca08ec11d024b07dc010c0fb0e8e129c0ba85d5058e00cc005845f001e070c1d9804b00421d0208ec11f024604941a54113823a099c02580c500c607cc089834a823b0b6c24483df023a23e21a5c34b04cf00cc133434b83e604b2186c74b0eb20c3451d81f70e6d0c361988a3b0e6d0a3e09d84b3051d06560bf8195073201d41518b2e861715a42ec4175839205d2156c1c9057e0b9405d82ac82eb0d6c14e826302e908461cc821109dd07261ad84c503922a420bac30102ea0c0a0e1c5d5058a118422f83bd0385098e26485c2810f0e642778285010d0846140808680d701ac06e8211129107261ad84c504c604743d288030c7a06341e7828b03910ab61ad8ab714da05bc0b280dd00d61a34108867f053b06341cc829b810613ba149c0bb14dd07de3f787e303ee003a08ec35b098a0474401863d10a214fc180421385960cc43de4175842611842e681750c721a34145867e8427024c06e86890d1a19f433f80bd0516006c10941538fbe09fa035c66d0cce198434680dd00d601a40b28aed0c1e26ca094c01f0c26016c0448149001e07cc062806312ee073c0aa88f1032a021403a4113822a048c3508085855a2cba02dc0850ec21cac00f875100b604a43c581530e7e031c5a382cb0016236c0fd800f027202ac089812b829a053c033826d0dde12f2094c78b02a61cfc06385e305ea07ec0f5800f015223a40d0881880b7021402d873f018e007c40988db02922c8a02dc0850e56007c3a8805b015a1454465878480b7021400f87510e561d841ad89330f0e0b6c19a805b0a2a1e140ed87b9017629b409580cf0ef2043c09442658ace0f3c52240738e8e01cc39e4263898a0d6c52e85cf0b9a183c30883010f4a11b431e84ed051614fc0bec5b50da21c0421a822e82eb111c22580dc82df02cc4d1415386b6054a0a4c0bf05b204e44ae834904be09640b7814d029e019c0ba414385b204e457e840e8223276c25984bb00c607fc4bb840e810b02143b3410d841e25d2085c45d1486149a043c08305510216131835b003e04340428729098a021c0a4826502390216086814304c6031c07d8297010a13143bd88db0ad61314264835b03a2042c0b682a7054a0a6c33f868d102607ec06e8091001d02161ad863b1642214431e85cb0b9a183c3088301041602143bd856b02f20a4c08840858c7a18ec308860f010a0a4c0be417983ba05e214dc30305fe173c2e98957041618e42938583083226a2021c23d1406010a14bc0c710650436086814282570afc1ad8a6d019e036409581e902fe0a9c1cc4293894a1b42087c941100e21642f1810e851f03145a8410d818e0b2c019810c84ef17745884263803e1d5a019c0bf0065098610788c284a315c428788108427240c31c41498e461ca43998073898a297a02dc0730ec2007c3a8872b06b6016c0a4878b02a608ac39f4153869a2ac20a4c0730ec2007c3a8872b06b6016c115873f057e1bec0a484850ef2036428a89930f0a076c46580bb03d2) (ReplayFast.packedGroup 6 0xb4419581e90f2e083431b84bf09f6121c3b981f916b607da106c6350b06083442b42df86aa0d6c44b87568383182431c800509ca07041ca8285131d070630488f30c720e541cb84cb038109de2b9891484c7098c3ce416d8c1e18442e6816c84c70b7c1a6873104c609dc185426385be1cc41a6826306170b7c002871b034a1c6c1a688fb093a0bc600588d705250bbe09a800485bf001409a8744842312ac10841918302064216ec4b50b5618b213bc397147a09dc14e42ad801606540fd82ef001e03b4585806702850a7e19f814c853b060451141358596002c09a429b83320542149c00b16390a4601f823c84f32cb4207427791fa243a133c01d12f5098e519890f140e21f209aca0111b607ec007813901da2c2c0a78061103103b625884b7028502ae0768135015508d63048638842f111c567409d813a1f3c5a380a30056003a0fcc0470ac60f3c31a898a83ef011c2b183cf0c6a151a0f4c6051171070603f8285055106ee0f88124832b280446d4191830e19ea002c0050f11007e0058a0113e500161c5862f000a007c3a24089811228020a3c01d08c900a601483c8803f007c0e881258596070c17a40f183a21f3a00fc62f0716007a06fcb3305e1023e05b89e8810f114c0788478803f007c00281250e8a07a4043835b028e0644253860903160d741af835b046229044b682df011e267c31a80df094e08d206fc18b09de1054090859b0b0a161c06f807d021202b4419879081bf267c0c5835d06be0d6c4e086790cf61a2c35186db01be10e408388a307ce0fa41f28abb08be15042ea8217038106461ad83070eb1051e183870c810f08c438d818b010e062c1188147072e129424f8191105a18ec1cc84c9032a01ec0848107016e02c422c81bb06a507a600f8005024a1d140f481f703160d741af835b03f21ccc3918609094e25b416481c3116a1cb4047899f046b048427782350b32165c03e86cf16da041a0fcc1f90f3908d62538609024208443ec82338b2e186a108c5990c3507e6253860903160d6c1aa8a4112da0e34529899f09de10540fc80391592269c11b823f019e02b410285650ad60b2c10888330ea5084618f86050c0e1df20fcc35d06be0d6c4e0822f0d161b7c06f8b27087107de1ae835f06b61c74384870d0c12129c520896d05920e3c1c684ef0016105450088b50e2e15ac1858597047e01f409641e9803e0014092874503d2062c0fb8733010f1824253808683ef29f415282a70f7e064431d84c90cfe1acc1a984a70c7618e453e82a5054e062c4b685831352105427741918c12051c252819083d31c743848609094e25b41658639053a098c0058583140222d438b856b06161664525812c810f098c043416d8dca233a092c16d0596002c388801b140212cc09282f483930a0415441c3801628020a3c18b09de098c14e8399072e051c31c82851409051e2e68147032106ee35886b30d16198c33480df058a14320cac19113fa0aa20c8c60f0c220d4c0bac6b70db105c62598b7682db00143a2415386462d1a002c0050ecd052605c89c9133e29ea096c22f13521b7c5cc41298512150a022c46509de042403e89ed07ce10e402286770dbd0476358835080d72b44083405b8b46097c13c404b89662cea019c1710935006e25d85ab0c55005e309808913b6044402540058066007c00280170e2a1e2c05c82e50c1222fc2ea82c10586128c25582e91122218400e852112f623bc36786990b06078431c8a331381005e00b80b900d61294463401794761c72002c03305b6007c24b834d01721e2c0c588a30212005c16e8015000a0d6c180827510b604b2002c18b017204241a68017002a0b744e488a30eb2006c1af835d00b612940348129083a0d741af89c1151a1a2c34e81e1000a06ec3e080de80d3005405c81db007200fc0e989d080b7005405c891708ca13bc43283e700fa074c3e5401b869a1d640e880b91392062c08482db04ea0a8c11a801b094a04a448d8b730de5006e0c5891704c617340434017817227240c5810911461ee438f82e7094a173c00b8069003600e401a897b1382016a05ec2c31501021e0438638806700cc38980bc81b704245458398817b007c38a80b9133e1c7c48b88b708ca1734224801d017a1d4455b8a6d01a629740dc86e6817b007c38a891b00ee14543c281d70cc61ba44e0863b13ae1332019c713006501ae0c588d90f7e243c43e81af07360d6c11a8069002d00ce00f8033118e05bc05680b90176036c384806b055a1c32035c0bd0c260224168882f10820474035817f1451036e06d8aad147a19ac3498834825b06e414088cc80671c4c01940178baa0b041618891002e198447786890d820efc1f383e309da200c4e14129831602e40d788d900d20a4c17381d7025a0d7c43288910252147c56886330bad04b605c82e703ae0a4c0c581af11b2216c09485cd15d62192094cb5d1122011428f86730bae183c35740698baa0b041618b5d11220ef433086730d12011403489d315a101ae168893d068a04ec3d6840e806700cc00f826302520d6c55b8a6d053a04b40c5816f03921454035412d84c60842035c2bf0e2e0a4c03541298066098c0b78129031623640d780b90e3e245c2778015116e119443289ed01be0f9c0eb86890d0a0efa094c01f0e1202f4388411d88ae))))) (q (q (q (ReplayFast.packedGroup 6 0x32c03086f314021ebc095401b800e0e54151839702fe0b2c3d8800b0196018400787af01da0542003c01b000a00ac019838f000e1e841aa81110e9202e403481030b4616ac06a840f07ce1d6a019c01b000a04443a480b900660014003801b0f42100c015406986fa18aa015c01b000a0e2c00387a1005601a431187830e22168c2d5836b081d00ce002801b000e1e840a5803313e1044600d8005000e1e84034835505962cb45958a1880d300ac1c5801b00d2022e272865880d3006c00280070f422e2c31540338316022a015c0050036001c27f87a080370ffc01580b905b6001c1aa801b088e01a40c5838f02220b94463863f13c6099c37184ad091e285c067838b00650446034838f005602e417282bf0ead01a601580b900360ffc16d83550716040c06780d50eae00ce07d8263067a0b7c10e82d10c022cb40e0401b87fe00ac05c835500360e3c019864d107a052c172874f057a180426a86450686163c16e840e8067006c0c5878880370ffc01580b905b60d541c580fb00d2002c4ae800f0206033c00d874f0c020b4449e8125165a286200dc35512ba002c00781110ef6018c00883570f72232c0ce81d103ae1ca42f18977119a021400d8077081e01d42598033009501a61ff802b01720e2c03485ff077a03ec1aa82db0206033c0da41c18686097c1a2813707f2098c16f81e50486091403a8a190de506d63ab83f903ca0b4450a83f50689049616883f906320b7c0f282450e0d01a6092802b07fe02e41ab83590f7223640348015077a011450a88e2833b0afc1ab8355103e0d0c09b825900ea01dc46681d705cd04961aa83ff107a1e22045c0b9000a022a046c83b09ae192c23f8479090213cc27b83db02aa15242a68aa481170e6c14183fb10ee236202ec43d056a210a015c745059600ac154811b08ce0d5427f83670c0220c4596805c805700ac3a240898ade15942b589eb149d0176208808a80570d540e0802b071e0b244ae860101120bd405689ff0206033c02e408985920232015c02b0bfe1dfa015c355000e0aa40ce838b01f60b2c1a1895d011200ac092872281130aa41aa82cb038225741a1838f000e0e2c1ab835901120b2c1c580fb005708c419d82f30f9e00ac0e2800e8113257404482cb06862cb420682cb0ff604dc59680fb0c9612fc275849d0c562cac207842d140a01dc56881b511260422044c2cb0e56079c044419d907a0672154c00705de1d1a0e0c1c107fe1d141aa82a906ce1002208c2cb06862cb4206c58f0813006c207436786aa0e2c07d89ef0eae062c06a8103015a0b2c1b3440186aa2d0420485dd0bfa100406a8627142e12fc324858b10ba16f2200c75103162bdc27584bf08021922204c3550802191214cc58f053216f2201caf7116d100631486270b16073a1ffc0070f390f2e2248460877f12dc3c543bd89b605c2044c08905e904960f38124833b0b2c3c0864d1692189c31483430b1a06720e0c355000e07043ce874505530b2c13cc01b04f107061aa800705521d143ab835706b20b2c3c4838b01f607040568367968e0bd419d895d03cd07060c5839b000a04244e4807b0cfe19e437586db09a2104c2768439007e062c0e042a9910a20ec3bf4289800a1e7a003c3cb069a02e41de82f9000a0b9447a85cf05820b0c255887d07f618fc30e801d0a42198400388ef0d721a7c3608367077e0a2414182a903c10fe6168838507f10fee0ad8a0887f30cf413143f792a21eca1dec3bd069a0f2e1778744877b1d5c177814b0e8906f653181bd0bad045e2f68a928197032c08b42ef86aa06564ae881b03290aa62b78290837b17140de830483830e6c0e0810884cf099c43e4005800a17a417741f78796290c2938abf0a45070603d82a8800b07042f4800509ca0d7c309874501721e440b684b903ee285409d83bd06aa0d6c5cb834487eb002c09b8139001e20ac38343bd891a02e431d8aab1122245c4f189d5077a12b42828aa90dc50f9e1688b2c838317a41f381c087e718e431d828b0dc10f9e2f480050a3a0f9a014c42700510fa653f852e87cf12e45b543dd80160f721e5c4a31469065600781fb03290bc61e5835f0e36069425c82f087c707ec3f18b3087bb1c3c14943cb8bd200120f8c1f106750f1e2628a84815f104c57a84ec812f02bc04b81028537019c14d43c58a022d6214fc061053e26421dac0d5158223121bdc44d08dd06a606a837b03520bfa027c037009d09e649e82788713166429143858c0a088418f41cd8b22073428d437d893a22da1bdc5f514d223121b5c4d302e10d7e2f481c082c305644e785cf0605057e0b0815f10a20c0a0fcc57303f100861708020836f02ec0db435d8ad225aa086c5f902190d2e3008384866b15d419a416d8c1205b2132c5f704c90176169805c821b1584086433f8be6200a130c5fb04c10cd624283fe861b012446f40ab85aa02aa10bc5f7042d0c2e02486fa85d3012449240878c0e021a16fc6011725098e300882882e717f40b942298a3a2dca106c295045107e6287880e83ef12e431541e994c60c0a0e0c79d04c608c41778745069a21840e080b905ca175416082c305d22244290865c83830bbc3a2834d04c608c40e08609000a1c6c0d282ef0e8a0d3447d84a30956127443082630c5e0e2c32b835506b60d7c16f87570efe) (ReplayFast.packedGroup 6 0x38c131427d84be168413e43bd8676089450d41ad835a0ef21d6c2b50bc907160fd81c481cb0dac072416b864e2bbc1b4887b075a0ac40b5441386da0d12208ca9913891036067830a88070ccc1cf8387062b039c18a43e787520d1409b838682b30bbc4b8402182b20082184c38b0fbe2c0a03dc2db0a3a080c57382db0a3a080c3dc873107ce0b6c28e8203110202ec39883e705b61474101820f057e0124182893302c621fc184828300f620fa200c3cd06d610bc3bf429981921f84007426b903a0d1450a881b027d067e2148495081d061e14c833a82571d9c1b781870e8a0b2c595819f025610a45bd419f836a10041358259033d10061b782cb165606d40d78935081e10b440d825914022e6a0c3c76706de16544ae84010f3a03e440d800f00c6061c09b88c108061e24253896d01c217340d18918880706ac23e440186de257440d8a15001e04ec2598063030d067e0cf847c87ff0f444fb43f98992273c27543f78c0e22a407584830b7103d607a847a832b14e40ca41cd8a72073214cc539053109de13b8796835306a43cb43f594f21e5a0fcc1f90f2d0c5e29c8316823304643cb425184a21e5a1f7c8630f2d05ce0b98796866b0cd43cb405980b21e5a1f3c53916990f8e423879687b720543cb43d794ae1e5a1dec86b0f2d0ed64a38796876328ac3cb439b8b7e1e5a1ccc5390f990e5e2988796870b220c3cb437d900e1e5a113c2270f2d086e10d8796844b08943cb436b87ae1e5a1b3c54b0f2d0d662db8796867b145c3cb422184421e5a19dc5fd0f2d0cde3018796860f15cc3cb42f38aea1e5a177c6050f2d0b7e2b88796836714e40d942dd8aa61e5a161c5550f2d0b0629c85c0856b143c3cb422d8a7208b2156c5390af50aa629c8578853f14e41ed429b8a7215f2148c2cb0fd905660ac83968513173c4b64281847201ec11d4279807e25ba035c18900d509d635f80d5114d09be13781e102a9099e1d180e084cb0384122c1e1118204dc0c342438ad62324312896284670da4168834283c3002c0f04115833604543f9420b800e1b3a0f8c3b1075a0adc1b641e586d22d3a0f0c06100c60db44af41c995a6023412c814104f5071606482f483831834250861a836b0b2c5a241af859604ec3f6419d81a6040c1fd815d0f45066659e823f047200e410386fc832b0b243d387fb06860c1c36e87e483230ec41d68373070d062e00282f0830f02340a84069831200e42778083047d00de2b785ed041e0f3c13280690982151c26385d30a1614240e38305051a035c01b4181817a0fda0a5c0b910fa1c7c30c89628287273400740e588a6039423d403791ba1f6433d84330cc200dc1f7413587c60bda095c64f0c510376182830102c60372092c0d5088e11c435f8305118a081c107820b02ce26bc1e98039157a1b1a08dc0b7132d04462b382908217083c3e1810d060a0a34561409f813e0d1207bc60b046503b6262847281b72cb449c408d95a609645a1408588de11b406c89ae80d317b41e785630a8901760ad8b88800b0014144400783be2b52002c005000e0b441bf8278800f001c0c5878902360012003c05d000e0e643ab874506162364174808501a6216c0e4405d871603ec0058a01168e07c446d401b894a127c0854005800a0e2c07d801b05b60d3402e86d3067a01a43c5808516be2e3c131406980360b6c1c580fb00ba0cf400286d3069a02e404682d106fe210449e891b04c62cb41a28199081e033c07b84b709ae01a44448774811b006c16d800500ba1b4c1c58b5f010b0afc05c8049010a07643dc4085800e27644cc405d800a006c1a6838b05b6001c07d805d0f16062c13a81af0546033c042860105a20dfc4208385125e1c1c4de865b0c89021605c82db000a001c1c580fb16be0cdc17487b9040a074406d405d810a0b441bf8841127a246c596892f0332103c030805c810b001400d834d071602e416d800701f62d7c19b80850f620e0c1c082db01f62b2c17487b90f0208140e884d716f222ac09280ed0199021600d82db071603ec19b800516be0d34003892f03e6018c042830b15960ba40678781040a17fc04688ab0bc60442092c07503320ad414f401b8e8a0b2c065800b071603ec0dd81c305e6006c19d41118f9201d2076c13901da25740a183810535037e2ca8ae2800b00141444069890210fa002c00509fe001c3df89ee806716943c8402b8bf60ed2002c79d000a001c3a280b9121e0e542e782c105860e5c43e863f0c3a0074133852111de1a640f082a50539001600282c90196002c00dc37f12bd001600d80050eb203540038a17118a0bfc1cb8395058a0a040c0818703162bc40c840058036001c0028397072a25440c08187031600ac09a87508057035435f82ff099e0a04378401b800e065400d85950066037c003802b022201a2015c6410596049401540338702001c019878102561efc3c5412b8bfe066426b864316f2162c2078421085213f2019c595006601a400381118bde1ec41cb839512a2188430e807703020442019c0330b2a049600385ef072e0e544a886210c3a06040c381118956173c305830105021f6200dc01b0329037e1cb818b110a1e2a034c00700d100ae015874e80d31efc3a840338e9e0b2c26b802b96f20ab406f401b800e0e54151839702fe0b2c00d87b10016)) (q (ReplayFast.packedGroup 6 0x3b448d8b2d174a01bc075848101c503b605e875700ca0d7c3cf879d069a001438d820b093a129c0718341023e098a06cc06506be1e7c05e875706fe1804002871b0716191c24180e304c6036408f8123085e0a4a071c0bd0eae01943ce834d000a1c6c071820b093a06941ee40d9817a1d5c032835f0f3e00145d2871a80cb001438d818b0f3e02f43ab80a11236002c1bf82d1127a068400780d9081e031403240d986fe2cb205fc43d08f2103a05ec0050e3602f400b879d069a1eec056820b093a129c0d28292817b1e4405f879d057e0d3417181df03ae24743dd8ae112a202f40c040bf8f22002c002871b05e21e7c050800f051e018c20483ef12ee07cc03d40a1817e25743d883810706068422b4085800a1c6a035c33d04360b0a027c04f0f3a04c403540418082013c2628217046e01aa020c04f098a1afc38e4003898a1afc001808506b6013c1aa8117142e010406782fd0ed21c744ae887903460854063832f03ce074409382a311fe1cca020c5ef098a2c14001817d0c1202841ad80d9008612a425080ed08d2175c020858914d60f4a076c3050a7e0f4c363868101da1aba06cc4c502fa0d841b189af020214ec29f80d8846f045c45683e109d1085e35f84a70e3908561978b4a8143013c26280a10bde2c143ce40a1809e02843ce4085809e1d1c042873b0263182452d80a1894e0282076c583069e1872050c00306c20d8c1ad84c50bde24c4275804309d2160c48f843301aa0dec3ec409f8562066a042c04f0e8e0f7c035c60900060d841b184c50bde111c253817d067e172408b8043135d013e017873100060d6c3b3800306aa013c03585ef0e360d84262809f0086111c22f893f0109027e24e833303460ea41c38395026e20740a7802502a10206050809e80870204275402f809e000c1b08363098a00bc2b5856f008619e403680850db61bfc2e68a5b0b6a101421c84e9093a2daa021c02f0bde013c00184c502622b440768a5b0b9a11bc17e804281db00bc2628ad1026217bc001804f0ab616b40768043808608da076c20505fa2a0c16e404383a215ac2ad89eb126e0ad4297402f898a17bc035804f0006010c01782fd142d010e262836106c60d6c33c86a90086111c237846d05fa0aac11e83e5123e13b2021c36306c219e4354867106b626bc07682fd0556010a0c9c679144901ae027800306c20d8c1ad84c50bde03540be846f08e601ac18285cd089e0f344d78679040a296c35485ad05ba156c0c9803f02f6222400c823e8327131406a85ef08e60f34001817d060a0814027846f0b9a296c2d682dd06c20d8c035806d0dfe1a942e882150372156c2da85830a4a1e441838730809f000c26285ef009e03540be846f08e60c142e6853f14b5013e00184c50bde013c1078565020203640bec5d505f611ba06cc0d90609040626285d1008211b206cc5bb0201013e001835b06aa131450b8217019e1d9c398871b0ee60ccc02b81a3024e0ea4062881d072901062e5853d14b5000e1e384c50bde1e8c416863d10a2036406b85cd0c22183c2d6830108da081414583cd0a7e0b740be855b09d2064c33c806d010a2a3433886a5082e0fc40278041000608520c9c4c50bde20b4308863d0c1e1e8c06c885106020a2c2e6846d0a7e05f427482050b5a0f3416e855b03262b441f884170da1020604084e883271314416863d0b9a183c23683d30d861be42da402f898a00bc098c4c5026104161538a608207040c0c9810482b30c9c110815883b30b3c3ff40b583b202d43dc41e981aa034c33588cd0d860ffa068ca6303d20c0406882070cc106fe07b84b50b32101c36787b30d4e12dc0df820704aa0a1c18044b78cc6290c0ea82c5127512d607b8a0d0c36172c29181790f6912c615b805f04fd037e23283b3056a037c29a419d833a0532249c5e3059e03d20c0c6ed030112461b4887b169e1f92125c607120e24241254395870e0ae409b84128157038c05f8927015601d2105c0bd12a2187c4828621109e182c20c820b05c50a9653b8aad0cd60a941ab839488ff181c23c849108a2124c23f80eb0915011e2628046895f0ad41d888b30a6910461908410895b083c2b280d50d05061e3238343030e1922252c423090d127e0d583ae847f0aac11f424d8bfe1124323405580aa093224dc6cb0dd5064e03c8192823b25ec08e449787ea088443983d8833b01841b6410b81aa06740858104890b02b44fa410b8bf2042a023c5f1008d02162fd808482c30e2c5a9415b82b6058213cc56704f1057e2fa815e88370ccc20d40ed8be603b2072c48501c906461938190891f139432a448989ca1222245c4e50915121e27284bc8907139432d444189ca1102240c4e509bd11f627e878888f712c43c44479895e1e220d8c1b10f1111c6241878888bb12043c44459890e1e22226c4d90f11112626b8788888713c43c4443f896e1e2221ec4b50f1106960d28788886b12e43c4442f89e61e22216c6510f1106ae0d5878885870cdc1b582c284ef07d413b442795b612a455943ef8b460fba20ec433095213ba1fdc3fb15d5082e105859a853b01fc356829d0555036e13f888b00c62074005806300c2003c1b680da8837066c10e888d0fe50c0e195841a80430afc0248acd05ca00841814181869a2b340eb801915c2188425581808837) (q (ReplayFast.packedGroup 6 0x184c00e8145091e06ac0b04015803a014438d8015000a1d9c0dd8745061218bc4ef81610f390056028871b046205fc025879d03761d140328767035602e43fb84a711b20054022404b81ae18bc00e876713c22b4c1bb88e4803b0414196874500a21c6c05c838b003a05840d5815f0b9a234200ec1050f3a012c159801c809704141c5839d12ba012c311810c809704141ce895d074a0e2c012c00b021a0a4c50a800f004a012a00ec79d020a0cb43a280510e3602e41938757057e0b9c118801d01360ebc0bf88d9002a2bdc022401d8f3a02e415f82e700920d541b7836d15960c2c180879f00ee1dfc06981b90226272400e8639022a0a2c3168aed093a051a00ec0b90b9a183c23189e3003a025a08ac63b097e05c450a411382da0fca086c00b0225041602880ff8e3603b6002876681af0214028c05106620ccc05fc745015f01943b3405180a2031c3a280650ece015c3ab82bf015a0b9c0e880af06aa0ba4102812300ca1f7a057c051018e1d1403289850ecd014605f876700ae1d5c05781a3130a0d54028812e817f019405f40af815e1d1205fc2130e8902be3f1898c81270964150407d85160a34174407b865e08aa03cc91f00f201fc11e406d8f021d7c5b786530c4d00de0e4803701fe0a5c3a24037806e000407f80650ece06c401ec0f904c900de3ce80370e8a077c3b3800101da174c28187910f8e0d541ad89f10ff618a43138b15033d00de000823100ca1d9c329807b0f2200863148b15017d0036019862a8003083c2b285ef0d0603b42a387a902c6142c0068357000200dc06b846b00420a9c1c88679015d0086501823d0cc62b4433540018aca1ea400680ed0a16174c107868302c617bc2a3810d01fe03ec000835706b6058c10785650bde008401e867f045e1bac34686cd03ce03741e8809307ca1eec1c6823c804317bc010838f14060a9417281150cc500061ab835b041e00041c881330472280c34d81e28003083c01e867f00da08bc375868d0d3e1b340f380dd07a200041f28a48807b041403e803d03ce126c1e841e7970a13b2006c5650f52083c3418163001a074404c400d801a072407685d10aca1ea4107868302c603fc107856501321d9c43c874505c2079c468879c83cf276c24e8460813308e414080138506064a006c1c901da142428585cb0ba6083c2b285ef01fe03ec00687bb05c6045400986930cc22ad42f787bb022a1a2406e804f0f3e1e745728766801b072407685cb01fe25a40ef87690e72169c315849d03ce003416681ef1442227404c41e7908a20ca0efc1c901fe077c3a240ff8e3612b438d81c90a3a083c2b285ef04b61a0c07685470f52142c2b2820f03ca0a0c06980ff07a21b1c3668661045e00d40098a3681ff0a0c069820f0aca09e40f380ff03260e4444d41e780fe226c00988ef0d3202e40f141e58222280c53840ff81fe03f40098a3f050623320e4c10d0f21070643684a70f6d06561bf8194813b02ec450408186d2206c50589f50642065404e81fb010207020b4c20105be221a0b2c3bb120608420afc0f912da09142ca81c901c1056e264836302ca057c0ad8168821f035455d810e83bf0cbc3f087eb10da0a6417b41d793be013c32941b788f606da0e0c33d001d06de207843d077d06462f484cb0c75063659b80430cf5016624b822100b106162fa8363141e05ec55c41838ada0edc59e81818032117a0b5c43108f904b60218b370259055e253899f038212d205ec0bd02d504ce0c2818d0cf504a61468128817b0c9c05e836905a20f9a001c73700061cf204dc653093d025e3d986d901361a4404b8157026505f60c1836302f903462b585ef041e04344d6825b07a21b1c068866114c60a340ea8305050207a20bbc49902ee1202073c66101cd051e0b78661036e051c3dc402187260e44010417d81a6057c2648168826310d4314409f886a027a097c40d024d048e124805180a20db207bc0f70c36166436c411f903a179208bca150c5900662e8844b071207da009c013003208ea08ac2c705ad03ae25585030a4605e430a80eb03ed0406151823c81db17bc2b287d281d70b1c42540e7941e2662071c4ab13c903662b789fa817b08cc16883a715a60a54248406b85e601aa055c4c30c22048459b821e813f27bc314407180e2027c195826301ce21d4181800f05a20d2c1bf893d1056017c0f9827f11ae2cb41a08429081d027e02b875f03161e0a02bc0570656027c1c381e480af0da402b821d0336090405e409f86e60c5202bc0570322027c20d405780ae02ac10e819b065603640978051048e241c1d440d9815608740cd832b01ce0c441c383a881570cac201824900a2241c06c4057822a0cac3e8805708b211c4071839f0ee602ac3bf405781c60cac02b80eb0572092c24440eb82b2015c14f811501c60cac1d4890706e60dd4028848f0492094c10c831106260aa409380eb001e028c2f2852b0c56122423f83f681d7009442184410842107c315405780ae045419580eb070e100c0738219113103ae08a832b0fa102ae0ac85eb06560f3c48080cf0fe60c643fc88d50bb602ac00740e38656038c159824908360c3c1d440e38bba038c123831c81c70144483832b01b3106c1d440bd86560ea2037c419082a0faa032c06506be1e7c002871b017a1d5c1bf82d101b2) (ReplayFast.packedGroup 6 0xbd200bc02f0ece027c0c5879e8027004c00b81308027005c00985030a3a001c3988565000a1c6c00e876703161e7c0bc80270eae18a40108627093a22dc1658595015a2a6c433401d8e360cbc00e82cd053204d200ec71b065e1ef200bc0050e36005c03d8766802f005c002871b0716022c00e8757004f0c940ca401d8026147400b838b0116001c39885650a0605e41568613000a1c6c16d89ad079a0b2c0e2802104c21dcc00e8355103e09ac1a1881b0c56097c12c800f027e2a5c207813d083e155c1fe40218e360b2c0e2861305b6001c398877f0bfe00741aa8343103607340ec800e803b1f1c16282c70cc61ac41a982a4802f194c4f8818b0ecd0016013879d00420014009c0170f21001600387310bd6159400287670a062cf40198757002607440ea803b003a1e7a01dc0070e6217ac107825b0cc626b401b85650b66236c056810b134a0a740f240338a06001c39885eb0aca00143b38321141627d412781d1015a1e7c2928527162e165420c86270c56194c24e8069139222dc46783fb0cde292c15d4021804e1e744ce80050ece00cc02086270c560e8c24e802108c202b459c8a388043001c39880270f3a00ec3ab80050ece010431386530bde008449b88490f3e1e4459e817d0c5612744cf804b019e075c3bf80fb088a17342e8801303aa19840c684bf07c6122c4bf4041804e1e744ce84ff0f3a00143b383a50c4600aa019c0070e62009c3ce803b0eae17bc01089370f222cf40e880130a0217440208033066e16543bf835d0089004e0038731167a00143b385250b2a2124313862b00661e7c329849d0baa112c0be806900260662020c99d05d607440038731004e1e7401d87570bde008449b8791167a179422280330b2a0d74022877f08a22852019c0050ece001c39888490c4e18ac3cf8653093a05f44cf846100d205ec516804a8043009c3ce803b0eae00143b382b5004200cc43681d908aa1dfc2d281d70c4d00ce0028767004e1e7401d875700420ad44ce88db015a0bb42f2802f088a147423183b30a6a1184019827508a21dfa017c65302610086003873106760cdc3cf877f005e075c010403b800a1d9c1778080804f00143b380270eae00ec1778613082201043cf848f03861d9c0d586090bd21044003873106420b244dc893705ee09cc0e881eb029a05540a1842f08860294043831b06321dfc102835503220a0411c8639050a064a020c2c906420dd450e83bd044e050c569880d11820ea201dc0070e6215940138757059200143b3832113721e442818b3d0076219c2cb859900a207ac0fd800f012201042518485079501062f585650d5e1ecc35582090a860a040204051800a1d9c0138a0b0ead010611c8a4b055500ee0028767004e1d5c19080f0804f001400387310bde009c2b2820f006e00ec1ef803f04f2044414d81d1050a01043c880510326034c02e87c280a300fc03f808311360fc405683b30fb622d2020c183076e03aa01dc0070e6217bc107856504b600dc01d87c7038e0bfc162854501aa034c1e881e50d8e0a1402886608077001c39885ef041e159401b828d00760354069805101a207a43c88039047a01fc020810880a300140478a0300fe064a01dc20f04b60c14162803b15762934330403b851a1ae436380050ba615141e886bf0c6a059c1b24027800a1d9c01d81ab004e1274015c1c30525009e01d80070e6200ac3cf80050ece17bc17c80fb00a21dcc02284010efe0cdc22e849300b6032c598802680b7117419b81ab05f2030c229837d08ea1f5c07784bf029e2304479844306aa127a013c49314aa0bd401380f480a3001c39881830f2207f406f8041815a20ca01dc0070e6200ac3cf8609000a1d9c253896d0b2a01043b9818300761e4456981fd055e12bc13f40418f3e03ec020877f0bde129c003860907f20be402d84610baa0e6c028405b81f601043bf84a7133e182400387310bde0fe405b804b019e03f45628121097e0f8c2f1805b0f2224dc0df404b959205ec0c282fe807716540038731094e184c0c18791056a07f406f8535095e02b40a68155092a1292015c005000e1cc4317833b00961dcc4ee803f012e00ec3bf80d50d7e23b408380b702ba00ac564817b047a0bfc14186ba80571afc25f80050ece10b4015899a8077001c398804b0ee600fc04b89dd000a1d9c01d81ab085a112403b83b902360fc424e816a812f02c44754077800a1d9c21684490056001c398803f0bde025c03b83790499025e4cc835500ba0ebc0bd810080570af4015403b800e1cc40258773007e277419d80050bde03ec253848b1462267c0c1811b0f220ad404b83cd07da00ec1d9817b01b208f40e885350b2a0a24009c0131331025e17c80fb0926179402dc44508a60702025c0050bde10040254051894e267c2f780070e6200143c88937167a05940ab81f70a4201a40bd80991331012e3b382f9000e04ac1b78291036a06bc4ae8137041a05cc207800b1182003c0fd888a808b03540928901058a0b1c1e9810f0d8e23b401a866080570dbc0c3402580560f340d4401d8256212200ac51912a9001e028871b01da001c3a281c30e05001e028871b017a1d5c15f80b905ce02f43ab82bf05ca074400a879d07160acc00b88bb00b60d443c8840f0d6204ec2598007011a02440124015802a)))) (q (q (ReplayFast.packedGroup 6 0x464079412b811613fa018c033006100561128111002a103a075c9dd0039031600d81f080ff00743ab87730e3600fc584807e80b30c8c02c4019818a006201dc03b0031010e02180ea80b7016c00c405380a60062008c011003100860108018825307fc00c412583ea0062036c04300d9048e43880188243094400c411d8b4e006208dc1fd0031045e0fc8018822b0e5c00c411384ee0062088c1ed0031043e4ed8018801b003400c405980b20062086c6f70031042e579801882130eb400c4107895e0062082c27d0031040615a801881ef0f6c00c40f387620062077c2df0031039e1eb801881cb0e1400c40dd876a006206bc3e9003101ce039801881a708a400c40d18086166a064ca2f0031031e299801881870f0c00c40bf8b520062059c52f0031028629a8018813b14dc00c40998a22006204ac3c1003101d62bb801880a320cc00c40438a3a006201ac5b10469006e0cb81a711820db403a8259012a09ea00cc05d003203bc04c40198032007400d818b0eae010c01a80ba808700743c88043119602ea021c0bb0036014402785e90f22006400e856b0316027448e80b306a21ac434580430cc5026600c879c8113002c007881d0272104c03080a08087081c16280dc8033006c0c587670086007402884a70f22006c2f4856b126216642cb86090c3e062c06380190111010e0288099008502860d3814c8087014400d85e90f22182425383f90c3e24c42cc859703160d3c02884a70036062c35986b50cd21a5c26181210086063a028c05d0356006c0c580a10c26014413280bb800a1d12050c0170f3900d601a8790813f0adc460813706da0322044c0d701110266034801a81132cd407b407f8bd20afc02280b501cd006e002801a80330edc00c401b8e8a006c03f80890f2102560a08346811300740ed856b029501fe02e807f0e360254079407f803a006c118805d071601fc3858339010f0b4402082b7034e038203fc745003601740d1838b04ce006c02e81a30c2602541d780510489006e02e809f003601fc00580e514020adc0d3805e80ff01744ef80988037006c3ce40358ad6076c01a401b803600743c8805d13be1d14050871a803701740438791003a15ac4ef809f00fe1d1408080bb0166006c22d845f077602fc25984bb081e041404440bf822e18b4246859514861492043c05d13be00c43c8801d010e1cdc3ea89be810f027c02e80370b5a025406880870e0902f64ef84fe81630b6406140a58bc20102050c0b9020101de168800b011e235c0e780770342010204fc01d00ba028405280d300ba02940508091013d029602e80a1020a029405885ad017e1d5a052c0a1013f0294460849e8113022404f80bc817f00dc04480be820b025402e40df835602840448095075e230405280be8133025406f404181320102080c1db04850106020807481fb002c58d40e58596039404c807480ef0264020807702a903d60a6892b0689017e0308155029a04ec09c8487129e017c27a40f383460ea44a688c081e303e407088c1073e04dc06440ef90f60b44119884112fa04dc09c800b04be026c460800f081e01840d384bb16fa22ea076c13b019605441b68271068d03ae4e888cd1111035e30484a10986035a072c2cb0081037e1658041013223040794087816202f40438176813720e4209409981321f22020c09b0081035e1fc812c80bf017c214841f08ed03160ff85a90961018e03180c502a9010612c83428077010401d40d38106024405f40d1812a02f2065c06102a103260a88269068d023e047893c818f02e40a488c8818704e457e408b8c5e022a060c62f058102fe323879e817b19143cf40b18c921e7a052c44d0f3d0286216879e813f0d643cf409b87021e7a04cc3830f3d02561b7879e81230dd43cf408f86fe1e7a044c33b0f3d021e2ff879e810718043cf40818bf6043a038c5fb024901660388058801b1474006402183da008203fc0070405014e2cf805280e301c41fa846707b101de030807480d706ac0254069871618240af40658f02013c3ac405d800a02fa02dc3c312150146002874500ca0142025c38b007900060ad8001009618d449940518e8a03e43ce404b812a2cdc2d985cb025218f2024c049142101160e982070f7228b4186404187860cd201dc33700750086111825712c10066253802108be077400c403b80d603940074035967a223c08e887c806718bc2474031865227140cd8371055e0eaa015c98905a206b2013c565041e17bc525823b050208e401a82ab03d22ae4355401d800e1cc2009c51904ba164a008c1fd0fe10016002801300221e7438d801d0ece0d7c3cf8297000e1cc43c889370062031c00580a10056003c2ca81fb00c6009c54f402b834a002c050802b001e11ec21f81fb00c610942074031893a06940154011802200743b34021894e250c41b40118f3a129c38d80070e620d7c3cf8021018e0a5c3c8800b0142003c00881fb00c60604013c3b3076e00c402687728043001c39884a70ab615ac2b289370ade277419d82b502d2293c0fe86f70a6611541d9800f115a0b34513877e8027005c002871b002601ec313808b0066028401340138026001438d80070e62165404489eb142a01ec3b3818b0f3e0cec0108027006707ec06488da804f2cc40638a3880430b3c0608455078a) (q (ReplayFast.packedGroup 5 0x47402884ff05de002416a840f0792042403980a70152028c4e383a1029a0d9c0144025801e04a42078073076624343a2401f800600943d380250006032400180530236007a029c2c905de088402c8153064603944dd4025804a0172020c129143d0096012802b0005009602e8003004a0b444be808f008221ec207801901f900fe1c58086804b03fc012800312fa0da40d5810d127a103c21f8067013e05540a8896504fd0096012805d0092000c17782d106d2056402987470e3a1dd439980b90ade00fc44480cf063e081406c823d03a20a8c08680da80a701a405d40498006009402e8369021a24f406e840e804b01744be8002804707c404f83a906da01844c080ca8007000c00b800500ba008c00180de804700943a2800303560e2c011803d0eb1008e003800300461d1403587330eea06ac1c581e100921c7413781b7020a02c409140498ade0afc01f890f016a011404b89e68047008c012c0af00a5008e0038003004a1d1403581ab07160784011806d04de12740db88b7020a02b42058122804b000c1c5800706720094024871b0eb21ccc15f838b07be008c038806c809306ac1c580f103e1009607783df00921cdc3a3870b0c120094011873c80a70d7c39c4025888e035435f80251202132c1b083d302061b1c05b81bd01010146315810101ee108c06b402d8276067407a401182020044090810f084600b4028400380ba0014001404f818e02cc1d98595094e240c4b64003800602f401d879c8087025404e403b8e8a0e2c07c824501c2006c046810c8047002c0734003804604ac0014035857e17a405c817d016a1ee44d381d300860d844cc40238006008c08e81210c56189c080811b0022041c211802d02160e8c5a340238006047400180630eae013c3bf8035004500a6136805280470cdc01181110252003c229881d0211008e313862b020202840148423079200b4085802307460e9c01d88c080c71d5c027877f0006045c3a282bf01e6018c0e8888f0e35018e087849d02de03ac08080a1076601fa001c00300b900ee0748126800700140014035807603ca001c063021a000c062846700ca1e7407d806900de0e2c25385e9015600d2062c063021a0194062806f824a0acc096811480cb044c079406380c6000e001806900c9018e06980630346125400581e1129500d62f487470e6e1cec3908a410c1215bc097834f0d621a0435b86c307aa23740378a0f15da00d436c406388a20cdc06981010346018c08f40d381da127408c85951262034a097c9530e8d03b608c808d82760234076412d805209fa08cc113018b0ce401980c481e70cdc08080ef06d6) (ReplayFast.packedGroup 4 0x1c6c05c88b7093a25f4006400f8036000c005811d021e12cc25d801100b6008c007840f05a6008406080128047181c5ba401f81720474087849d096612ec38f846503a20ecc00880a08037007438d8745006a1d5a00bc0030122020c18b400b800a1e7400581ab00961d12005c0170016235c04480c3009a010200bc005002e0da449e897d021a006600f840e802f1e7400b833900460e2c07c803d0032043400d40238006005c19c83df07161cdc3858721006e16b4012802303a2009a012c003034e006c012836d021a023411681cb1251008e0f88029021a008c243842b084609fc0508033056e0292014c4a70716123401680ad100a2b8c1a780e30b0605d2012c1a7032e2b4c1b688c101250066046801b0045005e1598125002e000c03a804f0bc2004409d8018803f006c00440198692104c0d98054802f049403a80bf0085005600185eb0aca02d4022820f006e24cc58f825b00fa058c46686610cc600e40c486b9047a109c2d7836480230264207400986d20b44420887b0f92026c09c88c100be00640664003803e004400f811d002a000c00480170c4e022c03b4015800600ac004c01f00060bbc042871b00121ce41688109088a245c24e810e8013007c00180490e36043c24e84b30976002401282d30029002608784bb0966))) (q (ReplayFast.packedGroup 3 0xc006800b000e0e64007873300061d6407d85f10716068c000849d04dd003e1c580f903460992006c74700161cec07d838b000e003c19484e30019003e0018721094e158c4988737006e083c2d985af000617c430484a707f202ac03c841d01a100260098011000e003c034871d0e6602e444d817f06d225f449e8009081d004e3a384a712621654008836912fa24f400c40118176001c03487590e3a00d4399400f801601a43ba400d80061cec023873c8017002c017800d00f6003421d800d001602f400185eb01f6002c1c5810f0e8a12743ab801d0aca0002006c00b005e001400580bd001e006c005877f0e8a) (q (ReplayFast.packedGroup 2 0xe00380010e8a000c07d800b07161d5c00e877301d62c7c01b820f12660a340b1807906ca1aec35e88dd086e1b5c1e781e6800f00040038745007e1e72003c38b0eae1e743a2801d002a1c6a000c0070e8a002407d843b0006007400580eb021e12742f8838b00021d5a004c745003e1c6a003c0090062) (ReplayFast.packedGroup 1 0xba001401d8001005e1e72000c003000202f2001c001000e000c02b8329002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450098 : (runProg 6 (evenMask 217) (s2450098,get4 s2450098 0) p2450098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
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
  intro h3 h14 h22 h28 h44 h56 h58 h60 h64 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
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
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u86 := (R (R (R Z4013 u22 22) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450098 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z910,Z1869,(R u121 Z3038 121)⟩,⟨(R u7 Z343 7),(R u7 Z1135 7),Z2254,Z3388⟩,⟨Z551,(R (R Z1363 u28 28) u155 155),Z2488,Z3825⟩,⟨Z764,(R u93 Z1594 93),Z2700,Z4145⟩⟩,⟨⟨(R u65 Z64 65),Z952,(R u101 Z1934 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z421 65),Z1177,Z2332,Z3500⟩,⟨Z589,Z1421,Z2560,Z3981⟩,⟨(R u78 Z795 78),Z1642,(R u86 Z2786 86),Z4167⟩⟩,⟨⟨(R Z162 u3 3),Z997,(R (R Z2058 u103 103) u120 120),Z3247⟩,⟨Z469,(R u57 Z1244 57),Z2383,Z3632⟩,⟨(R u78 Z680 78),(R (R u93 Z1494 93) u94 94),(R Z2615 u179 179),Z4028⟩,⟨(R Z833 u145 145),Z1750,(R (R Z2857 u103 103) u120 120),(R Z833 u145 145)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R u93 Z1060 93),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3319⟩,⟨Z520,Z1305,(R Z2432 u103 103),Z3742⟩,⟨(R u7 Z720 7),Z1571,Z2651,Z4072⟩,⟨(R Z887 u22 22),Z1819,(R u121 Z2943 121),(R Z887 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z921,(R u101 Z1891 101),(R u57 Z3106 57)⟩,⟨(R u71 Z366 71),(R u7 Z1146 7),(R (R Z2270 u106 106) u124 124),Z3424⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1372,(R u57 Z2499 57),Z3940⟩,⟨Z776,Z1604,(R u37 Z2712 37),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R Z964 u67 67),(R u101 Z1939 101),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u65 Z431 65),(R (R Z1205 u22 22) u56 56),Z2343,Z3545⟩,⟨Z594,Z1426,(R (R Z2567 u58 58) u178 178),Z3991⟩,⟨(R u78 Z799 78),(R Z1653 u94 94),(R u86 Z2798 86),(R u78 Z799 78)⟩⟩,⟨⟨Z179,Z1017,(R u57 (R u42 Z2070 42) 57),(R Z3261 u125 125)⟩,⟨Z480,(R u121 Z1265 121),Z2392,Z3645⟩,⟨(R u78 Z691 78),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2626,Z4033⟩,⟨(R u65 Z849 65),(R (R Z1760 u97 97) u106 106),(R u57 Z2922 57),(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z304 7),(R u86 Z1105 86),Z2185,Z3324⟩,⟨Z526,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3753⟩,⟨(R Z728 u143 143),(R u93 Z1580 93),(R u60 Z2661 60),Z4077⟩,⟨Z894,Z1837,(R u60 (R u57 Z3000 57) 60),Z894⟩⟩⟩,⟨⟨⟨Z35,Z928,(R u37 Z1906 37),(R u57 Z3117 57)⟩,⟨Z387,(R u71 Z1163 71),(R u101 Z2304 101),Z3449⟩,⟨Z577,Z1384,(R u121 Z2519 121),Z3948⟩,⟨(R Z780 u14 14),Z1614,(R u101 Z2745 101),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z87,Z970,Z2011,Z3226⟩,⟨(R u42 Z444 42),Z1213,(R u78 Z2359 78),Z3601⟩,⟨Z598,Z1434,Z2590,(R (R Z3995 u56 56) u120 120)⟩,⟨Z803,(R Z1658 u94 94),Z2821,Z803⟩⟩,⟨⟨Z184,Z1021,(R u121 Z2102 121),Z3300⟩,⟨Z496,(R u121 (R u93 Z1274 93) 121),(R Z2408 u39 39),Z3663⟩,⟨(R (R u78 Z702 78) u94 94),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2642,Z4043⟩,⟨Z864,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2926 57),Z864⟩⟩,⟨⟨(R u71 Z321 71),(R u86 Z1112 86),(R (R Z2194 u44 44) u171 171),Z3351⟩,⟨Z535,(R (R Z1336 u94 94) u122 122),Z2464,Z3757⟩,⟨(R u71 Z740 71),Z1584,Z2676,Z4109⟩,⟨(R u86 Z901 86),(R (R Z1844 u44 44) u164 164),(R u57 Z3010 57),(R u86 Z901 86)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z945,(R u37 Z1911 37),Z3178⟩,⟨(R u1 Z401 1),(R u71 Z1171 71),(R u101 Z2317 101),Z3488⟩,⟨Z582,Z1390,(R u121 Z2532 121),Z3955⟩,⟨(R u78 Z788 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2770,Z4160⟩⟩,⟨⟨Z158,(R (R Z992 u28 28) u148 148),(R (R Z2034 u39 39) u56 56),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u42 Z456 42),Z1225,(R u78 Z2371 78),Z3608⟩,⟨(R u93 (R u78 Z631 78) 93),(R Z1444 u124 124),Z2594,Z4019⟩,⟨(R u1 Z814 1),(R u42 Z1727 42),Z2850,(R u1 Z814 1)⟩⟩,⟨⟨(R Z189 u67 67),(R u93 (R u86 Z1051 86) 93),(R u42 Z2124 42),(R (R Z3315 u120 120) u124 124)⟩,⟨Z512,(R u121 (R u93 Z1280 93) 121),Z2418,Z3670⟩,⟨(R u7 Z710 7),Z1559,Z2646,Z4048⟩,⟨Z878,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2936 121),Z878⟩⟩,⟨⟨(R u7 Z339 7),(R (R u86 Z1124 86) u94 94),Z2219,Z3382⟩,⟨(R Z545 u67 67),Z1341,Z2483,Z3821⟩,⟨(R u71 Z748 71),Z1589,(R (R Z2694 u120 120) u124 124),Z4140⟩,⟨Z906,Z1861,(R u57 Z3014 57),Z906⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z914,Z1870,(R u121 Z3039 121)⟩,⟨(R u7 Z344 7),(R u7 Z1137 7),Z2256,Z3390⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1364 u28 28) u155 155),(R u57 Z2490 57),Z3854⟩,⟨Z765,(R u93 Z1595 93),(R u37 Z2703 37),Z4146⟩⟩,⟨⟨(R u65 Z65 65),Z954,(R u101 Z1936 101),Z3198⟩,⟨(R u65 Z422 65),Z1182,(R u42 Z2335 42),Z3501⟩,⟨Z591,Z1422,(R (R Z2562 u58 58) u178 178),Z3982⟩,⟨(R u78 Z796 78),Z1650,(R u86 Z2788 86),(R u78 Z796 78)⟩⟩,⟨⟨(R Z163 u3 3),Z998,(R (R Z2061 u103 103) u120 120),(R Z3258 u125 125)⟩,⟨(R u78 Z472 78),(R u57 Z1245 57),Z2385,Z3633⟩,⟨(R u78 Z682 78),(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z2616 u179 179),Z4029⟩,⟨(R u65 Z840 65),Z1754,(R u57 Z2919 57),(R u65 Z840 65)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R u93 Z1064 93),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3321⟩,⟨Z522,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2434 u103 103),Z3745⟩,⟨(R u7 Z722 7),Z1572,(R u60 Z2655 60),Z4073⟩,⟨(R Z889 u22 22),Z1822,(R u121 Z2944 121),(R Z889 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z922,(R u101 Z1892 101),(R u57 Z3110 57)⟩,⟨(R u71 Z368 71),(R u7 Z1148 7),(R (R Z2275 u106 106) u124 124),Z3425⟩,⟨Z574,Z1373,(R u57 Z2503 57),Z3942⟩,⟨Z777,Z1606,(R u101 Z2729 101),Z4151⟩⟩,⟨⟨(R u65 Z69 65),(R Z966 u67 67),(R u101 Z1940 101),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z436,(R (R Z1206 u22 22) u56 56),(R u42 Z2346 42),Z3546⟩,⟨Z595,Z1428,Z2568,Z3992⟩,⟨(R u78 Z800 78),(R Z1654 u94 94),(R u86 Z2799 86),(R u78 Z800 78)⟩⟩,⟨⟨Z181,Z1018,(R u57 (R u42 Z2074 42) 57),(R Z3263 u125 125)⟩,⟨(R u78 Z483 78),(R u121 (R u93 Z1268 93) 121),Z2401,Z3647⟩,⟨(R u78 Z696 78),(R (R u93 Z1499 93) u125 125),Z2627,Z4035⟩,⟨(R u65 Z851 65),(R (R Z1763 u97 97) u106 106),(R u57 Z2923 57),(R u65 Z851 65)⟩⟩,⟨⟨(R u7 Z314 7),(R u86 Z1106 86),Z2188,Z3325⟩,⟨Z529,Z1316,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u71 Z733 71),(R u93 Z1581 93),(R u60 Z2662 60),Z4078⟩,⟨(R u86 Z895 86),(R (R Z1839 u44 44) u164 164),(R u60 (R u57 Z3001 57) 60),(R u86 Z895 86)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z938 u3 3),(R u37 Z1907 37),Z3158⟩,⟨(R u1 Z389 1),(R u71 Z1165 71),(R u101 Z2307 101),Z3469⟩,⟨Z578,Z1385,(R u121 Z2523 121),Z3952⟩,⟨(R Z782 u14 14),Z1620,(R Z2748 u125 125),Z4156⟩⟩,⟨⟨Z141,Z971,Z2022,Z3227⟩,⟨(R u42 Z450 42),(R u86 Z1219 86),(R u78 Z2365 78),Z3602⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1437,(R Z2591 u122 122),Z3997⟩,⟨Z804,Z1712,Z2824,Z804⟩⟩,⟨⟨Z185,Z1022,(R u121 Z2106 121),Z3306⟩,⟨Z499,(R u121 Z1276 121),Z2409,Z3665⟩,⟨(R (R u78 Z703 78) u94 94),(R (R (R Z1525 u14 14) u22 22) u29 29),Z2643,Z4044⟩,⟨Z866,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2927 57),Z866⟩⟩,⟨⟨(R u71 Z330 71),(R u86 Z1114 86),(R (R Z2195 u44 44) u171 171),Z3352⟩,⟨Z538,(R (R Z1337 u94 94) u122 122),Z2473,Z3810⟩,⟨(R u71 Z742 71),Z1585,Z2677,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u86 Z902 86),Z1847,(R u57 Z3011 57),(R u86 Z902 86)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z947,(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z410 u137 137),(R u71 Z1172 71),(R Z2325 u125 125),Z3489⟩,⟨Z583,Z1391,(R Z2537 u97 97),(R (R Z3956 u56 56) u120 120)⟩,⟨Z790,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2776 u22 22) u56 56),Z4161⟩⟩,⟨⟨Z159,(R (R Z994 u28 28) u148 148),(R (R Z2035 u39 39) u56 56),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u42 Z460 42),(R Z1233 u120 120),(R u78 Z2375 78),Z3610⟩,⟨(R u93 (R u78 Z635 78) 93),(R Z1445 u124 124),Z2600,Z4022⟩,⟨(R u1 Z821 1),(R u42 Z1729 42),(R (R Z2853 u103 103) u120 120),(R u1 Z821 1)⟩⟩,⟨⟨(R Z190 u67 67),(R u93 (R u86 Z1054 86) 93),(R u42 Z2126 42),(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z514 u3 3),Z1288,Z2420,Z3689⟩,⟨(R u7 Z713 7),Z1560,Z2647,Z4049⟩,⟨Z879,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2937 121),Z879⟩⟩,⟨⟨(R u7 Z340 7),(R (R u86 Z1126 86) u94 94),Z2220,Z3384⟩,⟨Z546,Z1353,Z2484,Z3822⟩,⟨(R u71 Z749 71),(R u93 Z1590 93),(R (R Z2695 u120 120) u124 124),Z4141⟩,⟨(R u86 Z907 86),Z1866,(R u57 Z3015 57),(R u86 Z907 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z917,(R u37 Z1876 37),(R u121 Z3040 121)⟩,⟨(R u71 Z361 71),(R u7 Z1139 7),Z2258,Z3413⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1365 u28 28) u155 155),(R u57 Z2493 57),Z3866⟩,⟨Z768,Z1597,(R u37 Z2706 37),Z4147⟩⟩,⟨⟨(R u65 Z66 65),Z958,(R u101 Z1937 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z424 65),Z1187,(R u42 Z2340 42),Z3505⟩,⟨Z592,Z1423,(R (R Z2563 u58 58) u178 178),Z3984⟩,⟨(R u78 Z797 78),Z1651,Z2796,(R u78 Z797 78)⟩⟩,⟨⟨(R Z164 u3 3),Z1001,Z2064,(R Z3259 u125 125)⟩,⟨(R u78 Z477 78),(R u57 Z1250 57),Z2388,Z3635⟩,⟨(R u78 Z685 78),(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2618 u179 179),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u65 Z843 65),Z1757,(R u57 Z2920 57),(R u65 Z843 65)⟩⟩,⟨⟨(R u78 Z291 78),(R u93 Z1067 93),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3322⟩,⟨Z523,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2435,Z3746⟩,⟨(R u7 Z723 7),(R Z1577 u29 29),(R u60 Z2656 60),Z4074⟩,⟨(R u86 Z891 86),Z1825,(R (R (R u121 Z2945 121) u122 122) u125 125),(R u86 Z891 86)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z924,(R u101 Z1901 101),(R u57 Z3111 57)⟩,⟨(R u71 Z370 71),(R u7 Z1149 7),Z2276,Z3427⟩,⟨Z575,Z1374,(R u57 Z2506 57),Z3943⟩,⟨Z778,Z1608,(R u101 Z2736 101),Z4152⟩⟩,⟨⟨(R u65 Z70 65),(R Z967 u67 67),(R u101 Z1941 101),(R (R Z3210 u94 94) u122 122)⟩,⟨Z440,(R u86 Z1209 86),(R Z2353 u14 14),Z3547⟩,⟨Z596,Z1431,(R Z2588 u122 122),Z3993⟩,⟨Z801,(R Z1655 u94 94),Z2806,Z801⟩⟩,⟨⟨Z182,Z1019,(R u57 Z2076 57),Z3293⟩,⟨(R Z490 u106 106),(R u121 Z1270 121),(R Z2404 u39 39),Z3651⟩,⟨(R (R u78 Z699 78) u94 94),Z1513,Z2639,Z4038⟩,⟨(R u65 Z856 65),Z1765,(R u57 Z2924 57),(R u65 Z856 65)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u86 Z1108 86),(R (R Z2191 u44 44) u171 171),Z3327⟩,⟨Z531,Z1317,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3755⟩,⟨(R u71 Z736 71),(R u93 Z1582 93),Z2663,Z4106⟩,⟨(R u86 Z897 86),(R (R Z1842 u44 44) u164 164),(R u60 (R u57 Z3002 57) 60),(R u86 Z897 86)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z940 u3 3),(R u37 Z1908 37),Z3166⟩,⟨(R u1 Z395 1),(R u71 Z1167 71),(R u101 Z2311 101),Z3471⟩,⟨Z579,Z1388,(R u121 Z2525 121),Z3953⟩,⟨(R u78 Z785 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2753,Z4157⟩⟩,⟨⟨Z155,Z982,Z2026,Z3231⟩,⟨Z454,(R u86 Z1220 86),Z2369,Z3603⟩,⟨(R u78 Z626 78),(R Z1442 u124 124),(R Z2592 u122 122),Z3998⟩,⟨Z809,(R u42 Z1723 42),(R (R Z2829 u39 39) u56 56),Z809⟩⟩,⟨⟨Z186,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u121 Z2109 121),(R (R Z3311 u120 120) u124 124)⟩,⟨Z503,(R u121 Z1277 121),Z2411,Z3666⟩,⟨(R (R u78 Z704 78) u94 94),Z1553,Z2644,Z4045⟩,⟨Z868,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2928 57),Z868⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u86 Z1121 86),Z2217,Z3353⟩,⟨(R Z540 u67 67),(R (R Z1339 u94 94) u122 122),Z2475,Z3816⟩,⟨(R u71 Z745 71),Z1586,Z2683,Z4112⟩,⟨(R u86 Z903 86),Z1853,(R u57 Z3012 57),(R u86 Z903 86)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z948,(R u101 Z1932 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z415 65),(R u71 Z1174 71),Z2329,Z3491⟩,⟨Z586,Z1392,Z2541,Z3958⟩,⟨Z791,Z1639,(R (R Z2777 u22 22) u56 56),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z160,(R (R Z995 u28 28) u148 148),Z2052,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z461 u14 14),Z1235,(R Z2376 u106 106),Z3611⟩,⟨(R u93 Z637 93),(R Z1446 u124 124),Z2606,Z4026⟩,⟨(R u1 Z827 1),(R u42 Z1732 42),(R (R Z2855 u103 103) u120 120),(R u1 Z827 1)⟩⟩,⟨⟨(R u78 Z284 78),(R u86 Z1056 86),(R u42 Z2135 42),Z3317⟩,⟨(R Z515 u3 3),Z1293,Z2427,Z3690⟩,⟨(R u7 Z714 7),Z1562,(R u60 Z2649 60),Z4067⟩,⟨Z880,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2938 121),Z880⟩⟩,⟨⟨(R u7 Z341 7),(R (R u86 Z1127 86) u94 94),Z2221,Z3385⟩,⟨Z547,Z1358,Z2485,Z3823⟩,⟨(R u71 Z751 71),(R u93 Z1591 93),(R (R Z2698 u120 120) u124 124),Z4142⟩,⟨(R u86 Z908 86),Z1867,(R u121 Z3036 121),(R u86 Z908 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z919,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3041 121)⟩,⟨(R u71 Z365 71),(R u7 Z1143 7),Z2267,Z3417⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1366 u28 28) u155 155),(R u57 Z2497 57),Z3868⟩,⟨Z775,Z1598,(R u37 Z2710 37),Z4148⟩⟩,⟨⟨(R u65 Z67 65),Z961,(R u101 Z1938 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u65 Z428 65),Z1199,(R u42 Z2341 42),Z3524⟩,⟨Z593,Z1425,(R (R Z2565 u58 58) u178 178),Z3987⟩,⟨(R u78 Z798 78),Z1652,(R u86 Z2797 86),(R u78 Z798 78)⟩⟩,⟨⟨Z178,Z1002,(R u57 (R u42 Z2067 42) 57),(R Z3260 u125 125)⟩,⟨(R u78 Z478 78),(R u57 Z1251 57),Z2389,Z3644⟩,⟨(R u78 Z687 78),(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2619 u179 179),Z4032⟩,⟨(R u65 Z847 65),(R (R Z1759 u97 97) u106 106),(R u57 Z2921 57),(R u65 Z847 65)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R u86 Z1103 86),Z2170,Z3323⟩,⟨Z525,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2439,Z3752⟩,⟨(R u7 Z725 7),(R Z1579 u29 29),Z2657,(R (R Z4075 u56 56) u120 120)⟩,⟨Z892,Z1831,Z2999,Z892⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3116 57)⟩,⟨Z386,(R u71 Z1161 71),(R u37 Z2278 37),Z3430⟩,⟨Z576,Z1378,(R u121 Z2516 121),Z3945⟩,⟨(R Z779 u14 14),Z1609,(R u101 Z2742 101),Z4153⟩⟩,⟨⟨(R u65 Z71 65),(R Z969 u67 67),Z1957,Z3211⟩,⟨Z443,(R u86 Z1210 86),Z2358,Z3599⟩,⟨Z597,Z1432,(R Z2589 u122 122),Z3994⟩,⟨Z802,(R Z1656 u94 94),Z2817,Z802⟩⟩,⟨⟨Z183,Z1020,(R u57 Z2080 57),Z3294⟩,⟨Z493,(R u121 Z1271 121),(R Z2406 u39 39),Z3661⟩,⟨(R (R u78 Z701 78) u94 94),(R (R (R Z1521 u14 14) u22 22) u29 29),Z2641,Z4042⟩,⟨Z859,Z1773,(R u57 Z2925 57),Z859⟩⟩,⟨⟨(R u71 Z320 71),(R u86 Z1109 86),(R (R Z2193 u44 44) u171 171),Z3328⟩,⟨Z532,Z1328,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u71 Z739 71),(R u93 Z1583 93),(R u60 Z2667 60),Z4107⟩,⟨Z899,(R (R Z1843 u44 44) u164 164),(R u60 (R u57 Z3003 57) 60),Z899⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z942 u3 3),(R u37 Z1910 37),Z3167⟩,⟨(R u1 Z398 1),(R u71 Z1169 71),(R u101 Z2313 101),Z3473⟩,⟨Z581,Z1389,(R u121 Z2529 121),Z3954⟩,⟨(R u78 Z787 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2758,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z157,(R (R Z991 u28 28) u148 148),Z2029,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u42 Z455 42),(R u86 Z1222 86),(R u78 Z2370 78),Z3604⟩,⟨(R u93 (R u78 Z628 78) 93),(R Z1443 u124 124),(R Z2593 u122 122),Z4017⟩,⟨Z811,(R u42 Z1726 42),Z2843,Z811⟩⟩,⟨⟨Z187,(R u86 Z1050 86),(R (R Z2112 u97 97) u106 106),(R (R Z3312 u120 120) u124 124)⟩,⟨Z509,(R u121 (R u93 Z1279 93) 121),Z2414,Z3668⟩,⟨(R u7 Z707 7),Z1558,Z2645,(R (R Z4046 u56 56) u120 120)⟩,⟨Z873,Z1799,(R (R (R u57 Z2929 57) u58 58) u185 185),Z873⟩⟩,⟨⟨Z334,(R (R u86 Z1123 86) u94 94),Z2218,Z3359⟩,⟨(R Z541 u67 67),(R (R Z1340 u94 94) u122 122),Z2480,Z3820⟩,⟨(R u71 Z746 71),Z1588,Z2689,Z4113⟩,⟨Z904,Z1854,(R u57 Z3013 57),Z904⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z950,(R u101 Z1933 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z418 65),(R u71 Z1175 71),(R u42 Z2330 42),Z3495⟩,⟨Z588,Z1393,Z2551,Z3959⟩,⟨Z794,Z1641,Z2784,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z161,(R (R Z996 u28 28) u148 148),Z2055,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u78 Z467 78),(R u57 Z1239 57),Z2382,Z3613⟩,⟨(R u93 Z644 93),(R u93 Z1487 93),Z2613,Z4027⟩,⟨(R u1 Z828 1),(R Z1735 u33 33),(R (R Z2856 u103 103) u120 120),(R u1 Z828 1)⟩⟩,⟨⟨(R u86 Z285 86),(R u93 (R u86 Z1058 86) 93),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3318⟩,⟨(R Z519 u3 3),Z1294,(R Z2430 u103 103),Z3696⟩,⟨(R u7 Z716 7),Z1563,Z2650,Z4071⟩,⟨Z884,Z1818,(R u121 Z2942 121),Z884⟩⟩,⟨⟨(R u7 Z342 7),(R (R u86 Z1128 86) u94 94),Z2222,Z3386⟩,⟨Z548,(R (R Z1362 u28 28) u155 155),Z2487,Z3824⟩,⟨Z758,(R u93 Z1592 93),(R (R Z2699 u120 120) u124 124),(R (R Z4143 u56 56) u120 120)⟩,⟨(R u86 Z909 86),Z1868,(R u121 Z3037 121),(R u86 Z909 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450098 ok2450098)
