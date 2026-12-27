import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2486805 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172054) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452267) (lf 66526963769369) (lf 16980549869)) (node (lf 1466515) (lf 864792845495894168) (lf 53332690051105) (lf 3350935)) (node (lf 1319069) (lf 565315) (lf 7047258153) (lf 125354526933016)) (node (lf 15302230178) (lf 647239) (lf 1007735) (lf 105565599039546))) (node (node (node (lf 1122439) (lf 138553901154406) (lf 1122439) (lf 1122439)) (lf 106114751783081) (lf 14967070931) (lf 1040509)) (node (lf 47830433718291) (lf 16980074669) (lf 106993846205060452603936802) (lf 3342703)) (node (lf 14966579351) (lf 55531042021381) (lf 16040960235) (lf 125354795368476)) (node (lf 127005875314855) (lf 5839167571) (lf 1859795) (lf 13893107776))) (node (node (lf 24740957888517) (lf 12282388627) (lf 68725718556749) (lf 8120967233)) (node (lf 18143619768329) (lf 69823350956087) (lf 130307766132933) (lf 1597575)) (node (lf 53330676293657) (lf 468422744456331272) (lf 7315497005) (lf 125355600674856)) (node (lf 97318121824393) (lf 119311307530437) (lf 8523800631) (lf 15302418532))) (node (node (lf 927837191354318982) (lf 7010591510958326464662) (lf 139103053717709) (lf 3260687)) (node (lf 32437673631771) (lf 140200551866551) (lf 1908841) (lf 16912539772)) (node (lf 2886000675) (lf 6241787981) (lf 8523735143) (lf 136350985551916)) (node (lf 1417261) (lf 66526426882133) (lf 8389615675) (lf 15302516836)))) (node (node (node (node (lf 1597587) (lf 16912449622) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 136903762026649) (lf 8523800639)) (node (lf 12013756563) (lf 279255615845777434) (lf 123710025179297) (lf 3195211)) (node (lf 4228128799) (lf 1614019) (lf 8121032745) (lf 139648178307096)) (node (lf 56627600613411) (lf 1695943) (lf 1007715) (lf 13893058618))) (node (node (node (lf 1140924421) (lf 139654889193596) (lf 1140924421) (lf 1140924421)) (lf 106114751733905) (lf 9224371956933029675162) (lf 8523817025)) (node (lf 30238650327059) (lf 16980123805) (lf 15772475619) (lf 10200743943)) (node (lf 18144022470681) (lf 125358017388738) (lf 16040943787) (lf 139648446742556)) (node (lf 8486285992611741450374) (lf 5839151123) (lf 16980582645) (lf 125357211287616))) (node (node (lf 9887797121270329483268) (lf 1499191) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 48380659310600) (lf 69823216705567) (lf 1892455) (lf 14228185172)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 130307900350637) (lf 139649252048936)) (node (lf 15637881001) (lf 14832804037) (lf 2039929) (lf 16644595832))) (node (node (lf 2214731785) (lf 855785096552431766) (lf 53332690034775) (lf 3277079)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 57731273498665) (lf 92369177608216)) (node (lf 1466531) (lf 7315628109) (lf 140203773485231) (lf 105565330604086)) (node (lf 1417387) (lf 53332287348761) (lf 17114833147) (lf 16644694136)))) (node (node (node (node (lf 4630585349) (lf 136354475212896) (lf 4630585349) (lf 4630585349)) (lf 26941055115281) (lf 136354006204568) (lf 140204578824383)) (node (lf 14295474323) (lf 12819325107) (lf 1013431976446263456) (lf 3342667)) (node (lf 6375596055) (lf 1613893) (lf 136904835899561) (lf 102265050841116)) (node (lf 56628540137507) (lf 663629) (lf 679987) (lf 125356808634426))) (node (node (lf 22541666230281) (lf 450611) (lf 68725718605909) (lf 1024121)) (node (lf 84023517438318590189256710) (lf 138550948757660) (lf 486445941139456068) (lf 11275395112)) (node (lf 18143888220177) (lf 5973270597) (lf 8389501035) (lf 105564391079976)) (node (lf 57177826205734) (lf 981901281160872082) (lf 16980549845) (lf 139650862661696))) (node (node (lf 1187975) (lf 531458844581576742) (lf 123709890977949) (lf 3350935)) (node (lf 119307817394327) (lf 96114251522628260181950494) (lf 4353927054535982366758) (lf 15033491552)) (node (lf 123705863938201) (lf 1925325) (lf 130307497500845) (lf 11543273516)) (node (lf 1400875) (lf 4353854988144777773126) (lf 136904835801273) (lf 17047249022))) (node (node (lf 14027071633) (lf 136902151184567) (lf 69825364418591) (lf 3326235)) (node (lf 981886983818403986) (lf 4362592305) (lf 8121032807) (lf 105563317338136)) (node (lf 15235080355) (lf 15906513101) (lf 909421) (lf 116560447045686)) (node (lf 7449485359) (lf 6510288981) (lf 17114816747) (lf 17047347326)))) (node (node (node (node (lf 73735) (lf 136354743648356) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 6241869851) (lf 140204511707326)) (node (lf 14228357272) (lf 12953542829) (lf 7181475939) (lf 3318163)) (node (lf 10671579287) (lf 5704818693) (lf 136355080077480) (lf 13892812828)) (node (lf 100616656707747) (lf 123709085556881) (lf 2007219) (lf 139650460008506))) (node (node (lf 79790579942186610048679940) (lf 3959840803) (lf 68725987057749) (lf 1024065)) (node (lf 100615985488019) (lf 35738356244527) (lf 59380608049220) (lf 12214919222)) (node (lf 53328528777233) (lf 5436383241) (lf 7315693645) (lf 13892911144)) (node (lf 11879653543) (lf 50583441154130) (lf 8121147479) (lf 1597526))) (node (node (lf 1433735) (lf 101717107957927) (lf 123709890928797) (lf 3244301)) (node (lf 14564139161) (lf 106115691372703) (lf 1071984270166999238) (lf 15436144742)) (node (lf 123705863905425) (lf 1925339) (lf 1135037413930401964) (lf 11543429164)) (node (lf 10994736874783114616866) (lf 4353854987594686316566) (lf 1121530463204868280) (lf 1695830))) (node (node (lf 1812127763) (lf 106115288604825) (lf 140202699612319) (lf 3195179)) (node (lf 51129505521677) (lf 12953575585) (lf 860261) (lf 13892780056)) (node (lf 15369347235) (lf 14832738445) (lf 892977) (lf 126456051843126)) (node (lf 11879702695) (lf 5973385241) (lf 2072701) (lf 126458065109076))))) (node (node (node (node (node (lf 1204359) (lf 15301640278) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 8120901657) (lf 16980484317)) (node (lf 1728659) (lf 1116994424628641944) (lf 3579091739248066953248) (lf 3227973)) (node (lf 1286285) (lf 581699) (lf 991337) (lf 126454038577176)) (node (lf 15302230184) (lf 778319) (lf 974947) (lf 12482797626))) (node (node (node (lf 1237127) (lf 139653412798566) (lf 1237127) (lf 1237127)) (lf 106114751766697) (lf 14967070875) (lf 8523849793)) (node (lf 30238650343447) (lf 16980074653) (lf 15504023779) (lf 3252619)) (node (lf 14966841503) (lf 97926681115943859833552900) (lf 15906726115) (lf 126454307012636)) (node (lf 127005875298467) (lf 6107603027) (lf 1859763) (lf 116561118134336))) (node (node (lf 42333143932933) (lf 12550824099) (lf 51132995575837) (lf 794689)) (node (lf 48930482233353) (lf 34638576148527) (lf 15906709733) (lf 1105999)) (node (lf 87046200935750735069642768) (lf 468422745127436296) (lf 68726792429613) (lf 126455112319016)) (node (lf 128104984289447) (lf 14564368595) (lf 7986798679) (lf 15435874371))) (node (node (lf 1187857) (lf 855785096552530086) (lf 139103053717661) (lf 3326223)) (node (lf 32437539397651) (lf 140200551866543) (lf 7047274597) (lf 17046683655)) (node (lf 441380254091886627) (lf 7315529805) (lf 7449927727) (lf 138550008840236)) (node (lf 59376849494058) (lf 48934106603545) (lf 8523833403) (lf 15435874383)))) (node (node (node (node (lf 1597603) (lf 17046683734) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 136904298930329) (lf 8523604031)) (node (lf 14161240211) (lf 549473243359494186) (lf 1013431976714764496) (lf 3244363)) (node (lf 2080595991) (lf 1630403) (lf 136904835916005) (lf 92369446043676)) (node (lf 30239724216359) (lf 1827023) (lf 1007699) (lf 116560715481146))) (node (node (lf 22541666164741) (lf 864788446912544936) (lf 1810525) (lf 1040481)) (node (lf 47830836371475) (lf 16979959965) (lf 15504007331) (lf 10201653272)) (node (lf 35736342749213) (lf 6912925767) (lf 9224444023324234498218) (lf 94569274638376)) (node (lf 8486322024707295297670) (lf 14698586323) (lf 16712114405) (lf 126456722931776))) (node (node (lf 112711552868493) (lf 34638307581975) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 10805780631) (lf 69823216672815) (lf 4353927054535982596166) (lf 704519)) (node (lf 123705863954585) (lf 1695949) (lf 139104127639725) (lf 100067101294636)) (node (lf 15637749897) (lf 9003002018649834406084) (lf 66528373178456) (lf 16912449603))) (node (node (lf 2951695242168969035784) (lf 855784546461073558) (lf 69825498701911) (lf 3326231)) (node (lf 10404369013426501148690) (lf 7084410014100092207262) (lf 8121032807) (lf 94568200896536)) (node (lf 1859747) (lf 3984911095072614285324) (lf 140203773452463) (lf 12214362166)) (node (lf 1417357) (lf 8120901719) (lf 16980599019) (lf 16912449615)))) (node (node (node (node (lf 4630618117) (lf 138553498501216) (lf 4630618117) (lf 4630618117)) (lf 3288703017) (lf 1794139) (lf 140204578693311)) (node (lf 14295474329) (lf 12819325099) (lf 1013430876934635680) (lf 3277149)) (node (lf 6375858207) (lf 5704884293) (lf 136355080093924) (lf 105563585773596)) (node (lf 56628540203047) (lf 794705) (lf 549504032302579762) (lf 126456320278586))) (node (node (lf 1677860873) (lf 483379) (lf 51133398294557) (lf 8389599329)) (node (lf 84023517546408279781031942) (lf 138551351410844) (lf 59380608049250) (lf 11543085063)) (node (lf 35736342732825) (lf 4765294601) (lf 7315742765) (lf 11274838056)) (node (lf 57177356419080) (lf 1744981) (lf 16443547861) (lf 14227767363))) (node (node (lf 1302673) (lf 531458844581576726) (lf 139103053766869) (lf 3227913)) (node (lf 12416458905) (lf 106115691405495) (lf 131407277777063) (lf 15301640199)) (node (lf 123705863938193) (lf 1925327) (lf 139104127393965) (lf 13087637548)) (node (lf 32438747504683) (lf 4353854988144777773078) (lf 136905574121688) (lf 14227767375))) (node (node (lf 14027202705) (lf 101717107875993) (lf 105785658228184424664121374) (lf 3178785)) (node (lf 1286173) (lf 4362592289) (lf 66527500754985) (lf 10201096216)) (node (lf 12013887651) (lf 14832738501) (lf 7449976881) (lf 12214517814)) (node (lf 3154468903) (lf 66526963769429) (lf 17114816731) (lf 14227783764)))) (node (node (node (node (lf 188423) (lf 138553766936676) (lf 188423) (lf 188423)) (lf 4362477609) (lf 8255168603) (lf 140204511576254)) (node (lf 1237015) (lf 12953542813) (lf 6778806307) (lf 3342687)) (node (lf 12819095707) (lf 6778560517) (lf 1925227) (lf 116558702215196)) (node (lf 127004935774371) (lf 123159329751244) (lf 2056419) (lf 12885450816))) (node (node (lf 92919001391241) (lf 3959840787) (lf 53332555767837) (lf 8389402689)) (node (lf 711652314142883974) (lf 35738356244511) (lf 130307766132963) (lf 12483354682)) (node (lf 53330676293661) (lf 5973254153) (lf 7315693613) (lf 116559507521576)) (node (lf 12416524455) (lf 48384216547396) (lf 8121147447) (lf 15033172035))) (node (node (lf 1433759) (lf 105015777091751) (lf 139103322218701) (lf 3162383)) (node (lf 119309428007049) (lf 140200686117047) (lf 1071984270166999206) (lf 16643981319)) (node (lf 123708011454617) (lf 1053962173398220994) (lf 1135037413527748780) (lf 123156845821996)) (node (lf 10994736881380318601250) (lf 1777753) (lf 136904768684216) (lf 15033172047))) (node (node (lf 369322658980085779) (lf 136902151184553) (lf 1008928926708908190) (lf 3309867)) (node (lf 17594132414476) (lf 12953526449) (lf 7047258153) (lf 116558433779736)) (node (lf 15369347241) (lf 15906480269) (lf 860209) (lf 136351656640566)) (node (lf 16040468655) (lf 66526426865689) (lf 68727664902236) (lf 136353669906516))))) (node (node (node (node (node (lf 1335431) (lf 15435874390) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 136904298930389) (lf 1139548161054703836)) (node (lf 10403111059) (lf 1116998273120665752) (lf 123710025212121) (lf 3342663)) (node (lf 1810589) (lf 680003) (lf 8121032745) (lf 136349643374616)) (node (lf 1368103) (lf 909391) (lf 974931) (lf 13087752250))) (node (node (node (lf 1368199) (lf 138555109113976) (lf 1368199) (lf 1368199)) (lf 97318390276241) (lf 14698569883) (lf 1040505)) (node (lf 47830836387863) (lf 12953428125) (lf 15772459235) (lf 3187075)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 16040943843) (lf 136349911810076)) (node (lf 127005875364007) (lf 5704933395) (lf 1728691) (lf 12885606464))) (node (node (lf 42334217805837) (lf 12550824083) (lf 68725718556701) (lf 3187075)) (node (lf 48380659310614) (lf 34638576148511) (lf 15638241477) (lf 1695879)) (node (lf 87046201075363972919820304) (lf 468422745127419912) (lf 59930162339885) (lf 136350717116456)) (node (lf 11879653513) (lf 14832804051) (lf 7986798647) (lf 15436636262))) (node (node (lf 1140957193) (lf 855785096552530070) (lf 8265136760400524181660) (lf 3211543)) (node (lf 50029725442067) (lf 140200551866527) (lf 66527500755045) (lf 17046757502)) (node (lf 1368227) (lf 6241755205) (lf 110621361574202983892762670) (lf 139649520484396)) (node (lf 486415151055323148) (lf 6510288983) (lf 8255266875) (lf 15436734566)))) (node (node (node (node (lf 106663500726406) (lf 125359358771296) (lf 106663500726406) (lf 106663500726406)) (lf 3288719401) (lf 136354476007636) (lf 4686022498755334094910)) (node (lf 10537345171) (lf 549473243359494170) (lf 1013431976714764448) (lf 3260747)) (node (lf 4228112411) (lf 1728707) (lf 128108608659625) (lf 94568469331996)) (node (lf 56628003282983) (lf 1958095) (lf 811091) (lf 12482953274))) (node (node (lf 1677795333) (lf 797232803100295312) (lf 53332555817045) (lf 1040449)) (node (lf 47832446984211) (lf 105565599924380) (lf 1876069) (lf 10470088732)) (node (lf 35736342749209) (lf 98531217821735768159698950) (lf 1941613) (lf 100066832859176)) (node (lf 1384489) (lf 14295916691) (lf 16712114389) (lf 136352327729216))) (node (node (lf 112161730035853) (lf 65424633159703) (lf 123709890978005) (lf 3285391)) (node (lf 10268893321) (lf 69823216672799) (lf 4353927054535982596134) (lf 1106006)) (node (lf 123708011454623) (lf 1679555) (lf 139104127590605) (lf 102266124582956)) (node (lf 128104984289417) (lf 48934106587159) (lf 136905641238745) (lf 16913031292))) (node (node (lf 11879456905) (lf 106115288719529) (lf 53332690001951) (lf 3195163)) (node (lf 837756402579759250) (lf 9371806279240076607646) (lf 860263) (lf 100065759117336)) (node (lf 11476983971) (lf 14027432133) (lf 1076488969238724782) (lf 12214460470)) (node (lf 1941677) (lf 5973401625) (lf 16980599003) (lf 16913129596)))) (node (node (node (node (lf 37384200716293) (lf 139653010145376) (lf 37384200716293) (lf 37384200716293)) (lf 4362477613) (lf 6376104027) (lf 140203773386943)) (node (lf 10470228114) (lf 12819325083) (lf 1859683) (lf 3211615)) (node (lf 12819112095) (lf 6778626117) (lf 128108541542568) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 2056437) (lf 136351925076026))) (node (node (lf 2751602697) (lf 3959873587) (lf 68725718605853) (lf 8389599297)) (node (lf 100615582834835) (lf 1564735) (lf 57181383442500) (lf 11543830572)) (node (lf 53328528777241) (lf 5973270537) (lf 59930565189677) (lf 13087604776)) (node (lf 468400752277372936) (lf 51132995625029) (lf 8523817079) (lf 14228676692))) (node (node (lf 1433745) (lf 531454995955236886) (lf 123709890928845) (lf 3178765)) (node (lf 14563942553) (lf 140200686117051) (lf 128108608413863) (lf 15301927012)) (node (lf 123708011454621) (lf 1794243) (lf 1135037413930598572) (lf 13892943916)) (node (lf 32438613270563) (lf 4353827965996922093590) (lf 136905574121656) (lf 14228774996))) (node (node (lf 7674638256168252833928) (lf 136901614297257) (lf 140202833862875) (lf 3211559)) (node (lf 18143888236557) (lf 35738289045536) (lf 7047274537) (lf 13087473688)) (node (lf 11611218083) (lf 15906480325) (lf 909361) (lf 123157516910646)) (node (lf 4228243499) (lf 53332287332377) (lf 17114816699) (lf 123159530176596)))) (node (node (node (node (lf 319495) (lf 139653278580836) (lf 319495) (lf 319495)) (lf 3288670225) (lf 4501428942933745877018) (lf 140203706269886)) (node (lf 17044108140563) (lf 16980123835) (lf 7181492323) (lf 3228003)) (node (lf 14966579355) (lf 46734412128261) (lf 7181459499) (lf 10469687324)) (node (lf 100617059377319) (lf 114912791199888) (lf 2056403) (lf 13087801408))) (node (node (lf 92368641532038) (lf 12550856883) (lf 53332555702301) (lf 991329)) (node (lf 819742003734659206) (lf 35738356211759) (lf 15906676963) (lf 12885426183)) (node (lf 35736342700049) (lf 7046995977) (lf 8389501005) (lf 11274993704)) (node (lf 11342766217) (lf 50583239802948) (lf 8523800679) (lf 15033983072))) (node (node (lf 1695903) (lf 105015642841255) (lf 123709890863261) (lf 3211535)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 1044962122311188646) (lf 16644104312)) (node (lf 123708011454609) (lf 1679437) (lf 1957999) (lf 125355869110316)) (node (lf 837765199746654370) (lf 53332287348821) (lf 1121530463204868280) (lf 15034081376))) (node (node (lf 1237139) (lf 136902151184537) (lf 1144036915530023070) (lf 3211583)) (node (lf 50579481247756) (lf 12953526433) (lf 8121032805) (lf 10201251864)) (node (lf 11544101026) (lf 8707854109071898083468) (lf 663601) (lf 138550679928886)) (node (lf 11745452199) (lf 8120967257) (lf 16980599021) (lf 138552693194836))))) (node (node (node (node (node (lf 1335443) (lf 16643981398) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 123709622493337) (lf 2089087)) (node (lf 12013723795) (lf 1531963) (lf 123710025179345) (lf 3162443)) (node (lf 2214846487) (lf 811075) (lf 860201) (lf 138548666662936)) (node (lf 30239321546787) (lf 1712335) (lf 974899) (lf 12482895930))) (node (node (node (lf 1630343) (lf 139654620758136) (lf 1630343) (lf 1630343)) (lf 106114751766673) (lf 16846119067) (lf 8523817057)) (node (lf 47832447000599) (lf 16980123821) (lf 15369789603) (lf 3219847)) (node (lf 1318945) (lf 116561924366530) (lf 16846282987) (lf 138548935098396)) (node (lf 6715398561535624495238) (lf 6107619411) (lf 1126034062429536434) (lf 123158187999296))) (node (node (lf 9887797112474236461060) (lf 837769598262853778) (lf 68725718491165) (lf 3195139)) (node (lf 48380189523976) (lf 69823216705591) (lf 9003074085041039229124) (lf 14227767303)) (node (lf 123705863954589) (lf 745549) (lf 139104127639781) (lf 138549740404776)) (node (lf 15637815465) (lf 14564368581) (lf 7986667575) (lf 16643981379))) (node (node (lf 5435957261) (lf 828762948696850582) (lf 1826911) (lf 3227927)) (node (lf 50031738724379) (lf 140200551833775) (lf 7047274597) (lf 85772107743256)) (node (lf 1400995) (lf 5167947789) (lf 140203773485287) (lf 102266795671606)) (node (lf 59376849494028) (lf 66526963769431) (lf 8255135803) (lf 16643981391)))) (node (node (node (node (lf 872488965) (lf 126458870415456) (lf 872488965) (lf 872488965)) (lf 35737416605737) (lf 123159866671256) (lf 140204578824415)) (node (lf 14295441555) (lf 549471593488007194) (lf 1013431976714698912) (lf 3293515)) (node (lf 4228112407) (lf 1859779) (lf 136904835915945) (lf 100066027552796)) (node (lf 56628540153895) (lf 1712209) (lf 811059) (lf 123157785346106))) (node (node (lf 2751537157) (lf 864788446778294416) (lf 53332555816989) (lf 8523620417)) (node (lf 47832447049751) (lf 138551351525532) (lf 57731139264581) (lf 11274616839)) (node (lf 53328528793625) (lf 113263053914246) (lf 7315742821) (lf 102265856147496)) (node (lf 57727649128487) (lf 14698569875) (lf 16980549861) (lf 138551351017536))) (node (node (lf 9961593105864873607174) (lf 279253416822489110) (lf 139103322218715) (lf 3293443)) (node (lf 14563877015) (lf 96114251527134608856825886) (lf 4353900032388126785574) (lf 15033171975)) (node (lf 106113677893785) (lf 1794253) (lf 139104127590573) (lf 105564659515436)) (node (lf 8560118009301034123400) (lf 48934106488855) (lf 136905641238713) (lf 17046683715))) (node (node (lf 14026940553) (lf 106115288719513) (lf 69825364451415) (lf 3277083)) (node (lf 981871590655615122) (lf 1581121) (lf 7047274537) (lf 102264782405656)) (node (lf 12013854883) (lf 14832771277) (lf 1144045712696787118) (lf 13893025846)) (node (lf 3288719399) (lf 66526426882073) (lf 16980598971) (lf 17046683727)))) (node (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 6241869907) (lf 140204511707358)) (node (lf 14228357266) (lf 9224227823600260169882) (lf 6913040483) (lf 3277151)) (node (lf 14966595743) (lf 6778691653) (lf 136355080093864) (lf 13087506460)) (node (lf 88859811120685952352403462) (lf 663569) (lf 2007267) (lf 138550948364346))) (node (node (lf 2751668233) (lf 3691405331) (lf 53332555767885) (lf 1024097)) (node (lf 100615985504407) (lf 35738356244535) (lf 59380406698052) (lf 12214255623)) (node (lf 35736342732817) (lf 7047012361) (lf 8389501029) (lf 11274936360)) (node (lf 57177826205704) (lf 414379549934633028) (lf 8121147495) (lf 704579))) (node (node (lf 1302663) (lf 531458844581478422) (lf 139103322218709) (lf 3195149)) (node (lf 14563877001) (lf 106115691372719) (lf 131407143526567) (lf 15435874311)) (node (lf 106113677861009) (lf 1925315) (lf 1067481769849749676) (lf 116559775957036)) (node (lf 58827831877675) (lf 4353854988144777674774) (lf 136905573990584) (lf 704591))) (node (node (lf 1204243) (lf 136901614297241) (lf 140202833862815) (lf 3227943)) (node (lf 51129505521691) (lf 12953575609) (lf 8121032805) (lf 10201194520)) (node (lf 15369314467) (lf 15906611405) (lf 893033) (lf 125356540198966)) (node (lf 4228243495) (lf 8120901717) (lf 16846119099) (lf 125358553464916)))) (node (node (node (node (lf 581639) (lf 136354877866086) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 14967087323) (lf 8523849849)) (node (lf 30238247673875) (lf 12550774941) (lf 6913024035) (lf 3285391)) (node (lf 12819095703) (lf 55530505150469) (lf 4501501009324950700074) (lf 123155772080156)) (node (lf 127005338443943) (lf 1728595) (lf 2056371) (lf 12885549120))) (node (node (lf 24740957921293) (lf 12282388643) (lf 68725987057693) (lf 991297)) (node (lf 1253401) (lf 35738356211743) (lf 134706081112293) (lf 12886007872)) (node (lf 53328528744465) (lf 468422745127436356) (lf 8389500973) (lf 123156577386536)) (node (lf 15637749927) (lf 50583441154116) (lf 8523800663) (lf 15301640259))) (node (node (lf 1695919) (lf 105015642742935) (lf 139103322218653) (lf 3244303)) (node (lf 1269787) (lf 140200686117023) (lf 1071983720075411622) (lf 16912449543)) (node (lf 1335331) (lf 5436448837) (lf 7449960551) (lf 126455380754476)) (node (lf 1053937981860438178) (lf 5973401685) (lf 2056315) (lf 15301640271))) (node (node (lf 1269907) (lf 136901614182553) (lf 1843297) (lf 3277119)) (node (lf 50579682598924) (lf 869299194036617376) (lf 66527500738601) (lf 123155503644696)) (node (lf 15302197410) (lf 663631) (lf 495455339618631728) (lf 139650191573046)) (node (lf 12819226795) (lf 6510288921) (lf 16980599005) (lf 139652204838996))))))
set_option maxRecDepth 524288 in
private def p2486805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138449587490a0220742a68856925717a431e88270b2a202c2ea890b0e1217bc3cc827504f61dfc3d88921846a0adc48ec0a70b8e094a485c5e90fa21fc445284af0ffe242c3d88923104e17ac420891d102a0ff449049298656249e24b84ca924b16e4405491d82b62472491c27d108d242e2f785e90f3204ec25787ff12461d2431f88271216211a491c5e9095e1ffc46a88e98c7e209a46ac27f108d04ee2f484af0ffe04ec46a8709108e209c28185e90fa21fc445284af0ffe17ac420812711aa1c2448e88150276211c41383fd124523562f484af0ffe1f443f888a50bd6210409388e9102a246c1e3c405124a209a09dc1270bd21fc42f587d1095e1ffc42088a502761d241e3882704fe09ec38487b102822054202891a878f17a43e887f1114a12bc3ff892702761d242f58325103a13f43e887f106da049c42083c709262054474870911aa09cc3bf49278bd21fc42f587d1095e1ffc420859d0b2a0f2c492c3db1243202c2dc89198a06172a474c135028223a4394413b824e17a43f885eb0fa212bc3ff8841114a04ec3bf89190e12248413888270bd2142420189239222202a490c5e90fa21fc445284af0ffe17ac420812702761dfc48c8709035a1ec40a0881512361014142491b8b3a165448d491984de09dc48e87b1104e190440a413b835a049c2f487f10bd61f4425787ff1082229412489190e12247440a80d9064a207428089210e5204ec3d8827d11aa209a490c5e9095e247e04987fe81b316742ca80d9079524762ce8595080e246a48cc1270bd21fc42f587d1095e1ffc42088a50b3a165405f89190e5204d440a8283080a246e249836d079524661548280922f068413149158b2a1752489c58d096524462dc85ca8d171a2c1a4490f8436243601b81b69207125c25848ef862e0eea240c4810189238618b84f9097112be2fe85e9095e209c477881d11c21ca41558902920b0c5c480c4b50b1a0eea470c5e90bde1e642578827120a23bc40e89010f6208cc2ef859511c2174c2708317121a04cc38482770efe0adc25a828d0b1a03dc1de490d862e138448687490a1e09d4411877f092e22342bc84b0921b0c5c27084b50b1a0eec1fc8709121709dc10d888d0efd242621d890787e223da482c5e9095e209c477881d054e240e48087650b2a23842e983170a76234a470c5d111c124062ca85d707b6202c47fc31710e523de18b83be91df17a447b881511de1ca415488f98c861ec247bc5e911de1ca4257882711ee23a2477c5e9095e209c47c87b111fa2054153876511c21384285851110461d2410988ee91fb10ec1f888f591ea0ee247dc13511e123e62f484af104e23dc321881491ef2384270850b0a22208c3a4821b11df06dc0d88037031e1c24477877e91c316542e988e107b60eec47ac3a1101523ce1fc88f1806e0322477c59511db09dc475c40b0bad23a615487b091c3166c2ca8311062e2382473c63f0f6112be2f484af101523962db83f711c713c42e544af8bd21f443f888a507c216e4257854d103a21d627b85ca895f17a42f7879904660e841f085b90bbe166c2ca85930b9621d425784e106222386263881c91bf0664131468d8d2619361a4864d0d1923760c582c304a1236e2fd88d98b1212ca428c14b10a1235e2838393068523562dd83fd0b95234e27084b891a3006c00e8254919f13a4466c18f0361232e2d382970756046407748c9831e13d40d948c782ae08a413c82fe918b013c168867f8cc21a7c33f48bb8a0622ea461c5e90946159c2a384db0c3214ac0cd819f05aa05ec0ee48c1816e018245fc3ab079522f60d084dc917722ec2e583eb0e3922ee2dc871c91570b6c45546878b160ee2322c6450d0e0d2245cc25304a202b40c981910c9522de08d80ec916b0e841e948b38bc60a2a458c589096922be2e082c704a51a263448348915b08d415b828c915717a430d42e585c60b9403048a98bde17d441448a785c20992452c5eb0bda0d6a451c2dd05be0182450c4970969227e0b281ce913b0b4c132489b833a018244cc5a90ba5225e0498724912b14b4449c42b0c092246174826486e70dd41b98604911f17a430245d98b561762446c2b705e9222e2fa82969113066411f8266910f125c27284b4910b056c20580dc91070b6c30c488185b20bfa2eec5a90bb921fe0ce887d85ae09a2130c199047e098243dc221033a073a43cc22100c121de0e78165030121d61f0887387420eea438c4450bf521be2f488368ccb1994336c6a70cd919e635386788f6b1ed4006486d84fe09e43d6486b8d921f5403047858f0a1aec00648698f52056c406486782b6124a432c5e90c2d218e28585d290c30474077485f809e0d2432e86a70d1121761318267023e02ea42dc50b0ba9216620485d890af0c9426348558756169a429c38f0afd21460ac80608d0b08c442546638d0a194602786510cc5213e0a6815d00c121361ed85ca909717140c78250909309dc423c409108b16b42eb4843875e169a325c001009e191c353865c8c93000432586489083114c230835a907f0b6c17082ac907b014c02a82ea9077125c259483980020d2432486a30d1520de22b8604906b054c0a3806090671e443c58831862e0eda1abc357001920be0c9856309990f9e3f983e70fe920b61fe83eb100120ae27b84eb102d) (q (ReplayFast.packedGroup 6 0x217a4fcc033019127de0c381b093eb0b1412949f38fda002c00486c493e30a9c3ab47358faa1cd2108c211036d27be0d9890b8136242a4f6c031026203224f5c21304361d3a4f4c031027a03224f3c9d5077227964ef89dc93c7274c11a876a93c30c3418785a6805700ac0db49df87720d941dd49dd8c9a1a4c22549db8746039c21989d50839276618283010775275e0968111018927561d1841507710516339814493a70c141838592939f1ce44e749d18a5a18124e7c00b00121a024e6c2a90e15272e0d480070175272633381968a5f14bc4e3c4990965271625981b1092a061426d49c381c60a3a4e0c99303ce078c0228041013919160f381e3008e075c3228654813b08cc0ea81d303ae1a2c34886490ca20e94071809d00f526fe3a7874b137b09c42ea498d8f4226324ddc4df0fc926e61fc899e936f006c00c80c692bf06144af49b5892e13a425949b38ac20cac2e183a106860d041e883d509960e4418c846f014224c24d8c52107e5047e1318267023e26be03e80ba935b0504099871e9357136426e82050add26a626c8205134f05940d349a583f60fca21bc317096910b621684370d21268e233838f091d26860538481806e031a1fac0a707420fd424046c9830a06ca240c6c909020ee24cfc501120926762d7881893370a9c3b0413f806204fc0644999806e141c0db499783aa127c0b14995874a027c03d4993842200fc0f34991874a0ee24c7c5010971263600580090d49262e29d88e08003000433d81d88cef0024005867693130b1c2e08235110a198c1284785801600243c249878016002434c4985806e0ffc46b473580161cd2331c18b0cc5260e48e86c9056a119c30d48c38586230a4c0c00b00121a9a4bfc1d30c95198e0c3892a86070e04331830292ef14b4259493780a608b2499c5c104a1230e11a818b03a609442c0828a9117159c26c47d18ca21a6a3e6c567095214aa3e4c6c107de1a8a3e2c3eb08061bf23e0c3fd08061bfa3dec23d05c2222a3dcc24504860d523dac5370e811e7611882528ea708c4128473580121ab238bc5c512651bd628688c28d93171c4bb400d8da20032362c6e10e2d1b0635586f48d4f1b7435346a58d7e1a92356c6c90f691a8e36686a28d3b1b6434e46998d5a1a62347c6d50d1d1a2637286888d031ac434046778d6a19da1adc5ed126d0cbe362835a8617009c185432d87120cba181c38106060cb21adc6c106b5002e005835a801300241ad400d8f7a003238bc7cd00191bd637a800c8d4f1f2400646a58f3a0032351c7b900191a763e2800c8d331c5c006468f8f820032344c7d100191a0639a800c8cef1d4c006435586aa0032185c30b00190c36186800c869b0d34006430986120032187c30f001919c634086708cd71a0433543498d320d22000c6990001128635184a08ccf1a8c33b465f8d46199a32dc6a70d11191e35386468caf1a9c32b404f8d4a013a250c69d09410d263478348809f196c027464f8cbe013a000c64f000124ce18989329173170c45c489b84e6226a495c01b125525f6283890e92630c1c498497787c625da48dc455123520be2e2882e926f0eac49b48af89ca20ea442c235115d21ee136887a90c709f44424197803a065a0cac01d0329128618384a08acb0e142b24473870611ca191c301064500e600c8038865b007c19640b3803602ca058c01b016115b62d58862864f0c24193403d804200f21cdc387073502ee01180ba817b008c05e41a9804a06a21f9c38d0ad9069e01281a6835700940d543e787e60f9a1d8c30d07610ca618483288adf0e342b7447d871611f223dc38b08f50cbe185832e90b716ac42d49478402251a4bdc497099925e616d82fe92ef0e8405383d28cc3198402746478c8e00024bac3e107f61bf24b9c023004a09aa4aac9550c3606744b8c59f04c525be0b785a688e311c4237885e8ce7013c32d86a50ce525b62b3861892d70e2c1c3849092d3063c2b084d08d3f000c04b467f859e19fc02746618d3e19821f9c3f307c220024b3c5b90b761dca4b2c73d12c716ec27f85ca9137099413180b711350de64a88379009925861d083b892bf026c13442d785b20b5c030495d8a86236a278c50909e21d0a4adc3f712b314242e54957871a0e2c30e4879845221e24aac61d0c360e342cf852704c606842b6495385ce0ba4030436f86de0e761c3839c92a300ec03a491187ee24424a7c3f70b9525361d083d49297067c2b584da929316141dc49478a52077a45ec597117925161d3846907a1250e31b87a68d071a8c3414941814e031a329c6a30ca524fe25585a690ff09b443f493d9016171c3bf46918d220d2249dc4fb036d24e61188254926f114c2144395872a0d0a49ac3a107be23ba499c4ed063224c426784cb0322157c41c4931893a127c41c492f88720ee2495c0a3013e192a485c18504cd240e18b890291f70cac26748a5844e087c03048578b2a210620285d6878f0ffc47d413b8bd21f443f884af0ffe165409d88150bd6210445285ed0b3a0f1c1e5891b06da122c08b847c878f17a409d8815095e0f1c3ff457184f623e209dc5e910ae18f4413813b0e9224ac288881d0a1e208c405832b0b86125c26585710965197632e804e827717a44858709027624b61ff88f090af17a425787ff0fa21fc4452859b0b2a) (ReplayFast.packedGroup 6 0x1e2a529c50b14a524be28585d890670b043cb892f0f0229bc4198a80950f0c6418989309067102c42385d70f1616ac4194a6f865613d416087970856211c3c58439088a1e3c388840b02a20f7c2eb84930b560e3c3c88a1b862e0cfa497c92f108e1e2a497c92f065624143b385c707420f7c537878f02b62a1c2158a1a950f2a1c3c88a898b56175a497c3db08161e3c204878b07420b04497879688d311b4234885e950f12b44194a1988ce2862542c2db1106134c13148f1887220ca0a0c14111e12a0e09980c8950318ec3c74905920a29fe3c08a77858218e43cb4905920a1e2c2d68a29080a29da537c2c10c6e1e5a448c8830c3a167c0908890943b26bc134490594de29dc20586ef0f1a0e841ed82c10f2e28744ef8904943b10c4506490585821e5c53789050f2229ec39785070f1a29dc20586ef0f0e1e0c4be878104e2216c3c98a7f0656170c23f8621143929fe19585c314fb157c24e84ca94f716ac13a8a798a22175253bc2c10f2e29d631b878e920b13e453783db120922f613a850f117a2402539c3171143139c4504a7190e61e32537ca6f04ee1bbc138878104ea25f43974a6f85821e5c2eb85ab0f2229b629b88e09077138c41d4a2389f606c21e0c3c11446169a535c18509a129a6276832b068524a62df85611251299e29b879094cb136c2cb85d294c70cac2684655894616a41a88547064f0c9c263404f809e19540234a61843606c252fc3a107a129761e88a5b8b1a132a52cc4a90b4d295e1338a55848208fc1854a53894629464d484dc949f0cac26549018a1e1752160c2c10f1e240432187809497044442f495f85ce0fca480ca4b0dde0a9c3a68901149e257c3c94a4f8a16143c3c8872f149b084c51cc0371275257e160895f0f1e18ac3cc495f854e1d3448084e112be1cbc28887910a7620ea4afca4b0dde0b043c782a90e2204d4153874d0f1a0fa448084e1042628e43b3827105b603144af81b094971e34160878f14920f6c204878b07420aa4388843b0771292613e8a478b52175a51cc2c10f1e240451c8793147b00dc4644a3989c21e0c3c3850b0f220e4c01b83ff018e04fc1a281b30636198a480c78d0b52175413d872f04fa1bbc2e983db137a26843b34789887625822eec27b0ba90b062d48a390baa1e243c582c10f22177418b83db09c224022eec5a91472175a160ca39058216a442d82a70f261d342ee84e10a221cbc109890d0dde102c5148a3c8bbb16a451c878d0f121e2c1ef885b0f260cac2e182c1074226f42ee876708161bbc05383d494731e243c582c104fa09ec13886ef0e5e1d9c1fc8037018e029c3c6478985820a9c3a6878904f61cbc49186ef0f0b084c4cc42c18b521e14160878b146710142e942c18f0a16a42e985d508161bbc519876704ea1cbc16089b90f210b063c28a330ece16a42ea82750e5e174c20586ef05821e042a78a450e9928ce3c68a33126a1e42519c5a90f0a1e3451c87930ba6102c37780a70b8e1aec19682c10a8e28cc25185fd09b21374102856f08ea186c15a879c94730b043c689350f2213243c08547146617f4316879908ea186c30b88eb840e0fca3c2c2c114721e2c2d487850f1a1e0449a87910a9e14443a6872f148a23ac3774a45842a266251cc7850f1316a4420478589c20b043c087850a9e142c288874d0f261cbc10a81b11332063c51c47858f0a1e2c3c882c10a5a1e2251cca450ddd1e2618b88d28f0b1744160878504ea09fc28787670dde1e4c3c4837506511e262e284570b520f2c1cf878d014e0fb419583d48f0b0b040f68182858316a43c482c114721e2c20284570c0a17b42f585d30bae1e1448d80d30202025400381c902fd291613b87669477045c23e4a398b521e0451c85a905821e442158a3a90670e841d983df106528ee51d86ef0816174c2708a43862e0ef4520c58d096928ee506878c85831e042d48a410f1628ec397851102f61e34156845f0c0a12bc2e985d50b7e102c13a86ef0ece029c1604a418b52101422b86050b3a0f2c26285d2947f16a42ea4a3b8f0228ec377821b081615b43c984ef0b52175c13b8a3d919a1d9a51dc97d0f0128e6302862d095d28de2f485a6946b04d40624a1f8656287a50cca190c2d28ce3c485470a9a1e12518c4a309b928be14b829b01dd080e1018a2d840a18620efc1fd03bd28ae0648011077521562d6885483bf05b40ef4a2984e2175a483c9070e8e1444513c81b134724d440442c185821e72483c90709c2289c40d850b104200dc479812710120fe42e183a1065628341a183d10856268a44ec23d1139289e27083f9120928962648514920f204c1e3874708761444483881a938f113423a848c918309bc16b826304ca069446045358a6a271a511c23f04820c22510c0a50142192a50fc4f5143e163c4254a1f8b8a063c2674a1d87420fe432d8695129a0f4405284729437284c2464a198aba132a50bc271137a16641324a15826623ca4d3c50b134d284e23383d0934f128c26e84d90ad6269a508c75b141f0a9438f487387c621ca506c3e312c1282e16282c30c9d28261d283ba940f041c06348dd846a23724fac235014627d2502c58d099d280e345849b0c91280633c865c93ff0764145468d846a212a224c68d089127f616d826491a3234435b49fb893612ca4dbc9b713b2))) (q (q (ReplayFast.packedGroup 6 0x215c41b45cd80ba0d4e13d8a7886970e243f6805d04f60d4c1a582a714f2155a1c6c389153e1fb21c5c32b16010e262e6805d0c721e8413d8389071a0e2c3f2850f09b2165c480438b80ba18e43d0827b07160e3431087f112ae185c59682b50b2a1dbc2eb85c50c6e1f7420587d915221be202ec05d0e711d5619583d08b9b18c43f4405d80ba1fa4318805d0fd225ac3b785cd0f421fb428282a70eaa084c0d8862513762c9a4b5c5cd0f4201743f48625165d03ee07d81968b9b017431f87e8870f0a6c3ca405f85461e5202eca9d16721e8402e86f912d6017a02ecb3d00ba00dc3b783db12821f6202fc62b0fb9017659c87a104e22cf405f8387056a06b402e805f137a13842e68241017609a40c280370365173605f805d135e099202fc38900be01741c685970b321734132826309b2272a59eca9d16721e8459e8a290b5218843f64b3d8ede1f6459dc0a707da12020b6c16d034d0e1e54e8b390f42172431087ed070e08cc599c29d0f290e1e59c87a1153a18843f6838b070e18ac3ee896b0df216a459d876f14522c343ec83db0faa0e8401b83b9019210ac5994b3b96721e8454e862b0fba25ac37c891d0fb12a7659c87a107160e343f8861d165a2a7415a876f137608c412885c70fb12ce631687f1153a17a431c87ec92d7102c4b54b37826a032259ac0b504cd2cce093848e9377166c1c4838d030a063c4dd4933846a24ca598c20b036d2cbe3f88b2d87160e34596496b82b625aa596c2db0c392a7e54f87f09657083c0f14b2982ee05d42ab4b27871a0e2c30b87f084af043c062424f84ae161c1274b258bf218dc5574b238c7218843d84b218b1e160c1284b1f903214dc4124b1d84361cfa58dc50709f21d0258cc23112392c5e3d3862b0f612c5658a84fb09de205a58ac74109c61d0a1cac035072924ce16389329627153c156443988722c42582c27d16092c462a18b0f8bc217ea334c6610cd202ca586c5ad080a28a2339c26f04c9050e339814296170ad415b861b0bea1e52546c7fd1372206a1eec43b07420f741dc49e78b5626f24d9c13b0b62114c302455b89da26ca2aac9d913cd08be2aa83510ab508ae1158055045d26ce1ef89b293cf0e0c4f3471786021c5a1e0c5ab07810c56180831488d30e0c2344a5b803a2a32510c01b144111c61c1847093b7179c4ed49978b86296a05cc003017124a62718928932b08e44cb4237846e2652481c4e7120528de2d48a368607007c18147cd8be21f32445c4a9111519de3aa867693031fa44c0479585821e5253fc3e314fd2c262778a60960f01f406e4b058816176a581c2b70f390fa605383e914692c061c984ed067d2bf60c78afc95ff084c0d84afd89ea06c257dc18f0b21192e01a802f0c952be610e81b095ef014c01d8af5817a0372579c02f11912bc61f680c4945f1fc400580090d11046614b8119145d2bbe276832b14b7296c1ea4aed81221c92575c1a115b92ba60cc86a695cf0b4c11e826295cb099c571c23f04821a9a570c99b10492b7e0ba86a695bb1434518430b8a1a0c2a4e6c9cd0e8d26ae153875890bb2b1442e43c1894613644d583510a420c9a196c4a3081e0cb426c89ab0a4e14841e084c695b7261c26e4ad98a7612ca56bc537096523ee273849711f50c5618a831b10712b564c388bc8abf18dc31c87a68a3f157c0eb851e95a70ec42d34ad18a7620ea567c9070ff92b362e28a4e9597090405d4ac98e3a0a943ac4ac78c32185c091847a94f316ac53c4ac5804600941334ac3833a0b9c13148df847e237a502ca0507a92ae60428ab895831e9410a8758957f08fc12086c4957b08cc2c94abb8a6e20ea05cc24105ae02e403044cd892e138c26640b98172099255cc11901752ade01680c8956b11d42f9861a956708fc0d18266807b00f406e4ab1888a2832557c8150c42204a4a1c9430f5d2ab6003817e930f009c196430b894605dc18584dc8e331c644c34aab8c7a2aa63128814954f1fa42a3854d13012a96004800b0d45091e005824695470ebc03f84289543002404a424780120cbc12389e0953f17a454ec38d0716185a54dc3bb0b1a12c2501c49914052a6613c822904420b5c0308a97816e09a2533c53711b51e363c682c10f2a299c16084fd0f291e3616087950b721e3253bc56b05ba186253ac273016e0372538c12108f503ee333864e81d703ec07f841901d520de2d8883694cf172c1f5878c83e307c40f784cc920b0b0431f87948f17128c3c0c5af098d1cbe00883228d7716ec2e542c194ee1e0435d82c10f151aee53b8781120a1cbc13d86bb14ce175453885ab062e1e42533c90514ce1cba160c9050e5e09ec16087970b5a175c2028a74908316b44204a95824e0bfa533c5110f22241439784e10a1e299c481879295270f8c4a04a91814e1e72547c27b0bb51a5634a8472920b1aec3c683ed006e24144a08766951b062c0c3864a95170c641dd45918b8a029c1f6832b07aa164412a4a818b220f5253fc5c5014e29be195894c91e316b442c46bb8dde1aec39788f10b561e4413f88470f1624d43c64a6785821e5c2888a668bb314442ec48f184fe175428885d705821e5c20584090f1a1e3c478878a8d771bbc35d827d14fd1aee37786bb0f1920ce29b84b88d7706b448282c10f2e1aec19688330f26294c3c8884714da) (ReplayFast.packedGroup 6 0x25dc5c682db0b3e17cc132826309a629c430e4b7d865a04ec27080bf16fa2e345ba873d0e62171c5c5872c971b1ea44bb8b8b85b6220c5c4c61b09a62e1e134826302422b2a5bec32d0f621d245a4c2a7006e0f043b247dd8e921f7440e4b2588fe2c92445c88b16922d7631c8b509117190c126858516922d5c4458a7911272e1454f8b60911709343218b4916ae222c5c2889316c9222e126864316922d5c196838d0bf21754270888b16ca00dc5c34b5790822d8a5a4c643049a175427085850a1e216c5a4884116ae2a7c4be874096af25f439d4b498e7e2c7448649a9885626a23eec9b90ffd0e3641185c3101509361268275071a16144c38b57153e2d745a789768e730224214438d871a093413a8b80849b02fc3ee828105de2d9c1268b49017e1f7414082ef13722dc2126cb490fba1ce41ed838d0ee21fdc01b850104992d2605f87dd05020bbc5a48b7c9707203c2e2877496931f745a48987134d2e063b885c70fe52c0631b87fc935314b444747dd97020e342c28b01170209c44d4897d0fb92e065c08b8316c92e1e10781b697072e045c14b858ff2170c3f94b8392fa2df25c0c7390ba20f6c1c68b490b0a128c5c0873b07760c4426382710e622dac1388731094617442a3854d139e190c39f8987156a096c26e4b8189461ce42e8898709ba00dc0c2850703652dbe4f589989393272432c49a9871a09c44be87a28e730e342c285d30e7226a439d872d0b8a1d0c54f89ee93531ce405f82811352174c270838d16de25ac2e387d496ef2dd43fb4b6f806e2dbc1fc89b90eee0936063824d03652dbe3fe81b7042627c24d4c2ef13512bb641085c50ef91ce61c682710e721e8c39887dd135315b45be4739871a161439c873b13522bb25b5c6390e8d26a62b68b64921f190c39f489393722d82445c4ad0b0a2d6c44585c30fe620241fc85e90b9a2162445c5850ff220844e585e90a9e216644983b8871b243c1c6827504f62d121c6c90f1692160c5bb8b67006e21645b88501096614dc4878b7716fa17444c38b67169200dc42c8b710a0206cc0c284dd0b36160c259852d111626a45aa8b3f078e0e3430249a99692243c5bb8b67006e21645b88501036e09c45b783c716d521662028859135218dc5aa49a9849218dc5b4485996fa17444c384a309ba222c5b3840507b626a4124827104b22da43d783930a0e17a442c88550a9a26325bfc77d054e1d2a5bbcb77121e2df65bc827116f72d5c5ae4b798f4a170c3d54b75806e2dd25bbc90f16ce174c28584e1121e00dc5b88b758b0606dc2bc84b296e7115c1944b718f5209c44bb4b6f8b0609241388b690f521ebc25985e916db14b441b4b6b8f5e1c4c15589ea96d31e9c138877496cf1cc439e82710b8e1cb25acc71d0b861c8a487c639121d2d3e0dd8adc93970fb4402490f921e09d43218b5892ef1ddc2e38802921f190c5a786430ba613844bb890f0e8d25de4e58b490ba613844bb4b658e86170c39e4b63901e170c4004b619006170c40b49778bd2160c4be873f12ee1d024e5c2ef017e0a044e585c316bf25f439e49cb8ada12b44be89ca96af17145ab4b5d8ef2171c402497792ee20da5a8cb5110112d6e3ac85c30ebd2d665aa85d30a1e2d642e285c716952d663bc8b578b861dca5aac40516a720042e3877496a3170c4104b4f880a2d364be873e9697174c287880496930cb45a4827512792d261968b4904e21dfc19685c710152c961968b25105121e6414863b1029017602e88789533017454c4aa180ba2a82552c05d1549091e02e82468173017405c48c180ba2302004c05d0011229602e88a48017017400542d780ba0b5a4a9c05d12a50b9602e82e491470174451489b80ba226a428c05d10a1213e02e884e80c30174030483580ba20d25a4c32d0f622d1e4be8748968b1da42e387a49687152c5174b41841a0c0a4b5c96b0e592cfe3be85c710112cf63108824865b16d41968b398b7e201a597c62d0f592cb615480948fd3114c230898086530f2c1b98328865b17043f485bd065a2c9e2df8804917b0a843af432d865a16fc4c388bd0e792c6e2c28b018e762bb63a08a9f87f223ba54ec62d0e612a4628785d293df143c285874093971d0c40b82750bb126ee3b7899a92d71fb43bb432d8c420cb24abc7ed0f510cb6316832d006e16fc0d687a5163616fc40481b7042626aa196c621065924be57686a690b3131c1888344865b16d419688250b6a0cb43d048578bd617b44c043c1842606da196c62d0fc20f042df85bd0c0e02fc3f88b0d04e220142d984a30a1624bc4c3832d004a13723f8c5c10fd316fc3b943c18b7e16f41e088048c131dbc4f843c18c121fa42858607130e0f023f6c58309f62b5a3f4c5bf0fa91f9631687e18b7e1e923eec9b90f511f664f780c68fab1fcc4dc88028c1316d430487fa8edf160c3b746098b6a182441287a18c5a1eb43c2899a8edf14ec332c4fb096518262e085b50b7e18b43d685810b0e182401b83f911e6031c4a48107086211143928665051a0e1a332c07901d2199405947398436174c270890c8df3142c1e045cd9006153c3ac438d88c6114c230871887130fec2e5405d80ba1fa41c487ed0c4a2a7a1a5c50f04fe216202ec38d00ba18b43d0405d86961f641c487ed00ba09ec1c685cd0fc218ac3ee89350faa)) (q (ReplayFast.packedGroup 6 0x2eae0098622972b004c2d485d504ee2d2632186fe882310443f8493d8c721df23f8c7f11279252638485c10dd9188e31c87068823104431187ac8fc3023435346238c5a209a196c583065910463f084110c4618e441448798c722022208c411002621e4523840b0fc921e600982770fcb1c242df86fc882310443f088790c4716fc31188088fc31f843d844118b5210442ea8949049a216c42484e10b061f94593c81d086e1ffa208c01304ee10424a4c01308231c24378862f0dfd0e362c187fd10360cb618b8501096909361c685bd164d004e12680f9065a004c5ca8949082202fc5a48966975318c4414432d849a0cb407c4b4983420b6c1368ba904d2098c23b8aca865b2e54196824d1692209a5d4c1a105b609b44b8861a972b093407c8b9512ce09345ca8972974f20945d2c6390f592e8603e86a6972b2e545d0863f13d12e8e4c384de97432e5412687ad049a173a5cfc56713012e565ca8b9d8b722e5e31f87a4972b09344a4801303422e543fd824d0b0a261c54f8add10312e5612686dd082217a400981a108ae20dc5cb82e7130e2b745cd8b950c2a2e740f6883e973b0aac41a855706e2123a5cacb9b0bd220dc26f8617095611d44c08553172a20fa5cdc5670952137a5ccc83f0a9626025cbc5e9106e14b42c18ab5154e20645bac4f9096510462088b74972b02443534b75849a03e607c8a858b6e16e44024a558b46068452a84dc88232a142088013017e2d244b381a105b609b413182690b3e090405d81210c352d26009824d100e171c3bd81a105b62c6e1368ae304c51fb625187ed0b4d26ee2308b7c93570d9419f484f85c208f413547ed8342295456e46c9833a0182208c32d049a2aac4134013849a004c3a282958b721cf2009c2950c62004c14a824d0fda2062009c2950c62093407c829500262c6c5a486c9109e17c412685f313021b741d980bf100e171c1f18a0d0ef626ec215872502aa10442cd848d092611dc3078399130e26ac26f484f849a213c16d89738ef6171c403484f849a1b7436483b3017e2ad430d8619100e11dc2e183e3103e26ec53b85670e4a213c030898108ba0e6420884928d930934403824d0ff616cc2e3877b05b62ad4364859f0b3a17c44c0832508aa0f2c1ed80370a0e2dd2364c24d0b8e1dec16d8ab50b86207c3fd85b3110629dc30d856708ee260419284550d92122442783cb0b4a25ca364c7fb0b8e1dec2d98b9507b600dc28380c701361b24571826a972b115424983cb073216944b9806096930cb412688270c620a524ddc585171526ae0d28060852b2c6c0098295137616e4404876f8b72200c3b789aa93770a541268825103209344dd4949849a0cb44928826852b0a542dc8949169216e44048b9396aa16e42db8967100a0b6c4418ab50ace2a925aac5af08b62d525a4c5e91011252614a832d105214245a44295849a0cb44138825052a1fec154872507f2093419688270b5e1b6c3e387e7129210ac219888f0a5a153c14e87610f2a2e3610989c0971711141dc4b7d8012002c0064b77855220a25bac0c701362dc6364826a96cf002c0be4325864a0cbc004800b06112d96004800b0d392c6e58d8b5b8b7218f44004b578b6611845aac54d111d2b5e2c18ad6966f129c2d34b1b849a2044009803707fe2a3412682a9166e1c92546c6371049191631f87308027004c3228a8c914f08f44534a8d8b721e924f4c6310f5d191631f8013849a1eb400985cf8c72209207cc81f0b86201a009c24d0e8a2a142e785e90026206402f89b90ff5017e2c188370a5a1992009ca850b9e09343d68745052a1fec1fc824d052a1fec2d787c70fce16144a4842b111e27a41dd89df0a5a2a9c2a7821b08262ad43b082b503ce0bd400980f90e4a191402f42958bd216042c38837154e2ad423a835b056a037c14a828d0f292a165428a8d15b318fc3d34a8d8c7a2a1612687ad14e3190c408496b8bea08f42d34893847e090400645cf865a1ec419688e9049b173c12685ad0b56161444949578b5a16a458047d98b2a166454245cf849a16b42d585850b9e2b544bb8a9f1701173e12685ad0b562c6c12685cf0b5216ac2d685990faa141c2e38a8d006e0fb43ec896a9117190c304c6391025173e12685ab0b9e0bbc1388b6716e209342d487ed167d173e12685ab0b52182412685a916d609342e78597130e141c26e821b030a1f7601b81b48c13255c5b3424d849a175c1968a710c120e344458b7916f62d5c5c282db07b6161454f8b6114f22d9401b80c701360994134859f17251826196824d14e21754287885b0fba222c2eb83db09c202fc3048ad916361f542e3803716aa2ddc4dc8b8d0b3e1f625aac96b167d255e4ab87ae95b3093453885d50a1e216c27088410e7e2dd44064609865a093453885d50a1e216c3ee888b0bae02fc2c2813b171a2b6454f873b0c121e8a56ccb5510822e2c3d347dd902a21043ee4a7194e22b645acc63716a12a560118a9495b329c412685d509c22d6453c8b7d0b062d841538ad916b52e4e11f8b91840606a25accb7d14e209342eb83db16ca00dc59b82a916b12df6538888b16f12c9631b87ae952b00941344a71849a1754445850f10b62df423f84e1017e2c945388a95171f18dc3a34a958b0612cc29b8037036e082c3d78b3f05b62a544964a718f52) (ReplayFast.packedGroup 6 0x5b25c0c42b077927962c589e496f30fe447f4b218bd617b438c41959642133a0b0c16103292dce1808307096106d600c801d03692d8e49a881a96c30e841ef875496bb08d43ca4669803619a24f2c9e50d0d003e007804e96b72b443d54b5987b62ada5a9c20f05e903a61d183a501d1112e4ef841908950da6182830107761eca1b2c36506d12d4613f85d8969314bc42f4b3f8a1e12ac59f4b09831e2c225a2c03514b5249e272892686430c841dd4b3f83361372576c62b15d902c61d083a50161210e12288429673261c529497b831e25ea593c18f126526ee22989ba962f063c47d424f803600741274aed8c5a1e9a278c4f109ea207a56bc2ab0eb50da61b484b888d30c5c3ae4395872a11a255ec5e1157902360468688953306841854a85894a14aa52cc2770bad295e151871c934f10941d8462f8c5e189c3d64977811e1a9a364ca950d9209a24b9cb170c8618b440a496d8e4a102438d4949900e10243f9401f8036007c1eb47f1825604dc3274219843200d40db476f8036007c4a686ca8b03024c2c045b5811a1b122c0c08d0d59017e2f58a588027004c542805e8027017c0098966852b16c45b94013852a16d402f85b900261bf413987f105b606944638a95016e160214ac76f052a017a4a1c46110a11dbe02f85b90ede18c440449258c621c1a3b7c7f1124a017c2da85e917261dba492cb5b00bd214600589a68fe32e7402f47e58eea18ec3be40fb803a03ea2dac05f0b6a24923ecc765054e2ea22c3c2730342295c56e41a584e60684134405f834a017c07c458383422a622a0c5f112d9017e02f81a512e50e362a0804503cd017e02f858300260694382826f0719160e0d28b39104d10460d08a99039d0e3616d838d016a068e57186a70346098a1c6c26f15c60992196c157029201820d2c05f034a0934196838d16f609f420585d70b5616640ad8b0505b625e413181c30a290e3602f81a516c62d6420881a5065a2d8c1268923170a2dec2c384e104fa160c2f4838d047e1f6421b8b608fb30b6c2f4861b0b0a09f453c87d901a22e4413447d985b60bfc15381fb07e608b41ac805308f5161e13e8a3f16b11046196827d034a093452385d70b3216541c68b830c6e2bb21c6c2db0ce6220c131861b016e081423d835907e50cb60098943034b10442c387e512921384196838d034a2b5c4bb41a5881609f416d87f10b3e17cc0d2826300a6134c23d861c871b161c4a4850f10a2248c3f2838c865b252428785870822248c3f287d906592526428858708222c144a48b3f0c6e2d4a4a4c27d0bb60b6c0678a1690a3161c13e841112461f942d48a3f148e24044a4832d92ee21441968b80929317a416d87f19106134c06782688b0f004c3f287010822161c37e87f10e0e25244d4c9350df525260098b0d0c6e1bfa3ecc2710bae1f642ed47f184e20b6c51f85e9171216123f2c0130a16216c4f3827d0b0d10464d480130fca1fc4424841110b625243108ae59016207449a87fe9353004c3f287f11092104442d85a9147e175c270840b135218ac2c18b26935320542df8800929320a42df8808882309f4138894880bf104402f8972912f190c3d6455182ee1a9a2a4c5510a9226022d2c8970ff5104602f8b7b00be2d14208805f0b49269e00486c08b4b143c009858704fe28fc59f85db081618ec4d4893c8823017c2d2841091170024005868e8b4b16945bd88511116261c2048b81134e0cb44bb488b911621445bd8b45130e2e6c5a48ae49463142c5184b498a0e2dec5a286070b0616a42f4856d12ee190c5a48317170212cc2968837111e26cc4dd488b968a06144454ae58c722cfa4d4c5c71001222e4288b7b130e269c4bb821b1445214639685c70e79169600985878dda171c37e45858bd2186202fc4110b0a1eb402f85cf00261c142c385a50026033c38245a581f20684428458781f20684009870504e6160c42880b515be261c56e8b9b103213e42c384370ff5161e2f485b10fd20ca42d2858704c521461398ae48b0306841398a6100c2168c2b58ba280bf16143d684110b9e1d142c088190bd2190c408805f065a1fea2c3c093107d16063a285cf0c86204407c80130e0a1b742f48b550436222c17082e70f2a21442f48b5511160ad42d785810b0e0a2c0e889a9089e11d4447848f10ca14b41c7855d158b141c2bf49a9954e1f344c0488b956a2e7c30c45858822222c13a801315aa2de44a185850816291c5ae458580262b544a18b7904ea2d8c53d88d516c22e145d6863b16a228fc27083170c762d442d485850b060edc4d484b094c32b144a9889a9117222c0098a61128609dc20588490bae176c5c285ab09c22e52530c01314c21bc43d282771092216c3d189350f512986208888b14c22eac13b885b109218e41c64bab97562986530827716db102c5234a6180261ba453087010026160c2f48501065a12cc5b686fa94c3004c374850b0946261c26e8507030a2982445c88b16f2190c5b14baf856a1574233861c972b2e545b049438dfa170c381488b9116142c4a187310f52004c3788849065a1e8a4a1c88b0a1613844a188490c8620343fa8b95862e2d262c184b49287004c5a4488b9116004c37882770baa16a44a1488b972a222a5d6c3f107ca1fca0d2cac512a6098c13281a5016e01821c6c38d0e8d)))) (q (q (ReplayFast.packedGroup 6 0xcf420c82e70c5a2f1c257888f0a3a19bc4d886168cdf030c0798475173117962a5883e8a3b030c5e3813301d62f443b0844b842a0bd220cc807074203e431680c3067a2f1c25780f30c32186c23383d3013610642908858883318b42578619156a0bbc1f9898104062f4442782ac867b18fc07582b88187030c19e86430e3d0cf6061833d0bf20a8c47482c10c862b5c07586430d9e1f6c3dd821505ea04b409e83f90895030e3b3833d018618fc39284190856283438e44198c5a12bc1d982ef017e223c38e808b055a153c49a872081170b84045436992a601c424540c388fe1d9c009833d0bf203ac1d982a305562414119863f0832030c1d083e3141a277c1b4851c818711fc19e85f901d60bbc36587d70f6e1d6456082f5025a04f422583db0186291c2e9827509c206dc39e444b84661794145828d03a61984337869301d2112c1dc441988fe17e407587610fce1f1c10a82f5025a04f440383a107c628344ef85e505160a340eb81d3083226da28ec94f0bca164c145828d0a3a10644ee45e58bca179c4f24767867a03ac3b3870f16321c723b3c767150303ac3218a2b8eea2c64400496b91c22032474c63f14e11d9e31684af01d60bbc22f82a3111e14b43b38b55118a11d455a8865107a081c1ce82eb022a123a3b3c76711c2200a462cb550a8e091a3b3cb1910e60c5c3bb466d846208cc3b342b98572201a292c3710739135e2e38a80867b18e419e44cd8c86204a19ec33d0c7e2094266897d0e8d13365b18808867b03ac3be8b1910110bc62338b6083e30cac1d083f916c2253455b80c910e6277c4ea80a100660cf4498847303e21f4215ccb190ef507d658c877883cb08c40648033005a064a0b8c11108e5044e31d880082130b8413140eb8c5a18e40b888290a4a079407984d70c5a18e40b8882905de19b40758287055a153c15c40eb8c5a05c426b81e502662ef43bf83a107c6004c089866d0a5a133431c88290f320a843b282f101d623143a440eb89ae04cc5de83e30c5a05c43f786e3165604240fa8433132203aa462c62d09ae05c453d82b996f220720f2c1710c5a1ca4336852d09ae0f8c1d0863910521f3c3f7801302260a8c15587990eca0ae44ef82f305e2032451580c5001e07940ea8bb28cdb05c431684d707c60e8431c8829095e21622b4c42b077114962d484cc821318b40b887cf0fde1b8c4e08b2b150607d4018810889af18b40b8880a899b05c431688e882e30bcc0b8408b8c3616140458ab902420a843de80bb000e251a0b8cbcf0999022e30d85850b5208f4453884f04ea05c41508bc1128e135c04542d1926a1dda075c2d1118a19f401f866d01d513361798bcb0b9214943ca82bb0572133415a896b0c8609242c2862d095e186c1778801156a11dc1fc86cd0fae16a40628569154a2f0c3ac8bd188b6154c4474bc38b5207845e88aa50a42181452bc45f055915a629085690c0a01842158063132219a2292c4cd12d62f2c31684af056a0ecc5e985a9047a161429285a90b0a186c23b8ab5017e2f0c3f68b550fa913365e585c9099a1e5415b8772899b25ac52b84cd0ee5295e0998a56899b0bbc4b58bcb07f218b425782b5017e031412584cd17a7190c400437386e615343c544cd8b0a157430d85a900262ad4150875917a22a942a08521100a181426684851006291c44c851105012f465aa898b10052f2e1798bcb179f0f8c009862d12d612bc15a861b08ce032452f833310e52f361fd8806979718fc4034bc98c7e20424b5c639178e2f242cf896b056e1df440482f307c618e415a80c50136099413a8bca979318e45e38bc90efa21e41798bcb16c729ec5b14bcb91e61d1a5e4c6391012260e1188982978f18e431f8824978b1e3c15b87749783186c5e0826a97872b5412b83f2840314a410083f28fdb0cbc3f64bc1840606a40b8c00702e2169c21083b095a705c40038ad295970e8c1dc47ed80121fb2561c72708ba204a4b5c5e90bea1e5a084c1091189253e1c188608edf0f8c3b74285847a253c14288a68227044c5e045258a521494045c7bd011625aa12bc05504ea2b0c56586c88213042412b4bc1821e0f4a5dfc7c70db61f9c4c0835d10bd2ef61f18bbb814e03123eac7d50e7915262a4876090c30e0452f87d68847108c4304bb9928e18620efc52903bd2ede11c81d511652ed600186c0832709441298193032224aa5d9c03314412af62ce85eb0bda2af25d8c23512392eae38e870f15f61c8a42ac6430ee912ee2d48405106e174c2a68547097621545504b9f8142031a5cec8010eea2bec4074b9585de0aca540c0a7150224725c9c3ff07da20025c8c0f301292e2620a83a707a12e160c288fa8347068c40f4b8387420f7c1dc4b45926a201a55ec3250795280e13f8a4693c700bc5a249e1881625ca4d3c5ad0ba5253e0d0826a917303cc04c47838f06178c4f1408b8116269a3f6c00b13c114ce0098abc803313f44a7400f8032003a28fc5b30fd913a6299851e88231714274424f849e22e2194c26d082101962d88328801f01940074307860e280a577c5c315dd147e2f2851e92f7004c2e544e989d225ea58bc5c7162d29861398a609607004c58146558a1619525b0c5c316c123ee2e188fa8f3b004c3ce475380261d4a278c1ad09e126ee22b89ba869716b41a5416d83fa) (q (ReplayFast.packedGroup 6 0xcf6201897a853f0adc34642958d3a1394347413d88460a5a099c5f517721ef2096c08b017e013c09682bb02661cec1508795027a243c15586b10b5217a422b840517a220dc2a58aa108ea2ad41b489c6827b1cb415b8692826704b415d804f02660aac14a827514f62b544208a3f09c22f4c32189ad0026203409e880e852b013c09682bb02660aac150829f0b5217a42028bd1106e153c2a582950756091a099c2ab067a022c38d801307b604cc3f98bbb0ee209d453d8ad5147e1fdc3fc84e1027b04f424b832b056a132c2ba82f4867b291c0e4889885772dac096851d022618e415d42f384820d5215dc2751082133209ecaf101362e14134411d84ea143c0d089170b461372089c1130f2a24f458180a710f1044e08e851d025a04f420283db0fca26b45dd8113101104f608e813d053f190c4d685cd0ee904f628e812d0b5a174c0e48840825b022c3fd804f0b9e29c42f482a1055616c45e888370a96260423a8ab506b601fc45b411d853e013a042c49709ce0bca027c085027a04b402782bb0e161cac39e81330c721d1c2f4811d0e820854321853b05ea1cfc15a8457080a186c0328467073e0cf208ec5e905de17945ab845708a6273c41f82ad0b0a186c294847b023a1ef215dc085027a04b413a8ad514f6210415d855488332b44406413d81160214096873b15aa1d5c53d813c810b04b402785cf01161fec05f8a710bd21d8417788370a5a20fc1568ab50c322a9c2908819042a078c56881d1103e1ef42b58084867b004c1f680c907a20ccc19b84b8825b013c17780bf025a1d14396870b026618e43a3873d05021084523412d825a106419e86090caa1d2c337840510a919be2d48899152214443bc8ad10eed195609986550afa1d6232ac5a90caa04cc2be46558c86200432a851105091826099808b0ee215f43f9433d8832013c04586430679108605383db0189106602787250266108219ec71b0e1a1c7c2d68405050a2a44288872315a21c82179c4190c3104b65ca804f81160bcc027812d067a1cec23181830bcb17a42d4860501161cec5ab8547139e0eac4878565880a0a1426083ca867b022c13a8a7b067a1d5c4208554867b16a4480808b027a210415dc643101a2b44407413d8fee2b443fc412d96d6190c179804f0a3a09d44208608809f0bcc3a287610b9e0cf440c8a7101161fec23185e90fce1b6c0798607106e0a8c2968795042a20ec0f381e3103e075c0e982bb025a04f432886a10aca13e425c857f06be0c6c02742bb8fce1b7436d80f305ea0ad415d86190c362ad42a0856b08ee260441a806106ba0dc4031804f16b2124a19ec08b0ff629c42f48837154e151c4c38475156a2bac4af886485e70bcc19e874b05461e5449087588aab190c3ad433d81160bcc19e85a90aaa1cb42f287770c861dc43ba840515a22a443bc45e581161dc4288828510a91556179833d0aaa118c1518795056e1794337869396321cf2337c2b70c8616a458c86559002200c2028ad1169517962f485a90c0a2d5c2a382470c860eac2f485a90c0a179428884c10e7e10141e545e5850a2484400455585e6022c151879512421fca19ec2f30ef60a8c3ca80eb16050bce321808b05de02fc19e855505e60ae22aac42101160bbc05f833d867a15ec2aa86088b9b20042bec0a715e115ee31c87628aab14742d68405050a2a44288863910422b4440d451d8116112e31c87fc88431dec0758af1100d10662ae8acc867b1cec39f828110810a162d68a3283eb125c56640eb814e201a042c2e10c36186421183f3010a0a12061c3331299022e31f80c30c5a022c075880b16321dfc413893514f62072061c62d01162d1a060c42108f9022e31f808b0c7207d431c808b083216a440483e3074203ac06181f1002611fc5b18747043613ec0db852f05ea0304099833c8833201c31c808b16f207c219ec5551169030e06182b9163216a440442d193721cb212cc01307f624620fac4cd0b5229c20f8c1f10b5226720f8c8250b56206a061c77b0b521df2045c1f101160cf40618ad50c862d32061c6430116030c09980eb101e07d458e82f483eb022c0f8833d018604cc075827514f20b4440641f181162a020f2c1f51009022e1fc833d0c5a030c1d981e501162b540f8851d130e12bc22586550946216c2858b5509ba096c12c8ab50fd907c619e808b03ca2b540618133076621e43ea80eb076612b4251850b16aa0c9c39e8b530b99022e061841903e2112c0f884190742079419e80c301e618b41d982ef017e1474257808b077210ac589888e8a3b25f45b541f18832079419e847f018629ec09980eb0c5a004c5bc876f102e1f7c5b082f513ae07c2225ca1516f21d0220ccb5f03ca0cf4061813301d629ec401880505a30bd42bc890283cb0cf406181e5130e112c28e890108322d3c168444b930e132409980eb0ee61e7406480a3006600dc3a982f50e7a06140f7857d0af62b74181833f062e200a0f2c0c3026603ac0f2844b0a3b10644be872c889703ac09981e5083224d43bb817b08961d2a20cc0eb163107965bd87730fae1edc0f28804867b18fc538863f07f2201c1d0856901860cf45e3862d095e223c20c861b05c203cc17781ed05591066061833d178e223c079841908ea14744c085e50a81106620c83e31799106640383a10ad2) (ReplayFast.packedGroup 6 0x207c147c0130f8a24620f2c631103d02760f287430e06172436587ab04f604bc407809d10821fe204ec09d104207943a187030b921b2c3d5827b14f2205c18b8a9f0b1a1a720f2c1e50e0604bc407803709021fe4586828f0ef11206381803709021c0c0f283f9013a208443784450e46213c097880f02aa09c4381897904162662437c9611009213e3108822851f0a3c38144818e061de45498804851f20144e5894083cb1eac04e80f78c72208204ec5c90e0602743d586cb12fa1c0a04ec12f101e02743fc8b0d0ef210143818a4704f61d0c40280a71396120204ec703013a208c25780f70ef2260c40240f7813a208c097880f0b5228a44de886f05b622ac28a8ab5090a2d54427888e813b1c0c1fc87e30f861b5c0f28743006e0a7440287930742178c1dc80c905520a9c391887313be1d7c219813101ee0c6404e828e83cb1c0c4378779053a1e4c16381e490df201453d8935102d04fe48983d2823302d408c412f90de190c3d58805025e22d43fc412f8c7a207c09787030812232a097c87508560ffc47587f911e21d0c506813f006e24b446b812f16822662478c637104223ac31e881f0b52190c3d580bf08fe09ec20785d691d718ac31b88210276190c3d588751046118c391813507fe10ac1c9848308ce186c40282db17761de212bc05b04ad23a613f8a789197190c31b87ab14922082464c32d01a221fa45bc2a7104121d6437880510ea1fe432187ab116b0aa41ee872290eb21d431e881f0c861eac49183ff0e0521d631e881f0b5a190c31b862b0f562084411813b12460aa444787030e4604d4381880517761de413888831362016c10289af10f921be31b882090ab248c3fc428f84660a3a015c2130055213e2a38b64846f038c11b4835814604a40624029805200523f2c05300da2bd23eec5470f7b05fc5b246cb8c5a04b4411469d8a6e13e4258468d89a61452181c303031e19a232ac0130466178c2c9464b8426079a304c5e3051a22cc07080e312fd019e259852f0afe126c03381db9402076a2f2c2990f2917460c287528ac705945d1455589ee25ea2a2c32f00160024184830d07950d9e2a281e706ce12e2294c563031a134228ec18f09de134226bc55d0afd11b623683d6859b13d43ee42cb865613d40c782310026212c12a84cf11920b3416580ad093e192a25dc0a709ae265c5d783d688d701fc3d1442188ce297a200c21d041a217a159c00701290abe23583d68527142c4f38b3882ff05fc4758ab483db16bc1ed83f7157a1bea0f4c453128505fe23a886482cf18b43ff808b0e11024614981ff03b901fe34e809100fe1eb40b3818303da05fc3d886310c7a1ebc43787a682ff18943d6416780fe1eb431280910e6201fc3d6869d0f6205fc04780930d4a129c0b2817902ce05a415982ad02761f943b4850513d606c431e818f16ae1e9c3d58837127e151c1d5898c82ff05fc04886550e6105fe378809100fe1eb434e8013012a001c0be81ed13d204ec3d889b316ae223c41b898d07921e9c252840109c2131a03fc0910e6205fc3d484bb0f62147437889990caa27ac389809503d207b41e3807f0f4e0a1442084c5050210843de82ae8a3b12ec3d8817f0f521a74047809308121a942e984a702f205a426186cb056512ee427817f0f520244398869d0a3a1bc432a8713012a0f1c04087a70976101422b8abc8a3b05fc3d4869d08122bb428e84c30ba505fe048869d095a060c55681ed0aaa1a7404884ad030607b40bf816b02d21ec436585e5012212b40bf816902d605940c181ed155a1a7427085550f621b2c3d7868d012a040429b883b0a521eac2e886088d1b1a7404884ad030607b40bf816b02d22ab42aa87b10d961ebc27081650e62024c204868d0f4e210406986090a6e26d43d546cb827628dc1e2c3c50c091a3638987af087e299a2aac6070aaa25cc427851d880a115c302851d0bd617b4069891b13191556303809505562c8c3d740918d3a02440b2817502ce05ac0b4855503921b2c34686f1106a21043d6484f8c421eba41ac4e10026172c1f787a48d1b001c049840705660ab452387ad0d1a18943d8468d8bde13843f287690d1a1aea365c555039202440ba87a70d96024c1598835107f18f43d648358812291a365c6f10aaa138404881770f5205d43a7801308021eb42878b5a880310042e545558aaa1eb431e86ca8fcb213c17088ca8d9715543d6809102ee05ac0ba81650d3a1e9c365809305660ab42f784570f52181429688af15b61eaa365c7a90cdf004c37885cd880621d22aac091000e155404a81770b9a1ea22aac27f11e1024635280910d961eb433787af056605ec3d48abb0f56143c2aa466f8d961eb4352869d0cde0244389808f0de202040df81c9148e10143d2811f0fc919be0488713011e1bc42e985d5080a09d433747e58f4e0fa43b44767897a169a365c6a5011e1bc4350c0130806246234ec5ad0f5a16c44f4468d87d61e92337c7a70ed20fa43d246558126024437886a5133205e44f546098d7e14dc46d842b1646157c2498ba30ad6159c24689c708ee26341cc80608bcb15543d745cd81221a940ba874f15a21eac4c38b3e8aab0a142af45298f5e18c43d688410abd14765b685e912e513961a783590aad13361098a22884316a42028457106e16741e5436989fa))) (q (q (ReplayFast.packedGroup 6 0x22c1ef83a10d56054434c83b9088a23bc370854d0da903de13586dd000a000c2b286a5148e03da2b2c4810aca1ac431dc6cd0ebe1c0a2b2c48104d61b7400280230042218c2b28bb4890312040028003001a12ec1a8834f04d61b7402c805700a21b5c43585ad0d9a11ec3bc863b0aa61ad4358827b1202197c1f988648d6b1ad43bc86b9149a1b523a1c213127518ee00280030c76003235cc26b0dba005c36c807915f61ac428886b88db309ac36e8027004a28c236bc4bb0a5a1b5c47086d48daf0014001800d0976153431d469f84d61b7400b8249004e06b457d8a530db112060028003001a1aac36b86ad0ef21d0c36a869f09011d0e25d86370dc2154c4c586b48daf0014001800d0dae09ac49186dc897700140018743001a12ec36b4779800a000c36b46c3800a000c135862d025a1a2235cc025004209ac36e827b039e088c0028a79030112ee3a186cd0d861ac413586dd04f60014001800d07ca1ae45da865f14f21de436a8079065613e43bc8079002e171c25d477984d61b7401380250a1e24042cb84dc8e871b0c358826b0dba001400186cd0e861d7c352862d0d1223540968bb48ebf09ac36e84050b5a09ec2eb474384d61b7400280030d5a1c0c2058bb501161afc13d8723926a29e436a4703800a000c356826b0dba1b9435f8a8f0a2224d436a46e5800a000c356826b0dba0084011808b0d5609fc06e8151012d1b0e361800500061a9407b8005000609ac36186a50c5a1a241a886dd0b5217a4302855b0d951b4600280030c5a1a242f480f68d97190c00646c38aca1aac35cc26b0dba008c0108863000a000c006892303cb18dc0f286e08d3f0014001826b0dba008c0108863001a248c356827d0c0e0d441a7805910b60fcc56384af0c7718dc3704565806e005c366851587da2502240c6e504d61b7401080050046000c431862b00190a5658b801684d712040018005004e009428a86250d122e6c03c826b0a96151c35a8ad10da909ae13585150bd60a54302426b800618f4368845704d5145600280030a2a18ec2adc44f08b60cba28ac55b0a2909ae1358096852b000c0028017004e00942cb85b10b5e1ab42b286bb09c2137414a455b8006001400b85bb0ab616c42d786ad0daa13dc2e5856587c21b322adc63f0d7e18f4368826b00ae000c14e80ed0ab609ac23a835b0d3d156e31f86bf0bd2156c17c888f053a005c31e86d104920cbc46283710daa124c1ed85548ab717a431f86bf0c7a1b440018005002e223c14e8249156a0cbc46283710daa15541ed88670f9109ae13584818c621b82135c00500060aa42f34017800a000c00b86cb00190796154869e802f001400184810d5a079435c8021004609ac31686250d7e1b741388863148e2ed436683db0ab6005c358455b94f623fc36a4017800a000c3568607004e1b0c00b89b9006e1b5437c855b00f109ae0f286b9004a001401180030d1215942cc85a904d61b7416d85e68acb0014001868909021ab435c85650dba18fc35f82db152a004c136826f0f9225643584565804a001401188ed176a022c35f827105b609a2240c1e50d72001400185b109021b744248bb50e061b4422b8841161a09d435286b10c5a1a24447821b14721b542b28b570a8e0eac1974703800a000c365c6cb0daf190c35246cb8d72120436e8025004609c413482db0cbf18ac372463b8c7a0032240c005000612042f3c63f0d49120635c80250046120413482db0a2b1894372448183ca1ae413780031659079635c86e101ee1afc0f286310db90796012802304e209a416d86210dc904be4dc86d481ef18e4370409d8c76003203cc0790f5603dc3af88b703ca03dc3af809d00f21eac15382a510421c8c097844510a904be097881700f21eac07b875f054e208414c8793084314dc587412f80f21eac097880f013a102c13e8a8881ef027403c87ab0842207c42a80f71316205a210c0f7100a20ac18ec3eb12f503de40280f70ff20c742108820863b0c7440f85b3013a04bc407840700f21eac0ad8457157a20dc246854d0a8e2d943128475104510860f2831d813a01e449187aa81ef03dc04e812f101e01e43d58b05103e0f7c0bfc013123103de27083df002603dc2e5881e81ef0f7c1d0812f101e027403c87ab02b6004c20580f70e86084c1dc83bb036e10ac1998421091903de04e812f101e102c5a8407981ee01e445e817f0c7e04bc407809d00f217bc40f862d11aa0a1441188370a2a04bc4078b550fb905fe03c85ef013a04bc40787f90c5a18fc40f840b0b5223b452388990ef209fc2708743041e06c40c381b7005e05fc1ef880482ff0274097880f0816291c13f87430b52208c3f187c30dae267c40b8b5501622d9428d85470c0a10ac4c88acb077e0c4c41c41378c5a04ea03cc63f00f102c61ac817e80f31e4c03c81e105de0274097880f103e18b420585a911da291c411813b113209fc09b80b10a2904de52b888e816304bc407854702fe231203cc62d104604bc407875f00f2152c2a987bc80f318fc097880f0c5a208c2f488370ff21d7c119809d017e004c3f187c30dae207c5b685a911da09fc4478bd10ef21d0c215844f08be0adc10d8b650e46146c581825111ba0bd40c3812b026e1fc432e865f0cf202c40ec83bd05160a242f3807910be0c7452d409d813a) (ReplayFast.packedGroup 6 0x4ac215888f0a5a234a17ac37316f90af6409804f00ce205437f813b0f4e1fd42d4880113061dd42078a2880cf1fd40338289901a076e49a8800825720041d0831707be0eda033c7a70b92019c599411d97061fd2033c7f5025610ac3d385a903b61bfc1fc82a70552180c3ad871f077e0c4c033839f0239076e3fa827d100204bc21586cf0fb60f7c1d085e30466004c2c98b61076e26442378a8682571e9c2d486cf0f760a74160812b0c0a0a9c154852d0eb61c7c0ed850b0a221cfc109864b008a00fc0f181d303ae20042388b6083b716a414e82c10c0a151c2a68b7d08260aa438f82a70eb614b40ed86ff04fa28fa0edc6cf0f761f6c1a98b8d0e7d04ae3d385a9053a0b042cd85ed0bd62df4153835d0a9a0aa43ad871f023b1e9c1a9873f00261b3c3dd811d0dfe09f409785d7100213d419583db16c229f42948471006a0e5c534411d8f4e0d4c39f87bb0fb60fe401b806713da04bc2858b69098e262418880410029013e409804f0c5a1e9c153875b023a248c095411d901a16a431687a7023a1cfc07a82a715a21d6a08ec62d0f4e0a9c3ad8923149a1bfa07ac27b0d55019e3d383530e7e00dc27a83c0809f204c2e4881500ce1bfc02782a70f4e04b415589ad006e02165c980c8809f205440980670dfe04ec2e4875b010a1e9c522804e810b16a437f80f50256203404289bd09c2261c08e873f006e0f0208ecad10239021637f85a90eea1e1439f827b0d560214400412b8dfe0d4c085c7850e7d03d615a82db1455019e40a80bf1246102446a88490f4e226439f877509c204ac3ad80f5050e0a8c38f889909c21b3c3ed810b056a0afc15e85850aba019c4068b090a15019e107853b1656019c0f3410b841e08c436787db1096144c406853b0ea61e744fb8b2b132614bc17a818b020e076a07ac20f0eea08c400986cf0fb60b045e2884b0a26203449d853b006a236414688dd0f3a079c446810b01ea050a095c2ab0e3e212449187a700260a845e282c103c21dd411884091132138446a873f0d9e1eec3ed821b0d0a144c406893b005e00d43a988dd0a5e22340c387f10256192432e80e30cf2076414443578a6e12b44b543558b5a26f21a6c22912a108be0f0822e8007000c46442f380060bca197c0030b050cb6001832c8653000c194405d80060172187c0030cbd0c3600187b88613000c45242e580060c2216bc003061d0aee0018354852b000c1ab426b80060c320f2c0030699050600182d681ef000c4a9409d80060b9204ac003114501e6001889a80c3000c030405987d6238a02bc5090679014631f8980804b022c35680510d8a16c405f862d0d120094231809480a318d42fc808b0d5a1a9c31686890576016402b800301161ab435385ad017e0d341aa835700a10166001808b0d5a1a9c2d680bf069a0d541ab83db00a3151404a845901390096001834d06aa0d5c01286a700a21a94045812d0d5a15141ed8057880a05040064051817e2cb2012c0bf165a179a010c445002f1a1c2fd40058c561a22001c0050006005c00680210c6e1b12010c00500060094352802104d6248c59640218042001400186a5004b001400180170d9500860028003002e0794006401784d60014001802108161b04028805900ae101443586a30742005c54f8a7f00f100861358005000600840d680250d4a1b0c37288d50d81009631d80208047084c4664021800a000c13580230042009443186c10d0200dc00b85150d45009e1f680c6804b00140018681000a000c352802500f2005c00280030d46287c36880170656171c316800500061a2415a86190aba1472012c00500061a9407b8051073a18b434486a3004e009414a86f5065e11d4245855b0c721b12135c26b0db901e636a86d900f102c626480b08fc713244d24201899208022b1c56300f10a4e14980788fbb13244d8411d823a01e21b9c37300f11f362648b9c8f9313245d547c3952201e23dec91700f11eae575807889e313242784793953201e23c5ca5100f11de659c80788df31be403c475f94a601e2391cab300f1017e02f80788b07160c03c40f9899203e2381ca5500f10936264824c834b069403c45418a8201e237acb9b00f1147e28f807886530ca403c45878b0e01e2370cba300f10d2e1a580788daf27bc03c46cd89922c5235fcadd00f10c2e18580788d7329dc03c46b595aa01e2358c78b00f11aae48080788d3f299403c465f918201e22b6c9c500f115ae3e680788acf252c03c4565927e01e228bc6f500f1144e2b68078833f067c03c44d589aa01e20cdc19b00f1134e26980788a1f15ac03c450d8ace01e2255c4ab00f106860d080788a17142c03c44df8a1a01e226ec50f00f106a626481a887e713241f941ab899206aa26dc4df00f1136626d80788977137403c44a989b201e2251c4c9105512062548078873f128c03c43778992144a1bac4c90a2d04be42d807881ef120413586dd000a000c07b840b080a2ed435686cd06ea04bc39186b0825f0014240826b0dba102c5da8003080a1ab409786cc86eb001400186ad01161afc13586dd04f61ac4097c69f025d03de24084bb06e20ddc00280030aca1a94249848b0d9a119c07b83750cbe1ab21bac0170b8e12ec1ba837704d61b7400285ad0796034c1cf8bb5014e0fb41e9465f8902001400186cd0976)) (q (ReplayFast.packedGroup 6 0x13d41a140b181aa1f9c1c18385002602c4316879f053a2c343c3876d0bc60b1c30640b18fde0a1405884c989c21f7c24b80848163115c20285a916ae0a24058854481ab13242c68383002603543eb44c9802613ac04242938806238a06ac3eb0ea902161c083850995013e06480c7020e19a2006c085009e18c4408855f001a0354149880c81ab013c2af80d50c62204449186ff001a1cfc01b850709921dd43ed87bb0a6e06cc4cc84b913f6062c10e831b12562e4c06344c9809e157c2fc8aaf01aa18c440889230dfe16b4006873f04e228a44de83db010a00dc285880d12760324105812712f10216027855f0bf22abc06a86311022248c37f800d0e7e00dc28387cd04e20b6c042812716620bfa1cbc39f0a16279c3c5434f87da29a206ac0d50abe013a06ac34f0f1e0a6406a434f809e157c06a8a0f0fea013c1a786ff0bc2003439f88710af215dc486434f809e18c440886390abe17843fa827d069e11141cb85fb0bae14dc2d5880c869f03540f0834e886f125c27a8436869f28443d3400d809e13243d3800d102209ec1a9880d069e0f6c2eb85db0b5a13743fa8497062e1a721a7c34f10010d5e22288f6869f0034408804f09921e9c1a9880d09e61c7c1e087f50b5a2aec07a400d81aa0d3c4068175001a004c27b84fd06ae172a27bc34f101a0da437f44f381aa132415287a6899318e40274463816a229a20cc59914c10f261208b3487830e845c5434f82f60352107c1a904c5042e2ae84da81ab03541a7881081ab013c3108815041e20342d5804f021603543ba8277002620042af8849025e175c3fa83db06560b6c5b0894d08ce026c30d83798b3e19ca107c4ad041e042e3ad80d5069e20443ba83790dfe0f04406851102150de63ad80d5069e20443ba8379101a0f06027853f0dfe20ec35a810a86f303541a788110dfe1dd453d89e70e7e25f43d3435787ee023c3fa41db8366061425d40d5809e1d6c29f81db0dfe0d3c40880d5101a0d5c41d86210fea20542d687850e7e04b426e85dd0f4d035637f810b01aa0d4c3d341db809e076c318881083b7013c3ad81db0e7e084c10786390b561e9c13e85d5025e1384466420f809e157c491820f0fe9076e02786390f4e076c1a9880c86970d2c4c386f883b7013c55d834b03b61fd21a7c631009d0bd61cf85a6807b02dc01e40d58b9218b440a8095835a04b2027c813009e0bd4264809508a617b42d88605102220b406a83590e7e0d3c2ab897b075617b42d884eb073e05dc00680810b4d0356282882d12f5025602780951022004c3e08918812b13241e0881305ea013c06a87a704de204404a873f0eb6141457f818515560b6c449826281ab1dd4409804f05ea0f0426480950e7e03543ad88110e7e16c42828aff0c4a061440a813b06f218144dd850d158d0de61bc8b7d16ae060a1bcc4810a8e148428c84d881ab13243ad804f102213cc01140958eb6204404a831101aa0c941bc40d5812a1d6c40880d507910de61bc880c8617068428f83ad06150f263d3831106f2203428b8aa886f313dc29d84b881ab17ac2d888110a3a18141e480958f4e204406a875b0832118c2308aab012a08a40ab839b06f110664dd84190a822aaa20cc08f001a05dc20c451d8a5a151c457880c84c32edc30440d780ba0bfa03cc14100f1035640887a704f216c406b851d0eea03541d685830019035613c83cb01aa023c04980cf073601340068261069a050228ec5030ab5035e40887a701ae0eb40f281770a3a20322c1c8df05b62aa22adc82d0d751476416855487cf0cb406e40d784f216c440883cb07b6033c04780d703ca05dc28183e710ee1aec02e877505b209821f3c4e110220ddc39183e689930f043d382a7102511c6255823f0b4d103e1ed897a87cf1aec3ba43c1809e2f2217ac2f5009e2b6440842f5809e204417a82590fe90bd602788130dfe0f0439f840f00ba204400984710bd20b7c1f385cb09c213ac27b8541101a186c2d7847905e9103e40882790fea0a743c78233081e1dd423885e909920bfc19688e50d71132613c8013056a1e74128809b030a0b7404a832d007603740e783db09c225ea238caab1021103e13c87f510220fdc20782ff05b62aaa207c013065a21fc04d880107420f4c23388ab15550f0602783c110210f46137897887831fd415ec01312b50a262d78547111d083e406875b0a7625aa095c2b50ba1019e13987bc809f013c3fa88130b52019c316808b102a1bfc095875b041e1cfc144880d0a9e0a8408e888f08560af413b8a47072f0f6c1dc83a110010af63ba8bc50d090a2631688150b520c5c28084b9096a14b42c68b81111d083e47482888257013c3fa8067102604ac4c5880c82571fd404586ff023a23a439f820f025609dc57e8774825716a4009862d102a022c37f88e90e7e0af4447842b041e291c1ed880107422b2c09542bd842a15342a38b7d0826022c37f80130c5a2c243ba8277148e0f6c40083a102570cac27786cf0fb60f441ea8529036e044423980350fa104761cf812f0a16261c13b827f0f15019e02787f510261e9c0338815057a0a9c3ad812b101a0d4c39f85a904fa2004523812f06561fd41d083db0baa138400986cf0f761f6c154871f023a10ac2218433111e14b41e883d514fa14a44c98a4a825709f42d485d5062e) (ReplayFast.packedGroup 6 0xb042ef859f0b5e06d408982710ef106d6119801313a62c9c06c84f50466084c4cc81b5036e1b9c3768035005e09c413182b50c11036631680d9084d098609b813b0c5a17bc16085e90b5e27ac4cc86f113c212342894137826e13f40f687a30f5a05fe1fb817e810b02141304681810a2d22165c085059503ee04280fa880302142004609810a182233fc08513b919a60428838832702140c94663810a278a007c085001d0c1e0428306828702140a14315810a0c52216c08508591986042867e8cbf0214510465d810a282a0a2c0850289196e04289c08ca3021442f4449810a1122327c085136d0d2604283488c9b0214326463b810a196a314c0850d2117fe04286508bcf021433045dd810a19722e8c0850cc51716042868a8b070214327455f810a24c228ec0850e2d093e042824e89fb13f40d681ed027617b42f585ef0bbe0aa41538b6706ba123c3ca87fb0ec21c94119855f0ef60b1c14680e30a39157e0f6848f05521c943fd82a70ec217ac2f684fd035a2d9c2ff85e90b3e157c2ad830f02ae160c2dfc3dd100d160e029839908fa11da2afc1ed091e1fec27e81ad0bfa166c2d7880707420f7c1dd831106ea131a2adc7850e0913f627e87450a0607b439d852987ee25ea0bec00702f913f627e82a705520d740f6813b0bda17ac2f785df0b3e05dc0f28077091e1e543fd87610e4a08cc009851d056a0b1c3bd826d04c6145c0c2880709da1584531451d810a1b6c3e3828d05162edc07080e703a6075c5df8839007e00a618c80288a2f261c3d544fd8276189442b44f785fa1172279c5e913c21232273c4e70de21c4c1558b6e89cf0aa415386e70f0a1c32246cb27084f29642eb827d0ed1013e04283f9006e21cc4f68a09009d068e33980b5034501e62cf8078867b016c49b41ed83da04ec19e84e703da0cf4213813b0552189c246433d884e04ec316833d0f591326316898c884f17ac2f683250b36109c2fe8780884f14442f58177037e07242648427091e1fa2264c13b0c4a1322273c62900fd132609d85ef0b3e1e5438286a700fa099c3bd8493858e124658c8806891f189409d4427827616bc55e862b05090cf624782a9084e16bc2f585ed064a166c1548b210a9a05dc26384e103da1a64392808f067a1b9a247c0f3084f109c246c5af03ea12341428abc891b0a9c159817c83db07b4213c62b027507b62d781f501aa2af2067c0cf0e761e144f840cf819e1bec1ba813b0b5e07a613e85d701b318ac0aa40cf827617ac2d780cf124607a455e862b01a9033e0f685eb0bda0c9421384e1027617bc2cf85af054e17fc55e80d907b6033c0be816504ce25ec3bd8795164e1d120f6c5eb0bda0c9421384e10e0a07a40f6897a884f17b42f5859b0f0215342a78b66884b109421385a689171bac045874e87030534030407188ea01c422f41938b8a064a181c381060512262e18a5c890f170c3aa40598b860162242c4ef0a510b9e2838af8855f16fc157413385c204ca12bc2e704ad11fe1388978869b055c1a6440d88fe1032232c47f08c90e6e23f839a88f711fc23d400d8922003223bc48f001911d6246800c88bf122c006445d892600320acc159001905760ae800c828f051c006414b829600320a6c14d00191146228800c889f113c006444d889a00320adc15b0019116e244800c88b3121c00643998732003222bc4770019115623a800c88171154006440788ba0032202c45b00190e1622c800c82a30544006415382a600321c1c45f00190dfe242800c850b101c00641f588ae00320aac40b00190356202800c816305540064085810a1f9c28180130fae0fac2e5408581aa1bdc0588737010a25f43cf4085810a09c43eb80d50dee1db41c1838100260fb405383d6810b02c439b8085025e1f7c06a86f7070226e43e98841130a003206ac08507020dfc06a81f50fd628fc270850b148e1f7c42383db14361f4a0fac0d5010a18e43cf812f0fbe248c53687d28227142c2ea40d584fa1e7c06a86390fd5035613e879f01621cdc042850701aa044c3e984c901621cdc10d862d0fde17a41c2837f106e14b42bf4113810a144c3ef838106fe0c5c19f83df0fad03561c0837f07b610243e9811d14361f7a058c08509ba02c43f58a3f04fe1bdc0d685c904f61e7c316812d0fdd02c60d685c90bf202c413f827b04ea1bdc3cf862d02261fba058c08509ba004c2ed86ab07b616b44a787d2810b02c404286390f3d021606a87e703ea02c4009827d050a175c2d580850fbd0a1620582848993190c00641f583ea02c4142c637001907d637b80d50fce0a140fa85ad0b561f4c3ef83f909cd0a1606a87e7070610143eb8b610fa507d606a87e7050a28a43b683850fae1324547851109c207d43ef44c98dee1f5c57d8736850b1bdc06a879f0c5a1fbc09687d707da0a12058c0b109921bdc1f687d6899302c41ed80d50fce1fac2d485d30fd603543f380b107b613245018736899313cc3f584e10702004c1c280d50fce16a447684c889e702c400683e50fad139e1c0837f09ce286a058c0b109e61f4a042c49709ce0212279c38300262182264c76d031e1342058c7eb016213243eb8383070a0e0400984f514b9132606a87e70fde16a4009873711aa1bdc096879f04f60d4c26485d481631fac058862b00190a161c0837f006e))))) (q (q (q (ReplayFast.packedGroup 6 0x21e202fc15514b1001600280cd03790016002827300be0f24041405f82ee0014139807900ba073c001805f0b920dda046c2db09f9020e002827300f2017400182bb04ce189434440058196097416982db04e606e40df8199000a0ecc001816510ee020c046861f03ed020e00185c9012e020c158804f0b5e169c27e84bd094a1814202844f0011059600182a70b0d032e0ce832d02c9001613981c7019600143568241016a27f412687fe82cb06e413982fe800b0014065c27302ca227c02e807985b22a5a002c0cb050a023c02f8295039608a43f18079110600120e5c0cb050a21ec19682731102023c15d80030c4e099c34440cb90f60cb413980cb14ea017403081cf04be231a065c2730195071e0e381cb0006172402f83290d59072e0018273048202d44fe86250ffd071e0df81c704e6023c12681cb05761a2416d8269016e099e16d827312aa0bfc23d815a849b189400141cb80061724194805e819721fc1f3400380be099c04d80b700ba032c1ed80030396201c07c832b14de1fec14283d1055e209a0e5c2670196000c05b805d016a055423f81cb02ee00120e5c267016e032c001805f00ba11fc126815508120f6c04d81cb14de0cba0e5c0cb00be252453988028197099c29380cb0395149e0668266878b212404b41cb84e6099c05b805d03960b6c12f81cf04ce02d402f8273078a23542ec85d70b522b9420686210a13202420fc9350ff91036310881a878b1a9c194c17706ed099e139887f065a06f406e887f065a09cc133826903720bfa133c267100e0ca414287fb074209cc57189fd104e1b6c3e383db00be0ad40a082d300c61e54494881902f605dc3b087e104661c9454580848653099c139840d111225da133c3db0812099c0aa41bd84e606f401d814104d1099e43f832d0652099c197c62b0ffd0ca616d847f038e285a133c27311120ca416b843b12c2099a194c62b01190b5e315872884cf18ac40541f7855216d20e5c27305fe29d402e41a5883e11ea0a2c9770ff5019e40e8ad10ec9017e02f803b03961c0c187405f865e015419484dd0606069403382db04ce05d425585630ade1484293850900be07dc0a2405f8b620f1402f4267834209cc0d2806705b6099c05a832f00aa0b5a284c5090c9e18943fd898b0ec1193e3ff898b0ec918262c385ef967a209a2c3c6251751142640c862510390b5e14a82d70ade1b820d2c23f0482168c197805503421b840d282db052a15ba197c141034b0694197827301960bfa27ec63d0c56209a279c15902960182135c3ad04d5139e284897a89930a141ce845e822b045403044c5875202b41e9448d83ae074c32840c181aa20a409d81f50b6212b424680c100ca18141b8876507562d0a060c8290b5212b409d84c501aa07d4246860500ca0dc41ce8053018201c2262c98b0ffd123606a81f500ca117422f83ab147507de13681a115cd01a612581f7106a031c06280690cc110b6009893887eb05542ec437d87d6202a18ec5b103ea1812181c587016a1e4a172c31d0fe50b2e0f082ac82a7054c0304261889e101439a4237880a18120f6c0e301ce19a20f5c14d02ba01820dac269047e06a20c4c1550bb5057e1f787f2807b014c01e414581260ac209bc6830b89033e06181370b92033c4cc41378b92022c31685af025a1ffc3a485110c8603a606a85d2819f18b410d8215025a1d92061c46b019e153c2e480c30de221b413b87790e621da4277818f13d606c2061c7a5019e153c3a783e300261e1439882750ed22a4c05380c310e50366009823313ea0fd448e8bbd15260b0c0348144819f01fc02785af0c0a10ac3d18b830f49028e1d087a4809f16bc2fc859b0bbe17bc2f585ed027607b42fe81370c5a0b04027817b06a6144426487a30f361d3c3c08a3f04660d74188827504fe174c3b486f107b60ab4163879d01e6028c145828d07760efc0eb83a301d219fc338842c80ef0cac2cf8aef12161342027c137027618b40f6804f0e761e8c03b80cf0a1501de0f68137027618b43d1891504fa0a9c37d87850ead013e09b813b0c5a17f42f4859b0b5e03640af873100ee1e042e985d50622278414086f10492139c4cc820d009d01de09b813b0c5a05e435280770a0e17bc16085eb0bda13242fe85af0a1613140c481eb06fa0e3c27986f1006e0fe44cc88f3018e06cc0f7821d020e0d3c1818342831317ac2f684c90c5610120afc2a701b1044e0aa85d681b305f409d862d0bfa166c2d7811305ca131c06c82610e61036609b850b09c204ec2f782c10bbe167c2d782a902be062413e827101b21aa437986ed05961bf20c4c0d90bae08cc00989d30ac218ac00981550d521bf4165832b14d6123206cc037036606140c481b501b1057e28584e1002615840f4815f09fa0614531873c82bf1ba4138872d058e1a4a089c137027618b42f782c10466004c2f585ed16ce0d740be85df0b3e16bc0af816502261cc439586af0e660aa438584fd04fa09c4374872d07f20b1c4fa823713b60a2c0e981d70cd2193c0988ab689fb18b4398812f03d21ba439e885d14fe1cb2089c165026e04ec2f782c10b3e16bc08980d98c5a1d3c06c86eb006e0fe4063809b09fa09c413344fd8e962c9c3bc41138226098206cc27d025e2c9c06c448d90ba1bb2089c13702760aa40b2815f0bde) (q (ReplayFast.packedGroup 6 0x10144dc875701aa0f2c2eb836d09ed099e3b082210ec616a40a28605063a10ac3ab8a0d0eb1097e3b082210ec616a412f83db01aa1d643ab83a104ce21643b082210ec6097c06a8757009e1d7423488a084cf1d8412f875901aa1d5c13389350eb9099e3b08267012208843b185a905de130c4df42678ec2097c06a87570eb229fc0a2425f81221d8411087630b5228a43a581450bae09ec395818f0b221d62110c2210ec2097c2eb87610442097c2ed82670e5614443ae85ad0eae24d43ac426784421d8412f814504ce1d744dc88450ead099e12f822115121d8212fc2210ec202440a283db01aa1d643ab825f025e0cac27682670e5600dc57d874b0b860e843a886b3129a026c052889d0e9a14cc1dc849d088210c420081b684cf1d84048835304bf1d84126c75901aa1d5c1d08145153e1d72110c761012209c43a5827b028a1cac01b85150eb103a62d680e8834b16b40ccc0d514510246048857b0e9d02460cc84ad0e9e18b40a280bf09161d5c048872b0276023418e41998ec2051405f848b0eae16b406a85d70eba06640678762833318e43a7416b87da0cac5c483d5090e18ec0528694828b05143a78643049905160cc87570dd61d840b58759074209f414a8a4707b6097c3a5824d028a1cac0d2826708d20eda0d2c75904fa04741548a4707b616a42ea84e10eae1c3421d832b031e1acc0d283190626088214ac62b0499097e126862b04bd09ce154870c84bf06643ab86eb0ec209dc0b5824d04be04bc2d48a5908d21d641d083db076e099e0b587650ec216a437581450e5610ac046888e84bf1d64315876516c2119c45586430e9d0936375876102d616a40cc8757028a1cac12f8765095e09343ae8437011a1814028844f080a19da126c1990eae1bac3b0815502d61d94523827d0e9e16a402f874b028a1cac08e8685049a2c2a12fc6eb0ec205540b5862d14921d3a12ec4ad144905ae0cc87570dd60514395876302d61d7427d853708d212e20b5c6eb0ec205ac0aa85ab0af61d3c13e85d6849b119c5b08758844b0b6c30d861d0b3e17c41f9820504c508862e38a05128a133c056855e834b0e841db41a188a617b41d5806483331bac0d08763034a1d3c316813b0c8606620f7c453117d06660cc81450e560c74261808c834b248c3b041a18dd61d8431c89230e9d06663b08409134d05ce0fa8064828b05143b0416b8c6e1d8a0a2c75911d21d7446a89350ead048e300808d0e5602643ae852d1075047e494875881331d8435580f504fe1d3c37580918c5a02543b2408d8eba1d8430186010a5a1d4404882ef011a1bac4c7809909c227ec01b831b133206cc0f7821d0eb2197c01340998ba626fc1ed89a10eb102363ae827d011a234c51f40918ec21d74009852d0e9e024428084b9096611a42c68757108e10243ac80d313d606dc32183330676284c23a40918e9e25f4375408d84fa211c234875680a3180c2f583590a8214342b58617024602440b980070aca06940fa83b0807f010401f82350109000e3a28003023e01440468053135e09b404c408d8e8a047c0468199033a09b40a2409995c627f2041c2db110618742f9847a80a31d14001808300a2047c04681a1104a0a9c04c81a1104a1fec3b084fd0b62067413681f5028209745688819009e181455383ab0ecd026604c8609013220940ce82db04da0bfc31b81ea81330ecc1548098828307dc1c082fe811b1d1408f8003010602343fd8ae302d605043828221056a0b6c1698795044a20640bd876100c608cc41386db0f8e0aa439280850082005618c802d00290896568899a84430b6c2f7416b84da098a046c745023e0144041816b011a2c6a0fbc15d05fd0236412808d05a61e5416d88270bc6050415a826d02ba0a9c3b081f7039e2b4440c804f09860c720fbc1f5104e004c037847708ce072e2b0860c82d71d1408f80830006071c136816b0ec209a415282b3174105ae0b581c785b60686310882682d709b40b5881904d201f42a8416b8a8620ea028c0030e0a01443a2805d05b209b446f82290442051605c86a6823f000c02887048107000c382808300a301443d640838e8a000c0414109884a10a2041c26d03422b8c08f40518c5a04b441340038e8a020c57180510e8a000c08480070fc20ab2084c74500a21a9c3b0855110322b440b580030f5a18b4413819914c21544370827311be184428686150f5a18e4412864310321d8429d8159021216c447087fa82130ab41c184770c0a0e64594408395c6000c3d6862d104e09cc2318ae9021101463a281c700061eb4316882701061a9c1208a6100761f84392814507ba01420e3c00715bd05d62a68547001101460288159029618fc1398061033a05d431681c70d9203dc1e4868880a309cc028863f0c5a071c06e8155104e2b8c53041c7816a05d435386890832017a028c0510c7e055413981c703420f2456f41c782aa09cc0ba808302f620643538b85079101460bd8273019a02d40ba8225038e06840e7829503ca0aec26e8050838f09cc06680b502ea020c0e380590d4d071e13980cd016a05d43478273019a02d40ba8a730b020f120dfca7d037b277c4ea81b98c761a520c0c0e701c219420b2c58f0b120a32066c03b02b20372065c1e10301020e0418005172d020e40380050f4a09cc3218155148e) (ReplayFast.packedGroup 6 0x2de440543b583fe1d1a1d8c543062e2a7c2c684b684a71c1c5bc8808848302bc12940218a860082107c4f5149d073e069845c820317240f885d302aa040438341ab8356073a0dac9fd04d206d42cf8a2c836b0b6c0da4007800e0904107408385b622440414225844a0ed41d880828a4b1ec438480050e9100260058008804b16bc2a68405111d0026004802483ff1df40ff87068a3b1f243734025804a1b02280c3a1106107fe57d880883c30c8c2eb815502cd02360ff808c83bb07840ee44e583c21392028c1e100a1033e0f080ce80cf0784033433d83c20cf2274c1e116cd05f60f0817c898707845b741df83c2077a115c1e104550c26184808c843f087c046404d83c2013225ec1e10ab1123e2a5808c88bf07842ab422384460232116c1e10459012e025808c8847154c046418383c2060a158c1e105610efe2a7808c844f089c0464211806208421c4c01307110eee53986b4875b11141df436f87520f52101c00d06de11d209ec18502da080c3a981a7056a0adc5858007027a1e52159c66b0c5109761f085ca84b7100c2e5414780e2051c382825b0b52097413889bd05660e062f488ab05b6220c153c4d3170d096e0a3870504b609c412ec2ad0de1096e15381470e0a01c412e8701009e096c038862b0e120ed444142b38c561c2212ec1470e0a16a42ea82a704b90ab63218070854f01c40a3870504ea16a43558a790e020cbc12dc6430de1051e31e8070826708d42c9407180e216c437d81010e0a25d42d785550e01045622a88aa82170e6422e40718216040438280710223123c302407182021c1408880710e0104463e2855480e3042c088870902021c14009854d0a8e214422a85030b960f6c22f80710739044608086250e09042e0fa86fb020205fc38241018b52042c378862d0e1204ec080808d02660444302854b0aa6214422a861b0c2e11d40388207022904462d481330ba613840888701085607d452186fa8267044438080d50df61bf41d084f9062e0f6c08586f10c5a04ec2d485690c0a14b454d411182161bc43168101011a04ec2a7831d0df616a4302842b17061bf2080c10b0de218b409d87090b52044437d81f501aa0c742e9810116ae0a2426081ef10a1040608586f10c5a04ec08886fb063a035419181f503c21c242d4870109ca2b443e18065075a261c140838110a20dc422e845f0202108c15682b30265044608586f10c5a1c2409d85a9130e04443738383054618144c587010512153442884550c36185c10383f3028e04bc1cf850b08ee12ec1ce825b107904461d988b8821716a408580d50dfa1bec25e8701009e0444302842b1705044626184bd0e020a7437782330216035437d801305521b9c153808d0dfa0f6c296854d0a8e214420983bb0dda29ec374864b008a010408843bb825e0cac00983a10d520f54056851d0775130e25e8701054e0234138827b0dda1de425886e882230e8435486f3025e0cac5b083e707aa04440dc81538c16054a25ec3010216035419cc98b0df5042e52382a7011a16a451486ed04f61ba410984b10a26141c380853b15fe24ec33284b9030a0ce424a810b0afd12c60c784ef15fd129e2d881ee893b206c28887468917200c40389650ee50d0e2db8926867f0d0c397833e890711441fe447f823a1ea2234c44f080a2602155c2ab011905e60bc808c88c7030c51f443b8fc21c92212cb0715ed106e1538aff011905ee0bd808c8357227c0d54419825a1ba21fec3fd080a2b0a1fec9f307061c621f3c49d09d10f4611a82c711650f2613d85d8878b0d441ac8289055211921dbc5c3065628645b043b584e20b6c112860f076211ec1ac83f3040621f4043c263010e02ea1d8c2db00b604840dac1b513f90e9e08b82fe872f179404640f788aa113403880f70c350e062a0825b0de90a6614c808c85d7149422e41ff8a9614342b5861703fe115c17542a58a760a86150808c83fb0a9404641dd928e07740fe84d884af22ec392872104ae1c9c39087250b5203d4197c2a715a20232143c53b0601095e14385f905620784111862109f21ca413d82570e1e0cbc26e80f50b2e159c31b818902821b9c56482b516310cbe13d84970bc214dc11980130b2612c42fd8637076a1c6c191c5ad01aa175a12bc729000a11fc31b825703d50c06153808c826f0c0409b832286530e9c2c9841b090d0296195848707ae0e9c052865082a7178c1468bb703d9051e0a3815285eb13cc22e410b930e042a16cc2a900fd0b4e0c2842c857f0ffc1fe8704855f000c3bd42958b76097e1fb8918811b0234281808d04be25ea129c2bf04a509ce333858284cf16ec2e64243894e090c2d3425f811a0fac3ac424d863219a2091c04f0245088611f8b36828b118430241238b5e0bd2048c4ef12d1023604887630c6e023208fc5d1018d02660c7842c812302443a7864301190246154870d028a023409a8091125a1caa048c7610b5202643a58a2907b602443ae808d028a03d4154870d072604d408f8765027622ac23381230c0a10ac241409984e61d640a283e9011902463b083530e560aa4386808d078e0512046c761012208843b185a904be02644c383970ec20934133876104421d8c2d4825f01321cac289808c84cf1d8404882210ec616a412f80990e560514133859d009e17ac2f6875d0cee))) (q (q (ReplayFast.packedGroup 6 0x304288851316121d22060c81d019e03044134017819e209c00b87090526055414d88290b52175c13e827f0f621d2415482a510390aa6067882702aa16a42eb827f0e9209f43d8806716120472152c21b00ce1f3c3718317096a22c424d8499036e23844c5802f0a720a94155879900a207b4456429b802e1c2406788270526055431c87b104fa175c2d5881d062e20ca0fec1fd00a10a4e31b882911f2202c13bc2a907ba014200bc01700a2022c3d88b770116033c41387b104ee0d4c40e853707f20c5c54d4277802e014404587b10e9209dc4dc881c84ef1d24067882700ce09243bc818f15fe07f200bc08b0f62033c4138067049209dc40e82910e920a4c2228779031e0fe41668579002d0a4e04188288523022c3d880cf06a6209a13bc3f904ed0a1e29b820c84ef022c1ab882913721d243d880cf104e16a4143890301e909d62ae8852819f004c281837d0b95019e06788290c6e019a12cc29b00a1033e1488259103a1dfc067827700061d242d4827515a21aaa148c29100cd09de12c881d019e1dfc47382ef06d2149212cc0cf0e921dfc13b827504b1024e049805084ef13f403342598a2228fa12bc5a900bd0896151805083c30e140284067819e1d243bf8067105218c40018a7b04ea0c8c40e83bb0ffd059e0fe83ad00a1019e06787490efe04ec0b387b1000a1c24033882703c21ffc18e8225103a15541f7880a844b033c3a4877f0026151c2a68a2f07560a4c28f41e18efe033c3a4800504b21c22033c77f019e1d240b387b1060229ec03386b482cf033c3a4877f0c7e000c13a85a903c1033e3bf80cf104e18fc3d882570fb1033e1a28257019e20a431c8b2303fa09c402883230ffe11140b382250bb616ac2708a671039059e1ed88f4819f0d1412b813b0b520c043d881e104ee059c06a831d019e108c24781a1145d0d1612b863710520a4632183010f61095e12b87b1068a0a44028863716ed0d161a287850e110d161488051123e0a4412b87b1068a0d861548050868b095c3048155044a16ac4c5881c8523095c3d887850e120a441a284fd109223f43ff434584de0b5c41383450a0a14a43ff85af04de0b5c413813b063a023c2a685470d12002c1d5847100b2202a1a2c26f05ae209c0ad813b0426207427d853b0aaa0f6c1fb87ff03ea0c7422e84e506e228bc2908ad10ada09bc16b81ad0a310b5e0aa8a4685231ec413788290c1214fc31b884902aa06243ff822509c216ac106881c84af0bbc31f88271646190c41485a903c209dc0b380d5019e030440e40cf809e16a418e88490bae0efc0678708844b28a43d8420d888a236a103c3e5071506d6109838c827b0aac02840b181620142097c80b130e149c3af411f8e0e20245d88796813b08340cb408d971211241b089aa80a3014445d872480a30144394862b011a1c9c02887290c5a1c4c38e811f0b7a095c38585a9013a0554514870f0656024204ec6e7011a1c9c02887290c5a1c4c12b870b01071e141804051823e02343938051148e020c19181550e361b9c045809d0e25020e046872700a2291c08f85c9010625b409e854e810701440468727147e095c08f8a250e1613bc1d986430e260f1438e832b025e020c387818f083504be046872700a21c7452383db0bd2095c385811f09de15741f982dd0c36119c244411f811a1c9c2d4805104ae1c2c09785d70e42047c38d89b90dce05542a7808d0e4e014408f871b025e1c844c58300823f014419182d700a204bc3908847023e0c8c04687270b5217541c0854e811b095c385808d0e4214dc27d80510c6e0c8c25c83170e35047e38782570e161b9c028871513721c6c08f8322811b014404685ab0c6e044a046c0510dce0234389808b0e36153c191408d8dce02342d580510a96175c31b809c827b1b9c02882570e1608943e4409d84ae1c2c1ed801300a20c8c38d871d0f920cac4a682db013606d2046c12f00a30d1413e87130c860d1413e83f5068a09f4389862d0e5209dc38782570e1617e42d485e9013a181422783fd00a22c242a0405184ae1c2c1a2827d0e2609dc387862d0e5216a42f4809d0c0a113c2fc83fd00a20a84584808c80a32c24028409d868a09f4389862d0e5217a40aa8603013a115430d861708ea081c279409d868a09f404e82cb0aa502761a2827d0e2618b439485e90c06055412b870b043609dc387813d0e3215341b8872108ba233c0ac84f3013a143c30c413d8c0617241a2827d0e2618b439485e904ae1c2c10d82770e1e0a2429087210b0a233c1488987027a1bd21a2c6e7068a09c4389825712fa1c2a1fac7130c721c9a1a2c2570dce147438783f50501047e1ff8393006e13ec1a281b312760c6c10e811e87eb095c38580370e4213ec2ab87270a6e06cc49d84b9043a0fd228ec51d04ae1de228ec2570a3a1c2a2abc72104ae1c2c3a183008aa7123c211871887eb00dc38a831b0ba2009c38e42578b92095c13f827b0dce1c4c04a862d0e51095e1fa82570a9f190c38943f587ea1c84191871b126a1c7212bc3f50e42095c388854f0532154c26e83230bb628fc38d81550e4e0ec4373455387ea1c8412b87110a9e0c8c38d82990a76240a2a7c63707ea095c388829d0e4d0fd62e483530e2618b439480950dce09fc32183f48a97188439445278efe2bec3a444b7903a) (ReplayFast.packedGroup 6 0xab41b940c38622129a051c09302c9024623581c90f5216ac0dd87310122030c0b581130de20fe426180a3009e0efc42c416b87e2076c0dd873100261e6c35e87a516c2081c1898394812305ac3b481db03761cc40c784ef00261a1415a87a506562d8404884d1077b119c2ae836e82d7076c0dd873109de07243d485ab164a017c37880370f5e1884009879b0f4a0e84195834f14fa0e440b58a0c872b0cac2778a7d090a0e521ddc3f9006e281c47941db83921ea4285839f03761cc41dd86f10a0e261c01b81da877711fc0e4c1bb0e6207241f8899e8393072453687ae876f12041af86e083930edc37881bb0e6213ec2d4805f0ed20eec0e4813b062e12d42c688e1112a0ef21ddc4fb031e10444da857303610ede0dd89b90e6106ee0dd838d8f5224d43d241bb8a22118c3d7838d03761bc21c6c5ab0c6e05420ddc1bb14f61da453f87a4837729e40dd89870d7d0ba61958a7d02d50b2e2ca82e9070103ce07982ca870703cc232409781e6025a026c0f3009903be07980ee81db03cc07640f181e603c2028c38300a10e2e2038050870f1144028410382060142082c10500a1053e0a7805085db181c17643858c0e11f200bc617002d0e0630d801686e7186400b436f8c3a005a1b1c457002d0d7e2868016868b11e400b42e385c6005a16fc2df002d0b7616e801685d30ba400b43298a1e005a16ac2d5002d0b6e16d801685c3184c00b42d78c2a005a156c2e1002d0aae2f98016854717c400b40a58bea005a00fc01f014905ae2e1816a837b27640de40778b8601da06cc08b01b10a6e2e18328839716f40e5428981420dba0b7c16f15a50a0611a836284c3013c1a2420f8b86083a120c5c7048102462de8090847316bc1b941f3860205920dfc5f7108506362e384c4804f17ac013407984de01e20b0c1f302c105961af87a282a309fc089414584fa0b5a096c32301aa13da08ec1f5053503de00984a301570fbc2e540278a8e2a12012c64301ee009c0aa85130b56017c01280aa81ef009c2d581550ba612b40128639093902ae584893c804f02543118025812a0ab4321862d004e0474474802509da1ccc130801304ae1cb4118873d16c20f7c1958241074206fa012c62d002e16ac321825702aa00940558050804b00942f4838302a20a24151847508aa091a055c6430b9218b412b8017004e047413085e90b5602ac1df82a10c0a1e54215829f17061dca055c01b043613d4316801700262bf457f81b5036e1dac0c68035005e1dcc5b083df06560edc4ea8a7d129a02ac2af4027812a18b400b86430bd216ac038831d01aa009c1a240df88aa005a004c63f001218b44d982390a5a0ab43168017025a06b400484530556014407b83c707561154214861b01be0ad40b2866481ef0efc316801705de206432180d5064603dc14040098b620e04004842302890e0624786430639045607982cb002e0ac42fc84af022a201c4c58b83103207c42158aa70c090ac607982b08037006c00e842d0d6d0d8e15b825086bf098431f87fa84c3172413086fb0c5a005c4be812c84c3190c13088e90e7604742d5805f16121dc2130c35f0c7e18b400b82610df61e1409642618fee18fc3fd844b0c8613e431680170b520d7c29d82610b0a0ad41b1435f8c7e0d7a130c55d0c5a005c0aa8113113209fc39d8a250436143c28684f304c2214c22e40ab815619421afc35f0ff6025437d87f70c86112c1b1c15500261ecc12b8a470ee209fc3f982310e76086c3ce82410ea624ec056866286bf025437d844b0c861fec12b8771056e08e61508794812b18b400b80bf0c7e02544be8418835f0d7c1b184b882c7126c0ea823913f6058c0d781e28477160c328864903ae08ec4e1437d82da14aa1a5c1e703c60114246434983ae0602148c29100a10d1618e854d0a8e0a9216cc7850e590b363b8877315621bb206bc27b01ad076637487790df61c0427d820c825f0a2c14681d901ce04ba0afc3fb02bd0aa60ea81d70cd109860fa826083030a2c14681d303010a960fa82850b62151214dc44f04c20a4c48889808527113c2028aa4852303cc241421d836e1d1a0f7cb070fc907262d485c90c5a05542eb85d3084e1f0c13e84e10b8208c4398879b062e262c15087950bc60b1c1558051096a23741e8828d11c214bc24d81d901ce14e4097c3490cf5033e0a88050818300ec2124067870e014200bc06709da005a033c01700ce13e440e406780ce1ffc06080cf104e0a441a5870880cf019c414801709c2033c413863701d1030600b85070e91019e00b84e1019e209c03382490bf216a40e485d3018205543ff8709096e0a4409741c9819e209c00b84e1147e141c2b88748804f174c26081ee802f033c41380170ffe009c0e483db08121c2440586371052019c053821d146a014210ec64305b1072600b87ff004e072438480cf104e16b432186370bae1ec4414827b01061d220e4c027002e1ffc06788270c86248c3d84027802e1ffc067882701aa16b419185d3004e07243a44027819e209c00b87ff0182009c4918b22804f06b400b87ff01821c24013870900ce0924293880a804f033c41380d500ce1f3c289881d006e24ec10e81b310660c6c2e8802710150306067882710520c8c06087b1124609ec18087090f0a1d22060c0cf104e16b406a85d300ce)) (q (ReplayFast.packedGroup 6 0x1de0518731012a1ba40aa818302ca0c8c31c8747027607d418e848f084601dc4e74183814600a4088c9350e79028e1e280a301cb18e40e840a38146034e31f83c481870fac40440a3878a00a427d811101a6028c07281db030604ec18e852d050a030a0edc82510921df2072c029030613ec14280e502760c7429680c3891e108c25c80c305490396124801b046213ec10d87cb04320394404418d8b6216b441240e5848208c400981b70362062c33185ff075202b434d807b01ca11cc0c6833507b1067622280290a0e290a088c3c502ca18e431f83c50052141c49a8809100e04ec2d4821b036210dc0c283b7052627444704105814a041415681df052d00662dc80188147028c088819d0c6a074604a81b980e21c1a0cec0a3005219bc088c0a3020e04440b5c09500e1044608380950c45028e08880a30c7e076c2aa8028829f034c31f87ae829b10540dc41118222028c0a1c98b005104460698111027a1d1a088c0d3020e028c10d802909f6033c18b813d104a05540d88a73096a061424a83b70522117423a836301be261c4f984db07320ca4030410781221eb2069c0d30c6a0f12082c0a502d5034e0698ba481ef13e401440d38c720242014c10703a200a2043c2db04da00140a681eb033a021c43f405786c602f2014c24d01ee015c014881b01a61ea411581050fed03de014881b029e060c08880f7034a1fdc40183a100ae00a440d844504e20b6c17783b907b60f8c51487010b3221a43398411016e0c22088c0291036053c0a181110fed050e07b89230e021ddc3a080370a2a200a088c0570052206c082c4451706200a02bc1d1020e050c02b80f701620b6c136810185fe01741b1838106de167c15187e30f79015e0a1874101ee04040498701034a015c40c41018052206c0a787f701ee04043a08213020a04420e8c0290819050e3bb8143020e1c0408081d1041202543d4822b049b20640148631103508ae13d832284131e143a041d18e021fdc04a87a90da609643c880d91005050e04980d30fee041c014881b0286053e318881882871ea4082c14f020209f40aa818903061374082847505e2200a083c0290c6e206a080c1fd01ef1ea4069c0290c72206a014c0290f52190c01487a90c7e00a43d480f7042a17e404a87010da620640f881510202095c3a084e10eee034c3c882b711861e740db888d006a041c079814281a717e401487a90c5a0254380881904ae1ddc0f8810109c203dc0a8822b0e82055410a813b16122bfc0c283b701a61814296845f03c60dc40e8845d09e60b8c1948208839f0dc40e7418188ea052c07640f780521ea431f80290f52190c40c85f900521ea431681f102760254380801302a2017c0aa87410eee086c150879105020a7c4468185024e0edc069860508ea108c06f888a81a7113c202888a80ef037c0698474805300a431e8076805301dc312807700521a8438040298052180c07b800504f2056c0c087f7050a023c23a836315ee01741fe82fe830303dc0028777052a01de07b80290bf220640f8827b0d560c0427281810bfa01dc3bb862b07ee109c23d805b0fb901de0c080770e020d8409a857d1005060618080770e0203dc2fc81f1103209ec35580290f7e1b4c40183230fee29fc3bb829d14521e441b085fd0302070e1f6832b00260a241d0865507ce127c4ed887313be09320c0c3f705b6116c1b180d682ff0fb4195801305120e8427683b90866110c17486550abe0c6443940f78e820c0410980f70223266438040f780ee18f407b8777060201dc3a0850512f60f6c01485fd0c0614b40ad845d071e084c312857f0aba109a07bc0770c7a0c0403b87410a0a25ec1ed80290c0614b40ad845d09ca0e3c1b88213083615fc4458185031e157429186e080ef17e440c81f104fa248c089880304ee1fda014c0f7005217ac18e863d00ed03de03b817f0fed01de01485eb06b20d442fc881903e218141b08077124609f41c1811280ef00a42f585f903e21814215870100ee1fdc506880280ef1c0440c80290bd60d8418e8135060217ac1ac87850e8209ec401862b147e2bc4401809b014e1ddc16d83f704d211ec0e183a68053112444580290fee16c42308605060204ec03b881912461c043c2874104f618ac191407780521fdc2d884491116118408840298bf200a42cc81f10c4a0a543bb82db10060f842738741000a09b438080f70f7900a6224888b0052060403b8625103101de3bb8271145226f41ed84e10c56101402f83010c0a1c0440187850dae158403b41818892222c0c083608053112444583610052060609d860508a61012014c301053a1e4416385e306c208cc1ae87bf0da622cc146803f176e075c0f6802903011126224836108a226cc3fb845387ba200a228c62b089317b42fc844f0c0a11240f8444b81be0fda224c0130c4a037c1c082f908ea0f6c48c41df83be098a0e2c15b00760ff40e282fe884f0b6c1b9442586c6017220cc50309f220621bec35f05460df426d422d86e60bfc194822c861f2afc187441185b60bfa204c005057a1d1a203c4ad03050f161e2873087ff2c3c1cb43fd85be0b7403043f785b60e02040c08117210fd6255896e87e316fc3fd43ef8b2e12ea1e2c07f02ca024415e87ac83b702443d683e10f490726048883e83770cac1f6834082d7) (ReplayFast.packedGroup 6 0x26c0148031004206b407780cd016b08ac4c580b50ee103be403822b13161fca04dc009006200840d68029013602ac06080cd816a0aba060c2d50f2a178415a822b0a6e07f43368871123a1dc2055c80704561fcc18b816681370024018802107da017e403822b07f21fca018c36300420024014805f0062026c074815b0155026e004802106c6017c1fe82d50f2a17840188029013602ae382822b0671026e0ae80290a86017403c828502aa11643fd89510bf61114081403b82ba0f6c03c87050dfa09ec01d407984f2030202fc2db010e03a2025c0c1050a05541ab87fa807705741ed80c101dd00c600483630052012c27084e3006203a40ad81eb08b61c140cf83290d3d00c601480090096138c29b82b505aa0b5c01d879500be00c2025c00906c600a403c803b03fa0394074815b0e0a08ac1e086fa807700a429b8009056a0b541fe82dd05ae0b8401880ab00c619b4004836300ba037c01487530f3a061404d80af009600ec38286f30456093c37d83a1064100ee02e8279007603340d5815506ed012e0ae86e10b2e120407a82470e0a0e64025895080f30d8c03c80e501d2056c077c70504560f7c37d40e980ba035c17f82790e09039637e880702b6035a03cc53700260ad416a83fd05ae1e5433680630062234402f849700f202ae3bd822b03fa03940b940798bc2004c3a9879d105e064405783cf0bba29f433c89fe80bf017c3bd86ed09ba060202fc7530f3a06141e686e1092a14ca018c6fd100e07f446a80e50fe50086018801300be00843a3802909fe02ac404405f8052101c02f8009006206e43be815b05b609bc17f82270612087c18780b700f206a411f867281c714ec46c828b036a0d2202fc021005200c402f874681870a8c1af837280bf030c4b140318c620086010805f011a00c205ac2b505aa2d7448e408d8f0a1d12018c05f0042209404680090e0a00c43bd80a182b609bc16d82ff05620cf4052823d113a041422580b501dd02761fe822c806300a42a1803080bf0084412808d0142017c58f8745005226d43a2802909f61f1c46d8435088e27ec297863b0cea00dc4cc809d036503661b1812481430084004870502b6017c3bd82db04de10441848363016e0de41fb405f811a00844128b1f00631d1401489b509f620cc332852f11b627ec24a8435100e1b6c0148519130e0c5425d80ad05a500860108009034a00c43be8747124606e459d8808806300a401080e909c2023401887b511b600a40048021011a017c0d280310e5a1abc39980e909c20bbc21a84470e7a01a6053842d16320fb4034801313ea2c6428a82c300661a02018c05f0f0a00240d2805f0052006c07484e1006214dc41986650a5e236c4fd858f0b1a0a6421a8795062a1dcc05080e300f500c601480090062017e004802901d213840d2892305de1bb437986a90dd208c429b88db097210d42238b750a5e0c6c2c683070dfa18ec056807b0cfa1e7421680e3021a062c1674021811a008441287fb033a1d12010c021144e1ff2010c0d9011a00a402f819b0e7600841f1873c80bf023406c813f0052150c00481cf0df61dc4137805f03120b6c2cc859504c60dcc132844b0562134c1008118827f00a42a1813f0f0a1cec0e7c0f7041904fe0148543001204fc39d86e9041a09f42708188827f09240148543001226d40ec815b04fa05540c4811309c216544ae82b108560b5422e822d00e60bfa06cc08d00521424004802901b204fc0e7819b89f614dc0cd883311b614bc4fd84350fe61b1c1f68037173e0c520e7c173033713ec14341738df61dc40ad826f00be10440e7830881b3002406c813f8e761ed4072c44507fd00c6124801b002613ec29b88db16e614bc1b28299086a1e5431d88dd13ea17742008031127503661248029003608c400484fb0a6e199446d84b916e614bc4fd8365041a0a642c684350f2a0c6c18a87f303da02b403d408d81ca0364014808d0e8a024c5268704811b00a406c80e500120694117808d0e5a05cc3be408d801202c407281e101aa11d423380e909c203644918029002602343c287470f6a1cf405383ed027d05ce05881e101aa11d406f836301d2138422e85ad034a150c25c89b506220f2c4c385a10b3a09ac1be800b07320ff4030816b86520dca046c01307661ba438386f30dfa14ec046414382861fea072c0d900520394088c98b0ff903960148543002603dc07287b30e761fcc046c8db042612e449d833b066614d404640e58a860c5c25c406d80da07ba06cc1fd0011028e15189808117004c3b780d880ef04ec18e8423091e0a840884009814618fc05180e502d6039404580a3001200a4568808b01ca07d4142807703a2028c004813b063a261c0b985a112ee066c1db84db08be0ca41b882f4801304ec18e813d0542123c211800902230a9406f811106b503960ed80e50145076e0458077174e060e2d68150811701dc0c180a302ca00a431f808b00e22d140e8c5a902a1060e01480a3030605920e7c3630595060e31c89a2830309fc0c440a380fe028a095c25b0de104460fa8285011e0602051c38d02c901de01480a30e6201dc0c18747027604440fa831d012a18fc3748745050a0c8c12b81cf0e5a117c568852106e604ac1db41118052028c08881648307028c31c873080ef028c03b86450e89)))) (q (q (ReplayFast.packedGroup 6 0x16840e081cd097501e60148909001101d613c827d0e8901b611a865d0325018e31e800880bf0d840054021800a055c03c400b80160082018c27f00d100860e480088017190c004c009004204ec180800b03d60be40b5801995a200a2005c0190016008409d800900c60024010805f006204ec005801900da08ac01482b506d20ae202fc0090042002c00c803100be00a2036c3f7084a104202fc36906022b4402f806989ba28fa018c019004204ec0048071000a056c0188285063a07d422e837100f20e72018c00900320084038800b02b604ec018806385fe01741b18380806300240148021003200c428183fd006201c4180815b000a01e41ed86bb13161dc2018c07102b60c040e8800513161fec14281f508ea0d8c074807907f9006601080630a06004c00c825b00e10066004815b00520084004800b0062104409d83f706c6109c0fd806100e6018c28185c90aba00644bd83db08ba021c06183430662221a031c009004204ec01883f706c6109c00c829d06c20c040058063143a06141028141041601a43a28507036101a63468a3e80c704ec1fb8363084e056c20881fb00c201cc031828503ea1172031c145009100c6004802102760064014829d060200c4031831d03ea16c4272806903d62b440b5406982760332031c0630012008401880290b920a741b0878d01820c02031c009004204ec00c800b00e2056c17f8063050a0c740fa806d05d5018e004800b00320084038815b05fe00c401485c902760c0404d832f013900c600c802900420024180800b027600c4038806300d2291c05a406981aa0232031c009004200c403880290276006414e83610f1a0c04055838100ea035a018c069003300a4010800900160b6c16f83fd05f200c4281896704b601c400c828503ea023c22e80bd00de037200cc0630e76006439e4063857a0b92018c00907fa018c16d82b500420a741b083010062002416d82b5001600840148323028a01c43ea8b1901af0b443b8409b804201c4281800900520574005806d07b6122c00c82e4806300a43c687450f8e1b6c283866d01c5002e010813b001200a4005827904f609b40388031053a0bdc17e809b063a07d42d884e5016a0336568855501860f6c123837108b902d6403877b01ae0e0204dc009004200a4005827900e209b413d80b50a06026a05ac80716f21fea04dc9670169002e010813b001200a4005827104de109c038803106c20a7417e878d0136030418e852108be0dc422e83db01ee25ec04640c1805202ac2818013016b057c2e540ab8e8a1f1c36d88070ff6084c29d83e313b6196a04dc02103ea002401082db0136030c2348503010d026e01886cd01f2096c024c1150ff5002e010813b00920e0401880210092002c038828305b201d60048021053a00a42d4813b06e6037c1b1846715a2030c194824700c210141cc812d019a1f52005c021009204ec1c0802900420024024813b06e60a7417d80df06c601a44b3850302b605140188ad101860ca404380610a32261c03a83ef034e002c1cc884d08b901d6302824706f60e6403a80db08b9021e202811c80d300240ad8021028a00c409d80290e8a1dec10988cf01860e041b9846906c6037c194898100c20e6422e828500bf262c3fd403180420c0400440218012008401882db04da021c08040318052002401080310efa026c05580c100d21c1c133805e80d301a40ad82ff00ba0d8c05a406981620bfc114805d06c601a41ed8202818302ac04d802900120084018805f0efa16ec11182ff02b6173438340ab80520024010803107fa0ad43be8809163206e402d841e813700c43be80290012008402f827904ce1c1a034c55500bf017c412822b0ffa262c13d822305fe056c129405f904a202411587fd05b60ff404d8b790e0d016e0ae828500f100c6318803080930bdc004403b855611341d58aa301da10a2018c05f001200c401d8021035a00a402d82af0db601a40558795100e2c64161801313ea14540668033005a17742f386570d2e11cc1a3843501ce2c4402480fc80d300840d68029001200c402d82af0026017c3e3880704b21e542f081fd0a8610644fa80690a5e17ec1b2814c80bf00ec0108029001200c402d870504f2056c17f822300be02d615880ab814a0e0202fc15b0052262c3fd828503c211d201dc021035a00a4004803100b60abc15a84910075012e145828d03a605840708272807700241fe815d004206b4014803100b6000c3828279007601e414287fb009600a4004898b03f9016e13d805b05b6021c1fb86b506de0bfc15187e280b709ec29b822b00be0dbc1c085950bbe0a8c07a81510bae1f8c1f983db05fe016c09380b1015602d44388bbb0ee102d643887f28157039437d84450a01026e0ae815500f1017e16a80b50562026c060805f015502d604d822b03fa02d41d887f2813709ec1fe815d045600ec04d804b13521bf204dc1fd15a213740c0833880630084004836300ba00c41368087082101a60148543035a0abc2e380a707da0f4c2c68419096500c60148009004200c404d8069100e06b415780d788ce03362e380a707da14541e983d7066e0ccc520406986c60bbc115827b01ae02c422d85db09c2137424b80690f2a2b4414c40698a6e14cc5878305082e111422387f30ee21b1c034409b8012) (q (ReplayFast.packedGroup 6 0x1f4077835480fb00ac09b80ef00c604044c380f50f1500ae015807d028e0254040804f024a0f12040c07d00560c04027812502fa2cb203ec02b01121c1403e82490f0a0aba03ec081005604cc16d870504920abc28380ed0086030c4c08ae301c200dc0f2807d16e103b6382802b04920abc07083c7125d02263508924810300ac124812d028e18943d082ae805703b401588250e0a04cc180808d005603b4412813300e20444040836080e30304135402b8276018c080813f009e18f4038831d017a032c04a807f053a0d8412380df00560e041ad811b011104fe07686a10e0d04ee09686250ef62cbc38280f9853a124c3ca40ed81da004c318877b0e0a08c40758255030a02344c380f8826f009404840ed805203b4318877a81db18c43828745006e14544034089811203b2099c705012a1eb2047c08f01c21b12097c0e112ed04b631086251049044e2fb8112800309840004027804e0002012c02500010496185800082470efc00041218a920002004c009067d047e1e48000823b05d400041198aa2000208ac2210001044e12180008223048c000410f801204da027c04f000104261818000820b0d4c000410389be0002080c39f000103f6358800081f708e400040f98d7e000207bc779000103be285800081cf00240f840e5864e0002071c325000103860bc800081b72a9c00040d794f60002066c0090941032e2a38000818305dc00040bd8a9a000204dc4c70001021e252800080d712fc00040698b5e0002033c5ab0001018e2d9800080870aac225403d8a2e0002015c0010b660aac06f844d07560422014c17b000100262568001801218ac000401b805e0d02000c02b0002006c031806680370024316806b020e00ac0fe80090c5a01ac083802b053201ac3ca802900361114210401b8052268c01580090c5a01ac01e40018012000403580b480030004491809a8003018c01580bd15c206340cc81fd037201a42838013017a00ac0048b7f0462006c04387950f0600a429780090bc6004c01582c7110a24cc1e888dd013e061c000812f0a720c7c1b281af00860daa05ec0090c3e01a40dc8403005213fc4bd4069801201a454e8069001200ac18086210e8d02d6316810681571884570406980d20024051c62d00fd01a60348183013700ac004830100d62cf2043c02b053101a6004862d0056018c035810700d20c0401582990f2a00243be82c7023d01ae312800880d30694001406783e61ff201ec301020d00ae0048625005500c619e82fe8057002431080090c5a041c01e802b0062019c49187850371019e0148111005600c401e80090c5a041c2d487850372012e13e811280630024310803d001218b4083802901ee00c42d68923005603540dc8a2900ce2b4407a804b0e59019e01e85ad005214ec3a3883b0f85012e11880090c5a041c01e85ad0052004c29d81f500ce0a7419788d90f2a03d44e982c7025a1abc025803f071e04c410b803300d500c60148111005200243168107007a2b44018898b0e7500f603180090c5a041c0a1882500560d840fa8087035a1b6c3e3808d0372056c142847503420a74233879500d21dec137803d070901a6014853b00d20022043c143104a106436d87c7001218b408380290a760abc2e0802b06c2021c38284b90966163440383ed014e145419983d4810f07d4316810702b60a1414e807988ea1e542338069858e178c2e0803f0c1a15d40f34067801218b41b0810680c71884004402b8c56002200ec5e30265006615483d080170aac0514009801200ac319801d0032002c1cb8009005610fc21080288057018c015406589020d7c26c402b8052019401580190016002441289230e0e019c1e3801c80cf20944918707031a004c0fe8747026a09ec07a85d709c620241ed8bbb0efa0b6c195849711f6132c0c2855d12e2109a032c0090052007401589090ff900c613d806880570064180800a803b00640fe800a8033018c00480310056019c00c801d0c6e017e1e38706803b00a40058009124624245804019827600ac018802900260064004853b042613ec46c81b51326079c0f1804100ca1e3411981d503ae074c4e984cd0cca00742c6805f01c607b407d8197021e19d403d864680cf00c40158067104a002421f80290a86141c46d4067806200a427d82130a7604ec36d87c7005600244c980650f1a08cc07182b506e615741c9857e80cb0a74005405f8a7619942c684cd031613ec29a821313ee08c40f38041036a264c46c80e303da0ad416283810476119c217841c8057002c033802900120064018805f00ca18dc27d82130a7606b4009870702c6079c0f18367043a1334015821103a6003c02389f51391019602f80290016002403289230c6e0442032c00b00ce017c4128029001210e42d24031806200245c780290032002c004806501ea262c4ab40658062209431b8008806300640058009027600c402f80650b5203d437480790baa1cf41f4872d05b6109c15383f680f3002c00c85a901ea1ba400482710e5a0fa439e4065855e017c018870500120fa44034031801601d402f8009005200c43a2892312121cea018c019027600c403c87fb0b62019400c80cb02d20f0c2b2404b84662364025875280cb002c3fd813b0042261c1fe816b01860e0419680610fd20bfc090806501ba) (ReplayFast.packedGroup 6 0x4e407f4033801600e4329865d0066093a004c00b06560f943e3842f087a17143418008807b18f44034033815e11b2016c63d0e0a0afc070830106c204d43c2829d0f2a002c15782310e0a1f1c36d80c50192027c019802d00da064c324824b132900ee00584870b1a083a018c00b09d61dc4011873a80570524018402782b6001413782db0142010c2088299043e089c18480b9004d003e2cd85a3010e1fb2005c00f001603bc03389bd026d007629080e4801f002c033813701ea03da005c00b003a000c015803b009e00f40268507002e003c597804900f20ab4061838101be2602007c01d007a00ec026800b000600ac28380170426013c03487c70db60a743ca80490466003c302852d01b6192c4c9841300820214164834a801f0074015800f0ff5005e109804f00d20d840288b2f0266033c302852d01b6037c00b827508ed00f601d804f00d200ac00e87fb02461814007c42b001d00ee00e8825174a0074412800b038e007401d803d001600742ad8002807700744128ba5003a2094005803b008e188416d4047803a00f2013c0f1004d00ee01d801d104a00ac00580030ff61f1c124870507f200dc02382db0086030c4c0835d03fa11144c883bb018e0a643ca83b9161e0e8c1d08531056602ca023c01d167900f6047800a807700745464027816e036200ec00b00760424069800b00760074013810900560c040be8096807700ec009802b00f900ee005801d028e00ac281862505b6030c31e804300f20e2439a402786c20076005801d004e04240a7403582e22532013c00b003a00ac31884090ff90076015800b0c621ff4383801307f600f44ac874680170134005801d00f201a4038802b020200d406d898101ca040c0134035806a01c43bd82310026013400e800b009e01a4080844f01be18141c080170a5a048c15a855d0652261c2798477071e00ec3d6821504a215fc0c284e1097500ee026801d0016113c06f8035009e005c19484f308ee0e3c2ae80690c0a048c296807100ee1d141098ac4806b01c4026800b003a1c14099830100ee0232005c071174e00ac03887fb104a002c017c445001f2e0c403400b81160074026807100560404037800f0716002c4c0835f076e030c00b82dd0102261c0d384a906fa01ac0b7400f80de01c4045877b0462007401587fb0f8e1b6c01d87450a0e07f429f821315fe27dc0db81e7030a062c0178035076e26041ae800f008e196432483a5015201ec086879c807701340ad801d00e2040c0408477007601ca040c10302b602fc0808363130e03a416b84a880e700740268071002e0e04040847680df01c4026808b02b6007415580df070e005c23b855d071e01bc3a2850703fa14fc109857e80df01340ad801d01be0e1c23b82ab07020ff4037807300e2040c13c889f0875022e038877b00561fec3e386db0e0a0fe40458445075a2e2c4c883130632162c1d185fb0af214fc2bb8531005219a44fb8744811701c4382802b0ff61dec12c87950116201a01dc59500160dc401d408186be0ff41cc8980807700ac08080e506da026a00ec0710ef61f1c36d804d00560404597808100d20c041b080790462007406d8981053a039428d879509c2040c16385e30e8a084c20d8187051a06dc0da802f03d900760388b2f01020c0401587fb0ef61f1c209829d100e1e541d083df13be0b1c2e0803b0039006616383df07421e740568a8b003102060388b3c80cb119c551402782160edc26a835f00ca05b4013407180e200ac4b3807d84be0592038c04d00e218944b3825f00ee00ac39d84e707d61fca03cc04f00d202f411b4077809e01a40158101020603ec14e80c101ca032c123844f01be0aec1d78739022101c601589670c62097c3fe401b8632006a026c63d009a00ac1f8404d81c218f41b0889680770f445db81d7019a1712015c02b0076248c09b403b805601f401d80a30002025401d862b0102225a01dc07d005604040268285007600ac03e804d03ea0a1404a80770ef61f1c36d804f165e0c740ad8361053a14b403c404d812a01f402780630c56013406d8071130e042c3f4860480e3025403e80db00ee013c080810300e203f4088811901c609141af80ed0a550136315809500fa0e4c03b8987009a1d14283821313660eac03e8095009e00ac03181010a5a25dc1fa84d709b5013604a862b009a225a040c07d0146020403b804f005609bc1fb847b022e014c04e40a3809e018c1d5847105e6044204ac07d0056040405180a5050a00ee000808901be02540a5803b019d042e08080cb06f90296052864100fd03b6080810301820772051c0a3014b01f401586250c7a0a140ad806181120002026c07d00ee013c01580630202040c14e8361130e03ec25d804d09520e6c102834d06be0ff40308247068a0e0203bc07d027a00ac05280770c7a04ba052c07d0246013c18e862f060201f2047c26f15c6068a03ec08f00fa00ac1588092811f038403e812d011e02941e285cf011e034c052c08f020200ac1428095014a056c16a80c3070205ac1b184e900c2102c08540e18c7a2a32047c0a500c60404081808f06be030413585a7061a091407181e5097a026a047c101130e12a203ec07d005618c4047409580c60eac0df81130575022606f844d08e90206084802a80fb04bc015c02b026e))) (q (q (ReplayFast.packedGroup 6 0x7d4000803d01be05642644011800a003c44b8641000d003e0028136801b0a3c002800d004a04ca006c00b000a02443d684eb0b6e04aa004c0050c4a02d2003c07f000b00140338007001e00640068199137a004400481b90f0a0c045674009800a019c0068007001e00640cc8015001200ec37d4009800a00440048067001a28a41ed89bd09c209c401b80c9024e2cc42084015800a001c0088067001a28a41ed800f0032066412486fd0f6e1fcc3c28037088a0a644c882c10776031c1dc8b0f01660e8c298853d05650046002800900ce0034514800f008604140088747009e01e41fb89cf06fe032c3024011800a0414033800f001a066439d873d00321ba45588006801b002c002800f0032041400681b9076a0c043c2800b000a001c0048105001e006400683b5009e06e439e872d0afa29fc093873b01aa0c74044811d17210036005800500120414007801909da004c00880150656003437986a90dda008c0c782990582065404c84cf05ce02b424f865d15e61922006c00b000a001c00780190012041400884ed002a0cac009803715f60fb43b580c90262121453e834f07220b3400f80d508ce002c0028009001e00640828011002a0fb401b80c9024e00341c7834e802b002c37e8a3d0ee5004600580130e7a1cb4374832b07da029c00d400f800e002431b80150066002c004800f05b60014138810500220054015806714520fdc213847b06b20fcc3f1820505fe03441344015800a001c00889230c6e0c043fe83dd10110046008800f0c6e001c02f83c7028d004600580050012019c0078a2907b626f42708637020a1d1c39e804f06560fdc21384670aba1222007c00b000e001400784f50022248c00a80230ee60f743b84015800a00444918bad0c6e001c18087fd0f122022008c00b001e18dc0028105076a0c043c280110dd9003e0038005020a1cf439683e90dd2248c1ee873a800f001408281fd001e02c400c8015001600140078019016207f4004810504e20b6c208833d143a07e400381a9017608fc132401980ce012a00ac00b09da005401187850dd9005600580130dd21cf4396832b014e0fb453f873b01aa078423a846707ad003e0028637001e00544918bad06c21b7c3e587fd1012002c1d0801316c2277c1ca40158c6e00541b08706802b18dc0fe8785001f001408289cc8013001403381e90c56003c00580090ac2001431580670c4200641b08785002a066406b873b0d5e1ccc14e873d03860b0200ac00b003a001400485610c4200641b0878500421cec39686af0e660fe4118802d053a0b041638193007e0052010c105000900760058005001218ac2b0862100320d843c28079009e019c06a81f5063a0a7408f80cb05821cb42a285e3058e2e4403281ca80331e14002874701ae047c3be83db1012029c02040098c560024007c621037100260058005005207f4004830100ce18843fe89070e8e26f40ff40098016001431580d5023e019c0cc83010c420ed2002c00b001200743e3801300320084017800506ea201c007832b104a009c0fe8259012614fc3ca87fb07ce0f7c01a8b0e805f008400c801d00121dec01c802f008a1fec403803b104a0a743ca800b06560f7c00983e7074225345b080af037900c61d08013077210cc2218030808b002c01784ed0ef6056c14280230e8a01d40e2805b01ba2c1c02b8202805f00e41808825025e00bc3fd403b87420f7c5c540398016004c3e38361104a07f429f80930ff6201c19583df04b21e542f083e70bf600d621884410063193434b803514bd008e011800a8043002c0048019003a1f1c36d87050042000c02181ad06ea00c43c2812105321e5411980390ff605fc4034039801600dc27680130f8e1b6c031880706560fb40648129026229f4242834f037617fc1c883110c52026c24a829a8063000c3c281fc80430074382877b0032002c40383ed065603ac009801b8f3a0ad457783bd07ad0066005801d0f8e1b6c00480210032000c278856101562cf41b0829d0f2a08cc01887fb100e0cac1d083df07ce00ec00d89df02a500c60278069000225dc1d581148033002c00e877b09da02ac011800b00120074010815b0ef600c40558621104a1584009874500ea0a743ca85e3058e00e43fd8019008a080c233860c808b08a402281f68033002c16385e30f8e1b6c1ed8807039611bc00c404580aa014c176401987420ee42218018807301e40ad828503ea016c1ce845c806300c43a280c1087500c6005877b04b22c9c3ca4021803a1c1401080030c42020c4124021803a1c143bd862101f2209200ec00b001218941478021000a0dd4018800f8016056c1378411008601a40278079007a109c007801d0fc500c6005863100b22022010c009051e189431880210016056c01c8301007a2394018403980722022010c0090c4a0a3c005804507fa13ac2078020808b002c13c815b05fe01741b1836f0fc60a8c1c0404180162bbc404403d850a018201cc059001500ce02788a9056100b609889f8801318ac31e80e1009e0c04004880707ca00443bd83f7084e119c2ae803a802312c400540098c7a03841b0802d007a0f74005829d0f2a0c04276801307ce0d8411983930012002c14e879506020cac1f383e5055e0d8405f83930f8e1b6c5348207128a004408780450066) (ReplayFast.packedGroup 3 0x1a4027802900f2002c0008025001a014430280db0196037c23b839d00aa0074010836e8003001c0078807000e00240078011004e00a411280130f8e006c00a801f000100a6321800480170014003800f0ef600a40054027800a001c00785ce8017002c3a24005800a001e31f8006800300c40004005800a041a006c0cf0019009600280f280472e0c000400b9612002a010c3f30015007e53e800a803b001441e401b87be000200cc4ef00150056195800a802313b40054007800a002c00084eb0b6e09743d24001800200140b24001802a001400380b50022000200ac005001e2e9c003c63f000d000603c800d0022)) (q (ReplayFast.packedGroup 1 0x92001c007000a003c0048003001600a400c80170b9d002e003800f0016039c412804f024618142158023100d002e31c80048013001c004800f004e) (ReplayFast.packedGroup 0 0x580030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486805 : (runProg 6 (evenMask 217) (s2486805,get4 s2486805 0) p2486805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h36 h56 h58 h64 h74 h82 h94 h100 h107 h120 h123
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486805 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4140 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1171 71),Z2242,(R u94 Z3202 94)⟩,⟨(R u74 (R u65 Z421 65) 74),(R Z1441 u90 90),Z2439,Z3613⟩,⟨(R u94 (R u74 Z690 74) 94),(R u37 (R u1 Z1666 1) 37),(R u36 Z2663 36),Z3954⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57),Z4050⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4160,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1213,(R u101 Z2313 101),(R u64 (R u56 Z3266 56) 64)⟩,⟨Z497,(R u94 Z1535 94),Z2511,Z3825⟩,⟨(R u71 Z749 71),Z1732,(R u101 Z2729 101),Z3974⟩,⟨Z952,(R u57 Z2067 57),(R u121 Z2942 121),Z4069⟩⟩,⟨⟨Z264,(R u121 Z1277 121),Z2346,(R u64 Z3283 64)⟩,⟨Z551,Z1560,Z2579,Z3914⟩,⟨Z777,(R (R u36 Z1842 36) u164 164),(R u56 Z2769 56),Z3993⟩,⟨Z1002,Z2145,(R u57 Z3012 57),Z4092⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1388,Z2372,Z3386⟩,⟨Z602,Z1592,Z2647,Z3936⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),(R u56 Z2811 56),Z4014⟩,⟨Z1076,Z2226,(R u57 Z3112 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4145 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1177,Z2265,(R u64 Z3218 64)⟩,⟨(R u65 Z430 65),(R (R Z1468 u30 30) u157 157),Z2468,Z3663⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),(R u36 Z2667 36),Z3959⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57),Z4055⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4167,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1225,Z2325,(R u64 Z3271 64)⟩,⟨Z505,(R u94 Z1542 94),(R u121 Z2525 121),Z3895⟩,⟨Z759,(R (R Z1761 u66 66) u100 100),(R u101 Z2742 101),Z3979⟩,⟨Z966,(R u57 Z2080 57),(R u121 Z2973 121),Z4073⟩⟩,⟨⟨(R Z270 u5 5),Z1341,Z2351,Z3321⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1569,Z2594,Z3922⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z2786,Z3998⟩,⟨(R u82 Z1011 82),(R u74 Z2161 74),Z3052,Z4098⟩⟩,⟨⟨(R u7 Z339 7),(R Z1392 u123 123),Z2383,Z3427⟩,⟨(R Z621 u5 5),Z1598,Z2651,Z3940⟩,⟨(R u82 (R u65 Z845 65) 82),(R u37 Z1913 37),Z2847,Z4035⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2230,(R u121 Z3132 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1194,(R (R Z2273 u100 100) u107 107),Z3252⟩,⟨(R u74 Z473 74),(R u94 Z1474 94),(R Z2486 u128 128),Z3670⟩,⟨(R u7 Z723 7),Z1712,Z2688,Z3964⟩,⟨Z932,(R u56 (R u36 Z2023 36) 56),(R u57 Z2928 57),Z4059⟩⟩,⟨⟨Z158,(R u57 (R u26 Z1239 26) 57),Z2335,(R u64 (R u56 Z3275 56) 64)⟩,⟨Z515,(R u94 (R Z1551 u90 90) 94),(R (R Z2562 u58 58) u178 178),Z3900⟩,⟨Z769,(R u36 Z1820 36),(R u56 Z2755 56),Z3984⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R Z2112 u107 107),(R u121 Z2978 121),Z4078⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1363 u28 28) u155 155),Z2359,Z3328⟩,⟨Z579,Z1579,(R Z2619 u179 179),Z3926⟩,⟨Z797,(R u101 Z1892 101),Z2798,Z4003⟩,⟨Z1023,(R Z2191 u171 171),Z3098,Z4102⟩⟩,⟨⟨(R u71 Z369 71),Z1427,Z2401,Z3449⟩,⟨(R Z650 u69 69),(R u64 Z1615 64),(R u36 Z2655 36),Z3945⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),(R u64 (R u56 Z2861 56) 64),Z4041⟩,⟨(R u7 Z1139 7),(R u36 Z2234 36),(R u121 Z3142 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4155,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,(R u37 Z2285 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 Z1528 94),(R u57 Z2493 57),Z3756⟩,⟨(R u71 Z742 71),(R u36 Z1727 36),(R (R Z2699 u100 100) u120 120),Z3970⟩,⟨Z945,Z2052,(R u121 Z2934 121),Z4064⟩⟩,⟨⟨Z162,(R u57 Z1253 57),Z2341,(R u64 (R u56 Z3279 56) 64)⟩,⟨Z531,Z1555,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3906⟩,⟨Z773,(R u36 Z1831 36),(R u56 Z2765 56),Z3989⟩,⟨(R u82 Z997 82),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z3002 57),(R Z4088 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),Z1369,Z2368,Z3375⟩,⟨(R u74 Z588 74),Z1585,(R Z2641 u123 123),Z3930⟩,⟨Z802,(R u101 Z1901 101),(R Z2803 u120 120),(R Z4009 u107 107)⟩,⟨(R Z1046 u5 5),(R Z2196 u171 171),(R Z3102 u123 123),(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z398 1),Z1437,Z2424,Z3519⟩,⟨Z667,(R u94 Z1635 94),(R u56 (R u36 Z2659 36) 56),Z3950⟩,⟨(R u82 Z897 82),(R u101 Z1940 101),(R u64 (R u56 Z2874 56) 64),Z4045⟩,⟨(R u71 Z1161 71),(R u36 Z2238 36),Z3158,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4141 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1172 71),(R u36 Z2243 36),(R u94 Z3204 94)⟩,⟨(R u74 (R u65 Z422 65) 74),(R Z1444 u90 90),(R Z2457 u176 176),Z3635⟩,⟨(R u94 (R u74 Z695 74) 94),(R u37 (R u1 Z1672 1) 37),(R u56 (R u36 Z2664 36) 56),Z3955⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57),Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4161,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1219,(R u101 Z2317 101),(R u64 Z3268 64)⟩,⟨Z499,(R u94 Z1536 94),(R u121 Z2516 121),Z3854⟩,⟨(R u71 Z751 71),Z1737,(R u101 Z2732 101),Z3975⟩,⟨Z958,(R u57 Z2070 57),(R u121 Z2943 121),Z4070⟩⟩,⟨⟨Z265,(R u121 Z1279 121),Z2347,(R u64 (R u56 Z3284 56) 64)⟩,⟨Z564,Z1564,(R u82 Z2580 82),Z3919⟩,⟨Z780,(R (R u36 Z1843 36) u164 164),Z2771,Z3994⟩,⟨Z1003,(R u74 Z2147 74),(R u57 Z3013 57),Z4093⟩⟩,⟨⟨Z334,(R Z1389 u123 123),Z2374,Z3390⟩,⟨Z605,Z1594,(R u56 Z2648 56),Z3937⟩,⟨(R (R Z833 u18 18) u145 145),(R u37 Z1908 37),(R u56 Z2813 56),Z4015⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2227,(R u57 Z3118 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4146 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2268,(R u64 Z3221 64)⟩,⟨(R u65 Z431 65),(R (R Z1469 u30 30) u157 157),(R Z2482 u128 128),Z3665⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),Z2675,Z3960⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),Z4056⟩⟩,⟨⟨Z155,(R Z1230 u120 120),Z2329,(R u64 (R u56 Z3272 56) 64)⟩,⟨Z506,(R u94 Z1546 94),(R u121 Z2529 121),Z3896⟩,⟨Z761,(R u36 Z1773 36),Z2748,Z3980⟩,⟨Z969,(R u121 Z2096 121),(R u121 Z2974 121),Z4074⟩⟩,⟨⟨Z289,Z1358,Z2353,Z3322⟩,⟨(R u74 Z573 74),Z1571,(R Z2615 u179 179),(R Z3923 u107 107)⟩,⟨Z791,(R u101 Z1889 101),Z2788,Z4000⟩,⟨(R u82 Z1012 82),Z2164,(R (R (R Z3076 u28 28) u58 58) u188 188),Z4099⟩⟩,⟨⟨(R Z360 u136 136),(R Z1393 u123 123),Z2388,Z3430⟩,⟨(R Z625 u5 5),Z1600,(R u56 Z2652 56),Z3941⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z1931 u166 166),Z2850,Z4036⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u36 Z2231 36),(R u121 Z3136 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4151,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u56 Z1195 56),Z2276,Z3253⟩,⟨(R u74 Z479 74),(R u94 Z1475 94),(R Z2487 u128 128),Z3746⟩,⟨(R u7 Z725 7),(R u36 Z1723 36),(R (R Z2694 u100 100) u120 120),Z3965⟩,⟨Z935,(R u56 (R u36 Z2028 36) 56),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4060⟩⟩,⟨⟨(R u36 Z159 36),(R u57 (R u26 Z1242 26) 57),Z2336,(R u64 Z3276 64)⟩,⟨Z519,(R u94 (R Z1552 u90 90) 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3901⟩,⟨Z770,(R u36 Z1822 36),(R u56 Z2757 56),Z3985⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2117,(R u121 Z2980 121),Z4085⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1364 u28 28) u155 155),Z2361,Z3353⟩,⟨(R u74 Z584 74),Z1580,Z2627,Z3927⟩,⟨Z799,(R u101 Z1896 101),Z2799,Z4004⟩,⟨Z1025,(R Z2193 u171 171),(R (R Z3099 u123 123) u128 128),Z4114⟩⟩,⟨⟨(R u71 Z370 71),Z1428,Z2406,Z3469⟩,⟨Z652,(R u64 Z1616 64),Z2656,Z3946⟩,⟨(R u65 Z854 65),(R u101 Z1936 101),(R u56 Z2863 56),(R Z4042 u107 107)⟩,⟨(R u7 Z1141 7),Z2235,(R u121 Z3143 121),(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4156,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u56 Z1200 56),(R u37 Z2290 37),(R (R Z3260 u123 123) u128 128)⟩,⟨Z493,(R u94 Z1529 94),(R u57 Z2497 57),Z3757⟩,⟨(R u71 Z745 71),(R u36 Z1728 36),Z2700,Z3971⟩,⟨Z947,(R (R Z2058 u100 100) u120 120),(R u121 Z2939 121),Z4065⟩⟩,⟨⟨Z184,(R u57 Z1254 57),Z2342,(R u64 Z3280 64)⟩,⟨(R Z541 u107 107),Z1556,Z2568,Z3908⟩,⟨Z774,(R u36 Z1833 36),(R u56 Z2766 56),Z3990⟩,⟨(R u82 Z998 82),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z3003 57),Z4089⟩⟩,⟨⟨(R u71 Z330 71),Z1372,Z2369,Z3382⟩,⟨Z592,Z1586,(R Z2642 u123 123),Z3933⟩,⟨Z803,(R u101 (R Z1904 u69 69) 101),(R Z2805 u120 120),Z4010⟩,⟨(R Z1049 u5 5),Z2223,(R (R Z3103 u123 123) u128 128),Z4118⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1438,(R Z2430 u107 107),Z3524⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R u94 Z1643 94),(R u56 Z2660 56),Z3951⟩,⟨(R u82 Z903 82),(R u101 Z1941 101),(R u64 (R u56 Z2877 56) 64),Z4047⟩,⟨(R u71 Z1165 71),Z2239,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4142 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1174 71),Z2261,(R Z3205 u128 128)⟩,⟨(R u65 Z424 65),(R Z1446 u90 90),Z2462,Z3651⟩,⟨(R u94 (R u74 Z697 74) 94),(R u37 (R u1 Z1677 1) 37),(R u56 Z2665 56),Z3957⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),(R u57 Z2921 57),Z4052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4165,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1220,(R u101 Z2320 101),(R u64 (R u56 Z3269 56) 64)⟩,⟨Z500,(R u94 Z1540 94),(R u121 Z2519 121),Z3866⟩,⟨Z754,Z1755,(R u101 Z2738 101),Z3977⟩,⟨Z961,(R u57 Z2074 57),(R u121 Z2944 121),(R Z4071 u107 107)⟩⟩,⟨⟨Z267,(R u121 Z1280 121),Z2348,Z3318⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1565,(R u82 Z2583 82),Z3920⟩,⟨Z782,(R (R u36 Z1844 36) u164 164),Z2772,Z3996⟩,⟨(R u82 Z1008 82),(R u74 Z2150 74),(R u57 Z3014 57),Z4094⟩⟩,⟨⟨(R u7 Z335 7),(R Z1390 u123 123),Z2377,Z3424⟩,⟨Z606,Z1595,Z2649,Z3938⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1910 37),Z2832,Z4016⟩,⟨(R (R Z1100 u30 30) u150 150),(R u36 Z2228 36),(R u57 Z3123 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4147,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u56 Z1189 56),(R (R Z2270 u100 100) u107 107),(R Z3237 u191 191)⟩,⟨(R u74 Z467 74),(R (R Z1470 u30 30) u157 157),(R Z2484 u128 128),Z3666⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1703 65) 101),Z2677,Z3961⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57),(R Z4057 u107 107)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1231 u120 120),Z2330,(R u64 (R u56 Z3273 56) 64)⟩,⟨Z509,(R u94 (R Z1547 u90 90) 94),Z2541,Z3898⟩,⟨Z764,Z1791,Z2753,Z3982⟩,⟨Z970,(R u121 Z2100 121),(R u121 Z2975 121),Z4076⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1361,Z2356,Z3324⟩,⟨(R u74 Z574 74),Z1572,(R Z2616 u179 179),(R Z3924 u107 107)⟩,⟨Z794,(R u101 Z1890 101),Z2796,Z4001⟩,⟨Z1015,Z2174,Z3092,Z4100⟩⟩,⟨⟨(R u71 Z366 71),Z1425,Z2389,Z3443⟩,⟨(R Z646 u69 69),Z1605,(R u56 (R u36 Z2653 36) 56),Z3943⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R Z2855 u120 120),Z4039⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u36 Z2232 36),(R u121 Z3137 121),Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z4152,(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,(R u56 Z1197 56),(R u37 Z2278 37),Z3257⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 Z1476 94),Z2488,Z3752⟩,⟨(R u71 Z739 71),(R u36 Z1724 36),(R (R Z2696 u100 100) u120 120),Z3966⟩,⟨Z940,(R u36 Z2029 36),(R u121 Z2931 121),Z4062⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1248 57),Z2339,(R u64 Z3277 64)⟩,⟨Z522,Z1553,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3902⟩,⟨Z771,(R u36 Z1827 36),Z2760,Z3986⟩,⟨(R (R Z995 u28 28) u148 148),Z2122,(R u57 Z3000 57),Z4086⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1365 u28 28) u155 155),Z2366,Z3372⟩,⟨(R u74 Z585 74),Z1583,Z2630,Z3928⟩,⟨Z800,(R u101 Z1898 101),(R Z2801 u120 120),Z4007⟩,⟨Z1028,(R Z2194 u171 171),(R (R Z3100 u123 123) u128 128),Z4115⟩⟩,⟨⟨Z386,Z1429,Z2411,Z3500⟩,⟨Z654,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u36 Z2657 36),Z3947⟩,⟨(R u82 Z891 82),(R u101 Z1937 101),(R u64 (R u56 Z2868 56) 64),Z4043⟩,⟨(R u7 Z1143 7),Z2236,(R u121 Z3144 121),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4157,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u56 Z1201 56),(R Z2299 u173 173),(R (R Z3262 u123 123) u128 128)⟩,⟨Z494,(R u94 Z1530 94),(R u57 Z2499 57),Z3769⟩,⟨(R u71 Z746 71),Z1730,(R u37 Z2719 37),(R Z3972 u107 107)⟩,⟨Z948,(R (R Z2060 u100 100) u120 120),(R u121 Z2940 121),Z4066⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u121 Z1274 121),Z2344,(R u64 (R u56 Z3281 56) 64)⟩,⟨(R Z545 u107 107),Z1558,(R u82 Z2574 82),Z3909⟩,⟨Z775,(R u36 Z1834 36),(R u56 Z2767 56),(R Z3991 u107 107)⟩,⟨(R u82 Z999 82),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z3010 57),Z4090⟩⟩,⟨⟨(R u71 Z331 71),Z1378,Z2370,Z3384⟩,⟨Z597,Z1588,(R Z2644 u123 123),Z3934⟩,⟨Z804,Z1905,Z2806,Z4011⟩,⟨(R Z1070 u69 69),Z2224,(R Z3104 u128 128),Z4119⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1439,(R Z2434 u107 107),Z3608⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R u94 Z1644 94),(R u36 Z2661 36),(R Z3952 u107 107)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z1957,(R u64 (R u56 Z2879 56) 64),Z4048⟩,⟨(R u71 Z1167 71),(R u36 Z2240 36),(R u94 Z3193 94),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1175 71),Z2262,Z3211⟩,⟨(R u65 Z427 65),Z1447,Z2466,Z3661⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1678 1) 37),(R u56 (R u36 Z2666 36) 56),Z3958⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4166,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1222,(R u101 Z2322 101),(R u64 Z3270 64)⟩,⟨Z503,(R u94 Z1541 94),(R u121 Z2523 121),Z3868⟩,⟨Z758,(R (R Z1760 u66 66) u100 100),(R u101 Z2740 101),Z3978⟩,⟨Z964,(R u57 Z2076 57),(R (R u121 Z2945 121) u123 123),Z4072⟩⟩,⟨⟨(R Z269 u5 5),(R Z1282 u90 90),Z2349,Z3319⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1566,Z2588,Z3921⟩,⟨Z788,(R u37 Z1875 37),Z2784,Z3997⟩,⟨(R u82 Z1009 82),(R u74 Z2158 74),(R u57 Z3015 57),Z4097⟩⟩,⟨⟨(R u7 Z338 7),(R Z1391 u123 123),Z2382,Z3425⟩,⟨Z609,Z1597,(R u36 Z2650 36),Z3939⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1912 37),Z2843,Z4034⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2229,(R u57 Z3124 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4148,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1193,(R (R Z2271 u100 100) u107 107),Z3251⟩,⟨(R u74 Z470 74),(R (R Z1472 u30 30) u157 157),(R Z2485 u128 128),Z3668⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1704 65) 101),Z2682,Z3963⟩,⟨Z926,Z2011,(R u57 Z2927 57),Z4058⟩⟩,⟨⟨(R u36 Z157 36),(R Z1234 u120 120),Z2333,(R u64 Z3274 64)⟩,⟨Z512,(R u94 (R Z1549 u90 90) 94),Z2544,Z3899⟩,⟨Z765,(R (R Z1813 u100 100) u107 107),(R u56 Z2754 56),Z3983⟩,⟨Z977,(R u121 Z2109 121),(R u121 Z2977 121),Z4077⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1362 u28 28) u155 155),Z2358,Z3325⟩,⟨(R u74 Z576 74),Z1577,(R Z2618 u179 179),Z3925⟩,⟨Z796,(R u101 Z1891 101),Z2797,Z4002⟩,⟨Z1021,Z2179,Z3093,Z4101⟩⟩,⟨⟨(R u71 Z367 71),Z1426,Z2394,Z3446⟩,⟨(R Z647 u69 69),Z1606,(R u56 Z2654 56),Z3944⟩,⟨(R u65 Z851 65),(R u101 Z1933 101),(R Z2856 u120 120),Z4040⟩,⟨(R u7 Z1135 7),Z2233,(R u121 Z3138 121),Z4130⟩⟩⟩,⟨⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R u56 Z1198 56),(R u37 Z2281 37),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1499,(R u57 Z2490 57),Z3754⟩,⟨(R u71 Z740 71),(R u36 Z1726 36),(R (R Z2698 u100 100) u120 120),Z3967⟩,⟨Z943,(R u56 (R u36 Z2030 36) 56),(R u121 Z2932 121),Z4063⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1251 57),Z2340,(R u64 (R u56 Z3278 56) 64)⟩,⟨Z525,Z1554,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3905⟩,⟨Z772,(R u36 Z1828 36),(R u56 Z2764 56),Z3988⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R (R Z2138 u58 58) u170 170),(R u57 Z3001 57),(R Z4087 u107 107)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1366 u28 28) u155 155),Z2367,Z3373⟩,⟨(R u74 Z587 74),Z1584,Z2633,Z3929⟩,⟨Z801,(R u101 Z1899 101),(R Z2802 u120 120),Z4008⟩,⟨Z1032,(R Z2195 u171 171),(R (R Z3101 u123 123) u128 128),(R Z4116 u107 107)⟩⟩,⟨⟨Z387,Z1430,Z2418,Z3501⟩,⟨Z656,(R u94 Z1633 94),(R u56 Z2658 56),Z3949⟩,⟨(R u82 Z894 82),(R u101 Z1939 101),(R u64 (R u56 Z2870 56) 64),Z4044⟩,⟨(R u7 Z1146 7),(R u36 Z2237 36),(R u121 Z3150 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4159,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,(R u101 Z2304 101),(R u64 Z3265 64)⟩,⟨Z496,(R u94 Z1534 94),(R u57 Z2503 57),Z3823⟩,⟨(R u71 Z748 71),Z1731,(R Z2722 u181 181),Z3973⟩,⟨Z950,Z2064,(R u121 Z2941 121),Z4068⟩⟩,⟨⟨Z261,(R u121 Z1276 121),Z2345,(R u64 (R u56 Z3282 56) 64)⟩,⟨Z546,Z1559,Z2578,Z3910⟩,⟨Z776,(R (R u36 Z1839 36) u164 164),(R u56 Z2768 56),Z3992⟩,⟨(R u82 Z1000 82),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z3011 57),Z4091⟩⟩,⟨⟨(R u71 Z332 71),Z1384,Z2371,Z3385⟩,⟨Z599,Z1589,(R Z2646 u123 123),Z3935⟩,⟨Z811,(R u37 Z1906 37),(R u56 Z2807 56),Z4012⟩,⟨(R Z1072 u69 69),(R u36 Z2225 36),Z3105,Z4120⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1440,Z2435,Z3610⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R Z1657 u128 128),Z2662,Z3953⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2882 56) u184 184),Z4049⟩,⟨(R u71 Z1169 71),(R u36 Z2241 36),(R u94 Z3194 94),Z4139⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486805 ok2486805)
