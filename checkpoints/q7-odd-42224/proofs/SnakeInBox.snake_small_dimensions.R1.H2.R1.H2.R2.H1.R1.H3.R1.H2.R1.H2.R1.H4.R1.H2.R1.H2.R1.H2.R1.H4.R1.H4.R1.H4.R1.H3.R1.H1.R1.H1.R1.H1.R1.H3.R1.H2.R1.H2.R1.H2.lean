import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2226074 : Store4 := (node (node (node (node (node (lf 1204359) (lf 136904298930391) (lf 12482723884) (lf 1204359)) (node (lf 990879889489035404) (lf 1044962122311188646) (lf 17047249022) (lf 990879889489035404)) (node (lf 12282388627) (lf 991319) (lf 12282388627) (lf 12282388627)) (node (lf 1859779) (lf 3457393) (lf 1859779) (lf 1859779))) (node (node (lf 1433735) (lf 9224371956933029675162) (lf 13087719478) (lf 1433735)) (node (lf 123705863954589) (lf 16712081641) (lf 17047347326) (lf 123705863954589)) (node (lf 1126004372998078634) (lf 16980599019) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1679555) (lf 12483354682) (lf 1679555) (lf 1679555))) (node (node (lf 46731190542357) (lf 139103053652125) (lf 13893058618) (lf 46731190542357)) (node (lf 127005875364007) (lf 138554371817676) (lf 138553498501216) (lf 127005875364007)) (node (lf 35738356211759) (lf 140204511707358) (lf 35738356211759) (lf 35738356211759)) (node (lf 1695943) (lf 100065759117336) (lf 1695943) (lf 1695943))) (node (node (lf 31338296188949) (lf 1585320401323032608) (lf 12885721152) (lf 31338296188949)) (node (lf 16040452267) (lf 132507192107217) (lf 16040452267) (lf 16040452267)) (node (lf 140200551833759) (lf 3391829) (lf 140200551833759) (lf 140200551833759)) (node (lf 186923151433748) (lf 100066027552796) (lf 186923151433748) (lf 186923151433748)))) (node (node (node (lf 1237127) (lf 136904298930389) (lf 1695788) (lf 1237127)) (node (lf 14966595743) (lf 62129454243941) (lf 126457259802696) (lf 14966595743)) (node (lf 855784546461073558) (lf 1040439) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 56630687899719) (lf 3424633) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 927837191354318982) (lf 53332555767837) (lf 117659958689846) (lf 927837191354318982)) (node (lf 106113677893785) (lf 15906726115) (lf 131955623329876) (lf 106113677893785)) (node (lf 4362559533) (lf 17114816731) (lf 4362559533) (lf 4362559533)) (node (lf 1925327) (lf 1695879) (lf 1925327) (lf 1925327))) (node (node (lf 10537345173) (lf 69825498701911) (lf 12483067962) (lf 10537345173)) (node (lf 1908903) (lf 140203907735787) (lf 16643981412) (lf 1908903)) (node (lf 106115691405471) (lf 1148555359906676926) (lf 106115691405471) (lf 106115691405471)) (node (lf 62128917192777) (lf 109961363914776) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 88520954912905) (lf 1013431976714764448) (lf 138551351017536) (lf 88520954912905)) (node (lf 62126769446929) (lf 1085498367919587536) (lf 62126769446929) (lf 62126769446929)) (node (lf 4362592313) (lf 3342687) (lf 4362592313) (lf 4362592313)) (node (lf 990910679573217476) (lf 109961632350236) (lf 990910679573217476) (lf 990910679573217476)))) (node (node (node (lf 13490069641) (lf 136903761928345) (lf 819244) (lf 13490069641)) (node (lf 14966579351) (lf 66528037642341) (lf 14228774996) (lf 14966579351)) (node (lf 104465886920854) (lf 2039929) (lf 104465886920854) (lf 104465886920854)) (node (lf 8486466157489704943750) (lf 3416479) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 11879587985) (lf 139103053766869) (lf 131953610063926) (lf 11879587985)) (node (lf 106113677861009) (lf 16040943787) (lf 126458199326806) (lf 106113677861009)) (node (lf 8389091373) (lf 208915598770268) (lf 8389091373) (lf 8389091373)) (node (lf 1053962173398220994) (lf 1106020) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 100615985504407) (lf 140202833862815) (lf 138550948364346) (lf 100615985504407)) (node (lf 15704899755) (lf 140203773452463) (lf 136354877866086) (lf 15704899755)) (node (lf 140200686117047) (lf 3482023) (lf 140200686117047) (lf 140200686117047)) (node (lf 132506252353737) (lf 123155503644696) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 102814874558611) (lf 1603340847951945796) (lf 14228676692) (lf 102814874558611)) (node (lf 12953460881) (lf 1085497268139327664) (lf 12953460881) (lf 12953460881)) (node (lf 12953567408) (lf 3490145) (lf 12953567408) (lf 12953567408)) (node (lf 119311441748119) (lf 123155772080156) (lf 119311441748119) (lf 119311441748119)))) (node (node (node (lf 1187975) (lf 14832853203) (lf 16912449580) (lf 1187975)) (node (lf 53328528777241) (lf 16175145191) (lf 15436734566) (lf 53328528777241)) (node (lf 66524279136281) (lf 2040024) (lf 66524279136281) (lf 66524279136281)) (node (lf 128107668906183) (lf 10470088732) (lf 128107668906183) (lf 128107668906183))) (node (node (lf 10403094675) (lf 123709890863261) (lf 105565599039546) (lf 10403094675)) (node (lf 8264866511433774596240) (lf 68727060930605) (lf 15033204832) (lf 8264866511433774596240)) (node (lf 8389140509) (lf 16980590812) (lf 8389140509) (lf 8389140509)) (node (lf 15906480325) (lf 16912539772) (lf 15906480325) (lf 15906480325))) (node (node (lf 118209782145171) (lf 1843297) (lf 13893107776) (lf 118209782145171)) (node (lf 12819243183) (lf 13577312605488510992464) (lf 138555109113976) (lf 12819243183)) (node (lf 140200551866551) (lf 3408201) (lf 140200551866551) (lf 140200551866551)) (node (lf 14698602707) (lf 136349643374616) (lf 14698602707) (lf 14698602707))) (node (node (lf 1286173) (lf 1892455) (lf 15436636262) (lf 1286173)) (node (lf 1499315) (lf 1859763) (lf 1499315) (lf 1499315)) (node (lf 12953452704) (lf 3457381) (lf 12953452704) (lf 12953452704)) (node (lf 999917878962176150) (lf 136349911810076) (lf 999917878962176150) (lf 999917878962176150))))) (node (node (node (node (lf 1597587) (lf 123709622509721) (lf 12885426220) (lf 1597587)) (node (lf 10805829787) (lf 1071984270166769830) (lf 13893173320) (lf 10805829787)) (node (lf 12550824083) (lf 991287) (lf 12550824083) (lf 12550824083)) (node (lf 55531042054213) (lf 3482023) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1433759) (lf 1810525) (lf 109963377180726) (lf 1433759)) (node (lf 106113677910169) (lf 16175145161) (lf 123159530176596) (lf 106113677910169)) (node (lf 1126004372998078618) (lf 16980599003) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794253) (lf 12886007872) (lf 1794253) (lf 1794253))) (node (node (lf 10268876947) (lf 9298167940976811344076) (lf 116560715481146) (lf 10268876947)) (node (lf 1035927981531652230) (lf 1957999) (lf 139653010145376) (lf 1035927981531652230)) (node (lf 35738356211743) (lf 140204511707326) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 102264782405656) (lf 1827023) (lf 1827023))) (node (node (lf 31337759285257) (lf 123710025212121) (lf 126456722931776) (lf 31337759285257)) (node (lf 16040583343) (lf 132507192107185) (lf 16040583343) (lf 16040583343)) (node (lf 7084410014100092207262) (lf 3424597) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 186922681532436) (lf 102265050841116) (lf 186922681532436) (lf 186922681532436)))) (node (node (node (lf 1368199) (lf 136903762026649) (lf 14227767340) (lf 1368199)) (node (lf 10671579287) (lf 66527500755045) (lf 136352864600136) (lf 10671579287)) (node (lf 104465887019174) (lf 843863) (lf 104465887019174) (lf 104465887019174)) (node (lf 127008023060679) (lf 3449251) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10805715085) (lf 68725718556701) (lf 123157516910646) (lf 10805715085)) (node (lf 106113677893777) (lf 15906726059) (lf 136353669906516) (lf 106113677893777)) (node (lf 4362559517) (lf 17114816699) (lf 4362559517) (lf 4362559517)) (node (lf 1794243) (lf 14228185172) (lf 1794243) (lf 1794243))) (node (node (lf 14295474325) (lf 105785658223678075989245982) (lf 126456320278586) (lf 14295474325)) (node (lf 15637815463) (lf 140203907735783) (lf 16912449636) (lf 15637815463)) (node (lf 140200686117051) (lf 3350935) (lf 140200686117051) (lf 140200686117051)) (node (lf 62128917192721) (lf 13892780056) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 720660063086346376) (lf 1013431976714698912) (lf 139650862661696) (lf 720660063086346376)) (node (lf 12953460911) (lf 1085498367919587504) (lf 12953460911) (lf 12953460911)) (node (lf 4362592289) (lf 3408225) (lf 4362592289) (lf 4362592289)) (node (lf 990910679573217428) (lf 13892812828) (lf 990910679573217428) (lf 990910679573217428)))) (node (node (node (lf 13490135177) (lf 8265118743802991411352) (lf 15435874348) (lf 13490135177)) (node (lf 14966841503) (lf 62129454227529) (lf 14362992726) (lf 14966841503)) (node (lf 855784546461073558) (lf 206716307046456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12101532530700077023300) (lf 3441021) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 14027071633) (lf 139103053766813) (lf 136351656640566) (lf 14027071633)) (node (lf 123705863905425) (lf 1941613) (lf 136353804124246) (lf 123705863905425)) (node (lf 8389091357) (lf 139105067180253) (lf 8389091357) (lf 8389091357)) (node (lf 14832771277) (lf 15436144742) (lf 14832771277) (lf 14832771277))) (node (node (lf 118209782161559) (lf 140202699612375) (lf 139650460008506) (lf 118209782161559)) (node (lf 7315267629) (lf 8855513644349823500462) (lf 138553901154406) (lf 7315267629)) (node (lf 140200686117039) (lf 3514795) (lf 140200686117039) (lf 140200686117039)) (node (lf 132505178546321) (lf 10201366552) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 120409073885339) (lf 195720318353509) (lf 14362894422) (lf 120409073885339)) (node (lf 16174817457) (lf 2056419) (lf 16174817457) (lf 16174817457)) (node (lf 12953567392) (lf 3514795) (lf 12953567392) (lf 12953567392)) (node (lf 122610110881943) (lf 10469802012) (lf 122610110881943) (lf 122610110881943)))) (node (node (node (lf 1302673) (lf 16846135515) (lf 17046683692) (lf 1302673)) (node (lf 53330676293661) (lf 16712016103) (lf 16107823216) (lf 53330676293661)) (node (lf 66524816023577) (lf 16712007896) (lf 66524816023577) (lf 66524816023577)) (node (lf 8560262142083443769540) (lf 1105964) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 14161191059) (lf 139103322218653) (lf 13087752250) (lf 14161191059)) (node (lf 12282355879) (lf 139104396091627) (lf 126458870415456) (lf 12282355879)) (node (lf 8388976669) (lf 139105000063196) (lf 8388976669) (lf 8388976669)) (node (lf 15906611405) (lf 17046757502) (lf 15906611405) (lf 15906611405))) (node (node (lf 6715326495144419672198) (lf 12986944728738600452128) (lf 116561118134336) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 13577312605488242360368) (lf 139654620758136) (lf 16040468655)) (node (lf 140200551866543) (lf 3424585) (lf 140200551866543) (lf 140200551866543)) (node (lf 14430134419) (lf 138548666662936) (lf 14430134419) (lf 14430134419))) (node (node (lf 121506572230805) (lf 131407143297191) (lf 16107724912) (lf 121506572230805)) (node (lf 1532083) (lf 137454121795762) (lf 1532083) (lf 1532083)) (node (lf 1614019) (lf 3506533) (lf 1614019) (lf 1614019)) (node (lf 972895731106496662) (lf 138548935098396) (lf 972895731106496662) (lf 972895731106496662))))) (node (node (node (node (lf 13020315782) (lf 136903762043081) (lf 1597484) (lf 13020315782)) (node (lf 10805829783) (lf 1071983720075411622) (lf 123158724870216) (lf 10805829783)) (node (lf 1458324) (lf 1040487) (lf 1458324) (lf 1458324)) (node (lf 112163609419970) (lf 3506545) (lf 112163609419970) (lf 112163609419970))) (node (node (lf 1695903) (lf 53332555817045) (lf 13893025846) (lf 1695903)) (node (lf 123705863954585) (lf 16712016073) (lf 14227898452) (lf 123705863954585)) (node (lf 1126004372998013082) (lf 16980598971) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925325) (lf 1597575) (lf 1925325) (lf 1925325))) (node (node (lf 10537312403) (lf 8265136760400524181660) (lf 117660227125306) (lf 10537312403)) (node (lf 1450151) (lf 69826572574823) (lf 15435874404) (lf 1450151)) (node (lf 106115691405495) (lf 140204511576254) (lf 106115691405495) (lf 106115691405495)) (node (lf 1958095) (lf 105563317338136) (lf 1958095) (lf 1958095))) (node (node (lf 31338296188937) (lf 123710025179297) (lf 131954281152576) (lf 31338296188937)) (node (lf 1450033) (lf 132507057856689) (lf 1450033) (lf 1450033)) (node (lf 9371806279240076607646) (lf 3473749) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1531274456545656852) (lf 105563585773596) (lf 1531274456545656852) (lf 1531274456545656852)))) (node (node (node (lf 1630343) (lf 136904298930377) (lf 14362001452) (lf 1630343)) (node (lf 14966579355) (lf 57731273498697) (lf 138551887888456) (lf 14966579355)) (node (lf 104465887019158) (lf 843831) (lf 104465887019158) (lf 104465887019158)) (node (lf 7896134315035445444742) (lf 3473785) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 14026940557) (lf 139103322218715) (lf 12214632502) (lf 14026940557)) (node (lf 123705863938193) (lf 16040943843) (lf 138552693194836) (lf 123705863938193)) (node (lf 8389140539) (lf 16846250171) (lf 8389140539) (lf 8389140539)) (node (lf 1925315) (lf 14362402902) (lf 1925315) (lf 1925315))) (node (node (lf 954848893111279762) (lf 140202833862875) (lf 131953878499386) (lf 954848893111279762)) (node (lf 1908913) (lf 132507192058031) (lf 17046683748) (lf 1908913)) (node (lf 106115691372719) (lf 3416479) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709085556881) (lf 116558433779736) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 972865490711134344) (lf 15772475619) (lf 13423370312) (lf 972865490711134344)) (node (lf 16174686383) (lf 1085498367919390896) (lf 16174686383) (lf 16174686383)) (node (lf 35737953509409) (lf 3440993) (lf 35737953509409) (lf 35737953509409)) (node (lf 972894631594852500) (lf 116558702215196) (lf 972894631594852500) (lf 972894631594852500)))) (node (node (node (lf 900803498022609030) (lf 9150593986187843240088) (lf 16107044908) (lf 900803498022609030)) (node (lf 1318945) (lf 66527500738633) (lf 15034081376) (lf 1318945)) (node (lf 35737953558553) (lf 16712007896) (lf 35737953558553) (lf 35737953558553)) (node (lf 12101532530700077006856) (lf 3473789) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 14027202705) (lf 139103322218709) (lf 138550679928886) (lf 14027202705)) (node (lf 123708011454617) (lf 68727060930661) (lf 138552827412566) (lf 123708011454617)) (node (lf 4362444829) (lf 139105000063196) (lf 4362444829) (lf 4362444829)) (node (lf 15906513101) (lf 16107233392) (lf 15906513101) (lf 15906513101))) (node (node (lf 100615985488019) (lf 8265145767599913156766) (lf 13087801408) (lf 100615985488019)) (node (lf 11879702699) (lf 9372026984762365821102) (lf 139653412798566) (lf 11879702699)) (node (lf 140200686117023) (lf 3326223) (lf 140200686117023) (lf 140200686117023)) (node (lf 14430150867) (lf 126454038577176) (lf 14430150867) (lf 14430150867))) (node (node (lf 120409073868947) (lf 195720049893444) (lf 15033983072) (lf 120409073868947)) (node (lf 16174686353) (lf 2056403) (lf 16174686353) (lf 16174686353)) (node (lf 106115624206496) (lf 3391845) (lf 106115624206496) (lf 106115624206496)) (node (lf 119311441649815) (lf 126454307012636) (lf 119311441649815) (lf 119311441649815)))) (node (node (node (lf 1433745) (lf 14832853147) (lf 102266795671606) (lf 1433745)) (node (lf 53330676293657) (lf 15638257865) (lf 16644694136) (lf 53330676293657)) (node (lf 1531963) (lf 16712007896) (lf 1531963) (lf 1531963)) (node (lf 8560226109437932765320) (lf 12214919222) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 10403111059) (lf 139103053717709) (lf 109963645616186) (lf 10403111059)) (node (lf 15503581351) (lf 139104396091597) (lf 131956428636256) (lf 15503581351)) (node (lf 1564735) (lf 16980476124) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 85772107743256) (lf 778319) (lf 778319))) (node (node (lf 7895918115861830975622) (lf 1585320401457348640) (lf 117660629778496) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 13577312604388730732592) (lf 139654889193596) (lf 11745452199)) (node (lf 140200551866527) (lf 3457353) (lf 140200551866527) (lf 140200551866527)) (node (lf 1744981) (lf 139648178307096) (lf 1744981) (lf 1744981))) (node (node (lf 990879889489084564) (lf 1071984270166999238) (lf 16644595832) (lf 990879889489084564)) (node (lf 1466515) (lf 1040505) (lf 1466515) (lf 1466515)) (node (lf 1630403) (lf 3408241) (lf 1630403) (lf 1630403)) (node (lf 999917328870719638) (lf 139648446742556) (lf 999917328870719638) (lf 999917328870719638))))) (node (node (node (node (lf 1122439) (lf 136903762043033) (lf 13422362668) (lf 1122439)) (node (lf 12819112095) (lf 1908841) (lf 13422592072) (lf 12819112095)) (node (lf 105015642742935) (lf 1040471) (lf 105015642742935) (lf 105015642742935)) (node (lf 116561924366530) (lf 3408249) (lf 116561924366530) (lf 116561924366530))) (node (node (lf 1695919) (lf 68725987057749) (lf 116560447045686) (lf 1695919)) (node (lf 123708011454623) (lf 16040960235) (lf 126458065109076) (lf 123708011454623)) (node (lf 1126002723126591642) (lf 17114816747) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794255) (lf 13422878792) (lf 1794255) (lf 1794255))) (node (node (lf 14295408787) (lf 1826911) (lf 123157785346106) (lf 14295408787)) (node (lf 1368201) (lf 132507192090855) (lf 16107044964) (lf 1368201)) (node (lf 106115691405487) (lf 140203706269886) (lf 106115691405487) (lf 106115691405487)) (node (lf 1712209) (lf 13087473688) (lf 1712209) (lf 1712209))) (node (node (lf 119307817394327) (lf 123709890961569) (lf 136352327729216) (lf 119307817394327)) (node (lf 62126769446957) (lf 132507057660081) (lf 62126769446957) (lf 62126769446957)) (node (lf 1581121) (lf 3490133) (lf 1581121) (lf 1581121)) (node (lf 121510599237781) (lf 13087506460) (lf 121510599237781) (lf 121510599237781)))) (node (node (node (lf 10268844169) (lf 136904298930329) (lf 15033172012) (lf 10268844169)) (node (lf 12819095703) (lf 62129454243913) (lf 139651399532616) (lf 12819095703)) (node (lf 100617260679318) (lf 712759) (lf 100617260679318) (lf 100617260679318)) (node (lf 8486430125394151096454) (lf 3506553) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 10805715081) (lf 123709890977949) (lf 126456051843126) (lf 10805715081)) (node (lf 123708011454621) (lf 16846282987) (lf 139652204838996) (lf 123708011454621)) (node (lf 3959791645) (lf 16846119099) (lf 3959791645) (lf 3959791645)) (node (lf 1925339) (lf 15033491552) (lf 1925339) (lf 1925339))) (node (node (lf 100615582834835) (lf 140202833862871) (lf 136351925076026) (lf 100615582834835)) (node (lf 127555161342088) (lf 140203773485287) (lf 131956831289446) (lf 127555161342088)) (node (lf 106115691372703) (lf 3449251) (lf 106115691372703) (lf 106115691372703)) (node (lf 132505178579089) (lf 117657945423896) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 102815008792731) (lf 128658297348290) (lf 1695939) (lf 102815008792731)) (node (lf 132504104607919) (lf 1085498367650955440) (lf 132504104607919) (lf 132504104607919)) (node (lf 11806208975238511067168) (lf 3473761) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 990909030104334484) (lf 117658213859356) (lf 990909030104334484) (lf 990909030104334484)))) (node (node (node (lf 9961593105864873607174) (lf 14967087323) (lf 16643981356) (lf 9961593105864873607174)) (node (lf 35736342732825) (lf 132506789404873) (lf 1695844) (lf 35736342732825)) (node (lf 66524816023607) (lf 2040040) (lf 66524816023607) (lf 66524816023607)) (node (lf 114912455614601) (lf 10201653272) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 10134659219) (lf 139103322218701) (lf 139650191573046) (lf 10134659219)) (node (lf 123708011454609) (lf 62129722662957) (lf 139652339056726) (lf 123708011454609)) (node (lf 8389140525) (lf 16980590828) (lf 8389140525) (lf 8389140525)) (node (lf 14832738501) (lf 16644104312) (lf 14832738501) (lf 14832738501))) (node (node (lf 118208171532435) (lf 9371954918371161129118) (lf 109964048269376) (lf 118208171532435)) (node (lf 11879702695) (lf 1974385) (lf 138554572243056) (lf 11879702695)) (node (lf 105015911309471) (lf 3440961) (lf 105015911309471) (lf 105015911309471)) (node (lf 14295916691) (lf 131951596797976) (lf 14295916691) (lf 14295916691))) (node (node (lf 981871590655615122) (lf 1603340847951945796) (lf 1597540) (lf 981871590655615122)) (node (lf 132504104607889) (lf 2056371) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115624206496) (lf 3424613) (lf 106115624206496) (lf 106115624206496)) (node (lf 999917878962176198) (lf 131951865233436) (lf 999917878962176198) (lf 999917878962176198)))) (node (node (node (lf 1302663) (lf 14967070875) (lf 105565330604086) (lf 1302663)) (node (lf 106113677910173) (lf 136905372803273) (lf 16913129596) (lf 106113677910173)) (node (lf 855786745484361882) (lf 17114833147) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1695949) (lf 12482723847) (lf 1695949) (lf 1695949))) (node (node (lf 1220629) (lf 139103053717661) (lf 12482895930) (lf 1220629)) (node (lf 15503646887) (lf 131957302051020) (lf 136354475212896) (lf 15503646887)) (node (lf 35738356244535) (lf 2089087) (lf 35738356244535) (lf 35738356244535)) (node (lf 1712335) (lf 10200907800) (lf 1712335) (lf 1712335))) (node (node (lf 1253401) (lf 1585320401457250336) (lf 123158187999296) (lf 1253401)) (node (lf 12819226795) (lf 132507192107241) (lf 12819226795) (lf 12819226795)) (node (lf 140200551833775) (lf 3490121) (lf 140200551833775) (lf 140200551833775)) (node (lf 186923151433796) (lf 10469343260) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 990878240020267148) (lf 1071984270166999206) (lf 16913031292) (lf 990878240020267148)) (node (lf 12550856883) (lf 991335) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 3441009) (lf 1728707) (lf 1728707)) (node (lf 136903762043093) (lf 12214255660) (lf 136903762043093) (lf 136903762043093))))))
set_option maxRecDepth 524288 in
private def p2226074 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x896094841883c308940f045a3893a0cf419c82bb057a0c8c23745a1860e12ca2cfc579097507d60fa810e88fb116423e459d88be080422e459b86ea0d622ccc2a705a5165e01b805c8b27109400183e68903120416d4579808208a40f04275830609d2240c38506e2098223bc409082a0af423b447f80060e9223ec003074511ee15b856088f303f429d447780060e0a23ac003078d11ce001843a88e3000c1cc446f80061012110c22106d30f7c09483e2844304ac09a8400802f005c1b441ef865e088203ac075035505ee00183aa81bf05ec0f7401f803e037a002c3b5000911561d7847488430ee423c4405876e11da1f3c39d08410e8e1d1845487570eac23843ad875a11ca1d4c3b308dd0e661cc83e6874b0ec4202438b87760e2a1c1c39b070506360e0818c83630ea40d8417d801a05f20c7c1c1031d0dce1d4837283630e940d84003800606c2002c47b000911d623a800488f311fc002447788fa0012210c4210009115622a800488e711cc002446f88f200121f3c3e70009101623b8004871712040024383880a00121b9c46f000906ae0d5800482fb05f4002417f82fe00120d0c1a1000905ee0bd800483030604002435b87160d6a1afc37306bd0e061c1838086bb0e0c1ae40df804a037a145c0ff0219033e15180ce84970a2c139418d82fa06320dec1bd049515360ac859281b7071406d401583861532003c00700290176004805c80b7002402d42d3838a0b4a061c00b0185095e0e18256830b05ec0c242d5838a0b52137c18104dd09560e18254831f05f40c7454f81c215e2034c00700d101ee03d854e8b2b05440bb459386560d222c8c0590219163e19681208b1b0bdc1a2421b8436085c1a241138012002c089458b801e01aa167c01d00360592092c2cf0685047e09282f7023d157617e855c843b086c10e81228b130c0418184288493111c22982490889061e0bd81868b0f0a5c16582ee8b0b053c0a680288b070bd41a0458181e2145a157c347068a071417b82af021602fc169457f82be0584014457d852209ca2bdc0f10051090e0d782428af30ac406840cf81ea004406740138026033a2bbc2cb04f915d615e83348ae713541868436861f12dc187843680d300bc03480148ae30ff409a841a8213031c0844509830609c21cac20106310816102850886f30cc41ca83788acf0db42b3453784120c62289c29b062913a618f84a10642120424784af09d20c9422982f50a2607bc02583fd025e106a289c31f091e12bc24084a10a2614da2b7c04b0209144e0dc85128adb04ac2294569817e042a29cc4530252106a247c31f0a72123c2b484370ad60c0c26d456b854a0c5a2b4c2f7063e041424083bb000a00dc08780bf0192135418b856585fe136a0d9c1b503660cf229cc31f099a0c7c2b284db0a720c5a2b3c1c904c1159618f84810776001417b82ff06060c0426a8437096e02fc2b1c059021d14e629c856305ee04122b1c31f09b60eec24082f7000a032401b810f0abb0c0c21b436b86d6156229cc28703060c7c17b8319020a00fc29c833d044615641a8c36506a20de413a453983060eec24082b304ee0de41a8836503ca157426182290a720ff22b0c183052609da2afc2a5091d1576106848f03c7060c0f1455b845215660c181e48aaf081c18c455581e60bc22a9c0f9021d1546029810e8a9f00e410e80768a9b022401880288a97014401440ed81da00a22a4c54b0a920fda2a5c31305220fca2a4c3130a920fa414382fd05fe0c0418183fd07ea0fbc1f082cb0317062c05f82828a930c4c14a83f283230a8c17840ef81ee03bc01440db8062036c01440e981d2072c16e418d83220a740c643638726055e1c5836280df01bc0ab81228a8f0b1416c4545831607f22a1c12908a1150607c810482bb056c0ae80288a7f093c1a2451b828e146a06fc0830246049c04380de8a7b0564086431d854a0c7229dc04502090f1e1cb83c7000914e60828045000914de1908323036114d60b9853382a605540144531844e0982297c145021914b619283368a5703b406740df81be00a2294c2b304460cd2293c1b9036e0cd2292c31f0669148e09a8416872b0e0c1ca452182f2021c0b8451f825e0f0a28ec1510685146e0a480288a330de41c1836489bf02ec0a6811086c30d8412d431d84220c72236c46d074e137a28bc0eb00510e461be837587220dd21a6c375069a0df416e4515827604bc2284513866e0cf419084e88a2313b40b7450f880a0e6c26f450d876a11ec26f450b81fa010c082436b84c20d861b5836089bf001407e84de8a130a9418e447188e20012283c3ab092200a2282c46d074e00121bbc38b06ed10ee21d83a100090d3e1a7836303c9140e07982ee811b023403b450183fe0c6227fc23f067113f618f833686e30dcc1b8436b87220daa27dc1d503f5097607e80470209026e114809b04b913e607c810c89ef0c9417d438987160e2227ac24904b913ce07c80bf02160a04141826d01c60b521aac2b3066d0d2e0ea81f6802f005c1a5835486cf029c05b802886a70d4c1b344f184160c62277c2a1062d13b61c4838b06ad13ae1c1837889d308c411e81b089cf0e441b044e5816205e2056c43d025a115a050c0ad014200a2271c299017e033a0d6c1ad0009138621682910861137e08280430009) (ReplayFast.packedGroup 6 0x15ac00c802101761534030806300ca0c2c23140658b8e01840318115061610ba031c45d022a10a2030c31f06320c5c14382d7040207fc02e824703e609942ea81c900c2018c03283610ab101860e4818304be0654030835b06da096a132c42b022a117a12fc18303920d742ac41f3884e045422d405d863e0d141a080e300b902ee18f85c705ae15ac07c800b0176011c02e8340808f0c6407c831703e60324087400b81f2041407c831f0b8e0c6406581610b2e043c00585a9063e011c01d821305f609bc15682a90682098c19a40cb81f202ec27c82af0122165a010c019062e05b423485e701f20084064810a80430564112824880330c5c0b6856b0042054c0aa80190772127c29985d107f61234256802384ba108200cc319062e0a1c16b831f0b3607ac19c833700320e9c11182b303760afc0d782a70682091c1318255075e07fc0e485070306142413b837b06da0d7c12d80650329008616b80230b8e0cfc01084e904bd008616b85c70042032c12fc4d3061a10d2065c59b03d5008601083b9063e0d0c02ec5c305a5008e0a880230013002400581108047054418c8023055e070c18b826504be0a5406581768047054401184df01760bdc080834503e60172132c319072a099401184df0176040402e426582a20abc0e1826504a215ec2ca425f82a2099c15781c304bd099e00e802301d6163212fc151062e0abc2a380cb81e2032c0148091022107b61cd801482db15ac1e483d309de0f5c2e383d503da0f4418b828707960e5c12f83db063e0cdc0f582b302da0f1212fc56b07920f4c27783d70b8e0f540f683d1062e0a1c1e583970b9a0f1412f8015079a0dbc0bc425f84ba0f1a0f6c39503d905b618f816d0a120f3428081ed86160f3a0b6c1c906f60ddc1b8837f05ba0b640b682c30a6a097a0f5c31f063213bc00a84fd067205e40b881bb04ce021c29985d1057e06ec0d782a7048a0d04280825483af075c0bf41b783da07ac0db81848bd30024005810e8bcf10d408a84688a9b115c08a842282bf04dc1c140bb8176057c08541f18656056407f854d0216043405d81f105a60ab417d45e5807a048a2f1c2050851022e05f810e807b00f404545b78b6e04122dec38b01fa16f4082453b875603f429d45e182760fb22efc25d0745177623c84548bb704d41fd45d9827204dc2e045d7874a01141f94583864a160a1f3c3e108f20f9a2eac2230671174e09b84148b9b04dc1df45ad826e10320dcc1b9030d14ee1d5853b0b59172e12e838a8b9311ac08a84368b7b106c1c5813b008a0ff22d7c14502e116b61f6813b0815166e0e281c30681163605c81768117022c02e45638202158a2c1c0fb024511c61f584708aef127415e82bb08dd114e229813307f90096012802702c915d619485ae8aa707040e181c50b0607f22a3c15102e1147607880eb0b0a00a4028811085a30b440a98342887b0a642bb436b848215d214ac0ab06d5062e124844f050e0bfc180830305fa112c222841d08a6147422682cb08920a540c5843c83f7110411981fa8a6303cc0b8451d8492113c148844886d7027c01440db81b614720fdc24108e5036e0a8817302e207ec06d419d84920c4c227401180220672124c24908a2100409d853106d60f8a00ac0f101d603cc2998173002a0d141a383270b8e0b4a298c0fd087509c6138859b03250e8627381de83f7021404481fa870b07cc086436f812a0dba1bec1c9051e151a1aec35d03290d3e15a818305260d3c03185bc86df0ad40e485090a620dc41bd41fb8b1a04320fbc1fb03ee024401b805a86d716b408242db817e154a12fc1c904bd07a60ea81e8854301240824249849213bc2264249854210e412480e7080109262b5843d0b8e112c14785cb088e0724150843905ae11241d083c3013a0dbc16d837d070a0dd41b8825f04c2091c11185c9067e09242808443090214241f182b306d5172622984e906820d1419a82a70b990dbe15084390b96111c1d083c3013a15ac21e85c708960a3c0e482c3058a114c2748341048e097c1b7838106aa0b721d0c5c708960c6410383a08b8f0a6c18b4535848e0d0228bc32304620ce2150c3170b920a841d0c30b08890a86150855707850a8618b82870b96111c22083a105420a9414d8449089a10f422585010392110c0c1809907c617441b582b304e20ddc1bf854708a614d4299851686d7110419e8337046609042e340998392010404c822906d5145e04f851702e1174605585cf81e205e22e5c5cb062d173607182d28b970e54222829b0616112a2e4c29b0895171e19084728b8b0c8c19c45c3854e0cda2d2c12d0b850d2e0ff834a81bb0374068454b820601c409140ed81ea03b2246c48d0536134c1858395096914be07f852e891b0104260809904520a8415284d7091a169426540c18b0a042c08680c10a95170e09b8400862b080418a45c187be16fe23c8382869f089c1a7833086bb0d741b245bd844e0724198819506b60e4a13bc37704ed0d3e1a783928b770fd402283a88b7301141d545b781fa0f1a2dac151021916ce1f8804508a916c607e83e68b5f076417d45a782f2169c0b9417b892205ea23fc4c7092e0af423f45ad808a10ea23ac3cb06420c8c23a45ab808a0f1a2d4c17f03020bea2d3c14f01dd120604c8229039212022d2c1c906d5)) (q (ReplayFast.packedGroup 6 0xdac110450186420c8c23844ff89fe0f8409a83fe89ff08ec22044fb87f6011421044f98a4e061a27bc5c707b113ce1fa8135082512de28583a48943013c2024425884a0b0c01d817e893f0f6c08d84d883ab176420c81d50bb5127609b83da803303e400c449989de1264002449b808a001224cc04507ed125e082849581fa0e0a18dc1290329090618d84750482116615e833c86d707ac2db434b864a116210ec33905ba0874122431b86d60ce419b823305760e6a102c50b071507a628584548047008c16185a4830b0c1c1f740898112095a048c31b040a0d2c27d809104ae068c118818503d1124e09a8418892316b425a448d87f6120e09b83de86370de418d447f8a160eaa239c50b074511be1e5810501fa10121a6c47908090a4e09a838283270adc073834d08f504b620c812d080105b6149818302da064a22cc33905ba0cdc119844f857605ea220c3250671109607d84f6881310440c18406875b150402183ac81bf05fc06f43eb826a102a1d0c18307410f2e0218404876b055c2b343b18b42136a193c1510012036a0f7c0bf03dd0496193812485e303dc17843af8162028c01443a78652094c1a0436786ce0fe21cdc003078d0ba618f834281db03b4271403585d200d4175439784aa0d221c9c573060a0c24217430f861e0c24183842887230f741c2c30907810de614d82a5031d0a461488305060e12c2142c3dd060a0f52006c285001a09fa06dc31f01b50dbe11982410b250d9e119824103190d7e17c80bf06be0a021b0c1db05f50d7e080817c85b3000c1d642c18006115215ac33905ba08c40c6429d81fe14f20fcc22303f10a4626a830b096d07e6159852480c70fbc18583f4804b009403141f3804a16020f7c0250a39030601280c081db009407641d9804a169a001c025000507160128584838700942bf415d804a05720e0c0250a6503be01280ee837f00941b341a9804a146a0d3c02509e500a6012802881430094050419f846208f40c64133845e07640f74107847e08c411e8470804b041c24e8025060a0c2424c81a7084903260f8839105b101862948260804b009424f84a1063e166a013c0f90215009616080c9093a06a40e084a1019212741b08459033e00941c98377092e009c0e24025804a04cc1f5806106c211640df81c30446089c1af8494838b0094064849d05220ad40f9829d0a12120a0e0c0c905fa1272030c061092d03260e280c9092a0e540e041c586c211640e281310811032606481c1860e124a064c1f9004a07040e1834b0922125c06482050905032615a80c883f3171c24c41c5833e12820d4c2ff0931069e05f829b03e5067e0d481a7033e06640e181c503f2052c1a440cb8196048a1b1c0490a810d1e07d856e8663060c15a81df06c60cc2012c34706de127c01281a70352067c20481290a5a06621b9c0fb05410dbe1a38361826e10221a3c025093606fc0e2845901e60bb2160c49104ba0dca139c04b0a81043e0268540820f07040e181c505fa0bfc1818301094212642128493068e166c2a982f3020e0a12064c22706f207c2013c2ff0606126405f8424804b009424d81bf038a009c22c80f301920bba013c027081206a40cf82c106c2043a012c4090352067c160849b004e069c0d4847f06c20092087c12908810096220802502521162012c2b3037e071428180f3050e0a8c13982f7063e05c40828025021e00dc1b9427389060ce4111817104e603e42cd802484e7041401f827306e60dec12e83530ab212421b0c32501f6049c1b980390209009e01381a901a10d7e057826a86bb08ec19c434d852607241a640638ba2146c031435b8ac20a4c1bb837f03920b62131c26306810d6619284fe869f0c7c16ec33703760ce2121c1a504850b0e07d8104855f08c411e8592852b08ec13bc48f067106d617781b505d509d6274833884cf0aec19e426581e605e212fc32f00e6048a12dc2ab0b1d091e19b836b04660aec2c941f785760cda0eac479084106de0ea81f7036d07be03981ee83f30cac1938329033107ce0e081c5050507c61468508808f017c023401f8036007a0f6c04b0b7107ae02485aa83331104239418d893a11ba006c00d0319063e006818e832b0924227416d87420d620b0c4a100060e2a0a3c4790715032e093814701a102ee0808404815b051407f810a80cb07f40cc81f880c705c40b980eb0529011e00585c90b8e0c140234061856a0cc202ec0410ab5008628c8560803316cc0824015851a09d2005c4ef002a00641da849b09ae07ac00c801509ae171c0b6856b08ca04540058430802b006400a84ef0ba6119200ac01909de0ed424d8015049204c420a401982da0c5c00c802100ba118408a842d01f2032408581590b49017601080190632171c16b816d0ad6017410081ff00c2018c05680650b4a117a032c34f0b4a116a031c1f102b203fc1c240618a9a07cc1a7826480bb05b42e3802100ba0b5c07c8317020a0324065810f02c2165a02ec0630616011e2318115085d00860108018802b052c00a4021862e011c01080cd02e1005600a8170808f011c204839b03da0f7c0bc817102a60a52023c13302760924195814b0b3607b40b84021829604c4124401980320ec424b84cb03d6006426585c705ae05b42b58461022a10b4005c00b008e017200cc5c702da) (q (ReplayFast.packedGroup 6 0x4b42348403026210e2023c31f00c100ae12e8382803304042c84017802e00ac00c806f008e00041f5406f8056006400b800107da011e110831f08460c62016c1f7056900ae00b802a80330ed400bc001002e0c7c19c823f09ed005e0968001001703ec23c856f0755000600084210ae210840a380018842017c00081150236011c07c8017025604e40ca800b043e056410d4017827a0564089400180e6088401680790842000414a8017013a006200bc073002e01bc04b85be80df1084000802d00e6123c03f806e812f04a4073818b02de13b40ce407f8a660cdc11982bb01d204a40fd407388420004247807302b2017c01ec0ff02460a1401e407380e600b403f809701030c0c1f0407f805a01cc03f801700e204d407380a080ff01fc016800100e6005c03881350102028628885488103039409a80d30a920fdc1f88387071e14cc1ba837104460fcc130824b0742071c1fa858707d101fe0008073060613fa016c421000201cc016809d052a01f6181842a805b00b4039801705ae01f40b7835707120c0c270831280fb039c038c30307fd00b60008421091e01cc1818431048e14ca000c001065600b41128450805b000419585a480030004015c32f0272120a000c12d005a000407d81dd01020b6c038854b024e056c0ae802b04860342015c07f005601f2040c079008a057c27d402d805a020403983010921020611780fb047206c41278341055a0bec0ed800102fd00b601680fb00e60eec0ac8588805b14fc0ad824f068204cc07d80010142057413581cd005a06c404082ad008a05fc17d40018002057c1dc40e988ee0aec20a407383aa03a4039813f0ad6108424781dd00be0cdc19c834f09de0c6415f8213054e098a09fc2210842123c19b8339069e07742e380fb072a141c2ba824480e703a42b581d50842123c074835d00f201cc09ec31b0b8101ce03c80730bba03ec08284790b8212640c9850481d30d341da409b83a60642032c1fd00ca063a030c15900c101ce23c83a480df126c2a04017802e10842ec84dd091e077409e807300de14e2039c0170842176426e829507fa04f4247809b0ad901be07d8583043a01cc16e806f066d026e07d833905ba0cdc116806f84b60582030c0ff0435005e0b480168017002c24f4017802e018407d80f901d2026c124806e81d3018407c80fb03aa005c210848f060204f40ca813f03e901be18083b480c3108409e81d5091e086a00bc42103aa123c0b585d9027a06f4037806101f603e404d841d032a111422383e3087e0e7c00b406180de01841f781350819018609e81d500c210840e5406180de018404dc12b027e0f82030c06f084204f42ec81d5037a123c0b580e904be111422383e3087e0e7c20e8017831601040a081430626094c1c3838f071a113427383710702078404d8061002d097e0ea8421027a17640de806f03ba123c10e40e98842123c0ee821d032901be0ea806f027e149c07441f586de0ba2074c13d0842123c169406f884204f40ea848f01d203e40378285088901be07480f9084204f42ec81d5037a123c12f806f059207d41cb42c9827a03a407c842103aa072e247828481d30b242194061839601840744433832a0c0c20e42c983aa04f4210848f01f60b4a0dec48f0a7e0a5416483ef0256111200bc01703790cbe24983fa84370d0c19c821b05630b74158833685a70d0c19c82dd066e08cc158c2a7036107d607d832e81c30ac407082d2836306c40fa436f86720cdc153836e83eb000c2d4403d807a07d2164c0fb096a0b7419b833902420aac2194253843e11441a2834304a60b2416e8198886708b416c421f863e0cac228408d843e02321ddc32b06860cbe2a7812081bb0ac406e411381f6044c197812302420b0c0858039035a0372023c11b022a011c219432f86560cb4197843707760ff40b08045034110de1958541086d0ec615d847086e70cb41d8412d825a0d8e09b8542861f11fc1e640778a160e641b9843a80eb0ce4187833c801300241b185830a1601d40fa805100ed108617e8090876b148c1fc434784ba0b6e1c18137084102461a38091060a0c2426882db08650d1e04885a0862b0e4c2554091876a0c5419f853701220d1a211c2c303ce0ce21a3c3b5068e0654095830702520fbc0258496868f0d1c12e829307310ed62778495032a108c1da84f788f20eaa24ac2c30846102c0f6813507d9108e0d383050b8e133a1dac12b07d90ec61558126872709742024315862a142426c404782ce011a0dbc1ff036d0c5618285d90b8e134a187c2bd08e9069e17e81a6850b043400480590b5107d619280fb0242160c0fa8105001200e40d641f581ba04420d3c1a703ea0d640d3852303eb0a1419f830706120e4c187829b07ce178c18a8097084610ac2bc82290769069e0d3834d07f2148c0d3c0f905ae0cfc18283b1092a01e42a085bb053602fc28981f5034d12562e384f28763171c14842db817e158c2024285850a0bf41848305067e125416d83b0892b0a1419f8494850b0bf419f84f705090b6e268843300a60b6a24ac5c70aae0a421acc34d07f10a8624a82a0851f11bc1ec40c9851e0322048c1ff01210d2e1ac834a80df03fc0374533863e0ce2294c0b10b15149e07c85b08a3b07ac161451b87961502284c137082d141e154826e8a07) (ReplayFast.packedGroup 6 0xce0a3846b0066013c26e84530a8214bc01b838a809f11ac01980f9040a172c257810f0a82123c01d80370116013417d816902020cec0d281ae809b028405340338066010e2e584ae8067133401981830aba136c2af8316806716f426e848f00660d9427583370566157426d8317028607c42af4041859e02e2019c20507ba051c1fe804103ca088c115827709b900be05e852a8037010c02781088017102c005830f095a013408f805f0036116c20581e70099006e0268095027203cc0bd817902e2007400d802f0066020c07682ef0206059208fc2d7023d079e256813507da04a41a5844282f705e427b8171010e02e208fc1e706420c8c0f781cd02f5025604a82ff09550256277804d809a116c29d81f70886020c00f400b801604c4221400b8816002c2f0404d809a02442578017061d01360268303084d020e256807d864a14b403d8338803f03ec0b88173020e007c041832d012a047a026c1f7088601340a285af02e601f4083404d88b607dc221804d084212ba026c0fb02b201340b0417f82aa05fc08380b702f107de20584f7025e0fb2050c18f016e0282053c17102e6029c08341f5857e06be0d781c283e7029c05b802883df0af422741e789520cdc19c82dd0576079a0f6c18b068907a60d8817503b1079e0d8817a839702dc05381ca83c703e417d41e182ea11d40edc13d06310766210847c83af0efc000840283ab0c840fb41d182660c620e6c175067905760ae8338839700a4077813f05dd004e151801280fb021c03e41c7860a15920e2c259042902e612c80b88387096412241c184b2084a0dfc25904ad06f612c8254804b09a401240b38166009205bc0b7004902960528024814f029c01241b1845a009205ac0b5004906b610180248357074401241a984a200920ccc24d0049062e127802482eb08dc0124163847600920aec235004904f610780248267080401240d784120092057c0af0049025e1068024802703cc009408581ae039a03ec0850515013607f8159012d009622a80fd004a128c03e840e804b013420781e907a2000422f81310276111c01283f0821303e426f8529033a063c084806a81b303e404540d3817e033c0c780d28113040c1a1407d809a04ec2b783f0809b01f4026845f0122130c0f4801707a101360f4807d097e0c6403e84bf0ad60132032c33705ba0afa026c5dd07e20f4403284a300820134111807d097e121418b82870972060c1a881e480cb01340f3813c809b177403e84bf098214cc19c82f705ea0c8c18b810502ba036418c804d006e04cc15280cd042605e4044806482bb130403e84bf06720bdc25c832306420b040ae840f020a00fc18c820b0422128c03784848147028c077415d88b212f2049c103068101f60f4807d08be0f4400080d9094501f6049807c827b041407e845481b3097422a409389820c9c17e84c2811f04e407982bb027a0baa01ac31f020604e41a1834105d600d4049815d01b2062c0b1405b80b6023c0428174829b03cc0cc8171029a067206bc0d3001e063a018c17301ae0214018802881ab097400240a181aa0282068c0d501a1019e06a8066807b035401e40b181aa02c20d0c0d50849067e06a81d682bf03540af419d81aa0eba076c0d501d9009606a802481830354060419981aa07620c0c0d50301064606a81ac831f03540e2418b81aa070a0aec0d502b905fe06a81c081df0354077416f81aa06a2014c0d50051041e06a81f281bf0b6c08380d500020eac0d081ab035a037c0f68399025611040cc410781aa00041d581ad0526041a008c2a303a6004208ac139017e0452010c43d0041025e13c809681a7034c010416b84f21662032c27900c905a613c85068117022c01041618ad200820afc1ef004103b6076802080c709e4031415b84f20a42092c12500410036006802082af1514010414985a200820a1c5c7004103060608020817b02f4010414184f6008209fc2cd004104f61638020817f02fc010413985320082099c29b004104b614b8020818709e406141238506008208dc27f004104561408020822709f4010410385960082080c27904dd03de136802081d309e40c740e789c6008206dc2270661035606a80db076e171c186802081b70c0c06ac39d0a4e17a2068c0b102e603c40d4408d86560d0c1a2854f0242047c081808c80cf0ebc03384de807b05cc0bc80f7035100862628101007a134420980210976035426785370632129c106848901a20fd4020806f80de11ea010c021099e035601e84ef09a1008620982b7007a134408080db094e03441fa80210ad61222010c02100b901ee07d82c3029201ec1b980ca807b00f4181842e81a311e41d4409581aa034201ec0f90226025422581450a82043401b83a880130024192803c812b025406dc25d0751025607483d50226039c26985410766036c26a8115094e16ec1d4803709be0254050c17902e6053c0f9409589620ecc04a81bf0976167c1148157014104562a08113022a112c0a28019075104562dd812f0825044e2318113094e09cc279411388c60004080c3d501d3142c1d440e78262104a070c09d08cd034e14c835f0ad100b62d1802d0642067a058c17902e202c40d440a186da13d204ec4ef08c9025e195812101c20d0a03fc32d05f501ce0d181af057d01be28c81e280c3)))) (q (q (ReplayFast.packedGroup 6 0xca035c0f50115018e27785a2805f04e4017402d89de00b202fc4ef0aed00c623480070009009e07c80270062043202ec18b006500d60e982f0804308cc0044007800e06c42e24007804200cc00381d503b207a422c400783aa13bc0038577039a0632003c0b505fe04e40798179018a07cc05b8007005d008604b802100ea008401a80c100be01740c5830b05b10176060805f063e024c277805c80bf00840d8852480430084277805f0aed008617f802080bf06c42994021857a030418f80930332000c0c0817d0041017617f818c80ab04d40154053827e0be405e81390235012e0488466808f012c004404389f2066a008c011005100f605780098012040201cc03d0a61002600483f9008e010c01c805d07c603ec02983e5034e045c1fe805507c1014e02e83e300a601441de405380ba0f8c01c804700120fe4000811900a60f9201cc02b00720fec00483f9008615241c382b906ea15f41f9405380be0f82021c04307ca00e42464043808e0fdc09c800907f203cc02983fd020606d402181510101017601c808480a7002417e83f880870224092832908e100e6021811d0072000405640398086011c1f2832501f60b0c1cc803b00720174065404386d20f941f1805307fa010c18483e080870da41f2806307ee053402381dd01f2010a031c3e306d201ac1f24053808e0c7c029806b07ed014e0498533066e0b7410b83b0808f002417f83f8802f038c0524009828603b41f9800907ca0284188809107fa005c1de83ed008e0c741f4404789de0fdc0e480db07f6155c02983ee80130024023830703a20fba023c4ef07ee002403583e307fa0cac0a5804703da018a004c4ef07ee01ac1f1856b01060fec02883250012050c1aa80bb00fe0ff205dc0e909de0fdc1f481c907e6061416281b701920fb2041c4ef01060fda059c4e902b900f60b780b70079026e0068428811b0f6c00084ac8117026c0dc801080eb05d4292406d80da1292038c0df078d01b6046846080b303f41d2405582b20582023c14900a90016036800509ae016402383f6800b01c4192807508ca0b0c07d80050072049c06582ab0a5901d600080d480e301c422640438116010c087407180b20fdc097802a80db14341eb405988f20012023c13b00550106020807505ba0e6c19b82a9054e01bc05d83dd00e202cc1e3404180ea0ce4118804107b2011c18183c08083011c18c8317008201641eb404180ea0cdc19c806f04820b9414f82df019a05c40bc81c1010e01ec1d3804080b301bc16b836b00da01641ee40cd86720b740e140c781ee00e406540bb808e0e1203ac047063e0e4202cc3050285011e02c83dd008e0f7419385030789016602c83d909de0f5c0378319062e050c15283d3058a0f240e48307079e07fc1e680c9056e00aa037c07509d20f740378337067202ec15383d90682062c18083ce812f05fc053407588420f14053807502ea058c23a83bd066e00ac03d851e80eb0ce422082f70786041401581eb025e0ef2037c3d30056031c18c80d7079a025c1e4807507ae0ce417b8105007e01ba063c31901ae0f3404b83c90306088c0f081df06aa0d9427581f1028503160d5812d039501d603a80bb057605d423a833681830aec27e40bb836205d41cd4059878e03e418083cf05fe016404540b3863e013a058c00302f9023600083d280ab01541a281a9020d01fe0a5808c80d701fc1fc806b01430744031814280d701fc03583fb07f2020e07683f307da036c2b583e880d70fe41f9814301da002c03584fd067a0cdc1fe83170a020b14152817500560fa415b835a80d7050c03581d100c501ae159814307e60b5c035853307fa0c5c16282a506b60fa2035c0ed00d5014e0c482890306014c041407f80fe02161fd8131005501fe050808080130514004407781fa0642038c341068605540de406585e603dc0324051816203ac068402b80a201c4015807f083603e403b85b480ff0bf4028407780860e0a018c03102e100ae03b802b081501de28781d680bb03dc03f4051882e01dc02884110b7e0f7c0a1802b081600542b58406802b01741b284eb002901de20b8319082e04cc206830b028501b6299834f03ea13f2035c1bb03e901461df841700d60c14028406b8836050c208831d080e0a34278840b081213bc2ab8319082a103409e80db0312072420c816d00a707e413840518286105a007c051038e003a028c05300a2151a02ac1f302ed014628d83d900a2041c0a78055018a044202ac10700aa1012029c51b00a20f62007c51b07b2003c028c46700020c52007c41700be06540978358801b0eb40068473001e04ac09482a107bd003e029800f084200cc14e8400801f04d403b400d801a0bfc028805309be003c0ce806d00d6081c1e54067825e0652028c08500a202cc033800d020e16540ad40b386321284042c085096602ec2da830709b5003e063800f031e0442042c4df033a02142ca80cd062d02160ad800c8037085c0de400d82be021405f80b3003a03e40b0801b0aa205440c8818105aa0032059c0f90181029605980a5005102d605a826482030fb4076c25d073103ae075819c81ab035425440ad80ee0ef428e83c281430c9c17e83fc812b02fc0134083831205b202fc0bf0159013e07e8360808700dc2a04033840a0f7401980010085) (q (ReplayFast.packedGroup 5 0xec07c802f03620ac201dc03f06021172019c03b08e6009402d805d01f200cc030405b80c2010e07f807f00ea17940214025807e0c0c20f401789d201740178025002e025a02bc06f07b500fe01f84668077002413a40378076132402b803b099215041d2803705fe036202cc0ef09c9015e181842c80a703cc014404b81060252013c083004d011e05b85ce807b03c4009403b874a00ac01d84cb01fa041409d8044807700f42308047009612dc02b80e502e205e404383a501fa09740828053007600dc2748323062e0c642b580a506f207f40e0405780ae09741d24057828612dc1e9804b008e13bc263800b00a613a418b856b058a0a1c240848680a713bc026c339066e0b7403980ba809701642eb8104808f00f42308143009a0c34216403d805604d401e404380fe043201ec04302ce00f4082403380ea01fc019812101ba042a021c02b01f604a4224403d8092011c036400d86020c0c0068434806b00ac07c8135008e0412011c047004500be02e80a0805300f40bc401381160224014401185fa012a001c011010213a40508003042e0ce2001c011010213a4049808b01de02240148013011e02c400181810171004e15e81cf05d900460628323066e004402980f302f205c4043812d006a0bbc0cb802f002500d609f8141019e00a2009c1d305ce14840144011802200d402980bd002601ac014401381e614c40438178802303141918339042e086419b81a3006a014c096800709de048c09f82e305c2010c0698013038a055c02d8057030e004201ac02d0a2e032c11e8035066e0aec001819f030201ea01ac053019600b40968321066600d4034818f004d032e28b802d04ce0cf419c82bd05e602c418181150b2501ee0f1806986060aba029c0c5064603cc19c833702f2014c0b88069010e01ec073802f015d0326054817880a703cc2a082c302f204140b88053010e02ba062c08f09de031417e818c818b0af40d981390aa9030601f8467017f0c0417f830308ba107c05ac3a3017e158a019c07500fe00ca04ec0b5067100fe01f85df001500fe0a1856b0182115c015809d08c20adc0c181f106160dec22e8353007e07440f280db044609d4234403f807e041407e83a28183115c015831908c2027415b81f106ee0dfc183837d0b3902e609c811280f301e405c40bb80f2070a004c1630011027e04f8008815702ac00440a98152002205ac23f0011011602280088093012400440af867e0592052c33f037d00ce1a4803281430d040194097868a00ca049c3430065022e0aa80328113054c0194085829600ca041c15100650206081803280ff056401940758656) (ReplayFast.packedGroup 4 0xdc277802d01e6002c0b880130112030c06780150915008e16e833700420afc01180770209008e022819080430cdc031802100bd005e000802300a2145400b4023800200940118016804b00940b880a302e5009604580590025008e00484e9066e0ce40dd8019809a09740c882be802f02a40b9803d019100060608055000202fc00b4001802e00ac000803506060f9a000c00b000204a40564017803213a40158009007e00940118017000202740054017802e16da011c03f006e011c237800b032600ca00cc02b003200bc09b8023011900be015802f003300ec23980610606107c021807f00320e8a01dc03f068e00ea023c4f108dd00ee01f802b0016000424e803f005600be024802e80670c74236402f85860d8a012c4e906720cdc010805f0009005e0228070801b0cdc16e82a7057d002600480a70012011c0094009801202cc004834700490026012800b00020034037802f006606b400b8135001100ce0068033004a002c000806f06060c0404d4033801a0094005800100de076c147402f804a002c00680010a1e01ba006c025001a002c0158001026e015a006c02b006600bc0064033805e076c26c402f826e00960198025080604ec23484e9000e00ec02e802f012e038c02d833502d602d202dc025080600cc09d846909d2))) (q (ReplayFast.packedGroup 3 0xe400380f30a2a00a2001c00300130bf40004003800a000c09d84ef06b1000e004800100060244070800b09de003c079817902e201f404380af003a01e2005c06309de0084190836680130014277846e80030004015400389b213bc26b4001800600640048001001604ec02583030869002600980008007002c000800909d20cdc19c80030376019400682bf01260284045801b009e0642005c0010016004c09d8015002e114200cc001003200560978013802a03c40838013013e05ca00cc195002f021400f400b85fe002a00ac17902e202ac009400b89d20b7419b80090046006400084e90046005c02080270012) (q (ReplayFast.packedGroup 2 0x409d8358800313640008091007e002c25580050916000c01b835901320a3a005c00d06b100162b58005027613640058004801b029c03e806680170004048803f000e019c19282c301f606840638404800f0c1400040058ad60d62001c005000e04ec001805309de00440004007800a000c00084210062) (ReplayFast.packedGroup 0 0x1580090002001c0a140018726)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226074 : (runProg 5 (evenMask 217) (s2226074,get4 s2226074 0) p2226074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h82 h84 h90 h92 h122 h123 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226074 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z2255,(R Z4001 u86 86),(R u65 Z25 65)⟩,⟨(R Z704 u94 94),(R Z2644 u123 123),Z4102,(R Z704 u94 94)⟩,⟨(R u121 Z1277 121),(R u59 (R u57 Z3002 57) 59),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3829,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u71 Z328 71),Z2325,Z4037,(R u71 Z328 71)⟩,⟨Z788,(R u84 Z2691 84),Z4131,Z788⟩,⟨(R Z1495 u94 94),(R u121 Z3136 121),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u101 Z1890 101),Z3908,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z453,Z2375,Z4055,Z453⟩,⟨Z961,(R (R Z2804 u86 86) u114 114),Z4151,Z961⟩,⟨Z1558,(R (R Z3258 u123 123) u128 128),Z1558,Z1558⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3943,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z558,(R (R Z2461 u44 44) u64 64),(R Z4073 u114 114),Z558⟩,⟨(R u71 Z1171 71),Z2888,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1598,Z3708,Z1598,Z1598⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z3963,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2261,(R Z4007 u86 86),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z740 71),Z2648,Z4109,(R u71 Z740 71)⟩,⟨(R Z1388 u92 92),(R u59 (R u57 Z3012 57) 59),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1773,Z3860,Z1773,Z1773⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2342,Z4042,(R u71 (R Z333 u69 69) 71)⟩,⟨Z796,(R u101 Z2732 101),Z4136,Z796⟩,⟨(R u30 Z1502 30),(R u121 Z3143 121),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u101 Z1896 101),Z3920,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u90 Z478 90),Z2388,(R Z4059 u114 114),(R u90 Z478 90)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2834,(R Z4155 u114 114),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1582,(R Z3263 u123 123),Z1582,Z1582⟩,⟨Z2028,Z3948,Z2028,Z2028⟩⟩,⟨⟨Z583,(R Z2484 u128 128),Z4077,Z583⟩,⟨Z1202,(R Z2906 u128 128),Z1202,Z1202⟩,⟨(R u30 Z1607 30),Z3757,(R u30 Z1607 30),(R u30 Z1607 30)⟩,⟨(R Z2164 u122 122),Z3968,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2269,(R (R Z4011 u86 86) u114 114),(R u84 Z186 84)⟩,⟨(R u71 Z749 71),Z2658,Z4115,(R u71 Z749 71)⟩,⟨(R (R Z1392 u92 92) u123 123),Z3052,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z1817,Z3875,Z1817,Z1817⟩⟩,⟨⟨(R u71 Z368 71),Z2361,Z4046,(R u71 Z368 71)⟩,⟨Z801,(R u101 Z2742 101),Z4142,Z801⟩,⟨(R u30 Z1509 30),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z3928 u114 114),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z525,Z2418,Z4063,Z525⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2850,Z4159,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1586,Z3335,Z1586,Z1586⟩,⟨Z2054,Z3953,Z2054,Z2054⟩⟩,⟨⟨Z631,(R (R Z2562 u49 49) u58 58),Z4086,Z631⟩,⟨(R u84 Z1225 84),(R Z2911 u128 128),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z3762,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2200,Z3973,Z2200,Z2200⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R u101 Z2307 101),(R Z4015 u86 86),(R u71 Z319 71)⟩,⟨Z771,(R u84 Z2680 84),Z4123,Z771⟩,⟨Z1404,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z1404,Z1404⟩,⟨Z1852,Z3898,Z1852,Z1852⟩⟩,⟨⟨(R u65 Z418 65),Z2370,Z4050,(R u65 Z418 65)⟩,⟨Z806,Z2768,(R Z4147 u114 114),Z806⟩,⟨(R u30 Z1516 30),(R (R (R Z3207 u94 94) u122 122) u128 128),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u101 Z1937 101),Z3936,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z535,Z2435,Z4069,Z535⟩,⟨(R u71 Z1163 71),(R Z2880 u64 64),Z4165,(R u71 Z1163 71)⟩,⟨Z1592,Z3653,Z1592,Z1592⟩,⟨(R u121 Z2102 121),Z3957,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z652,Z2594,Z4094,Z652⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2943 121),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z3780,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2219 u123 123),Z3977,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2256,(R Z4002 u86 86),(R u65 Z32 65)⟩,⟨(R u71 Z733 71),(R Z2645 u123 123),Z4104,(R u71 Z733 71)⟩,⟨(R u121 Z1280 121),(R u59 (R u57 Z3003 57) 59),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1726,Z3830,Z1726,Z1726⟩⟩,⟨⟨(R u71 Z330 71),Z2329,Z4038,(R u71 Z330 71)⟩,⟨Z790,(R u84 Z2692 84),Z4133,Z790⟩,⟨(R Z1496 u94 94),(R u121 Z3137 121),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z1891 101),Z3910,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u90 Z469 90),Z2376,Z4056,(R u90 Z469 90)⟩,⟨(R Z969 u81 81),Z2806,Z4152,(R Z969 u81 81)⟩,⟨Z1559,(R (R Z3259 u123 123) u128 128),Z1559,Z1559⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3944,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z560,Z2462,Z4074,Z560⟩,⟨(R u71 Z1175 71),Z2889,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1600,Z3710,Z1600,Z1600⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),Z3964,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2265,(R Z4008 u86 86),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z742 71),Z2649,Z4111,(R u71 Z742 71)⟩,⟨(R (R Z1389 u92 92) u123 123),(R u59 (R u57 Z3013 57) 59),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z1799,Z3861,Z1799,Z1799⟩⟩,⟨⟨(R u71 Z362 71),Z2348,Z4043,(R u71 Z362 71)⟩,⟨Z798,(R u101 Z2736 101),Z4137,Z798⟩,⟨(R u30 Z1503 30),(R u121 Z3144 121),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u101 Z1898 101),Z3922,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u90 Z485 90),Z2408,Z4060,(R u90 Z485 90)⟩,⟨(R u84 Z1003 84),Z2837,(R Z4156 u114 114),(R u84 Z1003 84)⟩,⟨Z1583,Z3328,Z1583,Z1583⟩,⟨Z2031,Z3950,Z2031,Z2031⟩⟩,⟨⟨(R Z593 u92 92),(R Z2485 u128 128),Z4078,(R Z593 u92 92)⟩,⟨(R u84 Z1213 84),(R Z2907 u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u30 Z1609 30),Z3759,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2166 u122 122),Z3970,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2271,(R Z4012 u86 86),(R u84 Z187 84)⟩,⟨(R u71 Z751 71),Z2659,Z4117,(R u71 Z751 71)⟩,⟨(R Z1393 u123 123),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z1839 u44 44),Z3876,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨(R u71 Z369 71),Z2365,Z4047,(R u71 Z369 71)⟩,⟨Z802,Z2753,Z4144,Z802⟩,⟨(R u30 Z1510 30),Z3192,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u101 Z1933 101),Z3930,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z529,Z2420,Z4064,Z529⟩,⟨(R u30 Z1091 30),Z2855,Z4160,(R u30 Z1091 30)⟩,⟨Z1588,Z3337,Z1588,Z1588⟩,⟨Z2056,(R Z3954 u114 114),Z2056,Z2056⟩⟩,⟨⟨Z635,(R (R (R Z2563 u18 18) u49 49) u58 58),Z4088,Z635⟩,⟨(R u84 Z1226 84),(R u121 Z2939 121),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z3763,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2203,(R Z3974 u114 114),Z2203,Z2203⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u101 Z2310 101),(R Z4016 u86 86),(R u71 Z320 71)⟩,⟨Z774,(R u84 Z2682 84),Z4125,Z774⟩,⟨Z1413,(R (R (R Z3102 u92 92) u122 122) u123 123),Z1413,Z1413⟩,⟨Z1865,(R Z3902 u86 86),Z1865,Z1865⟩⟩,⟨⟨(R u65 Z422 65),Z2371,Z4052,(R u65 Z422 65)⟩,⟨(R u84 Z948 84),Z2781,Z4148,(R u84 Z948 84)⟩,⟨(R u30 Z1520 30),(R (R Z3209 u94 94) u122 122),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u101 Z1939 101),Z3938,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z540,(R Z2457 u44 44),Z4070,Z540⟩,⟨(R u71 Z1165 71),(R Z2884 u64 64),Z4166,(R u71 Z1165 71)⟩,⟨Z1594,Z3654,Z1594,Z1594⟩,⟨(R u121 Z2106 121),Z3958,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z685,Z2639,Z4096,Z685⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3782,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2220 u123 123),Z3978,(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z2257,(R Z4004 u86 86),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u71 Z736 71),(R Z2646 u123 123),Z4107,(R u71 Z736 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R u59 (R u57 Z3010 57) 59),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R (R Z1761 u66 66) u114 114),Z3831,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩⟩,⟨⟨(R u71 Z331 71),Z2330,Z4040,(R u71 Z331 71)⟩,⟨Z791,(R u84 Z2693 84),(R Z4134 u114 114),Z791⟩,⟨(R Z1497 u94 94),(R u121 Z3138 121),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u101 Z1892 101),Z3914,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u90 Z472 90),Z2377,Z4057,(R u90 Z472 90)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2811,(R Z4153 u114 114),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1580,(R (R Z3260 u123 123) u128 128),Z1580,Z1580⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3945,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z563,Z2468,Z4075,Z563⟩,⟨Z1182,Z2898,Z1182,Z1182⟩,⟨Z1605,Z3712,Z1605,Z1605⟩,⟨(R (R Z2143 u44 44) u58 58),Z3965,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2266,(R Z4009 u86 86),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z746 71),Z2650,Z4112,(R u71 Z746 71)⟩,⟨(R (R Z1390 u92 92) u123 123),(R u59 (R u57 Z3014 57) 59),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z1813,Z3862,Z1813,Z1813⟩⟩,⟨⟨(R u71 Z364 71),Z2358,(R Z4044 u114 114),(R u71 Z364 71)⟩,⟨Z799,(R u101 Z2738 101),Z4138,Z799⟩,⟨(R u30 Z1504 30),(R u121 Z3149 121),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u101 Z1899 101),Z3924,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨(R Z488 u66 66),Z2411,Z4061,(R Z488 u66 66)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2839,(R Z4157 u114 114),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1584,Z3331,Z1584,Z1584⟩,⟨Z2052,Z3951,Z2052,Z2052⟩⟩,⟨⟨(R Z597 u92 92),(R u121 Z2525 121),Z4080,(R Z597 u92 92)⟩,⟨(R u84 Z1215 84),(R Z2909 u128 128),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1623,Z3760,Z1623,Z1623⟩,⟨(R Z2167 u122 122),Z3971,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z2272,(R Z4013 u86 86),(R Z189 u66 66)⟩,⟨Z758,Z2661,Z4119,Z758⟩,⟨Z1400,(R (R (R Z3099 u122 122) u123 123) u128 128),Z1400,Z1400⟩,⟨(R Z1844 u44 44),Z3877,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨(R u71 Z370 71),Z2367,Z4048,(R u71 Z370 71)⟩,⟨Z803,Z2764,Z4145,Z803⟩,⟨(R u30 Z1514 30),(R (R Z3205 u122 122) u128 128),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u101 Z1934 101),Z3932,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z531,Z2430,Z4066,Z531⟩,⟨(R u71 Z1158 71),Z2856,Z4161,(R u71 Z1158 71)⟩,⟨Z1589,Z3390,Z1589,Z1589⟩,⟨(R u121 Z2093 121),Z3955,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z644,(R (R (R Z2565 u18 18) u49 49) u58 58),Z4090,Z644⟩,⟨(R u84 Z1227 84),(R u121 Z2940 121),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1656 u94 94) u128 128),Z3776,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2205,Z3975,Z2205,Z2205⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R u101 Z2311 101),Z4034,(R u71 Z321 71)⟩,⟨Z777,(R u84 Z2683 84),Z4127,Z777⟩,⟨Z1447,(R (R (R Z3104 u92 92) u122 122) u128 128),Z1447,Z1447⟩,⟨Z1867,Z3906,Z1867,Z1867⟩⟩,⟨⟨(R u65 Z424 65),Z2372,Z4053,(R u65 Z424 65)⟩,⟨(R u84 Z950 84),Z2793,Z4149,(R u84 Z950 84)⟩,⟨Z1553,(R (R (R Z3210 u94 94) u122 122) u128 128),Z1553,Z1553⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3939,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨Z541,(R (R Z2458 u44 44) u64 64),Z4071,Z541⟩,⟨(R u71 Z1167 71),(R Z2885 u64 64),Z4167,(R u71 Z1167 71)⟩,⟨Z1595,Z3656,Z1595,Z1595⟩,⟨Z2117,Z3959,Z2117,Z2117⟩⟩,⟨⟨(R Z701 u94 94),(R Z2641 u123 123),Z4098,(R Z701 u94 94)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u59 (R u57 Z3000 57) 59),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3827,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2222 u123 123),Z3979,(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2259,(R Z4005 u86 86),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z739 71),Z2647,(R Z4108 u114 114),(R u71 Z739 71)⟩,⟨Z1384,(R u59 (R u57 Z3011 57) 59),Z1384,Z1384⟩,⟨(R (R Z1763 u66 66) u114 114),Z3859,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),Z2341,Z4041,(R u71 Z332 71)⟩,⟨Z794,(R u101 Z2729 101),Z4135,Z794⟩,⟨(R Z1498 u94 94),(R u121 Z3142 121),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u101 Z1895 101),Z3916,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u90 Z476 90),Z2382,Z4058,(R u90 Z476 90)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2833,(R Z4154 u114 114),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1581,(R (R Z3262 u123 123) u128 128),Z1581,Z1581⟩,⟨Z2011,Z3947,Z2011,Z2011⟩⟩,⟨⟨Z579,Z2474,Z4076,Z579⟩,⟨Z1197,Z2901,Z1197,Z1197⟩,⟨Z1606,Z3713,Z1606,Z1606⟩,⟨Z2156,Z3967,Z2156,Z2156⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2268,(R Z4010 u86 86),(R u84 Z184 84)⟩,⟨(R u71 Z748 71),Z2653,Z4113,(R u71 Z748 71)⟩,⟨(R (R Z1391 u92 92) u123 123),(R u59 (R u57 Z3015 57) 59),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z1814,Z3863,Z1814,Z1814⟩⟩,⟨⟨(R u71 Z365 71),Z2359,Z4045,(R u71 Z365 71)⟩,⟨Z800,(R u101 Z2740 101),Z4139,Z800⟩,⟨(R u30 Z1508 30),(R u121 Z3150 121),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u101 Z1901 101),Z3926,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z522,Z2414,Z4062,Z522⟩,⟨(R (R u84 Z1021 84) u92 92),Z2843,Z4158,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1585,Z3333,Z1585,Z1585⟩,⟨Z2053,Z3952,Z2053,Z2053⟩⟩,⟨⟨Z628,(R (R Z2537 u81 81) u114 114),Z4084,Z628⟩,⟨Z1217,(R Z2910 u128 128),Z1217,Z1217⟩,⟨(R Z1631 u64 64),Z3761,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R Z2168 u122 122),Z3972,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z2304 101),(R Z4014 u86 86),(R u7 (R Z317 u5 5) 7)⟩,⟨Z770,Z2679,(R Z4121 u114 114),Z770⟩,⟨Z1401,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z1401,Z1401⟩,⟨Z1851,Z3896,Z1851,Z1851⟩⟩,⟨⟨(R u65 Z415 65),Z2369,Z4049,(R u65 Z415 65)⟩,⟨Z804,Z2766,Z4146,Z804⟩,⟨(R u30 Z1515 30),(R (R (R Z3206 u94 94) u122 122) u128 128),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u101 Z1936 101),Z3934,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z532,Z2432,Z4067,Z532⟩,⟨(R u71 Z1161 71),Z2859,Z4163,(R u71 Z1161 71)⟩,⟨Z1591,Z3616,Z1591,Z1591⟩,⟨(R u121 Z2100 121),Z3956,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z2567 u18 18) u58 58),(R Z4092 u114 114),(R Z647 u69 69)⟩,⟨Z1228,(R u121 Z2941 121),Z1228,Z1228⟩,⟨(R (R Z1657 u92 92) u128 128),Z3778,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R Z2217 u123 123),Z3976,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z327 71),(R u101 Z2317 101),Z4035,(R u71 Z327 71)⟩,⟨Z787,Z2690,Z4129,Z787⟩,⟨(R Z1494 u94 94),(R u121 Z3132 121),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u101 Z1889 101),Z3907,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z440,Z2374,Z4054,Z440⟩,⟨(R u84 Z952 84),(R (R Z2802 u86 86) u114 114),Z4150,(R u84 Z952 84)⟩,⟨Z1554,Z3211,Z1554,Z1554⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z3941 u86 86),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨Z546,(R (R Z2460 u44 44) u64 64),Z4072,Z546⟩,⟨(R u71 Z1169 71),Z2886,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1597,Z3658,Z1597,Z1597⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3961 u86 86),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R Z703 u94 94),(R Z2642 u123 123),Z4100,(R Z703 u94 94)⟩,⟨(R u121 Z1274 121),(R u59 (R u57 Z3001 57) 59),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3828,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2252,(R Z4000 u86 86),Z2252,Z2252⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2226074 ok2226074)
