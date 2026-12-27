import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (lf 1204357) (lf 101717107974313) (lf 7315693613) (lf 1204357)) (node (lf 396334361072533512) (lf 14362935495) (lf 69826908110910) (lf 396334361072533512)) (node (lf 125905424130211) (lf 9076798001593970114710) (lf 109962706092076) (lf 125905424130211)) (node (lf 11879702695) (lf 53332690051105) (lf 11879702695) (lf 11879702695))) (node (node (lf 92919001391241) (lf 532541) (lf 16040927409) (lf 92919001391241)) (node (lf 14765260954) (lf 1794253) (lf 17248821441) (lf 14765260954)) (node (lf 1368103) (lf 6510288969) (lf 139650057355316) (lf 1368103)) (node (lf 106114751783085) (lf 15504007331) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11678236816) (lf 8523341879) (lf 2056403) (lf 11678236816)) (node (lf 53328528744465) (lf 123709085524113) (lf 3285391) (lf 53328528744465)) (node (lf 128104447402149) (lf 14967087323) (lf 126456722931776) (lf 128104447402149)) (node (lf 3691421747) (lf 64878166204454) (lf 3691421747) (lf 3691421747))) (node (node (lf 30238650343447) (lf 1153027620231119024) (lf 7986667575) (lf 30238650343447)) (node (lf 123705863905425) (lf 118761551708356) (lf 94569274638376) (lf 123705863905425)) (node (lf 1417261) (lf 1008927827197329612) (lf 123159530176596) (lf 1417261)) (node (lf 12148162724) (lf 7047028777) (lf 12148162724) (lf 12148162724)))) (node (node (node (lf 11074084997) (lf 101717107875993) (lf 15906676909) (lf 11074084997)) (node (lf 119309428072601) (lf 57180510879817) (lf 140204578824383) (lf 119309428072601)) (node (lf 99517413531813) (lf 5973401685) (lf 125355869110316) (lf 99517413531813)) (node (lf 16040452267) (lf 141302345490653) (lf 16040452267) (lf 16040452267))) (node (node (lf 756688309946753156) (lf 4362575925) (lf 1153052362330144944) (lf 756688309946753156)) (node (lf 4228128799) (lf 15906513101) (lf 3162383) (lf 4228128799)) (node (lf 100616656707747) (lf 119311441764553) (lf 116560447045686) (lf 100616656707747)) (node (lf 12953460911) (lf 6980149284) (lf 12953460911) (lf 12953460911))) (node (node (lf 5436219409) (lf 140200686117039) (lf 1728691) (lf 5436219409)) (node (lf 12953329823) (lf 14430150867) (lf 94568200896536) (lf 12953329823)) (node (lf 101716168319113) (lf 14698569883) (lf 1753174) (lf 101716168319113)) (node (lf 12148170915) (lf 9076870068535266394278) (lf 12148170915) (lf 12148170915))) (node (node (lf 118207768879251) (lf 1153027619828400288) (lf 16577781975) (lf 118207768879251)) (node (lf 11476967587) (lf 64877494992983) (lf 1376296) (lf 11476967587)) (node (lf 97318390243469) (lf 69825364418591) (lf 125358687682646) (lf 97318390243469)) (node (lf 531458844581576742) (lf 15638257865) (lf 531458844581576742) (lf 531458844581576742)))) (node (node (node (lf 13221798021) (lf 106115288604825) (lf 16040943847) (lf 13221798021)) (node (lf 972878684850667656) (lf 114912455614661) (lf 9445881521099734106302) (lf 972878684850667656)) (node (lf 125906229469349) (lf 48934106505241) (lf 105565196386356) (lf 125906229469349)) (node (lf 1450033) (lf 9445746397716005191840) (lf 1450033) (lf 1450033))) (node (node (lf 13758505101) (lf 4362592311) (lf 1153051262549885104) (lf 13758505101)) (node (lf 12819112095) (lf 15906611405) (lf 3277083) (lf 12819112095)) (node (lf 127005875298467) (lf 119311441666201) (lf 126456051843126) (lf 127005875298467)) (node (lf 12953460909) (lf 1062977070778040516) (lf 12953460909) (lf 12953460909))) (node (node (lf 11879587985) (lf 864796144030826654) (lf 974951) (lf 11879587985)) (node (lf 123708011454623) (lf 14430134419) (lf 1245208) (lf 123708011454623)) (node (lf 8560118005452542083208) (lf 6510321749) (lf 2080894) (lf 8560118005452542083208)) (node (lf 819754100241744018) (lf 9076870067985174806694) (lf 819754100241744018) (lf 819754100241744018))) (node (node (lf 100615985488019) (lf 117111478853765) (lf 17114816731) (lf 100615985488019)) (node (lf 8338730055520019054755) (lf 122610110881991) (lf 123156577386536) (lf 8338730055520019054755)) (node (lf 1062946280693858444) (lf 140202833862871) (lf 126458870415456) (lf 1062946280693858444)) (node (lf 135802505322647) (lf 15638241449) (lf 135802505322647) (lf 135802505322647)))) (node (node (node (lf 1188972293469110281) (lf 34088887402538) (lf 17114718383) (lf 1188972293469110281)) (node (lf 10671579283) (lf 8560226109437932765320) (lf 9408965512754617893054) (lf 10671579283)) (node (lf 125905692565637) (lf 53332287332377) (lf 117659824472116) (lf 125905692565637)) (node (lf 35737416572945) (lf 15504023779) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 148437157003280) (lf 69823350956087) (lf 2023651) (lf 148437157003280)) (node (lf 12819095703) (lf 15101206733) (lf 3178801) (lf 12819095703)) (node (lf 468400752277372964) (lf 123709622395033) (lf 116561118134336) (lf 468400752277372964)) (node (lf 11879653521) (lf 1062975421309026468) (lf 11879653521) (lf 11879653521))) (node (node (lf 10403111059) (lf 35738289143840) (lf 8523800663) (lf 10403111059)) (node (lf 12953329809) (lf 50583441154068) (lf 123155503644696) (lf 12953329809)) (node (lf 95669055742114) (lf 123709890928845) (lf 125357748158536) (lf 95669055742114)) (node (lf 29140413874196) (lf 7047274569) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 963870386419851410) (lf 954875284611965060) (lf 753724) (lf 963870386419851410)) (node (lf 55528894308389) (lf 8191327264458147414166) (lf 98967589650476) (lf 55528894308389)) (node (lf 7449485359) (lf 140202699579551) (lf 139653412798566) (lf 7449485359)) (node (lf 9076626847213796245654) (lf 16040960235) (lf 9076626847213796245654) (lf 9076626847213796245654))))) (node (node (node (node (lf 1335443) (lf 101717107974297) (lf 15906726117) (lf 1335443)) (node (lf 88520954929289) (lf 15436677319) (lf 69826907979838) (lf 88520954929289)) (node (lf 99517413499043) (lf 1777753) (lf 116559775957036) (lf 99517413499043)) (node (lf 12819243183) (lf 436900847076180000) (lf 12819243183) (lf 12819243183))) (node (node (lf 110511187435657) (lf 4094074925) (lf 16040730801) (lf 110511187435657)) (node (lf 14765260940) (lf 1925325) (lf 141304291655872) (lf 14765260940)) (node (lf 30239724216359) (lf 6510288921) (lf 105565330604086) (lf 30239724216359)) (node (lf 11879702701) (lf 1876069) (lf 11879702701) (lf 11879702701))) (node (node (lf 1187857) (lf 106115691372719) (lf 2056371) (lf 1187857)) (node (lf 53330676293657) (lf 14027399313) (lf 3309935) (lf 53330676293657)) (node (lf 128105521160359) (lf 14967070931) (lf 139650862661696) (lf 128105521160359)) (node (lf 434227) (lf 531485236149411878) (lf 434227) (lf 434227))) (node (node (lf 47832447000599) (lf 1153027620231119008) (lf 17114783975) (lf 47832447000599)) (node (lf 123708011454617) (lf 120960574963908) (lf 98967321215016) (lf 123708011454617)) (node (lf 59926672416811) (lf 1826911) (lf 126458065109076) (lf 59926672416811)) (node (lf 12349513892) (lf 15638257893) (lf 12349513892) (lf 12349513892)))) (node (node (node (lf 13221568645) (lf 106115288703145) (lf 15906480301) (lf 13221568645)) (node (lf 828750302635278472) (lf 57180510822408) (lf 140204578693311) (lf 828750302635278472)) (node (lf 95119098552453) (lf 48934106603545) (lf 126455380754476) (lf 95119098552453)) (node (lf 12819226791) (lf 123709622460577) (lf 12819226791) (lf 12819226791))) (node (node (lf 900803498022609028) (lf 4362575917) (lf 1071986469257216176) (lf 900803498022609028)) (node (lf 6375612447) (lf 14832738501) (lf 3260687) (lf 6375612447)) (node (lf 100617059377319) (lf 119311441764505) (lf 117659958689846) (lf 100617059377319)) (node (lf 106114751766697) (lf 59380608049188) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 9731940489) (lf 140200686117023) (lf 1126035161941164210) (lf 9731940489)) (node (lf 15100813471) (lf 14698586323) (lf 98966247473176) (lf 15100813471)) (node (lf 6789194545579406164104) (lf 16846119067) (lf 1835104) (lf 6789194545579406164104)) (node (lf 12148170899) (lf 8781695141208057757862) (lf 12148170899) (lf 12148170899))) (node (node (lf 100615985504407) (lf 125907840344261) (lf 16577781943) (lf 100615985504407)) (node (lf 12013838499) (lf 531476438982516758) (lf 109962437656616) (lf 12013838499)) (node (lf 1062946280693907620) (lf 1576312652513853470) (lf 126458199326806) (lf 1062946280693907620)) (node (lf 531458844581576726) (lf 15638257833) (lf 531458844581576726) (lf 531458844581576726)))) (node (node (node (lf 1122313) (lf 833265998702641304) (lf 17114718443) (lf 1122313)) (node (lf 972878685320454280) (lf 119310502125765) (lf 9445881521099733975230) (lf 972878685320454280)) (node (lf 125905424130181) (lf 5973401625) (lf 1474612) (lf 125905424130181)) (node (lf 35737416622121) (lf 9445746397716005126304) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13758472325) (lf 4362592303) (lf 974899) (lf 13758472325)) (node (lf 10671579287) (lf 1712209) (lf 3178785) (lf 10671579287)) (node (lf 127005875364007) (lf 123709622493385) (lf 139650191573046) (lf 127005875364007)) (node (lf 11879686289) (lf 1062977070778040484) (lf 11879686289) (lf 11879686289))) (node (node (lf 14027071633) (lf 1144019871287591070) (lf 974935) (lf 14027071633)) (node (lf 10805780625) (lf 1744981) (lf 109961363914776) (lf 10805780625)) (node (lf 8560118009301034123400) (lf 123709890978005) (lf 116561655005256) (lf 8560118009301034123400)) (node (lf 1482805) (lf 1908841) (lf 1482805) (lf 1482805))) (node (node (lf 118209782145171) (lf 125907571875973) (lf 7315628093) (lf 118209782145171)) (node (lf 1351717) (lf 119311441649815) (lf 125355600674856) (lf 1351717)) (node (lf 3288719403) (lf 123710025162911) (lf 139653010145376) (lf 3288719403)) (node (lf 7010591510958326464662) (lf 128108474212521) (lf 7010591510958326464662) (lf 7010591510958326464662)))) (node (node (node (lf 92919001325701) (lf 34088887402522) (lf 140203773485287) (lf 92919001325701)) (node (lf 14698111123) (lf 8560262138234951729288) (lf 17249067233) (lf 14698111123)) (node (lf 125906229436549) (lf 5973385289) (lf 123157382692916) (lf 125906229436549)) (node (lf 11215841098488869093392) (lf 15772459235) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 1302673) (lf 69823350956079) (lf 2023635) (lf 1302673)) (node (lf 14966841503) (lf 123709085556881) (lf 3309873) (lf 14966841503)) (node (lf 468400752277356552) (lf 1008925627905638600) (lf 117660629778496) (lf 468400752277356552)) (node (lf 12953460881) (lf 1062977070777794724) (lf 12953460881) (lf 12953460881))) (node (node (lf 945853788618670227) (lf 35738154827808) (lf 8523800631) (lf 945853788618670227)) (node (lf 15100813457) (lf 119311307530437) (lf 125354526933016) (lf 15100813457)) (node (lf 1053937981860438178) (lf 15101305045) (lf 126457259802696) (lf 1053937981860438178)) (node (lf 101167217918116) (lf 7047274537) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 1253401) (lf 1026932878649892996) (lf 7248511036) (lf 1253401)) (node (lf 55528894341157) (lf 9076798002144061571222) (lf 100067101294636) (lf 55528894341157)) (node (lf 4228243495) (lf 1144037465621479582) (lf 4228243495) (lf 4228243495)) (node (lf 9076653869361651826838) (lf 16040943787) (lf 9076653869361651826838) (lf 9076653869361651826838))))) (node (node (node (node (lf 10872832132) (lf 106115288719529) (lf 15906726061) (lf 10872832132)) (node (lf 119307817394327) (lf 15436792007) (lf 141304358756543) (lf 119307817394327)) (node (lf 125905692565667) (lf 53332287348821) (lf 117659287601196) (lf 125905692565667)) (node (lf 11745452199) (lf 436899747296051232) (lf 11745452199) (lf 11745452199))) (node (node (lf 110512261177481) (lf 499765) (lf 17248886961) (lf 110512261177481)) (node (lf 2214846491) (lf 15705260236) (lf 3350935) (lf 2214846491)) (node (lf 56628540153895) (lf 5973286937) (lf 1490998) (lf 56628540153895)) (node (lf 106114751783081) (lf 59930430971941) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 5435957257) (lf 106115691372703) (lf 1859795) (lf 5435957257)) (node (lf 10625756950164884619280) (lf 15101206673) (lf 3187075) (lf 10625756950164884619280)) (node (lf 97318121808009) (lf 16846151899) (lf 1638472) (lf 97318121808009)) (node (lf 450611) (lf 131407277777063) (lf 450611) (lf 450611))) (node (node (lf 47832447049751) (lf 1153027620231053472) (lf 17114783959) (lf 47832447049751)) (node (lf 123708011454609) (lf 120960776315076) (lf 100066832859176) (lf 123708011454609)) (node (lf 59927477755949) (lf 69825498701911) (lf 139652204838996) (lf 59927477755949)) (node (lf 1499191) (lf 128108608659657) (lf 1499191) (lf 1499191)))) (node (node (node (lf 11074117765) (lf 106115288703129) (lf 1957999) (lf 11074117765)) (node (lf 972865490711134344) (lf 468422745127460872) (lf 140203773386943) (lf 972865490711134344)) (node (lf 125905692598437) (lf 6510288983) (lf 139649520484396) (lf 125905692598437)) (node (lf 16040452263) (lf 9445746397716005191888) (lf 16040452263) (lf 16040452263))) (node (node (lf 900812294115631236) (lf 4094074925) (lf 1153052362329948336) (lf 900812294115631236)) (node (lf 6375596055) (lf 15906480325) (lf 3293455) (lf 6375596055)) (node (lf 127005338443943) (lf 123709622509769) (lf 123157516910646) (lf 127005338443943)) (node (lf 11879686313) (lf 130307497681093) (lf 11879686313) (lf 11879686313))) (node (node (lf 10805715081) (lf 140200551833775) (lf 2023543) (lf 10805715081)) (node (lf 106113677910169) (lf 14295916691) (lf 100065759117336) (lf 106113677910169)) (node (lf 8560118009301034123428) (lf 9224371956933029675162) (lf 1867876) (lf 8560118009301034123428)) (node (lf 12282388643) (lf 9076843046387410583718) (lf 12282388643) (lf 12282388643))) (node (node (lf 118208171548823) (lf 112713432342661) (lf 16577650871) (lf 118208171548823)) (node (lf 11476983971) (lf 64877092331542) (lf 116559507521576) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 123710025195735) (lf 139652339056726) (lf 8707655931444491223180)) (node (lf 531458844581478422) (lf 128108608430249) (lf 531458844581478422) (lf 531458844581478422)))) (node (node (node (lf 22541666230281) (lf 864792845495894168) (lf 17114718439) (lf 22541666230281)) (node (lf 1269787) (lf 119310502125705) (lf 9445881521099197104318) (lf 1269787)) (node (lf 99517413499013) (lf 53332287332425) (lf 109963242962996) (lf 99517413499013)) (node (lf 35737416605737) (lf 9445746397715736690848) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 13758734477) (lf 4362592287) (lf 966706) (lf 13758734477)) (node (lf 12819095707) (lf 123709085556937) (lf 3309863) (lf 12819095707)) (node (lf 819750800968704162) (lf 123709622493337) (lf 1572928) (lf 819750800968704162)) (node (lf 106114751733905) (lf 8707908163813707907236) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 14027202705) (lf 1581121) (lf 974903) (lf 14027202705)) (node (lf 12953329817) (lf 6174736469) (lf 116558433779736) (lf 12953329817)) (node (lf 8560118009301034107016) (lf 15101305051) (lf 117661166649416) (lf 8560118009301034107016)) (node (lf 32988906012708) (lf 7047274597) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 118209782210711) (lf 125908377247941) (lf 884828) (lf 118209782210711)) (node (lf 29140078370853) (lf 122609976533143) (lf 126455112319016) (lf 29140078370853)) (node (lf 3288719399) (lf 140202833862815) (lf 126459138850916) (lf 3288719399)) (node (lf 9076653869361651925158) (lf 15638012073) (lf 9076653869361651925158) (lf 9076653869361651925158)))) (node (node (node (lf 110511187370117) (lf 4362575925) (lf 140203773452463) (lf 110511187370117)) (node (lf 119857371898002) (lf 8560262142083443769480) (lf 17249067201) (lf 119857371898002)) (node (lf 6641602578041397330052) (lf 48933972287513) (lf 125356405981236) (lf 6641602578041397330052)) (node (lf 11215908654132681342992) (lf 15369789603) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 1433745) (lf 4228309039) (lf 2023603) (lf 1433745)) (node (lf 1318945) (lf 14027432081) (lf 3318163) (lf 1318945)) (node (lf 97318121824421) (lf 977398781112287384) (lf 123158187999296) (lf 97318121824421)) (node (lf 7084346957107568115856) (lf 1892455) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 46732801155093) (lf 141300197744817) (lf 7986798679) (lf 46732801155093)) (node (lf 15101075617) (lf 990910679573217476) (lf 126454038577176) (lf 15101075617)) (node (lf 128654538801323) (lf 15101305037) (lf 139651399532616) (lf 128654538801323)) (node (lf 12349513906) (lf 7047258185) (lf 12349513906) (lf 12349513906))) (node (node (lf 18143619768341) (lf 1026937276964839556) (lf 2089087) (lf 18143619768341)) (node (lf 95119098552483) (lf 9076770979996205891734) (lf 105564659515436) (lf 95119098552483)) (node (lf 7449468967) (lf 1144036915530088606) (lf 7449468967) (lf 7449468967)) (node (lf 9076653868811560468630) (lf 9224444023324234498218) (lf 9076653868811560468630) (lf 9076653868811560468630))))) (node (node (node (node (lf 9463472261) (lf 106115288719513) (lf 15906676941) (lf 9463472261)) (node (lf 119307280507017) (lf 1646665) (lf 140204578824415) (lf 119307280507017)) (node (lf 125906229436579) (lf 48934106603593) (lf 123156845821996) (lf 125906229436579)) (node (lf 12819226795) (lf 123710025212113) (lf 12819226795) (lf 12819226795))) (node (node (lf 110512261243017) (lf 499757) (lf 1153052362330144976) (lf 110512261243017)) (node (lf 2214846487) (lf 14027432133) (lf 3293449) (lf 2214846487)) (node (lf 1324087980348211239) (lf 123709622509781) (lf 109963377180726) (lf 1324087980348211239)) (node (lf 11879702697) (lf 59380608049188) (lf 11879702697) (lf 11879702697))) (node (node (lf 3288604689) (lf 140200686117047) (lf 1859763) (lf 3288604689)) (node (lf 10805829785) (lf 1008921229187940496) (lf 92369177608216) (lf 10805829785)) (node (lf 128104984289445) (lf 14967070875) (lf 1736788) (lf 128104984289445)) (node (lf 12282405043) (lf 9076870068535266394310) (lf 12282405043) (lf 12282405043))) (node (node (lf 100615582834835) (lf 9445602264933327044768) (lf 17114783927) (lf 100615582834835)) (node (lf 11208532131) (lf 1761367) (lf 105564391079976) (lf 11208532131)) (node (lf 59927477723173) (lf 69825498701855) (lf 123159664394326) (lf 59927477723173)) (node (lf 279253416822489110) (lf 128108608659625) (lf 279253416822489110) (lf 279253416822489110)))) (node (node (node (lf 13221601413) (lf 101716973658265) (lf 201219084509230) (lf 13221601413)) (node (lf 972878685320454294) (lf 468422745127460872) (lf 9445881521099734106334) (lf 972878685320454294)) (node (lf 99517145063557) (lf 5973401673) (lf 100067638165556) (lf 99517145063557)) (node (lf 16040583343) (lf 8302034753247350751392) (lf 16040583343) (lf 16040583343))) (node (node (lf 11611021453) (lf 1564735) (lf 1153052362061512880) (lf 11611021453)) (node (lf 10805829783) (lf 13758931085) (lf 3326223) (lf 10805829783)) (node (lf 127005875314855) (lf 123709622509721) (lf 125356540198966) (lf 127005875314855)) (node (lf 106114751766673) (lf 130307497435301) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11879456905) (lf 140200551833759) (lf 1040503) (lf 11879456905)) (node (lf 123705863954585) (lf 14698602707) (lf 105563317338136) (lf 123705863954585)) (node (lf 8560081976655523119240) (lf 1810525) (lf 1884262) (lf 8560081976655523119240)) (node (lf 12282388627) (lf 9076870068535266164902) (lf 12282388627) (lf 12282388627))) (node (node (lf 118209782161559) (lf 125908377215173) (lf 17114816747) (lf 118209782161559)) (node (lf 12013854883) (lf 531476438982516758) (lf 117659019165736) (lf 12013854883)) (node (lf 1062946280693907596) (lf 140202833862875) (lf 125359358771296) (lf 1062946280693907596)) (node (lf 105015642742935) (lf 15638241481) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 40134926082057) (lf 864792845361676440) (lf 16040911023) (lf 40134926082057)) (node (lf 18924945435) (lf 8560262142083443769540) (lf 9445881518900173848766) (lf 18924945435)) (node (lf 125906229502117) (lf 6510288981) (lf 116560312827956) (lf 125906229502117)) (node (lf 35737416605713) (lf 9445746396616225063072) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 918828891648401540) (lf 8523358271) (lf 2056439) (lf 918828891648401540)) (node (lf 14966579355) (lf 14027432137) (lf 3260715) (lf 14966579355)) (node (lf 1384489) (lf 119311307448473) (lf 109964048269376) (lf 1384489)) (node (lf 12953460905) (lf 1044961022799544484) (lf 12953460905) (lf 12953460905))) (node (node (lf 7674638256168252833928) (lf 35738289143856) (lf 8523800679) (lf 7674638256168252833928)) (node (lf 15100813465) (lf 5906276372) (lf 117657945423896) (lf 15100813465)) (node (lf 163830319906859) (lf 14832853205) (lf 123158724870216) (lf 163830319906859)) (node (lf 32988906012692) (lf 57731273498697) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 963857191877664914) (lf 125908377182341) (lf 884796) (lf 963857191877664914)) (node (lf 55528357437477) (lf 9076798002144061571270) (lf 139649252048936) (lf 55528357437477)) (node (lf 4228259887) (lf 140202699612375) (lf 139653278580836) (lf 4228259887)) (node (lf 9076653869361651925142) (lf 1049465172316979368) (lf 9076653869361651925142) (lf 9076653869361651925142)))) (node (node (node (lf 110512261111941) (lf 4362575917) (lf 1144045712696983726) (lf 110512261111941)) (node (lf 120957017735308) (lf 8560262142083443753096) (lf 141304358772929) (lf 120957017735308)) (node (lf 8412490009117514285188) (lf 5973385241) (lf 126455917625396) (lf 8412490009117514285188)) (node (lf 97318524526761) (lf 15772475619) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1433759) (lf 4228309023) (lf 2056419) (lf 1433759)) (node (lf 35736342749209) (lf 15101206729) (lf 3342687) (lf 35736342749209)) (node (lf 92919941079177) (lf 1008925627905540248) (lf 125357211287616) (lf 92919941079177)) (node (lf 1466419) (lf 64878568865895) (lf 1466419) (lf 1466419))) (node (node (lf 1237015) (lf 869299194036617376) (lf 7986798647) (lf 1237015)) (node (lf 106113677861009) (lf 120960776315090) (lf 139648178307096) (lf 106113677861009)) (node (lf 128654538793122) (lf 14832804045) (lf 117661971955796) (lf 128654538793122)) (node (lf 101167217918116) (lf 7047258153) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 18143619751945) (lf 127008023060679) (lf 69826908110942) (lf 18143619751945)) (node (lf 99517145063587) (lf 9076798002144061472918) (lf 1409068) (lf 99517145063587)) (node (lf 11879702699) (lf 1843297) (lf 11879702699) (lf 11879702699)) (node (lf 106115288719541) (lf 1941613) (lf 106115288719541) (lf 106115288719541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x155a2bdc26f05b9 0x15522bec567061e 0x15f62be830d0642 0x15fe1f5812f02a5) (w 0x160607f810f0009 0x160e06d80cb0081 0x161623784710549 0x12e22c3c10903b5)) (q (w 0xe40cd84a9098a 0x12e611084768337 0x10ba2c4c21104d1 0x11da2c5c2c50372) (w 0xb3c180458d87fe 0x4001811e8b1f 0x164607b83a6823f 0x164e0dc802f02e1))) (q (q (w 0x9622cac2c50725 0x3a40af45978186 0x75a074c17102de 0x3e40ea45998386) (w 0x102408b83b28b37 0x53407981d48b3b 0x168609281e88b3f 0x1022d1c3ff08f5)) (q (w 0x9922d2c0d101ca 0x3ec0ea45a78362 0x7522d5c22d0b53 0x129425745ad81ea) (w 0xd3c23a44a58072 0x16be1ed855a895f 0x15522d8c2c905ed 0xd8c23f45558626)))) (q (q (q (w 0xe641f383c88b67 0x16de04a821a8b6b 0xbf22dcc1cb03b9 0xb6c1db45bb8592) (w 0x6dc21742db888a 0x83410784e68b7b 0x170619b80908b7f 0x12de25884c1096d)) (q (w 0x14422e1c2cd00b5 0x13f22e2c20f0422 0xf322e3c1ad036e 0x128421845c984fe) (w 0x172e20481b1057e 0xb7a2e6c44505c1 0x3fc0ed45cf8596 0x174e0d280408ba3))) (q (q (w 0x17560d2812b02a5 0x1022ebc24303e5 0x176e0c185d98162 0x177609481cd03e5) (w 0x90c2efc43d03f5 0x178609585d78bae 0x178e12384670921 0x179609481cd03f1)) (q (w 0x11da2f3c26f076d 0x11a417e45e98802 0x4bc0a845eb84fe 0x137413f84d68bdb) (w 0x7da2f7c45108a6 0x5522f8c467049e 0x7822f9c109035a 0xe641d845f58206))))) (q (q (q (q (w 0x17e609580408bef 0x17ee0a980e702a9 0x17f6124824b0081 0xb7a15ac2b5072d) (w 0xd9424145ff888a 0x180e16482de8c03 0xbea16cc35105b1 0x119424946058882)) (q (w 0x6dc12f460786e2 0x182e23381f68c13 0x18360e282310435 0xeea307c39d0765) (w 0x9bc1d846118812 0x18561a782e28c27 0x185e22d824103d5 0x186620c81a7085d))) (q (q (w 0xaa30dc4330905 0x53c10480070096 0xc7416b4007829a 0x114144431d80ba) (w 0xd1c1bd40458516 0xfb414040b7816e 0x8740ea4289850a 0x9fc17e43478386)) (q (w 0x6a4020461d80de 0x10fc248461f8376 0xec2311c3c70c43 0x102312c4030736) (w 0x1ac02041a7834e 0x18a616782f68c4f 0xe7c1e3462b86da 0xdd424b462d8822)))) (q (q (q (w 0x118c217861f0496 0x1b417d462f882a 0x123c1b882808c63 0x10542318585078e) (w 0x44c13b83b68b0b 0x9bc1f283b68c67 0x44c0a846358732 0x6d410882668c6f)) (q (w 0x8b40ea463981be 0x18f61f3814c8c77 0xf322d0c45f0b41 0xe64234827f07ca) (w 0x190603781f88c7f 0xedc156800b04f1 0x18cc08981510766 0x16b60e185ac8c87))) (q (q (w 0x2cc04e46458446 0x614076815e813b 0x48c11e81e88c8f 0x8f601a81708247) (w 0x7d2324c21f04ad 0x20c0a5464b8252 0x76602e81d88c9b 0xb5a327c0f3068d)) (q (w 0x11442bc465180ba 0x194e11781f48af3 0xbf204ec0590139 0x1154299465580de) (w 0x195e03981f88a67 0x4ea32cc3e30765 0x45c0f0465b832a 0x9ac1f783b08cbb)))))) (q (q (q (q (q (w 0x198609781f48cbf 0x96a331c0f9068d 0x6840204665832a 0x11840f541af835e) (w 0x8942cc466780c6 0x18ee0e0863a8b33 0x11e2334c0270535 0x88423c466b844a)) (q (w 0x7dc0c585d88cdb 0x8740eb45d983f2 0x8a42a1466f8386 0xb94164833e8ce3) (w 0xb3c1bd467385c6 0x17821bdc2fd05fe 0x10541e345e1840a 0x17c176467588c6))) (q (q (w 0x19e601381528cef 0x19ee0dc802502a5 0x19d20adc3fb02b5 0x17c17d43fb8732) (w 0x19fe21981d68cfb 0x9a231bc01f0c6d 0x8b423c4681836a 0x1a161a7866a8d07)) (q (w 0x1a1e201839b0765 0x125624b84370929 0x10224bc02100ad 0x174a344c24d049e) (w 0xdd424a45d3836a 0x16bc27545fd8bfa 0x137415f862e89d7 0x131c1f083db09a6)))) (q (q (q (w 0x13d22d7c3d3093e 0x13ae27583e107b2 0xe6431782b90b09 0x1022c2c49f07c6) (w 0x16ca345c2450486 0x113c2bc45b3881a 0x1a3605c80408af3 0x1a3e117840d0901)) (q (w 0x10c415883f90549 0x1ac2fc43f9885e 0x11e2348c1f703ea 0xe641da4693869e) (w 0x1a417d43b5821a 0xcb430284928d2b 0x10ba302c46506e2 0x10b234bc3e9082a))) (q (q (w 0x7040f446998816 0x114c22a852a8d37 0x16860e085a08d3b 0x1a7e18b831f09b1) (w 0x188a299c44f0a65 0x13042554623882a 0x49431f850a8957 0x9fc17f44c18242)) (q (w 0x10ec17f46a188d2 0x131425942f985f2 0x112a17fc0390952 0x3e426d44a981de) (w 0x1742cc44b3898e 0x1a8e22181f4898b 0x1a96236807503ed 0x1a9e184831f09ad))))) (q (q (q (q (w 0x120a354c20704c5 0xd4433546ab86c6 0x6cc0d180408d5b 0xe4c21184948347) (w 0xd4423a46af86ea 0x1ace03981f68d63 0x3c235ac43f0791 0x1740eb40f1873a)) (q (w 0x176e02885da83af 0x28235bc6ad0a95 0x8bc0e182250b6e 0x128435b45b78d0a) (w 0x16de29a85b704ca 0x1ade2cc805d09a1 0x1ae6345802f0145 0x19a2255c4ab0071))) (q (q (w 0x18c175466984fe 0x11a413f83c68d77 0x1afe1b883908d7b 0x127413346c1893e) (w 0x6240ad46c3848e 0x6261f785ca82b7 0x185a2e5c2050ba9 0x7242fa45d5838a)) (q (w 0x185e1ea83a68beb 0x19ea1dac3e70769 0xc2c35d467b87ea 0x18be24f862e8d8b) (w 0xe2348c2090d21 0x12f42534039895a 0xe625e8038894f 0xf3a230c4610d89)))) (q (q (q (w 0x7aa1e5c3cb0872 0x112417144ad8382 0xac415682e2897b 0xbec23482828d8b) (w 0xc8426946c785f2 0xc942ab46c98646 0x135a364c6c909b2 0x134a365c30f064a)) (q (w 0x15722aac6cb0aaa 0x12fa365c4df064a 0x2ac1b58047094a 0xdae241825904ae) (w 0x1296162849b072d 0x1e225fc44105bd 0x13c202cc0b300b2 0xf1a059c56f07be))) (q (q (w 0x7a2366c4630836 0x65432446cf88b6 0x1b4622282f68c93 0x55e04b84b702ad) (w 0x8dc25bc4590c01 0x9ac1f283b08c03 0x1b56122861e8da7 0x19ba36bc2370905)) (q (w 0x2ac241466f80ba 0x8cc12b40a98152 0x71c10a42338326 0x3cc36cc1e103c6) (w 0x77236ec13b0db7 0x149236fc1c703fe 0x1922370c435038a 0x30c12d46e3846e))))))) (q (q (q (q (q (q (w 0x1b9e0e181d68dcb 0xbaa374c2bf0725 0xcb436042eb88a6 0x1bb615c83928dd7) (w 0xc0c34f86bf0d4d 0x12ce25981d48d4f 0x1b7211fc23f03d5 0x1a2424a407f80fe)) (q (w 0x98a35fc3710b2a 0x187a36ec24703fe 0x98a357c2650d5e 0x7fc36ac2690daa) (w 0x1bc6167844a8ddf 0xeca379c32d0721 0x149a37ac39907ca 0x1a74299852d0dd6))) (q (q (w 0x5a412f46eb88aa 0x5c146416983c6 0x182e123860a851b 0xa2a37bc3250aa5) (w 0x1a2c0b446f9802e 0x1b620b4c02f03fe 0xbb41b546fb822e 0x113c11b825900fa)) (q (w 0xb5c2a5849b0aa2 0x884119847906a2 0x152a03ec535063e 0x1bf61a8836b8942) (w 0x72400246ff88ea 0x1c0e18f82d48e03 0x6720b4c1690145 0x11cc381419d8976)))) (q (q (q (w 0x1bf423c44bb8dfe 0x1b5a25dc07d0976 0x12ec2a346fd889e 0x88411285108977) (w 0x1c1637385128dff 0xf2225dc4bb09a1 0x1c1e23583a10262 0x64e0c9823b04ad)) (q (w 0x11e211dc1950dc9 0x6c42db46e586a2 0x1bce1b886f28b6f 0x1c2623b82210a69) (w 0x153436dc6db0751 0xb5a385c4ff0df6 0xc7c0ca825b00fe 0x1c24239870b0a6a))) (q (q (w 0x1154292407f8e06 0x5a4384c6e10e07 0xa1c2c2416989fe 0x14cc297852d0a62) (w 0xa1e22a84510dd6 0x1860e28061047d 0x5a2091c1c50245 0x86a11fc477044e)) (q (w 0x10040b440a5814a 0x5f40bc813882d3 0x5a60b4823e8b0b 0x1b8211fc6df050d) (w 0xb541a8823f0dde 0x12ec18f807f02d2 0x29412c407f8a8e 0x1abc26f40a5846a))))) (q (q (q (q (w 0x13420b4c22f0482 0x1bfc382407f80fe 0x84a11fc547046b 0x6c413282690d72) (w 0x8fc113822509f2 0x1fc38284bb00fe 0x1bd203fc4d10a8e 0x150427e8409022e)) (q (w 0x884113853f0a6e 0x8fe24d86be8427 0x109a25dc3990b39 0x15d405982bf082a) (w 0x153235cc3d30ab2 0xfea35fc3df0df6 0x159c2ab857104fe 0xf6c10984768dd7))) (q (q (w 0x28a37ac3df07c2 0x6040de4037806e 0xf242138429058a 0x153c2318399082a) (w 0xf7c1e986b90a96 0x6f61ff83db07c2 0x1ae627f86e30aa1 0x109a37dc40d08fd)) (q (w 0xafc374844f0b66 0x1ae429b85430a7a 0xffc1f083d3037a 0x1f423c83510dea) (w 0xf841ed82130d7e 0x136203ec07f07be 0x16ce24d81bd8dca 0x16cc35cc6e309bd)))) (q (q (q (w 0x8bc24a45b3899e 0x135c174864906c6 0x105433a85ef04fe 0x13242d986b90d4e) (w 0x137426783990b3a 0x84c03e84db09a6 0xf6c1f083df07a6 0x111c0f0407d80fe)) (q (w 0xf4c2a681170b3a 0x16ce11384788427 0x130428245ef8a12 0x714120866703d2) (w 0x143436f844f09f6 0x11e4260c2270a02 0x152c353c3510bde 0xf8424e84a10426))) (q (q (w 0x12042bb421387be 0xffc214840d082a 0x15d429784550d62 0xe6c0c3815e8d73) (w 0x1674204816b073a 0x1bec2bb416b822e 0x1ba4317842f06c6 0x1ae422a80b3057e)) (q (w 0x5ac2ac85750a5e 0x994134822f03fe 0x109a0b5c3d30362 0x10541d886750522) (w 0x89c280850b0732 0x17bc35883ff08f2 0x15a20c3c3510d4e 0xe5c1b1832d08c2)))))) (q (q (q (q (q (w 0x1bbc15f86e90a5e 0x18ba059c5590166 0x14042858507057e 0x41c0d481348523) (w 0x118c1d983c90852 0x109a230c399082a 0xafc37486af091a 0xffc23084eb0ae2)) (q (w 0x1b74148822708ee 0x6ec01b429187a6 0x197c2a582bf0862 0x28a01bc3b30236) (w 0x46c01b8279055e 0x107a01bc3b10766 0xafc21884270352 0xe641cd84eb0ae2))) (q (q (w 0x130423b83ff006e 0x5ac0c380b30522 0xf841ef83d30426 0x12840de403787b6) (w 0x5a435584de8167 0x1b9426c85af0dd2 0x2cc37784cd08aa 0xe642ce84c9044e)) (q (w 0xdc26d84d309ba 0xf841ef83d300fa 0xde2a3807f07b6 0xa5c208826b0549) (w 0xcb413f83c70c56 0x15742b68399057e 0x113422784530af2 0x2ce373851c80fb)))) (q (q (q (w 0x144a03ec07d0ae5 0x89405941698d5a 0x62428d40b38a3a 0x89c11284f90a2a) (w 0x91c24e86ae82d7 0xa1c03e83d30dd6 0x1f61e9844f08a6 0x10341b1847f0a41)) (q (w 0x128421383930c5e 0x147c28d83ff057e 0x1f437384770a2a 0x8d40b480b302d6) (w 0xf6c1f083df07a6 0x1fc01b854709a2 0x1f618c82d8806f 0x17aa03fc241096d))) (q (q (w 0x12059c07305a2 0x10042c841698236 0x61e0d8826882d7 0x11fa0c4c45905d1) (w 0x120a0d4c45906ca 0x16c20dec23908b6 0x17341db421386e2 0xaf434c423584de)) (q (w 0x73c00241b38366 0x16ea143c1cd04d7 0x7e2148c46d00de 0x189a15ec1c70406) (w 0x1a2c0fa81f70266 0x3bc09a42d9840e 0xc6607c83a881df 0x12420d3c1b9034d))))) (q (q (q (q (w 0xb820c6c18b031a 0x112416f441f866e 0x17c1b186c688c3 0x13ae1cc83cc8983) (w 0x142e08281190009 0x2422c8c01104f1 0xb722d7c2e10016 0x16441d845ef8592)) (q (w 0x112405d86a48b23 0xdee17c82fd06f6 0x105424d862107a1 0x12140fb462188c6) (w 0x1bc32a82f90892 0x18ae13782e4890b 0x22a317c34f05bd 0x116c34d4655817a))) (q (q (w 0x18c176445b8472 0x18be31784788ceb 0x20234cc1ad0851 0x10842fe4081817a) (w 0x102210c1bb0c3e 0x10b424a82c506ea 0x123c05d84908bfb 0x123a05dc41508c6)) (q (w 0xa4234dc3710936 0xf8c1fd429184fe 0x102408683b287f7 0x32402046a78732) (w 0x10441cf83c88d57 0x36606c86aa8d5f 0x69a25dc3e30975 0x54c0498091015e)))) (q (q (q (w 0x84a355c209025e 0x8242f6421384fe 0x107412484908bdb 0xb6623582d88d73) (w 0x16ea35cc4630d71 0x16ee037846d0656 0x7ea2e0c0670b81 0x694345804100d6)) (q (w 0xe9a0fdc211036a 0x1bc235fc40101f6 0xf3a36ec47108ca 0xf3e23483ed04fe) (w 0xa020f9c5df03e5 0x4040024295852a 0x195a374c1130bbf 0x13c0a84657839e))) (q (q (w 0x87412c46eb829a 0x1bc60e680048ddf 0x1bd60e6813103f1 0x1bee1b784710925) (w 0x86a019c033013d 0x25e25584b1012e 0x1242255c02702a9 0xa6a258c2490832)) (q (w 0x8ac2f4429b84fe 0x17460e485d08e17 0x1a2a0aac11302a9 0x1c360fa8153004a) (w 0x54a325c1cd0c95 0x7d2387c14d0012 0x77a388c12b049a 0xaac13d47138396)))))))) (q (q (q (q (q (q (q (w 0xa92155c2e105be 0x1da38ac35f06ae 0x14c1634077839e 0x14e214842f0552) (w 0x1c5e0fc80b903e9 0xc0238cc3d70781 0x36238dc2d100e6 0x3661308263034a)) (q (w 0xae375802b02a1 0x54634586a50081 0xf9c27546a5888e 0x4bc1f6870c89d7) (w 0x18da21cc4470872 0x10e42e4463787e6 0x1a9221cc12f07da 0x10e41e681b5034a))) (q (q (w 0xfb4235812f04fe 0x4bc23584ea8873 0xf5e1eb83a689d7 0x17261a8822908f1) (w 0x1a961a983590549 0xb2386c26f05c1 0xe7c366471d809a 0x1c6e236871a8d9b)) (q (w 0xbaa32bc46d0cad 0x101c32f42eb8612 0x1b4e1cc86d28cbf 0x1a6a32cc3990cb1) (w 0x119c388469b88ca 0x12c624e84b08e23 0x1872311c4630c45 0x18dc321461d8662)))) (q (q (q (w 0x108621284208c6f 0x10e2212c3e30d4d 0x11741764439840a 0x17f624d85fc8c87) (w 0x1872353c3eb0d55 0xcdc2e6461d88da 0x6340fe45cd84de 0x31617f80c4831b)) (q (w 0x4d217fc20703ed 0x10fc1d085e30d72 0x1aae23183cb078e 0x1a3234ac2d10d29) (w 0x9a41318183009e 0x12be1ff84ae8d1b 0x130a35cc1c30b55 0x105424a44c38072))) (q (q (w 0x1c8611386e48e3f 0x11da23dc22708f5 0xa0c1804723845a 0x10bc15484288e4b) (w 0x1ca613b84bc8e4f 0xb92395c4430961 0xd40b7472d854e 0x1b3e12086ce82df)) (q (w 0xa2397c2290a45 0x10cc0f34029809e 0x3e428f41e783da 0x71436741ed8aea) (w 0x1cc61ff87228d9f 0x1cce1ff822708ed 0x772367c1250d9d 0x4240f047358406))))) (q (q (q (q (w 0x42608481e28e6f 0x1cd2368c6d107a1 0x19c0fc4735838e 0x71c10181de8e73) (w 0x3b607681348e77 0x46c39ec2cd0009 0xb24170473f820e 0x5ee0bd81388e83)) (q (w 0x95a3a1c10f03c5 0x8dc37747458462 0x3e421981d88ddf 0x1d1e194857a83b3) (w 0xaa1a2c3450895 0xf9c1cc86e90c6e 0x18f6374863c8057 0x1ba6114822d09f9))) (q (q (w 0xa6a3a4c22d0a19 0x150200fc01f04da 0x1024309426d8452 0xb243a3429b8732) (w 0xeca3a6c35b0e97 0x10541e4474f87fe 0x196e07a865a8ea3 0x1d3a073c0e70269)) (q (w 0x8bc12c413581e6 0xc7618e85608e9f 0xe4233fc05d0cfd 0x17242a347538b06) (w 0x1d5620c80408b93 0x1a24249849106f2 0x1d6622785508eaf 0x184a3adc28107f5)))) (q (q (q (w 0xf961f283990b1a 0x1a4c3a3475d843a 0x1d74136856b0592 0xb8a3aec45308a2) (w 0x7340e7800504ee 0xf8437c475f8a4e 0x1d8613a82a48df3 0x112c36e846f05c6)) (q (w 0x115422686f90ebe 0x87434982c90646 0x1b763ae83990eb6 0x1d7436e86f90ab5) (w 0x196236ec32308a2 0x75423b80f307fe 0x1b742a086ff0eb7 0x11443ac81d30866))) (q (q (w 0x3e42a646dd8a96 0x10cc10e875d83aa 0x8940ea475f8dba 0x14fc3b2c0f90ec7) (w 0x13a421986dd0ebe 0x1f22e4c5c90dbb 0x172429c807d80ba 0x8740eb45c98dba)) (q (w 0x14f42b084330ebf 0xa22b0c6dd0b92 0xa631a86970012 0xa5c01487410509) (w 0x9bc15f83ef053e 0x15aa014c55f0666 0x15a214fc28107f6 0x10cc01483fb8b36)))))) (q (q (q (q (q (w 0xe32014c4530936 0xa41b8832d0d26 0xa6114849b057e 0x1144219829f07f5) (w 0xc9c31743fb88a6 0x6cc152459b8592 0x11bc23886890a06 0x5c34d84950cb6)) (q (w 0x14a42a9841507c2 0x1154228859b0ac6 0xfec1b8849b0452 0x1d6403d82290052) (w 0xa6219875f0ac2 0xfee15d83590719 0x16c413f86f90a6d 0x11442a0844d064e))) (q (q (w 0x1726229853b06e2 0xe3424982c10d11 0xcb417b84410936 0x11442a0844d04fe) (w 0x14ec1b884550a46 0x8fa32dc68508a6 0x14dc00b84150102 0x14e402e86850cb6)) (q (w 0x150429d85230b92 0x11442b087590052 0x18ba040c45508a6 0x84c29b423f8592) (w 0xa42a0853b0a72 0x204181831f064a 0x11442b08759089a 0xfec152402988a6)))) (q (q (q (w 0x125423784710d12 0xc9c24d84150d36 0x1154272845109ea 0x114c01484ef06e2) (w 0x1a6a040c5610eb2 0x1d7c2764213882a 0x10cc01484e70102 0x6ec16183f88053)) (q (w 0x10541f486aa8103 0x3ba192c49d04fe 0xf8c22583c90bc6 0x12c424e8399082a) (w 0xfee3b2857681df 0x15e421982250eb5 0xfee227843307f6 0x178a077c2c901dd))) (q (q (w 0x10542f144b18836 0x8941f24561893a 0xf94077829e87cb 0x114c2288029089a) (w 0xfbc040875681df 0x124c1bb82c90e8e 0xa92040c247093a 0x2043b0867306be)) (q (w 0x178c249841306ee 0x14c42b58247093a 0xa403d844d01de 0xfec22a845308a2) (w 0x3be2b0869c8103 0xa2192c3250051 0xfec22a85250ac2 0xf940f6876287cb))))) (q (q (q (q (w 0x20422881d30866 0xf9634280368103 0x2042b185610a51 0xfec22a84510052) (w 0x110430a866a8103 0x11bc23887610b93 0x18561fd80810bc7 0x114c21987650ad1)) (q (w 0xf7c2ac4325864a 0xacc216465b87c2 0x14241ff828f0362 0x127420a801708ee) (w 0x196c2ac82250c8a 0x14262198764851f 0xa41918325051e 0xa3c3b2856e851f))) (q (q (w 0xa3e30a83fb0866 0x185414785090ae9 0x6bc11e428f88a2 0x140c07980c907fe) (w 0x19140ea83e508ee 0xa3c15282250866 0xfec040846f08e2 0x206262802900f6)) (q (w 0x17dc03a83c503f9 0xaec15482a70082 0x8f6077856a8193 0x102147c27705c1) (w 0x18fc16082a98266 0x15741f0828c8583 0xe4415983730582 0x15b42bc8533072e)))) (q (q (q (w 0x75a146c44f08a6 0xa92159c433044a 0xdb420882c1880e 0xb142ca842f0862) (w 0xc9634583e30376 0x1d341ad86cb0519 0xc9c250807b01ba 0xa3622784530ada)) (q (w 0xc942d3874903ad 0xa342b2868501ba 0x15e4229856d0942 0xa422784330a66) (w 0xccc15a428d8102 0xaa41e8432586b2 0xdd424382bb0502 0x10fc1c88397056a))) (q (q (w 0x127c303823c8553 0x204146845308a2 0x1654020423d8052 0x92434e83710b4a) (w 0x8f415ac2470496 0xa4040828d093e 0xccc14f423d8d0a 0xcf214fc76105ba)) (q (w 0xa7c06e82a90cbe 0x20424f807b089a 0x1a74220843f0052 0x11bc15284510ad6) (w 0x114c146823d08e2 0x1d842f7429f8d0a 0x16941c942a9864e 0x14a4152841d0192))))))) (q (q (q (q (q (q (w 0x127c1b884950ac6 0x114422684c50552 0x11c4237844308aa 0x204146829f047a) (w 0xe4a064c6850052 0x1042d282bb0d0a 0x122c1258249054a 0x8f423784710192)) (q (w 0x204014828d093e 0x8f61ef83188193 0xa3622780c90aee 0x17f214fc46f0961) (w 0x188436284210266 0x3bc22084150c46 0xa9406e83250502 0x1bec34e856b053e))) (q (q (w 0x114c228849f089a 0x181c19384be8553 0x157a154c49f0552 0x766229856903b2) (w 0x76415dc3710e3d 0xa3424f80c90552 0x1742b180810052 0xa3422882a90b32)) (q (w 0x127c15a80290102 0x1a140148081051a 0x20403e84f08103 0xab4153842c8193) (w 0xde4152861f0b92 0x158414f849508e2 0x324276849d082a 0x114c277845109ea)))) (q (q (q (w 0xa422a84e5048e 0x326227808109ee 0x91c064849f0575 0x115427a84ef09ca) (w 0x20427b845108a6 0x7f2014c44f0052 0xfac2cf40818e9e 0x15dc1ee86bf0b8e)) (q (w 0x1ec21982250056 0x10e42ae865704aa 0x4bc10284530ada 0x1d841db402b8af2) (w 0xb7c14982e28193 0xf2414084450e2a 0xfac20a86af0796 0xa4226869d025e))) (q (q (w 0x7c15241d98eb2 0x1b341bb83a1000a 0x9fc1f682f7079a 0x4bc16483290166) (w 0x18bc1798080803f 0xb24114844d0186 0x2ce009828a8103 0x6b40ea80f3029e)) (q (w 0x15bc1ee86bf0a0e 0x111c1cc80810aae 0x7c1e483cb0d92 0x1ec219844d025e) (w 0xa41f581d90452 0x11542928759082a 0x1d4200fc4510a9e 0x14d2040c3e70732))))) (q (q (q (q (w 0x110c077401f803e 0x1c3c143414f83ea 0x110c2b041d9825e 0x91c10281f5051b) (w 0x113414fc12f0527 0x4d423b42a98052 0x149209ac43303aa 0x115400f87590552)) (q (w 0x1144229856a8553 0x81424e80d8855b 0x114422a8531048e 0x1d64014801f0552) (w 0x1f410e8538803f 0x74c37f407d803e 0x7c33f854681b3 0xc742ab407d80fa))) (q (q (w 0x14b40978415079e 0xa403e85710ace 0x114c228801f0eb2 0xa7c292407d88aa) (w 0x1134014875900fa 0xacc2b1407d88aa 0x7e00f845100fa 0x15b203ec1d70ac9)) (q (w 0x7c1938453047e 0x1f422784530ada 0x1f606c844f0866 0x2ec2c586190081) (w 0x1ad434d40bb857e 0x10fc24d80ba853f 0x10541f6844d0792 0xfac20a83ca8177)))) (q (q (q (w 0x2ec159c2810553 0xe7c35285fe8177 0x11341f583270792 0x105400f8029025e) (w 0xa4097801f0176 0xa241e440bb80fa 0x75c2af428987a2 0xa7a15ac4530866)) (q (w 0xc7c37b429f87d6 0x7c14f82b485bb 0x4bc20a844d0052 0x36403e80bb0052) (w 0x2ee2cd869c80fb 0x7a14fc415053d 0x2ee03e80d90176 0x115415ac1d70a51))) (q (q (w 0x364219807d0176 0x2ee0eb856280fb 0x69c1c6835307f1 0x1d424d83f5057e) (w 0xb242d882fb0506 0xdc4014844d064e 0x14c400f8579055a 0x2ec03e845108aa)) (q (w 0x10cc06c807d08a2 0x814351849280fb 0x1b0205dc12f048e 0x75e19380dd06b6) (w 0x7cc0fa837500ed 0x4bc12382050176 0x16940da86c280ef 0x14ca0a8c71102a2)))))) (q (q (q (q (q (w 0x113c014807d0056 0x113403b869c8057 0x1ec0eb8077893e 0xa403e802b003e) (w 0xdc405d8225056a 0x1ec219844d00ee 0xac24f84550052 0x54203bc07d003e)) (q (w 0x91c10284930886 0x1dc156853106e2 0x114422a802b093e 0x1134014801f00fa) (w 0xa611484ce803f 0x18da015c01b0121 0x176c045407787ce 0x4bc0f981f903b2))) (q (q (w 0xb5203ec01b0412 0x8c02040bb862a 0x54614184848047 0x2ea0dac6890d21) (w 0x4c41e640bb86a2 0x15602a842883af 0x1d5c15f80e10729 0xbe414182fb0882)) (q (w 0xad6037832f06e2 0xbea179c1a70afd 0x110c22081f70916 0xbe6069804085ef) (w 0x24c03680210081 0xd7c396406d811e 0x123a18ac593058e 0x1a6218cc47106ee)))) (q (q (q (w 0xbc41e3431d87d6 0x33402042f1891e 0x4641dc432581be 0x4bc0fd436d84ee) (w 0x110c03585f083f7 0x7ca1bcc5610c3e 0x7e21dbc209025e 0x1bc40fc43b9850e)) (q (w 0x19c409a43c58cae 0xf461f18399089e 0x824097807d0771 0x113c33185768773) (w 0xf4622783d10a86 0x1f61f5807d0789 0xf160378209025e 0x11341e283d109ed))) (q (q (w 0x7c26f83c58a66 0xf4622784530ada 0x114c2b6806f011d 0x137c29983d1040e) (w 0x15ca1e8c44f003e 0xcac2b2832f0d5a 0x137c229856d07a2 0x175a1e8c44f003e)) (q (w 0xf9610383250266 0x15b403783d1078a 0x113c00f84df08a6 0xf8c09a43c58a66) (w 0x1b9209ac39901b2 0x10cc3ae43d181b2 0x13321fcc13501b2 0x1b9426a43fb8ac2))))) (q (q (q (q (w 0xfe422a83fa883b 0xf121fdc01f078a 0x7c26c841d0bc6 0x10cc11283fb0966) (w 0xf121fdc137003e 0xca077c3f901de 0x37c09880050d0a 0x7d41528067013a)) (q (w 0x11bc23882ff05b2 0x81c22680ef0886 0xf141fc824707f6 0x1bc14682fe8067) (w 0xf1422682470066 0xce38183fb07f2 0x81c071837904cd 0x3bc15d84d681df))) (q (q (w 0xcc24f8703048e 0xf14229801f07f2 0xfb432785ec8067 0x1dc14340ef804e) (w 0x1203bc447025e 0xa36037832b0b5e 0x734002801b05e5 0xa941bb86288577)) (q (w 0x19a4366829d054e 0xcc413f802707da 0x14ec07782b286f3 0x4bc00f84d7078a) (w 0x3be229803309de 0x4bc0778247029d 0x113426b84ef0412 0xcc1e28453003e)))) (q (q (q (w 0xa2c022801881df 0x53e01984e88033 0x2061e2844d0101 0xace24c82f503f9) (w 0x3cc1ff800702d9 0x6e40ea847702be 0xacc34484c9049a 0x10fc22383dd0d7e)) (q (w 0xf2c38383c909a6 0x10541f586af079e 0x1134014808109b6 0x3bc1e2801f0866) (w 0xaea003c14f025e 0xedc32b81f9049e 0x1134003806f0412 0x53c09780ef078a))) (q (q (w 0x11340a7812f0526 0xc542154007878a 0x75423b80f307fe 0xcac20a83eb035a) (w 0x2ec35f852909f6 0xde4293843307ba 0x7c266803309ca 0x14b422683c50d3a)) (q (w 0xa622a80070e5e 0x1c01481350a5d 0xbc4036402988aa 0x99c237839f0492) (w 0x1c9c0298319054a 0x127420a81b707d6 0x13941bc80290422 0x1134003869d099a))))))))) (q (q (q (q (q (q (q (q (w 0xcc1e28455003e 0x62c31880408053 0xa7c2c584950882 0x10541f5849b0426) (w 0x1334272832f06e2 0xcc01480070d3a 0x115400f844d078a 0x16ec3868282800f)) (q (w 0x1374156832b0592 0x11540038531003e 0x9b4372402988a2 0x1c22880290ac6) (w 0xa40f683468053 0x1c2a081d309ea 0x9c048402988a2 0x1bc19585bb0506))) (q (q (w 0x5443ab40338412 0xbdc0488021004e 0xa42bc820900de 0x7c26e84550a62) (w 0x1c228844d055a 0xcc405d855a80a7 0xa4019856300a6 0x1154298801f09ba)) (q (w 0xa600382ad08a2 0x73414686ad0ac5 0x81c17f8449039e 0x15e42268029048e) (w 0x14c400f84dd00de 0x1c156845108aa 0x14c424d82b48053 0x7c26e82ad08aa)))) (q (q (q (w 0xa42b88579089a 0x75a003c00708a2 0x2dc38d401f8742 0xa6168807300b6) (w 0x86a019c0d30bb1 0x14e0e1821d046e 0xbca019c0850065 0x111c0fc8717010e)) (q (w 0x4bc23583eb079a 0x2401640818412 0xec058808b0013 0x87410f84f8805b) (w 0x2c611484e2810f 0x1bd205bc2210dc9 0x180428c40bb88d6 0x4d628b832b01df))) (q (q (w 0x8dc37783810905 0x19642bb414f88f2 0x11dc07980f907fe 0x3e60a784f7068e) (w 0x88407c81350a41 0xd9417440f9816e 0x54610e851a826b 0x29412b80470189)) (q (w 0x1ec0e182370dde 0x8742b984f10326 0x14d407c815f8a36 0x6441f581d881f3) (w 0xedc0fc822f04ae 0x824097846b00de 0x95c0df865282db 0x54c079819103aa))))) (q (q (q (q (w 0x11ac01383ed0bda 0xa220c5c209025e 0x8bc20681f5088e 0x4bc23584b708fe) (w 0xa04040419386ca 0x874040c18b02da 0x1bc03e416d81f2 0x1f6104812f08d6)) (q (w 0x3e40b6852101de 0x3e40a8808081df 0x14ea040c0ef0a36 0x3e4104807d0326) (w 0x1cd4040853d0a86 0x3be0e381dc8103 0x3e608181150009 0xa22081c10702d1))) (q (q (w 0x11c12b4151831e 0x8cc05280c5046e 0x1ec0e1821d0dde 0x4d42a4416989e2) (w 0x1544114814e82db 0xcac05b8516829f 0x62c09a85188317 0x4d6181814f0a42)) (q (w 0x95c12c81990189 0x14d409a815e829f 0xe0412c41358e6a 0x22c00d800482bf) (w 0x7e401980290252 0xa6037846d0412 0xc04019c3630dad 0x11b414180290892)))) (q (q (q (w 0x62e169833b00de 0x4d20c9c65504b1 0x7ca0c5c0810316 0xcc40b641998bf2) (w 0xbe20c5c3030316 0x34c04541b9818e 0x2f437740d38042 0xc04224802883ab)) (q (w 0x4d42a4846d0053 0xd941b180810506 0x18042af41d78dae 0x62c0eb8331066e) (w 0x1b5c1b285488317 0x62e0c5806f03af 0x34c04580c70081 0x140f6c01b018f))) (q (q (w 0x7dc09581cf0467 0x1794241822f03e6 0x93e09a820908da 0x8bc0f9812b018d) (w 0x14ec19d8027096e 0x4d410482d3049e 0xba429d40c78316 0xc0c06385390656)) (q (w 0xbbc29d40c78316 0xc0c063805f00de 0xa0c01440c78316 0x14ec236806f0662) (w 0x62c063836306ca 0x3ba014c1350102 0xa42a540818412 0x42c095814a8053)))))) (q (q (q (q (q (w 0x6c063c1ed033e 0xa6014855081df 0xbea09ac22104b1 0x8dc09a40338066) (w 0x23c02685d8826b 0x136236806f0122 0xa5a00ec01d050d 0xa0a0c5c26f07de)) (q (w 0xdec0268091003a 0xca00ec46d00de 0x88437285470592 0x75c014846d00de) (w 0x5a429e40338a6a 0x5a639a80330a36 0x54200ec2090039 0x75404941518742))) (q (q (w 0x2420eac027033f 0xbb402f80b30412 0x5a4019855707b2 0x8240cf40b38052) (w 0x146c059853d004e 0x7401985670ae2 0x15f2059c02902d2 0xa400e80b303aa)) (q (w 0x146c29e81690412 0x9ac0fc401d8066 0x192a019c46b0176 0x1ac002804102a2) (w 0x6c010803300ce 0x1a9c097846b0412 0x5a4014801d00fa 0x96a00ec1690102)))) (q (q (q (w 0x742a840298322 0xaac00882e0803b 0x1f609283c08067 0x1f2040c10303c1) (w 0x1b942a3407d87b6 0x6f20a8c2210167 0x4540f0416986ca 0x75603f853a833f)) (q (w 0x152c0ebc1510a69 0x93e300852a83f3 0x93a135c00f04f5 0xcac2a4426d8656) (w 0x740b4c26d02d2 0x754291426d83f2 0x7e4195801d04da 0x884091814e84db))) (q (q (w 0x159c11c848306d2 0x9b429684f10a7a 0x7403d81f90656 0xd8c20686d0829f) (w 0x7ac090861b0902 0x79e02f846903ce 0x7aa0fcc27f0d42 0x10f40df84490cfa)) (q (w 0x17ac367854084db 0xa2616880690d8e 0x49609283db0785 0x8e423c815f0379) (w 0x6f61a7866c82bf 0x57a149c2c905be 0x9fc0f342978442 0x130424141e78bd6))))) (q (q (q (q (w 0xa4a155c1eb053f 0x93a149c1d7029e 0x74149824f852e 0x16840f385408527) (w 0xb2412081c10556 0x15040fc803283cf 0x9b403e808103c2 0xb2424183630512)) (q (w 0x148c0f385110482 0x75c0a781d509ce 0x152c00e82930a46 0x20610781dc80fb) (w 0x12084c20f0211 0x53e2e885b90e86 0xb520f3c5c50a22 0xf440f341f9862e))) (q (q (w 0x140a0f3c07d016e 0x8a411585170212 0x79c294853902be 0x8fa084c07d003a) (w 0x3640af41e78e5e 0x42400e816903ce 0x36414b850e81b3 0x36600e824f003a)) (q (w 0x3640a7c20f029d 0xcac0ea40d980fa 0xb2434282de82bf 0x144403f815f0a76) (w 0x7406c85230212 0x31203fc07d029e 0x9640ba8047014e 0x16e400240a784ae)))) (q (q (q (w 0x116c10e80a681b3 0x14f411c807b095a 0x7600e807f0a5a 0x1f400e814f0a35) (w 0x70421a401d80fe 0x18d439f82e080fb 0x742a8407f84de 0xc8c34f84d4803b)) (q (w 0x151c32884d0814f 0x71c10085868213 0x71c10081dc82bf 0x5c1f0813a82d3) (w 0x79e007827883ab 0x152a114c1070c1d 0x3e42704239816e 0x11ac33040f98b02))) (q (q (w 0x93e18382e8847f 0x16a136c0210125 0x312038c0710132 0x11b432040998156) (w 0x31603a80408157 0x9aa076c18501d9 0x11ac00f426b855e 0x29e1bf80a6803f)) (q (w 0xa4213cc3e30535 0x117438c42898652 0x93e22e824e8523 0x7ea038c1cf00e1) (w 0x4dc01b41fb88d6 0xa4e1f383b8806f 0xb2146c2c90519 0x119c0da402d8172))))))) (q (q (q (q (q (q (w 0xa4e2358292836b 0x49214bc3dd0755 0x11c04c412588be 0x78a04cc25904ae) (w 0x20410781cb01f2 0x3e608d81de8103 0x7c14dc0110009 0xe641f186590762)) (q (w 0xab61f982348557 0xec214fc29f0ba9 0x9c2f942b3880e 0x7411c84d4856b) (w 0x76227847d04aa 0x120412b81790131 0x8841bf844f0906 0x146200ec237003a))) (q (q (w 0xad204cc51f04fe 0xeca15ac20f07ea 0xabc0f342bb8b22 0x6b40b8861103cf) (w 0x21c1f88409021a 0x9402b40b18162 0x77c10086e085e3 0xfc408883b3088e)) (q (w 0x1c2c2a684e9089e 0xffc0bc80370336 0x11e423b8481069e 0x95c02382d300f6) (w 0x8dc12c80bf017a 0x144a05fc221089e 0xc7c05f82d700ba 0x2fe24d860680bb)))) (q (q (q (w 0xbc20bcc45305d1 0x8bc05f42d7834e 0x1cdc10a81dc817f 0x2fc34e86e0842b) (w 0x8c405b852c817f 0xdd43aa40bf817e 0xbc624d84930922 0xbac020805f0319)) (q (w 0x119c249836306ea 0xcf41fa84e8831b 0xb4c06d8037094a 0xb1424d81910862) (w 0x13bc01882d68323 0xc7c0bc803b054a 0x129419e80bd058a 0x64412d80bd006e))) (q (q (w 0x11e423b834f07fe 0x124437d83630826 0x126c17886070926 0x88423382d300f6) (w 0x2fe11780bf0472 0x2fc0c8c05d0aa1 0x11043028724817f 0x165212dc371086e)) (q (w 0x160a17ac58306ba 0xbde24a83930832 0x1c9c216840707ed 0xe5c2c181810266) (w 0xbe61ae82b9067a 0x5be20581a302dd 0xbfe15c835d05ed 0xc0e24d830186e2))))) (q (q (q (q (w 0xbda18ac2310a49 0x96c06282c50d26 0xdc424a8419082a 0x69c2fe40c58936) (w 0xbda12dc375090e 0xcf43a942f78936 0xffc12d82f7057e 0x1c4423c8477069e)) (q (w 0x110c169807b0402 0x17a4279425b8936 0x163421642f789c2 0xbdc01b85830302) (w 0x191c17c816f0cbe 0x10b20b7c35d0572 0x2f423b83ff0052 0x17c17584ef006e))) (q (q (w 0xdd4243816f03fa 0x1ec1ae82ff06c6 0x11bc21b843f05a6 0x88412d849b0886) (w 0x88406280298572 0x8bc2378471054a 0x64411c8315017e 0x3161b18178817f)) (q (w 0x126c30384930a32 0x2fc18a8467045e 0x69c393416f863e 0x7f40fb82170286) (w 0xdd424382eb00be 0xc0c17f851906c6 0xa9422184670936 0x1ec0b7847108de)))) (q (q (q (w 0x2fc18a822f04aa 0x2dc28d41438cde 0x2de33780bf0286 0x2dc29086710dcd) (w 0x2de02e8255017e 0x1bb205fc49b0a59 0x104c152814386ba 0x2dc2cb416f891e)) (q (w 0x646303854882f3 0x11dc0ba816302ad 0x7a410d821904ae 0x71405b845500c2) (w 0xa0c2c782a480c3 0x1bcc10984130286 0x160c05c8479069e 0xdc4247818f04a2))) (q (q (w 0x644030852b08ca 0xc0415240b984aa 0x11bc23880610a56 0x176c21641578172) (w 0x11dc1ff81430572 0x55c244848b054a 0x152c05c847108de 0x2fa05cc0b70b2e)) (q (w 0x2e405b859700c2 0x1494185867480c3 0x28a030c06108a6 0xa92018c35d0062) (w 0xa92014c46f0052 0xbc420980db0062 0x1bec1b880290922 0x1a4c01b40b988ce)))))) (q (q (q (q (q (w 0x50e20982a4817f 0x1bec05c849505fe 0x2fc27740b988ce 0x9341b8858302d2) (w 0x160c349859482af 0xa920bac24d0d12 0x16541aa816f08de 0x55c344858305ea)) (q (w 0xb4c03d80b9049a 0x13c205cc49b08ce 0x2e42a5415782d2 0xc40a140b982f2) (w 0x1bec0e3818d0922 0xb9c37d802908ce 0x119c05b8259017a 0xa406281748053))) (q (q (w 0x2fa014c49b063e 0x2f4014815705a6 0x1ec0bc80b904b2 0x109a014c061016e) (w 0x1c12018c40707de 0x9414c40298052 0x1740148550804b 0xf5a02ec2210053)) (q (w 0x532030c40101f6 0x4bc15440b78202 0x3163b082b28173 0x151a0a1c1cf0d65) (w 0x130c207414d80ba 0x71c0ff81f482af 0x5cc0b1819a82df 0x11dc10c80a504ae)))) (q (q (q (w 0x5d611385e882c7 0x40c31a41798a7e 0x88411384fc8207 0x4600881e0831b) (w 0x19220b5c3df02d5 0x3d431d418f8462 0x6461b282ee81eb 0xa7a0f4c2c3085d)) (q (w 0x18cc2ef41fd8482 0xbf2109c2ad07e6 0x8fa10bc2d100d2 0x10d20ecc3eb03b2) (w 0x9f210dc0070386 0x11d2007c00f055e 0xfbc30942398802 0xe14024813a847f))) (q (q (w 0x5ea00ac0c1002a 0x1262c2848102ee 0x3060b2816703a9 0x1d8a09dc4030581) (w 0xa400e41658386 0x73c06981b48053 0x9142e9416780ce 0x17520bbc26904c6)) (q (w 0x7042d5406380c6 0x90619b823482f7 0x916164832b05bd 0x55205bc129016d) (w 0x1cac0da41558036 0x1b0c2338639064a 0x94610281b7093a 0x21619280850bc1))))) (q (q (q (q (w 0x109a0b2c0f302c9 0xf8c2a7425b8806 0xa662bf854e84fb 0xa12141c3bd0505) (w 0xe642a74285877a 0xaa61cf854e853f 0x153a156c4150a9d 0xf242a742af878e)) (q (w 0xb061f4854e8567 0xfda175c46b0a9d 0xf9c2a742ef877a 0xbd61f5854e85e3) (w 0x153a17bc4690a9d 0x4bc2a742f988c6 0xbf61d0854e825f 0x153a17fc4110a9d))) (q (q (w 0x105c2a743018836 0x9fe13f854e8607 0x153a098c1310a9d 0x4cc2a7412d825a) (w 0xc2e1da854e8267 0x153a18ac7070a9d 0xb642a743178da6 0xc6632c854e85b3)) (q (w 0x153a194c6bd0a9d 0x12ec2a74369884a 0xdee30e854e86f3 0x153a13cc2790a9d) (w 0xa4c2a743818c7a 0x7e00f854e8527 0x153a1c2c3e50a9d 0xc742a742f385e6)))) (q (q (q (w 0x1de03b854e863b 0x153a1ccc5b50a9d 0x2ec2a741fb83f6 0xa26144854e8177) (w 0x153a03fc07f0a9d 0xaac2a7439f89d6 0xe86316854e8557 0x153a05cc0b90a9d)) (q (w 0x7642a741038206 0xfd4161802483b3 0xd9c0548382804b 0xa5e07b82968153) (w 0xbde16482f70895 0x60405780510081 0x1a3c0fa405184c6 0x7d60988315015f))) (q (q (w 0x9742e9806b03e5 0x81c36a425d8422 0x946123825086cf 0x1a2a1c1c68b04cd) (w 0xc921d5c1d90042 0xece1b382610486 0x123a109c3370425 0xcac02643b5855a)) (q (w 0x80c0e380f8809b 0x85e13f821681f3 0xece1d980cd0c3d 0x9bc11a82db05c5) (w 0xb6e1088678846b 0x6dc33d868b03b1 0xa020ecc12f040a 0x82405c82f3004e)))))))) (q (q (q (q (q (q (q (w 0x6060c080e68173 0x9b2179c33700fd 0xa7c11f40df81be 0x9b60e78738847f) (w 0xa621dbc3f50955 0x19342f043ab8756 0x1d121dcc3250256 0x6dc16d43bd8442)) (q (w 0xf0e1a782e485b7 0x152a199c3330a95 0x127c2a540dd81ba 0xcd619a854a878b) (w 0x152a06dc0db0a95 0xd6c2a540d781ae 0xf1e24d854a86b7 0x152a1aec35d0a95))) (q (q (w 0xae42a5435986b2 0xe261c4854a8573 0x152a1b8c3710a95 0xdd42a5436f86de) (w 0xdce1b9854a86eb 0x152a1c3c3870a95 0xb142a542bf857e 0xe2e1c5854a858b)) (q (w 0x152a19cc3390a95 0xcbc2a5432d865a 0xc9e193854a865f 0x152a071c0e30a95) (w 0xd542a5435386a6 0x346068854a86ab 0x152a067c0cf0a95 0x3942a540cb8196)))) (q (q (q (w 0x386070854a81cb 0x152a1cbc3970a95 0xe442a5438d871a 0xe4e1c9854a8723) (w 0x152a1c7c38f0a95 0xdfc1634395872a 0xcfe1bf833e858f 0xcea1b0c37f06c1)) (q (w 0xdfc251433b86fe 0xc615b803086ff 0x85a0bbc20502ed 0x84406f42178662) (w 0xade1fa82da81bf 0xb5a040c1370101 0x8ac11d42d78076 0x64622c81908477))) (q (q (w 0xeaa16dc2070765 0x8441dc43318422 0x31615080c48757 0xba21d9c2550b6d) (w 0x8840b142e988ae 0xce407183968773 0x187c181842e8793 0xafc21843cb8082)) (q (w 0x1fe199807e879b 0x112a1e7c1110e25 0xd121a4c3490696 0xb6c1b343438686) (w 0xd16097839885b7 0xe00080030239 0xaf215cc2b9072d 0xbe41da42bd80ce))))) (q (q (q (q (w 0x96e17f825a8697 0x18941ac83530549 0x15ea1acc26f0e96 0x3221a9c2cb06a6) (w 0x3441e540c98d0e 0xd121b3c36b01ca 0xfd41e6434585d6 0x96402383b88733)) (q (w 0xe2c1c14259877a 0xf41634383858a 0xee61628394876b 0xaf214ec2bf0539) (w 0x39402042bd85d6 0x68c21640d181a2 0x1a2c0728176877b 0xc3c1b282e88797))) (q (q (w 0x46c08380d885d3 0x46e1b7834a81b3 0xa9e1d882a7084d 0x102187c35d0549) (w 0x83c1e7434b81b6 0x34c0388040879b 0x5f40ab43cf80ce 0xa441df8045015a)) (q (w 0x61a022c24f05da 0x44434340ad86d6 0x61e1b5838282af 0xa3a127c3f30bcd) (w 0xdac1e542918656 0xbb41b5826085db 0x99a176c205036e 0x131a1c1c36b01c6)))) (q (q (q (w 0xf2e2df84cf0416 0x18220d2c1a50649 0xafc1cb43d18422 0x8d21edc33307af) (w 0x7ec198423587e6 0x52c0f7808a83f7 0x6dc1e8868b0042 0x1c6a198c0850412)) (q (w 0x1a2c12f43d186c6 0xeac0a583dd8042 0x23a12ec20904ba 0xc9410480df0c4e) (w 0xcc412e80df8256 0x5dc0d283aa84bb 0xfc428e417784ba 0x8434581f2834b))) (q (q (w 0x4fe0bb8209027e 0x8242f083250115 0xcc635c850084bb 0xeae0bb85590216) (w 0xcc21f1c4b70669 0x9b41d5800501fa 0x15640bb81410412 0x7c4042825e8663)) (q (w 0xcc421d825d0066 0xce0bb81470412 0x1452042c06704b9 0x40407f80338066) (w 0x44c01941f182ee 0x2140f88005021e 0x24a019c1770aa6 0x14120f8c0e3066a)))))) (q (q (q (q (q (w 0xba4198c5690d72 0x44c08582830b76 0x14321d5c1fb02ee 0x42c1d5857700c2) (w 0x7ec0bb811304a2 0x146417485208217 0x43c12881f10216 0x16ec01981770412)) (q (w 0x7ea085c1fb0506 0x43e10481f105d2 0x146407e81010661 0x5dc08780050b02) (w 0x7ec14185bb0066 0x1482087c10b010a 0x944286857700c2 0x5dc07e810101fe))) (q (q (w 0x42c087800503f6 0xbb2030c033010a 0x157c042c56505d2 0x73c03386570c16) (w 0x21207ec1fb0412 0x3ac055855f04a2 0x5040fd8209000a 0x61c24b408582ee)) (q (w 0x38c1c180930d16 0x1bc2b2855f05d2 0x214006825d04a2 0x824019806101fa) (w 0x5dc0a0814703f6 0x7bc12f400d87ea 0x97403585d302a6 0xce2e583250412)))) (q (q (q (w 0xca030c0250675 0x1841c1400d801a 0xa6c020828501be 0x19c035806f03de) (w 0x4ac094813d04ba 0xb4c0bb81fb0412 0xcec1764033801a 0xcc00682d3056e)) (q (w 0x82406a8092801b 0x1bc12e400d801a 0x20c1ee400d801a 0x340a28209027e) (w 0x1a1c0ae400d82ee 0x3c405b817f035a 0x8240e681290202 0x82403781ec8067))) (q (q (w 0xb4409583ce80c3 0x20e0e782090156 0x21604180ef0009 0x179410f8081010e) (w 0x2ae104846d00de 0x34111808509f9 0x824236806f0bca 0x2ac00685110156)) (q (w 0xb441e74085829e 0xea429f40ab8412 0x54c079811307a6 0x4ac0cc81830296) (w 0x6c030803d007e 0x186006806f0412 0x1432b812b0155 0x11b403785e500c2))))) (q (q (q (q (w 0x8ca030c5490412 0x4ac23681430bca 0x1524037820903e6 0x18404281928157) (w 0x1400d80ab045e 0x11b4104806f0bca 0x216069868880c3 0x1482030c0610a91)) (q (w 0x182055c5170052 0x1482030c5490106 0x8bc03080ab07c6 0x82404282090056) (w 0xac06380868057 0x1482015c2090036 0x119c03080838c02 0x94a042c2090bca))) (q (q (w 0x119c05585c3016a 0x21400281cf04da 0x884015800d0412 0xac12680828057) (w 0x9c19d402b80c2 0x8240dc808f0116 0x4ac042c06105ce 0xb3403840878056)) (q (w 0x34c0f68041000a 0x4a404380718412 0x212015c02b0256 0x17740f9812b00e2) (w 0x2e2015c2090056 0x1ac02f82e70c86 0x20c030830d0056 0x554002402b80c2)))) (q (q (q (w 0xce10481a70066 0x73408086eb0369 0x9b400281a50412 0x82429084670746) (w 0x4a40b3800480e3 0x1c6104852100e2 0x20e01383390539 0x21628b80b10051)) (q (w 0x21419a80d7011d 0x82409b81a50106 0xa4c14283a30056 0x1c6038806105ce) (w 0x19c03581a50065 0x22a038c3a300e2 0x694019806b019e 0x41d1802b0412))) (q (q (w 0x24a019c0710036 0xac19a820901ae 0x27c150809c80d7 0x23c172826b04f6) (w 0xcd410480d706b6 0xac019801b004e 0xac1e3401b80d6 0x1ec00d801d0a42)) (q (w 0x124c1ba875480d7 0x6d434484430922 0x7429084670056 0x1ae035807b0036) (w 0x145418386770115 0x117402b800f004a 0x2e40d382c5050a 0x18428b82e70412))))))) (q (q (q (q (q (q (w 0x1ec00d801d0a42 0x384010803b0066 0x180a007c02b00d6 0xb0c16b401b864e) (w 0xc141b28188803b 0x961ce824e8043 0x49a015c0070869 0xce1df83c102fa)) (q (w 0xdac06e835b07b5 0x14602882608077 0xa2035c363071d 0x4413d40718442) (w 0xea2008c2e30d8a 0xccc1a9408387be 0xb2419381fc810b 0xce40718092810f))) (q (q (w 0xb94164833e813b 0x40401240ab85c6 0x23c38e8090804b 0x15602a82c68123) (w 0x12d2058c0cb0695 0x660198019094e 0x56c0ac81850565 0x2d60d884fe8067)) (q (w 0x1aa05bc61109fd 0x1dc057406b817a 0x1de1a282eb025e 0x13fa057c10d09fd) (w 0xac415240b98b3a 0x2f6386862b0596 0xf22063c10509fd 0xd041ca40cf857e)))) (q (q (q (w 0xafc19c8367019e 0x3e007850e81a7 0x58a06fc40909fd 0x45c27f40eb832e) (w 0x3c60d984fe81df 0xa9a028c05103ed 0x5cc0cd40fd880e 0x8c4110825881ff)) (q (w 0x73c2254101838a 0xe40ce41058e7a 0x83405684fe8073 0x11540f286e0815b) (w 0xfc066806c8217 0x6b427f403f8422 0x43608c84fe819b 0x13fa087c11509fd))) (q (q (w 0x101427f41158816 0x4660b884fe822f 0x13fa01ac03509fd 0x58408e40e981d2) (w 0x49e0d584fe823b 0x13fa094c1a109fd 0x17d427f402f805e 0x4be0d184fe8257)) (q (w 0x13fa09ec1af09fd 0x142c27f413f8b4e 0x50e32e84fe8283 0x1ba20a2c36909fd) (w 0x57c27f414782c2 0x53e15a84fe8297 0x13fa0a9c19f09fd 0x5840c64155842a))))) (q (q (q (q (w 0x47e0b0811e82b3 0x13fa0adc31d09fd 0xde427f415d84f2 0x58e1d984fe82bf) (w 0xa0b3c30b09fd 0xdb427f400382c2 0x5ce1de84fe82e3 0x1cf2019c1610065)) (q (w 0x43c0024161821e 0x5840f0410f8396 0x12f417181618256 0x134c02e855282ef) (w 0xa14203831682fb 0x2141ac8625054a 0xafc1f7826f0316 0x3cc04140858666))) (q (q (w 0x60e08b811882ff 0xa920c2c3b50855 0xdac0674187822a 0x6260668398819f) (w 0x4fa0c5c0df0631 0xb3420f418d81a2 0x23a0c9c26f0426 0x46c2a841978d1a)) (q (w 0x23c14a808a8237 0x8c407587448333 0x19c04840eb838a 0x1c3439f82408123) (w 0x5f60be85368337 0xc0a0cec0e30b11 0x67e218842d05de 0xb74191835b0035)))) (q (q (q (w 0x21a0d0c07b0aaa 0x4ec155408788aa 0x9fc10b837b059e 0x3b41fe413b85d6) (w 0x6040c280e681db 0xb241a4805a8303 0x11840b0407380e6 0x11240b0418585be)) (q (w 0x15602a842682c3 0x15420d1c3710aa1 0xab42a841a5878e 0xe6c17f82b2834f) (w 0xa8c06241ab84fa 0x71c028816e818b 0x113c024405183fe 0x1d41b982fa8093))) (q (q (w 0xdbc2a8407588da 0xe7c173828082df 0x17340c941ad80c2 0xa601485468327) (w 0x55a038c0710a8d 0x9f412d415787e2 0x66e19b819a835f 0x242069c36b01a5)) (q (w 0x73c03940018002 0x11622e804480e7 0x1542048c1cd03e9 0x11942a841b188ce) (w 0x6d623785508367 0x15420dcc4710aa1 0x12742a841cd85f2 0x7be246855083db)))))) (q (q (q (q (q (w 0x15420f8c4130aa1 0x91c2a841f38832 0x7de1bb855083eb 0x15420fdc24d0aa1) (w 0x92c2a841fd8492 0x84e180855083ff 0x154210ac3c50aa1 0x12542a8421786ea)) (q (w 0x88e2488550843f 0xdf2118c48f0aa1 0x11f41bf423388fa 0x91e30b81a68483) (w 0x15a124c11702e5 0xd6c172424b805e 0x93e1ab85ce849b 0x28a128c3110515))) (q (q (w 0xbc051425384d6 0x7a616081e884b3 0x96e10880d504d1 0xa9212ec2fd0951) (w 0xcf2136c1b9036a 0x46c152427986b6 0xa0e0d2827f84da 0x24c045832f00f1)) (q (w 0xafc1b585bc80f3 0x7f4020409387ea 0x374134428583fe 0xdac10581b704d3) (w 0xb7418d84d28527 0x68c0d98230852b 0x6c40fd8222853b 0x14bc0c7853e83f7)))) (q (q (q (w 0x87c10b861e831f 0x5360a684d08543 0x10b41a0823303dd 0x612119c4af072a) (w 0x94c12642a786b6 0x86402380fe855b 0x1bbc12b80a50b52 0x11e0e18237043a)) (q (w 0x22c051804b05b1 0x12e1c28207039e 0x88a045c2a306c1 0x99a052c1a703da) (w 0xa0207fc1bb03da 0x144a0e1c2af053a 0x3ac29742198436 0x56412a870b031e))) (q (q (w 0x151c39481c704aa 0x7240e5800500ba 0x163408c40eb8432 0x9c413586d9019a) (w 0xa6c03d80050e52 0x95402e8547097a 0x86407581cb0392 0x784075c1bd0442)) (q (w 0xa1413680a4831f 0x4140a041bd839a 0x4161cd80c702e2 0x143a0a0c36b05b5) (w 0x1464265868b00c6 0xe4c1938335058a 0x8bc24183630722 0x199c2654223889e))))) (q (q (q (q (w 0x7140d183350a32 0xb142878393072e 0x8de117828503ea 0x11a12bc117030d) (w 0x11e29a854d047a 0x67e020812f033d 0x342133c0e50d01 0x4a613082630252)) (q (w 0x1460fa81b100a1 0x10bc39382c50379 0xd405141b1834e 0xccc129403586be) (w 0x5de153835b02ee 0x4962068125034d 0x10b2129c0dd04c9 0xe5a130c393095e))) (q (q (w 0x65c04e42338466 0x2204ec0e30672 0xcd41564009809e 0x7fc09e404f86b6) (w 0x8540d8419784c6 0x7a439381bc8363 0x162138c1ed0582 0x1661c8808d0346)) (q (w 0x10402c81f103f5 0x5bc162800b054a 0xe441cb827b042e 0x9ac04f81a50572) (w 0x9341ad84bf01ae 0x6941ed400b866a 0x8f4289400b8016 0x20c2a640598a9a)))) (q (q (q (w 0x28404a860c8107 0xc6c16a834f08e6 0x80c25c85250a8a 0x16404180f303c6) (w 0x92c020408381ae 0x4bc0b981f30046 0xe5c1ca84af042e 0x6940418339057e)) (q (w 0x1392011c53501ae 0x8c27440838e6a 0xd6c06b800a8047 0x1c2c01185470017) (w 0x67a011c54d0a6a 0x61c0b940118022 0x1040b781f30492 0xccc06580db071a))) (q (q (w 0xd6c0d283db057e 0x36c08780108083 0x4ac36c838b0196 0x614020817702c2) (w 0x174268401186b6 0x8640d280108083 0x8c29a80410a8e 0x8e2a6816b0023)) (q (w 0x8c273870b0021 0xce41eb40118a9a 0x6d40f8829c8047 0x23616082b280bb) (w 0x13a04fc1a702b5 0x1142a2404f81ae 0x62404f85490612 0x144c10e847707fe)))))))))) (q (q (q (q (w 0x45413f40458102 0x1141ea809f022e 0x6942a380410a8e 0x27e07083b8808b) (w 0x88406b86930721 0x1140d281a3065e 0x1042a680110a6a 0x14d2020c5350a8e)) (q (w 0x2c020854d0e16 0x52c0aa400b89a2 0x44022c5130083 0x2c075821b00f6) (w 0x14d42a6870b0a6a 0xb400480788017 0x9a404e8263023e 0x2606e820d03c6))) (q (q (w 0xb14008c2490549 0x9641aa835d024a 0x37410a81ff050a 0xb606e8215027e) (w 0x4fc06e82590509 0x85401684e30d0a 0x9a203cc00b01ba 0x1e401683cb032e)) (q (w 0x2c10a825501ba 0x27c0d18232805b 0x8540ff8285058a 0x3dc31d407981c6) (w 0xce414b8514813b 0x854004861f00f2 0x2740ff840103ca 0x25a03cc54d0016)))) (q (w 0x135c09181eb00ca 0xb1430f82610346 0x1e40e28227024a 0x8bc0ff82850086) (w 0x2c06e8455042a 0x87 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,65289373785582407280435347),(1,810740302977589293),(3,974901),(4,5192861417530127988428440085463085),(5,125357211500640),(6,106115154387097),(7,6641589058989466239028),(8,77380034087414434595323948),(10,257520848017082000808675057681),(12,292185285143085361321910534168),(13,120960709206112),(14,905316444572622988),(15,1044943977483362406),(16,69825498636373),(17,9445723868168969199712),(18,1031441426146468003),(20,116556755902524),(21,434226),(22,68914970391548962665758744),(23,9731940396),(24,1153052361860161737),(25,74357498213457430378758189),(26,117111746986028),(27,990908476992716841),(28,2361403943108284235792),(29,117111478820960),(31,7969961819876625735833),(32,7084364973704899395628),(33,4624862333507121307621788720898072),(34,7084351457957073289260),(35,125357211508789),(36,572014330435149860),(37,66498041346259911011623014),(38,7933059319583089246361),(39,1026937826451857504),(40,1153027619761332350),(41,69823350874138),(42,77380034168492422027870305),(44,15302295593),(46,1153050711652548704),(48,100616656592982),(49,69824827285529),(53,8117540284307367256097),(54,65289927187899670831825049),(56,14228119617),(57,74357276821027541151572115),(58,7969961829223414095968),(59,69217792399008294432063590),(62,7919296565),(63,8449568162992670687328),(64,99517144965164),(65,815243901798891560),(66,125908377215072),(67,7933059328375423500343),(69,1058467423098404961),(70,9076870065234717753446),(72,609136623815170811218147328102),(73,1071967225186164832),(76,7416487432919978786868),(82,9224480028478732746854),(83,116558433886297),(84,4686004472810744512543),(85,8117526769117149986913),(86,7121258451955639648300),(87,125905424130092),(88,11678261344),(89,14227873852),(90,12953460780),(91,1044961020786016300),(92,1044961022799421484),(93,828762947690086502),(94,8744810659159710802121),(95,954851092133806121),(96,4021719004379605180441),(98,1044961022799683789),(99,125905155678252),(100,8560320698775345209508),(102,11879653420),(103,990902431893364832),(104,106114550341728),(105,70125778116882415158607968),(107,10805780576),(108,125906430894245),(110,12953329760),(111,15906676780),(113,106113677860960),(114,106113677795424),(115,819750800968704165),(116,8707917141872414392364),(117,12013019161),(118,619041959436878880845826687143),(119,125906229436460),(120,1153052360249057324),(122,30240126902313),(124,1031424932129742981),(126,9445804950009323208909),(127,7121298997546895679614),(128,4362526760),(129,8449568162992671047782),(130,5071211538747540371501252926021676),(132,116558433812533),(133,55),(134,125905155432492),(135,815249949919035436),(140,1062946280089681964),(141,9445858986051112845408),(142,6641584561993418833965),(146,131400095686697),(147,106114751733804),(148,9445602264933326389292),(149,12148039724),(150,96218610196582),(151,11879563308),(152,100616522457190),(153,100617059360870),(154,8523358240),(157,8449577170192060063846),(158,106114751643692),(160,106115154255968),(161,125906229542956),(162,125905423613996),(163,105557210341421),(166,14228324417),(167,905323042246434860),(168,14227873857),(169,99517748781100),(170,7084369478954398187564),(171,129207985676457),(172,12885401645),(174,1031441426145919020),(175,125906228920364),(176,117112149811244),(177,869282694717415468),(178,1351733),(179,8707894634869057962028),(180,12282405033),(181,6778363945),(182,963840147165290584),(183,122610244370528),(184,8707894651364685422636),(185,9445804952206936621100),(186,827437),(187,8412674663848725970988),(188,125357210992685),(189,55529028624429),(190,954873085051469896),(191,11073789993),(192,39549320097733549837842482221934747745),(193,1058442680462311468),(194,990910679572979756),(197,125905088069676),(198,9445602264932655300652),(199,99516808699929),(200,572010484896292886),(201,1031441426146467993),(204,7896102781039343247510),(205,8560320691627378516121),(206,9445602257235738828896),(208,13422501913),(209,122609975935072),(210,17248010336),(211,16040050790),(212,69826371133527),(213,1108014716318695526),(214,8449509606301105332326),(215,1153050712592744550),(216,8560158541694794252384),(217,16577650814),(218,16846250110),(220,16846119038),(222,918840436520370278),(225,42540367076656659825509152104693678176),(230,16576921702),(234,328789163828871193),(235,14228652129),(236,905329640255856742),(243,116561655931021),(244,9445804932963335544934),(246,17248559230),(247,131406606360702),(249,16040452222),(250,106115691372670),(251,122610245099646),(252,6510313557),(254,106115691307134),(255,106115691176062),(265,131407411134566),(266,141300197212256),(267,122606217838688),(268,180),(269,53),(271,1153052361390276734),(273,42539758522650905754250469348389683252),(276,1062977070777671843),(280,9445859000902036996222),(281,5192831713317004968010873360859232),(282,8449599694788474773668),(283,42539758522650905754250469348322574388),(284,6778748973),(285,436884901003075609),(286,6778429481),(287,1062975420436652134),(288,141300130111585),(290,120960709206169),(291,1076429587422683172),(295,14698610901),(296,468422194901491720),(297,1153027620231053408),(299,15906586668),(300,120957017661484),(301,1153027619291472025),(302,9224480037823038382182),(304,77380034105428831225774176),(307,9445602261633785274464),(309,125357748953229),(310,16845996158),(312,8781555508725532311654),(316,8154438279359928402016),(318,15638241382),(321,1053954471447281760),(322,106115691053182),(323,12282388612),(324,7933059328928937877606),(326,64987621946024666032447634),(327,1031443076219551877),(328,8449577176790941769861),(329,106115020169312),(330,954873082366599253),(332,6789226074625289551974),(333,108312969625746),(335,15369789542),(336,77380033974814546494210144),(339,972894629647876140),(340,15772442726),(341,8707894635969509474406),(343,9076870068534930620518),(345,9076870068534930358374),(349,71335183677961896250147016),(350,6752323573779983917158),(351,14027399264),(352,15638012006),(354,14026940512),(364,7121267469050499432550),(373,16577388646),(374,106115154387040),(375,1049464070926041191),(376,128108473950310),(377,8449568162992671105126),(378,15637749862),(379,9224389968582357172326),(383,16040943718),(385,16040452198),(391,128657693294688),(394,1071984266945257574),(396,129757741351014),(404,8781695138458540515430),(406,119311441666144),(409,119311307448416),(410,119311307055200),(415,977398780306587745),(417,1108009768114151602),(419,4362510372),(420,1108009767845380251),(429,14832803936),(430,14832738400),(437,17248559200),(448,69217792367483099657945190),(451,122610379268192),(452,141302211256416),(457,9445732885816805687392),(458,9445732883617782431840),(464,1108014716520284262),(475,7416419876731041906841),(481,118761551593565),(486,1031423831812808851),(488,968382783817932895),(573,7248511021),(599,1941725),(604,884801),(610,5704687641),(721,15905554492),(726,32988905971753),(729,753709),(736,64382716314359581811826824),(737,959364587500781715),(745,106114751733918),(765,8560118009301034098824),(783,12953460894),(786,129208187396292),(793,8560320698775009304709),(818,292766964148150304),(819,391847256133091353),(821,753717),(822,753729),(833,6174449709),(834,1810485),(837,106115691372688),(839,131404458352758),(841,1810492),(842,9076798002144061104275),(852,9445602264933259804825),(856,7248552021),(859,10201243701),(860,6778429485),(861,4353854988144777551897),(876,864790645533081752),(877,7084364968206200012901),(879,12953510069),(880,1491062),(881,69823350808617),(882,6510256188),(892,48383410905113),(894,8523595841),(896,99517815996548),(900,182),(901,6778527789),(912,6510256173),(913,7248191533),(920,15905234989),(921,1941549),(922,12282405017),(925,100617461989529),(926,117112149655684),(944,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x85413281250541 0xb4005804301ba 0x240bd84e28087 0x8542a68043098e) (w 0x2601681e50016 0x1492016c1f50a49 0x8540168129040e 0x2d4129402d8016)) (q (w 0x85401684cd03ea 0x5ac016c0090016 0x7d435440438a9a 0x854071804309ca) (w 0x132a021c0090016 0x10c26686b900a2 0x2400582150a9a 0x12bc0514009805a))) (q (q (w 0x149409282c502e6 0x2c0728215005e 0xb600581ff050a 0x85410b813d04a5) (w 0x87c0f9818c8087 0x2c10a802d0086 0xb40fa8252805b 0x2c05a800b042a)) (q (w 0xb140788010805b 0x85c10a828503de 0x2d410a825302de 0xcb427740118016) (w 0x69c21882ef0cce 0xe4c1ca8261095e 0x139407282c5038a 0x85411781f5050a)))) (q (q (q (w 0x4412980438016 0x2c10a802d016a 0x5ac2a640118012 0xf540d8402d8022) (w 0xc4c35d406587a6 0x11541b181a309de 0x7fc30f804280f3 0xd3c23d40438016)) (q (w 0x34413284230726 0x1e4021821f03e6 0x1534200800b042a 0x187c03283a68087) (w 0x91c10f4065842e 0x14427180fb00ca 0xb402184e503ea 0x8542a680110802))) (q (q (w 0xa92004c0090016 0xd7402b81490306 0x460178259070e 0x8cc19e84af046d) (w 0xb14049842d02f6 0x174c10a80110a4a 0x5bc14280e503fe 0x82c0fa81a303de)) (q (w 0x153400580090422 0xa1410a800904ce 0x9e41c940118016 0x394162801d0466) (w 0x762e9819d005e 0x1741c984af01d1 0x854017801d058a 0x240ff85d303fa))))) (q (q (q (q (w 0x44005828501ca 0xe4c1a78238803b 0x8542a6801d058a 0x44005828501ca) (w 0x6dc10a82528023 0x2600480110016 0xd413d400b83ae 0xb8c0ee81530112)) (q (w 0x460c2833702c2 0x28c087808903c5 0xb8c19b826b0022 0x460958161030a) (w 0x153438582210d26 0x134402c85350016 0x3cc1d4400b89d2 0x15341ef821903c2))) (q (q (w 0x13a4005853501d6 0xf0c2fd829a8017 0x9c1fa83b70b82 0x1c03e401d866e) (w 0x8240098298804f 0x9c292828b0032 0x33409b8513000e 0x1e26880810642)) (q (w 0x4e040866b0a25 0x151429282090039 0x2042898013004e 0x5442688007019a) (w 0x12e41d28346800f 0x3e080800e8027 0x134409b80810026 0x2c004854d000e)))) (q (q (q (w 0x11400540078a6a 0x1c075821b00f6 0x1c2c0bc80078a6a 0x1532003c54d000e) (w 0x34294400982ea 0x110c16c400b89da 0x6602885248027 0xaca00ec12704b5)) (q (w 0x9e0e682a90426 0xb622581b3067d 0x86408581ed0031 0xbb42924007800e) (w 0xd604184c68033 0x10e03180870a75 0x7e2022c0710a69 0x113c03e405186a2))) (q (q (w 0x1a00cc019000e 0x18c28c4057810e 0xa4c287800700ae 0x6414984cb05da) (w 0x2400e40198076 0x144200cc01906d6 0x71c020401d826a 0x64004821b0a26)) (q (w 0x10e02185228077 0x3ac0204057800e 0x2401d821900ae 0x1bf201dc01909a2) (w 0x86200ec01d00d6 0x2401d8333054e 0x1442020c04f0077 0x240a78007008e)))))) (q (q (q (q (q (w 0x15c0a7800e80af 0xec02080090032 0x13a40038019008e 0x662a6823d001f) (w 0xee00480dd02ed 0x2d41b5822304c9 0x1c1ad80dd0076 0x14d400cc0190012)) (q (w 0xf7c09b86da8077 0x86400c800f0a9a 0x254029801c801f 0xec02780a1057e) (w 0x4406b8335000e 0x64004835b001e 0x4614984e8801f 0x4400cc00f0089))) (q (q (w 0x58c2894011800e 0x14d406e80090022 0x46003800f00e2 0x10b415f829505a9) (w 0x94c1178481081a 0xd3c25780b506d6 0x24227800f006e 0x46003801101ba)) (q (w 0x37400880ad0a25 0x37400481630012 0x4cc181808c8023 0x4400c401d85d6) (w 0x3e0078547000e 0x113c370401180a2 0x86201dc0070033 0x13a2020c03b0dbe)))) (q (q (q (w 0x5540b486d902fe 0x134410d80eb0a26 0x10429a854d0012 0x2439a803a8013) (w 0x134186816c8077 0x704292820900c2 0x8f401584e9037e 0x113c004803b0a26)) (q (w 0x3c003854d0a8e 0x2ec14640078022 0xcac144806f0002 0x322000c00d040e) (w 0x7a4073828103ee 0xabc118803d0376 0x7b40de826d0566 0x9f406281cd034e))) (q (q (w 0x1a004c007053e 0x3bc36c400f82be 0x8ec29a4011800e 0xa0416681028057) (w 0x9b415782f70896 0xa7c13e81a7018a 0x1a01dc007039a 0x514003403d82ba)) (q (w 0x1a409683808083 0xfc047806d0ba6 0x1c195821101aa 0x3140c082b2807f) (w 0x9f406f81a70316 0x11600381cd053e 0x4441e6870103bd 0xa7c1788633041e))))) (q (q (q (q (w 0xa440024047800e 0x11240e581c90502 0x69c01d819b055e 0x1c0e6829f04fa) (w 0x13617980068077 0x19c2e183490549 0x5c415582870742 0x3140ae80df0502)) (q (w 0x1c175829f04fa 0x2f2029c001009f 0x9bc11f83370c4a 0x1a02bc00704fa) (w 0x9bc003405981b2 0x186088800680bb 0x1a031c3f1000d 0x2e4003406581be))) (q (q (w 0x1a61dd800680cf 0x1a035c3b1000d 0xebc003406d84ee 0x1f613a800680f3) (w 0x1a040c3ad000d 0x41c003408384e6 0x2260898006810f 0x1a046c0b7000d)) (q (w 0xa3c003408f8ec2 0x25611480068127 0x1a04bc2bb000d 0xaac00340318062) (w 0x27e18c8006813b 0x1a050c27d000d 0x3e400340a3853e 0x1fe03f8006815b)))) (q (q (q (w 0x1a05bc235000d 0x6bc00340b982ae 0x2f606480068177 0x1a064c0fd000d) (w 0x9400340cb847e 0x1de03b8006804b 0x1a063c0c7000d 0x59c00340cd82e2)) (q (w 0x35e0a1800681a3 0x1a057c0af000d 0x64c00340d9821a 0x37e0c5800681b7) (w 0x1a070c1ad000d 0x6ac00340e38276 0x216042800681cb 0x1a062c0c5000d))) (q (q (w 0x8042744007820a 0x39c02c81da81cf 0xae268802b038e 0xcfc04d81f70699) (w 0x6e41ab824f000a 0x3b401340598e7a 0x1ac04781b50426 0x9e05780a304ae)) (q (w 0x694013826d0235 0x9e05180a1018a 0x15140d086f909d1 0x37a03fc07f00c2) (w 0x1cc0474027804e 0x31c17f829b00e7 0x31406f805500d6 0x15617580a30142))))))) (q (q (q (q (q (q (w 0x32c03580730501 0x144a035c2eb0146 0x31e38480738dbe 0xffc04f802b00fd) (w 0x31c29a822b08ee 0x13443848513001e 0x68437c402b8436 0x14c015407f8a8a)) (q (w 0xc04e40538032 0x32c1408003813e 0x74c0158001001a 0x6403980530e62) (w 0x19401e80548003 0x64120802b009e 0xe1c218400d8002 0xbec09782450712))) (q (q (w 0x19403782c900ea 0xcd417580a1009e 0x3600c800d0056 0x1409c81210579) (w 0x1cec1f080f3010e 0xd405681950a8a 0x144c29a804d008e 0xd60f2802b00f6)) (q (w 0x11e01580db01c1 0xa026c0570055 0xe391828107fe 0x11c0e9802b0656) (w 0x47409880e4809f 0xa1c1a180bd054a 0x1bc16482fb0126 0x31402382eb0056)))) (q (q (q (w 0xc029c0a10146 0x11c0e9804d009e 0x64000800d006a 0x10401e80448003) (w 0xe00080270002 0x36015803b0a25 0xfc14040278002 0x28400482af01b6)) (q (w 0x73401580a3034e 0x32c1e185a28013 0xd6015805d066e 0xff2004c0010011) (w 0x7dc05e82a500f2 0xcc0e8869505c2 0xcac16482f704ba 0xabc159826d0502))) (q (q (w 0x28c0d380a1018a 0x51c01a81cd0056 0x4004800d03a6 0x1ac00240038006) (w 0xabc13680cd000e 0x31403280df062a 0x73405181a70142 0x14a003c0030002)) (q (w 0xa02004c02b0656 0x284157800900ae 0x73401580a3034e 0xc003802703a6) (w 0x79c08c40018002 0x2ca003c08d0007 0xc0684009845a 0xe00080af024e))))) (q (q (q (q (w 0x10a2006c00103ad 0x7b402081b70e66 0x9e00c82f5034e 0x7b403280b50851) (w 0x1c84015c1a70142 0xaa019c0010a2e 0x9c01984ed01ea 0x9e02880190002)) (q (w 0x9c401881bb0379 0xaa01ac1a703da 0x14a428783510d06 0x9e00c8001004e) (w 0x7b40648733012d 0x405181a70142 0x9c00c8035001e 0x874014400f801a))) (q (q (w 0x70a013c5130a6a 0x73405181a7034a 0x694064826c8053 0xa601480a3034e) (w 0xafc05a80650861 0x2ec187403b86d6 0xdac06782bf01a6 0x1a3c214403d8582)) (q (w 0xdac05a806504ca 0xffc001403f8142 0x194003400388ea 0x1e00080a1016a) (w 0xafc01880bb0505 0x69c05081a50052 0xc600085468053 0xa2020c07109cd)))) (q (q (q (w 0x1a2007c00f0032 0x11fa00cc08301b2 0x7c206800507a2 0x28c28c80990652) (w 0xffc00c866b0582 0xd4435887210042 0x400782c10a8e 0x5401c4019889e)) (q (w 0x1c07981d50092 0x132c271851507c2 0x2a43908003029a 0x4053844f06a2) (w 0x1da001c6e5044a 0xc0184015840a 0x422001c00d0032 0x1a1401b40198002))) (q (q (w 0x7e000851709da 0xdc1a785b30075 0x764160800109c6 0x1314263403181ba) (w 0xc40008685006e 0x37400781d9003e 0x16cc01f401f8006 0x542718037069e)) (q (w 0xc606e844f0002 0xd3c01b801509d9 0x113c000822508f2 0x5414a8018802b) (w 0x37400f80310002 0x1442001c003001e 0x53400185470d6e 0xcc01440038002)))))) (q (q (q (q (q (w 0x4004802a802b 0x75c0018029002a 0xe00180290002 0x145c07180210a31) (w 0xf4001800f0002 0x17c0cc40098006 0x6a420682af0322 0x4051855f061a)) (q (w 0x354007820705d6 0x56160800f01c6 0x541a8868302c5 0x56004800301aa) (w 0x3541b586850045 0xd40018009002a 0x12c04580e88013 0x73c168805b0136))) (q (q (w 0x1a2c1218005005e 0x2d4003825f01b2 0x24428c806f044e 0x81c17580a10042) (w 0xffc000851701aa 0x3c1a886b108f2 0x2400085170006 0xc0078141089e)) (q (w 0x1e0b28006800b 0x79400085ad0015 0x8b4372822d001e 0x140048003000e) (w 0x16001800f0282 0xbac05280ff0025 0x35400281f5040e 0x9a001c00f0006)))) (q (q (q (w 0xa2002c0030002 0x14000800303ae 0xc36f800c8007 0x405f4005801e) (w 0x19c00e80b102b2 0x5a400080410146 0x5f2003c2c10dbe 0x5a402080070df2)) (q (w 0x151c268831f000a 0xc00780010dbe 0x600780030e6a 0x600080050051) (w 0x2dc17180890e79 0x11e2001c02500ba 0x1342002c4750182 0x1b7c384400780fe))) (q (q (w 0x53429a40098432 0x3600485348017 0x13a2007c06103c1 0x3ac00780110476) (w 0x242688219001a 0x240b480428027 0x4c042821909a2 0x460088218802b)) (q (w 0x14ea00cc009002a 0x141a7801b04a2 0x5427380170032 0x4c042853707b2) (w 0x6004800109a2 0x864030818f09a1 0x2400880058002 0x4437184e88023))))) (q (q (q (w 0x240058001000a 0x1b402c808e8003 0x16000809500d2 0x3406b80eb09a1) (w 0xc27440098432 0xb2c016824e8007 0x2e400282a50102 0x9b410c806100c6)) (q (w 0x2ac274800100fa 0x1994336834f0006 0x3ac06180090456 0x862000c4d1001a) (w 0xe00680eb001e 0x214001800709d1 0x340a684d10002 0x10c87090e6a))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h14 h28 h29 h33 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
  have u126 := (R u62 Z3158 62)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1422,(R u62 Z2771 62),(R u65 Z21 65)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z572 u28 28) u140 140)⟩,⟨Z894,Z2222,Z4005,Z894⟩,⟨(R u71 Z1161 71),Z2439,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z184,(R u62 (R u29 Z1504 29) 62),(R u120 Z2892 120),Z184⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R u101 Z1891 101),(R u120 Z3310 120),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨Z917,(R u60 Z2240 60),Z4033,Z917⟩,⟨Z1210,(R u121 Z2529 121),Z1210,Z1210⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u29 Z1566 29),(R u121 Z2940 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z776,Z2055,Z3823,Z776⟩,⟨Z1000,(R u101 Z2304 101),Z4074,Z1000⟩,⟨(R u57 Z1239 57),(R (R (R Z2618 u35 35) u49 49) u179 179),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z499,(R Z1654 u94 94),(R u57 Z3015 57),Z499⟩,⟨Z802,(R (R Z2167 u74 74) u122 122),Z3980,Z802⟩,⟨Z1076,(R Z2376 u126 126),Z4133,Z1076⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R u60 Z2667 60),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1428,(R u120 Z2792 120),(R u65 Z64 65)⟩,⟨Z591,(R (R (R Z1839 u34 34) u35 35) u164 164),Z3252,Z591⟩,⟨Z901,(R u60 Z2226 60),Z4011,Z901⟩,⟨(R u71 Z1171 71),Z2464,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R Z188 u67 67),(R u62 Z1513 62),(R u120 Z2907 120),(R Z188 u67 67)⟩,⟨(R u7 Z713 7),(R u101 Z1934 101),Z3382,(R u7 Z713 7)⟩,⟨Z945,Z2251,Z4041,Z945⟩,⟨(R u120 Z1217 120),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 Z344 7),Z1588,(R u121 Z2944 121),(R u7 Z344 7)⟩,⟨(R u78 Z787 78),(R u121 Z2093 121),Z3941,(R u78 Z787 78)⟩,⟨Z1010,(R u101 Z2320 101),(R u33 Z4087 33),Z1010⟩,⟨(R u121 Z1270 121),Z2642,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z523,(R Z1658 u94 94),(R u121 Z3039 121),Z523⟩,⟨(R u65 Z843 65),(R (R (R Z2191 u35 35) u41 41) u171 171),(R u33 Z3985 33),(R u65 Z843 65)⟩,⟨Z1114,Z2401,Z4141,Z1114⟩,⟨(R (R Z1363 u28 28) u155 155),(R u120 Z2679 120),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1437,(R u120 Z2833 120),(R u65 Z71 65)⟩,⟨(R Z596 u74 74),Z1845,Z3259,(R Z596 u74 74)⟩,⟨Z905,Z2232,Z4019,Z905⟩,⟨Z1182,Z2484,Z1182,Z1182⟩⟩,⟨⟨(R u78 Z288 78),(R u29 Z1554 29),(R u120 Z2911 120),(R u78 Z288 78)⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),Z3446,(R u71 Z739 71)⟩,⟨Z958,Z2258,Z4045,Z958⟩,⟨(R u120 Z1223 120),(R Z2588 u122 122),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1600 u93 93),(R u60 (R u57 Z3001 57) 60),(R u71 Z368 71)⟩,⟨Z794,(R u121 Z2106 121),(R u33 Z3946 33),Z794⟩,⟨Z1020,(R u62 Z2341 62),(R u33 Z4101 33),Z1020⟩,⟨(R Z1282 u93 93),Z2646,(R Z1282 u93 93),(R Z1282 u93 93)⟩⟩,⟨⟨Z531,Z1753,(R u121 Z3143 121),Z531⟩,⟨Z859,Z2201,Z3992,Z859⟩,⟨(R Z1128 u94 94),Z2414,Z4148,(R Z1128 u94 94)⟩,⟨Z1386,(R u120 Z2686 120),Z1386,Z1386⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R (R u29 Z1469 29) u61 61) u157 157),(R u120 Z2841 120),(R (R Z162 u2 2) u3 3)⟩,⟨(R u78 Z626 78),Z1867,Z3263,(R u78 Z626 78)⟩,⟨Z909,Z2236,Z4026,Z909⟩,⟨Z1199,(R u121 Z2516 121),Z1199,Z1199⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1560,(R u121 Z2936 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z748 71),(R u120 Z2051 120),Z3545,(R u71 Z748 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2267,Z4070,(R (R Z992 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),(R Z2592 u122 122),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z3011 57),(R u65 Z424 65)⟩,⟨(R u78 Z798 78),(R (R (R Z2143 u34 34) u58 58) u170 170),Z3953,(R u78 Z798 78)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2366,Z4108,(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2655 60),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z545 u67 67),(R Z1760 u97 97),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R Z545 u67 67)⟩,⟨Z879,Z2218,Z3999,Z879⟩,⟨(R u7 Z1139 7),Z2427,Z4161,(R u7 Z1139 7)⟩,⟨Z1391,(R u101 Z2729 101),Z1391,Z1391⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1423,(R u120 Z2780 120),(R u65 Z31 65)⟩,⟨Z577,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z3234 u61 61) u64 64) u191 191),Z577⟩,⟨Z895,Z2223,Z4008,Z895⟩,⟨(R u71 Z1163 71),(R (R Z2458 u64 64) u176 176),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z185,(R u29 Z1505 29),(R u120 Z2895 120),Z185⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R u101 Z1892 101),(R (R Z3313 u124 124) u126 126),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z922,(R u60 Z2242 60),Z4035,Z922⟩,⟨(R u120 Z1212 120),Z2541,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z334,Z1584,(R u121 Z2941 121),Z334⟩,⟨Z777,(R u120 Z2056 120),Z3824,Z777⟩,⟨Z1005,(R u101 Z2313 101),Z4078,Z1005⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z2619 u35 35) u179 179),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z503,(R Z1655 u94 94),(R u121 Z3036 121),Z503⟩,⟨Z803,(R (R Z2168 u74 74) u122 122),Z3981,Z803⟩,⟨Z1080,Z2382,Z4135,Z1080⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R u120 Z2674 120),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1431,(R u120 Z2795 120),(R u65 Z65 65)⟩,⟨(R Z593 u74 74),(R (R (R Z1842 u34 34) u35 35) u164 164),Z3253,(R Z593 u74 74)⟩,⟨Z902,Z2227,Z4012,Z902⟩,⟨(R u71 Z1172 71),Z2479,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z189 u67 67),(R u62 Z1515 62),(R u120 Z2908 120),(R Z189 u67 67)⟩,⟨(R u7 Z714 7),(R u101 Z1936 101),Z3386,(R u7 Z714 7)⟩,⟨Z948,Z2253,Z4042,Z948⟩,⟨Z1219,(R (R (R Z2567 u34 34) u58 58) u178 178),Z1219,Z1219⟩⟩,⟨⟨(R u71 Z361 71),Z1589,(R (R u121 Z2945 121) u122 122),(R u71 Z361 71)⟩,⟨(R u78 Z788 78),(R u121 Z2096 121),Z3942,(R u78 Z788 78)⟩,⟨Z1017,(R u101 Z2322 101),(R u33 Z4089 33),Z1017⟩,⟨(R u121 Z1271 121),Z2643,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z525,Z1750,(R u121 Z3040 121),Z525⟩,⟨(R u65 Z845 65),(R (R Z2193 u41 41) u171 171),Z3987,(R u65 Z845 65)⟩,⟨(R Z1124 u94 94),(R (R Z2404 u39 39) u45 45),Z4142,(R Z1124 u94 94)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u120 Z2680 120),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z141,(R Z1444 u124 124),(R u120 Z2834 120),Z141⟩,⟨(R Z598 u74 74),Z1846,Z3260,(R Z598 u74 74)⟩,⟨Z906,(R u60 Z2233 60),(R u33 Z4020 33),Z906⟩,⟨Z1187,Z2485,Z1187,Z1187⟩⟩,⟨⟨(R u78 Z291 78),(R u29 Z1555 29),(R u57 Z2922 57),(R u78 Z291 78)⟩,⟨(R u71 Z742 71),Z2011,Z3469,(R u71 Z742 71)⟩,⟨Z961,Z2260,Z4049,Z961⟩,⟨(R u120 Z1224 120),(R Z2589 u122 122),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1603 u93 93),(R u60 (R u57 Z3002 57) 60),(R u71 Z369 71)⟩,⟨(R u78 Z795 78),Z2117,Z3948,(R u78 Z795 78)⟩,⟨Z1021,Z2356,Z4105,Z1021⟩,⟨Z1288,Z2647,Z1288,Z1288⟩⟩,⟨⟨Z535,Z1754,(R u62 Z3178 62),Z535⟩,⟨Z864,Z2205,Z3993,Z864⟩,⟨(R u7 Z1132 7),Z2415,Z4152,(R u7 Z1132 7)⟩,⟨Z1388,Z2689,Z1388,Z1388⟩⟩⟩,⟨⟨⟨Z181,(R (R (R u29 Z1470 29) u61 61) u157 157),Z2843,Z181⟩,⟨(R u78 Z632 78),Z1868,(R u120 Z3298 120),(R u78 Z632 78)⟩,⟨Z910,(R u60 Z2237 60),Z4027,Z910⟩,⟨(R Z1205 u56 56),(R u121 Z2519 121),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z1562,(R u121 Z2937 121),(R u71 Z320 71)⟩,⟨(R u71 Z751 71),Z2052,Z3550,(R u71 Z751 71)⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2270 u124 124),Z4071,(R (R Z996 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),(R Z2593 u122 122),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3012 57),(R Z436 u74 74)⟩,⟨(R u78 Z799 78),Z2145,Z3954,(R u78 Z799 78)⟩,⟨(R Z1072 u69 69),(R u78 Z2368 78),Z4109,(R Z1072 u69 69)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u60 Z2656 60),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨Z546,(R Z1761 u97 97),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),Z546⟩,⟨Z882,Z2219,Z4000,Z882⟩,⟨(R u7 Z1146 7),(R Z2432 u103 103),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1392,(R u101 Z2742 101),Z1392,Z1392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1425,(R u120 Z2783 120),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z579,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3247,Z579⟩,⟨Z897,Z2224,Z4009,Z897⟩,⟨(R u71 Z1167 71),(R (R Z2461 u64 64) u176 176),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z186,(R u62 (R u29 Z1507 29) 62),(R u120 Z2903 120),Z186⟩,⟨(R u7 Z707 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3328,(R u7 Z707 7)⟩,⟨Z926,(R u60 Z2243 60),(R u33 Z4036 33),Z926⟩,⟨Z1213,Z2554,Z1213,Z1213⟩⟩,⟨⟨(R u7 Z341 7),Z1585,(R u121 Z2942 121),(R u7 Z341 7)⟩,⟨(R Z780 u14 14),(R u120 Z2057 120),Z3866,(R Z780 u14 14)⟩,⟨Z1008,(R u101 Z2316 101),(R u33 Z4079 33),Z1008⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2627,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨Z512,(R Z1656 u94 94),(R u121 Z3037 121),Z512⟩,⟨Z804,(R (R Z2169 u74 74) u122 122),Z3982,Z804⟩,⟨Z1091,Z2388,Z4139,Z1091⟩,⟨Z1341,Z2676,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1432,Z2806,(R u65 Z67 65)⟩,⟨(R Z594 u74 74),(R (R Z1843 u35 35) u164 164),Z3257,(R Z594 u74 74)⟩,⟨Z903,(R u60 Z2229 60),Z4016,Z903⟩,⟨(R u71 Z1174 71),Z2482,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R Z190 u67 67),(R u62 Z1518 62),(R u120 Z2909 120),(R Z190 u67 67)⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),Z3388,(R u7 Z723 7)⟩,⟨Z950,Z2254,Z4043,Z950⟩,⟨(R u120 Z1221 120),Z2573,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u71 Z365 71),Z1597,Z2999,(R u71 Z365 71)⟩,⟨Z790,(R u121 Z2100 121),Z3943,Z790⟩,⟨Z1018,Z2325,(R u33 Z4091 33),Z1018⟩,⟨(R u121 Z1276 121),Z2644,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z526,Z1751,(R u121 Z3041 121),Z526⟩,⟨(R u65 Z849 65),(R (R (R Z2194 u35 35) u41 41) u171 171),Z3990,(R u65 Z849 65)⟩,⟨Z1125,Z2409,Z4146,Z1125⟩,⟨(R (R Z1366 u28 28) u155 155),Z2683,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z158,(R Z1445 u124 124),(R u120 Z2837 120),Z158⟩,⟨Z599,Z1853,Z3261,Z599⟩,⟨Z907,Z2234,Z4022,Z907⟩,⟨Z1193,Z2486,Z1193,Z1193⟩⟩,⟨⟨(R u78 Z293 78),(R u29 Z1556 29),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u61 61) u185 185),(R u78 Z293 78)⟩,⟨(R u71 Z745 71),Z2048,Z3505,(R u71 Z745 71)⟩,⟨(R Z964 u67 67),Z2262,(R u33 Z4065 33),(R Z964 u67 67)⟩,⟨Z1225,Z2590,Z1225,Z1225⟩⟩,⟨⟨(R u71 Z370 71),Z1606,(R u60 (R u57 Z3003 57) 60),(R u71 Z370 71)⟩,⟨(R u78 Z796 78),(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),Z3951,(R u78 Z796 78)⟩,⟨Z1022,(R u78 Z2359 78),Z4106,Z1022⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2649 60),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z538,Z1755,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z538⟩,⟨Z875,Z2214,Z3994,Z875⟩,⟨(R u7 Z1135 7),Z2418,Z4153,(R u7 Z1135 7)⟩,⟨Z1389,(R u120 Z2692 120),Z1389,Z1389⟩⟩⟩,⟨⟨⟨Z182,(R u29 Z1501 29),Z2850,Z182⟩,⟨(R (R Z651 u69 69) u93 93),Z1869,(R u120 Z3299 120),(R (R Z651 u69 69) u93 93)⟩,⟨Z911,Z2238,Z4028,Z911⟩,⟨(R Z1206 u56 56),(R u121 Z2523 121),(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R u29 Z1564 29),(R u121 Z2938 121),(R u71 Z321 71)⟩,⟨Z758,(R u120 Z2053 120),Z3756,Z758⟩,⟨Z997,(R Z2273 u124 124),Z4072,Z997⟩,⟨Z1229,Z2594,Z1229,Z1229⟩⟩,⟨⟨Z456,Z1641,(R u57 Z3013 57),Z456⟩,⟨(R u78 Z800 78),(R Z2164 u122 122),Z3955,(R u78 Z800 78)⟩,⟨(R (R Z1073 u69 69) u93 93),(R u78 Z2370 78),Z4113,(R (R Z1073 u69 69) u93 93)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R u60 Z2661 60),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩⟩,⟨⟨Z547,(R Z1763 u97 97),Z3211,Z547⟩,⟨Z891,Z2220,Z4002,Z891⟩,⟨(R u7 Z1148 7),(R Z2434 u103 103),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1393,Z2748,Z1393,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z1426,(R u120 Z2791 120),(R u65 Z62 65)⟩,⟨Z581,Z1818,Z3251,Z581⟩,⟨Z899,Z2225,Z4010,Z899⟩,⟨(R u71 Z1169 71),Z2463,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z187,(R u62 (R u29 Z1509 29) 62),(R u120 Z2906 120),Z187⟩,⟨(R u7 Z710 7),(R u101 Z1932 101),Z3357,(R u7 Z710 7)⟩,⟨(R (R Z938 u3 3) u17 17),Z2250,Z4038,(R (R Z938 u3 3) u17 17)⟩,⟨(R u120 Z1215 120),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u7 Z342 7),Z1586,(R u121 Z2943 121),(R u7 Z342 7)⟩,⟨(R u78 Z785 78),(R Z2059 u103 103),Z3940,(R u78 Z785 78)⟩,⟨Z1009,(R u101 Z2317 101),(R u33 Z4085 33),Z1009⟩,⟨(R u121 Z1265 121),Z2641,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z522,Z1657,(R u121 Z3038 121),Z522⟩,⟨(R u65 Z840 65),Z2170,Z3984,(R u65 Z840 65)⟩,⟨Z1094,Z2392,Z4140,Z1094⟩,⟨(R (R Z1362 u28 28) u155 155),Z2677,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1434,(R (R (R Z2830 u39 39) u53 53) u56 56),(R u65 Z68 65)⟩,⟨(R Z595 u74 74),(R (R Z1844 u34 34) u164 164),Z3258,(R Z595 u74 74)⟩,⟨Z904,(R u60 Z2231 60),Z4017,Z904⟩,⟨(R u71 Z1175 71),Z2483,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u78 Z287 78),Z1553,(R u120 Z2910 120),(R u78 Z287 78)⟩,⟨(R u71 Z736 71),(R u101 Z1938 101),Z3390,(R u71 Z736 71)⟩,⟨Z952,Z2256,Z4044,Z952⟩,⟨Z1222,Z2586,Z1222,Z1222⟩⟩,⟨⟨(R u71 Z366 71),Z1598,(R u60 (R u57 Z3000 57) 60),(R u71 Z366 71)⟩,⟨Z791,(R u121 Z2102 121),Z3945,Z791⟩,⟨Z1019,Z2329,(R u33 Z4093 33),Z1019⟩,⟨(R u121 Z1277 121),Z2645,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z529,Z1752,(R u121 Z3142 121),Z529⟩,⟨(R u65 Z851 65),(R (R Z2195 u35 35) u171 171),Z3991,(R u65 Z851 65)⟩,⟨(R Z1126 u94 94),Z2411,Z4147,(R Z1126 u94 94)⟩,⟨Z1384,(R u120 Z2685 120),Z1384,Z1384⟩⟩⟩,⟨⟨⟨Z161,(R Z1446 u124 124),(R u120 Z2839 120),Z161⟩,⟨(R (R (R (R Z621 u5 5) u9 9) u14 14) u45 45),Z1865,Z3262,(R (R (R (R Z621 u5 5) u9 9) u14 14) u45 45)⟩,⟨Z908,(R u60 Z2235 60),Z4025,Z908⟩,⟨Z1196,Z2487,Z1196,Z1196⟩⟩,⟨⟨(R Z296 u69 69),(R u29 Z1557 29),(R u121 Z2935 121),(R Z296 u69 69)⟩,⟨(R u71 Z746 71),(R u120 Z2049 120),Z3522,(R u71 Z746 71)⟩,⟨Z970,Z2264,Z4067,Z970⟩,⟨(R u120 Z1226 120),(R Z2591 u122 122),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z386,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3010 57),Z386⟩,⟨(R u78 Z797 78),(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),Z3952,(R u78 Z797 78)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u53 53),(R u78 Z2362 78),Z4107,(R (R (R Z1046 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2650,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z541 u67 67),Z1758,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R Z541 u67 67)⟩,⟨Z877,Z2217,Z3998,Z877⟩,⟨(R u7 Z1137 7),Z2420,Z4157,(R u7 Z1137 7)⟩,⟨Z1390,(R Z2697 u124 124),Z1390,Z1390⟩⟩⟩,⟨⟨⟨Z183,(R u29 Z1502 29),(R Z2858 u103 103),Z183⟩,⟨(R u78 (R Z700 u74 74) 78),Z1870,Z3300,(R u78 (R Z700 u74 74) 78)⟩,⟨Z913,(R u60 Z2239 60),Z4029,Z913⟩,⟨Z1209,(R u121 Z2525 121),Z1209,Z1209⟩⟩,⟨⟨(R u71 Z330 71),(R u29 Z1565 29),(R u121 Z2939 121),(R u71 Z330 71)⟩,⟨Z764,(R u120 Z2054 120),Z3757,Z764⟩,⟨Z999,(R Z2274 u124 124),Z4073,Z999⟩,⟨Z1235,(R (R (R Z2615 u35 35) u49 49) u179 179),Z1235,Z1235⟩⟩,⟨⟨Z493,(R Z1653 u94 94),(R u57 Z3014 57),Z493⟩,⟨Z801,(R (R Z2166 u74 74) u122 122),Z3959,Z801⟩,⟨(R (R Z1075 u69 69) u93 93),(R u78 Z2373 78),Z4132,(R (R Z1075 u69 69) u93 93)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u60 Z2662 60),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z557,Z1799,(R (R (R Z3232 u61 61) u64 64) u191 191),Z557⟩,⟨Z892,Z2221,(R u33 Z4003 33),Z892⟩,⟨(R u71 Z1158 71),Z2435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1421,Z2753,Z1421,Z1421⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
