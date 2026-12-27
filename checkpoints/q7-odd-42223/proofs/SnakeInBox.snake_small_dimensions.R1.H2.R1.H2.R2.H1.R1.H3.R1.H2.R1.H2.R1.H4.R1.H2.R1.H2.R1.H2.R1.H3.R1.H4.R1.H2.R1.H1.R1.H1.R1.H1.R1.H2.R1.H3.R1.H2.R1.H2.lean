import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2364930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 123709890977949) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15100813471) (lf 130307497500845) (lf 15100813471) (lf 15100813471)) (node (lf 1482805) (lf 3391829) (lf 1482805) (lf 1482805)) (node (lf 14295801989) (lf 125356405981236) (lf 14295801989) (lf 14295801989))) (node (node (lf 1122437) (lf 12986944728738600517664) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 2056437) (lf 99517413499043) (lf 99517413499043)) (node (lf 9224227824150620029098) (lf 12080701492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794243) (lf 13087801408) (lf 1794243) (lf 1794243))) (node (node (lf 10537312403) (lf 1603338648727093284) (lf 10537312403) (lf 10537312403)) (node (lf 130303739076749) (lf 16846119099) (lf 130303739076749) (lf 130303739076749)) (node (lf 103916399599773) (lf 125354795368476) (lf 103916399599773) (lf 103916399599773)) (node (lf 1712273) (lf 2080975) (lf 1712273) (lf 1712273))) (node (node (lf 102814874558611) (lf 1908965) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783085) (lf 17248821441) (lf 106114751783085) (lf 106114751783085)) (node (lf 9371810785588483047582) (lf 11275305000) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122060220809414) (lf 2080892) (lf 122060220809414) (lf 122060220809414)))) (node (node (node (lf 1597587) (lf 121510330736797) (lf 1597587) (lf 1597587)) (node (lf 15100813469) (lf 17114718439) (lf 15100813469) (lf 15100813469)) (node (lf 9002857884217955877012) (lf 3457381) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15503909063) (lf 1597622) (lf 15503909063) (lf 15503909063))) (node (node (lf 95118293049477) (lf 1153045214564942032) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526037914533249156) (lf 2056403) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 1695879) (lf 1548349) (lf 1548349)) (node (lf 15906513101) (lf 123158187999296) (lf 15906513101) (lf 15906513101))) (node (node (lf 14295408773) (lf 9003074085041038983332) (lf 14295408773) (lf 14295408773)) (node (lf 8707709976289488486540) (lf 1711436585126035516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115691405487) (lf 98967321215016) (lf 106115691405487) (lf 106115691405487)) (node (lf 14295916691) (lf 17047388244) (lf 14295916691) (lf 14295916691))) (node (node (lf 121506572230797) (lf 15906726059) (lf 121506572230797) (lf 121506572230797)) (node (lf 97318390276241) (lf 3514795) (lf 97318390276241) (lf 97318390276241)) (node (lf 1441187619047702560) (lf 105564659515436) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 999917328870719638))) (node (node (node (lf 13221568645) (lf 1008927826794610844) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 140203773452463) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581239) (lf 3375485) (lf 1581239) (lf 1581239)) (node (lf 127556637982856) (lf 15033876576) (lf 127556637982856) (lf 127556637982856))) (node (node (lf 1695919) (lf 15504023779) (lf 1695919) (lf 1695919)) (node (lf 127005875364007) (lf 1126034062429536434) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738221977645) (lf 2080903) (lf 35738221977645) (lf 35738221977645)) (node (lf 1695943) (lf 17047224384) (lf 1695943) (lf 1695943))) (node (node (lf 14429642899) (lf 1071984270166769830) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 1153061709118554334) (lf 12819243183) (lf 12819243183)) (node (lf 140200686117023) (lf 11274838056) (lf 140200686117023) (lf 140200686117023)) (node (lf 51133264076869) (lf 1753212) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 8117414157133615890572) (lf 1941613) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953460905) (lf 3424565) (lf 12953460905) (lf 12953460905)) (node (lf 1630403) (lf 17047060524) (lf 1630403) (lf 1630403)) (lf 16846135515))) (node (node (node (lf 1368199) (lf 140202833862871) (lf 1368199) (lf 1368199)) (node (lf 29140078370853) (lf 1153052362330144944) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581225) (lf 3539325) (lf 1581225) (lf 1581225)) (node (lf 1679555) (lf 2080950) (lf 1679555) (lf 1679555))) (node (node (lf 1220629) (lf 15504007331) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 17114816747) (lf 129204361732267) (lf 129204361732267)) (node (lf 68723839311901) (lf 13892812828) (lf 68723839311901) (lf 68723839311901)) (node (lf 1712333) (lf 14228774996) (lf 1712333) (lf 1712333))) (node (node (lf 118209782145171) (lf 15638257893) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 1148555359906676926) (lf 16040583343) (lf 16040583343)) (node (lf 140200551866543) (lf 116559507521576) (lf 140200551866543) (lf 140200551866543)) (node (lf 990909030104334484) (lf 15436906596) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1318945) (lf 130307900350637) (lf 1318945) (lf 1318945)) (node (lf 12282388643) (lf 3359035) (lf 12282388643) (lf 12282388643)) (node (lf 14295867589) (lf 13893009460) (lf 14295867589) (lf 14295867589)) (lf 53332555767837)))) (node (node (node (node (lf 1335429) (lf 121510733455517) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 1067481769849749676) (lf 123708011454623) (lf 123708011454623)) (node (lf 169328817643556) (lf 3424597) (lf 169328817643556) (lf 169328817643556)) (node (lf 15369543813) (lf 15436513332) (lf 15369543813) (lf 15369543813))) (node (node (lf 1187977) (lf 123710025212113) (lf 1187977) (lf 1187977)) (node (lf 125906229436579) (lf 2007267) (lf 125906229436579) (lf 125906229436579)) (node (lf 9224227824150620029082) (lf 1491079) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1053962173398220994) (lf 13893107776) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 14295408787) (lf 9003074085041039229124) (lf 14295408787) (lf 14295408787)) (node (lf 6936768500368374268044) (lf 208915598770236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 106115557073053) (lf 15436316700) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101206673) (lf 14363033684) (lf 15101206673) (lf 15101206673))) (node (node (lf 120409073885339) (lf 1908905) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879702701) (lf 3195139) (lf 11879702701) (lf 11879702701)) (node (lf 1581121) (lf 17047027752) (lf 1581121) (lf 1581121)) (lf 122060220809366))) (node (node (node (lf 1597603) (lf 1008927827197329612) (lf 1597603) (lf 1597603)) (node (lf 123708011454621) (lf 16040911023) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015642742935) (lf 3482023) (lf 105015642742935) (lf 105015642742935)) (node (lf 13356277897) (lf 1695926) (lf 13356277897) (lf 13356277897))) (node (node (lf 112711552966797) (lf 1153045214564941984) (lf 112711552966797) (lf 112711552966797)) (node (lf 127004935774371) (lf 2056371) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738222026805) (lf 14228185172) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906611405) (lf 125357211287616) (lf 15906611405) (lf 15906611405))) (node (node (lf 14295670933) (lf 1071984270166999238) (lf 14295670933) (lf 14295670933)) (node (lf 8707709974640019669132) (lf 141304358985951) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 106115691405471) (lf 12215189544) (lf 106115691405471) (lf 106115691405471)) (node (lf 14698602707) (lf 15034138720) (lf 14698602707) (lf 14698602707))) (node (node (lf 121508719730829) (lf 16040943787) (lf 121508719730829) (lf 121508719730829)) (node (lf 106114751766673) (lf 3547567) (lf 106114751766673) (lf 106114751766673)) (node (lf 1441187618913386528) (lf 14362705964) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 6510288981))) (node (node (node (lf 11074183301) (lf 1826911) (lf 11074183301) (lf 11074183301)) (node (lf 2885984291) (lf 16040960233) (lf 2885984291) (lf 2885984291)) (node (lf 1499305) (lf 3391869) (lf 1499305) (lf 1499305)) (node (lf 127557309087880) (lf 15302312036) (lf 127557309087880) (lf 127557309087880))) (node (node (lf 927837191354318982) (lf 15772459235) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6715398561535624495238) (lf 16443547861) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738221977629) (lf 92369446043676) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 14228676692) (lf 1827023) (lf 1827023))) (node (node (lf 12282224791) (lf 1908841) (lf 12282224791) (lf 12282224791)) (node (lf 12819226795) (lf 1153061709118554302) (lf 12819226795) (lf 12819226795)) (node (lf 105015911309487) (lf 13087604776) (lf 105015911309487) (lf 105015911309487)) (node (lf 1531274456747122756) (lf 2080982) (lf 1531274456747122756) (lf 1531274456747122756))) (node (node (lf 12819112095) (lf 68726792429613) (lf 12819112095) (lf 12819112095)) (node (lf 11879653521) (lf 3473717) (lf 11879653521) (lf 11879653521)) (node (lf 1728707) (lf 12215287860) (lf 1728707) (lf 1728707)) (lf 14832853147))) (node (node (node (lf 1630343) (lf 140202833862815) (lf 1630343) (lf 1630343)) (node (lf 55528357437477) (lf 1153052362329948336) (lf 55528357437477) (lf 55528357437477)) (node (lf 1414164371881812010) (lf 3383707) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 1794253) (lf 105565599039546) (lf 1794253) (lf 1794253))) (node (node (lf 46732801122323) (lf 15772442787) (lf 46732801122323) (lf 46732801122323)) (node (lf 102815948431523) (lf 17114816731) (lf 102815948431523) (lf 102815948431523)) (node (lf 68723570810925) (lf 116558702215196) (lf 68723570810925) (lf 68723570810925)) (node (lf 14027432081) (lf 1753295) (lf 14027432081) (lf 14027432081))) (node (node (lf 1319063) (lf 1908967) (lf 1319063) (lf 1319063)) (node (lf 1450033) (lf 17249067233) (lf 1450033) (lf 1450033)) (node (lf 140200551866527) (lf 14362673192) (lf 140200551866527) (lf 140200551866527)) (node (lf 1098999269653364884) (lf 17047519332) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 53330676293663) (lf 15906676941) (lf 53330676293663) (lf 53330676293663)) (node (lf 12282388627) (lf 3408193) (lf 12282388627) (lf 12282388627)) (node (lf 15369609413) (lf 116560312827956) (lf 15369609413) (lf 15369609413)) (lf 68725987057693)))) (node (node (node (node (lf 1597573) (lf 123709890928845) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 16040943847) (lf 10805813393) (lf 10805813393)) (node (lf 169328817643540) (lf 3490133) (lf 169328817643540) (lf 169328817643540)) (node (lf 125908377247941) (lf 17047126068) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1384585) (lf 141302345490653) (lf 1384585) (lf 1384585)) (node (lf 125906229436549) (lf 2007251) (lf 125906229436549) (lf 125906229436549)) (node (lf 9224227824150619963546) (lf 12886007872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14027432133) (lf 116561118134336) (lf 14027432133) (lf 14027432133))) (node (node (lf 10537312389) (lf 8707908163813707907236) (lf 10537312389) (lf 10537312389)) (node (lf 8707709976289488486564) (lf 208915598639164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103915996946589) (lf 10469998620) (lf 103915996946589) (lf 103915996946589)) (node (lf 14430150867) (lf 15436775508) (lf 14430150867) (lf 14430150867))) (node (node (lf 1286173) (lf 16040960235) (lf 1286173) (lf 1286173)) (node (lf 11879702697) (lf 3416479) (lf 11879702697) (lf 11879702697)) (node (lf 35738356162593) (lf 98967589650476) (lf 35738356162593) (lf 35738356162593)) (lf 118211594469526))) (node (node (node (lf 873787397950718084) (lf 1008927827197329564) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15100813457) (lf 17114718383) (lf 15100813457) (lf 15100813457)) (node (lf 855784546461073558) (lf 3449251) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 127557309087940) (lf 14228570196) (lf 127557309087940) (lf 127557309087940))) (node (node (lf 9961593105864873607174) (lf 1153045214564843680) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005875314855) (lf 1859795) (lf 127005875314855) (lf 127005875314855)) (node (lf 68723839311931) (lf 1753223) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832738445) (lf 15436611648) (lf 14832738445) (lf 14832738445))) (node (node (lf 117110136348821) (lf 1071984270166999206) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488437388) (lf 140204578693311) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 140200686117047) (lf 102265856147496) (lf 140200686117047) (lf 140200686117047)) (node (lf 14430134419) (lf 15302574180) (lf 14430134419) (lf 14430134419))) (node (node (lf 6936696433977169445004) (lf 16846250155) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953460909) (lf 3211535) (lf 12953460909) (lf 12953460909)) (node (lf 9445602264933595480224) (lf 15436447788) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 14967087323))) (node (node (node (lf 1122439) (lf 123710025195735) (lf 1122439) (lf 1122439)) (node (lf 8338730055520019054755) (lf 16040960177) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581237) (lf 3416479) (lf 1581237) (lf 1581237)) (node (lf 127557309071496) (lf 1884342) (lf 127557309071496) (lf 127557309071496))) (node (node (lf 11879587985) (lf 15369789603) (lf 11879587985) (lf 11879587985)) (node (lf 1384489) (lf 16443416757) (lf 1384489) (lf 1384489)) (node (lf 68723839311925) (lf 12215091228) (lf 68723839311925) (lf 68723839311925)) (node (lf 1958095) (lf 1753283) (lf 1958095) (lf 1958095))) (node (node (lf 14429708439) (lf 7047258153) (lf 14429708439) (lf 14429708439)) (node (lf 12819226791) (lf 1153061709118423230) (lf 12819226791) (lf 12819226791)) (node (lf 105015911309471) (lf 11274936360) (lf 105015911309471) (lf 105015911309471)) (node (lf 1531274456747122708) (lf 15436873824) (lf 1531274456747122708) (lf 1531274456747122708))) (node (node (lf 12819095707) (lf 15906726117) (lf 12819095707) (lf 12819095707)) (node (lf 12953460881) (lf 3506485) (lf 12953460881) (lf 12953460881)) (node (lf 1859779) (lf 105565196386356) (lf 1859779) (lf 1859779)) (lf 1810525))) (node (node (node (lf 9731907717) (lf 140202699612375) (lf 9731907717) (lf 9731907717)) (node (lf 55528894308389) (lf 1153052362061512880) (lf 55528894308389) (lf 55528894308389)) (node (lf 138001528610971) (lf 11274616839) (lf 138001528610971) (lf 138001528610971)) (node (lf 1925325) (lf 15436562490) (lf 1925325) (lf 1925325))) (node (node (lf 46732801187861) (lf 57731139018789) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167038635) (lf 17114816699) (lf 129205167038635) (lf 129205167038635)) (node (lf 68723570810909) (lf 14362574876) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843409) (lf 1884367) (lf 1843409) (lf 1843409))) (node (node (lf 87970997764232) (lf 15638257833) (lf 87970997764232) (lf 87970997764232)) (node (lf 35737416605737) (lf 17249067201) (lf 35737416605737) (lf 35737416605737)) (node (lf 140200551833775) (lf 123156577386536) (lf 140200551833775) (lf 140200551833775)) (node (lf 1098995421161226388) (lf 1884284) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 53330676293661) (lf 15906676909) (lf 53330676293661) (lf 53330676293661)) (node (lf 12550824099) (lf 3522881) (lf 12550824099) (lf 12550824099)) (node (lf 13758931077) (lf 14362771508) (lf 13758931077) (lf 13758931077)) (lf 68725718556701)))) (node (node (node (node (lf 1335431) (lf 123709890863261) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 17114718443) (lf 12953329821) (lf 12953329821)) (node (lf 1387141674136010772) (lf 3408225) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 125908377182341) (lf 12886392896) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 95118293082253) (lf 123710025212065) (lf 95118293082253) (lf 95118293082253)) (node (lf 6641602578041397330052) (lf 2056419) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9224218816401005428890) (lf 1597575) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832771277) (lf 14362869824) (lf 14832771277) (lf 14832771277))) (node (node (lf 14295474325) (lf 9003056068993060733092) (lf 14295474325) (lf 14295474325)) (node (lf 8707655931444491223180) (lf 1711436585126035516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1564735) (lf 17046929436) (lf 1564735) (lf 1564735)) (node (lf 14698586323) (lf 14228095060) (lf 14698586323) (lf 14698586323))) (node (node (lf 121506840682651) (lf 16846266603) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953460911) (lf 3449251) (lf 12953460911) (lf 12953460911)) (node (lf 1441187619047702576) (lf 12215222316) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 122060220711062))) (node (node (node (lf 11074084997) (lf 995415378645057692) (lf 11074084997) (lf 11074084997)) (node (lf 15101075617) (lf 140203773485287) (lf 15101075617) (lf 15101075617)) (node (lf 1499317) (lf 3219847) (lf 1499317) (lf 1499317)) (node (lf 1044949476048404616) (lf 1753270) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 1433759) (lf 1153045214430625952) (lf 1433759) (lf 1433759)) (node (lf 127005875298467) (lf 1728691) (lf 127005875298467) (lf 127005875298467)) (node (lf 68723570860085) (lf 1106044) (lf 68723570860085) (lf 68723570860085)) (node (lf 1712335) (lf 12885917760) (lf 1712335) (lf 1712335))) (node (node (lf 12282159251) (lf 1044962122311188646) (lf 12282159251) (lf 12282159251)) (node (lf 3288719403) (lf 140203773386943) (lf 3288719403) (lf 3288719403)) (node (lf 140200686117039) (lf 105564391079976) (lf 140200686117039) (lf 140200686117039)) (node (lf 1744981) (lf 1884374) (lf 1744981) (lf 1744981))) (node (node (lf 8117414157133615939724) (lf 9224444023324234498218) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11879686289) (lf 3391797) (lf 11879686289) (lf 11879686289)) (node (lf 1614019) (lf 11543740460) (lf 1614019) (lf 1614019)) (lf 14832853203))) (node (node (node (lf 1237127) (lf 140202833862875) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 1153052362330144976) (lf 1351717) (lf 1351717)) (node (lf 1482921) (lf 3441021) (lf 1482921) (lf 1482921)) (node (lf 1695949) (lf 1491068) (lf 1695949) (lf 1695949))) (node (node (lf 7674638256168252833928) (lf 15772475619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816082665643) (lf 852056) (lf 102816082665643) (lf 102816082665643)) (node (lf 68723839311917) (lf 105563585773596) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101206733) (lf 1597564) (lf 15101206733) (lf 15101206733))) (node (node (lf 14429905047) (lf 15638257893) (lf 14429905047) (lf 14429905047)) (node (lf 16040452263) (lf 1153061708313116862) (lf 16040452263) (lf 16040452263)) (node (lf 140200551866551) (lf 13892911144) (lf 140200551866551) (lf 140200551866551)) (node (lf 1098999269653364932) (lf 17047486560) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 8191210140627843104918) (lf 15906726061) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12550856883) (lf 3522869) (lf 12550856883) (lf 12550856883)) (node (lf 1613893) (lf 13087703092) (lf 1613893) (lf 1613893)) (lf 68725987057749))) (node (node (node (lf 9731907717) (lf 140202699579551) (lf 9731907717) (lf 9731907717)) (node (lf 95119098552483) (lf 1153051262549885104) (lf 95119098552483) (lf 95119098552483)) (node (lf 7010609527555859234970) (lf 11275395112) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1794255) (lf 12483264570) (lf 1794255) (lf 1794255))) (node (node (lf 46732801122309) (lf 1603340847951945764) (lf 46732801122309) (lf 46732801122309)) (node (lf 1417261) (lf 16846250171) (lf 1417261) (lf 1417261)) (node (lf 106115557187757) (lf 123155772080156) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101206673) (lf 1695868) (lf 15101206673) (lf 15101206673))) (node (node (lf 102815008792731) (lf 15638257833) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318524526761) (lf 141304358772929) (lf 97318524526761) (lf 97318524526761)) (node (lf 140200551833759) (lf 15436415016) (lf 140200551833759) (lf 140200551833759)) (node (lf 1098999269653250196) (lf 2080998) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 53330676293649) (lf 15906480301) (lf 53330676293649) (lf 53330676293649)) (node (lf 12550824083) (lf 3547567) (lf 12550824083) (lf 12550824083)) (node (lf 15369674949) (lf 123157382692916) (lf 15369674949) (lf 15369674949)) (lf 123709890978005)))))
set_option maxRecDepth 65536 in
private def p2364930 : Prog := (q (q (q (q (q (q (q (q (w 0x68a0ebc17f03ad 0xbba1f1c2b90576 0x3cc14e43e5862a 0xb9c17843e78386) (w 0xc0618a830087d3 0xc2217ec2eb05f9 0xc2e17983098616 0xb4171830f05d9)) (q (w 0xc5418940018002 0xc12171c2fb005b 0xfa418b42e985d2 0x20c048803285db) (w 0xc3e0138036860b 0x422189c0990205 0xba417a404d809a 0x40c11e81d28213))) (q (q (w 0xc5c17382f10606 0xbac17b423d858a 0x81c10081a285d3 0xbd60e281e285d7) (w 0x5aa18ac1c503c9 0x3c414e42e385c6 0xfb6021800c87d7 0x321f7c1bd045d)) (q (w 0xf9417d43b38766 0x8d41f681dc87cb 0x90a11ac2b3055a 0x1cc01943ed84fa) (w 0x52c019407381a2 0x5bc0b8819081a3 0x534169414b801a 0x3960728032829b)))) (q (q (q (w 0x5ae17282fb02d5 0xbba172c18903c9 0x6241ad416b82d6 0x3f400642ef86be) (w 0x4d41b743f181fe 0x54401941318262 0x37c019436f829e 0x3460a480d081bf)) (q (w 0x1720a4c2bd07c1 0x2ec09343f38112 0xda409d83ae87eb 0x5640ad803287ef) (w 0x56e1db800c82b3 0x90a0a9c1530241 0x2dc0a943b782fe 0x17c0aa8122816f))) (q (q (w 0xc0a05bc0b70066 0xc2c0814153861a 0xc3418b42418482 0xfe602b82e48617) (w 0xcd419d83fb838a 0xadc0f58343067a 0xff60c481e68677 0x39c01943ff80ae)) (q (w 0x8641ff40e781ea 0xcf41a1834707ff 0xcec19f4401866a 0x954199433b8802) (w 0x94411880ad0682 0xcd414481890496 0x94c1a38343067a 0x840c08190866b))))) (q (q (q (q (w 0x5fc02481dc867f 0xcd419d43418566 0x9d41198242866b 0xcee0e581e08467) (w 0x1540f14215842a 0x5fc12c824680ab 0x9a40d143478462 0x96412742698356)) (q (w 0xb1a200c2310312 0xb9e17882e7062e 0x642201c05703c9 0xa940ef4191804a) (w 0x4bc16241d983b2 0x1016095810483bf 0x101e1d8813507c1 0x752204c1fb0589))) (q (q (w 0x92a084c1050212 0x214038440b8512 0x2ec04a4071804e 0x27c05d80c2881b) (w 0xbc418582c4881f 0x102a082c1050823 0x66c10644138462 0x1044189420d8422)) (q (w 0x104408142118276 0x6640d0820a8823 0x92415182448333 0x6d40d7829c848b) (w 0xa8e088834a8493 0x4660fa82110232 0x4641a78113070d 0xb5208cc1f50422)))) (q (q (q (w 0x57c019441586de 0x98414b415d82ba 0x5bc0b8818c82bf 0x6400d8250882f) (w 0x106e17381028833 0x69c0df83e30829 0xb7e16f8219045a 0x7be0f781ed03c1)) (q (w 0x21e043808f0419 0xa7c0d582650345 0x4441cc4415853a 0x1a41f88126883b) (w 0xa3416b40298052 0x89c048830506de 0xa1c13b829a844f 0xce4045822c860b))) (q (q (w 0x83a045c1bd0366 0x65c0cf808b00ca 0x89c16f838e80cb 0x73c03283890646) (w 0x9c107406585c2 0x105201bc037035a 0x19420e408b882e 0x6b60e0830e80cb)) (q (w 0x65e0cb819f0415 0x67e0f881f30245 0xf2a0f9c30b03bd 0xdbc20e420f83d6) (w 0x1072113c1cf032e 0x5b60b682df85ba 0x3b40d68143044e 0xc8c0e7820d010e)))))) (q (q (q (q (q (w 0x5b20d6c36700ca 0x21c10680ed0286 0x540118227039e 0x561b38065035a) (w 0x8e09282ab023d 0x1960d981af0459 0x4f4043c03d0209 0x46400a838681db)) (q (w 0x3240a08028802b 0xa617580bd057e 0xda08fc1c30609 0x33400681a7001e) (w 0x9a403380610416 0x67c07780270176 0x55c05b81210246 0x66407b8141057a))) (q (q (w 0x9f41224037832e 0xeac092c17700cf 0x25c129823d03a6 0x4bc0f58411056e) (w 0x77c18b830d0606 0x540fa80370736 0xec41d48325039e 0x57201bc0150222)) (q (w 0xc941d882db023e 0x541d183a105d6 0x88c14d411f806e 0xcc0298077044a) (w 0x9c03480b904d6 0x25c06680c50112 0xa41cd812f0206 0xe841758277064a)))) (q (q (q (w 0xa1c16940538746 0x7cc178406987c6 0x7d401480530736 0xe841758277064a) (w 0xb6c16940298746 0x31c135826d0762 0xbfc17b8103012e 0x1ac1cd81df0632)) (q (w 0x9dc01481290282 0xe84175801503ea 0xa608f80370746 0x3dc15f80bd0241) (w 0xec416d806880a7 0x540ae83b080d3 0xa407783250746 0xa410380688053))) (q (q (w 0xdc1d183a105d6 0x3b2014c0150222 0xa6014833703ea 0xde00b80190219) (w 0x1a60f881ed05a9 0xa600a81110051 0x54014811106d1 0xafc09040158232)) (q (w 0x1ae05d81208053 0x1de07780e30065 0x21e09e81fd010d 0x1ca05cc2db07dd) (w 0xc6c17c4035806a 0x2f60c4819080e7 0xca062c1890495 0x83c1e140c7837e))))) (q (q (q (q (w 0x2ce00c80b2819b 0x8d2071c2b3068d 0x3dc05b40ed82ea 0x22e124808a816f) (w 0x32077c1750019 0x5cc006411982de 0x50e0b8800c823f 0x320b6c1a10019)) (q (w 0xed4006416f86a6 0x5ce1bb800c82e3 0x320bac3a10019 0x240d1400d8712) (w 0x1600281a28013 0x68a005c00b0345 0x6c0a14191864e 0x64619481908287))) (q (q (w 0x5c20b7c31f02dd 0xcac1d94171865a 0x5ce1908172832f 0x320bac32502e9) (w 0xcbc0ad400d8646 0x2de0a080b682b7 0x9f400580050151 0x2a606480c304ee)) (q (w 0x49a0cbc009032d 0x17c011419981fa 0x38407580d10066 0x55401140e1827e) (w 0xacc0eb40eb80be 0x3fc07e816c827f 0x2ec014800a82ab 0x50401380c28053)))) (q (q (q (w 0x67e147824a82db 0x7820cbc00b032d 0x140b941a1855a 0xdaa0d1c00b0012) (w 0x320d3c3cd0136 0xe2c00580050012 0x68e1bc81a2801b 0x5ae202812b02d5)) (q (w 0x65a0d6c3e502cd 0x9641214197800a 0x3bc15841af82f6 0xee40cb40ef823e) (w 0x14004815a832f 0xdd20e1c3bf0016 0x932096c12d025e 0xb420e7c239015e))) (q (q (w 0x104a0ebc2870572 0x6241e541f38312 0xe3c0f983948417 0x4640bd800883e7) (w 0x8540c682850022 0x624057824b0326 0xf4c11881bd0802 0xf7c1cc83310782)) (q (w 0x83615282428023 0xb92008c01107ad 0x2ca02cc059039a 0xbb408140d781ae) (w 0xb22113c2c3044b 0x15c18a423585c6 0x8bc10d80c6847b 0x3cc07240c78456))))))) (q (q (q (q (q (q (w 0x3fc030812281cb 0x56c07e806a80c3 0xc040ea406b80c2 0x71402581da81e7) (w 0x3e4057810c81ff 0x56e09b81668247 0xc1a0eac2ad0805 0x25c09240f381e6)) (q (w 0x92615983b6824b 0x9a610c82db05a1 0x8c420080d70189 0xa1411b80c481af) (w 0xa440a782d284d7 0xad40a2804c84db 0xd9c04c834a809b 0x34c06a8094828b))) (q (q (w 0x97c0c48250812b 0x4f409983ae81a7 0x3e607c8142827b 0x762143c1f70589) (w 0x33c0004291808e 0x1fc0b2811b0126 0x7e407982208003 0x5fc0ee407f80fa)) (q (w 0x33e11b819e8127 0x6ba079c25b04d5 0x96406b411b8462 0xa607e802881af) (w 0x1aa0b2c1f30731 0x194063406b8282 0x6c40da825080cb 0x67e156820c818f)))) (q (q (q (w 0x6be13f82770385 0x3f411c809f0819 0x53413680b283e7 0x94412582a70472) (w 0x66615f8198829b 0xada0fcc11506e5 0x5541fa420d84aa 0x18e0a080630582)) (q (w 0x1320aac2810015 0x9fc054404d8142 0x1d401940a98192 0x2c11d8199012a) (w 0x27c207816d0056 0xc031814101fa 0x9ba04fc0bb000e 0x58404a80d90182))) (q (q (w 0x66415f8075016e 0x2c06881590476 0x50407e802b004e 0x2ec003800300c6) (w 0x25613c8154804f 0x1bc0cc82090015 0x1c00180630282 0x27c05440c18176)) (q (w 0xc0318077013f 0x49c03a8027000e 0x3f405d81410242 0x13401a809e80eb) (w 0x18c05d802701fa 0x27e0a080070006 0x27c060811d00e9 0x27e07e804d004e))))) (q (q (q (q (w 0x1c20780e901bd 0x3f402680a88183 0x2ec011805f0182 0x18c04f80290056) (w 0x1dc0a080070006 0x50404f802300be 0x7ca026c0bb000e 0x9c014409f8156)) (q (w 0xc03181410056 0x4d41c34027800e 0x1dc07583968053 0x1c05d80270192) (w 0xc03181af0282 0x284054402b800e 0x38404f80270186 0x1c00180630176))) (q (q (w 0x6b408340a18282 0x541d240c1826a 0x1b403780390182 0x32c0a38035012e) (w 0x2c02f827f0046 0x2a415f80db00ee 0xc031814100ea 0x13401380bb000e)) (q (w 0x28404f81010056 0xbcc184823e8007 0xf6404e8382800f 0xe0412a83488047) (w 0xae12e80c6804f 0xd5c1de80ad0715 0x13401583bc809b 0x7a41dd402b86ae)))) (q (q (q (w 0x8e416c80b30216 0x102c06382a7055a 0x6cc0da83c1077a 0xac05a81b10062) (w 0xc605f82828057 0xae015825b0779 0x28c05281c9023d 0x82410181c2809b)) (q (w 0x76202fc3c7068a 0x4d419b406382fe 0x652036c13d068a 0x7e00f817d0376) (w 0xe5a037c13107ed 0x9f412440298052 0xac01940758462 0x27e01580b68067))) (q (q (w 0x1da050c02b01cd 0xac0ae40778056 0xd601580348147 0x22005c02b0015) (w 0xac00240098056 0x29601580e4800b 0xa04ac02b0129 0xa3401940038056)) (q (w 0x28c16a82d3043e 0x5c00d81e48057 0x25c1388226802f 0x96411880e30492) (w 0x7d401c81048147 0x3dc15840a983ba 0xa41cf81490167 0x2ca05bc1350256)))))) (q (q (q (q (q (w 0x4d405140b3857a 0x306129840a8177 0xada061c25b0815 0x96c14b40c18182) (w 0x31e1e781bd0512 0x532064c28904d1 0xb740c4828904b6 0x2400581188197)) (q (w 0x61c0c2819101a3 0x91c007818e81b3 0x65c0c1811b0352 0x8c40e581cd023e) (w 0x100400c818904b2 0x240058170801f 0x6dc11440df800a 0x39607d80f881c3))) (q (q (w 0x39e1d28135078d 0xe6a074c12b073d 0xaf405b83af025a 0x40415382a10552) (w 0x34e14480d281d7 0xe6a074c0e9075d 0x404074812d026a 0x6240d0824e81d3)) (q (w 0x27a07cc21904be 0x1ec000407180e2 0x4fc0bf80a88003 0x504038407b838a) (w 0x2341164071857a 0x78c154802b037a 0xb42015c0570432 0x50a054c2bb043a)))) (q (q (q (w 0x8940ef40fb8086 0xaf403040fd825e 0x76c03480d880c3 0xf82034c2b303ba) (w 0x1ea082c407050e 0x74a083c3d30566 0x54c1b88103024a 0xc6418b821105d2)) (q (w 0xf240f5810503ee 0x95c20383e1020e 0x95c08983630022 0x7d414840118732) (w 0x7441fd83c8820b 0xfa418b82c5056e 0x101c1f082410206 0xf4c1cc8255013a))) (q (q (w 0x44c1b1801107b6 0x461cc81110732 0xf42083c13507a1 0x28e1e181070146) (w 0x3ea05bc1c5016d 0xb2c16680690246 0x78c07282b10572 0xacc1188057047a)) (q (w 0xe5a034c1c50682 0x4403482b300f6 0x1ee11882b3016e 0x100406780af001d) (w 0x440c483f904b2 0xa941fc400f871a 0x28c03d838d001e 0xe1c03483a4801f))))) (q (q (q (q (w 0x3e008800f074e 0x19a034c107074d 0xadc04b817704a6 0xba40a9810303a6) (w 0xc6418b836b00cf 0xf440fb82870422 0x1a610783cb00d2 0x7402ec08500b9)) (q (w 0x1ac00ec09f008a 0x1b4037832f02ae 0x1ae075813501d2 0x47c019801f0009) (w 0x6405880af043e 0x10041fe80cf0396 0x6241fc805904b2 0x1a4008801980ae))) (q (q (w 0x94c0b2401f801e 0x7c1c881eb056e 0x41419e400f801e 0x5dc18b8409058a) (w 0x4d4081824107d2 0x27412a83cb07a2 0x7c06682b6803f 0x7e00783cd04aa)) (q (w 0x55c029805f00e1 0x3a4037832f008e 0x4cc073802900da 0x30a029c129026a) (w 0x440c4805f83aa 0xb14082833480d3 0xfa40bb83170812 0x95404e81030482)))) (q (q (q (w 0xe4c1c68391072e 0x3c008805300d2 0x11402e4053803e 0x6240ea80c0808b) (w 0x17a02ec1eb0022 0x7c008805d0416 0x894143401f80a6 0xe440148397013a)) (q (w 0x3c029801f0726 0x18400e8174803f 0x55c07b8003006e 0x3ac03680e900de) (w 0xcda001c3870252 0x7dc0fd83a50522 0x5dc18b82c503ea 0xc081824107d2))) (q (q (w 0x15c12a809d075e 0xe9c1c383a90756 0xe008800f003e 0x1c16d8271018d) (w 0xf3412a809d0206 0x4d400880bb000f 0x2c416d8064801f 0x4200ec419049a)) (q (w 0x96400e401f8512 0xb140fa801f0462 0x4408183e9062e 0xfca00ec135071e) (w 0x62c0a1804f0082 0x9e40e782450306 0x7e12c828f019e 0x37a020c0890171)))))))) (q (q (q (q (q (q (q (w 0x7c0208201040e 0x25c04c836b071e 0xcf40448011003a 0x1c00783c3010e) (w 0x1e00883d1026a 0x3e014805700d5 0x760088019000d 0x33c0cf817b0019)) (q (w 0x62412c821503c2 0xd4115401f8432 0x95c16d829905ae 0xb1413881f50512) (w 0x40c1f483170586 0xa619180110432 0x35c00f82150129 0xe5c01481450312))) (q (q (w 0x1c00780b5003a 0x1a00ec0110006 0x38200fc01107fe 0xae4162800d03ea) (w 0xb6c06483170152 0x27408183e90512 0x7400f83970726 0x440038219001e)) (q (w 0xffc1c340078006 0x440018007074e 0xe3a003c1110007 0x2d400880070196) (w 0xf403f40038006 0x2c401980450666 0xdc08681eb0042 0xd640b78213043e)))) (q (q (q (w 0x8f402c83fd055e 0xc00882ef07f2 0x1e02b81230226 0x694006821d0675) (w 0x97c05e80cf0326 0xd6a00ec189004a 0x5a200fc0030226 0xfc01d81670002)) (q (w 0x42407e807305fa 0x7ac0fb83110632 0xd62000c135050e 0x55c1a6800107f6) (w 0xd540088007028e 0x6001831d06a2 0xd740008111069d 0x600f800306c2))) (q (q (w 0x2b400f80d30021 0x741a540018002 0xc0088001071e 0x441ff835a8003) (w 0x3e2003c0010006 0x4003801f015a 0x15401940078022 0xf9c16b82a901aa)) (q (w 0x97416d80c901f2 0xd2c19182190512 0xc0008007071e 0x1f40b540018022) (w 0x11c0598343073a 0x5fc0ee80ed0072 0x7141a082b3002e 0x41ca83df079e))))) (q (q (q (q (w 0xdb407683ec8007 0x5c06e817f04c2 0x71400183410566 0xe000835f079e) (w 0xc6418b806706d9 0x3c0fb82870422 0xd7c1ef83cf07ba 0xeb400183c503d6)) (q (w 0x4141a140038002 0x5dc18b8409058a 0x3c081824107d2 0xeb41ef83cf07ba) (w 0xf6412a81010046 0x1e000835f0006 0xf14007c1eb0419 0xd7c00183d9000e))) (q (q (w 0x41ca81130002 0xe00083950222 0x79c00d82db0055 0xf3c1ca80570432) (w 0x400183d507be 0xe15980928003 0x1e0bf82610319 0xcd2008c0dd02b5)) (q (w 0x1340ee4017808e 0x1d200dc17f01c6 0xacc00d401d84ae 0x1400580ee8037) (w 0x8613d8242803f 0xa72011c113004d 0x9ec0af402784c6 0xae00083728053)))) (q (q (q (w 0xa72010c0d90041 0x41be40358382 0x6040bc80d0806f 0x73402881e48073) (w 0xdd408783868077 0xb4163403d8002 0xe540878382805b 0x9ec002403f8002)) (q (w 0x984124404184ea 0x9cc1738312808b 0x43c0008320808f 0x9d414b404d8646) (w 0x14612b803e809f 0xfa029c231007d 0x92c01f40558512 0x176127803e80b3))) (q (q (w 0xfa02fc25b007d 0x8e401f406184be 0x19e142803e80cb 0xfa034c28b007d) (w 0x2ac01f406b8312 0x1c6071803e80db 0xfa039c1cf007d 0x31401f407581e6)) (q (w 0x7600e803e80f7 0xfa00cc019007d 0x6c01f407d87f6 0xce02680328037) (w 0x1da01fc04d0141 0x1340a54077809a 0x216026811880ff 0x6a043c04d0149)))))) (q (q (q (q (q (w 0x13400f401b809a 0xe60268038803f 0xea026c05505a1 0x43c1bf403b80d6) (w 0x112049c3910002 0x1ac02e404580a6 0x256170809280bb 0x24a044c0890125)) (q (w 0x814049409985b6 0x27e10c8092813b 0x24a050c2170125 0x88c04940a38436) (w 0x2a60de8092814b 0x24a055c1bf0125 0x7fc049408f811e 0x20e0418092815b))) (q (q (w 0x24a040c0810125 0x23404940918122 0x2be1178092811b 0x24a058c22b0125) (w 0x6e40144093845a 0x860cd80208053 0xa7a059c08f015d 0x12c00d40b58152)) (q (w 0x1d40f780388037 0x2b4006403980d6 0x2640eb4075813a 0x2de1cc838f013e) (w 0x4fa027c067009d 0xe12056c1c7015a 0x2e60008399021e 0xca05ac2630169)))) (q (q (q (w 0xa6a041c0830122 0x284026407780ee 0x2460548296809b 0x17205dc0a9015d) (w 0xca02ec06500da 0x4fa032c08d0102 0x43c1b2406d813a 0x176030805c8103)) (q (w 0x2d2040c0010101 0x2041b3408d812a 0x19603280928103 0x2c00280090285) (w 0x71c0d5801e800b 0xc03182af0392 0x7e05480b28007 0xdc1b980190045))) (q (q (w 0x19200cc2b7070a 0x17c03d40238152 0x5600a80b080c7 0x18402e833f00fd) (w 0x9601d806b004a 0x29a01dc2770101 0x2fc0d3405d817e 0x19605f806e80c3)) (q (w 0x20200ec01d0101 0x44c1c7406b80ee 0x7e04a801e80df 0x7d40fd801703b1) (w 0x1de0448334802f 0x772026c04d0171 0xe60e280ff0072 0x1b203dc09f0171))))) (q (q (q (q (w 0x8cc0028021055a 0x5fc0548261000e 0x2e2003c2b3015a 0x41bd406d8132) (w 0x6203fc38d021e 0x6603f81eb0002 0x86159819d0041 0x3fa040c0a10171)) (q (w 0x1440274089856a 0x236078808c809f 0xa023c13b008d 0xae405c40038566) (w 0x27e15d80b88133 0x2e2050c2cf0171 0x53c05c405580aa 0x2b60a880b8814f))) (q (q (w 0x2e2051c0a30171 0xb4c05c40b385ae 0x2e616880b8816b 0x9a035c03b00d5) (w 0x17c0484027810e 0x24603d82f4810f 0x16201ac05f0069 0x27c04c8059800a)) (q (w 0x13402c40bd854e 0xfaa02cc06d017a 0x2fe13180a9012a 0xce05680a70065) (w 0xe9a053c0690045 0xdf417d81150022 0x51c030841b005a 0x7d405c80b500f6)))) (q (q (q (w 0x994133806d04e2 0x2e2008c1ab0062 0x1ec0f0402d80f6 0x2140c64031800a) (w 0x104002800b0012 0x2a40d5827504c2 0x11c08a837c800b 0xf440fa80bf06b6)) (q (w 0x37c01d8005079a 0x28c01140098356 0xd6a005c06d005e 0x4dc00580270022) (w 0x37c01d8009074e 0x1b40d5800507a2 0x7c402640058152 0xc2002c06d000a))) (q (q (w 0xb4154809f0132 0x1603681ab000a 0xa4c054806d0115 0x8a004c005052a) (w 0x14034800903da 0x43c1c9400580da 0x1403680868013 0x28414d400b80aa)) (q (w 0x232008c0050126 0xb7c05a4023800a 0x15401980bd00aa 0xbe07a8034804f) (w 0xe02008c011015d 0x242000c0090002 0x27405d400980ae 0xdc004802a8063))))))) (q (q (q (q (q (w 0x2a400580ae8013 0xd603b800b80da 0x19c05180a500d5 0x8d403c80ba8077) (w 0xa74138800501b6 0x2a402a805f010e 0xf401a813903fa 0x1ec053400580fe)) (q (w 0x2c02d81e2806b 0x1ec01a802d0552 0x16036800507a2 0x1d404440098012) (w 0x24087838f016e 0x2ac0084005800a 0x2604780950066 0x22005c03b0175))) (q (q (w 0xe3a004c0ad007e 0xe32008c07b0222 0x58c00880150222 0x32008c08f012a) (w 0x20408880310016 0x1d2005c08f012a 0x2cc058811100ce 0x23c04a80110016)) (q (w 0x2c08883728017 0x2600281150012 0x24005c111072d 0x7d400f4009800a) (w 0x14139813b0836 0x7e2006c0010136 0x24002800d0222 0x1400580050546)))) (q (q (q (w 0x2e03480be8013 0x3604a80230175 0x24006800b0105 0x3c03f4005800a) (w 0x600080050696 0x4002810f0031 0xac03e80368003 0xe41c740098002)) (q (w 0x24000804b056a 0x18a000c009021e 0x94037400980aa 0x2c08b80188017) (w 0x5ca000c001000a 0x9a002c0430092 0x8402a82df005e 0x36000805300a2))) (q (q (w 0x2003c0070001 0x2640d1400f803a 0x6c0004011813e 0xa00dc373002b) (w 0xacc0bf80450466 0x14001c00100a2 0x8402a801100e6 0x6c000805300a2)) (q (w 0x460bf8000800b 0x200dc0290001 0x14c000401d80e2 0x8e0278000803f) (w 0x2012c0450001 0x5400240018042 0x9c404b841a800b 0x44012801d002e))))) (q (q (w 0x341cb800500ca 0x4c02e400d801e 0x1e00680068023 0x2f400e80110005) (w 0x15402f800100e6 0x14080800b003e 0xe3a000c007001e 0x162001c01f0012)) (w 0x1b4054801b0046 0x6400f805500be 0x1810f0002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2364930 : (runProg 5 (evenMask 217) (s2364930,get4 s2364930 0) p2364930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h59 h60 h64 h76 h92 h100 h108 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2364930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2359,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 Z791 76),Z2798,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1288,Z3708,Z1288,Z1288⟩,⟨(R u100 Z1753 100),Z4028,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z2458 u64 64),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z895,(R u121 Z2931 121),Z895,Z895⟩,⟨Z1495,Z3904,Z1495,Z1495⟩,⟨(R u101 Z1898 101),Z4066,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z2565 u49 49) u58 58),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1121,(R u121 Z3150 121),Z1121,Z1121⟩,⟨Z1534,Z3974,Z1534,Z1534⟩,⟨(R u120 (R u100 Z2056 100) 120),(R Z4131 u63 63),(R u120 (R u100 Z2056 100) 120),(R u120 (R u100 Z2056 100) 120)⟩⟩,⟨⟨Z631,(R u120 (R u100 Z2685 100) 120),Z631,Z631⟩,⟨Z1210,(R u120 Z3310 120),Z1210,Z1210⟩,⟨Z1604,(R Z3997 u126 126),Z1604,Z1604⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z4167 u63 63) u126 126),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z797 76),(R u120 Z2837 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1339,Z3780,Z1339,Z1339⟩,⟨(R u100 Z1799 100),(R Z4037 u27 27),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨Z290,(R Z2482 u108 108),Z290,Z290⟩,⟨Z914,(R u121 Z2940 121),Z914,Z914⟩,⟨Z1500,Z3920,Z1500,Z1500⟩,⟨(R u101 Z1934 101),Z4072,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u76 Z481 76),Z2593,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1126,(R (R Z3184 u58 58) u64 64),Z1126,Z1126⟩,⟨Z1581,Z3981,Z1581,Z1581⟩,⟨(R u121 Z2100 121),(R Z4139 u63 63),(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z687,(R u101 Z2736 101),Z687,Z687⟩,⟨Z1220,Z3337,Z1220,Z1220⟩,⟨(R (R Z1629 u28 28) u64 64),Z4002,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2222 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2381 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z804,Z2850,Z804,Z804⟩,⟨(R u92 (R u76 Z1426 76) 92),Z3873,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z4043 u27 27),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2516 121),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z961,(R (R u121 Z2945 121) u123 123),Z961,Z961⟩,⟨Z1511,(R Z3938 u63 63),Z1511,Z1511⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4078 u63 63),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R u76 Z523 76),(R Z2645 u123 123),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u71 Z1163 71),(R Z3258 u123 123),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1589,Z3985,Z1589,Z1589⟩,⟨Z2128,(R (R Z4145 u43 43) u126 126),Z2128,Z2128⟩⟩,⟨⟨Z704,Z2753,Z704,Z704⟩,⟨(R u120 Z1226 120),Z3566,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4016 u63 63),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2310 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2414,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,(R u120 Z2907 120),Z875,Z875⟩,⟨(R u92 (R u76 Z1437 76) 92),Z3879,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨(R u101 Z1890 101),(R (R Z4049 u27 27) u63 63),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z440,(R u121 Z2529 121),Z440,Z440⟩,⟨Z1053,(R u121 Z3142 121),Z1053,Z1053⟩,⟨Z1516,Z3970,Z1516,Z1516⟩,⟨(R u120 (R u100 Z2049 100) 120),Z4115,(R u120 (R u100 Z2049 100) 120),(R u120 (R u100 Z2049 100) 120)⟩⟩,⟨⟨Z535,(R u100 Z2676 100),Z535,Z535⟩,⟨(R u71 Z1175 71),(R Z3263 u123 123),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1594,Z3990,Z1594,Z1594⟩,⟨(R Z2165 u108 108),(R Z4153 u51 51),(R Z2165 u108 108),(R Z2165 u108 108)⟩⟩,⟨⟨Z758,Z2786,Z758,Z758⟩,⟨(R u121 Z1276 121),Z3589,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z1749 100),Z4024,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,(R Z2804 u126 126),Z794,Z794⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3710,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R u100 Z1754 100),(R Z4029 u51 51),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z2463,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z899,(R u121 Z2932 121),Z899,Z899⟩,⟨Z1496,(R Z3906 u27 27),Z1496,Z1496⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4069,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u76 Z470 76),Z2588,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1123,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1123,Z1123⟩,⟨Z1540,(R Z3975 u51 51),Z1540,Z1540⟩,⟨(R u120 Z2057 120),(R Z4132 u43 43),(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z635,(R u120 (R u100 Z2692 100) 120),Z635,Z635⟩,⟨(R u120 Z1212 120),Z3319,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1606,(R Z3998 u63 63),Z1606,Z1606⟩,(R (R Z2219 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2376 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z800,(R u120 Z2839 120),Z800,Z800⟩,⟨Z1384,Z3830,Z1384,Z1384⟩,⟨(R u100 Z1848 100),(R Z4040 u27 27),(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨Z293,(R Z2484 u108 108),Z293,Z293⟩,⟨Z947,(R u121 Z2941 121),Z947,Z947⟩,⟨Z1501,Z3922,Z1501,Z1501⟩,⟨(R u101 Z1939 101),Z4073,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u76 Z482 76),(R Z2641 u123 123),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1127,Z3240,Z1127,Z1127⟩,⟨Z1582,(R Z3982 u27 27),Z1582,Z1582⟩,⟨(R u121 Z2102 121),(R Z4140 u43 43),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z698,(R u101 Z2742 101),Z698,Z698⟩,⟨Z1222,Z3339,Z1222,Z1222⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4009 u43 43),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u60 Z2235 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),(R u120 Z2886 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u92 (R u76 Z1428 76) 92),Z3874,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z4044 u27 27),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z2519 121),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z964,(R u121 Z2980 121),Z964,Z964⟩,⟨Z1512,Z3960,Z1512,Z1512⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4086,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R u76 Z525 76),Z2647,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u71 Z1169 71),(R Z3259 u123 123),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1590,Z3986,Z1590,Z1590⟩,⟨(R (R Z2138 u41 41) u58 58),(R (R Z4146 u43 43) u63 63),(R (R Z2138 u41 41) u58 58),(R (R Z2138 u41 41) u58 58)⟩⟩,⟨⟨(R u71 Z739 71),Z2771,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u120 Z1227 120),Z3568,(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4017 u27 27),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2418,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z877,(R u120 Z2909 120),Z877,Z877⟩,⟨(R (R Z1469 u25 25) u61 61),Z3881,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u101 Z1891 101),Z4050,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z450,(R u121 Z2532 121),Z450,Z450⟩,⟨Z1054,(R u121 Z3143 121),Z1054,Z1054⟩,⟨Z1518,Z3971,Z1518,Z1518⟩,⟨(R u100 Z2050 100),(R Z4117 u43 43),(R u100 Z2050 100),(R u100 Z2050 100)⟩⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R u120 (R u100 Z2679 100) 120),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨Z1182,(R u120 Z3298 120),Z1182,Z1182⟩,⟨Z1595,(R Z3991 u43 43),Z1595,Z1595⟩,⟨(R Z2166 u108 108),(R Z4157 u63 63),(R Z2166 u108 108),(R Z2166 u108 108)⟩⟩,⟨⟨Z768,(R u120 Z2791 120),Z768,Z768⟩,⟨(R u121 Z1277 121),Z3615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z1750 100),Z4025,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2366,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),(R u120 Z2833 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3713,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1755,(R Z4033 u63 63),Z1755,Z1755⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z2464,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z910,(R u121 Z2933 121),Z910,Z910⟩,⟨Z1497,Z3910,Z1497,Z1497⟩,⟨(R u101 Z1932 101),Z4070,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u76 Z477 76),Z2590,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1124,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1124,Z1124⟩,⟨Z1543,(R Z3978 u126 126),Z1543,Z1543⟩,⟨(R u121 Z2093 121),(R Z4135 u51 51),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z652,(R u101 Z2729 101),Z652,Z652⟩,⟨(R u120 Z1215 120),Z3331,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1614,Z3999,Z1614,Z1614⟩,(R (R Z2220 u108 108) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2378 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z802 76),(R u120 Z2841 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1393 u123 123),Z3861,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z4041 u27 27),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z2486 u108 108),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z952,(R u121 Z2942 121),Z952,Z952⟩,⟨Z1504,(R Z3924 u43 43),Z1504,Z1504⟩,⟨(R u101 Z1940 101),(R Z4074 u51 51),(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z485,(R Z2642 u123 123),Z485,Z485⟩,⟨Z1128,Z3253,Z1128,Z1128⟩,⟨Z1586,Z3983,Z1586,Z1586⟩,⟨(R u121 Z2106 121),(R Z4141 u43 43),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z699,(R u101 Z2746 101),Z699,Z699⟩,⟨(R u120 Z1223 120),Z3384,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1656,(R Z4012 u51 51),Z1656,Z1656⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2409,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,(R u120 Z2889 120),Z859,Z859⟩,⟨(R u92 (R u76 Z1432 76) 92),Z3875,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z4045 u27 27) u51 51),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z2523 121),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z970,(R u121 Z2982 121),Z970,Z970⟩,⟨Z1513,(R Z3963 u27 27),Z1513,Z1513⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4088 u43 43),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R u76 Z526 76),(R u60 Z2662 60),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u71 Z1172 71),(R Z3260 u123 123),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1591,Z3988,Z1591,Z1591⟩,⟨(R (R Z2140 u41 41) u58 58),(R Z4148 u51 51),(R (R Z2140 u41 41) u58 58),(R (R Z2140 u41 41) u58 58)⟩⟩,⟨⟨(R u71 Z745 71),(R u120 Z2780 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u120 Z1228 120),Z3569,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4019,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2329⟩⟩,⟨⟨⟨(R u76 Z178 76),Z2420,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z879,(R u120 Z2910 120),Z879,Z879⟩,⟨Z1489,Z3899,Z1489,Z1489⟩,⟨(R u101 Z1892 101),(R Z4060 u51 51),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z459,Z2557,Z459,Z459⟩,⟨Z1058,(R u121 Z3144 121),Z1058,Z1058⟩,⟨Z1519,(R Z3972 u43 43),Z1519,Z1519⟩,⟨(R u120 (R u100 Z2054 100) 120),(R Z4123 u51 51),(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2054 100) 120)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R u120 Z2680 120),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1193,(R u120 Z3299 120),Z1193,Z1193⟩,⟨Z1597,Z3992,Z1597,Z1597⟩,⟨(R Z2167 u108 108),(R (R Z4160 u51 51) u126 126),(R Z2167 u108 108),(R Z2167 u108 108)⟩⟩,⟨⟨Z774,(R u120 Z2792 120),Z774,Z774⟩,⟨(R u121 Z1279 121),Z3619,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z1751 100),(R Z4026 u43 43),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2370,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R u120 Z2834 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3759,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1758,(R Z4035 u27 27),Z1758,Z1758⟩⟩,⟨⟨Z287,Z2465,Z287,Z287⟩,⟨Z911,(R u121 Z2939 121),Z911,Z911⟩,⟨Z1498,Z3914,Z1498,Z1498⟩,⟨(R u101 Z1933 101),(R Z4071 u43 43),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u76 Z479 76),Z2591,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1125,(R (R Z3183 u58 58) u61 61),Z1125,Z1125⟩,⟨Z1553,(R Z3979 u63 63),Z1553,Z1553⟩,⟨(R u121 Z2096 121),(R Z4138 u126 126),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z682,(R u101 Z2734 101),Z682,Z682⟩,⟨(R u120 Z1217 120),Z3333,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z4000 u27 27),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R Z2221 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2380 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z803 76),Z2843,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z3868,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R u100 Z1867 100),(R (R Z4042 u27 27) u43 43),(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2487 u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z958,(R u121 Z2944 121),Z958,Z958⟩,⟨Z1507,(R Z3936 u126 126),Z1507,Z1507⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z4077 u126 126),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R u76 Z522 76),(R Z2644 u123 123),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u7 Z1132 7),Z3257,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1588,Z3984,Z1588,Z1588⟩,⟨Z2117,(R (R Z4142 u43 43) u51 51),Z2117,Z2117⟩⟩,⟨⟨Z702,Z2748,Z702,Z702⟩,⟨(R u120 Z1224 120),Z3564,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4015 u126 126),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 Z2307 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2411,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R u120 Z2906 120),Z864,Z864⟩,⟨(R u92 (R u76 Z1434 76) 92),Z3876,(R u92 (R u76 Z1434 76) 92),(R u92 (R u76 Z1434 76) 92)⟩,⟨(R u101 Z1889 101),(R (R Z4048 u27 27) u126 126),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z386,(R u121 Z2525 121),Z386,Z386⟩,⟨Z1051,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z1051,Z1051⟩,⟨Z1515,Z3965,Z1515,Z1515⟩,⟨(R u100 Z2048 100),(R Z4100 u126 126),(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩,⟨⟨(R u76 Z529 76),(R u120 Z2674 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u71 Z1174 71),(R Z3262 u123 123),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1592,Z3989,Z1592,Z1592⟩,⟨(R Z2164 u108 108),(R Z4152 u63 63),(R Z2164 u108 108),(R Z2164 u108 108)⟩⟩,⟨⟨Z754,(R u120 Z2783 120),Z754,Z754⟩,⟨(R u121 Z1274 121),Z3570,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1712,Z4021,Z1712,Z1712⟩,Z2341⟩⟩,⟨⟨⟨(R u100 Z180 100),Z2427,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z891,(R u120 Z2911 120),Z891,Z891⟩,⟨Z1494,Z3900,Z1494,Z1494⟩,⟨(R u101 Z1895 101),(R Z4063 u126 126),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z460,(R (R Z2563 u49 49) u58 58),Z460,Z460⟩,⟨Z1076,(R u121 Z3149 121),Z1076,Z1076⟩,⟨Z1528,Z3973,Z1528,Z1528⟩,⟨(R u100 Z2055 100),(R Z4129 u126 126),(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩,⟨⟨Z628,(R u100 Z2683 100),Z628,Z628⟩,⟨Z1209,Z3300,Z1209,Z1209⟩,⟨Z1598,(R Z3994 u51 51),Z1598,Z1598⟩,⟨(R Z2169 u108 108),(R (R Z4161 u51 51) u63 63),(R Z2169 u108 108),(R Z2169 u108 108)⟩⟩,⟨⟨Z778,(R u120 Z2795 120),Z778,Z778⟩,⟨(R u121 Z1280 121),Z3620,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z1752 100),Z4027,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2356⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2364930 ok2364930)
