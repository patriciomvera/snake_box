import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2285153 : Store4 := (node (node (node (node (node (lf 57349) (lf 1053944579064422562) (lf 122060220711062) (lf 688135)) (node (lf 1187975) (lf 104465886920854) (lf 9445746396616225063072) (lf 139649252048936)) (node (lf 972865490711134344) (lf 140200551833775) (lf 9445818464106941382832) (lf 15033983072)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 3293473) (lf 123705863905425))) (node (node (lf 4630814725) (lf 4058562945784431853606) (lf 14967070875) (lf 11543969816)) (node (lf 9731940489) (lf 1531963) (lf 128108608413863) (lf 102266795671606)) (node (lf 14832345243) (lf 292768064666533936) (lf 761917) (lf 13422755912)) (node (lf 25841275035683) (lf 14832738501) (lf 3277119) (lf 25841275035683))) (node (node (lf 40133852209157) (lf 106114751783085) (lf 53332690001951) (lf 11275567144)) (node (lf 1253509) (lf 35738356244535) (lf 7047028777) (lf 109963645616186)) (node (lf 10805829783) (lf 811075) (lf 141304358904033) (lf 14362001492)) (node (lf 127005875298467) (lf 132505178579145) (lf 3318163) (lf 127005875298467))) (node (node (lf 95118293082253) (lf 8855301943827497320616) (lf 9371950412022486253726) (lf 17046929534)) (node (lf 118209782145171) (lf 96114251527134608856825886) (lf 140203907735787) (lf 117660629778496)) (node (lf 53330676293657) (lf 127008023060679) (lf 3326217) (lf 15436021862)) (node (lf 127554691580040) (lf 5704925252) (lf 1409031) (lf 127554691580040)))) (node (node (node (lf 9518817198302440767492) (lf 11611226252) (lf 123709622395033) (lf 15033171975)) (node (lf 1302663) (lf 104465886920854) (lf 811077) (lf 1409091)) (node (lf 102815008792731) (lf 9371810785588751548574) (lf 1007667) (lf 1966275)) (node (lf 1335331) (lf 8560262142083443753096) (lf 3195179) (lf 1335331))) (node (node (lf 1613957) (lf 11745452199) (lf 6510321755) (lf 10201096216)) (node (lf 11879587985) (lf 4501284810151336230938) (lf 1071984270166769830) (lf 109963377180726)) (node (lf 1302559) (lf 141300197744817) (lf 69826438225983) (lf 14362001487)) (node (lf 56628003282983) (lf 663631) (lf 3342663) (lf 56628003282983))) (node (node (lf 40134926082057) (lf 132504104607919) (lf 105784551419033653416149022) (lf 12886179904)) (node (lf 17044108140563) (lf 35738356211759) (lf 128108608430249) (lf 117660227125306)) (node (lf 12819095707) (lf 5704851525) (lf 141304291786976) (lf 983124)) (node (lf 8486322024707362447494) (lf 132506252353737) (lf 3285391) (lf 8486322024707362447494))) (node (node (lf 112711552835717) (lf 3691405331) (lf 53332622934096) (lf 105564391079976)) (node (lf 1253401) (lf 106115691405471) (lf 140203773485287) (lf 12885884992)) (node (lf 10625756967207516225552) (lf 1646665) (lf 3260687) (lf 17046683768)) (node (lf 32438747488291) (lf 47834326425623) (lf 12482723847) (lf 32438747488291)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 123159866572952) (lf 1966087)) (node (lf 927837191354318982) (lf 66524816023607) (lf 1892455) (lf 1695916)) (node (lf 102815008776339) (lf 1581121) (lf 67076786634802) (lf 17047249022)) (node (lf 3422904355) (lf 1794253) (lf 3178801) (lf 3422904355))) (node (node (lf 319495) (lf 16040583343) (lf 123709890863261) (lf 13892780056)) (node (lf 3422740499) (lf 105015911211163) (lf 8121032807) (lf 123157516910646)) (node (lf 6375612447) (lf 140750441922720) (lf 69826371108926) (lf 15435874383)) (node (lf 88859811120685952352403462) (lf 1712335) (lf 3260747) (lf 88859811120685952352403462))) (node (node (lf 110512261111941) (lf 106114751766673) (lf 140202833862875) (lf 1278031)) (node (lf 47830836387863) (lf 69823350956063) (lf 16040943787) (lf 12483231802)) (node (lf 14966841503) (lf 112713432342661) (lf 3195139) (lf 16107880534)) (node (lf 57728185999399) (lf 5839167571) (lf 3187075) (lf 57728185999399))) (node (node (lf 139271) (lf 34638441930775) (lf 141302345490649) (lf 11274936360)) (node (lf 30788003479560) (lf 140200686117047) (lf 132507191877809) (lf 1695811)) (node (lf 123708011454623) (lf 468418346611163144) (lf 3227927) (lf 123708011454623)) (node (lf 96218878664867) (lf 47834259308566) (lf 1597447) (lf 96218878664867)))) (node (node (node (lf 1597603) (lf 4228243499) (lf 6241869851) (lf 17046683655)) (node (lf 5435957257) (lf 35737953443865) (lf 495453140528414790) (lf 15436447846)) (node (lf 981886983952621714) (lf 35738356228129) (lf 8523833435) (lf 117661166649416)) (node (lf 2751766563) (lf 1925315) (lf 3277117) (lf 2751766563))) (node (node (lf 1368199) (lf 35737416572945) (lf 53332690034775) (lf 126454038577176)) (node (lf 10403111059) (lf 12550750362) (lf 66527500754985) (lf 139650191573046)) (node (lf 6375596055) (lf 1597507) (lf 140754603065534) (lf 983119)) (node (lf 100617059377319) (lf 1712209) (lf 3211601) (lf 100617059377319))) (node (node (lf 110512261243017) (lf 132504104607913) (lf 140202833862815) (lf 15033663584)) (node (lf 100615582834835) (lf 69823216705583) (lf 1648386740300070990) (lf 109964048269376)) (node (lf 53328528793625) (lf 56630687899719) (lf 3293443) (lf 16107962464)) (node (lf 3837174995301750325256) (lf 5839151123) (lf 1277959) (lf 3837174995301750325256))) (node (node (lf 385055) (lf 279253966913945638) (lf 8302034753247350751392) (lf 123156577386536)) (node (lf 10268893321) (lf 105015911309471) (lf 1153054011731804368) (lf 1597524)) (node (lf 106113677893777) (lf 128106595147913) (lf 3326235) (lf 106113677893777)) (node (lf 129205167038635) (lf 999917878962077846) (lf 13422878792) (lf 129205167038635))))) (node (node (node (node (lf 155655) (lf 96768634470540) (lf 123709622509769) (lf 1106004)) (node (lf 1302673) (lf 12752183462) (lf 843875) (lf 12215222326)) (node (lf 1269787) (lf 140200551833759) (lf 1153054011328954544) (lf 15435874371)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 3326241) (lf 123708011454617))) (node (node (lf 1122437) (lf 11879702695) (lf 122060556427418) (lf 100065759117336)) (node (lf 10805715085) (lf 34638710399019) (lf 131407143297191) (lf 105565330604086)) (node (lf 10805813389) (lf 292768064666533920) (lf 8188035132) (lf 139651399532616)) (node (lf 30239321546787) (lf 13758931085) (lf 3350935) (lf 30239321546787))) (node (node (lf 40134925950981) (lf 132503030849709) (lf 69825498701855) (lf 1409180)) (node (lf 1286277) (lf 35738356244527) (lf 66527500509225) (lf 12482895930)) (node (lf 12819112095) (lf 1614019) (lf 141304358904001) (lf 15033172052)) (node (lf 127005875364007) (lf 132506252353741) (lf 3342687) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 1843297) (lf 11544100904)) (node (lf 118209782210711) (lf 96114251522628260181950494) (lf 140203907735783) (lf 123158187999296)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 3162383) (lf 139653412798566)) (node (lf 1044931881915957384) (lf 50583239802948) (lf 1409159) (lf 1044931881915957384)))) (node (node (node (lf 1106053) (lf 11812577420) (lf 123159866687688) (lf 15033491552)) (node (lf 1433735) (lf 104465886920854) (lf 811045) (lf 1597612)) (node (lf 120407194837147) (lf 9371810785588751483038) (lf 811091) (lf 983107)) (node (lf 2617548835) (lf 181425459019842) (lf 3260715) (lf 2617548835))) (node (node (lf 1105927) (lf 12819226795) (lf 6241869909) (lf 13087473688)) (node (lf 7674638256168252833928) (lf 4501284810151336165402) (lf 127558852591782) (lf 12214460470)) (node (lf 2214846491) (lf 141300197630113) (lf 69827176546398) (lf 14362992726)) (node (lf 56628540153895) (lf 647239) (lf 3162443) (lf 56628540153895))) (node (node (lf 79791760533807327459983364) (lf 106114751766697) (lf 105785658228184424664121374) (lf 1278019)) (node (lf 30238247673875) (lf 35738356211743) (lf 132506789159081) (lf 123157785346106)) (node (lf 14966579355) (lf 46734143692805) (lf 141304291655872) (lf 17046683732)) (node (lf 8486322024707295297670) (lf 123709085524113) (lf 3309935) (lf 8486322024707295297670))) (node (node (lf 112711552966797) (lf 3959840803) (lf 53332622934048) (lf 11274838056)) (node (lf 18143619768329) (lf 140200686117051) (lf 140203773452463) (lf 139650862661696)) (node (lf 106113677910173) (lf 44535120437257) (lf 3293455) (lf 106113677910173)) (node (lf 163830319898658) (lf 52232641372183) (lf 12483354682) (lf 163830319898658)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 1794139) (lf 1966215)) (node (lf 1187857) (lf 31339772715033) (lf 61029942616135) (lf 1409108)) (node (lf 120409073901723) (lf 35738356260921) (lf 1040507) (lf 13422420040)) (node (lf 3615787041520735256611) (lf 1794255) (lf 3211569) (lf 3615787041520735256611))) (node (node (lf 581639) (lf 8781505959783715651750) (lf 123160135155868) (lf 10201235480)) (node (lf 369322658980085779) (lf 12752216234) (lf 7047274569) (lf 126456051843126)) (node (lf 2080595991) (lf 1153027620231053472) (lf 141304358756543) (lf 15436734566)) (node (lf 96218610196643) (lf 1695943) (lf 3293515) (lf 96218610196643))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 123710025195679) (lf 1695900)) (node (lf 47832447000599) (lf 34638576148527) (lf 15973834922) (lf 139650460008506)) (node (lf 8191210140627843104918) (lf 109964384813188) (lf 3227907) (lf 14362280022)) (node (lf 26940786647049) (lf 6107603027) (lf 3219847) (lf 26940786647049))) (node (node (lf 385041) (lf 34638307680279) (lf 123710025179297) (lf 13892911144)) (node (lf 252219172996694024) (lf 140200686117039) (lf 141303419314385) (lf 1597519)) (node (lf 88521223381137) (lf 468418346611146760) (lf 3277079) (lf 88521223381137)) (node (lf 102816082665643) (lf 51682885550102) (lf 1105987) (lf 102816082665643)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 6376087579) (lf 17046757502)) (node (lf 3288604689) (lf 66524816023593) (lf 495453140528414758) (lf 1966252)) (node (lf 10805813403) (lf 35738356162593) (lf 8523833403) (lf 123158724870216)) (node (lf 2751766533) (lf 1053962173398220994) (lf 3309885) (lf 2751766533))) (node (node (lf 1630343) (lf 1369121227842846736) (lf 69825498701915) (lf 16107372568)) (node (lf 1253523) (lf 4362575931) (lf 57731273269289) (lf 105565599039546)) (node (lf 6375858207) (lf 565315) (lf 140754602934462) (lf 1695864)) (node (lf 127005338443943) (lf 53331750363153) (lf 3342673) (lf 127005338443943))) (node (node (lf 7379382255801213173892) (lf 132503030800529) (lf 140202699612375) (lf 15436316774)) (node (lf 100615985504407) (lf 69823216705567) (lf 1648378493358686254) (lf 12885549120)) (node (lf 53330676293663) (lf 98530627489893313900199942) (lf 3326211) (lf 15033368672)) (node (lf 3837174995301750308872) (lf 51132995625029) (lf 1278087) (lf 3837174995301750308872))) (node (node (lf 647199) (lf 279253966913945622) (lf 9445746397716005191840) (lf 126455112319016)) (node (lf 14563877015) (lf 140200551866551) (lf 1153054011731804336) (lf 14362001475)) (node (lf 123705863938193) (lf 119310502109321) (lf 3178785) (lf 123705863938193)) (node (lf 102816082649251) (lf 122060287959190) (lf 1695751) (lf 102816082649251))))) (node (node (node (node (lf 286727) (lf 11812577450) (lf 123709622509721) (lf 14362001415)) (node (lf 1433745) (lf 12752183446) (lf 811043) (lf 12483657786)) (node (lf 1270064574955216914) (lf 7084410014100092207262) (lf 1007715) (lf 15436636262)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 3227941) (lf 123708011454609))) (node (node (lf 13221568645) (lf 12819243183) (lf 1810525) (lf 102264782405656)) (node (lf 11879456905) (lf 34638710399003) (lf 130857454854342) (lf 12214362166)) (node (lf 14832345229) (lf 292768064398032928) (lf 2089087) (lf 688207)) (node (lf 56627600613411) (lf 990906280989720716) (lf 3211591) (lf 56627600613411))) (node (node (lf 22541666230281) (lf 106114751783081) (lf 69825364451415) (lf 12215091254)) (node (lf 85772108710020) (lf 35738356244511) (lf 132506789404873) (lf 13893058618)) (node (lf 14966595743) (lf 1630403) (lf 141304358772929) (lf 15435874388)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 3211631) (lf 6715398561535624495238))) (node (node (lf 112711552868493) (lf 3959873587) (lf 53332690051105) (lf 100066832859176)) (node (lf 6715326495144419672198) (lf 106115691405495) (lf 132507192058031) (lf 126456722931776)) (node (lf 10625612834976808763408) (lf 8486430125394151096454) (lf 3211535) (lf 1966200)) (node (lf 127555161366664) (lf 6174711876) (lf 12214255623) (lf 127555161366664)))) (node (node (node (lf 1335429) (lf 1433647) (lf 123159866687640) (lf 15435874311)) (node (lf 1433759) (lf 35737953558569) (lf 565285) (lf 13423181896)) (node (lf 102814874558611) (lf 9371810785588483047582) (lf 811059) (lf 1597560)) (node (lf 2885984291) (lf 1695949) (lf 3309867) (lf 2885984291))) (node (node (lf 73735) (lf 16040452267) (lf 6510321749) (lf 109961363914776)) (node (lf 1204243) (lf 4501275802401721630746) (lf 130857387475110) (lf 13893025846)) (node (lf 2214846487) (lf 106115624206496) (lf 69827176546366) (lf 15033172047)) (node (lf 30239724199971) (lf 778319) (lf 3195211) (lf 30239724199971))) (node (node (lf 79791760605864921497911300) (lf 97318390276241) (lf 105785658223678075989245982) (lf 1597596)) (node (lf 47830433718291) (lf 69823350956087) (lf 131957033582792) (lf 126456320278586)) (node (lf 12819095703) (lf 4899512325) (lf 141303352131776) (lf 123159664394326)) (node (lf 1384489) (lf 132505178546321) (lf 3342703) (lf 1384489))) (node (node (lf 918820095555379332) (lf 3959840787) (lf 53332622835744) (lf 13087604776)) (node (lf 252219172996694024) (lf 106115691372719) (lf 9372022478413690945710) (lf 13422362691)) (node (lf 123705863954589) (lf 468418346611163204) (lf 3326223) (lf 123705863954589)) (node (lf 163831125229611) (lf 51682885648454) (lf 12885426183) (lf 163831125229611)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 6376104027) (lf 983047)) (node (lf 2214731785) (lf 66524279136297) (lf 61029808365639) (lf 14362706006)) (node (lf 120409073868947) (lf 35738356260913) (lf 1007707) (lf 13893173320)) (node (lf 11476983971) (lf 1925327) (lf 3309873) (lf 11476983971))) (node (node (lf 1122439) (lf 1450033) (lf 123160135041180) (lf 117657945423896)) (node (lf 1237139) (lf 12752216218) (lf 7047274537) (lf 16107618358)) (node (lf 6375596059) (lf 1153027620231053472) (lf 140203773386943) (lf 1966159)) (node (lf 100616656707747) (lf 1827023) (lf 3342667) (lf 100616656707747))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 140202833862871) (lf 1278036)) (node (lf 84023517438318590189256710) (lf 34638576148511) (lf 1957999) (lf 12885450816)) (node (lf 1318945) (lf 112163408068740) (lf 3252619) (lf 139652339056726)) (node (lf 3837174995301750325284) (lf 5704933395) (lf 10200743943) (lf 3837174995301750325284))) (node (node (lf 647185) (lf 30239992635415) (lf 123710025113761) (lf 11274977320)) (node (lf 30788473266184) (lf 140200686117023) (lf 141303419314353) (lf 1695939)) (node (lf 106113677893785) (lf 128107668906183) (lf 3244315) (lf 106113677893785)) (node (lf 102815948431523) (lf 122610110881991) (lf 1597575) (lf 102815948431523)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 4501428942933745877018) (lf 10470227992)) (node (lf 5436088337) (lf 66524816023577) (lf 468430992672604198) (lf 1409144)) (node (lf 88521223397517) (lf 35738221944865) (lf 1007709) (lf 126457259802696)) (node (lf 1315073083908046852) (lf 14027432133) (lf 3326269) (lf 1315073083908046852))) (node (node (lf 1122313) (lf 1369129474381430800) (lf 53332690034719) (lf 10201530392)) (node (lf 1286291) (lf 173727132655674) (lf 8121032777) (lf 12482797626)) (node (lf 3468267126628559306774) (lf 581699) (lf 1153061708313116862) (lf 17046683727)) (node (lf 127005875314855) (lf 1513254010252492816) (lf 3211615) (lf 127005875314855))) (node (node (lf 7379454317793297612932) (lf 132504104607889) (lf 122610245099679) (lf 1966236)) (node (lf 118209782161559) (lf 69823216672815) (lf 1648386740299874350) (lf 13893107776)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 3350935) (lf 139653010145376)) (node (lf 96768366002312) (lf 50583239802948) (lf 11274616839) (lf 96768366002312))) (node (node (lf 647215) (lf 252231819058266134) (lf 9445746397716005126304) (lf 16107503656)) (node (lf 88520954929289) (lf 140200551866543) (lf 1085498367650955440) (lf 14362894422)) (node (lf 123708011454621) (lf 128107668906121) (lf 3244321) (lf 123708011454621)) (node (lf 129205167022243) (lf 118761685827734) (lf 1105999) (lf 129205167022243))))) (node (node (node (node (lf 286739) (lf 96768634470540) (lf 119311441666201) (lf 14362402902)) (node (lf 1695889) (lf 12282282134) (lf 6913024035) (lf 12886310976)) (node (lf 1270064576834289691) (lf 9371810785588751548590) (lf 1007699) (lf 1966147)) (node (lf 8265006124671624773776) (lf 8560262142083443769480) (lf 3211559) (lf 8265006124671624773776))) (node (node (lf 1155205) (lf 16040468655) (lf 53332555817045) (lf 105563317338136)) (node (lf 14026940553) (lf 4501284810151336230954) (lf 130857454854310) (lf 13087719478)) (node (lf 990879889489084556) (lf 292766964886405152) (lf 69827243663423) (lf 1695828)) (node (lf 30239724216359) (lf 1695823) (lf 3227975) (lf 30239724216359))) (node (node (lf 40134926016521) (lf 132503030849705) (lf 69825364418591) (lf 12483526714)) (node (lf 1237015) (lf 69823350956091) (lf 132506789404841) (lf 12482936890)) (node (lf 10671579287) (lf 1613893) (lf 141303419248833) (lf 1966164)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 3244399) (lf 8486285992611741450374))) (node (node (lf 95118293049477) (lf 3691405347) (lf 53332689952801) (lf 102265856147496)) (node (lf 7895918115861830975622) (lf 106115691405487) (lf 140203907735727) (lf 16107700288)) (node (lf 10625756950164884619280) (lf 8486466157489704943750) (lf 3244303) (lf 17047617662)) (node (lf 1400875) (lf 1761367) (lf 12214919222) (lf 1400875)))) (node (node (node (lf 1597573) (lf 3288719403) (lf 119311374549144) (lf 15436144742)) (node (lf 1695903) (lf 35737953558553) (lf 57181181870116) (lf 1409103)) (node (lf 120409073885339) (lf 9371806279240076607646) (lf 679987) (lf 17046683715)) (node (lf 2886000675) (lf 1679555) (lf 3326251) (lf 2886000675))) (node (node (lf 188423) (lf 12819226791) (lf 123709890977949) (lf 10201194520)) (node (lf 1812127763) (lf 4501284809600976371738) (lf 1908841) (lf 12214501430)) (node (lf 4228128799) (lf 140750441922736) (lf 69827176415294) (lf 15034081376)) (node (lf 56628540137507) (lf 909391) (lf 3244363) (lf 56628540137507))) (node (node (lf 92919001325701) (lf 132503030833321) (lf 123710025195735) (lf 13423050824)) (node (lf 30238650343447) (lf 69823350956079) (lf 128108541313192) (lf 16107651130)) (node (lf 14966579351) (lf 5704818693) (lf 3187075) (lf 126458199326806)) (node (lf 26940786663433) (lf 132506252353681) (lf 3252619) (lf 26940786663433))) (node (node (lf 918828891648401540) (lf 1499191) (lf 53332488618016) (lf 109962437656616)) (node (lf 30788473266198) (lf 106115691372703) (lf 141303419363505) (lf 13423370312)) (node (lf 106113677910169) (lf 468414498119122952) (lf 3211543) (lf 106113677910169)) (node (lf 163831125205026) (lf 51682885648406) (lf 12886007872) (lf 163831125205026)))) (node (node (node (lf 1597587) (lf 3154468903) (lf 6241869907) (lf 1106040)) (node (lf 3288473609) (lf 66524279136281) (lf 61029808136231) (lf 15033794656)) (node (lf 981871590655615122) (lf 35738356260897) (lf 1007675) (lf 13422461000)) (node (lf 11409866915) (lf 1794243) (lf 3326257) (lf 11409866915))) (node (node (lf 1237127) (lf 35737416622121) (lf 1826911) (lf 123155503644696)) (node (lf 1269907) (lf 104466155389082) (lf 66527500755017) (lf 12214796342)) (node (lf 4228112407) (lf 140750441808032) (lf 140754603065566) (lf 1966287)) (node (lf 127004935774371) (lf 1958095) (lf 3178833) (lf 127004935774371))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 123710025162911) (lf 14362574934)) (node (lf 84023517546408279781031942) (lf 69823216705591) (lf 69826438291503) (lf 13087801408)) (node (lf 35736342749209) (lf 1630279) (lf 3285391) (lf 126458870415456)) (node (lf 3837174991453258285064) (lf 6107619411) (lf 10201653272) (lf 3837174991453258285064))) (node (node (lf 385031) (lf 34638307581975) (lf 141302345441489) (lf 117659019165736)) (node (lf 10805780631) (lf 105015911309487) (lf 132506789224625) (lf 688195)) (node (lf 123705863938201) (lf 119310502125705) (lf 3277083) (lf 123705863938201)) (node (lf 129204227498147) (lf 122060287959238) (lf 13422362631) (lf 129204227498147)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 14832853147) (lf 92369177608216)) (node (lf 5436219409) (lf 66524279021593) (lf 495453140528185382) (lf 17047060606)) (node (lf 10537361549) (lf 2398355985748246003744) (lf 1007677) (lf 16107765832)) (node (lf 1368103) (lf 14832771277) (lf 3211583) (lf 1368103))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 69825498701911) (lf 139648178307096)) (node (lf 1286297) (lf 1564735) (lf 8121032745) (lf 13087752250)) (node (lf 10805829787) (lf 680003) (lf 140203706269886) (lf 17047347326)) (node (lf 100617059360931) (lf 1513262256791076880) (lf 3277151) (lf 100617059360931))) (node (node (lf 95117487743109) (lf 7084346957107568115856) (lf 140202699612319) (lf 1278072)) (node (lf 100615985488019) (lf 69823216672799) (lf 132507192090855) (lf 12885590080)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 3227913) (lf 16108011622)) (node (lf 127555161366694) (lf 6174711890) (lf 11275395112) (lf 127555161366694))) (node (node (lf 9961593105864873607174) (lf 279253966913847318) (lf 9445746397715736690848) (lf 11275272232)) (node (lf 119307817394327) (lf 140200551866527) (lf 1153054011731607728) (lf 15033172035)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 3277089) (lf 106113677861009)) (node (lf 1053937981860438178) (lf 999917878962077846) (lf 1695879) (lf 1053937981860438178))))))
set_option maxRecDepth 524288 in
private def p2285153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf41ae435b867a0d6a1cdc5f50735006600c839a801f003c1cd4017802e0e6a00dc70900351bce380801a8c5718ac00d46ef8e1a006a353c6a700351b5e36b801a8d171bf400d466d8e0a006a326c64d003517c6388801a8ba719b400d45cf8d16006a2e0c6ef003516ce37a801a8b4f1bcc00d45a38be2006a1cbc39700350d161a2801a86730ce400d438f871e006a1a1c343003516762d1859c8b2f168c2cb458f8b46163a2c1c5a30b0515e62d185788ac3168c2b0438b8b820e2a03fc5c100fd00262e080088b0317042c045858b9e16122b8c5cf0ae115ae2e785a68acf174c3f045518ba615421c5c5b3071501fe2b5807e8ab3159c03f40098ab20022406c02f107116b61d785ac873b0a7c406413f811e04fa1c2c3850739212626588488d7f1b1435f4363868a0d8a3f5c2650fd506c601881b089bb0ebc26e43bd87520ef226dc3af09b513661d784d8889b0eb42264449875a1122225c3ad08950136016804c809700b4025435f80660d7a1aec03306b90d6e019835a877f0ea41df40d7805e035a06ac02f01a9212e263884a910f0bec29f4227876e089a02dc03500b5039e01b80e681cb00dc07241cb8452072a0e4c0390391071e01c81c6838b00e40e2435386860d4a230c3b508c10d9e1a2836689db0edc2764365868a0d9202ec03500b92136116884c883f048420f4793806e1e4a442c2f10a860cd241dc83b0a45220e1e880d307dd15a62b4807e8feb00243fa856e8aa31544004488186920dba43fc1f7040921f626a849a844b02a4112487b81c20a1243cc4370a5d13c622c847d09e214f243bc255048602422bac4d10401154e0fa82b28613041400485530ae90c1e184808d060d16b61c584db0b5a174c2e2487588120f2423c487381c60a12438c0dd07f121be01b80390501213e362884e8f2307e4159439f873e13fa3c7c78f0f2121b622384450f311e3e175878f0fed17462a184e309f5158e2b1807e8af701fc0b285638ac617442bd4805810a020c18743ff86c20ffa2e4c2e1100a01fa2b4c5c90ad10fae1f5849c90d71b2c369843f0d9121a615f88470c360ba4369435586860d523c8c2eb06651afe35f87910c8d219e26284e30a0121960aa833290c7138427f486186c20fda42fc3d107b91f46142828301b61f4242ec4d50a590e861d0839f06fd216e17782ed01211eb612b87ac90b30c04181809090af0374080485580a602aa21ac5230a0e0f72219c3d107e10e4621a83910865214e289852290a3138c29b484f8bd60242426c4d103fd212e0dd84e5094d212612d805703c510e61eb843907d9211e289852e908b032c078455f8b9e157a421c4e3094916d62da838a9083067c145483f87760dc23d8c287050a08bc3d8437787f60ddc200483d885a0f7a41dc50707bd20e606780cb0ef920de0d2849c906b067c0ec4833836a1e5a418c0d304f520be1ac849c848309441208090905b082c34f45658aca01fa415c48309310f061e08502905306f414145af8b5e0e2a413c0bf0cc1209606e83fc88cb1194077482382c203ba410c48f0a160f8240fc3490f5120761a483e490370afc1414819809203d240bc0dd050903f607e81dc902b132c28145b1836a0a0a2abc38b0aae16c2409c19f09392046035820a901f069c1698278901b0124078480b835609e2404c02f006209f220fc0b7083e045a403c07f05c620162b485c90b41200e0a880909003113c1fb47ff81b602423fec15506451fee1668320848f091c04847f986c212923fbc25d049202422d5c3cd0121089e05482270121153e2a785ab07151fd62e9855086c70d9c264836288430ad4210853e8fe70f441f747f186de02641b647ef8906126a3f6c5090a5d1fae16b827a8fd31f7c04887e782120be415a47df83e61f7a3f2c0bf0c810f8e1e9842b07c51f8e1b084008fc316b41c547df85ee0aca3eec291064d1f6e17e82ff01211f6622a853a8faf0b5c37542e985ce0ba23e5c43f0a5d04fe09f82b50572050c3e547d585f60a123e9c2f305ea02423e8c1b901211f3e0fa82048f9b10240bb81008f9708ac04847c9849e07923e3c30305091f160de81e08f87139c04847c186c20ff23dfc5170a451ef628385228f77092c0f247b9836a0a1a3dbc4830962123a3dac2f10a710e161a1834507090ba617480908f6706e43d74225844a1ec60a180908f5f0bb414047ad848a02423d5c2eb05690e761c38385073a0d523d4c3d107c11e9e12581dc8f4b1e94125824f0dcd1e9634382590d3516262e985888df31be400d47a387920e1a3d0c6030e4e02423cfc6bf0bd6006a2c5c5770b92162a3cec14b022d1e6e16b852e8f3301fc1c585650ba616b23cbc283050e0534073479585320c923c9c14701720392182c42302920c123c8c431085e0e6a3c7c10905691e3606980ee8adb0184105455d80fe15742b641cb832a072a3c5c25306651e260b8818501210d1e1a383e08f0f096c02981e28f0b05841914783817e193a3c0c3cf08f91dfe06980f08efb002403f85510ba615922aac0090aa715542a9477b810602141824779884a0f7a3bbc0090716154c2e785ae8eeb0f441ef4591879e096c280455b801215742ad423b80fe08ec2b185d10b211dce15882068ee305ec0b6809087330e6400d476f8a1a09e23b6c0d307e11dae1f7850f04f5) (ReplayFast.packedGroup 6 0x1af415e8599119a155a4b0c1b10d7618943638961053e1b0c35e86cf12d2214c369854112961b2a4b4c9430d861af42f4842d08561b2c2a086d312cf258c4b2c79902ae0b441914963846e0b3c19049618362257e36385210c8e1b0c35e85e907be24ec1e983d50b6a156c0c489048193055c064495d8b1215923fac4c50c07070425342a5853e0d241ce881907c204b43fa41b1836218cc15286029283156c49dc34f03362082152c63b0a8e150c31b863f085a214c152861d11f318bc2ea862907ca0f7c1ea85b5069e23e42ad46038c4e0aec14d862f0baa18a428b88e90a4610b421586370c76150431f82c706460c8446e82390f3106c614f81b10e8e25042a385430e861d2c3a385170d26094c49d88cf0a5e22943a3869304a6195439286f70c02180c453495b84ca202a301c7250c061c9c37b821d042a23ec44586af12ab082c0308954927714ac296843f12761d024aac85b0659250614f87250dee180428b86df057623a447589430a4615742da8429082a1d0c2a0874b058e211a0d8c51712822554291842d085606c24acc2d70a59255628b852112a9255e16b82ae8b2b165411e45978b6a165c2ad802d006201c403b841d847a0762152c51708761074152884692ab0a7c40488c507be0f9428783d307aa06c449788a50b6a15e44a5834f11ae156c3cc810505b207a4157494d834609e20d8c311053e2314476894d0a8e151439a87670ace06c42d7494d853e23b446283110e5a1d642b385af0a8606c43ae49418a2e250437386db0daa17b44a68523085a10ac371854112a71bac4a8c5af0ace0a7c0d8c8e5036125362f686d50db61b9c28b8521129a1b8c2a086eb053e0f7c1f283d307aa0d3c2da89490ab601140c5894f813603d24a6c6d50db6118c2a5852512970a7c4668775114a20742b385b90b7a0ef4237846902b211320d8c94900e6011407a809b0316076448d855504da0f542888483036125262b385bd0b6a160c14f88e5125605a416c80ef01ea14bc01f844907a203344774941853e145c15d88e90a4610b421588eb1282250c49549478c321c3c3cc49458c121bfc3cc4943847205741934941875e1cb439a893f0a821cf249fc2c70a5924f60ac80cf01e524ee3018727057e0b5c3578939865a21cc12049378cb202f4061860a926b01140784933825e04ac1574931817a190a497c3a9075a11a2404c33f06760f722f2c8090bc924b61e983de92572314476879892531a3c2f086890f31234619b88d1066113c619984f10fed249e13c878f04f524961788330918f231c079492386b61272490c0491171247e22c84510122018408c491d88aa1e0442c853c923700fc0cd81da8317076c0c581d8923301ac1d248c7918e076248bc2d504f5032606480ee922b0bc4141491385e20a1236bc7270dad24461e1847c921f1cdc00c800f002e006a486c3c908f9242e063828492130584193490785be0b742b24905817a030c3cf4903826e03ba420c2bf10812406022815d01e923fe0b2846e91fb204400c48fb83aa00740ec48f9831223de05e80c30c5523d610a852c91e7109c2354487890e1272478c02f005a03ca21ec43d08d523be2da855b0de709ac379458787520eb423641b18b0e16f40d8851b05ae20c429788df089123b619f833b07c123ae0ab82c5064523a611b82c30641239e2de844891cb146c46e82db01dd238e11c815d064923860ab813901dd237e1e9841507bd10761e98427087610723fac3d107aa1fd406b42db8a3604e416d48dd825e04c429748db8ac605a246cc3af075a14aa46bc51b08860b6a46ac4d5094d234e06185c091a30bbc3fb48cf857e0cb2466c3d3084e0f7a16dc2db0a5d232e44c865e8daf003c36b48c9866e0cc41778240918f067c063828a91371b7444d4839801e20e2462c02f005a03c2461c2cf05a21562460c3bd0a9e16da45fc51b058e1f2a45ec283050e053445dc0b501cd22e61a48372916f058432c48b58d5a006400780170c9922ce11781c69163146c3e548af8ab222b62b5835c915706ac25a88a989061272444c00f11111f8600787e0914f10ec2218798914b01140af80f491470a4c07a80ef008a2032450c03f03ad227e1ea80cb01652236007888c913b0f541ef489b8032005c00785f89133030c05e866c912f220c364458b820a162c0f54895817a17d2449c4c1110122461ab83f8911f20643274119824e02f408c488d802e00642d3488b85ae099414987eb0f1e09e2444c019002e1e7a41cc019002e174a36bc0190dad1e3e0d3878e8fc3006400b866c8f1f068c406471186960f92386c4bf0cf11c2603082028e0b0f3c2a084808e03144c42383230642148c09884150892026c37ec55d0b851be627484d286730ce42d1877c8deb094c2a383328de7121428846ef822a0e5a36bc0170be91a9e0f981f50b660242345c5430f1d04fe044813e8037184c00d460b8c161bca315c5d70c5519b630b86ee8c9b179c35345f98bde1b5a2fac6030df117c6303868a8bb7183c33645d38bb619322e7c61b0be117062ef85d28b4f178c2e743b38bf217021b1c3b306c50e6e2ff839a8b4717f42d3402b8056168a1a2c03b06890ce62f98338839700e40e5436787660d9a1b2c3b306c916ce2ff85b286bf0eac1af435d87560d721adc3ab06b50d7e19e835e86bb)) (q (ReplayFast.packedGroup 6 0x93c408495192a21b3a4c6c16b012125463688951097e199a4a8c685049e191c25786d103be24140db84b10d9916ae43389890b55089e1788331065e2544113498b88aa150429b498989c614dc0a88538930f026404a846c930b21441f6410b8216108a4c1c80b0356143424d4981833e07824bfc5570b7e11323dec42d0f7a20f24bec5bd08951df60d381a30ef9053e0a780e4923b0a4c48e497b8eea1b224bcc16112ef10b42354975912a15924b9c50f07e125ae149896b01e525c644a827c81db0114076496f8852145429149698a4610a42d74967857e0554196495f86420c9c47c82c902c61e624a9c23902c60c9a4a8c1410509252e0bc816b10b6252a4a6c2cf05a21e624a5c241065d25261fe83f7029e02d4072494187a20fb249fc5190f31249605f8646924300f411a81dc923f142c24c491d8a1e249a3cac1610f29246e0bc8257066d23e6165815b064523be2a885a506b507fe11481fe91cb043415a41ff832a07fa123c25b048d23261ad856b0b5d225e0a080e487130f241c447ff90b60a0c14281c30ffd034606880cd0ef9225613382690aa10f1e12a83c709fd208628982cd0a5d1f0e21f852a8f830aa40578579855204142bc85b48deb10ac29141078cb6030c08346f38c8a030c32646ab81c21f02347c3d1107917ae13282d71015001e25f80068b9b02f42e745c7857e14f22c7c75d0e461d541e484030901105e38d83610e990b6e28b81b1885a148a083c65b017a176a064c161085a0ef42374007800e18940d8810701921a1436382db0a0e105a16dc6c70a4610b436586cf05b61bd436982bf0a5e10dc486847d0d820ee449044f184a215b2064c0c90a0e001c36384178a3a0f7a064c0070d0a001c3638625053e041c291842d0d9610ac35d86c30d7a17a42da83db0da6032436743db9286259a16dc6c50bd60b6c4b784f085b710dc4928455112e1a82083c00712bd03262bc80070c8e1aec312829f0d8e1af42f481b105b61a8448280c903122502064c2690192041c44f42db85b624121cec43708aa225a16dc6c50bd60b6c3c088590a750b6e00a86c50bd6115422c891f01ce0c040df828a82570cc419b82510fa5001e0d88007025618c431786290c66175c28b82db0c76148c216842b0c6e2344311829504ca16d42bc839d055209ec057813302090e7631885d7057e0b5c278863e85b718c431785d50c66175c28b86210c3a2324311829504ca203c31d825306660afc13d880b0a420e7431b89710c7e14bc29682db086e136c486847b0b8e1734316840f0ad615741f3835f06921fc21cec8cd11f10c6e096813908d504ae31986270576145c291842b085a18ec14d88e90c5e18a42da858f06360b14121832304d607ac09582aa863718bc31485670b7a18dc14d88e90baa1e640498239064e0c8404a82bf058e076431f844b033e0c6c1608622863718c42eb828b018e1fcc31a891d01c61f0a121c2c512920c8a003c1b1000e090c3a3869305a7094c19b42ad88521e62152c03f01e1090e003829f0dbe0aec475894311d2145c121852284db030c44a42438c021c9403f858d0ab20aec37b829f0a2e1e6420b84190de607ac15582ad04da155401f831b1235001e0d88007048501f6136807b87aa144203ac21d042a0752003c29f0a2e001c1ef83e512a6142c1e9834900ea0eac1d7807b00fa24bc46c849912d101d614f83df07a6254c47688c50b5e24fc49588e512960e72003c29f0a2e10b42158007074e01d42fe872d0e6a1a3c46882d30dea1aac13582bf1299001e14f893b11da231418889510b5e001c16982a50aaa0114422400791da001c0cc882107b623ba4a4c12b055124a610a85ac85a70a7c49d88ed118a0c4416988d912910b4e476829f073a0a94169892b12520e9c2fe872d0e6a194439e89718dea0bcc3e9891f0f010b4e132807d05a525a649589290e5a1cd439e87130e62094c1e48866854b23b414f88c5054a25a2407c265101d25be3c087d285a70b4c493439d853e0e744b4891784ca033c48b439d853e0e74096881892d325a435a86450d061ae435885e70d5a1aa437a82f3123e24324b4c925066e1a7c129876690a3142c24e42438a2e06c4428852305761924496824292c3138429b42438bda1b6c14f88090b5e24fc1218953808a0f9407a848d0136076a121c8090db61a1c2f687990dce1b6c14f880911ca1bac4a582430dc506861358199090a068249fc80907be0f9449d850f0a160f542468555034306840f481928b4702f406185a290a310ac216851710a224fc36d86d50bda254a49fc517127e14844b0493f875e24fc39e4961853e23ac4748943085624aa428c42d0362214437386490dc6090c343489b8b5e12142aa4851853e14844a188e911d6226c215851710a125162ec864b0f31214614f892b0e6a21442fe83ad074e0ebc1d583e1128a1224132849907da1aac398872909c62472428c3af0756142c1e884990e521cc422a8850928b0f84244851086370c6c07a489b885610b4431c72d1289090e2f786dd1136090c1dc83c912421b62121c47d10c6090c48f489b913611f423d83b90792103c36c8049073a0dc406383570801226e2288459113601ac08c41b183621b1c4b089690d9e151c2a186cb0da625b6216885292d709dc0ec496986221b3c2a386cb0d86) (ReplayFast.packedGroup 6 0xfb21dac0c30ca50ec610d81d4874f10943ba4395817a194a1c9c48503250e360ca81c4855b109438a408f818e0fca043c73b0e6e0ec41db808709fa281c318808f053e0a7433982590db9023e50383b707621cdc04384f909fa023c348872f0c6208d41da83b704a6093c36e854b0ce61e5415f853e811f1a4439b83b1076e021c27e824f0ce613e42a0873f0a26151c36e8a070c6208d437885fb074e023c429832712c6250c46e85650e4e10ac2b3408f8e6e0ec41db808709f2151c36e8393072a0e3415d808e810f1a441ca8393071a194c39d8597055a1ab414886f1074e02fc3938631010e1b1428b82c10576099448b852304f610ac3e042ad8e760ab42cb8393072a0e341ed82bb0d22023e3f08653010f17fc0478087017a030c3538a1104110f6e39b8393072a0e341ed86730996285c3488653010e02fc05e80c300b616cc4cc820487b70a6c5098393072a0e3429187270856194c39784f50e7e1bc42fd83a707b6281238ac15508f913d639b83b1076a0edc2a084ff0a7a08d415f8320855b165c39b82ad0e7e13d45058715142606c439347158b2e0ab439f87370e7613d438a8a0b0ce60a6c37885fb074e1ab447c87270362145450c895f0b6a0b2411c855c943323e437885fb074e0c8c1908163046e1e62505c393072a0e3415d86910fc2194c2ff808f010e082c1028067017a1a9a38ac7370996282c38a4a09885a0d2421a44f5846a13d450c83b5076e14f415f8393072a0e343ca8a08855b118c2cb83110e6e0ec41db85250a960ab427f4467835609fa156c73b095e286c11a8393072a0e34348824f0ce60ab43298467017e22943184467846a1bc42fd8467064a0b3c39388a712ed119e28986f10bf60e9c18b8161108e1f2c296843b08ce229c2d789b100ea08742b5855f06be066c24681d906da012a156c6f10bf60e9c193896302c6056c1564a1b853628663398a17849e1a422cbc73707620edc36e85970ce6132c12c871509fe151c3978a0b8e661c9a41bc02704151cce216881c8e570fa424e45978e761b7450b872f0b2e1cac34787268b2f12bc36e8a0b142e1cbc1f3872712761cdc216889d095e1bc41d388cd103a20f42cb85670e2a142c2d284c506b620dc3994a178e6e0ec41db854709fe094c3484a15887e1f2c4b3c96708d5281e1c98395071a281a505c393072a0e345054a1387260e541da838d076e145c28987e1110e1cfa508c11f0571283e14e8320941b09a4065827c94170a7c504c631140f02fc32940cd84ca0332502c0bf0c61280e48d82e91381270e4df89c3012127d60fa89f50411280613f80eb03b127fe02481d893fb07d40e0819693f719d425f874893f3031c077476d87a21db24fac9f50aa527de28987ca93eb07d4009806105d21f6c15c81490fd208bc18649f38ed21d6c2a08764907f011c41f40cd85ae09e2059c0cd01651dce3b986b493cf0bac15949df83e2080a3b9c7730d5a179c4c689df017a1bcc0f8868293bf1dcc2f386ad02d61fdc34188038246080a3b9c68304a60cb4401868304a6277c2f386ad05d201843b9812690071a0c12985e70d5a200c4f3832d100a0524048811f0456080a401c68313be094c2f386ad024e009c0358061017a193443f88b5065a08bc401842293e310dc4f7c2bf108d27b60fe82b893d702f437949e9885a0f924f3c543137627840b587f693cb14bc10f852a81db057c07649e380fe172a4f0c337066209743e949df8d06094c4eec1250415276e08782b493b3026407a49d78ad215cc06b42ad8a260ab429149d5809203ca4e9c9bf0506065c115830a8ac7158c0b349d18fda202a46ac19f11a9134e0fc84df09a52326087842289530cf44644263807200ec254426184c2021413143db85320f6a493c293124d25d601689748efb00c43be491d867e2472068c02f01a121b61d6886c867300ac19c48a7875a229a464c3ad1191037e00880de928f1cf44a349458ca225123d8c9b90f6120ce00988329353145437a49438532250a480c2991201227e134889e91ef150c4d4413f810604fa3fcc4c50ff1223605f88f691131a4444647e18d8a22221b3c73b0fc1078601c81e086c700ec1b1436580760d9a00bc03b06c9003e39f800f002d273e0ca81c692eb011401f8974939b07cc15945cf83f20ae200bc73f0032005c2e749cb8186173a48fc91f07e1272612b89a086eb10041ba83fa919310fc21d88c8938f270448d885a8f2f26e43cb49c590b621cc04849c383720bdc14149c1865e0cc4122898c9067005441940e181c21002417c483105d12ce1ac84b3115126fe143814d050526f6289852a93770cdc19782f3131926e601b8039050d26de0dc8301050526d605a828490a321441f849b3837a0a1a0a3c0b9028d26c616784d70a5926be1368654935b213429f49ab91ee18724d4c2f3134f139c29c49a5920e1594221852e81bf216c04880df0509268e02c81e49343015c0f24147828e039a4cfc4510a7520e60e082868943008c08041e189420d92012c02506a902960ef80a503c1194e3298838845f08ac1178196933b005c00c83450be2115420083f7080a03924cdc19f03b926660ca81dc932f095c122885b01220a2606d828889d713ac1798538932b036c0804993842a084424d498d82f226323fcc4df0ff1264612c81de931f))) (q (q (ReplayFast.packedGroup 6 0x188442d888c90d726544354a5390b624da528c9bf048e0772527c1e7055d293642d801b817a030c00d48d38c82198c42d80bd11a5292e07a801f07c9292644a8926932f025c07a40b1816214422b0c89d05a20b34461857101ae208a1b5c55d114e16ec4cb404d87ca11bc07a809906d60ef402685610b75218e2158862948f17fc522c2550ad9288e01f80f490d721ac296492181ea24841924a218a3210ec2974a13847208dc4a3408f811e209a023c0470ef9023e0478a3681ab197c1488322811f28d404780d514710c360fa8553057208bc0a4830c81ab284441782cd01d20a442b7883d085a143c06a4a0b817e190a4f7c0c113a302fc2e9482b896220aa06ac2cd130e265413c80d504f526562218a1290d70c94237821510d5261e0b18325013e11ba2b9c29114210fae05d85d281ab0a341ef850701aa14b42b9821d0ad10a361d783ad0a6105ce14682cd09720fac0b9498589760d644c248bf856622fc15c498385761a1206ac3d107aa035245fc149022d22c608685cf072922060d587ee90d7027c11d48418176030432647c583361f1241cc36107fe031c13f827b033e142429684d5095920be05f86448adf00bc018827e87d706ac25c89d108ce1dbc1f54173859a06ac40589d108ce260c13382690272135c06a856f0ae605cc2a8481b8136291a3e2c34f091d1ede1a4868c89931444293849a86f30b3416386a084b70d243db41738ad208e447d40fb86f2005a047c827147205cc07d825b006a014c0478839037a1b144df8a230121023e05d80fb02e6096c02c8017104a00f4047875b0eae1d0c38d874d09620d64440408f80b2014c02780350992023c420866d036a21a2047c6c5057e023c2ed81b510d222c4366408f887e023c3c144c9809e17c407c87b884b705cc07d825b103613243e2481b9072206c3a1871b103e1d3240dc1bd10720a1c063881b1459096e41780fb02e602ec4dc886b04b61d64516896d0e8d096e265825a90d7037441287b910d520be00b80fb02e602ec412882f0eae1d0c38d874d06b210cc06387b913dd20be07d8173002e20944dc882f145a28fc38f843f011e1d92417c82f04b70794123825b01b61a444ca482f905e1d3c3a2881f0e3920be2578a2d017e193c41780db0966091c4cd482f850e067c41748b38fe622ca047c4b706b2023a40dc43f07de141c40d48b387e60d6438b4841917e1b42047c08f108105ce0b98a36907303741fe8839115302ec435c0c106890c2e0f38196830f261c0ec417382e603ec05d80bf0182196c0c38a21018e20e450f418781ba0ff441c834482e728dc51c817310d6124407d80dd07fa005c05d80bf01820a1c1428345037e061c185810102a20dda0b9ca1101f6282c24880dd07fa26e4143828511660d5c00b819f037e0be40488055020205cc32084b9115121ae4358741117e1b1a435c96d148a21aa523c09f08d9291616386c894870ee423748f3887623ca07dc0fb104d29060ee823f049a02424b6c43f12d9061e0a18187061503ee07d8a3693df030430540fb947203ec4f74a3f817e196a4f7c9ef1417282c21f8a2c947b02ec06085f0941702fc4b6865493df282c2038285002e27bc51dc437080121061f685070a1614bc420849c947302fc3244a37817e196251ac0bf0ca928b605f865692db25b42168a2c94671ab410548b3850e22cc1424a3185660a0c4e7c229139d28be19083230472158a516c847062e11aa19fc33d067e1bec21f83ec9457289c0e34a29805e00cc1f94055806a0152513c28b032a0aca512c0630031071e14582b30452071a511c23106c5288632a8657087e1fca50fc0bb143b03042e9486b8a26211c4fb886b0e820aec0d842db85760b6a4aec95d03d5206e0de881b0f9522be1d588ae943700bc01984330c0928660cc8554942f067c11a81d49427056c2354a11817e197a505c0bf0176030407d82870382174a295c9e50b5a14aa503c1bd13a51e5e00a8796940b10bc218899c8f8f036c3e347e9837a1fa2501c17f02de02421fac53707ea129222dc45b0a6d1f4e1da87d293eb070425549e181221c9c43949c793721c9c3624187810a061a4e2c2bf09aa10dc29e405580aa02424e1c87b0cd92706227800e86c712b41b184a689d313a425649bb880611fa4cec3b5072a00642f84999872a0ed400c860a932f0ef4234498d89c6262a430c40310c11e5e0e0879692bf138c26284f892ab1314421494b89861c7a49cc03700760ff247ec4e701211ed600b83f6844f089c3da48f9826e03ca468c147056921de27184a6829f053c1fb444d88de10542264087810e280a434c0871385216e04389f48f5b021c3d64859810e26ea3ffc08713c11fde04389548fd3021c4cb47db810e27023e9c0871339037e04380de8fa3021c4e247c1810e271a3d8c087129516ae04385aa8f13021c4c6412b810e04aa3b8c0870ffd091e04382468e7f021c47e473b810e24e239bc08711a1090604382408033021c00c472f810e216a112c08704491c9e04388588e2b021c3ed46f1810e1f4a345c0870d151b7604388688d8b021c3e846ad810e21da348c0870f6119ce04387f68c63021c3c445ff810e1fa2174c08705d1024604380908bf7021c3b845b3839e03ca2cbc29105820c8227ac297106112162ad85a887b7016c0ee43b786b2) (ReplayFast.packedGroup 6 0x281e18680e9140e29a633f88331195281e43586d10576281a52dc48d00e9281e2b9830d0a261ce430a870b1286258c475855d0a4610ac2da49fd858e15c24d9c265106125764298415125123d647a80d70e9123d643586d112ba1d240e682bb0e72185418689b30d6e0a3c47588f4936715cc18682bb0eca073416387390c2a23ac191832102ba08d44d98761037a131c0ef49b38a2625ce4d8823a92bb19fc3a4886b0da20b1c18682bb08c61ce438589a912ba0f9c4b98157108e11242ab85be92e70a6415d832292bb0c3414c8721057613041a48049058e03a4207884710a610dc212892502aa11e41dc8372924b0aec1638322814b26cc0de84c7014a038a48cc591012121b6069886c90e31f94349486d92e620c2434c3d707dd20961e189188f3f1e7c36347e58caa1e7e42d826c808f08e44ae40438086011a1c4c3110a4a02fc05d80c10c82174c26381bd140e02944344385870a035c231857307121494188879f017e02ec06085d30382274a3cfc6cd058e0aec4748a68871328fc05f80bb0182190c4fe85d2870b234431c89b914ee1e7c30f42f7861a265417b88d10a260c3406b8491136223643f2882506ca286c1c28783096e02fc32b8a5b076d0e1620484cb07120e1217bc9250a2612e40e68a6d1362124406b89b914620afc17b82f90a5e02440498437090629ec43880bf0c9621b432b4871880a21c2492c5130ae612e406b846314d623642418a7b13b20b1c4924a6b8ae6236425c80d708c6120c53d8a6b13b129ee01980310939265653b899514f30aec52b49958c5e175438082bf058e26543124a778c3a29dc52ac2bb14a929de289861d0c5e175406b84630ae627641638a5494eb10bc1b343ff88060ffa539c403002d142609688dd0a1209ea09ac13502661fb413d4a69851a1834366851b0a5e158e19183210136158a1c2c05907090dae497836a94a326e45284a418532229239dc86f0e75226e1a0889a90d326e44344881896a2202457c01314811ffe2a187fe871b00cc457422984520e32071c03701c6024252ec89504f5259601e80f091a31cd43088965039a29a432e88d10e03144c296857301ae118c52e8321042a1c0252ec5130ae6211c29683210646111c52e4a698cba29a434d4a7191c2237c4954a6f818e10ca536c2bb124926564d589948d8b21bc362496592ca15cc289867d0e0e210432e88d11286214c4b1842b14da16b42964a6d8e0e1cd4308894c93b3276429749c393861b32535c2bf135529a652682c70d9d234615d88d10d35259642085730a2619f430887350e0e1a6c32e89b112ca0aec468ca4d0d9d071e46881c692cb214c4a1842b12c9299e51f863891eb15cc16685130ff60c8c47a8a6582ba08ea531c1570f31298610e85ac9387196c4e1869894bf030c2f845638262158a523c12d0ac528762fd8126916310bc21888b09083210431d49d992c60c8c0988a2e9387216c083479f898e06f43cf49a18996091c43181b903bd218e26582471342024242ec1b511951f360da81de8ce316c44e1457382ce0a743b282990cfe1a741278167053a0a3c35b82990cfe1a742928311040a15cc0da81f513a515ce0b3829d11950c36508863c82cf0c340b38573105d059e1868623052218f2039c07302cd0c36338830d01ae1f3442e886291531354289852c90bb20942898a3f037a21741b1482581ba20943dc88a8904b101441247cd8ce2218c4ec849101ae1e0c2048059017621043d1836501ba1ee43e68a1c8f47132c3d149d989220da400b85130ce20c3406b8a47096e0a3442389b1086e276450d80bf14b7192c32b834906b2111422387f10f31291e508867090c7218c338487181ba21c4143835710252766202887090c7284414d87e4876f0f441db4841817e1972338c9d50c3e18ec29283110c4218744dc8a470ce222323cfc9bf048e077a1c4c02300520e22186c2cd058e0afc292831110c61e7c1bc8683061a21023cfc0bb13560304368879f05060a6c0da8666935702ec43780bf01820a1414182b50566036c0ca8397022d218e15f82cd0c46275430f85b11355035e06b85250622218c33c875b011e18dc14e8a5b0c121cb4289852d13b21b2c15d88eb06420c8c52ec09b042a08ea52dc2bf059a1ac452cc5b1126d218e06b86970622149404780d70c6e0a6432c8a530d960aec42988eb12c6250c43148d5819a235429649d981ae275a2d9c5b304fd275e32c8a530d2d275614c829b0c7925b615d857081af149418880d6805f00bc4eb45618246082a06bc0d712da0a74216886b0ac21b42435c86b0d3925b6047863d0c420a6c148861f0c461874446885b0ce306d44e945618576214a06bc08f01ae19c41638a5702c223c4216851311b225b40b0846f13b21582338c1cd14b205844788513085a19c2435ca5b0cbd19c629783ad10d5035e047867101ae290a461c0490986076a06bc2c701ae16ee469866681af058447880d68ae3197c34e8a5b0da1035e216851302c22364347889d08de229416782d1059a230c2ae85710b76035c4ea83bc94870b1c52b4995932a1872338c08f0a9629640b088f1148619c4289842d10d5290e3ca823502c2144c29684d514ba290c3834a5d8a5e1e5411b823902c223c44534a5b90b62262521c42d148613fa52cc2db14af187452ac625132b)) (q (ReplayFast.packedGroup 6 0x268434182cd0a5a13540b34069808e035c14e811307920da428986890bc2118c4808069108e14b417b843711c2237c26a869908f21fd420186830d2a02c41c6886c80d3011c14e851311b20c5c19d80ef07aa22742158068816314b426b821d04fe034c224406f818600ac468806f0cc6144c06b80b3017a044c2d3801313da02c415f852d09aa059c1128127085e10c444440b38056011c468806f0cc6144c14e80d7017a048c09285a7002627b415a82bf108e14b421b84d501660f0c1d184790226059c2658111048e0be4341411188061a54088803d0efd044e3db81768223100c1c1869506ae21b2059c423003101be06180d7017a169c00989ed00de02c411785fb024e10bc2188018816327b400989db056e00640fd8431143901be09280bd0b4e27b40098047120212fc49d851311b2035c18882b5057e211c29682f7086e135434c822f00de018c211888880df0afc0e6806f0122097c1e182f909fa1a0c262891d0f6e0f82034c047097e24ec28980d708c60b4419d80b3016100ae01588d101d20714320824f041608140f981f904c6017c06280110222045404880650ca5017e005805f00d20244089865284c71904127851301ae0ad415f852d09aa059c146864e838b00ac46880e9038a098c05b80c484c70714289864b0ca2035c231800b004e082410581f90d5a04a40898653078600a41d28425113a1dd41ef833b07a6098a0e2c047053a12fc49d85130bb2192c32880e9038a0c5406280ad05570e14246833b108e0aac296433b808e0a7448082cd05a20b3c18b80ef071200ba18ac0d70786144c231800b00d2082c3568129005224041d284250eea0f7c1e9894d04c70bdc22441c5808e0a7425f893b0a261764325865101d20ad415f88470a5a071406280ad06290716023829d0a26173c32982b5057e14b420984bf12761764325865101ae002c01381c50416109411a86ad113a0c94094838502ba296c4a241c58016009c10582090d5a07e43298453084502ce46c850d0a16120c44d80b3089100ae46881c50056030c06b88b110b6170412789dc8057030c023829d0a262364212889d1012035c458843110b60d5401584bf1276098c423852d062b0e1424682ab80ea0aaa131c047053a12fc49d8345084a227406b82bf05a20b3c18a83170ae6231c01e8049008a0ecc19c83c90706066426281d5034a176a0e2c85b11a20714131810f0212043419d85c1131e093c102856d03f20e6c35342638a26216c06b80c304c614b426a80bd0b82093c0b3828d0765098e15f82b4838b071415f82cd05a20b3c18b8047053a144c46c81cd10b6035c48080ef01ea2064063803d017a098c084833b068a0ecc1e483890be200bc20183d5068e0e021c4c5210ee9098e05e885b01860adc1a2864d07660a2c1e48039139e0d0c2628382838b144c06b80e9108e14b421b84d505ee0e2446480bd0186216c2ed84d304c6030c0e683e30572018442d834503e617fc0e284ac87c7049c0bd816d0d4e1ab410343898a2614b426a885b01ae043c084810d0676176c269838904c70e6c1318825098a0d4a1c4c10906760434289852d09aa211c21b81cd0d5a046c08f82070d4e0f3c05584fd08f20df402e438587c6226c2d78a19091d0cee005806714650bde289884713620aae023829d0a2623644808a7082e7055440c407380e60d420b3c3c9099613f2039c17305560bdc03983890a56059c02388d105760cec25e83848677059c15d88d108c60cec22283858f0616ec02cc059099602fc3e4864286770aec241828d0b761e0c20484cb00b21e8c1ab898109390a361a481778a420f920b3c46302ce144c2b7828d108e14b41c2832082e70aac17b882f071101ce1c4852b11a220bc0b3828d0ade05cc2318509108e10dc2228783081201cc19d87031072148442f86fa80e7118c0b38509051a15bc0b982bb088a1e0c20485130a5a211c21b8447138620e403986570d9205dc2698a0510e901ce2318167051a15bc0b988470a2601cc2964447881210dc0b384630d3220e40398694888b144c423834907c611142908808888b14b43368073851a059c22284470aae24a42d6857f00e60c920b9c04702e60cf445545098ade0a344b183230a1228ba1c4c3890baa18bc30e8a550e0119b622480790b590e260b3862f0baa14ac231851314f227621c2c2150ac50bde4ca82f7070a0e2446845c38022002c315457386f20b3415f8645085e10c4341879111690e261c48a3e8a571494188808f01ae18ca1c2c2f707090aae52182cd058e0afc15586c713561aba155c2cd105e0b1c15f82aa889323642b388e70a550d4651a863285570bdc1c289ab0d9a20a433340478e92035c3a4876511ea281c20189fd008e1adc32f82ab0cfe1a7443586d1131e0d443b083610ff220041b3435185760c3414785130e7218543fd832311d605744b942ab861a1adc14787390c2a1c2c43586d10576214c190842b046e08e45318924808f27f447a840307ce1d243b283c906a21d8432f80470cfe132c34e824f03be06d444c404788c621ac36882bb096a15cc241830d1286258c19088eb11ea0da430a87390aba16a41ad85c30576144c24e8847034a1124023841b05550d461b086ab098a27d41bf83870cda0d440124a07940e15cc18686b70ea6034c43587eb0da1) (q (ReplayFast.packedGroup 6 0x1bf20c7c5170002099413d8279122e0aa415389a90196085c0c7858a8293000418886c9056e1b2c19181550d9e15044c5828d0fb208c40a4877b109d0a3622a85370c8e138414686bf08461f8215bc0010f090a362188910843717ec3c0842f016213843e941ff81de031c513411984aa204208ac3ad051503ce11a84fe816317ec218878080030004015811901621b4c16182c500561b4c15d870f0e7a186414e89a901e6057400140f380561cf430c832701e6284c34040f3839a0452058c11900020afc0ff80f305860b14058851705760a740748523084a10b410d832702aa001c52c867884371a5c32c823514b219e42b0800681630a340aa80b10a2e0aec074865d0a461094003821b0cf90a3615d829d064e02c415d829d11e21cd4383865d043619f411c8002843716c400d40b18a2e0aec437829d01d2150413187d90a7614e44cf843709c2286c29184250516086c1938155000e1c1420780b10596195a058c155079e21bc1658083133a19dc03180b085170eac4a087288437024c10d817b0c96000a10dc093000e08ea079c1ff04de046414e8001057e00ac18885e90d860a343658161085a25442378979086e04ec29d853f0a9a135427186cd0906126c0cf821b0516201c063809901e50a360ff82bf10de046400082b7051a084c16489830c8e1b3c5228262859321bc16486ce8597242c3f942c9853a03a42a082630fb214ec29c899f01060f3c364843709c613844a086cd0d7e1f84193864706b2018c0aa86c1000e02c433342b782320a74147c12f12050a3600086c30bd207fc15f802b10de09bc40380930d9e098e2a0853b0a72116447e41ff83fe098c16082db0d61098e0ff8119053a000415f83110d421b2c4bc843712a2098c2a6853a84c710dc15f853f09aa138c3668483093609dc41141ff857e098c16086450d6a1a0c2a0853b0a7211640ff426384c6000415f86a10d921b3c44184370a8214ea131c2bf0fb2150413182c10d69098e00086ce823304640158768846703a445d411980020afc08c41ff8bce139c35681c58ada024208cc65f0da2145c15d811903621d6a08cc02b08c627cc3b2853b0a72267c22c81188163091c05841678cfe030c33841198c2e139c27085fb01220d9c21880630231000600082bf02ce06ce39681610b0d059e015873d07560eb44a087290fb2150439a40b390b6017e06185cc80030afc01580010365010602f820a80030afc00080b300820ad405b82bf0566190c0f981f90aa60ad423183170622174c02f8977086e14fc29d854d09de082a081c55311ca1bcc4fc87d48167000415f81030082118c18b831112ee10dc15a853f0a76153427780b282070afc15981030d06051c0ca8282828f23941314103857e000415a810911ca040c020831706260b24165814704c61a242f0842d0026062404880930aca227c5258550828f239415981fb04c5010615f802b03660afc15a80e90082059c322865903fe051a0b3c8e5056a03a408d85530de6097c1f38147828e1f5208dc2b502360f9c0a3828c8237059c15940418002010415f83130cb207fc32b80d3062e03ba020c2bf056a046c15f800106260c5c16482cb0f1a0ad408488e513b603a4137879302060acc44f80410aa624dc52f845501860d14200404191e21a5c344869508aa14fc11684d1109a222400981890862024404983c50ab211e42aa840301ea01043464001857e00ac0d982bf00020ad407481c504660f9c0a3828f0faa1912155c88708421e72147c8e5051a154c3ea86f2851b23943418a2704c7030c2d3423382c208cc12fc2b302ce154c49b88e50aa6297c3ec85410035059e34b86950d06115429f8167050507160008319059205740ab81c4846722dc32b81ff8fb2150432e41c5935224aa0d9c69f0cc2154c47289ca82cf13440ff415385660a0c0ca88ca800b0a7414786b68003000414e886a800300041098326800726a43cc400190d6240c150802b00022404478880700020a843ee823911e203bc07a8a2311da01fc13b827303a620342c681ed07250006150802b02a60b8c2d081670ad2000400180050bc2176405e80c310b60ce20b3c997064d054e3ee88f1022b03d404b823a80d326a44048556805700ac023829d00d20c8c0ab83210136047428988530a5a10ac10a892a80d3011c14e811d059e0b44015811502ba01a208ac115023b144c46c4115808e00ac14e832701ea025c16782d100d3144c37a892a805700ac03480d78576191a037c1f1100501a6015898311a201bc034824f0167047c10540b180ae02aa034c06f057600ac4c1804711a2035c074866700d2004c059800702da047405840b3808e0a7401582bb12a224ec28986bd0bd22364212889d055501be023829d00560aec4a8851311b2260c46880d700d2004c037824f10fe1afc059812313be17ea059c98311a2093c00985130576149418880e9024e018405983790d420c1c423852d086e135408a80c702a602440f881b304650456023829d022309ec287810d8a420f7a059c00d036a07740ef84cb00b501be00980e90cce01bc003816d024602c62fd86ad13bd01be49d86bd0bd2109435f889d03ee21fc1c2848d142e065a034c2bb120a00ae015864300562344037810d0212040c06b85130186107c08d81130b4e004c0348663048e) (ReplayFast.packedGroup 6 0x199c07480c902aa001c21286cf01aa25ea081c905036a1ee44df80c712ca22ba064c0a500d2017415d80b301d2032433386cf01aa1b24073c38900d103562a0845513161f644b084e706061afc427817b000d03260008905036a2482059c06900ba260c052806900020aec35085e90d7a1b0c4a880b30cce238c49d8a4900c616e41348267070a0d2436080e701aa032436540e78002238c48e80e902aa1de400340d591c61b0c35e83250d9e08d411b85410792203443384670d9902ce03482bb039a035405986ca81ab01a415d86a101aa0e7418886cf0a82263c4b085370fc21afc273830481ab01a415d839d0a76150436740638002238c493405d80ba018c17d886f13b603542ff879101ce058413782fb0205039e4cc81190eb1035634b816105f607fc0a3406380ba018c06a885b13d6216c0d98001126e234c41e8a4102c2288c48e40d580c601740e6885b01a9039601d84010c0d035649b80b382c2007a031c05d0d061a5c0b08001064a03d4090850f04f2073c00f405d8226017405e80630fce0bec137846301d2039c3ea4063817a216c37980a500d2000446985a3097e24ec471891d0219017623180e900ba09bc17d811a80bb044c3418149016603a418880630e2a0bfc06a85fb0d06000406180bd0b4e039408a8167032e0ae40cf81c9023e09fc069869508020fec1ff898d03c2128c02e826107ea11dc0554167856207f409388c91449018e06a85fb0566276c15a81670a7607f4084800d0a82006404882610862018c1e2847901560e941bd805c81cf039c1f3825e8227062c08941a988aa0be20c5c0bd10b6030c0d482fd05fe062c01a803903ba093c00d418b8122062c1268708835302f442d80c3056a0acc4ed810903f2062c1cd898f0035062e353824d0ad9044e05e811282cf26b41594149886e115444186948227030c2d380690166044c0b382fd05fe05220b3c2b3056a07ec084814990c61a6a00fc42d07ca03d400f804c824320f434b4115886210bc06180bd0242169c4f6801881ab0bf4159822d0a7d02ce008800b0026169a052c96d00d300ac03480a5053a1da2052c02b00d21d9c015806901661a04052870f0e7a186410d87630cc20adc3ae82f70d3e055c4c789a903161d54165872310c21fe44e040b3805601a4387873d0c32000415640b181661a7a052c02b0ed201a6034829d0eca01a414e8005053203a45348069053a02c414c80050cfe26dc4dc80e913c2029404180d50cbe059c299886301e50356034829d000a02c43ad842d01aa0bec3df86d081e710443da40d580d20a74058875b0a7610dc4bc40b1800a0a6414e867f136e26e413180b10292020c43140b18cfe26e41318541136e1d4c22a80f280d302c406a81a900d20adc01582d105ee055c08a89a90317207c47685af0ace15ac2de835d08962502034c0b1056e062c06a800100d21bfc396860905ee086c0ab815d0eae000c2718321046e19e40de836280d302c40d480d50a820adc01580e905ee05540ab8115143626a40348941067a207c10d88ad0b5d01a64d48437089608c42df842500d106a606a875101aa1bec05887290c0a086c3a782b70e9a181c0c5854104c60b2c1e7895f0e31062e06a818b056e00043a686ff0e5a182435880d305ee055c0ae800304fe0844190418b8162035415b800100560bdc0ab815d022a286c19089a90316085c2f386a50006086c10682370d6a1acc332854109c626242638918831700040588321046a035430386fb0436000c3a8874f059608342a085ab0e3103461ae843281631d9416480d101aa1d4c05884c50293207c39040b181621adc06884e30c06232a068c61701621adc13180850a820344079c9610291034606a861701621adc131808301a214d4119828481a303543a98761086e207c390861701621adc13183cf01261c2c39c8541051a19fc07987f300020c7c07584b50f520d3c0c581d903520342058c0d50ea600044d9865f0da202c421b88828163185c2a089610a6e14ec27380b10e29063e0488715134d035606a818f056e1d620c7c0d507ce11540c782d10ebe2184383873505961c7a168c4b1090629ec38387350435063e3b280d587ce03540c782b70dfe1cb4304821b0eae0b2c38d841712a90b2e15b8001069212f44d4832302ba16bc2a7856b0b6e0d7c1df836c8437000424184b105ee055c0ae83211326000a0c7c2c901ab035422a898d05f215043ec82fb1316139c22a896101c60bdc0aa8781084a1efc35f41498cbe02c630b85fb016229d43c040d581aa0f9c32e86b50d36063c526814881ab0adc000821b01aa19e437f872d0c120ab617b815702ba000c11b832084370adc1f381cd01aa086c26384e31086129c1ab8417033e0ab206ac001131a0352156c0010eb61ac425e834905ee09fc075836e84370adc18980010eb61cb4304848309620c844c982ca81ab15044c587d909ce086c20182d1127205542fd80d50c89086e27384550a820f9c00b8401006e0534048821b079e1914327834901aa0ab421a4313856e1d5a131c72704c50be617c8400860f10041ba801685f329cc1fd42f780020c8a171c05707050b462a083c908aa26ea165c00106460c840ab8a64859300043c2875a851b132c2c84231921a103c23d421787ce286c069886d110609fc1d5844b0422))))) (q (q (q (ReplayFast.packedGroup 6 0x70e0e180c8837706ec06441b7836e03220e0c1c1019108461b080c88403139406441fd89be03220dec1bd019107ee26380c88397124426740e5898a032204bc4910395022e25580c881131294064408189c6032201dc49106c900de24884ec806b124426640178922005a009c2bf12b50046215892c8017020404580890f4200d40fd803b006e025c303800b0002175c20283f9086e1154410861a801717bc00580110026174c01a817d03f6025c3038081006e039449c843708e2115430d818f0dba0ccc30982530b4d025e00980110016025c2fc8001111a174a04bc0350016004400985d3017e0e9c0be80970a8e184a04bc1fb0026170c441843707ce00d41188612806b002c00880130ba602fc01a403983aa025c0eb40358112020404580350026002c008860b0a1e20f43d040358026002c008860b0bea00d40fe8607007600dc51d8976806b004c2e1820101d607ec065800b0022182c0b085ef02b2057c14b85f30bfa17d401a85df097e00e449d81990efa249c406821303b100e60fd85f30bfa075c49d878e806b00d401c87a70bc5080600985c303f60a5c13e80130016004430585c30bea057c2fe815902c217bc0fd8297007200d42f9801300160044216889d0b4e1e9c2ef82a50ef907f60fe83e7081907f610081fd0422181c0fd826f00762522108c013001600443ba85f4841f057c2374201802607f42e1800b0022182c49c860703f60a5c009800b002217d40ffc88301a611920fec0130022002c4e841fb9372179a0fcc00100e5078e00c820081ff280c07f87b283c3101c42b41c9866e0cc412882e88317062c0bc878905d207820c5c331066e097417441318a86094c09840c98cb603240c5418f8a361e6a0a9c43b0b5904c6199878909ce13ec27f853d086e0ee427b886508d904be08787aa820f033c077828f02621daa064c7610e8a196c064842d0eae05f434c875f0a8e0b4a071c34f07c1032607186b314ce196c0648297113a041c15f87030c1e1dd41ef83e50e9e143c1e98349069e09ec13c871d018e067c097867b02921d8c17a86f10f5a246c02b8533060e078a0a4ca610a5904be14b82bf0a1e09e439887030c1a068c3bb41078a2e144c36682eb0ec503260e4860f0192041c19587db0cb5041e0e4860f031e072434c865b0246277c08340c9839203240fc863881931a6433d87450392038c35987310e06183c30682930ec212fc49d865b0f1205f40648757085a1b3444e812f02a605240a3888a83f305d432d41e184920cba0e4c32d0ebe094c34c418f8f12196a079c33706620bbc3d640e381c61d5c079810681c7038c3a7868f0e8903ce0c780f30a8e1d7a079c18f0c1e03cc3978185066e183c0c7872f04a21a62079c18f0c1e0a0c0df86310661038e0c780f3050a0a0c08381bf01c6196c0bc873b0d3103ce0c782f10ec60b943668517057e21e4307818f05de072433d87ad0e5e28fc32d81070f8206d40ef81dd00ae03cc2a384cc83931d840c782f10ec60b94307872f057e28fc3a287310e06183425f893b108e196c0bc8107000e237c0c48425038f22743bb41b380ea16b20c7c6e5031e196a0d4c51705760b04132829104f60aa41218523015e10642bc418f817e1d1400086388317062c05f863883171b94000874482cf0b5c1328513019a068c157852d03d616242e284da82230a5c25b83590221023e36f842d0bda1b6c36a808f098624ec44e812e811f023c25f893b0dbd023e05f808e82a7145c245848d00fa0e12047c08f0a4a1b7c0e685ed0db61b5431380a5029310b425f889d070a12340a38149119a23020a4c46f02b211a4466877512fd023e36f842d08c607342f686db0daa1bac289808f0c4e029444e84bf127604bc1c2848d028e052403a852d04260ec20a4c42d06d6229c0ac8976828f057c022846f013e076a097c3490709018e26181ab06b226140318439093e11043b7821f107e1e6207bc0f7016a225a090c51b12b1046e06983d107e2220c13e88310356069c09d89350719046625d89fe822b1c540c7853b02960ad2089c1ab08ce220413e821f12e90446069886d123e27141f9410d887e220a085c3cd0a01040e28988470a5a257419040e7887e0fca06ac26504f20a9c0cf830a81930b9c4e640b9898e21da059c2c112b502960528669053e189a052c29d0536187a034c517054e090c190820f0475018e1ac84b70939017609788f880830ebc4f184dc805f034c32b402b8b5e14544b440058e92000600080690056001415d86d2800b00040158661005602c4000c06900020a74002802f05761b42017c2fb02a5007e22f810a800301a401780d7005e02940008643003e0bec3ef8791056a154c02e8063116e19641928979046a197421b888709c628ac02080b90ba5018e052864305f60ad402e80e90cba0bec2a985410fb214e427181c680bb0bec41487d50506196c05c819f0962120c43e82aa803f029403181cd00ba22dc00f865880c71914328864b00d2000432088e3097e24ec031826904ce02cc0ab831d0efa2802059c8e3064a08dc40685b280bb01a400086450222197432280c701a6195c4c681a8805f01a402e80b304de260c15d81030cce03243658069057600043ca8237085a22744bc88e30d86208c07388e1005d032603482bb00ba02944c180b30206) (ReplayFast.packedGroup 6 0x78c3518517031203d40948079041a03bc0e0848300fa1dda077c1890daa189c2f688bd137e0a1c4e98091018e0e8c0bd80f101de01240b486d90afa0f3c1e285550806109444e41298052189c25f85ed0daa216c35d81e30d4603d428b8129032e22f44df828713a6079c0f88091018e0e8c0bd80f101de012446d86d912660f3c1e2850f0ef2100a094c029097e24ec42d86bb0a2e062436a85ed032a07040df848300fa15442b281290122018410440f5808a03c407a80c7013620d414341e3805212fc28b818904ca24ec48b880f0022228c46d809b008a03c40ec80cb033e09dc1848a4f032d049643f873e823f007c05f820303c602f406185f90f4a21fc39f820b040a047c030812503e2108c22e809083c7007c05f8203017a030c2fc885b0d761b8441986a3038b09941e883e10912145c288401f817e080c05f8001003e0714127863a838b000405f863d0c3e275400f8235018602f4315885b0c4a0aec28b832702aa001c2128522803f02fc00080c3017a18ac42d80730c7e0814105881103e207dc09281e3003e0712101c62100021a1a08ec361062e06e4141403d878a061401e4057836a16c44df831706f6015c0ee40298052080c39c40298e6a1ce439283ab075200a41268712805300a43928263078500a6014841705161c4a014c11d01ca00a41a9411d883e13e4040811c851710bc1e180e50e4a0eb4145837f84220f3c1bf441f885e107c39a442f84c61c9220fc371023b047439e44178e72105c39242038962120c101441b853e206220cc3a312c1105e1d583a9049b12f4126441181220c14100850080d30aec034411b8526046a064c5430191103623185488817118c2a5440988c6102a203c46308211016231854c8723118c1c8403d88fe00f2201c47900790ffe23e803c87f711ec01e43f9890200f20c0c181007906160c2803c82db05b401e417182e200f21fac44f00790fce217803c8307060c01e43f188e600f21f1c40500790f3e201803c879b102401e43cb879e00f21e4c47500790f161e5803c87870f2401e43bf88ae00f21d8c45900790ebe228803c8747115401e439b886200f21b8c541007905ee0bd803c86db151c01e430b8a8a00f20bec17d00790ac618588f70685022e108808a84c710b44974261898601241b8424d86920db2101c3ab075e12620b9c2d70561059e15d8596829305cc003403d8eb228dc01e406f86420c8c11b8a46807b1d6c4eb86cb04061d0c31b80010dc61964037803d0cf205240aa834302ce1d74511806f007a19e439686ff01ea03bc02280c711161ac40e187ae82cf0004371854304c505263a189d70d961a5c31b80010dc6094c01e86790e5a1bfc0a4875d0a860ccc15f82f106261ac404982650e1a24ec493414993ae1b2c28b820300de00f433c86ff04c21ac416b8847019a203c0a4841b02cd080e01e867900de09343ae87430c6e00044eb86cb0bd61ac437182610d2e094c32c834302461a5c10181f1126d09863a1863700021a5c371825306ca1962126c7430c6e1a5c00086e304a619642a18378847f0f7c285801107ca0d240e38567034a1694491417784a6150c130406f807a19e43ad829f074500f634b803d0cb228dc31b875b052e0a7435886e3126e092c0378364825b093411f809081fb0e0c0dc80fd0f6500f601e865881ab092c197403d8d2e00f452986ca807b145c05f86370d2e0e6c371824b0dfe182449b8743031201bc19682bf0762079c0ca87a7007a03d40788011025a031c3dc86b104ca032c06a82af06120d3c0bb43b18d2e0e6c371824b126e01bc1968203032e01840cf81b506261ac4066875c80df01bc1a143a78996268a1d2c1b703f6264205cc1b701710dbe0e08914802b003400a80c484c30dbc197817f0625094647b8251060a0982156c1bd10920c5c15642ed810214e20b7c2ed02de0c121d1ca370c6d0e6e1cd8658873b020429b439b817e18dc0008742873312bc258823285db0cec19782ed07050a261568053062d088e0cf88cf04f10506194828906f502a61988223028202a4048439786ae08443b68750827f00540fa885b117d03ce1748091027e0cb2005c00b01e503fe00580fe8393002c0e4418b8016062a098c00b026104560058114838b002c0e2438f8016218a1c4c00b13410aa600582a88707002c50142278016089a043c00b010d0dee00587ac86f3002c42c436f80161ffa1b2c00b0fed0d8e00587da86c3002c3e8435580161f021a2c00b0f61098600582608687002c3c4412b801604aa124c00b0491091e00582468677002c39b433980161bba120c00b04810cae0058342863f002c1cb431d80160e6218cc00b071d0c5e005872e844b002c112431580161c52189c00b0de10c2e005868a860f002c3564305801619ca174c00b05d10246005809085f30d6c24341c7927600440e342f78d460b9e3b9864485c7110c46e846a85a318ac00085f48597132c1e682e2829f053c1fe40c989ce0bcc29e400b8016185a05cc0b901910b2643b80c8856f124418342b191aa0322156c829019103ee24880fa8557124451842a98fd20322153c79701910a6627480c8851f134c064428d8fc60322131c4eb019109862d580c884bf1fe4064425193120322124c771019108ce2e880c884631fd4064421b8df2032210bc84b0191)) (q (ReplayFast.packedGroup 6 0x36613a897c809f02ec51680dd0f7227ba01ac04f03c9002e01a800b045603f201dc359096e214201ac0e701fe067c08e8035018e036c07c837b03ca12bc01d835910a100ee07f81b9006a036c04880d9023a06d407380c107ce00ec195831d063e0c641d982cb121d00d607f81b9070600d425081b503c5047607f81b9070606d401a81410202128405d8053023a17c20a0c0ff036a037451e40ff82820774029831701f20a02031c36d0ec900d607f80e700c60db41e68187065a0c5c029803503c9061e12b83290d89018e031818704ae04742044187830e03fc12c8277062e014c0ee81e5036a13cc42a802703c702ec4e8406380c6061c12b89c70819061e07f832d05e21032073c1bd05520a240ee409d81d201ca010c9f7087e027401082710fe5008621f809d0042250204eca350c660a5c069802101cd023e0478648804310fc4de89f704320f9c19f85130042061c021842903da0fa4288809d03c507b613e849703c70d7413a85a4830f10fc10c82dd05be0e340f68493092e061a010c279043600840f18654843709e44fb826d04e6149c1b482bf087e086c13b825902ea0d0c50a842d0c66034c4598216843710fc51483e7067e09cc4fb82dd04c210b42148675043616b2010c0210c8109e64fb82cd0dbe10b41a4885e84ef09641964273887e26f2136c525081a1c1c3088261085a0022130c9f705ba0b7c166843f08d6010c1d680d310d20c22115c2450705086e4fb843f052a06ac25c821a8087010c235421b83da061c10cc50f04e60fba0c3c18704f907b621f850b013a0fb20c3c72b0991027628284950f85018e12c83a6808702742344021887e0a542ec864b00c600843e585310fda1464530827880430a542ec864b00c6130c21f82df05ba061c1f7850f0a0e0f641eb827d0f86068c0218219077607b41b981db0042107a10cc5d900fe172c26d418785ba0b7c14a85d90c96018c2618277030e01fc2e5840309b61f0a0c3c43f030e07b621f881a83c7144c188842d0f4a28520e3c0d3019e078c0e3856b05f1032e44a8a5d04f2032c0d1855083230a2c0fb841f0b1a064c0c881a303da086413c41938aaa0f140cc82670346064a103c19b114107ae05f863e836f1a0402fc8270c7e017c0d4c0010e95017e0d488270dd619841aa805f106616c40da811d06520774050882c83531d2c413863f03520d2439180010cc21bac34f87a50ece0814265899100be025c0db41a98cc2209c31f80010dd60f94216869f0ece05f40cac36d05a506161ac848306920edc21984b309321fc409c821d008105263cf869282670c4c29e413182f60242004c0090d250496452830881ef0c5c19740d5880e2522064c337129203dc1f88400815f0bd4189837b030a0cda036c32f066205c41bd4009801208ac36f80af0cea00243a3824f041620dc0368a350caa09b403081b507b502be3a4806d0fca1b1c15d85170536148c21286550e2e02fc0a4863280db19543f286c70e9201b433a82bb0a2e148c212826d0d8e0a6c47486010dee02fc319800711d6250c0aa8309064e104c11a812480db00243f28747049e132c1c4820509f6077c04681950ae901ae127881480131abc3a387490fca1b1c37b800903521b7a004c0af00d600243f286c701aa19d403685eb0e9502be129812305a501b606481310ca900263a487e50d8e1bdc0d486df00d6002415f82d70e960bb43a3406b8e920a5421740098fca1b1c32a82650e921bdc0d486df04f2145c3a38253078207ec33a880f0346002415781e703d6081c2c6858900d60a2c2e2841309b61b5c296821b0e9500263f286c704ca1d2437b860103521b7c03682790e8e145c12983c103f619d40d1880f01ca1c5c13d8133015e010c00485cb09b614b43a5808102ee13fc31983b909ea09841b9835f069a1212004c07f0012066c1a681db013e0dca1e0c4fb04661354296874a80db1d242578747078201b2218c171030a0904189832e885f19d406a824b02460cda064c253066610bc064412384160814051814280db094c10582d3004e028c091806c845703bc32a4143828608aa1e0c4bd13f61c5c12783c087930c1c27f43a182e206140484387853a1e120b3c17d06650326129836d02e2024427380c9079213fa034c1670646026c034422b845602421bfc3a30a750cee0be833a804b0f0c07283cf042210441bf83f9070e0e84012441186da06140b88410885f061412e833280570dc411a830706420ec42e34029805200aa037c02900dd08fe014823e835300a40d440638052018a089c0290225108e01488c080d300a4034438580520e1220fc0290eed000e0148002808700a402144178052158a11dc0290475100e014893e878b00a444d43ad805215ea1d5c02913490ea6014877c871700a42bc4381805217221a9c029124d0d160148906861300a43cc428b80520e2a143c0290aad09d6014856684c700a42da424d80521572104c0290ac901fe014807e83ef00a42d741e3805215620e3c0291019065e14a85ea82df05bc19d41698a1a09d424e4129878a0e02083c029097e1a242f083e107aa0e12078c02901a6041c08980f0823f00a425f842d038d03be1a2807986620cdc1778240803f02f406180bf0406007c2fc811f0cd21ba4052808f0052189c00884bf127617b436a885b0d76) (q (ReplayFast.packedGroup 6 0x16c1128143016504d60be805b01d72934006405b8eca01fc1888767017e18ec367800d0f4a0cb400d80c3057e08bc1b2830f0d6a20140a68151052e099441880cd03821d440cf837500b61e9a03fc0bf0c761d1c00086e700fe0c4c04fc4f1001901fe03f80bf0c761d1c00086e70f4a0cb203fc155013e1b9c1a1817d02f209143a38977086e01fc11680b3840a003204cc0990dcd027e05f863b013300043a3409583e6003203fc53f0a6e0c4c2024041808201fc04a80bf001a05dc32e4095848e010203fc2950466010625c81ab02ce00bc132829510160b5413785e504fa033440780b31102025431f807f01320104022809f12d50266069821b026a09d42de4095897206ac0178265052a202c16a826f0bca203c059888101d602541118265052a09bc2f280cd101e18cc216846f01320102111c295097206ac059880f04ca09bc2f2880b05aa03ac313802f057e033444084d503b2010431d85430a7a10dc40d4095875a025404d81d881d70a54132880b057e220426a80eb086e14fa075c02f052a06ac25c816704ca202c16a826f0bca09f440780b300fe03aa0b3c33d06821272075c4b904ca0a54405802f025611ac13785e5101e10a4075412b808a206c4b540eb85aa0c2203fc1ab09720a540af80eb00fe16540ec402f852a06ac059812b005e08c451c830b001100be095829503560334440874b0356099413e880b057e02cc26a86df005e0032095c265052a202c0d5827d019a02cc440812b02cd007e00f864882cf145c15f8265001a059c11586610ece05f4111416789aa00bc11f86e6805f0c2c29e83a3076209040b3802f0c3904ae11a824703060c2c095800c848f0a540598a38847f13541b881d10a7a1b8421b83d1128212542884235852a08ce0d58231819a209a115c2c10fad06560ca800c84470db43c5421b889a11b2109c1d50072084c10442198136106a104c07f0b29080e2d488a50499045e19c8116815f046447d88ee80db0c2c057806c83ff01cc31341fd87860394208406984ca0b0414882bb00d107b6054828483c30f1c00641d186e20e8c29e41038a2626c41678102811712fc045418b8a860942045c4c10e421d940f081d1095e06ac0cf808b142218f40f68769008e1ba41b6810d0e91022e32f8769017e022c3a9863d01a6011c37487eb03161b420f6c08b0ea5078e0fe836683c306ac257819f05921d920e2c63500021d020e0c22303bd06f618a853e836b10b4131843b02c506762608349127606720d8c049098222e20d6c93b00ad067602b83dc830f0ee41ff418185d614e20b8c2530019058e02189e506d5056e0a384228283098c0c4855a827b0df402d413588de1054236413382b6058c1044131884e0f72088c16d0261041e00286b6807b0f3c1d1837f007a0c4a064c15905be0322065c4bf052e06ac44088ab141a0d6c2d280cb0aa2225410f819904fa00e40e340f18f4a132c27d40d186e21062006c00d0d2503260678135088604f203dc1590879015e1ea8384809b120c3e2851d003a0e12012c23503b10076134807a801b003400880e90406000401286630d361e9400e836d0c8605f419b401d8d12009434e80570d060a5c00e85130516166c13a80010bc227a441e842d03620d3c1ea804d083e057c15e83ab035a0332012c5e10d121a7402b8683052e00740fb856b04ea1a6c0648025103e034c07880d0819312fc14b893b023e2294133834506a5009634a869d097e24ec074820306da0094212864302fa041c3db83c3079e0fe2012c0e904060db434a869d097e1a242f083e5047e00943db401d8d3a015c3418297003a1a2407482030d3e1a6c2a1828b0b9617840648685122e203c0e284dd06121a544408093114a0e8c0408132819303a410182b10c85007634f869b0cc61a240fb80e90406096400e81fb0465007634e80570d0603a4101866304b20e642a1801d09961a343db8017022227a40648694803b120c34e80570d0603a4101866304b216142b584fb0a0613541dc849b093206bc0a0834904b60dcc00e819c8283015c341869d052e1a341ad83c303fe1dd202ac38300aa0782094c36d0662050419740dd87a20f34042834701b9015e094817100ae0c5c0bc864282e3015c09482ef126206040b8805702520bc434f82e50d0a146c18b8093057e1a4c34485e1081a10b4321852f0a5a0f9406188a709aa1edc2d384d70461060602b818106da1a6a0c0c05702520bbc0b8c337060a1a6a094c9b5025102a6054832e828305c418241298d26015c34e86890bc20a0c32180bf0186169c2d881c1037e198c25c82ab0686001c2128775047d04760cf87ef037904060e080e5011503fe1b882ec81fb10ec28c88f313ca010c17183ac81f3024c18b4057801a03a41018692801b282c31040058cfe2174002400b86da0e8419a40059196001433f80f9001600340ee805700b60284105869c81f319fc002837b10ba26fa002c00b0c7a001437440e7837a077a06dc1fb037a26fc12381de801719fc3b2800b037a07ec073400b8cfe1d9406d872100161ba402387690f8e0e2206dc67f0eca013c00586e9008e1da407c81b90f8e091c048805301b503e633f800b0dd2011c3b48765138e014c52840e780161ba402387690f0e271a06ec09100aa0604094810106ae29ba06dc99b0965) (ReplayFast.packedGroup 6 0x5414d82910c82191402789b70f8e0244096805303ba067c06e864f076e00ec09c80d8802b120c28e80150c8e10ac03e80390a1e09ac071842b0c96176420f4039801a1924000861d0c96090c288838b07a20afc1608657102e191200ac00d0c9207e433080010c3a0054019c645005f0bec15a80bb023603043e38116802b197c00686490002187432585d9002a1904013c0c1017619742e9804500fd005614881f90972220421582750b8a013452d84dc801b197400a800d0c96004414582870b3615dc00881710a2602cc02581e7004e031405680b5016e00bc09180a30d2204a415a8645085a0b8c3238265020a255a017c01102e2144c1888195065a10b43de82e3107a0afc15e81050a1e0aba00ac00d0a260c4432585d901d2120c06081710176174c0c4807f0166191c0438383032a10b44f4807d069e00ca006c00d0c3a19840a18840801b1984006864505e2245448980a90a861972006c02f0c821984006826f01d210b402e80150eea195c059804b023e025c2e981dd03be02d407d80a1027a0ff2017c65f0cc20034009865c801b0c2c00682270c890036006806d0c81003632f830b005e191c006812e806703f420f4013801e150c0b8801300660de40c580810a860604188829300720c4c29e84370c9e191c2ec88c3122e203c40d820880730a4c049864f0c8e17644618917101e0822019c0810a86060401980390626024c04f819b0c8e192c13283528073150c17640338a860afc176401382e2003c2a18311110200e40198012807313540e68369039613ea019c033008212e44408171001e150c01c4033806622aa01cc4d503560c441498039101609f415f8137043e0ccc29e838102aa10dc0954039852606ac286849d007224f40ec8215040608241ad80d301d900e60d5850d093a099c2878293141a059c0e980af01a60fbc233813b0225004e25c81ab02ce0a4c03a81d700720754016803f047a071c4b88592801f06dc3b4800f002605640af8661019612fc387861901621b4c3a5842d12762274131855b0342251a007c6610ed2017c34081a90dd60db425f829f0e1e186419d86b90e96003c1a48049127621141c2415b87f20ffc1fa840e80271da4009805f0d020a7c387861901961d2c511842d08de227420f80f5885a0a7c25f819d0332056a065c0110e95026625f829f019606ac10340138ed2017c340874b00021bac1b6866106761ae420d800f80021bac1b6817d00261da414f870f0c321c8c04c858f0eaa0e6c1f9825f001d004e3b480010dd60a7c05880f500261b4a0d1c1af034a19920c3c62d00021c5a0b4c05b0cf9006600c816882ef12c406d801a82d30e541da82d0829f0aec324400d886200320a6c3c9001901ae035800c805700ac00641238246003209fc13f001904b6096800c80f301e4006414382ee003209ac28f001904be0e4800c823f20dc006411b8aa6003207ac78b001903be120800c81d70c1c00640cf8f76003204dc7c900190186030800c810f07c4006407b84aa0032033c067001901960fa800c80bb092c006405780ca0032025c20b00190116127800c807b006c3b240299016119c063889102d100962168a09086a254c4d48029084612341a782750abe11bc099804b046e076a00dc8410cba016c33e874700021b9c01286b5007a003425f893b0e0e18440778057081a006c02280110312227420f405786de006a01ec7470002009435a800d00b619f414f84b9007a24ec2418707002203d413a859300ae069424d81d500ea08f202bc7470022016c33e87070c22047c20f8045113900f602d867d09721d1c49d87070c22123401e40458e8e000437380e900b619f4212865d003605f442d8006807b015c1f040258e8e000402d867d053e184401281ab110200f40248119042a086410480cf00ba119a01ec6110e0e016c33e829f035612e45068881007a202c3b7827f04ce127406980cf06b602bc2d2821500f6154201ec6110e0e016c33e829f035612e4440821f007a033c03d81c7008a253c0ec407b8002288c47d809b041100f60d58a0d04fa099c01e82a50aa100f610f859f0b4a00042868265093a0d6c441852902760b82012c74700021b9c02d867d01d21974012817d007a10940758006807b009402d867d0e8e1974137829f01d21c1c308803d0e3e02641cb8751079e02f40a7403d80b619f401e8746804b00943a38767085a144c17183df0a1e04ba01ec7070c220672012c7470cba016c33e829f007a1c7c02480250efe1d42012c74700b619f414f865d007a1c7c024884512960004373807b02fa0c2c1d1802506961c441b98425030d009600086e706160e8c043805b0cfa012414f8707004a024c189837e804b0d4c15f805d06660ea4012408784ca021c367407b80b619f43a3865d007a1c7c3838611085a067201ec0010dce016c33e829f0e0e18441b4839701321d4408d803d00f6033c097c42d113a016c33e829f00021c1c30884bf12760e1424681470752084c1a9407b885a227402d867d0e0e184413e808b034624ec076841f00f60ea201ec30b0079046e373826f00b6099436787ab13ce04bc08482290532243c006824110210266069811b0866099c134835d0b4a1dfc01f8550810f0bac29d407f8f9e003202dc65d017e18ec04c807f026a103404383631236)))) (q (q (ReplayFast.packedGroup 6 0xe3c1bb814502a20cb2002c0010e92003431e8107021a1d4c002804106d2005c06a404182d2001400080470dd2017439084cb132200e604b80b2803323340a040138c3e0e94315400f831e02a43f5400b85ae203c0908a210b59000e1d288ca8003003c0058001003201bc00d40018006000400780450016004c00d400f8eca003c0054003861a0114000800b007a01bc05680030032189402080390c5a1ccc0044045801605a4007c06f02e2003a01cc07302e201ea007c32f066e02bc041400b81ae002c00780d68057012c059806100ce025c1ed402780b2207436c400f80be000416d800d14ad0006000808f001e025200cc05505cd003e047808501de02fa001c07d014d000606b805f00060004027800d004e016c0298019001e0e3c048818707962074212803880030004029805a8003017c000800d0baa0714013802b00b601140bb80db030a061c1c484cb078626fc28084d5023900ae0e68004804f017c06980010baa188c0e6805b00d2011431280bd004b0184025401980fe21ca007c1b90101000e001800f0cd200ac33f400f8006009c374800d13a9000e0068003004a187a005c00100bd000e00680cb01ae017c00086290baa18ec007800b02aa02ec05c8091041a022431282bb06460c9c16282390005002e0038065010e02f407580610796002c05580b700460b42007c0010c76014c212803f0162006403a800f038a217c1a481870786053404d80c481af007c02f40d3800218f205ec089010e024203dc06f017a01ea056c06f015a0cc419b808506090346289842908760272053c089010e03bc04880af066501e603c804d015e03bc07b4095802a0cc2040c0810505021e04380a68113022404a40a7814e0ad204ec2e302c501ee041807300de027202ac07b00a9025604a82b2801f013c00740cb8e92003431e80010dd1020e042808301210316029800e81870a5414b861e81831c8433f81b10c7902fe00a8336817b0394085400b80c2002a054c437018e0a32032c065027e02a415c400b824e002a05dc16d001502e60bd800a81630e6c005406180c2002a033c067001502be0bc800a815b05d400540a9821e002a053c10900150296292840c8147149420540a18a4a0c3a01bc525006d027e2928460801f14dc007409d8a72003a04dc3b1001d023e185800e81130bf4007408785fe003a042c2f5001d020e179800e81030c04007407f8606003a03ec2eb001d01ee178800e80eb138400740738102003a037c543001d01b61e98130809312fc024404783f2011a02fc0470dbd015e28d807505b214b202ac1ed0505011e1a887490036002c0a48009008e003c1b882bb070e0aec14e8009008e003c1b881610dee180416282c3121225bc4cb8308808f011c43886c7058e146c15d80550a46109403980e900ae1ff4003405780e61b1c15d82c70dee1804191810302ba055c11d8a0e80ab0a74039405386e2003a027c3a3001d01360b5800a80230db4008404989821c8201fc3f3001500ee28184ff0396080201cc3ff0222002a01ac6e9011e19a2012c0250cd100ce061800a805f02f4005402b8622009e00680a4804b000433a401582fa002a007c00b0ece003c0f540118676002a006c0bf00171954005864903f21984008864100161924000861d001a19740fd80b9008a00d41f5400b801a1974008864103f6096400586610102150c28082ed0626029c0f2400b8cba00340088641074a002c50f861c80170054322865f001a192c14b800b004a191c0668121031e08740a940258022190432e8259001a07ec04d821700960284079400b8cba005432280110c82096400681fb0016009c01286468017144c26a82010a5a0afc005402786da14041e582e90251009632f8297001a144c32e80110c8207ec0b940158022190432e8259001a07ec07340118cba003432f801105360a7c14a86490c3a19141248085010609740bf88850cc2144c00a82bf02de0db4399864f0f96015432b4015801a092412e817f06590046008865d001a00540ca8155030607f4447861c802b197c00887330c9e10b425f83110cba003432585d9002a1984289885305c606d42ce82bd0542009c074802501fa27a415f848d036614b2013c42d0cbe0e4425f864b0bb21874003893b113a05542ad846f11e603d2012c51302e20034072842d142a0cb432b8383042208040444015885a003432585d90316067432740118cba003432481f90cc2020400a80d7026a00443298025062a06f415a82b302960254048402580f6015c02540118cba192432f800d03f2198425f801501ae009421680010c3a0044322814f0102192c2ec8413084207dc1458275057e15ac2c685cb130e13643ba835f004e04cc4a2832508de0c6c211827f039e224a013c237034e08840ea818d03dd009609a808106e20e7408a83af03c2194a00ac65f0cba00340fc86610102000430e864b0bb200541b8802b01fe0afc19082370472105c03787f30cae116c0688025073e194a012c37103a20f8c1d182bf0ffa0fea00ac4bf00020092008c09d005e1982006c00d0c92000430e865f002a035c01386410536003432480010c3a005406b80270c82053c32f864b0bb207e400880330cc1004625c851f09061f1400e80110321005641d842b085a003432481f90cc2197c000861d0c96) (ReplayFast.packedGroup 5 0x1c403b81d7083a12342c9806d04e9004e001829f000a10b40008809097e144c29180470e66004c068809d028e098c453859d00ae0af2007c0050002000c289842d05c6202425f80470baa03f439989e904c609d404e84890b0616e421f84a90c6a003c00a8093062e0d841418813038500561de88fe801f003c0014011800a10b400085130a46005403c8010802b001400080a50022005c00a4019862e0d840df8282802f00340018049096a232c08082a6802b001430a870b000610b449d889d0032232a008c6150e16003431e86b700060a4c008808b000203342b8401180060a4c0008005085a011c49d889d107a2334131850f03ee107c2ce8193057a0a8c0f48121101616b2001c0030009003e00280010a2610b417188090a46011c17b8295001e0af40cb800a801f00142168001008e16642cd82870b0210ec479804302c900160078749001a003c00286b70002011c00786e900221d92002c00f0002011c3748063001e21ac01e800f002e000402386e902e200140008047001e1ba400a81710666005c0e6826f003a0ee427f85030036072c058803f03c5006e000815b07fe006c0a8809e803b0734060401b8002011c00786e902e20ffc01d83bf0141005e0008047001e1ba400a867f00ba0cda007c00f00be1d1c1b68008802712fc24681ad07c1003e009800f0001004e00a81950035003e023801e800b0f0c27f850309aa220407240038002144c0b48003085a0014009866b0bba0034399866f001e199400b809d087e19dc108801d020205c408f85c0803b21ec4f880e0802f1774335842d0002144c24184b101a2027422184a91056127426b819f061203e4141400f80021ccc33785dd0cd6008406180170cee003c2dd401784de10b40008513090612c44f4809d069e12a4068801d093a068c20f4013885a2074000804700060014006842d0a2605a400980230bee1bb4354840701b6005c04e8437087e0fdc38c402382e2132c0118027055a0bda013c42d0002144c24184b114f6202404e84a91056135426b84fd114e0ee41074023899605c431180cf0f9a27241c48051011a037c315401382d205c41378013005600cc01783a50765004e0b48171085a132c0098297101222744f4834f091a264405988c5119a20f40cf81e7083e143c1c9401389960004010826f02e218d40678023132200e400981bb016a0102002c42d000205a40238669103a000402387a5004e07fc05185ed0daa1b6400286a301b60e2404680f10166134401b4005800200140af80d104ea03c41a288a8804f10b40134005885a11bc1dc806a800719fc00080470dd205a400280028083)) (q (ReplayFast.packedGroup 3 0x1e0018001001a001414f860101d210942148011000e1b1c02680af11ae024410681248027002c00680e900ba000c019802f0bea20cc012801880170034002800f0002000c3578021052e1d04005867500ba004c00886c7019a1fac0c7819f018e10dc15b81de8027000c00786af001619d43a383a5135d002e001800d01d2001414b8001019200843a08601062212fc00581ab0132220408c836909ae082440d8407086e14a4014400b801a001400182970002004400586c68023000c438400f80061d22006c3510007000c0e68001008e001401a800d0022001421680010006202425f8047001e0a7c009802d0062) (q (ReplayFast.packedGroup 1 0x3c000800d000a000c00986750c02144c0058009014a05c40038a150e82004400a843b12ce288200ac001000a144c171829f02490046106802506c1) (ReplayFast.packedGroup 0 0x300be000400186f68003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2285153 : (runProg 6 (evenMask 217) (s2285153,get4 s2285153 0) p2285153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h44 h50 h54 h58 h59 h62 h64 h74 h90 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u38 := (R u62 (R u54 (R u50 Z2770 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2285153 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1075 u69 69),(R (R Z2222 u105 105) u123 123),(R Z3921 u106 106)⟩,⟨(R u71 Z319 71),(R (R Z1388 u89 89) u92 92),Z2487,Z3998⟩,⟨(R Z597 u92 92),Z1597,Z2910,Z4090⟩,⟨Z802,Z1866,Z3473,Z802⟩⟩,⟨⟨(R u1 Z45 1),(R Z1151 u151 151),(R u101 Z2317 101),(R Z3941 u22 22)⟩,⟨(R u71 Z361 71),Z1447,Z2630,Z4034⟩,⟨(R u74 Z685 74),(R (R Z1628 u64 64) u160 160),(R u62 (R u54 Z3178 54) 62),(R Z4111 u124 124)⟩,⟨Z918,(R u101 Z1936 101),Z3610,Z918⟩⟩,⟨⟨Z156,Z1210,Z2389,(R Z3960 u14 14)⟩,⟨(R u90 (R u74 Z480 74) 90),Z1554,(R u50 Z2663 50),Z4053⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z3298,(R Z4132 u106 106)⟩,⟨Z958,Z2049,Z3756,Z958⟩⟩,⟨⟨Z287,Z1230,Z2434,(R Z3979 u14 14)⟩,⟨Z535,Z1577,Z2834,Z4071⟩,⟨Z777,Z1799,Z3359,(R Z4159 u124 124)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R Z3901 u22 22),(R (R Z1020 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1127 u82 82) u94 94) u118 118),Z2267,Z3925⟩,⟨(R u71 Z327 71),(R (R Z1392 u92 92) u123 123),(R u54 (R u50 Z2547 50) 54),(R Z4003 u22 22)⟩,⟨Z628,Z1602,(R u57 Z2925 57),(R Z4096 u56 56)⟩,⟨Z811,Z1870,Z3519,Z811⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u71 Z1167 71),(R u62 Z2332 62),Z3946⟩,⟨(R u71 Z368 71),(R Z1470 u157 157),(R Z2643 u113 113),Z4038⟩,⟨Z705,Z1641,Z3231,Z4116⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),Z3651,Z924⟩⟩,⟨⟨Z161,Z1217,Z2404,(R Z3965 u14 14)⟩,⟨Z494,Z1558,Z2683,Z4057⟩,⟨(R u71 Z745 71),(R u50 Z1726 50),(R (R Z3311 u124 124) u126 126),(R (R Z4137 u106 106) u124 124)⟩,⟨Z968,Z2054,Z3823,Z968⟩⟩,⟨⟨Z292,(R u57 Z1251 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3984⟩,⟨Z546,Z1582,Z2843,(R Z4076 u124 124)⟩,⟨(R Z782 u14 14),Z1818,Z3386,(R Z4166 u124 124)⟩,⟨Z1034,Z2185,Z3907,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1135 7),(R (R Z2275 u106 106) u124 124),(R Z3931 u56 56)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1401,Z2594,(R Z4007 u22 22)⟩,⟨Z637,Z1606,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4102⟩,⟨(R u1 Z828 1),(R u101 Z1891 101),Z3545,(R u1 Z828 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1175 71),Z2370,Z3950⟩,⟨(R u1 Z401 1),Z1487,(R u50 Z2649 50),Z4043⟩,⟨(R u7 Z714 7),(R (R Z1655 u92 92) u94 94),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4122⟩,⟨Z943,(R u101 (R u71 Z1988 71) 101),Z3666,Z943⟩⟩,⟨⟨Z183,Z1222,Z2411,(R Z3969 u14 14)⟩,⟨Z500,Z1563,(R u101 Z2742 101),(R Z4062 u124 124)⟩,⟨(R u71 Z751 71),Z1751,Z3319,(R Z4143 u56 56)⟩,⟨Z979,(R u57 Z2067 57),Z3866,Z979⟩⟩,⟨⟨(R u7 Z303 7),Z1347,Z2467,Z3988⟩,⟨(R (R (R Z570 u10 10) u44 44) u140 140),Z1586,Z2895,Z4082⟩,⟨Z794,(R (R Z1843 u44 44) u164 164),Z3425,Z794⟩,⟨Z1050,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3912,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1143 7),(R u37 Z2285 37),Z3937⟩,⟨(R u7 Z341 7),Z1411,(R (R Z2615 u59 59) u179 179),(R Z4012 u22 22)⟩,⟨(R Z651 u69 69),Z1612,(R u57 Z3117 57),Z4106⟩,⟨(R u50 Z868 50),(R u101 Z1899 101),Z3602,(R u50 Z868 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1199,Z2383,Z3955⟩,⟨(R u65 Z424 65),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2656,Z4049⟩,⟨(R u7 Z723 7),Z1659,(R (R Z3259 u123 123) u125 125),(R Z4126 u124 124)⟩,⟨Z948,Z2011,Z3690,Z948⟩⟩,⟨⟨Z187,Z1226,Z2418,(R Z3973 u14 14)⟩,⟨Z522,Z1568,(R (R Z2827 u53 53) u56 56),Z4067⟩,⟨Z765,Z1773,Z3325,(R Z4149 u56 56)⟩,⟨(R Z995 u148 148),(R u57 Z2080 57),(R Z3897 u14 14),(R Z995 u148 148)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1363 u59 59) u155 155),Z2483,Z3992⟩,⟨(R u74 Z574 74),Z1591,(R Z2906 u118 118),(R Z4086 u106 106)⟩,⟨Z798,Z1854,Z3449,Z798⟩,⟨Z1058,(R Z2218 u105 105),Z3916,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1123 u82 82) u94 94),Z2254,(R Z3922 u106 106)⟩,⟨(R u71 Z320 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 (R u50 Z2490 50) 57),(R Z4000 u22 22)⟩,⟨Z599,Z1598,(R Z2911 u118 118),Z4093⟩,⟨Z803,Z1867,Z3475,Z803⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u71 Z1161 71),(R (R Z2325 u105 105) u125 125),Z3943⟩,⟨(R u71 Z362 71),Z1449,Z2639,Z4035⟩,⟨(R u74 Z689 74),(R (R Z1629 u64 64) u160 160),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4113⟩,⟨Z919,(R u101 Z1938 101),Z3613,Z919⟩⟩,⟨⟨Z157,Z1212,Z2392,(R (R Z3961 u14 14) u22 22)⟩,⟨(R u90 (R u74 Z483 74) 90),Z1555,Z2667,Z4054⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z3299,(R Z4133 u106 106)⟩,⟨Z961,Z2051,Z3757,Z961⟩⟩,⟨⟨Z288,Z1234,Z2435,(R Z3980 u22 22)⟩,⟨Z538,Z1579,Z2837,Z4072⟩,⟨Z778,Z1813,Z3382,Z4161⟩,⟨(R Z1021 u92 92),(R (R (R Z2142 u10 10) u58 58) u170 170),(R Z3902 u22 22),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z2270 u106 106) u124 124),Z3926⟩,⟨(R u71 Z328 71),(R (R Z1393 u89 89) u123 123),(R u54 (R u50 Z2548 50) 54),(R Z4004 u22 22)⟩,⟨Z629,Z1603,(R u57 Z2926 57),(R Z4097 u124 124)⟩,⟨(R u1 Z814 1),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3522,(R u1 Z814 1)⟩⟩,⟨⟨Z88,(R u71 Z1169 71),(R u62 Z2335 62),Z3947⟩,⟨Z386,(R Z1471 u157 157),(R (R Z2644 u113 113) u123 123),Z4039⟩,⟨(R u7 Z707 7),Z1652,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4117⟩,⟨Z926,(R u37 (R u7 Z1971 7) 37),Z3661,Z926⟩⟩,⟨⟨Z163,Z1219,Z2406,(R Z3966 u14 14)⟩,⟨Z496,Z1559,Z2692,Z4058⟩,⟨(R u71 Z746 71),Z1727,(R (R Z3313 u124 124) u126 126),(R Z4139 u106 106)⟩,⟨Z969,Z2055,Z3824,Z969⟩⟩,⟨⟨Z293,(R u57 Z1253 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3985⟩,⟨Z551,Z1583,Z2850,Z4078⟩,⟨Z787,Z1831,Z3388,Z787⟩,⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z2188,Z3908,(R (R (R Z1046 u5 5) u22 22) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1137 7),Z2276,(R Z3932 u56 56)⟩,⟨Z334,Z1402,Z2600,(R (R Z4008 u22 22) u106 106)⟩,⟨Z641,Z1607,(R u62 (R u57 Z3106 57) 62),Z4103⟩,⟨(R Z833 u145 145),(R u101 Z1895 101),Z3546,(R Z833 u145 145)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1177,(R (R Z2378 u106 106) u126 126),(R Z3951 u106 106)⟩,⟨(R (R Z410 u10 10) u137 137),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u50 Z2650 50),Z4045⟩,⟨(R u7 Z716 7),(R Z1656 u94 94),Z3247,Z4123⟩,⟨Z944,(R u101 (R u71 Z1997 71) 101),Z3668,Z944⟩⟩,⟨⟨Z184,Z1223,Z2412,(R Z3970 u14 14)⟩,⟨Z503,Z1564,(R (R (R Z2748 u113 113) u118 118) u125 125),Z4064⟩,⟨Z754,(R (R Z1762 u106 106) u114 114),Z3321,(R Z4144 u124 124)⟩,⟨Z982,(R u57 Z2070 57),Z3868,Z982⟩⟩,⟨⟨(R u7 Z305 7),Z1353,Z2468,Z3989⟩,⟨(R (R Z571 u44 44) u140 140),Z1588,Z2902,Z4083⟩,⟨Z795,(R (R Z1844 u44 44) u164 164),Z3427,Z795⟩,⟨Z1051,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3913,Z1051⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1146 7),(R u37 Z2291 37),Z3938⟩,⟨(R u7 Z342 7),Z1412,(R (R Z2616 u59 59) u179 179),(R (R Z4013 u22 22) u56 56)⟩,⟨(R u74 Z679 74),Z1614,(R u57 Z3118 57),Z4107⟩,⟨(R u50 Z880 50),(R u101 (R Z1904 u69 69) 101),Z3603,(R u50 Z880 50)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1205 u22 22) u56 56),Z2385,(R Z3956 u56 56)⟩,⟨(R u90 (R u74 Z469 74) 90),(R u62 Z1504 62),Z2657,Z4050⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),(R (R Z3260 u123 123) u125 125),(R Z4127 u124 124)⟩,⟨Z950,Z2029,Z3696,Z950⟩⟩,⟨⟨Z189,Z1227,Z2420,(R Z3975 u14 14)⟩,⟨Z525,Z1569,(R (R Z2829 u53 53) u56 56),Z4068⟩,⟨Z768,Z1787,Z3327,(R Z4150 u124 124)⟩,⟨(R Z996 u148 148),Z2122,(R Z3898 u14 14),(R Z996 u148 148)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1364 u59 59) u155 155),Z2484,Z3994⟩,⟨(R u74 Z576 74),Z1592,(R Z2907 u118 118),Z4087⟩,⟨Z799,Z1859,Z3469,Z799⟩,⟨Z1060,(R (R Z2219 u105 105) u123 123),Z3918,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1124 u82 82) u94 94) u118 118),Z2256,Z3923⟩,⟨(R u71 Z321 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 (R u50 Z2497 50) 57),(R Z4001 u22 22)⟩,⟨(R (R Z621 u5 5) u14 14),Z1600,(R u57 Z2923 57),Z4094⟩,⟨Z804,Z1868,Z3491,Z804⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1163 71),Z2329,Z3944⟩,⟨(R u71 Z366 71),Z1450,(R (R Z2641 u113 113) u123 123),Z4036⟩,⟨(R u74 Z696 74),(R (R Z1631 u64 64) u160 160),Z3211,(R Z4114 u106 106)⟩,⟨Z921,(R Z1957 u118 118),Z3644,Z921⟩⟩,⟨⟨Z158,Z1213,Z2394,(R Z3963 u14 14)⟩,⟨(R (R u74 Z488 74) u106 106),Z1556,Z2679,Z4055⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),Z3300,(R Z4135 u106 106)⟩,⟨Z964,Z2052,Z3820,Z964⟩⟩,⟨⟨Z289,(R u57 Z1248 57),Z2439,Z3982⟩,⟨Z540,Z1580,Z2839,Z4074⟩,⟨(R Z779 u14 14),Z1814,Z3384,(R (R Z4162 u56 56) u124 124)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3905,(R (R Z1022 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1129,(R (R Z2272 u106 106) u124 124),Z3929⟩,⟨(R u71 Z330 71),Z1399,(R u54 (R u50 Z2560 50) 54),(R Z4005 u22 22)⟩,⟨Z631,Z1604,(R u57 Z2927 57),(R Z4098 u124 124)⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),Z3524,(R u1 Z817 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1171 71),(R u62 Z2341 62),Z3948⟩,⟨Z387,(R Z1472 u157 157),(R (R Z2646 u113 113) u123 123),Z4040⟩,⟨(R u7 Z710 7),(R (R Z1653 u92 92) u94 94),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4118⟩,⟨Z928,(R u37 (R u7 Z1973 7) 37),Z3663,Z928⟩⟩,⟨⟨Z164,Z1220,Z2408,(R Z3967 u14 14)⟩,⟨Z497,Z1560,(R (R Z2694 u114 114) u124 124),Z4060⟩,⟨(R u71 Z748 71),(R u50 Z1728 50),(R (R Z3316 u124 124) u126 126),Z4140⟩,⟨Z970,Z2056,Z3825,Z970⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1254 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3986⟩,⟨(R (R Z567 u10 10) u140 140),Z1584,Z2858,Z4079⟩,⟨Z788,(R (R Z1839 u44 44) u164 164),Z3390,Z788⟩,⟨(R (R (R Z1047 u5 5) u22 22) u53 53),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3909,(R (R (R Z1047 u5 5) u22 22) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),(R u37 Z2278 37),(R Z3933 u124 124)⟩,⟨(R u7 Z339 7),Z1403,Z2606,(R Z4009 u22 22)⟩,⟨Z644,Z1608,(R u62 (R u57 Z3111 57) 62),Z4104⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z3550,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1182,(R (R Z2381 u106 106) u126 126),Z3952⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u50 Z2651 50),(R Z4046 u56 56)⟩,⟨(R u7 Z720 7),(R Z1657 u92 92),Z3257,(R Z4124 u56 56)⟩,⟨Z945,(R u101 (R u71 Z1999 71) 101),Z3670,Z945⟩⟩,⟨⟨Z185,Z1224,Z2414,(R (R Z3971 u14 14) u106 106)⟩,⟨Z515,Z1565,Z2806,Z4065⟩,⟨Z758,(R (R Z1763 u106 106) u114 114),Z3322,Z4146⟩,⟨(R Z992 u148 148),(R u57 Z2074 57),Z3895,(R Z992 u148 148)⟩⟩,⟨⟨(R u7 Z306 7),Z1355,Z2470,(R Z3990 u106 106)⟩,⟨(R (R (R Z572 u10 10) u44 44) u140 140),Z1589,Z2903,Z4084⟩,⟨Z796,Z1852,Z3445,Z796⟩,⟨Z1054,Z2201,Z3914,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1148 7),(R Z2299 u173 173),(R Z3939 u14 14)⟩,⟨(R u7 Z343 7),Z1413,(R (R Z2618 u59 59) u179 179),(R (R Z4014 u22 22) u124 124)⟩,⟨Z680,Z1620,(R u62 (R u54 Z3166 54) 62),Z4109⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1932 101),Z3604,(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨Z141,(R (R Z1206 u22 22) u56 56),Z2386,(R Z3957 u124 124)⟩,⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z1521 u14 14) u22 22) u26 26),(R u50 Z2661 50),Z4051⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1672 1) 37),(R Z3262 u123 123),Z4130⟩,⟨Z952,(R (R Z2034 u38 38) u56 56),Z3752,Z952⟩⟩,⟨⟨Z191,Z1228,Z2421,(R (R Z3976 u14 14) u56 56)⟩,⟨Z529,Z1571,(R (R Z2830 u53 53) u56 56),Z4069⟩,⟨Z775,Z1788,Z3328,Z4152⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3899,(R (R Z1017 u82 82) u92 92)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1365 u59 59) u155 155),Z2485,(R Z3995 u56 56)⟩,⟨Z577,Z1594,(R Z2908 u118 118),Z4088⟩,⟨Z800,Z1864,Z3471,Z800⟩,⟨Z1067,(R (R Z2220 u105 105) u123 123),Z3919,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1126 u94 94) u118 118),Z2258,Z3924⟩,⟨(R u71 Z322 71),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z2503 57),(R Z4002 u22 22)⟩,⟨(R (R Z623 u5 5) u14 14),Z1601,(R u57 Z2924 57),(R Z4095 u56 56)⟩,⟨Z808,Z1869,Z3500,Z808⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u71 Z1165 71),Z2330,Z3945⟩,⟨(R u71 Z367 71),(R Z1469 u157 157),(R (R Z2642 u113 113) u123 123),Z4037⟩,⟨(R Z702 u94 94),(R (R Z1632 u64 64) u160 160),Z3226,(R Z4115 u106 106)⟩,⟨Z922,Z1958,Z3645,Z922⟩⟩,⟨⟨Z160,Z1215,Z2401,(R Z3964 u14 14)⟩,⟨Z493,Z1557,Z2680,(R Z4056 u106 106)⟩,⟨(R u71 Z742 71),Z1712,Z3310,(R (R Z4136 u56 56) u106 106)⟩,⟨Z966,Z2053,Z3821,Z966⟩⟩,⟨⟨Z290,(R u57 Z1250 57),Z2444,Z3983⟩,⟨Z541,Z1581,Z2841,(R Z4075 u56 56)⟩,⟨(R Z780 u14 14),Z1817,Z3385,(R Z4164 u56 56)⟩,⟨Z1023,Z2170,Z3906,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1132 7),(R (R Z2273 u106 106) u124 124),Z3930⟩,⟨(R u71 Z331 71),Z1400,(R (R (R u50 Z2565 50) u58 58) u178 178),(R Z4006 u22 22)⟩,⟨Z635,Z1605,(R u57 Z2928 57),Z4101⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),Z3525,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1172 71),Z2359,Z3949⟩,⟨(R u1 Z398 1),(R Z1473 u157 157),Z2647,(R Z4041 u106 106)⟩,⟨(R u7 Z713 7),(R (R Z1654 u92 92) u94 94),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4119⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),Z3665,Z932⟩⟩,⟨⟨Z181,Z1221,Z2409,(R Z3968 u14 14)⟩,⟨Z499,Z1562,(R (R Z2697 u114 114) u124 124),(R Z4061 u56 56)⟩,⟨(R u71 Z749 71),(R u50 Z1732 50),Z3318,Z4142⟩,⟨Z976,Z2057,Z3854,Z976⟩⟩,⟨⟨(R Z296 u69 69),Z1341,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3987⟩,⟨(R (R (R Z569 u10 10) u44 44) u140 140),Z1585,Z2894,Z4080⟩,⟨Z790,(R (R Z1842 u44 44) u164 164),Z3424,Z790⟩,⟨(R (R (R Z1048 u5 5) u22 22) u53 53),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3910,(R (R (R Z1048 u5 5) u22 22) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1141 7),(R u37 Z2281 37),(R Z3934 u124 124)⟩,⟨(R u7 Z340 7),Z1404,Z2613,(R Z4010 u22 22)⟩,⟨(R Z647 u69 69),Z1609,(R u62 (R u57 Z3112 57) 62),(R Z4105 u106 106)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u101 Z1898 101),Z3551,(R (R (R Z859 u82 82) u89 89) u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1187,Z2382,Z3953⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R Z1497 u94 94) u125 125),Z2655,(R Z4047 u124 124)⟩,⟨(R u7 Z722 7),(R (R Z1658 u92 92) u94 94),(R (R Z3258 u123 123) u125 125),(R Z4125 u56 56)⟩,⟨Z947,(R u101 (R u71 Z2000 71) 101),Z3689,Z947⟩⟩,⟨⟨Z186,Z1225,Z2415,(R Z3972 u14 14)⟩,⟨Z519,Z1566,Z2824,Z4066⟩,⟨Z764,Z1765,Z3324,Z4148⟩,⟨(R Z994 u148 148),(R u57 Z2076 57),Z3896,(R Z994 u148 148)⟩⟩,⟨⟨(R u7 Z312 7),Z1358,Z2478,Z3991⟩,⟨(R u74 Z573 74),Z1590,Z2904,(R Z4085 u106 106)⟩,⟨Z797,Z1853,Z3446,Z797⟩,⟨Z1056,(R (R Z2217 u105 105) u123 123),Z3915,Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1149 7),(R u101 Z2311 101),Z3940⟩,⟨(R u7 Z344 7),Z1414,(R (R Z2619 u59 59) u179 179),(R Z4016 u22 22)⟩,⟨(R u74 Z683 74),(R Z1627 u160 160),(R u62 (R u54 Z3167 54) 62),(R Z4110 u56 56)⟩,⟨Z917,(R u101 Z1933 101),Z3608,Z917⟩⟩,⟨⟨Z155,Z1209,Z2388,Z3959⟩,⟨(R u90 (R u74 Z478 74) 90),Z1553,(R u50 Z2662 50),Z4052⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),(R (R Z3263 u123 123) u125 125),Z4131⟩,⟨Z954,(R (R Z2035 u38 38) u56 56),Z3754,Z954⟩⟩,⟨⟨Z285,Z1229,Z2424,(R (R Z3977 u14 14) u124 124)⟩,⟨Z531,Z1572,Z2833,(R Z4070 u106 106)⟩,⟨Z776,Z1791,Z3353,(R Z4158 u56 56)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3900,(R (R Z1018 u82 82) u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1366 u59 59) u155 155),Z2486,(R Z3996 u124 124)⟩,⟨Z579,Z1595,(R Z2909 u118 118),Z4089⟩,⟨Z801,Z1865,Z3472,Z801⟩,⟨(R Z1072 u69 69),(R Z2221 u123 123),Z3920,(R Z1072 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2285153 ok2285153)
