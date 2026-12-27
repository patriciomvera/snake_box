import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2480165 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001415) (lf 155653) (lf 155653)) (lf 127004935774371) (lf 5436416009) (lf 16040960235)) (node (node (lf 95118293049477) (lf 17047060606) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 62127843418129) (lf 679987)) (node (node (lf 30238650327059) (lf 17047249022) (lf 30238650327059) (lf 30238650327059)) (lf 34638307581975) (lf 68725718556749) (lf 141304359002305)) (node (lf 999903581552459926) (lf 140200686117023) (lf 1876069) (lf 3309887))) (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 468396903785332744) (lf 647245) (lf 13429788191944845590604)) (node (node (lf 1695903) (lf 105565330604086) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 14698569875) (lf 8523800631)) (node (node (lf 12416360585) (lf 15034081376) (lf 12416360585) (lf 12416360585)) (lf 9076653868811560468630) (lf 1135030266232406172) (lf 3350935)) (node (lf 12013838499) (lf 106115691389105) (lf 1892455) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 11544100904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 163834346455083) (lf 1925315) (lf 62129856929839)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 1466419) (lf 1108007568553951430) (lf 68727732019293)) (node (node (lf 33537051025429) (lf 16912449620) (lf 33537051025429) (lf 33537051025429)) (lf 12752142506) (lf 140202699579551) (lf 3227927)) (node (lf 10773348927598900822020) (lf 1630403) (lf 7047274597) (lf 3244397))) (node (node (node (lf 110510650499205) (lf 139649252048936) (lf 110510650499205) (lf 110510650499205)) (lf 130303739076749) (lf 15906611405) (lf 1144045712428351662)) (node (node (lf 46731190509587) (lf 1695939) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834789) (lf 4501428942933745877018) (lf 572024230805094494)) (node (node (lf 2214846487) (lf 139653278580836) (lf 2214846487) (lf 2214846487)) (lf 69823350956087) (lf 140752589668560) (lf 3195179)) (node (lf 125906229436549) (lf 1026932878649893058) (lf 7584161833) (lf 12080701492)))) (node (node (node (node (lf 548883) (lf 15301640199) (lf 548883) (lf 548883)) (lf 100617059360931) (lf 110514274869385) (lf 16040943787)) (node (node (lf 918828891648401540) (lf 13087703092) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 101553310987325458780586000) (lf 2023603)) (node (node (lf 10671546515) (lf 117661166649416) (lf 10671546515) (lf 10671546515)) (lf 531454995955236886) (lf 105180088500219139439820828) (lf 141304291885248)) (node (lf 53330676293661) (lf 17114325167) (lf 486445941139456068) (lf 3211591))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 876623) (lf 139104127590605)) (node (node (lf 2214731785) (lf 12214460470) (lf 2214731785) (lf 2214731785)) (lf 97318524526761) (lf 6241820741) (lf 17114783959)) (node (node (lf 101165137297544) (lf 15436734566) (lf 101165137297544) (lf 101165137297544)) (lf 106115288719529) (lf 69825498701855) (lf 3326217)) (node (lf 15235113123) (lf 106115624272048) (lf 4353927054535982366758) (lf 3293533))) (node (node (node (lf 581639) (lf 11274838056) (lf 581639) (lf 581639)) (lf 11745452195) (lf 5436448837) (lf 69826438324327)) (node (node (lf 5570207763) (lf 117660629778496) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 1108007568553853078) (lf 68727664771132)) (node (node (lf 51131384569877) (lf 126458199326806) (lf 51131384569877) (lf 51131384569877)) (lf 104465551409306) (lf 53332690051105) (lf 3211553)) (node (lf 99517413499043) (lf 55530505183301) (lf 62129454243913) (lf 3309935))) (node (node (node (lf 11342585993) (lf 1409091) (lf 11342585993) (lf 11342585993)) (lf 1062946280693907596) (lf 1695823) (lf 508967238281003088)) (node (node (lf 46732801187861) (lf 14362894422) (lf 46732801187861) (lf 46732801187861)) (lf 32988906012692) (lf 14967070931) (lf 572022031244836926)) (node (node (lf 4228112411) (lf 16912449648) (lf 4228112411) (lf 4228112411)) (lf 69823216672799) (lf 7181475939) (lf 3178801)) (node (lf 8412526040113757855876) (lf 56630687899719) (lf 128108608659625) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 917511) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 128107132035269) (lf 62129722712165)) (node (node (lf 647199) (lf 12080283700) (lf 647199) (lf 647199)) (lf 16040583343) (lf 941365585509941392) (lf 135255098540210)) (node (node (lf 14429708439) (lf 13422690376) (lf 14429708439) (lf 14429708439)) (lf 135802505339063) (lf 139103322218701) (lf 3187075)) (node (lf 1335331) (lf 9371810785588483047582) (lf 130307497681093) (lf 3162443))) (node (node (node (lf 11074084997) (lf 10469670940) (lf 11074084997) (lf 11074084997)) (lf 128104984289417) (lf 12175328519692063703106) (lf 1135037413930598604)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 97318390276241) (lf 414377900465750036) (lf 16577650871)) (node (node (lf 10671595675) (lf 16913129596) (lf 10671595675) (lf 10671595675)) (lf 12953526453) (lf 105784551419033653416149022) (lf 3211535)) (node (lf 55528088969251) (lf 1153027620231119024) (lf 9076870068535266394310) (lf 3277151))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 97318390292645) (lf 7315497029) (lf 110621361574202983892762670)) (node (node (lf 12013707411) (lf 12885819456) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 794711) (lf 17181941996)) (node (node (lf 121506572230797) (lf 125359358771296) (lf 121506572230797) (lf 121506572230797)) (lf 68723570810909) (lf 123710025212113) (lf 3178789)) (node (lf 95119098552453) (lf 55531042021381) (lf 57731273269289) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 1695916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 909391) (lf 1007735)) (node (node (lf 12147925139) (lf 15302418532) (lf 12147925139) (lf 12147925139)) (lf 101167217918116) (lf 1810525) (lf 141304358756543)) (node (lf 6375858207) (lf 12953575607) (lf 106993846205060452603936802) (lf 3195197)) (node (lf 30239724216359) (lf 7896134315035445444742) (lf 128108541542568) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 17046683655) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 8560226109437932765320) (lf 62129722662989)) (node (node (lf 1302673) (lf 126455917625396) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 5704933395) (lf 974935)) (node (node (lf 7896026205551422750854) (lf 1695828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651925158) (lf 1135030266232520908) (lf 3260675)) (node (lf 3422904355) (lf 35738289143856) (lf 8707908163813707907236) (lf 3293515))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 1925325) (lf 1135037413527748780)) (node (node (lf 11879456909) (lf 138550679928886) (lf 11879456909) (lf 11879456909)) (lf 797232803100295312) (lf 52232641372183) (lf 8389615707)) (node (node (lf 14698143899) (lf 15033172052) (lf 14698143899) (lf 14698143899)) (lf 12819259547) (lf 140202833862871) (lf 3326223)) (node (lf 55528088969221) (lf 581699) (lf 9076870068535266164902) (lf 3228003))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 130303739125925) (lf 15906513101) (lf 140203773452463)) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 794697) (lf 2089087)) (node (node (lf 120956816408716) (lf 139653010145376) (lf 120956816408716) (lf 120956816408716)) (lf 1423205656064065564) (lf 1153045214564942032) (lf 3211559)) (node (lf 125905424130181) (lf 125907840344261) (lf 7047258185) (lf 11275395112))) (node (node (node (lf 95117487743109) (lf 15302230116) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 1958095) (lf 1007699)) (node (node (lf 12147925125) (lf 1597552) (lf 12147925125) (lf 12147925125)) (lf 101167217803412) (lf 68725718605853) (lf 1153061708849987774)) (node (lf 14966579355) (lf 106115691372719) (lf 15772475619) (lf 3326269)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 7449976939) (lf 1105999))))) (node (node (node (node (node (lf 286725) (lf 14362402902) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 3837283095438648967176) (lf 15906726115)) (node (node (lf 112710479093893) (lf 100067638165556) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 62128917192777) (lf 549504032302579762)) (node (node (lf 47832446984211) (lf 13422420040) (lf 47832446984211) (lf 47832446984211)) (lf 279253416822489110) (lf 51132995575837) (lf 141304358772929)) (node (lf 35736342749213) (lf 12819292335) (lf 59930162520133) (lf 3350935))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 468400752277372936) (lf 630851) (lf 139104127639781)) (node (node (lf 1695919) (lf 12214362166) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 981902380672499858) (lf 7986798647)) (node (node (lf 101165137297544) (lf 15301640271) (lf 101165137297544) (lf 101165137297544)) (lf 106115288719541) (lf 1826911) (lf 3178761)) (node (lf 15235063971) (lf 141300197744825) (lf 4353927054535982596166) (lf 3260753))) (node (node (node (lf 73735) (lf 98967321215016) (lf 73735) (lf 73735)) (lf 11745468587) (lf 1925339) (lf 69826572574823)) (node (node (lf 936845489248239752) (lf 12885549120) (lf 936845489248239752) (lf 936845489248239752)) (lf 3691421747) (lf 999917328870719638) (lf 68726792364093)) (node (node (lf 51131384569883) (lf 17046683732) (lf 51131384569883) (lf 51131384569883)) (lf 12752142490) (lf 8265145767599913156766) (lf 3277079)) (node (lf 95119098552483) (lf 1728707) (lf 57731273498697) (lf 3309933))) (node (node (node (lf 11342520453) (lf 12081004596) (lf 11342520453) (lf 11342520453)) (lf 792728653582860428) (lf 14832738445) (lf 62129856946225)) (node (node (lf 46732801122323) (lf 688195) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 14967087323) (lf 572024230805094462)) (node (node (lf 4228128799) (lf 15435956326) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 140752589652176) (lf 3244331)) (node (lf 8412526040113757855906) (lf 918844288368394372) (lf 62129453998121) (lf 12214255623)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 128107132035271) (lf 15772442795)) (node (node (lf 385041) (lf 109963242962996) (lf 385041) (lf 385041)) (lf 16040452267) (lf 123709085556937) (lf 1859795)) (node (node (lf 12282159251) (lf 123158724870216) (lf 12282159251) (lf 12282159251)) (lf 531458844581478422) (lf 139103322218715) (lf 141304291655872)) (node (lf 53330676293649) (lf 17114325151) (lf 486445941139456036) (lf 3227975))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 745539) (lf 139104127590573)) (node (node (lf 3288473609) (lf 13893025846) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 6241820693) (lf 17114783927)) (node (node (lf 12349259912) (lf 917583) (lf 12349259912) (lf 12349259912)) (lf 12953526455) (lf 69825364451415) (lf 3244301)) (node (lf 8338730055520019054755) (lf 1153027620231119024) (lf 128108608643271) (lf 3162463))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 15772016811) (lf 6241787981) (lf 69826438291503)) (node (node (lf 3025491222364862709779) (lf 123158187999296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3691405331) (lf 9076798001593970114710) (lf 68726725247036)) (node (node (lf 3394471143134332141580) (lf 14362214486) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 35738221977629) (lf 53332689952801) (lf 3244321)) (node (lf 125905692565667) (lf 55531042054213) (lf 62129454243881) (lf 3342703))) (node (node (node (lf 13490069641) (lf 1597612) (lf 13490069641) (lf 13490069641)) (lf 1062944631225090188) (lf 663631) (lf 508967238281003056)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 29140413874196) (lf 14967070875) (lf 141304358953151)) (node (node (lf 6375596059) (lf 17046683760) (lf 6375596059) (lf 6375596059)) (lf 11732417495893667069982) (lf 6778806307) (lf 3260721)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 128108608430249) (lf 1597447)))) (node (node (node (node (lf 1597573) (lf 1106032) (lf 1597573) (lf 1597573)) (lf 8486322021408760414342) (lf 128107132035209) (lf 68727060930667)) (node (node (lf 647215) (lf 117659824472116) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 1728595) (lf 2023543)) (node (node (lf 14429905047) (lf 138551887888456) (lf 14429905047) (lf 14429905047)) (lf 100617327796375) (lf 123709890863261) (lf 3195139)) (node (lf 2617548835) (lf 1581121) (lf 130307766132933) (lf 3195211))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 1695949) (lf 1135037413930598572)) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 1761367) (lf 1144050110474928310)) (node (node (lf 10537361555) (lf 17046683727) (lf 10537361555) (lf 10537361555)) (lf 12416622761) (lf 123710025195735) (lf 3244303)) (node (lf 55528894275619) (lf 140750441873584) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 1122313) (lf 11274977320) (lf 1122313) (lf 1122313)) (lf 97318390292621) (lf 7315628109) (lf 140203773485287)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 712777) (lf 17181941980)) (node (node (lf 121506572181645) (lf 126458870415456) (lf 121506572181645) (lf 121506572181645)) (lf 1423172670715232284) (lf 141302345490653) (lf 3195173)) (node (lf 125905692598437) (lf 97926090784102505085681668) (lf 7584161893) (lf 10469212167))) (node (node (node (lf 1207006482650996740) (lf 1409108) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 1712335) (lf 974947)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 101167217918100) (lf 68725987057755) (lf 140203773386943)) (node (lf 3468267126628559306774) (lf 12953575599) (lf 15504023779) (lf 3244349)) (node (lf 56628540153895) (lf 8486430125394151096454) (lf 128108541313192) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 17046757502) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 1044945627757707400) (lf 68727060930637)) (node (node (lf 1433745) (lf 12080513076) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 6107586579) (lf 974903)) (node (node (lf 10134659209) (lf 14362001487) (lf 10134659209) (lf 10134659209)) (lf 9076653869361651925142) (lf 1008927827197264028) (lf 3285391)) (node (lf 3615787041520735256611) (lf 35738289143840) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 11074183301) (lf 10469900316) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 1794255) (lf 1957999)) (node (node (lf 14026940557) (lf 139650191573046) (lf 14026940557) (lf 14026940557)) (lf 864788446912544912) (lf 122609976631495) (lf 8523833451)) (node (node (lf 14698111123) (lf 15301640276) (lf 14698111123) (lf 14698111123)) (lf 12819194011) (lf 123710025162911) (lf 3178773)) (node (lf 55528894275589) (lf 680003) (lf 9076870067985174806694) (lf 3309923))) (node (node (node (lf 9740205138888510980100) (lf 126455112319016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130303739125901) (lf 14832738501) (lf 1144045712696983758)) (node (node (lf 7748434236364146507923) (lf 647235) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466531) (lf 1794139) (lf 69827243663455)) (node (node (lf 990878240020267148) (lf 126459138850916) (lf 990878240020267148) (lf 990878240020267148)) (lf 1564735) (lf 123709958095056) (lf 3227943)) (node (lf 99517413499013) (lf 112713432342661) (lf 7047258153) (lf 1409031))) (node (node (node (lf 95118293082253) (lf 15436447846) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 1712209) (lf 1007667)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 68725987057749) (lf 1153061708313116862)) (node (lf 12819095703) (lf 106115691372703) (lf 15504007331) (lf 3211583)) (node (lf 88859811084653856798556166) (lf 44535120453641) (lf 7449960547) (lf 1695879))))) (node (node (node (node (node (lf 548869) (lf 15033171975) (lf 548869) (lf 548869)) (lf 127005338443943) (lf 114912455614661) (lf 15906726059)) (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 62127843385361) (lf 2023651)) (node (node (lf 47832447049751) (lf 13893173320) (lf 47832447049751) (lf 47832447049751)) (lf 531458844581576742) (lf 68725718556701) (lf 141304224555201)) (node (lf 53330676293663) (lf 12819292319) (lf 55531981545509) (lf 3178821))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 468400752277356552) (lf 745549) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 13087719478) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681310224) (lf 51132995624981) (lf 7986667575)) (node (node (lf 10067542152) (lf 15302516836) (lf 10067542152) (lf 10067542152)) (lf 101717107974313) (lf 69825498701915) (lf 3211529)) (node (lf 11476983971) (lf 141300197744817) (lf 4353927054535982596134) (lf 3342673))) (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (lf 11611234467) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 1204243) (lf 13893107776) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 1108007568553951382) (lf 68727664902236)) (node (node (lf 33537319477269) (lf 123159664394326) (lf 33537319477269) (lf 33537319477269)) (lf 12752076954) (lf 9371954918371161129118) (lf 3326231)) (node (lf 99517145063587) (lf 1859779) (lf 57731273498665) (lf 3211631))) (node (node (node (lf 13490004101) (lf 12215222326) (lf 13490004101) (lf 13490004101)) (lf 1062946280693907620) (lf 15906480269) (lf 62129856913457)) (node (node (lf 29139004465157) (lf 1597524) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 14832853203) (lf 572024230804963390)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 1859683) (lf 3260715)) (node (lf 8412490009117514285188) (lf 1026932878448541828) (lf 7047028777) (lf 12214919222)))) (node (node (node (node (lf 1106053) (lf 15435874311) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 114912455614601) (lf 1071986469458690218)) (node (node (lf 647185) (lf 12080242740) (lf 647185) (lf 647185)) (lf 12819226791) (lf 114912724066449) (lf 1859763)) (node (node (lf 14429642899) (lf 125357748158536) (lf 14429642899) (lf 14429642899)) (lf 105015777091751) (lf 123709890977949) (lf 141304157438144)) (node (lf 10625756950164884652048) (lf 140200551833775) (lf 468429893160960036) (lf 3293511))) (node (node (node (lf 4630814725) (lf 10469629980) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 876611) (lf 130307497500845)) (node (node (lf 5435957257) (lf 12214501430) (lf 5435957257) (lf 5435957257)) (lf 106114751783081) (lf 5704818709) (lf 16577781975)) (node (node (lf 12349243528) (lf 1695856) (lf 12349243528) (lf 12349243528)) (lf 12416639145) (lf 69825364451359) (lf 3326221)) (node (lf 1351717) (lf 140750441922744) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 15771984035) (lf 7315529805) (lf 110620845065368920025317422)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 5839167561) (lf 141304224653533)) (node (node (lf 86322065875085) (lf 138552827412566) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311925) (lf 53332555735073) (lf 3277089)) (node (lf 125906229436579) (lf 55530236715013) (lf 7047274569) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 13423181896) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693858444) (lf 647239) (lf 508967238012370992)) (node (node (lf 10182981046450943836164) (lf 15033983072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 32988905898004) (lf 14698569883) (lf 141304358887647)) (node (node (lf 4228112407) (lf 139654889193596) (lf 4228112407) (lf 4228112407)) (lf 11732696719620923834398) (lf 7181492323) (lf 3326257)) (node (lf 25841275035683) (lf 98531217821735768159698950) (lf 128108474212521) (lf 1105987)))) (node (node (node (node (lf 1204359) (lf 16912449543) (lf 1204359) (lf 1204359)) (lf 8486322024707362447494) (lf 1044949476249747652) (lf 68726792478821)) (node (node (lf 9961593105864873607174) (lf 123157382692916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 5839167571) (lf 1040503)) (node (node (lf 118209782145171) (lf 139651399532616) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 139103322218653) (lf 3227907)) (node (lf 2885984291) (lf 35738356260913) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 1679555) (lf 1067481769849749676)) (node (node (lf 2951695242168969035784) (lf 126456051843126) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751733905) (lf 6376054855) (lf 8523849851)) (node (node (lf 14698127515) (lf 17047347326) (lf 14698127515) (lf 14698127515)) (lf 12953526441) (lf 140202833862875) (lf 3260687)) (node (lf 29139809902597) (lf 1597507) (lf 8781695141208057757862) (lf 3342687))) (node (node (node (lf 22541129293829) (lf 117659019165736) (lf 22541129293829) (lf 22541129293829)) (lf 130304007577771) (lf 14027432133) (lf 131407411994799)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 1499315) (lf 794709) (lf 16980476124)) (node (node (lf 86321998758028) (lf 15033303136) (lf 86321998758028) (lf 86321998758028)) (lf 1423205656265465908) (lf 141302345490641) (lf 3227941)) (node (lf 99517145063557) (lf 97926681079912863791333380) (lf 62129454227529) (lf 10470088732))) (node (node (node (lf 1207006483456303108) (lf 14362706006) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 4228259887) (lf 1695943) (lf 974899)) (node (node (lf 10537312389) (lf 15436636262) (lf 10537312389) (lf 10537312389)) (lf 828761849185206420) (lf 68725718605909) (lf 1153061708850118878)) (node (lf 10671579287) (lf 12953575583) (lf 15772459235) (lf 3277117)) (node (lf 56628540137507) (lf 8486466157489704943750) (lf 128108407095464) (lf 647175)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 1044949476249747592) (lf 68726792429645)) (node (node (lf 1695889) (lf 138550545711156) (lf 1695889) (lf 1695889)) (lf 35737416572945) (lf 14698602707) (lf 8523800679)) (node (node (lf 12416376981) (lf 14362992726) (lf 12416376981) (lf 12416376981)) (lf 9076626847213796245654) (lf 1135030266232520860) (lf 3293443)) (node (lf 11208532131) (lf 35738289045536) (lf 1062975421309026468) (lf 3178833))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 1925327) (lf 62129856929895)) (node (node (lf 11879456905) (lf 12885450816) (lf 11879456905) (lf 11879456905)) (lf 864788446912512144) (lf 122609976533143) (lf 8523833435)) (node (node (lf 981871590655615122) (lf 15435874388) (lf 981871590655615122) (lf 981871590655615122)) (lf 12013887643) (lf 140202833862815) (lf 3227925)) (node (lf 10773132748219717271556) (lf 811075) (lf 1908841) (lf 3342691))) (node (node (node (lf 9731907717) (lf 11275206696) (lf 9731907717) (lf 9731907717)) (lf 130304007577765) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 1695811) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 6376104027) (lf 69827243663423)) (node (node (lf 120956816359564) (lf 15301738596) (lf 120956816359564) (lf 120956816359564)) (lf 35738356211759) (lf 140752589668572) (lf 3309863)) (node (lf 125906229502117) (lf 125907571875973) (lf 57731139051561) (lf 1409159))) (node (node (node (lf 112710479126669) (lf 1409136) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 62127843418185) (lf 811091)) (node (node (lf 810733704834072708) (lf 16913031292) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638307680295) (lf 68725987057741) (lf 1148553160883421374)) (node (lf 14966579351) (lf 140200686117047) (lf 15772442787) (lf 3244351)) (node (lf 88859811120685952352403462) (lf 4899528713) (lf 8255299691) (lf 688135))))) (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 128106595147973) (lf 16040943843)) (node (node (lf 918820095555379332) (lf 12080144436) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 62128917192721) (lf 2023635)) (node (node (lf 10256777031044682629126) (lf 13422461000) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 531458844581576726) (lf 68725718491165) (lf 141304291885280)) (node (lf 35736342732817) (lf 17114325175) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 745551) (lf 139104127639725)) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (lf 11216124826914795094032) (lf 46734814781461) (lf 17114783975)) (node (node (lf 12349259924) (lf 15435874383) (lf 12349259924) (lf 12349259924)) (lf 12416639157) (lf 69825498701911) (lf 3227913)) (node (lf 12013854883) (lf 141300197695665) (lf 4353900032388126785574) (lf 3277149))) (node (node (node (lf 319495) (lf 105564391079976) (lf 319495) (lf 319495)) (lf 15772000427) (lf 1679437) (lf 69826572574767)) (node (node (lf 1543675923) (lf 12885590080) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 1108003719927611542) (lf 68727664902204)) (node (node (lf 51131384602653) (lf 125358687682646) (lf 51131384602653) (lf 51131384602653)) (lf 11946770586) (lf 1843297) (lf 3178785)) (node (lf 125905424130211) (lf 1613893) (lf 7584161895) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 12886310976) (lf 110512261111941) (lf 110512261111941)) (lf 8707655931444491223180) (lf 8707854109071898083468) (lf 62129856716849)) (node (node (lf 46731190509573) (lf 14362001475) (lf 46731190509573) (lf 46731190509573)) (lf 32988906012708) (lf 14832853147) (lf 572024230268092478)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 69823216672815) (lf 6913040483) (lf 3309867)) (node (lf 8412526037914533249156) (lf 1630279) (lf 128108608659657) (lf 12885426183)))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 128106595147913) (lf 1941613)) (node (node (lf 253959) (lf 13893009460) (lf 253959) (lf 253959)) (lf 16040452263) (lf 123709085524113) (lf 1728691)) (node (node (lf 12282224791) (lf 126457259802696) (lf 12282224791) (lf 12282224791)) (lf 105015777091735) (lf 139103053766813) (lf 3162371)) (node (lf 10625756967207516225564) (lf 140200551833759) (lf 486445941139210276) (lf 3342663))) (node (node (node (lf 10000343173) (lf 13892812828) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 876635) (lf 139104127393965)) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (lf 106114751766697) (lf 51132995510293) (lf 16577781943)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 69825364418591) (lf 3162383)) (node (lf 29139809902627) (lf 140750441922736) (lf 131407143297191) (lf 3244383))) (node (node (node (lf 1368199) (lf 11274936360) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 6241755205) (lf 110621361578709332567638062)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 1482931) (lf 712789) (lf 140754468831452)) (node (node (lf 121506572230805) (lf 139652339056726) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311901) (lf 436900847076114464) (lf 3326241)) (node (lf 99517413531813) (lf 55531042086981) (lf 7047274537) (lf 3187075))) (node (node (node (lf 13490266249) (lf 1409103) (lf 13490266249) (lf 13490266249)) (lf 1433647) (lf 778319) (lf 508966138500743216)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 101716973625493) (lf 999920078253867162) (lf 141304358887615)) (node (lf 6375596055) (lf 11732696719070564040734) (lf 6913024035) (lf 3178813)) (node (lf 30239321546787) (lf 127008023060679) (lf 128108541542600) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 16912539772) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 936859236700815496) (lf 68727060930661)) (node (node (lf 1187975) (lf 125356405981236) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 6107603027) (lf 974951)) (node (node (lf 118209782210711) (lf 688207) (lf 118209782210711) (lf 118209782210711)) (lf 7010591510958326464662) (lf 139103053652125) (lf 3252619)) (node (lf 6644080675) (lf 35738221944865) (lf 1062977070778040484) (lf 3260747))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 1794253) (lf 1135037413930401964)) (node (node (lf 9731940489) (lf 12214730806) (lf 9731940489) (lf 9731940489)) (lf 864788446912544936) (lf 52232641470487) (lf 8389615723)) (node (node (lf 10671579283) (lf 14362001492) (lf 10671579283) (lf 10671579283)) (lf 864792845495992488) (lf 123710025195679) (lf 3293455)) (node (lf 55528894308389) (lf 565315) (lf 9076843046387410583718) (lf 3195235))) (node (node (node (lf 40134925950981) (lf 123156577386536) (lf 40134925950981) (lf 40134925950981)) (lf 95119232770189) (lf 14832771277) (lf 140203773485231)) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 696393) (lf 140754468831452)) (node (node (lf 120956816408724) (lf 138553498501216) (lf 120956816408724) (lf 120956816408724)) (lf 1423205656265465884) (lf 141302345474257) (lf 3309861)) (node (lf 125906229469349) (lf 97926681115943859833552900) (lf 62129454227497) (lf 11274616839))) (node (node (node (lf 86321394720901) (lf 15033794656) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 1827023) (lf 1007715)) (node (node (lf 12147990677) (lf 917571) (lf 12147990677) (lf 12147990677)) (lf 99517749035156) (lf 51133398294557) (lf 1153061708850118846)) (node (lf 12819095707) (lf 17114341567) (lf 15369789603) (lf 3309885)) (node (lf 56628540203047) (lf 1646665) (lf 1925227) (lf 1695751)))) (node (node (node (node (lf 873787397950718084) (lf 11544002588) (lf 873787397950718084) (lf 873787397950718084)) (lf 468400752277372964) (lf 1044949476249731208) (lf 13429788193594314408012)) (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 14430134419) (lf 8523800663)) (node (node (lf 12416376969) (lf 15033172047) (lf 12416376969) (lf 12416376969)) (lf 9076653869361651826838) (lf 1135028616763637916) (lf 3326211)) (node (lf 11476967587) (lf 35738154827808) (lf 1062977070777794724) (lf 3211601))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 163830319898658) (lf 1794243) (lf 69826572574827)) (node (node (lf 14026940553) (lf 13087801408) (lf 14026940553) (lf 14026940553)) (lf 864788446778294416) (lf 135804116066455) (lf 2072701)) (node (node (lf 1286173) (lf 917588) (lf 1286173) (lf 1286173)) (lf 104465551409306) (lf 140202699612375) (lf 3211543)) (node (lf 10773348921001831055364) (lf 1614019) (lf 62129454243941) (lf 3195245))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 130304007577741) (lf 13758931085) (lf 1144045712696787118)) (node (node (lf 29139004465171) (lf 1597519) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 6376087635) (lf 69826438225983)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 1153045214564942032) (lf 3326247)) (node (lf 125905692565637) (lf 125907840311429) (lf 7584161865) (lf 12080021511))) (node (node (node (lf 112711552868493) (lf 16912842876) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 62128917192781) (lf 811059)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 68725987057693) (lf 141304359002337)) (node (lf 14966841503) (lf 140200686117039) (lf 8634112179769926238370) (lf 3277119)) (node (lf 100616656707747) (lf 44535120437257) (lf 4501501009324950700074) (lf 1106004))))))
set_option maxRecDepth 524288 in
private def p2480165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa446284f10d7e16043188443130e180428c86c50d6a235426788c90d5214e437e86f507120e2c2ab80a505622cb2599c82516630d444c04b2f83a615cc2cd4b2d80f62c522ccc1d30ae61662595c4f11619287e18d8319021e287a594c17b01492c9e27284e309812aa634a8aa8964b1ab41f785730b621324591c63b13750de61bd837901492c6638186a90a7215842478b18964311e423b88ab10a224a437d835b134d2c7e42589b710392c761df83c10829279e15a89e6871b0e341c780a49637123c2b04b19944a1be24ffc9ff0cb92c5e267856108ee14e429e880301492c5603480c2930f10e44c3422d845a0ea2589c435087e1462588c4830cdd2c3e10286590b65148652782e68a3b148421b851c961b1ad43644b0b81fe148c2624b098c12093a583c1c3160b09141314b03848a06aa580c13302ad2bfe52782e895fb0c1433d86c495f71ad43724af980f6057257bc7cf0e1e002a3c3c7cd0f0d2bd61a886ca95e7081c578c06f04751c9e3e6872695df1a9c2bd869095030f0c36986d109ca2a02576c4c7099212742a24aeb81d2250a574c4ff0d912b9e1a688d48ef71e6c218436f80161c4c3e8877b06dd2b960db85d704492b8e30786d495c30b0c1844adf92b22b7626a894295b70b3c17b4ad98d1616ea56bc0f501de007a56ac06f08352b4e0db899095a306dc4b04acf85660aac0524769854a1da404a47318e620252566c3e91597159c2d14ac981ba0ba2563c0950f3a1f3c3974ac58d360c12561c20706312b060c4839e957f07244404abd83ae0cbc1784abb83ba0bda55cc45f0b392ade08a831c956b1a6c45d47958f2a10c2559c113098d2ac61e585d50b1d2abe0f5821e955b044c18d4aab86b60c62554c69712cd2a9e089832d06352a9606e815c954702140ae4aa186b60a541d44a9f8dae11940ae47a783fe0c623cbc7a70e3710c438d8796953b07ac2d34a9b810a09b24c7c575131e1b3a54cc3dd0b352a5e33b858a952b091c1354a9382260c72548c5730d5a0fbc2f385b6934f1a8c4d34a8f808a011c1844a8d8d5e1ac4545c93d1513133c4a44a2d8d6a28b2543c58b0cee1b1a542c5c503e6087a541c175027917460f985d1044107a616a83710685078e0f1801103d12a062308605088929fe0678a7d89ce04f253dc331136129e634486a706820d0c12381790cba1bea53bc09506de1dfe39a87c70efd29d630b86c68e77002c076870f0f9e1cea537c1df0396007a533c83514ce29a44198a6f107529ce2998a71893a1302537c6ad07de16f441788290faa174c2f08837103a15cc2db8201040a01bc20e841b091e0f74052801f0a76127c2604a6d86c20e62533ca67107129ae4198a69899e20c2533c5c710751e4626b882a8e231c443c8843094cb044c1f784c694c7159c2c54a6187ea17ac1f84a5f868613ac37e4a5d8d6a1b1a52dc6010cbe0a44145834092ef1a841b086430b9625da52cc3bf078a167252bc0ab01520e7252ac5f90bf61622529c17909d61512374c25702b91b9e37486710dcd294633a867b0dc928c61578a30949f19ec3644a4d947e0294525c131070a0d0a51fc243147d28ce1218a329493190c3344a478e021b42522c3ef0995290e2bb8596867f091419f4a418f2610c251fc383068128f629e86f89477073c4d84a39826206024c1c389130528de37f8a358a721aa437c4a29942a28a41a18a3382620292518c1c3046528be12283468e431c843cd49ed86e627b2516c5270dc928ae15480a4945303bc00f82db04920d02513c387063528961bf83810149288e11d819d047928861b8831a943f080c0524a1d848a099250dc34d10fd28661ad8342942f0d0c50ac2dd05b6007a509c1c7047128462b98594941f26444224a0d86960bb2505c1c905ed28260ee8a078c56165a502c1c905e1280e355838f06352806103823893ff1a9c37c49fd87de1ab426345af8b5e1bf24fdc1cf05e127e638283b293ef07fc16b831c93eb159c2e0858c93e7007c4f8c3bf0782106a4f7c2cd05e127b61ba80a493d71a2418f49e988e611d420e49e7855a02924f2c1c505e1278e1bb834293c30b4417849df883a106c22a83e493bb0d3c36549db8d5213124ecc2d313af03c417949d590fa0abc46849d38c561b424e8c1d30bda08da3b0c7d10ec1273e0e78878939b0ccc19a888491cb239400f49cb8ffe246405249c98dfe232a3b2c7c70ec9271e2f6833303ae08e24e2c1790279270e04a84310e6227063e88792937f15cc2f485b2937b190c33549bb8a461b824dcc1f30b4926de289850d088926d60eb89b09367141436449b1859e0bc24d7c6a30b4a19fc18449ad89e21b124d5c78f0e73025439087389353069410b49a783e60c124d2c1ad05cd268e3518976934306dc173499f80a6030a4cec0f705e5266e03d826c933306241cd43ab865e0eaa4cbc4a10d21265600580950e261f44398471780161c5c38a499385860ba24c8c2c305d5263e2858511088926361e7898b801610c438a89898f9a1e524c3c4430a3d261619a83b293070e2c052498181d20ba24bfc095054e1da639787cf0ed125f619d826892f7067c12789798882007a4bbc1f30b4a19fc182497583ee19142d2497392e6134426c890892e72514269890a92e324dc268893892df25bc4ad85c712b925be2e985c112c5) (ReplayFast.packedGroup 6 0xcac1d44b6981ea018c0914b3d848a007a256c0bd0081025e04b84ad142f135c436479b80161c7c3c1879b0f7a10c42b884970d051d3e30086050dee1a241a044ad8e9e025c50b84ad114e13c459e882316af0d445a6c0e915fd2cf645587e5114a2d3445588a5136e1f941238b3d14f2098c3078625035a22dc55888b2895b285c3a7809709ae0b0c2568b31105512b626b88d90fe624142568b4d85560acc4f68b80895b135c48288d9136e1fcc1238b3d14f2098c3078625035a244448685d3132212b42c74b199706089258bc68d0b392bd6297852b138529e64db8247167a09a250bc09713ff135c460474f812e1a1a390c4310e421d3a1d1c3a30129261e35486fc8d0f135c26a890a8aa307bc0cd43a38e5e1f3c3a3409795ea0e8c04b440996f209a21d1c5510746219443e82c3169a0b0c43887dd10d613c44db8409052a1a1c42085e1130e07cc43d89ff0d6a220438183770d4e194c37b49ff8d8a185c43c8b6f16a9261e1848305044603fc1ad8053142e0492343c8710fba0ab415a833500de0294095811116a9102620486b511021c0c5a9440989e20b0c34388410d8a183c30b887916aa21c443589b70aea1f745b78309060a03fc1ad83af142e154c20481248d0f0cd4037812b01fe0ea41ad830687470e8c2a8c69b16be2ad43f288ab16310e8e1d182b30d0e2e2c35f898709e20abc53c82ab0aa22da45ab45518e062c5c2a889ff0df52da616184cf16d22e345988b510faa02925a8c8330a8e14ec40e8a67106604445a84b8b874213245c54b5196a2130a343c4f107460abc3438a79925a22ac4288b1f05861c0c49a86b50d8a185c4928a791713133c48e4a7988ea11dc26180ff061207ac0f98a9112511a1e1d182ab05662e242788687014a2e3c3818a7914791a1e3f78686971f029456b8131120223e41a286b504a20954362861714b329644784b89874a0e8426489ed163f11dc239856089930134025812a87470e8c26484f107520ebc19a87030aae154c58f8b5790462e2445d4b1f899e1afc5c3898705862da45c686b50586151c27886c90d8a0d4430b8a67163e20cc5ab8836971b2cc441f4b69966220ea5abcb51098603fc08f8309083a07cc2f3883896a30f9c1f78839145307cc32185a889930e8c26487ef0ff61a1e5a889b7029e091c1a244098986103c204859489931afc28683a3075e155c5ab83a9066a154c38184f1099e2e3c5148475125a22ac4288935123a0b0c35a86c50c2e2494261811f023a2e32261c4c30d0e1322514cb6901ea28a25c7c3bf07860f044748417023e130a5c6c12513d203fc2f3830903e624a25b4c9b7048e0d141a08151026204cc50a8263006229bc01f8125082e107c08c83ef0be12d5e0358b5687471afc16f8b6907462e2c00a804d001a012c07e812497171afc5c389ec97130d4458643a38a2614341d187ef0ff61f945a8844501ba054c4c881ad04da181413147538fa21d4a5b8c6ad07de13221d1c2df0d7e2da4278837713da24d445586b505860e8c36280dd02a6183c5b882ea970f10cc21d851e87470d6c23b847311561584161830707462e1607f812696d3123c03580c316ae01ec03c84e30ac20e8c095812d019a03f204bc09716d12e0e029812496df07ac0f98a9110f5285e0a780f5142d0cfe2f38594812f2bd404b8b6f067e0aac35f8b611626147426a88071703029456bc131068a09141298ad702a90cfe5118af50d7e025c5b7833e96ff0a641508b7d86da1dfe3bf80948e6b1f1c39a4b7b8972169a5b7c0970d7e1474159806b00f6030c1d783a908ae1c1c28c84e509ce138c0aa811d13b62daa04bc35b012e2dbc511c4d5100d025e35f851d1626025c04d82b300d601ec06184570a32139c0aa80ef01ea007c51180dd09aa2dac4588857058626440d681b704c625444d381a51522254a511c3350386288c51882630bd626a25bcc60f0d892dde0d68990956b1a5455a4b75836e21e25b4c4d510ed0cfe589851d16d203bc0a780f5003e285419f4b69962614745b28b6916e7118428c4b71835a09b25b7c6bf16c227b25b6c2c3134d2dae26a84cf12892da65b08b130a3a2d9428c846302aa2d9e519826896cb139c5b18155010228525b1c4e706852d86219843b0a312d7e34c869b115d2d76161830496b701ec0aa4b5986b62bec40d89ec96af030c231807b0a3d0f961df83e496ab133c43a4b5386ee0eba5a8c04d009604925a7c4cf115d2d36598881e969706dc5314b49968a20fa5a3c13f0a3d2d161a88b4381d2264a5a0c2c313412cb62b9859695eb2cb442388a105be0cdc57a80e9104a037443388c5117e2cd4289850d088a04b4093806501fe0b0c34d87e9117e0c1c1ad8247167f28541a04af5966a0b0c4338b3f1682118430788c5117e13c431284450a1a2bd44124b3f967e219a5a0c8cd167306dc1754b2d91421a6c59688670fd2231445f8b35167e03a441285130a1a01bc2228b39048e285404081d104d52cfe16187e9118a22fc174899106a206b441285130a1a1114123826b167b02040a88b3b942a0d1a59cc2c3118a22fc06e80e9104a1434092844501fe091c183835b0681160e2c18682894f19f4253858c966f04342624b2d90ce231445f84f10c1e118459688cd0c4a11143658351104a143459ac4d511952cb6230860f10ce)) (q (ReplayFast.packedGroup 6 0xf041fa43f187820fc2109c04f04250fce1e083f296130a2c5844a7f829e29fa529c47714a52e763218b518ace16925a4c4cb12392b561be87030761299e38189898a7215723cdc35103cf141458641098212079c5a6882e8dd31ab41f785b083cf1ba45bc81090dd2025c5d58b490d6a079c411835113651c561f78ad483cf133c26a84d70d6a0b0c59887d3104e20b441588351066299c41d81e7176220745a8871501d6038c25586c50d92186c309861705ca1e6c41b8367175e07ac0f98a9110711c5635a82c31662079c414899105d206b438a86c50c1e09b41328243048e0294247807f0ab614cc2224715858620b441387d30d6a13d428086c313120d9c5ce847b176618fc321871497671b84519c5230ab5262616186b50dc6269c31f87158e2a26245194bb185860cd41d4835b13da0c14183806903d603fc1198b7702452ebe184821f0442041c05587430e6b1cd404a4bab8cea1a6c598882296931ba408484d516922d4c3818835168a22c23cdc305134e07bc3cd4b49969222ea5d2c6ab0df92e6616382c5036a1c5a3bfc6e30cd60a643bf4a3389ea28ca38ac7b90e2a0bac0da81af036e002c2b88b8789321a0a3bfc6e10cd605c4150877f06d52c76058866c938310c44e087ac8e271c4c0054b0581661da252cc05f04651dae26a88b08213025c084847308ee156c3b54a338a0210c23b5c4d5124104263748b790211110632186e2876b1abc34841098dd2025c3b583af07520cd45c38703021109be1de868283cf0da4183816f15f5042616f826f02120f0c2208013003a229442583b514b2264406e815702620294121826503ce135c26788d911d228cc4fe85e7023e27c2519c2130cb60a4a3f5c2410aa10ed603d8af916ee09b2137c4d7175609bc4528ba484df135c3078ab50d7e0b0c5cc843508820ed43f588df11f2240442588d90c621ad42f08ad709ea14042558991035a28cc12d8345026202941378b0506d22e7423d855b163a148c2f386e10c8623d25d6c5db0bc225725d5cbab091e23645d24b9d8cd219bc31f82a113852e665cc8b9d16ee05725d5c07b15f204840614b878ed6025c5d58b8702112eae5c38ba4973f13ec3624b8789aa23b2582c3050dc607ac31d829294b306b452c4a6f8796163a3b5c0970ed61ba24becad7095e163a3b5c6bf13da01ec57c876b02b2037407780f512fa183c582807b0ed62e7c03d876b035a2e1c17588a5116e19fc53785e10b1622ca5cfc1ad141d2e562e98858960b2c5458381d308b2007c2208630949b0b5452646e98dd22e7a50ac4fb0d911ba63f48b05012e22fc3748b9514292cfe2bb81aa8dd31ba404b86bf167d2ea633f858a974f0d442828afe8e1f002c0df870f0f9e1d422d7c5af06412c165828b9e967f135446587e9118a0e1c1c183850e122cfc0524b058fd2231445f8097160a04245d2cb9914292c1646886e90fd2231445f809707060e14052807b160a2be43b5860f01ba03bc0d68a6f119a174c5d1c58b174319fc1754b9f904a2d361a88b338a0a2d32374c8a105861ba45994b3b88b2030a374c8a1167622fc3f486e9173e2e561298b94973f1fa445f8097142b28540ae4b6781fe07ac1844b3f89ae158c24788c0942b03bc07a801f142a2cf61228340821304245828b3d0102095c59f4b3d96ce0562582c07b15f209a407780f516791ba616187e9118a22fc04b8b05173a06b437482ea960b1fa445f809716092e760848a331733020412d8b3e946705645198262960b01ec57c80dd01de03d44c8801f035a2c12084c26d00f60422374c0dd02ba1ba45cac081167d04261368265153602041218245048e2854052801f088a04c407781090942036a59dcb951142025c14187e9118a22fc59d80a500f60ac457c8159108e037409a833b132206b40db826b119a18b43128444967705dc0ac825301022cea5cac8a1172a1fa4462809717321afc3844b9b8a461b925cccb8713052e5e247855a8f2710c432687930fa21f125cac35b0d36025c59a84cf0aba2324291853915f623525c3c07b15f21dac5bbc0dd16ed1dae0ac833b04c506063b587c70e99025e35f84f1012e06044338b87103e14741a88b95012e06044db8866972b1c0c5868880970f26dc5bc83a703d2053c2678127022621d24dbc37106560eb20c0c09703022e1c4db41178d62045c18d4b8796f20acc15582af0d7e2e1c16f832b14460dc45ca80a4947b1aac51e4b95821e0cac51182d506860c6c18b81370d5e0844093801101f92e4e27186f8972311842318268971f0d443644b57809a013c40d86ab0641288e00a804d001a012c07e8122936f06042788b571049060604b8a23136e060423a8477099e24745c6c113098506061958b7905560acc1b883ad0aa606045c5c0a514f30b54026804f062d06060878181029e049a52cc1b714b126de04b8a23118a22fc4db8b61118a288c53c8283117e26dc04b84f1171601ec46887e9117e0b541238387068e23540998ad70c1e185c1358a6f11992e2e3f488c5012e0e140524b8380de04b253cca23118a22fc4db809714f22d8616a8b13848e0d0253cca23012e13c453c860f15ae0e1c46a4ad78d6a1b1253cc7e9118a22fc53c4a23812e2cd45c18a2305560acc35f8b61014a0de45898ad697072cd45bc8096970306dc4ae4b7986e2) (ReplayFast.packedGroup 6 0x29163568a4498df18f42d14c6d81020102635c2250326088a634c2f103ba21fa633c1fd044530ae60e8c2b18cb18643dc4c638f8a1942563c66b0cde09f4563848898c319ac62fc63b0c193176498801d0026006c43548e19232238262dc62f18ad31663148c57925a0074009801b003d30ee61d887c98ab218c317862717f5314e34d888298a30a7c4334c4f86d20d9c3984ba3836e2e8a626c1b10b15312e3b883589893087c01282228c831c4c38b87310c821e52623c2d305ed3116166832305e5310e380870512b127264e488d4988325ac37f8954987f11ac238866c987b12243374c3b8c56257261cc3c3078a1a423bbc00b0eed30de3828954986b0d6c2204c058d5a179c6024c3391022584618c62b0da930be3d68530985b058c0b286e4877711c423786e084df0eec1374c2b983a163c1e787b8984b21446124c2983b60be2613c6190f293096009801d00361efa611c75b03f93086321869d0dc1307e1f785ba983b18442b4858a983719b42a586e6983318fc308866a867f0f6419f4c178c461b52470c01311c130561d983ad06f62b3a5fcc8c517f12f8e0098be298270d8c1b2871c9823159c2e2858a97f7223c5fd4c0f8c021972606c8ab003a004c00d884a98170a341084c0983ba0bc2603c5b10b6e0a3c32f4c0587de15cc54885b1051e197c1078601033a165a601c0e301d6262a600c3cb0b192ffe23d855e88831a7422042678176099a5fec6a303e617142b385a695b32b642654beb80262faa5fdc01d0036004c3ff4bf9803a006c009882897eb130c26386ed17e92fde168886a97eb1a2c2d84bf385a603cc1794bf189861314028849d093e00741e14bef8a462fb61f384c297d7006c00e87bc97d30fbc2d88be78d1613025f2c29f07392f8e00e801b0f9d238600e88e097c31ec429849ab88da26ac1f64bdf8b36165c22e83e297bb026415c4bdb8d4e194c2d84bd992a2176c42b4bd7909e21244ca4bd582ea035408c4bd380f6098a5e8c29b0c26270a5e7c6b515f60e6c1cc86c902ca137429880af0e721ed25e6c6530af218325e5c5630de2156a5c5c2b105522e2a5e4c2d5048a070c0ff81ab0d0a0c7418c810f0706029403482b104652f1e1b8832b178a0ea41558acf021e2f0a5e2c2af066a0ea25e1c2d5062e0c6c3578341048a08425e0c2dd1626006a5decbbd12412efe24780c2977b134448e4bbb86760e94134434985aa0e1c1a44bb985ba0b6c21f4bb7858a0b1c38b4bb58d2a2aa410587c6976723a41a14bb182620e141a24baf85aa0e1c1a04a6180be030a520c2ab05662402516c689068526a642c861710b924064f680a502620d1247ec6cb0d8e13e428386b70f2923b627388ed11f30b6c1a348f5903a06dc41b48f185860c1a476c43f11d20b741a345b58b6a1a142dc48e9827610fa472c919048a091c00988e180361f7246fc35b06ee28b449a48bf848609143d980a4810f00e404348a595ee1c5c3a887950c3a06fa00fc813003d222640388be90d7205c452484b8fca2222414c7e910d51ffe3f0884a8fbb1ffc47247d5900620a23e8c80f0fa11f3e3ea87ce8f9b202c3e647c790361f1a3dfc7d90f7d1ef63ee87bc8f771fcc3dd48d9807a0f8a3fcc47514c111163fd84448f071fe43c143c180a20f023f7c04f13510fd623a83f487e311d41f843f388ea0fca3d9c7fb0f650fb623683ec87d711b41f543ed87720fb21f5c3b907d511163f78444803b007422240138026111200dc01b0889007e47c801e917f23b400f48a591fa007a444c8a5003d21ae45f801e9097222400f482991d2007a3e8c8f5003d1f3e414801e8f9b23c400f47c79202007a3dfc84b003d1ef6435801e8f77236400f47b391c2007a3c1c8df003d10fe21f801e87830f0400f43c38786007a21ac435003d0efe1df801e878b0f1400f471f8f061c7a3bcc7830ef11db63c1876c8ebf1e0c3af47458f061d12396c7830e591ca63c1872888631ecc21840958f660252005c7b300151ea63d987a88f1b1ecc3c647198f8e1c623d1c7c70f451e663e687988eb71f343ad47558f9a1d523a0c7cd0e811cf63e6873c8f171f343c547338fa21cca3dcc7d114811c4e3e887128f6f1f443df47718fa21dc2397c7cf0e5d1eae3e787aa8ae31eec2b847998f7215c239bc7bd0ae11cce3db857088631e6421840958e6e0252397c72f01291c76399809480171c7400547198e32002a38fc71f00152c962f38b2496cb10fc5b24b7f8ae60ed252dc29f16fd287e1968a1e8f2711c43c949f188f2296a4efc9f113bd28f61c78a3c931f0f144c74a9f8a2e2a7a4bac6a312e92c3e3538b0e8b3317a42cc4a958c4e2a525d5c5c114c529861e08a60947f0b5451f4a0b85a2282a4e3c06f138d07f602381fc83f3011c0fc41fb808e07ea2b8c3bd0ae1193e238864e87ab0edc1ea464d88e21932328c4710ca114c6237853087af0edc1eb43d3876e0f4a02dc04300b50fb602483ec87d701241f5448988d61222083c045020d2dae1c38ba4940b0b4450243e3877e0f8a038c04b00e1124623984908233013408c49a9850e26a210ac04f0429084602782108cbb11e432e420f809e083a10bc04f042d25c65b589708a8b11dc2a244a38786128a1f0c3bf07c1196e23c865a8cbf11e432f466188f219822bfc3c50afd150e23b854287eb))) (q (q (ReplayFast.packedGroup 6 0x36662f68d989b2717b46c94ab38d622aca669c2db19a532de1698cb6867f15cc19f49ab809226aa5dacbb515692ade3588ab698b71ac46d54c598c4e316a621c62318b1272662189c897b715e45ed4beb90e22faa043c45f010d1fe602887f887eb01441fa43f380a20fca6e9c15d02ae020409987c69b8724d40098dc298670d34619896c977f01ec5df4c6f892e126438f8c6e9ba306941084c6f8f1e1dec1f58c6e9b9f172c6e6c29f043d170e2b385c31801372e07c8dc983aa0bd26e3c247068d371631386d083cb079417b4dc3926a007400d87c69b832c6c1f94dbf8c4e1b5a6dec0790062094406144bd897a105a6ddc17f09d215126c0c373068e067c1274bb382760b7400c800f08862ecc6c083469b731a142cb4db786e20b5418c4db5852a19ba52cc1d114b136ce3078d0c99db17a46764db18c461b42189c68f0626132a1f8c05107e136be16a820307060c626d6c68f098136ae24f8115099536a6099815a879b0f241e6898a9b4f0c740bd83189b0b20dc07d8d849b4b0e1c37b4d89887236226d1c033046536860e281d50785367e026804f0639367611a80310475017e158805f1b37074411e47a785ae1e9a6ccc06707ba10626cbc6430c2e16fc3354d958d3a0d8c32586e29b27019c6c8c1d90479363e35a84409b1b07140ea87c69b171f544f2c2d113c93626221851a9b0f185c52e4d858f9a03cc41b4d8386b61b926c0c289049d35fe025804f047535f630b8d7b8ace16fc2c54d798c2e2b5a6bbc69d17392e7e30b8b9e9aeb11e423b86f49ad710cc23984751ad610526b9c5350df12e3e35a84ff171d35c6038812a9adf049c017812a9adb00441084d6b80660f926b4c2d70781359e11a80bd047135961a8834b11a52ba635a8ae8956f0b6455b4d638ae607640e383c10b6d3586167834297c720bc5f14d5f869a27ae14f8398862f27ac18b45b98d5a17ac1f785b89abb0a2414681aa98e31aa46384ab988ca2ae24f0c1cd13c1275e169833113ad356e35b86150d8d356633e858884e3174c1618b4113220d5c07180eb0ee61dd438b8765183a07bc2b5819b043e09c41204d5783d608ca651c5691945355632185a4863f0cd415a82ad06f20294087831e9aa7185c3654d5195fe06cc0dd80df114935363538d4c9a4f13e46934d1f86a20bb417380df01ca19ec1628a4f0e2e1b1c27c85071a3d27e619a82af13f12e861e380dd174216323c2caf70f0a0f4a6a7c4ff0a430d442904d4d8cb20dfc37b4a01865a28026a5c32d021e04aa6a4c75b0e39351e5db8d409a8b0c7434789da87db100c26983ec9a8719fc4d049818696260269ec1b303762edc69e4d4181be0ba269fc1b30e2d34f617480df0e25118e0ab815508c6022269dc573152233143744d39815602b43374d3786fa0eb267bc4e3172633dc37a4d239a461b1a69ac10307d21c5c0cb85a69a6707cc2d44d3185860b9a5e8c2a30c362f42697c1f103de26525fac3ef17e934b630b866a9a570d843508b5c9a4b0b0c69283989a5313cc693c6b90d913496182821b05cd348e33b85889a432ea41734b4b8c2e2d2a687cd0f0b11347e30a87949a3b06dc2c74d1b8bae06dc10f4d1998ee06b41764d1786c60d944e14d138c26344a68ac29b17a2270c689c6b70d8d3446323863f13852e661768b9905d12926017803b0471172624185c914912b2e2df869d0c862b2a5cec5bf17392b3634f86431599343e33b86c49a1b0f1c2c44d0b85ae1abc10583209a13110433b85a2822f130c2638aed0d1e05fc08b4d0787d216a267dccfb0b29341635d8d04984f18446134d058d7a270a66fc58d00a6337a681cc4b0e61340607f84c299ff15e43484cfd8d7a1b82608c1b7182133ee01f83e299f3120c2f1866c99ef0dfc32e4cf5856a0eca679c361088133c622d859e99df072c0ef897899db15cc2db4ceb86be06141cd426f84de2a3c38cc309060a1c640b68743020d338e1438ce299d306ec1754ce799ca21ac59ec2db1679339616e8133068533863508ce099c706941274ce185860d841834cdf878e105a510c2d5144133761f5878b0f29336e30c86111315336606b8118834f1a2434685b10b7617ac0d3820e99af19ec3714cd5859a0c9c18e4cd3849a06aa668c2d705b20efa667c2c905961c4a666c6c50d6e1ae43bd4ccb8cae1bda664c6b5198f0d8435086e4998b0a3c1074cc389ea1b22660c2f305f20b4c16881dd197f07843de4cbd903e2fcc3de4cb1907203ec6584cbb904603ec4254cb9822a127c4fe4cb781e60bda2fdc5fb0d0532ce0448cb2991b247c6464cb592160fbc4a24cb381e60572658c83901e61f424cdc2b3133532be1d683b305662892656c0fb01e61f72655c27d04ee087a654c2770f25329e2b48588994b087c0f5831899471e542b5871699431f4c41389c2993f13ec5864c9d8e2e1dcc1a94c9b8ad2306431f8299047e17fa64cc29706c60e6264bc7950f16270c29783ea992b02040ae4c938d5e15ec10585b2992306b42c74c8f835e1c4a646c80511d6270a645c2950cd532260cb8682990f18fc37147978f2e1422642c83501e603ec4444c838a02320630d86c498ff0b4c4254c7d951e1f8a63dc79d091131e623584710cd131362b58c4c98ef15cc2f3859698eb21bc3ed8869138531ce49188ef1012270a638c49d0d21) (ReplayFast.packedGroup 6 0x300c2f08017002228bc1228e27052a317c0e4825d0386068c0d68ac705b631ec4a1889112821a541a0835b05060e7415e80c108ce0074306863b0dc6306c33d893905d614545524c7b9806005c0088a2f048a389c14a8c5f039209740e181a3035a2b1c16d819118f625b444f834105060af40538e65003a183431d881911fe1784335866d0c32399c28a8e698e161b42733cdbf02ba1c2c06e854705d619fc163858d07a20f2c3cfc7130f3e1222732c5170da931ee63d8e6386b62cf272ec1131caf133c4a64c7b9806178414a8c5f035a2e840e48225008630fc10f869504ba070c0d18ac703220e741cc8a5718f618ec32386431cae23ec44e8e5d03fa39864c888f11cbf03ac07181611a5d39763ac875d1856025435e8c2c9caf389c1228017002228bc16d8191027e0d041a3828302ee0af470d80c105f618340fe801d0eb2119c6254c7b987e307434a866b1bae1b8c60d86190cee1af42c683b707961c4463d4c03802e004451782451c4e38cc14a8c5f039209740e181a3035a2b1c16d8191109e212442187d710be216442988610ba61a541a0835b05060af460e80c108ce0074306863b0cd61b8c30c867b0d7a300c1754c5f9742005c0088a2f048a389c71982db04d6183c712895f12da317c42f8a2b02620d1a62fc6950ba623ec49788150cde19ac323864312ca15ec0d581eb0416088c62488b9015a0d84182830b073a333c0b0873097432b1c00b8011145e09147138e3305b6234c46a88cd06820d1c1ad81771456211c7128269052a0a0c15e80c104d607242e98695117a230c469813f110a06dc60e8467003a2e842be8c5e974319ac37186190cf61af4173871b0eea0d5a233c51708ce2e840ae4ac7802e004451782451c4e38cc0c8813f07262904583826904c607247128263035a09a43078941102a23ec44e895f10be176c7238d1d0cfe350c1e882eb06ae038c3bb454b8dca0a7c1ce8d1b044a19bc0588c2d07fe11242a58ac69ca7226c5d6835b12d6395c5d788d11ca622da72dc35b0db21a5472d8709110a2b5c14f839d09e219bc57d847b0a96148c2af88949cb71a5435a888d110e0d6c1c98ad714ba0d4c57d86e30eea137431f8e19089e1c6a72bce0f06e222ec71f8e571321396656986c51caf0374278815c9cab38a444d4e53869a394634d8d249c9f0d344504e279c4e2cf2726c2011bb5392e14a8a41108e0d341a0835b073128ae00b8b07056228aa723c26904c6183c0d6858a941f283c4214e4186b63854421885f1c52211a70ac35b1c821f7c4438897113a221444c8d8f0d2e159c44f839d070e220c4d389a312ea07cc165863d0616058470a4e41836e39044af4b8190ba2e0444d4e45913638a44684e419abe2332716c35b1c820e1c7168e2f90b221746bd885a9c5b38b47178e3711a138be71784f102ba03747238e451c93226c4c888b69c8f22644c888b49c8b357c6bd88969c5b38b442f4e419c723904721ce4312ba2eac4b14e439c7622646af88ce9c77363c71d4e4192d2257c6bd89649c7f1b1433b86b50b16258271ec34d14b938ee46a8d5f113d38e642c885f10ba35f442d4e37919e22145a588cc9c5b234c4b4829f1c5938d642e88611b1e216a719c1cb1c4609aa717ce2f1c6238cc42f829f12d138ce1a686ca9c63226c14f88429c5f38b471488971106210c54288989c5b217c45c895f150a2592715c857053e2552711c6251c4538a61a683989c4f091400b8011145e0b6c042807b003a27b44c1857d11f205dc52683911aba0a44130860c9c4b18bc313801c9c4718b400e4e219136110444c4e1b8506386a2dfc5bf1c3e256c2e5895c9c3f17142eb89628b7f216442e85bf10b5387612282db002e35741318e1b94820e4270cc6170b1d385e36884610da538562388731012a1c4c3e48c49053e193a709c2cf05e538461a5839f07360bb4173829d1826382e0728bb6945f04d45dc8a2e9bf71dd41a94df18eb207f2550c64308822a843354bf3827e2fcc7058dfb05e603ec6f888649c1f0ddc1a04e0d8a2a1b4a6fdc13f17e6382c6fd8c7e9c170be417882d11975382608488ac9c0f093447c4e0581ea212a701c13502b13806040826c9bff13544564c7f85a231fa6fec77906a537ee0ed88649bf302543e44df786e6092c1a04df5806e05526f9c097115937c607981c9109537be12182629bdb04d41a14deb8c0a0d02594c04b07660eb414180bd16512cde24f8b36960303c45804de992c20d844594de78cf60b9a6f2c4fd0d95378e0da81af0e2d3786195831a87470e8c0c64ddf8392076c4354ddd94a2269a6edc2db0af6070c5814dd985861a8c0f9830889df04d427745958d1616526ebc5d30cd9375619a8dc180d2048a69ac6a31a692b1e0238ac6992f0ee464b4bc9802e2f22532c6b114c92ece00a8bb299a715f46694639809e01442da463388ea11e42da42bf8c6610e431c42b7856e026c15f477f87761dfa68ac2a31a2934d60228d34958f30fc5634dab80a2370264bc46f192d190623886409ad70d2c56043cd876e0f3267bc44319ed34462388d109a5f011c6974af588de2bd25a5c5cb16951e161db878497eb1a9c5fa4ca1905a32825e4c32d17912f5e3eb8bd69ac717a46b14acd8b7e2b3269dc5e71a75330e35c8cc294b30ac452c43138d120c4a4f4cd6b13d1)) (q (ReplayFast.packedGroup 6 0x4c41ad857d0d7e0b6c0e4826303562efc6ae80c1014e08545d7830d0e120be453f829f002200645da839d0cde19ac2b185f715be1ad456b86e50c8e30b4225854d09ba3232562c4d512b128ce2df824505b6064471681ad177e029c70a499f802e0044517801d167a0d6c2be814f048a389c16d897d081e2e841ff89828977053c4be84091c9a15ec1228e2705b607241358bbf081e0ffc5d0430b8bae06e41e88e1886070c2c33a830287ff029c30b829f0bae064434d839d133e19bc335825d035628cc0f581b9158a119c18582230cf60b2c2c4804502c21b141db844907fe12ec3c24ba1802e0b6c122834113060e2c1a38e270816046c45688830392098c06084d511620bdc53f8bca881f053c4be86170bae102c2048e4d0af61afc713824505b604fc5d08bbf035a0724207889e977f098c0d5828105792e8608d8409013602641c88b3c92fb102c00b8011145e09147138e33112e19060e480f715b512ee27a8640881710240a78017002228bc1228e271c6612ec4be81ad036e23341a68e63081525f61228017002228bc7138e33029e046c25d897d141f0d3469888b711660d3430b8a0f0d8d25f62048017029e231c4be8295021125f600b8011145e09147138e330812233425d88d1029e046c45088bd0fce231c2d081910bae185c4be899101d6038c552c66b0e2630746558c6292fb175c30b897d1321269604b88c689771024726811b1c4e053c423884505860d3412282db06820d6c4d2840b84c60a541cc411b9c9a053c00b824505b6046c25d8e4b0976091400b811b052a00445178e271c660b6c2bd820b035606b45d78409029e102c4ae893b119a258435a834d0bc22974309861b1abe0e7c64c82250d920d9405484f518e5102e25d8245002e0b6c2bd820b035600445178e271c6606b45d78409029e102c49f88d112d60d3435a8bad1a860bb42c684af0d91102e0a78017002228bc12282db0af6082c0d586af023609742058295175e006455282710b760fbc251869093e30d3464f44bb848a005c0088a2f1c4e38cc16d857b041606ac0e481ad175e39340a786bf027e225c44d8843113e185c2eb840f9cb62cf2205c245002e046c16d857b041606ac12e8295002228bc7138e33039206b43578baf081239340a786bf0e1217d464985b7050a09c41f882bd16c20304348835b097615842078e450c2e2a94205440f927613544a8440b90b2214c42e8ab11099046e1228e2704d21abc105857b029e1afc00b8011145e046c5c88ba1003a18045268c930b76102c2078bbe8817005c0088a2f048a389c7198e4d02362e4400e82690c0217d4649411b802e0044517824505b615ec1058e4d1c4e09a43578bb1175e38cc0ae8c1b070602944f88c930b76308c18e81130236102c1f84c23824217d4205c40b0185306e357820b1a16047418c4409802e2f1c1228e27002e053c7268a4104c607241c9840910a6042442144099836102416d82451c4e005c0088a2f1c66053c5208263039206b4134860f1c1e0e4c09f8c23110e223444b8891113e175c71f8a5d09ea14041a98775183a1c6a611c0171322382260dc409002e09145208e2704c607240d68e4888130b6c1228e27002e00445178e33029e39345208c1b01ba057427884089837383c33b86b512d6258443085d71c8d300e42985db12752e865c885189617398c6af4aa58bae185c6304a97848a389c1348017002228bc00e8b3d179a386a507c5d70c2e2a5a2a5c46102b1119e33f86730609114658586e484e30a1432f414f802e0044517814f04e238944b44271829e152c4b48245002e389c1348a4104d6070c0e481a3035a00445178e3305b606441a0835b05062174495889b102223dc49f82bd175a02f40608271175e25ac34a8467003a17dc306863b0dc619ec33b86bd05d6162c2c680eb01c611444c54271913622dc19b869b04e226422a5c017002228bc1228e271c6625720a7c017002228bc1228e271c660b6c2a58e0f175e0d041ad838b130628ac053814f12be216449188ef119a24ec4598e25053e1a6c13581ad0392225c4788b5d073a397c4c8414f802e152c16d82450682260c0538e27071628ac1ad8347175e383c0088a2f027e2a94712826b04d206b40d181c9052a02f40608337029e210c4228a0f158f1a6c138c0dd024603fc478414f827e053c46387e7117a22841388884829f174c61f82250086087c1ad8399073a04fc0a7835911061dd40f88735030a225428a8bca829f174c233801d0c1a1bbc36b814f02592a962e980a7048a250449788fb11a6217c45c829f0d360e741cc899f154a09ac0d681c9043e398444e4aa591f6205412282db0322183c12e8a33036e06e41ac87730e2e0b2c4d3830512ca07ac2bd81aa9467087c2c581eb0aca06aa4cfc26904c6183c0d6866f044a11ec4cf454b802e004451782451c4e38cc0c88ba114662c1c13482630c1e38940d681c9102a24bc44e895f12da217c2e98695053e089410f8e471af63474337866b0cee152c056864706c2308c6094a33958e005c0088a2f048a389c71982db052a317c0d681a30392070c12e8c030bc22a9444b895f124623bc4b0869506820d6c14182bd0182306c00e851702ba1b5c06e870b05d628cc5284c1b8bee183431d86e30cd619b435e844d08621f0c3104aa59742) (q (ReplayFast.packedGroup 6 0x11dc23c8ad89c4f042c18e4e25859a323270ec8bf068d386e0718918955b1ac45564e158a2a1b5a4ccc34b1331383e0ef81cb0f653826132826d010222fa700c05b0e4e1c7262dcc5b12392c865db82e6945f28bc5904dcf835a2b6a6cbc1dd15b535f623a847708f2130c07f830303d607cc49486ad17cf2f9c2dd4a3389e228cc4904c8d864e0bca63dc18b0e71318e0f9830298c30b3c193899c98bf07447004c238212246260fc47508ee11e44d38305060e24a40f580ff14552f2e0e481db0f652efe1398220976b044c5104bb188ea11dc5c68bbc974306dc1104b9588ee11e435a8b6b12692c2e1678346960f0c9451d4b05865e26c257ec0c706112b661ad86fc95632dac4554a978a0a2f8a519c47308ee156a4f4c91909ae27a44824a2f8d4e35d2515c6ad15b1283e28b850f00391536494846388c624942a688f98a2a190649085f789aa24622a6c6d50c5621c2231c46310e112ee19789e488c7159c2e38697118a1fdc23482db048a070c59e82af068e383c1ad8371160e099449a88ab029a183c3218a0b111e0b0c18389750dce19ac334816f1609103e6d38daf0149102e1ff801700220294098846287ff152c20582451c4e15342fb83ff12fa152a1ffc14f05b6005c0088a2f048a389c2a6854b1c9a102408d840b081e0d044c1864111f20d6c353857b0032185c25d88831122221471883ff15de09ac25181ad033a19ac558863b183e222a25dc14f0c2e0b6c1228e270a9a152c72684090236102c1a088f906b615ec0e484bb035607ac57e48f991f2210a320c017048a389c2a58e4d002228bc719865b172a005c0088a2f048a389c719854b1c9a0b6c1a0865b081619041ad84bb18bd196e5d6885c8c83225c2ed8842881f153471382450c8223e42a5840b1c9a103c42146418a96102c1228e270a9a17de47c889a8a97398c71382450a962ec45158baf0a9a10e40a78017002228bc719865b0c8217dc47cc1c904d6118407b815c8bef1afc5078e3911f2183c13482950bee233c46a8d8f11a117de2fb8e54941f2e0471a8a33184523e635f8e3911f217dc4ae89631822226a320c3710c8123e64678e3b11a1152e2a6814f002e004451782451c4e38cc2a58a41160e09a41318b910c1e06b40e4815d01ba23e445b8bcb116523e671788f91322225a47ccad3113635ec44c4641848a389c00b8a4104c606742a6826908b22e441d482931202030c090815c8a9715341228e270c82070c515826b0262152a320c017167a389c0088a2f048a38cc0a7854d0c82211c47c829506b6091442e8ba1034609ac230815d1c5203dc42148f9848a2c1c13181a317422172320c64111f22cf2320c641029e005c0088a2f048a389c7198263035a07244688a0f113523e632082190a9a005c0088a2f048a389c719829511f209ac230815d12ba258c45b80f717022a1247cc017052a0d6c0a78011145e09147138e33035a07245da46418c8223e2531c281042923e60a78017002228bc1228e271c660b6c47c8c23133e298c0db8883152e227c1b08d8e952f005c0088a2f048a389c71988f905b6053c6118219053e16fc35f81910682260c0538e4094c7225c1a0835b1abd23e600b8011145e09147138e33029e38dc14f8b0b152d15f60f98dce8a9b053c00b8011145e09147138e33003a2cf42be835b0a9a09ac134860d035a072414a8a410506298c47c8661175e2ed65df8bb51c6d2efe4b188b7150a25725dacd5f152f225c44c8a85110523e62a6824511f204c408d8a9694c7091400b8011145e007447c81311c4e153413581c9145615f459e814f1c6621745d0840b108515367138245002e004451788f9026228ac0a78e330a9a298c5df8859108e29042048263176a216a5dfce27048a005c5df81c904c6290416d8245002e0044517801d0afa2efc0e481ab03d62cf47138263052a1534531860f06b638cc0a788cd18c22bf6450869b01ee05742788afc98c32ebc10588d51b2e233a5dfce27048a005c0088a2f11f204c4515854d14c6317c7198c23177d317e00b8011145e09147138e330b7e175c20488cc984706b41318a41119a06dc4424bbf94c6153400b8011145e053c1228e271c662efc442840b1c6d2efe5318017002228bc3078e27048a2cf41ad814f1c6629042048371177d2f2e6be88b4977f2efc44b88b316da256a5dfcd7b1c8e22d444c86771cb1298e2a68017002228bc3078e27048a23e40988a2b1c6625744688a410812098c2df8963035a298a2a6c017002228bc00e860f1c4e091447c8131145615f459e8e3305b60e4c2a6885d177e2eb45e581c904c606ac14a8aae9797005c0088a2f048a389c719835b029e0b6c44d8e5308161b647214bbf85b609147138017002228bc47c8131145606b4719854d170203dc17b454d8726005c0088a2f003a183c713824511f204c45158b3d0afa38cc0a782db0a9a2e8408d840b108a210c0e4826303562efc70e80c103d62f2a60dc0f705f12f2e1ad8bcb0cf619c41824bcb90a61b1427884fb1796215a5d0c85910b62e845dac1ad1af92e861ad824505b606ac6ae8215175e38d2519c99f1abe363c44f499f92b606dc44c45f7872638ec6af88988a9b267c14f8393002e0044517801d0c1e389c12288f9026228ac2be8b3d029e1afc7198a330b7e0e4c307824511f2) (ReplayFast.packedGroup 6 0x6440d9806f042e27444924737805223743fb8469073623c45ae80c702c21c460c989948c6f11e423b8b6b0d3622aa240c61b1bc90dae1cc8a2f15b10bf630d86ca857b24b405082190bc20bf431b871111561204462829f057a223c19b834d1abe264c53680dd126a2b6435386a9125204640f9878102450af6438809d0432028c24082bd118a18dc1b582fd0d7e10ec21e843317961cdc1a78be31c8e2c2a39bc92d1afa12064388481111e18dc5e5848114f6223a25bc08102b5120638888ab05860bf4496869b0c6e0dac3fd84750142027423c8871152e0d6c1bb89a7060a307c47889351252247408286b50dca1b8c081852b096e18fc3418565090207ac2dd80210d123872240c711115607bc17e892d0bc223743fb84690e2e1c7c697879505421cdc30e84810cdd2a5e17e892d0e2222ac34d836b0bc2086423a8477068628b43478e330f3a24a449a81f30c861ad418486e10b5203fc25c8b488e2318dc1b582fd0d7e086421d80a3013a10f42198711118a0af462d834f069a2f8c438888f059e2a5a62dcc5b111e24b43888d7d918a0a7c1b58399199b0d6c6b04c5b925a1c4446282fd06d60b5450c8d5e972b06bc4c54a97868e2f2c723471186d607a231bca97087a10ec21982fd0e2218dc1b5834d06a22f8c48c809702ad2a5e17e843d087610cc388863706a203bc5f14637911e03c431b888f018a2e544928a9712312e561698e4a952f24b417e85e111ba1fdc2348617189a0c2c362871f0cee333446fc3cf0b1118de447836b087610f421984f101e218dc0ab8be28c6f18dc17e471185fa24b41b5843b087a10cc46f8617124a21c45ca88c505ba278c49a8b0d0e22223c55d80f3152e2462388c36b05ba286417e892d0e222e54462836b05ba278c49a8b0d0d6a237c30d8d13018a178446e87f708d21b9437184dd0cc61e546f182e705da08940118bb6972b24b414f839906b60dac16e834291bf0bf4496836b14ba24d416e834313c60d6c4f588c48eff186c28386ca8e2311d423b869b11561a6462d436b887602841b5813d05ba033c388888f0efe392c492477f85fa0dac388888f014210ec09e80c5086610f45f1877f069e275c462479d88ee11e41bb86fc8eff24b42f082fd0c2e313446e87f708d2348c54388fd005a1c5a388c0a1087604f40628433087a2f8c49682fd11ba1fdc234847708f20d446898d270e2224d45b588ab05860b9c6f188fd0c361e52388c2fd161a18de282891886d72ac449682fd0ff611cc23b8637111e0dac45582c310e21c441ad8d5f183e231448e88df1242246404b8109074a157a388c637111e0dac45582fd026608643bf88c50e220cdc1a68935132635f406e81268eff1dfc438478180a6088a3bfc637111e04cc3bf8b3d0f651dfe1c982fd010203d40ae809712310dae31b888f026611dc23c8b6b126a1c441b8836a8e230bf449682190ff6028c050809d118a0af471e860f0c2e24944388e0f1c110dae23c847716d624d416a82fd172a0bec558892d02661afc2f0821911ba1fdc23480a3013a0e4c19583ad07521c1c14a82b90a8e2f0c089891d1c8a24a4321844118421dfc33681710a56186c30984310e221e043ce836b011609ec68384889c8b24b42f086af063207ac10582230f66014c07a812c9afb11dc23c8b6b11562f5435486fd06b635f2558c47708f21a5434d8ab1126918de72482fd01ee10f421982cf02661afc19d82f714562f2c31b82190146027415e8e449c9303dc167813305ee39241a04e4b957621c2724c0a3087a067c5e5824e9c8f1fec050809d087a10cc45f808101f609b46cb86309c8b21c45e582649c8711d423b84c294570b3c21d80a1087a0cc44eb899d136204f45e58d81068517de23a847708f228aa17ec93105fa23142fb8b1f92421c1458f4e4181d22b4a71fc6350da938b623a8479035206942dd4e0b9c160bb217ec2fd1c5a22aa6a4cd4903f938b67168d7588ea11dc5c64ba581c60ba2342c47708f22e9217ec2fd126a24641b084cf1afa247217ec685111e24b414f85e10876028417e8ad90d121a9c49481f31432087c0d682f701ee03c409e42fd92621a6c3428d7512420bf4496829f0fee11a41838305183e07c448e810517ca06240c587350eea0d641cc42fd925a0a7c2f088dd08ea11a423c867f059638fc0d6821f044a07ac0f982fd12520e7452b86a7030a16ec6978573004e16344924e3f8d0a223c21e843b08660b0449680a105ee03dc0788be3027a062450c8be49aeb1bfc6ba8a2f8d5238b2342c2fb126208641618685124238fc49a86ff145d38fe49682fb053e0e4c21d80a3014210f421986d914da0e441a5887117c62cf467285150f6638ee04080f502b91a1634d82c30a8e1a1449a8361183e2ef2342c9311c76249449685e1013a08640518393057a0a7c71f8ad90d0a1a24353892903e6087c0d688710c56286436a826d0b3a05440434e3f85861a6c23a847916da0c1449481eb0ae61a9c2dd4e3b925a1a6c14f88dd08d206dc5698d1b15ca2a1401189291c7e24d43538ad917ca38ec4784e3f925a2b4c14f8ae50046346c46e846906c233841ce8e3b94ae031c0c28d2e9c7331340fe4e379bc61e5271ac0f905f1066e2b5819a9c6711d405184790d1a0b6c10785ba9c5f06941074e2d923a38a6267891895b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2932513c2d5144d29361c38a34948b22cc520cc3110c928ce4d0893a945f1a6449b4a2b8446011c13d8d48944b0d2c41a887718620ffc16a83870a2e2d8423b4a1f915a20c443985170a1e23945d74a0f85aa1a424f6c5e50bc224424f4c9d11865279e49c8515106127464ac8515107d26d60d68934932b19c453a498f80a214e451a8dab0719260e5ba884092fb0b7444449358c1e165a498c29f073d027604e8a0e881f0274207440b813a102a1ffc09d07fd152e04e854a925b02744be411b813a046a204c09d081124a604e8b28924b02744f34921813a388a0a7c09d029d0c7e04e831e822f027408b491d813a32ba48cc09d1829004e04e80128037027400d4905813a2f02480c09d159d23e604e8b8a91bb02745e448c5813a2fc2455c09d1481223e04e8900803b027400e4871813a2f1a1bcc09d06f10e3604e838c90a302744c1482f813a28923fdc09d16b11fde04e8a1e8f670274576479d813a2a0239bc09d131d1a1604e8a4c8c8302744f640a5813a0292319c965069a233a318ce4f117117de52984c48a9b02141318b910a4f00ec0ae448d9436219a030c06107b6123420f44bb9aca20f41a6882488f32b9c4b64477813a2d8c00d8013088a30e223ac09d16c22f040098c38817f02fc060823a88e719d459c446980722ae41f144638bae162a21ec3dd077d10ee61d896885c71c2c36b42e18ce20d3453a42bd90e630c449d426f928e18ac43a424f98761b52050c2d506390276558809d111e2484428409d814223144288e29123a02741ad824f126a0d8411688aa849f11dc23c8986845b1ac416a8aa6813b38a448e809d045a35d4455422d925a0284462839905360a8c69887371325027605088c510e20274498834b105e08b449288f9186108b67148919125a23743fb84690ba608b4127826f0d0219f424b849905d633a42c481b319b509be25884d51465093e48c8e29045a24b42e9891d11ba11a423b847907960f3c1e88905049e0b842c281b304de1a0c15e892905c622ac5b589350d761af466e8aca85c711d423b8d01060d0af642884790b7207ac1038b5d115509be482891d10a224b446e87f708d211dc23c849318de24a42dc8a4503d6081c07f83031155093e48c83cb120a24b42c0885108ee11e44c882eb115619ec5b58935088224a42f589e8845b214423a847301d6038c17282e3049e0f1c116424f925a174c48e885108ea11e44fa858d1252159433b856b0d5a16ec0f5820704de22aa116c3cb120a01bc20b414d815a19b2051c18b05460e7a050c0a11c522474051888f06b60dc445588f101fe390a051c851087a0cbc25d82cf136228ec17981d51b02033c3d940a1813a24c442880a1176227e443840a1829a214419a86890726027449882bd125a10ec05180a1087a0d041a1822d19c6093c00c813d0a9a0ea431986ad04620464095422d978a21420a6c0a3087a0534116852708c60d0c1a282db0bee093a231c851066a10ec050846306820b6c16e813d16d21eca231c85108c6247431886330bd6134c4824631813a24c41c98851057a24b421d80a3014210f42fb824f0032153409e45f7813a24c442889f90c81118e04e89310726214415e892d08ea10ec05180a1087a11dc26585f7093e24a409e8463178a093a293c851013a24c41c982bd125a10ec05180a1087a149c5ea80d5027a2f143188341049e38b42a6463188ea11dc6d6452788ea028423b83430d1e130466c431383aa38d2116c14d045a22ac515888f058607ac23a8477061203fc2618312845b214419a8475014611e41a0868d05b6085c11685b0862702744988851087a338c4fc8bbc829b24b4342893510a20ca40a689290c86171c31881eb0b4a19dc610809d12621a1449a8313123a149c58f431388ea11dc08983131bc118c642883291b6d0536428847508f2081c18c868d0b75027648c809d126a0534462879d013a24d43548b88813b053435f847308ee1b643188707013a223c48c80970ab502760a688c510a20dac0a688c510a21fec04e888f10e20abc6114433855e042204ec925029a2314428832f125a185c35a86c5123213c4282882f013a0be407980fb13ca1eca04ec851013a10cc0e281cf03aa32cc3d948bf859e3022318c14d118a214443882af13090dae19789b48453002c3ab81bc829b0dac114843d08661afc318834d069e223c438882f10a2073c16787fb0142027465b82f701f622fc585814d04d508a642887fb014202741b5834d069e223c438882f03ae0b3c55d8a3b01e603ec45f87b3161615dc0a681ab0452098a1b5c85106d6248643883331475214615e88508f030c9431bc1d705e10dae447836b126a1e041b0836506c622ac49a8995125238f449a892d0c36184c31b86b5125a23743fb846918420e7c36484dd17a118de49a839311ba1fdc23486371242062c4e184f316191e06447836b126a1ad449682bd10a21104494899511561a8452e8b5d0c2e07ac3c08924932b24b415e885108ea081c3578ced1b0e24923c0c5e90c6518de49a86bf08e611dc3848b2b0abd0dae496847908ee2dac455836b10e20a6c1518295058623743fb84690c6e34c44c980290e6e0d7c56c87310e3a1a9c3548929123a171c3c083090326386c3894781925200a445582bd10a223743fb80a30602031c69a8713120a) (ReplayFast.packedGroup 6 0x1a4c5da467390e221d22eec03d0b3511ce3b589e903161c046a682190d3619cc3498a1f145622cc2ed81b7115a11cc07488230bba162c453860f07de1b5c5d88bcd1c5e2f1a515c9d310c9287e1958bc08ed727a40c5870116be0cac69b45959ad222b22a0c4f11861062e4f4869b0d321a4c0c58541119228cc450454193d21a6c33a85410ed628bc2ca8a1f0ed6086416f8113195e06dc5c0880911de28ac49d45958d261a6c4f4854103161dac10c8a4d10ca165445384d7115916561f78d3b0b2a29cc49045958a720fbc2f38a7309822f6c2ca83d91819293634989e90ed628ce29c811313b6130c34783870b5d28be318811314651dae34c894d0d3219c433a8937069a239c48d8801196606d40d7894b05d2038c38b8cd88a83062c4f4869b0d261bfc2a085390dea194c3b581131312142c2888c0c8ed714e437f89db093a26242888013118915060c584750d32150465c89468a8327a437f869913a621d223ac9e90dfe1a6c349834b08ea14e437a8653149a208c5d8855c88eb1bfc34c869316be20cc43a85151b7e0e1c70a8d730c5e2b3a0c5c18b118e2cd40c5c69b08ea28bc0c588b10c6231ba0c5ca2f0ed615044f48671022628cc0c5895712a229d44aa418b82261a6c34b867503162992519c34d19cd28be23a876b0a8227a434d8673145e22cc2ed81b708e603a4411858b0c1e21946c08bb10da928be5198a2e997306dc6574a2f822608644f486950cea0ba417381b701d228bc47a4a6584320b7c33a8b8105cd28ce08989e90d7e1a543498a3309aa21dc1c382d5029e2d5c6728e33111128ce1a58219106e23d459c85db03d6373441d4a2f8d7e21e41c382d5029e2d5c6728e330f9918e607a812488eb150423a8bbd0c7111d62a084750c71287e4d088b28c7319d451944758ed6150434d8939115a0d2c4f484751076044c3498a1f009e2ce223ac6930d2a1a6c4f4834b08ea241c0898219053e307c2fa863b0c72287c41b8e291a35287e34d893b143e21cc23980dd17a111d635f8a650d1e127450f883110e61b541c3814f0c5e2d5c23a476b8a8227a434c86950cea2d7c4a381b7126e11cc06e80e910660b9c1a6894d10ea0e1c16a814f16c22d5c1a18ce50faa2f4409a8517002515065178b35145e1a6c2a0876a98df35a445c4a25869618c441188650c5630c46c08bb08a8328bc7078a2518dd018608983ef14ca32e42f38a9116e22f6c24e804f041a082c2a083c3014a01840094c6f82261354475880512aa28ae34d86970cea0a7c2f082e901ba049402989eb18de31ac111827b1be1062e14f85e112620ba40c2818b01ba049402989eb187e31ac5154a25945e383c08989e9069a2894673c4bb091a205c1c38ce71c671a14716c0f500ba0492512c9e90d2613545124e2983d62ce2711ce1717d5383e4f4869916be23244a28e0f1c4635a44a64e238d32252c34c891b1002160434d86950cea24c40c2818b13d60b9c53b81ad04de09fc63b8c1f1211383e464834d06962534419887518620e1c16a8b6116c6145c5674a2f945e24e434d88ad13d2383c70dc4d9120d383e1f78a650bce2a445ed820b083133b614f8d6a956b1bfc4e94a2185b22c2a4f4c9e90d2a1a644a78ab502261a4c1958a2093d31a544b5869511aa1a644a78ab502261a4c4f48ced10c20cb41038d6f156e0c7416b87c699db1a544b0829f1c3527a6707835b0d2a1a644a78ab502261a4c4f4886115730cb41038d6f1c4633b24f4c69511aa27a455c847913d5388e576831c9c1f1a5434c894f156a044c70e8e0f10c138761968207062d383e34a88d5053e383c4b08e1b8d2a1a644a78ab5022611cc06e812500a62b92707c69511aa24cc47f88190ce219d44f48ab908f225b4659894305d2038c6f18cd895731a5455c49e98b021a5446a86750e161c242a3894313d20ba4074888113a230c24f4c34b13d1280e0878a02863f081c18f4e09925204b26f2c45b0a3131b60ef859c97eb03d46364a0783a6281a21ec5e907de01bc5488bf508360804086843c99b31b2427a8cd89bc3049c096811100d202926d5c35d05360e626cec013003600743e64d81848e2f326becb6509dd35d643b8627156135a63388a149a93081c1968c8f014a1a3469ac659179133762ce84070b2d336e33a806b159204924c7c1130a72263c2614cd98ce2344c641879499670d34657c67505cd32a607a8c388e431c840c64c8f9b3e0e343fb4a1383fe284a637c67505d20b9c01480e3191d316e07a805d025930ce035812c984701ac0524c1f853e33e24cac8b30c6222e44ca88b6982b17e465445dd8ce617725f8c0ef105117761e585dd0b192f4657c868497971bfc37a4bc98b761fe42d94bc78ca615e42dd4bc18e0234da5dec8c7069a25025d8c50f0a2e30325c8c0ff17dd2e2e311859c97131a5c34c8948936b19c433a82e7136a1b1a5acc68d040e16dc6ce8aec96572cac4ae85d912212d2609a8ab096730e1c16a83209657177c2e9890c9653197c2dd4b1f8a1e1b4a585c49f0d212bb616c8d6895cf01f40ae4ad996c22202367c5110d9d2b3e009801b003a1f5255cc9d311012ac600d8013003a2222553c6230a1e2faa20cca91009e0fbc2f38573093a127c1e188e107ba0cfc22c859b0062106254bc01b003a2a0600987d08d9f18a43674a4d8dfe)) (q (ReplayFast.packedGroup 6 0x227435a809d142a224204ec2d50812263c08d87ff001a1eca038c2d5041201c435f809d1c2225243578d9f024e042c43a8e111c9204b2038c0711be224da038c6b10226036c0388d0b191a27c458684f11b7d350e6a1858c9b7f21cc08d8c950fb9323616a8409102e21fc08d8c8c9a170b54204898f069a046c40b8c8d90d61ece0408e2d014a19d6098815480e3044c038409d80fa252443a86bf013a013433a409d947e046c16a8a4b013a078c3ea409d801e0034724863880fb0b5452586bf0d62044c06d809d0f66102402880a5024a01741e08d0b029e01f2104c2091196323442b8e59112a0c9c6df4e59900a23ac48f85a114ce20d4707854b10ed323642b82d51cb2323444a4e5985aa201c40288eb123e1684533883510ee152c5268957061e1a1451f8a4b1cab078c096805d11112936403834d161a13c45e8430f85aa201c3428a3f14962be40f1850f0a2e2224558805d0c720c3c5b04a35946a29326a0ccdb1191289626a88c684131684512897105aa1ac408981171a82028418d83f304120e14725c2e102553926342814f00ba1f52708c113024d289626a88c709aa0c9c5128890958328cc44e4a2589aa214c26a8e110b42392406e8a25158220c2512c5a11c922892560c18907360bb42e782e90cf619fc16383bb15820a7410d85a700920ee46f18c129c9316542a588729c2339246a3c11312e12ba60c4839b073e0a74574892f11f620547088c13036a351c5264e4989aa25c42d086b110e628fc0d283850f6639241f940718d6201c472581a4813b1ac40388e4b0139327e44e898f193d394e26788c89c9f0a7438e41a585aa0692725c38507063926170812495db1a3c5768ab29adb159c2e085a680e3044c35883f315661ecc261868f013e02646dd8125064235b40384e478326169a722c1c304660aa415880a49c8703d407787d09c67224c1a588329c53080c1194e1585f207140ea88889c1f03d407788889c1707140ea87dc9be703c407c87d49be3224c4f8894c9bb720844f8883c9ba319cc07a89f10ffd335646e88748db719dc36d85a49817302c66a4c018ace30026e6c3271c4a36fe07880f91112281443b45498a920e6a6b5c3271ad638926b9c2f31ad703c407c8d698fba28144394d4d8faa281443a4d498a2e2ac26a2c50f1561350616a80a118160c6a69bc2871ba1027616a809c99eb091c3064ce795f2029266ec39907360a741d14cdb899e231a533c34b146a293464c8a66995302a41d1409d813a32a266cc5171b8506960d28ca8997320e41f4882a98df135449b409d8682093404e89e89847005400687be85c3012c61141e3802a04cc5ad80a4834b0c840d2834080fb292c00b86b1061a0e0c05281e319a60b8404e813500fa05720f1c1e303461a4424e8c6f02ba305c03ec07d003931be637809c9967218c1a5881e995f143c0ab4ca986420d04143821098df188c7344bcb81e203e44144bc183b622225dac34f03cd2e2619382cd1b3e38945afc0f101f230e25abc32d040e1abc4318ddb05aa02846cf840f021629643ff4b35865a081c357834b103e0b540508ddb1b3e103c0858a590f9d2aae07a87fe9553031c39d4a71865a081c357806f0bd6280411d81ad052a0b9c1cc82c11555299e532839f07360a746094a658306061c38e4a4d9bc628aa51ac2c71a811e363c6875c946713fc1a78b0c9457382c1734a25869620c24f4c70b0da526d604087dc932b1abc16a80a11b3e082c61c498f9436218a4c4c843069a217a3b5c5170d9f020c0ae46938d5e0b546cf86848ceb0b5435783ff0d0a19d40778ca88ceb01ec1ff8af902aa143c28b8133094630e467f80128ce703bc07a886a8bef03bc07a87d48b2b03bc07a87dc87bf0f7c02044098d5e08341c1832085c302740ab40db85b2127c08a85f701b5062e34b869b03162e2455488b50812254c4c7870303161a5c204895315521a4c5c4869b116a044c29c84c300a20fcc23a896312ca1314347868b119e18cc66d838d0fee1bf4190828f05c21974108895b0c02067466e44758a72044c26180510dfe28d458d838c8813062c5c486970d3622d43498a2b03162e2434b869b116a044c554869308120cb451344098d2e062c467896303161a5c42d829f17121a6c45a811315521a543498d6b10720e1c16a8b3916ae21ec2a58685013608420c5c69b0d2627a40c5867308122d7c42285390ed611d419a870314ce158422b8cf5092111d634d8409114227a45af86730cea165445689950dfe11d417480e9104614544c445958d361024450869313d22d7c0c588450ce615cc2f48a250b2a26d445c45958a721bfc5e586cf1312194c2ca44098ce627a43498a33040e102429c8113065a3512519c673031627a434c869314662152517c13301b528ae1958bb48ce719cc34d869313d22d7c0c588450ed6229c26c88b08ed70fbc03785eb0e2a2f6c20e8455181a14fc538467393d20e1c20481130316387442b818b02263874239c4d510a510264f483870d32062c42a8207065a27a43498e1d14f21e9c085810f0faa352452c8874831719cc239818b13d210241c9869b16be22e46f98a668b2b142c606440988e61a6c33988b1117216540c5839313d21a6c1a8882310ca0ddc2048ce5109603d40408df302b919ce34c818b13d20df41958a790ce6) (q (ReplayFast.packedGroup 6 0x1041f0845d0a2e0b8a750c2d301e20bd274fc9d911112e2e2ba8b8a9d3b0b3c4f289d91b962222730c39907360ba413980af02c234f607483a2996b0ccc65a4a338e621c7469e8a2a8a9301f40388e6109aa22b44638941146620c42a4834d1d37224474888729d3303dc0964e97967a0d1c6ae817707213a5619980f705f2073c43a4e93839e0be2748c3331d1f073c60d44b7826a143c25b4e6180fa398426a88c709a2349449b83610d7e2244670899901fe20c45178873029e1f742ca80630249192632485fe86270ccc4ec89e5133a0c4c3e74e0b81d633a26f7c8911a4b0ccc4f289d90fba382c71a4cb593ca2764189882897eb1afc0a78e770ffd26761678333133918de1998636978311c423786e6970b27a44414a53855237ba4f4c333059e27941798dcb01e2212a06dcbc105f101f606d88cb10ae01c4458807d1272255c6928895176a20d407b8877100e0ffc56d81db111204cc0aa8157010a095c476851880fb036c48f88eb100a01c44588857119624e4325895300fa25c4465836114a61a1a03ec0db123e23ac40280711162215c46589390c96254c249807d112a2e1406e80f101ee03e44448e8f12a221dc50289e9024213c4272851b0962133c22d845707961a1c65a8416970b036c03e889512e21a3c24f887714162fd2325c3610b9e2dec325407d81b6215c03888b110ee2e1406e807d15a625425c2c0db00e222c446582df066e2e12747c07d10ed114622888f09cfb0d0473e83469d1b2fac60b88789d1706241a7839a94a727f41f78a529d13026c1c84cc79132301444545498d6a0d845868549198d3a1e1ee859e942b190c50a41a3834600645af4e859a2234143714e838dce1b9435e8d10892b125424c81069d0301940204e65940a39941784e7f81e203e400f41a3859e2d7c17881a3033e1a441a08347093a39f60bb813c985303e46144e7b83921f3a73cc1110985265e16e89969a4b0d846924aa983de2aa273bc0ef05ba04cc1a3824702aa055c042850f003539d616e81331b8e006a673cc310a1e145c04081df152a004a5d8c7e506820d0c123824302622ec467340db81b62892739c1f30b9e16a44d78d0187ce34026ddc1f30b9e318c2338dba96a307cc5a84e7184e609dc66bccd7060939be167862b1576287407880f90f7d28760e48a1c9cdb0bdc07880f9109539ae268893681b725c406d84729b7703fc26183e70b4d277e4ef803f083532360dc8dba81b7398426a84b3191a0d8406d85231cce386a06dca51060e03fc06d8e1a991b323449e4e699892016a65fc1cd197d399e1f78b7114a703fc5294e6583b61f42731c1cd03c21f425c2cb8519c12f9e13e830494a71ab4181830703d619ec52886e30a4618ec5f340db96e227f4529868f01b512de07a84b6956f019455b4e6180e237fa6d6c6891b5928be0778a2e9cbf06b45424b5f859e2d7c1794e5b853a061c1ce4a098bce15cc5044c7b830a31ea72cc045008e0c0a72ac0f101f228143e74d25869a3492724c0f501de1efa5f8c0f517e128be16e810d145d37c607b8e129bcb0b745174ba995b606b45d44ddd88a6163a5d4c361060a2ea45284ddb826a32ba5d4c361060a119c10f867b1752163414e82970dc617e41e78af4998b16dc2d8819d1989374605883a296f707cc2e78ddd18c6119c5bd473f859e1cfc17b8565035a16325facdcd11111cfe16786908c970d840f989a71bba318c4d182c9059605bc32581070e7e1d0c5fa87129b9b076c17b446582ba1b5423280889b7f0c1418381031a5d36ee1e8858c9adb02040ae81550082139c6f24d4790f20f2c4364d0b87a2016a646c5cf06c2323264fc1e1039a1efa646c1f3134e318c4d184670b4e0b2c528804508e2192c1dc8529020e1cfc3a18ccf17eb1cd414e8c48958b0b3c55d8840945f127c517407180e22b144a14ae98e4a016a562c07115892ade1ee81df17e928562d2867718411e06166878081430cb40964071814201c4196893912e228543434a9d80de04aa500c32d0255045e10386af0bd2358c50040a180e202844b882070d5e0cb40898117156e27dc6b783c0949b0f9c54e4995975625ce30786d081430284358897087d30fa448340a192e201c41968113014207ac4b9811707ce35b4560497380e20cb44f88973149a0fd44ca8a1380de0cb42f68a1308360f744f9810b02552a9e26a893a949b0cb450ac06f022604aa4b9c071065a0fcc08b897293e3013402780a08253042c0778128932b13444a3430f80260f8a104c6d31c2e2a9c36841e78af233d208bc113022d01c60388dcd00e2232c44a820912ae24e41a681e7106a21dc1ff8e0f1499082603888951196215c403880511d6247c533883505aa292c43b8a3f07fe1a14707830f1ca9046e07880f9078101c60388a24813b13b4251407188e601c4104809d01e203e41938ac11a8e265204ec071013a285408d80f501de27c444887ff07fe327a4f8c9f10b2a0ffc43949f181de27c46e8814f10fd2b0626a893c813b1afc03884d5112202744188595029e21ca038c4731c4a01c23d9c2d505e501c63d98070942b2b041a58ae88f670274204c4d51121027626a89170ffa238c533407189a201c404e411b9bb620c206dcdbb0685027626a883080fb1c2c4e94071841201c444c88930d5e044c06d8e1100fa) (ReplayFast.packedGroup 6 0x151c37186e5185a191c2918bff107a29b407b8225035a0be419388b918d2329626b891298d3399c72b4bff8a4624bc40a8547027e396c26787390f6a14c42ae856109b6115c28f4b9b92ca0d6c1b088b9059e0c9c3578e5d06350016002889b0b7f2ed441d85bf1d8d24b61ff8ef88ebf3b7c37240058d6a3b1c00288430ebe2ed437285231d791d7e1b08845064e37c45da881c800b1ad42af86d907261c247638547053e1d7c2c085e1077626cc00286e30dca0e7431d86470a4630b45368bff044a183c0d68b9b1132218c4108573125a2aac778850d0a2633d45fd4b9b8c1e32c463b8adb01ee1e42002c6b5136616042a3835b06c200145cd889910c62084441892d16c20b545558ded173b2e747784b9b9e2a32ec432400586ca0d8c1b086b5190626cc14f839f161a344c27a8a6d0446089463581fd0eb21d4c3dc8005038129b60218ca88ebf0a7c35a855f0db20e4c3848ec7175a0eec4d98c8314da31a444b861718321d7c5cd8bfe98d31ad464189b3053e2eb41dd86d907261c247638c690dca148c5ff86171b092ffe56b866f09e22ffa634c29f0db231a460c875e98d3256c6f482cd0d5e0c9c4f781ad19491d7e1b18361053e185c56b8ef3189a19bc27a877b0ebe07f41118043015a345a536c6b50d8e29b45868617116613c444b895b106e21e419380f70d2516fe75f887c8abf16fc2af885f12d222744bb88b9059a0c9c634455f8b7e1b641c987090d6a157c42e8811125623dc44d864b116e26cc787455f8d6a157c6968cf3108934b635a8ec712ee220c43289b31977208c1678cbb1811157e2af8843059a0c9c60488408abf190c35a8ec70a8e172c14f8eeb077611046108d95136619b41ad83650a4611ec6e8839f1e2a218c41082d516c237b42af8b9d8a262fea4dec5011d8516fe5ce85bf10be3b8c4b445bf8b4216fc69689bd10ba204449588f70c9622da4dec6b50c86361c4de83950dc526f630b89bc9a5b216440488ef1246192c4594b9d9a5a257c4b4889d059a0c9c5ce81eb099e2534549c6b1152534b678685a10b7e3c4435a86431e263c5469688969e2b0c9c73d4f13872a110273dc2cd069e389463089d905e203e473d881e9e1b1ad47888f0d0d8e2ed430b8c61106d3c4644d8bb51e1f318441d4f0d94ea225a39bc62b0e6e281a785c62d0c4a2fea784c59717be18b431280129e0f03d43e64d019a1234041834f058f721d640fd454b8a9619cc09680631dce21aa74ec39907360a8c14d8e9c83cb016c7588488801f18d430282cf068e39f40078019019e0792780c62917d53bfe288862f0dad3bd63178c0c9d7b207477a8ebd1d9a143425084ee9d7b20744208ef51d7a3bfc7664cbb87fe32ec78082ef026a14340ab4f0383b62b6a780c82310ca0ffc65d81db05de212c77fcee51b5336a40428e74996320e4658887a9dfb0cec0aa4efb82ca0e8a76aced50d21319e6358c668b0b16142584ebf87fe3afa77cc15702ba04cc040801e9def198c1cc4ef59d7a2b6a5ebc1ad1d9a162c2c780c50ad60f445eb4d85906e21e41ff8d8515b6076c77387cc9de70edc1de85889de30ffc0ae8157010204cc3ff4d17853e306468b4eef9bda3172776c02d176d3afe75f8adb03b63b9c00f4eeb8086011c1114cb18a9632c456d8ee983b61f44773c13302ae3b9628685131ce932ee4118cb719762b6a771c97711713b860b0815a9dbf32641cd816519b92fa63568be89ab335642584edd93b23b3276dc0e109613b6635a8865039e306c4d988228d272be43494aab81de2aaa76bc6b50dc53b562768346993f049c096810f05c12ace4d889d9193d046e35881131c222acc4fb811a95671ac40898e11156627c44fb80f901e20f0a747c8371d1e21e24d9c34f13653b4e0e681e1003d3b461dc83bd0b453b3e3df819f0681327e0eb8c9e95871abc5614ecd9d9a073c0e281d50f793b3642081db03921efa765c0af04ee25fa521c1cd14850f8e09a8c24807300e41f14ec9835a26c2763c6d9072601c265ec34f1c260bc475e803b1476279465e4115893e04542624ec58c2a1b12761c61d0d893ace28b8eb29d8307540e2801e9d7f03cc07d801e9d7b03dc40e4ebb85a61ef23bcc6bb0d7a0d643bc877a9d7319dc3724eb784f6169275ac62f17f13ace31486d49d631ca43d24eaf8f0e0f4a756c3ff100e2ac473a8eab03a225e2755c3ff100e2ac473a8a95010225e2132c627048e0992701c50f1c053aa62ba85969d4f15a42ff4ea58a2e398631786d4974b0b1c5d24e4f8d7a14943724ddd889e3772652c35b072a32920adc02911e2031c0ad4d8d81f2078417c4adf866627944ec8d8d1c6a1f1a388c0f101f21f1a2a4c06f07b601020adc39907362d7405782730e2101f61cf8a351c9d01c656f854902b6232c03888b100fa398449c4ea38666255c1a78ea301ee20d2730c957100a247c5da88351cc2225419980f71d473a4c43b4e6186c20b0c1a688f11cc234aa74ec183146534263218d0885c706b4698415b8a9201f40ad889506663a720adc54905c601c445882c31272232c0ad8981930220d20adc54900fa21dc0378e7707fe383c44481d101022a5402083db156204d4287815a85c701c42a488b1058624e44658361100a247c03e88f11a5639841a5883510ee39dc1ff8e0f1112018c0e88ce70102)))) (q (q (ReplayFast.packedGroup 6 0xc9c76e89b083fb11ec299855a82730014763835b06c204e40fe83a2951338ec42543a39046339428a83a305b6212c07a8c9510c90e8e4118ce510ca2cf47028bb083fb07f409c800506b60b547638a89065a08b453c8ac3159a33945258bc311f20e8a5e1c35b099e32ea566c2d5065a2b0c53c822d1512207c41c88330d9e2b2c2978cb88f6f08b45e143a391ba30c4342806915f201ec06180f50bee123c3e887cd159a1eea1cac4cf1065092628a86d483fb04e41ad800505aa07f43db8ec706b60b541f1804304922a241d180a7072a1b3c6f68ce514822cf46188685182300343e64395872a2b940568ae30cdd0e8e763835b15120e5461f8c130eb60e8a544c5150a22142c40f8b6117c50e8e16a835b07461b3c6f68a4116c230c47528d9c94833a3475988788d9f20dc618881e87470e541b183611a362b8c6088e3884930e5461f835b05aa0d0435f842d0fc2208428a8ded19ca292c1d180a7014a09241258aab0ffe1b3c00943a386ca0d8c68141fd9d8e00141ad813905aa0f8c021836506c60d841d18ba503f90f8e2f085d3103a216428a83431d66305c1f141fd85aa1afc2a381fd0f6f20741a1813510822d847528c2483fb0a7c61f839f1ba229b4336866f18d62b9411182250c8618fc0fe81b50eb21c4c3db84230c4127a616382e8874704e41b2836306b63b1c2a3842d1c620e7c44688210fc20e8c053868510c510b66308a1a82730d840028139085a27a4441834b0b7e0d2c07482e90d020d843f188a311520d941b186d9182628cc08d8de9096213c4520442d86c21f8c45188a906b63b1c4228a671106219416783411ac22cf473682470fca076c12c884b11d21b54288801a827304e41a5835b05aa10b41168bc30b7e2a225e1c4cf10012a261ad832d15860d2c07482e90cf60eec162821906c60d84609875b03f22f0c2e38a88978703a4174867f099e35544a4442d81d20d2c00282e90cf60eec02185bf0859010e02180470fae0a7c2a0c5e1044510b61a580e905d21a04176836506c6304c21688491466046c42c84b10a822102216c0e914ce06dc1db8423085610b44348c730abf1504258413982720d6c116855f172f133c44943218cd619b42268488827304fc1ad80051d8e0b5450d87e11c620c84053886316c228fc59e8343014a04dc09c87ff00261444730432186b604fc50d888d0fbe0d8c1b08c130eb61c9c09f8a1b099e0b5442185e11126044c35881a5064216840f58c671892135c02d4a1b85aa35841938e250682276453c89b101f2067c21f813d013e043c5e1897a8b7f0a8c2a5c187073d14be037832d05aa28fc1a18c9f1a96033c09e80a514fa13ac5cb411b94563bb417440058a5e25a40028ec70726046c44e85bf143612ec0a7854b1172395c3398a2f10d6018c67080ff0249152e0a78673102e0cb416a854b12ca081c3578693081e3b9452c886a8a9716842a545bf8b7e24bc47d8815197a22e4670839b13263b846984cbd902a24bc2df8bff12ca29c46524bff9d8e151c32186e30dce0e641cd867b02ca0a8c14d8d3d05d1046e002852f12d216fc08d88b917fe190c2e38d090dc61b9c33d8523060e12e4680894c8237001429783330236395a654c4410dce342433d86bd060e12e42984bff92ca21fc0e783331c9a0be43bcc0f901e221aa2dfc35b06c222e41168e568abf0cb410c8bfe8a5f157c2df889b069a24ac4088005043214bc2af80050ef22f3e267894a8ef30d6c1b0822d116d14be35a86e31d8e151c297839904ee2f3a297c6b515f61b8c1cc839b0a5e3b2a2dfc5bf0abf1de41a68b9d06ca0d843bc834d000a1b642af8e3d1952183c30b8865116a37a40e98b2d8bd22cb22afc34d06ca0d6c654855e997708b443a4ca9961a13d468986b519063b1c2a386430b8e3b441dd8c210f721eb4634c4cf0a611de6002877918d12e7635a8b9d0dc531a67638bb50d6a1104371863b18d22084431889907fe2aac77884f10a1a144c3628bfb0c1e079a634c6b50dc62e7410c8333059e32f25cecef70d8d1de6002835b06c22ed4763877904320b541968bff1042218c6f688dd16c22aac5ce4bff9dba27ba3bcc88306663b622afc4cf05aa2a34196822d0632081c4a44005800a1de44b48815125e217c47d8a67107a3b1c2af89eb1436053c16f83930ce6133c26b894d122628bc4358065025a0494089833683db29b40c681ed0e2e1d2a2afc815125e23ec533836111720b541ad883d10fe053c5b086730abd1de60028779125623dc42e881114ce20ec1a68b0d10fa13c45cdc3ff125a1fb607a80ef003d1de63bc8d5f0fae2124427834d0d6a2c3464184f507320e6c6168d148ef31de41b0884506b60d3416a86b5108226cc586881d09e20ffc5b08ded184a0214724815c8ef30a7c1b2836306c20d3435a8ec70a8e178452e83bb0c26186c1cf89b3161a29b427a8223008e37441d1866d014e190c63387590f721fb445188270d0a21a22afceef0a262a8a002c00510be25a444e855f12ca1b641c9870917361de44af82cf10fe133c26b8c09129a244c1938c048ef3178414f8399113a24bc47d881517fe19e435e8c69195218643bc4ca98cee19bc2c484490ef131a62f0829f18320e741cc8ec70a8e05140a38e5b030612c426783cf0f7230bc7414bff8bc20a7c1ce892f1d8e) (ReplayFast.packedGroup 6 0xe641cd8183070502de05b8862896b210c4208e6f10b10e0e002829b05463b1c1c18b85076a218c05b88871782151c72c87390f6a07f444c8165112e12d437286e71d0619dc33188de896b148c2a38bc11cb21ce43da81fd113212d4295889316f62f0a25acbc10e721ed463443b5859e0ccc5798a3b13b227943de43839782001414f829b05460a5476385470db20e4c42288430fae212442087310e7239bc3da88590ba607f442d831d035a2f5c61586630d7a1b8a18ec2cf15b603c407c87bf048a15ec74b41fd8c8632a20b2c5e903f904a650a866c816f16f42e385d30abd009676380050272009405b832d04321b641c184cd02520c74151829b076a059446e8a3f096a145452586810d5e081c34989f101de03d41e283c112f22ca225acb3510710ed617d86d90c862dfc37383e7096a148c5c683b516a90c7636c8ec7000a009405b8139070604a418e839c82530cb42e385d30bbe0ed443c886d103e21ec0378129022d0c7616f82d5065a151c36c80b10ce21454525816507fe28fc34086af040e1a4c4f8831d081e29640778113078a25e432f8bc88d03203c0528e4315f1059616a8a5681632f0432184410cda19ac76886e70d761af422680b102ca1c82266c005004a04e41c182df1d8e02dc16a832d0a8e0e6414d868107c619c428a8a4b14ae0ffc51f878d0d5e081c538869313e20c742078a5901de044c3dd843f086a25e42668ace8f1b2f04406880f0f1a02945288ac915f1295e196887b0d5e081c18e8a2382262d52338c2d5065a207c5668a231072393451f8385014a1abc1038a59063a042c3e743e382722f04321844117fe1b9c023867087073b1c0028025016e08645d8886310421f841ff86850a2a295c57c40b7804a001476382d5016e17842e385d30bbe0f8c40e87d910b621644268385070614543578573014a305c7598691091e3094274855a8f1b0e6c1cc80af1df512d6321856708822dfc6bb86e70d761af425a82e50b16170c30c8bc6896b19ec17581b3096a135c0fc878d07d5056e172815a98470d2c74e4a6f8d4639ca2ecc5d914dd2ae63578ab8881f0b5420745c58d4617125abc6ab16ad1c562f5871480fb0d2c03e4c1197823a12228c18b08a11a963528dbe96f71a84733469f8d3e2dea2d7c6ab0b5d2f1e0248c96942b11ac6e8469d8d3a28525bfc69d1a112d761de8ca2881f367c2074b5187fe374a4f7c32713dd1b6e1998e8e8ce319c436d45c58b8a2d425acc0171c892d5e1968c8e863f1abc18f4b398d122d62597c1b715092b860c58ae096570c9c4ec4a4b85aa292a579c3331b95283e3558a0e95d317a45974ab38a1e30c2478c18b11e12aae0c58b5c94af03dc55541158d620452513c6ab1671286e3558a26921b1a9c5e3443b8b0210ea3dbc33118350a1e1438e2e8cc30b3463f414f8cf60ba205bc025000a04e435f8ec70db2010c05b87b7076a07b440e8515029e308c3428e4915f10ed635f83b50a2a053c61886610d0a2be40778f068cc3005460843b5947e0b5436788370a22142c3158be3048e15d41a38e7d0c1a03641da866083db06dc0f683b7077a16323dbcec7000a04e40128043016e0b5436c881f108221a428a829f03da290443c84431bb62ecc6f6813501ea0e0c1a386d50f7a197c671860f0aee1edc33541ed853e0e745e08ec70a8e06dc68d8ae514ae24341758e0b01c607b461686770d7a163461583cb15d1243633d867f058e30b464681ec816f1afc05b890d104214540a7896f95563bc2486cc61064e395471240b7816e218a3dbc64310f61abc6498b7f0b76179c24e83f0816f0b546308327143638944d889d9070a03e43e7819f13c20d1c73e8a7d086e110c71f4025804a02dc1a587b704322ec42e38b5711311ede2f08bb1108502de0128139000a3b1c05b83990d03177c2e3832d0b7a0a546bf868111ba1edc618862b03a61444285859f04ca004c00d83be8f6f0cb42de896f15e62caa340c295065a21ec579886c8abf225c44c81fd8ae6281a05bc5e10b8e174c2ef885b10b2213405b884301d221043158d18816f0c9c5594025827202dc10c802506962ec45ab88990c86342437383e70a462e345cb4025800a04e405b832d027e3b1c5e0839907360a54151829b030607f416f80e914460bb417481ad0cf61104371863b0cc6199c61f8a3f004a1edc4068385040e029408dc0690465009607482e9058a1a04176839b03060e6414d82a30432025439c8a650eae1e3c64f81bf004a046c016855e823723bc4ad811b14e20fb44864c9f9de63a7261fc7db10d221ec51982070d5e26fc43c41fd865a08645d88863147e07f406e8c9f1787135c4454b89912e30c40e985110a1609945fd41fd947e1f84196813f05aa07f4288850b099e2fec44982471bc20d1c0678e7c83fb30c444b86d50fbe221c5e0860f0c5e189c5fd84db1d0a140c1e78d58834719f425840b785aa00147638bc30696068c51f8b891c621f842678893022607f4288850b17f6189c1238b61068e0e1453f80a5024a02f405b826883fb1b54307862f0c4e19bc0fe8bfa97130c9c71289d9140a03e45c486b1099e35320d1c34b027e218c1938e2513b203e426787bd10ea005c35881a2978700145e083990736010c14f829b109221045328bb11c6203a474e811b05d22164340855e9763)) (q (ReplayFast.packedGroup 6 0x20841ff896e82e70d840d488ad117221945da882301ee2c041ff8172835335ac267835b064e114c0d4894d064e079a229c2cd064e2ab2215c87b07fe39d43e84425803e072443e43e3920e002448843bd8c4e003a1d1ca5d161a114c26e8c14872f11046ca897e870701ec77e8bd2863b15b42d1430387fe32b46cb429b9bbe21fa124ccad15b508a61ff8cac83fb0a742a5403f807e0efa0fdc0f903c20bd20f3cbb50d2a3b1c0f387b3059a03dc07880f9103e1f3c2bd820b03922c0a0f3c87b1072306c1ff80f71dd106a60f381a91cf607f20d4c34f0351079e0f381fb117e37c440f41fb83ce08a435a81fa8453079c4d981fb917e21fa0f3c1e703f637c441b41fb83f607f66f8883c83f72c344f781ad095227d20f3c1e70d6a06a20f3c9b3035321fc4f78b2b1bbd05ce0ae8081109505ae1db83bd11de174c2c6414f8c1606a42bf4147859e0d046b08325028e0bc417989e514f200ec0678978828f2c1c1928ce3062d04e60e78ada813b036404e40b18026007461c40378d2a0012004c69500110096170841680133b1c002814f0162145400485bd0b8e174c2ef8173060621ec43c886d14823acc0378ddb1c062ecc07a87bd038e080404480b9046d002600280b11d8e14540b586d902720094004814f0a8e0e4c72c8bc103ce0a8c14d803711e234ac07f81eb02e607f473b83ff1862051c3e681fb02de041437286e70faa19dc31d86430cc616243e883cb0b721eea0fec1eb11e207f40b781050dca1b9c43a86770c76190c331887b0d5a16e44df8d470b1221e20fec8f1178239640fd4173908239dc1ff8e3b0f7d00de0b9899d006d079e09c8ec70a8e00240b580b1073a059c0f3808b0c8e0634335866d0e9a11343d184d70911079e09c8ec70a8e0024002816b1cb214545718228828f018c31c40378a2a210c16780f7028e2c040ae82f7006e3b3a058c0050012053c40e881f0162171c2e9883902ca20da058c16b1d8e001409c8009029e20741da88211a5623c440f854701620a54151829b03ce1b3c41b85110a16074c1328be283cf07ac40e87d3105a07ec0b781050dca1b9c41986770c76190c33188390b1216e41e5882a816305ac7638005027200240a7881d103e209c4168547073a059c058883902ca20dc60c82490a8e02c441c81670fa608a450a860f0cda18ec36a85110a16079c5f141fb812a1ce439a875d0f6a1d0c0fe81fb000e133c08342498116191c0c686e30cd61d2435e8c648453059c0f6ca150cdd05ae7638005004a0024411851510ca39dc1ff8a88829f0a7c10c80091d8e151c09c8005029e25dc2f080b71cb22f041ce8167142a29b4336866f044a18ec30781ad02d605cc0f6822904921454181ce7707fe30c471d87cc849308a441c86cf11ea1444285857319ea2f8a114c249103d05ce41088630a2a2fd407a8ef082d70b3c36a82f70a2a144428580f101f22f8c73e824d0f9d059e0b08c2d0cf60c1a0a7c0050012009409c8ec70db20e4c41187e30a2a17841d18147110607b45224147859e03dc36a815d05ee055c01b826102623a2423240e181d20d2c4c940b78c8e07c466b408f82d6059c5288306801304e4004834b073227ac1a580e902722f040478665029e1b8a047c34b01d2009409c800507c6264c43288a30fc6211445a8c2302ca22ca004c4cd004a04e4047839d030e0022047c0051d8e1b641c9829505360a7c1c180b7011e10ac0b980dd01c2039c1818883110e051c52886e50dce0c1433b86630b16064c114414782de051c1838619079e19fc2c44303859e0c0c17b8619079e32420b9cec7000a0a5414f842b07261b6405b8383072e0a6c09f84250a06050c18188831086221c0a38a510dce05cc182863b0c8604140f5889909ae0c74719442b896a0ed45c48862884b0e4c36c8005053e02dc267829b0a560c0c4418843110e38cc0a38a510dce0c1431d864303d6135c44c831d8b72222a181c6d9076a21144248841028e1b9437386770c86198c42d858b035a0c720a3cbc10a5a05bc18383030cf60b2437184410c7e3c12004c4cd004a3b1c2a38139000a1b641c9839d028a051c0c18009016e133c21286470abd02de2e385d3085602dc42144258db2133c2af8643084a10ac42188631132059444b442b876a210442d885903ba0c72212c4cf178214ac2158b85076a39644438424885714ac5e088450fae2124212c7310e723a0c3da87a5085500260c181391782009476385470db208642f084cf0086157c321864714ca109439387410eb6224c004889709ae331a2afcbc10dce1b8c335866d0cf21aec35e844d096214c41db89c0884b08642f08043099e060c09c8bc1027e009400286bf1d8e151c53280950e721c9c3a087550eb61f0c3da87a50abe00242c1842514a20c1418381ef020e135c000805b03820892212c531084a10bc26b86211879160e16788b3157630c407880f90a22142c73e884b049a3032004cbc10e721e943da87310bc2133c29586710856294474183070012041a215c52b0a6210ac24b86bd09ae12c424483d10cde333c2c146718bc214ac5e088a31a0a3044220849709ae319c68584b08abf08642f08043099e04e45e080250db221a443a88650c9621ec2af8e830a56135c43c8c0510d9157e43a852316f6285a295c3cf0c323562266c0250272) (q (ReplayFast.packedGroup 6 0x1b8c1cc8a5d0cc60e8a32ac6ab0ca924860b18a6c8c7b37b4482431d8c7a0c7247acd2707320e6c0c18d1491bf091c455826891bb174c70c484b8c2e1fb2416c62d0c4a006a3f6cde70d8d18d606780d11b8d10de21b84430c691f2632181f30b961f0c34e8b910b511f0e32185cb03e626ba3ddc1ff16b11ece1028d348f571a9c66247a5859a0c946e4479382de23c23c6c03b1be9193e2388df90c9d1dde1038ac30d1a16da3b7c68f0d162c0a3afc6251d510e0e0e883828ebb185c49d474d83a62e2a3a4c1bb1a7d1cde1ff8ab319ce39d43e34721864a3a4a367c0fb01e61f1a357c57718e224821c1c0a505620e0a145c38906820a2c37e46a5839e368400a800d002e1ef2349cc5910f91a0633b84628ce3264c45846659886257232ac387063119361ad8ad88c7318e4369464b8dee1b4c5c98e170da2180405846479d4a02c2222c60905161972058c445016118e651b86a91c2e2e4c28d40b1803602c231bc83d0a26255a303c29b05f1150e0bc84eb0a850d26304860706920274507461f9986262a2b6c91b0ad9182e27589c48bb303ec6e645b58d562dac52f89c48b0703ec2bfc1e105ed15b647388011385157e3048ce2896b330c6ad89c30a02119630e86ca833709040cd42fd8a020bf21ddc3bb0d6a24ba22fc6b5077510962ec891286b30d3c1ac4413859e18dc40e80f7158900e622f8038830300240028581006e0604209821911ee20444958a67113610941cc8295187621f46cb8a1d1cfd10b667d8596884b0d6c1b0842d116d104e232800902e6001401b885d00de17b42c08c3b10fa1cdc50381d30daa155c2bb85750b3e1444285841d00360f741e04181800a00dc004858102e620ec28a824e82cf0ffc3e8400582e6002c0b38831096a002c212885302ce20c41c98005177a3a6a002c00b12821ad42128167000a05cc2a384130d2a0602212c1730016059c4188425096b145443983ff0b2a057477389b4884b002c34a817302ce20c43fe8917000a151c1c989410d6a1d7c4398bbd112203dc1ff8ee71e061f720b3c00b000a059c429893b11c61ff448b8d251122308c49f442382161f72153c87310a60ccc15344138d2a2e72153ca3b10a5059e09f800b1276238c3fe8917000a05cc2a386950db20e4c2ed8a671122396c4398167128224fc14f839d03060b3c6b98327115a12d405b893d0e721e94209860f0c5e189c153866f11c211ec244850b0892156c2c485231d71104e36a85110a1623944708e7d06820d1c2bc860d026e19541c842a791c61ff4307862f0c4e19ac33788e108fa136c68841679cb61ad41a786c71ab60e6c64c8d270c3a060c4e1400b801225740048173006e109400282a7001600240b3834b10ba07c61da889a82cf059c00282a7001600240f8440d81f2384a1acc34b113907c65e08e590d2a0e641cd8187030639c44bf4167854e14ba005c695001205cc2a385db178200dc35f84230a5e39640b388f700161b8c373867b0cee1aec35e8307060a32340f781f106b206dc569858d01c626320f8c16f0ee61dbc38b87ab020614c2005c69502e600242ed80370846151c29788f71782396425a81670d7e002c33d86770d761af418281f10f2619341e787c50b1a1dc40db835880171a542ed8bc10a5e396425a8009081a0b0c0db8d2b15a6382c65581ef01c6129c00586830f9215a4326440d8d2a176c37285230c7605cc2a38423006e14bc5e08e59096a1afc004856d12c60f8c44d855f107603dc25985150ab62ea40ab81eb17aa049420684130b6915b634a85db02ce15fc5e08e59096a00241e58a550ad915fe72c81f1052e32ac1828c4906b206c416587768adb193462587c4884705cc01b86bf0d2a176c5e080090a8e396c2978e59096a15b437186e70cf619dc35d86bd060e0c14646816f03e21cd404a87b10f8614c435284230c3e3bca2b6c56d0d2a176c72c8e5b1782002433d86770d760c1c1828c8d03e207bc32687cb0f921ce40c18101073a002c10d83b70b1915b634a84d700121b9429184cf0abf258c1f18b7b129514be00488b6899b133c47344b58d2a192c1dc8bfc82cf39645e0869519320e6c0b38cdc872f03a450642a7800a05cc004803717820a9c44d84b510ba0e5c41d851510fa24b446e87ec872f002442e889b10222f04074834b07320e6c23282e9030e060c538867b072e258a25ac81111ee299c212c83b10fa14545cd42a7801209de166832710fa0bc40ed89d9084906063718399073609dc0578c2d054e06040c6400582e6151c1ad8361000a12d445684cd13ce20c44398a4b147e2cf44e5859515f1133625a835b06c222b40a388911276238c3fe891706c60d9449f834b0b7e28ca25ac361001222dc0b9800508ca1334004835b1076145425a44cd80120d6c266813f11ee20444958a6710ba0cb443e8a790a5d13361ad81470012226a25ac83b10fa339459e892d01ea007a232c4d707c5051e1938a7918c2384c6b0842d1656279407c88e9028e043c09e400587260014278803712821ad42328891177a1b22232c361006e22b44a0800509e20c9c73d8b0c82e71a5476340058d2a00141b0835b072605cc25a8465131e0d3431884bb16c20b541ff8eef0ce62a8a25ac03712821ad43638617127d0016002893a88cb22741a781a883cf06dc6a141a990c6) (ReplayFast.packedGroup 6 0x2922d0c7dd0012007a0a7c5a1029d11162d0844480171eac00547b38f66002a4adcb2d0015254e544800a929333fc005493d8b42303a3bbc7770015243e5f4800a921b2b0c005416582ca002a08bc117001506962d081a4919f331400548b59412002a18fc31f001510f621e800a80c301840054899937e002a43dcd810015216e59c800a9073387400544198832002a2d7c5af0015206e486800a902f2ba400547158e2a002a409cab90015203e2d08a629017168469b480796e2002a401c5a11c3d1fce2d08e208fdf393400545b98b72002a3f4cd6300151f962d08cf68dd31ba400547e1980e002a3ecca1100151f4669d800a834f069c005433f867e002a3a7cc7700151ace5e6800a8d5b2f6c00546a7980a002a32ecb0f001516662cc800a8cb32c94005465395de002a319ca91001517ce4fe800a841b08340054205840a002a100c2010015082e105800a87df0fbc00545f18cb2002a2f7c653001515ee2bd800a840f081c00545ad8b5a002a2f5c6a7001517a6356800a8bcf17a400545bb8bd6002a2dbc5e7001516ce2d087ee842b168410a42118b4208422d8c5a10cb9085e2d082168b5716ec00545798b66002a2b9c5b7001513262d8800a88eb16ac005442b8af2002a1fac57300150fce2d083f484271684109439b8b4217c21c1c5a10bdd0b8e2d083f282cf16842f940518b421aca027c2cf13c50136242866c809705841cd4017843e02ac11040158662384a006c167102e0b8c34d8051009e012c00b800d009a00543ee84cf09aa135c40188070fe6130c291853910362bec1b087e909920cc419a81250fc21f6406e80fd15a6202c3de881315221f24540416780a2012c00b800d009a00543ee84cf09aa200c40384c30a72206c0b387e902560cc4092842b01f90b8e3f2804d009e289c1c183711036005c00a800d05c5059e00b800d002a059a1c1c3830fc910ae3828e0c870729e4026804f144e206c00b800d002a0cac171c82902cf1f7400488128017059c4678475127a25940b388cf00162264407809710f621c421588b5168a20e20b4c33507660eb415a86408297052c1cf416790f6243c4b28ac112a625241c9800b113218cc407816707fe3b9c3e8808102ba19d42868513127a06040098967048e05a42a9838306821a2437e86010cae09a413580a5056233bc4ad416992922b044a9816707fe3b9c3e8808102ba144c1c9800b1132243c319893d0302259c0b488b50a1a004c12383830e9e0b8c135438392922b044a9816707fe3b9c3e8808102ba144c1c9800b1132243c319893d0302259c0b488b50cea203c1ad83891ca20e0c42d4a6d9ab6349c4c98d3101ca037c53981b30a0e262a4a4c839121e25940058899072618cc599893c921f002c44c894910720d2c487494990f62b044a985150857059c0ae842b02ad243e49e818112ce2b044a986ff101e135c267890f129228dc29c8b1b10a111d643d8ac108e9291e38083770e9e291a4f8c6b90f29267e1b882d50681258e24382a10cdd256e4ad89630c2e1604005889910b6267c3f6497b866a2e0a215c081010a10aa493c06f066a08f2479c3b3075a0acc320416781de03d40b3480d82620d0a0f4c0631b21071607c82f680172b640058965038a233c43d8963127a00244b386ff03d1002e4b181c5119e2b044a9800b116a249c479880d19621cb61a789f089e71ae427986c4816f0d9c05b41c58662071223ac9530e0a07a677f86d30da2142c3138a9683ab14146bc41c590f6275c502872d14d9002e0058371059a203c0f48341038a11d410183231362311458381d5019e25ea23ac1c500160dc419182cd062e042c57989ee838b0b34005837106820c8c69b831713623114066819f00761f42039c3b3075a0dec492400b80162c0c4a980731516044c29c84c308ea0fca039c32700161aac166807301ee0bd40e28ac9160101ce4b28839119e0c9c16689d905e22bcc731807310b5002e5958967119e0b3449e800b064e398c1784b03919e151c0b9896716060b3419386ab1592399443d4b03960e21ea564c327059a00640858c0b0635071607b8ac9038a07543e84af395e607143e84b018e5a21ea56ccac112a52b361c3814682370cb416b81ff02362d5a564c32d02160b646e08b56950328bc0b34a6d85f203e43e8472d83b607243e8442b826a10aa25ac16f060d0a5e33f82e882d30ffc1c382d516c233946f68a8082970e6410f822502c609ec536407392b601cc0c38183127a0d3c6938d5b0bb6249c479880d0a0a12d436582970c3a1e541cc8a3506ba09ec44c88b5043e06b44f74073869e256c6938d5b0bb6249c479880d127a14144d986cb0cee18743bd872d03fa0e7c1cd8c8d04ea01cc4e181690295175630b85d50b112b161938e108c3f2e9430f4aa3891a0ffc5f883ff02ba055c040813310512a2603785eb047129ce36586c90d6e349c6a84a71831612742608a730a7e01c252bc11d098d29562f68e868e6b0a641508734821b127c08684c6948b35bc6b84a3b8e021b4a506c309060a05b408349f19b561dfc2a5835f11e9152e6898d270efe270c68a854a93cf07ac55549c19382219a4e5c0590542088a4e2c62d0c4a2fe2249c493098d27063138eb4931b033c1a1497f85420a644e1496f8d6e3b12496ccad10610e8e35a869515f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255e2bb83c48ee30cd45784687821224e2338c3f50d210c7e455890104a604c40ac42b986a205ce28286ca81b70a1415c4017802e22540b988cb0662275c43b8a05063e036a0b9c93902e61a1a0e2c1db038905ce00b889510ee255c5058771116205cc4ac89550ce2215c56d81ad03b615f444485eb12e204361f7810c92af21dc00b889502e6256407b80f901e222241688a05023a091400c83470c1613b44ed89708ee3005c44a83271c4a281418f457f81f215fa0fdc327059a07ea338c017112a0ccc4f289d91c2a0c7e00b889501f23a7a0adc03f1b45053e3558da481af25f44748342802f062c4ab80d7002e232c7638959029e215c18f877102b60ba433882c1065a1aac32a8daf1b4a24f4103415b92ae035c00b814f10ae0c7c3b888cb0696056c41a47719272232c36b84cf128a26141a588350ee221da4c2c18b11963b1c4ac82e905862606458890d870e08b23b8c3ff0a1e145c51787711d550c7e0a788571272255c06b80e9106a0c7c43b86d70a1e145c756477183a2222218fc93901d220d406b815b90ee255c313862f063d053e4ab80d7002e24e40a780eb01d2038c41a815b1b621dc20adc2190316232c763895117b206dc368860f0432201447589551c562eac6268aa4829f255c06b814f1272062c00b88cb1d8e25644ab80d713220bac1cb88b1058220d43558387175e369443b8ded0c1235240ad47c98c820d0a00bc0d7002e215c5258984802f255406b8957002e053e0db895113a621da00bc0d71272255c00b814f12b11dc6759831f9a8a1b4a0a7ca1f1162264406e80e9106a2a7c6ed8a471561005e1c980171271035e4ab814f1392035c4658c370e0224e418f80178f9203a407180eb0bc2232c0c5880511d6247c4c088b1058634c41ab87730ee21c5c0f78305002e313a3e4c991130222c218fc219031606dc4a8887710e222c426789450d0e1f2435340d790ae255c0a788cb186e272406b89e711620c7c52588cb066a28c4034890c863f062c45882c303d616cc6bb830512a20d6c18f834094970abc43b4a3191960cd411981ad132203741d4812306b6283e07f88f093cf053c465898190e221da375c335074a24942a1c10f062d0c7e34786890582190c2e3818b05b60b74444831f03d61a7418485a90a4612e407f83e70996251218fc1d900c61a3419a8233052a19ac307859d007a04b206bc8cb0a860c7c45882c11196062c06b81eb0dd60c1206bc87701ae018c4bec2db12f9035e46582af066a08cc51881ad03a2264444480dd01ae048a18fc33505ae0b64103831f1112018c11981d110ed150e465854303d6081c4588aab0dd70d6c5e288768a87232c19a89390a8622c437589530d0d1bae4658335035a264406e80e9106a1bac07f81231baa08bc486c64107511bae478835b07520d0c09889248a870cd45468db688ef0d6c4f3414f9272062c4ab8ec71882053c2a1895108ee21da323c32d121911de0c58ec712b217ac31586eb08ee20d4559864688ef062c0b288570c560fd476389590bd60d2c1cb89eb035a0d6c2ce8c3110f62cf422d84768dd70b044c0818b1d8e25647528a0e8a8724e40a7895703163b1c4ac8543106a21dc75286eb141f21dc1ff82dd111212dc0098d7510f51bae4ab818b1d8e21dc2a1883512b217ac0ad86cd0a1e191e43d86468a870d2c1cb8b4309ae06b40db88b11216215c196820712a5056e1ff8e0f15f2055c42881310682090c052414f92ae24e40c58ec71882056c0a7887689472da4126c10f0149053e4ab818b1d8e256412688b10d560b541c38baf06862d84222814f14be1bf434886470a86127c2da424d92ae038441a8ea507fe383c1268889026632bc73a424d810212dc0098a95035a07442be885682b724e40c58ec7188225640ad86890dd61aac45880e1106a37b4759834110ee091c558415b82b621da125ca4b175e283c126824b09460f0c05281131c59056e49c818b1d8e2564540885703a6056c1968a89106a03a41a582e9058230c46d7838714360d0c6c485b1021616d2544c1d31521056e45880e1152d012e025815a95032014475891f151222c45b6857d06be0d740d68a81152f20d4548cea515663aaa544c21903163b1c4ac8a8902262a2e1c381a49513062c7638959070e28fc16a8b610b620d0c2a18b6a95030d2c03e8a3514c9200e16f85811702264442e880305be16045c08c0101d6217440182df0b022e044958811015707cc161818b06122db40b68a85174209d40558e00856b03e44eb801e80e70ad458a4019803209141ff8e7c801b00340394169801a05a2479c00d11e5237e00688de807f003401f4433801a10ca509c00d142529e60068b5e863f003418f443d801a10f2539c00d17a1298e0068d7c924b00344924a11801a3342504c00d19dd2476006891c9233003448c48e9801a23a24fec00d177124060068900877f00341df43c5801a0f1221fc00d087d27ce00689f292f300344bc43c3801a0f0a476c00d11d922ae00688aa886b003421a488f801a223a438c00d10e10426006810886f300341bc438d801a0e32428c00d10a120be006882e8fef00343fb49bf801a2d92342c00d0d0919060068640814b00340524967888a17aa4b2caed02260cac6b7475d8eba24fa3d5c00d08ae118404081311202153413682431b7a) (ReplayFast.packedGroup 6 0x47e49989170ff610a421384210126024404689490d22194c17984cf0ada0fbc2f9810d0982047c1e2853f083a106c22a80128ff711bc4618429084e10840498091011a1a3c267856d07de12743568835125621dc491847108d62224427886f066627ea237c8db0ff6223421484270842024c048808d08de11c43f68917099e15b419885e9075a0d6c36985110a1620d436886010dce24cc475c5390de9236e3f68704919710a42138421012602440468c790bc2174c427836b18e51fee48b87fb1163135438247fb9256188442789170852109c210809301220234238846b0bc219a4336860f052a21bc4e986d7124606dc26a8515194203a41d98991065622a2386c34f11e91c1e30b88fc88670e4c21945b5870e16d22f1c82f0ff502de35080b6811f1a8404743298bc6272a006c3290019151e2a387068a37151c28d45198a8e1462385c5470e1515862a3870c8a8b151c2a2451d8a8e147200bc561002d156e2ad80168abb157400b45598ab2005a2b1c563002d14ce29980168a1b143400b450b8a16005a2abc557002d123e24780168a7714ec00b45558aaa005a29ec53d002d14de29b80168a6b14d400b45398a72005a2a9c553002d144e28980168a23144400b448b8916005a28ac515002d1bfe37f80168e071c0c00b47058e0a005a455c46119e1222614f8dd690ef18a419f48578302245a310c5090c4205944374835803a006c00987828c4318843f68016900b0b7453e47c18ba619a2310c7c11186001431047f5906a22a22b9c5e907de15ca310c917099e246c310890312661bfc29c8a37163621423e0c9f910dd1ea60e9895a8a13245c28484d5002d1426284892a8ea3240c310c4d7122d14262a388771266215c2b389230ade19dc33f847108d6171c44488c3100a19a44378509069a2ad4497450991b610a421384210fea0b9c1748029037e1d443ab875515ee1ea43e080e301be14243648620912b264c1738029037d22262e3847108da062c44a88a911120cd44554889912a22a443b89330e0622241c083ac915734cc427488990ae19fc444835b134e213c49283b2911322241d8489590ee24cc381832b15aa28f4444c90110dd21de42b867708de11c40c586e090af062c49585c70c7920d61b08bc0900b1a0449547ed89aa245a340c5cf08e211ac14f866c8c7b11b423885a28ba3189c43d452792da11e419144a590a21bf21fcc9f50ba20fe45fe4463836e347a223c6170d021b12191c617036e1fb206bc34d174a34c466182fd1a2638da038cb991bc603ac59040179272005c191895910ee01c42788505106a0ffc7078af910a2339464a888880e301c442b89550bc2111c41a80d712a2005c4aa8617127221dc1ff8e0f00e2215c48f88eb100a1b1433b84630b1206b41e383cb079e242c45580c51112020474040d79272035c4658877088e20d41ff8e0f00e2215c4aa85e11c56005c48f88eb100a365c44a834d15fe2e9417e8d131986052c0758b94888f255449c80d71196005c43b891f11d620144ee861712a21cb445884a5112a095619388be81af0c8c4ac8955127201c442b8877002e247c475880506ee2cf412a88350a0a18f44be888901ae278c0628905019e111c29388951b2e25442f088ab8c2e3134185896f0d8a1c5c4f8463d90ee18f43c6c331185118f644a8527802e24e412a8b4d10690956191895910ee0ddc59e8393002e24e467288890102149c343824304aa266c31e80a5063e04c402780971129095643b832312b20ddc59e8ce51112020429386870486091c00b86bf04aa25145b98e0f137d1a1e45582628a4f0c8c4ac887706ee2cf467288890a4e21dc01d808102ba1e343d5868693030944455494590ee02040ae8159005e04c409a80a516762ac2293c87707fe005c35f825904c20d14099813511122dcc293463d90ee09b454d808112fa18f2191c93912aa0024465801710ee251441a8323112a1b0604b831f02110c8e43b8945106a0ffc36080170d6a255449c807110ae320c34a85e10012232c48f88eb05be0b3c1918c85157622c44a880b70c2e29d456b8c4d06a613d43ba87650e3608fc31f8ea6928b1b0400b8955127200244658505161a0d4419888948d83005c49c89550db21afc3838877001223cc465463d90ee0ffc040807b1112190431e468790ee055446f8b48894b03a45d3801687570ac415480a485730abc1d5407180e2232c43b82b9112a073c58242b9802e01c443b88cb055e1a1a038c939149622540c5839300e2005c1a68955043221dc48f88eb100a2e946898cc305fa1e543aa8a6d12a2074c15c86c10a0a129441a46c1900a23ac00b8955149622541a68ba5123e344c66182fd0f2a1d040c5839300e22bfc52780eb05ce262c0c984cf128a28344c044a590ee0ffc707818b002e0d3427886c114e622c416189931a6203ac2528c89037d0ae649c8877002e1afc36582b909e220d41ff8e0f15f22144672888900c635b2536c6170e921fb2525c01712aa21dc35f8e9106663a8c49c8835117e14146a98950948f0cb450f404b8586062c69882e900960c1a518c34d1a6206cc0148d5b14da1cec36585010c3d287e0858a1a93cf0b6471349e5848e189413548fd8ba61b1c33b85890b161b2c3bf88fd005a141475749db8bda2a624c2c2d50ca925c622d8457083d)) (q (ReplayFast.packedGroup 6 0x1ad434a8d828bb305e446584ad118e00144a144ad92020eba124c24904a31bcc167834309d60d0412388e102f2090c052807f11962cf437688f511fa231c25682510bb220c41a78902895b0b3c1a184eb0682091c47081790486029403f8b3d121604f43ee8835195a176422d84ac92170b3c1a184eb02f224fc47a88fd118e1ff4471813310621cb44f788ac920724ec0d681cf18061d7454345d9906a339423087dd03b609b2124c8cb09d623d449d82cf003205e40a788ad0bb21bdc2f5893f0eba092446388fd92022d4a124c7fd11c62eac39681ad049220c22ecc14f115a13ac47a82cf00320ddc46385d911b620c247ac9410da2385c31388e091b71ff4471872d127d176616781330bb1232e1818d97019e182a461c2cf115204cc43983ff0bb122a64398393115222445de83ff0b2a230c16e87dd01020552461cdc702ae143c28b88e091530ffc1818cad000a250c5ad8850914b0b3c19889d90afe27843ee48998a6a2382446c6a90a721be2437c06d046d215e1678d61167a071409b87dc909f165422543d9951a0f6241ac3ff059e32b43e08da90bb1112e1ff815702ba04cc4da421b889e112c6ee85890cde086c23347fb83fe2cfa3f6cb630a351f0609a81568f73142c288801a8f5f178449f443d869a0602106c1130c660fbc261820d08791eb6089832b02562594035837915591e5e1e987958f0e109a3c1c6271de91dee44885130a1a21cc16783ff1cea17662ec87dc88c718ec264408d811a118a06bc08d01ad012e046804a8ed302345184707811a1c1a055c08d01551cb6046872c829702340a5461f811a187a39ac08d0e691d460468c268e7302344bf4731811a24822a5c08d0a951c36046870c8e5f02344c5471d811a308a38dc08d146501f6046807c8d5f023453346ad811a2d72352c08d18f51a660468a648d0302343b443cd811a0f3231ec08d1a3d18860468d148b430234697456d811a2df229bc08d182514260468c4e89db02344e144e9811a1e5a218c08d086111c6046871a88df02343dc446d811a1dea235c08d0e71117e0468730812b023404a4429811a1cba213c08d0f291086046871c880b023445243db811a296a108c08d14ed06760ce821087b3081c44c43c58bbe21321ddc7050ca50c7638286d6803b027c5ee401b97f2006c00e80130b410bfe33f82ff0b4d0ae6247841683af01ec32041cd8a6e156a08fc4e90d21045627686908127075c4e74091811a1ebc3d6878b0f720fac18e408d922e135448b87fb07b61a5c08f845f122e023426b8902811b0f6c34b8429084e10840498091011a11c4236811511521f0463983bb0572230c235893307b61424446884f066601bc08a81cd078a047c0eb85ed138e08f414082171d320b442bb8c710b360f64202851f0ab111ae1ed8509111a047c4978857000a0d3c20942b9822a22a41ed8697078a047c0e4846b109e0ae4417846e88d70f6c34b847108da0eee2e78d3285730f141ed8509111a0ae443742f580de04ac1d88111124907262478016822b04541ed8509111a27bc1ed8509111a21bc0e481db0f05073617a83db0a12223434b811f077624cc35484c1093e1a940e6884f1246176c31e42f587b61a5c08f82f50c42130217acdad07b6142444683c5023e127400b855d091624ac28f80f70f6e0bd4461833308d50f6e1ed87c1124507861f78414839b07840e643db8ea2245c3fd89170b6e0fbc31983f50dd20a3c1ed84d5087b14ec05282e1091e10721edc3ef122e201c08880a505c2107426a848e878b245c21484270842024c048808d099e135426b856d120610f429c87c118e60f14446850900c2002a1e2c91712560f6c46184d7120621bc1e285ed0b6e11ae340884e878b245c4958429011a024c0488421084e133c2b684d7120611c423581dd0d320f74032859f0836183c1e286688d3310a40468093012210842138917099e15b421e86a909aa14e459b87ed0f061abc521443d87b6047c38443db922e135426b890307b6047c381846e80171aa41f7843d0b6e0fd435684c100161f442cb859b093a117400e43db8d2e10a404680930122108421386990ada0fbc34d88a907b62e323e0c7c112551fb616982d10f051f0608f892f08e211ac3e0463d8ace18f222fc92f0a72117c49943db8852109c21080930122023434a869907b624ca0e6c1cd0f051f0630b87c08c431aa4237c3bb12650f162e385df07de240a08fc92b023e1fb423783c512661aa437f85390df21bd4148893d0da10f161e2862111850f163f6811f0a12223438283c51255194e28886d688df11bc48d46218012245a237c4cf122d0f6e29c856c823f047c3a843c592e6232a08fc46f1186245c1ed811f111a11bc48b8429011a024c0488421084e133c2b685e907de29c449983c518e616dc43b86ad10690f1623788c3023e2234310884f08e211ac444892a823f11bc461847108d6194c08f85bb0b6e0f1449547f58a722e32329c46f118617ac54687f51265047e08f891708de230c1edc0091255047e08f8917126603c407c878305a2194c1ed87fb899e246a1edc57b08de230c238846b07de12742b986ad106a08044958877078b213c14f8dd71245047e48b89330852109c2108093012202343fd811f05a60b443c18065099e15b41f784c10d5a106c29f83db1069) (ReplayFast.packedGroup 6 0x195411d46eb80de106e1f9841a89470cb42514655856221d201ac03510650dee0d286ab001a232419682d5070e291c5ab86470f4e0fcc3ea86eb11260dec41980350c8b364c0608d9886f7069452386ab065a0e1c3d385f707c604b21bcc05f10e9069600688c9129e0de4419837b112619144a381a511920d3443a894d13a630c438585148c8b0034464894f0b4b1604002437b86f23a544194379801a23244a7837911261e040024379801a23244a7834b034b060449b4035865a0de436c810b06f606942d28909006916961a582e901d224da01ac3e311ce20043558697065a0b0433f8bb716ae0e1c32a87a703d61f542d2838710021aac196863b0dfa053c01a86990c8a007a01ac34b073e0a5426c8555025a00d453043e380c601a41f187d49213134c484832d00421f5416b81ff0ca9242648484d3129d242619681130d6227dc6b787c682170dec16c810b16ae1e9626b8942821701a40858a008dd703e43d245cd855238a21bdc90706f6245448684cf1211150e2228b6a87c70b5c5ab437b801a0f8c46043798226286a113c0631b3506962e385cd12210036006832d06f224945bc400d86e2003411381a486f30dec2a1422b90e221ca006c00d0dd60cb4490812b00d208ac1bc49218dd60cb40878315124a0ea2375c32d0dd608cc034837986f20ea22d7c0691aad093e267893e834b0cb41d4401f803e24fa08bc3f3022d007e00f824f006e25ac26784d50a72252a00fc1a5003e22dc0898bce834b007c45b824f006e25ac5e78a1b065a0b541c386ab171a06942d7424f9242093c26a8c40849f0e4c36c800503021c2c2c0834b107614541274921926613544904939870e37b2499c0050b0224be61d86d0924325ac47b88110da6145441d834b099e135c4a58911111a24841ad804b116d24ae24780a4924714442858c56924314e40e4838d11191016428888c803f24fc070883b080a21f41ff8921006e25ac0f1801f156e135c488492187fe339c7528ab31cea007a401c69900f9101647b881112ba200c4b4893f05860d3417381bb03662d044c98d5b19862e94202480392ba21f4490883b07fe24fc002896b03c6007c25b808110063a9400948038ba22a540e888029243038449f41e381de33941c4838b03c5247e2bd82010ae5246e2b9880703d6245e07f8ae091eb37f4236484f8e0a05a218fc83b063e21f23b3c87307fe213a367c4fb11210346068898c8c3b07644ed459787ea165a209c413131d15461b0804a89c71ad457d86e3060e18fc0b7830588e22f8213cc88317e6208a120c3cb128506c61a8802f910200bc41f41a385a62c2a0ccc96f08b2187421884270e5e1d9c0d8819903de090413c830481cf039c1e881a3191906c638b86ad03620b242a8445992de313436286770b1232340ebc3cf0e5d054e2678942805f0ffc01784390886091c73a87c70102237c34386250c4e06b40e8896112da25ac430815309e2111a0a9c3ff005e10e42218e750f8e091c040868700762d42017c153063e075c0178dc3026a056403d808113fa1f22017c3ff010a056409981310f8e00ec2a6802f04da090c22c80c30149075e5a88153923623d42308dc309ca138c0a98a6303ae05520a9c91b0726054c36748f592360e4c47a899b0c82245c1a282530d9d23d61c988f512360d1412b891e923704d448d8dc2923f0e4c367491b87fe04cc3d587c6922f0ffc1368081121733943e3490393b230a450287c691fb03dc6e747698a1e3362202c4050ed123d61ff88d50c8201ec1ba89010d9e0cec09981350f8e15346e146cf87fe05540ac86cf113e23f46e1851711e923f670188f592da025c4a148cb8502085a461c02d00560bb241aca2f0f8d204e5a888808f5f03d407787c688ab107422a841a8de70d3c4188303860621ca376cbbd0645015615080550449045e409810b022d17d628988e08bb307ac2b285aa88d3142c28888e086230b3450142a799be089212ac55d08ae005a027c04f10e5094622d851e84930fd43a784690b3908a64eb87dc83b70fbc2fa40518bd20fbc593404f809e231c19888f2809f08a44a1804f1282274c002404f809e08a44a180050ffa238c1818831127e0d3c1d1836306ca152a027c229128601440278d2511fa095442987af0d2a0b3c456869f134e318c49b82ff01fe0f9c265849d093e00640e287dc80a324fc114894300a224dc35888ad12ee0a9a028c229059e12cc028824906862cf44f7893f035a076c0ee88e9127623d43ae8d7a849308a44a183110de508a602782cf127e09441ad838b071221441bb88c7049220c41ff807b118608a41cc8295053e232c0f1833b1d9a098a124c93f059e013c1288377118e0d6c124894111ea1b4c2858189073a0a7c15342518df20d044b386fa84931ff44718377070e231c39688ac809f092441a82cf0dda14d400c8d6110a2232c4188251029e22b402785d911b6231a41ac52304921764666883491fb0d84456825584aa001241ac9430d2a2bea376c5d90492013c46382cf0dda0d1c6b0824506b6214441a88cb995a2d6a41ace8b10611bb6463852312861bb4379c8bf00091bb6463869515f60d8419388ac809f092416785d9009e0d0a2ecc94111ea138c369404f8492013c4a18371115a1a841ad852315f6250a124c24909d623d429189430bb2))) (q (q (ReplayFast.packedGroup 6 0x254432869b0a6e2104209806f038e247c364841d19a6171c33b8a4c8a6f119c43f809510ca21a43ed85368ec3119c43f84d710da025443288690fb617b4420853781ae14dc43144058aae123c2024541812a219420f81e100a601bc420829f03e615022fec46710fe025443288690fb6207c396887c891b123443e44ef83922142246c4db0bfa1d841c98467091a21fc04a886510d21f6c3968551103e2204286853509de21cc24e8b548ec30e4c233848d10fe02544328ceb1b56028c689848118e917f643182cf08ce21fc04a886510d21f6c5d98cbf05ee1cb407b881e8bf717f42fd446790e61354233471b86ba2f9a0c2c18506be0e72233c09510ca21cc38d887d001222043b0846710c603840ec881e88cf1bfc2338437076a0764007476190e621f400488810dfe385a233c3150a161b4a0fbc97503ee0d74233419b85862b84555816d08be10843b087130e92066a38dc87310fa002444086eb8da21a0626a86fe8bef39a42a04537859e04fc07b853705ee133c2fb8a2f10e9196626a850a8bc70d2c38e85bf1b560d7c38d44a78a2a1b4a146c09510ca07ac0f989c71081076628a828c838f071c0ec412f90c603dc3bb4091812a2194439869b0122188c09787050e0621f443f88810bc21ad456b84cf0c2e21d443c8b6f15c203fc3408658825f188c048821910e60254432869b0ac6157423d848b091e21f429185e1025e21fc2f184cf075e21d414a853902ba19bc33688810112185c32180110fa221e2097c09510ca0b0c43987db04121b5c0ab887916ea183c0978ad31c16129c68e858b01c60f3c33b84e10d59024643987b3012213ec43f8ddb1481024643987b310f20fdc04a88650f6e1c14381887d10fe220428084f50d6a12ac26786eb10ea0da45b7891701211ede43987b310f20254432869b0ac608242ae847b091e21fc43e85230bc2178c2558993075e1b0c6da47b3812a21940db84ab13211e062f786fc8247283c0914777802a218a2e5c5cb10d91bae04a8865099e135c43a886d12f6210436e86eb10f11d1e119873d80d21902390c84101ba03dc43186dd10f202544328873099e135c43a886d0dd72dbc55546dd812a2b4c43246818c86197634e86558a4629ba311c4d510e5175619a8a9c834303dc19889d70f6e048c179803103421ef21e6c3cd0ba917e61a8881e8bef025443281ad197e264443142d185a23aea2c9c9fd0d211646396881e88c7183c2c9859108c619a22e5c4d710e515c635b86b9084d008e01180290441150e1658afc8a6f207c06e82cf05ee32fc5178b548837025443288690fb60b2464e424b8cd6092c334409190ea106c04a88650d3621a4436865918420244298441b812a219434d85df0b8e174c436865910f108e62f6806f153a2d9c11c4093812a219443487db012629ec433872d0625100634d85cf13710f8e1658b8686f7024c4ad43798dc21b8c1b4853086df1c14369409590e60de404a424b81661a02076c35101931dfc1a88d27146a344c213409590fa0dec04a848d05be219c659841b10f23acc16a8873001222041c38ce512722fac2ba824a812b0dec1f1886718a2178404a8225036a27ac111827b18d60bec4f5893102c621a43ed887303022e941b7409590ce0dec0c583e313d624c40b18c510bc2106c43487db015210043578009193214dc21480950e4e1cf45cc8747004606345db80ed00b6001c0648c1f162217e432186dd0ae21a0a200c37b10ce0f8c62885e113d624c4054816305f61f6c108827b043e06bc62488690802016c39285430e2510061f1886718a217844f589310152058c17d87db042209fc200866c8a872e94439441b87c60dec433887d18a2346c0f5858110e600144408a23144d07e62d185a704fa07e20ecc1d90f79103e1968a8d0bce081c4f3840f0fd2359a1f1c841006a0e36267887286f70dec43943858b76247a1bdc863059a0c9c26784d710ea00d4436809f955a2a4c04f824c86f3133c26b88750f5a21b218bc5cb14510c563118f0085b303e43de42bb88561832146c6ff0da506760ce89ee849b0c541468e4a833b389455f8710821f215c439409f864e043c04f82cd070a0c5c18d8a8d033a0bc2101c903110106961038a8d006a12cc1968b57071a1a3418b87b3049905fe2678034814300d42678890806b028401a8113065a06945768a930406081c15d80a5153a05fc1718b8c857701a409541a5806a044c1968d6e814308b401ac1a5065a003446480351436043c66a8a470faa0b545ab8387043221d45d88b6111f201e40e88e3304da17dc6f68a7308c22b3a01accd5034a0cb450f8035077e06941f18035007a0282085c38705aa0d041a1860b0a8500d643a81a50d560cb401a820713ce042c34682d70f661f5452c838d014a043c41c410b834a0cb435589e707c62d5c6d38a590f761f5201ac03506f60694196838300de042c44983110f7637cc390410b98de0dec01a838300de1fe40d28417091e2d5c16082e901ba028201ac1a50db20cb415d803516ae026403488750f76017c08587d4806b0cb416c82d70faa0de416c82d70faa0b3444982bb07e20694355800d11920cb41c6877710ea089c15484a300690aee0d2806f0caa2d5c16c82d70faa106c5ab868d001a0cb4103865d12a6216c0e882ba8cab01bc19686eb040e) (ReplayFast.packedGroup 6 0x146c4e440939412003a048c62b001d0226268889280ef00440ad406d890a19ba007c5cb071a024c03b886700da21cc007887f09aa02240678881012a17a41f7810d0be613040888533033e04bc1a88097103e071c19a8a57012104be43984d500ee219c431812f06620b3c305851f07661f240608562833f01b4439800f10fe033c44080950bd202241f784c10be601dc43384d50916158c04b845b10c612f41988928819f01dc433887309aa01b406d409580ee219c04a88650d6a033c40f8b4510c60cc41d68c3510f9033e35a807710ce135409780970aba148c610887c811301dc4338873001e21fc26a806d0d1e127424f8089103e04bc04b855d0ac614ec102408980ee219c04a8865027e2d1443183311cfa0bc4179819f05b10076347849d093e1e7473e400f803a01b403b886702d221f404486bf00da12cc1fb809300ee219c04a88651082003c36986d1062a014406788810d521f92007c841103e21e40d088630da2385c21b800e834321cc07486dc803b0684044806d04120d6c03b88670da2385c5f58605075a0ebc19a8deb068a0074402420980da1b4a0d0c06d10fa1b4c1ad808900da01dc04a88650fb601442e386d10c72183c440836906ce190c0ba824a811301b458f806d00ee219c10d81a10baa1c8454f812500d60194044815d0c4614520d0c07710ce01b40d08863041221e41ad83ad075e0cd442086d10472388a10dc07710ce01b40d08863041221e407f8111038e0cd408e8841153e2fac10d835b075e1b4411cc29506b6025443286030c022cbc2f483ef0b560a040d38dea843702544788864838f01dc43383b312520eb4492812d06b61c820d0c07710ce0cc40d080f71c1105d62f0864302e905ee2e3817a80db188c036417b8c861a6c220867b16fe0c1c5c886e6819f2db41aa87730f160fac168406d896601dc433809510ca1a6c3ed87050e0621fc440887d0d6a01b42de80cf0bd20fbc2dd85b7108221e430b8ad702f618ec0e38afb06b6078410d85ab0aca1a2c346858b068617cc4c180d5025e182a10dc09510ca1a6c0f5828706820b04347830901fe17ca0f0c5e9098236b434585ab050e0d020e3c7db012a219434d84b30d6a185c56b817b012601dc434852309ba1b7c403821b01fe21cc27188f10a0a0c2c165841a82f71b84371866b02e2137439a87b106f1033e2de809510ca190c067817583e61972067c6430b7a01dc04a88650fb621042f688790c2e363c1b48367049501b60f0806d00ee219c382887f10fa1c0c440809510ca033c0bd84c301fe1f0c07f86890b8e190c03b8867012a21944208d8f06b626bc1a181eb02ea24943b840cf8d12171c321809300ee219c04a88650fb60f9c25f82d11082363c1ad836906ce092c56583430c1e21e46dc8abd038e218c0678de50bf10786036807710ce1c1443f887d0e0622040f083e7012a219416888410b8e190c35a869b1596168c37088790cfe148c59b828d038e08e2168c69b062d0a3603b8867012a219434d8335062e21020f0c06d00ee219c382817b0982130c6d6849d02220784102c48b091e2fac6fb80a483c301dc433887310fe156c20a8097025e09420bdc07710ce21f438188810e0a21fc35a8523184101b603b88670e0617a41f7806d10c604bc167817b0ae61ba43f0855f08860d1c73e80d901aa17ca0bdc3ef0bd21a2c2bd84c10aaa10740f08033021a1ef2036c07710ce1c14381806d07de17a4440887f0d6a21f404a88650d3605ec2b2868b07ea130443c85550c2e34340f0417b8dd22c8c48d406d87de17a443e887f012601dc43380950bc2174c420887907ea18cc37487e1040a157c300837b10c60d4440f888f091e01b420e4093812a2194049886313260a3443f809510ca024c4318873168a207c26b886d00ee025c43380dd02f602460488840851b0254432809310c60b0c439807710ce135c26a886d0e0a2d0c4c982e7103e05ec104898282f701dc43380dd12f5036e29c888d039220ba049c87300ee219c26b84d510da133c43a8331012622043818539039220bc17a83b101b61bea049c87d02f621fc36c8873099e21d426b886d012a2194168860f0c2e21e41bd8643051a171c049869d0caa21021bdc37b0d4d0b460bd8a5d10fd05ee43984d510e60254432869b00ee219c4eb82d11d9a32fc43c85db066206b450b8705075a0ecc14a828306b608945428053025603fc0bd8307014a046433f848f07de0a9a168c07710ce0cc417c82f101f20b4203bc07710e50ade30b85d31a4501de03b840510f2119c43f887d0c2e174c36386770d9612a42c441518ac61bc42ad40778bfa10142338393131e0b3c43984d7099e135407b886d000a21d444086a90a7228bc145840b071621441708c33091e0ccc2ad82b70a1a144c0618beb00ee054470387bc8817119c2028873000a220426788750d52263c16784d50a720a2c2fe80f71bda1bf41a0860916122fac205851315cd0e361c68874880b188c246846710fe025443288690fb621cc26b84cf10da21d4202887d006e22042098beb0b221aa429c855b091e214437e8657014a044451c441388ce21cc26788750c4600dc4408539080a135c436848b0ab51016233887f10e6133c43a85fd145e135c436862310fa12342898beb006e220420284f10ec215041ee87bd027e)) (q (ReplayFast.packedGroup 6 0x25a40b483fb0e090a760f8801f11a2003445b829d10762d1449f432f865e073c4d84433943a003a214c6d10da6142c34944018b32003a1fec2910b61073e0e7800e87f7135449f407b80f6003a09cc139001d0a7614e8333066a0b4644d801f11a10a7614e80f71136007c468800d116e0b0c06e82eb035a0b441ad8aab03d61d1c00f89d485a30a7407b889b003e0be4468429d85a2234400688b7053a003c5e2835586b61cf409142d1803e0b4214ec29d11350c26219800e85f32f1400742d1933a226a14ec9d91d820be213ec0170aba115c24842438486003a11ac233046a01bc1c1426f84fa09fc555426782e21e4a055c2c303162a3c0f980ab15a5098e131800e843b2d6400741d183a2003a0e0c8a1006a211a057c4870cda02bc2a741b18c8600020bac6bb190d053635f81b108f1049e30b8d5b1b0e0adc53a87070d962a1c40c889f1186113c35c81b30c3e13a2083cd97001d03364eb886a81830cc410140ad895a003a000c0010cfe1002000c14d0a4603042e28541015a07cc34d830901fe05b400084010cee1b844b08175019a235419889e10e22049a066c0cd0d36148c20086770dc2041c2a980c1015a26cc41f800f01ee2d42000c0cd020e05342a980010a66148c06085c50a8207cc2e7869b080216a433b86e112da272414e855882eb250c49d8361114a231a0a6ca6f0001030608380c10001033608380010182041c000869b019a05342a085c506c223340ba84bd11a505d63698db10f71053606688d503e6173c34d854106be16a414e896a819b02b419881f30b9e15041ad83b1052a088c029812b01fe26ba056c0ad019a22140a68107015a00042a0835b02ea223444f417580021a6c2008a6f0cee26ea0a6c0ad020e0004381889b02ea227a066c0ad020e00042a08361113e030629c8a6e81770b0c25f81af05cd02b6056810700021a6c2008a6f0cee148c29c86e112d502b60f985cf0d3602b42a0835f053a16a2056c2c3020e000425981f30b9e1a6c17d800f0b8a31f40ba8ed1080229bc2b78539097e23540d880ad0e0a25b2056c0ad12da257c3548539166e157400b87e508ae31743128a09111a1bd441784450182099a056c9d312c22234354891d0a7220bc1bf83a10dea005c05d8445127a09a202dc9d3001d012609580cd0259000608380010b8a093c2e781f300b60124111405b849e041c0f985cf0d36016c2d4814d0cda0fec2fb8eb10641016e2e28001049e041c024c29f0046336c08380010b8a093c14f8023052a15041ad81f30b9e0ebc1d487050e060cc44b6889d05a2376425c869c80472534464826f0e0a1b42000c24f03e6173c34d85a9015a00041fe854103e6173c34d89af02da05342d48049020e070414c84290e4611ac3c7821d052a0d6c02d83eb004612e44c8869d075e0ea43818331113d07060a6866b0cda186c1fd84891d6217da0a6c2a1029900062e781f3049e150434d85a9135e05b414e8049080215bc33f85c50442088c14a82a10e6a0a6400784210e861d541aa8a0d00020704084893686ab1a6c2e781f3049e16a40248223053215044d7816d0542108414a8221015a100433b8ed106b6171408381030972378c37084cf0a6e225c4b0833106a902b62e781f3049e150434d85a9135e05b414e8049080215bc33b8ed1020e2324683810309721b8405683db044502b61ed866b0cda312430d80ad0f3d0a76024835d053e19b411180ad07f60a742fb424f849e252a25fc2c305ce264c0da84be8827104c4a64543809e2242055c1b7004602aa083c4d50b8a24ec26a8107118e2294200869b03e6173c4d784d10cfe13642d483eb0f1e1d1450680c70a8205b4024856509aa22444c881ad0a8624fa2a0c5cf1345041e2e789a303e6173c34d81070b510a763938420820f07cc2e789af09b213441f5878f0e8a0d7c083800700920d74235829d09b213440f985cf1892087c2e2854107d61e243a985508ab3199436a4551803e07022a1c5cf0432150413a82a108d61e3c1f583f70906059c49a86688a8333e433683eb090e1e3c39485f68a6f2294448451f91d204f2277c0230a861cea271c6c1001d137645f800e897f150c38c44bd8d6a26ec5374247848e003a152c5670c861a84565897502b60fac3c7878b0eda1d44334866b090e0a92254c72500b6117c5df8ae4828f0dc40a3448d8a661572233c627001d11666e2800e874716c452f43638d6a36541b183a2857f18bc0074287940a003a107cc31001d05960b2800e834f17bc215844307de1ba440d81a70b760a1c10786b300320afa050c0a11105074e2f681d3124d11061a6855083b710ac2f486010b56076c2bc44378a16367220ec1dd001d106e45a800e856b0cc44eb89e11da60ad417c44158a1a0dea209c4cf1281102e55183ff0a1a144c73a8828880b2acc00741cb8396003a1ebc1d3001d0ece21a843f0a310e3622d89710b5a105a1bdc37b0a2218da1bdcc5d0a2a2f8a1b3c5df16210d5638183b0862f2c4c0074315878e13c468742f589fa320216ccb61001d0abe636800e851b246400741bd8a4611ec2ac4195832a06f2140c389068108e627786f8843703fc1ad8c6284131b1435c8458840b1c140e3c3b303430abc007419f876e1e541eb415b8a4a33f2097c27f1d6d033e28a8c30812b110c21c8c171b62) (q (ReplayFast.packedGroup 6 0x1c1437f8825001220fa188c83706220bc410c82fb007629a441986a70f210c4641b868100b50bc601d881d05e2059441b42f185e220741898821072600ec2c08005107e17ac2e584cf09ae20cc41585bb00de0fbc538845517c50bc640e844f104902ee35f86d30da2142c233837a807700ec41280bb107a20ec004883f05e2026c375893d099e135441986ff08ad0bc601d8825017620f441d8009107e214426a84cf0dfe189a172c6ff00b506ae41e86d30da2385c285837b1b620ef205dc03b104a02ec0d5834d0d961b1c33d84ab05d106ae26a8395104200ec41282e505c606ac41183270fea39ec0c0883e835700ec0d5882485cb00ec41284b31042027c41181ab851606ac189881c8517148c29c8cc9107d06ae000863b0b9e1a5c0d3835b06c2261c41f410586b60d8437e883e813f0b341938035013d02ee01d8825099e20cc0828181107e1aa426a8539166e135c415860f104e1f4c05d88371076171c30d861303562e946618431084e1d5c111881d07ae00d452a88230f9e0b0c0c8889484470a7c6f1814a83571aa459b8821007a0c4c16784dd020e107414581c5023a08543e7854109890416307803b104a0d3441082cf062602ec41b841d09ba041c0e2832701e21f3c2bb82390866203c0d540bb8c2e20ea01ec38710420c9c6b08b2b06e61034188851e807702ec41083310076188c41e81050d6a02ec4108223106e1704550883a8077183c05d88210c4620f441d8617106e278415c8cc105a61f3c01d803d162e0bc2111c9e113ae36343e74105907e135405d882106621c0c2c840bb8176188c184883c81770a7405d881d104606c441d40bb903a173c311883d07261f4c41f80bb020a208c00081f31bb22db4137816d0ada0db43be87870e82125441d83db16960ca4111821f189234e417286c30c360f5425840bb974a20fc40e8393104e1f4c0828823058602ec1738de30ef904164cf832b1016261205dc697000207cc6ec8b6d04de02ec082836c8c4f223441946258bda22ac52a851b13fa2d8a311c83b1162188c0b4881c8c4726dc41181b1107e1b4451d82bf08ce19645f142f3850e2f2c179402f805e2352305c035115d18260cc87dc8c0b07c442e45fd8c52194a2fcc26d002a20a416781c48bef1074048859c8bbb13543ee4289883a073c42c428385120a0c13140d38d16034c2ee83c283a708e473e400f83a6003a205c40b001d089e113800e8be33c2c00745cd8b9a003a067c0cf001d17663c1800e83c7078c00745d59cc2003a225c44b001d17464f2800e8b97174400741c5838a003a2e2c78d001d006600c800e8b7b1a1c00743ab8756003a2d8c981001d16ae3d4800e8b53205c00745a38fde003a2ccc87b001d1646479800e8b131eac007457b91be003a2b2c635001d158e4e2800e8abf1eec0074559905a003a2a8ca53001d15363a6800e8a831dbc00745378ebe003a25fc737001d12f66e3800e8973317c00744b79e12003a256cea5001d0996132800e894f12dc007448b956e003a21dcce7001d10a673a800e87ff281c007438d8a9a003a1bac3ff001d0dce59e800e85ff2964007405f80be003a15ccc09001d0ad6472800e8567241400742b19202003a155cbbb001d0426084800e85532be400742a79536003a13bca95001d09c651f800e84db282c007426b8d0a003a03cc079001d096e12d800e84af095c007425f84be003a129c253001d09a6155800e84c30aa4007425d84c2003a12cc25d001d0946312800e848b096400740818102003a11cc245001d0886135800e843709a40074085810a003a03fc07f001d077e316800e838709b400741b98386003a0ccc1df001d036e158800e80a30acc007400b927e07c442e827712d2135426b84cf1222252c0dc88b70d36002c02888d10662086c06d819912d625745d686b5059e088411c83a904e218241a0423987de17a41988221075207841d682950aaa0a9c2ec821e84430cc41ad83730c820dd437282e1091e148c74c81fd0ab5086e19881f110ba173c0f9821f04420a5402983a9043604aa028c93f04ee135426b8911099e252c0dc88b70d3607c442e803712d614e411c835b1b7601420d3c9a718c603fc5f682fe80a324fc13b84d509ae2444267894b037222dc01b896b047214e41c5885103921bbc1c4848f0ab60b840fe8051121e144c2db81a718ad08e6354853904720fbc40384c10222127437e878118ae17c424582e1071a156a11cc1f110ba000431d86fc83fb0fbc0288251057106e60f882cd064e027a005c4cf1296135c00589108333036c353400b835a002c53d88d0801723f441d82fb12d207c442e803712d614e435482390332173c0058bac833325ac1a785050d3607c442e82fb102207f466186c90d96293c33c86b70332002c00089a70e360d7c32741998a0a07c442e88f7102225740dc85871db6066214ec871001d09de49f84d503bb09dc35f829d11a20ad44b5800508761b54491800f03ba09244f242b58dfe10a214ec7050da20ad40f886d3053a385c491850b077909de1fd842904ee16041fd87051882001446842778d2e07c442e85cf127e257415a88d104ee22dc49784d518820d844d38c630d3e294407f82ff17de252a22bc6a911d50a7638284a681b71c0c06d41f1853a07c2227c8b102d10a7600f88d1053a) (ReplayFast.packedGroup 6 0x15420cec8a10a5e22b20a6c00908822502095c6570949049e369850b13821b42060c459023210dc36940959b561dfc2a5835f0e1900be4a184d50182227c017809510c205344a1812712da0b0c4e480e1003a27440958812829b049c4b6819d12c211640a6419d824e016c4b6414d9286030444f814d003a03a404a886115a600ba0c8c50b09190536093896d00b61da44b589610dae183c15f8dc309b6025443080c1113e06dc0a68943005e23fc40c899101d6038c60e8c4d03ae34720a6c09510c217844b541278182227c04a8861029a00bc5a0896112862d0c00e84d7033a245204ac0c1113e02544b6814d15ba086447f8605032225842e982b70482049a0c8c09512da16040f380631286030444f802f029a0b0c17482e70052086447f8819061203a407188d5003a1c3c025819106b6242a0f3c2190b0202544b680c1113e053401782c311fe206417480dd024a0b9c07f802915c2064c38780e31285076e1ee8714812b0864302809512c22b7401780c1113e23fc40c81e703b6178c00e89d10f5e204a0f3cadd11aa27240b441db805e030444f88ff1032178c0e6c3750039025604880950da9054e2f482f0812b2b7401780c1113e14544e8850b0a22250c6e180e1012904ee1aa83a8822f074c00e402f805e218445d81530069032601a84b300de045c509402f805e03240e68961003a04ec4b580c1113e0e4c47f881903a625b4038894283a7016c38580ce82770e4c060889f027611e20e6c02f117603244b580c1113e0e4c00e852706ea09ac3d782a915ba14520d5c713095106762458943099e0dd441a894e805f0324017412b8182227c06e82eb041e2b42090c5db03cd03264b588bb0182227c064834b053a2352064c0c1113e22ec0648961036e2bac17640c9824223544f5864d019225b4060889f19da27ac1ad82d5041e2d8c08c8dc2824303244b6805b15ba1c12064c0c1113e23fc40c8351019225aa060c0c1033a22ea060c121025625b406088d511fe2064396896a8243007407b8107024104ae09580c102420586385805a82572b7c06088d510c225ac2f0829f024204ac1074151819e007209dceb3097d048609087a51229048609080c111a9048656f886112c2176c47f88190726250c4b5829f0242007407b813b12da185c1ba881309e2111c6878209035a0f1c06287c701023a0209dc96b095a04ec36a86d30c1e119c385866f1b8611ec0ab84eb0ab504ee28a87690e161162090c96b15be21840ce88bb072623fc40c813f0e5a25b416781210e1606245f286d31c2e0d6c3f6412192c22b7c430819d117625ac47f88190e5a0a7c4b68203059e07141c985db02320f9409586d50c1e119c3378dc308f604ec090871105de073420f841706e60e441cd84751ab904ee167826d15b623a412283468257046416781c515be218428580191b861c443e384bd15b603540d68b18823314442ea410584de19ac13982751555028e1ad8d8e80ff11ac3da406b85b20b54355827106862a2c1d180d5150501862e78697132634c40f981af09dd00f605184ec80770b741a08343048604ec09b80a505660eac03f81c2803b0074418400f8342003a00ec1ab003a20ec01d8037104a208441e8827062200f441b841d14f500f635a8c830c2e361c5cf86c506a613d43ba87a308e2329c31f8c19079619a40598488807700ec41f85eb00c220dc26a803c80c306ac41082cf00760fd4083857f01e21f3c11c8ed503a500f641f81db104a20ec0d5882100c20ccc40e829f0bc200f4411869b007617ac00e883d0c2e19ac31d806b0596126438d85fb0ca21f2c145869b0fa6129408280a7073a0c1c0b0846a80d720ec00e883d053e178430b866b0c7619bc1858c4d007617ac41387d304121c5c28087a109ae122414580a7094901860d581db104a00f4410803b09ba103441b806b103a073c2d1806080d720ec00e883d0c2e135c41585d3104600ec2f5829f0cd619bc31d847b05161bf4252838b00d60544095804903fa0462145c01d107a0a2c1ca41db807617ac26a83770e061be40ed8b52862306ac410883b0ba6178441b836b10390bc62dd806f070a04344f941ab803a20f40d5883f006e2094184801d107a13540d5883f006e025c412803b021229a41588051106614ec088855d100e088e1d38a44835706ac412803b0bd6007441e837709aa1c0c08486f903b714f41584071974a330c17e8d1300e2109a0d5c01d107a20ec41387d3069a2e9466182fd1a26109c23681ab1abe178414f89311bc6088c10f827b0d4906ae00e883d10760d344138ba50fa6330c68982fd084e29b441b87550e82062c01d881d081e208c1618d31112a051e0c984cf1419018675087ce803b00744118061053a2092030c1471042007441182d5007606ac41f8387107601843238837103a0a7c68d81eb144e044c1ca406180760074411840f103a06ac41f838710760a7c54682d50ce2192c37f8343013a03642da80610c7633e441541ab801220ea0a3c03b003a208c5468147064e278453c4147803a208c0d58147104906ae00e8823000a2b3441f401d807606ac00e883a835717a4535401d872a0ca40d5882105e20c442c08219007613543c8801d0d7e0fbc2f984c101fe14cc57081eb0da21b4c0ed837a83570bc410c86bf065213540d5432989aa))))) (q (q (q (ReplayFast.packedGroup 6 0xfc408588ad0bce0fd42f588e30ffa0f5c0b285a912b612dc4a0860f08c6136c08b872d1a261b2c23e84e88063033c01780270bce0fd470d810b115a0e4c17788e30ffa046c4a083d70e5a12dc5ef801d006231c208dc6ff0bfa064413988e08217009c483839307b2081c177863b0bbe179c1fa83d70b52256c5ef80330c1e322c11b40d983be0cfa02fc32703f60c6418d820b0845009e49d839300be214c1778027003a03644a086ed1122150c07b85610ef6112a06cc853053e033c01781e306ea1f742ca8ddb01021dac06c40db84860a0206cc2b511c22ebc2e582771cbe22b2013c05f10a60e4c1778c031276036c14f80cf11c61ff40138891036e0d2c698839f030e060c38e821104f6346a013c0cf005e0a7c471804f1ad60b3c37f81c5115a06240c2839d06b628641a08373021e090c3ee80a5018a03c406c80a705ee06b4542821f044a17ac2d080270e7d036e1c982ef00be214c49d80cf005e238c3fe89410dda1cb444888ad064e0e1c50f8373081a1f7203bc38705b1017e1c982ef127604dc0a680cf005e01dc45680db00be033c085802e81b71aac19681b905ae07fc08d8da70755017e19687dd0b2a018c0e880810b9a010425180db00be2984208838280ef05342b385c111c61ff403b83331122178c00e83750fba165403181d1010219d40208db3067501de17d814d11c61ff40b088910bc600741ba87dd0b2a018c0e8808103ae19d40208217075601da0b0c40d1ad105361c982ef02c222b411d814c82c3033c523802e829b224419981ce826f24ec067802f072606944568137066622440a6823b05dd05361c982ef127604dc1998891019e00bc0d288ad02c2238c3fe85e30b4600743ee85950102018c0e8867500820cec22e83e0826f04dc031821d0726090209bc393026e08040a687dd04830bbc067802f034a22b411d8891039f073c750414d826e07ac067802f034a22b447187fd0726103444882ef0bc62b8400e80ff16d104de09b814d043b168c3ee414d819e00bc0d288ad11c61ff41c981d104660eac177840d1122178c00e838b026209041a14137819e00bc0d288ad043a0e4c0a6826105de08ec09b88908477033c01788e30ffa178c1bd414d829a08ca10ec09901b60bfc10e82330fba05360d681cf112234c41a5814d003906962f5832d040e06944f3809900d20bfc2af87dc82c3033c017806f0b760584456832d040e069406d823a82c337bc1c982ef019e00bc47187fd0bc600742d1859503c61f7404081d10cea152410d8155026a0ad20a6cce5026622a208bc34d0de62242067c39305de021c35a86bf0db2238c3fe83930e12150c1a686c7029a0d8c45686c909e2033c1cc83650a961d9c00e40cf810e186c30986b50d2a238c3fe829f0546198c42986e115ea00d2043c0cf1282058408b88530726169449d82bd07ae09943dc80db0a9a021c2e840cf92820584067800482c300141c986d902c22502132c6d900b6083c1eb82650e161ee215dc24705750e46224844d0b1d045e00286d91282238c3fe83930722224435781168723250436c8393009e1c2c1c882cf041e0c0c3dc850b048e39f21c8c04f07261b643858941041e041c2b287b8871b14e4017433b875612e20f0c33b03c22d1400e432987260ca219dc80911de233406b895c826f214405281371ac10a4e1ad833b0732055414940b984720dcc2198221017221421c2c239068d0dee0f1801c86df057400e415782ae00721b6c331050d0dae0cc859a86c304245a6831e867b14342fa433989a22532194c79b0623138c00e42f18a1e0072177c00b05a10abe056801c85270d3c00e428b91160a7445382c3120e2cc4142c1e1003909d609a801c84e717bc22b426f8ade391a12cc3dd055d084e00288cc841311a404dc4cf0135079e285851117f1026e2858511159d007e005889b003e026a095c2cf05b60b7401887ff02561f740f3802f0412084c21e882884270b7416d803103ce00bc0958209059e1ffc0f087dc841310d44bc843f027e21ac1bd836f0035079e16d82dd006204ac3ee83c1099e1f5429c8dac83c30e4c271412b85ba0b6c01885dc815b04fc20a409b913625a404b893e80630b3c04080f50cea055419e821b05aa00c410484670af6026c09580a48063020407a867502aa0cf416a809b014a09040ae82cf06720784018808103ce02b40fec885134a234a056c5b1015a155c06141e789ce14642c48a2483c30294040821b072604ae19b8c5a813709040cc808101ea05740aa84e7067a0ce4344809b0412004c289838d0b120a1409585610ded04ae01780051449026e07a808102aa0cf40958467013504ae34681fd0c19026e16a80f5010219d40ae815505b6090404d802f087200c40cc81ad09ce0cf410d833909e2183c12c86010526084c28c812b015a154c0928bd503c20fbc0f38ad712bd079e56b8425128104ae344826e813710e404d833d09ce1a24346865703ce04ac30686cd0a31090604080f502ba0554273833d0d1208842de860f08c2004c13b825104821464137c4f1025600bc0028ad711a504ae04d812b0aa6079a120c08101ea055419e85bd0cea086c16782d5014a017419b812c84370eac0e882628107020c1ef4209894e12b4009420383be23820fec2850435062e0c58c5283cf214466541d783a2) (ReplayFast.packedGroup 6 0x4cc414420183ba08020ebc63b032d03ee09984bc819f0bb417380eb058a1cba032c06501ea04b2061c02101d6033c1764067826204cc13a83ab003220a4033808103ae029424780c281e703ec07988288407069c1fe81a484030bc45fc41ff81ea03bc414413f827e146a07ec13f01f9055609f851c827b04fc09e401d82aa00720acc159003907ee28a801c83ef144c00e41e38a1a007203dc07b00390206040801c81eb03d400e40fb81f60072077c0ef003903ce079801c81ef03dc00e41dd8a2e0072098c131003904ce099801c83b31b6438541d38db2151a0e7c6d90e1106fe36c854483731b6432f402f8dfa00ba0d3c6f5005d069637c802e83471bdc01741978df600ba0c2c53d005d0606381802e82c317bc017415d8cae00ba0a7c389005d05361c5802e826f0e04017413586fe00ba095c38f005d04a629f802e82470ddc017411f86fa00ba08dc387005d045e380802e822b17ac017410f8d5200ba086c6ab005d042e35181a681b70b0c44a40d38d420de2067c40b09750326186824c818f2a8c25d40bd876e1e5a04fc4b3013d02e62db820c811f0da404740ad803627aa00cc2db0031026600d8322810f17a4086408583e2196a041c181004d01f601388c680f3077444d40618da61b44233820880bb006c698403d8a6a00ba00dc05d06960074030807b06ea380c00d843904ee10a40498979000a03d4017807d0079006e1a5801d00c201ec02e8e03072601e400d407d8062145203cc34b003a017401881d880ef1bfc017406180ba0d2c00e8393025601dc030831680ef0d2c00e812b00ba0e4c03b81350262029406d801b805e12b400d407786960074095805d07260d0c030c851005e074c002405d869a01741a5801d06ea19cc03087c118ba02140ae4061869a0d2c02e801d006202b202ec34d00ba22e403b802f006e021a02ec34b003a0dd41a68439088610a44358081048e04ac25e813104360184339805d062e0d6c17d88b905be0e4c19b812280c30d2c00e8375069a10e4221842910d604ac25e813101020c5c0528851050600bc0cc800480bf0d3c095801c808f039406f872e808b01140238ae10fc500f609580db055200f201fc099075601e40e881c2807b0294428880c80631354013c03f007a013c1c985610726033c017803d05de0b3c013805f007e00c403e841d020e036c048820f0172007410b818909b2241c0308d61021e29fa030c027019e00bc1ad8851073a0a5414f88530bda21ba01ec0270726224403082ef007a01f61ba843b080a3acc21487dc807b017c456803f0062171c0fb88e30ffa0e4c4a08bbd0902344c6948ceb0079018602f88ad007e224400e834b1a6206b44cc835b0ffa238c018818900c2214c013807d1282024410786251c3501f602f88db115901ae39682ee80c32db41af835d00f9017e0188027019e00bc02f838700d60b54041405f819e00bc3558031004e0b541c38a470fee08b4196803507e61e9c3ee84d30c8a241a01fc0bd115a0e4c030802705de00fc1eb82d504721fea01fc05f023625041c98bbd0062344c3fe88e30b8e033c01780bd115a0184013803f003a1dfc69384271456031c0108a470fb9031e3aa82190d2e16040df8193032e169c01a80c907d100fe067802f017a22b416a803f004d02f608d894100be0e4c5de8061004e238c3fe83d705de1cb44c9804b003a03741ad837519ca1f7404085d1067a112a030c05f004e033c0178853017a22b40858031004e238c3fe811716da34c46ec899306be0d740638de31006018205ec853019e00bc01380d3017a2502069c3870d561bfc2fe814f111a1be41a48898817b0e4c17782d500be033c017802711c61ff4076801d01070dd401fc595007d017e0188027019e00bc47187fd072622442a186ff05de250408b830309ba007404a88ad070e0c94035403f870e0dd401f8ce50c1100fe1c383751bda0c5c1358ce511c21f740ef8083017a0a9a018c027019e00bc018803f11220fd42f582cf0d2216dc20e810700be034c06cc115070900fe1c982ef0062009c067802f007e017e02f819903961f742ac833f0b32238202fc5b70e9e14dc101403f804e00c42db83f5007e27f41ee836a807f033c01785eb004e0fd44cb805f10a6178414f80310b6e047c06c863b0cd6183c3a787d9039600fa06cc5eb16d615e437e84771159017e06c812900be2382094c027006216dc1eb853681b3009c06c803080bf033c01785eb004e00c41fa861d13fa1a44250821c8063017c1f8802707ea033c01785eb006222440d18107059e31c400c80f90fb900c64838e1b0726033c017802705de00c4429811b1282017c1f88539053e177c2f588e30ffa03b46af801d06b60dd437e8ce50c7616b43ee866b0332183c2cb411b804e033c172802e80bf033c01780271c36017c085c2e51281017e1c982ef0062214c47187fd00be2244076801d025600c442989070726033c01780271c360bbc2ef829f022e24c44f5835b02c6042c1fa85eb013b1a4404e834280bf0e4c067802f004e0bbc0188853022e27ac1ad85eb023622b4166805e8237009c1c982ef083a045c47187fd012a00740958cb706ea160c3ee410b804e045c067802f0bd6238c3fe87f50a7222b437e8dab012a18ec0944031920e0e4c067802f004e386c17785df0062)) (q (ReplayFast.packedGroup 6 0x42c05282e107de123c26084170ab6127422d8b46825700540688ca481ab002c0688e56813701f4064812b05de005406a8e570da21b4c233809a8257005403e80c900a60bbc068c34f0a0a354a032c01500fa032402980d100ee04b403b835900ca01f2068c0150192014c06881e50256227406a807883cb005403e834f00cb019444384d70e0e0bba068c0c9002a014c068812b00c22272095c12b00f904b644e812b836e0e5a068c07d00ca2e5a064c127002a014c068807d11a2185c26b88c1099e032423d848f0c2e14142ed88bd0fce091468786c512de19bc05283cf0d72057c39c40c99182232409688a1059a0c9c549845302560322096c8c9118214142ed88bd059e053c68786c5078e0f3c2b8878b07d62ff41f782730049034606888d3110a01f409684cf1192057603b838d0ab904b603b81b703ce01f426788c9021e0e340d381a50c7605840ae80010b8622844608017025624aa068c885117a1f9c07688d08133053c0524065836e019202fc0d10d95014e02f80530132217a029c07d0426017c09382ef00a6026603b80ba80a7227400a8ca507ee026402940d5871a005c0d3847b0c762222029c0f7053e176c0f2860f025a0894157805306de055c092808101aa09ac14d82f6825b0a7c1128053025a0c9c45c857d0551079614f85db0b1e0f3c1e882250cde34e40f24213802a017c09385db05be006c0db82d102970a7c0a540c187960ada02fc07d0182005402f82ef1352084c04c80f70ba60b3c10f858b00f619dc4d6836e84271f5c42486bf1312210c42581b303761b2c36385010d6e187a090c4d71099019600d82e705da04842578a4e80bf005406082ef00be03dc0328099835a03dc56d40658c2e0a7c2ed844709e20dbc337807b08f6156c0c282450149017e06082ef0426005404c805f01ea03bc0e687fe80bf0054060809900be0dbc0ab8081039a04cc3ff405f802a185c060809909e2078c0fb8bfb00be0834441405f85f60cdc365806500be073407d87fe8427005410d80f71b9e084c223421f848a06fc052421b802a02645e141e9837e053c118836e8183211c06088d1110a01f407b80150c2e07a4365821389e20dbc1678245037e08c20f4c5db0c2e221407b88bd01a213c41b780811b9e140427a85db0c2e313418588bd0fce307439780c504da20a2068cd0f0d8a25bc1e786b911e90306423801511a206dc35f884b088e13c40634027852205340524015802a225c060895f004e2d3449d402781a200c401340d1919a24ec06880c112be0054194889682370ea41588131068a08e4129801d02b203d407783b281a324ec46680c112be005444b809702460dcc068821a804f009c08d41e181ba055a08dc93b119a046c060895f002a225c04b810905620e94098820a823707a4013c027023603044af8015112e0dcc068821b03c607dc1098d9d10b20b640f088b281a3034407a87cc8437055c1b78133043d084e0f181f71b3a0acc12387cd068a0204098821a82370d6c1c98213002a225c00d88ef1012046c02588b283d324ec46685910182257c00a889705020ebc0d0805104d221640f481e104750a061d0810883db061415841898036012c1cf835d06be07b2060c189119a00c40c488cd000a01dc060425b8c061804374413b866a055c0988925027506260c48aa70e09087613a821d02b2190412d834484bb0e3448d418984ba1b4423382bf1b3a24ec26a819081f304d40d24015802a03e407887cd03120db4466401583120054466425d928e133c49d4257832e0d040d2844502290916167814e843f02043e641e98f9204c4052418992ba0e4c109818911660c9c08d840d06e62cac3e641bf829a0a020a7c14f03d10626167818911de20240e281bf0f9a03c456d8289053e1cb40998343068e095c14941bf859e062447788090e5a06fa0c4c95f000a257412280f901e21f34143833310b20a7c00c823906e6087c1ad807703120e72122c95f04da009c1678adb038a097415f8467048a3674474834684bb257c00286d109aa01da0c4c95f031203dc136828306de1b54040825d188e1f32141c95f000a062414180f71c4a22cc36d885905e207743668d9d054e0aa60b082ba854f25746e7857c85071b443698e1708ce0bc46ce427b84f60faa140c131068508c603d80a4845f06040348135076224941568231045e06140cb893d1b72069213dc7890f1e333c3a28a0c84e7061473c426b85a62fda132c38d0349047e08f81810761098604080f506dd090e26c891283d3090c1a040118022292446581e882a7217c489841302a6257a0edc5df1226174c4af85e110be25042e38e5702a7076c0a9424d85f2003445c899101ba0cd41aa424180f60204320837310d60b7409987c884770b54459417782ee211a11bc34f0105069e1c6810f034d08b642f8001117104de0348135826e04d4052410d821a047c0d2421f91da1b4a10ec07b02b1049e46989c9024d082e0ac8253068905de46888bd0fce05dc06e807d01d2085c03888d303f6082c17382c102ae0dbc09981bf010220a210bc4d500f9083608d82d8841706dc10788cc82ef0bb445e87e7041605dc469420b836e23340d680910e9e082646084d700f905de038807c827b091c22184bd068205dc09e41bf8472006413a834682fb131c0be81be840f) (q (ReplayFast.packedGroup 6 0xa3205ec843113a273410240b3908a213c45c408f83420582012c027000a1f9c45e807d0d2a005401288470256221407488d10ba606ec161899119d2032c267852b1192040c0598499020212c40e38587011e02f2081c0270d2a005435e84970b0a1a0a080c4990962135c1e387151181032e0138005002a01f4012812b110a06fc46885d301d206ec1618ce91326264446988470fce22f434a84f109ee140c0a181c70166126406580ff0202040c46485e915c6135c08288c1049616ec2f983ef0c761a2c26440b3802a06cc01387490e261cbc3a8863f02ea306433480b30a11071e16180150ba6009c00287e7117a01f434a85670c8635dc4ba81c709320f8c06586bb02020c04081846f185e1b9a0e3c0150ace06cc01387490e5e1d8c3a886bb047e19220ddc027000a06ec03e41bf968a06ee26781c0825732d44234025804e00143f388bd00fa00542ed812b110a03a404681b709ae234446988c11322228413882eb0cfe0b141638c8d0b16163438f860f078e1e3c26788c907d6044c565880707de1b442aa853b004904ae03e8027000a002c095819d0362135c26788c1119217a41f780870bf20b3c5e582f30032127452b41ab804e0054397871302ea30641508508834b009c0ea8014817b009c00a85670c8625d41254061802a176c01380b70c2e1a5446e8c1d0b1611bc05e867f00aa117c28484b500c1068e15081ab0a12099c372417f890a0fb2036c2a100d905f61b781570102081a0b9cb2702fa13020a6c1dd0299046e4508ac51191034616583cc815f16ec2b985b908560a440dc40618d42142457d405f8dd2096c2b9828f0371009e030805f004e171426a812306e608a202fc0af00c2009c00a80d100be10240db8d4f0d7e048c08d405f81a2005401380af00be13fc20481b70a41017e00a80af01a2176c0138061072605cc44d86cf0c2e221c02f889082e7005405780d10bb6009c0db817309aa185c46e8447169630740b5858b09e613f433f846f084e0bac3e2878700560f4c1b38483053219443344173815e01841c98173074e042449f4173815e018435f8123075e007c18f40ab836e176c05540d180c20344429812305f103362e28331050e0332057c027015e05740308027022e135402741618b76249a0afc115085605842bc414f95562aa447840ab87f202aa057c02702ba053c0138409002a057c2ed8061022e26dc01381b709aa238c45682c302e6045449f89910246039406f82e7029202ba0b9c015036e018408b899482bf01840af8473004d057e19a8117038d053e013814f02bb13544a040af834606941d7863b0a460a5415880af1a36057c2d0414f80c2009c08b84d508b2385c369814d85e2238209cc853001a22b207dc2dd01f504b608a849d02520fbc265409f857e027a095c2cd064e0bca093c2d5039a08340ff820103d1034626a80268137159c0f98bfd07c609ea030c217004f026c068802703020ebc1588185034a043c0304085802a174c042411f821e0992068c0d1004e042e0c0816881a30344013810b021b0a7445c404186560102085c0d1004e00fc0c0839302460eb41d7832b0562220c0c288ad012e1572068c027002a034442f803f113a042c72089408217217c013818102460ebc1588185032e18ec0008161055e1572068c027007e009c0c0839300ca03444298843012e048c1d782b1030a1572068c0270302000431d809b01830ebc0f681968137048c013406583020454029c123075e0ac40c281a4809706140eb4041823e0ac40c2810c807f060409182cf075e07b412b402780a60104013803509660302013c053008207c4032801500fa01dc025810f071a06940ae835b03f6026c03b838d034e005c23d863b03e2174c334860f004e01dc1c6810f002e0574288850b166e12441da8019007e1ffa04dc01b01d2264c3f188a30e39012e029806500fa010402584cf0135030603b80608137224c199840d13b2362a025c4cf008a006c45788e701c2264c02581fb01ba0d6c1b7815706e6020409987d480c7006c0254041802a014c03280c1071a043c259807d006a010440a88fb117207c406888b911f62054189889d00362e9402e804b1b561d241ad835f08420a8c017839f0c7628546eb40278392009a020c0c1096600d41c6810f166e01f40f886170216185c2e98313013607343ff80f50102018c0e88041062a0dba085c34f02e5030603e817f018103262e98617019103060608e5681a3178c1da889c818303041a785051aa607c2060c313018207c204cc1bf013103265d28ef31a421b2c36387490a0215c2060c09b172d02960df814f0756029403d848f1629026e30b85d31de6006c0228ba51a4229d417e87490ae1009e1c6810f034e009c0d2406580ca049a033c351013501960328885196a014a032c07d00ca23441a888bd01820052032c07d00a6135c4608065039a03cc09c40658d7e07f40e6806703fe055a029c06500a6217c03b86d102320324369405380ca211c02980d100f9026e04d863d036606ec6938d5b0e5e011c4f440d1802a034430240d5899e2152068c34f1092030606087068193142c04fc4671849026e283846480cb019403e80c900a6026c03b801501aa043c1c68b37001603442eb812b013e22e4167814f02160dcc0e2886a82170e34087835b029a) (ReplayFast.packedGroup 6 0x506124800480b7016c002413d8ba2001209dc61d0009036e00680da826f21dc00241338bce0012095c3f50009046e3ec8004820f1d3c00241058b6e0012081c7d1000903ce20c800481cf18cc00240e5967e0012071c5630009037e29b800481a310b400240c997be0012061cb8b000902fe1ff8004815f003439940ab801a1e6204fc2510009023e1ee8004810b077c00240738b3a0012030c59f0009011e2ba8004804f17b40024025800a179c1eb81a1066a08f409b83b0802b041c002400d8b020016012800511c60032002c005004d0036012807d001a08ac456400d804a1ff403e800d004e1a5400a806109a201cc04285c1015618144298d770c860a940d0833503d607d40ad85c9046a184430c81ad008e2642042c02500e60b0c013800d09a224dc3fe8695002a018449f8085011e06dc4d080b715a6307407280df028a0524064890707de027c2a7847f090e066c0f785a103560da4727409f801a009c29185250a52130c04f8916811f009400684d1126e214c70d802500fa01bc04783ef0b76277a039c02500fa224419885c5050e08a2030c02500fa0094471829d00c200542e0800d004e0e4c01288ad0186134444880ab10a618146bb833505f20a940f583f70c820e0c03d80bf00e5018614e800d004e009445684d1126e030c448806110a60be41ad8aab03d602bc48380c989b20032061c02501ee1714136822880c3005401288ad001a0184268893715a6037470d85e9004a003401383ef010e073403387dd029a05cc0408467048e1a3c00e86d105560d02030c061004a0034013885303a605a2030c0250ffa00944a08025115a0034013802500c202ce0e9854280c3005400680270d6a00940db893f0eba0bd427984d900c1026e3a0809b0e2d027e0f7800d002a168438b875112c5026e0f782c91419023619880f71c25013e441833104f1009626a800d802a02342ed8025001a01f44718027053a22b40278941127e1d7456b84f1013606dc4c88c1d1bba0374274806709b6006204dc891039a24b4033408d801a214c012807d002a009c09c833506260814448893f1282185c56b84f102762ddc080406786de055c04081330fb9013e027807c801b009c046802500ce0054006800501362b5c27880b3110a03dc0ab809f04ea006204dc08d004e1ad400a800d137a1afc00280670fce22f430a809b036e025c06380c313420b1430f409b80ce023400a80270d2a003435a80050fce22f42ed8025110a03dc26b84cf1182232408d80c90ace323404d40c9810e17e2046c02500ce009c002808c813f03cc0be4067804e001403386bf013e007c1b080bd8016226a04fc067004e1ad400a800d0bb626f401280050c2e29d456b8ef3189a13d4059809e817702043ff409f813e37ea059c5db1a3a12bc5d1409f804e00543b28c9b08e1019e033896900ce009400680150e0a01e40fd831d02061a4c2ae8ad309d60782033c025002a00342ed8027000a027c0db816b183a0a740228067002a06dc0138ad3168202dc16180e301d60d5c3b987750e2e1d942b587ea813f0094027889d04820cc407b801d0266181a027c70501750036013809f009e00140068885108e02cc4ea8108816700540278027000a003444287e7013e032404b86bf018d027e0138005001a0094046c8d303f60734016c1ff02f900363028027001a00940278005002a185c56b84f1005a210c0848051056204c4320820a805b005400686170ba6009c56b850109ea1ad453a8025000a0c24016400d804a003442f81fb063a087404f400d801a009c0278005017a0cd40598205049a06b40804067917207ec45c831d043a1762027c027009e00940028313108d013e3028027000a0b7c08286b5002a29d401285d30c2e2b5c27a8501005b0d4c00a8ef3004e1dcc3ba875508e215a460e8ca70c7e17fc0168194804b009c34a8015004a039c3fe88e300ce176c0278891011a06dc4a08705127e034407280df136e22b45a080b702920504095858f0b16313433b87170e2604f41c883c9034619ba09ec67d0cee009c00a87850d5a01b4270852d084104ae382897281a3005403380e7009e22443fe88e3011a250401281b70bb6264417588ad0cfe0dc42c582d90c1e11a418e404f804e039c012804f0e0a25043ae893f002a019c2ed88e30ffa1a5456b850709f23134198829d115a02dc0688ec900c10346013806d01a20d6c1b483a91a22322a068c027002a2bec0ba8c1102de0c1c33f80d080cf039c095894111c61ff400a813d00ce224209ec0e7004a0cbc429412b804a039c427885281cf039c00581a5004a039c06683310e0a1642082c0cd06621714143820513b21efa073c0e7034a2d3444d4103936e22da073c02501ce227426787051126064462a86d081cf005408185db004e0414073802501d206dc56984cf09ae0bac14e87e3169e0b0433f82c5058e22e445188a70b161c7c382860f0f1e22dc0c883bb07d63034565808702790416081802509e2041444e87050dae31540c88b96820b140c27b80150bb6009407481b715a60bac14e87e30cfe0b1416388a3191a162c3978611116d040e08181a50c09040e0128027000a02f401280cb016603a44c884cf035a040442f88550e0a064404f86d082030cd40d082f906b619042d78aaa81970034195885f0e0a)))) (q (q (ReplayFast.packedGroup 6 0x58c6f187130e961d640c6808b0152319a02ac14900aa010c00d812100e2135c46b40558036052405c80d500861334038404d910a00c410680630351012600181490072057c0418036807b02e45cb4039853a000a012c08f0322018200ec181007a072407c4003803a000c0128173025602440b7819502b604640a0813d0a160c3a012c01d00060094019c07700b5009600e8025000500b602480fc804b04ac0488151001a01f40ce82ef001222140748991035a056c08380730f7200e413b400d8e0a016a001c003001a0454095801982de0b3c56d8691038a03c41e180d90031008e46488af11ce2004396400d800600344a080cd01650036001800d004601f4282823702de2b5c3078adb0282088411c8bca8047000c008c16f14f5003604e8003803a000c008800d004600941a8802100561f8c451884500e222da015c35116860082011c00d0022000c00e8023004b22e44a0811501c2014c4694023803a008c5a688ac80470d445a1807d03020092006c011000600740068029128232940148941010600ac02f8022805706940114029969a008647187fd10a603b449f400d80422504652821907ee0032010c0110106000c010807d168a2282010c00f034205f4099812b066a089c06440118006007444188870fbe2274008806500d62212008c003112222740088bc31122141456b860f034a2e5a008c003113a08dc44288910a0a003c56b860f02a9000e00e802d000600ac010807d00523294177801100fa0114019805500fa082400d80ad01ae24c46d5835f07720edc46b8731142a100a019c07d108e2124422884d131236ac17e8cc3009900a61778029102a23ec45c88d310be076c14f805d031206b4307810680530bbc03e8029008a00cc02ac8a30c6201c2019c10500fa04ac12e8033006f05dc0fe80c68067133406b402985de01f40c5884710921f5c42289890051008600180208057000c00e81a903c607dc0a682a917f5008600e8064800700dc001807d0276020c4ff4003806e037400182851949001e29d8111044609f2001c0dd003a0e4c01b802d031622b44a08853120e24fc03384d30bca02dc35a82c30ffa238c09589370bd201fc001802106d200ac0198007013500ce3c585e50d6a1ff447180ab0e2e1a0c062849b01de050c276805902fd00ae395874b0842063c02c8485054201b405a861b00e900860a7845111e2264406980ff035a03d4092803300e5000e2f480b70bca0b0c010800300ae06d4112899100aa00ac069845106d214244d5846b015e100c3da86830cce1b8426f853081a7127c0e683c280ff1ad421786130c7e05d403680d306d201fa077c61b15ae073427882610fb903760dc8037805a00dc03e815f010603bc729406383c607dc5fd4037805a062c00e803700c625041c980ef0047133c011406387260c4409588ad00ce018c0f181f711c20aec00c863b1dae0d6c15980a583321f72031c06700c6041a033c085013e04b44704063835a05844c880dd00cd00de44884cf01de224a016c01d005a00dc052813302fa04c403181e3055e068c15441318276062c098801b05de01f426b813e80c704ac13080c8809b344c2ef806308de0d7c3e2862109da19440264131826201f209fc07d114e23043f888d700530b0c02e8ba513260bf46618d130052109c30f8741028d04ee5e1807c806f00b4052807d006e234c442813183fa04241d5813102b200e412f816a814b0074016839303420554042809f025a053409f81a2805b00740168133025601bc0e680a505ba04ec4f9402d82ae057c04181fd0b4600b2041c01b0105057e03e80371109055e00e83f7072608640b481a1010a027c006812d029a04fe08488e0825b078c10e410389ca04fa07bcaaf02bd039e095819502e6056c22d88d90029027607b8014803b085c073801d013903ce0ab840d0cc1027608184d5022a04ac167812306821a4404e8239048e03ca081c4d51c35039e00e811702ba135407340978726025c18f810881cf386c0738853081224fc3fe88e301da134449b80ef839a040a073cdff09aa22440c5801d1cd607c4161811502d2183c042809f11c204a407389070bbe120c334863b024600ba073c0e716ce04b200ec01d09aa02447358165034a386a00ec01d042d02ce01b88d281130a1c4eb87bf1d9a38d200ec4d5003a0b7c059401d803a06ac04480ef033e05720d5c60f010a027c0d18ad709f623820aac17d034206dc0b540ef82d2069200ec01d0113022473583290671007622181ab0366055427381cd033e090400e80ef01ea10fa0d9c49d0bd2110c09581ab037606cc13085928377110c0d581b99786224202fc12b020a017a0dbc039038506ae09581050dd2039c14781aa83672e3c12141ab825604140dc86e8834b17a4095810507de233c08341a3810a027c62e40538302014a08bc11700b500464f680110c09067e26c828a802327b41e24005802200120cdc22f0009054e4ab8004801b00340a9415182a200120ccc259000906562fb800483230664002417d87ae0012007c00f0009008e00680228127024c002417388360012048c091000905be20e800482cb0594002416b880200120b4c5ab000905860e5800482b7083c0024157857200120a6c5f1000905262078004828b19c40024143801a067a05cc0b90009) (ReplayFast.packedGroup 6 0x4400e8005004e00a40058043000e006c01b80090062005c0fb81e3001a0a7c056814b12620d6c0b1802d11f625346f1838d021e1d2c017818d0c762c72006c03710be212442a8c25007600f4689838d021e003459b81ad039a004c4bc4017800a00c400e80270052002c02180070036002401180ad06b600b400b894c805b012401688e70c760e34087802e80470014018801d0016002442a8017871a005a005c005000e002c02580451172004401a400b8022002a000c00100450036067800c80972d34006404980e20032001c12f0005011e0008bca808b03840064041842a000a01fc00101c500f6661800c80770bf40064039872e003201bcba500190026004800c805b3b44001402b901e000a014c6970005009e2e38002804b1414006402181d2003200fc00111a5002e001800d000a007434b800700362e9401a80450016182c4a688e7058601744c982fd1986344c21380eb0e821c5c0c98a0c80170034002803102fa0074004838d021e2cdc0e6801703ee078c0058013810204f40094017821e2cdc0e682610017034c1e084c0800f001c00280310352018c07d8016800f000c006800b108622743ef8887000a00742e3869700120d6439689b30efe1c342df89310306001a00bc093039a02ec09e400b800a00740188219001605f40d481cd00c604f407d80ba800b00040028d408023133c0064005800200440078005110a0074001801f00ee0e340878b370406024c06180df002e10440b3401f8002000c006884702a203a40d888a102261ac40ad84f103ce011c01480930186037c1e38167080e124c2584011800200340028847110a1f9c45e801d03fa234c0088070800b001400e800f0122007c03b86d0803f0034001800102fa024410c84cf09ae23240e088c102f6009c012835b017e00ec0a940058002007446981fd110a003c008801f0006003400082190fce22f42e386971a260bf4002810907ce0eac1398e52803f0004007801d11a607f444281cf001a000c35a86430b8e042414a8c21037a19b200ec00105dd004600080c6801f1354006c00100f9002e1ac88870fbe227404a80a11085001e0018677025e0842002c0031986109c3ad8755174a033c137861f01b603ac14b81f88003004400780070002060402040018006003c0038181000a0b8c000800b02ce00341c6810f098236b412a868b093a02c40688601034d003600281171226134c4a6400b801e001c0854001801e001c005800d0246011400e800111462114076803c800300ac0018181075e0ac40c281970c76000401b401d80060cd40cd8219030200b418481a106a20ec41ad8139158e264a006c8b70246000c0c083af0c0a0ac4025800080170604002888b0246047c0104007801e001c00e8003003e190c10c800d0015007e0068968803b001c0078003003e06c432186bf0b9e086434b801d1da200f41a8803909a600fa01ec29d0079007600f8219053a007200fc6bf0726226c49f801f06c100f614288ac800f003c003800d0c0a00f40288005009a134c426403d8006210c024889c800f003c01e8605000e2154027860a80a3032c42f88b9009f05f4080403f80061ad432186971dae30846938d130efe00fa003c003001a001c065885f11720be41ad817a800f00141c9804d10a60424028800705610136001804981460be201fc171060900f6001800f1086003444e86b50fe60d6c17c4039800a244c46b87f101da213201bc393007100b600181a102fa0cd417c813500d201ec11985b304c5003e26a800e8043134c449400f9c360016002800d053a001408b83fb001e135401040298d622882010c00310a606c4456401d809e000a002c021000a250400e8e5680430014024400b853a08b2002c03d000a00fc002800300160cc40078089036203ca002c029053a000c00e803d030200dc0028021169a2d3c421800100a6048c31d8a2d075e065c0bc82b0800b000c01b8027066a001200ec03d030200dc1c6810f0aba095400e8b46805300dc014804c800b01bc5c18005005900a6007829d000600a4027c8430362220a026c24f006e1eb449f80bd168a22da01ec15d007a0cc44eb82870b8a177201ec037001e1354010c021112100de046803d113a000c01b800f10be01240c089b7045a18ec0018181136e013445c40498006003c42f89690362043201ec29d072600f40278311115900f60018037007a000431d80490302048c060404d96da0d6c0604049800606c444d8097127d00f61c9800f108600e61888852806f023426a829d0006003c42985cf11221ff41c988ad127e2db46ec8001036209fc0b681cd0ada029c4b180990c1e1a3416e80a4800700dc0738039000600dc01e8049042e00cc177807d001227fa024c09102922a340958105026e041c0cc811b035a058450883bf028a021c25080b1009201346a0808300650136081815a809301f44428843006201e471880090bc203da01ec037012200e4001815100621b440ec8126806f000c01b832705f603ca01bc00305f600e403e8149009200dc01e8d6502ee00c41778b4d102a23ec42f81db053e0e7c0c38183015a28d410887a104fe135c190403d80fa2214018803d178500de0248003029200e403e82fb009a085c1778037003601540ed881511f6217c14f814b073e06d40d780ad174a)) (q (ReplayFast.packedGroup 2 0xb3c00a89b100160714193811d0c1e00fc042809f0022000456b8129021e2312005c16f059e00544d88047064e10cc11c802b01c9001e1da8002800b0274001c003000a00c400e80090065000e00280070036007401380290016010c0068021009600e417488fb10be06d433f8bb7015a24c40018698801b) (q (ReplayFast.packedGroup 1 0x740068009000e0014001816f059e005412289ef038a03c402081530032043c000877904720392000c0110001003600e8007000a000c0b7801f004a) (ReplayFast.packedGroup 0 0x1800100b6024400e80070016002400780768003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480165 : (runProg 6 (evenMask 217) (s2480165,get4 s2480165 0) p2480165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h76 h80 h93 h94 h106 h120 h122 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480165 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3923,(R u1 Z5 1),(R u1 Z5 1)⟩,Z947,(R u44 Z1836 44),(R u101 Z2729 101)⟩,⟨⟨Z290,(R Z4016 u22 22),Z290,Z290⟩,(R u71 Z1161 71),Z2027,(R u57 Z2928 57)⟩,⟨⟨Z505,Z4102,Z505,Z505⟩,Z1358,Z2346,Z3294⟩,⟨(R Z754 u80 80),Z1589,Z2541,Z3611⟩⟩,⟨⟨⟨Z35,Z3962,Z35,Z35⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1873 37),(R Z2778 u22 22)⟩,⟨⟨(R u71 Z331 71),Z4035,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,(R u121 Z2109 121),(R u57 Z3012 57)⟩,⟨⟨(R u76 Z586 76),Z4119,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1393,(R Z2381 u106 106),Z3328⟩,⟨(R u65 Z845 65),Z1637,Z2594,Z3691⟩⟩,⟨⟨⟨Z87,(R Z3980 u22 22),Z87,Z87⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 Z1899 101),Z2810⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1235,(R Z2217 u108 108),Z3166⟩,⟨⟨Z658,(R Z4138 u106 106),Z658,Z658⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2427,Z3425⟩,⟨(R Z889 u22 22),(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),Z3813⟩⟩,⟨⟨⟨Z180,Z3998,Z180,Z180⟩,Z1121,(R u101 Z1939 101),(R Z2857 u120 120)⟩,⟨⟨Z447,Z4084,Z447,Z447⟩,Z1293,(R Z2299 u173 173),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u7 Z710 7),Z4157,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1560,(R (R Z2486 u80 80) u108 108),Z3519⟩,⟨Z910,(R Z1759 u106 106),(R u60 Z2665 60),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3927,(R u1 Z16 1),(R u1 Z16 1)⟩,Z954,Z1848,(R u101 Z2742 101)⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),Z2033,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z520 76),Z4106,(R u76 Z520 76),(R u76 Z520 76)⟩,(R (R Z1365 u28 28) u155 155),Z2351,(R (R Z3312 u120 120) u124 124)⟩,⟨Z774,(R u93 Z1594 93),(R (R Z2562 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u37 Z1880 37),Z2796⟩,⟨⟨(R u7 Z339 7),Z4039,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1209,(R u44 Z2128 44),(R u121 Z3037 121)⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4123,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1425,Z2392,Z3359⟩,⟨(R u65 Z856 65),(R (R Z1653 u80 80) u94 94),(R Z2619 u179 179),Z3747⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1060 93),(R u37 Z1906 37),Z2817⟩,⟨⟨(R u1 Z396 1),Z4071,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1250 57),(R Z2221 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z671,Z4142,Z671,Z671⟩,(R (R u93 Z1499 93) u125 125),Z2439,Z3470⟩,⟨Z895,Z1724,Z2653,Z3824⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4003 u22 22),(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1126 u94 94),Z1958,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2313 101),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R u7 Z719 7),(R Z4163 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1572,(R u57 Z2493 57),Z3545⟩,⟨Z916,Z1773,Z2677,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3931 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,Z1856,Z2754⟩,⟨⟨(R u7 Z315 7),(R Z4025 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R Z2060 u120 120),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u76 Z526 76),(R Z4110 u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,Z1374,Z2369,Z3318⟩,⟨Z811,Z1604,Z2573,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3971 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1015,(R u37 (R Z1888 u5 5) 37),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1220,(R (R Z2142 u58 58) u170 170),(R u121 Z3041 121)⟩,⟨⟨(R u93 Z628 93),Z4129,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u76 Z1432 76),Z2404,Z3384⟩,⟨Z868,(R Z1657 u80 80),Z2641,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1103,(R u37 Z1911 37),Z2832⟩,⟨⟨(R u65 Z421 65),(R Z4075 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1270 121),(R u60 (R u44 Z2229 44) 60),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z687,Z4147,Z687,Z687⟩,Z1519,Z2463,Z3488⟩,⟨Z902,Z1732,Z2657,Z3868⟩⟩,⟨⟨⟨Z190,(R Z4007 u22 22),Z190,Z190⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z469 76),Z4092,(R u76 Z469 76),(R u76 Z469 76)⟩,(R (R Z1336 u94 94) u122 122),Z2329,Z3247⟩,⟨(R u7 Z725 7),(R u93 Z1580 93),Z2511,Z3599⟩,⟨Z922,Z1813,(R (R Z2695 u120 120) u124 124),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z1867,Z2765⟩,⟨⟨(R u71 Z320 71),Z4029,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z545,(R Z4115 u106 106),Z545,Z545⟩,Z1389,(R Z2376 u106 106),Z3323⟩,⟨(R u1 Z828 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2590,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u101 Z1892 101),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z363 71),Z4048,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1231 u120 120),Z2188,(R u57 Z3111 57)⟩,⟨⟨(R u93 Z641 93),(R Z4133 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u93 Z1485 93),Z2414,Z3390⟩,⟨Z880,(R u37 (R u1 Z1672 1) 37),Z2645,Z3769⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,Z1109,(R u101 Z1934 101),Z2850⟩,⟨⟨(R u65 Z431 65),Z4080,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1277 121),(R u60 (R u44 Z2240 44) 60),Z3211⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4152,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R (R Z1525 u22 22) u29 29),(R Z2482 u108 108),Z3500⟩,⟨Z906,Z1750,(R u60 Z2661 60),Z3900⟩⟩,⟨⟨⟨Z285,(R Z4011 u22 22),Z285,Z285⟩,(R u7 Z1143 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z480 76),(R Z4096 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R Z1340 u94 94) u122 122),Z2339,(R Z3260 u125 125)⟩,⟨(R u71 Z746 71),Z1584,(R u121 Z2525 121),Z3604⟩,⟨Z938,Z1822,(R u37 Z2703 37),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3924,(R u1 Z6 1),(R u1 Z6 1)⟩,Z948,(R Z1841 u164 164),(R u101 Z2732 101)⟩,⟨⟨Z291,Z4017,Z291,Z291⟩,(R u71 Z1163 71),Z2028,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,(R (R Z1362 u28 28) u155 155),Z2347,Z3300⟩,⟨Z761,(R u93 Z1590 93),Z2547,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1874 37),Z2784⟩,⟨⟨(R u71 Z332 71),Z4036,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,(R Z2112 u106 106),(R u57 Z3014 57)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4120,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1421,Z2382,Z3351⟩,⟨(R u65 Z847 65),Z1639,(R Z2615 u179 179),Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3981,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1051 93),(R u101 Z1901 101),Z2811⟩,⟨⟨(R Z386 u80 80),Z4068,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u57 Z1239 57),(R Z2218 u108 108),Z3178⟩,⟨⟨Z662,(R Z4139 u106 106),Z662,Z662⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2430,Z3427⟩,⟨Z891,(R u101 (R u65 Z1703 65) 101),Z2650,Z3816⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3999 u22 22),(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1123 u94 94),(R u101 Z1940 101),Z2863⟩,⟨⟨Z450,(R Z4085 u106 106),Z450,Z450⟩,Z1294,(R u101 Z2304 101),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u7 Z713 7),(R Z4158 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1562,(R (R Z2487 u80 80) u108 108),Z3521⟩,⟨Z912,(R Z1760 u106 106),Z2666,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,Z1850,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z305 7),Z4022,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),Z2048,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z522 76),Z4107,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R Z1366 u28 28) u155 155),Z2358,(R (R Z3315 u120 120) u124 124)⟩,⟨Z778,(R u93 Z1595 93),(R (R Z2563 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3968,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1002,(R u37 Z1882 37),Z2797⟩,⟨⟨(R u7 Z340 7),Z4040,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R u44 Z2130 44),(R u121 Z3038 121)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z4124 u120 120),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,(R u76 Z1426 76),Z2394,Z3375⟩,⟨Z859,(R Z1654 u94 94),Z2623,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1064 93),(R u37 Z1907 37),Z2824⟩,⟨⟨(R Z410 u137 137),Z4072,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1251 57),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z676 u142 142),(R Z4143 u120 120),(R Z676 u142 142),(R Z676 u142 142)⟩,Z1512,Z2444,Z3471⟩,⟨Z897,Z1726,Z2654,Z3825⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4004 u22 22),(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1127 u94 94),(R u37 (R u7 Z1962 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3244⟩,⟨⟨(R u7 Z720 7),(R Z4164 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1574 u29 29),(R u57 Z2497 57),Z3548⟩,⟨Z917,Z1787,Z2683,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3932 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,Z1863,Z2755⟩,⟨⟨(R u7 Z316 7),Z4026,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,Z2064,Z2999⟩,⟨⟨(R u76 Z529 76),Z4112,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1381,Z2370,Z3319⟩,⟨(R u1 Z814 1),Z1606,Z2579,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,(R u101 Z1889 101),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z344 7),Z4044,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2170,(R Z3050 u124 124)⟩,⟨⟨(R u93 Z631 93),Z4130,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u76 Z1434 76),Z2409,Z3385⟩,⟨Z873,(R (R Z1658 u80 80) u94 94),Z2642,Z3756⟩⟩,⟨⟨⟨Z141,(R Z3990 u106 106),Z141,Z141⟩,Z1105,(R u37 Z1913 37),Z2843⟩,⟨⟨(R u65 Z422 65),Z4077,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1271 121),(R u60 (R u44 Z2231 44) 60),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z696,Z4148,Z696,Z696⟩,(R (R Z1521 u22 22) u29 29),Z2464,Z3489⟩,⟨Z903,Z1734,(R u60 Z2658 60),Z3897⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z4008 u22 22) u106 106),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z472,Z4093,Z472,Z472⟩,(R (R Z1337 u94 94) u122 122),Z2332,Z3257⟩,⟨(R Z728 u143 143),(R u93 Z1581 93),(R u121 Z2516 121),Z3601⟩,⟨Z926,Z1814,(R (R Z2698 u120 120) u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,(R Z1868 u108 108),Z2767⟩,⟨⟨(R u71 Z321 71),(R Z4030 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,(R u57 Z2083 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u76 Z574 76),Z4116,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1390,(R Z2377 u106 106),Z3324⟩,⟨(R Z833 u145 145),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R u101 Z1895 101),Z2806⟩,⟨⟨(R u71 Z364 71),Z4049,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1232 u120 120),Z2207,(R u57 Z3116 57)⟩,⟨⟨(R u93 Z644 93),(R Z4134 u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,(R u93 Z1487 93),Z2415,Z3412⟩,⟨Z884,(R u37 (R u1 Z1677 1) 37),Z2646,Z3773⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3994,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1112,(R u101 Z1936 101),(R Z2853 u120 120)⟩,⟨⟨Z436,Z4081,Z436,Z436⟩,(R u121 (R u93 Z1279 93) 121),Z2276,Z3225⟩,⟨⟨(R Z703 u94 94),Z4153,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1553,(R (R Z2483 u80 80) u108 108),Z3501⟩,⟨Z907,Z1751,(R u60 Z2662 60),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z287,(R Z4012 u22 22),Z287,Z287⟩,(R u7 Z1146 7),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z483,Z4099,Z483,Z483⟩,Z1341,Z2341,(R Z3261 u125 125)⟩,⟨(R u71 Z748 71),Z1585,(R u121 Z2529 121),Z3608⟩,⟨Z940,Z1825,(R u37 Z2712 37),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3925,(R u1 Z7 1),(R u1 Z7 1)⟩,Z950,Z1845,(R u101 Z2736 101)⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,(R u71 Z1165 71),Z2030,(R u121 Z2936 121)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1363 u28 28) u155 155),Z2348,Z3306⟩,⟨Z768,(R u93 Z1591 93),Z2551,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1875 37),Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4037,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u22 22),Z2124,(R u57 Z3015 57)⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z4121,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,Z1422,Z2385,Z3352⟩,⟨(R u65 Z849 65),Z1641,(R Z2616 u179 179),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1054 93),(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,(R u57 Z1244 57),(R Z2219 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z664,Z4140,Z664,Z664⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2432,Z3430⟩,⟨Z892,(R u101 (R u65 Z1704 65) 101),Z2651,Z3820⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4000 u22 22),(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1124 u94 94),(R u101 Z1941 101),Z2866⟩,⟨⟨Z457,(R Z4086 u106 106),Z457,Z457⟩,Z1305,(R u101 Z2307 101),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1563,Z2488,Z3522⟩,⟨Z913,(R Z1763 u106 106),(R u60 Z2667 60),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,Z1851,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z306 7),Z4023,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),Z2050,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z523 76),Z4108,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1372,Z2359,(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z780 u12 12),Z1597,(R (R Z2565 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3969,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1003,(R u37 Z1883 37),Z2798⟩,⟨⟨(R u7 Z341 7),(R Z4041 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1213,(R u44 Z2132 44),(R u121 Z3039 121)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z4125 u120 120),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,(R u76 Z1428 76),Z2398,Z3380⟩,⟨Z864,(R (R Z1655 u80 80) u94 94),Z2626,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1067 93),(R u37 Z1908 37),Z2829⟩,⟨⟨(R u65 Z415 65),Z4073,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1265 121),(R u44 Z2225 44),Z3198⟩,⟨⟨Z683,Z4145,Z683,Z683⟩,Z1513,Z2450,Z3472⟩,⟨Z899,Z1728,(R u60 Z2655 60),Z3854⟩⟩,⟨⟨⟨Z186,(R Z4005 u22 22),Z186,Z186⟩,(R Z1128 u94 94),(R u37 (R u7 Z1971 7) 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z462 u12 12),Z4090,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3245⟩,⟨⟨(R u7 Z722 7),Z4167,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1577 u29 29),(R u57 Z2499 57),Z3551⟩,⟨Z918,Z1791,Z2689,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R Z1865 u108 108),Z2758⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4027,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z535,Z4113,Z535,Z535⟩,Z1384,Z2371,Z3321⟩,⟨(R u1 Z817 1),Z1608,(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,(R u101 Z1890 101),(R Z2802 u120 120)⟩,⟨⟨(R Z360 u136 136),Z4045,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1225,(R u44 Z2175 44),(R u57 Z3106 57)⟩,⟨⟨(R u93 Z635 93),Z4131,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u76 Z1437 76),Z2411,Z3386⟩,⟨Z878,Z1659,Z2643,Z3757⟩⟩,⟨⟨⟨Z153,Z3991,Z153,Z153⟩,Z1106,(R u101 Z1932 101),Z2845⟩,⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u93 Z1274 93) 121),(R u60 (R u44 Z2235 44) 60),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4149 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R (R Z1522 u22 22) u29 29),Z2469,Z3491⟩,⟨Z904,Z1735,Z2659,Z3898⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),(R Z4009 u22 22),(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u76 Z477 76),Z4094,(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1338 u122 122),Z2335,(R Z3258 u125 125)⟩,⟨(R u71 Z742 71),(R u93 Z1582 93),(R u121 Z2519 121),Z3602⟩,⟨Z932,Z1817,(R (R Z2699 u120 120) u124 124),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,Z982,(R Z1869 u108 108),Z2770⟩,⟨⟨(R u71 Z322 71),Z4032,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1199,(R u121 Z2102 121),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z575 76),Z4117,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1391,(R Z2378 u106 106),Z3325⟩,⟨(R u65 Z840 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,(R u101 Z1896 101),Z2807⟩,⟨⟨(R u71 Z366 71),Z4065,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1233 u120 120),Z2214,(R u57 Z3117 57)⟩,⟨⟨(R Z647 u69 69),(R Z4135 u106 106),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u93 Z1490 93),Z2418,Z3415⟩,⟨(R Z885 u22 22),(R u37 (R u1 Z1678 1) 37),Z2647,Z3774⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z3995 u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1115,(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨⟨Z440,Z4082,Z440,Z440⟩,(R u121 (R u93 Z1280 93) 121),(R u37 Z2278 37),Z3226⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4154 u120 120),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z1558,(R (R Z2484 u80 80) u108 108),Z3505⟩,⟨Z908,Z1754,Z2663,(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z288,(R (R Z4013 u22 22) u120 120),Z288,Z288⟩,(R u7 Z1148 7),Z2023,(R u57 Z2926 57)⟩,⟨⟨(R Z491 u106 106),Z4100,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1352,Z2343,(R Z3263 u125 125)⟩,⟨(R u71 Z749 71),Z1586,(R u121 Z2532 121),Z3609⟩,⟨Z943,(R u44 Z1827 44),(R u37 Z2714 37),(R Z3921 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,Z1847,(R u101 Z2738 101)⟩,⟨⟨(R Z295 u69 69),Z4020,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),Z2031,(R u121 Z2937 121)⟩,⟨⟨(R Z515 u12 12),(R Z4105 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1364 u28 28) u155 155),Z2349,(R (R Z3311 u120 120) u124 124)⟩,⟨Z772,(R u93 Z1592 93),Z2560,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,Z997,(R u37 Z1879 37),Z2788⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,(R Z1205 u22 22),Z2126,(R u121 Z3036 121)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z4122,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,(R u76 Z1423 76),Z2388,Z3353⟩,⟨(R u65 Z851 65),Z1650,(R Z2618 u179 179),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u93 Z1058 93),Z1905,Z2815⟩,⟨⟨(R u1 Z389 1),(R Z4070 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1245 57),(R Z2220 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z668,Z4141,Z668,Z668⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2435,Z3469⟩,⟨Z894,Z1712,(R u60 Z2652 60),Z3823⟩⟩,⟨⟨⟨Z183,(R Z4002 u22 22),Z183,Z183⟩,Z1125,Z1957,Z2869⟩,⟨⟨Z458,Z4087,Z458,Z458⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2311 101),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u7 Z716 7),Z4161,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1571,(R u57 Z2490 57),Z3524⟩,⟨Z914,Z1765,Z2676,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z964,Z1854,Z2753⟩,⟨⟨(R u7 Z311 7),Z4024,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1174 71),Z2055,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z525 76),Z4109,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1373,Z2365,Z3317⟩,⟨(R Z781 u12 12),Z1598,(R (R Z2567 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1008,(R u37 Z1885 37),Z2799⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1219,Z2135,(R u121 Z3040 121)⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,Z1431,Z2401,Z3382⟩,⟨Z866,(R (R Z1656 u80 80) u94 94),Z2639,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u37 Z1910 37),Z2830⟩,⟨⟨(R u65 Z418 65),Z4074,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 (R u93 Z1268 93) 121),(R u60 (R u44 Z2226 44) 60),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z685,Z4146,Z685,Z685⟩,Z1516,(R (R Z2459 u64 64) u176 176),Z3475⟩,⟨Z901,Z1729,(R u60 Z2656 60),Z3866⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4006 u22 22),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1129,(R u37 (R u7 Z1973 7) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u76 Z467 76),Z4091,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1328,(R Z2325 u125 125),Z3246⟩,⟨(R u7 Z723 7),(R Z1579 u29 29),(R u57 Z2503 57),Z3598⟩,⟨Z919,Z1799,(R (R Z2694 u120 120) u124 124),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R Z1866 u108 108),Z2764⟩,⟨⟨(R u71 Z319 71),Z4028,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z538,(R Z4114 u106 106),Z538,Z538⟩,Z1388,Z2375,Z3322⟩,⟨(R u1 Z821 1),Z1620,(R Z2589 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,(R u101 Z1891 101),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z361 71),(R Z4046 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1230 u120 120),Z2183,(R u57 Z3110 57)⟩,⟨⟨(R u93 Z637 93),(R Z4132 u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,(R Z1442 u124 124),Z2412,Z3388⟩,⟨Z879,(R u37 (R u1 Z1666 1) 37),Z2644,Z3767⟩⟩,⟨⟨⟨Z157,Z3992,Z157,Z157⟩,Z1108,(R u101 Z1933 101),Z2847⟩,⟨⟨(R u65 Z427 65),Z4079,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1276 121),(R u60 (R u44 Z2237 44) 60),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4151,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R (R Z1524 u22 22) u29 29),Z2475,Z3495⟩,⟨Z905,Z1737,Z2660,Z3899⟩⟩,⟨⟨⟨Z284,(R Z4010 u22 22),Z284,Z284⟩,(R u7 Z1139 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z478 76),(R Z4095 u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,(R (R Z1339 u94 94) u122 122),Z2336,(R Z3259 u125 125)⟩,⟨(R u71 Z745 71),(R u93 Z1583 93),(R u121 Z2523 121),Z3603⟩,⟨Z935,Z1818,Z2700,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3961 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z992 u28 28) u148 148),(R Z1870 u108 108),(R Z2777 u22 22)⟩,⟨⟨(R u71 Z330 71),Z4033,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,(R u121 Z2106 121),(R u57 Z3011 57)⟩,⟨⟨(R u76 Z580 76),Z4118,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1392,(R Z2380 u106 106),Z3327⟩,⟨(R u65 Z843 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u101 Z1898 101),Z2808⟩,⟨⟨(R u71 Z367 71),Z4066,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1234 u120 120),Z2216,Z3158⟩,⟨⟨Z652,(R (R Z4136 u106 106) u120 120),Z652,Z652⟩,(R (R u93 Z1494 93) u94 94),Z2420,Z3424⟩,⟨(R Z887 u22 22),(R u101 (R u65 Z1692 65) 101),Z2648,Z3811⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,Z1118,(R u101 Z1938 101),(R Z2856 u120 120)⟩,⟨⟨Z446,Z4083,Z446,Z446⟩,Z1288,(R u37 Z2287 37),Z3231⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,Z1559,(R Z2485 u80 80),Z3506⟩,⟨Z909,Z1757,(R u60 Z2664 60),Z3903⟩⟩,⟨⟨⟨Z289,(R Z4015 u22 22),Z289,Z289⟩,(R u7 Z1149 7),Z2025,(R u57 Z2927 57)⟩,⟨⟨Z493,Z4101,Z493,Z493⟩,Z1355,Z2345,Z3293⟩,⟨(R u71 Z751 71),Z1588,Z2537,Z3610⟩,⟨Z945,Z1831,(R Z2722 u181 181),(R Z3922 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480165 ok2480165)
