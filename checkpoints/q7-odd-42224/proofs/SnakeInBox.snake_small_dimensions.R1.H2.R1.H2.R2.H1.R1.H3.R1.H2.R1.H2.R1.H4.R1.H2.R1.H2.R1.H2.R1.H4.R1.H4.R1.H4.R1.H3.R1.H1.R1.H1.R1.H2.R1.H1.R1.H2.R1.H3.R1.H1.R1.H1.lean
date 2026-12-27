import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2336887 : Store4 := (node (node (node (node (node (lf 286725) (lf 12282290339) (lf 132506252353737) (lf 3187075)) (node (lf 2214731785) (lf 62126769446959) (lf 8265136760400524181660) (lf 3162479)) (node (lf 18143619768341) (lf 103916399599773) (lf 7584161895) (lf 14228652096)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 140203773485287) (lf 53328528793625))) (node (node (lf 2483134469) (lf 1044936280432230536) (lf 51682885648406) (lf 3211535)) (node (lf 3422724115) (lf 106114751766673) (lf 140202833862815) (lf 16107233392)) (node (lf 7969822186296669536392) (lf 34638576148527) (lf 7449976939) (lf 126457259802696)) (node (lf 106113677910169) (lf 876635) (lf 9445818464107209818288) (lf 106113677910169))) (node (node (lf 1122313) (lf 486415151055323172) (lf 1008925627905638600) (lf 3309867)) (node (lf 86321931657363) (lf 3355738132) (lf 9445746397716005191888) (lf 13087506460)) (node (lf 18143888236565) (lf 4362469408) (lf 59930162339885) (lf 16107864176)) (node (lf 1335331) (lf 6241755149) (lf 8523833403) (lf 1335331))) (node (node (lf 9887797112474236461060) (lf 3288719399) (lf 53332555702301) (lf 3178833)) (node (lf 47832447000599) (lf 106115288719513) (lf 61029808365639) (lf 16912842796)) (node (lf 4228112411) (lf 117111747322053) (lf 62129856929895) (lf 139653278580836)) (node (lf 6778298403) (lf 1712335) (lf 17181958366) (lf 6778298403)))) (node (node (node (lf 1204357) (lf 15503646887) (lf 8855446076609906966728) (lf 3260675)) (node (lf 5436088337) (lf 11215908654132681342992) (lf 53332690034719) (lf 3309935)) (node (lf 17593863946260) (lf 139101174472877) (lf 62129454227529) (lf 139650862661696)) (node (lf 35736342732817) (lf 44535120437257) (lf 9372022478413690945710) (lf 35736342732817))) (node (node (lf 11074084997) (lf 10994736881380318601250) (lf 122060287959190) (lf 3326223)) (node (lf 5570256915) (lf 16174817457) (lf 140202699579551) (lf 94568200896536)) (node (lf 102815008792731) (lf 69823216705567) (lf 7449960491) (lf 1736783)) (node (lf 106113677893785) (lf 1925325) (lf 1007699) (lf 106113677893785))) (node (node (lf 1188989885118226436) (lf 97318390292645) (lf 1794139) (lf 3326257)) (node (lf 117108525703317) (lf 30239992635415) (lf 6913040483) (lf 117658213859356)) (node (lf 121506840682637) (lf 1153027620096901296) (lf 139104127639781) (lf 125358687682646)) (node (lf 2886000675) (lf 14832771277) (lf 16980484285) (lf 2886000675))) (node (node (lf 95118293049477) (lf 4228243499) (lf 139103053766869) (lf 3293523)) (node (lf 10256777044239291965458) (lf 279255615845777434) (lf 468430992672604198) (lf 13087719478)) (node (lf 6375858207) (lf 117111747289221) (lf 69826572574767) (lf 16913399920)) (node (lf 6778298373) (lf 1712209) (lf 141304359002337) (lf 6778298373)))) (node (node (node (lf 1335443) (lf 12416508041) (lf 5839151123) (lf 3350935)) (node (lf 14026940557) (lf 106114751783085) (lf 69825364451415) (lf 3219847)) (node (lf 84122774184073) (lf 35738356244527) (lf 15638257893) (lf 15302418532)) (node (lf 53328528744465) (lf 468418346611146760) (lf 508967238281003056) (lf 53328528744465))) (node (node (lf 11074183301) (lf 129205167055019) (lf 119311441764553) (lf 3277079)) (node (lf 84672462880915) (lf 483379) (lf 53332622934096) (lf 125354526933016)) (node (lf 120409073885339) (lf 96114251527134608856825886) (lf 130857723322538) (lf 16107823216)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 679987) (lf 123708011454621))) (node (node (lf 10268778629) (lf 130304812884139) (lf 6376087635) (lf 3211591)) (node (lf 954846693886673028) (lf 30239925518358) (lf 1876069) (lf 16912711708)) (node (lf 8117414155484147122316) (lf 9445602263833815416992) (lf 139104396091597) (lf 139652339056726)) (node (lf 3615787041520735256611) (lf 13758931085) (lf 69827243663455) (lf 3615787041520735256611))) (node (node (lf 1216014783430770704) (lf 7449600047) (lf 139103322218709) (lf 3277149)) (node (lf 100615985504407) (lf 549471593488007194) (lf 130857454854310) (lf 131953610063926)) (node (lf 14966595743) (lf 8412670172895966150788) (lf 110621361578709332567638062) (lf 14966595743)) (node (lf 11611185285) (lf 62128917192777) (lf 141304358772929) (lf 11611185285)))) (node (node (node (lf 1089541) (lf 828759099600830600) (lf 52232641470487) (lf 3178765)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 123710025195735) (lf 1736839)) (node (lf 119309428072601) (lf 35738356211743) (lf 16175145189) (lf 14228717640)) (node (lf 87046200935750735069642768) (lf 7969930299079227113608) (lf 132507191877809) (lf 87046200935750735069642768))) (node (node (lf 1122439) (lf 1417261) (lf 123709622493385) (lf 3211559)) (node (lf 1946361877) (lf 3691405347) (lf 123710025212121) (lf 94568469331996)) (node (lf 837756402579759250) (lf 4362584112) (lf 59930565189677) (lf 14363033686)) (node (lf 123708011454609) (lf 7315529805) (lf 1876181) (lf 123708011454609))) (node (node (lf 13490069641) (lf 8707709974640019669132) (lf 14967070875) (lf 3195211)) (node (lf 30238247673875) (lf 101167352037526) (lf 486445941139456036) (lf 105564659515436)) (node (lf 2214846487) (lf 55530505183301) (lf 139104127393965) (lf 139653010145376)) (node (lf 93469629776035) (lf 663631) (lf 69827176546366) (lf 93469629776035))) (node (node (lf 927837191354318982) (lf 16040452267) (lf 139103053717709) (lf 3277151)) (node (lf 118209782210711) (lf 103366643761306) (lf 1908841) (lf 125356808634426)) (node (lf 1318945) (lf 1468229558850879559) (lf 132507192090799) (lf 1318945)) (node (lf 56628540137507) (lf 101553901350691461298487312) (lf 141303419248833) (lf 56628540137507))))) (node (node (node (node (lf 286739) (lf 15503515811) (lf 123709085524113) (lf 3195139)) (node (lf 3288473609) (lf 35737416605713) (lf 1826911) (lf 3211631)) (node (lf 13745439023113) (lf 139100906021037) (lf 62129454243913) (lf 125357211287616)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 140203773452463) (lf 53330676293663))) (node (node (lf 2483200005) (lf 1044936280432214152) (lf 47834259308566) (lf 3244303)) (node (lf 5570207763) (lf 132504104607917) (lf 140202699612375) (lf 2064519)) (node (lf 7969822190145161576584) (lf 34638576148511) (lf 7315742763) (lf 131954818023496)) (node (lf 123705863954585) (lf 1486246157188972620) (lf 9445818464106941382832) (lf 123705863954585))) (node (node (lf 40133852209157) (lf 486415151055323148) (lf 1008925627905638552) (lf 3178801)) (node (lf 117108257235091) (lf 294932) (lf 9445746397716005191840) (lf 109961632350236)) (node (lf 144131132739452940) (lf 141300197728433) (lf 132507057873125) (lf 2064596)) (node (lf 2617548835) (lf 7315496973) (lf 8255266875) (lf 2617548835))) (node (node (lf 95117487743109) (lf 4228259887) (lf 1567303803656044572) (lf 3211601)) (node (lf 47832446984211) (lf 12416639129) (lf 61029808136231) (lf 139649520484396)) (node (lf 6375596059) (lf 112713432342661) (lf 69826572574827) (lf 131956831289446)) (node (lf 3020201989) (lf 1695943) (lf 140754603065566) (lf 3020201989)))) (node (node (node (lf 1597573) (lf 127005875298467) (lf 8265082710607389065360) (lf 3285391)) (node (lf 5436219409) (lf 11216124826914795126800) (lf 69825498701911) (lf 3342703)) (node (lf 13745371906056) (lf 139101174472861) (lf 7047258185) (lf 13423370312)) (node (lf 53328528777233) (lf 468418346611163204) (lf 1974385) (lf 53328528777233))) (node (node (lf 13221568645) (lf 102816082665643) (lf 118761685827734) (lf 3178773)) (node (lf 10134659219) (lf 16174686353) (lf 8265145767599913156766) (lf 102264782405656)) (node (lf 120407194837147) (lf 69823216672815) (lf 16040960235) (lf 1736911)) (node (lf 123705863938201) (lf 1794243) (lf 1007667) (lf 123705863938201))) (node (node (lf 84122371432581) (lf 103915460059301) (lf 6376104027) (lf 3277119)) (node (lf 117108257235077) (lf 34638307581975) (lf 7181475939) (lf 125354795368476)) (node (lf 6936696433977169445004) (lf 1153027620096901280) (lf 139104127639725) (lf 126458199326806)) (node (lf 3422871587) (lf 15906513101) (lf 139104127525053) (lf 3422871587))) (node (node (lf 112711552966797) (lf 7449468971) (lf 121510733455517) (lf 3178845)) (node (lf 87421443301523) (lf 549473243359494186) (lf 495453140528185382) (lf 13893025846)) (node (lf 3468267126628559306774) (lf 125908377182341) (lf 69826438324327) (lf 139654083887216)) (node (lf 10773348923200854310916) (lf 53331750395977) (lf 141304359002305) (lf 10773348923200854310916)))) (node (node (node (lf 1597587) (lf 15637880997) (lf 1522266157846519826) (lf 3178761)) (node (lf 10805715081) (lf 132503030849709) (lf 52232909938719) (lf 10470088732)) (node (lf 119307817394327) (lf 35738356244511) (lf 132506789404873) (lf 16107724912)) (node (lf 53330676293657) (lf 128107668906183) (lf 508967238012370992) (lf 53330676293657))) (node (node (lf 13221666949) (lf 837765199746654370) (lf 119311441764505) (lf 3244315)) (node (lf 1220629) (lf 417827) (lf 53332622934048) (lf 131951596797976)) (node (lf 102815008776339) (lf 96114251522628260181950494) (lf 1941613) (lf 2064463)) (node (lf 106113677861009) (lf 1679437) (lf 67076786634802) (lf 106113677861009))) (node (node (lf 110511187370117) (lf 6936768500368374268044) (lf 8255168603) (lf 3227975)) (node (lf 954848892909928580) (lf 101167352037526) (lf 59930162520101) (lf 139648446742556)) (node (lf 8117414157133615890572) (lf 1614019) (lf 139104396091565) (lf 126458870415456)) (node (lf 11208532131) (lf 15906611405) (lf 69827243663423) (lf 11208532131))) (node (node (lf 1302673) (lf 11879702699) (lf 123709890928797) (lf 3342685)) (node (lf 118208171548823) (lf 12617998506) (lf 1071984270166769830) (lf 16912924726)) (node (lf 10671579287) (lf 1630279) (lf 110621361574202983892762670) (lf 10671579287)) (node (lf 15369281669) (lf 53331750363153) (lf 141304224686305) (lf 15369281669)))) (node (node (node (lf 1409359877) (lf 1044936280432230564) (lf 47834326425623) (lf 3195149)) (node (lf 1204243) (lf 12953460909) (lf 140202833862875) (lf 14362402902)) (node (lf 6789122479188201341064) (lf 69823350956087) (lf 15638241481) (lf 117661166649416)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 132507057660081) (lf 88521357631641))) (node (node (lf 1237127) (lf 26941055082509) (lf 123709622493337) (lf 3227943)) (node (lf 1677893637) (lf 3691405331) (lf 123709890896033) (lf 100066027552796)) (node (lf 981871590655615122) (lf 4362584096) (lf 62129722662989) (lf 15034122336)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 16913301716) (lf 8264866511433774596240))) (node (node (lf 13490135177) (lf 8707709976289488437388) (lf 122060556427418) (lf 3244363)) (node (lf 47830433718291) (lf 101167352037526) (lf 468429893160960036) (lf 14228488236)) (node (lf 4228128799) (lf 55530236715013) (lf 9298240007368016167116) (lf 126459138850916)) (node (lf 1351717) (lf 647239) (lf 69827176415294) (lf 1351717))) (node (node (lf 1187857) (lf 1071953480082866342) (lf 121510330736797) (lf 3318163)) (node (lf 6715326495144419672198) (lf 106115557187757) (lf 62129454243941) (lf 131953878499386)) (node (lf 35736342749213) (lf 1468229559387799623) (lf 140203907735783) (lf 35736342749213)) (node (lf 56628540203047) (lf 132505178579145) (lf 1157564759124345056) (lf 56628540203047))))) (node (node (node (node (lf 141839281831940) (lf 12282355879) (lf 132505178546321) (lf 3227907)) (node (lf 5435957257) (lf 62126769446957) (lf 53332690034775) (lf 3244399)) (node (lf 18143619768329) (lf 139100906021021) (lf 7047274569) (lf 131954281152576)) (node (lf 35736342732825) (lf 1646665) (lf 8855513644349823500462) (lf 35736342732825))) (node (node (lf 4630683653) (lf 1400875) (lf 51682885550102) (lf 3260687)) (node (lf 3422740499) (lf 132503030833297) (lf 122610245099679) (lf 17046757502)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 7449960547) (lf 16913072200)) (node (lf 123708011454623) (lf 1679555) (lf 9445818463007429755056) (lf 123708011454623))) (node (node (lf 40133852274697) (lf 486413501586505740) (lf 977398781112287384) (lf 3244337)) (node (lf 117108525670547) (lf 1499191) (lf 9445746397716005126304) (lf 13892812828)) (node (lf 88521223397517) (lf 141300197695649) (lf 139104396091627) (lf 17047388286)) (node (lf 2885984291) (lf 3984911095072614285324) (lf 8255135803) (lf 2885984291))) (node (node (lf 95118293082253) (lf 7449485359) (lf 123709890978005) (lf 3227987)) (node (lf 47832447049751) (lf 12953526425) (lf 495453140528414790) (lf 102266795671606)) (node (lf 4228112407) (lf 117111478853765) (lf 69826572574823) (lf 16913317990)) (node (lf 6778363941) (lf 1827023) (lf 17114710238) (lf 6778363941)))) (node (node (node (lf 1204359) (lf 11879637157) (lf 8855446076609906966672) (lf 3293443)) (node (lf 2951695242168969035784) (lf 91882494649641645491191824) (lf 53332690001951) (lf 3252619)) (node (lf 17593863946248) (lf 139100905906333) (lf 7584161865) (lf 1736899)) (node (lf 53330676293661) (lf 468414498119122952) (lf 62129856716849) (lf 53330676293661))) (node (node (lf 11074117765) (lf 102815948431523) (lf 122060220711062) (lf 3211543)) (node (lf 10403094675) (lf 132504104607889) (lf 9371954918371161129118) (lf 105563317338136)) (node (lf 102814874558611) (lf 69823216672799) (lf 15906726059) (lf 15302516836)) (node (lf 106113677893777) (lf 1925315) (lf 811091) (lf 106113677893777))) (node (node (lf 9731907717) (lf 95119232770189) (lf 6241869907) (lf 3350935)) (node (lf 117108525670533) (lf 34088551858214) (lf 6778806307) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 1153027620096835744) (lf 139104396091621) (lf 131955757547606)) (node (lf 6644097059) (lf 14832738501) (lf 1153060608667254972) (lf 6644097059))) (node (node (lf 253969) (lf 4228243495) (lf 139103053766813) (lf 3195229)) (node (lf 100615582834835) (lf 549473243359494170) (lf 131407143297191) (lf 14228570166)) (node (lf 10805829787) (lf 8412670172896167502018) (lf 69826438291503) (lf 17047715966)) (node (lf 11611185315) (lf 62128917192781) (lf 141304358904033) (lf 11611185315)))) (node (node (node (lf 1597603) (lf 15637881009) (lf 990910679573102740) (lf 3211529)) (node (lf 11879587985) (lf 12953460911) (lf 69825364418591) (lf 12214919222)) (node (lf 119307280507017) (lf 69823350956091) (lf 16175145191) (lf 2064579)) (node (lf 53330676293649) (lf 128107132035269) (lf 508966138500743216) (lf 53330676293649))) (node (node (lf 13221798021) (lf 1053937981860438178) (lf 123709622509769) (lf 3178785)) (node (lf 1677893651) (lf 417811) (lf 53332622835744) (lf 16912678936)) (node (lf 120407194820755) (lf 1581121) (lf 62129722712165) (lf 2064591)) (node (lf 123705863905425) (lf 5436448837) (lf 2072805) (lf 123705863905425))) (node (node (lf 10268844169) (lf 8707709976289488486564) (lf 14967087323) (lf 3342663)) (node (lf 954848893111279748) (lf 12349530278) (lf 59930162274341) (lf 100067101294636)) (node (lf 1302559) (lf 1630403) (lf 132507057627309) (lf 131956428636256)) (node (lf 11476967587) (lf 14832738445) (lf 69826438225983) (lf 11476967587))) (node (node (lf 1433745) (lf 16040468655) (lf 139103322218701) (lf 3211615)) (node (lf 118209782161559) (lf 12617998490) (lf 127558852591782) (lf 105565599039546)) (node (lf 14966579355) (lf 56630687899719) (lf 132507192090855) (lf 14966579355)) (node (lf 1026915284114751620) (lf 62128917192721) (lf 141304224686273) (lf 1026915284114751620)))) (node (node (node (lf 2483101701) (lf 1044931881714614408) (lf 52232641372183) (lf 3244301)) (node (lf 1543675923) (lf 11879686289) (lf 123710025195679) (lf 15033491552)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 16175145161) (lf 123158724870216)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 9445818464107210014928) (lf 106113677910173))) (node (node (lf 1368199) (lf 59926672416805) (lf 119311307448473) (lf 3309863)) (node (lf 1946329093) (lf 409636) (lf 141302345441489) (lf 102265050841116)) (node (lf 981886983952621714) (lf 35738289045536) (lf 62129722662957) (lf 15302557796)) (node (lf 8265006124671624773776) (lf 7315497029) (lf 8523833451) (lf 8265006124671624773776))) (node (node (lf 7379382255801213173892) (lf 1433647) (lf 1810525) (lf 3260747)) (node (lf 30238650343447) (lf 12282282134) (lf 486445941139210276) (lf 117659287601196)) (node (lf 6375612447) (lf 1459208065542299652) (lf 9298226494919463764140) (lf 131956697071716)) (node (lf 3020202019) (lf 778319) (lf 69826371108926) (lf 3020202019))) (node (node (lf 2214731789) (lf 1450033) (lf 139103053717661) (lf 3342687)) (node (lf 7895918115861830975622) (lf 106115557187741) (lf 7047274597) (lf 16912957498)) (node (lf 53328528793629) (lf 127008023060679) (lf 132507192058031) (lf 53328528793629)) (node (lf 1324087980348203042) (lf 132506252353741) (lf 1157564758318907584) (lf 1324087980348203042))))) (node (node (node (node (lf 1106053) (lf 15503581351) (lf 132506252353681) (lf 3252619)) (node (lf 3288604689) (lf 62126769446929) (lf 69825498701915) (lf 3285391)) (node (lf 18143619751945) (lf 106115557073053) (lf 7584161893) (lf 16913006656)) (node (lf 53328528777241) (lf 44535120453701) (lf 9372026984762365821102) (lf 53328528777241))) (node (node (lf 4630814725) (lf 10994736874783114616866) (lf 122060287959238) (lf 3293455)) (node (lf 5570224147) (lf 12953460881) (lf 140202699612319) (lf 85772107743256)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 8255299691) (lf 139651399532616)) (node (lf 88521223381137) (lf 1794253) (lf 1007715) (lf 88521223381137))) (node (node (lf 1188963496839159812) (lf 486415151055273996) (lf 1008925627771322520) (lf 3309873)) (node (lf 86321931657349) (lf 34638307680279) (lf 9445746396616225063072) (lf 14228357148)) (node (lf 121506840682651) (lf 869298094524989600) (lf 132507057873069) (lf 123159664394326)) (node (lf 6644080675) (lf 14027432133) (lf 17249050861) (lf 6644080675))) (node (node (lf 112711552868493) (lf 3154468903) (lf 139103322218715) (lf 3277139)) (node (lf 10256777031044749778962) (lf 1531963) (lf 495453140528414758) (lf 105565330604086)) (node (lf 6375596055) (lf 125907571875973) (lf 62129856897071) (lf 139653412798566)) (node (lf 55528357404677) (lf 1958095) (lf 141304359002353) (lf 55528357404677)))) (node (node (node (lf 1335431) (lf 15637733541) (lf 6107619411) (lf 3326211)) (node (lf 10805715085) (lf 11879702701) (lf 69825498701855) (lf 3187075)) (node (lf 17593863929864) (lf 35738356244535) (lf 13282160193960349040712) (lf 14362894422)) (node (lf 35736342700049) (lf 468418346611163144) (lf 508967238281003088) (lf 35736342700049))) (node (node (lf 13221601413) (lf 129205167038635) (lf 123709622509781) (lf 3227927)) (node (lf 10403111059) (lf 450611) (lf 1843297) (lf 14228324376)) (node (lf 120407060603027) (lf 96111964126363120197550110) (lf 16040943787) (lf 15435874383)) (node (lf 123705863938193) (lf 1925339) (lf 811059) (lf 123705863938193))) (node (node (lf 110510650499205) (lf 130303739125925) (lf 8255152219) (lf 3178821)) (node (lf 954848893111279762) (lf 34088551858198) (lf 6913024035) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 1153027619828400288) (lf 132507057823949) (lf 16913186902)) (node (lf 3422904355) (lf 15906480325) (lf 2089087) (lf 3422904355))) (node (node (lf 385055) (lf 7449468967) (lf 123709890928845) (lf 3244381)) (node (lf 118207768879251) (lf 549473243359428634) (lf 130857454854342) (lf 125356540198966)) (node (lf 10805829783) (lf 8412634141899923931268) (lf 110620845065368920025317422) (lf 10805829783)) (node (lf 15369281699) (lf 53331750395921) (lf 141304358904001) (lf 15369281699)))) (node (node (node (lf 873787397950718084) (lf 15637880969) (lf 1761367) (lf 3227913)) (node (lf 14027071633) (lf 16174686383) (lf 105785658223678075989245982) (lf 13422878792)) (node (lf 119307817394313) (lf 35738356211759) (lf 15638257865) (lf 17047249022)) (node (lf 87045020344130017658339344) (lf 8560262142083443769540) (lf 132507192107217) (lf 87045020344130017658339344))) (node (node (lf 7231862348606289805445) (lf 1053944579064422562) (lf 119311441666201) (lf 3178789)) (node (lf 1946329107) (lf 3959873587) (lf 53332488618016) (lf 139648178307096)) (node (lf 120409073868947) (lf 35738356162593) (lf 62129722712109) (lf 17046683727)) (node (lf 123708011454617) (lf 6241787981) (lf 2072789) (lf 123708011454617))) (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 14832853147) (lf 3162443)) (node (lf 1237015) (lf 12349530262) (lf 486445941139456068) (lf 102266124582956)) (node (lf 2214846491) (lf 1613893) (lf 139104127590605) (lf 16913268832)) (node (lf 11476983971) (lf 8707854109071898083468) (lf 69827176546398) (lf 11476983971))) (node (node (lf 1433759) (lf 11745452199) (lf 139103322218653) (lf 3244383)) (node (lf 118209782145171) (lf 103366643761306) (lf 130857387475110) (lf 14228602938)) (node (lf 14966579351) (lf 1468220762757857351) (lf 140203907735787) (lf 14966579351)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 141304224555201) (lf 1368103)))) (node (node (node (lf 4630585349) (lf 1044936279761125512) (lf 51682885648454) (lf 3162383)) (node (lf 1812111379) (lf 16174686381) (lf 140202833862871) (lf 15301927012)) (node (lf 7969822190145161576596) (lf 69823350956063) (lf 1080992019110461640) (lf 125357748158536)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 9445818464107210014896) (lf 123705863954589))) (node (node (lf 1630343) (lf 216197523944275980) (lf 123709622395033) (lf 3195179)) (node (lf 10182728842672787832836) (lf 409620) (lf 123709622460577) (lf 105563585773596)) (node (lf 1286173) (lf 35738289045536) (lf 62129722466349) (lf 15436775526)) (node (lf 8265006124671624741008) (lf 7315628109) (lf 8523833435) (lf 8265006124671624741008))) (node (node (lf 42334217805837) (lf 3288719403) (lf 53332555816989) (lf 3342667)) (node (lf 47830836387863) (lf 12953526455) (lf 1892455) (lf 131952938975276)) (node (lf 2080595991) (lf 1459221259950268420) (lf 1957999) (lf 16913301604)) (node (lf 55528357404707) (lf 909391) (lf 17181958382) (lf 55528357404707))) (node (node (lf 5435957261) (lf 35737416622125) (lf 139103053652125) (lf 3211625)) (node (lf 1253401) (lf 139101174472891) (lf 57731273498697) (lf 109964048269376)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 140203907735727) (lf 35736342749209)) (node (lf 1324114368627269666) (lf 132505178579089) (lf 3162371) (lf 1324114368627269666))))))
set_option maxRecDepth 524288 in
private def p2336887 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3ae06180ed01d6046c3d5805500f1156e14d884886d70dac01a855b04b51ba641e8012815b02b417a46c180ae101404c46a185660ad4303469f809a026234dc4cb0b651a66243848b0cbe182c30f860f099a16ca075c0eb026602c234bc2af059d1a4e09b83aa8d231cac116822f00161a3e0098680802f1a8400b468d8d461a32343c6950d0d1a0634c870c8cf71a6c340466d8d2619ea334c69f0cd91936352866887c71a5c32643b187c61ea21aac03f06a90e0e1f1838286ff0f8c1bf438187c60e021bdc3db06f50de61ed837886ef0f6c1bb4015802a0ec2005c00b0761004e00983b0802f1c4c00b468d8e2a005a343c6e9002d1a0638780168cf71b0400b466d8e22005a334c717002d1936385801687570eac00b435586aa005a1d2c3a5002d0d4e1a980168c93193432444138cf6104a038c67b00e1001633d80048b0f1a1c2c346238d1a188a31dc68d0c7518be346862e8ca71a3432946678d221efa301c6910c051996348866c8c371a4430d460d8d1e1832313c68f0d01104e33484128c471994209461f8cce104a038c62700e1183630f80708c13188c03840058c1a00122c3c60900090e8e1ef83a287cf0f9c2c347058f5a1c123c8c2e50f21014e21e805284b3152c12c47cb89fa1f6a3d4c3550fad161615b87ca8ae70b7c3d4457187be15c21fbc3d907ed15be1ef856e892f0f7c2b9440b87ba125a1fcc3d907f109d628a883080bb0f9c13a4039807201721f0c3e1081510361f0840c88130f8420440fd807603f207dc03b01f512b61f3858487cb0f94256436d86a60db21b7c35306dd12ae1f284aa87070d541c1437f86aa0dfa2c4c3e70b110e061aa83808fb309e441a479580761e523eac5650fa91896318862500e1192e00287d90c590cbe325832e8c07180c0024867809a0862432c2e1068d218e2b285d88dff120c2f24659855e0b3231bc5af09b118ce07b82d68bff016c37f41eb800a07ac2ff868f0c6d0a9609682f485270a9414980788c0b08b41794127824e0014302863287470e8c2b786590d221a0a430c0f905ad115622a85e090bf0f4c1ea825690730b8c41c485d8afe168201ec03b007a0b4a42dc301107921662bb85de90af0f241e985a090ab0b7c1a3485381e20b623e4c3010f91214609d82f4909f14642d24491892a12443cb46358c6a01c20cbc071032e18d630f868f0c6921360ed8810842f085c1cc484b8c02193a424c2e5068d0cc6198864b8c9601c2312c6870c49211e20e84e8908b115c17a437186a60dc2421c2fb069921062bf85e2907f0b941a8483d845e0bca41dc455084d0f361e683c9072d0b6e06b82da8f4f0a9c3d3483785ca20da41cc2d5040a01e407882d6906f0aa41a748358a5e08d2419c1ed040608b40ec4831840e15f4278482f881e121420f482d80ca069c0a9482b8d1e17fc002482984c21642413c05b0441185e3468616904b15ec277482385be1eaa410c29b0691197e32f83a2903f0abc168481d81720afa40dc5b70e8920661f9838e902f081416a48158b6e1db2409c37d09dd204615782bc901f037406c8786901b0fc41c8480b890610b2404c0e1059d0a861ba84e885230a8414880788c870a2432180708c431884038480786ea201626484e490070fdc03886610d1e187a400c18506811ffe2ac87ea8ffb082416a47fb831a0d023fcc3f1096d196e32d83a28fef061419d47f581ea10aa3f9c0f505ad1fc607a87ef85c60b5a3f6c2a90b49197610082d48c170e8c305865c8fd701ac12d4259860608bc12c47e983660a9c32b433380e20ccc325c6250d0e192a315c09500f102fe00280bf0bfe1a3c31547e78a8a16723f2c57509dd1f8e24c84268fc3076c15e4297852e01e2029c05306ca0e723efc51d0b491f76156829900f1195e172834e84eb025413a80788c03180432b83a28fb7132426c47d98d22180a3ebc3830a2e0dfa2c3c52b0b0e09e417947d58992139a3e9c5c105d51f462d585da8f9f1d042f9873a8f9b15fc14b85a28f970c9416747c98f8e18a403c47c784560bca3e2c5650b1d1f0e1be842c8f8304b405847bf8cb20e8a291c48b0bb5091e0b682f4845308fc123852304511ef611081d3044507be0f7821e8f770a7c2a985a48f7315ec2ef47b786fa10aa3dac20104311ece15782c08f63132427e84da8f5f005c3d6c35306aa0e723d5c20505a51ea614a820504411e9e14a80788f4b088c11081d303e91c161cf839d078e0dc236fc37d09e91b6636c829b053e1c1236cc6d905521b7a3d1c43d0186048231fc6910c7d1c3638680168f4310041cf479f8d321cac03c479d8552167a0bac17502751e6e19285da8f33159c2b0879780e20e8c31086910cb11e560b980af01f51e4e24584b28f230aa40d0834e8f1f01c4024861f0d1e184a314c12905e9184603886110c511e360f282bc8f1707dc10e423785620afa0eac25b04ae075411b478983260cea3c3c00500e2180c34886208c0f0014302c6070c091e1615882bc8f070abc15f4781800a0e8c302868d0cb5183e00286110c1d1dfe038828b0c87187c34786428efb15fc2ef477b8a2a082411043ad875a005a3bcc5af05991dde0fd856709cd1dd6072848d06321dce21085b1059d1dc61f68461096d1d8e22f848509651d6e3b1875b0a021d723b1c50709fa1d8a3b7c2850671) (q (ReplayFast.packedGroup 6 0x10cc213495d813a0b424acc2af06360b324abc66704fe0a0c310494b8576036416846d5856e1b52116c22d06020bca377c2af10111bae05c82c28dab0c941664695817a1a82296c9570d2a0d14296894b12b21b5437282b10dd61bcc2a6878d0ddd25664a5895c8a5b0bd44a5852d12ae1a541a286eb8b9a1bca34ac9570d2a1bac0ce87dd12b20d22296c1310a5a1a1c2a886f292bb0ec4379495b85520d1a4abc95712b317d4379495785520d324aac5450b99254e034825a92a3176c13885d6929f01c4344494d85621e32118c23105e5252e379847d0dd9252615483509207084c2cf46358456094a2a7c13105e914b629682f28a87153c2a1872c85c30b8416b41998c6a0662478c30105e9232e2aa85470e5921e609881508d3308bc2a385750a610dae1b4836a81d7003407543dd87ba1a623ccc8790f31230643b890286d700bc1b548a587ba2302387c3df11950f661ec870e890b0f74242489f87ba227a248c3dd092103ae17180ea900f0f74452407585be01d227dc4fb100d2076158881c90cf0a7443347a98bde1df22abc51311e115262a48556876317d43d4403f807e0ec21c1c03f07050e0601f8380928f0ce41a08311032a182227fc22f05f10f5e07088ac849f0fc4281838a84970d6c0f484da8493132427f84d8828f0c342a585cc8053018c00480350052092c124824f05ea02641eb8147027525162818375116f22dc211486783e2219a45fc533117d0e4e216839308511b7e10485170dbd229624584871149250e17f834a80eb15cc102829500ea00a410d437f807e0dfa03ac075007215ca4a0c86100f124fe185893d88fe1732410c309104124ee10184f08f5713fc3d5493987e6065425b493787e612d249ac301025a0542150c4ff09920a82499c3f3072124c61ac835b0f0124be24585230b52107a48ec53d03ca2472496c5a709d124ae14e804d125307c41114895912a108a493c1dd0c0d1b1605786c4924b0c742b685d892470f3c1b849218e020a1436d491f891e176a48ec4c909f6136248dc4c909f6139a48cc05b0445245e02c8222922b065419b82eb038a097c3c346c582e603f2015c02b06e119b605c86ae8c571b14336416d82da18aa489c1e511a92446157878c921f117c24384b28c3f196c30f85bd0b650b6607682d8921b0fc42584891899622423d1c0ed0f45242e07a84330855239e2bd88e691db23b437e464f88be121c258435d9056193c1ae478b8a3a1e2a484c2e301e2048a3bdc2e30ef5241e2bd84f0920b04940b781209207098c25b84b3011605a4304490184ca098427348ff841223f617182d491f7179c3dc47bb8be61eea47cc1e103d21a8430188f7816e0afa47ac2bd0b5e136a479c1e10c0d23a60d688e891e315d440948ef8aea13c2476c5b70ded23ae28386f891d3067403c48e78bde177a472c431084d1be62da86f8810b020c042859486bf0d2c1a488d300b9007e00f835e8103021404084b491c7225420f412b8256116a470c0590735237e0e182bc91bb03841ba84230b620b4246dc339068222ac18b81950f2d121624684850f2d236616182bd01761a8246bc6210c12180c35080b5057d235631b82bc91a705bc16b48d1812e0e62467c1db0585233618e831f0f2d232e2b485630f2d23261f885030f89231e0fb84ea8acf140c2b38592918b140c1ba838e918713ec2b288048fab13ec3ea48078aca201a460c48b091a0cca45fc35709ad02ae215842702ee02ac07d46198c1a186403048bd87e212d245dc5bd117521a629a88688e2b159443185dd0b7a1c5245dc5bf0f2d22e6020838e916f16b427248b58b7e175a387c3f50e1d22ce07088090b621082458c37509c903562d48898819f033c00480d4915f079416148ad830e0422455c3191153060c19d423584ee08d2155c1e9058108d60eb8234852f0aac14b48a7855e0c6c16748a586ee194c32d48a38b561762450c40f08221e0244fc65b0926182244ec0df01b61e1a15cc2b90576180a44dc31b0bb5226624585d68a4b14942d947998b2a16441fa83ed0f310c8e19183210c1115e62bc85a082af0c4c19d815705d9225e26584d68e630adc06e8730912b16b4274489383ee0b52448c65b099a181a447c513041613c2446c3250bb1222e0c783409113063c30443c3848208fc1e180608e630c8c167472d8e6a005400580130d191a3e395868e8e271c4c2abc54d0aae005e39880150016004c00b47138eba1cb42a8801500161c4a443c0d705ad22160c9834091070cb419586209103059408447bf8b2a1efc1fa862090ff0ac4176487d831a0cea43dc5e90bce1d5243cc3d907be164a43bc3d907ba12d243ac6030c7121ce0bf8313067521c62f585f50ed521be24580e88c97192c074486d82b605742ed47db8b82123c3ed47bf8b2a16441f687be90d7170419385690bb121a629d865a90930c241a5483d8caa0dea41ac5650bad20c629a84cb09b11f6e19485da8d1f002c347466d801619b23ebc31d063e18221fbc3f70c021982343c6eb002a002c00986868f7f158c33347ad8c12194c1bc47ab899213a23d4c3090e2f154c2e64715890e123c3cb4713802619a2388c0710d1215ba387c3ed0f2d19062948227800a1904113466d802a004c336468f802a1a3a386c4830bc11c2e142859483b308b40f6820103b1) (ReplayFast.packedGroup 6 0x1c02b81190d820db414787fe8ecf1d6415780ff0e021b6c18d82bf114e21f4408809d03ba078c05f424f860a093a3acc01f0dd91d2e14786348e2f1a840ee82bc8d17122c48643ef89160c6c44d85ab0b5216f42df82cd0eea107c2ee84b504de138c1d1c3d90ade0e8c34583ef0c2116362b2858c8e230c3438b47058a8a1a3a371c30505491b3609684ff00251b0e130826511460b32352c705006a0e72060c0c10f81191e0c1896086df00bc1b744dd877e1372127c131137506f6043864680af01a44d5403d913617742de83df0e21007e17187fd007a1c2400f86c300ae1b4c3ac818d05c61d9c366805b0fe20e0c1a0827d037a02cc06180cb058619340ed87b4837b016c17186a50242049448280ed037a025c1cf83990e960d94371824f0c991b363b382e30e4e0e0448587510b720b54366876080af00f4384801f0d860b8c3fe80c9027e0b8c35287670fe21d441c189250e4e016c02b87dd024a241403c8179109608141a0876b04fa0a1410c86e303da07c4326492581fe14141ba87ef01ae108c2d885ad08220afc15e84e91007008c0e180be8d8700f43a2458d89ce169c41a424f84021d1a01ec03d049e1d5a1edc5b70e750a2e4b68420849f16dc39d803d924a1c1c47f8925003e1fc401e874f0916093c02d87ef01ae1b0a127c74f0916093c18e831f05c61fbc06b80f10516108421283850b6216a41ed82bf113202cc0928179037a0d0425a83b700f61634401403d924a0b8c00f803d0e861fbc078896300aa27124b1c7ef01e203241718125034e2712493c5b70e011b2628283750d91249647f85b7003e1fc439c848b070616dc171892500b60b5c06b80f1084216a440b879f0e7e20d43cc8740924b122c2db873f05c616dc44388b6921f16d4471c5b70e79212e02d851d052e014c42543678a0a0d9a45bc42506ea1c623ccc51d0f31212e3de87ae86cf0dd424586c883df016c171851b03de0e741b387af0fc303b416b47dd81da030409046c992d61b223ccc405073d1d5609489c08e6f0ef41ae4647811612d2127c33b031a1b4200fc6470eb223fc3f887510fde1d9c3a2843d0e4e0dd4417850505c6035c0788115084a108c45b848d0b6216b427481f70fc21d9c39383750a0a1a9439b8219043e09f414b876b0a3e0fc43cc824f0ac2134446283bd1096007a3a9c411013a108a3a5c51d0a361dac48e87608e8f07b410c828f053a01e2397c76b123a1b8a34ec2050431191e32388ff0ea60b8c3f780d701ea03c408a869d087a1cea38ec33b0672021c13f81988d3b1d1c34e871d0a0a0dd421188b70b6216b42b284e90eaa07dc14b87e104311b064e486c08e37180c31c81fc8d9b07dc15046c985a607dc47140c780a2031c4e346c1833601e2323c8ff0c8e1b043f780d701ea1b0c245874e8d871d943a7842506ea1c92360c43d0e85191e17188ff0fde035c01d80f501da03c40898115138610f439c873f091610842d488350e82147414b82230f7a1a043ee802d0d810a2e361872f0e421d2c366818d11ee0d0421089b7067624dc45e85b1063a1f5c03882bf057a191c05e892705151b0e3648421084a16a420783db0d86176c2eb8925031a0c7c2b58341096a0edc4b146c98e361b240c68937136e0cec18e890e939716dc39f490f876e21dc36488bb0c22243c2eb856b0cbd272602a81a70235271e08d89a1833626824e2c81700f117462d385d109cd270e2db84409383066c0a549bf891a1092361c6cd06ea1b0a4dec283068126ee236814c926f062c49b49b982f6062430448f7856a23da4dbc31f11511eb61ed87ac8d2b1a5415e49b580d21a024d9c0c9135926c60c184b2935f082428a84f488af00f422b49ad8182031c34049ab82a600dc23f836c93531fa44ce47c181de1f021afc03d06bd012e063804b034e047209ec06502790ab615685a4934f015409149a58366068403c40f3823e0494079805500f1268e18b8281067126860d38078933f002c00980150cd12676171803d0fb907be10081ee9337012c092405780ae069c092403f89ee00fc27847038b6a1c0a1afc5eb06bd266603c81291321241e1048906932f265c3ae850b0e45265e28685070e3d18ae315897e932b16dc3a749078a2a241a4c9c14d02a205bc04781be93230c1417a498f8016004c00a867a931b004c00a835293170d9420a459d8aa20fec2ce435f86be177a4c4c73b08ee1b1a4c3c1650219261613188d6930716d43a149418cfa102a3d3c4b70896102a395c72b0f4d05b6395816c91d31cac4a048398e5623a214bc72b052d002e395800a80271cac00946e98e561ba2075c72b01d50a463958290802b1cac00a47dd8e5620e2149c72b05251f2639587dc88af1cac3e440798e5601e209ec14b02a6115c09e46998eca1b8434c8768930316d439e43b789660edc25a497f8e861b4423d846b0e5918ae23e846908f218aa4bec315067525ee187833891170a1c4454979832a25de143834092eb06a42ad49738f2a10b24b8c0b50176183a4b7c375083d1e1e0e1878681c7038c30146958d2a0b0a4b6c5a91069074626681d092d7035c212496985c619724b3c4770e6b0c142e6472b8e6a16dc39549658b620af24b1c08b0f2d245615887db0f0a08dc18a85c105da008c19c833b013e24524b0c1950c21254e0f8895292bf))) (q (q (ReplayFast.packedGroup 6 0xb9411149ad83fe19624d5c2e50691266e17d8348931b142c46a49858bde26a2178c2b105e1059615f82b30586064c084810f06760d040b28083003a26123cdc5c10f35261e0b4842092d70a541a448a3914626724b0c2e301da27244ce495780d225823f1c2df0cb918d60c280b90fee0afc1a0831f063a0acc1618635021d1f4e3eb833b12ae0ce21e8c5130aea167a07cc0b501f1087e02d8517043d0dc621387e30946007a017c02f07a20dc2113c2b10b8216ca077c0ef0855039e16882cd02ca039a04fc26b00461f4c17685d90a52071404f82268c8309ac01183250b0a1b543e985d9013a070c3204217842e0e5a1b0c36506c226324b3c5071225253e01188d6926b18f40ff488d8b822232486c04503220432479c0b907ad23660ed81e50db2088a384c4dd0e110ca62458424864f2434357416386520bb40b185da84d70c9c175826b0bb12206210841f01ca1eb243cc5d70bba098c45d47b5818a1ed2416c2010e8d03f60b780fc9017059c34b480586ea141427447eb82b6261a3e0c3bb09ad0f7e1ef894f0ae11eee0c789bc86d309fc19c404d860207c4034874b000e0da423d804d02a6091c03c47b586021ed23d0c48303791e7e235887886d70c04034803706d608bc129473f81ae1c8624184248e3b202c45e47118b721d7a124c1e504911b360f488f28257129c09541cd839a070c26c404d809a07c401b4393885a0e4c1c045498a921c4c2a2875c87ff179c388429385ea04a4179822b00f2153c2a6829307fe00a43f5452f861e1bca13cc52f04f212b2120c15b110105d62a7800a80c311640ba40218486090401080608ba31f5c44489bc8b7724d403586cc88af16d40c4c1890d8e266c2dd8477095e174436d84570e821f3c38844578ba21b6c35781890d8e16ec4cd84770e521c8425787c10dda0ce4171828102ba176c3e885c1057e1bdc05984568ba3062439e87290e42266c257871c83131abc390899b0e861cf4394879f0db604643a085d103121f0437645d189f2142c3dd84010e310626171872902320ce419d818902f61dfc13082650bb217742e887fd0e7d1e7e39e872903ca0ce419d869504fe26e238ec1e50e3a0cec15e85ab10d91c864cd84af066a0c543a186af0e7a1bdc39089890d8e0c14179854f044a1e7c36d81e50f421d043e7895512d6259a3d0c6db124223623cfc6290f8e18143cf89b310591c8618d86ed0d5e1cf4394831d063e266c4d587410f421ca435787210e320b8c3f880570ffa1ce40c4873f06820dd440249ab9136015a4cdc5cf066a007c35748ff83ca23d2390c4fd0a1623fc3904993859a0b3c0fd81f9101d22ce24588b2931702e43c1496d8b6e13724b5c5510d1d258e306866107f12586066815292b30dbc20a495785022222497c0cb13151e8621f82e300b61fc43fe87a0924b032c4cd47b58f6a245e23d846b0d9924362db86b492171d3c07a86b491f3082416e48db8252053a46cc53d0481232e0ac886d0b560b3a0afc16302be1f44167415d86760ce4043815c80530e9c01443cb87920f2c2e6402980e600a21d1c3df0745031e00380c68e8f003c3a34255860609523ccc0590f311b3618086cc8a9b154c46545438a9a150a1b7c3d106dd229e28386b09147015410c46b18b6a1ac207cc2b5057d00ee01d80f900f1226e14381890681217e15c82ce8f83229c19d878310be20420ccc17f0f81046619c833b050e0a0408c415d82ba0662444c17f1111115e180845690df07240ff485f82b200f22c4c5a30b4a15142c442978a3a0a5c42882050435214628e8297122e01e23d0c3830f41212e02a812488af20b422b48058116200e041838e8f4314743d044eb8d9214141ba85d509d51f7611a83af10a11f060c786208f6b04b44c980b08f0f03dc214476f90be0f5442b827903a9137626e87008ed709b427347598a9e1a3a39dc08102191c2e35086230b651b8e0fb8041043914263c186ec84ab152c117825489bb1d0c39d801f136e1abc39481930f1224541a0831d0dee09f428484dd0d8e02e415f810f056618d6041801d11ad137618285b50e7a079426e86da8a130c6c0c982bd0586236415982b501761f5c3018083037a18b4437810c89bb08b44c882a505e604c4340869103e21ffa1f7c5bf090e176a1b1c3bb09b9066e455895711b5007e00f819b0ed900f60118697013a00f20cdc01f1035047602d8363006d00f619c833b0cb2021c1308786803f007c3ab85b7007904660bd8056818307b4101821c807b1cec00fc01f007a1c1a00fc01f007a03fc06086f2807b16dc01e40c186360abc15f8959114e21f4408809d1005015e310860911f21a5201ec03d0e85012e284853d07e21c2a01ec75900ae1c04060848b06361ca434b83ef122a035c0728195031a1bdc3638959125e177418284e304de00f43b786db0dc6012a060c73906361ca407f82af122a1bdc453887d01ae1b1c18280c100961b6c08c809d057d012e1168681135a001c02881f100d2012c08e817903360cfc03c827d0c691d9e098846d08b51b0627e88048c4b070c0ff424f891e26c208cc33911560a0c13f862501cd015e3ac87670e021ca418d89150dee229c43e830301ae1b1c11686e3135a1a0402881f100d216d401b825900ae10dc39c836307de1a3c0bc824e80af07c40288069006e) (ReplayFast.packedGroup 6 0x191a0cbc709032d245638489148c871c2432149478e12251a30fc7090c3d24c638489308e2b1c2438a48d78e12235a30cc7090c31228638488a086631c24198489d8e1222723dfc7090f7d0c8e38483228faf1c243eb48838e12220a3cbc7090f2d180638486008c171c2430546678e12199a32fc7090cbd184638486108c431c2431040718e1201c2306c7090c19196e384865a8c131c24304480f8e12203a199c70906651e3e384878e928b0ff426348f18bee23c2497c013002a002c47042c98b5e0b244024921880210e424c837d0aae0d841cb491f86fa2392478c4750b99232e20085a490ef080c38b439d873e0e741e3800a9083130426381710372168e03c86f10afa168a135c5c104d5058e2e0816282b7056c46541b385ca06ca3f3c43713851ed616f834a8f1317bc42045fd887a24ba2fdc4711311007e2fa801e895f12bc2fd4441895e1102223c4af088d110e2578442837712bc0dd41bf895e06fa240c4af0901131625785fc87c312bc1f0440d895e1032204c4af08110f9625783e4895712bc25543db898a0f6a261c4c307b5130626083da898f131c1ed41b5836a0f6a0dcc1b907b5067e0cf83da8347068c1ed41a5834a0f6a24cc49907b5119e23383da88cb11941ed41b7836e0f6a217c42f07b510d621a83da887f10fc1ed44bb89760f6a25fc4bf07b5101e20383da897b12f41ed440388060f6a200c40107b5128625083da893b12741ed449b89360f6a24fc49f07b50ff61fe83da88df11bc1ed447588ea0f6a2f6c5ed07b511ce23983da835706ac1ed41af835e0f6a23bc47707b512e625c83da8bf317e41ed443b88760f6a238c47107b517ce2f983da8bd317a41ed45f18be20f6a0d8c1b107b517de2fb83da887310e41ed47338aea1f9a00fc5e70be6007a394c2ff0bea0aa44d5471786fa13d2384c7290b6e1cca2e8c9210e81137609888f0803f007c38385b70e110cbe07c88ad103a02e40c382bf021e0b0c3c185ab0566007426e864b0916148c0408951065d1376120891e803f0f6c4a2819310ee007c26e86d30172059226ec01f07b625140c9887709ba16dc2e8404d83260d043c48263136e21dc02645d18c6a1b4200fc3db128a064c43b896d0eda007c4db87890682098c026c7170ba1007e4b683db003e25140c9876d12fa1bf43a186e1045a0c043da876500d203343cf89cf009a1cb24e7c96d128a1db437083db032625f442d86fc92db25b440d471783260d04141887702ca02ec38b88d6928b007c193428d85f62512037c10d0c9601bc03687eb06760a324e6c29d051e01e24e5c2fb0f8d246618082a48fc30b8c3f0400d855e204415f800d059d212e28e8918836706cc425492d80aa088a3eec7dd05e5140e28183751259272616f87fc938f09c42b847a98f5201e2413c2e5104d27160d086f093870df407747b78a2a13ca3abc4310f6d0f6e1ed875682db0b7c0b645318aea14c2414c5150bea0aa42a285750b3d15a619585691052196243ac6d50b0a07fc06c887492cf13240bd80570622240419c487b8b1621ec3dc42738a7a259a0e3c55f0386071c273417b862605ec19d40fb81f605bc1a6416d85fe0bcc17a834b069209cc0b649c185fe26aa4dec45d076126ee17288c790a61aea16dc5650a020dd446382da935f0d1c4d2c2f502521aea4b0c20911f9031e063813d81e201e201ec2e312c2205c4ce885100e604f2006c00d0079268607085849333086c4a7c20700f120660228818928b0d2c1a481a10521044e03c8247068d001e003811291d3001c4cc4361800e0d82428c00713410a4e00382929073001c4284297800e0a5a0f7c00703dd1f2600389a481e7001c079416d800e05b23ddc00711d11ebe00388388d27001c3494291800e0a421a9c00706a50eae00383aa8e57001c3d743ad800e0eb21d2c00707490176003805c8de3001c3e44079800e01e235dc0070e5502be05782df05ad0da63dd82b1057a077415f8873129e0c441b4452d8dce1aec29686f090db123c43684b2915b02e445648e18b6e1a023b2c6810b6e1a3226fc51d080a238216dc56505b6251213cc4df04f10f461e88764843f087c3b24907920e1d921c9c4df07251dee3bd87648fcb1f943b2458989be162247cc8f90ec924ee49d8764818303043b248fb935e1d923fec7fd0ec900fe01f87648dbf1b7c3b247c38f861d92419c8330ec9239e47387649027204c3b245578aae1d92477c8ef0ec91ee63dc8764911f23ec3b2484f911e1d9213ac2750ec9209641287648f6f1edc3b24207840e1d92276c4ed0ec9080e10187648417082c3b2437d86fa1d922bec57d0ec9160e2c187648b0316043b245758aea1d92104c2090ec9145628a87648a2314443b245178a2e1d92289c5130ec912b626f84ac89ef13dc3b244f389e61d92278c4f10ec913d627a876489df13bc3b2475b89be1d6a2bdc57b0ec90e0e26f83828a3f137c28f438189be0e02351c2a9109d056614d834c801f0b941a5400d82b20cea003c00f001a001c35186808e77064439d42ab81760aaa4dcc0dd03020422351c5b70d45250e1728942931b07944c6409f862a027a320c5c10c81027e2e0809e8c6f1e340f2853d0c6d1d964e58764926f01544ce487987e2193c345848b08c212d449b817d0e1e21e42c94113934a044c41149b180b6)) (q (ReplayFast.packedGroup 6 0x23a413b803e843f1bd426287350d7d078e17281e305fe0d1c2ad85b5134a1ae429e86ca83c71af418589750dae14f437c40e3848a0de40008325063613e41df81db01c61aac37a81dd11d61bea0eec2e50bea0aa43c887e91331038e000824506360efc24584f907b21384071841f0e06142c2ff88d881c7122c000831b06f20efc12283d909c21ca427980e3070a16d44cb40e383b613e4391805b043e26c446c81f70db2143c40f81e303ba038c33f44f38916000418d8379077e09141ec84e10a1a141c2da81db0e3e016c10f81f7040e207c3e480d7024610f439e44e185ca249a20fc5070e050f6635683a3114e1aca1d1c2ff0bea0e8c154834d03ca05e435489bd09650f0630084b2877f000424582c70579035624583bf0f5a220441780d5032f158c38783d9076e12c42308196877f122c43c819711790eee23184b2848b122c070842506e6000416382d103ee0de421085a91132157c27984f906560cb439d80710d1218f43d6840f0b5a0c6c0ff886f03860eec345870f077e0f043df82450c850eee27c856f0a42136428885150eb90de6000848b06f203841638421084a0b442d484e311310b1e2d882c708410e4624585ad0722107a1d1c7290d610e462d384e111310de600083250636122c1bc828b0a020b2c2c6437991da16dc35787010e521d0203fc05b087a0492000c8b309161dcc29185dd0fa203942d485bf0b7a157c166841f03ee09bc1b984e309e60e8c27c84b100fe183403888811176184c31e83bb0722011c00081fe80ff122c29185bf0bba16f43b980e50fa20b3413785a9083e138c1d184b1096a07dc2af837309e613e41bc808103160e441dd866a80fb01f403f84b48c030224258437980da122c29185dd0aaa16a42df85bd083e0e8c1bc84b10ca2194c3338685077e16542b745678bf206dc1a74555891606f22a3c31b0019141644987d488af0b7c2fb87b5034a1aec1a443ff85be0aa42fc8348876b182c33c430d8c02184a176c2810acd0bae2fc879c815f0bec05782f4838b04c44c8417b902e01e200fc01f0989027e40b87ba813b17e42aa4027804e0094161403d8dee00f404e86af013e0c3c4b086ec813f0ce43c2827d03b60034376820905c6228a04ec09d0e8221cc3c280f9013e0c4442381578d9a22244bb8608813f03e43c283390676260c14088890d9a1cf2011c2b105d60ce419d8785046e03e412f81c51112008c303409d813a0ed40e3809e813b02743a1409f920e1bb204ec88f0e8a26ac2fd881d08ad01be28288b0807b05ec04e86f70562260c39e84fd09920afc3c2894d0046078436d806f0e3200f40ab809f0e89055e4c1873d09fa253436d878505620afc43980b500461324363874313a20ffc2fd89390326055c19d403d8d8e1d0c186803c80df1bdc39e894d0db60a7c28e806f05da1aba037c51d0dee253436d829f0f0a0ac415f858b00de151c2d288cb07d2064c4e884b6876b24543a242ed8f0a076c49686ed038f0c3c006417b813a1bdc0bd823705da0ce419d8087028208dc05b866d0f0a008c158800d0dda071c12f82e885e313f44b342ed846e02dc3368785004605ec18783110dda071c03d899c838f076c02b86210e7a180c0ee85190db60a7c496409d813a211a0abc3110c42180c0e385de813b1d0437b87430562140415f8785004607940f086db05da259c0ab86c70bf60c34189803d11ae0a04442403d8d8e02cc37b86af017e00f404e82f085db1bdc15882bf0166226c14386c7068225ec186818f0dda00f435741578dee1d043c281e50db6078426487430562140415f80230166259c363830d028e1734299855909ae1a3c22481570b860bb407c809d0d5e00f4178c6ed061e1a5a176c0bf0f0221cc46b83b5050216520abc2b102ae16cc05181270c060bc417682690c4127460f286db08ba1d0c15886c7061a051c2e685330ab2135c34783bb0892118c33786710d9a182c05185c30b65270e0d780789153119c23a868e8f9b14743e64313862622a24dac4a10bc11f7e14f87de886b10d426047b9834a06e403c406f8e8201bc40e86c70e8611b44d5406f8e821d143dc806f108f260c39e464589361782037c6db05621d0427e84c9136a064c15f82bd068202d405d81e112021b34439833b0efe19141878083037a1c6c086884700dd26d64da84670e8526d640e86c707fe1d0a4d5c7430b6a06244e185530e0a1b6c4d586c7136a0da44e7c54f0ded26ae4d5874293871d0c2e689b513561b1a4dac5b503120c1418686f706d21b6a4d5c5b50c6a0622382c5510e0919ae23186010cd5264e28e859e93130bfc4aa8481046223a22aac4bf069d151e2aa85470d1d22e60fb88b90431232e28e88ca925b0b8c490c92d13392396115869100f2025c0498029006e0f3c12d48c5845a05340a9812d13691c262338475125d168e2fc81b9034a168a246c37d11ca144c490404386ea0fc44628423084a010c208848d0c0e1822197c709065d0036384800c92cf1c244b346358e1218d23e9c7090fa521e6384887886d31c241b441658e120592434c70910d10fde38483f68f031c243c049638e12258a4b6c709132504663848118919b1c2446641998e120662444c70911110576384815c80af1c2402b477f8e121dfa0cdc709033522ee38488ba91231c2444846478e12) (ReplayFast.packedGroup 6 0xfb62db86ae841709c43b5419f833e270a0aec20b109e0572196c56506ee195432984710f8a164404583ed0c220cb438a44718a6e14fc40388b50cb50a5639c82950dd908c62db82310e010bbe16f82ee846308c42fa874104e62602118c5b50e7a08c44a686f6846311c4236847f0d1e0c2c1184471861617342da85330873263439e43bf8cee061c1578771087222f422f83bf081508c64d282310f5e0d32071c0e3128509e613c86da8883081c413415f83020cb40af4439830e1fe220fc58b0db2264a204c5270a490f8e3bb81fb062e1de20b5c319059d057e06e815f091e05aa1ecc1191136268c18c8056879316042f243bf9122187a1dec6250c7618221d1c3f10b1e09941c78085008e184c30680e5137d0e6626b88970992125a1bfc5ed0af614542f18825093e0dfa1c8c26d03fd0d9e2be827a85770aec4ae42db8b220b6c2c742ef935e0bcc3d7827705a90ba62fc88ca85b7022c321428f8a0a1ff2145c5ef0f121ee41ed425f84be15c213cc5b70dc1097e1388265067108de27284e904de07f2093c0f90e360acc46f4027857a23d446a82b3056a009c39b412390e60ac415f80b501761fdc01185c506760ce40c788d7024e048a111c483091611c421c85f308021302107c51710ed08362fa8588813f0b7c04f41f58bf21ee41a741b9885e10aa0b7c42f084d03f62e3825a80730b7c169834f01fa06e40b78009002207d410c8297007105ce0b9845a83e710f41b288d1124907be14f884a83a7126c23383da82bb0dfc27b412384be046e17485ab05dd018611c81f4806b0bcc17a80610069031e17180c6822b0ac418a85c1122a176c135815c819725f40658141046d03d617187f3132a1ce2078c8050542133c0f540cb8b820c5443f40c3851e1a7201ac2790bc900b60288928800f24dc08d81d30186001c3f08680800f046c06185730f92001c4b082e303e600d4018802d01960b6c07880f50d7601e41c1869f0fd212f422084df0245030e0e985730f92001c4b082e30fe207bc06181f3006200b40f880cb0222035c07886bb00f2088434f81f70fd204544c28409074e0ea425584ad0bc9045608a87490dba24743a785f50e9904561d181150e4d074e00382e303a6231c3de40c3800e030c10689ba818707bc171822103ee030c4b087f10cf60f8c1718887074507be4b087f10706030c2b987c905c610f402989090e561aec3de4123870600d401881f1024610f42fe811103660e641e4840c82471d0439e891d0db5046e003820f11f904460db843b0249030e07680c301970b8c41187c9023500ce3f48078802f122c2c6400793522584003828b040a1f24065838305b6080400b803281970b8c07a89a7013d00ce17182d70fea03b41b34017800e0a2c10282db0402048c3f780ed002e0f8c0658718802f001c145820505b6005c3f7811105c603c435d822309f201e40768961082e0e0c10081f703de212c01985eb06f100ce20b83830c9a032c019412392c2001c14582050f9207dc17183a301ae048a00bc961000e0a2c10282db03ee0b8c1c883bd01ae03c408886bb044613e400b83b986ea225200bc28b040a0ef40788079000e0b6c0768391040207dc4b0801701960ee200bc41707060d4c1d683ab074a0f8c26f801703de1f5433443b9800e0a2c10282db077a044417180f10d76088c27c807901da25841c884170706173c10081f70e321a040f7884b006700cc1dc43bd800e0a2c10287c905c6048a1dcc3990772100a1c8c007051608143e482e30722048e49b81228723001c145820505b6080407680f506cf19ec065873885b71f2417181b3027a047a145c2e31376228a08ac1150e4a17d42fb872309160a2a08ac11506ce17e416d411586ce17da003c007054e2672003c115000e21921a1c74d07221d4208ac96105c60d0c3f9811500b610f421f89b11096146c10c84f903ee0ee42f5874287731d14170c2e10e9a0e463ea874885c3122c2c68740822b0b8c1a1896101fe0e4417081150432088c0fb851f0bea0ee21c8c34305c6248417182d70a320b8c3f9834312c2045410c81f70b721c643a084410e7217c428183910e890ee606b890b0e4a0e8e1ba88050b5a108a1c8c4eb10c50b6e3b4876d0e4a0b6c3a743798e86032c346432984820cca0f1c1e30ed106d61de83b90715068e0da81a300f10b1e141827f0c11091606b881e832f10e420084c6801f003c36840d58b6a16dc0c4400f8b6e1b1a000c295055e0354000832506361c1c37e8197001e0bec370878d0e21065e06a800106361c1c12280ff055e0cac196848b02f206a43e484b3076e12d4368845f057a076c0cb876905320b1c1c882e510961c941ba880505960ca2163c76903b60a641728515040e086a0cbc48b07ea065c45d8898801f0914000831b01aa003c383429581aa1d0a007c5cf052a162c257800e852b1da4172895a848b035424586b501c2207c210842503ee16a41b988990abe138c27b421f8ca6196a0eec3870961038e14a87c881ab000418d89270916000418d832506f2091416380d501c6087c37d8515109a077210fc72903c716dc3a040e38d5a1aac35983a305790356071824506f20004195832d064a0c6c24584170b9e162c06a807b0aaa0f041fa845d0b2612d42ca855f02f2062c299821f03c61aac35382ff05e6)))) (q (q (q (ReplayFast.packedGroup 6 0x9e2190c36b04f10c7e3a58278861b245c13c430989fe09e2183c95304f1095612a827886071d1c13c422d845a09e2180c54d04f1051e0a3827885f7181413c4029805209e2177c86704f10b864958278846b08e411a42c98d2209e215cc6e904f10a8e2ad827885230a4413c429f876209e20ecc1d904f10a7642d827884b3096413c429b8f8e09e2144c2390f490196032827880c7018c13c424d849a09e2117c22f04f109461288278850b152c13c426784721572034c06904f1096e14d8278846708e411941d583aa09e212bc25704f101ae035827880cf019c13c42538ab209e2127c25b04f109262a9827884870c0c13c41f183e209e20f6c1ed04f108fe14e8278847b0a7c13c423b860e09e20d0c30104f103ce13c89cb0f72056203bc2e500ee0684079422b845609e2071c0e3138108de10c821b00b6147a114c26f04e219620fdc1691015079e129827880a71f9c1be805b0a2e083c029872a83bf1e9c25a41dd89921594461877703920ddc19686550ca61924434858f0b220fd414441cf8ab20c242fa82a30ede0ec20e5c48b0b8220d200bc2ff002d066e4a382810c1104e624c878708b6130c0d2813882db13f401081e5004d059e1ba86c082c3144c40941438a8a04562a8892e8197032c08a411b86421964133811a82770a8c4214113802a002c009835481fb25441e0862081bf212413c404386ea206446e80e103f207ec02140db854609e2057c2fb04f102a6172834b12d61f22053c7d9046609dc27840a5861209e2051c82104f102262fa82a90691020640e88ec80330b7c1af881a802f16d400382df05aa07dc0b682ef06be27242fa84570eb602041a1801904f2022400b86b30d9e1d74050c0b9115d02263978760803305b42fa82df05ea0b540fb835f13921d6c22b8081040a0bbc3f1829b068e044c0bc88d3003216dc170408185be0bd416a820502da0bbc3f187bb10c20a9c319834702761f74047869303e203f200cc07b05be001c16a81f7139217d435b88710da61d8405780b90c9a04ec00c892b0892147c48d810f0ee20e142b0830d009101c617d83090df9012e022838f01120432023c0210992142c142827f0096079c0ef823d09ae132428582a106ea0d640388047071e258c04083f902d2059c42f8662808f142c26482a100e20dd427280470102028420482c9084502862d884110832181c16783190c1102061ba896f084a104430380e50c11011e1ac83751142011c44f896e808f185c303804701b6108a025c0a101020d6c1ac827f050a0dd4264850b09ca1f2c1c785390146011c052849104be0f7c3418493009502961ba896f084a103c06f8796814714e41ac86150c2e012c44f840f12dd0286264850b09b50206010828506b20fe433086270cc609fc1ba84c90a1613943e589630a72012c2b884930b7e0c7c2ed404b8a7215043334021804221f40e5827f00420634285848f06b60d6402584c90102029c4db88ab02d2058425a83870f56139405087cb0a72199c34189c68143077c11d81fd0e36050c31c80a10146102433340818a16132404680810149029e264850b091e0d6c0e5827f0506182431d86210042063405381dd0c2219f41ac87970a721f2c0ef823b03fa181c0cd831b081612d41c384e50812028c0548142814f132428581cb050609fc308867d0042063424787ab0542139c1c380a7096a175420541cb8ff60082052c38709c90086285802104fe13242384021891e0d64264850b004213942738387014a18e403e84b7011a118c338860b0a721f2c0ef81fd00fa0d0445582830c410296285848f09920084272838709ce02941ad8359039e08dc31e82290b66072c15a8602811b023425b42298452104c05188ae846f142c264848f06b2029401084e5070e073c273835b03ba16cc11486670a7209220e7c665039e199c2de8463096e12c40c18647128108a6228844d096107760e582b903f9073e229844f0961072624388b48043012c247835906b600841d080a70306065403e83df0c3218fc24385bf0bb60cdc18a81e5099208a411f81cf039216cc3d5844d03b9029e247804b0676020628580a707421324121863b01020f7c2ea85d3063612cc25a844d070e16cc3d581cb046d020628584c90912020425984b5089e11341c385b303961eaa121c6850fae15c2053c93907e6023622584b4810305a418c84b5070e08da03ec183032a1882010c04b091e0d6412185390096142c264848f06b2090c294856b014a0d6c3e581df00fa186c3328463127200840408183049e12ca040c9390c0615ac30886090cfa18ec20584b309620cdc1c382370572217c053840880fb18e433a833d0816188403e8283032a0fcc040808c867b060c4558237070e12d4127c1690675090e333860b067a1a0c33882830ae2118c1278796814b142c15084c906ea1394137882f091e0d6c1ac80a50506066c0e187cb0a72182c32f84850ce2191c1dd419b86ea1394137882f00e21dd40cd86210c060ae4208840880e30dd4272826f046e1c6c31e841100e2108c0b3896e814b142c15084c906ea1394137882f091e0d6c1ac804b067a14e429487cb0486077c255871b08221024052842289571dd41a081950c310cf6333860b0cbe1a0c33886470ae2118c19e89391199123e264850b03ca136a238c20b0671) (ReplayFast.packedGroup 6 0x1d0c01d80d50dee0c142da81890e7a00fc00f404d84a624f201fc04d03260cec1a089b701f2059418e831b011602ec179877f0fae049c46b86a1044a055c0e8403b873a260c0c4401f807603dc01f803b1306062439e87430b9e0cd400f87cf050e071400780b903d907163a180d50dee260c0e2814f04fa084c121833d0eb107b63e980f90d9a0b0a0a7c2430312076c0f681f111c21bac007812d05f208ac126819f029d084e11783c0838b260c0c4827d01aa1bdc0e28742807f00ec4c1818904fa035437b874301ee085401f81c58e1217ec12a80b9119d00fe10a803b1306062439e874301ee035437b82430426078c28385cf0b9a14cc14283e704a6163c3478565038a082401f84990ece0e7210ac03b130606243a180f701aa1bdc12181930c6a12dc25a800f08ba120c0a385cd04a61d9c3474213806609240c985cd08ba12da07bc98303121d0c19a8387009a00ca01dc7430076260c39e81890a16141c27e871903c600cc0c9833f096a0c6c24586ed0dbe1ce201dc743130200ec2688885031100ee3a180d50dee00cc0f185950b2614cc2af856513061cf431b824306b60f04115833906361bb4147820911f200fc27b84f1007603dc1aa8213042a018c12743c184860bca06ac743004603521d7c5ed0825043e087824104c6020c3bf43938dee06841e042c1893e104a156c36b060d014e21e8052848b0aa42fc82e8824309140904231817208c400742478a9e003a11ac35f001d08360a9800e81530bfc2fa80db049206c419b8079048e02a20d8c405055904e62a485430ed10456236800e81c711ac007403984560b02019c0e307da045423381430b6e0a7c1d781b1001e02e4019803905fe0bd417986c5046a0b74284409d8afa167a03ac8170f7100e607181b1007100ce0d8800f01c60fb408a85f308ce050c24c845b006601d42cd809d0f2a10a425f808101530bfc1a6409d8286005c019814300ea166c08a8467036217cc09c82df013901d607181b1022a119c2f981430b9a0bfc01cc0a9001d00ce01c85f30066045423385b701c6112c0bc84990362003c1f685150172042406b83928073050c2f98033022a119c2db80e308961ee424c845b0b460e0403a89728067045423385f3080200cc24c84348067111420080e3022a17cc2338143053e16d401982a90a3a27241068205007111162db80e307da06c400780b90a110f6e39c80e10dd906c608a85f308ce050c18581b1088a10041ed849d0de20d32222c5f3022a119c0a1830b0362173407185b70896166c1a640e38be604542338143053e243c0f280e30f0a23b21cec635001d07160c4803d0dda0c6c3fb86ef001e1ce424c8766828717cc08a85b50066104c2db8927031200f431a81c5001d04560a185b702290a2e28a85a4822b17cc08a8033082616d4380848f031218d400785fb0e69045608a828b001e0e7417f80a9022a001c2db86ed073a02942db85b5080f244439e439d8be615142e682a9069a1ee425d857885d306dc41f428b8be611dc185895483a7132c29c84d8822b17cc4978115127e003c47882ff055202a41728566815302041f640338b1612441ce80330a660924249849b0e26244c2c5871309fa239a019c407073a0ba40db84910be6074c0198475000e02a43518687014a24444cf40338be60e7425582e90516128401942e9873a16dc2f9840709561ee4256828b088a128437882e8895b16dc24888a8880f0e7420385f30bc212843d444458516131c24f844489570a6442e439d8be612ac2db84ad08ea16d44a28493073a1df40b8849f0abe15ec03c83830f321cf438c84c900de1ce2256c4ad0b6e124434744ad8be61912255c4910926126c08a85f3092612e42da85b70b9a12ac1f6873d091e0c1412180a1001d12ae43d85b70b6a1cf4249849f0be612e42db843f0b9a12ac121873909061c640f2896512dd12ae2f985b7091d124e2f985e0892317cc42c448f807a1c021cec5f30bbd0dc61b581f103cd0c360f8831e84730c3411c420f886e016c28e855706fa083c1b8839c82b707ec0ad88bc835706ac00743bf80a20d52064c0c9001d0c860668320847708ec00742c18f72056200ec2af0582061c087801d115a036447989b903c21b3430185870cee0efc30a81df07ea0122244c78f021512160c88085021d11c6116800e88a710dc10741a3817220743fb88010482098c199413d88e6003a08fc1a3024a047c02a813c88a306c400742b9889a0a8a09dc2290b2209841318658826f15a43218594826717e43dc813a80cf0bcc17a822b026e04cc03c82b906d6019c12743158622055a065c0cb0047170418a8022841f145c02d820f0fce1caa227c5c30d35113614d87c88897131c1ed849908890bae2ba82ea882720543a2440f8bf210bc232849909861ee4213838104e9102e14e81a10a9e09e20b5c0e502d50ec64da807884f30054009800b0ec908e62a783b0839f073c13c413b827609e2016c02d04f1029e11c80a680e301c413c40c3818609e20f7c1ef04f100e611c803887f3239413c43df933609e21e0c8c504f10eee3ef8278876316ec13c428d851a09e21d0c4dd04f10e1e11c85d086d7273413c435f923209e2060c0c104f10d6e419827882b3056413c434392ae09e219ec7ff04f10cde4e58278865b20b413c42938526)) (q (ReplayFast.packedGroup 6 0x9d43e483508123036c05280330bea07441f08091119e093a0f9c189022a1732049c8290125074628a87ec812717d42da868f0e7a1c140e8809303db00cc48880bb0dda001c1f640938126090c06d83cb051507460c4817f0b99073e100805b10a60c0a0e2c10f0f6d009624180d70f85006e012801b012d06fe064813d082906ee1308592835f15842c741a3885605960bb8164833f04b41844065833e01e202cc1a300b2100c0328098835b01ac12741a9806a04a417a41a7823e05520b3c55f02ce043a09fc13f0375054609f848081a704fc06940cf827e033a007c151001d05360a6800e834706bc007419d833a003a032c065001d05260a4800e80d301a400740cd819a003a0d0c1ad001d067e0d3800e833306a4007419388fa003a0c7c2fd001d0626185800e818b0314007406b80d6003a0c2c47b001d05fe23f800e826304c400741298252003a0a2c145001d04be097800e825b04b400741758b9e12ba0b2c5cf07c9055e2f2841282ab177c20941538bc6104a0a7c4a10825052e2f88412828f16042094143894e104a09cc4a3082504ae25484128247160c209411f8afe104a08ec5770825043e2bd841281fb17bc20940f78bd6104a074c86d01f903564c48032818f0cac36140bb80460cba023c283008d025e286880c812b0b8c08f404f809e07ca049c3a9039d022e268813881071514298407d803e1c02033c7070066078a011c01f0b72008a01fc6ff082500a624d84128047008c063878d0b5e22bc059833504e6078c014814300fa003c00f847303ca00fc3a7842f082a0d5c26d87b10a161234392403f8046031c45780bb0f1a1a8401f8339067605fc163403f8046031c45780bb04e6078c014878d0d420acc2d8803f0682063c08087d70842104c24185ed0bc100fe141827f058e22744c340298046031c3c682b3115e02ec0c980f906760d0414181e500fa00fc41587eb02d2184c02484b50a160e2447f402380c61d7c011806300fa003c00f8067005211ac095808307421bf2041c1650176064c1a0833b04c603e4189878503c2055c46b81e300f606f403c84830afe1792014c1650176064c1a0833b04c603e42e7802906260ac43c281e102ae1b3446b866f0cee1a14460808b010606f40ef808d021a120c20e841908c6113c1d9825f04f21b041e4402983260d0413e80630051019e031807d001e007c23980670562008c03182bf017602d4439878503c2180c091862d0c720c3c18881fd0332235c0ab834100f6020c0f1810d0bda03a404984010f9a0ec2049c72501e20dfa011c413004601f4007801f012611cc03180678dfa068411680670472025434640938826007c0c9834104fa25f42db8029801e007c07f83350dfa05940d0829d016625fc20582f500d604a40a981bf012e024c01482f2818f018c3af409580d20d0c186819e80fb02540c280b906821fdc03e810e812b18d40c280b906821fdc15f8369050609fc157832880fb262c0c280b90682222c31a87f7057e0a04158832880c716dc00f4029845a019c11c868d00d21e7c117872d00c600a41904073845e079a033c0cd018a1a32031c293053a05d2026c0bd016e1e0201fc2bd05661a84301861d058e0d0419c819500fa09a41e1403d8bc2104a01dc07306d6018c0f8824e806b0684007401f9306007c37684070069007e01d81e3003e104c483873d006a05b401d81e300661d0a01dc73d04e600d639e803b0d5e00f427e84c9007e00d40f1823d009a1bb40e386f700ce08b40d08681136601440f88069060e22fc01b4067838e1bdc00f84130e86204401985e70492090c0ed85cd049e11541ea8480809b08f426482e301ea25a4340805103e208640f781f7100a1c6201ac73d00761abc01e803f0b160134376896900ce003c2c5801f08261d0c44d82f10dee090c01a406785c61a044d9805103e201a40618037018e214411f82e10d3e0e5428f404d807e132427e81c707b21bdc00781a1045a1a044d9805103e201a43aa8037117e0ab201fc03f03c61f8404a403f807e1f84376403f909a071c37b87430492090c033403d80761abc39e80d5007a00ec357873d009a1bb401f81c70dee0f641ad800f0d0226cc0d0806900a207c43aa8037055a0f3c1b640d581aa00f601e81e281ab013404ac0950dd900b611e8515005902560e383d9046a1bda026c2e30412267416c807300aa0bbc1968680807f016c28b803f0dda0b8c104899d047e088201fc03d03c6071c1ec86f7001e0d6c4d9835f03421a0403481f1061a1d5408e885106e2052c09882c8807b007c209888f0e8500ee39e801f08261d0c01d80330bce09240c9803d0486173422e870d096500ee3a181e3007600fc00f8413009a003c4c5889b034501362f4824308ee01340a38758807f1d0c0f1803b03260cec283824305f6025401f828104e21fec2c8800f0c5214cc15282ad0d01025612182fb03260b9c0aa8169048212cc05980b905e60a6c22e800f0816153c03c8393054a01ac1d2809507f100fe173801f111603e41998157102100ee3a1801f08260cd437b848f0bd2064c19d80f90f0a21cc18a401f80761d0c00f803303c6260c139873c807700ec06a86f70e86090c00f84770b6a053c01f806b067a0c7c1b5819f11b500fe06a86f70e86090c01f82c9078100fe06a89ce803f) (ReplayFast.packedGroup 6 0x334315820c80ef043c07e815480371c941f8801b010e1c1c4bc818d0ff621f425a828102d2026200dc0770de6006c383897907c622ac04c401b8de61c944c586b501121bf43c2801b129a012a00dc2af057e006c47b809f02fa062c0a0811b00ae18240f5862f099e07e404e409f87e201dc046877100960784366878110d206ba04ec80501cd026602b804a81130b94025891d04b602bc2268346810f001c16f86b5110e22b203bc50700971d7c2dc8742808b11043e4400f8ebe011c02280270e0e07940f481e104b6003c15882af056a01c4379860f000e0b7c16a8349040a195435a83470f7202ec043400f8e0e079412d81e103b61c9415f80b30e86012c35a80b912e208ec32a807705be1bcc32086fd011200043a784310126079c117897f001e10540988360812708ec03482fb0d1a04b417a4089847604f4228820d029a11c4034812d0d1901de0f2823b04b601dc0438451068d021e0f2823b04b6076c39281750a3a086c043819d068d021e0fb872510720a5c10386f3099213a4000837680ef08ec1a4404b8e4a1c1c4d8800705ca016c42585170de604443b4800103b901160238707008a018c02582bc80c70abc03b404b808a018c20b875f03d20e143a1804b0d6a03e40f0860f0caa0dec30181e5008e1c1c15f80b3017208ec048881913921bcc0af888311ae196416783ef04de040c2ec838d0b7a24c2031c743008a012c35a875f008e1c1c3a7806300ef2724379406381f20abc408880901c20aac0f0832b103e001449a404b8ebe011c383800705ca1bcc15787830f1a0af4059825b0c821bf403880770e9e00040db8346808b1d0c3af80470e0e018c37982af0f061e3415e80b30c821bf402280710d6a012c3a78077886606cc03b833700f1012e27d8001048a1da2022c75f055e0af40f0878d0f0613241258743008e1c1c07c80b90d9a161c301823b008a1d3c404837501c2012c4414045817202cc15784c9070a105c0448883008a02440c883f3126602340434091827a10bc22889590419022620b82af0992092c1c2838112da0b3c02280d703720fbc499808786b2187a031c75f0992092c0238707058a001c35a80f900c61d3c04386fd01022534158826b02c608ec15e812703c21f5432588d70ed224341ff4087800e1ad416f809f05ae205c14782a701ae1da40fa88ad0342063c1a3406389920a84037856d024d011e00f80630ebe008c35a80cb0dfa02242a386f301ea0b8c20b8047012213241c1804f0d921754037404f85c61c94013843d00b6076c0f287a3018607641bc868d120a013c03c404780461ad404485470de60b8c07a80cb0dfa0cec19c8179010e03ac4b084c91202011c392802700fe07940e78378808f011c27d86c9092a1dfa044c0230d6a13f404480918636022e4b086f2811313f419a850703c6008c35a850b0e4a083c3a7805b06760ce413e80870ef61bcc157816b018e24443bf4083837e0dbc106407b836e17e441b402f8dda262c3574011805e00cc2c58011011500be019802f0e8501861608152805f1194180803307a6099c295801480570b040b74015875e0552008c4650e85002e2fa8009021e0552004c5f50122144c004800b0b921e72005c015012200cc2ba857d005610141fd807900160df408984ed0b6e00bc16e8294801700ac2be8091080a01e41fd85750066004400585b700f61294030407b802a15f4048802b080a01e41fd85750022002c01785b7006610b4030c9c9052900be0bb817280230054015857d0122101403c859907f615d42da80090312029428985b7002200bc009813508b605dc058402f8122144c2ba802b07f616dc34783ab040613d2008c0cf01a6004403089b0805700ac2e48008805717d40e840158012024428985f50b9600ac00a81d080570a6404e401587d200cc048802b08d2059423c800908ba029417f80150466020c4c7822309610056015846908f220a400a402b812200ac0198513001206241be802f086e02ec357402f90760f340a8402b93920a54019400981120244004837d0b6e00cc16f82948013002417280910a2613bc2be80090f9217d44a440098122144c27a85f5055200241088348801316dc01980910a2617d42da8093074e13bc05385970056110c47d82a90afa157c22483850b160e6c491802f001203ec2168483094a01e403d809902f2175c25a83b70b7a0fda053c0930bea00cc0f985cd03a211741f480a7096d00ae1cb802b073d029e0c383ec8127024428985f502c2024c05387e503ad029e0b085b70122144c2fa81ed09da16740898545010606c41e880d5014e036a0f6c1610126024428985f511de075e0f6801282c302442fa85130402075c477816083af144c0eb84ed0106167400a42018122144c27780910bea15d40b0c1ed0029024e2db80910bea144c049816111de08020b0c5130bea058420283fb001615d42a2808301aa167c13b823301b5058628985f50e6605840054201801607b61fd81618aa20742049c0910bea0eb41aa8353074a024c0b0857d11f6137c154845300f203ec21681710699024e049803282cb1d5c0b2891e8127263c00088fb0d0d02462db809080bf1504230805f06b20f12048c5b50e32024429984390491024604983a70bea16d40f9809103da1cf2048c5f5014a036c048866d05ca))) (q (q (ReplayFast.packedGroup 6 0x203c08586e3103d01661c2838107e213243bb82af05561ec43d98831016a016440f81f91262181c027808c80b3035c080871c809313243bb82af055620440f08061016a1b3430186150112013c043810d00da0122027c1910302013c02c408981ba040404340618106064440780288057003401680150b6e00fc00880eb005602240ce81a100c201e2044c23b02b100ae12d823b06920b7c37986b5099213f40ac8179033a068403c825d05361bf4398802b0ed22044043c2af0556078404180b512e2181c46b867307ea023425b88690f82118a041c10901b2203c303848507ea0234434407f828e13c2031c14709ee055c1b98720802b00543a14019810e1bca00ac01500c60044016800d014a03ac357866d04b60064376801d03c6092414f87b30102076c179824f108a0f541644063805a003417280f70145005600a8742807f00340168037833208ec151402b847605640ce81a102210056006802d005600dc005805d0016078c07b823b00321abc376803f022a05fc00a868e807f03dc11d83350b9a14cc129828502761a3c12386f70e62044c16d4037802200ac006802d01d613f407b823b006e162c01f848300fe1174031407f84b603dc01f84830d5e08ec1a48019099217342998253050a135c3478357019e04e40d0838308860f6c39c840d042e22da039c1150d1d018e259817902b100fe07b803c806f096c07b823b03c6092414f8037007e018c0ea814902b1018e11d825b0692032c08e890280af035c07087570e9d011602d8517008a0492016c05701d600b400681e500c60af2032c0070dd9015e075802d001a002c0944045920a1aec022404f856e0c8c4b6402d805a0034075804f00ad0166198885f0c41015e48e86b5129a1bf40508769055200fa027c02d01d6013c006405181420fb2027c4fd066a07941f682c30462009a01fc0fd031e069c1a6803d02e2029a01bc0f7034d00d61a489c5069500b600680eb005a001c48886f2805b03ac0068911000e16dc376402b801a066417280f703120d2a014c9b909110036014870700e61c1c0758011001a05b4488808a8047008c0cf83ac804701a40f88258801b00a4006401d81720072002c2b10a0e204447b81e903c21b3400286850c7a008c09d802103fe207c16680e506460b6c0c583990ee20d72011c5350a76134c43488a10b8a16ca010c3f1027616542c781ff0746125c40f841b0811003638380230e0e004407586b500b200ac0f1800d0de60b8c07a802d09fa0084392802703b607ba010c4c9004201bc19d833904ca06540c1877e805b03d420b82e3021e0574104802d05b21a32006c1e3047a1ad401a803709fa13240f186b5055e20443c1800d03b607a40f080b7062e008430385870e4a1a14318805b0a3a08740fb881f01ce13a4273841b081215c201bc10f031a0abc01b872500a61d3c1a0816b10fa0c5c04e8056806f06343fd800d04c60c6401f809e806b08f435a803510221e0c00681db03d2078401080bf0e4a0aec02d878a806b0abc35a8515057e20440ed81e903c200d2015c6b50a0e00dc37980f5082e01444b0897905e20e0c015804f0df9014637980f505c6141c064896100a21c94013843d00b601fc0ed890501860192028c0fb0de500de1ec86b5019220443c181c7001a268c455897903b607a40f086fd0c1202fc238863b01360aec34681ff00d20144010803706ca1c9202cc01f0e0d00ae1f882ed06ea063408c802b12f2229425a402b856225e415f82bd0ea600aa01ac0bf021e24ec04d82bb03ee07141df821c80570c4c366819a80230044015803501d600cc0f1805904e60292030c12302a901660a5805902a900d601580350066046c0f14035805600440a582e507da00d406a405d825603aa015c011029600ac16f8088805703ac379891100ba00440a5825b00560f7c1a781b701021ad202ec6f301d6244407580110de60b9435a805d006b00d4040405d8296244406a405986960d240d2805c806b052c05780f28057114411d834c802b051c0aa401180fa16dc09380230d6a004403e843b0de60b8c32e881705ae02540768378802304c403e812701d600d41ec81e3075e004400a802b00c20e0408740158e4a0f640f1874f02ce005201ac127058a01f40d5800d0132016401a80828227157c0aa40598352044c1b58058802308f421f84010022232a089c035022504c648880ea8257141c0f1412984e6078a093c707005316dc03e401180220c0401484c0823709cc0754113853606a403c4111834e01e203ac2df015e01d4077408981120b7c03a40fb85ae0b5406b81f7077103e60d0819d053601e2077c25b10a903ae471875e81ab08ec2288158810704f421d80c90105034e12981ac819f050c148834c8197036c1278149069901ae0c2806b0419031e17a812900f102c607082d0814f068403c409d8f42055a044c34f0d76053c01e4021804201ce01186b4804313f4264820b070a0e0401084d1008e03fc03982a106ea07dc360855f01121bcc18c82cb03f2108c208881104961e0c36680bf0c121fec1f9880281130b8c169873f02ad01ce023874f01ea1bcc04c8319003e10cc4af881101de120c09581db013e0dac0bc818d006a0274346806900e6022204fc341117a06f43bf409d85f6026202fc3eb00bd026629786fc8113) (ReplayFast.packedGroup 6 0x6428380250dda004409d833502be007c15782ab005200ac0f081910041004601980eb000a007415782ab0a6614ec29a80110dee17043cd858501b20f72008c00d002a08ec23880110046009a008c015002200cc07f823b005e00b401d80ad01a100ae00280eb0066007400680190a0e0cd400a802903b600d40af801f005500d612d80350dc900ae07581e903c2001400e8507002a057c09d808300420b6c05a83f50c0612d431c85d5135900a646a80ea804b16dc0064019803a005400481e303260a7a006c00d002a0b7c11d8028801b03ac002800d002713f4007400d806603ac3a186f3000a007415782ab00021d3c01b800d0dfa1704192888d0daa16143cd801907de08a406b80d909061c9443a842d0a1613340e1837309b21c2c0da802a801b005412d8005003a03ac0af80010e9e08ec19a809306b60034012862b00261a6411787250a0e0fc43fc8257032214cc09b40378e8600cc07586f3000a007415782ab00021d3c00a845d001a1bf42e08325111a1b542c2801907de08a406c872510ea142c26681c309b21c2c1b1802b8a42196a006c23b06b60094006802a802308ec0ce81a1052201e4115801104ad00b600a8471005900ce01986b5002a00da019c5b7002a08ec01986ae807300741f880eb071e025c1bd8359043d004e00a823b003a00140098517033a06844a78716806b02940698255048e1a1a019c199054500be11d8337018d00b603e823b041a0534034812d0d01007600e8743005a007403e80150bee0352016c01d0e8600b400a801d04b602942fb845705d200ba018c25b008100b600e807c803f005400280eb099215943bb82da803b03ac00e8507003d00ae049820c804b0314066868c803f00142db800e803b078c00a8005008e019c06d85f9003a06dc32b401d806600542fc80db000a1ad400f86f3055e00740158025005a1d3c05889a103ee1bf4099803906cd00b628a8015085e00c4207802d06020baa018c5f908de0ff4420402d8066103c3964025802a03ac01986b50de60014392802b055e1324012874f01c20dd403788090baa1092015c98b047500962178381004a02ac0484025802a020419b8132803b00cc00f86f31316007200fc01507fe01d4040823a8013078c00280150e8601f414f85f500121174012801f0702111c015873900021e4c376817905be037a015c83b0346109a00fc07d0bea005414f845d04920294002801f0a3a107c1dd80a90abe0fa437b84b7111a05e43da86ec804b0b94012402782fe01ca012c5f50145008631086090c0618ec0ff894a802b046c00a401d8bf2114409e819680331e6c0128584802b006400a8327014203aa00cc019000a011c033807b03c50066002801501d6006402880bb0d69006e05d83268033078c00a8019000a03ac0f2801b000a03ac27c84fd0a160024392874300b610f415482e5008a0a24018884a8033001400a80eb03ca006400dc02700be23dc15e82c30d2a074c2d582b3017a196c301848708be03a200cc0eb09fa006a009c1650026247a00ac01d000a011c09880151392006200ec0eb09fa078c002804703ca005409880190f9614cc00781890bea17340c982bd002e0ac437b401b800a011c09889610dcd006637981890a5900560028047024d004e0718459029900460a282f6801b08ec07c4005802a16dc00980eb005a003400880050172006c04081db015e008407e8769003a0062010c0b901fe096c1a4834d05be1bcc00e83d703c61d3c01e8171027204fc180808f049d006e3d98018800b003401680150b6e096c00980eb066a004435a80070de60abc01581db03d2078401a80fd0ed2017400d80410e4a0fc447b86cd0c061a143168639007e039c002802100e221a415181790ec500fe0ff82290375006e00a85b700221da400680070de60b94016825b002600fc00d403583c207a40ed86b5000e1bcc15782e504b60cd414686fd006a0104392850b0f0602dc30186510c5a01dc3b4800507e2039c1bd88b88083145c4d840358d6a0b940f081e903b6001c37982af04b600fc00d872503c61e0c05980b70c0618b401a81f701e2039a01ac2e5006a096c10c8055069e1f2408b811f04f609442d083e1078e215c20a403f80b610f410c81f70f0602cc090402b801a00b43c28071057223b2009c0150b6e00b4006823b00261bcc16f802981de06740d0817a802703ac00a85b7002200fc35a802b001a03f402e8769005a08ec15782ab0086004c1f88041016a01240f086030c7200a440f83910d2d00a606e802880930fc402080b5055e0aac418804f103e1a5c48681f704da01243fc88bd011a0d8c0fd8796809302cc0c08107009218441c780631079013e1f880dd01c2040c0808097011a077c1ac83b480830abc15587b3137200a440f8697121a09b41de402983c2038406c86cd0c0619dc32881df06f604141c740138e4a145c02b881f0d2e07dc136807f002604240c88028802718ac12d823b016602d4024810d0082088410e80c1068a07c4346806b029a04bc00940498c5605e40c8818100d608340a686210e5a01a4097860303821a32021c0150b6e03ac01f86b5002200ac15782ab001a03f402e8769005a096c19a84c90eee01241c280430a3e1d3c02c81db03c2018405a80890d9a243402788d703f622f2030c0830322)) (q (ReplayFast.packedGroup 3 0x193c00888690ca60dec1c584d51021003603e8015086e016c018837d0a2e1a92003c0070b6e0032003c00f000e005a007c0170b6e1bcc00280eb0026001400e80010e9e001407580530e4a142c00740178006007400d8004802300741f88005000200542c781370ac6007a001c00300fa16dc001800d800a011c3834003804a007400280eb00220b140068335002a006428380170dee1f6c435802109921f542b281cb044e072416d88690c76188c00181fc80432724008401f810a00e2008c033003a0014075800d066a006428380250dda057c15782ab0022007c09d80210daa073443a4021800a03ac019801d001a) (ReplayFast.packedGroup 2 0x8003009500062da800080071344000c001008e0012000c017000e01f4032800700fa005c00e800501d6000c00a8001001613f400487d50b1615940ee825b05ca07dc0fc81c9119208dc29a853b03b601343d9400b803a001c03e80170e86002c3a0800500021ce4006871907e203ac02e800302b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2336887 : (runProg 6 (evenMask 217) (s2336887,get4 s2336887 0) p2336887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h42 h44 h58 h59 h60 h62 h64 h84 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2336887 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z945 84),Z2054,Z3318⟩,⟨(R u7 Z339 7),Z1191,Z2377,Z3818⟩,⟨Z547,Z1534,(R u60 Z2652 60),(R Z4070 u42 42)⟩,⟨Z765,Z1814,Z2843,Z765⟩⟩,⟨⟨(R u1 Z41 1),(R u84 Z1021 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨(R u1 Z395 1),Z1222,Z2418,Z3932⟩,⟨Z596,Z1564,(R u37 Z2703 37),Z4109⟩,⟨Z790,(R u37 Z1885 37),Z2909,Z790⟩⟩,⟨⟨Z141,(R (R Z1098 u30 30) u150 150),(R Z2270 u124 124),Z3524⟩,⟨Z467,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2482,Z3967⟩,⟨Z653,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2772,(R Z4136 u42 42)⟩,⟨Z811,(R u37 Z1914 37),(R u57 Z3118 57),Z811⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1135 7),Z2344,Z3689⟩,⟨Z503,Z1426,Z2606,(R Z4015 u62 62)⟩,⟨(R u7 Z719 7),Z1749,Z2807,Z4157⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u26 Z873 26)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u84 Z952 84),Z2058,Z3323⟩,⟨(R u7 Z343 7),(R Z1203 u20 20),Z2386,Z3824⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1541,Z2659,Z4078⟩,⟨Z772,Z1831,Z2858,Z772⟩⟩,⟨⟨(R u65 Z64 65),(R Z1049 u5 5),(R (R Z2219 u105 105) u123 123),Z3390⟩,⟨(R u1 Z405 1),(R u84 Z1226 84),Z2427,Z3941⟩,⟨Z628,Z1569,(R u37 Z2716 37),(R Z4114 u42 42)⟩,⟨Z796,(R u101 Z1892 101),(R u57 Z2924 57),Z796⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1103,Z2276,Z3551⟩,⟨Z479,Z1355,(R u57 Z2490 57),Z3972⟩,⟨Z693,(R Z1654 u95 95),Z2784,Z4141⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),(R u122 Z3202 122),(R u1 Z823 1)⟩⟩,⟨⟨Z290,(R u7 Z1143 7),Z2361,Z3704⟩,⟨(R Z519 u3 3),(R (R Z1468 u30 30) u157 157),(R (R Z2618 u59 59) u179 179),Z4037⟩,⟨(R u7 Z725 7),Z1756,Z2815,(R Z4163 u62 62)⟩,⟨(R u26 Z884 26),Z2011,Z3293,(R u26 Z884 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1004 84),(R u57 Z2080 57),Z3328⟩,⟨(R u71 Z364 71),Z1210,Z2394,Z3868⟩,⟨Z574,Z1555,(R u84 Z2677 84),Z4092⟩,⟨Z776,(R (R Z1844 u44 44) u164 164),(R (R Z2881 u64 64) u184 184),Z776⟩⟩,⟨⟨(R u65 Z69 65),Z1064,Z2251,Z3427⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 (R u26 Z1242 26) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3954⟩,⟨Z635,Z1577,(R (R Z2748 u113 113) u125 125),Z4125⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z800⟩⟩,⟨⟨(R u84 Z181 84),Z1111,(R u37 Z2287 37),Z3644⟩,⟨(R Z490 u90 90),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,(R Z3978 u62 62)⟩,⟨Z703,Z1658,Z2793,Z4146⟩,⟨(R Z833 u145 145),(R u101 Z1938 101),Z3225,(R Z833 u145 145)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1149 7),Z2367,Z3746⟩,⟨Z525,(R (R Z1472 u30 30) u157 157),(R (R Z2642 u113 113) u123 123),Z4046⟩,⟨(R u71 Z740 71),Z1763,Z2830,(R u71 Z740 71)⟩,⟨(R u84 Z902 84),Z2028,Z3300,(R u84 Z902 84)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1017 84),Z2183,Z3372⟩,⟨Z386,Z1217,Z2409,(R Z3922 u42 42)⟩,⟨Z591,Z1559,(R u84 Z2686 84),(R Z4105 u42 42)⟩,⟨Z780,Z1866,Z2895,Z780⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1076,Z2260,Z3500⟩,⟨(R u26 Z452 26),(R u57 Z1250 57),Z2462,Z3961⟩,⟨(R Z646 u69 69),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2760,(R Z4132 u42 42)⟩,⟨Z804,(R u37 Z1908 37),(R u122 (R u121 Z2980 121) 122),Z804⟩⟩,⟨⟨(R u84 Z186 84),Z1127,(R u101 Z2317 101),Z3663⟩,⟨Z496,(R (R Z1391 u89 89) u123 123),(R (R Z2563 u58 58) u178 178),Z4002⟩,⟨(R u7 Z710 7),Z1724,Z2799,Z4152⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1171 71),Z2372,Z3754⟩,⟨Z538,(R (R Z1498 u89 89) u125 125),Z2647,Z4059⟩,⟨Z758,(R (R Z1788 u3 3) u33 33),Z2836,Z758⟩,⟨Z932,Z2035,Z3310,Z932⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z947 84),Z2055,Z3319⟩,⟨(R u7 Z340 7),Z1196,Z2382,Z3820⟩,⟨Z548,Z1535,Z2653,Z4073⟩,⟨Z768,Z1817,Z2850,Z768⟩⟩,⟨⟨(R u1 Z43 1),(R u84 Z1022 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨(R u1 Z396 1),Z1223,Z2420,(R Z3936 u62 62)⟩,⟨Z597,Z1565,(R u37 Z2710 37),Z4110⟩,⟨Z791,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2910,Z791⟩⟩,⟨⟨Z156,(R (R Z1100 u30 30) u150 150),(R Z2272 u124 124),Z3545⟩,⟨Z470,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2484,Z3968⟩,⟨(R (R Z673 u30 30) u142 142),Z1647,Z2780,(R (R Z4138 u42 42) u62 62)⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),(R u57 Z3123 57),(R u1 Z814 1)⟩⟩,⟨⟨Z285,(R u7 Z1137 7),(R (R Z2354 u42 42) u62 62),Z3690⟩,⟨Z509,(R u84 Z1428 84),Z2613,Z4016⟩,⟨(R u7 Z720 7),Z1751,Z2808,Z4158⟩,⟨(R u26 Z881 26),(R u101 (R u71 Z1997 71) 101),(R (R Z3262 u95 95) u123 123),(R u26 Z881 26)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z958,Z2059,Z3324⟩,⟨(R u7 Z344 7),(R Z1205 u20 20),Z2388,Z3825⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1542,(R u60 Z2661 60),Z4080⟩,⟨Z773,(R (R Z1839 u44 44) u164 164),Z2859,Z773⟩⟩,⟨⟨(R u65 Z65 65),Z1051,(R (R Z2220 u105 105) u123 123),Z3412⟩,⟨(R u65 Z415 65),(R u84 Z1227 84),Z2430,Z3944⟩,⟨Z629,Z1571,(R u101 Z2729 101),(R Z4115 u42 42)⟩,⟨Z797,(R u101 Z1898 101),(R u57 Z2925 57),Z797⟩⟩,⟨⟨Z178,Z1107,(R u37 Z2278 37),Z3610⟩,⟨Z481,Z1358,(R u57 Z2493 57),Z3974⟩,⟨Z699,(R Z1655 u95 95),Z2788,Z4142⟩,⟨(R u1 Z825 1),(R u101 Z1934 101),Z3204,(R u1 Z825 1)⟩⟩,⟨⟨Z293,(R u7 Z1145 7),Z2362,Z3742⟩,⟨Z520,(R (R Z1469 u30 30) u157 157),(R (R Z2619 u59 59) u179 179),Z4040⟩,⟨(R Z728 u143 143),Z1758,Z2817,Z4164⟩,⟨(R Z887 u20 20),Z2022,Z3294,(R Z887 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1011 84),(R (R Z2086 u33 33) u42 42),Z3351⟩,⟨(R u71 Z365 71),Z1212,Z2395,Z3898⟩,⟨Z579,Z1556,Z2679,Z4096⟩,⟨Z777,Z1852,(R (R Z2884 u64 64) u184 184),Z777⟩⟩,⟨⟨(R u65 Z70 65),(R Z1070 u69 69),Z2253,Z3445⟩,⟨Z440,(R u57 (R u26 Z1244 26) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3956⟩,⟨Z637,Z1579,Z2753,(R Z4128 u62 62)⟩,⟨Z801,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z801⟩⟩,⟨⟨Z182,Z1123,(R u37 Z2290 37),Z3645⟩,⟨(R Z491 u90 90),(R (R Z1388 u89 89) u95 95),Z2548,Z3979⟩,⟨Z704,(R u101 (R u65 Z1692 65) 101),Z2794,Z4148⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),Z3226,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1158 71),Z2368,Z3749⟩,⟨Z526,(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z2643 u113 113),(R Z4048 u62 62)⟩,⟨(R u71 Z742 71),Z1765,Z2832,(R u71 Z742 71)⟩,⟨(R u84 Z906 84),Z2029,Z3304,(R u84 Z906 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z1018 84),Z2185,Z3373⟩,⟨Z387,(R u84 Z1219 84),Z2411,Z3924⟩,⟨Z593,Z1560,(R u84 Z2689 84),Z4106⟩,⟨Z785,Z1867,Z2901,Z785⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1088,Z2262,Z3501⟩,⟨(R u26 Z454 26),(R u57 Z1251 57),Z2476,Z3963⟩,⟨(R Z647 u69 69),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2765,(R Z4133 u42 42)⟩,⟨Z806,(R u37 Z1910 37),(R (R u122 (R Z2998 u90 90) 122) u124 124),Z806⟩⟩,⟨⟨(R u84 Z187 84),Z1128,(R (R Z2325 u105 105) u125 125),Z3665⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),(R (R Z2565 u58 58) u178 178),(R Z4008 u42 42)⟩,⟨(R u7 Z713 7),Z1728,Z2800,Z4153⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z864⟩⟩,⟨⟨Z334,(R Z1177 u95 95),Z2373,Z3756⟩,⟨Z540,Z1528,Z2648,Z4061⟩,⟨Z761,(R (R Z1791 u3 3) u33 33),Z2837,Z761⟩,⟨Z935,Z2049,(R Z3311 u124 124),Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z948 84),Z2056,Z3321⟩,⟨(R u7 Z341 7),Z1197,Z2383,Z3821⟩,⟨Z551,Z1536,(R u60 Z2655 60),Z4075⟩,⟨Z770,Z1818,Z2855,Z770⟩⟩,⟨⟨(R u1 Z44 1),Z1023,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3386⟩,⟨(R u1 Z401 1),Z1224,Z2421,Z3938⟩,⟨Z598,Z1566,(R u37 Z2712 37),(R Z4112 u62 62)⟩,⟨Z794,(R u101 Z1890 101),Z2911,Z794⟩⟩,⟨⟨Z159,(R (R Z1101 u30 30) u150 150),(R Z2273 u124 124),Z3547⟩,⟨Z473,Z1341,Z2485,Z3970⟩,⟨Z680,Z1651,Z2781,(R Z4139 u42 42)⟩,⟨(R u1 Z817 1),(R Z1931 u166 166),(R u57 Z3124 57),(R u1 Z817 1)⟩⟩,⟨⟨Z287,(R u7 Z1139 7),Z2356,Z3701⟩,⟨Z512,(R u84 Z1437 84),(R (R Z2615 u59 59) u179 179),Z4034⟩,⟨(R u7 Z722 7),Z1753,Z2811,(R Z4160 u62 62)⟩,⟨(R u26 Z882 26),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u26 Z882 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z997 84),Z2061,Z3325⟩,⟨(R Z360 u136 136),Z1206,Z2389,Z3854⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1546,(R u60 Z2664 60),(R Z4086 u42 42)⟩,⟨Z774,(R (R Z1842 u44 44) u164 164),Z2869,Z774⟩⟩,⟨⟨(R u65 Z67 65),Z1054,(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨(R u65 Z418 65),Z1228,Z2432,Z3945⟩,⟨Z631,Z1572,(R u101 Z2736 101),Z4121⟩,⟨Z798,(R u101 Z1899 101),(R u57 Z2926 57),Z798⟩⟩,⟨⟨(R u84 Z179 84),Z1108,(R u37 Z2281 37),Z3613⟩,⟨Z484,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2497 57),Z3975⟩,⟨Z701,(R Z1656 u95 95),Z2790,Z4143⟩,⟨(R u1 Z827 1),(R u101 Z1936 101),(R Z3208 u125 125),(R u1 Z827 1)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1146 7),Z2365,Z3743⟩,⟨Z522,(R (R Z1470 u30 30) u157 157),Z2639,(R Z4041 u42 42)⟩,⟨(R u71 Z733 71),Z1759,Z2824,(R Z4167 u62 62)⟩,⟨(R u84 Z891 84),Z2025,Z3298,(R u84 Z891 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1014 84),(R Z2165 u105 105),Z3352⟩,⟨(R u71 Z368 71),(R u84 Z1213 84),Z2401,Z3906⟩,⟨Z581,Z1557,(R u84 Z2680 84),(R Z4100 u62 62)⟩,⟨Z778,Z1856,(R (R Z2885 u64 64) u184 184),Z778⟩⟩,⟨⟨(R u65 Z71 65),(R Z1072 u69 69),Z2254,Z3469⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1245 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3958 u62 62)⟩,⟨Z638,Z1606,Z2754,(R Z4129 u62 62)⟩,⟨Z802,(R u37 Z1906 37),(R u122 (R u121 Z2977 121) 122),Z802⟩⟩,⟨⟨(R u84 Z184 84),Z1124,(R u101 Z2304 101),Z3651⟩,⟨(R Z492 u90 90),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2560,Z4000⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),Z2795,Z4149⟩,⟨(R u65 Z843 65),(R u101 Z1940 101),Z3231,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1165 71),Z2369,Z3752⟩,⟨Z529,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R Z2644 u113 113) u123 123),Z4050⟩,⟨(R u71 Z746 71),Z1773,Z2833,(R u71 Z746 71)⟩,⟨(R Z915 u90 90),Z2031,Z3305,(R Z915 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1019 84),Z2188,Z3375⟩,⟨(R u1 Z389 1),(R u84 Z1220 84),Z2412,Z3926⟩,⟨Z594,Z1562,(R u84 Z2692 84),Z4107⟩,⟨Z787,Z1868,Z2906,Z787⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1089,Z2264,Z3505⟩,⟨(R u26 Z457 26),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2478,Z3964⟩,⟨(R Z651 u69 69),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2766,(R Z4134 u42 42)⟩,⟨Z808,(R u37 Z1911 37),(R u57 Z3116 57),Z808⟩⟩,⟨⟨Z189,Z1129,Z2329,Z3666⟩,⟨Z499,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R Z2567 u58 58) u178 178),Z4009⟩,⟨(R u7 Z714 7),(R (R Z1734 u33 33) u42 42),Z2804,Z4154⟩,⟨(R u26 Z869 26),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u26 Z869 26)⟩⟩,⟨⟨(R u7 Z336 7),Z1182,Z2374,Z3757⟩,⟨Z541,Z1529,(R u60 Z2649 60),(R Z4063 u62 62)⟩,⟨Z762,Z1799,Z2839,Z762⟩,⟨(R (R Z938 u3 3) u20 20),Z2051,(R Z3315 u124 124),(R (R Z938 u3 3) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z950 84),Z2057,Z3322⟩,⟨(R u7 Z342 7),Z1202,Z2385,Z3823⟩,⟨Z557,Z1540,(R u60 Z2658 60),(R Z4077 u62 62)⟩,⟨Z771,Z1819,Z2856,Z771⟩⟩,⟨⟨(R u1 Z45 1),(R Z1046 u5 5),(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨(R u1 Z402 1),(R u84 Z1225 84),Z2424,Z3939⟩,⟨(R Z621 u5 5),Z1568,(R u37 Z2714 37),Z4113⟩,⟨Z795,(R u101 Z1891 101),(R u57 Z2923 57),Z795⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1102 u30 30) u150 150),(R Z2275 u124 124),Z3550⟩,⟨Z477,Z1353,Z2487,(R Z3971 u42 42)⟩,⟨Z682,(R Z1653 u95 95),Z2783,Z4140⟩,⟨(R u1 Z821 1),(R u101 Z1932 101),(R u122 Z3195 122),(R u1 Z821 1)⟩⟩,⟨⟨Z289,(R u7 Z1141 7),Z2358,Z3703⟩,⟨(R Z515 u3 3),Z1447,(R (R Z2616 u59 59) u179 179),Z4035⟩,⟨(R u7 Z723 7),Z1754,Z2813,Z4161⟩,⟨Z883,(R u101 (R u71 Z2000 71) 101),Z3292,Z883⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1000 84),(R u57 Z2076 57),Z3327⟩,⟨(R u71 Z362 71),(R u84 Z1209 84),Z2392,Z3866⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1554,(R Z2670 u20 20),Z4088⟩,⟨Z775,(R (R Z1843 u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z775⟩⟩,⟨⟨(R u65 Z68 65),Z1058,Z2250,Z3425⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1239 26) 57),Z2435,(R Z3951 u42 42)⟩,⟨Z632,Z1574,(R u101 Z2742 101),Z4122⟩,⟨Z799,(R u101 Z1901 101),(R u57 Z2927 57),Z799⟩⟩,⟨⟨Z180,Z1109,(R u37 Z2284 37),Z3632⟩,⟨(R Z489 u90 90),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3976⟩,⟨Z702,(R Z1657 u95 95),Z2791,(R Z4145 u62 62)⟩,⟨(R u1 Z828 1),(R u101 Z1937 101),Z3211,(R u1 Z828 1)⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1148 7),Z2366,Z3745⟩,⟨Z523,(R (R Z1471 u30 30) u157 157),(R (R Z2641 u113 113) u123 123),Z4044⟩,⟨(R u71 Z736 71),Z1761,Z2829,(R u71 Z736 71)⟩,⟨(R u84 Z894 84),Z2026,Z3299,(R u84 Z894 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1016 84),Z2170,Z3353⟩,⟨(R u71 Z369 71),(R u84 Z1215 84),Z2408,Z3916⟩,⟨Z590,Z1558,(R u84 Z2683 84),Z4102⟩,⟨Z779,Z1865,Z2888,Z779⟩⟩,⟨⟨Z87,(R Z1075 u69 69),Z2258,Z3488⟩,⟨(R u26 Z446 26),(R u57 Z1248 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3959⟩,⟨Z644,Z1614,Z2757,Z4130⟩,⟨Z803,(R u37 Z1907 37),(R u122 (R u121 Z2978 121) 122),Z803⟩⟩,⟨⟨Z185,Z1126,(R u101 Z2311 101),Z3661⟩,⟨Z493,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R Z2562 u58 58) u178 178),Z4001⟩,⟨(R u7 Z707 7),Z1712,Z2796,(R Z4151 u62 62)⟩,⟨(R u65 Z849 65),Z1957,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1167 71),Z2371,Z3753⟩,⟨Z535,(R (R Z1497 u95 95) u125 125),(R (R Z2646 u113 113) u123 123),(R Z4056 u42 42)⟩,⟨(R u71 Z749 71),(R (R Z1787 u3 3) u33 33),Z2834,(R u71 Z749 71)⟩,⟨Z917,Z2034,Z3306,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1020 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3382⟩,⟨(R u1 Z392 1),(R u84 Z1221 84),Z2414,Z3928⟩,⟨Z595,Z1563,(R Z2694 u124 124),Z4108⟩,⟨Z788,Z1869,Z2907,Z788⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1097 u30 30) u150 150),Z2267,Z3519⟩,⟨(R Z462 u42 42),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2479,Z3965⟩,⟨Z652,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2769,(R Z4135 u42 42)⟩,⟨Z809,(R u37 Z1913 37),(R u57 Z3117 57),Z809⟩⟩,⟨⟨Z267,(R u7 Z1132 7),Z2333,Z3670⟩,⟨Z500,(R u84 Z1425 84),Z2594,Z4013⟩,⟨(R u7 Z716 7),(R (R Z1737 u33 33) u42 42),Z2806,(R Z4156 u62 62)⟩,⟨Z871,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3259 u95 95) u123 123) u125 125),Z871⟩⟩,⟨⟨(R u7 Z338 7),Z1184,Z2375,Z3794⟩,⟨Z546,Z1530,Z2650,Z4067⟩,⟨Z764,Z1813,Z2841,Z764⟩,⟨(R (R Z940 u3 3) u20 20),Z2053,Z3317,(R (R Z940 u3 3) u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2336887 ok2336887)
