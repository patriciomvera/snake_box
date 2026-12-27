import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2165092 : Store4 := (node (node (node (node (node (lf 155653) (lf 1450033) (lf 123709890863261) (lf 3359063)) (node (lf 11879456905) (lf 103916399665325) (lf 1958123) (lf 1105999)) (node (lf 121506572181645) (lf 98531217785703672605851654) (lf 8389615675) (lf 98967589650476)) (node (lf 3557138469) (lf 5704933395) (lf 3227927) (lf 14227767363))) (node (node (lf 1122439) (lf 132504104607919) (lf 105785658228184424664121374) (lf 3514795)) (node (lf 29139004497941) (lf 1564735) (lf 8389500973) (lf 92369177608216)) (node (lf 12819112095) (lf 1794253) (lf 139104060407996) (lf 12080144436)) (node (lf 10920688686960707141640) (lf 122060220711062) (lf 3359011) (lf 14228774996))) (node (node (lf 24740957888517) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3252619)) (node (lf 10256777031044682629126) (lf 105015911309487) (lf 110620845065368920025317422) (lf 92369446043676)) (node (lf 53330676293661) (lf 14027432077) (lf 3187075) (lf 1695926)) (node (lf 129205167022243) (lf 6376087579) (lf 3473717) (lf 139652204838996))) (node (node (lf 1433745) (lf 1384601) (lf 843817) (lf 10200743943)) (node (lf 10404369013426501148690) (lf 175926222913568) (lf 1085498367919390896) (lf 94569274638376)) (node (lf 11476967587) (lf 62128917192781) (lf 3227913) (lf 126456320278586)) (node (lf 1433647) (lf 68725987057741) (lf 3547567) (lf 1433647)))) (node (node (node (lf 872488965) (lf 62126769446959) (lf 139103053717661) (lf 3359067)) (node (lf 7674638256168252833928) (lf 139100906021037) (lf 7584194667) (lf 14362001415)) (node (lf 8117414157133615939724) (lf 1035945575865442438) (lf 8255266875) (lf 109962706092076)) (node (lf 98967590600869) (lf 1531274456545771540) (lf 3408153) (lf 16107044931))) (node (node (lf 1122313) (lf 132503030833297) (lf 140202833862815) (lf 3359079)) (node (lf 46732801155093) (lf 69823350956079) (lf 139104127639725) (lf 102264782405656)) (node (lf 12819095703) (lf 1679437) (lf 69826975096895) (lf 116560312827956)) (node (lf 1400875) (lf 1761481) (lf 3457321) (lf 15436734566))) (node (node (lf 9887797121271134789636) (lf 12819292327) (lf 1892515) (lf 3375485)) (node (lf 18143619768329) (lf 140200551866527) (lf 132507192058031) (lf 102265050841116)) (node (lf 53330676293649) (lf 15906611405) (lf 3285391) (lf 15436529766)) (node (lf 26941055131661) (lf 14967070875) (lf 3440955) (lf 138552827412566))) (node (node (lf 1187857) (lf 11585104751532957909034) (lf 925769) (lf 11275395112)) (node (lf 119857371906203) (lf 565315) (lf 974931) (lf 105564391079976)) (node (lf 1400995) (lf 101553310987325458780586000) (lf 3244301) (lf 12885450816)) (node (lf 7449485359) (lf 51132995575837) (lf 3195211) (lf 7449485359)))) (node (node (node (lf 4630618117) (lf 62126769446957) (lf 53332690034775) (lf 3244383)) (node (lf 1812127763) (lf 106115557073053) (lf 7315742765) (lf 15435874311)) (node (lf 2214846487) (lf 44535120453641) (lf 1711436586065690716) (lf 123156845821996)) (node (lf 127005338443943) (lf 14832803989) (lf 3195163) (lf 116561655005256))) (node (node (lf 22541666230281) (lf 7084346957107568115856) (lf 8265145767599913156766) (lf 3441003)) (node (lf 99516339658901) (lf 11732696719070832476190) (lf 139104127393965) (lf 10201194520)) (node (lf 18144022470681) (lf 5436448781) (lf 14093884496544365527102) (lf 131953475846196)) (node (lf 58827831861283) (lf 1745049) (lf 3391789) (lf 16913129596))) (node (node (lf 112161729937549) (lf 1499305) (lf 7315431461) (lf 3506557)) (node (lf 1261021641035644936) (lf 9371810785588751483038) (lf 140203773452463) (lf 10469629980)) (node (lf 106113677893777) (lf 647239) (lf 3350935) (lf 105565599039546)) (node (lf 11068532857727317475340) (lf 68725987057755) (lf 3326271) (lf 138553498501216))) (node (node (lf 3288473609) (lf 105015911211163) (lf 1925227) (lf 1490951)) (node (lf 10478164982626875818004) (lf 5704851525) (lf 679987) (lf 13892911144)) (node (lf 29140078338083) (lf 123709085556881) (lf 3244303) (lf 116561118134336)) (node (lf 7449600047) (lf 139103322218715) (lf 3178833) (lf 7449600047)))) (node (node (node (lf 73735) (lf 91882494582086001678942224) (lf 69825498701855) (lf 3375457)) (node (lf 46730922074131) (lf 139100905971885) (lf 68727060930637) (lf 16912539772)) (node (lf 6375596059) (lf 5436416009) (lf 208915598770268) (lf 139649520484396)) (node (lf 26940786663433) (lf 12618104422856248672278) (lf 3391773) (lf 131954818023496))) (node (node (lf 110511187435657) (lf 1482805) (lf 1585320401457348688) (lf 3309935)) (node (lf 1237015) (lf 140200686117051) (lf 69826572574827) (lf 126454038577176)) (node (lf 53330676293663) (lf 7315628109) (lf 17114710206) (lf 12886392896)) (node (lf 102815948431523) (lf 1008923978503880856) (lf 3178801) (lf 123159530176596))) (node (node (lf 647215) (lf 1482921) (lf 16040911015) (lf 3408255)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 132507192107217) (lf 123155772080156)) (node (lf 8265006124671490523280) (lf 1695943) (lf 3514795) (lf 13893058618)) (node (lf 8707709976289488486564) (lf 68725718605853) (lf 3440961) (lf 139653412798566))) (node (node (lf 5436219409) (lf 103366643761306) (lf 13355992209000642732074) (lf 12885426183)) (node (lf 86322065875085) (lf 14228717765) (lf 7986798679) (lf 126455112319016)) (node (lf 3020234789) (lf 8265082710607389065360) (lf 3457297) (lf 131954281152576)) (node (lf 16040452267) (lf 139103053766813) (lf 3391829) (lf 16040452267))))) (node (node (node (node (lf 9518817198302440767492) (lf 26941189365801) (lf 139103322218653) (lf 3408215)) (node (lf 11879587985) (lf 103916399665309) (lf 16040943787) (lf 1695879)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 8523833451) (lf 12215222316)) (node (lf 3557072901) (lf 6107619411) (lf 3277079) (lf 14362001475))) (node (node (lf 1237127) (lf 97318390276241) (lf 105785658223678075989245982) (lf 3539297)) (node (lf 46731190542357) (lf 35738356244527) (lf 68726792233005) (lf 94568200896536)) (node (lf 10671579287) (lf 1925325) (lf 139104060407996) (lf 109963242962996)) (node (lf 11879653543) (lf 1761493) (lf 3457315) (lf 14362001487))) (node (node (lf 42334217805837) (lf 1387137825643986964) (lf 15101321437) (lf 3449251)) (node (lf 963857191877664902) (lf 105015911309471) (lf 140203907735787) (lf 94568469331996)) (node (lf 35736342700049) (lf 14832738501) (lf 3195139) (lf 14228570196)) (node (lf 1053937981860438178) (lf 104576584825608357357961242) (lf 3506485) (lf 123159664394326))) (node (node (lf 1302663) (lf 864791196094234776) (lf 7584145481) (lf 10201653272)) (node (lf 102815008792731) (lf 12953575601) (lf 132507124760752) (lf 98967321215016)) (node (lf 1351843) (lf 62128917192777) (lf 3326217) (lf 131953878499386)) (node (lf 3288719403) (lf 53332555702301) (lf 3211591) (lf 3288719403)))) (node (node (node (lf 2483101701) (lf 35737416605737) (lf 139103053652125) (lf 3277149)) (node (lf 1543675923) (lf 139100906021021) (lf 68727060930667) (lf 14362402902)) (node (lf 8117414157133615890572) (lf 1646665) (lf 8255135803) (lf 13892943916)) (node (lf 1368103) (lf 1531270608053633044) (lf 3424537) (lf 16912449603))) (node (node (lf 13745036271621) (lf 132504104607913) (lf 140202699612375) (lf 3408231)) (node (lf 29139004465157) (lf 69823350956063) (lf 139104396091597) (lf 105563317338136)) (node (lf 14966579351) (lf 5436448837) (lf 14093884496544902529118) (lf 117659824472116)) (node (lf 32438747504683) (lf 1761433) (lf 3244331) (lf 16107044943))) (node (node (lf 95118293082253) (lf 104465886920854) (lf 1925283) (lf 3391869)) (node (lf 10330320810210796666888) (lf 140200551833775) (lf 140203907735727) (lf 105563585773596)) (node (lf 106113677910173) (lf 15906480269) (lf 3293443) (lf 16107618416)) (node (lf 11068262641749675245580) (lf 122060556427418) (lf 3244351) (lf 139652339056726))) (node (node (lf 1140957193) (lf 11585104751532957909018) (lf 925737) (lf 11543830572)) (node (lf 119859250970779) (lf 581699) (lf 974899) (lf 11274838056)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 3326221) (lf 109964048269376)) (node (lf 4228243499) (lf 68725718556701) (lf 3244363) (lf 4228243499)))) (node (node (node (lf 4630683653) (lf 35737416572945) (lf 69825498701915) (lf 3277151)) (node (lf 82814444134824463330082835) (lf 139101174472877) (lf 68726792478765) (lf 16107044871)) (node (lf 4228128799) (lf 5436416069) (lf 208915598884972) (lf 126455380754476)) (node (lf 6715398561535624495238) (lf 1761367) (lf 3244315) (lf 117661166649416))) (node (node (lf 40133852274697) (lf 3959857203) (lf 9371950412022486253726) (lf 3539307)) (node (lf 117110136348821) (lf 106115691405495) (lf 1080994218401956012) (lf 116558433779736)) (node (lf 35736342749213) (lf 6241755205) (lf 14093884494345342271550) (lf 138550545711156)) (node (lf 10994736874783114616866) (lf 1843401) (lf 3440941) (lf 17046683727))) (node (node (lf 253969) (lf 1499289) (lf 195720318058532) (lf 3539325)) (node (lf 1261025489527685128) (lf 9371806279240076607646) (lf 8855513644349823500462) (lf 13892812828)) (node (lf 123705863938193) (lf 778319) (lf 3416479) (lf 12482797626)) (node (lf 11068532859376786243596) (lf 53332555816989) (lf 3350935) (lf 139653010145376))) (node (node (lf 5435957257) (lf 104466222637226) (lf 7449976939) (lf 1491079)) (node (lf 10478164982626875768844) (lf 46734143692805) (lf 1666398940255895602) (lf 116559507521576)) (node (lf 3557072931) (lf 132505178579089) (lf 3260687) (lf 117660629778496)) (node (lf 12819243183) (lf 123709890977949) (lf 3211601) (lf 12819243183)))) (node (node (node (lf 188423) (lf 97318524526761) (lf 69825364451415) (lf 3408225)) (node (lf 29139004465171) (lf 139100905971869) (lf 68727060930605) (lf 17046683655)) (node (lf 4228112407) (lf 14027399367) (lf 16980476124) (lf 12215287860)) (node (lf 3288670247) (lf 12618104419007622332438) (lf 3440925) (lf 138551887888456))) (node (node (lf 110512261177481) (lf 1387137825643986964) (lf 12986944728738600452128) (lf 3457393)) (node (lf 17044108140563) (lf 140200686117047) (lf 69826572574823) (lf 131951596797976)) (node (lf 35736342732825) (lf 7315496973) (lf 17114579134) (lf 1491011)) (node (lf 129205167038635) (lf 1794139) (lf 3375413) (lf 126458065109076))) (node (node (lf 9961593105864873607174) (lf 1482905) (lf 130857387475110) (lf 3441023)) (node (lf 32437539397651) (lf 175926223028272) (lf 132507192107185) (lf 131951865233436)) (node (lf 1335331) (lf 1827023) (lf 3547567) (lf 116560715481146)) (node (lf 8707709976289488486540) (lf 53332555767885) (lf 3473729) (lf 138554572243056))) (node (node (lf 82209907429036952849055752) (lf 104466155389082) (lf 16040960235) (lf 12886007872)) (node (lf 121506572230805) (lf 14228750533) (lf 8523849851) (lf 131952670539816)) (node (lf 29139809902597) (lf 8855378520966094717072) (lf 3358995) (lf 138551351017536)) (node (lf 12819226791) (lf 139103322218709) (lf 3424597) (lf 12819226791))))) (node (node (node (node (lf 1335431) (lf 35737416622125) (lf 139103053717709) (lf 3424599)) (node (lf 14027071633) (lf 139100906021045) (lf 1925291) (lf 14227767303)) (node (lf 8117288054694580748428) (lf 963883583378350214) (lf 8523833435) (lf 102266124582956)) (node (lf 95119098552483) (lf 1744981) (lf 3293463) (lf 15033172035))) (node (node (lf 1368199) (lf 132503030833321) (lf 140202833862875) (lf 3424613)) (node (lf 29138736029701) (lf 35738356244511) (lf 139104396091627) (lf 98966247473176)) (node (lf 12819095707) (lf 1925339) (lf 139104060407996) (lf 12080242740)) (node (lf 11342766217) (lf 15101255881) (lf 3309863) (lf 15033172047))) (node (node (lf 9887797112474236461060) (lf 169328347742228) (lf 1013431976714698912) (lf 3187075)) (node (lf 1253401) (lf 140200551866551) (lf 132507192090799) (lf 98966515908636)) (node (lf 53328528744465) (lf 15906480325) (lf 3227907) (lf 14362787926)) (node (lf 1053944579064422562) (lf 14967087323) (lf 3522869) (lf 126458199326806))) (node (node (lf 1433735) (lf 1531963) (lf 7584145449) (lf 10469212167)) (node (lf 120407194837147) (lf 12953575585) (lf 132506990543024) (lf 12215189544)) (node (lf 11476983971) (lf 53331750363153) (lf 3178765) (lf 138550948364346)) (node (lf 3288719399) (lf 68725987057693) (lf 3227975) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 26941055115281) (lf 8265136760400524181660) (lf 3342685)) (node (lf 1812111379) (lf 106115557138605) (lf 62129722712109) (lf 15033171975)) (node (lf 1302559) (lf 44535120453701) (lf 2072701) (lf 116559775957036)) (node (lf 56627600613411) (lf 12544200348022960848916) (lf 3490073) (lf 17046683715))) (node (node (lf 22541666164741) (lf 132503030800529) (lf 140202699612319) (lf 3359083)) (node (lf 46732801187861) (lf 69823216705583) (lf 139104396091565) (lf 10201096216)) (node (lf 14966841503) (lf 6241787981) (lf 14093884496544902529086) (lf 123157382692916)) (node (lf 32438613270563) (lf 1843413) (lf 3309867) (lf 16107823216))) (node (node (lf 112710479126669) (lf 1499317) (lf 892997) (lf 3416479)) (node (lf 10330320810210796666888) (lf 140200551833759) (lf 140203773485287) (lf 10469531676)) (node (lf 123705863954589) (lf 8707854109071898083468) (lf 3318163) (lf 16912924796)) (node (lf 11068532859376786292772) (lf 1810525) (lf 3277119) (lf 126458870415456))) (node (node (lf 5435957261) (lf 11585104749883086422042) (lf 598057) (lf 12080021511)) (node (lf 1286173) (lf 680003) (lf 1007699) (lf 109962437656616)) (node (lf 24741763391523) (lf 132505178579145) (lf 3162383) (lf 12885549120)) (node (lf 7449468971) (lf 68725718491165) (lf 3260747) (lf 7449468971)))) (node (node (node (lf 4630814725) (lf 62126769446953) (lf 69825498701911) (lf 3318163)) (node (lf 1220629) (lf 139101174472861) (lf 8389533805) (lf 16107233392)) (node (lf 2080595991) (lf 44535120437257) (lf 208915598884956) (lf 131952938975276)) (node (lf 8486285992611741450374) (lf 12618104422856248672326) (lf 3277083) (lf 123158724870216))) (node (node (lf 40134926082057) (lf 3557187619) (lf 1843297) (lf 3211631)) (node (lf 116558702772373) (lf 106115691405487) (lf 1135037413930401964) (lf 117657945423896)) (node (lf 35736342749209) (lf 7315497029) (lf 140203773386943) (lf 139650057355316)) (node (lf 10994736881380318601250) (lf 1843353) (lf 3457325) (lf 17047347326))) (node (node (lf 385041) (lf 12953493673) (lf 1892455) (lf 3359103)) (node (lf 1261025489527668744) (lf 1581121) (lf 1974385) (lf 116558702215196)) (node (lf 123708011454621) (lf 909391) (lf 3449251) (lf 109963645616186)) (node (lf 103915728511147) (lf 68725718605909) (lf 3375425) (lf 131956831289446))) (node (node (lf 3288604689) (lf 104466222637210) (lf 7315742763) (lf 12482723847)) (node (lf 88521223397525) (lf 5704884293) (lf 8523800679) (lf 117659019165736)) (node (lf 29140078370853) (lf 132505178546321) (lf 3293455) (lf 123158187999296)) (node (lf 11745452199) (lf 139103053766869) (lf 3260753) (lf 11745452199)))) (node (node (node (lf 319495) (lf 132503030849709) (lf 69825364418591) (lf 3440993)) (node (lf 46732801122323) (lf 139100905906333) (lf 62129722466349) (lf 17046757502)) (node (lf 6375596055) (lf 936859236700815496) (lf 16980476092) (lf 102266661453876)) (node (lf 26940786647049) (lf 12618104422856248573974) (lf 3490077) (lf 139651399532616))) (node (node (lf 1155085) (lf 169328347856932) (lf 1585320401457348640) (lf 3482023)) (node (lf 47830433718291) (lf 140200686117039) (lf 69826572574767) (lf 138548666662936)) (node (lf 53328528777241) (lf 14832771277) (lf 140203706269886) (lf 13423263816)) (node (lf 102816082649251) (lf 6376104027) (lf 3391797) (lf 131955623329876))) (node (node (lf 1187975) (lf 1581225) (lf 925799) (lf 3506559)) (node (lf 50031738724379) (lf 175926223028256) (lf 132507124990160) (lf 138548935098396)) (node (lf 2885984291) (lf 1958095) (lf 3178761) (lf 117660227125306)) (node (lf 8707709974640019669132) (lf 68725987057749) (lf 3506497) (lf 139654083887216))) (node (node (lf 11879456909) (lf 106115557187741) (lf 1941739) (lf 1105987)) (node (lf 121506840682645) (lf 1630279) (lf 8389615723) (lf 138549740404776)) (node (lf 3557105701) (lf 5839167571) (lf 3490067) (lf 139650862661696)) (node (lf 16040452263) (lf 123709890928797) (lf 3490133) (lf 16040452263))))) (node (node (node (node (lf 1327238) (lf 35737416622121) (lf 121510330736797) (lf 3539287)) (node (lf 14027202705) (lf 103916399599773) (lf 1941613) (lf 14228185172)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 8523833403) (lf 105564659515436)) (node (lf 99517413499043) (lf 1531274456545771588) (lf 3375385) (lf 15435874371))) (node (node (lf 1630343) (lf 132504104607917) (lf 140202833862871) (lf 3457381)) (node (lf 46730922074117) (lf 69823350956091) (lf 132507057873069) (lf 12215058456)) (node (lf 14966579355) (lf 128657491869900) (lf 2089087) (lf 13893009460)) (node (lf 11879653513) (lf 1843415) (lf 3424553) (lf 15435874383))) (node (node (lf 9887797121270329483268) (lf 103366241058964) (lf 1925351) (lf 3219847)) (node (lf 18143619768341) (lf 140200551866543) (lf 140203907735783) (lf 12215091228)) (node (lf 53330676293657) (lf 13758931085) (lf 3252619) (lf 15033876576)) (node (lf 1417261) (lf 14832853147) (lf 3359035) (lf 131955757547606))) (node (node (lf 927837191354318982) (lf 34638576050203) (lf 6912811049) (lf 11274616839)) (node (lf 120409073885339) (lf 869299194305052832) (lf 1007735) (lf 102265856147496)) (node (lf 1368227) (lf 62128917192721) (lf 3195149) (lf 139650460008506)) (node (lf 4228259887) (lf 68725718556749) (lf 3162443) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 35737416605713) (lf 1826911) (lf 3211615)) (node (lf 3422724115) (lf 139101174472885) (lf 8389501035) (lf 15033491552)) (node (lf 2214846491) (lf 40136939708425) (lf 68727732019293) (lf 117659287601196)) (node (lf 10847144907794660253702) (lf 1531274456545656852) (lf 3522841) (lf 13422420040))) (node (node (lf 40133852209157) (lf 132504104607889) (lf 140202699579551) (lf 3391851)) (node (lf 46732801122309) (lf 69823216705567) (lf 132507057627309) (lf 109961363914776)) (node (lf 1318945) (lf 7315529805) (lf 14093884496544902398014) (lf 126455917625396)) (node (lf 58827831877675) (lf 1745097) (lf 3375405) (lf 16912449615))) (node (node (lf 112711552966797) (lf 1581239) (lf 565285) (lf 3441021)) (node (lf 1261025489527685140) (lf 7084410014100092207262) (lf 140203773485231) (lf 109961632350236)) (node (lf 106113677893785) (lf 663631) (lf 3326211) (lf 17047142526)) (node (lf 11068532859376786292748) (lf 53332555817045) (lf 3309887) (lf 131956428636256))) (node (node (lf 2214731785) (lf 105016045559963) (lf 7583899689) (lf 12080701492)) (node (lf 10477894764999764770828) (lf 1613893) (lf 1007667) (lf 11274936360)) (node (lf 29139809902627) (lf 132506252353741) (lf 3211535) (lf 13893107776)) (node (lf 4228243495) (lf 105181121531399715726917660) (lf 3342667) (lf 4228243495)))) (node (node (node (lf 1105927) (lf 62126769446929) (lf 53332690001951) (lf 3342687)) (node (lf 29138736029715) (lf 103915996946589) (lf 7584194637) (lf 16912449543)) (node (lf 4228112411) (lf 4899512329) (lf 1711436586065690716) (lf 138550008840236)) (node (lf 1384489) (lf 12617996332616565440534) (lf 3326235) (lf 126457259802696))) (node (node (lf 79791760605864921497911300) (lf 3557187603) (lf 53332690051153) (lf 3285391)) (node (lf 116560313385109) (lf 106115691405471) (lf 1957999) (lf 123155503644696)) (node (lf 53328528793625) (lf 5167947789) (lf 17114710238) (lf 12483739706)) (node (lf 102816082665643) (lf 1646745) (lf 3522861) (lf 117661971955796))) (node (node (lf 385055) (lf 1581237) (lf 13208400242012120989734) (lf 3383707)) (node (lf 1269787) (lf 35738356162593) (lf 13577312605488510795824) (lf 117658213859356)) (node (lf 8265006124671624773784) (lf 1712335) (lf 3482023) (lf 12482895930)) (node (lf 6936768500368374268044) (lf 51133398294557) (lf 3408193) (lf 138553901154406))) (node (node (lf 5436088337) (lf 855787295844155546) (lf 7449960491) (lf 12483354682)) (node (lf 121506840682651) (lf 5704818693) (lf 8523800663) (lf 123156577386536)) (node (lf 24741763391493) (lf 132506252353681) (lf 3326223) (lf 126456722931776)) (node (lf 12819226795) (lf 121510733455517) (lf 3342673) (lf 12819226795)))) (node (node (node (lf 581639) (lf 132503030849705) (lf 105784551419033653416149022) (lf 3490145)) (node (lf 15944596496389) (lf 7084401006900703232156) (lf 8389501005) (lf 85772107743256)) (node (lf 6375858207) (lf 12175328519692063703106) (lf 16980345020) (lf 105565196386356)) (node (lf 3288670217) (lf 14967038151) (lf 3522845) (lf 14227767375))) (node (node (lf 24740957921293) (lf 169328347856916) (lf 1585320401457250336) (lf 3359091)) (node (lf 47830836387863) (lf 140200686117023) (lf 69826438324271) (lf 139648178307096)) (node (lf 35736342732817) (lf 15906513101) (lf 3162371) (lf 1491023)) (node (lf 129205167055019) (lf 6241869851) (lf 3424565) (lf 138552693194836))) (node (node (lf 1302673) (lf 1581209) (lf 843849) (lf 3539327)) (node (lf 10404368998033204142098) (lf 1441187619047604256) (lf 132507124990128) (lf 139648446742556)) (node (lf 10699336765825203077155) (lf 1712209) (lf 3211529) (lf 123157785346106)) (node (lf 8707709976289488437388) (lf 53332555767837) (lf 3522881) (lf 139654889193596))) (node (node (lf 14026940557) (lf 139101174472891) (lf 15906726059) (lf 13422362631)) (node (lf 121506840682637) (lf 56630687899719) (lf 8389615707) (lf 139649252048936)) (node (lf 29140078338053) (lf 6107603027) (lf 3211543) (lf 13422362691)) (node (lf 16040583343) (lf 139103322218701) (lf 3539285) (lf 16040583343))))))
set_option maxRecDepth 524288 in
private def p2165092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134e2b8805a8007152c00144c1876e220a219c3b3101d0c7e1aa831e831f00642bb401d803a063a1b5c34f06d5108e1aa84c088430d4c211441f86a6107a1bdc353084100de00c80368603007c1804369869e0da2060c01b01810d5e1ab837a86f30d5c1bc40c38046030a0cac02503290d761ae84d2832700940c9435b86b610ca218c35b086122d60fc88f881f703ec45f45738ae6016a2bfc003116a15fa495c3dd0a2924a611b823502f6151a493c0a91021150e2a180028c87121c0ec45bf8b7e121c321864f0a252496119850104d608f42dd85c78cae171a491c4250a750876114821d00cd248606f826c8c6b20442f4c5bb09e7195c2794593815e037c2a2c0030a8a164a18fc31f098217a43238634923f0f1429d48db91b608fa48ec023004a092a47dc8a90a291d663ac88fa82b305642df491b898614e248cc17d0d4106de14381b6922f11ec29c441d888e1d2220dc41d0836212a186c439061a0e52169c06100be0b4a266c4cd0a71245627d85148ae718dc2b94913844e0a44173415982b221ba488c3c704e9243e3af8767082a1d72486c4c709c517f62df85c30c86188432785fd089b0e241c784ed089a145a485c287037706ec139490986fa0e22483c0b90731241613e86c692070094013845a85730ae413e827505ce038c110490185960b3403348678bfa219c28c48ff8a2a13b41c348fd86fa0e6a47dc67700cd23e624181c2830b06140dc81d691ef193c28848f589f614ba29fc6450a7e000a2b0c6410ac123ce11f88f190460e22477c5df05b923b628088eb87ca14522f7c5ef063d23a6054858c91cf11ec27148e58316092a471c0d3100a0b822c6c0d50b1a18842e1823e834b069412548e187ba0e2246fc4ed0711237612088db89e20e22454c8a90711236609e844091af219c2c6458f892a144a2c5c6430b15156e2ad858e8adf15bc02d423b846605f411d85a9905203522abc5570b51169e32185a691ab028c466483986c611022f5c5eb063d209e41c88ce8bf3209c2fc48d3828e033a468c2f110c5233e178838e919b04f4465c03501a917b6054838a8a930c7c2a485ec919318842c648c785b22016402858a918b08cc40f483589de13ac41a48c3828e210428948c181520912300c6570c0122fe1e380e8917b016c15885730c6e173245dc4c3094a137232ac6550cae16ea10fc21f00cd22e62248006844308bc1108066916f0dd403345e789560c9a2a0c5410bce0c7a45ac6470a8522ce27d8512916308cc12188150a250566321864e82af055c02f8158915f0df41cc4533815208fc278838a8a6314cc2738530915b141c13448ab89d613bc29748a98c9e17ee32185fa914f06e413942c389de14520dbc1b700ce0b0607182c304e906de0db82c08b6b155c2da84a103a522962f4831e91470a0413a42c1858209ca450c1d30b3b121c28d45598ab2167244fc23304850b2616382c900cd2276213853a9137038c13c4899837209e215bc1bd04e50ad615a82b6912f1054297421b8436019a44ac40911270a2c28f48918806147a447c29b0a3d22361a182fa91170a5428f4889895612942128326910f0af415f8066910b208c1c5488387520e2c1be86b491030a2c13a487f88960c9a42fc4ad10bd21f60c382468b3319342cc487b90a60912292c4ad0a4921e611284ad09c90d0e1a283430a3521de2638538906f12b428d45bd848a154e2de8553106d21d627d88738942144a438c3eb10df140428a486d89da1452435c61b087d0aee15d853890d30bec18e42b7856e019a433c6210ca1167e2ad859e90cb18f42da458588ba1f3a2a6c54d0b09218e1be838a90c312b428e485f8526147242ec57f0b23191c2c845b18c9a16c242cc8590b7d216e34a800690b3190c2d94839888220e42fc48578cde001a42ac2d90476214e3f585d68cd719ac003480d901a1662428c6870f42019a312c67b000d0a3e147851e8aab15543128452909f109c29b4835906a0b6a426c8310c31049e09380e89097016c18f856f0c8e17a2424c5df05c1211e204851e908b0a84421c40f0a75210640482e0907f10f441ec5dd0c3f188430f483b887a192e32588398c9a186a41bc5d705c120d6296882d905a1952419c3df028210f2418c6570ca920be07383ca8cb704ec17046058cb6190c302482d8cae17522e2c55b0b8920ae26c8444905316f4413c64d0b11209624385129047204c2e1463f87d61452279c63f09e515de02d80370ada19142ae455180b615442bb482187ca10f240fc175047920760c0823c903708cc0be823c90330eac3c94817828e0b7240ac7f10c9d204e2ac85fc902308cc11f480f874e0e241be8792838b077c0ed81610389203632685d69017051c16e85151013175c403c64d0c950dde1bb84448c53195c31448058c861762401c00300b6150c323856e8a8f000c2a2c5470a8920062e086278c7a189a3ffc23304791ff62ff82d90bbf156c2ef47fb85760b1414f47f98bae1fde32685f88feb017c03082ce8fe7000c18f85450c8217aa1fdc3fb0a351fc62aa85be8fdf140428947ed86ee08b4271454f800615442a747eb8c9a16f23f4c05b043215b432285b884e30a1c13881da8fcf054c0a680668fcb132c29c47e382c2001a208c3f908160c9a1f1c36107c611021e9c3d3082210f23f0c21105b5) (ReplayFast.packedGroup 6 0xd541a9852a932b0bb4279498d8a0e0ab425e852c926f0e0427941998082066437e49358de20c9a0ccc1990dc92226054897a83331b9c0cc8837849a1b8a413c4690dd915c622e86f883331bcc350824f0dd2066437d86f30d4202a42b886ed1022170c40988270d421bcc05488110fd6175c3788435028e0ee44bd82dd0dfe0a8428d853b094a12ac21583268ae302a440887eb0bae170c40988c904661bbc18583a907661bd437b837d028e234c1c5897d11d20b7405f800d00e20a8c0c741998152093c37488110b86204c0cc86ed0ae21bdc2cec59d0dd9066612781990dd1209e37b859d874e234437a4571815220443f585d70b86187c0a3836312f60b7421f88450dfd066605488110b86204c1d483b30dea1bdc1be814712b625f4360851f04220a74370404180821d343df86bd0eca066412687328adb25c441682dc8333093c3bd8945015220442e188131192170411987af0f161a5c1d483b30f921f441be8147041a234c0a2838912fa035405f80bd07b6081c0168199033a15bc2a185a1036215c2147c363104d08361bf83cf0711066e177834c808301043a1824d0336093c3b8419b8eb61ca411986b308d61ef40cd817d0407214c11e419b8f4220dc386820b101e0b8415082a7028e1f043dc851b111214ea05dc215028e0b84021c5d70fd6206a020c935051e24dc4c680a9132205d446085c31026066c127873b0ce21cfc39b851f08da0a544c786c70406146c2438041033e0ecc11d813d0e8d01060ba88c10b8221942e1820d03a6073402180410175080e1bf856c833705d446085c110ca170c40988c9015219e43b4876d0ea211b44c783b307521dd43b9814506fa256c2f6838905ee0bd41e7859d1326080c0a2823302ea067c0cd823b01a204dc05e84d30a8e06b42b8499383a6073402281af0a8215922b6c3d7071102ee0548233035a06ac0d785eb0bde151c2a8838101b602ec2b649918e0e093c381498f8ed6093c39e476f8ede0c9a4c6c51f053a0a4c3a886cb046624bc2e1881308da1dac1d983a90eea26443b9493788d624da4c0c8c11052232a4bdc811054e25ea49bc981041624dc382823308da1c241d98711028e067c4744937931e263449b80a91022170c46488131196146c256879907660ea43e787c713230df44ad498f8276263628d89890a3d26060548985028e04d40a1813b13021d7c1d9898388da1d524c0c0a91022170c2e087eb102621942eb82db0546147c28d8487131205f44c183b307521a343d287110f8615bc0e9837d1301260e243898b074e11b44c1498b88da1e524c4c29d095a1b6a4c3c01b003203424c2c17d0b79260e33f87930f1e1c242b7837d02ea074c4c0c56712ff17b40088337008925f62a9881092f7214c16e4977853a148a4bac1750b791c9e15482ab09a50a3e49a846b051e1c7438d897511aa1cac39887270e4a1c8433788370e02082c0bc868706160ecc396814705c217542eb85dd106216c430f89710e6a146c24384a5095607344b781af077625dc263897988c21cba4bbc5370a72103c480843d087e01a41ed836b0a8217c246ac3a90d0f11b4391428f851e24d41268686919f235405183df0b121fdc4674975849e1c7a147c24d051e1c6a4b9c24d0e39259e1d9896692e3141c153889692df1c9c193496d817203424b5c3a90e4525a61d4896788de1c8a4b2c14702761b62343c51f05320a6c38186870d8d258e3a0832692c311843ea495f86fa234c1cc895d8c02161a4adc0a307be0e224acc0350ed5255e44b8744926b1aa4353894f08d61aec4ab89390466256441b893492b30a8415388770d7d181629586050729255e12786aa92ab0ea44a9c46d0d5d25461e783db0bdd253e353824d0d49253625e84d2929705e4351489789ee225a4a4c4d30b460c024a3c42f0a752516236879a8a4b0a4c29249438826106442541458062051406a494188c21eea49fc539098e24f623087cc841b083401f81d28bcf1c2c2f3871492770e041c4493988c21ae249bc8370ec524d63518933901e24c62eb87eb103d24be054823e925b08e413148f988d61f6a458c6b908921882452c46b0fb9220e23787948b5b11b43cc41b3800616b40d9480f84160b6a343c0a3041604ec17085d70bb21fdc2c580d5006a1cf41d983a90e8e1d141ef8908851f0a3c39c4683900a0352331c6ef0dd6200a32bc7850f4a1a34401464d8412122c4254647858a09ea322c235046e151a320c4950df518f61e382788c7705f4360463783721822319c547093e17aa318c501116118be34780068c5b1a6400346218cc6001a30ac673000d182634380068beb1a7400345e58cd2001a2f0c683064d0d66340800686130d64184430586b20c12183c359060d174e341800686030d4417583008ba3174c2e845978ba6165a2b5c5d30ad5158e2e9856280b7185402d40038c2a000a2dbc6370be9160632085808b4719042f245a18c8e22922a1c6470a85159e32385668a9719142a5457d8bc216da2bac64d0ae915b6310856c8ae318f42b8407b8c7a01ea2bdc63d0c7515e632b85788787195c1e1415f8cae057a049c657012511e631884788af318b423c45778c6611e22bac62f08f10f0e30483c282bf16840af45718b46057a049c57b012515b62be809280f715e403d405b8aea016a2a5c56d00b5)) (q (ReplayFast.packedGroup 6 0x2a6e1cf8536953304b421848ff8fee201c47f4a978186191a54ac48106b92a4e0d88578848708cc05483dd048528a60a083df14512a460518a8f87d623ea546c28504e92a2e1e683df111e1b1a544c5550c9d2a1e18e834505f52a163b982110e1d17f63b882110e19090e2fe8242857b0af43f24907881e241a514ca2908792a0e3fb8908950315cc2ca884b01be14241354123828e232a061c123018529fe052802f01a929f61f58908823b047453dc46d0ded29e605680a10d6529de1f2883a94eb13ec47546d38da60c9a539c70302ea1b92538c5e1000d275e27e89d694df0f042a280e094a70f645294a558302128452a823c94db079c220843d00f2047c2694a6b82e6060c32285430137026c11f4a69881612ac291484f898e213a533c1510296019a45bc90d14c622da532c4a50a39298e2638537025a14e2037c07300de10fa530c4fd0926144a52fc613084121b640387f707ba21b447046758cea1cda416c8f5105a205a326c2170932193224ac49513ed29760a38a5b87ba10f20c9c4c710ee116c22481fb03252136297884d0879296604c80a70a85295e1ea884a94ab13bc2894a5389fe14524c1c4990a3125ce28a851306720f442f5490f8426243a33ac97304a219d437348f1814204ec2d4c5a904891d76122823d0eaf029432246758cea1d6c1d789828eab15bc26985430c8a025c11f467787ba1d4a33ac67504a61aa233ac6770eca19d43a9c0a90ea6194c32785c50bf6236a3a9c0a90586145449784ed11e119d605486770eca19d43a9875707aa0f9c529875505e21d742ff85fb0b8a193c122823f030613bc3228513091e17aa3aec6770eca218c1c7875d07ba0e9c3af4a538cee1d941ee83b30ebd29464428244949f0aa4155884a9497122c5254a4d841219344258a4b89fa144a524c217041202fc45e4a47897a12e44254929848a24a411f483b90761452522c5c50479290e16e880501a529063258514945328a430d4a3f8a2614542a883d10672123c2f74a3d882a105c45e4a3b86c610fa51cc4b10a4528b65168816946b20f421f4a3386120ea41834a258a9615940224a1f842e0b82505c2df1416135a3b0c5030ec128761be839490932124311490f82920b823b0c50510951c1625682990a3919de5198a250ea2287c3af8a1d0d52051c51a87630cea1d5c3738737049a1c7448786770eaa0ea43ae83af0eb602a43b0851b090e12b40be87051182082c2e185c10fe2232443285d911a626cc0e682d9017e28de0f588bc8ec302a41e689090bfe171451c4677921e1d9c39b86e7146a1d8c33b830b146e119c3b04a37898e14e429b824908b60e7c182490f8e6e093438e890f0dcd26060548980921f28943a88a1f0ebe149c50e86a9028e05f42368755075e0ea43ad890f015228dc2de4a3982fa091446080a10eb610243644a37944a1d4450f875f143a1aa40a38a350ec6082c38284ad0a3a146c14e83cd0d9210f405086230b8a156c122819d01a9287650e83b70ea928761308a1c946b11ac3738a3384a21cda518c1810b7928be0c08704945b214c11f4a2b8692147a514c7f70711289e1e6851e9053091441488cc944b093c39b4a2386fa0e24510c3950fee180a50fc3b30eaa1cdc1288a1d88da1b9a50dc7eb125d286605481810489285e2548326942b04ec1c485f98bf2033a509c39912ba033a508c7370a021d32507c13905b928360a388e8941715ec2ed48a981460fac454887094130b74429892683fb07ec0fe85388d0702942de82e100161a0a500c1f51401281e05289fb01aa16243f587f70482281600a85ec9407060c12049fb801600344fd462d914e18b2500c1650385087e116821e93ff1fac3fb85328cb727ac2c585d90cb5276e0bd89da93fb04ac06149fb910a09024fcc0f101e6045c02385670add027e016809f01a9200e05f80bd100527de420851893eb17fc2e2892e8c3b162c30e49f389ee105429549f1892a05f44f7c513102a08f20acc159124d27b6134826b08ea037c2cb85ee93d7028c09d88ca8cb7085432d413181b204c407849e787ba279a4f4c1870c49202e1ee880a93cf14040a38215108214524f2c0510215275632785fb070d0c0e3d289d4823b1e5418187c28223044408e843c821f0a9416e810f04d5278e2618536924313c41c0892093c305f412249df8416270a4eec20705520b6a4edc56f02de150a4ecc0c101a5275e2478512897f12fc29649d58d1a1e1442549d3842627460a182e0939f0f9c24c8510939b0bb417483869397261c4d0884a9393050c4be49c78286134a4dcc9b905bd271627685090a160ccc2f749c3828e0b821a6c04f0699125e0e681cf02ee0112228c497091211442f7854f070202641c547b18f620c9a4e0c2a7137f085416d47a18f420c9a4dec17d11811dbe3b784ab0ef126ee1b784448f5b12b425887ad064d26e61508538936f19142f549b5846a08dc0bd89b491cb0a8447249b58a8e1c9a4d9c031028603524d8c14105b926be1de838913470ccc4d149ad854e203a4d5c3cf087926a600d801901a5269e196832b071d26961a78353087d0cce1c483330715268e2a4860b07dd268617682e90715267e09a82a505b9267610382a305b5266e09a811d019d0ef61bf83bd07110f0e1bf83cf08260f0a4ccc37d070215fe2bf80c0932f) (q (ReplayFast.packedGroup 6 0x562071c4e3067e137a028c6730e8200f40758a66807b00f44898051007a089c00986730e820ad4025810904e2039c25784a712c501460098051020e00f4085804b0e6e14943a682570e36284411386730e82244c06b82330542049413580670b92171c0fb87f10c9208f4289816b0c8501463a0803d002614943a687371422095c38d8233012a2044028804b0ce6089c17388870e9e16ec15087f10c9e20c412e86e501c603fe3a380fd87660fda071c89701fe1d141ee83a30e8501463f8864f0b76171c113810901ae09b40d4882503b500f6071874f007a004c02881070c2a1d0433982b90e6e040c3a6822f05ce0a8406b80fd0e3609542248aaf0e9103f638181811249038e01e801300a2042c0268107045e149c071874d01fa0b9c4b180e705a5038e293803d00260144083805f01c60ddc1e483a706b5038e27d8527007a004c028810b009a041c11787030e7e19c439d874704ba0b9c37282a105a6095c12f80e70e361a9c4b18a7308e2038c32f8659026e171440380a5103e19144b940e389f6225c43a87450ca60e8c2e288c10e85014612b81030e9a1c6c028874f01c61c0a09bc65f0cb217144038245047e25cc080c17f0c89038e38d809501c501fe3f8864f10e901460818095007a08bc00986730e820ae4173873714220a8411988110b76171c13580d70212013403f84e511ce12d201ecabf02021cdc3a08673026e221c3a7850705c60a8401e8095002608cc40885bb0b8e09ac06b810900a20d2c1a084e4826f1c0c01e81010e6e0b9c00987410ce6088409b874d04ae1c6c173822b0dca02540bc84a10c6104de29080fd0956258c02880e50211040601e8703020604043a6410380262adc29041018e8219cc15c874f012a2afc071c4a1030209143f8864f116500f600981070ce61d0401e82b501c6019c075c2b70c2900f6080801302160d2c552874d0e6e004c0858101064200f4083870301d60494173820104561b9412b871b118a29cc2da85c08203004c4f240fd894a148207bc52f03e214aa009cabf02a2101c08080f70e860f3407e825f0d4e097420e82e70542004c56186730e820ad4025810304e20f1c1a48962802702a4372850d079a03b433987410e7e19c439d870314e62af4460874f0b76170c15c85c71192204c39b8a1112120e3c1c4823303be09a43a2833506fe0e0424981ad074e0ea42f789ed0e8e1cf409b8012883b02a41e686730e82088411382e314e62af4460874f0b86204c48489470e89101e12e84070dc90ff637283f788da1cf20a8c3f702a208ac37283af0e7a119c20e415181ee097437282e7054204041fb83fd0e8e14341e686730e8203fc324883102a20ae43a784fb112e09de1d1874482a3194c2e286490b8e1cdc5088233118a09a411e8703035205ac25381d881ff19cc3a0886f122a18f439b40f7820219cc3a08a670296088407b80ff02a20f3456082770e6e08cc43786530b8a131411e8ac708fe137a563c16b03ae2b160c0870284ef0ad40df82769587056439b4ac182020fdc3a1814f0d4e0f343a94abd879a245432985c504ba29cc12248dd8fee237244fc1690c2903f612b80fc82032acc3a640fd8e36040438180fd012a0f34339874115661d3412e8a73048a1fc432784a103be145c39b84fb0c7b0ae43a7440788c210721fbc40707ee258a0efc501113d04060808095079a089c31e873703be121c256874d14222af40eb816b030e1c6c44fc89f102a145a55ec4ad0e9a121c07e81a9157a2afe12b871a957b0f3411985170c92244c2e382a104d1077e113810103b6077c0b086148c7b089c080863d157a076a31ec349094e258c31e8abd8372185255dc0e704e92ae623f8272956f12ac2528963156b0fe428f4ab38a3a29a41fc84a512c5061e0c38614956315cc2c180c0955f1184372475b955e05f40a380c50f021e7c34284ef0a0213f427f823d0eb6170c3f885590bb2193c4e189d3040e082c3868ab11096127c1f0851895630a8408b8ab107ca29e40784aaf82fa0a843c0879f0d0a1d5c2eb89c313a6081c105870d15661fc432789d70a26145424f83e507a21b5442582a5155e1d6a559c17d0542031412287ff14f21d6c558c6d5155f0a1c31bc63704e52ab627d89d71166145424f83d110951d5e3f58807048a08f43ab8aa0955705ec0b785468b4712e42d14a15895e129c3d849af84a21bf24ccc3df015a0df4479492187ea146a2d1c9a1135d12ee0518a1488730dfc490430d85da266203bc3dd09f61454324883113e618041be84f7082a0e5432785fb070e194430f830d112e07c4457811b06aa006c21e843900ee134c2d183010656152c2f884bb06d5293610b8a4c935f0d4c4d74a6d934a29b2490c4ed124128f61a98a3c948f0d5452348038036200a4fdc0af13f5106e1a9841a8c0b13dc302494386a6250a316c2870c59266600d89988cc7199c33143c38a0a0f0a2f3c7ad0bcd2aa605886208f5b12a43d6470b8e160c9a519c02714650c260138308860f009c1834a1587d62852553c4a90a391ed6142851e81171ed41934013806a232c06980130116153a182c02706092a9614a8aa388161482550c9d712e5021626f84e3067e02141bc4a9f858a14e2191c53b0a6e07fc1ae8323064a11ec28d851d0536103254ec40d0a350a4636382910e05) (ReplayFast.packedGroup 6 0x28344698a0705ba101c170811b03ce063a3cbc46d0f2d23e63f881470eb6176416e4411882223e4128825d0e7123e620883af131e11b43d44827904e093c441c89b0e91209e3b984f90eed1ea6374824f0dc91046101841107460ebc18287a904a222643a5889b0e9221dc26382a108b614dc0d1840f09c60d7c45b47a9875e0e8c2088203114a0b54062823904c60c1442d88828f2f1e5c27c87928823104412883af0f5110461d784110992209a452c8a511d711b4473c4610f2d231637c84f90de91c4e3e684f90f85104610184110e2609441d1874b11361d2443b84c714c60a844818537043e103c271835f113222de0a38a3505b91c4e20882d50406031411c8263116e1c4c1d183ad075e0c143e787c309f2216c3e648b78fb60ebc1d187c9060a13e43eb885b90ee131c124845a8e27051c208820309d60e8c1d7885b0b861fc430f85d905c20b74150853b081e10f41e6851b110621dc256871304162296376845f0df11c4e38784f90e25220e0ac86fa90b708fc11e80a111051046208885b04a2226244dc4f90e8922661d687469107221c423863a90b710441d683af11061bda208c14709aa13ac42d823f047a028420882510e9a1b1c4238ac4882318ec443884708221bf2423c29d108d221e0c0817d0dc1216e0a382030b861fc430f85d905c20b7410a82a1075e221c128885b0e79221e376885b908628ea424c1d70c2917960eb85e4898b275c425441190921f6a101c4c504061f4c42d84110dfd080e262820310bb216c37f4203898a080c38c84eb103e1fc43a785d9049e277c3be4227875e089a101c4c50406216e128874e84071314101824f0e9d080e26286ff09d6216c3ef82030dbe028411f87f10c9e217420887d290bb139c4754203898a1df41018411898a0ecc1134203898a1a743e9885d040619d2138c27108210216138808483af09c40eb487f84e222da10fc271043d0c9e138832690eb09c448042c984e20b22439c271110d0876138821c844309c411041b784e206da033c27100cd1f9e13887e690bb09c40eb80068407051c26287b30f1a1a6c27384eb02fa1ffc3ab82030b761fc42eb82070426171c327810f147d216e262877d0dfe131442d829d0dbe04ec27580a1047e170c40984c509d2163401a879d075e0ecc3e0895b0fa5216e28e84ad1149212610a817d040520be3ec84490be920a6372846b0e95209605488d29047208c22544c5898a13dc3a283a30e860ea43a0c7410e79131612884c48de3204c22544c5898a13dc27484eb0dea0e8c1d486f10de51ea6234873c8aa708442a9892e8de31bc4376474189d213ac378c9f5089518c62248614898b131427b86310da71dcc1d4864388da1daa318c4f7049e18c231ec17d09d213ac054846d04821e6c3ca85c310262382318c74507520fda2e9c46d0f2d172604880df10ba03022dac44910b5131627b84c50b6a145e1d385168b6b1f0c1d9857188da1e4a290c4490c5d145e1d4898a898b05f40a384c5040713ac10182e08993139c27589f0898b13140a384eb047a170c3f8861f0bb2205c294832d887a0cb421f44c584260854103814709ee13ac11e85c30fe2232430f85d91352269440b82ab0a521c9c2a5843f0b0217c41b588cb006a025c4ec449d88120fd420286d288970bc42f6441d842e2742203c149143d0e2617f8394815702ac122435b9556191404e823e8697051c10a884914750d061be841514510b9e2c482e58fee2342169c83512620b6a161c49d04550af60ba824482c3058412342b9900e295215ac27f0a39059e0b3819484e309c423082b4856f0a9c16e42b58f5211242e9427184e21bc213bc20f109509c6128874084ab21640e6422b841605d40e6422384461124115424387f220ba115c22b08ba1ea2115c243089608aa121c28b029d08be22f872284570a2c19380e702d209e2111c44908ba1f5a10dc3b3074e0c120edc11b019d07663de87310d7619dc3e741b989aa061a0c2c2f10e79058e27b872a810b07640dc8085050e06141118162830b0a1c04281b903b2086c0ed88f90309089e236879c8447076c50a421b837207641438162830b1bf444d8005030a088c10d41f78df605f439841df8e62085437141d7850e075c45341dd8dee08543e7416382c607720ebc1d7000a077c092821d03e6019c1118449030d077e0dc828704f1075e0ec81b9050e058c0eb41d9810a07620edc4b1142d0766027887e8313255c3a34187830e118423587d4830f15c437d415988d616b20aac0a1027616f20a8c3ab076e0c120a7ca2b0a39052e2738512826f1fac40382c3047d04261fa840512c502ae0558644820702844144085850e039c44c405181520e2201ec0991275004e01e82e5002600f40a781550ce61d04533814b0442014404281030e0605ac39b85251422061c38d82330e9a08f43f8864f0b7620c43a386a70486144c3a18487057a1d3c26f84b713e609da081c085038e095c12e8188810b014439b801304ae1c6c11980850e06097453981030a421d34508823d0fe2193c43941038e6e08cc243851f0e9a28444f7408580a21cdc12b871b0466004c2928a11002614943a6803d02aa1d1c3a0867302960884533825d0dca05f411e87f10c9e040c24384610a2e1d241ee84c90e860ebc042410383b207e426f40eb87ba)))) (q (q (ReplayFast.packedGroup 6 0x27d619689f387a6212a4f8c8110ea127be17f836a93db01e421f449d893a1b524d5c4131355279646d85d690a7214c15b41e583ca115a495c4fb125527662f487fe93ab0a744304913894a03fa46dc7eb0fee236a1d0c8610db50c1e105891283eb0c1c1d0419583ea065201cc01b003e0e72010c021007107d6125816504e5041e1fc8106832b092c13981f5032926e610582e0815b0f7c0568908935b112442b413f84261c9a099c133027e134a4d0caab0155263e38881d70c5d262e21e832d079e16824bac2ab141d25261a8894891fb006c00f88fd0d1102ae055823c8c13075c3044961841605d40e94957827210f24aac46d0de915c62b886f492a302b44a3c17d05e2294243fc41510fd0c7e37b83b7131503de07b831f0a5525064e0885390a61ffa49cc4690df524b625c8950924b010c4e0491385b617542eb88310fd622ac40f48e789f629da43fc37d02151eb610589748b7f05d42df408f89f60f7428a86530b8a1924418823d048a023c11a80af0a86151c2b78727083223d22dfc7ff10a626b2294c14709ce0f744058529107513de3e084f70f6d13d63ce84f70f25058e01381630e69042e0568a28809b01340854447888e0c9a03ec3751219009e03e825f004e093c35344eb8fba13dc3e344c1885614da03ec4c100fa009c13086a689bb0a2428e44c987f21eb2165c2cb0e21130627a807d09820eac49644c1925a220c37283b702a2064c0ac408789ba021c26f407d84a201f2165c4a9064d020e42982d880fb01f4129802701061a82082c30510b5020e01383b312a501f603e80830756009c49c86a08107009c12986b509f21ae203ec07d004e0ea412989530d4101f627a808300fa009c27384eb04a6216c35e8919060a0c6c11e85bf0e2500e601c8066810713d403e8253004e1a8426486bc80fb009c11c84e909d6094c35886ad0d6e1ad447386bb098e21dc42d8a63120614dc16282cb060a0c6c03384310cea21fc1d7871300d2020c03e83bb078a0f2410082290d66121c48c851f053e1a8c4cc823d020a170c2e0809510262194260833305ee264a473c253004e18c623586a089eb239c318874f09ea1d22480c74f09ee1d12473c25111cd239616d88e5034123e60a0897a8993132435d48e7804e094c35086bf09ee255435a48e193aa2452042c0850c4123162588aa28a4314843e6489b823e22f2445c3f90816258a413c26b0b9304542e447fb880a0c9a3d4c0e7064d1e5e162824a8edf056c003474189860c9a389c4c709b91bc63bc84a50edd18f643a853b0a7210bc26580668a2f251437e41b983721e72208c98b0ded080e23d8a9c837311b437f419f8f72100c36a418b8f3604764308708804f009c128818b09d202a4275892f0b86204c0cf88e1023a06e20cfc02704a2067c08e84eb0822062a0cfc02704a2080c12e84eb031624bc3f885d909d2170c409895b015223cc1e6819f0e81104649785c3102606e6274844b0e79067e1d4889b0e9a1b1c3a4851f053a0a2c381873912621d2c263887714c6240c10f82cf121a07ec18d845a8317009c128818a81ff0fe41934027818a08e4013826305aa1ea427484eb033e02a449785c3102603fc47081b881ff009c07f41b9833e02a4275892f0b86204c27488f3079a031411c802704c6256c3a6888b0d8d067e013818b88221d0a091c46d0f2104761d98746804f104427484eb004e047437988c5125e0ea42e186f10dd90476013811d104e0ea4236898e823b009c08e850d024619dc3898797074e18f2091c41109d624940be83a7047a23e43dc411d804e062c4b0811d074e0ecc3cb411d823a1c4c4c5411d89d20474275892f0b86204c2f682ef0fe2176446480a911e60f341018147141a048c473802914660c74230819f0fae0b6428d82a109b214e20c5c027037104762088940804f093c208820309d213ac01386e90dde1bcc49785c30fe2204c2ec844b0dda0ecc37b814712021bec42d84c710ee0c6c15084e304020b62013c24f040613a42758947015224bc47985c30b820f34464881310ca26842f68333004e1db4236817d05ee1dac1d483b30ee61dd44cc88e1041a0514365877b0a36147c243829d05161c1c33a846b1326244c3bc4027928e13a405484eb125e1fc42ec85c10aae16ec30088f30822080c28b850d07ba11ac3fd885b098e0bf4013821b023a0e4c0be863d063613742718201137214dc2078397017203240d0818b088e092c1668431043a0c8425a47fb818a08e40ec85ad876616b228bc2030a2e086c1d9885b02b1145e27484eb128e02a447983cd125e170423585c3119226cc40985ed0666268443282030472255c3e887cf0f4a05f417b851b0a3e145c43b84ad098e298c29b8487058a1c443fd84310cea082c07683bb1325255e05484eb125e170c46489b309d2204c19989a10fe217642e0886511e60f3411c8147141a256c1068a0712ae216c26389d906362a6c18249d9898e138c10089b892af1f6c3d581f70db6146c28f8487053a0a2c38a8675033e264a4a3c4eb082205f411e87f10bb2093c3b88203018a11ac3de885b098e21dc013821b0a6e0a8416587b9073e051c1dc82d9040221fa498c211138524963dd84f90f6d1c4e1d483b30e25244e42d84c704020c6c271490189d624bc3f885d90b86232405484e9028e) (ReplayFast.packedGroup 6 0x82c0a4c2f50ded03fe07680ff0ebe0a9c11985070d6e02a40c082450b76171c13588ad03560bd40a486f685eb09443a341498152060412287f10bb2170c40988c90d1a1e94286820b08da26cc16c8795026a15441d4860d0f860df4484810786660efc1f7403f863e013435b810705420a9c3a3867504ea09cc06b81a9007e04bc36c896509aa1a343c287a50292175c170825103b9052605485990fd6236c077892f11820f341eb83e9001e13bc11a82370a46151c2438148807f0a84153867504ea035c15482ab01521c4410882f50db225940aa855305c205c40bf82370bae195c2cc803f01dd0bd63888211054e19d4150874704ea039c388827303521a343c287a50786175c17081430e4e04042e0886505ea0c9c20582510a461bdc243822a85eb12141394101925e04044604107863e013435b80a90d1a1e143d2848d020e1d7c4938a090a0e08cc2dd85c3028604d42e38831102609ac4c6852f078215443b08617083e0bd4431448d92ca0b743a385d70fd623041d0c25102fa1bda083c0ed0a1a295405482110fc217542eb88310fd61fdc49784f11156168c41a404d863e01340548147111219d408382ab091a0a24145854f0bae162430d82e114d6234c06a89a500e21c9c2c083a10d8e1b0c3d682510d81153e05487eb11b623041ef81810d8514162c083a0891b041c155804d028e02a418f8a2711b6175c2c4861b05c229ac56243c38fd628621d0c87f07be2b0a0a4c1490bd50d861d086c283af04bc440871501ce29a4532870a837724442064149897215d2097c8c503ae242c44080e714e1041e026831f016f051c05482dd145a17542eb85d909de13c411a823710621fac3fb858b112e14bc2f688c105da29ac4698419002a15fa057c3db06c2110204dca470ec2141410484371415021620c8a46809b0c7c04286a7054e19d40268289051602bc351404d8d4e0a9c33a82a10cc21ab4358827501ae01340dd80b70d3e29e40a083df01e2166c2cc87f10bae026c0a440b7918a1ea2026c6a70d460134057c69f14f205043d68148809b1a8c35382a70cea04e435d81490d4e0a8413a80e7058203b406b82730352198435686b10472041c05780b70c421eb400281c1037a04bc1388327009a019a083c1750422041c20385d50bae0f0c2d887eb039a0b0c11e848d136d041e0ba821105520aac3938645103e170443281cb05862892042c107063e021414e82890d3e23e43544085820e0c7c04286a90a9e218435d48f994f223e22a7c54f129a24622a7c94112250216083831f0cc21ab435888610d76021434f8a7902820f7c4d885d50bae20c42cc87eb0fee03cc122823f001e13bc2788235046e22ac296838d0a9e104c25c83370bdd021618f8085020f0c7c351892d0d3e041c14589ac820f0c7c3518107135b1aa42df8912929b0944353492d94f226b4489c6a7029309443504107863e041c34f8a7907be27944d841078d4604e435d87e10bae1fac10886610d5a1ac408388db047e091411a8237106a05fc2a7892c827329a428f89130a39041e3518181015e025433086ad0d62287c09781390292041c4a686bb0a3a29a4556494d84221f842eb87eb047a19144a68834943f198435682dd143e175c2ee84130fd61fdc30f823d09e2191428f86ad0d620f3420583f908820e1c193832b08e217aa46ec7eb11b92b1e2ea88311155157e2a1855f006d2b16469843d14da10542c08ac381822b0611b82de957f266c20f40858a1a0212176c2ed05d21e042f686ac94d7006c34288250cc10c7e129831f0e9d29564c786d881ff0a2c28f8a55029e03fa52aca650f9d01fe03f881c9407085c055c56f09a629ac055497182fe22160b8854285ef02bc17b888512e1255e20c895685bf027452a407982920b7c03c844092e302bc5014833907a20ca32ac7ff0caa25c2298c35506a614c2083c28b020d0c7e130831e957b117c3a44ab78c8a05c411e4aad894a0c9a13cc64f155903a613980e904f106262ea883103112ace4d886c48de314741fc86f08ec3291c3b0852c8a0b14c42978505148d23be47786229277027449d4aaf8c3e049641c872281d304940744aa58a3e053c28e83f9094a1e82551ca9d0e0221843984a9d85360a74380413f94e604fc3984a778e02075c42b4a7394d2147c28e83f9094a25ba09fc465027d0d6e27d83dd0a2a194c2ef89dd0b8a134c1ad808e8b5721843a541b58b5617ac0da82c294cf2acc28f4a55870223ca528c0730881254638187fb914e18521d8c3f50ff50c7e1d8831f14a21b641db87b907561f0c1be895104b61cb24a8c7950dee25443dc4a5184a61ce412986e5063e094c1d58a510e861d1420a837d0216096c38d4a51876e24e623686ce863f0ec449c831e820f039c083493984a60eac1db825b07ee1bcc37a86e306fa01dc37e893905160a7433a88870a0e276249cc6ed1272147c0a7851d07f2129449a49ed88be1cf203ac07513d927a638389e9048d250e23b8942947f0bc43844a35854e1cda4edc50113b126764ce89da9457137414484b10952147c1fa832693b308cc4ec4a1f85ba17542eb88310fd622ac11e4a1782360e6250aca750ca6177c2e2809a935b05d443d880e93431c744b8872a827f26b4397409b8266268411b809a8267277409982dd027e0b82507c3e5026d)) (q (ReplayFast.packedGroup 6 0x51c1f780a307be0cae4d8832b0099106612c86e4860f0964057c24d0dc9026e0a380950bb2162c06785dd0c3e02bc4d589a90baa20c40268259079a148c2438531028e093439d86e5013611bc05f873d07521d12026c5dd0c3e051c183804c87df09341d083d78e96299c36343a184b2093423586e486b709344a84339828e051410988c6865f1c0c42486c6865717642ee858b0c3e294406a43078832255c426861b05d31fdc46f404d888226ac2ea85d70bb220c43fb858b135214c406a838f11be269c174804c860716ac38142c1801228920f4c2e1101a03c2026c315009a0b020f2c1e903c90b7e174845285a70cac197855485830dac2f985f10b42152c28184be84ef00fc13b82af8dc609e6128871a84ef090401f872d04ee051c392866d04f21b1405183df055a27ac39183a906821caa156c0a30b12162c2cc87f70bb203cc1c782e105ba27744e98011066e082c4fc427985162a7433a82a7101e175441888d5134109de120803f0e5a09dc36280a30682233c4b5872a84ef00fc09f4241863e00fc4a741e39552119422486b8810b0934353403f807e1dc4042831f0eea1aac33b877a810b00fc13b803f03c600fc042850d063e1dd43b886ab015219e43b682c10d9609e43a88233055a0abc12085c31192204c0a284d30b020b4c1e6804085a702a416f890901821dcc06883a912b10b0605483df11ba1624466876b075223043b985c31026242213cc279007e0a2c378889284f300fc23581e2810b00fc042827782fa078a0f6c2f10ed5021601f831f0d561dd43b888c10b76170c2e38831010a078e37480b784a21ce2042c8c9015219e43b48145010a0f341ef83db0d96224c3a88507046622b4297852d03da250a042c0a910262424369404d8a5a0214297403f863e00fc02686b30f721efc05b874303c603fa10cca6104ed078e3ad87be836713ec0a3875d048a15a439380a513a6084c01885d50bae176c4618831100e24544b983e114c211cc024852b086e01ea0a4c7f104f102de27d879f0f021a1440b882d0baa175c20988310fd6201c29688b3122a11cc19c85eb0eba17ac0b9818300f318cc32280971459013601f804d00f202dc3e881490e8e0e843a388c10fe217640d989d3036b094437b41b38fe2193c48a83eb0db20f544598339054e19d415482ab060629844c7414982921a343c287a5137a05be27d85bb0fe220c42ec864f0a5a0b744ee89d31166245409a856f067211cc1ea85a0816f00fc0268079063e19dc05b874d135e0aac33b87af0d2e02a40b786dd07be236c2eb858902661414412416f8cee02a40a387ad0e2e19dc1508147111218b433a408f805a035203cc31f0d6e1af403c82ab05521a9c12883dd122a194c2ef86610d5a1ac4350890f036501e61ee89150ca2187c32785fb0ca6177c324883109f6198435686b111ea14b420c816f032e0b6c49d807903d2023c2b7854b0b7225c410c416f87ba2454324883111ea1064328861f0ca6177c33086ad0d621a844ee80790365013601f804d05560aa40f181b50fa21d1c128868d0f0a1e9426a86f703ba0b040b7817b05a622cc32985df0b8a274c3aa42d38152126424582c30bae274c3aa884b0fe20f54327891485871fac09b823f07aa26da160c4fb015223042de87f10286193c48a89cf1496295a0f1c03f009a0aac15481b5015219dc3c586970f5e1d344d78147042a270c2de86830bae17640b787eb0b1605143aa41b5863e1ac435686610d6e1af435383dd122a194c2ef82510d42101c0d9c08f02f60d6a026c03f063e013405b846b0291013635b86bd07ba245432985df137e244a01fc31f007e1acc3dc8147009a1ef40da86750a0e0a9c11982b70baa175c2e388310fd622b429681ed08ee1e0434288110ffe05cc0c18097030206ca0dac7b9028e02ec36a80a103c60a240da41e381761b54050814710c206d638687ad037d02ee1458aa4809b00fc3dc831f0d66013405d8675036a23e436a41b5853a06d438640bb85120a2c38685fd0daa05543a1817501fd013601f87b9063e013436a80bb11f219d205dc6d50f721acc05d82a10c6e1c342fe83c081771b5405089b10bae1fac122817d037d013601f831f0d66013433a80bb037f1bcc0ddc2510e8502ee05d87b8809b013401f8608809b00fc18f86b30e1a17f402682a1054e0aac15487430cea0b0413a827301ce03fc0d487b91262175c2d880ed028e1e7c34281750f5a08ac16181cb014a121c512852300d2102c42881bf0f41013601f870d009a19d40dac74304a216fc379404d807e1d0c132831f007e1acc02680ff84a21bca026c70d0f7224c42eb87eb0b6217f43cf87810d0a05d416984b9097a24cc183875d046a104c0da403f863e013435b803f03761f3c07f89d505121b644b2875f124e141c15382330b761fc42e385d9115a09ac16c80d901b605240f186b7124e170c46480a90d1a1e143d282131196134c3ca8aab07521f0c1be89d881ff1adc0dd80a90e2203fc4b2874704a21eb437b43c3841605d443d82d887030dfc1c080de837706ec144829d0ebe0a9c24641bb8e2208440dd867505161b641e0c18102a906ee49382a70fe217643f0403f863e013401f87cf0376218438841bb8d6e03fc4b283c105420a9c33a851f029e06ea1e0c0a9030209143f885d905b2) (q (ReplayFast.packedGroup 6 0x225405d4433853a23120a2c4f90289007e00f8948883f027411b823e87df035c13a411d8276028c06740e989da0fba06ec0a7006e034a04fc4650fb50136026811d013e03a420f8251074e10cc06e847f81521d1446885ff0b8a249c460867503021c0c239c4ad09b9107e04f841f04a210ce0c5804c883f027c128841d88d21d2a1f4c16f0dad0e2609d80a30bf22342120c3b30e45084e13082590d49047604f811d036309443a6411d809a03a41d3804d013e0374128811d03170ecc39e411d85e227fc30188fd0ea60f5427d841d01521cec3a2847310c503a6074809f01ef096438d40e984a2027a06ec04d013e0ed44a64077826a01da04fc09f009a03dc06e80e90dc602a408e85c310260ecc2ce411d924e230433a80db110d03a604f80ae81bb027c12040db8512137420f84a90a3e0fc449a409f809a0ecc04f40d9896611fc074409f88da013407b84b9071205f446087f10bb212f43cc818b0cea027c36780d90e120a7408e40d982fa23042dd85c70a0e0a9c119826904d619fc3c780a9078606ac09a81430ae616541c089d8813f013425c838908da05f446085bb0b8e062c33a8507054e08cc134826b0b86204c464867f0efe1e3c054813b01b6037406c8855040e084c2b78433013e0fa42a181b11395062e236804d01ee0e2425c817d11821fc42ec84bd0f3214340b786cf027612fc0c582890e1112fe1c484b901521eb225ec2151382055433a816f0d9d12e623687230933093439e441f87fe28e21e3c2a1146a2a34139851f0a3a053c1e3847f12c50b9e17389ea830f100c4bb416f8806224a07ec4670fad03de02680f70dfa0ecc4a240f7809a061c07e816f083e0ecc376875307aa0f9c05486ef0dd6199c27d84d5009a10d417889ff0b121964452845508e6234429987f10c9e275c2a480f70c262afa239c5ff0bf61714327892f118222cc4eb8235046e060c319441f82de090602683b50d4105be0b783b3009905be07e838908da1e3c3bf867f02fa23043f8816f0bb2193c15482ab0482274c4eb83e714ad0a3e01a80a9118226042e185c10fe20b5c46485570bb20a3a20ec7a306fa0d521c4c46d0d5e094c39e435586a20d541a9860481fb03f405786e281fb01341d98687009a093407e43418276028c0f4863e867304d44e34187830e1f6c161c46b0df9061e0c382c30b690cae39887890f561a4c37d81f711821fc42ec864f13a61312161c2c308d602bc371832b0dde1bac33384fb0c8222cc32486531062177c2e2852d05ba24bc46084bd026a050c11a81830ea90cae15582a90c8222cc32985df0b8a24bc4608235046e060c20e8662858711ac35082530dc90abe17085d70d06078a156c0150c890a3e4b688e4848302a427d8515026e194c2eb85c513a624bc4da88c084331d4c1f380a913fe0bcc0f141e991ae033a0f1c80714960b0a0cec8090c7d05de1ff851a82d705e40e6414586fa0e2209fc3d50a2904e637382830d81026e1028218809b013416a8527070a00fc246872c80ef050c2b7404d8a4e0b541c2803f01360abc16a8527063e0e1401f8241013601dc39981390d4a0134362813f02f22a7209fc09b0a4e0b541c2803f00ee1ccc18f86a5048204e4026813f0d89013607680a307be2acc19c804c82731a9409c82ae828309443714139854e1c7415582a9028e1c94390866d02720a2c14486c50e02028c1ef82ad02ee082c0b681e9028a033c048880304ed04e60bc82a1054e1c7438088a710ad026e12682590dca04e4126819d00ee026c0a08675065611ca0a0c285083d026e09c819d048205ac1238095067205041268817009a0f7c04d83d6828301dc281413984b201dc12082d50a4e0c7c35e86a109320b54293831f04b21a8403b824102d6050434f82470d7a04e40f186ba82830b54293831f04b21a8403b86bd048205ac12384b90d7602541ef814105aa149c18f828f06821abc1d486b4897321844a5447388e61d3224cc2991295107e141841f0db90676120807703390b4e30f89a4833b0a9c33a8259049a1d343728285054205e41ad4077833a149c16a8385007e13ec18f86a51016067429382d5070a00fc38d82ab05521c9418f86a50482094403b86e2833b0b4c12084fb04b2093440582a905561cfc3728077828e0f7403b89150ca6193c2ef855b0bf6274c4e1803d033a09dc06942d385aa149c25c42418a4e0b541c282410a0909de00d8ab08483149c16a8385097e149c16a838504ee00fc120849905a6186c403892a85a70f7427d82d30a2a20244e142d3828e093439f873b0ce2096437282ab0552084c10a82d284ef149c16a838504ee12fa282c03f04821264281c24d0e99023e053808e897f090401f849909730c7c042449989321c6c18f86a504a21ccc1ee84fb14821b8c39983dd122a194c327855b0bf600f425c85df13a512e652e841505520aac39287210cda19bc393856f0b020304469876f14b1126618f873309f6202c35242d38aa217dc1ee84fb13561104169884b06d6123c1788a890a210b4e24f82d311ed09de27d880a848309dc120848d849a1d1a242c0350f2911de23586f687df268c46f424184ee09041f782850cea11cc195c3df01460a9c1954473853610de12686c6883f0f7c051832b828e0caa1f7c24104ee0fbc15082a70cea09cc126889e87df) (ReplayFast.packedGroup 6 0xe2020c37d1046249a01cc04d0746010c0268041007201d429680af017619d412885070e8e062440b40bb870a036412880bb0e361d143a381d70d8d0366128841d0e7902be1d6804d808204bc021c2590083010429382d500860e9c02686e3004e0e8c01f404d815e010e02083a3009a11b4021404d88da1262021c7230a221e42020c03900ea14b429380d90cea036c0b1804d00821bb439187930f2205f432a83ad0f29010629380db02c6013402086f50de606ec21a8122808306d406d80410086051c4b2872d13aa16fc38840438a2e010c15b4041886a149c06d8163009a03641d68040833f2a8c36240418a1a031439481b1033e01020dac0db036a07dc23586f50dee0d8c20a88b683ef1cc43e781f7028e214a0dac52701b6058c02681b504470eb437941b581b60eb42938163009a1ca449281b481b7126406d846d0dea06ee37b81470ad9036e1d680c50376036c1dc41bb8a4e13d40268790836b0e8402687bc81b7149c298804d0a65036606d838501b206d405d8223037509e605085a88447036c06c81b5070a02ec28b846d0dea048c36081d7882a02844d88ac7145906d606d80d9112a06d40ddc6ed0e461b3c0be8542836b11a40fb87310a861b6a06cc0db050a14bc14280db112a053c28e851f07ea036425483b081b7149c0da8163009a1bcc39480db0f2106d629380ab849a24040268742807301d429682a70cea00e412c80ab074604be13c8027037502ae01c80ab04a21cf2055c2a10072075c28680c5015603b4145812f07ae088c30a40ab807209640eb827905520aac1d68965015609440da870305120c0a0dac7450e8e06043638415014216a412285c30c3e06d2055c965062a094439f873b0ce21d143a3841501550c6610883c0862b094436341d78a4e09640b181bb809a06ea01cc03906aa075c3918027009a0e8c3c841d780720d541d1852705aa145c01383a7007d036e0be80da82470eb437b40db8a4e0b54379803f006a05bc47886d480730aa415582a1018a149c1aa8163009a0c5401c86ed0e461e4439e870902fa04bc14488610d9e1e6410a81548073149c0b180c50a2e048c01c828b03ae224409787470dca0c643a2403981b6051c1b2841500720d2c37786eb0d821b8414488610df602ae51d86230bbe171420380aa869714a41a584dd06c10d9637a85290dad036e06d852906c904be097836e81b71bdc06d86e086cb0eb436c41238a4e058c091431587fa071c293835502c6013415080c5062a1bb43918791041605f41b781550d9d0c5606282a1038e0d54293816312aa048c1b782a905560d940a384150072145c0c0846d0dd61b04050815511e2091410785c30b82187c313843f097e0c54248845286cb0d9453d436f88120a2c440852304e6030c55c8a0104950d961aa852702c60eb4091c04d0a4e0b5437987290d0a1e7c3c08035024600fc0b786d486ab093414283c68633051c20a8215138620f451d42d38946124c2f741bf87aa0dfc47d41b5863210fa0d8c13b014225ea0bdc46308ca1bb20a4c027007d04ce3ae8aab012e24a2091c13b014223c42c680d502f604ca03cc72902c6013203ac07500f206c437e4079928a01d609183a306de048c2968149075a1cf401382d300ea06fc3c180790a9d01d601382d309f60aac154873b0ce21d143a38147082a20ec1f083d1036a060c0b98074836b11a41b2845f083506ce25784e4829305241b7854b09d214b401381b3030605cc16981b50aa601e60b9818309f6009c3c186890f86205c41685d70826201c4598aa113ae01e20dac52d004e0b4c211852b03690b4e27d89970f4a19740a382d2836b0aa415584fb004e06d40a38415007220ec1f083d100eb0d544eb848f0ca6194446185c50c3e01d43aa43558bd6293c32285470066025c2c641b38a5a127c1aa878303661e121aac4fb06aa153c2a9c1b30369153e27d86890f861d5c2eb8816893f14b427d8355093e14ae12886ea86ab009c4cb87a306aa197c2788a44893f11a4013842308be06d40a384150072106c1b2c14309f61d5c20a836510d5108e12886f488370aa415584fb004e1c9c02d875d0c7216ec3f888310c9e22cc4eb849f0846106c29541bf8e8e06ce01381be8267162c32285d9026505261b784fb0a5a009c0be854b08da1e3c3bf867f0f261e543ab8415142a175c41689d313ba25d40a440399352257401c4149829206ca2a5c3ad0245150e09d80a110f60b72294c03502fa23c225cc4690e450dbe1b784b901ee1b92274c2510dd90dbe25c8251106d06fe20a882c824713a4013804d037e009c091434d86de12bc1a644f7804e1d7432285e889d313a413c825909d313dc2a184e90e46145e23686e289d313ac28b852d09d214a437686f705e20f74470452988da14a43ca4543809a1e44299c46d0de5048e026812289ef149c27b8531074e058a298c24d074e240227bc04d0e5213ae12687428743149c27b83a109d5061e25681868a5b021429682d50a4e0eae1d583b502c60c7a296c52d122514be28f840507ea2994193452d88c222c2042c25b01091446013804c8a0b045404882768743013401383a10e360506235814089bb0a2c14486c2898b009c4ed42c180320b0225fc9a513e912f614387fa896726944c541d78516075a160c06b058104be145812e8177))))) (q (q (q (ReplayFast.packedGroup 6 0x5a41be875307d609441d9832702d61b044a386ce82d70a840298539098e09441d9816b031323ac376416b8542014c09f8753079a14e42638251076614ec207838505f20d3444388c10b7618040a2828f0df105a6128889d02c30ecc2b8413f802204fc0b0873082cb11643cb416180220504029414b802209440ef413f80220a84093c539098e1cbc1d9822e81cf119c371405380220a8402982a3054a1c6c49387f10c9e08cc05480d70ce21cec39f886f025e0f9c0738a4b149a272442540e781ce1d2a029c01100a6035e38d86770e8d014e06b812709fe13f427684e709de10d400882a10e361cfc39d8671015224bc44e853b0b76170c2e087f10e8a103c30088c9102615ec32788631212058c08d850f027e150452685f100a504fe273813f06a62274064413f818a0e1417680a909fe13f407d89ca824f035c33a8011054200e438d873f0e7619c401380a9113a14ec29c8745081e12dc1be8a910ea606fc36383e701f6046c45e81eb024e17ac09c8513093612f438141398152194c32785c50bf624bc0808862824f292c24585790c91046e089811b142503ee3a983e70152050c10b82ae818f176432780c681cf14e4263853b081e1c6c0738749125e16ec3008145031503e610f84e481eb060412a88c081af0a843a58539098e1d241d989ec81930d4450e87a2818f04bc061ca4b02c6212c52689d080230044022c039012500460088675049a0a8400882a3054a01142808747028e0f74025c8431075011644e853b0a72248c214824d0e8a0df445486c704b2011438182970096026e3a586e508de062a025c6730996130c10e806712c6012c25781c4808b140412c86e506fa22a4338873b0e7e082c04d874b0936011204dc3b3098e013639e84670e91011628988410a02144c32785fb0ca615f40a180770ace01340e780fb0089013628081af035a29641424011854200441a9804d0f4a051c04d86d101460a9a04dc04d0f4a0a0c13981470d020d4c15380950fc6091a026c0390f660d4c1a8889d0f460df402686d101460fac54784e71445013614180c30506229c1ac401b8a760f240934011802204ec150801b009a0d6a00dc01105ae051c0a18135027600e404d801b050610da00dc0f509420a8407c8265038e035c45e81eb03de0df409c812f14c2052c28c83e70b42006c30785af0b660dec30085a70bf60e6406380c910c6113c0d041398ca615f40b540fb87ce0cdc1c340f5854203d206bc6650d360a0c061c53904e605a445a409b838e00440a3813b054200e406280c2808b073c0e6800f008901562418a0080a701540f884d706260da2008c01107d6028c156801104ca00e40f382ab02360aa200dc265054209cc0d480f9039e07342f7800f0ad6174402980448023026c00d801101f60b842eb880714c204bc2ec858b0b6200e421b828301ad03ee1f384a313ed035e13282a104e606a407c85ef01ae1744029c05500a60ac207cc24d0e75035e06b85ee81eb1234049824d01cf22743a240d78ad6023c02284a1039d026e00d81c701ae0e4c1508039018a026a06bc01105c2175c403812f0bba187c00d81c7054200e406280c307ba296c0d8811f14bd030e049848d113a026a008c01b038e0a8401c80c5041600441c9809b827209d413980c3012604fc0b287970831024e126874e8023006c10581e7041e08040e382650072004404980d7025e146404d811b023e297415386230c36029c2ad87f711fe034c4e682d30ac60c5c01b40d78ca619442ad861f1352226c52d4093827209941508385018a06ec0da848d04ea09cc45e8161021a046c04a80fb027e00140de81c1016a019c07380f901ea0c9c1b880890052032c2c487f7100e145428c84ed090e066c1c640118272079c0e3826505420f741ea83e7037606d40c488bd023605840eb8275012a09cc0d480d7019e161c2c485b10fee128453080950a2613bc2768093071607a4008801503a107a63f9815b049a18520ebc1c7036a058404a81e882c304e41398161027204fc139409b825e026c25185188273099412c8138836b096437f413f916a14e204dc20b027e026c12c8666827f096437540998072014c0fb80310562026409f88e2831306d43c2401b8542075c0c485d70036079c170418987d6028c01c87f710da24240c4401b8036075a0c4c3eb0b3203c406b88a30311006e1f580a300360ab617085d70fee201c46f863e80370aac00d83eb01460ab4329864f0ab6167c2fd80d501e60e3c0388009066e27e2156c2ab00360fac051863f0a32237c2ff855b0b3e0354079807100120cec4fc42ab868213b425d42a987d6028c15885cd036216244d480d500e215ca153c86d0c36296a142c1bf0666212a0fbc9b3100a274a0ebc24d065d06d60da878c83771a6c346889d0d1106d644e87828363201c09787f70a2a146447f89cd09fa0cd42a441898e32061e388889d0e1d058e1f38982827f03042a685ce825f13fc09f4101855a230206dc7630d921c740c38a2f11810366119863481772adc2a340ab80e20f0c102818e8087028c514403f85ba0b6c09a8143040a026c26986530b8a040201cc0bb00720ea40218527015600fa05dc3af007101e607080ee807f149c16a8163007e149c03c40af927a1bda03ac04d0d8a0a1c380404d85060a0436140438766) (ReplayFast.packedGroup 6 0x130c1d48067064e1cf41b984ab119603e2093c04300a60a8429d840f0a7202a406187450ce62274215842f0e8e066c14582890d8e1c0c1ef88db0bae162430d893108761d2c1af84c30752258c39e84ab119a03e607c86e4818704ec0a3812712ca1f0c0a5828b0185049e44e83e88187053c28e8917064d00ae05480d5019e044c013802b124e08cc4be85bb0b8601c4409855104ee271449b402b807222f415884070056172c09385d680af11640b3405380061d3402b81470fa20a8429c80530fb60944161409993c21bf2029c4c70fae0ecc12880530f35015e02180a900ae0a84001802706fa06fc3a6878b0f5e1a5c04c87db02da030c0b281f103ce07ac2de868305c2175c2ef87eb0fee107c497820d066613bc11a87f308a215da0b2c0030f161ebc34b8039117a0ac420382170b96175c34181278c8a286a061c0430542000c3a680a90072015c1be80990fb605b401381bf0f5e1a5c3e8853b081e10a450980b9018609440f389850df90266013853b0a72103c2638a13017209440b340578542000c0b581470f921d3402180a9024e1f6c0b6876500ae059404c86dd0b120f7c46d405780061e2c34b80a900ae079c34182e10bae17643f5858b083e24bc06782350afd05b6054800312fa08544d74165828e000c15082650132162c2ec89310c5a1c5a04cc0030e9a00e43d786970152044c45e8217013226ba093c69904a218f429d85390dfa10ac26187ad0f62059438b404d8366147a021c04d032a010c38d837d054214ec20781270e5a051c128816d0d8a028c0ed887703ae1cbc05c84f91425076e0ef88331385075e026819500861c6c12882a103ad05b6026819500861c6c09382510dc61cb40a382a10a76103c390866d06fa03b40b681db042a11bc47182e1006217542eb85d90bba18042d8858b0c3e22bc1cb88d3065a10f427c8301079a178c449851f0a36159c52c871d153a121c0d6849683b71cc443b897882db03b4026819500861c6c09382510dc61cb40a382a10a76103c390872503b6085417085d70bb217742d8858b0c3e023c196843d087e0f341e783671126147c28d871d153a121c151899302da200a0edc0b905421cc40ebc87702cd073e255840b0a35049e026819500860a8438d8127039d059e0b3824a839f050439841cb8a72147c48f81bb829e147423d832683171d2c261807512c5010e126837d054214e429d840f03761b1c0c580430e8d062e1508539031616240e5418b8fee06ec36380a311a2062a0e5c1bb0d8e09641d986e5038b27ac39e41bb8536223c28e847b1115059e0fe8166809b0134395824d0e8905de491832700eb12ac0bb404d832a013403a871b04a225a4371407585422274396871b0cde1cc431e853b0a7210ac261896f06e612ac02f866f075203e428d87230dc6102c03a404d854201320d9c89d029e247c206404d809a093444e8747028e14e429d8a8b081e10ac21e86230bbe24c438182990337053c28e847b12c50136126874b075221dc0268418832b000c281873282d71f2444e87d0829710ac12140dd87be03c203ac8cf0d89014e23386fc802312cc2b740038072000c00887350cee1f4c3a7804b84a20ecc0dc400381ba0df4025802701520364001804b0cee0a8402980dd07260df43af82510dee14ec01380a9037e1a343c2868f0f4a00e43a981f707d622f436c81e703d601d438881b7050e017c55d843080eb1d4c1f583d5015207dc0ba814b05a623042b585c30b82204c432897f0395012e001801105421cb40a383dd00ea140402540758022000c396805300ea1cc41ee814704a2077c24a407580a6004438e80030e5a03741be82a10a7614e420784c714ba010c39786190c4613e430085df115e02e412886e3032a277c03a413f88c21bda06ec00301ba19dc09f805304a211da0a5c0a900721eb40a58135028628da0b2c373045206ca0a5c17504562164460413f8006037433b82a100a60044062838503b2094449f86f6823f1d4c1e680a90fd61fdc403892f09de13c4289838b090e066a06ec01100061cb41ee81470e5619b43928385018a04fc0ec811f0a020a8c15289e70a2a194c32786510bbe156c2fd861f1386101c01e8a6d107209dc2b080dd11a5047e33a8011018a000c1c2872b027e076439683dd028e1c94029803902ca047c0a582e10bae201c0d8812f14bd05960a38a5d054e188c05185df0d8a24c453b413f802219bc02982a10a7614e431e842b098625bc1b98011054214ec20780030e5a297430d88070c46177c1ee89c30a32080424384e481b3140406c40c3854219d445e879700d224740fe806680b30d4c0644003827e014c1508385018a05ac0dd837d0a7614e42078015000601640f082a30cea030c1d9825102ca11ac3764165818a0e141be8015004e02a40e082190c0622bc05c81648187135454a4015804e0bac51082ec8007009c05481c106fa06fc1c980390186032430386030b8a1fdc20f88c1125e249c43182350562005400185ce83830e4c47e895d130d030e3a983d501f6030a0dfc11f023506f610c86030289030e01c88bd01861fc449341bb82d60a8444e805304a211ac37a41b588d21e4a0d4c1370bad030e2ec864f018506863278a4c8227044c0ed416b80a605ac12885ad0df505ae09f80a900a60a8449185390986)) (q (ReplayFast.packedGroup 6 0xe421a83a71106015409a871b0e7619c439f86c70e7a1d243a280a906fa0bfc00885bb0b861804409814510c60ccc1de837b05e6184430786450b4213f42794011815219cc49386750022103c50e82e50c0501561d388830e361b1c39e87490e8a015c339805480af02a42e188c91026035418b886280ab0bfc05489270cea00442078a1d0c0e180c2ad89ff062e035201ec24d007a1d32028c6fd04360ecc0c980fd0f3500f61268051060e015402b800309aa1cec338873f0ce61d1c0a383dd10160b7427384fd09fe28442ea85d70bba18a43fb880710da23fc30f803d0a32029c19a8a5d08821fcc2a0840f0be214dc29d84b7098e0b243a48069031a27bc22b4055860e065c04d83b30e7a065c10d819315790146183805100aa1d1202bc74b0e8e08540a383dd092901561d480030e7e1d1c39e814707ba00d416e8a430bae17743fb81b10c3e00f42c181110181014e2638a9b032501461d38744808723bc41c40118a760b1c16487e706ee0fcc29b84c3064e10044dd400d82c604bc52640038086004401c800d00a61cd40018233133201ca001c0510072003402180530e6a1d3c05180030fbe1d9c144871902761eb402b4051801a00e402987350086028c008837d00061f7c150851f079a014447985ff0466167c3b383ef0029014e01c800d0125010e00680390dbe010c008837d00061f7c15080530e6a02a402a828b053a1c6401c800d0ece249c3f885d90e9e0044035814700e71f4c1d980410f3901ae01c89b900af094437f40558a3e053c1e683f911e6022c1198ab90ecd014e14d888f029e0fe423e808a808700441be8039000600343ef851d0a360a6c14583cd0e6a1d9c054802b846623ca00ac13b014603c2008c00d00721f2c0088251075206e2008c0390e9e00361508385018a010c01380a900a614e429d84b7081e00341c9837d0382046c00a8011028e257c015801f04a219d41518927046616ec2e185c10fe223cc503858d1332180440988650bb20f341ed83cf072a0324431851f0a360c3c243806b00aa00c420389890dc101562a8880310962714549402b801a010c15080530a76103c01380a90022051c1be811b0a721cfc02a802b0cea0a8c49382330b76170c2e088f3140e16344cc8601102621941e683db0d8e0e54431851b053a0c3c243806b0e05015628f891f033500ae00680430542014c29d840f00220df429c805708f600ac02a40578a76103c1be851d0516015608586c68057222c4494011801a0df41c982a1008602a40018385018a004400f8675046623cc1e68072803f14ec4fe80568023010c029800d00220b5c0a1813b01520df4150853b081e009c08d81c10e8e1cfc363892300aa22440b78403053a0c9c33a851b0e060ca415189270466121c2e082f70302219401540118086003415080530a76103c1be80a9004e046c1c98a130172004402b86750546249c11985bb0b8617044798a070b1a1804464881310ca0f341ca80c910c60ccc28f851b061e121c035807704a21bdc38889b3095a161400f40778a7211ec491807702ca0c9a03bc3b30e1101ae11c82d5038e0a7c07682c100d606040e9406b80e2082c0c740578a721e5c12880568023003402180a906fa009c15080530a76103c08d85390e8e248c0c5805512c60ffc0b2851b0e06121c0c08211118216a400885bb0b8617040f58601102621941ca88d103a61174035801e80ab14e423d84430a3500461ff851b090e03d2006c2a100a6010c0018385018a03e402a867505460a94008813b028e0b5c00687c30dae100c039c251033100360a381430276249c2e088650b86204c46485bb0b8e14e429d889d085610bc34687a512ca06ec03b829d0b22061c0c0868f0f4a1a3411980a900e60c9c23d814b0a3603441e68ac111e60e3c21c800d035a195a039c329024e102c068851b04ee121c000802b944a074a008c04300aa19d449385c110ca170c30f8813119208cc15282a301f20a84029853b081e02a41c280c501862834412898705da01cc1e683df07b6147c28d848700562624008870f0f46094416089610de90046150853908f619d4207842b00220c9a015c0a9130e269401540118022179a039cac108760d3c039827680230ca415282a304720b540e3829f01da073c20587ab0a360b042438181024e074403881af0021030e06181690f8505961ff84b10a35030e44e8675124e170c46480a9018603520a5c47b099e146c03383cd00d22b0413b412781da0ca420582c11141030e12883a9090a1bda02ac0f900a6010c05482a10186072c14480550e1e09443d686f480ab0e1415080430152014c07c80c302d2072c145853b081e14e4215814b024e01541948203064d049e26e83df11b6044e30d843c80ab014c15080c3008602a40b282a10086014c07c814b00aa072c14580c30a76103c05486db07be2b0446d85890c36044c41280d508760304039858304a216dc37d812706d5015629d842f0856072c144828b0a7202a426183270956146c1e688db0b12209405c879700aa22fc323414b8542014c02180f9018605a40e582890296061a0b2c2111461052e12883a90dee1e54093c175130103e60218053054214ec29c80a9024e19d415189270e8a1cfc39d86710b862274215842f11921d1c0a380f900561d2a07cc6730996) (q (ReplayFast.packedGroup 6 0x132428f4099818a0e1449385c310260bb42dd8601004e016447e87f10bb223242e382330152000c04c8147104a283410682d900e2026c1be80bd017e0ccc5408205040e1b8204dc70f07861bd204cc0c5070a249c2e1881305da23242dd85c70152000c38886f713660f0c09a8098811f249c2e18813119216ec2e38233015214340018385018a0e4c047898705da0f3447988df06fe09ac2e48825019e1e943e789d501361c42053c28b058a072a047c51f11260a7433a89270b86204c46485bb0b8e08cc1c980a900060ea41288411028e209410685c904d613b42f68a3f0786112c376403580ee00f404780a9018a0e9c36b801f0d92249c2e1881311a200d200fc2c5003d023e21a803d0152009c008850d070a0314448816f053a023c33a8927046616ec2e1860110260e9c05c837d05da029a05cc03d124e1fc42ec85c3102616ec2e3843501520044286800305aa1a243d187830e1e2a14055c2d9013704d40a180998466026c134826b035615cc2ca860b0702041c479408f802205bc21a8077007a02a4013850d011e16ec2e185c11026189c33a8233074e02643c487ab01561f1a04cc3a702de19d411986010806146c2438891053a10d405480270a1a094404c888706fa0b7c053c059014d02ae1be80a789e6026e284850b01d10266201851b094a073c345832702ee21d4212815306ed023e11c892701b501de01e8011011e1b1c04d83cd00ee02a400188db0bae026204dc0770006224c049892f0fe2176404cc8170e8d01de16a840302de146c0498077125e170c40983b3015206d40c28862811f1b1c00882d5011e026420583f901361d2c19384c313c62a6429c409b85aa023c3a583a907f2102c04d8327098612944f18539085e1fd4167837903e6138204dc28b0a3a1294138409985aa000c008803d011e02a4013851f11260a7433a8093124e16ec2e187f10c02232440985d9013201643a38147141a209416c874506fa218c05f89fb0e060bc4055409980220b543a588930a36073c2528327098210ac1e584cb0a760394167408f8e96100c28d816f039e12940478327029a109449182cf099614da03bc89d084e01dc090853703fe0b3a049c2330e6d023e201851b039e12941938425105614da03bc89d084e0e943fa8537088a136404940698006282433a403d807a02640a08099007a01dc39681470d8a004439881cf04a2067c53986e305161c7403483f912de130c4f18539059a235421840698e620944371800304160b642ec858b011e175c2d885d50c021c84392866f0a36121c236817908c21c8c0e6872f075206b40d58877098e216c39588750a6e0bf41be8069081e200c1cb4077807a1b14008809900ee1cc412889670dc501de201851b0cde01da04cc03d0e35024e19f835680ef073c252896f084a14dc26584d90fce111201ec43700220a6c447851d029e0fe423e8326806b0ecc3674011800600f40088733015200d43e881470e9a0b742eb87eb04a20262039c37d004e000c16e8a0900ee175201ac74d07661e6c128846d0df9004601e8385018a004401a803f0cee02a43c287a50d1a01cc0ec80930bae1fac3fb8807118224bc0b184f1140a078a049c6770d1a1e943c2800305ba0b6c09a8209018e0ce43f885fb125e13c408085ec80e700fc33b80a904a21bdc03985d70fd62782039c03f0cee094403986f680ef19d4300809280e719dc347868d0f4a1e1405480030ea6274c16e82db07aa0f9c09a8201040e0ce4425892908e213f43f8864f0a26121c27284df098e132c3e684670f2a0dd41b6887500ce013e193842d0a7500fe001872d028e202c16e85010bba19d430f82c51086297201ac011007a00fc03b803504a201cc2eb87eb124e19d4162853b12462474266853908520c9c268806706e21fac46088870c76013c08f4073807e01dc00182dd026a0b6c12880a9004e1d4c1ea83e7074e029c0e0809b137e082437786eb00e5026e12880b8806b00f4008803f00ee031401a85d70fd6249c33a82c5113a14e4240825106ba059c0fc8a96806b00f4008803f04a2000c01a83b3013502e637d82070655026e3cc89bf0dd900d600182db05ba01dc128830b0ea60e9c1ea83e70136029c0bd8034814f1f1c4df86f4813704d43c387a70d221f543e2820900e701cc52640778e6211a4120403f8436216c12883b300ee009c045837d007e17542eb86010fd6249c33a8093858a14ec4838166807f1d4c1f383d5004e02a40e084d500060b7416d8135028600d43bf878f0dda081c19c884b0272275a01ac03f006a1e9c23386ee806b0df401a87f7089500fe3c384670dd500d62c4800305ba050c09a82db0ea60f9c1ea8027015207041be803f012600d410380d10672212c05e892909fa2aac2e188130bda0bcc27b40938c56009c05481c10df21fa417f81e4811709441d3816080ef1b8c39783b308ce1c8a039c1390671004601e801101ae0ecc006406b898e2a6c22d400d80060b5402b83a70e361cec338873f0e7a1d2c3a2821901f6175c16e82db026a0824006813909a5015e10d8193098e240c43b845b0fda06441648a63059d004600883b301ad004600880d700ab000c01c8435074e1c6c39d86710e7e1cf43a4874b0e8a02a410c81bd0ea6175c2c4899b07aa0f9c16d837b149a04e4308401181ae) (ReplayFast.packedGroup 6 0x814401856f00b608d42c885a508be1d2400e84c714c6057c29b8431035a07241dd8078807b0c6438d40378d8e0036001800d006e029c01e867504a21bcc37086e30466221c11e80418fe2176402086fb1262048a020c3af0dda117c37c8053020900de01b800d04a21b8201bc00d0a4e000c02a86f30dfa1bbc375866709420934371804b0dee010401b86fb0dea0ebc02988a48097000c1114037809600da02ac2510019010e188836a806f051c01b8043138500de0a38027041e081402a80370b761fc430085d90c9e0b742898a3d117a13b450b4055828e009c27784f10a26192432986010bbe0b7451e8a17117900de013823f047a029404b817110061d5429f84170aba00dc02a8512806f192432986510c02156c30f839d01a610fc1888036809708cc280851311861924329820f040a171c2ef85c5021e20443ff856f014a025c44240418936084449888c30bae13bc27f87eb100e08fc0528040801b1c0c001800d007a0b543a1871b112a19d41d181810ffe1fc42ec803512621d2c1d7873d060a117c3a48877098e298c16781fb08b500f6447840904b21bca006c03d028e1d3438184190e36012c00682dc80ab13fc020ca610a26146427783e10081012e3a680030e861c0c150804b0e960ebc39e804d90ee2af2025c4a1126208442eb88c30fd613bc40e40438bae27dc46186830fd60f841e884ef09fa01062f5823f012e02ea01fc0030e8500f6001803591321d0a006c5d70fd60ae2001c00d0072000c01e87d3028e0b742eb87eb006a1bfc01f89bd0e6900fe0068044806b094401a403d801a00e40258035807200343a7401180ce0b243f2400d802204ec00180c5001a00d4021803f007a094400f86750082013439581df06fa022a026c13b00d10106001872d03ba015a01fc00d006a0044051813b00060944126803f0d1e1cb437b8411009a0f0c42d871106362434531821c807f031401a804304a20044051813b00060f7c01f802711b62b042eb86030b120b6402c811d01aa01c400f86750056249c1be85c30dea1564103813104ed00fe020800d006a010c126803f0022094409d80030e561b8c399837d011619bc100820b0e0212b428d84df09ca130c19e837512de21d448f4041806a0314021824d00220f7c12880a30ae2007c1be867500560104391404d801a00d4021824d04a2004409d872d00e61f0a021c035001a0044021825100a600f402683a90135014e42d806b098e0e7c124853c809b0ea41ef80a30276000c16e85d70bba236c30f81250e61010e01a825100a900fe33b803e807b093401ac00d006a0044051813b00061d1c1ef874500ea0b7201ac035001a0044051813b000600f41d480430e8e0f7c3a582dd0bae177446d8aae808701ac2638053034613040718446807b0044026803d04b20ea439e83df0276000c02188cf0df501360068011007a0ea412c809a807b00d412c8052806b00340088003007a00d43a387450e3602b43fc8816806b1d2412c804d001a004409d8003070a00d4191840f013202ba01ac0030276028c01a809f011d026e3ca86f70cb61f3a04cc3df107e0b72026c2d5018a00f40268263018a00341c283b90616065c00880a30276000c39d86710e8a1c6c3a38999015a08d411b85ff0bbe17142ad82d91182035403881830abd013601e8011009a1d243828259001a004409d8003027e1d14372870306fa082c045c7fd12b50136051813b0006013202ac3a91149013601a874c807b0ea455e873c802b06a416e400d8022028c09d8003018a003401e805504a20ecc045804d0726007c33a801500821bb4391821502fa08cc42a408b8436216a02bc083124d01560268393007a003400880c504a20ecc00f86750312010605182e700821b8a028c0a314f90136045800c807b0934006401581461e6417386fa801b0044006801507660e9c3a280a30276000c39d86710e7e1c6c39e874b0712234405f85ff0bbe171416c820914050056006825910510036006801105aa0ecc02680150e3611fc39e401585aa01341d980a30e8a1064173873c801b00f400a874d0766003402a401585aa00f41d9801100ae0e9c3a68883014604ec1f5874506fa07043a4890909761cec38d873d0bfe02fc05e802b11e60bfc2ad859f046a288c53f8a6f002900f600880a30276000c0288259011e02643ed83b3042a00f43cd40998006004409d80a30069023e01a86fc80a3028c1d98259074e01441f584190e8a24242ff855b038900d61f582dd006a0ba42eb407780ce21d4268853880eb2a0c2eb406f911a0c72026c89d084e14dc0ff884f009a0b3c1d2812903e9013603a842713c6227419383f1079609bc28f403d85b220144f54035833a0b72008c03d015200440018385018a01dc01a808f0d9a199436c896501321b6c40b80690bae17642ee82c5003e1fac2c5861f0a76013420f88c101aa103c26e817f02e201bc51d83c30abd026600180a904a21b041e186c310c212b426e851b0d920f34493823311b623cc2dd858909da0dfc1be85c7104e2092047c03500ee00f4008850d0006029c0478675124e1fc42ec881701321c4414e84330a3a147c1fc82ca8133000c49387f10bb2205c34687a50f0a170c40985bb0b8e02a410880aa811f004403b80a7006a00f42868675011e094404c829d0a3a)))) (q (q (ReplayFast.packedGroup 6 0x122036c8b9009101ae22a88a480d31c4c024406590b60122031c4551465017643b804880b7298c024405983260122012c90d0091008e2248048802f131c024400b88aa0c22002c05b00b20994339806500c6009401180050a4e01a2002c00b000a17d431280590ce60194031805d049a19bc12982510c4219a4001885100da18bc0a3881b0fe2176416e82e113720a8410a866b0a721a5425684c30a36248420285e08017002c02d867a8017001401c85f500d6188434c8673049a002c33780050c42005c347806d80ba01940318003075a214200bc0590ce6005c150891c802f08cc280867d0d02005c40b85d50bae171c3f5880704d204cc289847512e501ae129867280d30b44125405b849e19ca02cc67300ca018c02e8025000a008c3ac87970d3a092c15980390c49015e1498aa680ab08cc4cc405187ba21ba026c8ed0c9620e2024c7490092093c3bb404b921e2672024c0490f76000c35c8261076e2292024c0390fb2012437c83af0ba501260cb826100121ae2020c13d04f100ce1a382fa803b012405b86e90066094c35580410ee211b400e876b07661dd2020c0b70dd20ebc321403f898e2a7a019c239016e098c1d580b70ef205440198040803b11b43b5803f07521fac0628435070a093400e871e807f00cc3bb86030e720e1421a8779049a1c7c01f84c7153e1d4449385c310261de41c2824d0e3e00fc26380a9004e031433d8a630a6e01dc20780530ee60ee41be839510c601f41ba82fd05de020418e40498e3e011e1268738806711540198738803f09d40ea827a803b00fc3558771003e0072021c5bb0c022872020c1930eed00fe0a4877c80030004365403d827a239a000c13d07d6028c3b68769007a180c2c4861b0882208401f85ff0bf6167c32780dd01e621c453a812f0a32145408c806d0662139c27684fd0bde16842b585970be6183c07084210002024402380cd0736126c021403f81460fac1c780510ee60ea40f6403d8fee201c226403786ea138a01ac233103900ce3bb846104a21ba200ec0a913e1005601c87c100061afa007c3a306090036190832509690026001800d0016003c37986ef0dd6199c42386c10276005437d801d05320a243718675014208cc02c86f5075a1bdc11f897d0b1a170c3f88209042e156430f85d907a60f8c40b899f10960a8428484890a72002429d401d829e147428f84a907ea24d200ac4ad0a360fec4908405126a130c4f18539025a0e8c218400f84a20034005801500ae003c42383a3145619d404983ad12ca1d1c00e851b12420f34202832708e21d1436380a10e7619c439f823f12fa170c10482170ab2187c09883e313e5007600a800b001a003c423805714560eb43a38965012619d424384b109520c9c1dd86c701421cec338873f047e25f42c685c30fe2082410b85590c3e17641f18817133e0a8442585390a761424004c4b7081e11e451d8267031e0024077401580160034128800f0e9612b4112851b1242137c2028740801f094401f400b802a003c37186fd001619d401986c1014204ec02c86f50cce1bac377800d038e0072019c0150dfa003c37180590dea002c33a85010cce1bac377803d001a071c07680410dee051c00e8035014a025c15182a5075e1bb401b804b06c614542898a4b07a20f8432685ef10960b842b580330bb6012403d403780b200f400a83af060a00dc37d885b1149003e12680368017005437e86670dd61bbc01e800d038e149c132803700b21bd412686e3009a1bec32085e50d8204ec050800b0ca6163c525851914a613bc1f6823f0bde170c3f8856b119215642ec82dd05c2003c02a80ca809b0b141d78539098e2292005c13b0bbe002c16e40378dca0056128805700b2005433a80930082013439d86710e7e1d343a5874714221d140a38037006a0284052809705460a94025858e809b010402b80150cea00f41d7873b0ce21cfc3a687470e7a051c01a82a1009901061d6803c802b016c01e83ad12ca015c363874d0e8e02841f28041108a005202dc849001901661d1803c806f051c11f87f10bb219c44cf873b0e7e1d3401b874a80af094407b403d80ae00fa00ec035007a007202bc00301fd003e0508057017a02fc02c82e102aa175c2cc87eb026e08fc1f68235001d002e05080570bbe002c52482e080b3082410b88bc80af2044152802f12fa1fc41f683d9034101561048217117a045c0778009008d002e05085df0b8a156c2cf82e1048a08fc0658209042e08d411b800b117a14fc08b856501e203bc1f68046809708cc01386490ca6171c2ef85c505c208f410b856f0eaa16440ae84f304da0e0c06f403d854a00f2020c0a107ca04dc089400f8a921fcc2ca800f00f100f62808027102225f43f8864f0a2619341c180d8806f2044017897d0fe20f841e881a0806b08cc28082dd0baa175c2e387eb100e09a413588110ffe21bc289815d08ea02341df80a50c65007615282a3046625f43f480710b19003601a801d001a00dc36086e1049a1b8c05088870082091201bc251003900d600180ff003900be437881510210076372801d006e096401e8702803b0034363870304b204ec00187430e7619c439f874b006a1c6c1d7843501420e8c39e87450302091447885bb0b861fc40178033119215642ec80cf017a02fc02682a105b2) (ReplayFast.packedGroup 6 0xdc00e83af01ae005c065800100b203940478003034e0c72001c08105de128401d4001801a000c06f80dd000201e4027800480030edc33a8001018a08cc01b80170006037406f8487075e009c00684d5003a0204193850107761fbc06586490ca601242e389950b8a043421687ff1022206c29d817314f2002403982a10d660194135400389ca01d405c83af002e003402c84d5006e0edc08682010002031400e808104c6034c03d80030cc21ab435980210cea007c033801a80430f74028802f0ca602742ef85c500961ffa001c0031386175c3f580210daa019c40d8674804302845074017801a016426a8037003a22ec06583b70092016c0318017000203e406d80f301d2031433a851b01ce034c131807b0086247c0a38003064e12741a180a1063a00a411d4017801a032c02483b7006e22ec1d7801709ca0394128804c802f00dc2558327085a14ec166804c801b0ebc02c803700be0edc1d480450042003401f8069090e12ac1938017004a018c18e82ef006602240558ab5017a0a2c0628675030201c4229401789aa00dc00e8059075201141db800d00d212ac193805f007e0ebc0108061040208b426d80d30a7214dc15083c900de008c07180170c8e09340218675018a051c041881a80df018c5434069801a00841d7806900c601ba01fc07501b61392006c3af076e00dc01084d5003a0ea4060805f00b2003403a802509ca018c243831d08c20bbc004803a801b135401b801d00b20ebc1db808100420ea4060805f00fa03140c0800d0152128404286b300760df417784c5063a19d4026800b007d021601b84d5003a023c04d808c81031af400187be801b0ebc0108321001a021c031886880fb0ebc1db80370752016426a801d04b213ac00186a108c201a400680ba80771af435983dd06fa219c1c340218102009426a8037003a118402f8061004200ec0694059813e01642308059032e026404b40778d5e000c3c8405989aa00dc00e800900b21bb413086ae80b3117c26a8037003a002405280590d4101ce33082610ccd003e230800e806f00dc023c24f04ba1b9201bc091008e0aec29c8077057e01cc01b873c808f0974127846d0dc9011619280c6807b00f437d400184ae01142758001008e096c05a404d8e7202dc3a1400184ae000402284ea8003000400180848003011404580d10ee227a403e80bf00021dea022c08b008a025406c807d014e02fc33a877b003a0344365813d07ca0ebc026876a812b02541c880f6812b03dc28f80b3012a011404583af04ae0074068877b0d961dac1b18259027a0324374861d1195011607d804481ef03dc00340fb84b201b412d809b88c2034a045c08b013613aa045c0fb04ae000c00e84d504b2022c37440fb84b60964350809f12a5030e04d8014817302e406140f988e6030a00fc01f0185015e02b80c2801b071c00640f790fa030a07ac85f018503ce43080c281df1494061407580ea030a074c8790185019e03380c281cf0a7406140e5838e08c2071c1c70385037e25380c281bb12bc06140db895a030a06cc281018502fe14b80c2814f0a34061408b813e0562032c09d0b25010e127808b04a21a8435580390d7e029c35d824d001e014c032803f011a1a9435986b505fa1aa420780270086206a053c2510c61022e12884610d4101f614c80c280e3200401a405980ba023403e80a701160cfc038401780b2005c04383a9076e027c29c85370636016c05d80bf09c60b8c03a81f304c600343da82ce81830c2c06083af01af1ad400187b681ab1bf423683af0f35034e00486a081a3096c35540cd818a1cd401c80d2818b034435280c50e620edc25c40c5818a1a9410983b702a20352062c0d70e3e000c39483af0e461c7c00480cd0006031439440d784be034435240d58e46039c04b40d181a21c8c1d787290006034e38f824f0e35034628b80cd84ba023c38f40cb8996138c0f98538818f130c06389e2810f016c00b84df00e6021a064c3e511b1031e29c812d0151030e06380c300062642061c0c30e190316233800e8187031437083af0185003e0078096818f1a8c1298702818b097413087070d4600e40478718818711b438440c1876e206205fc3c5015102f61fc888e8177023402d80a88173089427240a3849e1d0a048c461002d01f6048853500fa138a04cc09f01460c12025c099009502c604c8504808f011c058824d016f000c353409980da0264392846104b21bba057c435081902b621a83b8815710d40ab40a9886a10c2048c4290121029e2128090814b0ed404840a3874e024204fc3b30121026604c846104c21bba04cc6b1013e028c3b68099000600243cf8467075e1e3a051c25d08c21bba04fc6b1075a0ecc3cf878f0006119c3b6825d0ddd026e1d68090801f0ebc00740998132026c01c882e8137026401c845f0f3a009c18f83af0029026600e800708ba008a04bc06500b1024629082f5027d023e0cb8008811b005c29b408b802e021e29c853709be021c096807903e601ec167403d832e097413087790d7600e400487dc8023105401e4005800a0042036c00500d901f6002821e80f7001443a4079800a0b2203bc00510e501d6002821c80e700141104067800a06da024c00500cd004e39c86c700261d2a003c005000d00fe01f804880e3111c024405380a6)) (q (ReplayFast.packedGroup 4 0x1c16a86a700261b1c13e82950cea03ac3a6400b85aa024c4828012800f00241278257019a028c00380030d4e19dc3a640078006093c3538257019a000c53c80a30012001c33a80550015001e004813d0146000c12b80ed019a29e41ef804704ca03e413f851f056a060415e834911ba010456085c3015e162400c802d0ab2204c1dd80cf01e20bb4003811501c2056c2a2400b801204f41ef804704ae033412786750126249c01588e911b616ec2e184ed005a00c42c48559019e03c4098830d01ea171c0c081ad04d2057c0f780b08013027c004824f00161b94004824f07ed0026001800109aa0022005c0030002135412e800981860072002c1750205000e13083b704be000426a801d007206e2000c0050006000403581510006098404b400584c2000e26a8037003a000c000807708be000c01b800100b202b4029804c8007000400186af08be22c2001c4d5006e0074047800f01a5000601b83af00020dd41b683b7000601ec0264003923614e429d8327099610b40244001876e135401b801d075e005c0408001000619d425087ef0ca6171401a80c5049a0132001c00d075e135401b801d00f2001448d805d0a7604ac216842f00160edc193800309ca0d1418e809b006e06940264003801a01e402e80050a7610bc00583b709aa) (q (ReplayFast.packedGroup 2 0x7401c885d00021354002801d0072000c1138014800b001426a8001049e097412b80cd000e03b400582d50e9e004c148829500fe0352002c007001a0ebc0038003049e0e8c0238257019a002400086a70e9e1d1439e8011000a1d340778057021100360238939075e001e12b80cd049e002400184d50146) (ReplayFast.packedGroup 0 0xda1184000845d0079000600084d5000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2165092 : (runProg 6 (evenMask 217) (s2165092,get4 s2165092 0) p2165092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h113 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2165092 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2370,Z3716⟩,⟨(R u71 Z366 71),Z1531,(R u113 (R u101 Z2738 101) 113),Z3919⟩,⟨Z696,Z1788,(R u57 Z3112 57),Z3999⟩,⟨(R u50 Z882 50),(R u57 Z2074 57),Z3425,Z4085⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1217,Z2406,Z3763⟩,⟨Z452,Z1553,(R u50 Z2771 50),Z3940⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R (R Z3208 u125 125) u128 128),Z4020⟩,⟨(R Z991 u28 28),(R (R Z2222 u105 105) u123 123),Z3477,Z4115⟩⟩,⟨⟨Z264,(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3854⟩,⟨(R Z519 u27 27),Z1590,Z2829,Z3960⟩,⟨Z774,(R u101 Z1935 101),Z3318,(R Z4040 u27 27)⟩,⟨Z1067,(R u37 Z2291 37),Z3568,Z4139⟩⟩,⟨⟨(R u71 Z321 71),(R u124 (R u92 Z1440 92) 124),(R u52 (R u50 Z2651 50) 52),Z3895⟩,⟨(R Z625 u5 5),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2909 u128 128),Z3980⟩,⟨(R u65 Z843 65),Z2025,Z3353,Z4060⟩,⟨Z1129,Z2343,Z3620,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1191,Z2374,Z3733⟩,⟨Z386,Z1535,(R u50 Z2754 50),Z3923⟩,⟨Z702,(R Z1817 u97 97),(R u57 Z3123 57),Z4005⟩,⟨(R (R Z916 u66 66) u114 114),(R (R Z2140 u44 44) u58 58),Z3433,Z4095⟩⟩,⟨⟨Z141,Z1224,Z2418,Z3784⟩,⟨Z456,Z1562,Z2788,Z3944⟩,⟨(R u71 Z748 71),Z1905,Z3230,Z4025⟩,⟨Z1023,(R u124 (R u108 Z2257 108) 124),Z3512,Z4123⟩⟩,⟨⟨(R Z272 u5 5),(R u92 Z1372 92),(R u121 (R u113 Z2529 113) 121),Z3873⟩,⟨Z551,Z1595,Z2839,Z3964⟩,⟨Z778,(R u101 Z1939 101),Z3324,(R Z4045 u27 27)⟩,⟨Z1079,(R u101 Z2317 101),Z3593,Z4145⟩⟩,⟨⟨Z334,(R Z1469 u30 30),(R u52 (R u50 Z2659 50) 52),Z3900⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R u1 Z1666 1) 37),(R u57 Z2921 57),Z3984⟩,⟨(R u113 (R u65 Z856 65) 113),Z2033,Z3375,Z4065⟩,⟨(R u7 Z1139 7),Z2347,Z3663,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1197,Z2383,Z3753⟩,⟨(R u1 Z398 1),Z1540,(R u50 Z2760 50),Z3929⟩,⟨(R u7 Z710 7),Z1825,(R (R Z3179 u58 58) u64 64),Z4010⟩,⟨Z950,(R u108 Z2156 108),Z3443,Z4105⟩⟩,⟨⟨Z158,Z1229,Z2430,Z3805⟩,⟨Z478,(R Z1579 u27 27),Z2799,Z3949⟩,⟨Z759,(R u37 Z1909 37),(R Z3235 u64 64),Z4030⟩,⟨Z1041,(R u124 (R u108 Z2265 108) 124),Z3528,Z4129⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u124 (R u92 Z1429 92) 124),(R u50 Z2560 50),Z3878⟩,⟨(R (R Z570 u28 28) u44 44),Z1603,Z2850,Z3969⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),Z3328,Z4050⟩,⟨(R Z1101 u30 30),Z2332,Z3612,Z4151⟩⟩,⟨⟨(R u7 Z340 7),Z1487,Z2700,(R Z3905 u27 27)⟩,⟨(R Z675 u30 30),(R u50 Z1726 50),(R u57 Z2928 57),Z3989⟩,⟨Z869,Z2052,Z3385,Z4070⟩,⟨(R u7 Z1149 7),Z2358,Z3689,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1205,Z2392,Z3758⟩,⟨Z444,Z1544,Z2767,Z3936⟩,⟨(R u7 Z720 7),(R u52 Z1837 52),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4016⟩,⟨Z976,(R Z2193 u44 44),Z3452,Z4110⟩⟩,⟨⟨Z185,Z1288,(R (R Z2456 u44 44) u64 64),Z3824⟩,⟨Z493,Z1583,Z2808,Z3955⟩,⟨Z768,(R u37 Z1913 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4035 u27 27)⟩,⟨Z1054,(R u108 Z2271 108),Z3545,Z4133⟩⟩,⟨⟨(R u7 Z316 7),(R u124 (R u92 Z1435 92) 124),(R u113 Z2633 113),Z3882⟩,⟨Z602,(R (R Z1627 u28 28) u30 30),Z2888,Z3973⟩,⟨Z810,(R u101 (R u71 Z1997 71) 101),Z3337,Z4055⟩,⟨Z1124,Z2339,Z3616,Z4161⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1498 u89 89) u125 125),(R Z2722 u49 49),Z3909⟩,⟨Z683,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u57 Z3013 57),Z3994⟩,⟨(R u50 Z877 50),Z2059,Z3395,Z4075⟩,⟨(R u71 Z1171 71),Z2365,Z3708,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1183,Z2371,Z3718⟩,⟨(R u71 Z368 71),Z1532,(R u101 Z2742 101),Z3920⟩,⟨Z699,Z1799,(R u57 Z3116 57),(R Z4000 u27 27)⟩,⟨(R u50 Z884 50),(R u57 Z2076 57),Z3427,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1220,Z2408,Z3764⟩,⟨Z453,Z1555,Z2773,Z3941⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),(R (R Z3209 u122 122) u125 125),Z4022⟩,⟨(R u92 Z1001 92),(R u124 (R u108 Z2252 108) 124),Z3483,Z4116⟩⟩,⟨⟨Z267,(R (R Z1313 u30 30) u58 58),(R u108 Z2462 108),Z3861⟩,⟨(R Z541 u73 73),Z1591,Z2834,Z3961⟩,⟨Z775,(R u101 Z1936 101),Z3319,(R Z4041 u27 27)⟩,⟨(R Z1072 u69 69),Z2299,Z3569,Z4140⟩⟩,⟨⟨(R u71 Z327 71),(R u92 Z1441 92),(R u52 Z2653 52),Z3896⟩,⟨Z628,(R u92 Z1637 92),(R (R Z2910 u116 116) u128 128),Z3981⟩,⟨(R u113 (R u65 Z847 65) 113),Z2028,Z3359,Z4061⟩,⟨(R u7 Z1132 7),Z2344,Z3644,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1193,Z2375,Z3746⟩,⟨(R u1 Z389 1),Z1536,Z2755,Z3924⟩,⟨Z704,Z1818,(R u57 Z3124 57),Z4007⟩,⟨Z917,(R (R Z2141 u44 44) u58 58),Z3434,Z4099⟩⟩,⟨⟨Z152,Z1226,Z2420,Z3786⟩,⟨Z457,Z1563,Z2793,Z3945⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),(R Z3232 u64 64),Z4026⟩,⟨Z1025,(R u124 (R u108 Z2259 108) 124),Z3521,Z4124⟩⟩,⟨⟨Z287,(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2532 113) 121),Z3874⟩,⟨(R Z567 u28 28),Z1597,Z2841,Z3965⟩,⟨Z787,(R u101 Z1941 101),Z3325,(R Z4046 u27 27)⟩,⟨(R Z1097 u30 30),(R (R Z2325 u105 105) u125 125),Z3609,Z4146⟩⟩,⟨⟨(R u7 Z335 7),(R Z1470 u30 30),(R u52 (R u50 Z2660 50) 52),Z3902⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 (R u1 Z1672 1) 37),(R u57 Z2922 57),Z3985⟩,⟨Z864,Z2034,Z3380,Z4067⟩,⟨(R u7 Z1143 7),Z2348,Z3665,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1199,Z2385,Z3754⟩,⟨Z410,Z1541,Z2762,Z3931⟩,⟨(R u7 Z713 7),(R u52 Z1830 52),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4012⟩,⟨Z964,Z2170,Z3445,Z4106⟩⟩,⟨⟨Z159,(R u57 Z1242 57),Z2434,Z3809⟩,⟨Z485,Z1580,(R Z2802 u114 114),Z3951⟩,⟨Z761,(R u37 Z1910 37),(R Z3236 u64 64),Z4032⟩,⟨(R Z1046 u5 5),(R u124 (R u108 Z2266 108) 124),Z3530,Z4130⟩⟩,⟨⟨(R u7 Z304 7),(R u124 (R u92 Z1430 92) 124),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3879⟩,⟨(R (R Z571 u28 28) u44 44),Z1605,Z2855,Z3970⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),Z3331,Z4051⟩,⟨(R Z1102 u30 30),Z2333,Z3613,Z4152⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1495 u89 89) u125 125),(R u37 Z2703 37),(R Z3906 u27 27)⟩,⟨(R Z678 u30 30),Z1727,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3990⟩,⟨(R u50 Z873 50),Z2053,Z3386,Z4071⟩,⟨(R u71 Z1163 71),Z2359,Z3690,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1209,Z2394,Z3759⟩,⟨Z446,Z1545,Z2768,Z3937⟩,⟨(R u7 Z722 7),(R u108 Z1849 108),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4017 u27 27)⟩,⟨(R u52 Z977 52),(R Z2194 u44 44),Z3454,Z4112⟩⟩,⟨⟨Z186,(R (R Z1309 u28 28) u30 30),(R Z2457 u44 44),Z3829⟩,⟨Z494,Z1586,Z2811,Z3956⟩,⟨Z770,(R u37 Z1915 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4036 u27 27)⟩,⟨Z1058,Z2276,Z3563,Z4135⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u124 (R u92 Z1436 92) 124),(R (R Z2645 u116 116) u123 123),Z3883⟩,⟨Z605,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2889,Z3976⟩,⟨Z811,(R u101 (R u71 Z1999 71) 101),Z3339,Z4056⟩,⟨Z1126,Z2340,Z3617,Z4163⟩⟩,⟨⟨Z360,(R (R Z1499 u89 89) u125 125),(R u101 Z2729 101),Z3910⟩,⟨Z685,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3106 57),Z3995⟩,⟨Z878,Z2060,Z3401,Z4077⟩,⟨(R u71 Z1172 71),Z2367,Z3710,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1184,Z2372,Z3719⟩,⟨(R u71 Z369 71),Z1533,(R u113 (R u101 Z2745 101) 113),Z3921⟩,⟨Z700,(R Z1813 u97 97),(R u57 Z3117 57),Z4001⟩,⟨Z891,Z2117,Z3428,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1221,Z2411,Z3778⟩,⟨Z454,Z1556,Z2781,Z3942⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),(R (R Z3210 u122 122) u128 128),Z4023⟩,⟨(R u92 Z1004 92),(R u108 Z2254 108),Z3505,Z4118⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2485 u128 128),Z3866⟩,⟨Z546,Z1592,Z2836,Z3962⟩,⟨Z776,(R u101 Z1937 101),Z3321,(R Z4042 u27 27)⟩,⟨(R Z1075 u69 69),(R u101 Z2304 101),Z3570,Z4142⟩⟩,⟨⟨(R u71 Z328 71),Z1447,(R u52 Z2654 52),Z3897⟩,⟨Z629,(R u92 Z1638 92),(R (R Z2911 u116 116) u128 128),(R Z3982 u27 27)⟩,⟨(R u65 Z849 65),Z2029,Z3372,Z4063⟩,⟨(R u7 Z1135 7),Z2345,Z3645,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1194,Z2377,Z3749⟩,⟨(R u1 Z392 1),Z1537,Z2757,Z3925⟩,⟨Z705,Z1819,Z3158,Z4008⟩,⟨Z921,(R Z2142 u58 58),Z3437,Z4101⟩⟩,⟨⟨Z155,Z1227,Z2424,Z3801⟩,⟨Z459,Z1568,Z2794,Z3946⟩,⟨(R u71 Z751 71),(R u37 Z1907 37),(R Z3233 u64 64),Z4027⟩,⟨Z1028,(R u124 (R u108 Z2261 108) 124),Z3524,Z4125⟩⟩,⟨⟨Z288,(R u124 (R u92 Z1424 92) 124),(R u52 (R u50 Z2553 50) 52),Z3875⟩,⟨(R Z568 u44 44),Z1598,Z2843,Z3966⟩,⟨Z788,Z1957,Z3326,(R Z4048 u27 27)⟩,⟨(R Z1098 u30 30),Z2329,Z3610,Z4148⟩⟩,⟨⟨(R u7 Z338 7),(R Z1472 u30 30),(R u52 (R u50 Z2663 50) 52),Z3903⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57),Z3987⟩,⟨Z865,Z2049,Z3382,Z4068⟩,⟨(R u7 Z1145 7),Z2349,Z3666,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1200,Z2388,Z3756⟩,⟨Z440,Z1542,(R u50 Z2764 50),Z3932⟩,⟨(R u7 Z716 7),Z1831,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4013⟩,⟨Z966,(R Z2191 u44 44),Z3446,Z4107⟩⟩,⟨⟨Z161,(R u57 Z1244 57),Z2435,Z3820⟩,⟨(R (R Z488 u66 66) u73 73),Z1581,(R Z2804 u114 114),Z3952⟩,⟨Z764,(R u37 Z1911 37),Z3257,Z4033⟩,⟨(R Z1049 u5 5),(R u124 (R u108 Z2268 108) 124),Z3531,Z4131⟩⟩,⟨⟨(R u7 Z305 7),(R u92 Z1431 92),Z2594,Z3880⟩,⟨(R (R Z572 u28 28) u44 44),Z1606,Z2859,Z3971⟩,⟨Z800,(R u37 (R u7 Z1974 7) 37),Z3333,Z4053⟩,⟨Z1104,Z2335,Z3614,Z4158⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1496 u89 89) u125 125),(R u37 Z2710 37),Z3907⟩,⟨Z679,(R u50 Z1729 50),(R u57 Z3010 57),Z3991⟩,⟨Z875,Z2056,Z3388,Z4072⟩,⟨(R u71 Z1167 71),Z2361,Z3692,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1212,Z2401,Z3760⟩,⟨Z450,Z1546,Z2769,Z3938⟩,⟨(R u7 Z723 7),(R Z1867 u116 116),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4018⟩,⟨Z982,(R Z2195 u44 44),Z3456,Z4113⟩⟩,⟨⟨Z247,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3830⟩,⟨Z497,Z1588,Z2815,Z3958⟩,⟨Z771,(R u101 Z1933 101),(R (R Z3262 u123 123) u128 128),(R Z4038 u27 27)⟩,⟨Z1060,(R u37 Z2278 37),Z3564,Z4136⟩⟩,⟨⟨(R u71 Z319 71),(R u124 (R u92 Z1438 92) 124),(R u52 (R u50 Z2648 50) 52),Z3885⟩,⟨Z609,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2906 u116 116) u128 128),Z3978⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),Z3351,Z4057⟩,⟨Z1127,Z2341,Z3618,Z4164⟩⟩,⟨⟨(R u71 Z363 71),Z1529,(R u113 (R u101 Z2732 101) 113),Z3913⟩,⟨Z691,Z1765,(R u57 Z3110 57),Z3997⟩,⟨(R u50 Z879 50),(R u57 Z2067 57),Z3408,Z4078⟩,⟨(R u71 Z1174 71),Z2368,Z3713,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1187,Z2373,Z3724⟩,⟨(R u71 Z370 71),Z1534,Z2753,Z3922⟩,⟨Z701,(R Z1814 u97 97),(R u57 Z3118 57),Z4002⟩,⟨Z895,(R (R Z2138 u44 44) u58 58),Z3432,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1223,Z2414,Z3780⟩,⟨Z455,Z1557,Z2783,(R Z3943 u27 27)⟩,⟨(R u71 Z746 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3211,Z4024⟩,⟨(R u92 Z1013 92),(R u124 (R u108 Z2255 108) 124),Z3510,Z4122⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1339 u89 89) u122 122),(R u121 (R u113 Z2525 113) 121),Z3868⟩,⟨Z547,Z1594,Z2837,(R Z3963 u27 27)⟩,⟨Z777,(R u101 Z1938 101),Z3322,(R Z4043 u27 27)⟩,⟨Z1076,(R u101 Z2311 101),Z3589,Z4143⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1461,(R u52 Z2657 52),Z3899⟩,⟨Z635,(R Z1656 u128 128),(R u57 Z2919 57),Z3983⟩,⟨(R u113 (R u65 Z853 65) 113),Z2031,Z3373,Z4064⟩,⟨(R u7 Z1137 7),Z2346,Z3661,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1196,Z2382,Z3752⟩,⟨(R u1 Z395 1),Z1539,(R u50 Z2758 50),Z3926⟩,⟨(R u7 Z707 7),Z1822,Z3166,Z4009⟩,⟨(R Z942 u27 27),(R (R Z2143 u44 44) u58 58),Z3439,Z4103⟩⟩,⟨⟨Z156,Z1228,Z2427,Z3803⟩,⟨Z460,Z1569,Z2795,Z3948⟩,⟨Z758,(R u37 Z1908 37),(R Z3234 u64 64),Z4029⟩,⟨Z1032,(R u124 (R u108 Z2263 108) 124),Z3527,Z4128⟩⟩,⟨⟨Z293,(R u124 (R u92 Z1427 92) 124),(R u52 (R u50 Z2557 50) 52),Z3876⟩,⟨(R (R Z569 u28 28) u44 44),Z1600,Z2847,Z3968⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),Z3327,(R Z4049 u27 27)⟩,⟨(R Z1100 u30 30),Z2330,Z3611,Z4149⟩⟩,⟨⟨(R u7 Z339 7),Z1476,(R u52 Z2666 52),Z3904⟩,⟨(R Z673 u30 30),Z1712,(R u57 Z2925 57),Z3988⟩,⟨Z866,Z2051,Z3384,Z4069⟩,⟨(R u7 Z1146 7),Z2353,Z3670,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨Z88,Z1202,Z2389,Z3757⟩,⟨Z443,Z1543,(R u50 Z2765 50),Z3935⟩,⟨(R u7 Z719 7),(R u52 Z1834 52),(R (R Z3183 u30 30) u58 58),Z4015⟩,⟨Z970,(R Z2192 u44 44),Z3449,Z4109⟩⟩,⟨⟨Z164,(R u57 Z1245 57),Z2437,Z3823⟩,⟨(R (R Z490 u66 66) u73 73),Z1582,Z2806,Z3953⟩,⟨Z765,(R u37 Z1912 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4034 u27 27)⟩,⟨Z1051,(R u124 (R u108 Z2269 108) 124),Z3534,Z4132⟩⟩,⟨⟨(R u7 Z314 7),(R u124 (R u92 Z1433 92) 124),(R Z2620 u49 49),Z3881⟩,⟨Z599,Z1614,(R Z2883 u64 64),Z3972⟩,⟨Z807,(R u101 (R u71 Z1988 71) 101),Z3335,Z4054⟩,⟨Z1123,Z2336,Z3615,Z4160⟩⟩,⟨⟨(R u7 Z343 7),(R Z1497 u125 125),(R u37 Z2716 37),Z3908⟩,⟨Z682,(R u50 Z1732 50),(R u57 Z3011 57),Z3992⟩,⟨Z876,Z2057,Z3390,Z4074⟩,⟨(R u71 Z1169 71),Z2362,Z3696,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1215,Z2404,Z3762⟩,⟨Z451,Z1547,(R u50 Z2770 50),Z3939⟩,⟨(R u7 Z725 7),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4019⟩,⟨(R u52 Z989 52),(R u108 Z2201 108),Z3458,Z4114⟩⟩,⟨⟨Z261,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3833⟩,⟨Z500,Z1589,Z2821,Z3959⟩,⟨Z772,(R u101 Z1934 101),Z3317,(R Z4039 u27 27)⟩,⟨Z1064,(R u37 Z2285 37),Z3566,Z4138⟩⟩,⟨⟨(R u71 Z320 71),(R u124 (R u92 Z1439 92) 124),(R u52 (R u50 Z2650 50) 52),Z3886⟩,⟨(R Z621 u5 5),(R (R Z1631 u28 28) u64 64),(R (R Z2907 u116 116) u128 128),Z3979⟩,⟨(R Z833 u49 49),Z2011,Z3352,Z4058⟩,⟨Z1128,Z2342,Z3619,Z4167⟩⟩,⟨⟨(R u71 Z364 71),Z1530,(R u101 Z2736 101),Z3915⟩,⟨Z693,Z1773,(R u57 Z3111 57),Z3998⟩,⟨Z881,(R u57 Z2070 57),Z3424,Z4079⟩,⟨(R u71 Z1175 71),Z2369,Z3715,(R u71 Z1175 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2165092 ok2165092)
