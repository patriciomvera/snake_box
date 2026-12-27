import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2383241 : Store4 := (node (node (node (node (node (lf 286739) (lf 106114751766697) (lf 15772475619) (lf 3252619)) (node (lf 10109185075051814354963) (lf 1564735) (lf 909421) (lf 10109185075051814354963)) (node (lf 35736342732817) (lf 1925325) (lf 14093884496544902398014) (lf 35736342732817)) (node (lf 10920688686960707141640) (lf 53332555817045) (lf 3457325) (lf 10920688686960707141640))) (node (node (lf 13221601413) (lf 1482805) (lf 843877) (lf 3539327)) (node (lf 117110136348821) (lf 1144019871287689390) (lf 2056403) (lf 117110136348821)) (node (lf 87650737709102135901454371) (lf 14832738445) (lf 3162371) (lf 87650737709102135901454371)) (node (lf 102815948431523) (lf 105180088500219139439820828) (lf 3408193) (lf 102815948431523))) (node (node (lf 109960827576452) (lf 12416622761) (lf 16040943843) (lf 1474612)) (node (lf 10404369013426501148690) (lf 1613893) (lf 8255266875) (lf 10404369013426501148690)) (node (lf 88255274378863047984037892) (lf 14698586323) (lf 3178765) (lf 88255274378863047984037892)) (node (lf 8707709976289488486540) (lf 121510330736797) (lf 3342673) (lf 8707709976289488486540))) (node (node (lf 1433745) (lf 103916399665309) (lf 130307900350637) (lf 2064508)) (node (lf 8117414157133615939732) (lf 21878079559) (lf 1711436586065690716) (lf 8117414157133615939732)) (node (lf 125905692565637) (lf 122060287918278) (lf 3244315) (lf 125905692565637)) (node (lf 16040583343) (lf 1585320401457348688) (lf 3342687) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 864788446912544912) (lf 13134568224772871192612) (lf 3219847)) (node (lf 29139004465171) (lf 69823350956079) (lf 7315529777) (lf 29139004465171)) (node (lf 6510092321) (lf 5436448837) (lf 1153061709118554334) (lf 6510092321)) (node (lf 828755251310133384) (lf 51133398294557) (lf 3424565) (lf 828755251310133384))) (node (node (lf 7231862348606289805445) (lf 1387137825643986964) (lf 827465) (lf 1277980)) (node (lf 116560313360516) (lf 175926223028272) (lf 1728691) (lf 116560313360516)) (node (lf 8338730055520019054755) (lf 5436448785) (lf 3252619) (lf 8338730055520019054755)) (node (lf 1417261) (lf 139103322218715) (lf 3522881) (lf 1417261))) (node (node (lf 24740957888517) (lf 11585104751532957909034) (lf 7315742821) (lf 138550948364346)) (node (lf 14631256219) (lf 117111747322053) (lf 16980599003) (lf 14631256219)) (node (lf 125905424130211) (lf 1531270608053633044) (lf 3162383) (lf 125905424130211)) (node (lf 3288719403) (lf 1826911) (lf 3539285) (lf 3288719403))) (node (node (lf 3288473613) (lf 139100906021021) (lf 130307497500845) (lf 3288473613)) (node (lf 2214846491) (lf 5436416069) (lf 139105067180221) (lf 2214846491)) (node (lf 8412526040113556504708) (lf 123709622493385) (lf 3490077) (lf 8412526040113556504708)) (node (lf 35737416622121) (lf 1585320401323032608) (lf 3514795) (lf 35737416622121)))) (node (node (node (lf 2483134469) (lf 3557187603) (lf 1062975421309026468) (lf 3441021)) (node (lf 3556941829) (lf 11732696719070832476190) (lf 974899) (lf 3556941829)) (node (lf 123708011454621) (lf 5167947789) (lf 1148555359906676926) (lf 123708011454621)) (node (lf 25841543503907) (lf 53332555767837) (lf 3359035) (lf 25841543503907))) (node (node (lf 2751602697) (lf 846777897163571348) (lf 1925227) (lf 116559507521576)) (node (lf 18790645768) (lf 175926222913568) (lf 2056315) (lf 18790645768)) (node (lf 55528894275619) (lf 12396644407632368042000) (lf 3326211) (lf 55528894275619)) (node (lf 90673421184014633310388236) (lf 139103053766813) (lf 3424585) (lf 90673421184014633310388236))) (node (node (lf 95117487743109) (lf 105015911211163) (lf 8389501029) (lf 123159530176596)) (node (lf 10478164982626875818004) (lf 125907571875973) (lf 17114816699) (lf 10478164982626875818004)) (node (lf 99517413531813) (lf 990910679573217428) (lf 3326223) (lf 99517413531813)) (node (lf 4228243495) (lf 1576329145255452702) (lf 3244381) (lf 4228243495))) (node (node (lf 5436219409) (lf 139101174472861) (lf 8523735147) (lf 5436219409)) (node (lf 6375596059) (lf 972891882211819716) (lf 1153060609606910140) (lf 6375596059)) (node (lf 11342766243) (lf 104576584825608357357961242) (lf 3227941) (lf 11342766243)) (node (lf 35737416605713) (lf 9445746397716005126304) (lf 3391851) (lf 35737416605713)))) (node (node (node (lf 11074084997) (lf 12148170915) (lf 130857387704518) (lf 3359103)) (node (lf 46732801187861) (lf 140200686117039) (lf 811059) (lf 46732801187861)) (node (lf 123158188531856) (lf 14832738501) (lf 141304224555201) (lf 123158188531856)) (node (lf 58827831894059) (lf 68725718556749) (lf 3309887) (lf 58827831894059))) (node (node (lf 92918464454789) (lf 12819308711) (lf 109412288176133265261609002) (lf 116559775957036)) (node (lf 32437673631771) (lf 7121298999747529801888) (lf 8389615675) (lf 32437673631771)) (node (lf 55528894308389) (lf 123709085524113) (lf 3514795) (lf 55528894308389)) (node (lf 130303739125925) (lf 139103322218701) (lf 3260747) (lf 130303739125925))) (node (node (lf 112711552966797) (lf 9224227823600260169882) (lf 68726792429645) (lf 138553498501216)) (node (lf 121506572230805) (lf 125908377182341) (lf 1711436586065690716) (lf 121506572230805)) (node (lf 125906229469349) (lf 1827033) (lf 3424537) (lf 125906229469349)) (node (lf 11745452199) (lf 17114603743) (lf 3211615) (lf 11745452199))) (node (node (lf 11879587985) (lf 139100905906333) (lf 140203773485231) (lf 11879587985)) (node (lf 4362346527) (lf 972891882211803272) (lf 2089087) (lf 4362346527)) (node (lf 15503515811) (lf 14832853147) (lf 3309867) (lf 15503515811)) (node (lf 4362477585) (lf 7181459491) (lf 3457393) (lf 4362477585))))) (node (node (node (node (lf 141839281831940) (lf 97318390276241) (lf 15504007331) (lf 3342711)) (node (lf 1220629) (lf 35738356244527) (lf 909361) (lf 1220629)) (node (lf 53330676293661) (lf 1925339) (lf 141304358985967) (lf 53330676293661)) (node (lf 6789194545579406164104) (lf 68725987057755) (lf 3522861) (lf 6789194545579406164104))) (node (node (lf 11074183301) (lf 169328347856932) (lf 6913040457) (lf 94568469331996)) (node (lf 117110136283269) (lf 1581121) (lf 2056371) (lf 117110136283269)) (node (lf 11208532131) (lf 1712209) (lf 3187075) (lf 11208532131)) (node (lf 129205167038635) (lf 105181121531399715726917660) (lf 3440961) (lf 129205167038635))) (node (node (lf 1155085) (lf 12953526441) (lf 16040943787) (lf 116560715481146)) (node (lf 120409073885339) (lf 55531042054213) (lf 8255135803) (lf 120409073885339)) (node (lf 88255274414891845003001860) (lf 1794259) (lf 3195149) (lf 88255274414891845003001860)) (node (lf 8707709974640019669132) (lf 139103053717661) (lf 3391829) (lf 8707709974640019669132))) (node (node (lf 1425552) (lf 139100906021045) (lf 139104127639725) (lf 2080894)) (node (lf 8117414157133615939724) (lf 15503794375) (lf 208915598770268) (lf 8117414157133615939724)) (node (lf 125906229436549) (lf 15101272277) (lf 3277083) (lf 125906229436549)) (node (lf 8781505959783715651750) (lf 1585320401457348640) (lf 3408225) (lf 8781505959783715651750)))) (node (node (node (lf 872488965) (lf 1466419) (lf 129757741859012) (lf 3375485)) (node (lf 46732801122323) (lf 69823350956063) (lf 1657385143260282928) (lf 46732801122323)) (node (lf 53330676293649) (lf 6241787981) (lf 1153061709118554302) (lf 53330676293649)) (node (lf 828759099802173576) (lf 68725718605853) (lf 3473717) (lf 828759099802173576))) (node (node (lf 1122313) (lf 169328347742228) (lf 827433) (lf 138548935098396)) (node (lf 2214764553) (lf 175926223028256) (lf 137454121795762) (lf 2214764553)) (node (lf 1351717) (lf 6510223433) (lf 3260675) (lf 1351717)) (node (lf 59926403964965) (lf 123709890977949) (lf 3547567) (lf 59926403964965))) (node (node (lf 42334217805837) (lf 11585104751532957909018) (lf 8389501035) (lf 1572928)) (node (lf 1286173) (lf 125907840344261) (lf 16980598971) (lf 1286173)) (node (lf 99517413499043) (lf 12544200348022960848916) (lf 3211535) (lf 99517413499043)) (node (lf 4228259887) (lf 69825498701915) (lf 3359067) (lf 4228259887))) (node (node (lf 5435957261) (lf 139101174472885) (lf 139104127393965) (lf 5435957261)) (node (lf 4228128799) (lf 12101424440460528091144) (lf 141304224653501) (lf 4228128799)) (node (lf 8412526040113757855876) (lf 1794139) (lf 3522845) (lf 8412526040113757855876)) (node (lf 4362477615) (lf 9445746397716005191888) (lf 3424613) (lf 4362477615)))) (node (node (node (lf 4630618117) (lf 3959840803) (lf 129757741613220) (lf 3473789)) (node (lf 5704425477) (lf 12953575611) (lf 1007715) (lf 5704425477)) (node (lf 123708011454609) (lf 7315628109) (lf 141304359002337) (lf 123708011454609)) (node (lf 32438747504683) (lf 68725987057741) (lf 3522875) (lf 32438747504683))) (node (node (lf 4899086345) (lf 828761849185206420) (lf 7449976939) (lf 125355600674856)) (node (lf 18790744072) (lf 141300197744801) (lf 8523849851) (lf 18790744072)) (node (lf 29140078370853) (lf 123709085556937) (lf 3350935) (lf 29140078370853)) (node (lf 11068532859376786292748) (lf 123709890928845) (lf 3162443) (lf 11068532859376786292748))) (node (node (lf 112709673787525) (lf 9224227824150620029098) (lf 7315693613) (lf 125358553464916)) (node (lf 10478164982626875768844) (lf 125908377247941) (lf 16846250171) (lf 10478164982626875768844)) (node (lf 95119098552453) (lf 972894631594852500) (lf 3490067) (lf 95119098552453)) (node (lf 7449600047) (lf 1576329145188302878) (lf 3277149) (lf 7449600047))) (node (node (lf 9731940489) (lf 103915996946589) (lf 8523735143) (lf 9731940489)) (node (lf 6375858207) (lf 7969930299079227113608) (lf 1153060609606779068) (lf 6375858207)) (node (lf 127004935774371) (lf 14967087323) (lf 3227943) (lf 127004935774371)) (node (lf 4362477613) (lf 9445746397715736690848) (lf 3539307) (lf 4362477613)))) (node (node (node (lf 13221568645) (lf 1532083) (lf 130857387704486) (lf 3383707)) (node (lf 46732801122309) (lf 12819325103) (lf 679987) (lf 46732801122309)) (node (lf 1335331) (lf 15906480325) (lf 141304291885280) (lf 1335331)) (node (lf 10994736874783114616866) (lf 51132995575837) (lf 3326271) (lf 10994736874783114616866))) (node (node (lf 110510650499205) (lf 1564857) (lf 16040960235) (lf 1409068)) (node (lf 32437539397651) (lf 9445602264933595545776) (lf 8523833451) (lf 32437539397651)) (node (lf 29140078338053) (lf 6107603027) (lf 3547567) (lf 29140078338053)) (node (lf 130304812884139) (lf 123709890863261) (lf 3342667) (lf 130304812884139))) (node (node (lf 253969) (lf 106115557187741) (lf 68726792429613) (lf 126459138850916)) (node (lf 121508719730843) (lf 954875284611965060) (lf 208915598884972) (lf 121508719730843)) (node (lf 125905424130181) (lf 1777863) (lf 3490073) (lf 125905424130181)) (node (lf 12819226795) (lf 17114587355) (lf 3277151) (lf 12819226795))) (node (node (lf 14027071633) (lf 7084401006900703232156) (lf 140203773452463) (lf 14027071633)) (node (lf 53330676293663) (lf 745549) (lf 69826975096895) (lf 53330676293663)) (node (lf 15503581351) (lf 16846151899) (lf 3375405) (lf 15503581351)) (node (lf 97318524526761) (lf 15504023779) (lf 3482023) (lf 97318524526761))))) (node (node (node (node (lf 1335429) (lf 106114751766673) (lf 1053968771944571042) (lf 3449251)) (node (lf 3556941843) (lf 35738356244511) (lf 7449747505) (lf 3556941843)) (node (lf 4362346513) (lf 15705260236) (lf 141304358887615) (lf 4362346513)) (node (lf 828759099802173604) (lf 53332555816989) (lf 3375413) (lf 828759099802173604))) (node (node (lf 13221666949) (lf 169328347856916) (lf 843849) (lf 116558702215196)) (node (lf 98966516703364) (lf 35738356162593) (lf 1859795) (lf 98966516703364)) (node (lf 12013838499) (lf 53331750395977) (lf 3195139) (lf 12013838499)) (node (lf 1053937981860438178) (lf 105181121517887267174711324) (lf 3473729) (lf 1053937981860438178))) (node (node (lf 24740152582149) (lf 105565532881064) (lf 15772442795) (lf 123157785346106)) (node (lf 12483526811) (lf 46734143692805) (lf 17114833147) (lf 12483526811)) (node (lf 95119098552483) (lf 1744981) (lf 3244301) (lf 95119098552483)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 3424597) (lf 8707709976289488437388))) (node (node (lf 1187857) (lf 103916399599773) (lf 139104127590605) (lf 1187857)) (node (lf 8117414155484147122316) (lf 15436677319) (lf 141304224768237) (lf 8117414155484147122316)) (node (lf 6641602578041397330052) (lf 14564368585) (lf 3326235) (lf 6641602578041397330052)) (node (lf 1450033) (lf 12986944728738600452128) (lf 3440993) (lf 1450033)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 129757741858980) (lf 3391869)) (node (lf 3557007381) (lf 69823216705583) (lf 1007735) (lf 3557007381)) (node (lf 106113677893777) (lf 5436448781) (lf 1153061709118423230) (lf 106113677893777)) (node (lf 828759099802157192) (lf 53332555767885) (lf 3506485) (lf 828759099802157192))) (node (node (lf 2751537157) (lf 99517816152213) (lf 6778593321) (lf 98967321215016)) (node (lf 153933775536136) (lf 1441187619047604256) (lf 8523800679) (lf 153933775536136)) (node (lf 29139809902627) (lf 53331750363153) (lf 3285391) (lf 29139809902627)) (node (lf 11068262641749675245580) (lf 139103053766869) (lf 3178821) (lf 11068262641749675245580))) (node (node (lf 9887797112474236461060) (lf 105016045559979) (lf 68726792478821) (lf 125357748158536)) (node (lf 51129505521677) (lf 112713432342661) (lf 17114816747) (lf 51129505521677)) (node (lf 125905692565667) (lf 1531274456545656852) (lf 3244303) (lf 125905692565667)) (node (lf 4228243499) (lf 69825498701855) (lf 3490139) (lf 4228243499))) (node (node (lf 2214731785) (lf 106115557073053) (lf 1135037413930401964) (lf 2214731785)) (node (lf 6375612447) (lf 114912455614661) (lf 141304224522429) (lf 6375612447)) (node (lf 1324083581899038754) (lf 6241869851) (lf 3359011) (lf 1324083581899038754)) (node (lf 35737416605737) (lf 8302034753247350751392) (lf 3424615) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 1482931) (lf 1892455) (lf 3506557)) (node (lf 5704687637) (lf 12953575599) (lf 1007699) (lf 5704687637)) (node (lf 105563922071696) (lf 14027432133) (lf 141304359002305) (lf 105563922071696)) (node (lf 32438613270563) (lf 53332555702301) (lf 3244351) (lf 32438613270563))) (node (node (lf 4899282953) (lf 846776247694688404) (lf 7315742763) (lf 126455112319016)) (node (lf 153933775536136) (lf 106115557171361) (lf 8389615723) (lf 153933775536136)) (node (lf 55528357437477) (lf 114912724066449) (lf 3449251) (lf 55528357437477)) (node (lf 11068532859376786243596) (lf 139103322218709) (lf 3195211) (lf 11068532859376786243596))) (node (node (lf 95118293082253) (lf 9224227824150620029082) (lf 8389501005) (lf 1736788)) (node (lf 103914654638235) (lf 117111747289221) (lf 16846119099) (lf 103914654638235)) (node (lf 125905692598437) (lf 990909030104334484) (lf 3375385) (lf 125905692598437)) (node (lf 12819243183) (lf 15101321435) (lf 3342685) (lf 12819243183))) (node (node (lf 10805715085) (lf 139100905971885) (lf 8523735087) (lf 10805715085)) (node (lf 1318945) (lf 972888033719779464) (lf 1139548160517701820) (lf 1318945)) (node (lf 11745435815) (lf 14832853203) (lf 3457321) (lf 11745435815)) (node (lf 35737416572945) (lf 9445746396616225063072) (lf 3285391) (lf 35737416572945)))) (node (node (node (lf 10000375941) (lf 1466531) (lf 127008761233574) (lf 3408255)) (node (lf 99516339626117) (lf 17114325179) (lf 13651140118577370775602) (lf 99516339626117)) (node (lf 2885984291) (lf 13758931085) (lf 141304291655872) (lf 2885984291)) (node (lf 96218878664867) (lf 68725718556701) (lf 3350935) (lf 96218878664867))) (node (node (lf 110512261111941) (lf 1564839) (lf 15906726115) (lf 116560312827956)) (node (lf 50031738724379) (lf 9445602264933327044768) (lf 8523833435) (lf 50031738724379)) (node (lf 55528894341157) (lf 5704933395) (lf 3178761) (lf 55528894341157)) (node (lf 6936768500368374268044) (lf 139103322218653) (lf 3178833) (lf 6936768500368374268044))) (node (node (lf 385041) (lf 139101174472891) (lf 68726792233005) (lf 1867876)) (node (lf 103914654638229) (lf 1026932878649892996) (lf 208915598884956) (lf 103914654638229)) (node (lf 99517413499013) (lf 1728711) (lf 3522841) (lf 99517413499013)) (node (lf 16040452267) (lf 139653010940122) (lf 3293535) (lf 16040452267))) (node (node (lf 7674638256168252833928) (lf 9298023808194401632412) (lf 131407344877742) (lf 7674638256168252833928)) (node (lf 4362346525) (lf 181426532859980) (lf 14093884496544902529118) (lf 4362346525)) (node (lf 1384489) (lf 9224371956933029675162) (lf 3391789) (lf 1384489)) (node (lf 106114751783085) (lf 15772459235) (lf 3359091) (lf 106114751783085))))) (node (node (node (node (lf 1327236) (lf 106114751733905) (lf 1876069) (lf 3187075)) (node (lf 5704425491) (lf 69823350956091) (lf 892977) (lf 5704425491)) (node (lf 6509830161) (lf 1679437) (lf 140204578693311) (lf 6509830161)) (node (lf 792726454291169416) (lf 68725718605909) (lf 3391797) (lf 792726454291169416))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 843817) (lf 123155772080156)) (node (lf 116558702747780) (lf 1441187619047604256) (lf 1859763) (lf 116558702747780)) (node (lf 11476983971) (lf 6510223437) (lf 3227907) (lf 11476983971)) (node (lf 1053944579064422562) (lf 123709890978005) (lf 3506497) (lf 1053944579064422562))) (node (node (lf 24740957921293) (lf 1531963) (lf 1941613) (lf 1523770)) (node (lf 14631010459) (lf 11953940561512800755716) (lf 16980599019) (lf 14631010459)) (node (lf 99517145063587) (lf 1531274456545771540) (lf 3326221) (lf 99517145063587)) (node (lf 1433647) (lf 8265136760400524181660) (lf 3490133) (lf 1433647))) (node (node (lf 1140957193) (lf 139100906021037) (lf 139104127590573) (lf 1140957193)) (node (lf 8117414157133615890572) (lf 1646665) (lf 141304224768221) (lf 8117414157133615890572)) (node (lf 8412526040113757855906) (lf 15101272265) (lf 3391773) (lf 8412526040113757855906)) (node (lf 35737416622125) (lf 1585320401457250336) (lf 3490145) (lf 35737416622125)))) (node (node (node (lf 4630585349) (lf 3557187619) (lf 125909249589412) (lf 3416479)) (node (lf 5704491029) (lf 69823216705567) (lf 974931) (lf 5704491029)) (node (lf 123705863938193) (lf 6241755205) (lf 1153061708313116862) (lf 123705863938193)) (node (lf 1400875) (lf 68725987057749) (lf 3522869) (lf 1400875))) (node (node (lf 4899020805) (lf 846777897163571364) (lf 598057) (lf 109962437656616)) (node (lf 18790744084) (lf 1441187619047604256) (lf 205617131085926) (lf 18790744084)) (node (lf 29140078338083) (lf 6510223377) (lf 3293443) (lf 29140078338083)) (node (lf 11068532859376786292772) (lf 121510733455517) (lf 3227975) (lf 11068532859376786292772))) (node (node (lf 9887797121270329483268) (lf 105016045559963) (lf 68726792478765) (lf 1638472)) (node (lf 10477894764999764770828) (lf 125908377215173) (lf 17114816731) (lf 10477894764999764770828)) (node (lf 125906229436579) (lf 990910679573217476) (lf 3260687) (lf 125906229436579)) (node (lf 7449468971) (lf 1576312652513886238) (lf 3178845) (lf 7449468971))) (node (node (lf 5435957257) (lf 139101174472877) (lf 1957999) (lf 5435957257)) (node (lf 4228112411) (lf 114912455614601) (lf 1153060609606910172) (lf 4228112411)) (node (lf 96218610196643) (lf 6376087579) (lf 3178789) (lf 96218610196643)) (node (lf 3288703017) (lf 9445746397716005191840) (lf 3359083) (lf 3288703017)))) (node (node (node (lf 10000343173) (lf 12550840499) (lf 108203214782563297027211302) (lf 3539325)) (node (lf 29139004465157) (lf 17114341567) (lf 1007667) (lf 29139004465157)) (node (lf 123156108116112) (lf 14832771277) (lf 141304358772929) (lf 123156108116112)) (node (lf 58827831877675) (lf 68725987057693) (lf 3277119) (lf 58827831877675))) (node (node (lf 9740205152083120300036) (lf 846777897163456660) (lf 7449960491) (lf 1376296)) (node (lf 1269787) (lf 141300197695649) (lf 8389615707) (lf 1269787)) (node (lf 29139809902597) (lf 123709085556881) (lf 3482023) (lf 29139809902597)) (node (lf 130304007577771) (lf 123709890928797) (lf 3244363) (lf 130304007577771))) (node (node (lf 95118293049477) (lf 9224218816401005428890) (lf 8389500973) (lf 1835104)) (node (lf 86322065875085) (lf 125907840311429) (lf 2072701) (lf 86322065875085)) (node (lf 99517145063557) (lf 990910679573102740) (lf 3408153) (lf 99517145063557)) (node (lf 16040468655) (lf 140202833862875) (lf 3162463) (lf 16040468655))) (node (node (lf 11879456905) (lf 139100905971869) (lf 140203773485287) (lf 11879456905)) (node (lf 35736342749213) (lf 972891882211819656) (lf 1153060608667254972) (lf 35736342749213)) (node (lf 15503532199) (lf 16846135515) (lf 3195179) (lf 15503532199)) (node (lf 4362477609) (lf 7181492323) (lf 3408241) (lf 4362477609)))) (node (node (node (lf 11074117765) (lf 12550824099) (lf 1071983720075411622) (lf 3506559)) (node (lf 117108525670533) (lf 17114325167) (lf 2056419) (lf 117108525670533)) (node (lf 3422855203) (lf 15906611405) (lf 141304157438144) (lf 3422855203)) (node (lf 102816082665643) (lf 68725718491165) (lf 3375425) (lf 102816082665643))) (node (node (lf 110512261177481) (lf 104465954128038) (lf 15906726059) (lf 125356405981236)) (node (lf 10404368998033204142098) (lf 9445602263833815416992) (lf 8523833403) (lf 10404368998033204142098)) (node (lf 55528894275589) (lf 1745107) (lf 3211529) (lf 55528894275589)) (node (lf 8707655931444491223180) (lf 139103053717709) (lf 3211601) (lf 8707655931444491223180))) (node (node (lf 148437157003280) (lf 103916399665325) (lf 139104127639781) (lf 1884262)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1711436586065690716) (lf 8117288054694580748428)) (node (lf 125906229502117) (lf 1827015) (lf 3195163) (lf 125906229502117)) (node (lf 16040452263) (lf 1843297) (lf 3318163) (lf 16040452263))) (node (node (lf 1812111379) (lf 9298023808193998979228) (lf 139654017663150) (lf 1812111379)) (node (lf 6509830173) (lf 1794253) (lf 14093884496544902529086) (lf 6509830173)) (node (lf 26940786647049) (lf 1810525) (lf 3440941) (lf 26940786647049)) (node (lf 106114751783081) (lf 15369789603) (lf 3228023) (lf 106114751783081))))))
set_option maxRecDepth 524288 in
private def p2383241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16dc22c81408baf0994386459d89921cc2298c59d0a61166e2ce859a8acb16742b245478b3a151a001c5df000517362ef85dc8a5717d429544af8c0212ba2b9c6010ae515c630085708b5f18042d745b58c1216d2292c6090a49150e304854280bf181c02f45ab8c0e175a2c1c5ab0b0516c630285b08a9b183c2a645498bd21522040c5e90101172e2fd85f88873186c21c43718c360dc2090c61b024112be2ff84ae8adb180c25744398bde10e22a9c5f3087115362f8843886e3172c1b845498b9a0dc2090c56d024102062a9808080bf152402f452f8a9a017a001c52f000514ae29580028a6314c4001477787f612aa386c21b0e190c561d9831484b70a4c12d473186821dda2b4c21b0ad11b6612186d881b3036439847c58672018a3e1c3d907dd1f0617184188a9f153c02f479f873a1e7a3dfc211041e04dc29447bd812a1a1a292c52500051eee01c81828f730f2428845938b56164a3dbc24b0b0a164630d85908f6b0f641f847b3804602a224ec61b09391ec60d082528aef134c1294527817e000c29385608abf0ce41f640018c12157c2bb80bf0002066a3d7c557015d0dde1bb83730a191c46388822486430c7c19081c08f5b13743d5c68904551ea61ec8510840b081426e47a5843609943d247a784361e9626981a304a507ee0fd87a38406018a3d0c4770a151e7e04c85888f3b12cc26e454f8bea153a3cdc37706f209523ccc319062e0bc214ac29500c51e5e10386d28f2b0a7c03147938106089212dc21b04b60952397c03d0e5d1c6e248848f0f0d162611285890e3613723c8c145034206f23c7c1a102511e3601f818a8f1712cc28045218c0e14840014789880612aa3c3c2250f0b1a441a34783867e0d523c0c39709b916ee046877885fb16ec17e477f812a1de23bec21704be08d23bdc0b30cf60ac23bcc0b50b0e08923bbc3ad06f91dd61db836906ad1dce2f283e88ee30e3c1a3476f892a0d1a3b6c2270e23126c1a342058e220d1a0fec20503fa018a3adc45109b5156630285588abb0374052453b8a7615722a5c54b00bd1a7e37b849f08ca1a7a18ac4a107ea0c541a7457580b21d6a29bc5370ae916f602f85bd0c0e15223b5c2410ed305dc11f469584ea054434a476782be08d23aac08f0ea91d9619583e88b6f16dc17e476381fa0aaa34ac241045d170e34a85c28ec31314331475f812a1d7608480ae8eb70324072475983ee0ac23abc0ff015d1d5607f87508ea70b041a64751806a02d23a7c49f08191d3609582268e9702541a447498596102a3a3c171047d1d1616984108b73174c296c2fd0a5a16e23a1c4a105920d941a7455b8bd2156a1d4c49f07fa0ea4277474185a2103a39fc2a70cf719ec2ac473d841a1a3216dc72902b60624206840f0636006c16d473b87f61b3239cc4db0e6f19fc15446c3892e1244361473582121ac426d472d875a1cb2399c095045505ae10d829304a9059e0b3800502d51cc61bc80c68b2f017c148854f0bea165a397c15b03111cb61a083548e570fec36e472982b60b64207472787aa0d0c1b0472586820d3a30cc6190c361612391c3fd08151c860bb841a8b670b241a7407980f2075c03145238a4616cc17e471f8966136a38ec68909b51c6e30286108e3310ec23f81e103ba094a38bc095044a126c1a44715897e0922389c64102721972388c6110b8b18142e2470f892e1372386c0630ad3067c2b4470b859e102a1a5c33b070e0d2a384c49f09e91c1e1ff840c8b6b16d417e45698536094a29cc5390ad11c16289870387b21432380c14502511bfe0d082568dfb0f0c19f83508df709a427946f986660fd237bc4c709920c1237ac29900c51bce36282b08de30fec20546ef88ce10322b3c60f0acd1bb615886eb8d8a08aa374c31b063213ba373c4c509dd1b9626882588dc712cc22d84da8dc312e426e46df892a137236ac1b50daa136a36ec2cf081d05be0a281fb02de061a36dc17103051b660ff817503151b5e0a4840e8ad714ec2b546d58c2616062fd85808da707fc03146d1828e08ba367c39701a51b36171841c8d9716842bec60f0af91b262c486050afd1b1e23384f08d8b19ac2d046838d06159a2f5c6050bd51b0e35582a88d831a7415645358b4614d42ac80ae8d7f0d0c25546bd842a08ba35dc21504691ae602f82fd0a9618242da46b7876e0d4235ac3c309e51ace1da83508d6319fc15845e78bd2179a357c3e30c1b183430785e28d5b19f42fb46ab89fe1a7634e86188bdb18142f646a9816e092a353c61b0c311a9626584aa8d4703f415846a1829e058c003469f85a6102a34ec61b0b3d1a6e112858f8a76163a34cc33f06c11a5e05885878b0e1a5630785568d27111c26d46918b8e16322fec39d09b912762fe849c8a7b017c01b85490c0e14f2347c0a10469154602a81c48a67017c29985508d1b04cc111468b827a088a089c11300c51a2633786108b8f14e42e34687841a0892340c1090d011a1633f82aa8d07183c2d046818556137433fc5a10cfb183c306467b8c0a168a33cc00300be1494304854a8a53000c293c5290a4d19de10682228b5314ec2d446758c1e170a1d4c3a907720c12339c00305fa149c30085b68ce30ed4277466f8a6a1622336c4b909b519ae30785868cd3043c0314157828e055c0034667859e0d3a332c1f30551) (q (ReplayFast.packedGroup 6 0x14140f082a0910b1374441c7e70c291c861fd87209103025438d47bf844a1efc115483f8e3e137426c844b070e20fa306c60d09c51d66084875890ff089443ec08306a121ee095823490f30cac1f3487790da20a202fc05f0a82013243ac46710e912f625d84bc90eb05543a04873851207ac1574871867e0d3a25ec4bd0d7121be1d6835083370cbc0cd4587812a161a436c6c5044921ae046822a8da714ec05942bf82120aba15dc2bf052a1b4c15d42bf821a081c15f480d81fa20341a3449d893a1612434c3650ccd219e012800690cb0fec20e4863898e12aa356c36506a5137e26f86ad09151dfe084877e855b07cc22b82ad0cfe136a430c2ab0d8a1ef20ecc0910dda0ac40068608824f076409347b1843e1ec2093c1270349217e0a8821704be08ba42ec66b0cea1c5a42dc0d101a603bc02785430a95203640685c88f8b0d3c1a8802505b90fd63e283f48bbb0e9c1eb83ee8633177418c860090b302341124857843a001a429c2cf10a6103a42ac3d90d31214e25283528d631ac4271485188a204e426d86890445170e1a485c301611596124824b086a02fc2b282fc909f023c07e87508d4707dc35147b58a2e1ed2425c38f109521361718419083a0f740ef830308fd1a061c78680909712e408481f70d621372424c2c1088e102a423c2d1000d21160f68734907f20e441f4309861216da41dc0831075210e011800681d30a1407482aa908312e42fe40e981d2092a41fc1e90d7203e414582aa83d307a414482a8907b100c0bc841a9077057c35d483983ea20de08282b08b7316e41d044d98732115426c4835852e1c0a241c6a70b5213fc24182a890670414297483187fe001a417c3ff082120b60bf80b29057021c339482982120aaa413c287104b07dc15448238ec213ca410c5e90b6d207e01881050169207608182aa8a5b0c3c296481b850e1c3240cc38107c5204618583090699203629d80ae90071d742e9c55b0b4e0aaa187c347061e0d22296c52d0ba60e8a3edc0f9050a0aaa2edc46709e9153e2a785da820f00c408380b281db03ac0768500851f12fc1e6828e851b12fc146847509fd1c2638484108e7b02543fa46358c6a108431944ef850e1f4a165c2cb0cc113a608484e58556168c2ac80b28597191c27482ca875303f405742cb89ca195432080950596192c0fb86870fe219ac08485a10cae0aa414082870fb6198a165c4e50c821954165876109e609bc138863b0c5207bc215865d102213ba165c4e50caa1cf440186570c82203413782710c7618a4217864f0856197440883a9059613ba27ec473095a13f2408c44708ca117c024836b0609203627b84f3098e13244068304900707bc31d826f0dc91fce171841e8e7b1954320820d012a1fcc272873d09ed1396320820d0caa0254401864b0a32195c27287f384e20894314858d01fe1f9a272c6550c820254401864b0a32195c28a86630fe6127c26384c909ca0c14408880a902f05840a68006902b1fa411348138152039a408c42f0e92193a407c33b07020d1a3f9c4f50e7b1cf4405428f851e140239ec4470caa12fc320820d012a201423384650c760c1409981ef0e7a0dac2c2858d0b1601242c8855b0b8e160431487cb036a06bc02181950326039c07180b7049602a4147800900be14bc2a08529067a1fca401c1f70d0e1fc433581090b42195c1548513050e198a275c08f015d13a627586470caa200c24f84c709921d84182880f04d609dc274864b0c520a1c07e808f0ec6168c2ac87510c9e1d24405480f89d6200c26384c9060a13dc406c4651015200e10a880b100613ba275c4eb101710ac32e48098096193a402c4c708be13d2275c215100a13ac213865f07f6201e350840c900b10bc327880509ea127c165c4c70992102c1658304900b1394401c46508be0c141a184ab07f62006213865e8fff1b1411147fd850e1d8a329c42b0ca5020613b84f2809700d4058404982661ccc2c585810b1a06d40d7804b009202023fdc1b5035e01340cb85230a81037e06480de810302541068195032e16dc294833d017602023fcc20d0fef00d434b85788b0f1ccc2c387508feb1a1c14387ea8fe71d2c009831100991fc637986868fdf0a1c3f6c68702121fae36282aa8fd316343f3c55b015d1f9609986ec8fc70a24145852e8fc3042415847df88ca117c18247dd887611f23edc7610e051f6608480fd0c4d0f761ee83608faf023c1c883468e830fec206416382c61d023eac2b10b4615643ae47d3897e1f3a3e8c419083a077c23f47cd897e0a1c34ec2a90d3a1f3a377c3fb0ddd0cb619183f0864b0cb419287cc8f9f12b423984fe8f9b0f2c1e686b88f9700c408380b48f9310bc20c82e30c9d1f1e0738057000d1dce19e83468eab02740034579812a08920cdc3270d71000e001857903351cc625283608e1b07b4154460f81fe0e4430787548dcb13cc27b84c7099219e623583048bb7176c1e7461b832619e2307c32b0ab21dca304c67b0169181e23b84188c0b0e5c08180d08c07099402a81bc8c0312841a845ff83d6112c35c455184ca15422fdc5330bc117e60d08577060917d626a837c8be70ff425545f184360a7437245ef843e001a12dc0c309aa096a2f4c20f042214a22efc21b053a134412945dd89420d4a2b7c4a906a9050629085290ade) (ReplayFast.packedGroup 6 0x1acc3e2802506361ba418a80a501ba13da0b3c65102720a8c0be84ad09f2088432b865f0fee209c32a835f0d660d3c0128245000e029410e840302f212ac11f84c70992132c150830511c2076c0ea831b05a60c740b382790381218e359802505c60b240038727060a08742018862904f194424885790cde168c405817d05460884122886d104e209431486470502132c10d826904a6176c11f8805024d1fde09c865709220d8c1b386550c9e196604a87f68ca31944330837f076a220432a465186fe04e424784910cb221b431383c30ca202543c3486d8922023443686a286e7197c1af865506e6193a0bfc4ab069e0d440128856827305fc4818139025612b432f86550cba1f56395877f885e193a0bfc90309221f540bf877e8fab042404a87d4920f123435784dd09f61a12482c109091a12443fa82870ca602142cf85a70b22179c12583e306de14ac1e68563017d240e08481f709221ffc1584901891a124442848ff8cbe193c39d865c909b197c1af86550c9e0d941b9c373109923f632a862907861982479c3e306160f9a29ec3ad07bb0efc18243738806129417183650d320f741b9872e801f003c29e48d5821620f60fc82b0890f121c154481386da17fa3d1c45509c5025e04b822a8f23132c27a46ff86fe1e72360c2870d821f4a2ddc0ff0b751b3613182308d93057c3be46bd8e62107a00ec153003a0712355c23d083d194e14382aa8c9b090442f463f83e21ae2319c2410d7918be36481ae8c5b19fc38f435d91aa018a0e1c2a90cfe1b8a002c35d04ca001437f81a111e6070c3c886328b0f12cc355882486bb161c10f840302f220f420e81d70f460d742554587834209942fc80050dfe23cc0e1863f01ea1b340b9862f0ca605cc0d0821f080605e4094812b0c5a18bc21585870c991b3620181790d991fce21d87f28c7f068447982650382001437f881306420c1421d883c8c5b068410f840302f204a40a581730c7e10ac316481384ca00140d0821f080605e4094814b11e617e440947a389a6134423f45f984ca001437f81a111e6070c2fc81730f1f202c31b417382e61e3a3c8c1fb0f2117e63d1865f04ca1ec424f80050dfe17e43a288fb884219723d1c8f304ca23ec3d1879091f723cc13280050dfe06840e1863291f31974228866091ef132c35a48f5876e0fb20e1c14d0c6a070a3a2c14d08d21d1231ac4610c6923ce00286ff00b2015418284d30bad18d623483048c6718d421584270cb518be31784290c6523c616483c1069d23be2058027804e001a454c8a9044923b604680fd0dd923ae278831f09e51c3e335867d0e1e089204bc0970bd11bfe13280c309aa17bc37f48e9812a0d1a3b9c0870ee5208e1de882291cf057c45548e5827617a236ac45b026a1b523b6c6750ed9238e26a80c304a915de21f8576919f163c44948918cd619f411582231122233a470c23f0252076c15048df826e04b4294478f843e100c0a2878e8beb030c2fa480d811e2032359c33f0d6522260fc888883ff090c0ff472f894a219a15dc2430575069e00281a68bf3087c2fc42db8e5e0b6a46bc20311ad23761fd87488c0f100430347c784ca1f1a406c39d1019219623184f08f771a2427146d1874e0ecc182435f867e1952179c35f06b20bca282c72f000d106e0bb8864840f081c3dd401982ee0fec0ff86d10032106c00388b108fe141421d841291b7027c00348d9812a0b0c1a4472385261c8a46bc1530f751c8e10d823e83ff1e5c0ff46d9831606140a2800683ff05dc0ff86cc8da31d1c0a48077052907fe25381770da105d616787228083117c27840198db205d40ff804100320612020c06100821b620c4c0770082062246ac21b02ea0a6c11f48d38bce21e2433c34f10ce0d42468c271078a13da467c44d112d006e00d8182919b0db412548cb827a08a2464c3ab06f9231e24684da918b055c2548232917f1ca416c88bf07fa0f04461c3af0609183619580ff072e18341f44209830a01dc10448c182ea0a7c11f418b830a00640c54747843a1d1a45fc729013e12941aa45518406154245ec05501c522ee22b871e8da308fc0c5803f052907860bb841b03c208fa0c6c03d02b6063210cc2190da1216e2b5885a9173132c10b826304a90bd617182f4890b121421c426b84c609ac32382870c9522de048802f016906662db81990a5d1ace1b186b2916b0f5c267850c8fd71fac1154077830a01dc0c448b3818e095a3d1c1d50f451e0625987809163056c0a48006915f19ac33e8223092e1382456c37f0f0d1f1619f8363076a1f1235fc4cf0d7d22ae139868e889b12d422684da8eaf02343ab489987162262454c49709b50226044822480db01bc03683e6914f04bc4474771896a113c26d46df8cfa19d41c786df0ee122962a586170a4a228e2c78131044517fe0fc84550bfd2256112889509b922861c783e2913f028435b489d870e1ae244dc0830159226625b84dc912f137426d8313070616da44ac08306fe0d42449c22b0446224604885e8911f152c29785250bd20214112488d871e1e1604a87850c2e18442c785c50e211e1604a870f09ba15e424a878491170a2414586b8910f112c443488983d617fc35c8887896a136a23ac47508e21ae2357c6af09b9141600d80270311069e0a98057038a06f421f81a683c3))) (q (q (ReplayFast.packedGroup 6 0x193c00c8661091e12440e485790b1a171c46c83150cb9072600c8661027218dc121864b03561234248865506be0d8c0f082250b0a19bc0b985910b46184432386530fb61e7438f8287020a0c4c124824b055210d41b681c90d710786041808d0d6e18a20b9c21b0cc212b432f866f0c221e741bf834f0fee076c32e86e30c7605cc00341ab80321984247848d0cae0b6c00c86610cae0b0c32381ab0c9612b432f81390c6e05dc0f084f90caa0bc430b858f0d0e023431483a50c761244111868b02560df432e43a584da146c15d437d8e560622178c35f0caa12b432f81770cc21e7438f837f11f221a40c441ab8272123424881090fde0a1c3298091010a167c2d085910cd619f4124824b04461e7438f811d086a06ac1b68140858712b432f81390c6e05dc0f080190cc2195c246849104361c8c11f864b05022234414865506be1684335867d112a1c7c1b2818911f1078600c86610cae04e431b848d0922090c3258109120e0e0c0f086470fce0a1c3298091010a167c2d085910cd619f412482230e3e047421a81ab0281078600c8661027218dc121864b0212241c1bf888d06be1954256865f043621b4041835106aa0d94327882703b70fec16984ab09a602fe26a83048033123c05f81390c6e12b432f801901ba193c0bb81db0312197446c85c90b1e12442bc41db817e04e431b84ad0cbe006406e864f012a123c24684910486192c0ed86470f7a0a1c2c2858d0e3616442e3837f04961d2c46c80b70582197437887df07aa0d0c264837c83b704e431b80bf095a197c00c80dd0c9e123c248821b099615e42c685c70e962364160865d07f61bc425583430fbd03760bb836705c61c9c20e840108060c140ed8006803312b432f81390c6e037405f84f903c2192c00c865d012a12b432f81390c6e05dc247849103fe1e5c32782c311b2170c2e4802b0b1e1d340c141e18cae02fc04a84f909220a8c08486ef0de61fbc28e837f0c76191c13386e481bb02fc32b809510d902fe26b84ad0cbe04e431b84f9044219541af82f105ce02fc1b183b5069e1fdc1d28007043a100c25584c70992132c18282d301ba14640f043a5827218dc121864b0caa0d7c05f8363076a1fdc3ea84f9095a135c178865f02ee123424883a50c8e0a1c34385850cde16442d182490cca063c31d8007043a100c38043a58436132c25583fb104d02fe26b865706be0e9427d8647017e192c256865f027218dc27c8655107e0bc205fc48d0922042414380bf0fdd13ee256865f027218dc0bb84910436132c391835d047e12ac325828107f6100c084865d000e235c31d813d0ffe0aaa1d2c4d70cae04e431b848d0922090c325810909f6191c3f38287017f194c048808d010a167c2d085a70b2219ac2f38249049619dc08e89050a4214ac1b685cf0ac60e9405f83cd11e513ee27d865490db04e431b82430c96218e084884d8922196227dc1390c6e090c32b84f9095a135c178851d09f60234314884984d223da27dc1390c6e090c3258109092221dc11284fb11a6163241fc019104f10a432e47f7869e00941a847e784861fbc32547d58106023437e862885b702541c7820483130fec45882db03111bce0f986f30af11e461fd88050fa11c2624788e8862b0fec18a41c183822362377c48f11d2172429d875e8cb31f9c2c682248bab099c3c8437b86a20d3c01282c910ae001c182840306f612aa09cc13910150bc6330834506be197c327836506e60ed4431834e827319641bf82f10c8e1754256865f0272124437086170b1e088c09587d48cb304e41a2835f10d21dfa2eac661095a101c2ea86590cad17561ef84ad02720d1427c842f10990bc6256865f07f604e41a2835f091a124410d84ab0996134c26a8661060a0bc41bf83c10ba90bc616983fb09220d3c3a1835506c6193c0418657006a1bbc314809f000e1d1431d813305e11bbe24880ff0ef11a6e01a8697092208921d0c3430be90bc634b8226827304e425684f9091e1244325865f0caa025417886610d36195c1d0863b0266089c2c685c70fae23a4314837f04e2202c1fd8805085e193c17187d0874319541788661095a197c11083a10272192c32a82f10cc209bc04a848f0922089c2c685c711d21d2c1bf82c10856197423388170e111a6e1788661095a10ac32cc42f0cba197c32788ff05c60d9c0bc8727000e1f7c16886f08ca3131c43243a182561bbc38942f1892215e4337861109ae1c7c47c84910af219bc308871f088e12b432f840705e2193c47f8179000e115c168863b02c2104a178c4910cb1012e2c6855b009504e609c82f10ca9059e1b38808827304e432b8167091a12441d0837f076e175626e86290c2e023434d43a18272195c1b1833f02ce1754337861107421e722eac49110fd0e8609c865706c60cfc0b384d70e3e0c4c2ea887d074117561b1833f006a193c33388f887431244112858d0ab602b40b3866f0b4620e40f485850b2204e432b8363068a05f41518221048a12b432f80f901fa14cc2ea83a106d60db432886e992021972328c33f091a12441fd887105b20b4c0038305043a05e4255823f09a60a041258646862b123c24880950af2163433785c70c220d24424871e85e3059c24684910af219bc2d18611107d076e166833305e1059e0b38660838317242c7857881bb) (ReplayFast.packedGroup 6 0x197a00cc4910052033400c86630c960664330824f0caa15e433786110b4616142c880950026123426c879f118e1374314844708ae0e1c31d82bb02aa191c26885510bad0aee246849101d2231c44385ff0fe20aa408282830d71093e1a28563049d066606680290032198c1ec822109221314289818102361c0c32a829f0af216342e3847d08be1b9c1bf8708823713142898508819b13ec0cc80cd0caa12442bc858d0b8e004c014848f01ba193c46c874b0cba0b0408d40cd8cc20d14014801309220334112866f0c220aec19f8299099a133c368807885770fd432e4199805213ec28984c509ae10541ef80190442123c246849103021c0c257865505020a743ca85d1012a15e432380650b0a163438d85910b8e0924125830f06da066405c83a282b7118c182411b87f622c4207409f88061cba029c513104500a601484fb0026195c32a8095013e014c325409f80520bc2029c71b071e0e4433086290a2a09c415d403d87620f141824029807a197c47d8013023600f427d83610cc2090c14b87470cae158c327832b093e128c26684cf1182018c18282d3000e056c01c8053082200a4223809f0c1a18a2195c65709f6046c01e83610cc2004c2b18243052e0cac314808d01fe2132195c64f0cae0cac19f85c90e8e1234003815b013e173c1bf83af07821374182861507fa179c20883e108761ee21b0c0130cbe0a5c28a84c50a1a0f6c47d84c5067e0efc3ef830507fa17cc2e4885702b6104201ec11b007a13ea0b3c44708ae10340aa863a807b004c0bb803d0486193c0c48826807b05dc19f836505c60d8420e860707b6100c003803d0609046e08d865f02ce0dec2b188fa8643228c30b411b89f6192c32b816700260c843278415003215b44318091011a021431485310236209c45f800686430cfc24883650ac60b8c1b0865d0c0e0f6c1fa83050c2e0b243cc858f0f260d5a0b3c16709f6198432f84c506420dee212864e8643198428d88fa862f09e4052419b87a6066c1f24167867e198427d84c50026059c14c82c78cba0ad6214864e85330fec39488570955059e19f836505c60d8430383db07ba0dea089c33f06ca23c2009c6370026202a03cc36305a621c2009c013058e13ec28b848f09220ecc04a8589099a133c18280790a0e0a6437a8113066e22b41f840798aba004c16384fb076602542c484d10c8e1a1c33786110b1a156c26684cf060a12842518517091a16b41ec850f02ce1a341bf831709c20fcc23e845700f2077c0ee863b047e0ad4190468d86c20fac19982e48b5b004c16384fb076602542c484cd099e0c142478491115a145c1ec850f08f6044c2d687b4876719541b18589099a133c18282d3076621c22e1c3b306d21be22aec2c70aba004a2d6c33700c5162628b883482ff0ed419f836302fd157600c86630cc2145c262883485a70b4c18243bf877e119437342c78032198c32b82c7012a15742478491098a16222aec013012a0064331848f092215742c4c661071e1e1a2aec5150e360dfc1c8853789e614ae1388628858f1dfc32a82c70b121982163c0190cc6131428d880a83c3001c0d5c3c10355072627988eb075a0c120c0c513098a0f6419f8363076a1acc3fb84f30aba0fba009c0130cc218dc374864b0026198431b81c9091e12442bc858d0b8e1d2c16080950ab6207c33786110b46162c29b871b070e0e6420381f7104a221c15888c701d616d429184470a9616b4217841303a20b1c095802d0301072600986610c6e07840e4424f8caa0b941af83d906c60d820f0c6550ac6193c34d80cd8caa0d7c1b181e0802718dc40581c909f6192c31b8491049e19542bc866f0b46162c2c0858d0b8e156c04a8513098a123c38d837f09e61b9c40f874b061e111c3ef846703ee0dac45a863b050204cc0da82a70026033431487fb04d2191a127c513098a123424883b50ce213cc3ef8467116a0f5c2ce863b050202dc127868d0f6e191a0e4c1c90c960bc632b82f10ca907260e4863686fb134410d84aa839314ac110848d0c96195c33081090b12193c01a837d0cba1c4c0e4437d8c9613ec2c4864f006a1244084877901060df4314834506be170c084848d0b9e0dfc26e86d30c2d173e1aa85c985b2215c41884aa8b87133426783050b770f0416983548b131234248856310a219722b1c345091a1244167835f06ca21a41a9837f01061622295c6370efe18dc27d84c50442192c32b851b0e26240a28dc33f06ca0b3c4348353077e0eb418287df07fa17cc208821d108513ee00c866287eb12343ad43a58cd20fd21bec4910b750c563b086b485f3020c05742f583e61f82178c4910af216342ad875e816716342ad80b285b7117c20942d5910e1ae2161c3b704030cfc43441c99122155c059403d807a0b3417a417388d205ca0e0c03b059a0cd417c41ab813e0b541ab417382c20b5c20941398f360c1200cc4ad0cbe04e431b8177091e12440d580dd0c9e07240c4865d038212b432f81390c6e05dc00c81c9035603740c4865d092219541af836303c205cc32582f10c2e163c465863b04021b620b9c1ab0caa0d7c1b181e1095a197c09c863702ee006433081c901ba062432e83df091a124411285850cde05cc2c885a30c22191c3fe879d0e3e11341438313119a16e20e4c1390c6e12b432f81ab01ba)) (q (ReplayFast.packedGroup 6 0x7dc144828b02590b163c28399012a2174162862b8cfa221c348450981fa142230fc6a30cfe17f22e4c3bb01cd14b60fb869c8923085411f81570462124413b82a1014e0754287c017030512ee0ae8236879b1d1c00341b1870e13720aec1570c6d052e0ae814a8323079c31f40d9873a023c442400f801e195a038c1050a9501be0a78706801f13e415183450d8e190425d80d90cc20644007812b0d7612ec06c866100de143c13b864700e218a2037c1b100de18dc31486e90ea906c606c81b0870318dc022863a80df036425d866100de064613b81b10c5101be00780d902561aec041819100de0e041c6852d1052167c3538647097e0f32296c00f01b20a8c27c812b0976198435d808300de0dfc26583e280df064403788288a1f098c13081b10c550366143864709f2003c25d82810cc204ac151821704c608d445c84cb01b20f8a248c217092112ee15184f9068a1b1c25d8640897b1d5431444bb8976003c120863702120e3c3ce86170b5214ec41687e08977003c09584ba810318ec0408628897712cc34082870c8e085c11980830a1d003e27c82a3068a003a0a5c14b000d00b6049802c801f1b1c0078641097a12ec2968661071e1e7430b85a905e914b6143863b0c9a191a25dc4bb0cc112f600784bd0c6d143e36f85c8897b19841c7879d0c2e16a43ac44bb89661a0223ac3c50d99003e007865688d314b43b743118a3a13c2038c391011e0a1c038400f8dd60c440074347842a0cbe0ab8232862309dc314826b03630e44047807182122074038806f8b4e179c084806e832304243e581f50e7d0206002875480e3168c2d385590bce143c05a406f87d211a42cf85a10d4e19d43b788110799003e007828705021bac03783910c8e18a410a80708017002c02f406f80de003c14382810dd6191c10a80fb0c6e07b40404071899601c207dc2150de5020626588b9016e042407d808105621a0c06840fb8996023c040c62900e314740f4406f801e0a1c14086eb0c8e18ec3d384cb11720f8c1bc803d078e14744754045842a1a52007c0450c520e440478109001e20742cf85a10b4e1a9c2b386750bce034c1a6876f08d20c4402383cc801f01143148391011e042403786210c3a187c2d4853b0cea179c1578873016a0d3407d80710eca07dc007406f8c7601143148391011e042437580810b42168c2d386750ab2179c3b780b508d203ec1f4832709fe01bc23a40818c52042415787fd03ee191c31b82170d290116375851d032e18ec0f980cb02120abc2cf85a10b46169c353857d0ab2179c234832703220dfc04086b509ee12c43238447008a0f320c8c1090b4e179c19384690b4219d42be859f0d4e07cc07d83e9065e12f41e684b1092a12ec3b984f1068e0bf422380930a8e14c402681910361065e3728651007901160da81af008a019c0cb8195105602d2379c24104610e861d883a08ddf11bc17187c107921cc2375c6c70c81139e27382ca8dd3090410c46cd88ca13d2363c5ad0c951ad626586fa879b13fc1e685008c7f1dc431f469b8fc601940314509873a1422016c02d016904b6346812d026e1a6c38f86170b52163c41c888e8d37025422a844b0d22168441c888f0d7219bc1c386110f391a46335870f044a0e1c410468d8966025439986ed0cde0414308879d09b2221c44e468583da04cc37582a68ca71ef4143866f0b461992303c4f311d6181a2a6c0950ace19ac22f80cf0af21ccc1bf83890736004424b8499041e084427a8529088e1532306c57911ca1cca2a6c54d0b6d181e3cd83c68a9b11c42a645f9821202544014327871a0c9c1f443cd879a11d22e8c3c508d613d22e7c66b0ed916b632a85ad0cae223433045ad8cae1954084873d0c8e173c1bf83910b5a18a229fc0950eba195a01bc5250a7e00da2e7c6570caa025422f85c98aae1d722d6c4cb04d20f8a2c4c68b08b61eea2b6c34110dd158e097852481f70f3407d410b8d220d32038c10b055e01c41f4455d82b208ba2a8c153030d146e2f4812f044506ae2fc8265095212841a0800704a606ac0d183048a2f100c10f86a48207040c1cb85088a230b4420944bd88ea12f427f450f80de0fa2284c6850f39141e1f188050942132416983548043008416e41c383da070a282c2170d9913ee10b86a489c30014003424d82e21d1c1ff88e1049a04a2257c8790c9d07a613484f309e215dc01e40f78c76099c1278463039102262d4858f0111025e09986eb0e19022607b80970422022207bc1e901ee0aac08082b08923098c117446987962062230c3f30ca507ee0a281fb0305093e265824e88bf19ac33a8710862b09e418a410183ea1f8a07bc0f7020214ba04bc8df012d0fd613385da812f025c11143e38a3a13ca07dc0fb07c50fce362867687c307b43f243dd826619dc362881a877f1a441154147848205dc10a8403028e2382118c2190462210c1174189880606221d9c0a3000d0e9e13786c6874711ec14f8510804b0094208437b8806107a1b0c4cd0f410cae26783db0a210c3e0b0841085e300f431442bb8fbe1d02127c26709e10706208846908c20c141d38724831305e420e40cd8b221c52014c1c1060900660bb87470a0a0622009c0130052006427d8517019a0f6414b82430a1a143c25184cd118211f20ccc3370609006600c80cd11f6) (ReplayFast.packedGroup 6 0x18ea00ec3bd04d2132c2eb801d021e015410180e301ce094405480230c05086604d800f008e18a41de826909960094320809502ae18dc04b863b0bb6202a0abc02505760a04023809b0996009400786410c520254134821b04a6055c0c7865d0f1e086400e863b027a114c317822a803b09a410d88e30996175c002819f0f4e080c00e421984d2086c47184cb03ca07cc31d8005033e1e9c00ec0070cf20072060c42b0c6d011e10c808f004a026c27c8345054619042d682a10b3e1684353866b0cea089424b849b008e059c3e7863b0cbe21d432e88d901ba193a023c0250c82023c15085a10cd608941078499092e082c04587330ace16a407e809b0996091c14080470c76099c1298255031e02dc06780d100220dfc1cd83890a62176c17e865d08e211242a940478516022c04780fd0c1a15843f18047019e034c1c480c0854303f415082aa8577004c32042a181fa0ac4012864101fa026c265821b050207cc31d826704aa02dc129818f0a9a155c076421984320a842d0866b004a023c07e809b0c8218dc0ea8473044a04ac389849708ce1d04296865e84330a842d0866b0432009404780fd0136132c320863703aa1efc2b4869a85431a8c31b4219804a023c07e809b03d3099c0eac6410c6e0f8431d41a58c6e08643aa84ba804b026c10a80250c6e0904053862901fa019c022863b03e613e41a282a3055e167c35381a502ee12441a341a58482085432f87d30c8e098c11840a784ee08c2033c28700ce191a012c1f7013613e4053848f095a197c01281a50cae10bc15f864f0b420b8c33a87d70c5209dc215865d0f220ec40ea41a5804a029c256865f09f2026c26b8345034a07a41de82cb0cd205ec2158239885e23fa0f4c0a709f2026c256865f004a069432386290a9e193c17183670e4e202c0eac6a10575069610a81f70349009605384ad0cbe13e410a809b068a0a8c140828704d6191c26580250a3a07a430340a7814e003c0fb809b09ae0d1440081d50c8e12fc11c8629077a0b2c07a8669055e05ec2cf86a70a0213fc1e4846f0efe0b8c1b386bc8473029c40081d50c8e12fc00787630a9e167c32786a706ce140437784fe83ab2004053800f042a07dc04d84f9034b132c13180250536018c0d28629077a19a427a871903aa1dfc19c82e306ce0fb4393841f079e100c0038305059a00ec17941d5847205e43aa8504834b0a6c26580cb01fa0abc2d18559109e193c17183670e4e22cc0d284f507720c1420084430d5506962658719087e0c14235812706f60692053c2870c8e2004140800f013600961318215068a202c1fd81570d4213ec11a8343014e1f7c012415789960ef44718475100a0c1204dc09b0026190404d84ad09f20a8c10a865f090618dc0bb8241047e055c1ae81470542001c0ea818a86bb09040bb807706b9120e04d84ad0cbe19840fb84830c8e0a1c09b82a90c76168433e88c7088e23e40af87408907026c24686610c3e091c2418137010318ec040848782961df2241c09b091a198430f81f7095a004c40586190aee115c39a448186761522234c26904ce188a1e7c4010fe509360a4824c833f09940cf424d843a09320f4c4cb03d1019e13180fa8017019c005431d800a1f1a0cbc279032d0bee13c85d084470ffc3a24021863a00820b3c66503e6167c2d086a70cd608ac112813d092e1b0c32e87cf02cd022e04582110449026e04d866081db03f4275409b8966026c24180ec82cf197c237872081370a2c14482230136003c1ef82fb0cbe0d2c38f88f907f6059a1a5c6170c2216a42c785c50af21ccc1a580150e2d0d2e10785728447088c28481370136190431d862902a209cc319419f800a238c129819f0346001c334834b0609088e111809a8697015c2e44223850e0a0425986410c8e085c12082230c5209843b4865f0842157432e422381fa17f430b85a9056207cc42f863a826f07cc39b88ba8137026c330412d892a11a204dc34b025a026c31b40ed8e3e121c2cf86a7090213fa04dc4b3001e0f7c41285870b3e168423886a70cfa1e2c3ce84d9070e16d404d85d901da0f3a096c12d0c6d026e0fb84b30562168433e88870f3a136409b83870136022c2db88df04450d2e33086370c3a202c25981f7001e0f7c1a585778cbe0fec32084b30c3e18a40fb8281050e0a2414586470c32085c13088bb08ae238c30b86130b52172c41c85330b82193418383050aee201a326c42f0662122c23787c88c3b109c31b46198c8218ec32380810d910eae1d585f48bd318643de407181f201c22b9c5e9111e137c41e416d8ae605b2304c75b0907182c24186168bff1a5c3de454f909e19ec3fe44fd877a1ad2058c5570161036607e80d889bf03e44194473904a1b14399434b8552167c2d086a70cfa13fc240871e844719ac33e8223110e2082018c105107200c430442fb89660a2414582fb03f21f8c29985e1065217fc38f860b0d4e0f3c27e4329812a0e1c1a587ac85f70a2c144809508e612cc32682fb0732115438784df0c3a0ca42a784fc8c9b0a2c144868d012a193408282b10b42168c3158559001a02b2326c28b05121a3423984b30fc614cc2e0834b1116112c4438613084a172c26ec33109150d2e04a838709ba185c308858f0b8a15e41a5863f802a17a209bc2b10dda168409b8690825b)))) (q (q (q (ReplayFast.packedGroup 6 0x191c050863703231dac210865e814307b436a82b1008603d407e862901420edc13080e680df01bc3508511000d01a6144828b021201a209fc3ff076504c63f086cb035d01a63c0808d02fe185c09f81310b52163c2b5888f0fc201a4367417f8f0202343d540ed8966004c30440898e3e11340444097854204da044c4590111011e44386a3113216841b785b6805f12fc2cf85a10d4e19f4277875b0cb5000e32781910c82004c0018647050e12fc106817f0cae0424414859f0b42168c2d385910d4e19ac2ac85e704961c5414784ff0a0222dc04b8437039e0f2c19283e9005e047433b402f8a4e14a41ca85b6800713e4151802f0322000c19d804701da18ec26583e30a7a118c28e824e81db00bc0c880030676011c26584f9054603b41f183ad0fbe0c42076c1910c8200bc001833b008e13e4151865d027a03b4140828d0c5203c628e884881db0cfc10d86a50996094c222851d0391011e265833f076a0d8c35984f5069e1fdc18d87c50fbe0f541d080a4804b03b4314400383221904009864f005e0a8c0238647050e12fc10680250cae0424414859f0b461644353855904961c5414784ff0a0222dc21b81cf0796025c078863b000609e408e828d0c5103c60d4819504f6032c2934097810a02ba012c33b067e00bc0c883b506c61acc3fb8025062e18ea012c02f01e20cec1da8363004a1acc04180470c8e0a1c19f81910c8207cc04b87cd0c6e0a6432f40f183221904023864701e21972023c04703d200bc265833b067e09463278299049b109432f40478322190401782690c52023407e82670c76197409e804683d30644320802f04d218a404680fd03d108be2ff8646832308bc07d822f02fe195c084864f005e13e415186370676094413a8647050e06443b185a3049a156431d883b0ea106461a284d70c5223f40c84275867e132c10b83e3013614f2128c37b0cb908be327817f0cae0424017826b04ea09dc31d8629103a168c2ac824d045e18da126c109006a0bca117c24105f20d1a0bfc02f000219541af83b506c6219c163802507fe05fa0c8c0a10a0d04a6143812881e30a1c01780f10c5209e431d8129827a0fcc33240cd91b60c72012c4a1098e132401240b383e604f447640478fd208aa017c661058e011c01780b30c8208bc31d8155000219541af81910c520934323800f041a20a432b836304321adc0b8821d07fe020c0948225031e03342c2424d8cc20b1c017822f0c76000432a81910c52086c002822311b6195c41480070b420b6433e86ff0f0508be330802f026d064633080b30c820b1c01780f10206191c200865681671984163802f008e13e41518159048208541178233049a1d54314850907661952017c047058e19843278281050e191c10d80010caa0d7c111865702120afc32082510c5200bc31d80050712236c2dd402f82120a2c01780b30c2e1c7c3ce8313070606443bd40b382121b4a017c289051600bc01987e30a6602cc30b858f114e224a059c71f0f3a0e0c05942bf82b209041e783cc820304ec09782be808f0b1c3308637008e191c143833b059618ec1ae862902021904007882486bb0a1c32780350ec616842d1867d0ab203f419f866102061e7432b837f07610b2e19d8661008e191c32786370596206c00786410c5202842d0867d067e0a1c01a879d06fe0d441b184e90cad0b2e33080470c8e18dc40d800f0c82168c2ac81a90c9e00d416382a3019603f413e86a111361aea080c21511cd011e31b82c70cc212cc10d80470676040432080130446195c414859f0b421a9c335867d09fe0b2c1ae871e82030b1c10d810107ea18a2080c0fd0c9e00d427240b388ba113c17e40478436193c31b8035058e198419d84030c820b3430b879d06fe011c32b810901661dec165810088070b1c140864f006a02fc31d81ed0806195c084877a88070b1c200c21b04470cfc02386d10137134c2f9404786c60cfc438809b008d02fe364825f01461e9c0038223017e1ec21fac2610d421a3a19dc0010ca908161c3833b04090f8612080a1068d0f3e051823286f70dec31b43b186c6226c1a8439b8c52078600281e10713099410d87a511c60c120fac0fd011a02bc2ab866b03ea08aa150c28905161b8c09e8617054216a42c782b11126137a1bdc42d0c9d0dbe33582ca829718a40a588aa86bb10cc44b400f801e03c607e808d0fe9003e1068287002612cc2cf85a10b221a9c335867d04961e2c343871f0dc203c41b78085001d011e023833f0e4e17cc03c42f383da1dea166c5a90b1e20e43f182cb9126237c04287be83570a0414381ab0c8d02ce084803501650afe1458289111d0aee228871e85431b8c0f88617119e14ba128c08d11061e020fac131027e04f4335867d044a1c7c2268899042205020d5c1ab04a10226476808903ea185c44c888a851b03f404687ea84a3001410cc3b710cd076e05088c5113d059e228862d0d45055e3fb80a4821f116c42240a989960fd204dc1db05c901c61068646808f128426984d5004b0b4c1a7401d84ea052c11a400f86261592000c0250026007400786470f7a1cf425f8653041a161407e80f90b221a9c38a824b051a13fc280836f00e211c40004025804a190200ec00f050e191a007c0250576055c023802501360d1400786410c52025410c801d02ce) (ReplayFast.packedGroup 6 0x80c21d8443037d017632384b909ae0a8c02e865702120e3c35783c90a3e143202ec64700de0172018c4d711f211542258767010600c410286b880df09cc026405d8972016e31d83df09ae040c237845703e6136c30b86130b52172c245805b0c6e20e42de8427085610bc32f865d066211dc3508741060e11b202dc2150ed60904460865f08fa1084212843b0cba01bc327404d81960134213842b085e197c32e88ff02f21a8425e86ba809b18dc0ae8241046e02741e6401180b603f4040805b054a042408280f901fa000402682470b2e07340e984570126026c3b8809f0b6a0bf42df8547002215f42fb842f00b9024e30985cb0c2e160c0d9848b085e0c3419880110a8e1702026c05b054a042408280f901fa000414080f108ae085c12382210202165c12a81d1039a02dc07b809b0ee2027c26d85b50a46125c24984950b7e1504008857b0afe15f42e285f701b20d240418087012619cc43d8120802306cc0d78011009903de0e681d308ae182c30b86130c2a160c2e581b3035e122c008830d009a15142a085430ae216ac2df83d100ba02fc2148523028612d41fc843881e3134433140ed8886049a02ec05d03a6137206cc05d03a6122c174833080b7036407680f10562168433e809b0ee203dc22b84db0962000415885a10afa085c140810104a6063c0d981af0022091c17e85470b36016c02641038f52195a080c2610c5103de1cc845d0d61016e02e805b052103c60f980ed8102036606c84951019030636f85e3114102fe25b8387090102ce0188596813f0e643d1409b896e06c2044c63f0e6501a610981950e29019e106849d0d0d011e09d822a801f146c29440038006003c19d804700ce0eb429e87df02e9019e001833b0402011e00784f90546011c314806900ce18ec28e819680cf01a432b8109001e0cec02386290cba13e415180670c8204f423080f10c8d01a600784d706760d1402388fd0c521974001836900d2019c3208013011213d404d863b0356028417d84630c8e0c1425f820d0ada020c34385850b221a9c1258501016e0f242ce409b801e000c19d80470cba18a4033864106d21084094865f0c8e0cfc28b82188113003c13482790c8e04a431d4067801e011c314865d04ee0222023c65d01fa019c0238641011a1fd4323800f09960cec27c82a30a3a02cc07b4047811213e4023800f012e03f419d834500060b9c13186470d820dca033c003001e0cec1b483b501fa032c32e80670c82023405987f50c76191c2ea846308d60c141a081570ad9019e0078067012f07dc0f9838080cf03f432e8067055e167c35382150006003c19d806906d20ed41a280970c8e13bc32f809f06be12aa04bc65d04c6022607d80c080d30da41da84a10b661bda033c2150676003c1408287038609ac03386470c7618dc26581f308a604d435182530b42063c2be81ae805f023c29a82aa801f1984034802f0cae042419d80030112190404b82ab0206003c314809b0c8d025e19d800300d20a1c32380970c52026e10d834506be0804089809b1185025e143864704360a040448641005e0cec0018069059e198432b8109068a0e5c0bf808d0f0204ac387861706be16842c7856b0402104c36e810101a2026c18f849f0c7602dc09c81bb04b1022619d800300d20b3c330802f0cae0d1402380891052168433e835f04020d4c1bf80a309c61a840038447105d0226001833b00d2011c04486370cc200bc32b8281050e191c05f863b03da04fc3f04069805e195c084833b0cc212cc32e80ed0c82025c31d804700d20aac08185a1001e18a44488647000a1c4c0f0829b000e08f403186370476235a034c0470cc203b432080970c760cec017865705020a1c034839b0c8d03b6076863b042a198401786570676043c081814a821f03b431d80470676198414082870c8e078412f81670c5103b6330802f0cae042425982ad0cc200bc32b84b3021e18dc10a82810321011e19d8365000500be01781470c8100be001833b005e073c1678369008e18ec40b81c0808f011c09b8660808f000c19d802f039e0b3c1b480ed008e18ec31b81550381051e330802f00060cec1b484b30112051c31b852d03b7197c350872a839f0da425283fd0da2199a023c33b00060da4076863b035618a433082cd0c2e1c7c3ce8313008d03b619d8003005e0b3c1b480ed0c2e16a42c782cd0c6e040431483b70eea199c46d84a50dad040607e808d056208ac0f88100828f0a1c323821b0cc200bc001833b06d2070c1fa863b0c5203f4044863703da0ac409fc5a10cfa115c271837f0cce129435086dc81db22ec3304089859e0564207813f10a500be32e8661005e190404480ec81430edc0f080050536236c334831c81131974330802f0c82025c31d800306760da414082870c8e0784314808903ea18a2044c6410cba1c4c1668617011100be32e80a10c760cec33084f9054608540e7864703b618dc07d824102a209cc119862901461ff40038147005d076e330833b014218ec0e181f70e6e0aea0e7c0a10c76198412f808102cf03ec0b386368387000c1b48281050e191c12f87a70da2070c3d884a109aa0d3c164830483870ecc24340a18cc21b8c30b85a900060cec1b480a103860aac31b80fd0482076c31440a1842a198437186170b520cec2598281050e)) (q (ReplayFast.packedGroup 6 0x2e31b821502ee0114460815d0411002600480fd001600ba004c00b0012004400e85130bf2195a00ec011012a0004004876100160d14019804d0c4e1f64414803d0b42168c2d3829d0cd615642f3850d003a022c39980b5079211a409d812f00da21e43428036809b00cc008800100121d84026802584d20a74012404d809a1ef42c6855b0a7d01363228109007900ce3148011012a00040048053077a13f413c86e70c8e1ef410685850b1a19bc2c885c70b4600043b0800b0c7607cc15380f5077a0f7c26b870507b21e5408d83f108760cdc182804d0d5200ca026c4c1098604b201ec00b10c2191a008c6410c52002413b801100021d84005865700a2042415585a10cea202c13b804d06fe00f435086bb05b6020c3a9404d84ee085402884f50fbe109c32f83fb0d7d004600080090a26004431440098cc201343208629012a019c2d0866b0cfa1ccc3de809f0c8e18ac004813b09c218ea033c00b05560aa433280f903d618ec04984df0cde224c04585790f7a047c294864700121382026c04d0cc2002c31482610c8e12e4139863b03e6115c39c404d8cc218a40288215001607dc15485a10cfa013432384b909b6115c47c863b0ece020c3aa800b03ee0aa42d0867d0972136c22384570c76057c1ff84110582027c04d85a30ab219d42cf85910972002c1a480af09360cf407c8564809b18a414e804c80a318dc12081a480670d0c464403183e618ea005c0010016198a00ac3b9002711ac373400b800200c43b082810e0a004c019800b000200c43b08095050201442aa85570ab219ac33a845f0b46179404587330af21ef4407838d07220ac410584970932126c10786470c52072c3a5826911c6005404485df0ce616540c7843105220c14079847507ce1974224848480a3014400540338502000401887610e0a195a016c879006600b2028c095015d007600e84f2805b17ec1e940258a1613cc1bb88eb09e210ec182401184ee208a005c0310022190414082850506002a00ec70511d60ddc1e3400b80021d8438280970cae1f842d18559004a00043b087050cae025c3f085a30ab2014431b8109005a169c2f383270b4215f410a80cb04ee02bc3bd81070106021c005852f046a0074294812b0c7606540d64051842a09040538024805301440df40118c82191c01480110027042432b40118062195c0088013012e1f842d185590502085c1318253031e02bc0418235003a04ac350863b0262114c32e403180221982014c01100260a0438185130cc1004e26284d10c91004602d801300220202009c08f002613443238283050a0272009c28107be040c0098637085600c423b847b085e105432788ff06ce0b8c0bc80630e4e00a4003403185460044122863707b2023c04a8281049a193c1b3806700620c0c23c844301a601ac14280eb0c8e07542f887a5018d01ae04a8001013a02ca018c281060a11f41b581c703be08fc105821b0af2191c337828500d5004e14083df020611bc1ec817d0062193c1b380dd0cbe01bc18184790886034c00982850c8e086c12985f1017e031a069c08f012a0a040e582830c8e086c12985f1017e18a407e839d0562030638785a0817f035406d855f00c5004e0478013013b1ef433780938c22026c0354013811e0f7c00086470b2e0a442f8810503f216542cc80b7056216bc2e685a705c20f4405f801280df0f64018864f06ce0374033865f02fa11bc047801109ae0a04151830508fa0dac39381c700c2077c0ee81d705be004c14286470436094c2f880c306f2045413f83ed05de05bc2a880068027004c000806b0cde17b42bc87bd0932083c148841702da1652035c5a30c2201aa033c28105fe0c04199847d038e01840ee8067050a191c10d82530be2031c06d80d507d9019e18382ff011e02540378629018e03f42f880670c8e07e43f8406f860e025400083bb07da03d403381f905621fc42d08647052219ac2eb85950c1a18ea033c095000214bc2cb84b90f7a1fc4194866f00bb1844444403187b2023c04a82c50f0a01bc2d0855706fe0e7431480670062093423b8305068617d432384b905060d2c02e4031811e1e141ce862906fe0f64018847b0cd2018c19b83ed06b6106c4134031860202540338785070e000423e865f038e024c018406781d602ba018c30105fe004c0188597096a0fdc03340938f0a0e641c38095093615e433780af0c2203e416a408f80221902040c641111a195a037c7850732025408281f903b20ac431585a080bb221c04a8785040a0e6402e4031860a0c1c35c40118002198c008864700de00c432b884b0c6d010e31a863a806300443238283050a010c0378637099e133418284b10c3e18a41dd81f707b2128c01884db0c2e184c2d485cb056203d4213808108de140c196848a8103197c24f87c88063187c31484570c7609cc018406f8502010c251824111821d1c0be80110c8e0a0c26684cf09ae0a8c03183cd060a01940ae823100120c1c1198083013a12f413e80fd10820e740d4885b0c2d01ae443809f00bb1ae444488368087010c02dc0010cc5010e0088647050a0a0c14086470972000402e862901fa023c420839d0c2e18542d4856b0bce034c0688043017a016c32b80c107d20f4c03585fa80b708541ef805b02061a8c31b81510ed60904460806308fa) (ReplayFast.packedGroup 6 0x14416f835711ea1974160832305da1d6c32786110b620baa007c00d0cc2002c31b802b0c82002432a81a900a60aac32385a109a2086c14e866b0cfa003c041808d033e18a2007c21b0cc2089411584970256136c00788f8801b002c31b802b0c82002432a800d01ea03f408486290cae0edc01886470026020c1b18601076e00cc1b183d900a20d5c47a865d05da0ad2009c6610972195c31486550d0e19bc30884db11f205540178050801b19840058637002200ac32082a3001a134426784cd0c8e0a1428f83050962002432a86d100be020c1b18318801b0044151851f001618dc330802b0c82004c04680150c8e13e400640158d0e0a1401b87f10cde0e7c1c5805c801b00ac32080090caa06a4123821b001a0554007400d8cc2003430b808d0cba1d6c24b8658801f003c111400d811a16a42c7853b0ad60ac41158225015a07ac0fc820f042200342cb852101de150406880cf073e013a009c6610056190400486550c52004c04880850c520f7c14086610caa0d8c02881030142197447c846f0c8e013425c820d05060a140fc88a50eb5004e1b180510142197432384b90d0e1a243ad40118012195431b800b09f200442628045062a00f4320862904ce023432380150cae1fb400586370022002432a8281098a1434285833f07b6004c231844308f2110403184ab0406215c0a98028802714f40098304802b131401e826709f20c5400a867108c60c141eb80c50b390046004865500d6004202dc20d09721a1c01b85850cde16442d1861104960aa440984da8023002c31b80670cc200ac32081a900a6191c268829d0a1a0a74004865500b60f643148657011a0e5c008406780121954033806b81ea03f408486290cae0edc1b187c280cf19840158641001219540338629011a01ac25884d1099e13343238285006e0dfc02f406b850213e428687030792195c1cb870f006e16842f188d505620f940f584890b2e138c07786170ad61812033c0090caa0cfc330802b0c82019c25884d1099e13343238305050a0f043a1864f00be020c1aa82d3104d017e343805f0cde195c30880790eb61972033c0090caa0cfc140802b0c820a8c285850d0e060f6c32b805b0c8e0a0c142805f01060244042806706c2110c21d84790cbe018c02a8203037e055447d40678c8e083425c830507820164033806500c2152c23e852505321974190875a80cf046406f405f8d0e00dc3f8866f07260e0c02e405b86b20782029c20d09720aac2cf85a10b2219ac33e824904961a1c33b86e109b6047421a807f06da02440a0402b8012195407d82150482054413982330c52020c05180fd000e05c43a3828103f600ac2e980ac807b21940e44031876e0014066402f893e133c266863505a61042007c1cf0db9002e007862901fa18ec31b802f0016144c32b82f50b4615640188641011a02ba018c0090caa131419f80fb042a090427684ab007a0d9432784290cba05641ff8030807b0cfc17c83508017003c31b802f0012195431480fd0c76002c3208181011a195c29a82f4801718ec00786370012195401782a30016195c10a82410c5200f4041832e807b0bd42d185590751002e10a86370482230426283d90ce2002c3ee811a805f002432a833f0c5203f431d82a30cc200bc0f984570a3e0ac41b185a10cd619f4271837f007a190404688a8807b03ec120886704fa0a743a340378dc21a243434031876608ca017c6610012195431480fd0c760a8c0f984570562168433e84e306fe0e5c32b836307b20fac1f7807b0229009618f846c801f18dc31d800f00621974229802f0c8200c432e80250cae04f401b86470cee19bc2d182f4806f09a42ef818f03e604c2012c13d001219541e184c50a2619c401284470c8e19dc2c6858b0cde156c2c085a303e610840da81af0cbe064c01b80f50852193c1b485c30bba0e94182829f06c100de004865501960a9c14082850a1622d41b0847b060a19a403183070b86019402f88b70c9d00c626280090caa0f0c19f820104a100be13b80fa801f18ec31b84f90cc200f4320800f0cba116c09e8037005e12c426880310c8d00de09e845b001219541bf83b707820ebc4578657060a16842f1810900b610c43f082ab0b12138c0f881e70b2e03bc07984970932126c30586170c220dc41f2858f0bd6224c1848408805f18dc31d8661007a1904007865d006e18ec330803d0c8204f422d802f0c8e12e4018c71d0ced00be3308009053a195c31d845b0caa032c19f836307b2040c017803108de013421080f50cbe0fb41d184770332018a007c6370c76198401e8641001219540078053093e128425884d1099e133432382d306aa020c46d8687029219bc20886110d25003e00486550c6e198401e8641076e003c32b40538c6e18ec330803d0c82003c029405b841a12e426d87350c16185c0f881e70b2216a42c780e90d0e19dc2a58091010a158a007c45703e60bd439a85a1092e12dc335867d044a024400740538012195432b8051867e0d8c1ec82c305320b9434c404d8d620ac42d085a50cfa172c26d8887091612dc18585b8807b00241f08654801f1dc426d84e3092e0e4c007403788b60bd40f985a10e6a19ac24b868a801f16dc1128085001d00ce1b18854805f0f5c1d5401d81ca01d407040098012016a008c0c10555))) (q (q (ReplayFast.packedGroup 6 0x5f4006406d887a10ec0354041843e010201dc03b066a01f2034c02302d50106020806d000a008c12b40598196021a02bc0e10c51015603c862880a701fc314404780aa18a201bc0570c5100a60868628804b01643144023818618a2010c4f908fd005628a8662800b087c002400b8066058a004c0010051000e00486550006198c005800f0cba000c0448662801f008404786410efe109c16780330116014c00a83030682133c2558125012218a400783550e5a0dfc0128661008e023401b85ef0c8d00563bf842700a600540918407047100560be808f0efe109c0458053008601a401180148123236c1d78354811f1dfc21381da8083010431440898856002a037c0e70c510086405877f084e012c010806f108d020e2c6855b0ead003e09288db045a003a015c2d10055020612d8628802b0cfc00a4045808a18a2033c0670c5100fe01f863a803b007431d4005800a18ea012c1a9004901ee0d480ec80ef07f431d40758f4e18ea039c5690c75015602a863a80af015c31d406d834218ea034c1a902c9016602c863a80cb071431d405b88ce18ea023c1610c750116136863a8083099431d4031806202c201fc001074d00a6014863a8073018c01d808105ed00ae187863a804300cc01c401d895212841a182530f62001c0d181730609006e137863a8033131c0204017800213ca009c00100b5003631b800d004200640368171048610943278007031a23ea006c6370042006403d800d0caa004c00e8281052e0a4c32386410cc617a43e940138c6e0084121806d0316215a006c07b0c6e0084121806d003200343308013002e007410e8857003601dc03a83c3011201a200ec243047d005e1218013002e00fc0c1823f0952087442b802700461ab200bc64f002e108c32e4017848608fc12188571162081a009c6410526191c14b8663097e0a541408661008a18842c78593002618ec106824b016e005c42c8628802f09bc1e1810d1179004e1498647041a0a5c33184bf052a01941408661068a090c210824b0cba02dc009862911fa09c408680e3003a01cc01588da8027083404680470025003603d8637004201b400c800d0c76090c36c400d801a19740d484d704860cfc39188b10c8e060c22b866d0c161a9c02283cd047e005c16c8207094e018c2088355004a10fc21d81e2808b0a0414b87d30cc5003620381a90486108c327818503160114006816880f70574010863700da090c0c2406d8c6e1e5c010401980320086010864a803318dc03680190c9d01de42b856f0046143a022c243052a1e5c3c640198c6e209c121804500320a5445880768043000c0058662803f102c20682c102560efc1a64001811e1a7c3b084cb003e0084003814f0292053432580010c7a190c31883dd0c71008626384c9060a024424f82d70815007e37b8099012e1a7c0498091011e04ac03d809d003e008404680950c49008632a8629072203fc2e787ae803f04ac26484cb11a2008407a801f0c8e083440a401f91a20acc15b83c502fa020c006809b0192059400f80e4813f025432a409d8126190204dc3c50ae9026634f80930c82132c323820d011e04ac13886290caa0264114858d0ab6131c2648097060a024424f80990e92202204bc08f116218da03dc06100f5024e047814f0122127c477409189921f7a047c4c9098e0c14232874e811700cc385407b80f613da044c3df022d021e1ef83c6810b0d9c32b40818672195a03fc3bb0cad01ee1dc865680f30ef432b4069876a195a033c1110cad018628c865680bf119402f403d809600f201cc03900ce10ec030401b804e006a009c069002501d615c84ed057900160d080051165006600c865e80df062432f406d83fe197a035c7c10cbd019e3e8865e80c31bc432f405f91ba197a02ec7410cbd016e3bb865e80a71cac32f40518e76197a027c17b0cbd01360bc865e80970b8c32f404582ee197a01ec41d0cbd00e620c865e80670fec32f4031873a117a017c13310d500b6149821b04a500ae0a486da805309bc2ed402189ae139a00ac2cf0d59004e25f824b0e2a02e405d861a8023012c399400f80460292006c123024a08fa005c00b0c6e004400680290c82144c0048655098a135c151833f0056003c041808d0c5223f413c82fb0dfa0d542ed836500420b7400a80e6801f190400486550056191c28986570fda190400486550056191c2898657021213e41418285001e004c1bf853d08621fc434381f90b1a14cc29c85e70bc2034405e819a8027144c00486570212190432a802b0c8e003c1428283067e13e4016835106ca004c327402d8012195c08486410caa00ac323800f050a0a0c27c80cb0012195419f86410026193c1b281568027083408486870ef216342f38765070a00b2007c28505060a0432a833f098a135c27c862911fa09e427a846300260dac007832b0fe21a1c0f281f90b1a14cc2f385e107a600bc1a88365095d00be46d80d7043a05143c481bd033a11f2015c33f098a099c14e85690bbe0df43d387b10a7a02a42ea8405037206dc0bb800700c600e40c34029801a18dc022800a802b04640308203034d004e235815a801f0f6c2ce400d80220a8c28f800d0cc2002c31b802b0c82002432a800f01ea03f407c8629076e00c432384b900b6020c05583630c020edc019836307b2) (ReplayFast.packedGroup 4 0x2600786550c82027c002800906fe011c012801b00e20042012c77f00190046019803b005204ac160810b044d00163208005005a0034099864f001e195404f8010800b000c006802d0c9e00d400786550c82027c0028293045d0016006802d0c9e00d400786550c82027c3308031001e1954016864f0c82003404f802b000a1fe4323400580ce0114040807500860c14029802500ee015c002402b8c8200ac330402d8cc200b4173802300960214027804d0072001a016c6410057003c4468654803b0a4c01984ab005a01ac01e807b0039004e020800f0066011c01f80090056014442b801280b3013401e40578f66019202ac0610002015429b403f80c200fa028c37500b1006600c82f0804300cc010400f801e0032015c02b00f1003e0078078808f016c03c403f807e01e2021c04300f1002600480788017002c03c4017802e01e200ec01d00f1004e00980788033006403c4001800201e200fc01f00f1010602f8078806700cc03c403d80a201e201dc05d00f1008e01188fe806f1f7c03c4029881601e2011c40700f1006e00d84cb007a0104149806900c601d40038077008e00a401d8304800b01bc02b8025006e008c1828005000d00f62658072800b134c002402180d601b401e81df004101f6213800c8007000c32540798f1e)) (q (ReplayFast.packedGroup 2 0xcc01d802900b2009a000c0010436097400e40118022001402a80028023000c004800d0c820044041802e802300343bf80050a56004c00880148027006400b4011801e1954320809f00660044010801e80230014000837f004213d2004c005001200fc001400980060014006800f0caa0024009860f0c9d) (ReplayFast.packedGroup 1 0x3e80250002002c1738023009a001a000c02500060044004800d000a07bc320800f0caa00043238013088e00dc1b580488027)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2383241 : (runProg 6 (evenMask 217) (s2383241,get4 s2383241 0) p2383241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2383241 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1219,(R u121 Z2525 121),Z3854⟩,⟨(R Z410 u11 11),Z1553,(R u56 (R u52 Z2860 52) 56),(R Z410 u11 11)⟩,⟨Z772,(R u101 Z1892 101),(R Z3234 u64 64),Z772⟩,⟨(R Z991 u28 28),Z2330,Z3531,(R Z991 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R u56 (R u52 Z2648 52) 56),Z3886⟩,⟨Z485,(R Z1603 u79 79),(R u121 Z2940 121),Z485⟩,⟨Z833,(R u101 Z1940 101),Z3317,Z833⟩,⟨Z1054,Z2351,Z3615,Z1054⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u91 Z1422 91),(R u101 Z2738 101),(R (R Z4031 u60 60) u124 124)⟩,⟨(R Z625 u5 5),Z1712,(R u57 Z3123 57),(R Z625 u5 5)⟩,⟨Z887,(R u121 Z2096 121),Z3372,Z887⟩,⟨Z1126,Z2373,Z3696,Z1126⟩⟩,⟨⟨(R u71 Z321 71),Z1532,Z2786,(R (R Z4165 u60 60) u124 124)⟩,⟨Z701,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R (R Z3183 u30 30) u58 58),Z701⟩,⟨Z909,(R (R u107 Z2217 107) u123 123),Z3445,Z909⟩,⟨(R u71 Z1175 71),(R (R Z2456 u44 44) u64 64),Z3757,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z35,(R Z1232 u120 120),(R Z2566 u58 58),Z3868⟩,⟨Z446,Z1562,(R u56 Z2875 56),Z446⟩,⟨(R u12 Z777 12),(R u37 Z1906 37),(R Z3258 u123 123),(R u12 Z777 12)⟩,⟨(R Z1020 u116 116),Z2336,Z3566,(R Z1020 u116 116)⟩⟩,⟨⟨Z87,(R (R Z1313 u30 30) u58 58),(R u56 (R u52 Z2659 52) 56),(R (R Z3977 u60 60) u124 124)⟩,⟨(R (R Z490 u73 73) u76 76),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2944 121),(R (R Z490 u73 73) u76 76)⟩,⟨Z859,(R u56 Z2027 56),Z3322,Z859⟩,⟨Z1076,Z2358,Z3619,Z1076⟩⟩,⟨⟨Z264,(R Z1469 u30 30),(R u56 Z2754 56),Z4063⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1749,(R u121 Z3137 121),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z894,(R (R Z2141 u44 44) u58 58),Z3382,Z894⟩,⟨(R u7 Z1132 7),Z2382,Z3715,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z337 7),Z1536,Z2798,(R u7 Z337 7)⟩,⟨(R u7 Z707 7),(R u52 Z1830 52),Z3193,(R u7 Z707 7)⟩,⟨Z915,Z2260,Z3456,Z915⟩,⟨Z1187,(R (R Z2461 u44 44) u64 64),Z3763,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 Z1245 57),(R Z2592 u122 122),Z3876⟩,⟨(R u12 Z454 12),(R Z1579 u27 27),(R u57 Z2922 57),(R u12 Z454 12)⟩,⟨Z800,(R u37 Z1912 37),(R Z3263 u123 123),Z800⟩,⟨Z1024,Z2342,Z3589,Z1024⟩⟩,⟨⟨(R u12 Z158 12),(R Z1337 u122 122),Z2700,Z3990⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3105,(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44)⟩,⟨Z873,(R Z2033 u39 39),Z3327,Z873⟩,⟨Z1099,Z2365,Z3654,Z1099⟩⟩,⟨⟨Z285,Z1487,(R u56 Z2764 56),Z4133⟩,⟨(R Z675 u30 30),Z1754,(R u121 Z3144 121),(R Z675 u30 30)⟩,⟨Z901,(R Z2166 u122 122),Z3390,Z901⟩,⟨(R u7 Z1146 7),(R (R Z2407 u39 39) u43 43),Z3745,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1542,(R u56 Z2808 56),(R u7 Z344 7)⟩,⟨(R u7 Z720 7),(R Z1865 u116 116),(R Z3206 u122 122),(R u7 Z720 7)⟩,⟨(R u91 Z945 91),Z2299,Z3491,(R u91 Z945 91)⟩,⟨Z1196,Z2485,Z3803,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1270 121),(R (R Z2641 u116 116) u123 123),Z3880⟩,⟨Z459,Z1588,(R u57 Z2927 57),Z459⟩,⟨(R (R Z809 u76 76) u79 79),(R u101 Z1936 101),Z3306,(R (R Z809 u76 76) u79 79)⟩,⟨Z1038,Z2346,Z3611,Z1038⟩⟩,⟨⟨Z179,(R u91 Z1372 91),Z2722,Z4008⟩,⟨Z602,Z1653,(R u57 Z3112 57),Z602⟩,⟨Z879,Z2055,Z3337,Z879⟩,⟨Z1109,Z2369,Z3666,Z1109⟩⟩,⟨⟨Z293,Z1499,Z2770,Z4151⟩,⟨Z685,Z1758,(R (R Z3179 u58 58) u64 64),Z685⟩,⟨Z905,(R u107 (R u75 Z2203 75) 107),Z3434,Z905⟩,⟨(R u71 Z1167 71),(R u107 Z2414 107),Z3752,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1546,Z2847,(R u71 Z368 71)⟩,⟨(R u12 Z764 12),(R Z1870 u116 116),Z3211,(R u12 Z764 12)⟩,⟨(R u91 Z958 91),(R u101 Z2311 101),Z3524,(R u91 Z958 91)⟩,⟨(R u56 Z1202 56),(R u57 Z2506 57),Z3829,(R u56 Z1202 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1220,(R u121 Z2529 121),Z3857⟩,⟨Z440,Z1555,(R u56 (R u52 Z2866 52) 56),Z440⟩,⟨Z774,(R u101 Z1901 101),Z3239,Z774⟩,⟨Z1017,Z2332,Z3534,Z1017⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 Z2650 52),Z3961⟩,⟨Z486,Z1606,(R u121 Z2941 121),Z486⟩,⟨(R u65 Z840 65),Z2011,Z3318,(R u65 Z840 65)⟩,⟨Z1058,Z2353,Z3616,Z1058⟩⟩,⟨⟨Z247,(R u91 Z1425 91),(R u101 Z2742 101),Z4056⟩,⟨Z635,Z1726,(R u57 Z3124 57),Z635⟩,⟨Z888,(R u121 (R u107 Z2102 107) 121),Z3373,Z888⟩,⟨Z1127,Z2374,Z3708,Z1127⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z1533,Z2788,(R (R Z4166 u60 60) u124 124)⟩,⟨Z702,(R u107 Z1799 107),(R (R (R Z3184 u30 30) u58 58) u64 64),Z702⟩,⟨Z910,(R u107 Z2250 107),Z3446,Z910⟩,⟨Z1177,(R (R Z2458 u44 44) u64 64),Z3759,Z1177⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1235,(R (R Z2588 u116 116) u122 122),Z3873⟩,⟨Z450,Z1563,(R (R u56 Z2883 56) u64 64),Z450⟩,⟨Z778,(R u37 Z1907 37),(R Z3259 u123 123),Z778⟩,⟨(R Z1021 u116 116),Z2339,Z3568,(R Z1021 u116 116)⟩⟩,⟨⟨Z141,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u56 (R u52 Z2660 52) 56),Z3978⟩,⟨(R u12 Z557 12),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u12 Z557 12)⟩,⟨Z864,(R u56 Z2028 56),Z3323,Z864⟩,⟨Z1083,Z2359,Z3620,Z1083⟩⟩,⟨⟨Z267,(R Z1470 u30 30),(R u56 Z2755 56),(R (R Z4076 u60 60) u124 124)⟩,⟨Z652,Z1750,(R u121 Z3138 121),Z652⟩,⟨Z895,(R Z2142 u58 58),Z3384,Z895⟩,⟨(R u7 Z1137 7),Z2385,Z3733,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z338 7),Z1539,Z2799,(R u7 Z338 7)⟩,⟨(R u7 Z713 7),(R Z1840 u44 44),Z3199,(R u7 Z713 7)⟩,⟨Z916,Z2276,Z3458,Z916⟩,⟨(R u56 Z1191 56),Z2482,Z3778,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1253 57),(R (R Z2593 u116 116) u122 122),Z3877⟩,⟨(R u12 Z455 12),(R u91 Z1580 91),(R u57 Z2923 57),(R u12 Z455 12)⟩,⟨Z804,(R u37 Z1913 37),Z3293,Z804⟩,⟨Z1025,Z2343,Z3596,Z1025⟩⟩,⟨⟨(R u12 Z159 12),(R Z1338 u122 122),(R u37 Z2703 37),Z3993⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z1642,(R u57 Z3106 57),(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44)⟩,⟨Z875,Z2048,Z3328,Z875⟩,⟨(R Z1100 u30 30),Z2366,Z3661,(R Z1100 u30 30)⟩⟩,⟨⟨Z286,Z1495,(R u56 Z2766 56),Z4134⟩,⟨(R Z678 u30 30),Z1755,(R u121 Z3149 121),(R Z678 u30 30)⟩,⟨Z902,(R Z2167 u122 122),Z3408,Z902⟩,⟨(R u7 Z1149 7),(R (R Z2408 u39 39) u43 43),Z3746,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1543,(R u56 Z2811 56),(R u71 Z361 71)⟩,⟨(R u7 Z725 7),Z1866,(R Z3207 u122 122),(R u7 Z725 7)⟩,⟨Z947,(R u101 Z2304 101),Z3501,Z947⟩,⟨(R u56 Z1197 56),Z2486,Z3809,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 (R u91 Z1274 91) 121),(R (R Z2642 u116 116) u123 123),Z3881⟩,⟨Z460,(R u91 Z1590 91),(R u57 Z2928 57),Z460⟩,⟨Z811,(R u101 Z1937 101),(R (R Z3311 u120 120) u124 124),Z811⟩,⟨(R Z1046 u5 5),Z2347,Z3612,(R Z1046 u5 5)⟩⟩,⟨⟨Z180,(R u91 (R u75 Z1373 75) 91),(R u101 Z2729 101),(R (R Z4014 u60 60) u124 124)⟩,⟨Z605,Z1654,(R u57 Z3116 57),Z605⟩,⟨Z881,(R u57 Z2070 57),Z3339,Z881⟩,⟨Z1111,Z2370,Z3670,Z1111⟩⟩,⟨⟨(R u7 Z304 7),Z1529,Z2771,Z4153⟩,⟨Z688,(R Z1760 u97 97),(R (R (R Z3180 u30 30) u58 58) u64 64),Z688⟩,⟨Z906,(R u107 (R u75 Z2205 75) 107),Z3437,Z906⟩,⟨(R u71 Z1169 71),(R u107 Z2420 107),Z3754,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1547,Z2850,(R u71 Z369 71)⟩,⟨Z768,(R u37 Z1875 37),Z3230,Z768⟩,⟨(R u91 Z961 91),(R u101 Z2316 101),Z3527,(R u91 Z961 91)⟩,⟨Z1209,(R u121 Z2516 121),Z3830,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1222,(R Z2537 u97 97),Z3861⟩,⟨(R u12 Z443 12),Z1556,(R u56 Z2869 56),(R u12 Z443 12)⟩,⟨(R u12 Z775 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3246,(R u12 Z775 12)⟩,⟨(R Z1018 u116 116),Z2333,Z3563,(R Z1018 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u56 (R u52 Z2653 52) 56),Z3971⟩,⟨(R (R Z487 u73 73) u76 76),Z1614,(R u121 Z2942 121),(R (R Z487 u73 73) u76 76)⟩,⟨(R u65 Z845 65),Z2022,Z3319,(R u65 Z845 65)⟩,⟨(R Z1072 u69 69),Z2354,Z3617,(R Z1072 u69 69)⟩⟩,⟨⟨Z259,(R (R Z1446 u76 76) u124 124),(R u101 Z2745 101),Z4058⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1727,(R u121 Z3132 121),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨Z891,Z2117,Z3375,Z891⟩,⟨Z1128,Z2375,Z3710,Z1128⟩⟩,⟨⟨Z334,Z1534,Z2796,Z334⟩,⟨Z703,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3186,Z703⟩,⟨Z911,(R u107 Z2251 107),Z3449,Z911⟩,⟨Z1182,(R Z2459 u64 64),Z3760,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R (R Z2589 u116 116) u122 122),Z3874⟩,⟨(R u12 Z452 12),Z1568,(R u57 Z2919 57),(R u12 Z452 12)⟩,⟨Z798,(R u37 Z1909 37),(R Z3260 u123 123),Z798⟩,⟨(R Z1022 u116 116),Z2340,Z3569,(R Z1022 u116 116)⟩⟩,⟨⟨(R u12 Z155 12),Z1322,(R u52 Z2663 52),Z3981⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R Z1630 u30 30) u64 64),(R u57 Z3010 57),(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,⟨Z866,Z2029,Z3324,Z866⟩,⟨(R Z1097 u30 30),Z2361,Z3632,(R Z1097 u30 30)⟩⟩,⟨⟨(R Z269 u5 5),Z1475,Z2758,Z4108⟩,⟨Z667,Z1751,(R u121 Z3142 121),Z667⟩,⟨Z897,(R (R Z2143 u44 44) u58 58),Z3385,Z897⟩,⟨(R u7 Z1143 7),Z2392,Z3739,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1540,(R Z2803 u120 120),(R u7 Z339 7)⟩,⟨(R u7 Z714 7),Z1845,Z3200,(R u7 Z714 7)⟩,⟨(R (R Z938 u3 3) u27 27),(R u37 Z2285 37),Z3477,(R (R Z938 u3 3) u27 27)⟩,⟨Z1193,Z2483,Z3787,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1265 91) 121),Z2594,Z3878⟩,⟨(R u12 Z456 12),(R u91 Z1584 91),(R u57 Z2924 57),(R u12 Z456 12)⟩,⟨(R (R Z805 u76 76) u79 79),(R u101 Z1932 101),Z3294,(R (R Z805 u76 76) u79 79)⟩,⟨Z1028,Z2344,Z3609,Z1028⟩⟩,⟨⟨(R u12 Z161 12),(R Z1339 u122 122),(R u37 Z2710 37),Z3994⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z1644,(R u57 Z3110 57),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z877,Z2050,Z3333,Z877⟩,⟨(R Z1102 u30 30),Z2367,Z3663,(R Z1102 u30 30)⟩⟩,⟨⟨Z287,Z1496,(R u56 Z2767 56),(R (R Z4137 u60 60) u124 124)⟩,⟨Z681,Z1756,(R u121 Z3150 121),Z681⟩,⟨Z903,(R Z2168 u122 122),Z3432,Z903⟩,⟨(R u71 Z1163 71),(R u107 Z2409 107),Z3749,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1544,(R u56 Z2815 56),(R u71 Z362 71)⟩,⟨Z758,(R Z1868 u116 116),(R Z3209 u122 122),Z758⟩,⟨(R u91 Z948 91),(R u101 Z2307 101),Z3512,(R u91 Z948 91)⟩,⟨Z1199,Z2487,Z3823,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 (R u91 Z1276 91) 121),(R (R Z2644 u116 116) u123 123),Z3882⟩,⟨Z483,(R u91 Z1592 91),(R (R u57 Z2929 57) u58 58),Z483⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),(R (R Z3315 u120 120) u124 124),(R u1 Z817 1)⟩,⟨Z1050,Z2348,Z3613,Z1050⟩⟩,⟨⟨Z183,(R u91 (R u75 Z1384 75) 91),(R u101 Z2732 101),Z4025⟩,⟨Z609,Z1657,(R u57 Z3117 57),Z609⟩,⟨Z882,(R u57 Z2074 57),Z3351,Z882⟩,⟨Z1123,Z2371,Z3689,Z1123⟩⟩,⟨⟨(R u7 Z305 7),Z1530,Z2773,(R (R Z4155 u60 60) u124 124)⟩,⟨Z690,(R Z1761 u97 97),(R (R (R Z3181 u30 30) u58 58) u64 64),Z690⟩,⟨Z907,(R u107 (R u75 Z2211 75) 107),Z3439,Z907⟩,⟨(R u71 Z1171 71),(R (R Z2432 u79 79) u103 103),Z3755,(R u71 Z1171 71)⟩⟩,⟨⟨Z386,Z1550,(R (R Z2855 u103 103) u120 120),Z386⟩,⟨(R u12 Z770 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3232 u64 64),(R u12 Z770 12)⟩,⟨Z970,Z2325,Z3528,Z970⟩,⟨Z1210,(R u121 Z2519 121),Z3833,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1225,Z2541,Z3866⟩,⟨(R u12 Z444 12),Z1557,(R u56 (R u52 Z2872 52) 56),(R u12 Z444 12)⟩,⟨(R u12 Z776 12),Z1905,Z3253,(R u12 Z776 12)⟩,⟨(R Z1019 u116 116),Z2335,Z3564,(R Z1019 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),(R u56 (R u52 Z2654 52) 56),Z3973⟩,⟨(R (R Z488 u73 73) u76 76),(R (R Z1627 u28 28) u30 30),(R u121 Z2943 121),(R (R Z488 u73 73) u76 76)⟩,⟨(R u65 Z849 65),(R u56 Z2025 56),Z3321,(R u65 Z849 65)⟩,⟨(R Z1075 u69 69),Z2356,Z3618,(R Z1075 u69 69)⟩⟩,⟨⟨Z261,Z1447,Z2753,(R (R Z4062 u60 60) u124 124)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z1735 u33 33),(R u121 Z3136 121),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z892,(R (R Z2140 u44 44) u58 58),Z3380,Z892⟩,⟨Z1129,Z2377,Z3713,Z1129⟩⟩,⟨⟨(R u7 Z335 7),Z1535,Z2797,(R u7 Z335 7)⟩,⟨Z704,Z1818,Z3187,Z704⟩,⟨Z912,(R u107 Z2254 107),Z3452,Z912⟩,⟨Z1184,(R (R Z2460 u44 44) u64 64),Z3762,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1244 57),(R (R Z2591 u116 116) u122 122),Z3875⟩,⟨(R u12 Z453 12),Z1569,(R u57 Z2921 57),(R u12 Z453 12)⟩,⟨Z799,(R u37 Z1910 37),(R Z3262 u123 123),Z799⟩,⟨Z1023,Z2341,Z3570,Z1023⟩⟩,⟨⟨(R u12 Z156 12),(R Z1336 u122 122),(R u56 (R u52 Z2666 52) 56),Z3987⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R (R (R Z3024 u27 27) u43 43) u60 60),(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨Z869,(R u56 Z2031 56),Z3325,Z869⟩,⟨(R Z1098 u30 30),Z2362,Z3645,(R Z1098 u30 30)⟩⟩,⟨⟨(R Z270 u5 5),Z1476,Z2762,(R (R Z4111 u60 60) u124 124)⟩,⟨(R Z673 u30 30),Z1752,(R u121 Z3143 121),(R Z673 u30 30)⟩,⟨Z899,(R Z2164 u122 122),Z3386,Z899⟩,⟨(R u7 Z1145 7),(R (R Z2404 u39 39) u43 43),Z3742,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1541,Z2806,(R u7 Z341 7)⟩,⟨(R u7 Z719 7),Z1851,(R Z3205 u122 122),(R u7 Z719 7)⟩,⟨Z944,(R u37 Z2291 37),Z3488,Z944⟩,⟨(R u56 Z1195 56),Z2484,Z3801,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1268 121),Z2620,Z3879⟩,⟨Z457,(R u91 Z1586 91),(R u57 Z2925 57),Z457⟩,⟨(R (R Z806 u76 76) u79 79),(R u101 Z1933 101),Z3300,(R (R Z806 u76 76) u79 79)⟩,⟨Z1032,Z2345,Z3610,Z1032⟩⟩,⟨⟨(R Z164 u3 3),(R Z1340 u122 122),(R u37 Z2716 37),(R (R Z3996 u60 60) u124 124)⟩,⟨Z599,Z1651,(R u57 Z3111 57),Z599⟩,⟨Z878,Z2052,Z3335,Z878⟩,⟨Z1106,Z2368,Z3665,Z1106⟩⟩,⟨⟨Z290,Z1498,(R u56 Z2768 56),(R (R Z4150 u60 60) u124 124)⟩,⟨Z683,Z1757,Z3158,Z683⟩,⟨Z904,(R Z2169 u122 122),Z3433,Z904⟩,⟨(R u71 Z1165 71),Z2411,Z3750,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1545,Z2843,(R u71 Z366 71)⟩,⟨Z761,(R Z1869 u116 116),(R Z3210 u122 122),Z761⟩,⟨(R u91 Z952 91),(R u101 Z2310 101),Z3519,(R u91 Z952 91)⟩,⟨(R u56 Z1200 56),(R u57 Z2499 57),Z3827,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1279 121),(R Z2646 u123 123),Z3885⟩,⟨Z484,(R u91 Z1597 91),(R u121 Z2939 121),Z484⟩,⟨(R u1 Z819 1),(R u101 Z1939 101),(R (R Z3316 u120 120) u124 124),(R u1 Z819 1)⟩,⟨Z1051,Z2349,Z3614,Z1051⟩⟩,⟨⟨Z186,(R (R u91 Z1389 91) u123 123),(R u101 Z2736 101),Z4028⟩,⟨(R Z621 u5 5),Z1658,(R u57 Z3118 57),(R Z621 u5 5)⟩,⟨Z884,(R u121 (R u107 Z2093 107) 121),Z3352,Z884⟩,⟨Z1125,Z2372,Z3690,Z1125⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1531,Z2784,(R (R Z4159 u60 60) u124 124)⟩,⟨Z700,Z1765,(R (R Z3182 u30 30) u64 64),Z700⟩,⟨Z908,(R u107 (R u75 Z2214 75) 107),Z3443,Z908⟩,⟨(R u71 Z1174 71),Z2435,Z3756,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1552,(R (R Z2856 u103 103) u120 120),(R u1 Z392 1)⟩,⟨(R u12 Z771 12),(R u101 Z1891 101),(R Z3233 u64 64),(R u12 Z771 12)⟩,⟨Z982,Z2329,Z3530,Z982⟩,⟨Z1213,(R u121 Z2523 121),Z3853,Z1213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2383241 ok2383241)
