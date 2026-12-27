import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (lf 140200686117023) (lf 15772459235)) (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (lf 8560118009301034123400) (lf 630851) (lf 16040943843)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 26941055115281) (lf 51133264076821) (lf 13651140118577370775602)) (node (node (lf 6936696433977169445004) (lf 13087703092) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1515673) (lf 68725718491165) (lf 140203706269886))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 1441222253865320480) (lf 130307766132963)) (node (node (lf 3288473609) (lf 3359091) (lf 3288473609) (lf 3288473609)) (lf 1053944579064430763) (lf 6241787981) (lf 15906726061)) (node (node (lf 1252017190627065862) (lf 126454038577176) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 7084346957107568115856) (lf 14967054547) (lf 8523849851)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 139103053717661) (lf 3391749))) (node (node (node (lf 73735) (lf 3490121) (lf 73735) (lf 73735)) (lf 125905692565637) (lf 811075) (lf 128108608643271)) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (lf 103915728511141) (lf 8707854109071898083468) (lf 69826438324327)) (node (node (lf 101715631349909) (lf 138548935098396) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 1777877) (lf 9372081034554964132026)) (node (node (lf 35736342732817) (lf 14227767363) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021037) (lf 17114587355) (lf 3457297))) (node (node (node (lf 92918464454789) (lf 3490133) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663461) (lf 954875284410613892) (lf 1908967)) (node (node (lf 46732801122323) (lf 12886007872) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 14027432081) (lf 15906709681)) (node (node (lf 120409073885339) (lf 98967589650476) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 16846151899) (lf 2089087)) (node (node (lf 106113677861009) (lf 15301640271) (lf 106113677861009) (lf 106113677861009)) (lf 35738356244527) (lf 106390194929469984315408416) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 138553901154406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 15772442787)) (node (node (lf 1302673) (lf 3424613) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 117108257235077) (lf 92369177608216) (lf 117108257235077) (lf 117108257235077)) (lf 11215908654132681342992) (lf 12544182333624451366932) (lf 1859795)) (node (node (lf 8117414155484147122316) (lf 123157382692916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12416622745) (lf 139103322218715) (lf 70927023611969))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 106115691421881) (lf 1062977070778040484)) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055082509) (lf 5167947789) (lf 16980484325)) (node (node (lf 1237139) (lf 94568469331996) (lf 1237139) (lf 1237139)) (lf 3557187603) (lf 14564253847) (lf 8523833403)) (node (node (lf 12819095707) (lf 12885450816) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3514795))) (node (node (node (lf 1122439) (lf 3244363) (lf 1122439) (lf 1122439)) (lf 8412526037914533249156) (lf 1859779) (lf 128108608413863)) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (lf 6936768500368374268044) (lf 778319) (lf 16040943847)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 169328347856916) (lf 14564368537) (lf 1711438235534573660)) (node (node (lf 53330676293657) (lf 15301640259) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 1843297) (lf 3211543))) (node (node (node (lf 42334217805837) (lf 3277149) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331929636) (lf 12027736546106338197510) (lf 15638241449)) (node (node (lf 46730922074117) (lf 1695751) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 6107603027) (lf 130857454665904)) (node (node (lf 51129237069845) (lf 13087637548) (lf 51129237069845) (lf 51129237069845)) (lf 855785096216887446) (lf 53332555817045) (lf 115457138711704186634747998)) (node (node (lf 8264866511433774596240) (lf 16912449615) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956063) (lf 123710025113761) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 9371810785588751483038) (lf 59930162520101)) (node (node (lf 1433735) (lf 3359079) (lf 1433735) (lf 1433735)) (lf 10994736881380318601250) (lf 1925325) (lf 68726792429645)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (lf 12953460911) (lf 119311307530437) (lf 8523800679)) (node (node (lf 2214846487) (lf 139650057355316) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 869299194305118384) (lf 1892455)) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786292772) (lf 14832771277) (lf 16980484269)) (node (node (lf 10330320810210796666888) (lf 10469531676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 122060287819926) (lf 16980599019)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 69825498701855) (lf 3244301))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 10847144907794660253702) (lf 6778691653) (lf 1071984270166769830)) (node (node (lf 12013756563) (lf 11275395112) (lf 12013756563) (lf 12013756563)) (lf 8707709974640019669132) (lf 1827023) (lf 17114718383)) (node (node (lf 10404224882845128286226) (lf 11274936360) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 6241869907) (lf 139105067180221)) (node (node (lf 123705863954589) (lf 16912449603) (lf 123705863954589) (lf 123705863954589)) (lf 103915996946589) (lf 53332690018337) (lf 3375385))) (node (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331913224) (lf 5436383241) (lf 7449976939)) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 14698586323) (lf 974931)) (node (node (lf 10478164982626875768844) (lf 123156845821996) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 104465954029718) (lf 68725718605853) (lf 115457138711701987074490430)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 12953575611) (lf 1013431976446263456) (lf 3178789)))) (node (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (lf 24741763391493) (lf 70922862583841) (lf 13134568226422340206628)) (node (node (lf 927837191354318982) (lf 3342701) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 1925315) (lf 13429720636300764741676)) (node (node (lf 7822230218758660702340) (lf 13892780056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460909) (lf 990910679573217428) (lf 1769656)) (node (node (lf 4228112411) (lf 12482895930) (lf 4228112411) (lf 4228112411)) (lf 11585104749883086422042) (lf 123709890863261) (lf 3285391))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 1597507) (lf 108203214782563847118798918)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 130304007577771) (lf 13758931085) (lf 130307497500845)) (node (node (lf 10330573015638421454856) (lf 116558702215196) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1466531) (lf 53332287332377) (lf 17114816731)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 22541666230281) (lf 22541666230281)) (lf 15503532199) (lf 125908377247941) (lf 7047274537)) (node (node (lf 15944596496403) (lf 12080701492) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 6510223377) (lf 16040960209)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571364) (lf 104576584825608357357961242) (lf 139105000063164)) (node (node (lf 123705863938201) (lf 14227767375) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 106389051217826615441096736) (lf 3490073))) (node (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222821) (lf 12101532535097922191368) (lf 16040960235)) (node (node (lf 83418980840616371454885892) (lf 15301927012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 14698569875) (lf 1007667)) (node (node (lf 121506572230805) (lf 139649520484396) (lf 121506572230805) (lf 121506572230805)) (lf 12416622745) (lf 68725987057741) (lf 140203773386943)) (node (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953575599) (lf 7181475939) (lf 3408169))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 15369789603)) (node (node (lf 647215) (lf 3539297) (lf 647215) (lf 647215)) (lf 8560118009301034107016) (lf 745551) (lf 16846282987)) (node (node (lf 99516339658901) (lf 17046683655) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 51132995510293) (lf 2056419)) (node (node (lf 8117288054694580748428) (lf 12080242740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703145) (lf 105180088500219139439820828) (lf 1148555359906676926))) (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 11806492703664705503264) (lf 128108474425541)) (node (node (lf 5435957257) (lf 3539315) (lf 5435957257) (lf 5435957257)) (lf 1053944579064422562) (lf 7315529805) (lf 139104127639781)) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 14564352151) (lf 8389615723)) (node (node (lf 10805829783) (lf 126456320278586) (lf 10805829783) (lf 10805829783)) (lf 138001260044443) (lf 139103053652125) (lf 3416479))) (node (node (node (lf 188423) (lf 3539273) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 1614019) (lf 128108608643239)) (node (node (lf 5570224147) (lf 3506559) (lf 5570224147) (lf 5570224147)) (lf 130304007577765) (lf 1695823) (lf 69826438291503)) (node (node (lf 119307817394325) (lf 139648446742556) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 1843417) (lf 2072701)) (node (node (lf 53330676293661) (lf 14228676692) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 756688309476966532) (lf 3539285) (lf 756688309476966532) (lf 756688309476966532)) (lf 26940786663433) (lf 1026932878448541828) (lf 15638257833)) (node (node (lf 29139004497941) (lf 1597447) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 15101206673) (lf 130857723298000)) (node (node (lf 981871590655615122) (lf 102266124582956) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416606359) (lf 14967070875) (lf 70927023792191)) (node (node (lf 123708011454617) (lf 15302516836) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 123710025212121) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 8634112179769926238370)) (node (node (lf 1433745) (lf 3457381) (lf 1433745) (lf 1433745)) (lf 58826892337187) (lf 1695949) (lf 68726792478821)) (node (node (lf 99516339626117) (lf 94568200896536) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 8117414157133615890572) (lf 125356405981236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953526441) (lf 139103053766869) (lf 70926889394241))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 106115691421873) (lf 1044961022799544484)) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (lf 59926672416805) (lf 7315628109) (lf 15906676941)) (node (node (lf 1302679) (lf 98966515908636) (lf 1302679) (lf 1302679)) (lf 3959840803) (lf 122060287918278) (lf 8255266875)) (node (node (lf 14966579355) (lf 13087801408) (lf 14966579355) (lf 14966579355)) (lf 9224227824150619963546) (lf 9298154428528259072156) (lf 3547567))) (node (node (node (lf 1237127) (lf 3260747) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 1613893) (lf 1071984270166999238)) (node (node (lf 10403094675) (lf 10469212167) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 909391) (lf 17114718443)) (node (node (lf 32437673631771) (lf 105564391079976) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 15101272217) (lf 1711436586065690716)) (node (node (lf 53330676293649) (lf 15302418532) (lf 53330676293649) (lf 53330676293649)) (lf 106115557073053) (lf 53332690051161) (lf 3227927))) (node (node (node (lf 9887797112474236461060) (lf 3342685) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347790445215167578120) (lf 1035941177349128326) (lf 15638241449)) (node (node (lf 46732801155093) (lf 1105999) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 5704933395) (lf 129757943038128)) (node (node (lf 18143888187405) (lf 11543371820) (lf 18143888187405) (lf 18143888187405)) (lf 104465954128038) (lf 68725987057755) (lf 115457138711704186634747966)) (node (node (lf 8265006124671624773784) (lf 16913129596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69823216705583) (lf 1013431976714764496) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 1581121) (lf 59930430971941)) (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 1794255) (lf 68726792429613)) (node (node (lf 6641530511650192507012) (lf 10201096216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 121510599237829) (lf 15638143161)) (node (node (lf 4228128799) (lf 105565599039546) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957909034) (lf 139103322218709) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (lf 125906229436579) (lf 869299194305118368) (lf 56631493189671)) (node (node (lf 14027071633) (lf 3441021) (lf 14027071633) (lf 14027071633)) (lf 11068532857727317475340) (lf 15906513101) (lf 15906480301)) (node (node (lf 84628054144109948558278664) (lf 13087506460) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12148170915) (lf 122059885166742) (lf 16980599003)) (node (node (lf 18144022470681) (lf 123158187999296) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187757) (lf 12913153249393756454942) (lf 3326221))) (node (node (node (lf 22541666164741) (lf 3211601) (lf 22541666164741) (lf 22541666164741)) (lf 10847144907794593103878) (lf 5704818693) (lf 1908841)) (node (node (lf 14161240211) (lf 11543085063) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488437388) (lf 1958095) (lf 140203773485231)) (node (node (lf 10404368998033204142098) (lf 13892911144) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 6241869851) (lf 139105067049149)) (node (node (lf 106113677910169) (lf 16913031292) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 53332555735073) (lf 3408153))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 7046995977) (lf 7315742819)) (node (node (lf 46732801122309) (lf 15033171975) (lf 46732801122309) (lf 46732801122309)) (lf 16040452267) (lf 14295916691) (lf 974899)) (node (node (lf 88521223397525) (lf 125355869110316) (lf 88521223397525) (lf 88521223397525)) (lf 104465551376534) (lf 53332555767885) (lf 115457101795695841518534718)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 1013430876934635680) (lf 3309863)))) (node (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357437477) (lf 70922862469153) (lf 13134550210374361710628)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 1925339) (lf 13429788191944845393964)) (node (node (lf 7822230220957885309060) (lf 116558433779736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879686289) (lf 972894631594852500) (lf 15571026104)) (node (node (lf 6375596059) (lf 13893058618) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 139103322218653) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 565315) (lf 108203214782563847118798886)) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 103915460059301) (lf 15906611405) (lf 139104127393965)) (node (node (lf 10330573015638421438472) (lf 123155772080156) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1466515) (lf 5973385241) (lf 17114816699)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 17114603743) (lf 3260687))) (node (node (node (lf 1677860873) (lf 3391829) (lf 1677860873) (lf 1677860873)) (lf 15503515811) (lf 117111747289221) (lf 7047258153)) (node (node (lf 29138736029715) (lf 12482723847) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 12396644407632502292496) (lf 16040927441)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571348) (lf 14967087323) (lf 139104999932092)) (node (node (lf 106113677893777) (lf 14228774996) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808194401697948) (lf 106390194929471084095537184) (lf 3522841))) (node (node (node (lf 112711552966797) (lf 3440993) (lf 112711552966797) (lf 112711552966797)) (lf 128105521160357) (lf 12101532535098593296392) (lf 15906726115)) (node (node (lf 99516071190675) (lf 15435874311) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622125) (lf 1744981) (lf 811091)) (node (node (lf 121508719730843) (lf 102266661453876) (lf 121508719730843) (lf 121508719730843)) (lf 1515701) (lf 68725987057693) (lf 140204511707358)) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (lf 12953575583) (lf 6778806307) (lf 3424553))))) (node (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 138553766936676) (lf 15235080355) (lf 15235080355)) (lf 12819325087) (lf 15772475619)) (node (node (lf 9961593105864873607174) (lf 3375461) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 876623) (lf 16040943787)) (node (node (lf 117108525703317) (lf 17046757502) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 12544200349672429731908) (lf 2056403)) (node (node (lf 8117414157133615939732) (lf 13893009460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526453) (lf 105181121531399715726917660) (lf 70927023841377))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (lf 55528894341157) (lf 11806492703664705503264) (lf 130307766132901)) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 6241755205) (lf 130307900350637)) (node (node (lf 1253527) (lf 139648178307096) (lf 1253527) (lf 1253527)) (lf 3959857203) (lf 14967054535) (lf 8389615707)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 7010609527555859234970) (lf 9298167940976811344076) (lf 3449251))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (lf 6641602578041397330052) (lf 1630403) (lf 131407277777095)) (node (node (lf 3422773267) (lf 3539327) (lf 3422773267) (lf 3422773267)) (lf 130304812916909) (lf 663631) (lf 13503516619794991923246)) (node (node (lf 119309428007061) (lf 94569274638376) (lf 119309428007061) (lf 119309428007061)) (lf 1387137825643986964) (lf 1777817) (lf 14020102025499227553884)) (node (node (lf 35736342700049) (lf 15033172035) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138605) (lf 17114587295) (lf 3227925))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (lf 26940786647049) (lf 1026937276495052932) (lf 15638257833)) (node (node (lf 46731190542357) (lf 1105987) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 1008921229322190992) (lf 130857723297968)) (node (node (lf 981886983952621714) (lf 105564659515436) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819308711) (lf 9224371956933029675162) (lf 69826975096895)) (node (node (lf 123708011454609) (lf 15435874383) (lf 123708011454609) (lf 123708011454609)) (lf 69823350956091) (lf 123710025212113) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 139654889193596) (lf 24741763391523) (lf 24741763391523)) (lf 17114325167) (lf 1876069)) (node (node (lf 1695889) (lf 3506533) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 1679555) (lf 59930565189677)) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (lf 11879702701) (lf 12544200349672429617172) (lf 1728691)) (node (node (lf 1302559) (lf 126455917625396) (lf 1302559) (lf 1302559)) (lf 12953526425) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 78582687194285503361908741) (lf 3473729) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063587) (lf 106115557171377) (lf 1062975421309026468)) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (lf 59926672416781) (lf 7315496973) (lf 15906676909)) (node (node (lf 1253401) (lf 102265050841116) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 122060287918230) (lf 8255135803)) (node (node (lf 14966579351) (lf 12885549120) (lf 14966579351) (lf 14966579351)) (lf 9224218816401005428890) (lf 1826911) (lf 3178765))) (node (node (node (lf 1368199) (lf 3293515) (lf 1368199) (lf 1368199)) (lf 56627600613411) (lf 5704884293) (lf 1071984270166999206)) (node (node (lf 14161191059) (lf 10470088732) (lf 14161191059) (lf 14161191059)) (lf 8707655931444491223180) (lf 1712335) (lf 17114718439)) (node (node (lf 32437539397651) (lf 11274838056) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 1794139) (lf 1711438235534458972)) (node (node (lf 87046201075363972919820304) (lf 15435874371) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139101174472877) (lf 53332690051153) (lf 3277079))) (node (node (node (lf 9887797121270329483268) (lf 3211615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940888539839889416) (lf 4765294601) (lf 1908905)) (node (node (lf 29139004465157) (lf 1695879) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 12470404363979179180050) (lf 1007735)) (node (node (lf 10477894764999764770828) (lf 13892943916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 104465954128022) (lf 68725718605909) (lf 115457138711704186634616894)) (node (node (lf 8265006124671624741008) (lf 17046683727) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216705567) (lf 1013431976714764448) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (lf 55528894275619) (lf 35738356162593) (lf 59930162274341)) (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 102816082665643) (lf 1925327) (lf 59930162339885)) (node (node (lf 7822122132367603810436) (lf 13087473688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 121510599237781) (lf 1900760)) (node (node (lf 6375612447) (lf 12482797626) (lf 6375612447) (lf 6375612447)) (lf 11585104751532957909018) (lf 123709890928797) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 869299194036617376) (lf 61029808136231)) (node (node (lf 14027202705) (lf 3473789) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786243596) (lf 14832738501) (lf 139104127590605)) (node (node (lf 10330573015638421454868) (lf 10469629980) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148170899) (lf 1777753) (lf 16980598971)) (node (node (lf 35736342749213) (lf 125357211287616) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187741) (lf 12913288357382577569822) (lf 3162383))) (node (node (node (lf 1677795333) (lf 3227987) (lf 1677795333) (lf 1677795333)) (lf 11342766243) (lf 6778560517) (lf 7047274597)) (node (node (lf 7748434236364146507923) (lf 11543830572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 10404369013426501148690) (lf 116559507521576) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916265447573) (lf 6376087579) (lf 139104127525053)) (node (node (lf 123708011454623) (lf 17046683715) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971869) (lf 70925010313249) (lf 3424537))) (node (node (node (lf 112710479126669) (lf 3342687) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222823) (lf 12101532535098593296452) (lf 7315742763)) (node (node (lf 83417800140907063963435012) (lf 15033491552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 1794259) (lf 1007715)) (node (node (lf 121506840682651) (lf 126455380754476) (lf 121506840682651) (lf 121506840682651)) (lf 12953526453) (lf 68725987057749) (lf 140204578824415)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 1859683) (lf 3326247)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 1441187619047604256) (lf 13134568224772871192612)) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (lf 129205167022243) (lf 1053962173398220994) (lf 15906726117)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 990909030104334484) (lf 15571026104)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (lf 103916399648939) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 581699) (lf 108203214755541699262988326)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 130303739125925) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 119307280507029) (lf 125354795368476) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 6510288921) (lf 16846250171)) (node (node (lf 35736342732825) (lf 1695811) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 15101321375) (lf 3293455))) (node (node (node (lf 2751602697) (lf 3424597) (lf 2751602697) (lf 2751602697)) (lf 8486285992611741450374) (lf 125907840311429) (lf 15638257893)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 15101206733) (lf 16040927409)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 16846135515) (lf 1139548160517701820)) (node (node (lf 123705863938193) (lf 15033172047) (lf 123705863938193) (lf 123705863938193)) (lf 9298010295745849426076) (lf 106390194929471084095471648) (lf 3195163))) (node (node (node (lf 647185) (lf 3473761) (lf 647185) (lf 647185)) (lf 8560118009301034123428) (lf 12101532535098593280008) (lf 16846266603)) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 51132995625029) (lf 811059)) (node (node (lf 103914654638229) (lf 105565196386356) (lf 103914654638229) (lf 103914654638229)) (lf 1581241) (lf 68725718556749) (lf 140204511707326)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (lf 17114341567) (lf 7181492323) (lf 3457321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 139653278580836) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 15504007331)) (node (node (lf 1187975) (lf 3391845) (lf 1187975) (lf 1187975)) (lf 32438747504683) (lf 876635) (lf 9224444023324234498218)) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (lf 11215841098488869093392) (lf 12544200349672429731860) (lf 2056371)) (node (node (lf 8117414157133615939724) (lf 116560312827956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12416622761) (lf 123709890978005) (lf 70927023841345))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 1441222253865205792) (lf 1062977070778040516)) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (lf 59926672416811) (lf 7315497029) (lf 139104127639725)) (node (node (lf 10671546515) (lf 92369446043676) (lf 10671546515) (lf 10671546515)) (lf 3557187619) (lf 14967054487) (lf 8389615675)) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (lf 9224227824150620029098) (lf 8265136760400524181660) (lf 3482023))) (node (node (node (lf 581639) (lf 3195211) (lf 581639) (lf 581639)) (lf 8412490009117514285188) (lf 1728707) (lf 131407277777063)) (node (node (lf 5570256915) (lf 10200743943) (lf 5570256915) (lf 5570256915)) (lf 130304812884133) (lf 647239) (lf 13503584176538449985582)) (node (node (lf 7969822190145161560200) (lf 98967321215016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 169328347856932) (lf 15101272277) (lf 1711438235534573676)) (node (node (lf 53328528744465) (lf 15033983072) (lf 53328528744465) (lf 53328528744465)) (lf 106115557138589) (lf 9371954918371161129118) (lf 3277077))) (node (node (node (lf 24740957921293) (lf 3244381) (lf 24740957921293) (lf 24740957921293)) (lf 10920688686960707141640) (lf 1630279) (lf 1908965)) (node (node (lf 29138736029701) (lf 1597575) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 1728595) (lf 130857723101360)) (node (node (lf 1286173) (lf 11543273516) (lf 1286173) (lf 1286173)) (lf 12819308695) (lf 1810525) (lf 69826438225983)) (node (node (lf 7084274890716363292816) (lf 15436734566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956079) (lf 123710025179297) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (lf 29139809902627) (lf 17114325151) (lf 59930162520133)) (node (node (lf 1302663) (lf 3539301) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 1794253) (lf 68726792478765)) (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 11879702697) (lf 121510599237843) (lf 137454121795762)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 106115557171361) (lf 1062977070777794724)) (node (node (lf 14026940553) (lf 3391869) (lf 14026940553) (lf 14026940553)) (lf 11068262641749675245580) (lf 14027432133) (lf 16980484301)) (node (node (lf 48930482233365) (lf 105563585773596) (lf 48930482233365) (lf 48930482233365)) (lf 1482931) (lf 118761350283414) (lf 17114833147)) (node (node (lf 14966841503) (lf 13893107776) (lf 14966841503) (lf 14966841503)) (lf 9224227823600260169882) (lf 69825498701915) (lf 3195149))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (lf 56628003282983) (lf 6778626117) (lf 1044962122311188646)) (node (node (lf 10403111059) (lf 11274616839) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486540) (lf 1695943) (lf 16040911023)) (node (node (lf 50031738724379) (lf 13087604776) (lf 50031738724379) (lf 50031738724379)) (lf 169328347742228) (lf 6376104027) (lf 139105067180253)) (node (node (lf 106113677910173) (lf 15436636262) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 70925010329693) (lf 3326231))) (node (node (node (lf 9887797121271134789636) (lf 3244383) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929608) (lf 5973352519) (lf 1925227)) (node (node (lf 46731190509573) (lf 14227767303) (lf 46731190509573) (lf 46731190509573)) (lf 11745452199) (lf 1745107) (lf 974947)) (node (node (lf 10478164982626875818004) (lf 116559775957036) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 101167016493206) (lf 51133398294557) (lf 115457138711704186097745982)) (node (node (lf 8265006124671490523280) (lf 17047347326) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11732696719070832476190) (lf 1013431976714698912) (lf 3359011)))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (lf 29140078370853) (lf 70922862583857) (lf 13134568226422340206660)) (node (node (lf 1695919) (lf 3309933) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 1794243) (lf 68726792233005)) (node (node (lf 7822230220957885309074) (lf 10201194520) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751766673) (lf 990910679573217476) (lf 1900728)) (node (node (lf 2080595991) (lf 13087752250) (lf 2080595991) (lf 2080595991)) (lf 11585104751532957843482) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 869298094524989600) (lf 65427854647335)) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292645) (lf 15906480325) (lf 139104127590573)) (node (node (lf 10330573011789929414664) (lf 13892812828) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1532083) (lf 6510288981) (lf 17114816747)) (node (node (lf 35736342749209) (lf 126456722931776) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 15101321435) (lf 3211535))) (node (node (node (lf 2751537157) (lf 3342675) (lf 2751537157) (lf 2751537157)) (lf 11745435815) (lf 55531042021381) (lf 57731273498665)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 6510223437) (lf 16040960233)) (node (node (lf 87421711769747) (lf 123156577386536) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 6107586587) (lf 139105000063196)) (node (node (lf 106113677893785) (lf 17047249022) (lf 106113677893785) (lf 106113677893785)) (lf 139100905906333) (lf 106390194929471084095537232) (lf 3473689))) (node (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (lf 101716168335497) (lf 12101460473105837752328) (lf 7449960491)) (node (node (lf 83418980732527781374738436) (lf 15301640199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 1728659) (lf 1007699)) (node (node (lf 86322065875085) (lf 138550008840236) (lf 86322065875085) (lf 86322065875085)) (lf 12416622761) (lf 53332555767837) (lf 140204578824383)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 6913040483) (lf 3375401)))) (node (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 1441222253865320496) (lf 13134568226422339960868)) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (lf 1053937981860438178) (lf 1679437) (lf 16980484331)) (node (node (lf 17044108140563) (lf 125354526933016) (lf 17044108140563) (lf 17044108140563)) (lf 12953460881) (lf 990910679573102740) (lf 2056315)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 138001394393259) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 680003) (lf 108203214782563847118569510)) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (lf 130304812884139) (lf 15906480269) (lf 1957999)) (node (node (lf 101715631349911) (lf 126454307012636) (lf 101715631349911) (lf 101715631349911)) (lf 12550824083) (lf 15101272277) (lf 16846119099)) (node (node (lf 53328528777241) (lf 1695939) (lf 53328528777241) (lf 53328528777241)) (lf 103916399599773) (lf 140202833862815) (lf 3326223))) (node (node (node (lf 2751668233) (lf 3473749) (lf 2751668233) (lf 2751668233)) (lf 1384489) (lf 125908377182341) (lf 15638257893)) (node (node (lf 29139004465171) (lf 12885426183) (lf 29139004465171) (lf 29139004465171)) (lf 4228243499) (lf 123709085556881) (lf 15906709713)) (node (node (lf 120407060603027) (lf 139649252048936) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 14832853147) (lf 139104060407996)) (node (node (lf 123708011454621) (lf 15034081376) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 106390194929471083827036192) (lf 3244315))) (node (node (node (lf 253959) (lf 3490145) (lf 253959) (lf 253959)) (lf 8560081976655523119240) (lf 647245) (lf 15906726059)) (node (node (lf 117108525670547) (lf 16912449543) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 46734814781461) (lf 679987)) (node (node (lf 121508719730837) (lf 12080144436) (lf 121508719730837) (lf 121508719730837)) (lf 1515689) (lf 68725718556701) (lf 140204511576254)) (node (node (lf 12013838499) (lf 138553498501216) (lf 12013838499) (lf 12013838499)) (lf 140200686117039) (lf 15504023779) (lf 3506473))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eb25dec37d0e312eee39787310e6a269c4eb89ef165a264413c8a07174a250c07883250692206c44088611766249440a87a30fa61d7c5d8838b085e257c5dd8a010a722e9a5ddcbb7177313742f94bb78e262e825d8c71917622ed62a18a00976314d45d84bb3871a1c6429a854b14022ec62bb8bad88a214325d2ca0f079e1d7a13cc72f132209e407589250cce2e7e1c0871684f31cbc5d18a0113ae1cc44f78ba51286283c4c88735134e0c945cf8347165a1c0c3af83cf13762eb44af866b0e2e18a43138279175f12bc3754bad8cce1c545cdc8150f461f4c29b8545124a07245cd4bab871a2ea62a28718974f06fc5cd4ba58e5e264439a89a7064a2e7c1a380f110361ea44308703174628042bb86670e2a189c29a844b0a192e8e3338ba18a861c525cfc70304162ada5cec53b1737017c09d4b9987022e5e2a58718972b0f343af4b9187ae2e425c9c0eb0a112e4603d818905a205241428398971f1aec3af425584aa0daa425c8690f3312243cc884a971b01ec1694b8b85de080c1514b8991021f6250fc7030c02287c3ab4b8786de0dac08e83df026a10745c2ca310fa92e0e40b88190f4a1e9c459888b0e961bd430c4b81864a29d25bfc12506dd2df63af87590e62287a538c6530c2e187c2fb8225043e25d4332894488030f2c2188437080229c25bdc6190dea1d1a45dc6f90de622ea595cb2b0eb212d45964b798f160724550874696ef164c2a3851e96eb03ac1a74b738196208e2af81628f870ec4198835887df02141f787bb113a208a07bc00701ee1e3445487c296e30f245554b6f87921d6a5b6c6cb0d3e1b8a5b5c5b709ea14aa5b4c5b90ef50c3e187809896cf1a74300862696cb1c0c3be4b038e5e2c0a5b1c31f06220262422c0b105da02623c7c78f108a12225b0c325068d2d7e455879096bb1c843a34b5b914e22ca595c75f0eb607be34f86af165507ae0f5808903dd2d660d585630b8d1dc6075853b06921bfc284476f8ee21bb43b74b578e520e4a5aac6f30df21db25a9c6f50df22d4630d8b4f94560d1a5a6c8b310bb229c42e4b4b8df21d225a4cb3f01322d1e0ac840507512cfe14a8b3e968b180c3144b43908e12225a0c3b907512cfe20183a68fd31ea43f44b3d8812102c04c4b3b8d5226d259cc5bb0efd2cde14b83ac95db1684277851887e70fcc5764b1d87520eb40d28b1c966b0f0c3ad4291855e0ad433a829096671cbc3ad4b318e121462597c3df08452cb63988b2b8e661272594c5a1164f0f3c3ad4b2587fe100404c4b2387e20db2590c5f715e12c7e5418508963b0bc404c4b1b95a6109a58cc5ff0c4d2c5e1178b068fcb22c43f24b15884e2c4e569834e96231a242b38756961f17ac2f981a703cd2c3618a82829617103c1b64b09896e12d43ab4b0787a60d62582c72f0ead2c0e366877c96031cec1d74aff8e421a4c3a34afd8e4e1d2257dc6f70e912be644f88b495ef095419c836e95eb0ff43be4af386962bc6515861a95df1ea440d4aed87ea0262575c88b113e217a574c881116d0bae17581a501312b9e3d388188fd71eac3f5480b913e202a572c8b1110d2b8e116835895c30fdc1d44adf86660d6256ec6b10eb12b6e3ac875f0e62289256cc57f0e952b5e3e487dd91561f72403c8b1100d03ee19a80fb06b52b5635b875895a7285441448039156200a52aca550fc9270e4e1801a95a323c44ed8098959f13cc06a4809901222264538888932f265c46e801a917722ec20f4acd86f61c62565c65f0e292b26335871c958f2a7443b4ac5896a1d7a561c1ab02c52b0604284890f6e22ac4234abf8cc21c5255ec4ef1577112c28d4ab98c061c3a55bc6670c512ad62ca85189567151c558c6670e292a9e2a38aa6955f1cd4556c5a10eb52aae3978758955329741234aa78b261462552c65f0e2d2a8e33387169543293c2134a9f8bb620bc43fc88110fd22be2ed88af116221e2548c4ef0a5d040619a810106b522ee3b58a9111752a7645e88ba95370cbc1b64a998e6a1c3a448c8910c752a5e2ff864c952b13bc2964a9389e21c3a548c8bd104d2a3e1c28716951b13bc2a0852a903b1eac40e4a8b89de14aa544c137150f2054542c8b10fa52a0e52f881a950315fc3a44a7f84160a0a450c8a10e0129f6105862894f7043c1af4a7987760d7a41bc07305a51efe41b879f810a1e7c3df4a778af6176a53ac217068d29ce112834694e3076c04c4a6f871628ca534c66714d129b6225850894d71e2c5324a698d5a18a2533c0d706b529960e4842094c70c943a5834914c328644594a5f8f52218252ec66d1481296e192834894b30b4c16781fd0545295e527842094ab22c44144a53839229462108749149f20a4526c8b1115d292e2a0871894930e04523c5490e31291627185ee94870dec38b4a41870e1c5a51fc8bd112128f619086ea9477006c12e80c906dd28e636e80b6946f002c00a8246946b08043054a338cda1c5a518c8a7105528be00380850f2222ac3db4795800e1e4e3ca8792945b1864515c8191453227c4454a2789ea14ca418c7ab106128962c5859d0939288e1fe840707b12886458885a943f16242cb849c943b001c2448793114a212250dc5930ead28663d28816942f1c9c3a34a1591622052509c3bf07420b3a508c1dd03a2026224cc4990035283e2c785a30939) (ReplayFast.packedGroup 6 0x18ba611c0f11845305626884cd0be12d9639087488b57122c24985aa8f7722743dd43ab8d9a2d9460a43a587561c1c1d24c41843e25ca61fc4bb0b4930f62ae855f075130ee039818098731acc3734c378e421db2448c8bd112130d636586a10dcd13fe37d84ff0c35205e390881698671afc3b54c3187f60fe404c4c2f844a085c4ac4c2d881a103c04c4c2b89a613343744c298e921bdc2824c2789361692612c6f30de2301a611c817069130862ff8c1496b7237404c4817902e2d6c3a44c1f823a16b42964c1d8d0a0a7a60dc22b052e0b2260cc3250699305e39087850ed91e36454878d000d3056366864a98271abc3ab4c118a5e14c427a85c6981f198438d4c0d870e0d82605c6650e2d30261898430980f0d24602ca830a0d1c76336871c98071c9c600c57b0e912ffe0718ba4909f213c2444bfd86922fe6543813097e714e40758ba497e30cc41dc835e97d71ab43174bd184960dca54dc37b15352f1609c8b85084d2e9e2b3875a974b04ec543834897230e2c38e427786da09dc1b94b7d89b211ea5a6c87b0bc12cb61e3836095f31be437e874b15df1f5430c4ae98aea141a573c6f70a0d216e42d8479116220ea56dc45117892b161a58a258dfe141a3fecae70ff9222e3a58815969a141a3fdc5430e310c2e18b830b01311f6e0df85e08fb31d143eacaf911151ede2a387188f4714f45d3464995d21f62217c8a70fa907be39787a3140209e44fc8705154e1cbc4eb89ef04f227e40f78adb0f6e1e8c5008beb0e62289459689050e6a1c1c38287db0a2e2f9422d84af02fa044c2f580c9034e14bc23587190e2a10bc3248b0f17a20dca3edc72f0f46280413c854713f107be39789d713de07ba3dbc72f04f227e43d18a0113ae27bc59686af0f6e2df23d5c7ab0fb51ede3828547154e0d5438c47a38e5e1e8c4af866d17e11e9e41484208f4b1edc04247a38e5e27bc4eb8b2d0d5e2fcc3978beb124a2e4413c89f913ae27bc5968735134e1c1c56d8aef08b2281c29e805f17f21e8c4c883c907a626ec4bc82ff043609c43fd87fd0f4a1e9c41587d7083a04e41ef811d06f60db23d1c0d70e5e275c4f7827913f22b6c5f589250e6228945968735134e1c7c10f80e3102a250c3d18ba507ae1fe44dd8ac512f12bbe39789d713de09e44fc8adb17e62fac4928b910e62289439a89a70e0a145c28e853501ae017c5778bf917812fee50a883a97f3017c5fb899107920f541e989bb128625e417f8ba704362f3c1384bf7864a087c1a2c34517eb2a1c09d4aef81ae1c5c1aa813b13221f641928aef06912fce3298bf18e5e09e44fc8bef8a821c525f6c38d148d2fae3978279149227e25f4c38f148d2e46397827913f22e444928be9148d2f9e087835a97231cbc39887330e6a275c4f78b2d04f227e45128be9172228040d88be6972306c44f789d7037e07244a189bb174a0f3c21984bf030e06a40c580cb02c92056192881510420d241a380e3041608945c84be986fa1cbc4eb89ef165a09e44fc8731144a06c41c08925137607245008be78a8e2f9638285f3095e145a168c07b05a12f8e3d387fc97c30e2438c4bdf84b20daa51dc707002a032451d836f05ea0db25eec38506b12f6e1ef843297b328c41384bcd914e1fea5dfc23f06bd2b1617f8270941f1974314488781ca2e9a13cc72f110e281c13c89d713de2cb433386b50e0618a4313871706a62b12443c2790e5e221c32d8bc8910f2efc50788870a6a1c52507c72f177e09e44eb89ef165a1cc438b8389124a03943578a0e948309c42128a3194621fea443c72f177e09e44438a4112bd221e443820b0e5e09e4383821b12f20dec58348878e5e2efc2288279110e1e8c3fc8bcd07920f4c4dd8717148225e41c4895f05fe24945ebc05f04e12f363978bbf04f2275c4f78b2d17ae257c38b8389070a1abc49289bb00be2f325ebca4104f12f56094836e909321242444bd3837a10825e8c08b0821221e42d8887176d2f3e3fe889f0fad2efe13c837b177d283e4a18a0f07aa1d7a5e6c53b13de275c5be875f1402159c0e48bad02762a16542885a97972b943fc4bbf8e5e275c4f78b2d0d5e1c6422882790e5e1c1c5df888b0f4e217c5e580d706b60f544a180e50a8a24925e5c5350a1a150c2b38a010ebe15dc1ea8942977f09e43978707177e082c583897904362f2652e895e978b17dc30b4bbf8e5e194c2288bbe9783199c5034bb3824a14ba13cc72f13ae27bc59686af04f12e464bc8b9112852ec629c81c902692e6e2a2871a8f5303c45dd42798e5e1cc439a89a713ae27bc4c88279140e0c943d480f101d6250c4928a0f0ebe0f5c4bc8225068e20643d3888b08a22e7c4bc82250ca62efa430c3810e311ea63978bb313761cc439a89a713ae27bc4c88279140e2ec44a18a0f0ebe0f5c4bc8bc1044a0c941a4881b0f52218440c87a71116150c5008bc50e2e2e6c5e3c37f12bd2f1629a8653178711445dbc61b0df614225d8c72f0e6a269c4c883250692206c3d4886104f2281c5d883250692206c3d48861177628045db8bc18e2a0c941a488190f4e222c5e0866d12bd2f062288653043e2efe30d85f70cc2282a5ddc577175b14dc5d64bb38e5e1cc439a89a713ae27bc596899104f2281c1928ba5128603c41a4881b110221845d989251776159c2cb8a010a72)) (q (ReplayFast.packedGroup 6 0x15a42b9884e96030c9435486670ebe1d5c38181ef0c52189c1f2803d193a11841608bae80af243c486837b0e2e194c38c8535065e150c48e86610cce248448f84510bee2f0c30d8885111e223454e88310f82297c43f805712220f2458040578ca6243448b88c71226015c49282790eb61d5c1e983d50dae242c483877d05fe070c59740578e520f94388876d0ed61b0c36080570f8f136407ac4d7197d015e2d8845108fa017402b87bb197e1f1c2b98bad0a0a178427581c301e92f0e105821b160e242a31ec5f70c79034632d8bc2806b035c0728941078e03440c580351659330626e85430be531e60078c78997f16bc2d88ac0997b01640e3813a99770c0403382b499732afc4fe4cb78a861b7c38a4cb58a8631aa659c9db079a31d66438c74996325b43578c83801e320a657c6b1172932b600b884c995713ac2834ca9930a1d7c3ad869f0d5e1ccc653c019002e003c4394ca58032005c0078880994725f44c283cd172a1d6c64386a70d761ccc00c801710e50b0e1e9875f0eb61c1c4528385086e0b0c58348a58eb61ccc3af86bb0d4e26bc6438019114912fe1e7875f0eb61c7c3988733072a05240c28187006612fc00b811898ff24641e68c7e994309e459c4c9f84f21ac43ab4c7b933631ea64ec90b193732044148a1514e932660758348992f150c55f4c958e061dea649c333045e0d62068c18506b60344199889c98f7321c63d4c7f990e31fa648c3d71915323e00d8c8d866a03f41ad4c658cb63192645c6b10ebd32260038805051d321e3ad875f0e621ccc35d800e8dbf1b7c2f94c858cc21c5a641c017003220925e5cbcb04e11fbe17f841f072a1fbc4144c8185fe107a63fc75b0ebe1cc439986bb18fb006400b889498f71d6c3af87310e661aec63cc019002e265a63bc019002e215263ac75b0ebe1cc439986bb0fe300643f84c738a862472638c3df0efd30762a189fe97cb16b43bf4b0196021d7a5a6c42f16991efe26387bf08d12d265c2813a96872afc4904b018dc210da570c3850e3128ee10d827093af0f244e9c38506b5273e2bd81c302dd272e1df80730591271e38285189387138c2f94837877e20da4dfc2970fbe00624d5c73f0ac92606300870e92d30cdc2038b00929f0cfc19e849692670c9c1948794922b056420283a491e31cec1d348e780c202da472c73b15c1238e19f8ace91ab0cf41d648cd8e0a146a45ec70d0a3922c6493821f127922ae4ed82970532003c3f8c01710c91e36221851c84531e343ca87f110921a4411448a9859e0b2435086ad0032003c12448a7935e0a6400789af052e0a64452c0171101228e0088a3a913f0efc5a4401b91ea006a44ec90111392256464889491032384440487391b221ca432c8f11385215e47e886490ab233442b484d91f22152420c905109920fe4688840904b235441f449d91da127201fc03f1049111602784448873239421c4063899e018a41ec8ed107911a6263843d08d11276473849c8033006424e400f801e127200bc0170939006e4e3801a913b274c00d4895922a006a440c9ab003521ce4c0801a90cb273c00d48579266006a42ac9cb003521364eb801a9083253c00d483f92d2006a41ec9bf00352096471801a892f125c00d4445888a006a21cc4390035111e223801a891b123400d44438886006a224c44900351e76412879c8feb20943fa47e3904a1f8a3e7c8250f9d1ece41287b2891321cc244408590e60212003c873000d1e5e44e879689db229427647cb914a1f2a3e2c8a50f8920d64528834906722ac5a1479191561e423d7c8ab0f5d1e8645487a0900320cc400480d90662032410c8a7107900b6458802c8fdf22c441047c191022102054c89f01511ef644f88948f73227c41f4559917a15620fcc8bd03f11c0645187008ab321942ac44ed90aa13b23dac85709d91226426848883f31fbc0fc40a98f8202a2042c7bd01091e863da80848f371ee4042402d8f4200b2003c79b000d1e5e3cb80068f3b1e740034a3b802e28ea5a4c33716911b1626586c4910f14dc4434b2b88862caa59fc59117c9287e2248a1e962f0cdc1b64253866e2cfa022c04504a50946022825089db10fc27646c789961b1a2dac4c90b6916ce26485b288d3011c23444db898a136a090c04302411e0e2038782908b134c4224a3586662c5a230c44308c1139626684e484bb013412e45c789a2171a231c44308c5119622184648dab112451a460b8892182a235c4d30da9018e222846a809301240314b7385e630720bcc17916e52d662688b5898df0ff421a4c6d95ce1d22635c5bb0bd931a633887688f771eec0424b5f800e2d7c3e44c238afe308a3c1c73b0f05319e1948327043a1e523c8c791000d3196228847898c728a430f4c61872a0d1c409881f917a207a175c0b105d5228645e88a098bf0c6c1868098908f0a5c1d347df8e7a0e9a3c9c153000e1e4c3ef46c589121b1442388ab11353176459874898b704ac1b64c598e0e1dfa62bc55d0ab61dfa512ca250691315625d84bd059d314e025804d06e5205640a874886d32d6c04c8337009601341b44b5b93362d6a627c337077e313a628c337189f1cf414c83a6989b1b2c3be4c4b9212087c48f4c49896212ec3734c4788962faa622c73d0cf21df2621c4ff0a091fb604287b511521fb211cc6ad0472) (ReplayFast.packedGroup 6 0x15e02b899d123602944c38325058626c46708cb306fa194c4b78217154619844f989f5068e017c2fb88131032207c5f18a2904e2186417c8689054e10d43ab83df0e3e0e4a161c99d130e0c9448d82c313e629f410f8bd395a60d1a53ec9db14fa25bc17f8c81084e0f7c1f281c903de27e44f887570efe1a7c35785b90fe3003c3f84a7d93b631d435883d70eae24e40f787ef87ca2f4a161c413133a261c19289db0cce1aa43af87570e061c7c398873303de18a431383e5007a0b0c4b783d9048a1fbc00a80190292046425c8182858700f44ed82c104621bac43284af002d029648d899d06f61c5c32980a512de199c4f9805f04360b0c4d888a587923372161c0a512de0bfc1388be3105a109c20f81bd07ca24e40f7816587aa1d6a052c9db07a631d202bc057058629f4452816519de02943338c40814b194c07580a506fa199c33087191342268c29a84510bee327e30d888f111a207452f834b0dfe2e4a052c3251932204c40f881b171220645f186671452297c32980eb193e0be402f853b173a33b41368137014a23dc4f089c904960b6408e819106fa19841b783710f4a10dc6378a0306760ce41ef83cf140e09344268cf11279327e1928c9f193133c6394801d072a05343c84cef81d6264c4b28b81042e199c40d881919de26d20b2c8a5068233c40b28ce1042e2dd440c8a291036297c0758ced1369329615a82b100d60a343c787ac82cb3384354875f0eae0f6438187310e6618a43138ca5007a12e425782450dc61bac00a82ed0642046404481650305229607588a50cce32bc4c989b5064a087c1a5881b103233be29d8cee99eb0df4679c43708660fec1854cf199c22592652c7330e2e0df45d7c9af194922960758baf114a0f344c989b5064a087c38a8c990a6a206c40c8cef94be28a406848a5914a33861be8716975f03ac35b875f0eae2e541eb8703132624bc3138715064a112c29a8c991036297c28685770a8626ca53ec0eb14fa2ebc3338c4116ea206c40c8a5f1452338417f897319db14ec0684ce18cce31045ba8c9f90322f8c3298bd6975f03ac3338baf193d32de52d83e519c12ebe32980eb037a1ac43af83d7127a22c45ba881b103214ec2288a5f14522eda53ec0eb14fa2ebc17c82ff196e258c620897314b6206c40c871514be28a429a80d0996f29f40758cb7193f327c4d0821f19cf2dd440d8b891739327e0758a5b142a20a421083e5193d32de0de86b10ebe1d5c1eb87310e66333c49b86eb09ba31de0078c76975f29f40758ce703922ebc4d0821f16ea206402f865b19072f8c1384baf81d6296c40c8a1517c620a420f83e504f21d5c3588cb7175d310610b8c40975f25c44fd821700be196c1384a7d94fa0be417f8c830d6e1d5c38187310e6618a4313820b16ea28544148ced13362ebc63c4c8392da1aa437587570e061cc43998627095e320a676c6b70ebe1d5c1eb87030e621ccc0f7862907ca0904118842117a621546678937002e13743754a7d81d629f40e48ced1742267a676c0eb14b62854414841f07ca09e4675c6a90ead33a60218041026d339e58d89a1043e2c52672c7fd04e1336e1eb8c7a94fb2c6c66d86b70eae2c543818a7c96372c6c52d4ce195a61082665cccb0a5d336e4b18ca3842e2c5245dc3e707d21e6a161c057058625ec65488bb12fa328c1be8aa3079e258438c8717131624ac10d85350ca61984072898d08a217dc30d888d14be14342bb8cc18a862622650c5f70cae186245dcca91176194c333898b00be32844b086b107ae1d5c49587310e662e1c6538cc1131122ee65487150a8626240e4805f1176262c32d8b8712560f5c4b08ca185fe086c5ec8ca0970f03942bb8cdb110d22ee2098ca9130625fc46b86a90eae1c0c38f87310e6607bc3138629194e0f9424f84af08421b8c37588270d7e0be416082ed103e2a7445d876f12c20c841c985b10b5e026c143828d15810b0e02b8b8705860dec38c87170ca633741e483d512ca24bc333866101ca26d44db85f704363382671cae5107533862a189b30aee2eb4228885f19bf28a430d4cdd86f61c5c19782c30ebe1d6c580835b0dc21a7c35787330c4a00e421b8247135e00625c3cb8700ad336666b888f0c3532c63588cb0970f0dec38c85350e2e150c5c383d307aa333c66c82ff12e224a4333888701ca15dc4b98cdb8fa628845d64cd98ca60dec213882b085e2f3402f8cd2970f0dec38c85430a6a1c5c197875f0eb62c041ad87310e66189406b80390d621abc658824705fe07ec00c8b870392277a66bc8010f56334a653c985194d2f6e5ed835c99ab086c30c4cd3865e09c4137820b04960d741b780d719a3047409b4ca1884e107c0e483df07ca26246508990999f07240de893a999b0dbc17a81fb04b9332e09585c70a55332607e8880998f14e407285770a0d331617a825c941f17fc5074c7f86f61c6a5edc015001a0452580c37b065e0d6225fc44b0c35015e4878057064a0d0448c8b01122231fc1be890b0e2e085c3298bc3123e114433089210bee186c442888f103e20741a680f1120e0f3c5ed84be97870df45514b019602247c6258b611036206452f8a2917862afc38a89211987194c2fb8c9d88a2186a5e1c917118e244c29a8543123a114432d861b176e1bec2fc85fb01c203cc282879d165f))) (q (q (ReplayFast.packedGroup 6 0xbbc18e4db59b662274423c33d108d36ce19f815d07510c76101829e861f0c741874db18e2a19840314a658f1229926d7c53b01ca06f409a8dab0fa536b611a833107720d626d5ca1514421dc26d4c03902292c8e19b8b22993f087c64f86fd0df62c7c1a54da782de05c40cc87af80da1ebc3d24da39b46194c330866d0cce28244ae8a050bee114429d80e50ff60dec4c78c9f843e327a6d1cda30cce28145c389fe9b4b2e2443f8135183e176a6d1c66d12b933366668a9a9b43145c28c8d9f8076118a6acc5911771233646684b5138d1a363468d588d070cbc1bc836e8cfb1a0c33e86e69b3b0ce419d844298730c6c2708c389b3716ec5454d998e12146a369c6d30ef9345e1978b0106b608bc68b4d97865e0dec1e8835b160208bc6ab4d95870a362a6c9ccd50d26364651488b50e8d360e61086cd1b05363e53083469b1b0cbc1bd81390276047406b836f1ada092c10582669b0314dc2868a7d089a2b0202bc5370aea1d24459888910ba22b4228865b175a36046bb85050d221a2c37f86f109d613fc427805704421e726c5c319078a10da66ac69319a936261e3835a9b0f142454281369b0b08fc5f54d838a4a1e026c0c4510cb635fe30b86fb0a0935f6197837b1a8225c4580835b045e34ea6bdc393072a19d40a987e3109d35e607281bd173935de274856d1ac21d226bac37d0ff535ce49583cb12c135c63fd89709adf24a464688249abb24fc0858d5c9adb0dec197835c90b714ec21e843f087625fc42d8b929ad71ee442f4cc987a233220d9c14b036605ba664c37b065e2c041ad8039045e33226b4c37d07fa10ca6b3c53915d1294e2ba8a5295432a843a44d65949a1d226b1c6bf0dc53586459885d0a0935164ee8d449abf0bfc5bc4d5d927e03f442b4d5b89d614226a8cd431aa135662fc8cd4831f0f8c0c784209aaf042c07e886486130b6418442e585ca0b74134418f831e0e52022c04504d935562fc86169aa71b2c39b877a8bf721242fd87949aa3353c56081b707d210826a7c2fd07ce107a6a6c60704b6193268ac35906c20cd41998d149a972b94510845704422eda6a4c3051581351e0908138861302144088308912f1a64244c489112d351647989c51581350e18281c5084d350649d83d112e1212e42585829a7f0ff41b64d3d878e0f144944d3b927603f4085801a9a7310fc21d85049a3717ec68d4d3792d6234c4b38ac099670f245b78cb30ebd33c61ba843719e210ca69ac1c50f3507ce13881f304dd34ce03d84c09a63082c1384d2f865e0dd41fe836a9a5b27ac00c800f002e2272695c5ad0ed91fc64ed87f098fb1ccc3988919001e31f2656c6a919590c0618082709a531abc5d74cad93c61abc00c800f1959349e354898a9a4b1aa44b94d238d5224f2690c7310e66329a68fc11d06d9347649988489a37084430c4d19865e2f7268bc0fd1a2b042c4cb4d13864e0ca410e8d1297a30f7c5e84d138f2a22ea688c059038a04ea63ec9190e621ccc63e4d0f838610822b7c4a50add343607e810b1129342e1f28c809a1315a42ed4d078086010409c4d0587920f5449749d3865e274a681c3d307aa24a2680c44708921c3a67dc4c50992177a252c507094a14222b7c79910d216120a7c4e9029e15bc67d855899ff06dc1f1842099fb0bf41f0841e833f06dc0cf813499f713a42a7850696bf13ac3f6cb5f024106560c981950ed907363f681cc99f3132c264876899ef10fc22088a099df0cac02b42c38e5216c41614057842217ec27f88a0806b00d402b895c99671cc439986af0ba7254c2e94b21821608f41b048a581d632da02bc95312aa24244a48057128e0dec1978b210e2e1c6445286530cce19844ac895b08a217dc6598cf307aa249c67b885f19de28a41f2861704f21a243ab4cf78a6a14342a1857712ad33ce1bd87170cce0cbc3af8b010eb60d6c358869f0d5e1ccc01c8019048d33be431885f106228a421186170c360aac6774cb3839232ca677c94504162c1a452c8a512952c8606b80e506b60f54493405792aa242446880eb00ae252c52d88131036206454e8a5f145214ec5908abf0e2a256c03186530cce256422885f71726185c27386f10dee1a243ab852b03de16b41f2876c96432c84659c54312ad2c86484895501d6296c50a882912a6072465b842112be09e41ef87570efe1a7c35785c10ba7003c00c8017107d015e19280eb12a623441be8ce10ca6015c4a28aa30cc22564617895b08a22c841a64057879a33ca01ac05713ee248c4d28cef131e0dec01a89b90e2e1c6432986670cc2281450485f7183a114429d805f065e27a44e888ff170e25042e980d706ba0d6c10583d10c3625dc44782ff19ad174e0e484510a76017c09d87d30fae2e245108ae50f7220bc2848ced08fa109c21084eb0422088426c82fd07c628ba01ac37b120227ac01a8ce115461c643298661140a14d45048cb308a2017c2fb861b111e22343d587c114be11f4286854313fe174c2bb8133128204741e38a9b086e33c61fd8b6299df03ac67889b914b6206c40c8b8914be28a45ce8cef039228145d189fe99df03ac6774cf181d60df463a8aa3103620645028a5f145233be10f8cec99bb0d6c0fd803901fa2272659c20b04362c041e2897698eb0c9464c4a7d89d215a428342c387da1db2052c44b0981) (ReplayFast.packedGroup 6 0x87c30f8b531b212c7e58f834e9b13035c07580e512f624b41978d889bff0f9c1f48ac098cf0d3c6338348915f22bc3a44de5953a305a53bc421170a04e24ccc2d3059219fc1514995837e29da46dc6650ca10656496819512c511de09d813901ba048207ac99f0392269c3908de5133a13bc02f899b11b626544cc80d701c6146428d892d0ace12d42c6844b0e92332c63c88b9116622dc233866f1062208443f84771a9e350c07a85da9b4b369445b4de58aea03ac3a488b3116e21746d284e715d135ae6b5847c8c0f123c24886070e821c3a68bcde510f106561e88d16825f22b445c8a9d106220746a18d4f1bfe0874107812f06921bcc499879b11760654210412f81b604bc3ca8dfa9bff0d3c1a380e7025e24cc6fdc8bb084137be50a834e9bd71f543a64de7878a346262ccc5906d9374e1be8d6907fa073c6e1c30b08613456381862899e7379c5324c118a6214bc608870d035e316a673cdef0c4d2f2e3d087ad00d5193e294864e8ea711d431c8a3f10711a8e22a893282830474298411b8282267c6f4890f19ce267429c86a313261d4c38b8a3319e6194c3338661129224b44d089a308a217dc02f8dfb12f60f546e1811b1a2a258c344820b05fe2f2c30c4cf38e2e28cc3338cf29b871ac4673899d1bd2243c3a98141133e0f4c3ac811b0e0e24b41ac8a5d047e33ce4a48b871341339e3a98a4a950f038c543475386fe1d4a66dc6fb0c391d4e6f4890f0d46264c0a0899f039225241bd897b0ea6269c0f788dd19b6339c33389a1043e2d344ce871300c62a44277836706c6378c3be86810dae370c3ab4ce78d46264c0a0899f1bd2243c0e487150a8226740758b9d169a1f4c105821f1b56268422586a90c5d336e3308abf14e31b343be877b06ca1494328475386f625ec4a486a3132605044cf8de9121e07244cd88dd0ea6268c3308abf14e226843548dd30bfe283c313803d1b3a2d344ce84590a2237ac3874b4d81d6339a538cabf1bd2243c4e3854113391d4e0a0876106f625ec4a4899b11ba18c453887030e0a1ccc3988c790d5e1d4c17689a1043e195c5a6871300c6332a5a6c6a3132605044cf8789129237a448781c90e861c5402f8bd905fe258c66d81eb0a8200d2176c6670c4e12bc37586e305da11aa3a9c99b0e661cc463c86af0ea633cc4d08667165529c635189930282267c3c4837b12f625246f4890f039229c421382f905fe258c35887590eae0f5c2b3892d01c62d344d0821f150d37e65c487a2969b199c38a86eb0a6a13545a687a294e30dec4bd89491bd2243c0a0899f105220ac50a8ae5085e37e453887591bfe085c4b183d7125a380607187a29bff0d3c5ba80e3133a16844964a718d3e1ac43548dc312c62684538899c9bf333ac3ab89a10d12328610f8ca099e737a44878141133e33cc08d899d170e24b26fbc5c10ef537d62a28abe9bdf00f42304de987022ea26f3cad3069131ee63d89629bcb28842834dc783921092679c99b1bca1a7c3578dc31bce31e2543c34f150e1e8a351c6a31756243a351cce10d4637d208dc99b0ebe1d642c785a31bd1045e08b800b0235327e1e489d28d472ef42a0899d0d4603ac6f7897a8d472ef429a825f19c2194c4cd8df9125a0f3c35189a108a2327c4bd8d191bee33ca351cdc70eb61d7c39986a29b8f266c2c785a31b8d37f639887589bf333840a0899f170e377a6fbc20b19c205044cf899b0ace163c2d18c790e621d643448625169226826f7c3850792266c06b80e506b624b4383833506662dbc3ac89970b1e168c34f800e95db15045764ded97de26726e9c20b042e283c35b896282831fec1be814098c71abc3af4b778a8e1c524e3c65b08a237f20a0cba102821fea13dcaeb0a0905060a086a902821ac413d899d134205043448963138e223c40e8df914e308945ba8df6938f11444b186530c3e29c410d897b070e252213dc37f04f51b7e277851684f737dc2c981410e261b7c3ad899b04f60d545538b7709e212dc6e946df93361c1439987310a2e12dc63c427b929226844bd821f0b261c4c32981410d12266c13d86bb0d4e0f5c63c892d09e2038c28b834f0896318c40c427b8b261c4c0a083d904f61b7c0a0899b02fa2a9c2788dd284f7164c25b84b316ee05f42f9414193362e8c6f68def133a151c2c987570e0a1ccc39889c70a2e1c5438c8c7906aa116c25c84af167e05040be8b0f02260f6404580b1002a0a8c166827b049137be5d189a117421fec6f78df986f625ea6f7cdf91bdd37f629d8dfb81d6327a6fccdf50bee194c10f84510c36223c446881d14be1dc46fbc381121d37d633689489be706f42838a85026937c645088129bdf19844d14ded93361d643af87330e62165c63c4deb8e6637a63988c789bcf1ccc3ad4de58eb21d7c3988dc39336162c6e14de38e5e1c3a595c6a90eb22cac6f0c7030c4d377e33389a09bbb331454d4ddb8cd61c5a6ecc6671485375e1c48b969bab20ac20e4dd38d3e31e26e8c65b00be09c45e781389b9f1ee443e4dcd8cce189a351c99b0d461ad463c4dcb946209ba6e4c38515452f665ec84269b8f31e439886a30eb137160f78cea9b87167463c4dc1837610826dfca83069136f60e48bf29b770e1c6d64db985ea36de17b877c9693114432d8bad15d6187a011c0e7162a109c0118b48863b)) (q (ReplayFast.packedGroup 6 0x34360818d0c9a4b1ac46924c79933631e2724c73d1c91018e02780629dbf0efc0c5818500f205744204edd883e109c1f081cb0f353afe4f7800f1d7d3b6e101825c979f04e45e782669db30f4c56e4df38afe37ca3fec7fd068d1c761c7871c9daf092c31e4ed591422212769c0e312853b4630d8ecf81ae2aea766c29907593b2e35387589d931f543a54ec7970a04d2762c22f10813b0e530874c9d831154113861a9d7f27bc00c801710810aee29c878b02eb15d460240718bee195430c403180e2002c01e803105760adc15e83a9016e13040ba81629d7b0cbc1ba83c906b60dbc06b8eb48053017c29e8e4b027200a405d879c9d770fc419b836a9d731d0c01a83f1076e10ca75bc56717593ad608e813294db17d437d8a6d0c553ace15182cc9d6330c462d809884af0cdc12b840306d53abe28b8519007603242244d6b9ad61412756c3cf0b461d7a604c3cd18113aae03082829d53123c2ad8da09d4f03945dd463d8caa18f2752c1a908213a8e27b81290a6514a6294871a9d4313640e585e09d3f0efc0ae81889d3b39044d04e9b889e115450e4e998e421e143b44e77927a042c73b4e978e76101c3be4e7d877639f274ac97d125e0d3411283d712c939ee2488e7a9d270b341ee4d7f8e9622cc42e88891afd3a46112834c9bd715d46f58ada985328845268c2891c705744714e8f8b3e16340074e7d9cfa1d1a746c51b0a3212d42314e8b809601341b74e89866a03f41ae4e878caa17dc228885d11122eb430d80d704160d72742c6810e1d095619c82549d07112c5108b929d031a243134e7f9c0a27f2361c71107ce1b0c3b54d17838615dc68b4e7d8e4e03d2571c33315c539ce0858e729cf7126c2d34e7981ca15fc40a4e77909a03f449e4e758e6a0cc41de83a89ce708ec6064e718ace22ba737c57b120d39b61e389d29cd70fc42184e6987fe399e368877c9a2f345c2ed4e6589a613443bd4a2f8c9204ca16bc43f0876142a0fac1cb082a0e4c0fa82d7145d398e0e48e4a9cc316e472fc7390efd39762ba874898db206c50c8a5f116631b272dc91d13e239664ab8e57938e27ea72ac00b002a0922729c0f101c6246a63bc57b115d2f563908c0091b70cec5ea452984b2199446d864d0a521c2c1b74b4186622d0249bc93718ed39466758e4f8ace301a726c4ef0a7e164c6d04e4b80be14f409d4e498e6a1cfc696420985e20bd41044adf84662b7a723c017001e044a722c3fd086129ee1e88a7a9c87087c19480db06953906391868b0e8d382e28486fb0c2d17ee2fc85fa96a715c45a940df869e0d1c06f80ed0df20c9c5a587950e8e15c42c08e0a95e3146428b80d708962bc41a74e3f85b617842ed80a703421e6a71ec2dd05b218ea71dc0df069138e61a386fd0c3538de10a87949c6b197458c4e33843e187a718c5a30d5e1d72610c1db184138be36486050c99316618a8b8c9843073c04c484587fa10cc2188c591089159632e8c2082b7056c2b24e2d8a821c6a140c2f9050138ae27785410a3138a6391868f0e8d389e0e4878b084d38962a38e209c4721c42da4afb949a28842ba878b15f6359a5c8c66d1721388633687149c3f15ac2bc88329c330d2470c87489c230724704c5390aea176a563c76d158e176a703c55b0b8d37b634582111439379e06e80e90f21036609880d90f29377e06b8130820b041428f4b9b871e2e6a671c61719c611d238ec54b0e3936261c78ba89aeb15ac5a9c7250e9126863a48747095615ac42441958cb6087c2288b5300ad046e18281cb084d03d607a897b06f61c6470381951326046c6ba899e823706544c980f512f60dec55189a1148619844d185f714ba25243298719023626942a0899d08a236242ba8bad10be28a466a861b12c6082c6f3419581ea25ec1bd8e1f01ea25ec1bd87191c0e03d44bd837b1546268452184510cc2268c2fb86530e320654431888f1c12186c06b820b1ad9065607a897b14ba2524521805f06f61c6429a86530f56335c6bc82ff032903d607a8e1b129103d66ef899d01ea23763308bee81eb377c4ce85411bbe2674524890f11ba267c29e8e111326072402f811b134a37b44d387870e2a199c4d0821f01ea2fd246ecddf133a23740318a49121e017c70889930a8e1c5433389a1043e13bc548811d1c422fe406b80e3156a24b25fccbf9069d38860d881bd1ab224b42ca8ab50a2e04342314ded9bbe2674524890f11ba38841bf89490a821c5433080631bd938866ef8e1f949626726f6ca8b0b7637b44cf4e1d81c606f45facbf5069d386e1bf8a329bdb377c4ce853d1c22264c0e4811b134a1e2c46e805f1bda198433380631342087c2a084ef15222a2c08e85ad02721f4c2178a1510f60d3c2ed8e1981ae159c28c4ded9bbe37b270bc34f068e385607389329c271e943cd87911266036c1a44b0b87fa2d8c36e8af50f021c1c0d68b0a9c23377c4ce8e0f8a822ef262cc1a3034e31626e1c1db039e30c46e14e0d86fe376a702c37f1815377e7028ddf1c0f15144874ddf9c0a14d408d89a51bbe381c602c0eb180a22e4459881d10ba2892602c0eb16961d2464c86f71809382e34588489c1314d408d89a50a1a381e2ba8e069bbf38243368dde9c13381408d89a519c2264c3c58e078a86267a702c7150e320e04487837f1bbf25244e38dde9c07) (ReplayFast.packedGroup 6 0xa1415c86b1196232b4150829f063a07f470d82bd14f6025c04684cd09a6364215ec9530d1219844f382bd057e32845808984857f223c15f8a7b135d0afe406821b05fe0ac215ec3b7077a26bc4c28ca110120afa15cc49509163cb415c86bd092a0c7453d82bc9b230c8437442bd8cce0af215fc2ff042e0ac213ec37f04f90af604b808d1856386c19042b9857230ac4f586ad057e0ae415e8f2d1e6a1a246c84f3786622f726c8c4d109a61e0c4f78d91135e0df47354d918e42278c3c3866d12a62c044c28d9119413cd64f38f35092a122c35e82b90cc230aa79ac4950d5a197418e8d809e671c2429941e38926125424581e303ae277c2bd89369e5b025c24a82a3054207f410182b9057e1ab44f1899b0d123cb44f38b01130a13342698f2f12a619b43744f31930a3cbe1928b4f843e2d3c6504f2d8cc236021c1c38315c53cae20f8a4f15fd3c961c38ae2922b067409a48d593e603ac48f422b877e004c14b822b11aa245459bcc5f0d660b3a46ac3bf0026003459b82970456006446a81591e4a004c0068b370d42006275dc78716b9306e501821f13192dfe40c8a19145222cc5bd49bf84560a5c009800d166e0efc4df82cf122a317a53dc37d1d75272e1c08b7e937f3c9c7724209867a29ec14b8013001a2cdc1df8209137e0e9403d815918be306c4544209802608ac10482eb139606a462f4f2992be398c49249cb852e004c0068b37077e061c46a859f00310826115833d14f60a5c009800d166e0efc10488a88457004c0068b3700f601cc00c873d113d082614b8013001a2cdc1df833d0456306c4e5807b0032182446a820903520262793c6bb0d4e0062454c2cf0d6622a253dc22f14f53c9662f82ce9e4728ac1a74f2181c606f458a4f1f8e5e3c763ac84bb0eb52df602e8b7c9e371d6c3ab86b707b1309e2488c269e3328545268b4b069103b60768932966f0efc0b0873f129e2cda78bc0eb0a0d352e0748d4a9e2b037465548f187ee23c2789c0d71c553c46333862f0dd612bc27244b38dd212cc3724f0f80c614ca783c1211e0d3c3611189329e17199c3754c61864a3182784c6cb0f010b9e3b682e70ed13c1e0e3805902713c16381877e9aff1a4c2288d7e989b1cdc6264ac594422b1246ac73d11a93c0e34e86289e031c9c60c8a610e953bfe39f87df82c20ea233fc67f0fbd3bf62c7875a9df71a7c3ac4de58f761f340904b5994ca379441348ab866e13bc5488a8d1996012c5ac873f1526156c1d782071c2100c63c589c113b223bc10f80311c2a22ac41483e707d2350c3cd8ef711723be640e8e168063087c306878b04be072409689c113b223bc37c871f0e4e1c8c3928347133a206c50c87e9105622cc7138d4305f20bf417f896f00622b04629c6910af21d32018c34107be06340cc833718a624e41df8c4f074e0ea40b087f100621acc5c64031852e3954018886498a715ec729816e80630a54568829900621fc2455c9f9043e1e2c1ef89c113b627644778e151052389c6a182f905fa0bfc4b78ef9143222cc72087470e921a24348857b0ad624e4560818d07c6267419b873b077e314c1d4889f1b660e9c0b08837052e22ac01888649df327e410f83df025a276c4ec88ef069e2d841a38e53133a0fbc19189390e76063462983bf0752227c6d983a702c20a5c45588650d662e34018c4e100613bde3908e4116ba1d2477ac6910ad62b02779c53d1de3017c09c4e15942a29341a783471c2a3a72777cd010932125c3a04eed8a8e2ef2775c21d041e1e52773c64b0e062bd2747c6ab0d3a34b26eacbcd1ba936666468ae31ce62272598c22f047a227251dcda3128121f628c8e8f1d191a0632d8a3a8cfb19f4566898e8cfb1c543338a050cc228242fb866d12ba018c3298ee7043e049449189c713ee292c2778a8b177a19f41b389b90db61a04514861b0896145c2f2855b0962332c69687370ef91a0626a85ad09de21f477580d70a32159c2f289ff0a7a07242ec467d87021c54336895d0cce281410f86611412018c3298ee71246271c02f812b02520d9c1b189f709de2a2c340867d10323bac5b080d701ea2334724467d8ac2087c2fb8be3145209c4650861b05f21a2422586e70cfa145c3ba8d2d0b22171a340ca051246271c4fb8a8b09de017c10f8341141217dc3878b311dd62f8c51482711942186c17c868908961b9c28d85170d02156c3058d2d001a167c0894b31951613bc06b80e31b322cc44a084b50ab616546968ccb0d021df2775c819069d3ba636886e49dcf2b6c54889f70e2a1c64333866d140a2574773838112453b9e4e3837b131d3b9635986a11a591b260b081888d0f0a6435086c90d0d26ae0b089aa9dc71c243134ee183de162c3ab4eaf8d121ac430c822512f137ce0728df285db1aac1764b5f887e2d7a294c6650a512a9e2778aa69d371cec39b873918f1360626784d30ca10b5e16b8d809d2b341474a4e3f99f638fa71ac43b1d351f1e26487c69bd719546f54dc38796370a529c78b14a5053e396814e997f132465f4e118e123aba6e9c3cb1ba5360e32e8d829b6b0efc6da4b5f80862d7a6d8c25f006926fe19e89be8a530dfc2944d778f16384262cc6b318b12b6e0278db091471c946bb400b8016228a3dfc65515b5011e02387be9ae71aa471a4d3d9a7a35ca6abc10f1aad)))) (q (q (q (ReplayFast.packedGroup 6 0x20f610b821f0416283c3aecd250d5a25da160c4d10942133410b821f04161c4409682650eba035c3c187970582283c69283208583133410f84a109a209943ae80d70e2204b43c182c10f2f38ac4fa478381ae38ac46a42c1842e082c3c48a0f0d121ab475d896b12ce234c16088b88ebb07243798ba489a71ab450744d1899a1bcc26882651b79134637984d11052285464c44d18f12072421344a1899a07243c486f10ace134c25080eb1e2e218c42e88310f5621ec09d85db04ca1342269c4cd03921bcc07184d2894307242b384a10c6b1e2437688af0e921d9452b44a18ace13340e486f30942134e5d2834904ca134a250c4cd043a083c0e4878901ae036c250863514ca109c1f4876504ca176c44187ab1a0e1fb409c4635841e0874415882f085e21fc68385db0f2e16c43e685ab82423bc2266c1c90f12133426744d38f12206c50c887f1056176c268c7650849133e3798bd3084d0d16379805301ce0d12266c30503921e243798347103628645c4887f1056341c67d8a6507d222ec3e58e4b00be036c6a344c38f960482250c93113822bb44e8449593ee25042cf858d1a59124e56e896e891716842c5859d126d0c8671589f6858f1cd4692875c8583207441886f314ca0d1c6a18d4f07d208741078e12857b0f9421042818f5620c41b7836b023a0f7c09c842500a20a02135c33706dd091e2288b9283b30dfc38d4133876e1d62076c4a11581033e076834e812f3bac49980e1069102562b38b64811b023404a83811231025606784cd09a61b8c3368953011a20f44f184cf09a22a344ed89c706f62612046cf3109a61334067808d135e1b8c3368953107a278c373831912da086c33089e70bee0be432984cf09261254268848b1752246429e805f151a276c22889c70c362614442888f111a2a743d588010f82297c13584791d4e092c31b8635126e091c1978e6d14f627bc1b5836f01ae266c1ef811d175a1ca43b585d50265023606784cd09a6023433686e2811b104c06784cd09a6254c04689eb0dc6198460a8719130a02544ef80970a8a246204bc2bd13de1e2441e89e3043e134c26680cf0dc61b9c17c8653012d025641e89e30f6e152c4ed89c7123102363a18953107a278c06789bd11d2130c26684d30f0602344c2821f0dc61b9c32982f9012a277c3c5805713b6292448c809780be07245ec4095899a20f44f184d10f6e276c4e389190a9617c42f581d90b55023606784cd09a6023433086e2811b20f44f184cd019e134c37382c113de1e1c38c8535011a025c209832105f2254c4f38657065e291c48c805f19ae218c4478095077223b4580835b13b6082c06b80d0812b27bc2098097012a266c20883e506d6107c1258dca8583023404b841306421e0c3a18493092a134424584d30f0239941ef82c705820f4479a893713be15ec0e1878b14a130560678097011a133426986e706420f4c1638758948f1e1c4a98783107a278c4de88e9098629246eb89db00ae277a41ec0cf099a134c33386e290131c1429946e1842e0d3a35ec0e3069d192e1de835a858b08fc5f842b982ba36cc1b380d485430bfc7134237846e00cc169424789a2134c6c841e3879234646d489d2819f202406789e30d5a199c16240cf9012097c1508689012e025424a848b0c1a078c4b686bd058a194c370866113ce0af44f780cf06f60cbc38c82b9048e0f243a8841115360dac12e82050a461c3a123c37b0e3214d4197860d04be133c04b809509a22c041ad8039048e07ec1b5836f082204f421b89190362017c5468ebd13b61f4c57287be85731cd41de875b05720eb2067c9e70436097c4c28ca1111e20c440e8801170203d406783df07e226bc17f841f04e210743c4805f0362277c48c854b1829033e19b87350926025c04a83a7075e0f0c0b180cf002a09741b942c584be025c04684cd09a61ba4670832083c720241508689099e124c26986b11dca0b1441e81e313ce19843258d810e061c2c67089af14861c5c4c28365043e3aec1d388b9133620745b041e38d1220f40f189af0f0e1c8426784d1148e3cb2476c8ed092a2c04197837b058e1b5411e822f0202111c3874a47899a13443df8c2b1112277c45987450ace150c2f541e383c6261441e8385148e3cc63fd89de948f1c843c28c2b148e276a615c5750fb31f643df4a47899e134454641e3907a328444488b30e42078c3a3878513bd20f624589ef1cca3a6c52389e7107a3cc2523c9ef1cca1c0c26784d30cc2192a41ec9ef1cca097c31882c78e0e2c041bd823d045e0d6c005883c858b124c7728689092a133424584d3058e0b1461589ef1cca1ba474d866113ce3ce44ef8f2f130a0f441e28937135e15ec3c58d6d06f61d346f580d71172276c3d58a471cc6246279ccf311e6b025404684cd09a20f441e28dd703ce35b42f785f10a2a16aa615c4cf099a13442698c2b13be1ba433089e703c626141e289af0f0e2d7445988891e69078e39084cd09a2328410f888911661d1c3a587870ace26bc2f78eed0362078c4ed8b4d123130ae3c28b5d1166222461584cf09a219844f38f358f7e3cb654689da8f07124c24a84d10916134c393872118f21e0c4f74d9187fa1e02404ce1b12a50afe1818ac084ef014456485350272047413b42bd8e5e399215cc17906b50a862498097092a) (ReplayFast.packedGroup 6 0xbfc0e483451949133e3798095045625e44af8a75103228a410b81ef0dde133c503865b1d5e1d5c2d08a871285133e04a84cf06fa26ea267c6f3012a257c53a881b171204b46e285a11da63ca2115c37f06fa02544af89bb0456133c5d08623012a2e8432985430e0a26ec3798ba3140e087c3fe859512862b6c07181bd0a5e017c08e8bfc899f02540f78a0d13da275448186ed14021e2c0e48699140e087c4de8e15099e20a43e982fd060a10841f7819d1de51a6604a81ef141a280415d89f90573199c5f7422b812a26ec4af86f313562834115894301c606f41a48a1911660ae45008ba10a86199c56d8a0700be2ff44e3811d152227e215cc6ed0f163002115c095137608ac5d082b90c4727e433389c7140d0ae63298543120a165427786df11da36743878623140e087c3fe422b812a2414500878b057627e411584ef0a821c544ed82b901ea26f45e042b9877e0ae2115c09514020aec4fc878b045603d44de8699140d08ae04a8a01057627e429e805f03921e2c48289ed13aa240c3768391066e227c04d89af0bfe197c565870f0a221ab4771408d811a08aa59bc08d166d21f6046887c97f7023479348a9811a22a24dfc08d137d0826046820897a702347234b63811a3ac259ec08d1b852cae0468c10961702345854b25811a374a58ec08d18412bb60468cf495af0234595430f811a0c3a557c08d19e1003e046800e802f023400b4a51811a321a185c08d061500660468018948f023461842eb811a0baa516c08d1859287e0468b3c942302345924369811a0da24f7c08d18bd27ae0468b6293cf023450f4401811a10024f1c08d1639227e046889e87e702341f94099811a02624efc08d14210ae6046833704560ae468049db89de23b42c6806319950ae619b80ff057126f60e4809513da275448186ed0de6087c5b08e15099e204c50c882905fa0c1440f88b3031e1d1c3a48e411de926be503821f1c2a133c41487d305fa108409c819d07dd26ae04a89bb12be1bcc4d58a0b15ba0f041eb894301c60d2440d8b8914be26bc50089bd140e2d3c3448a1b1af227e24dec09506821adc78d8a1b0ace23744fc49af81c602540968f289357025456e83d7128606f455f86f301c614d402f8ba4933728b41a3445d8d72117228fc10d08b6147a22ec45d0c5d26160468c3d002e003c24e8d00923314ec48c496d81d62ec24a9c3c3155d23b628b803b0a3122ae28b85191612367a04ac711115602544ad866d0e2222ac04a895b06fe1c5a455c8ab0a8638144a988ab0a6a025437886ed12ae25742a0878512aa03ac47649539c0a22ac29a80950de21bcc4ab854112aa03ac3308ce112961e240e488a512921cd4728893792b22466266824691db15d440a48dd8de214ec78b48ab812a1c4455f8e2112b5226633281d88613196c02f86ef0de60d2c40d881917122f8c5148cbd026e04ec138826d19aa064418448178de61a1e40b83468c0b181439e86868ffb1504277849b8dde1bcc715851701ae112c57940958936025438888dd1c1e26da3cbc6f30c4e18a4225820b08fa2fec1a346998a822b2a27ac9c71409134627a89aa8937025438886f10de6126c4db89b1157e14d42a189b3138e26d432789b91ae6112c268464f81d615d4612449b8e22126a269c64f06dd126e16089f506fa2a8c4e38a0285831984670412f8182054c56b8120812b023424d878705821c44379805f115613ec26989e511f627f4031854309de2dac548811d009604a404a860d025e1ff43cb86df06922ff401d8459088628640e281b71b3a180c00c882b11661c3c337873d1a9e3aec5b280f50f3e12ac68588990d3104be38882c109a627f447d89cd13ca22ac02f849b0f0e1bb437985670b2a1d2449f812f11d306f45ff40958e2213bc1a086ef0de6306c50183470cb6286457888b30129134e33088ab16ee22ac24d878705821bbc37686f309de150426989fb043e196c1a38af111ab28642b38c5c89a70b0437988d514320d1c53a820b09a625c246ac08d0bfe1d8424d88ab0582150427789dd138a23cc3c3882b11663aec5b286890ace12ac50786271c5600e422c88d51aa219bc34789710462006c19d8129002e1c3c2b0852c91ab0234277854d16a6332c49d804f01fe110c12d8e2f003122ae24d82c1115623a44f889c713f617fc32f88d491d3325c45548d58de21bcc0758c990a76206c50c8a5f1166142475d844b1d0122ae160871113fa27d441ec9c71746280a24dc2c109361e0e60e867c8643035c07583208937126c16087110f0627f45d0883d0cce280a41ec7110f061ff416089fd1742194c2a186ef0de6087c1a588191452186c22586df138e27d23fec0d701d61e5a3c1c2c10f062afc2a1854113e2271c6b989fa8f070b0437886f308962afc29a85430a8227c4268cb93099b218c40e8c988937126c29a856705821bc437985430a8227c40758c068937126c33e85670b261c4455f89f501d614ec61244a18de61ff4138449b85821c4465c44458936162c24a42c18a7a0b02163ce2b01fe043422288aa858307243c48711025a1bb437984cd0416087c25084d105820b1c5bc84270d1220a450a834901ae1e0c5078796858f134425084cd042e087c0e487890e2220f450489750f2e035c65b80f507820b1a41ec4d1099a087c41e88dd13e5)) (q (ReplayFast.packedGroup 6 0x3a2c1b6836b0a4e1e0417b8b6304ba3b6c18f81fb0dae31bc0ed80ab1d25193e4dc864f1361304604a8a0d0c9e27e25f9c04b18212bd61158a3317e62bd404a81ef126e08ac38c8c2587fa1dfc293836d06e20ce46dc825c97e702540f78743097e08ac38c8535025a1bcc4a58a4b136203ac612805f0ace15dc5f9875b125e06c42ea83c31b612bd604a84bf04561c6429a89bb149628cc04a89f901d604b4379895f00be30945f985670362175475c484587fa35a421880b1108a1c1c745836b05d22d8a422c3fd15ea1dfc4228527182301341b84aed967a2bb2575c7bf15d6091a5d7c6d715e929c64af8a71140d289e0f78aac897f08ac38c84bf0a82289c2a184cd8de21bcc4f884cd13e2091c4fd463793f61efc4fe44bf845628cc0e4822b0e3214d438b86ed144e2ebc60884bf05761e2c4aa89d9138223bc4f98031043e108470a8828897f1bc437986370392194c379805f17e612fc65289f712de24e439783d718571d643ad86d70d3e32c42ad877a982308ac5254baf845602544af8a07149629c64e389f8944f08ac5514937845632123d7c19d027109de13b828284570dfc11544f58b82289a250c93912de0f5c56e4309903a29d2115c7af0a6a0c2437886f3094208ac49b8954845712841be8309045630044d8422b89421ebc389822b09ea0aec5d08e5689eb0c2437989f3043e2e841a38baf13e108ae27a84a10f5e150c1158e5704561bcc48ccc9910362e240758e62845714d4184822b0de627cc4fa89f70cae2d3c39786890eb2017c25f8ca512720f5c4b744f589420c2437886f309ea18de4aa891912b113d631b87af0a6a1bc407586f3180e1284184812d09ea15d42a18e5a91d31dec3c0870306ca193227ac6370f5e1284389822b07561b3427a85250f2f1cbc3bd463789420df43d783090de626c44f9821f068e286441586370a8627c40e480310f16108231bc3090f5e1c4c11589f70e5e29c2250c37d0f5e1c4c29a8309012a1bc437984a1129625540758c071742159c4ab82bb1b8a2572250cc5f06fa1ebc38985350612025437886f3094226c40758c99180e2e8440d85671366297c6e28ae91371128638985350de21bcc3cb80eb1932301c40d8a5f1726112c47485750a8627f432c805f194a25c43568beb0416128431b82f909aa1baa474c6f30f2e326440d8b890de203ac29a822b1cc6321c60e47978e2614d4184822b13ea2e844f8805f0cb212fc49c8ca511d225bc3568c1105f21b9437586cb0da213543cb86030c6e082c78880ad185518de32c86f3068e206c40c87c117c611ec31b826c98231e2c32c805f0392389c5ec882b04162f344108beb04de112c6084ca5842e0bfc2504c878e5e394262fc5ff0f5e1c4c11586cd0c9a0d946c148dd8d9a19323d7c30906fa1ebc4d8894b11ba30064e389b491bb1bcc184837d1362326440d8a5f171203ac115812d1596018c3f48b9d11ba30b40d885d5037e159c2ba8db1125e26e439d8b348f5f1c5418486f10de61ebc4aa8c991036297c33389bd92b2091e29d82468f5f1c54184822b0cc21ebc33389bd0576018c3f48e56937b1bcc4f9821f00c60d1c4de8baf943207243c58031105610824dec9f10fd316ec29585310e0a0d9c59c47af8e2a198411586f315621ebc64c881b1032297c514867d0fd2159c46e47e98e5e194c3778b050d121b5c34f86b10ef6188c2e0861919591ebe38a8653061208ac37786f313ee276447789f313ea1cbc10f805f169e0d1c25086891036206418282ff05fa2c143ac87e9145225bc2b383d707823b0430d893901ea129c07181bd02e206cc3d748e993ee25bc49c872f11ab0f5c56a44bf8de623a2184c37f0a822354184837d12950c2646a8abf09de1c54329822b0dde1bcc4de866700c614ac2dd837d185a26b446f89b50a7a087c184834701ae206428d8a29097d26f646a8095045604b41a08baf137a1cbc6004baf80c613bc29585c11522012c1be83631372378c30086031c2216745d74c318b2622aa616c37d136523562a088d4985720dc7594c118c6e11e246ac37f15621c543298c1104561bbc37988d50f162afc03184ef152214ac08e85bb12ae27ec10f805f068e128440d881908362e245148ed102612356608822b157e018c46a84ef152214ac615811d0b5a16ec3e9887912ae072429e81350bb60d1606b834491ab018c55887150ca6304411584ef152214ac615811d0b761f4c3fe805f13f614f40e481388ffb1bb4379821f068e23543fe4c2b8dda1bcc50a8a4d1c3130462a08c109843196c32a895a8403144c317862704021c2c3008017093a003c6804c1586ce2a42608c095045604b41a089bd0e5e2ac455f8c0180c626ae4d58a9106ce1df25ffc4f11155276e2dd852a937b150433e43ab87561b341b28650935f01c44ad49ab8e2a1cbc36586d70eae3b842ce85a1002e2f4c0078019093a111c74646998e5e0f5c5564623985e31044a243458ace38aa115c0950de608ac4bc834514020dfc4af821714ea20645f1837d13760bfc5eb84cf8ca62e821a2c095178e02541a28a0d045625e43798a75143220ac1be82a113750d161bf809503de08ac4bc89ed13aa1bc4379895f042e29d440d88191712297c40584cf13f203ac29c8c07094a29f46638cbd0ace250c3ad8757079e0f0c34489bb01ea) (ReplayFast.packedGroup 6 0x25ca72ec4f71cb9387e70f87a49ec71c9c79e4f61980e13a42da4b0d8cda2c327a1c78912563d0c4c7441180960134047809117e609ac2084461801e11827afc93b1ebb15fc71d88b916c93cf61928f3c93371be437a899a9eb728144f088f713923d4c49e4f59878225825aac421104e20a454e8a1516aa0d1a7abc9331d393d5640e851b01ae0d3a7a9c78917aa3d4645c8e3b9062207471d4f4f842e2c4c6404f4d8f1227dc7a588b917a93d2e40e883113b223bc4e08e3b9dea033e06783291c753bd66a78ef508423c5c2134cd58bee195c66a4f49877a0d627a3c7891de6353c3908b650e8e15e42b588971582072c7934203866e080a2e8c5d1084134262d78d0895a72b4c15e42838cda0a0a7a2c30f05053d0e3908c769e83035c1ae478d888e1e3279fc4e70dee34ae6958532998b1e243b586c30d8232fa341ccc50d0509ee2fb845104f6186a611c57f18453cf66f88b609e770f5c56e86b10e621ccc3af85a31ad13ce61e08adc91d31cd44744a25942a28845124edb866e0e9c1b582ef85de3b6a796c5a31d7d080e1018f2c9e6b00440ae8c3b01313cc63578ca684070dcc10183a69e5b0dcc1d382ef04b93ca611e801a98ef070c63b4f2785fe109a78dc3d7144d3c5e18288ba9deb06d40e0879a819f3bac0674ef387d23702067c0cf068d3b4e25a8ed2988711445728a2118862eb2778c1bb0bb53b4e6b986a908c200f45074ed18faa187a58fc21f08a22c7a172c6c51a9e28c417242e785ce1b143b44eb9918a22fc40e8ae51c712b4e5698b609d63085c32d8d930d261bf46634ca385fe328a611c0f10e42308c37f88149a17085c68540bf8e421e242ba8749117220744568a9d068e0d3c05f832701e61e443ca87a5117616c460b4d0b96c22b4c6854a8395060d3a757c66118fd1d960e4878b0dda14e42ba8a530eca22ba749c58d0b3e329a740c661148539760ae80d495df2bbc3bf4e5b844a25c26fbc59d1657003c00c8b2a830702b40c14cf18e6e1ce400c4c5d8ace176a5b1c5c50f012bbe2e2809885832bbc3a341e18e7636ca092c1e103a6026204ac125012a0b041be8c5d06822ef4422871714662d8a62ec37d17523992623c4d508f92f46506871114112d4639c8df69657005c44a4a2b801e005c00c884c9357163422c48e987821d623fec6ed0f16397238ec72f0ef904162d0810486131b8c05a86e4824b386c09283090acb1fec2a18adb0fd10eae1d587168613049404a8565061237a44884309861223a46f480950dda1bcc484891d1242248c48f8c4b0f16195c1a387fd14321c7448d48e99bd20c2404a86f10dda1bcc484891d12461e2c33387150a6a150448d85750e9222e4459881d10ba0d1c53a85050416311c4854309812a0d046f48909124223a448f8c4b0cae0c240318451123615046f4872f0ec226ac38c48e99bd21d8404a8ab10a6a150448d8dc519e2159c72989070b1e168c33386a9012a24241a086f10de62b5c1eb890b14ea206c52f85050896189c31786010c06354238ec57518b915963308565012a1bcc38b871507021504484891f1896246c1a38a2b0935159609286cd0e2e159438a852511d10c2637786f316a107d60dd81f483b31bc422885370a09049618481250e3a2f42092c37f17a215140928b2b03b219940314bd1812a38147324b97883e2f44133449b8dde126a40bc1c3196d126e32d8c9c86130c2424d8b97012a39942a18c0e8937126c18480950dde1bcc1c08909124a244473289230f0e150c565891f1896196c1a387fd102d337e22c8b1889370c243fd8309012a1bbc37983811cca2e84329865f123e312c24d8347102f246c40c845119bd0c2674083091752025448e8925122239943c48e5a86133a0404a83811212247449289111cca248c3c486610612312c40b857517de246a184c0950f122b2c1848541141e246c1058575102d3a0674087190a8a3a0438b80950cc23992740c0950dde1bcc1c08909123a24944888e650f122afc2a0891b1d26247c6258e809d272afc2a087430de61aa46b98a0f041600f41a3846114322c2425a882b0e6a03d46d881b105793a366b08b649d03114432d8b509cb7198404a8909123a249448889231c5a396a732c9250e22248272dc91b0aea205c1058c4b141e0c2604a86f30d121ab475d890b061222e272bc1b71c2539465c481349c9f06841f74e4780220024009890105762202717c3951bb7065c0974dd38e6e26026e5c59d1ad1370e203833706e536e627d848b0929367e0c28189034602ac0f64d818a7e116436f449b8b2613bc29f849a99eb165c67a4d69802e003c00c801a848b00641224d51801e091222cc45f08b2127400b80190885351e00b80191a53003c42b4d258b3a33d635a8b048d73116435c862e8a3f167c28f4cf18de21bcc7278dc4998f2dfc1a34cb98e5e16ec277853f0b262a9c29688ed0eb617b4064817d022532960648112990f047409c4c118e76304262fc10d0a39304619b870e93b71a7c69449378a86276a327c04b009e14ba266ca2d0efe1df42e284bf8da20262115c9c712e5025604a834104561c5c38c84bf0c9e24dc5da85410ff626cc4228b631bb613325b1cc250e5e2d8a57aca05138e27da327caf5126e12fc11587190a6a1c5c1a08a4b1822193c4228a3316c70ff461287070e76))) (q (q (ReplayFast.packedGroup 6 0x11743c388f511e627144ee80eb1e9e014c4b88c7516ea03d4105821f13f6161633386ad0c521c0c05f445d8f0e24ec66784578afe295a05fc89f063620da029c7210f0e204c50c8a9d105622cc3b584211a9e350c75d8b65036e1e9425586710ada20ca00ec0b5012e37a43c482bb0392391c45280f51f3a0f7c19b801d12ba19b41bf825704aa0db408e896d0fa610bc50a882b16ea109c62d812904160be404c8eab113900761f482bb13d223fc29c878901d600744a08577144a20a43e98ef51f4625b200ec2bb01d61e240e48ca312ee0f7c45280f513d223fc29c83bf00a60c1445d801d1231014e1ef87890392229407a82bb18a20cdc029820b043e28143ae86670c521c0c6da83a908ba3dea029c2bb0f12072445280f50a7203ac029809b197a016444f87d30fae1c0c7248a1514422f8c359834b04e21bfc3298b930896189c57a405385760f7c3c481c9114a03d44f488ff0a7222ec22b801d91fe274407586ff017e24cc502875d003a014c3338db502761c0c3e98e830c4d115e075834b10362e24731430780a604ea05fc0eb0dfe24cc029845702762a145c940979bd22474491830707be0fa41f380970cda0dfc20880bf07ca03d205fc255118e244c48b833704ae0db462d812901320c3c44a809b00c229fc05f40978f1215d45b288b91062231c48989171212046c04b43078f1215d45b288b710fe22cc42e88b9106222b454e8721118e244c48b8c370ed616c42c2825f0ba2107c65581cb05ba02fc3d287a1101e3e4418345858f1215d45b288ad153a30dc2d888b710fe22e441888c71226245c4848d4f0ba2072c04b42bd942a3c641a4856d1a39025e05f821d012d02d66f48585123627c40e487891eda03d439483e5064a0af44138829105e207c54e8a1510fe2d5c3b582e10cee1afc64486670d521c5437186e50a6a135405a85e109ca159c2578de119d532264e088ef13e6296c5b08215044e036c1128c889edb27c43c481c91f0e24e40718fa907823db27d4cf871272038c39a878903922b747b6c96f1946205e70d89548b0b37a440b891d1eda161479d83c1199e267c769891d18ea206c5c480eb1739161648e89710b0a333c7d0ce1b12ae3e6e10b8b4c9da7386c4ab4d7399d63b4c6b9486b85fe085c589841c8b0b24740758167078616144cf8c750e520f9419288131036286440f8b8914be20ac5ab8395050e1d0c47989dd1c362ac44ab853505fe344420e81b70f3e1eec43587e11f3212942834f9989d213ac0a94f6d9bd2205c7bc8584987b1d6c78e8c3c8b0b24744fd8e1b138e255a252c4a50aa61612786cf6d12753b0e64c8f0d16e9205e6f48789102e03ac29c81c9114a03d439a8fa107d23e6c1e083c31f5220a43e98879084e3b0c5d8813b19f6028445d87cb1f3224a46518e1b124d3ea629c80eb142a28945ba85670aee24a4675822512793e8e3e58f989f373e841f488170f12072445280f50e6a14e40758de9174e289441487d310f2109c7618f9b17613e662bb8f98987b30f42d34fa1902e37a47cec1c90a7203ac3c4842119e6209c414882b0df21bfc1938329153a2854510842f0eda2e4c5ba843f1d862ec42d8802b0fd909f6332825904f9205e6f4881707ca03d43c48f9d07820f0c7d0890a9f3b0f9407a873515ba1e244858f9d1f43241c72981c319463e927cec3e51f3a03d240bcfa11bd23e8c1eb83c1120e205c4874fa39f4237a47d1890f102e241c56e86b10ebe168c63e48178f12394c40b4fa78b46163c5954fa19bd2242c7d089071f520f0c7d34fa99bd2242c7d18fa7921e1e246858fa49f431e247d04fa59c3624227d1cde90f123e744838fa19ca615dc68788290a6e28927cec7351c6338c43ad87590b1e3e727cfc6010c513e7634f8b2a958b28545624f9b9c7e1f2c7ccc1211f2f0ca44084f958a9e1db2597c19f0b651f3e59787cf02413cd679a818b00f2225221fc43f087627045c989129d87010c477896d118d36fe1c78545159129ce53986931d85356e0708dbf1ab538b63368e2c9f27069c2e34f9184463e3e10987908ba31e242e847e382a61f8c5974cdb99b622ca2e8c8ad11722a7441885d1186d336e444885d19b61412778c5b11de1204607088108397072c21280a70bc1356e0708d5a8edf132c264876e97c315145f04e07956227ea54acae50c3506b67158063151a14bc0d68e068a3f16b454a420984120efc386870509e213cc22383a70a3e0a6400741a9874e06a41d64f8d9a1e24aa7c5c1c30f123e2a244c4a30911345e2bb81c30f122b1c37b8d16995703846554f8b884220a45268bd4835306a40b14f898e6a3ce27c3c3c30e6a1d6c78e87590b1e1a7c3f84f6f9f06258456e8ca99ede32a27c2cabf13193e0e1ea83d712c13e06718875b0eb2163c34f8ca69eff1a7c6584f7d867e057476680169ef7058400740978f121c842ba8749117220c46a7881d0f36025c05f481189d6301a042c08510220c1a34dc23d06bd1226244869a9b97162c6e5416982d214127bcc66715ad345e3948d1701ea035c3254a5794ae2d927bbc159030900de01b84629eeb0bfc7954f738eb2163c4ed4f71917220c4640464b8662192a72ec33f1cb93dbe2d18d209edb3cec4b84f6b8486006a7b4c75b1e3a1d642c7869f0ba51ade35b88e89ecf19dc65f4f6588a2) (ReplayFast.packedGroup 6 0x42c01f49199e4a0e1c606835b047608d419a8824905b20b446fc88310622992416c7e303921e2453288118a721784414882b144210bc407c539027611c428647e381ae067a3b9c01f17951d762138a5502dd1b8e3ad873518f5184e32d8c428b9f0bfc3404267803a099c268ce1b128d11ae179846a87db163c2684267806200744c483ed039214e43c4898311ae099c49585cd8aee172e6bc855f81ca1f4c21787e5144220ac0b8850d084e10846a78d43004a12a417f8da684cf1e241e18f8301ea0bfc39483e51902209c4158a9d179a1dac35f805f04e21a0413386530cb2262c1258a9713190fb6018801d13120fb44958f79170e262a1f6c01d06ab32a47c042378192377446d406991b60452018cde9003a2434018806794ba2422018c5cb123a0fb44838577038600c43c488c71226157c06b85cd07a60ef41aa8237121603d46428d17104e20a43948921153a1f943b586c302e21b040348067197d17362bb87891ef2247c32d8c431052343a2e5c53712390fb61ea83ec8abf00c448e8789118e244c3a1819f07aa0ef411b81eb120e03d46d88827105e070c3948755153a21fc563876b0bc21afc26a86e31d42135c3308cc512410fb67188c7d0b46318a1a5c22d0476225211bc3d3083e0bfc485419f865e0dec1ad403187be0f9448783370e6a0ef473a87590eb63c742af867f165500766f4801d122226cc4d88539006226e43c2817481531cfc0b0894f075100c66f4801d136626c448880eb01520074061801d00621d0c6f489b31362244429c80eb11be26b411b892f033e264c19283eb07da0d2c40d8b89197a1e6c3e585cb0ace17342ea8e4a8b9b24446d881b11c95172e07588110242017c09b42378a7203ac2bb8ac504471f4c3d1419f8e6a00741e18f73016900c66f4801d136624444d880eb006202a60cf85670aee24bc05a899318ea206c5c480a8833f14e40758a250fa602a6061821f042e26d44b28f7907ae1e8c4974031803a26c46f48911136614e407589a9135a02a45ba88131036207c54e8b8914be29f401885670baa15dc2e78135125e02d44c98729064a2d5c1ca87730cee065c06087e2806337a448889b301862dd440d8a5f0a7203ac28386f70dfe29f45c48813103e221c5a6805f125e06e409b8031025e0e544c940a9803a37a448889b313622dd4409881b103e2a7405480c39c36252a054cb890a7203ac46f89a9197a02a42b385770ae624bc05a89930e520c945ab876d0ed60b847b340b58e6a2cd2054c0eb0a722e2465e8a5f14fa237c4d685071e2a1bfc37b876d0ed616c46fc892f0062264c1ca8b5702a60b843ee87a480630f0c7bc8c00803b37a405a801d123627c447789c113b227dc3c481c9033e0f7c1f283e907ce03d419b80a9041600c44aa837f04ae0db408e823712de0894109822313e62b2429a80c31176384c3ca881b01b63942061c0f5066e030a11bc33706fe0db408e8b0d00a208dc49c80e317aa19240984237866e313c1df8c591dfe1fc2018c20b07ca03d41ef89f704be3d340188217127227cc4b78667077e1ab450786290e0602fc02582028153246c4f8834113ee067c1f280f5066e0f9c1f483df0f1227644e088ef015225541bf825706da172c50c882b1166389c5ea8ebb16ca0be449c86890ace15e42b582bf12de17341df82370192046215fce29057d17364ec88ef12de02141df809b1b3e05641b445cb87ca0f7c48d89d9138223bc70b88bb0187026c62d836881530fa44fb872103921e244ec89c111de3d34018806f1026206c50c8a9d171220ac459811b1d762d947a388bb0ad619cc33887cb0ed2172c05481350242030c19488a08153039c06d893309da2282037c72103921e2470b834f0f6222ec0738d43060a01644138829105a2de454e8a4d16ca26842bc8e290ce201bc3b485cd0151067e390878913b227044778a6516b2209c41485af153a2854526876b1d762d9433884ab109e212470b86130426088c0cf879c8c27025c4248897042a089c114819f9266036c6794097843e085c44b401d816a025c075801d13ba271447989ff0f0e067c1ef83e507d20f9c07a83370eba082c407895706fe0db408e891912e20894109822313f62b2429a8c050afa29fc3e98135038a184c7094a7f949a38a415e4919866e0dfc1b6811d01d62c3402889191276333c2bf813114af3c643e94919866e0efc6278c591dfe35a2407c20b0f0e23d447989c513ba087c10b89fb12e2199c35686290e0602fc7af475d87ca03d419b83df0f0e03ac5ba881b14322e244158613038a350c58a895701420dfc68f81308c271e1c50c88b316ca15b475d84ab10262a741f383e90e4223cc4ee879f1a8a21d4338827d8b661da20cfc7210f0e23d447989c513ba03ac22e875d12ae19b44078c7516ea326407a820b0dfa067c4b8831504fa27f441b8421083e07140db80850d8622fc4608a4d0f7a3aec71e86890c2602fc68a89fa906f1c843c3882710522a745268f190ed63aec2b6857d0d82225c11382bc833f03ac407837f19320c9c5ba87210f0e23cc4e289dd044a3b0c11189fb159214d4602856d0afa212471488ad11722a7441887ab186e1dac210841f033e0b740e28e12901f1c843c3881314322a7441588b30ed6108420f8ebb16ca0b740e281b7095619c42b68d448ebb)) (q (ReplayFast.packedGroup 6 0x3d41988ba706ba33ec2f080d715f6205441487d309d6389c5d880a7025d05562ba806104161e246f488c712262d9445688b3116e2a7442e887f0a6e3a846b680d714fa055407a83e5182e1e242ba8b65115a2a7439083e50ed616bc29b88b710fe3a84459885d103e2ba428686ff089a2d5c66282e10cee1b120aac7890aea2d9445b887f1de222cc42e88b90fd620c448b88c704160e44198835d06b2035c1dc83bb15d2242c48384eb0386273c0aa81710fc20aa43dd83e7084501863b0841309f60074018826706f61d8420984fb00620074133832f0ec2104c27d803100c209ac4ae8de90f12248c29c81c904aa03d439483e514ca209c415882f153a10bc43f82c31a12095c2b987890ed61afc3b68539039227a44e888ff0a5228243608cc50f32016c3e6847684af0f94394878914ca209c54e876b0d7e072429c882f10fe1db44e888ff0bc23a8426b8cc50a52282212ac761082613ec018806104d625746f4801d04ce248c12b8941087215dc12a42578776366212ac0610ec2104c27d803104d6257400e82671bd21e244918539039224041ef825706da0dac12a811d05ae07ac4a080e517621f4c21787e5105621ec0b884270bc2316c094806505f2135404c88e711390b76415842f179a20b2145c3d106b20d6c6468039045e2272135c761082613ec01880611bd2248c00e826704d603d414689410516240402f834b12ee0f4416e8c8d06662c8444e434b8a7207243c48c8105fe20ac2178bcd1b190b761e8835906b6323401c822f1ddd09ae3b0841309f600c400e826700c237a44918789051614e40e4833105ba15dc4a083bb05ae32341ac835b0072035c44e89bf12ee0bfc562811d04d50b763b0841309f60074018826700c237a4491828b11be1d8420984fb003a00c4133833100c237a44918789051614e40e485e105ba25dc21c82ff1282371c1dd8a67101d0b76198853903960ee4502835b0c26035c3e98b9c85170f7c1f289a506620dac16b89410aee0a2a16bc331077633741ac428b87ca269419883df06d6092c1b6811d0a72072402f8139179e1f4c17f861312ee072c5024283865e3a2c1ae824304663bbc09488db09ee1f3c54d41cb877208fc1ac412f80863792030c5750e421d8420984fb003a00c413387891bd204bc1ef83e501ea0cc40e58b35070e3a2c1b6836b04ae09546008749120e22e40e18c5b025220c404c834b112a109c03082f90505072e3b0841309f604bc2ba8721003a00c41338789039214e41bd8ba70bc20a2c05381ca851735dc3c485390aea07242f08cfb07d20f9c39082d70e9222e445987ab101a21746838d391e2a22ec3d287cb02422ec409c80e51bce135c3e387730d1e0a2c15942d787ca03d419883df05ae0b744a28c5b1d160db412b825502520da4412823b00c219b47a242dd86620ee46d6835906b600e4117836d025220fa16bc53903920f9407a833107be15d4390878906da047402f81391aca1f4a0e5c749149e389a097c5750e421d8420984fb003a00c413387891bd204bc4638b35122e0e1c3a488ad117222cc45b85d1153a20c442e887f182e1dac0e5841f1de616b435f82dd065e14a403189211d461b041a58f4105ad0c1e0748306901f20ac2178829144207244074b35803a00c413387891bd2248c4848575166a0f7c1f280f5065e0dec54d836b16ca22e409488311802241c0e1842705fe242c1dc819f1b522c02600c3bb033e2c040fd8d0c966b00c400e82671bd2248c3c485751f16241c600837b1f16241c3c48b349803248c1e88b651ee2242a59ac32f06b2067c686822f0466242c7ba891e84cf37a459a8e1b04cd2e9e2ba87210f12359443c4267921a263c29c81c90aea1e244a3898311ae2d9445c88b310621eac42e811b1e2a099a59acde9131e2b8e3908a5312192b1e333898a8e8b13dc094852c8b57042c44e42f588a2336c3a2426787d222ec3e585aa825f1c8452940319bd200c4133812f158e24c417a4ac994ba255a17aca5d05e924c61ef83e501ea0cbc39a83bd12610cb662a84bd18920bcc52c42f592ae03940de816705ea0bfc20e882b085e2e7217ac37b065e25c41e98b07146a067c01c811501922a6c1b782f506592b1e097826712760f545638f25070e39cc6474ac7825e099c0188f0d12ae0bfc49d83d506f6067c5808d3b046627ec52187190ca6198429a89fd0bee017c2288cd8958b3b1c2124377865e0ddc5718d3b06b515be2b78ae6825f099c018812f077a03d453fca7f051b15dc07283e505192a5e52e892694ff072429c8789077a03d41f2842110562f342178a5d1a060f5449382ff105b017c6c647cf81aa0bd475244398aee0394146c78905190cb6642825c825f00c4133882d14fe1e2409780e50aee0a364088d0e825f072429c8789152e03d43948421104e20a4415882f103e2a74510842f10fe1dbc1618d09065e0dec0cf8b0101ae04d408e812f06de0e541cb81fb0dfe0cb414684390f9e141a54bc735033e035c52e8a8503921cd43c482ff084a2e9c408c82f10fe07243c48810950b3da4493482d84ce20b453fc3df07ca03d439a8331126339d41d38411833e032c1bd8b01082200e40fe8d00887324c407e810b087129564938945011a03f4085883e905b00c4133882d1353159c3ad894f8e661cc4658875e807f) (ReplayFast.packedGroup 6 0x1bf445988890c35038639087871242312c48f85f708a2186c4478889103a22cc1a3834f16ca1bfc28089171226231c625891f0cb6114458f8e03114603cc07086910d1617ec424861b12663b52076c0ed0ab2251a076c52901d905061ef83e501ea0efc77f855e81db00c45d1806309f216ac2ac8787131626341a5896102ae24ac4c188d712fe00c42a180ed01ea06043fd40ed8f0e14ec22888a300be0d2c32b80ed153a30dc2d681410cae17dc14780e91a961f4c09b40ed80be1e1c4138839115a350c67f8d4f08fa2d9472080ec851f1e1c45187210062172440f8a9d186e1dac36185ad0d8214ac2738d87114203741958791000e21b440285b3051e066c1cb418196d623641df808d0abe0d9c20184050a5e277c4f7809909ee111c2718073016e00bc45483a10301117622e882a8b57018c3c3803107be0f9407a8559131a235c4c1898b069625842a18b6b0abe0af4495455f91b2313c1df8ca709ba166403d85eb0be616f44ef8295166d0af629d8787057915662688030884706f40728423150114a63308ba1006113e601884d117322432268c37b0ff511de0db8d3486d3250407e836888bb10bc5e68cd2857b06f42bf85ca84fb251452a8bf082a3017c13740c59c921f7c6964053818a014c7a78c9916ea0c9c10e88370842353c6a18e56818b1c8401885c907ce0fa40a8857d0ada031418288bb1bfe1e7c36085fd10ea11dc075872104f903160a8856d0afa0fa41f38721018a0af40e288bb1bfe1e7c2fe887508ba11de10e820f1dd624cc70984eb1be1117607587210062172413ec34f10262a7413e445799a22e5a15ec1510ada0fa40758721006217242138b15104e20a410e8a9d142a1da464c893310de16ca062c1510afa1b043b380c482a303ac39087491e3222e4414881d1a8632646898b74818b0fa41f383e501d63d7439082bd038a37fc3d2856d09d21f743a488ad1172156440e8151018a326215ec427162a20a410e82bc88733df439e80168847192409a4157837a115a093c5f71b250356093815701a90d4e2cb8756851b1c8414641698c2e382c37e86fb02d20e521a5caff0d2622cc44487be85532bfc349821b1da10a362bf8d61150108ee2b68748845b25241dd892682ab243c1dc890a80c3018411a822d04762092030c945047a08bc41f403180c200c44ab8761082613ec00e8a5d131100c603084130ec237a448e84fb003a26240aa803104ae25c417f828d13fe0f5449d8ccf083a20ac2178d78851b1d8420984fb003a01844c48de9123a0554018825712e20bfc3a1878708ba107c7958167077620a44fd8a4d1cfa1a2433382551a7635b41a9868904aa34ec3b08413050509ae0e287a484af0f4c1e8845d13fd00c60308761082613ec00e8989006208661058b0080631d8420984fb003a01844c481551bd2247401889ff0f0e1c8422e816704ae01843b0841309f600c44ff8de9123a055422e8167003a262410c806112e21d8420984fb003a26241178b0084af0bfc6408f2b105227ec52687470d12199c10c825584662d1210ccd3b033d08360ae8d9f1d3e035403d870509f23df20aac4130ec237a4030891d09f600744c483e5133e08341de83b9077627fc4b8893b199e1e1c3908154841b1d8420984fb003a01844c483e5133e0cc41ef806682ab0bfc2bf8aa080cf0dec5808a9b033e0dac01c80c903f6006a030c4130ec213ec00e806709a2104c3b08de909f60074030806702aa263c12a890d0a7207244c1897f11ae1e24135892b051a3e0c1e18219041a299407a8827105620bc394881f153a10bc43f876b05863424725853901ba379c3c987c9072e0b8412b428d80ce1d8420984fb003a05544c78de9121a018412a826b06aa24aa135c78902ce03942bb88111f19095648684d107ca25ec1f483e70a7207244c188d70f1209541e183c11256258407285770abe0bfc3ae8cbd026a0306060812e84ab095410d8f79131509561f2897b0e6a2b744b0406786f6018410582a904aa0d641b083350666019c0858a5d107d019e6f4826b01ea0aa4033828d152d0956030820b02aa095413580f5055237a40338a7f051a25744a08e891ada035c1b48a6515ee20ac08e842f17610aa6135834b05510da62d58940869709540aa806104161e242098de909f62c046b680d714ca20442b38db102fa07aa154cde902aa248c030820b065e2c1c485821b04ef2a8c48f426b84aa0554030820b1bd20cc4132835912460eec21c894084ab05540308de904a9099e43f8cfa84cb0cc47a4425587ca0f7c3c480f506f60cc4105835d06b2035c1de83b90776248c4bb8ccf12822a6c2bb811d17621f4c21787e5105605c4154842682ab055420987611bd213ec00e890d0e42294c0aa8761082613ec00e83e907ce09944c18de9121a01841bf8255128d099613284130ec237a427d801d02aa2b8a132c761082613ec00e815507ca25ec19b83df06d601846f4890d04ca251c12c898d049614e40e4820b0f12099c4c585f70aea1c845b288af115a1d9c32a889084cf0cdc0e487890cd623642ba8b651172316c3d5830f04ed09961f483e71306095212bcf070f49095629c81c90aea1e245b288b9116620c43d5885d1a86389c78a8265025e04e20aac37b0e420184105815514a614e40e485750e421e241f283e707d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f41178a9b025221922b7c56f0e22134464b898c8adf00c4268898688af05ac0de8b011ada0ee406b80f508ae04ea232c6011e050bb601b8463096e0b32172c30508c907063908787012a38ec45c88c51d761d245a9876b095619c442480cf143220ac640889680bb196c1f383e90f0e38ec2b88581117239046a48b53158201740e08bd8856b13746b142538e5219da0cbc21f0e421e1c04a8e3b1172231475d8b530ed61a4472082e482d737a40cb816b12121fdc710416b921a1fdc129892315622afc15a80950062246c3b0892102d6162c031870082d7247c32b8095006205ac48d42b58e2a194c55880950062246c2c98b4302d7247c12f8c4b0fa2245c48988c70bee2bc438287570d123284797888f121e20c440e880d12a60f041a789071216033c17f8cbb056a22ec0b5841c84a71fdc486871b05da2b2c4638913122e094c48e8f53120e1c843c3874304be0254018891b0ec2247c625865b1d62242c2b785670b3e16343438b2b064a1f3a2b7c4ef0c9e247c5788e2b0dbe23b42fa87ef1b3a118c387808d091e12443a042ed812a00c448d825305da1d8403184ef15162a44665856106c61c3c2ad86030add1c062778cca85db248448f85f70cae097c625876100c6203a129cab1012a00c448d88050e421e1c12f89171226231c48f8c4b157e196c7588921121617dc57884e70e0a13cc362890f0c32241c1df808d04a622543f7800913be0bb230cc65b0e421e1c04a8e3b111e22e438086191d822d4c72086911a3920163908787122e244c46385670b2a1d247a889068e3724343fb825f012a00c448d87610e36194c4028c0f1242018c333891f189617dc407c4ef1516332c2ad8af0900b243404a80310f6e246a3fbc90d012a00c42a0891a8fdf03fc0868894832f0dec0cb47df8d5e31f23e8c75b0ebe1c1463e84b70a2d0836106859f0b1a10e23e7c605121d187e17f861e832f37a41a081971496246a3e6c4ab1af51f2632b85f70c361f543a441278cae049a0cbc0310e22065c4868df51319065e01887611d022f8473240c1832e03023e3c761082624c23c1c00f003234023b9c1291cb91dc603083608ecf0f0c1e08928857f0bec15f475d8f0a3bda37dc78b1c290bb604682ec8d8b02547b1427b8caa09ea360c72f18551a561be884483970cc40e542c78a820b1a014c43b00510bb61df82ec88230cbc208467b8de23cfa33bc0951e79124e24989f682af1e1c0ab45fb888217ea324c78b18ed187e3c38f2a8ba3023476f45cb8652356a2dbc78b1a1d16ce4a98f8680cf0cbc033433b8f0a2f5206ac33b01a916be19b8b4688730efc21c45ab8f0e2bfa2b7c04b1c21157e2c98dca888b13ec222438387920e0a099c735026515663588ee48a531aa474744b98a862b6a01bc4b9006d13e61de8f58899f0ca41a44489809604ac04c44658382109a1cbc1bd01ca04d2176cf771e6909ae37b856e848f19ec3054169864a03d20a7c8d913be16f42db8099194e138c2cc85f2806b19b45218e05131900c6018803501c319b45d04053836e09aa01ac031174600d4018805312b203842ac894701d6053c40d881914be28a429d8451048e143427385670a862e8456d86530a5e382c5db811d0d12188c6d7875f07ae249a0a7cc7516ea03d40a7862281c300d4070414f8e6a0f0447484f90d4e1d6c2c485d2806b00c4029814f072e03ac29d89c700be2e8c0b480f5064a2e940de893d0b3632441cb803100a6053c075805f0a76271c27d8ba302d203d41928ba5036204b43a181bd127a166c01a8623099e0bb20b4c7350696119449e83c10c4638720a7c03117460e5c018805309a2262c018850101ea0f94394898311ae25fc3a181691ede2584495814f15ba13e4690416987ca1ca4228865b00be14ec01885c905fe086c34087f70ff21ffc5e68a2115ca1f044158ced0c3e11f420e8cef1bce1a540e2885309b5053e228865b00be14ec209816701ca35e41ec87d10fa61f5c152881f14422b943dc8509029e05a423e86ff091219d41c9450188a2196c29d8735069624ac0728d790fa62884572850d1622382a27cc597171d13de6bc8457970a1fba1cbc031173200c427c8ba30062014c27d891f1896196c2288397103228a430d85f708ad0e5e1a78b611ca60e5c07a44658eb21d6c78e869f0b1228aa22bcc9712410e5e483834b8b3602d2195c20b042e29a44bb42ed80be2dd45a688190836320a029c03100a607462e4878281db17241bd8c1d0e31014e0768053065600c45d181d085cf124417641d18f0e14ec602856d0afa03ac4a8894d119e1c8401885c912b211446d587d3117e0744318834b0ee228644598e410f320b9c4388b2e86971e1c431885d103a22cc64c8b7516ba2bfc72083270652089c11441d192b211446d588bf10521e1c29d8c050ace308c4938951119e1c8401884fb12b6018c1a586c3128a150c5b581d10842107c0db81c5010907461ef83e501ea0efc62785d30d66137403d84c10be611940e88009007a27bc5c6432b80a603860188b991211014e07680e10a52014a147c05f0a7603ac5ba8b4d1036206450c841517122f8c415845680a70d0414789c700622e8c4f08052851f017c4e6865910b5014e0758787140623dc02940e181da00c45d086530cc2199c0188b9901c1060639086870e92) (ReplayFast.packedGroup 6 0x10ec22085710301084632d805f0f0e095c10f8053037a038c1a7881b16fe2e2434581310086115a029c65b0f0e1c84758821f029e0844465893f0bee014c2b8c56715e115be35986ea8aa733dc40942678e421e1c67c89dd11860724133455192ae27f41bf8bde8a9f151c70d88d1128a22c40cb8595080a100c4ef89c301310d2610a8227044a1e1c0de80e3084220a4114ca15149a0d2475d8e4116a60ca4114454d9c4a253224dc14f1c36256a1d1ce25119d0b465ec827108ee1fe450a8e16832f08240cb424981fe043400d4187866e196c3c387211d62087c12f834111e6271447a89711276001c62783bf011a159c77f8d6900f61acc05fc0bf049200f424d84c10e0a138444f40bf8d6601ec1df80bf05a60b441d182f9030e06c45ec449b849200f462f44578f0e3c8471d830511722d4c6ff443d837a038c58984208423165455a8af111da03fc2fb8857011a25d201ac045006a08444c742ed8a7a017c21788211cc63b3c23c42118ec20744108429385fe2f6201ac0350526262a16ac53d01b307243c380d8832f023407c41418bbe373c23d40f98b2a2ad4023c51711da03fc2214035808e01143b0854101f200d4108898d1132251a01ac14f006a256a07cc7610c62018c15a80f901c2251a07cc0630ec2050206ccb59183e29da023c65b02d6017c06c87210f0e01143b08541008e0a4c495898d01f2086c4b0811f056a2624233853d05aa2994414882b149a20840cb8746823f13bc3278595156a1b7c47680ff0886118c6ce808d0c0d03e6495898312fe235c32d816b00be1c843c384fb0ec2053c15a898908ce14f40e4858117b2258417e830505aa299453b88291056293421788210eba3a747318479023e1f1422a80f885ab053c3b083df07ca03d4302808d1d260b1a149c28d0089011e2a084ef00be059c14688d712fe260c4c6814f131214f47a18c1f008d0a361bd8a4a8423150415a8eaf00c5053e2a38abe82830dec3db82b481b305ac022814104220884105863100c61e1c39081270ec2017c2a084ef15222a3415a87190c9e0474094812b06f6235c4bf898312c227bc06c892b0b2a1b7c476887308c60bb42488293029d036627785410e421e1c096816701b222e4146874881b306f441887ab01b23bd2023c1bd0e421e1c53b8bc502720c143e98a4d008e1d1a0a0c63100c61d840a082b58a8213bc5468ea919950a06197837b17cd050631880630e221e1c32b8721024e17dc2a3871906f6258402f8a91151a04741b181290b5a0a04495859502821b7c61b844b152a22fa140c4ef0f0e04b40b381bd05020a362b38e2b11da044a140c7210f922d9422588b90a361eac6ef40479c822d4c3488dfe808b011c04a803113ee011404a803112aa1d8420980e10039065e30a8478808b025401889f3043e196c0b5805f13822764477828113ea1984003804500ba065a022c78704ae087c3908eb112de27044ec80950ec2104c00e85c902d601143378605109603d42a983e518c1011604a8761082600742e489d913821e1c10f865b04ae09643908eb112de01147018eb90d121a2c425854d0a9e1fc415a8768808b24e42b389c113b223bc2e4844b08aa0114146854d0fe10a3642585830bf20aa4433404589ba1acc69940078cb6087c3c3868703022d94193832908aa22e4003883110021fcc6a780448503025401889f30f0e095c3b08413003a087c32d805f0e4227044ec88ef0b9218c42fb8063051a1a2c0298567087a14d4140825905a90a0610f8787138227644778f4b0c320a0402e88c5023a19ea21ec095006223bc4ec89c113e6014c2b3828d0d1617dc3c382570ec2104c00e821f0cb6017c39085c91c3a09642a182d59096153c16a8e17055220645148ec085ab276447780950ec2104c00e8307036211dc2f985ed05aa138c2de8ad0860f2f6478b8b548553025470b89331be1014e32d821f0e421e1c343818116ca0c9c1948455115a22e43c88795153a20c43618d4300a637ea146cebb0faa3282140c05f043e06f407186190dfe2ff212cc6ff198e1a1c34585511095095e32d844f0d22380a023c16b0ade011c4c3898f13121d940184047808e15bc0b582570e22096470289f484b31c4412c8e051411096638887651cfd095e023856f02d600c44fb89f313e214f40e487870cda05ac018838704ae25bc11a8b0d1b2e014422b893884af0e1c197878700621a4c2d588ad117222cc51f88310f560a044448421049609641ef89f5153617dc32a863d023a185c2368138808f15bc0b586010dde1bc4023898711ae25fc4c1898b131e251c4c4878700be14ec228865b0aea07240ec8d6b10c6217c42e84d70f5628a443d8e63060e126c30b8d0901ba37b2023c6ed02d6011c4fb89f312aa15c44f840478e22011c7408a08808f05ac3c386f1008e25644ab853b08a215d47464047808e1d944fd404785520a941bd87870e221bc437786ed00be14ec228865b051a19dc431885f10ba335c3dc8a2911660bf418284790936185c21e84c708d2011c105868b106a0fa458089a104ad19de37885090a0a035c2ba8d41033d0aa63c386ed08a2196c154897112ce234c4b580568c0305ac2b78031130e27dc4f9895513e21c842b8c5810ae225ba2c0c6931abd15c60b5853d12aa27dc3c3805f1b2e24e47c5845707be)) (q (ReplayFast.packedGroup 6 0x55c0e48181928e262c32d805f00b9055e4a3898b1312196c02f805d069606f449540f98ad6036634b868f109d017610d829280a71e8442884da800f001c706805d00a6001c0b5895d01b203d439483e500be27fc29e878903921d84209842114ee209c415811d153a10bc73180d7017e263c04a801d0eda150428f40d992ba27fc19b80d90cbe17fc07c89f709de1c3c39e873f0a52337a07cc5ff0cbe0cdc29e8789039223fc4f48031012a263c1bd8c7f09a60b5c2e6894081b31d845e8803113ee15040cb405d800e383407c805d000e05ac0c3819b01ea0f943c3876109de193c0d680630bfe3abc06c81cb012a06040e08a6516b213240ab41c1864a1e1c4ab8d0b0381072e29e898881b313bc1f2878701b2025419282670302055c532841f12ae0bfc0e041578f0e060419280950e42209c67b8156838324ec4b88a69041608c43438567008d03661f287210f0e251c4c4805f0392299406c8a77104e1bcc31a881f1f160e542b58dda835b13bc3278a91151a332c094855b0ac21b7c47684431b3a2ae20cdc761066e13bc0cb865f0bfe3abc387873d0e7e116458c851b0c561aac35680390489065e277864f066e018c0d68a91151a332c064855b0e7e1b7c476870f0c06110a0c3c54100b906060de80e3196d055e19283e5012a1c843c388271052207c54e8a15149a0e5461b8a5b1d762bf40cd855501b61f3208fc4ef16d626046c040f980ba2acc00340c58b5a2a3202ec7610826014c02e806f812a007202ec0071c1a014c3c3800702d61d84209805d01ea0f94037898713e225540e48421105610bc73180d7017f0dec141406f80621c4439087610826055c529898913fa0cbc1bd86670bfe3abc14184d304b634ea02ec05d00de261c4f8895500be14f40e483310f0e299453b882b023a10bc73180d71f1624e41dd8e5d06be08cc121886480df1c840ab8a53131224ec1bd83bb191a2c0456f8f6a80bb1e1c1ef805d130e27c44aa805f06f62a6c0e4853d039604744b782ff178901761ef80310eca23cc4ee898912ae0af403383bb1275014e5d18006808b385c77580db18cd00d60468d570589001e0228007006a016c4ae4035806a001c502816b008a087c02f81d113fe07243c4853d15a6387407a85411282281432d821f04be24041a0805307be10142018a4101320be417f8977011a0efc039805d008e13cc278889d0ab20434509818880bb25041df84fb088a125414c88a8808f011c28c4053940a196c10f8341066e250412f890109f62f6417f8977011a0efc6278eff092a03142ac807b017d001e022800700a6256402dc37f1c59014e01a804502d6150400389e1139223dc2778787012a1d8402f805313f63d6c7a9821107be0f941f483e701ea0cdc02d806f1882313c04683bf058e3bfc2cf8a2a80b714f40e4805f103628645c4882b1cc604e46a180db025d014e01a80450a82001c4f089c911ee13bc327878700a6070449e859501f22ad436f88ed01ae118c7a78973011a03d465b805583623562029c16b0a8227844e488f709de193c3908787012a0d0409683df07ca03d40298c41032e24f471d88b9118a3aec3a48b530956159c71588ed022602e43a28eeb0b5a31a44244053829e0f9c1ef805f13c2272447b854109de193c3c38a0300c619645488a8d05a204742d682ff082a0c1c4b98e17032e206c49e8b8901c604c2003c0450a8213bc39080350f0e05ac3b0800700b6014c15a806311322544467894d12ae2994108882900aa28545268f571c31014e0228035000e13bc2a08053008a00d402d800709de15043908787012a05ac3b0805d0eda16b454680631132233c4a68623023e249c3b7834880bb0894390878702d6231445f8831103a29342108e19037a0c942a780f480b7001c0b5854109de1e1c3b083df07ca0fa41f380f5066e016c15a80630c6222642a881c90a7a017449381810c46313c04683bf058e3bfc2cf85d283031e1c2a084ef039214f402e8927129a233c4a887210ec21bec41488791c4e06044a28085011a3a842b382c6830316ac18188b91df21e6a02ec0e30af6369419d405b866e0f7c2a087210f0e02542a6805b098e33e44a888c106fe22643de836b1dae279202dc54109de014c112854f0936038c0de854109de014c11283e707d21e1c318806307462a4408e805d10521f4c213813100b6021202ec215044e08943c3822880a71e1c24d85f70caa2bc42b3818116ca112c7aa88b8800f1d8402e8053056a018c318816b0f0e087c21e861f0a8213bc390809500be196c21d821111e624ec0c380070cc203d42b38b611c56204c1248a9d18663532108c09505a9061e4b8893b0c0a0234124887c80a705ac3c3821f087a13bc2a08721012a196c0298cf9126a3ae42ca844b0dbd014e0b58787043e196c21d82570b9210f4390809509f6014c12c80f5064a094c3438cc70bf2183c4258eb91f2901762a084ef0c9e05ac3b083e501ea084415a846700c618c404a805d13ba14f4133405d8f0e1504277821f0cb610ec02f83e707d20f7c0c38e1d0a7a23cc02e8006830f1e1c2a084ef043e196c21d805f0e423ac43b0818703920bb45ec88b3060a1d243ae856711a6232c04682c684230f9407a816b07be087c3908787012a3ac432d843b042233e44b588c5032e207435e89348877) (ReplayFast.packedGroup 6 0xac2138829149a00fc19883df000e104c0bc802d85da00b20bcc71f0e761d1c500869301d32e8c503407f8a7215d4704827d0342388a016c3a9074e104459c8066805700fc17f82db06060be41528391000e00ac016853902f208ec71487fd0e921d3415f86f50d2e0aac03f819d034235dc1d18877110621e406e80e9147e1eac5108c29027234e406c88330fea226c363847308da18e4153825103f105e629c88b9116e1eac43f8d071c9e3822016c22d06620e441ef84fb025a0d2c1838bc900ce0ea41d383ef07ce06340ce80d702f2032c1f2800d00260a6c14e8115013205840bb81730032137c05b805102621f4c5108a4d0e921d3437b8689014a142a015c22d05b60a94198839107be13ec09685670aea15b42be834b060e2f241a483a9074e0fbc0c6819d07ce032c1f48067005614d43be8b7305e600340098099022a07744e1402b80ce38a419883a90196035c1d3828505f20a9427d812d026a1f4c4038a2100561a2415582ad0efa2dcc1798685001a004c0f88099022a3bfc0bb81730032137c26080b708960144284802d09d62872015ce2901ae1d1c37b85090432009401582b28433213c3d9806b04320aca1f4c2a517920f9c06b88b90f5614ec09a43e7866208b41a583a707ce07f41af43e7866208b41a583e5074d0afe11d82bf0d2e1d32116c39114ba08b21f2cb730ef90d2e39d8bc8857f0bfc1a582bf14ba233a1a5ca5d12990d264e28b3913a90bb61dd894301432ce449d403f87be00fc176882901420b6c21342ed81ca001c57d82ec814300fc29d80a085db15fc3f28a4d02de2a040a4871f168225e40abcb3912e102862bf80e50142109c4148a21149a2b9c54040a180c2010c2bf80e502ae22e445987ab0fd6217409d81710a1a028400f84a91b4d055e03080430afe0394540874d15ce218c3d587eb027605c4050801f095a369a030c4230dee37ca01fc3df000e00fc16d8427105610bc1f280610692035c5ce403f87be0d2c01f81a107460d24003815705da2c041ab822f0ff634ea1d1cafb10f2382201fc00707be0f94030834b072200fc29c830707de350c02c882b085e04c408e8a9a807f001c1ef83e500c20d2c0ab83910746067c1f788d31196023407e803e87cb055c6dd83871e4a35bc7398928874734445c28d4283f308ec5a581f914390d2e06b834982ae067a183c90305ae23ca13eca4d047628843a4874d185234e439184a70f3101860ab892712be0784030827c85db25e44b882d78e762ce211dc72504750b562fd861a85a31ccc00b42c78e7a3b3215ec0a101090a0e74f807b0871099e673862884b30c946f88a5a84271e544998213068d094e3988a2a846f1f7c3af421181e20d3a0e0c011001222520cdc37b002a08da0c3c21f069d06064ba808d0872215a0b5c5ad18b9055e1dd83b9125100de02f81ac800f386c0034031870e0f547398c8d1e4a2192003c037000e00c408fc2b912a900c60188187012a251a003c037057200dc08f800702d6104c0ab819b01ea2e8c558853504221ca402f80310de602544c481c90f12299453b84f7104e20bc40f887f072a34246ed41579bb200de003816b0ec2104c0ab80370382251c04a8181003907060ab8187051a25520c3c0310e223a044ad4037825a104c2a184d1128e0254018803712a9055e3b0818702ae06062a08abf00c60ad20abc1c1030e001c0b5841303ee07243c4815701ea0604108c987012a09620c0c4f7114a06020abc1f70f12055a0fbc9fb13e2271c4c441cb970e24aa0e0c28d030e047c003816b042203d40e0878913e200c438881f68383017c0e589f313e2196c0e48253035a25bc0e08add0aba1cc43f885a31272343c415842f0fc6398a129c3d300ba25ba0e5c05f006214ec27b871103ee07241bd8e811406308449f81cb07aa28d46ae819e84231cd41de8add04a600c429d871104221e240fb425380be27cc4f8896f039206b2108c05f0e6a0ef456e871103ee0724521865303970dec74081cb042107de74089fc830f001c0b5812d0826150c5d08abf0ca61344141803103ee00de0c3803683ef05ac08f800700be099c07a872913e6261c47789d913ea087c12283250bee3cbc12988131032207c5f18a2916ae0e54136861b0cea031c2ab81f71c690a0e04a87111f09099e02f87430e6a0d2c1338095006227cc49c81bd035a25bc1e0849284cf262c2808986806f13bc5538e4d0b2622ac476851709222cfc25b8037095e1d7c0be8113161e0f6400a8e55011602c4759425b842e2fd20c0c181045109663b0801d130d092610f865b19ca091610f8b6084533dbc495421188ba10920e5c2ff12e907061e98c8a835b0bfc6ea8680832f038c5fa41878e6a04b42a385930696286c61884f309e21abc34f849d17a6003c00c878c823f05ac00383e501ea061c3b087c7033613bc2a08735066e2a642ff8063032e164c08f419b8e6a066c04a87111ae626320cdc0310ec2104c4c38ba30039061e70d87c70ec206b43c48763082e061c018898713e625544f8821f0cb6017c1a58271033624e20d6c7c70ec2055c0c3c7350a8213bc6188715066e0ad454c864100c5055e39a87610826055c04a801d00620d2c5d089f312aa24e4329805f037a017479c896e82af1cd40ab81868337038c6f787f8830f258427c8adc82af))) (q (q (ReplayFast.packedGroup 6 0x370c01f825d12d200544114157800e0f7c03a827900c2067459c833703e20f047d081568343089410b89fb1c1a255a0cec1c91672333c0ce83c31e3e1d646228d6882c72c2435a8b1880eb0684015870507be058c0e4807482c7058c4ff40758056018407581a100ea08ec63a41a180560f7c11681c9034108b6116802b00c203ac1918c990477206c5c48e1b173a2572116c02b00c20f7c27d81a103921dfc3be867d1c361b34368852712ba0dcc57a8b4d04ba180c19542198d5e168c58241f18efa1d6c62b8f1d0eb219e4050417d877a30f2050c49d03e10186030817d01420f7c00382791672262446c8391082613343bf877d0b821b2c65384e10d5e022446c80811e3e2c144a385a312560f645c38ac7031902861ef80a083f313a428341f1802e1e0a050c00704f200b2030c02b131e018439b873907be13ec096832f014101860158061131d068659c89fe833b17041f6417d87be00ac0be802b00ea0f7c07a802d0efe1df470d898f1312170436686cb128e017c4c68ca70cb23c7c3578b09078613e449582ff110e2e1c3eb898b17c6199c698862e82fb2ce403ac72f0e762692015c00700ea00ac4c882bb01d32804053c543000e13ec5d18e2114e101d601580e900ea1c0c383873b0e721cdc05382bb01d6267c6b48a5b10362e2407584fb1c36255c05281f7173a1aac20c862904160a3a053c02b00ea1cec38f80e91306235c4c4897b03921e2c29c857507c20f8c4578749117222cc45b88310f56217443f8f150bc214e43c581c9000e109c05387bb025e21c409c85b508e2228a03ac0e900560f7c0be807518ea20645f182bb11ea13ec3be86cd0d961dfc2668e1b13fa17044ab8d69014a06340ab82ff042e19645eb4075805603a40be82bb11ea0f7c27d877d0d9a1b2c3bf84cd13fa17046b48e1b12ae02940c68157042e2dd440c8a2900ea335429a8e0680eb05f407482bb07be00ac27d8e1b12ae23d4266877d0d961dfc2e08d69014a06340ab807508323e6a0c6c4e1063615ba052c66703ed01d6074817d05760f7c70d895711ea13343be86cb0efe17046b484e1013603d419b88f313ba03ac0038c050ace15fc49d8075014a20a43e9814907de0b6c21381b1031a25c404683bf0d6636cc0c584c10076006a0c6c217051d0296602856701d628545108a4d19321be437f87470a121a24052417d805603a44c485750a721e2c0e488d907be1dfc3be84cd0b5a17042e286cb194e05f439388ae82fb138401583df0efa1b344c6809b0d7e1dfc2d680e9131235dc43c8a4d11061eac4188877147e15d429c878b039200ac46b898311b2001c71388af0ffa1d3417c82db0dea1a241f780810dd606744a386530272098c31d41638b762e8449b87810c8a018a0a4c193122903a61ef8b390e0a12e449b4081861e01f633686ea8057001c01580810e3e05244d383e107c6001c2688a0103921e2c03e40bf8b761e0407486cd009602fa050c37b14ba0282074c4dd0b3203a20a4ca5d01021cdc39c870707be13ec096837b01430dac54d812914862b34293878105ee191c12e8489001a07ec00c84e10dba01245808d6d022a05f405040e98f0217bc36889de817f16ec3828f0e814301d405b40838efe1df42df84be810300ac00380f507c20f8c03080810f162ed45664081800e03d439384d11402072403ec5390aea1d2445788b3116e217443f8a010aea27b4481874308263a843cf88750b6a29f445180d708a202fc503406187be00b654d877f0a4e2b32015c3df000e00ac26489ed0e7600b403089dd039201f449a80e5074501f603089dd000e27b439d88eb090a120c23f8083010201f419883bb1b660e9c0508d37108e05e468040a1839214e467d8879149a15d447584c907461d3406b869306be27840fe82431a01018600382d713d900ae003802b0f1600b439d834b140214ec0748007005600b41ef816700c100b620b878b07be001c0168a0114ba14ec4af805f014203a64a180e50afe35e43e98a210a1a114407440a194ba257c482833107763bfc6d983a9074e0a140a4884102f202844bc414982b20a6c14e8207003202644ef870f0b3229142908bb88143042c03f835f140e082c34986810562201c3fc402d88321e2c19883df09f604b4016816307721dfc3be818d002a2dcc1d78149014203942bf816f0fce10bc59c8a5d173a255a0c6c33102e60ebc5b9800d03fa05de08a8d6c82e7158c561416386620ea41d3877f0efa158c0d582f30d0a058c00a829f0196034c5df835f0e1e1b3436a402d87be059c1dd802d06620eec1d381730efa0d7c0fe8b7282e70cc41dd83a902b20e9c77f812d021605dc0b9877f0efa0bcc3428b73167235a400982071e4a026438784e10a42012451c871482f3042c34d407f8216090c1af402d908e0cc459c893b11ea34ec6d9869b1a0100ae01581c9037a001c20983df005a0186198873b12860dec1b583bb191a2c041ad803903f62102016c33107be00b201fc685063900ae015857f01ca00fc1c8800702f214e457d83a300c220a40d08043084e0c0c03f82be82f300ac2bf80e502f2109c4148a21149a2a0429d8ae682f300fc181802b0afe0e441ef8007060e01fc15f819d0a76018203fc2db0afe039445c87eb02de06641f7402b8056109c4148a4d047620bc43f800700fe) (ReplayFast.packedGroup 6 0x1c26880a7132101964e180528093026450f8e66804b009401bc66102ae2afc04e86cd0e2e14941b28780804b159401b80e5037a00ac70d853b009201942bb80a5016e009420e8829105628942178d79128d00962bb80e5037a01d43f28a21144a05c428688d71306251c04f80250952114417f82fd00da262c4b087ad0d6e020a03ac7d3072e047443c889305f215dc031800701ca06f427d8d7912a2251c4ad8095029205dc4ac85f71776308403a41779b8a1aa437584d50962176413385ad1e6505264a8857701ca06f4329866712b217dc03a8bba816f15dc072898f12ba289411140a5857605f2032c4fb1312255c72c80a51af208ec3e940498aca14ec70d8413006e059c09681eb000e03940de802b09f62b34521832f06f603b43338e8b023a149c29183971aa61f4c21787e514422b94415841d05f205242bb8afb02e2368c03282791bc613343bd860b0db6003402480b6829314ec072895713f60bfc2288ced12e21434105857f160e27fa09aca9f084101d671e807510c503b61bd832f15360dbc206825d002a00340fd8176810703d40d987a080a728b4041403f8d5e0d4a01bc037007e03b4029893b199e00ac29c80eb000e09e470d892710d624a456e86b10ece1d5c496856718ea0c945128c0710261f4c37b84e9103e38bc4b64053807e001c13c816f01da00dc07a8c751036297c5c48813103e0c940758743005613ec096853b029233a421f8567180e2b9c27483951bb625b409a89dd1e7625c40db81c500a505be1e18407066e07c20a4c53b000e09e43ad80b507ae03d463a881b14be2e24409881f064a03ac01580071b8a386c72c81c912da29f46ed83950dee2e4c7b2886b137903b60768037007e13ec70d8927138e348c49e89e719ea199c1334053864a014c1c98395050e1eec3f088691f32129460340ed807e001c13c859b02922ce465a804f01d9014e395872d04d500de029816f131214e40e4892b007e00ac10c8e1b0452251c17f841d105e21fc0c385670b1e329c6a985ad0bb213545b68667006e262a0c3ce1b128e00ac58280371a4d05be029803f1256166c58288d904321a7c65385b90f2e1b4436c89df0bdd014e26880530056333c01f8a5d06f6290c4938aa3127a017c0d68d030d81048634f8cac80a700fc19783d5000e09e40b287591e3a163c34f80a0807f00fc0298941131e07444ff8e1b12ba0724075802b10d625dc48084fb00be2bd45a6816f1b79014e01f856502fa0aec49d817d057623d40758e1b12ae014c4148a1516ea31d40c3820b034203d44fd858512e1014e27d817d0576014c70d8957014a1c5438b81f71b060d9404e405382fa0aec70d895709f6029438a80530a6a27f427d817d0576029447989dd01d6025402f81f70cb208140db81c5083608ec3e987f9024208b409b826f04e207cc3198407043a03d45af872704b108ee50a8dab16ea112c10581a117d625c2116c7d30ff204dc1378271023a092c10581a106e625c43858a68840b017c47a80eb005621ac5a68ba512e205be10583250b0a03d2029c535057623cc4ee89c501d600ac6028d430842107c2b6857d036e0be417e84771582014c63387231026206c50c8a3f0f8222cc3a386890ce619c437286cd13fa025402f86590c7611f413084fd02dd05f6015898903921e2c52984210e3e1c9c41780f510fe101c5f28d76824319643fc883b04de093c090416f88a60aa20abc661075505263fd85430fd1048623c847b089a014a076c1dd1459027655f86610d9a19443268525192900fe015803f12820cbc1bd828b12ee027417f80ed13fe072429c82dd0839027601f8a5d12b900fe01f84d1013903a61bd832f1d161cec20383bb074e36cc580819f03fa042c680409d86f600ac38b8aa30cc22b343298535018203d43938a5313f627f402f809d1af9030639d84070059027617f8cd519ae223a01fc03f152d0186203836a807f00ac01f83bb01ea1c9c52984d1159100fe015819f09a2035c01f8afb03921e2c3d3403f86ee255a015c03f000e00ac50684fb00c2264404e80a39c361aa4538409d813a14e40e4800707be00fc0158a0d04f201844c880eb0eb21d5c2b38a250fa625b409d8149023a028c4d3833707860db44a1837f1af2257a051cf9702421f2c4378a2510f20f841928f6101450276003803f00c203a44c84061800e00fc0158a0d04f20f7c1978acd14860dec54d852306d61c3c321820500c218841234061807e001c0158a0d04f213ec1ef84d100c2269c52183e1140214e40e489ed0eb21d5c1ea85671286039403a886317762f0203ac0e50f5604ec07281bd0f561fac1cb816f02e202740604061866239d41de817d02c23c743ac867f1d7d00fe1ef8075007e072438e800704f21dfc59c85c1199e1b2c10c8d68807f018401f80f518ea206c43f8b89064a0f8c1f0800707be01d413c877f0b5a055c29c8dbd12da028c2b3875b160a0f7c38e86790d1203d419285c1195a08b4007801700322c0c70d8857169e20fa116c22d1961028e7cb85d9098a028c097422d8682104c0cec2a504320f620abc53b000e09e459c80f518ea206c5c480eb0276386c02f8956807f0f7c030807502ae14e400382790efe17142e0833703e20f041e1871d01d62c0c70d86d10d96028435787570ace28943e9896d023a)) (q (ReplayFast.packedGroup 6 0x26cc4d88537005e26d4333800d01ae26b47068a431546252c4be8381012a01bc4888119006e017c05c80c9019626dc14586590076204c40d8819147e2e2452f8be31c9632f409b81b9025e093c136826f041629b471e403b94b6264a017c02f13621144306801d1366003406b8de9122200ec5218a5d0ca619844a589b703362e1c2fb8115199208a4155861b137222346828a5f1d6e096201dcde9122226c44be89c7018500be00e89b301ae292470d8911129614f402f854109de2afc566806312fa14bc10f811d15120d3a00ecba3136a00745f0897d0a96292408b89b0803b134400e89b112222e8c4da897d138e038200ecba3136a00342a3814f09721edc4db85f70caa0dec70d897d1296087c2778a9115e204a42ca8112801b00744d9800d174626d2006c00d005e25f2006c341007626e4306801d136600cc01c800d01ae05144d88547021a04240a78911136e19545bb866d1296087c02f834f103620645c48be3145209b41388ca119aa092c17c868912ca0b4c16683db073a0e6c1cf829906e6182c08e8a93026201544534145803a26cc2a181179c420afa070c0e1129500ee00e89b3007600e406b8145005e25f45cc8e1b1222252c10f89c7069e26c440c8251029e28a43448ca1136d00be00e84d11365007601d8039005e26e40a2801d0222042c4d882ad125d00766f4802f137225f401c803b028a18342e480d7022e059c086801d00de276c2c78b33016a00dc1034117925e25f406b8911037e045a00ec10d003a1d640bf8756828b26d459d86670c5d00be06b802f13620444086810912fa24bc48881bf057226d408bce1b1296087c02f853d17e900be06b802f0556290c06b802f12ca25f408b8e0d136a08941a785751036297c5d641178b9213ec4be806f01ae00bc15589650aea00ec01c894b042e0acc4da84650c5e18ac5588aa30d121aac3818709028a3c040078117132605840e242b392960af44be42ab92ca15d43368667129626d41148693169101be03789ba805f00e401d82bb136a0aac4be802f05660afe4a582bd9bd2271c48842bb8cce2faa159c37f16190aae01d810b125e0aac4da82ad97c2244452e8b8712950aae3338d848553180c534429f8b1637da14ec69305e90a6e39c8b68851f070c2134207932626dc4da897d064a3a5440c8a29160a1a2465080c2838b0cdc4b4840718220ea410383bf03890a2e4b482ef1b8505d629c8174803b02540f7872f00390a1600389f9004a2492140c3eb07260b843b5427d8cc6237213cc75f0eb61ccc5fd426b8a821b7a131c69f1bf909663af875b0e66276a128c5470b26286c3828516848f38a44d0424381fe08320aec25f02ed02de39d8db302ba02da116c69316f508a64da89650436252a01ec10f007a38aa06ac21b0d26160415086f510522b9430e409f81aa33c4387809f0c120282111ce411c5225ca01ec03d0a1e2b32102c32f0476340201ec28107a2167c2c6810f040a08a4197822d0e6e1c3c30482431ada00f41114243865e112411dc37b1d1508b60078019155235b2102c32f021e374c2a0820484530a040bd832f021e04a456742238a82146a06ac08f01aa110a0ffc1fb03fe0daa100c21f04e1064e0c987ae83a300541038173075d06b629f85bb09de14b40e885eb034606b20e2c73b07ca25a20bbc02500ee386c0bb8954836f14447714077840225740db854100ee03d43938031054a00dc5668063128e029454689570b5a07243c5853d038a0d144574077840206dc018854109de30441118076808f0cdc04683bf189e011c2cf898480ef101c39d88d1099a00dc38a877f0efa0c6c2e086cb0dae174c30586d500ee0a5c1664223857206da0e2c1c9064a296c5d2881b1432010443f882b19f60714210420d877e0cfc10642198b1a1b22102c51b13561462100c05b036d07ce3528f9e83cf08d46b641d18a7e31aa0e2c3e307c20c9458d82bd174900c60db8a4b06fe00c44ae81778e5e292c1bf84ef0a8200dc558806311562a442ce858b06ce174c365871c806300c40db8a4b06fe249c1bd894701c615044a28ab112b2188c3498f2302ed06de012881683672bf45308a5a835b02cc0f341a18e2a349439787610d5205247708200823f15044f84031804a047c397816f006203d470d8955128e168419287570d1205244ac8623068e2064514817780e200dc4ad411f823e386c4a2411f804a386c4aa895d12a22534467811f12b21a4c0d089470c4615944ab81c90f1605dc07a873b066e101c2a084ef006e1c3c3bf8c210a7a17d42d6899b1ce22bc20d0c11f12b21a4c012895506f60cbc0878be706ba1edc10589570f1639f44598717111219844d7411f804a047a0c3c59f0b1a35a20bec8490e4a26820bbc3250e4e1e2c3a38b79115a22e418182fb103e20c440e818f14b62d843d280e701b63e3a0b8c54102b713bc455403182ca1684018895482931cbc67540b788120a7c1d640a78d26089403840a58a7e366a051c2271c6d027e2e1815a813b042c6b740838ae615a428182d480eb0624055818480571b6c2f54025800e009403a8a01039200ac27d8e1b12be020c4c880eb057621ac5068979014623a402f89a7064a36f2041c37b065e001c0128075140207240158aa3140e017c5c381ad128625e41e88b0102f232347624075804a) (ReplayFast.packedGroup 6 0x38cc68d874b0baa113c2b5884f17da00a4490417b91fa00744db817b06fa06de1da818b03b62c741f982b2831710cc0c58436832f1abc756418b863e0fca0bdc01d136e24fc0bd83b7076628244ba80830d2615ec09e898d01a2256c10f8c2103032be45c18a7482f724fc0c0817b003a26dc47e89eb07ea10cc0c1c1a3162d060649f801d136e39ac0bdc181124206fc0bd4181803a0e344db417b827a263404180d112b6087c039415f8eb2163c13940d1803a02a653789b6813f28445774089864a0e62041c083140502161c58aa2810700745e189b6803b04f44c680071416007449f81c3055a27d4042895b0106280c55881170a6a152450489210f1615ec02f80e314ae04ea041c00714160ab44fa808512b6007449f81c3027a263410f807314922482039c53d00be065a00ec01d00e627d40128b9f1241007609e807313ea00744d1898d13ca23ec32986670cda280c4ad8451043e14dc2e58b611036206452f8a2901a203cc27f80830a0901ce5248007141602144ad807312ea0bfc09e898d003a268c4f289210a7a017c02a8a03022e28240308b8080e704f44c685c9000e282c042895b003a268c19289e511fa3c6c5048a491242072429e805f174a035c03083470416306c154866715621ab453482bb03e606dc35c870b08be144c04f8459089227bc0af8f110dd602cc0c14061864a07245d280db0f161c9c409881b1432207c5c4882b0272046c0c78cfd025d00760308a490b92001c5058061010a256c09e898d12a628243c5841313ca273447d8921003a25d41508829142a293453a80450df2091a00ec8fd054a0234121807310ae094408683bf0e76167c359845b031622f426080b30039021612f8be904b101864fa8025124201846c4895a80c327d4012892100c202d4504878b027a26344f289cd11f60b72030c5c9000e282c39d808500c212c405485a480c30a6c1df817b0b92001c505873b010a06045048c2713ea101c0128921000e282c044873b06460ebc18e838100c102260038a0b0e761df43688975004a2484209813d131a09bc1708a0301122a8c333838f14790a6e2e4800714161cec042818113ea009449088fd0536169425882d685c31e2c0128921027a26344f289cd11fa23ec040895b05bb1514558819514050b5e39d85af080e0e040408eda8537001c0548a0a8303172461f80a9880e315a042c3c30b1e168c139875880f70214022879a80e725d41df88fd00f201cc03d8181143e02a2083c10706bd00ae14d85b900550b56045809303d10b0619888f0857f318c15ec7330e62351a159c311086109ce34f8d4682a3050c38c412386f20cbc00a81230d060db209ec2b3051a27d40a889b7004a248409e8acc82a30a341bd832f05660d641ad80390e2e1c6409e82bd02ce0454064836f04e6054215ec2b306f60cbc1ad835911fa24fc6ae81ff148e076c55742b386f60acc4fe82bd0f6e27d215ec2b313fa0dec6eb871912420af4012893f078e26da15ec2b313fa0dec29a854b124200944db83b107920f144d18a0912ea1c9c2bf82bc85670a344fa82b307620f1c1e483c5134624fc50489750e4e0dec56685770a6a0af65518ce11406194c6bf42b3936e0ab60128de9124104f61bd832f06b20d6c07d8039027a215c792815085571ce439b8d468517001c0bb8a0a84df1e2c2ba8a7284b305dc4904251811a0efc2038337189e078477f8d2881f31d2407c87468493028c70b4229837e065a103c0db099d07160e28cd4838f19843668ee6838b1a4c76441b9879a2b720a2c7371d0a1df208cc7370da5038624e8019001e005c22184470a2d016e012817713f2016c4af406f85fe015602f82488077331c4cd86fd058100be2a289cb0e1a2eca006c119001a0dec4be400d801a26d43338715005e15044d8402f801a26d40a2894b0cce03845d189b2801b05144a581190702244400689c7136100360a2894b005e196c01d8145129600bc0378993064a0d1c40c8a290cb6003455f805480df04640a2894b005e0034037892f07022444071834f103620645c48a290f4626cc5d189b50cb6271c4d88547029e01564db85f7157a186a017c21f136a199c01780550bfe26da037c145129604640dc871300aa01bc4db41b982320e0448881451296003438a86670cc226d403189c7136213bc43e8ab5056a06863658e9680df05fc2a0854300dd05fe3668e96828b0dfc08cca330e3232144db894b0e2e199c4da81191496150c4d989b108a22f8448885f70cb200346b6819f0416051430d89b9111a341452f8ea682a30cbc66641198e2e199c08c89b4828b26c42ba8be1122214dc2fb84510cb6186c13d888d0dee297c753892f199235fc4b2411994960acc4d841178cce0682084c5bb1aa5037632d8d4b15ca288430980d101ba020a070c055136e172427d8a4312fa00dc037405580aa290c4be40c38cb2054202ac055043e26d401787030416085c4b282bb08961ab438a853511c2150c2a08545136201bc4888659099a017c6d5831b1076311c37540558e2a196401dc535135a150c2a08545136626c4037891101d6271c5a68b750ec2017c4da81b9038e206c40c8b8914be2f8c09b827104da0b6409784eb1e2a359c2b38dc5137100be105821714d2259200eca1f00921dfc0d583a8801b00bc4da82b9003a)))) (q (q (q (ReplayFast.packedGroup 6 0xccc69d41a98ff62622068c3f11cd602c621982e9034602c403b4015802a0a5c04681a88013002406840838012020a0dbc009036d062e004818a813f002404f404980120122023c009008d0206004808085c300242c2420980120822092c00902490b7600484cc85b3002459e42d780122c2a161c00916390afe004830e857b002455742b380120c2a156c00908850aae004844685470024246429b8012291a145c00905d509f60048a2c84e7002450f426f8012284212dc00913dd081600489ea8227002420040e18012278a04cc00907e501de00480988087010c3f6403d80120094432803d113a04b422384490886125c24c8007108205dc03b887304de30444cb825b0abe122c2d081c90226146c29a805f00e62fdc1058217109a3dfc3164077800e210401e889d0e5e081201ec03d004a219407088730f16006c2a38acc807b1d0c003884100ee00240038841004a219407088730e86123424b820506f600f474d87b710aa006c2d48c030f1a22e406b87ab1cc5038601288650a8200240038841004a21941a0812d088e11242468443092e126428d80e101ae044c2b3859500361e2c0d98c1118f1096e004872f088e112412d8b6f11020094432878d1bc60d44599425b801204b43a1848d092e12644398273110200940bb886504de03843c685350a8e044c00d869900be072412d882484e72c143978baf19c109be004849901ae038c6dc878c84bb1b441ff878084b315fc0788259069a206c50c8a5f11662b9c3a542598df21bfc445417f8c6211aa091c631024500760bf801c84a309f400e41c7838e0072123c8dd003908ee3188f0e81db18c4076416382c6007201bc0370039066e318819a829f053c00e42038c62080a116cc85003907e6318863683e718c461041dd8c6230920ebc63105dd0706581801c835b302c00e41818c620b9a0abca0f003904f655f801c801718c400541098d9e0072048c6650039023e318825c810f1b3400e40638c621b52027c6310c1501362ff801c809718c4031403f8cba0072017c661003900ae552801c80270cc41d888e4802315b40fc400980260024008802b045a060401f88c9009a013c017403f8096013401f802b03ba2364084801300220024432837d06e20f7c1b7870d0e5202540278c7510262a74695402b802600240088881000e04f40098009002221043978881007e0424048808f010e081446c815707020dfc0e088d1004a2b44015801b039206b447c8245143220ac2108f2707be20943be86b10d961d5c770859d093906b60438091011e004c0e08025022e2b42015c0870122023c0128ad10026002400888410e5e00ac5bb41578122023c043815711ea07cc3db8ad082af002400980111102012c026837107be042409e872f0012004c008820511b20c9401f804f1c36055c55188d1003a23e45a782450d12326c50c8759104a20ac1eb8d0f10a900fe027804d00260024008803f10ca06b40eb422d90820ff41be8bf2835b004c0088009007e21940ee88d9009e013470d837d1546234447c89c7035907ce026801300962e640e0802511c20df41fe8370807f04f40098009002207cc47a85471dda1c544408007108207bc015c593160a151c01f802b0d3e12720f9c0131492070409e81090012004470788810f1221040f78e1b022e081446888f911b201bc02f821f0a7a209470e869910a9077619783751d1504f6480804f009a004c00480110302219409e81d7910200940d6413d809e013409e81ad805e232209ec013002200240c08865021204f446c8095009e01340258c7510262a741be836f06e21c341ef83fd0ff614cc482801b0b5a305a0c0c04f00961504548413d865e08ea084c091011e021c02680130012012c0088b5b066e370c482837307e2001c44040bf80320a8a054c6930301014e39d877d0efe014c5b983a7074a0cfc0b94053802a0cf40b983a88057161c015401d803a27f45cc805280cb0c34774405380a6256c490828b0151014e490805313ea00744fe813d107a2632029c053003a3bb44fe4053924200744fe89b7004a001c4fa8a0b00a616442c381091a8d014e4db8007141600744fe88fd00ca06b40ee8a2d1cc2277c08c8d47017e014a0d6c01d13fa24844db802513ea001c0d68a0a80cb24844db802513ea00744fe80070a8e282c47e8065003a27f459f82aa832f0f34765417b8aea2bf20afc3e307c2387c57e40d1886e10cc18b83f281070df457640298e6a0edc3ad401d827a263404180d112b6087c0bd89a3064a00a449f83471036297c5c4801d136e38043d4892117da27d2014c01d136e00a450483cf032e0af40af875a805300a44fa813d131a05ec4d18325010603444ad821f003a26dc47e87270aea0d1c50c88b315fa1d2c3c2869314162c944ba4029803a26dc0eb80291411075e1e785a1057e2ab2014c13d131a020c068895b043e05ec4d18325068e286445988191452206c5c48727003a26dc014897506320f2c0f981d7071a10da0f9c13d131a1c9c04180d112b6087c192834710362e2440c8a29143222cc01489750cb62f8c3e08813153a02544f289cd11f6248429e805f040209b416c81f314161e141618e9d0eba20d42348b7c83e700744db88fd164900a604180d112b6196c09e898d043e00744db89e5139a23ec349868d045a) (ReplayFast.packedGroup 6 0xa4116408580a600a66f48085122e029400d8131135a00a43c581c902ee132426384c50a7a196402f81408263029400d8917010a132426584c7098a025453789510a7a196402f847b107228fc54e863f1d32092c09d89ec814b150c5de8917135a009400380a513b102161a089e9010a04c448b853d0a76006c4ec87fb197227b4003837d135904c65cc8085003614dc52489d8810b05144ec813112a202540c289e102b2245c01280851359061626584c7098a17dc32a84510ea505660a289d9026236fc4a84131898e131404a865902b22eac48b805f08f620e44218a3f103a04c437e8c9882b326b40128de9122d05164f4815913da07bc52584ef0a82012c2978a8d0b82045c050c8ab0b3a0d8c1b38145014105fe53789ac82b305643b08e0f0051056605280071dda26b2052c9ed0096029209dc37d07fa2ef41b5870703b904c626384cb0c71047e5d2813b17ea1be419487d30146293474e40e18a8213c42478da0805300a40068de904760a1203cc4d70af21782014c00d000e37a414280290572281a030c217052501765588dc50cce16742c5851316ce3afa014c00d000e37a4492805b001a001c00d8de9050a249432a853d03920d044f6825f043e017c70e8943019228343c58bf517b2017406b82f912f2018407a808d041a0efc01e8079043222a414c817f001e30e4624802880c301845b040c9800e3c6c4a9897900de03d2014c3bf011a090c2e8803d03da01e40ac81888037006c10480e08037006c15c80e08037038409889fb09f600a43a181870036267c0c284070e761dfc08f84ef1c5617040fb401b8192255c00d8989043e025407085f70cae00a427d8727064a2d844098819114228a4273861b0896047c28d418780960ad40704131848e035c02589fb0bee03244ab865701c213ec10f834f103620645c48a290c36112c524891d0402017c4d9811f09de292c15a826b0a5e04741b18367026205140c38cce828f15241c08146830b101c39d80e10336150402340e1848e27c46f4891d01c203243338e5881c327c46f481f9123903260648a6f136502be05680af059a2e2c13f407580ea03840c2419b8336091e00d898883ef146c25a85a8833737a44b8891d033607dc5518c2d004a047a0fbc91d03ee066a0fcc025185a1c5a0fbc91d1da60d042a081f683b71fe45728cd4833700a4558871513f619b4017895719aa223c02f88010d020bfc5de89b281e303c42bf8c06821300fc0268246819307e43368b9b1239019e043877c80ab0e24116401b8212006c4fd80c913e200946e489b2803703244f880251366098c1748029056e1c841608385025a019c4b88c9303b6006c3e1835906c201540198d8b06320b544cc401b819227c401289b3070a098c1748029056e1c84160806712e208f402a835b1926006c12f819a83b70e146498167191a3ca41734067819227c401289b304c60ba401482b70e420b04175857f12760af40ed829b00cd0bae0e2802885830b0401442b785d2098c06489f1004a26cc0148a0103fa0adc160c3c7078a24ec4b8857f03890ade06489f1004a26cc50083fd00cd07f61c2871f0e4e03d41d88f3707ee0b04218877d03fa0adc5b942e9819227c401289b305a30e14116426392ae03244f8802513660e1451940c989f6032211dc541027907e6003815d140101561998335003500a6014898900aa04265f0891c80ab01544d9802913120094064c28d13e101560148989070a2ea40148989070a1c640fc893b123a098c4f880e50a6a01542b3802913120e144ff83c90e2e194c064866b012227ec2fb84510a1a217c51487bf0c360336344820b0eb21c1c5ee40c993fe00a44c483c91602098c4ff802913120b440fc80550072045406480cd0476042451b423b870a1c5c1e4802b0c4a08ec5b8855b1f26171c0d7843285a300a44c48c9f13fd098e02a8029131227fc1e482630abd0156014898913fe0f2402a427987922f741c28a371496078a0fcc029131227fc1e481f902ca1ccc3988c631ad107e6014898913fe0f242d1858f04c635a2084ce7b07921ac418c8b710eb204cc39985a7097a31546248a5902fe0422083c23d020d06d6043877a817f0f8c0da842080631df4184827c805300c44f88029004a37a448e40538a8a04f2014c9b3175627fc018891d13e2014c07589fb1366114429d8e59071606b42fb86550052159c286885f145207e430d8689041608940998971079a0c4c604875905a60b2c3998731097a0bc405f40298caa17dc228802901ea0c94168875f0eb61a2439887bf04f2223c4b8881d1d210b461e68e5b15e501563af875b0e661cc43578d6880630154018420989f6082213cc3cd04f229445ca875b00361aec1684209823e04f202ac4fb00a906b61c581ac80ab001c10089b280a730b4551403193fe28040f78a49123a014c07a80310d3224ec0718209136601540bb4209879a065c2af8b3280ab333c174805f064a2fdc5fe8535023a04f40258a90806328044ff8a49123a014c07a8971041226cc01882ff00aa0ba608b89fa841313ec100c11f1779014e5008953041208041fb83b700a5080610089b284130f044748b330d4e157a100ca01149224740bb89531276038c7c4811712e227ec17f86e100be196c40c8be30401011e104804685cf0e1449d8b2d17ba)) (q (ReplayFast.packedGroup 6 0xee41f883a5052a02b4065c1d503ca01da056c3b900130e1400440158ac606ac00a829300ce26c415983850131019e00389f880c70ee44fb873500c500d63bc83b90e760cc41d4801587721cec2b18331002a06ac01a82730ef20e840cc825b0dce02b4167406393ee1d6478e86a70fe100d61dc873b06621dfc1d383a9053200d4031817903c22192031c77f02e6032c069835f0e1e018c0334035806a0b14065817281a31d643ad8f1d0d3e0b6204fc37d045a2eac04f40a786e20ce4047409f813e386c4aa83df01662f0c4f980a7127206dc4ce8325010625bc5a7869313ee0f3c2188433039e0812053c0a702762ef2053c0b31c3625545e189f3043e2a1c48d409f813e29bc4aa40838796020a04fc91b0166027c4fc8413014e2a8c4f980d1133a1ca408181131271040e192805f020625bc5c08b4f1026206440f8be307260a9c34040a78166044c49c81b7079e0f2c4ce89f712de2e0440c8bc31452029c4f941139236017c0598aa30e3227cc29a813b043e08a2059c09f13f2261c1c2822d0166194c336866712aa27cc2fb8113133a1ca408c83c5079225bc4fb8d930f0a0b9a08cc0b30cda261c1c2822d023210c421b8bab00d30e141fc8b01033e0b0c01c81fb00d104664c38205057a0a2c0d18a9a822702cc3368667130e0e141d88f37066206dc0c5835b0072044c18c8205146e074c08a4113876239aa059ca8f130d027e1be871706fa2eac48d8113023200bc33689550cce27cc059896f024a027c18f821b03ba31bc57081b10586261c0bfc0731271049638f872f13ee07142bd893905860b5c637411384ba39a438387190a4e34fa059c66713e619b44aa8119063202cc1e581130116024c16a8bab03d102ce18c843708620fdc13783ff016602ac61a8a5902fe0662089c11312720f144c3821f05aa06c409280731235046610087390e6e1fc40cd832b064607e44b7831902321b9c0f287750eee006c38984348657080439c819912de07e4191c13b0e2908060ef877f04de07941048200850704ec55841f9850627dc39781f90dae1abc34f877b03da1fc2141c66713e619b44aa802f0d260a0c173898683f31cbc3ac8b05030e091c3f886cb1aa61df40fc842b0dcd0a0e10d8071111e20741418b8113390a0e39d83f70111080609d801a82c31c9c531411984de046403b81f70402058472f8198840309bc08c807703ee3c240cd8e5f0fe10586137811900ee07dc18c8161086a1bac389801a82330c64368825d03da0664373819b02321fc20ccc6b30d421fc20b0c31903aa01dc368825d03da080461a86e70d661fc205ec78104fa1dec6a98c390e721fc204bc2f100ed02260ef877e804f009c10780970cea02241c98199017a1e4a04cc3b3001210c40f2809881a326c41be8a7b01a22c8a03ac08d077e0cc46ab8075050605e443240758e7e058403a42d9848e1fc2064c32300ba281c16c805f05fe032434089430ff2038c50a86e085b3150416c4323825a27e414289c713762f0c50342d9977a26ea0f1c3c7191907663ca82ec8303189c314844b04162a0c286402b9c1a07bc003800d1b9207bc003800d00560f347bc411f82821c62015c1e30e621ccc0ec82d90d521cbc3818181005600fc31384b5095e1d7c21686ea805300a408f417d805205f207cc02901f101ee014807a82bf00a40af40dd8052037206cc02901b10c760148a1c812f00a404b412f805204ba18bc0291db90c4e0148e9c83eb00a40fa40df8052037a188c02913410c3e0148bca80af00a402b41cd80520732186c02915810c2e0148896861300a43c743078052213a17bc0290f3d0bd601487a485e700a43d042ef80522122176c0290f350bae01483ee83f707ec04741e38e661cc43068cad03c60bac39987310e0618b43af84b508c10bae3818751156d0b660f780070019098e1e48d1883c71cc4399860d195a11643818dcc83b300646a8400b93a60d5c00581e282070b64219843707f60aca07ec00d020603f40424185827604f207ec10b01fa040c0128895045e0f445804085921600944b24029810a098c4ec802913d2131c26287190e2e14d432982eb13c2114423a883b027628842ba81d9030a00ba175caa3010b02141bd898284c715040428acd130506260cd818904c509fe13f80b304c50ba60ef8d5285cf0e14168c13b0e3105fe36b8b5080530b9c0bf82e705a200a44c18007070e27b40ae8ba9122d0b9e4a882e705a200a44c1837b05a200a44c184c7098a2a8c5d487191496278448b853513b217dc2288025030a338c4d687110d120f240f7875885cf1964168c2d1006e27b2168c0851306001c16889ac832b02140ca40a9842e02a2140c7290501017608b805c85ab0df46374183834a060a11cc669047107a62e481e8858317242d442b78b92169a15ac5c90b490a6e2e484e483d717240f542938b92171a00dc5f1003509fe2f6801a84c717ac00d41e583ca006a0eac1d50035091e2c4801a8487161c00d42198bce006a106c53f00350826271801a840317a400d41f98bca006a0fbc5bf003507b62dc801a83bf16ec00d419b89ba006a0c4c5910035061e2cb801a82b3165400d414f8bc6006a0a2c593003505062a5801a8277150c00d40a583be006a042c029005e021448b80a5135a00945f789d88263053c00d40a586fa) (ReplayFast.packedGroup 6 0x90c13f827d0efd02b636580ad012d06be0ed85ce822f263c39781170c1a068c0d589870a82030c0b8869f1e6106ae012814f86fa25f208bc72f1316349c3338ab1022e2b5c0a48987004a25f4214842d079e1dfc62b86eb029e12c415b41a3931e1cbc46b853d0356251c02f81a3130e00944be81b900ea086c06e883b18ca119c0e381ad823e223452f8ea712560f3c1aa41ab94de069e0ae897c8347263c397860d0476012c0d281a30b3a304a0d2c54102e1068e65386cb0efa066e2a08c151495063e06384ec812f1a8404b4183831a01d20b9c7850e4214dc2ba821b053905b627584e9063904460438030821b15ec3ed410b8e461c9417740a5814a10da058c0b10861041625384a308f9038619c8ab8819f0c9445688b9103e20c440e818f19fa0b9406782ec813b0b6c02f830503260baa042c407040501d60b980e1004a01d40b6894480eb03840b9812d010a0df403a896102e60384551822a80eb29744a28173025a03840428385045a060c03a89770aea14e427d8aa312e6017c1978e87116602740b381bf01ca3a9c19d886312f21eac75a80ec813b03840b9812d010a0e141168a5d065e0d0427d809d1a7a0d64080c2bd00d207fa070c96f00ea25dc0c1817312ce234c525854109de1c5409e8ab10ca619b429e804b12e62514297837d06f6017c08e896512c207243c582570c4604e401d87d280eb04044b0817300ea25940828945000e25e4096808512de060c02f853d00ba188c70e8929144e16840708b04820305cc03a812d010a0a344b74075830605cc5e18973021a25841c283c900ea24a40858945035a0e0c48c810112de03361e48ea710be28a408f80cd0f7d040608081111049042e12f8075021a25845e18173025a066203ac10d12c20f241c28bc312e6060c0f1807501ae043c085896f104a0ccc1ac820b045a047c4468a5f13522eb203ac10d12c20f241c2835b0e0e1d6403a8f7e821b068c1e78e1b128a2f0c4b98173138e066a07fc0ff021a0a8a0d1c1731c3625145e18bbd12e6060c4948b870a8225ba0cdc96f165216844a74199865e09e204ec961125234f404e8e6c8307060c1be8d7083170df463782d70e2d060e0b9812d12ca0214003896f12f215040bcc715005e012c036417392161514430890a82e3162c3998bfe81c303844a2890b020a05b65378964820b001c0ae897881c325cc3aa868901c205b4082844b1eca09ac4b74105903228a432d8e3281c325cc3aa86890ece24a44b183cf048a206451480e10cb638cc2258f6512de152408240e1810a25bc0708f7e82db3104108834f12de038c524890a8197032c21a4165844a2bca0adc45115e505364768ca50a3105160df8a2f067504961e98b30823f17dc32a8c9c80db0834277806c823313cc1554113862e0c0c17d82ec80ff01fc1198894820f0c644cc82c905e210c2068ca0d03de1834068403b80761a2c50a8ae5149a0d1c71c86a302f9034e126831c81a315040a2815a8193167c2c68ebe816b02d40f787570eb216841e789bb1bd20a1205ac69f016a034c4af40b581a202d44d381ef02ca264464889791b8a281c0648757124a1a242a28f2f0279034e06881ef01a62c9c4dd40d381a207bc6e280d302e227e2069c0251b12249205ac0b501a3163c79640c3828a1d5a05fc56b061902f60ef813b0a5502b63be820904f9025e3658d5303ee040a03ac58f02c900266ec800880e328c4061403586ea0ec415e8e6b03060812004cbe1001225bc04f89b1000e29744aa82ff13e6086c48d803500be173c3fc87ff15ca2e2466a89f703de01c429a8acc80e3255448d800713f201c406883d5127203b40de811d1ba101c60e48e4b1ba2035c08e80ed07aa067a01ac09f1362001c01b89f8802b0f8c6e04009813e26c4004899d002a1a2400389f900ce27dc52e89551b2e290c1bd8acd127200bc29a80351752246c07681bd00be047409c842f105629ac09d4035959a0dec19789f707be2a6c1b5811d049600d45d4891a806b14d40de805f02721f4c3eb8a4d17c6030c20b8c03027500561a0801506f600d2036c1df0a5500d6003806d006a27e403389f70f160b42031c063086d01b61a0806d13f2001c00a406d86820054004899d006a019c4fb8727054a23bc4e08d9714860dec49c86531c3600bc333895513e617dc3a388b9116620c43f58889017e0b9467e8d1b00e2185c17982f50416088422787ad1ada1e4403680d7029a273c0b6811f037a246a033c3d31555018e16982cb0156069404b4035806a1ac44fb4035801226743938199013e365c5218acd136224e436b8535000e27e405e85ad0c9207b2004c3410012005605989b08013019c00480138e76101c3bf400986620ee400a82c70026002439d803503da2d043f88c3904e5002600480ac8027002400a8063015a1cec1dc8331075a0a5c00980d300ea07ac0838865071203ea069c009002a018c056803500261cec5a0828b0e86156c62482b480c70ee41c882a513ee018c2ad86e2802700540048013136216b419883b90f1602b439d8035075a2d0414b83df04e6034c49c85b7038615ec414882f149a21fc3a685dd0d121354081c25b0dcd034e6ab8c3a815b019c4d8401393620cc41dc81af07521cec0334009802a0cc41dc801307e20ea439f80ad0526069c00440ad802a))) (q (q (ReplayFast.packedGroup 6 0xd0448486570bee001c0f78413121e3cbc122868910321d643ab8a290c3601041ec85a101bd0106003892500821c7436580e081f3001c0f789250826386c7bc866715621aa402e8dc5148614d4018891b0ace243436586d11f4e241c0158e5307b20604020870b0c061dfc047852706e503be1e9807481a7082c62582631219033e39783d500a102460488925000e24446398bbc81872dbc1e4823681372f0c08f891e81230c8c048872f160a1abc34f86d7165607b43bd409185d2033a043c0870122077c0da8d530e061ce4595825104ea12ca033c6db0eee1b2c329827d0136101c487840f07be231c48986670102247c4848067008201d458287590436159c7d3829f120e288c48d8acd08a2047c29a8885111a09ec40f8a5f0dfe1bdc2758393072a14341438289029603bc0ec4067923e242435f83fd1222101c48783df118e244c491872700ce24341bd8719051a246c09d878b00ad02b63c5817a80cf242448f85f70e4e231c4898095064a312c5a782450d8a1a4434588131032207c51f8a29072a18ec7608557018e034a01fc27d0636019c043803f0dc9019e13e831b1e161384025866715461b941b386cb09ea2caa013c579004d010613e831b081e1cbc35880410412030c05681031236021c03380f90292033e12380ce81f309f410486eb080e243c03e891f121a24246258245103228a466140418082247c358872f080e243c76c8add00c62c1470d83d71212312c48382451036206452f8a2901f200bc02587a90336246a07cc72f022200c42fb86570d96186c070c29f01bf114448d40418e5e09f43b0814911aa199c02e818d00820ada06ec32502c9033e0c38b2a817f08fc03a405196663bec7d3404d8af6070c0b3841300a2150402640518a6a0142029c2b900a502a617c82ff0dd601ae356807480a73e9448d853712221e2c2bd81c3118e244c0298e531e3231b4633882910f2109c71f85b680a7199c521806280a31e2c00389250e86231c4898ab11c421c5409e891f1212194c02585f709de2a2c2e285c115222b342d6814d00c60b0404a821f04ae02a425d84b1007601d444988790206177435f846f0c710136488804d07be1e2c2bd81c3000e249446389131562388438a813d123e242432985f700a216b432485db0dda1c7c43b888310f21df451f8831103a293435f863b084e098456680df00c5014600389251c4224241ef878b0af6231c489877f0e3e1cec5668749121e033c031404d8f1615ec0e181350b5a04f40258a8a80831c5c1b283670212012c27a402b9c1a052438a802b1d2e0cdc20381f10efe1d542908527009a03846e186d1011d00862ce8b04803f281c00389b4800b08c403a4003804a247a000c78b0236085c17f800500022d846858a6100050016028804105fe1e2c21381b11c4e046c20f828f042e0b8c16f8005116a206471486e1068e035c0108329064e2d2c2b585790aea0c744e0814712250016020821717c6202c13482af0562196400f84ad0d1e01ac3d887ad0f66014c4998d8f0009014e0298912800b0c2439280f88003010417f878b084e06ec08d841f051e085c05f82f505da202c4018001000a24cc1a38a191166001c00140bf8f16046c17f84270376010410b841f10322d8400382ea80071e2c20f842703760104714800305d5001617a8803000a1204187829080071e2c04a8b610e4e0c942a9815e800301043c580030002008400f834f1032286440588b3052238a40af40bb8f1602543938cf702bd02760158ad4812705dc484406380862644003897d00c6022e0178ce080c7018c0d480431322001c0a7406380862644003897d06fa37a448680930cda251c045898b00862644003897d11ae292c4c380630fa6027403a8083110e24aa053ca29023d02766f4890d012619b44a3808b1316010c4c8800712fa05cc10d81ad131d018e29e8a2115ca037475387bf0416086c34480751a7a0c6403184308127010c4c8800719c225f2045c0431322001c5e1897c80e3029c69f404d809a00fc0b182668087022c430890d00862e440d3404381161c640458ab110c2024c4c58179121a251c02f813d06fa25f40d78075017e01c42bc804280e325f401289870f16072429e876111ae01c407a840703461dfc49585ad132a04d444188310f56027471340718f16072439388af0e9216b445c877f10620f7c535404381162ac44c58861121a017c0498179027a0df44be80bf017606bc03a8025130e159c2b5857b1256068c4bd878b12fe235c08b80710085068e20380468177026c16e404380860c32038c2fd049e01c467e40438f16072429e805f0cb61a2c72088b911661eac4448e630272355468d80bb08aa010a08bc025130e33fc415842f1e26398a05fc025130e1e2c4bf88d70e3e1cec39b873912f6329c24f88cd01ae398c3e9842f149a20ac3a48e4119fa33fc08d80be8127022c430890d022e1c62045c1d51546262c0458de9121a068c660408b83c2151448681db03aa06ac4be822d1546262c09d8717146615d44a381e3086a10c40e5808b012639a40f4871f02ce071469e41e3840a1b745b141cb928e10d416181ca83c315044c341db83560ff44be41d586fa06ac4be41d3857601d20d5c5410a8a261c012890c82f3330448681ab02f1073e18c807482f305e44c341c783da) (ReplayFast.packedGroup 6 0x16cc0128050805700640158003001a002407a816d003601bc1bd808680df00640158003001a002407a816d003628cc0448043044a01bc049408984ca192c0c08da8810f010c112806f02ee002a037c00b039200940bf402b801203d4333802a80131cbc00d8019001a0e4470d800b004a02240438955001214f402f804b00de2a8c3338ceb15ae1aa401882dd0d96023c3f8819d0305023e27a836718ad01be01280670006087c0378e1d0941022611d804b0ec201743978a4b09de15042978171014100863b08ee10042003a043c72f003200340178111036a1a7c35780838b82003a038c213022501b6491802513ed015649180ad1235006e00c8055030a012c09d8ab1003601b4001401b8336006400d8055030a020c20380f500860034797807100de0244349892280e30064006819b0086006c02a818501060b441b3840f080e03d413e82090276021c7978689012e040c0388779038e06240074087848a20645148f2f0d12087c025811f123601bc08187790a61020e0258082809f0744027408383460222038c04b034501561c082d08037006c1688019001a05dc09e8141010e242200dc2d1003200340bb804b00aa050405e81df0e0a1dec29887150db604fc00d4055921204ec71040419466242200cc05500860b9c038872f00aa010c1c28717045a372452e80831496027c020801907fa078a041cbab1246015402183850e2e2b84525809f14760f1c34a407180aa010c1c2822d15c229740ee405586fa29bc1a080550e5e01c202ac22d14de02fa020c1f315c214d401981fd0aea35fa00ccbab07fa29bc00c8043070a10c41e38a9b1a5e0cbc1c2822d1496033c368808f03f62f6a00cca6f07fa006450281c106fa01045de4019977a104c3b0801906fa062c02a821904b901561fe84130ec2032c00cc341001a1d0c00c8055010601c6670802f07fa0df404d8d3f06e201c43838db6813733841be812b040a31bc72280cf0da21b5c24482c30156026a067c37d1b22149c38c409b87fa0df404d80bf83ba1c6204dc7070e760dac0a281d703f6051a038c3fd00e1020e4af8a0706fa08b40418de91249020e10f837d0a7a017c1148943010606dc3498f2f134d0156537800c80332f0c006400f8032003a019c0550066026c1c281510296026a019c0d300aa026c1c280cf032e02fc686828d0012035c0cd89070066225419a81a904162eec42f8a29035500ce02a809b070a033c0cb810d00661f0c08340d3817e026c1c2827701360e1438c80550286052a05fc28d0136033c1c2812d14ba08b40e7814d00d210c204dc00d000e026c07781ef02b5026e1468009004a015407e8be10336241c2bb89230f160dec52e89091226231c146800903361c64551822d0a6a247c02b86f70e4e09ec07a820b066204bc1ac405580aa033c4e9405581360e2402a80bf01da097c6b6810d022e2134091822c817f026c1c480bf031a0d7204dc055051a000c05f809a8007000c4f9409b81a603bc04d40d3801a0a340cd80fb01a606340a740fb834e05ba076c055001a066c092802501f603bc06980ed02aa000c0b7c92300a6241a076c0bf01da25620aac38900aa0d743858a3302be2562092c055001a001c14689f913e625540ae8dbf123501561468009001a05bc0aa825f0336067c6b6812f01de03d40d68125024601520d6cd6d04160e2405688b3111206ae08f822c82ab00940cd88c71226002c0cf892302aa1e2c393805682df00340128be102de242207dc91912120e2407d877080ab009402a89228353033c5ee40179cde248a007c017001e00f601e8894834f009400441a38e0a02f20cdc37b05a1000e00189b4831b1c2c0af40758e620632016c02d00e900fe01f8074824b049403a4103820601d204bc09700e9026604c80748107020c03a4107820e01d2023c04700e902be057807483330a940cc4197992601d20c6c19700e901960328074830f0aa403a40b7854a02da0c0c2a5146d05e6152822282e706e403a416f83ce01d20b6cf8900e9059611c807482c70b8403a415f94d201d20adcadd00e902360468074829f2efc03a414d9b1601d20a5cd9500e905266278074828f0b3403a4145854a0f7209ac6b100e904be1dc8074822f08bc03a410d847a01d2084c24100e903e618a807481db08d403a40e1879601d206fc3bf00e9034e1e88074819f0f1403a40c38f0a017c086814509b204ba053c33114f1016602c830081171c9c2bf850d10c6217440e88b30116306204ec7331df9026e04e80748117022c3088ad8811721744598859042a089c04a8727064a2b64450868b0d2205b2033c009130d00b635d83cd06320cb4657400b8016022c0058911000e00dc492400b9c3600b4488837d0e3233845e18653123e034c2fb80670e6a31f448786af1d5a241c005890d064a026c48d8e5302b5026e0168e0f1221002e63e86af1d5a0f241318c9f018614540054067805a244470d8bc301a6247c1be80910372292c48d809b111a297c033890703321ea44864067879e38c2020c72f03b900b670d8007124a07bc020890d14860dec56680cf005a292c07685270ef61b5c033404181f2247c00381ef124a386c6258041080e3a5c3bf86cb014e0a7c3ab86af0b822caa053c00703de24940b78907123608440538818808303e448f8e1b1896)) (q (ReplayFast.packedGroup 6 0x206c40c8b8914be2f8c09b801104da01640c8824f05ee073406c8258803319b4333802512b2017c4e486530a76002c0108005001a00cc0e780190036018c04c893d01d603d42bf80f1144a32645d2816109d220ec40981b1020a0c2c40f84350cea0f7c5ab4025805e19b4329853b001600140068451004a271c075894d119e00ac0e7801b0132249c04580f4805703ac2fb8451044a1a4c57986ff15d50096002802300190086002800d1bd200044928aa3140e0084525809f0e2e19b44af89c700470b9c03140218e2e002c002800d1496027c2ba80011546281c6f489250cda257c4e3806300661a4c10d8b4901ae039473689428037001400681cf01c2029200cc005001a00cc0e7809902d2018a005c7190276002c55180191466256200cc00b149600845518005001a008c49e8de9123e027c12f801b026a005c00c8062803737a448f805f04be008c49e85390266006c3988733145600b400c8063042e08a2011c3cf013a04843ac8ead04a500860058aa31409006e0b987590792018c00bc217150d002e0058005002a0032005c00b002e28cc4ae401794660014006800b002e006c03183c9045a13ec3068de9196600840668a8480430f2401987070e621ccc3a789d706b2174c0c080391d5a045200dc005001a006c0b6817300ea29bc399802d0ba5006e075822d0bee001400682250e2e28cc3298451023e037444680f514be06dc7538926802f002c6f48040801737a400b800b124500660b380331bd233840cc8da2802f14f400b801900c600cc10d8005001a08b402f825f1bd2292c059811f111e1eac00d89411cda0f1c1b4801d8202346200dc005001a08b46f483c9057a06c40348ebd01622a6a00cc005001a005c116806302ce292c38b80b3019a28ea00bc005001a271c00aca4b013d004e00389d512061e2c00488b910621eac7138a6b1a86064c17e82ec80130c4c629810a800b00046f48a4b0509000e0028186800337a400d8019001a002400b806d0f1600dc00980011236019c47789c112aa072429e805f0cb2018400a80731272007407a873b01be00840018257007602143e98c8680430064006801b0012005c036878b0002019c00989551236072402f80370cb2018400a8073127223bc4e0801d01ea023429e8bf501ae058c3b9810910c900760158b60802b005400c800d0036002400b806d0f160004033801312aa246c0e4805f006e1964030804b0416087c0018aa30cce01ac3178465015212bc3f8801d06ce13d200ac019001a006c004801700da1e2c00080670026255448d81c900be00dc32c8061012a14f44e088ef1c4e008c5ec8827105220ac417820b043e083c50a8a4d085e21fc0018045040e392c03c815f02161e741a1817d0bea228424387b480030064006801b0012005c03685750026009448480370cb200fc0008043002a1e2c01080550e921d3407a871f0d260cc4001866704aa05bc0188d0d07761b2c05380b700fd008600c800d0036002400b806d0aea004c0128909006e196401f8001008622cc4448cd51bb2000a000c2ff0f16085c0108b4b117220c44008000807f00640068009002e01b400a8013004a242448988c7006e012c00d878b0066010c0ca80030cce019401f8c4d003a060c03b82dd09121714404401d801e099c2e08f04802b1a240098019001a00944848009002e01b400d8575006e1e2c0248deb0e9a0bfc00188b90d561a74418800f083e1ce42e08c7080270074009801d1aa629740218017003200340ae891b0012006c29b806d0aea3e5c48988c70cda00dc3c580f50e4e0c9405681b3115a22e445b80f3103e20c440e887f002a2d84105804701f2012403e84d5015e178414d81f5095e0c5c0b280a300050126344806b1bd6000a023c78b002a01c200ec019001a0574004801700da006c48d85750a6e19b43c585ad0b8a007415f80f5015a22dc43f85d709aa01f437486cb008d007600e86cb008e1cec00c800d0b821714007804909c20202023c009003200340ae8017123600dc00d806d0f161a246f580030d56020a00ec73b00320034004801700da006c0ae891b0cda00dc3c580310efa1a242058deb057e000c259869d16a2003a00bc28d1c3608ec00b80f50032003400484fb0036010c1928093003a231c48989230cb200840158b6114b6082c10e820f1896074c0c3805308be0ab405c80f680571c9c3c58325012a204c50c881f105622cc00a8cfd02362bf450b82ed05ee15e42b583070bfa19d4450818f0731008610b82ff068e206450c8be3105600060008270803b08ec02580c50012010c00d8019001a386c049801701ea072419285410cfa1e2c393853d00be22bc1a28ba4802f13ec004801b0032003439d8e1b080e007419b8c4d0efe005c15c80c10056008402784ef18210086203873b004100ae0bb8043039230bc015853d00be01cc5fa8495064100ae3c581c902ee0a84651882901ce036c50a8ae5149a29d466a8179064e2d2c47b89c90af21e540be4017803a386c004801b0032003415c89090cb2248c3c5891f0056335410d81270d26222437c8b7f116629d43a6804301d2005a015c4070e76013448380218a82011a004c019001a1d8400480f500a200ac02e81a50032003400480f500a200ac03780210d5e003a037c009034203d2028c72f0786) (q (ReplayFast.packedGroup 5 0x37a4008800d000e249402d80010022003400380091286002c6f4892503920a140028063001e01cc105821f003e01ac00181d302be055c22f82ad0e12012c2a081290a5d003e0008011001a001c00489431bd224940028063002e002a002c37b000900260058011001a00046f48007124a072414280b5141a1e2c0048a5d0066043c4af82ff054220bc29e805f10fe2f1408e84ef0a8238ac0b5852c80130004008800d000e00145e380131052293450a80010022003400380b5141a018c005878b1bd224944ea8903008a002453a8e290df20c42004c005001600440068001000e240c4ea8167016a28340318013104e207c4148a15149a005407a8de90012007c142800302c6003c105810906ce0d3c01e80d711c500563c58d75064a1c9c5b08a5b15fa009c50b4013800200440068007016a2834031809500161e2c0b38de9124a07244ea890314d6109c1ef82db00260a846a1800f01ea0c943938cff00f60bd44098a190fba207c4598d750176285c33a8673073222840638152801f00040088009003e000c6f4800d050a001c19b814902c6037c77f800f0192042422c80ff02321472009c005002200340038001178d00260058011001a000400380b51bd200145e38285000e15042778a0d124a004c00480630066043c55d80d4801328344ea89030011004e0038a0d124a20a43e982a114d614f4009400f8292037c77f800e802700cc031805f0f16072400389d5120600a409c80130326036c2614009942a390c3c58a15149a0924004400b800a0df400c803300c6386c0058de9000200340038285002a257c50385410262195c10f85f70096017c2778a9115e204740ac8943037a038c5fc40199bd2000414180190022003400f800701a20a1200cc1851c360a0c005800500020df4006801f000e257c02f81ae802b37a400082b9050900461be8004801737a40028001124a001c1be800c800b0b440088de9000a0034551891f1496027c48988c700160084390878514de015c4844011800a003400a822d0016006401080110f0a1c842ba801b00c600cc34987d8803715d43c280eb175a21744598b64803308b40088021001600140068de90e222f0c00c825f1496027c0118063006a006c07a85b1004a24f473683c7003a39da012c5750a7a1e140bd88b310ba3c5445b887f115a2a7440f872101ca39e406186ff0501008e3c28174803700440058005001a2f0c525809f0aea00843c2853d0e4222bc0d881bf057a0f1c49e4019800a00345e18e1b12b10046002800d002a1c5c29d800b000a003432986670cda00bc012895911ee272402f8019004603ac6178bf516ea) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h43 h58 h91 h107 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4152,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1589,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z315 7),Z3763,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1021,(R u37 Z1874 37),(R u101 Z2738 101)⟩,⟨⟨Z476,Z3936,Z476,Z476⟩,Z1194,Z2130,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z699,Z4021,Z699,Z699⟩,(R u124 (R u91 Z1430 91) 124),Z2349,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,(R (R Z1629 u28 28) u30 30),Z2568⟩,⟨⟨(R u7 Z340 7),Z3833,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1073 u69 69),(R u37 Z1907 37),(R u120 Z2783 120)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z3955,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1229,(R u107 Z2197 107),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z725 7),Z4059,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1487,Z2374,Z3330⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z909,(R u37 (R u1 Z1678 1) 37),Z2623⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1113,Z1957,Z2817⟩,⟨⟨Z584,Z3978,Z584,Z584⟩,Z1288,(R u124 (R u107 Z2252 107) 124),Z3155⟩,⟨⟨Z772,Z4085,Z772,Z772⟩,Z1535,(R u107 Z2420 107),Z3395⟩⟩,⟨⟨⟨Z179,Z3713,Z179,Z179⟩,Z971,(R Z1760 u100 100),(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z450,Z3910,Z450,Z450⟩,(R u7 Z1145 7),(R u120 Z2053 120),(R u120 Z2898 120)⟩,⟨⟨Z635,Z3999,Z635,Z635⟩,(R Z1340 u122 122),(R u101 Z2316 101),Z3211⟩,⟨⟨Z801,Z4120,Z801,Z801⟩,Z1555,Z2461,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z4160,Z859,Z859⟩,Z1594,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z320 71),Z3778,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z481,Z3940,Z481,Z481⟩,(R Z1206 u56 56),(R Z2141 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z703,Z4027,Z703,Z703⟩,(R u124 Z1436 124),Z2358,Z3274⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,Z887,Z1633,(R Z2589 u122 122)⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,Z1088,(R u37 Z1912 37),(R u120 Z2790 120)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z3961,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u57 Z1245 57),(R u107 Z2205 107),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z745 71),Z4065,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1496,Z2379,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z914,(R u101 (R u65 Z1704 65) 101),Z2630⟩,⟨⟨(R u65 Z415 65),Z3896,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1123,(R u37 (R u7 Z1973 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z599,Z3983,Z599,Z599⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u124 Z2265 124),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z777,Z4091,Z777,Z777⟩,Z1539,Z2435,Z3424⟩⟩,⟨⟨⟨Z267,Z3746,Z267,Z267⟩,(R Z992 u28 28),(R Z1791 u43 43),(R u120 Z2686 120)⟩,⟨⟨Z455,Z3918,Z455,Z455⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z659,Z4004,Z659,Z659⟩,(R u91 Z1388 91),Z2330,Z3232⟩,⟨⟨Z806,Z4128,Z806,Z806⟩,Z1563,Z2470,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,Z1603,Z2548⟩,⟨⟨(R u71 Z328 71),Z3784,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1049 u5 5),(R u101 Z1892 101),Z2770⟩,⟨⟨Z486,Z3945,Z486,Z486⟩,(R u120 Z1217 120),Z2145,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z710 7),Z4033,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2366,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R Z1654 u128 128),Z2594⟩,⟨⟨(R u71 Z368 71),Z3875,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1098 u30 30),(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨⟨(R Z567 u28 28),Z3966,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1268 121),(R (R u107 Z2221 107) u123 123),(R u121 Z3136 121)⟩,⟨⟨Z758,Z4070,Z758,Z758⟩,Z1527,Z2392,Z3375⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,(R Z942 u27 27),(R u36 Z1726 36),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z430 65),Z3900,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1127,(R u101 (R u71 Z1999 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R Z620 u5 5),Z3988,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1320,(R u37 Z2281 37),Z3193⟩,⟨⟨Z788,Z4099,Z788,Z788⟩,Z1543,Z2442,Z3432⟩⟩,⟨⟨⟨Z285,Z3754,Z285,Z285⟩,(R Z996 u28 28),(R u36 Z1831 36),(R u37 Z2703 37)⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,(R u71 Z1169 71),(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨⟨(R Z678 u30 30),Z4010,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R u91 Z1392 91) u123 123),Z2339,Z3236⟩,⟨⟨Z811,Z4133,Z811,Z811⟩,(R u91 Z1580 91),(R Z2486 u128 128),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,Z876,Z1616,(R Z2563 u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3817,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,(R u101 Z1899 101),(R Z2776 u56 56)⟩,⟨⟨Z490,Z3950,Z490,Z490⟩,(R u120 Z1223 120),(R Z2166 u122 122),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4054,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1472 u30 30),Z2370,Z3324⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,Z1659,Z2615⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,Z1106,(R u101 Z1938 101),Z2798⟩,⟨⟨(R Z571 u28 28),Z3971,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 (R u91 Z1276 91) 121),Z2236,(R u121 Z3143 121)⟩,⟨⟨Z765,Z4077,Z765,Z765⟩,Z1531,Z2411,Z3385⟩⟩,⟨⟨⟨Z158,Z3707,Z158,Z158⟩,(R u91 Z952 91),Z1755,(R u36 Z2657 36)⟩,⟨⟨Z441,Z3904,Z441,Z441⟩,(R u7 Z1135 7),(R u36 Z2029 36),(R u120 Z2888 120)⟩,⟨⟨Z628,Z3993,Z628,Z628⟩,(R Z1336 u122 122),Z2299,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z797,Z4114,Z797,Z797⟩,Z1547,Z2457,Z3437⟩⟩,⟨⟨⟨Z290,Z3759,Z290,Z290⟩,Z1007,(R u36 Z1842 36),(R u101 Z2729 101)⟩,⟨⟨Z465,Z3928,Z465,Z465⟩,Z1182,(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z685,Z4016,Z685,Z685⟩,(R u91 Z1423 91),Z2343,Z3257⟩,⟨⟨Z833,Z4139,Z833,Z833⟩,(R u91 Z1584 91),(R u57 Z2493 57),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4153,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u91 Z1590 91),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z316 7),Z3764,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1022,(R u37 Z1879 37),(R u101 Z2740 101)⟩,⟨⟨Z478,Z3937,Z478,Z478⟩,Z1196,Z2135,(R u121 Z2939 121)⟩,⟨⟨Z700,Z4023,Z700,Z700⟩,Z1431,Z2351,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,(R Z1630 u30 30),Z2570⟩,⟨⟨(R u7 Z341 7),Z3841,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1075 u69 69),(R u37 Z1908 37),Z2784⟩,⟨⟨(R u91 Z522 91),Z3958,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1235,(R u107 Z2200 107),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z736 71),Z4060,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1493,Z2375,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3660,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,(R u101 (R u65 Z1692 65) 101),Z2624⟩,⟨⟨(R u1 Z402 1),Z3885,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1115,Z1958,Z2824⟩,⟨⟨Z585,Z3979,Z585,Z585⟩,Z1296,(R u124 (R u107 Z2255 107) 124),Z3158⟩,⟨⟨Z774,Z4086,Z774,Z774⟩,Z1536,Z2424,Z3412⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3715,(R Z191 u100 100),(R Z191 u100 100)⟩,Z976,(R Z1761 u100 100),(R u120 Z2680 120)⟩,⟨⟨Z452,Z3912,Z452,Z452⟩,(R u7 Z1146 7),(R u120 Z2057 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4001,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u91 Z1370 91),(R u101 Z2317 101),Z3218⟩,⟨⟨Z803,Z4121,Z803,Z803⟩,Z1556,Z2462,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z4161,Z864,Z864⟩,Z1595,Z2537⟩,⟨⟨(R u71 Z321 71),Z3780,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1030,(R u101 Z1889 101),Z2758⟩,⟨⟨Z483,Z3941,Z483,Z483⟩,Z1210,(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z704,Z4028,Z704,Z704⟩,(R u124 Z1438 124),Z2361,Z3280⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,Z1634,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1089,(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z3962,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R u57 Z1253 57),(R (R u107 Z2217 107) u123 123),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z746 71),Z4066,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1497,Z2380,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,Z1712,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3897,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,(R u37 (R u7 Z1974 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z602,Z3984,Z602,Z602⟩,(R (R Z1312 u28 28) u58 58),(R u124 Z2268 124),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z778,Z4092,Z778,Z778⟩,Z1540,Z2436,Z3425⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3749,(R Z269 u5 5),(R Z269 u5 5)⟩,Z993,(R Z1814 u100 100),(R u124 Z2688 124)⟩,⟨⟨Z456,Z3919,Z456,Z456⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z663,Z4006,Z663,Z663⟩,(R (R u91 Z1389 91) u123 123),Z2332,Z3233⟩,⟨⟨Z807,Z4129,Z807,Z807⟩,Z1568,(R Z2482 u128 128),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,Z1606,Z2554⟩,⟨⟨(R u71 Z330 71),Z3786,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1050,(R u101 Z1895 101),Z2771⟩,⟨⟨Z487,Z3946,Z487,Z487⟩,Z1219,Z2154,(R u124 Z3098 124)⟩,⟨⟨(R u7 Z713 7),Z4050,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1469 u30 30),Z2367,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,Z899,(R Z1655 u128 128),Z2610⟩,⟨⟨(R u71 Z369 71),Z3876,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1101 u30 30),(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨⟨Z568,Z3967,Z568,Z568⟩,(R u121 Z1270 121),(R (R u107 Z2222 107) u123 123),(R u121 Z3137 121)⟩,⟨⟨Z759,Z4072,Z759,Z759⟩,Z1528,(R Z2404 u43 43),Z3380⟩⟩,⟨⟨⟨Z155,Z3690,Z155,Z155⟩,(R Z943 u27 27),(R u36 Z1727 36),Z2647⟩,⟨⟨(R u65 Z431 65),Z3901,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1128,(R u101 (R u71 Z2000 71) 101),Z2847⟩,⟨⟨(R Z621 u5 5),Z3989,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1325,(R u37 Z2285 37),Z3194⟩,⟨⟨Z790,Z4100,Z790,Z790⟩,Z1544,Z2450,Z3433⟩⟩,⟨⟨⟨Z287,Z3756,Z287,Z287⟩,Z1000,(R u36 Z1834 36),(R u37 Z2706 37)⟩,⟨⟨Z460,Z3925,Z460,Z460⟩,(R u71 Z1171 71),(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨Z679,Z4011,Z679,Z679⟩,(R (R u91 Z1393 91) u123 123),Z2340,Z3237⟩,⟨⟨(R u1 Z814 1),Z4134,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1581,(R Z2487 u128 128),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z877,Z1626,(R Z2565 u58 58)⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,Z1060,(R u101 Z1901 101),(R Z2777 u56 56)⟩,⟨⟨Z492,Z3951,Z492,Z492⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z720 7),Z4055,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1475,Z2371,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R u37 (R u1 Z1666 1) 37),Z2616⟩,⟨⟨(R u1 Z389 1),Z3880,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1107,(R u101 Z1939 101),Z2799⟩,⟨⟨(R Z572 u28 28),Z3973,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 (R u91 Z1277 91) 121),(R u36 Z2238 36),(R u121 Z3144 121)⟩,⟨⟨Z768,Z4078,Z768,Z768⟩,Z1532,(R u107 Z2414 107),Z3386⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3708,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u91 Z958 91),Z1756,(R u36 Z2663 36)⟩,⟨⟨Z443,Z3907,Z443,Z443⟩,(R u7 Z1137 7),(R Z2035 u56 56),(R u120 Z2891 120)⟩,⟨⟨Z629,Z3994,Z629,Z629⟩,(R Z1337 u122 122),(R u101 Z2304 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z798,Z4115,Z798,Z798⟩,Z1549,Z2458,Z3439⟩⟩,⟨⟨⟨Z293,Z3760,Z293,Z293⟩,Z1011,(R u36 Z1843 36),(R u101 Z2732 101)⟩,⟨⟨Z469,Z3929,Z469,Z469⟩,Z1184,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z688,Z4018,Z688,Z688⟩,(R u124 (R u91 Z1424 91) 124),Z2345,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z840 65),Z4147,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u91 Z1585 91),(R u57 Z2497 57),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4156,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u91 Z1591 91),(R u121 Z2525 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3775,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R u37 Z1880 37),(R u101 Z2742 101)⟩,⟨⟨Z479,Z3938,Z479,Z479⟩,Z1199,(R Z2138 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z701,Z4024,Z701,Z701⟩,(R u124 Z1433 124),Z2353,Z3267⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,Z882,(R Z1631 u28 28),Z2580⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,(R u37 Z1910 37),Z2786⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z3959,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,(R u57 Z1242 57),(R u107 Z2201 107),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z739 71),Z4063,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1494,Z2376,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z911,(R u101 (R u65 Z1698 65) 101),Z2626⟩,⟨⟨(R u1 Z404 1),Z3886,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1117,(R u37 (R u7 Z1962 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z588,Z3980,Z588,Z588⟩,(R (R Z1309 u28 28) u30 30),(R u124 (R u107 Z2259 107) 124),(R Z3179 u58 58)⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,Z1537,(R u107 Z2427 107),Z3415⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,Z982,(R Z1762 u100 100),(R u124 Z2682 124)⟩,⟨⟨Z453,Z3913,Z453,Z453⟩,(R u7 Z1148 7),(R Z2059 u100 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4002,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u91 Z1372 91),Z2325,Z3230⟩,⟨⟨Z804,Z4122,Z804,Z804⟩,Z1557,Z2463,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z865,Z4167,Z865,Z865⟩,(R u91 Z1597 91),Z2541⟩,⟨⟨(R u71 Z322 71),Z3782,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1032,(R u101 Z1890 101),Z2760⟩,⟨⟨Z484,Z3942,Z484,Z484⟩,(R u120 Z1212 120),(R Z2143 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z705,Z4029,Z705,Z705⟩,(R u124 Z1439 124),Z2362,Z3317⟩⟩,⟨⟨⟨Z61,Z3617,Z61,Z61⟩,Z892,Z1643,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z364 71),Z3873,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1092,(R u37 Z1915 37),(R u120 Z2792 120)⟩,⟨⟨Z546,Z3964,Z546,Z546⟩,(R u57 Z1254 57),(R (R u107 Z2219 107) u123 123),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z749 71),Z4068,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1498,Z2382,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3668,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z921,(R u36 Z1723 36),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z422 65),Z3898,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z605,Z3985,Z605,Z605⟩,(R (R Z1313 u30 30) u58 58),Z2276,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z782,Z4093,Z782,Z782⟩,Z1541,Z2437,Z3427⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3752,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z994 u28 28),(R u36 Z1822 36),(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z457,Z3920,Z457,Z457⟩,(R u71 Z1165 71),(R Z2086 u43 43),(R u57 Z2919 57)⟩,⟨⟨(R Z673 u30 30),Z4007,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R u91 Z1390 91) u123 123),Z2335,Z3234⟩,⟨⟨Z809,Z4130,Z809,Z809⟩,Z1569,(R Z2484 u128 128),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,Z1614,Z2560⟩,⟨⟨(R u71 Z331 71),Z3789,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1051,(R u101 Z1896 101),Z2772⟩,⟨⟨Z488,Z3947,Z488,Z488⟩,(R u120 Z1221 120),Z2156,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4051,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1470 u30 30),Z2368,Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,(R Z1657 u128 128),Z2613⟩,⟨⟨(R u71 Z370 71),Z3877,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1102 u30 30),(R u101 Z1936 101),Z2796⟩,⟨⟨(R Z569 u28 28),Z3969,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1271 121),Z2223,(R u121 Z3138 121)⟩,⟨⟨Z761,Z4073,Z761,Z761⟩,Z1529,(R Z2408 u43 43),Z3382⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3701,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u91 Z945 91),(R u36 Z1728 36),(R u36 Z2650 36)⟩,⟨⟨Z436,Z3902,Z436,Z436⟩,Z1129,Z2011,Z2858⟩,⟨⟨(R Z625 u5 5),Z3990,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1326,(R u37 Z2291 37),Z3204⟩,⟨⟨Z794,Z4101,Z794,Z794⟩,Z1545,Z2451,Z3434⟩⟩,⟨⟨⟨Z288,Z3757,Z288,Z288⟩,Z1001,(R u36 Z1839 36),(R u37 Z2710 37)⟩,⟨⟨Z461,Z3926,Z461,Z461⟩,(R u71 Z1172 71),(R u121 (R u107 Z2102 107) 121),(R u57 Z2923 57)⟩,⟨⟨Z682,Z4012,Z682,Z682⟩,(R u91 Z1421 91),Z2341,Z3251⟩,⟨⟨(R u1 Z817 1),Z4135,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1582,Z2488,Z3506⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,Z878,(R (R Z1627 u28 28) u30 30),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1067,(R u101 (R Z1904 u69 69) 101),(R u120 Z2780 120)⟩,⟨⟨Z493,Z3953,Z493,Z493⟩,(R u120 Z1227 120),(R Z2168 u122 122),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4056,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1478,Z2372,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,(R u37 (R u1 Z1672 1) 37),Z2618⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1109,(R u101 Z1940 101),Z2804⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,(R u121 Z1279 121),(R u36 Z2241 36),(R u121 Z3149 121)⟩,⟨⟨Z770,Z4082,Z770,Z770⟩,Z1533,(R u107 Z2415 107),Z3388⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3710,(R u36 Z160 36),(R u36 Z160 36)⟩,Z966,Z1757,(R u120 Z2674 120)⟩,⟨⟨Z444,Z3908,Z444,Z444⟩,(R u7 Z1139 7),(R u120 Z2051 120),(R u120 Z2892 120)⟩,⟨⟨Z631,Z3997,Z631,Z631⟩,(R Z1338 u122 122),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨⟨Z799,Z4118,Z799,Z799⟩,Z1551,Z2459,Z3443⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3761,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1018,(R u36 Z1844 36),(R u101 Z2734 101)⟩,⟨⟨Z472,Z3930,Z472,Z472⟩,Z1187,Z2122,(R u57 Z2927 57)⟩,⟨⟨Z690,Z4019,Z690,Z690⟩,(R u124 (R u91 Z1427 91) 124),Z2346,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u65 Z843 65),Z4148,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u91 Z1586 91),(R u57 Z2499 57),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3528,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z856 65),Z4157,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u91 Z1592 91),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z319 71),Z3776,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1025,(R u37 Z1885 37),Z2748⟩,⟨⟨Z480,Z3939,Z480,Z480⟩,(R Z1205 u56 56),(R Z2140 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z702,Z4025,Z702,Z702⟩,(R u124 Z1435 124),Z2356,Z3268⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,Z884,(R (R Z1632 u28 28) u30 30),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1080,(R u37 Z1911 37),Z2788⟩,⟨⟨(R u91 Z531 91),Z3960,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u57 Z1244 57),(R u107 Z2203 107),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z740 71),Z4064,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1495,Z2377,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z913,(R u101 (R u65 Z1703 65) 101),Z2627⟩,⟨⟨(R u1 Z405 1),Z3895,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1120,(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z598,Z3981,Z598,Z598⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u124 Z2261 124),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z776,Z4090,Z776,Z776⟩,Z1538,Z2432,Z3417⟩⟩,⟨⟨⟨Z261,Z3745,Z261,Z261⟩,(R Z991 u28 28),Z1765,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z454,Z3914,Z454,Z454⟩,(R u7 Z1149 7),Z2064,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z652,Z4003,Z652,Z652⟩,(R u91 Z1373 91),Z2329,Z3231⟩,⟨⟨Z805,Z4123,Z805,Z805⟩,Z1562,Z2468,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,Z866,(R u91 Z1598 91),Z2547⟩,⟨⟨(R u71 Z327 71),Z3783,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u101 Z1891 101),Z2762⟩,⟨⟨Z485,Z3944,Z485,Z485⟩,(R u120 Z1215 120),Z2144,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z707 7),Z4032,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u124 Z1440 124),Z2365,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,Z1644,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3874,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1097 u30 30),(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨⟨Z559,Z3965,Z559,Z559⟩,(R u121 (R u91 Z1265 91) 121),(R (R u107 Z2220 107) u123 123),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z751 71),Z4069,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1499,Z2385,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z924,(R u36 Z1724 36),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z424 65),Z3899,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1126,(R u101 (R u71 Z1997 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z609,Z3986,Z609,Z609⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2278 37),Z3192⟩,⟨⟨Z787,Z4094,Z787,Z787⟩,Z1542,Z2438,Z3430⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3753,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z995 u28 28),(R u36 Z1823 36),Z2700⟩,⟨⟨Z458,Z3921,Z458,Z458⟩,(R u71 Z1167 71),(R u121 (R u107 Z2093 107) 121),(R u57 Z2920 57)⟩,⟨⟨(R Z675 u30 30),Z4008,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R u91 Z1391 91) u123 123),Z2336,Z3235⟩,⟨⟨Z810,Z4131,Z810,Z810⟩,(R Z1579 u27 27),(R Z2485 u128 128),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,Z875,Z1615,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z332 71),Z3816,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1054,(R u101 Z1898 101),Z2773⟩,⟨⟨Z489,Z3949,Z489,Z489⟩,Z1222,(R Z2164 u122 122),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4052,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1471 u30 30),Z2369,Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R Z1658 u128 128),Z2614⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,Z1103,(R u101 Z1937 101),Z2797⟩,⟨⟨(R Z570 u28 28),Z3970,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 (R u91 Z1274 91) 121),(R u36 Z2234 36),(R u121 Z3142 121)⟩,⟨⟨Z764,Z4074,Z764,Z764⟩,Z1530,(R u107 Z2409 107),Z3384⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3706,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u91 Z948 91),Z1732,Z2651⟩,⟨⟨Z440,Z3903,Z440,Z440⟩,(R u7 Z1132 7),(R u36 Z2022 36),(R u120 Z2886 120)⟩,⟨⟨Z626,Z3992,Z626,Z626⟩,Z1328,(R u37 Z2294 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z796,Z4102,Z796,Z796⟩,Z1546,Z2456,Z3436⟩⟩,⟨⟨⟨Z289,Z3758,Z289,Z289⟩,Z1004,(R u36 Z1840 36),(R u37 Z2716 37)⟩,⟨⟨Z462,Z3927,Z462,Z462⟩,(R u71 Z1174 71),(R u121 (R u107 Z2106 107) 121),(R u57 Z2924 57)⟩,⟨⟨Z683,Z4015,Z683,Z683⟩,(R u91 Z1422 91),Z2342,Z3252⟩,⟨⟨(R u1 Z823 1),Z4138,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1583,(R u57 Z2490 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,(R (R Z1628 u28 28) u30 30),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z337 7),Z3830,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1072 u69 69),Z1905,(R u120 Z2781 120)⟩,⟨⟨Z494,Z3954,Z494,Z494⟩,(R u120 Z1228 120),(R Z2169 u122 122),Z3105⟩,⟨⟨(R u7 Z723 7),Z4058,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1482,Z2373,Z3328⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,Z908,(R u37 (R u1 Z1677 1) 37),Z2619⟩,⟨⟨(R u1 Z395 1),Z3882,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1111,(R u101 Z1941 101),Z2806⟩,⟨⟨Z578,Z3975,Z578,Z578⟩,(R u121 Z1280 121),(R u107 Z2250 107),(R u121 Z3150 121)⟩,⟨⟨Z771,Z4084,Z771,Z771⟩,Z1534,Z2418,Z3390⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3712,(R u36 Z161 36),(R u36 Z161 36)⟩,Z970,Z1758,(R u124 Z2675 124)⟩,⟨⟨Z446,Z3909,Z446,Z446⟩,(R u7 Z1143 7),Z2052,(R u120 Z2897 120)⟩,⟨⟨Z632,Z3998,Z632,Z632⟩,(R Z1339 u122 122),(R u101 Z2311 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z800,Z4119,Z800,Z800⟩,Z1553,Z2460,Z3445⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3762,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1019,(R u37 Z1873 37),(R u101 Z2736 101)⟩,⟨⟨Z473,Z3935,Z473,Z473⟩,Z1193,Z2126,(R u57 Z2928 57)⟩,⟨⟨Z697,Z4020,Z697,Z697⟩,(R u124 (R u91 Z1429 91) 124),Z2348,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u65 Z845 65),Z4151,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1588,(R u121 Z2516 121),Z3514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
