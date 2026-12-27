import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 7315529805) (lf 68727060930637)) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 14295802005) (lf 132507192107185)) (node (node (lf 7969714099905612644488) (lf 126455917625396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178115550791936065562) (lf 1135030266031145164) (lf 16980598971)) (node (node (lf 2617548835) (lf 139654083887216) (lf 2617548835) (lf 2617548835)) (lf 7084410014100092207262) (lf 130307766132901) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 909391) (lf 132507057823949)) (node (node (lf 1812127763) (lf 1245319) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 9076770979996205891734) (lf 811059)) (node (node (lf 1286173) (lf 12886425658) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 123710025195735) (lf 70927023825007)) (node (lf 6778298403) (lf 1859779) (lf 131407277777095) (lf 3277089))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (lf 8707709976289488437388) (lf 132506252353681) (lf 62129856897071)) (node (node (lf 46732801122309) (lf 11543969836) (lf 46732801122309) (lf 46732801122309)) (lf 103915996995749) (lf 136903762026649) (lf 8523800663)) (node (node (lf 4228112407) (lf 14228676692) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 106390194929471083827036192) (lf 1148555359906676926)) (node (lf 1026919682631049378) (lf 1630279) (lf 7584161893) (lf 3522861))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 8043744303020015894674) (lf 9372026984762097385646)) (node (node (lf 1237015) (lf 16912679036) (lf 1237015) (lf 1237015)) (lf 12953510069) (lf 15101288661) (lf 16712130777)) (node (node (lf 53328528777233) (lf 139652204838996) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705567) (lf 15772459235) (lf 3449251)) (node (lf 1035927981531652230) (lf 12101532535097922191368) (lf 16040960235) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (lf 10994736881380318601250) (lf 12249124497688531337228) (lf 68726792429613)) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1466419) (lf 47834326425623) (lf 8892402629997261095088)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 1135026967093543068) (lf 16846250171)) (node (lf 11476967587) (lf 106115691421873) (lf 1044961022799544484) (lf 3326231))) (node (node (node (lf 13221568645) (lf 3277151) (lf 13221568645) (lf 13221568645)) (lf 90671650296583557193433100) (lf 1958095) (lf 132507057627309)) (node (node (lf 10403111059) (lf 1572871) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 53332287348821) (lf 2023651)) (node (node (lf 10478020865789331144716) (lf 1572943) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 68723570860061) (lf 140202833862815) (lf 69826438225983)) (node (lf 3557072901) (lf 6778691653) (lf 8781695141208057757862) (lf 3227943))) (node (node (node (lf 1140924421) (lf 3539301) (lf 1140924421) (lf 1140924421)) (lf 3154468903) (lf 1728595) (lf 110621361574202983892762670)) (node (node (lf 99516339626131) (lf 1573016) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 6376087635) (lf 7986667575)) (node (node (lf 10805829787) (lf 16107724912) (lf 10805829787) (lf 10805829787)) (lf 139101174472861) (lf 123710025179345) (lf 70927023841377)) (node (lf 3691307043) (lf 1035941177349128326) (lf 136904835916005) (lf 3391797))) (node (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 48933972254741) (lf 70926084202605)) (node (node (lf 10256777031044682629126) (lf 126454307012636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711606425) (lf 14698586269) (lf 8523849851)) (node (node (lf 106113677910169) (lf 16644833376) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 15772442787) (lf 3514795)) (node (lf 3288653833) (lf 876621) (lf 16846250155) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 1679557) (lf 110016824881924623630434348)) (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (lf 3557187603) (lf 103367511405016791359471638) (lf 1007735)) (node (node (lf 102814874558611) (lf 13893025846) (lf 102814874558611) (lf 102814874558611)) (lf 7010609527555859234970) (lf 69825498701915) (lf 14020102025499227553852)) (node (lf 12013854883) (lf 869299194305052832) (lf 61029808365639) (lf 3326235))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 103915460059301) (lf 62128917192781) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834773) (lf 123709622509781) (lf 2056403)) (node (node (lf 10537361557) (lf 15033958496) (lf 10537361557) (lf 10537361557)) (lf 68723570745373) (lf 8265145767599913156766) (lf 115457138711704186097745982)) (node (lf 55528894275589) (lf 55531042021381) (lf 1908841) (lf 3457321))) (node (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 6107619411) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 1695896) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503578646) (lf 1794259) (lf 16712130743)) (node (node (lf 10671579287) (lf 14228774996) (lf 10671579287) (lf 10671579287)) (lf 7084401006900703232156) (lf 1859683) (lf 3195139)) (node (lf 6912663591) (lf 5436399625) (lf 136355080093924) (lf 3522869))) (node (node (node (lf 1302673) (lf 3539313) (lf 1302673) (lf 1302673)) (lf 3288702993) (lf 1531270608053633044) (lf 62129856716849)) (node (node (lf 118209782161559) (lf 16644407340) (lf 118209782161559) (lf 118209782161559)) (lf 16711688345) (lf 15101239453) (lf 8523833451)) (node (node (lf 123705863938201) (lf 131956697071716) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117047) (lf 55531981545509) (lf 3162383)) (node (lf 1333091880531165192) (lf 1794253) (lf 68727060930667) (lf 3342663)))) (node (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (lf 129205167022243) (lf 1679501) (lf 139104127639781)) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 122609976533143) (lf 1007715)) (node (node (lf 120409073868947) (lf 131953610063926) (lf 120409073868947) (lf 120409073868947)) (lf 9224218816401005428890) (lf 69825364451415) (lf 16980598973)) (node (lf 8338730055520019054755) (lf 811075) (lf 108203214755541699262988326) (lf 3522845))) (node (node (node (lf 188423) (lf 3539297) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 62128917192721) (lf 1957999)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 123709622509721) (lf 1728691)) (node (node (lf 4228128799) (lf 2031808) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 12987084341976450662480) (lf 140203773386943)) (node (lf 125906229502117) (lf 125907840311429) (lf 7584161895) (lf 3309867))) (node (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (lf 16040468655) (lf 14295916691) (lf 140203773485231)) (node (node (lf 117110136348821) (lf 15302066276) (lf 117110136348821) (lf 117110136348821)) (lf 12282388631) (lf 16846151899) (lf 16577781975)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 34638576148527) (lf 7181492323) (lf 3285391)) (node (lf 127005875298467) (lf 7046995977) (lf 7449976939) (lf 3473719))) (node (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 14295916693) (lf 111225898279995991999184944)) (node (node (lf 7896026205551422750854) (lf 13893009460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 16980287693) (lf 8255135803)) (node (node (lf 123705863905425) (lf 16644882534) (lf 123705863905425) (lf 123705863905425)) (lf 105015911309471) (lf 13134568224772871192612) (lf 3293455)) (node (lf 1333122667527831560) (lf 1925339) (lf 68726792478765) (lf 3457353))))) (node (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (lf 58827831894059) (lf 7315497029) (lf 68727060930605)) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 972894631594852500) (lf 132507192074417)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 94905178124557991190806554) (lf 1008926177527169180) (lf 17114816747)) (node (node (lf 2886000675) (lf 16913465468) (lf 2886000675) (lf 2886000675)) (lf 9371810785588483047582) (lf 128108474179749) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (lf 59926672416811) (lf 1712335) (lf 132507057823917)) (node (node (lf 5570224147) (lf 12080701492) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 9076798002144061472918) (lf 679987)) (node (node (lf 18143888236565) (lf 16644522042) (lf 18143888236565) (lf 18143888236565)) (lf 68723570860085) (lf 140202833862875) (lf 70927023726655)) (node (lf 55528894275619) (lf 1613893) (lf 128108608413863) (lf 3359011))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 1080987069898670284) (lf 69826572574767)) (node (node (lf 10182981046450943836164) (lf 12080840756) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12685058213) (lf 136904298930329) (lf 8523800631)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 139101174472885) (lf 12987084341976047943712) (lf 1148553160883421374)) (node (lf 1026919682161262724) (lf 6912925767) (lf 860261) (lf 3211569))) (node (node (node (lf 9887797112474236461060) (lf 3309935) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 30238650327059) (lf 17046896766) (lf 30238650327059) (lf 30238650327059)) (lf 16711606453) (lf 16980386011) (lf 16712016089)) (node (node (lf 1297054836638056464) (lf 125358687682646) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 69823216672815) (lf 15369789603) (lf 3457285)) (node (lf 3288653861) (lf 12101532535098593296392) (lf 16846266603) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 14027432133) (lf 59930162339885)) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (lf 3691421747) (lf 52232641372183) (lf 1085498367919390896)) (node (node (lf 10404368998033204142098) (lf 12886392886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 138001528610971) (lf 1135030265628426396) (lf 16846119099)) (node (lf 12013838499) (lf 12953575601) (lf 1062975421309026468) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307651620) (lf 1712209) (lf 139104127590605)) (node (node (lf 12013723795) (lf 1572999) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 5973401685) (lf 2023635)) (node (node (lf 10478020867438799912972) (lf 1695936) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 33538661785629) (lf 140202699612375) (lf 115457138711704186634747998)) (node (lf 6778429477) (lf 5704818693) (lf 9076843046387410583718) (lf 3375401))) (node (node (node (lf 1140924421) (lf 3359079) (lf 1140924421) (lf 1140924421)) (lf 4228243499) (lf 5839167571) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 1245251) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 6376087579) (lf 17114800375)) (node (node (lf 10805829783) (lf 2031683) (lf 10805829783) (lf 10805829783)) (lf 103915996946589) (lf 123710025113761) (lf 70927023743073)) (node (lf 6912532515) (lf 8486466157489704943750) (lf 136905372803303) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (lf 3288719405) (lf 1531272257522516036) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 131951865233436) (lf 87421443301523) (lf 87421443301523)) (lf 12953493657) (lf 16980336797) (lf 8389615723)) (node (node (lf 123708011454623) (lf 138553498501216) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 8634112179769926238370) (lf 3522821)) (node (lf 7046832167) (lf 876635) (lf 9224444023324234498218) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 15906480325) (lf 132507057873125)) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 119311441748167) (lf 974947)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 9224227824150620029098) (lf 69825498701911) (lf 1711438235534573628)) (node (lf 15235080355) (lf 565315) (lf 61029808136231) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 130304007577765) (lf 7584096337) (lf 9298240007368016167116)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 136903762043093) (lf 2056371)) (node (node (lf 10537361549) (lf 15302393956) (lf 10537361549) (lf 10537361549)) (lf 106115557187765) (lf 9371954918371161129118) (lf 115457138711701987074490430)) (node (lf 99517413499043) (lf 97926681115943859833552900) (lf 62129454243941) (lf 3522857))) (node (node (node (lf 79174032212100) (lf 3506535) (lf 79174032212100) (lf 79174032212100)) (lf 7449600047) (lf 5839151123) (lf 140203907735727)) (node (node (lf 117108257235077) (lf 14228324436) (lf 117108257235077) (lf 117108257235077)) (lf 11437512780695877238806) (lf 2056411) (lf 17114783975)) (node (node (lf 12819095707) (lf 16107823216) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401697948) (lf 6913040483) (lf 3227907)) (node (lf 56628540203047) (lf 5973270537) (lf 136355549880550) (lf 3359031))) (node (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (lf 7583703085) (lf 1531272257522401300) (lf 70926084186161)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (lf 105565331554456) (lf 16980385997) (lf 8523833435)) (node (node (lf 106113677893777) (lf 16644866148) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117039) (lf 13134568226422340206660) (lf 3211535)) (node (lf 1333122667527847972) (lf 1925325) (lf 62129722712109) (lf 3375433)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (lf 837765199746654370) (lf 663631) (lf 130307900350637)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 9076798002144061571270) (lf 1007699)) (node (node (lf 981871590655615122) (lf 16644489270) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227823600260169882) (lf 69825364418591) (lf 16980484285)) (node (lf 1351717) (lf 1614019) (lf 108203214782563847118569510) (lf 3522847))) (node (node (node (lf 319495) (lf 3228003) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 29139004465157) (lf 2031623) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 136903762043033) (lf 1126035161941164210)) (node (node (lf 6375612447) (lf 16913006716) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 12986944728738332016672) (lf 1148555360443678942)) (node (lf 125905692565637) (lf 125908377182341) (lf 7584161895) (lf 3326251))) (node (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (lf 11745452199) (lf 14698602707) (lf 140203773452463)) (node (node (lf 6641530511650192507012) (lf 15436284006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819292311) (lf 14967070875) (lf 16577781943)) (node (node (lf 14966841503) (lf 131955623329876) (lf 14966841503) (lf 14966841503)) (lf 34638576148511) (lf 6913024035) (lf 3293443)) (node (lf 819750800901554310) (lf 7047159817) (lf 7315742763) (lf 3506487))) (node (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (lf 132503030849709) (lf 117112149942421) (lf 111225344864161882050265136)) (node (node (lf 10268893333) (lf 116560312827956) (lf 10268893333) (lf 10268893333)) (lf 34638576050203) (lf 14295867549) (lf 17114833147)) (node (node (lf 123708011454617) (lf 139653412798566) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866551) (lf 13134568226422339960868) (lf 3326223)) (node (lf 1400875) (lf 1053962173398220994) (lf 68727060930661) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 5167947789) (lf 62129722466349)) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (lf 132504104607889) (lf 1761367) (lf 1085498367919587536)) (node (node (lf 32437673631771) (lf 16644472884) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559979) (lf 1135030266031145116) (lf 17114816731)) (node (node (lf 87650737709102135901454371) (lf 17047683198) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9371806279240076607646) (lf 1062977070778040516) (lf 3227927))) (node (node (node (lf 78582687194285503361908741) (lf 3490139) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926403964965) (lf 1695943) (lf 139104396091597)) (node (node (lf 82814444134824463330082835) (lf 12214255623) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388643) (lf 9076798001593970114710) (lf 13651140118577370775602)) (node (node (lf 10477894764999764770828) (lf 1572931) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 33539064438813) (lf 140202833862871) (lf 69827243663455)) (node (lf 3557138469) (lf 5704884293) (lf 9076870068535266394310) (lf 3391779))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 1008921229322190992) (lf 110620845065368920025317422)) (node (node (lf 86321931657363) (lf 12215058486) (lf 86321931657363) (lf 86321931657363)) (lf 12148056213) (lf 1008925627905638552) (lf 7986798679)) (node (node (lf 6375858207) (lf 15301640259) (lf 6375858207) (lf 6375858207)) (lf 106115557073053) (lf 15101321425) (lf 9408965512754617893054)) (node (lf 1026919682631049348) (lf 98531217821735768159698950) (lf 925801) (lf 3309873))) (node (node (node (lf 95117487743109) (lf 3375473) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 48933972369477) (lf 1974385)) (node (node (lf 47832446984211) (lf 12886179868) (lf 47832446984211) (lf 47832446984211)) (lf 12953510041) (lf 15101288605) (lf 136905708339416)) (node (node (lf 1297089471455674384) (lf 16644751446) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 69823216672799) (lf 15772475619) (lf 3482023)) (node (lf 2617548809) (lf 12101532535098593280008) (lf 15906726059) (lf 3244351)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 1712333) (lf 68726792233005)) (node (node (lf 14026940557) (lf 3506557) (lf 14026940557) (lf 14026940557)) (lf 3959857203) (lf 103367511432038939215151174) (lf 1085498367650955440)) (node (node (lf 10404369013426501148690) (lf 12214362166) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 102816351084699) (lf 1826911) (lf 2072701)) (node (lf 15235063971) (lf 12953575585) (lf 1062977070777794724) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 6510223437) (lf 139104127590573)) (node (node (lf 14161207443) (lf 1597575) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 6510288983) (lf 2023603)) (node (node (lf 88521223397517) (lf 14228652116) (lf 88521223397517) (lf 88521223397517)) (lf 68723570810925) (lf 140202699612319) (lf 115457138711704186634747966)) (node (lf 6778298373) (lf 6778560517) (lf 9076870068535266164902) (lf 3408169))) (node (node (node (lf 73733) (lf 3408231) (lf 73733) (lf 73733)) (lf 7449468971) (lf 6107603027) (lf 140203907735787)) (node (node (lf 86321931657349) (lf 1597592) (lf 86321931657349) (lf 86321931657349)) (lf 11437260579116744491030) (lf 12765696389844703002650) (lf 16712130791)) (node (node (lf 12819112095) (lf 2031811) (lf 12819112095) (lf 12819112095)) (lf 139100905971885) (lf 15101272273) (lf 70926889525345)) (node (lf 3691372583) (lf 5436399685) (lf 136905372803301) (lf 3473717))) (node (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695688749) (lf 1531272257522515988) (lf 62129856946225)) (node (node (lf 118207768879251) (lf 16644276252) (lf 118207768879251) (lf 118207768879251)) (lf 16711688373) (lf 15101239501) (lf 8389615707)) (node (node (lf 88521223381137) (lf 139653010145376) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405471) (lf 1876069) (lf 3547567)) (node (lf 7046750217) (lf 12175328519692063703106) (lf 1941613) (lf 3342661)))) (node (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 13758931085) (lf 139104396091627)) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 122610110881991) (lf 974931)) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029082) (lf 53332690001951) (lf 1711436586065690684)) (node (lf 12013887651) (lf 581699) (lf 108203214782563847118798918) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739076749) (lf 6510223377) (lf 8855504637150434525356)) (node (node (lf 29139004465171) (lf 15301640199) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125476) (lf 119311441764505) (lf 1859795)) (node (node (lf 6936696433977169445004) (lf 15436611686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187757) (lf 9371950412022486253726) (lf 115457101795695841518534718)) (node (lf 125905692565667) (lf 125908377247941) (lf 7047274597) (lf 3195179))) (node (node (node (lf 83572078723204) (lf 3539303) (lf 83572078723204) (lf 83572078723204)) (lf 11879702695) (lf 14430150867) (lf 140203773485287)) (node (node (lf 99516339626117) (lf 14362542166) (lf 99516339626117) (lf 99516339626117)) (lf 11437512784544503480342) (lf 1794203) (lf 17114783959)) (node (node (lf 14966579355) (lf 2031695) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 7181475939) (lf 3252619)) (node (lf 88859811120685952352403462) (lf 5436383241) (lf 136355549880548) (lf 3408183))) (node (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (lf 7583703057) (lf 119311307530437) (lf 62129722499121)) (node (node (lf 6715326495144419672198) (lf 12886376500) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136351657132184) (lf 15101173917) (lf 8523833403)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 13134568226422340206628) (lf 3244303)) (node (lf 1333122666856742920) (lf 1794243) (lf 68726792478821) (lf 3408201)))) (node (node (node (node (lf 1409392645) (lf 3473751) (lf 1409392645) (lf 1409392645)) (lf 1053937981860438178) (lf 647239) (lf 139104127639725)) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 8191327264458147414166) (lf 1007667)) (node (node (lf 981886983952629915) (lf 138550679928886) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 105784551419033653416149022) (lf 139105000063164)) (node (lf 3020202019) (lf 1630403) (lf 131407277777123) (lf 3178785))) (node (node (node (lf 581639) (lf 3342691) (lf 581639) (lf 581639)) (lf 8707709976289488486540) (lf 123709085556881) (lf 69826572574827)) (node (node (lf 46731190509573) (lf 2031751) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136010772) (lf 136904298930389) (lf 2023543)) (node (node (lf 2080595991) (lf 17047224446) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 12987084341976450662432) (lf 1148555360443678910)) (node (lf 125906229436549) (lf 954875284410613892) (lf 860263) (lf 3440941))) (node (node (node (lf 24740957888517) (lf 3211631) (lf 24740957888517) (lf 24740957888517)) (lf 12819226795) (lf 14430134419) (lf 8855513644349823500462)) (node (node (lf 7822230220957885309074) (lf 16107372656) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015642841255) (lf 14698569883) (lf 16577650871)) (node (node (lf 1318945) (lf 16644735060) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 106993846205060452603936802) (lf 3326211)) (node (lf 1035923583015338118) (lf 12101532535098593296452) (lf 7449960491) (lf 3522871))) (node (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (lf 132504104607919) (lf 14564368581) (lf 111225898279995991730552880)) (node (node (lf 10805780631) (lf 117659824472116) (lf 10805780631) (lf 10805780631)) (lf 94905178124558541550665770) (lf 16980287645) (lf 16980599019)) (node (node (lf 123708011454609) (lf 16644964464) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866543) (lf 128108474425541) (lf 3490065)) (node (lf 32438747504683) (lf 1679437) (lf 62129722662989) (lf 3539273))))) (node (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (lf 10994736881380318609451) (lf 7315496973) (lf 68726792429645)) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (lf 1080969475564880016) (lf 52232641470487) (lf 1085498367919587504)) (node (node (lf 32437539397651) (lf 139650057355316) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648939) (lf 1135030266031079580) (lf 17114816699)) (node (lf 11208532131) (lf 12953575613) (lf 1062977070778040484) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3244383) (lf 11074084997) (lf 11074084997)) (lf 59926672416781) (lf 1827023) (lf 139104396091565)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 1777753) (lf 2056439)) (node (node (lf 10478020867438799962132) (lf 1597632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723570860077) (lf 123710025162911) (lf 69827243663423)) (node (lf 6778363941) (lf 6778626117) (lf 9076870068535266394278) (lf 3211559))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1080978823360118928) (lf 110621361578709332567638062)) (node (node (lf 117108257235091) (lf 12483493946) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 1794139) (lf 7986798647)) (node (node (lf 86441664369572614550798358) (lf 16107044931) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472877) (lf 15101321377) (lf 70927023841393)) (node (lf 1368103) (lf 963883583311200390) (lf 132506789404901) (lf 3375413))) (node (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715651750) (lf 46734814781461) (lf 62129856946281)) (node (node (lf 47832447049751) (lf 117658213859356) (lf 47832447049751) (lf 47832447049751)) (lf 16711688375) (lf 16980336853) (lf 2056315)) (node (node (lf 106113677910173) (lf 131956428636256) (lf 106113677910173) (lf 106113677910173)) (lf 11732696719070832476190) (lf 15504007331) (lf 3490053)) (node (lf 7046750245) (lf 745549) (lf 16040943787) (lf 3277119)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 15906513101) (lf 110016382146554406048989228)) (node (node (lf 11879456905) (lf 3539325) (lf 11879456905) (lf 11879456905)) (lf 3557187619) (lf 103367511432038939215151126) (lf 1085497268139327664)) (node (node (lf 102815008792731) (lf 13087719478) (lf 102815008792731) (lf 102815008792731)) (lf 138001260044443) (lf 53332690034775) (lf 1711438235534573676)) (node (lf 11476983971) (lf 12953559217) (lf 1892455) (lf 3293467))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 97318390292645) (lf 7583965261) (lf 130307497500845)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 6510288981) (lf 2056419)) (node (node (lf 10805813403) (lf 14362869846) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 140202699579551) (lf 115457138711704186634616894)) (node (lf 55528894341157) (lf 55531042086981) (lf 9076870067985174806694) (lf 3424553))) (node (node (node (lf 139273) (lf 3424615) (lf 139273) (lf 139273)) (lf 4228243495) (lf 5704933395) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 1245263) (lf 99516339658901) (lf 99516339658901)) (lf 11437512784544503578662) (lf 1827035) (lf 16712130775)) (node (node (lf 14966595743) (lf 16912449603) (lf 14966595743) (lf 14966595743)) (lf 139100905906333) (lf 1013431976446263456) (lf 3162371)) (node (lf 6912598055) (lf 4765294601) (lf 131957033582820) (lf 3506485))) (node (node (node (lf 9961593105864873607174) (lf 3506545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7583703087) (lf 12544182333624451366932) (lf 70926084202545)) (node (node (lf 118208171548823) (lf 12886310956) (lf 118208171548823) (lf 118208171548823)) (lf 16711590041) (lf 16980386005) (lf 8389615675)) (node (node (lf 106113677893785) (lf 126459138850916) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117051) (lf 59930162520101) (lf 3178765)) (node (lf 3288637449) (lf 1679555) (lf 62129722712165) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (lf 129205167055019) (lf 1941709) (lf 132507057873069)) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 122609976631447) (lf 974899)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150619963546) (lf 69825498701855) (lf 1711438235534458940)) (node (lf 15235113123) (lf 680003) (lf 108203214782563847118798886) (lf 3490077))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 7583965201) (lf 9298240007368015970476)) (node (node (lf 46731190509587) (lf 16107044871) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136125460) (lf 136904298930391) (lf 1859763)) (node (node (lf 2214846487) (lf 16107700336) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 1843297) (lf 140204578693311)) (node (lf 125906229436579) (lf 117111747289221) (lf 7047274597) (lf 3244331))) (node (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 14698586323) (lf 131407411994799)) (node (node (lf 117108525670533) (lf 15033630816) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730988573316399126) (lf 14967070931) (lf 17114783927)) (node (node (lf 12819095703) (lf 2031823) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 6778806307) (lf 3260675)) (node (lf 127005338427555) (lf 5973254153) (lf 1925227) (lf 3424567))) (node (node (node (lf 927837191354318982) (lf 3424627) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914795126800) (lf 14295916741) (lf 111225898279995991999184976)) (node (node (lf 7895918115861830975622) (lf 13087703092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136352328220824) (lf 16980385949) (lf 8255266875)) (node (node (lf 106113677861009) (lf 131956831289446) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309487) (lf 13134550210374361710628) (lf 3260687)) (node (lf 1333122667527847944) (lf 1925315) (lf 59930565189677) (lf 3424585)))) (node (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 778319) (lf 139104396091621)) (node (node (lf 1812111379) (lf 1245191) (lf 1812111379) (lf 1812111379)) (lf 12148170915) (lf 9076798002144061571222) (lf 811091)) (node (node (lf 981886983952621714) (lf 139650191573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504365) (lf 105785658223678075989245982) (lf 2089087)) (node (lf 3557072931) (lf 1728707) (lf 135805726957799) (lf 3211553))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (lf 8707709974640019669132) (lf 132505178579089) (lf 69826572574823)) (node (node (lf 46732801187861) (lf 10470227996) (lf 46732801187861) (lf 46732801187861)) (lf 12685058227) (lf 123709622493337) (lf 8523800679)) (node (node (lf 6375596059) (lf 14227767363) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 12987084341976450596896) (lf 1148555360443547838)) (node (lf 810742502000967812) (lf 1026932878448541828) (lf 7584161893) (lf 3457325))) (node (node (node (lf 42333143932933) (lf 3244399) (lf 42333143932933) (lf 42333143932933)) (lf 16040452267) (lf 14698569875) (lf 9372026984762365821102)) (node (node (lf 7822230220957885309060) (lf 2031768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9076653868811560468630) (lf 16846119067) (lf 16712130793)) (node (node (lf 53328528793629) (lf 138552693194836) (lf 53328528793629) (lf 53328528793629)) (lf 69823216705583) (lf 15504023779) (lf 3350935)) (node (lf 1035927981061849222) (lf 12101532530699875680264) (lf 7181459499) (lf 3359035))) (node (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (lf 106114751766673) (lf 119311307415701) (lf 111225898279994892218925104)) (node (node (lf 14563877013) (lf 125356405981236) (lf 14563877013) (lf 14563877013)) (lf 94905178124558541550665754) (lf 16980222109) (lf 16980599003)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 130307766132933) (lf 3358995)) (node (lf 32438613270563) (lf 5436448837) (lf 62129722662957) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf2575c32f017e2baa251c1d10c7e166a24ec49d0d56128a58fc6e90e252c76070804702012c6e13782750e9f0d9c3a7806e8eef21843bb4a63887209d433e43178c9e298c5044311862e1acc1884b1985162a02515c4d5162e04d40348a2a962f134c26a8314962b1ba41458aea96271ba43974b11866a2c3e1b7839093ab224c4ea4b0d82421422585c0e105a52c2615c8b078f3207ca582ca790f320ae2233c69f08ce15da581c0ed093d2c06225846c95e72bcc17f47cb8dd21f2a57fc35715fb18e43964afb89a2133c24d4af986ae2a0257bcac70ec20ad23a1c28b13751d063a186a70e812bd6349857495e7040c09a4af18e261a6c2354aef87f21402285c4330cfd141628583f10a092bb634b869515a92bae3e582b695d3038424f4a578abe28223e5c7cb14ae1c4a573c0e10a1a127a572c55f0ac2198a571c5e704392b86146832305752b7e228850f09192b7605f816294131b4c32785a49037282440d45e58d620e7c38e84d10bc92b6e25084a308b614ca56cc99f11052b5e4cf87aa95ab0adc569c9c308d9201e40383ec86770a7419d82c695a306ac2e081f8959f154c2db8a79154a15d2566c28b05a52b2e21a83e295930c8c5104ac78d3a1a8438a8ac5908a15d2561c5590ab62632560c69b08d92afe14587e6957b06ac55dc28b05712ae619189a895470ea455147b185721a8c23647998f321ec255bc711156b277433f4ab387861662558c27f04f201da557c8450ae5286e387884594362112556c5fb0e211dce3b9806e95570bc44c247658eca1ec2554c0ed01611ebe43e87ae954f171c2c3480190020fb2552c8410f592a8e2a98572954303c42504a9f875216fc2bd4a9d817e2a5a54dc5770d3e11ba54bc4af152d2a665488984940f0ea45034a97875211ca54ac6fb1527261449e8a9185e2238a547c3a308e5200e1da858a8eb30fb43ac8802951b01ac1204a8b839a0d6416747618f961f343b087651112211438a86990ae92a2625d89f8950b0c7c5424a87867e084c11f4a85851a26ea541c5c508660f8a540c6c703a20b3a53fc1ab0af529f601c803b05a529ee2ba86990e2129e62db81d103e529de35d831b08ae054408d4a3383a216f40fa48178e3a104451941c59126205a0e0c1c1000e07123f3c32d0569179620b85e507f51e0626a811a8e9f1ddc43087e681870004061874f10fe1e0253ac64d14e718543424a718c9615942d24a6f8a42116c24d4a6d83360ad2535c7d3110529a63098a678ac21612532c0d30905298e357873c944f1bec5134a61850a09f403b4a5f8aa615d252ec8810ea1296e374871094b326ac3884a5790fa222252ac5e10cbe099412f83128e67055426d8532891f112c24747318e661a443984a538dea0bf2528c6970d3a1cba527c577149b266415a4a4b920a06ac4b94a4982de05c44984a479112203e43e880e948b1b0c1ae82d094871a7438947978f2e01dc087837906291e5e1058796948318fc33b4a3f8ffe0fb23cbc37706251da63b4879686ff0df41bf8076947b24cc30f89369477149436a873e9473083c18c4a1586d6285251bc5130e5d28d6114822d0bb60822519c6fd0dfe0fea518c37306ea01da4f7c74d0a85212e4f7884a945f1b2c3724a2d93860aea515c2ab05520052514c55f0b091e4e4438792944f193c39e4a258e0e0c6a511c6e90c121c42510c6ef0e250f2e36686cf0795287e3548586943b1a9c18a4a11845a28443884a1b90da222a50cc3710dae1cf250bc9990aed28561b68076942721144368810829b095c0a680768f331d943e6476d8eda1e62508c88b0f7f21b43df4a0f8cfe15ec506c8671083221c4204a0b8c4e1c72504c761106127ee35a856313f6120a503c44b08dd281636a849e94070cbc38a4a018aee154c49a478b8f0622043c549e18f9621f43de480d93c220324ffc62d0e391ed644087b493fb0a7418c4941928200524fdc0c70029210e43e884293f31b342e486e493ef1cac448882c93eb10442c549f38fa61eaa4f8c155023527be449886493db01bc1f6877311021ffa4f5c3f90a0d11d635a84750b1127a62e686e493cf1bec38e4835906e20d24f2c5830905278e29e8885910a2786443882e93bf115425049dd934e219a4edc89110c9213e43e884e8fbb1db43ee4891912622424ecc84f10fa225a4ebc7010d752756425859693a7225c3ebc87d0fad274644b89cf90fa206a4e6c4570d75272e0e885969393188c1418241011a1a3a3e8c76d0fa1271e22a849a938b17b438848738d4a1c4c43988931105270e40987ce938321cc35240d981b20b1a4dfc6c70b2e1a8416947f180ce09023bdc7f10ebf01bc3af877a937b019c03b49bb834a0ad24dcc32d136f06bc15a49b58b9a26d20dcc6230372161a4dac6230b0d26ce0d582b493630a344d7c715135b0adc4d5c9891111204e3b4881293530a3415b421f848208f40c4821e934f221c44249a588be1aea4d1c6c70aa6069c0e885750b2e268641f899f9126212a3e9c8930fa52676000806f0ea222043b9475580021d4e3aa8752933715d44ccc7cd132f21b4422499588b612924c9c28b056d26461b8837b06a1263e443880c931b00041f6875310f620024c5c3430e3926263b087ca930f1bbc38847c9910e1f22184c33d061208f21fbc3f70029074e0e986410b2d) (q (ReplayFast.packedGroup 6 0xebc3fd4b978c72169a5cac79b0b292e4e3d187cc972318fc35f872a971f17bc2aa8574971b11342364b8b8c7a17bc33c4b8984a20752143c07500e20a1a4edc9db0cf12e1e48982e7125910960048424970b041c1804b8385ce246259ec92b16792e061e086390b492dfe3cd87cc96fb154c2db857496f721043fa48f98c5618643f4c8f90fd124460d38574901324440098009002220225bcca0d0cf102b605686ba96ef09cc4774b758dea28da5b9c55f0b92161a5b8c6f516c52dbe2d285ab04c6197a5b6c0b9018226324e8c72b13a212325b5c2e71191283e13985ff0866283a5b4c3a90aed10d621a842d16b52d9e31e87fa96cb157c3bf87a30cfe19f42f686390b0a16941d183c107b928de3608a3696c71afc31f872c96bb1b1c0e885b716b92d863fb886896bf07445aec5530b312a6e2e183a9153528960048a2496b7144428b89ec96b307fc2ad818496af09c402d822c96ab113c23647e98026004400487e896a70ea42e1857a967b004c008800910092cc63d987fc96231b0c0e68643059e2c3e4e9872c95cb17fc54f4ac38d5e1cea2eec5dd000300043dc82048f170284085878b01d12a1e0098011104510960098424947f20a42234a2b8d961cfa512c0130022207a50ec1fd13392536139867e8ef71ebc434441d883a1dec1ca49498b92157c4a1c5890b0e104e209805292831b34493c5cb0dc9022602d84350111243e36182ce91ef054405480f8919b0cf40338236917319542b285ea8c670eec0198633048122ce1078b3d002522c61558b31002122be1558b1709f604440088709062922b61458861056e229e3e487d49147127424f86d90789224e2b086ba910f0a8c1bd8a2491030aac15483f490ff0a3c148875490771c2c41d831486f3043c1bc831090fb0a8c1bd887b8e0e0c4a43cc33504f209fc43a48778d5a2872075c2ab08b203ac08b80b090eb285403b810f0621214626a870b10a221b6154831890d71ac4241486185160b4242bc28b059d214638583f510760aac18c45a98b521aa42d6483b82320fd2212c011084920de11e82370c2e188c0098009038520ae4958213001224ac107821300222012412c33d14551e5e19e8796802b22e400a48239142209240fc8bd10452026453881e900b22ac40447e991462012212c8b112810fee45987e8879322bc1fd439d808a0e721dec42507790f1e21283c6878b10941e44395883a0e541e243fb915a0fea009c01307f5002600483fa802300441fd401592920052412c8cd0029208e4a68014903f243c00a4809924e0052402c8f700291fa64a1801487eb0fd400a439d873a00521cfc39f00290fbe1f7801487370e6c00a43a1874200523aec7e90eb91eee3f487ba8f231fa43c847898fd21e221f6c82b07d901be415806e800320ac000478f90561e3a3abc8610ead157643d855c8f5321ec3d4478590f61e123fdc881147d1d4644087508fd7220442b476b90fe1daa0a3c7eb028d00963f580248f671fac3d947c18fd61f023bec87d0ef91fde43e87f68ef3221c3bc4771910e1dc23f0c8870fc11dd641b8774811320dc044475b906e1d6a3fcc837103d1e9641b87fa881321b4204476390da1d8a3d1c86d10d51e6e43688508eff21b43fc44cd912613320c2c8930309029644980a48d4b21e4352477d90ee1a923bcc8750d49157641d855c899b208c2664775904a1332204c80908110fb640283ec830b1e8c0c247718f4a06120a3c79b028d02963bf80a481131df4044406f8ef201ba3b5c77100dd1d9e3ba806e804b1dac01247638ec600923adc767004900063ad80008eaf1d5c000475d8eba00021e6c4ad079928ae1fa8a2a948b2914587479785461e5a322c4210c8929561cc8ac2902f0e6c40b4429885229524fdc3a113f5268e2db89a283a71b1c0e94a4585022c4232ec61d150d19261498a4483ab00ec0ea455d87321572323c4210c8d147e21086488a3b107c28f4447883e14721d9c39307650f1601e83c481d300e407443cb88522b921dec39d0795014e1cd83bc807f00fc02944238846111a222c4230889110e211844281ef010407b40f9808203e207ac04101e9078602181e083bb010c0ee4533885219720edc04303b5109e213853288c30e7c23043bf87360efa32fc4290cbd198621486608ad70e842b54535884e14d2298c4270a610f1e1ce83c68cc710a433141df8086077a1e4c39d0791015601f805495c7097c5714733884e1cca5a8c63f169f154c2cb4b4d95821c4a3bbc77700dd2976074800114ba1e0a5a5c291051e06a43aa47518ea200025a4c0e109412d1e10882388fbf0bf40fd8238829b224c3ef4093812605325a2c8890e292d0e350857496831a8415c49c19126270213dc28304f601da41ec0010aba1d743f4883c967f083c1894b3d8e120c4a3ffc21103311d4e060810b00021d4c3c6464587da19143ff888110b92cee24f86b50b4d2ce626984cf0e7d2cde20b841904792cd635a86b10bd52cce1518b318e12084c1894b2f8c9a1cf2596c1ab11b12cae20684170d152c9e311858c961f0cdc5938b0e8a37064435d45198a3614644f64b2988ce11aa593c70706de0cdc13e8a61021e0c4418a86ad05522b8c39e4b258c9e1a1a591c04f0f390f3629c83cd09191e7603781630ee221fc3ce438580e601c41c24b218caa) (ReplayFast.packedGroup 6 0x97410e4ccf86e63336329873c999717ec33a4cc98d862ea43b985170e5d19d62a985b30ae919c63a686e90a2619d45fb86710cda316233ac8951136269c41a870f0cea14e2661c5fb0dd2330a663c6bf16a1330e38786bf198533161538804998718fc441899f1983154c2d98596902f0e5c1c9847082a3187c40b871d0d5e162a07bc15101ed080e40082030ecd2d362d183c49687210c5a182ba92db1f3c4c4881311122d324b5c2a50739259e4b6896b0e8e259a65fc005001e070a65ec0bf11a532ee197893a99731f244d382b50d3a1c52406c80d0a7129061e186c1095a144c52086990d3e274265bc9570c3218ac5124cb592ae189430a8a2484c309741308198976b1c1436a8bb499670c9417f4cb18026004400483c9055a2e921a5cac10e1d03661a580d8995f10cc29c4bc78aaa2f1a656c63f0b2d32ae07886dd195312d44ef4ca38da6328a521c32f14860ad2653c5110a7132963268a1896832d042bb4ca38cb60dcc39e47a98f521d9a650c2470486165a513c6d3144d327e05a82b6993b0ad435085769937068c3aa4c99816a1d4264bc5c71451324e0b98c92992b192c2b285a69927059c03b406d826a10640364a578b8e295a491cc23124532465e5848c991f2a040e886a10b2d323634c871498f716cc63d4c8b839a07244ce4c8982b203d2643c2810c4616142c3868f0376102c0294c858fa6267c169859901c20f042504c838e8e1caa63ecc0f0b3128263638821103a1f743cd82d30d4216622d6c1d118fa2d8a18bc64f062e28242d68567190309840ed4c7f899e109a63ec9d305a9276e4ed872c98f72d8c31f89da961f1b0c2d585a5038e18e4587885696f715cc5bd83dc98e71bb456f8c730e2531e6355848298ef1bb43894c758d8e074451983cf0b31037e38789dd01bd307e441869f183d31ce4d388189037206c29c4c718a2a143c4f64bff8a1a2ffa637c273156931b65a182b494bf17ec0d58a5e956b2ad438b4c6b8ae631a634c870e98cf1d1c52d4c658b8206ac0f94c638b76190433e4c618be21bac3884b4b857a2d2c15b49e393c61c4a62fc4330b72037a5b0c04f086e31745b0867c909716e41e18641109531762dc83c307c5316e41a83cd08d531663878885910a14e240dc81b09192d462d98b5098af0a9436d81d905bd31562b185890b0e18ac029454188661502629c4a10936056405380f498a30f0c2cd4c418abe0fcc30c876f96e61dae620858480c71dac3b78062901b20342354c4b8de2312a627c44b091931364cf87f298971bcc4f64c498aca1aea623c6f30e55311634f8578988706ac5be4c418066014a61cc5b50aa630e261fc3c30b29212e425867c987b10cc2e2867c98770a2c4d9484b9096165261cc819103a21043bf879b0aee0f840f2859894831654429884f0ff2225c246869b17ed037e3a58a4081bb037400280de986f112c236848d131e206261ac1d1161130ce509846a986311c434f8576985f16ec0e8863f05a6303c2cb4c2d88aa1aea615c6cb0df61aea614c61f0e3a205c3578584984f10442c64c2593a62d8a5ffcbff0e75308e46382f1124130860da81bb07ed307e4cf85988f0f038428688a28eaf0b4c167875702821e1c0744c1d93860ada60dc6cf0966271a60cc3a90b862a5c509857a982f096c60b4b3f85522cfa60bc18f0439305637285cb0789304e1458b0898230744540859b181f1e6c3ec4c0d815603e25e9c19103b5114e2fb8bd288a31144229898c981708640cc4c09854a0a9c1cd4c07834e09cc2ff8ace852b0a5414b8750980b1ad42414c0394b630064ee867897ff18e42ca4bfd937606943e6876514652fee140834507212fe65f58609132e222c3884be394ae193c5f14bf78d82144c3954bf58e22277433b4bf38bf606ac3888bf193560ad25c0c6c1038a22442468b810e552fbe2578473171a0e944f64bed93562b225f5c60912212fa636685ab0b4a2f9e13181da97cb1b3c25b86e497c712543a0479185fe028417e82ff0bb6042c3c88806882717242094be18c0609cc55b4bdf8ff21f6a209c6cd0abe16ac2d2865b03b6001c0c38b73082616224fbc9f70a710a7e150829f103d2f763fb888897b7078c2cb4b7185260d7454089d316e12f661ad83590ecd2f5e22f82a10d752e8e0848ba28fe309fc3f84bd5889e11ba5e9c55512212f4609b81430a792f3e128824703e52f362aa857295170a4c5454bcb8d3e16625e4c64d0e061cea5e3c8010aae1d525cdc7fb17522e6c4f64bc58db6159c0ec85a69787067c3a84bc1864623d25dfc35d0e590c0e1ae8302977b01bc3e2c7c504ed216e30783ed10b518f631e872c977704f417f4bb98c021c3a5dbc397072611aa53eca7d1149106e20d84210ced06862ab81a0951f17b4547858a976b116c35d4bb3833a07240f94bb18ac6162a5d7c1f9030207da5ccc35b05a125465c78b990bfa1fea42ec85d0a3d10964a88424950f1bfc37e88d100122a1a5d6c27103f12eae59e8625126d189e31386310029254e30f862b002b254c0098009002200525d4c36506c61dca0d0c1a10ae92a1e46886fd0dfe2a1a5d3c1610a852d9e33f8b6708721dca5d2c39f07421aea5d1c44d0a2213325d0c13902761cba5cfc421083e1caa5cec397073227025b3c67f0cf210c45b34b9b8c861cb25cccb8f0af6))) (q (q (ReplayFast.packedGroup 6 0x1c51c833d00d608d44594d49847a08dc2f6819b0ae9351e006820f00aa21e449c4d3f92e625f42fd89829a7b24f43748b63112a2104665893299db1b2467649bd926a23de47a89331216335c52f48cd92de240455e891680ab13c402a4377836a160411f40559a7a34fc15480d9041e00340038a39067a015406884c1137a1ad43588313063208d46a282db047a08dc2c0819b030e0ba447b837706fe0dbc0b684fb0202004c02388cd126224dc497890b126a12b421983c307c50dde26083770b9e1b9216dc1530126095c03b808f02020b6c47b4d458552083c19e83130632054c11a800d000e28e413d883680ab0cf4006800714720154459820f0622043c6a288c8900706d431788029a8b2ac459b4d438dd228da02ac00d00aa083c43c88c89a7b115425989bc8b03186c69e4055846a34fc15480d9041e00340038a39067a015411e8237106e16040c3818d0b9e233427d801286ef1aec214837699bf0f1c2d748cd8e12178435d83778b5e11541e34235841e00340038a39067a0aa40358067002628541bf856910da1c240a987970706098413282350bd5015669f82a901b2083c006800714720cf402a887d06f20da41bb807700ce233441b8187031a1b9425983c70b5624bc207c931126e337c49e4055800e015415480d9041e003451c833d05e60e3450a8067047a20dc20780989a8318c430e8012881f103c2214d3f8d561b844de4837847a18a441b40d98366036269ec62f002534de12b8d369a7734ec4b785bb12e134ee2db85c112ed34e63a4896699af0a2c66b8a809a6f21e41c149bd841e00340038a39067a0aa469a8d37036a158c1308d39076a004c30d886d047e054c4de4d398ac606d42c584fb0c36004a69bc20f001a001c51c833d077e13ec098886d002534d6006800714720cf427d88b29a6717142e189709a6317ec2bd41d7830e063c0eb88cd10e934be25d83c69a5b1bec695c4170e392b2e0278aca921f0d744874aef87e62bba4f5c3f313d5202627384f9101134a605d887e9a4f109c038814f1a4b00fc0804a39867a045438588811471348e13a826f16b521ee1b7887a9a430dac1884b798c7e2de268fc3a90c6534763838cce9a371a3420786869a3308644364d1785e2246a68ac72f04a61caa431c06f10c5085e384836b042e0c4a689c6af0e7d2cbe3818b2e8697263c4d3834a9a2316c43434d0f931e1ec2436c70910d9343648d8d0b85e22312684c6130b0d341e240858495c31bbc5708d0593561c52681c70b022a0c52680c6150e3933fe2928b0388ba2c0a67ec1a9033e1d5267dc6d30b52169435785671432328c0ed4cf98d96193c4a484510abe001c64085a6954b2a9454f4cf78d661ae439d85a1093533d65288a8099e711544e38c5302b20efc00280f499e306ac2a9828b0d8e074416987d50fb221043b2879b18c7318c2bb4cc38b6e330a66bc7dd1091330e2a986c703a22af45bf8598972f071c5cb4c9791c2323e178893a9917084c30b864b0bd531d605f844b09522b52638c6b50b092fbe41d86e4973730142c24b618d862e6a3b7c6cd0edd283e13a8b608c67069c50743b7876e18ca5cfc74719852d661de8b588233002c08c47f18ad21fc21e6c7490dd21c4c44184a9038a112c36085131112203c235888d106a0f325cdcb9f1735205e40b8bee96cf1d2c5b343e38b7a0f8a248c6c9092127763a689dc98c716f463a4b618b8a2d825fec28b17f9283e2e28a0e8c6700b431944358726335a20fc41f0869315620f8c70985f00ec6454c158d8e323a425c6c5109530463618c2e98171b1c6084519883e1462601c7471805274636089d096b7107c5ad4a5f8b76297a18bc6d3062d2f8e0038c5488a3171c5f14397872e1142044c161011121d619b887491670aa44594bf78e8e2fda194c32914412e8e1378c6296b3011460a46f98df22e8a5a6c29916b12cc630d8b3082331c2c08c4aa38b6a2a8a550c6dd15412a9e2af8aa68fe30aa4605441d868a1fc201ec03d0839129636e84a4968f187c64b46278c3a189a4a9c61912a522e638188b8944b255c51240eb818e03aa021c04316990ef602283bc878b01141e24b31836a2d1a1f1ca3316620f8a536c7c914d933be354894299db16dc2a981d1051606ac2bb883f10921f4c4cf87d10f660b4c42b8597056a07cc0fa80e704a60c8c041874e99d7084c18c4ce98c3a1c725e5c74d0e2d282621985b907b912461698a090fb212443cd8bca99cf0adc15a80bb17852676027804d13392a4627084ed002520ee365893d0d962a42117c04d146508764ae845512c904be0328005004e08c41178315013204bc08d411982320aac007800507f220ec10e831888df0ea42374ce58dfa338e30c871c99c317b433b49d593aa20b266fca4112691dbe2af85a516de0fcc2f0876e878f01141e34cdd8d72126a66dc1af0bfe19d266cc7470e1d29062dc863f0e962902252c45d01e61292559c5b50aa62aca66bc3a7075a263266ac6e90e921caa63ec74d1261118623086ba85af1b1c63e82d699a70cb40d782ba99a31cf439d815b0a6131ee286853e95e3263c4d38af0877f120c20883be81ef2f2c24840a9815203da4eec5fb0cf227743874bf78dd217ec63d466b8952144c37488891062225c38785390cd62fda662c35d16e90a961528cc4843b) (ReplayFast.packedGroup 6 0x18a449b40cf84ae06cc19d80cf1191095e19e800d000e28e4107823506ee233419e800d000e28e4107823506ee350412b823d0bda199469d8933126a242c4de86750aa607443638357107e2cfc4cf87070b2e18fc49e4257867a00340038a39041e08d41bb8d4104d223fc12b8b3f0e0e357c4998935127a0b562fd8b7884af0d5c4de42339a820cf400680071472083c11a8377002622cc2b4886d0e120d5c08782d5047e08f42f5819b036609a443c827b04ae08cc330887d137a240e4bb891912e2351c481490193e629e247fc8ff120223cc2fd8ace84670b54107833d001a001c51c801310da043c1198d3685ab08d4107833d001a0b540d9823710f20b5449c836985de232216ac33d046a083c00680071472004c30b82d5122a0ddc4668368922b0cf400680071472083c11a83771a7617040eb8932919b0cf40cd823710f224cc43dc1ab11e90da616a833d001a001c51c88b306ae3504107823506ee0da447a8287126a106c43e88f68837357c69e436985aa00340038a39002617b419e8235041e22cc1ab85d71a8203641bb82a902fe21e443d81d706d2285420d88ff122a25bc4ba8b190dd21d1c612441b82e601e420d86750af60ea44ac441b907e224420d890112c2241a20dc8490fa220fc48f891712f62334374841a923f22443e98b19123e2586374874716c50b5600680071472004c30b85ed067a08d410788b306ae0ddc4b8893710f2075c1b482371a7625dc48c819b0366154c4818cd70ae90b3616a869705990a1e0eb833d001a001c51c820f046a0ddc14381ab12650bde3e68989132e222453d4287850e075c19e800d000e28e4107823506ee24cc49b896104d208dc17b893892c30cf400680071472083c11a837703ae24cc14389371a8217ec06c892d0ace0aa449c82f70332071c5528c6485ef061c0eb86cd16d90a1e0eb82af046a083c006800714720cf46a288370d4e1c240098629047e061c6a8893884b3075c49c423384b20cf4107800d05ee0aa42b381d9033208cc0038a39046a0ddc36d81d7050e24ca12cc33d041e0de400682f704f60aa42b381d9033208cc1348007147208d41bb819b10fa075c6a085d5178a09644b989db126d0bde154820f0ace07640cc81b3067a21f40eb800d000e28e411a8377047a20dc4b083c711fa17545e284291aaa099462b80f105ed25861078235067a00340038a390552159c0ec8199036620dc1bb86db0b5623f42ea41d7841e00340038a39067a21e40eb83691a95075e54c81d70552083c11a833d001a350443c82370366259c0cd823d0bda21ec4b0890512362aec4c289890e8e35624b0ca9903ae0aa41078235067a00340038a3906ee03646a08879046e06cc4b3819b047a17b443d82f112c2230c55d88c492c31f344c4899711121c3c3a38975153e258254cc33d001a001c51c820f10f208d411b81b3106e2a6247dc2f111b9075e154820f046a0cf4006800714720ddc06c8d4110f208dc0d9883712ce075c43d817f166e004c45985d7142a01e44c088fb1533237453ec2f112f9260646c82f112e523ee1ab833d046e066c11e85ed130223ec48387471ab92606686841b9302106c3a388e288370a2c2e08237033608f42f6870f1a9a22243ea8867112a210c20d8d311a920e4c01086931aae0b44471809d0e5e050c6174981851617040598135020608dc0cd823d0bda04844c0870f1a9a222444687d510ce210c20d8d311a920e4c01086930d3e355c53e82d1013a030c3ae8c2f075e050c3ba880693031d1c5554967867a21ec3748a9883af0cf400680071472083c43c8235046e06cc41b837703ae0aa443d8d410e1a05d40b78c9306d6099c59f88b30c721b9c1fe896711ba235c11b819b047a17b444f88d911c6232c2e089dd0e1e220c444889110862e3c6a48d230d261caa4b3cd3913021c343a6896696db03646a0819b031a0cf400680071472083c14382330bda1c345b68707166e140400985e10e7616bc29283c696db357c496893d0dd2357247ec2e715e90a1e19e800d041e08d411e887915ea0a1a360c6c111f92bd617488c893b721f46af85c10bf61c2459985eb06ae18e449e86790dd2219c4ed884115e90a1e1078235067a08f400688791aa20a1c69b8b6d126d34de1078235067a08f400680071472004c45988b91a6d2db66b0817f067a083c06c8d410336003411a823d10f20ff45b685fb125a2a7c2fd8843111213d463e870e96db17042fd86990dda1bac2ba88490fa224b44548929124a242c5b68abc9ac306cc107800d046a0cf411e887911e9357e3a3893c9abb286c54f4d5991121c3a6a8c20f001a21e40d9818d067a172c13d85ab06f21b9469782f29a8300340038a391aa235044c18d591ab70bc44704d59801a001c51c8d511a8224ea5bcc5c116f2310a6abc6a10d260b3a6a8c33d001a083c11a823d10f2354449d4d558e121c1c32f4d5395ce1cba12cc2590cbd354619e87010e39353e5db80b90ea1351e53c89f3163134d6059813481b3015427e8983041e08d419e8d47047a17b4006800714720aa406c88371a6a01541bb835712e6252c4aa890512fa170449c887b06d228544c2891b00f21ba43a386c31a9a1f5444a885710c21cbc0a1870f111e22243e88843157a29fc010809d185d35364d3870e9a972cdc4594235801a)) (q (ReplayFast.packedGroup 6 0x1af42f686310c3a2894295845b09360f042df8433075212bc5bd49598c5e186c5124927918a1b1c46d459d8022208a143c8c50d922352020cd5f00822c5a089c5cd17dd01066b38d5f11922c1425d86bd02260104493893680832324582890b008224ec2e2828712662a644cc8c3a850f23245448b04808312ec34986bd128216745448d33126606ac61d8a4f0f9a0e8c1d48997125a15d422a84f9090617b40208b3d01a6031c2b288b907ee065461541139ace357c4648b0509762db44ac88c9160a12ec35e85c51a5a291c53d8b51050e044c4988a490a4a33fc2a7873b100a103427286550011044e49d85c508661d344b78b51148e29ec143893b09761af42e4855f17d20f046ba892d095e35a43bf83dd074616242c281bb0c5e186c4028b3d01da117415580c5022535a634a8691111620446b4870e9aeb115406886bb09060aac1dd88049a5b0c7425d86930d7a1674696871d15122cf42f689330caa18740d5873b11de15d4292832b108e24c4472881309fa3594496459d945e1bec295845b19ee1cec2ce8c2a9ae70cfc38e462789d6189a6b8c6fb0e7935be06680c5103d080e348869705fe0bf40838109020a1d54101443d887a153a04bc0970d0d35b64498d389ad7235436288da97871a5c15b82b5003e02e45e14a4f8d261a5c5274d6988d617b46a04c0198021c426b3cd5f1ac5359634a83a9095e11aa6b1c93d0d86242a6b0c8e30d8623126afcaf51271357634985c316d1335e66b888e9ab314ac39f4b51855e2d426aac4eb09fe28926a8c6190b15314e62984829a971bec27e88ed063a0cac69b89e70c3a23c26a3c703112535161bd82a305bd25ae69c8588854f0a9c4b54d41874628a21fdc0090022004c1fd4d3d869227fc4f38d2b0c3213ac1e480110012004c0df839b0b1134ee00481be9a730eec1da83c90022004c1cd4a998d262a625e9caed063a279c4ff8cb711e213ac19588ec9433333c2af864f0b8e1aec2d38a1917a531964f384e7196d24ae34985c1125615d463288f09a6f34ac2738a249a630bdc15a4d2989e6138c5124bab8e0e0a8c35d4045926e18545d54041808201142504bf38d221a5c3a68bf2932b14ac4ca4cf98c9e114467c85a706e633ce0c381da99af1f444dd4cc18df61cea658c64f0b4d324e1a789fe991713e459e4c89925e1b1449a4c658bda0d1c4f34113822602c262bc0e113bd30e622a8cf3094130a635a84770b15095e644849a819f095c067409384ae024a143c257050d160612b8580906f095c41b42db84ae0b6a02ac25700a92a4612b8a9086ef095c1bb40d984ae03620a8c25702a1309612b8cb097ef095c6494ba784ae30a2004c2570011004612b8010915f095c45748b184ae22c2558c257156121e612b887890eb095c43a401384ae004a1bfc25706fd28c612b8a30948b095c522427b84ae09ea56dc25715b5298612b8a608f2f095c3cb4a1584ae285203bc25700ed2de64cd82b496db0abc37d870716a3248c5e0893a962f242c3638934960b242c364892e955713ac59e411f826a135408f4aa584de00f254cc1ab0bf615d253dc93b065a23ba526c1bb07721632523ccbb11c928e612b8b17002200241e48ba4941b2394190892293b7139c27c8a24937b265c2b9497b89b21aea3e5c7cb056925de197832d11ca23bc27484fb167a25d62b28709191525c61918bf292df1a4c3488933035617042fd8a1b0ae9246634b8a85056a23c40cd891892cf1bf437f8a2492c30b9c4894959928224da495c6931255255e2e08574925717fc2e08910923f17345f249198c462a9a48bc95d11da13f44c14915941a19da487c3390e39240e1e18a0891ff10e45d340df886616e4374874d01bd23461e1848c84af095c4ab48cd8c021c5a459c1d116a121f619589ba90db34a415e47a98f52075233acc251631195e1d485fb08d6291c387425784ae24aa2f2c18f03b50e0e2258c3909190de60d282bc86770744166430b8526243a171c4b5138d0b560d581f484b30274169425785e2234211ac1ab149a310a119c4bd17dd033e366856705520034003870106821aec0678d2d0caa17944288012819f0d0438082a90852033a0ebc4b7078d06ce54f85bf108621a42198676819f159c15486b109a213fc009821910da17ac32b8313021e0e0a049c093050e075c47a8093019e075c1b440cf84b2024e19e800d000e28e4107823506ee350411982a9012621f41bc833b1a760c2c12b8357167e1abc067826908360b540d9823f05c606642f681c7126e22cc33a8865133e25e44c289730d7e3302459c6790ceb25e431f898485ab350419e820f012621f4006823504660de419d82570836033c134800714720ddc16a441b9abe24da16ac933126a24f449b82d511e9033e19e820f019d0cee13d862904790c2e19e8235041e024c43e8d41001a001c51c837704ae0c2c0d9833b046d0c2e466830a867709a44998935127a2fdc49b430b926a106c49b409384660cf4006820f012621e459b4257841e0cf40068879019f2cdc1194093841e0cf400680cf04ae024c188810f04f624da12bc0cf04660cf4107823504ae08f2049c0cf04660cf410782350126095c11f4093801a024c1348357019e0cf40038a39041e08d41bb819b0366240c6a2830b026a02cc47a8933126a242c1458b0484af) (ReplayFast.packedGroup 6 0x1b244b2843d0c4e260c1b7892306460e2c34987df050e1af446f892b130a0104172891b0d92259421e862713060dbc4918323071622f45188693093a2814358845b0e7619542d081ef144910f634982870082237c172891b0d92259449589850c4e260c15786bd087a25cc5258497093330ec3e689971ab9125e18e8919072110f635e82871256261402088df05ca246c36489650c4e260c45e86910d2e2214077843d12322ac453088f112fa26ec3018d04887b0a1c02088df05ca246c36489651256261444286930c4e260c1c8831d087a143424c852514ae25a439b897c887b01041c8831d0d7a0a1c495898511be0b9448d86c912ca221424b8b21133628940778693117a1cfc3a0849b0e0e193c32d85a1124625f403b81ef83de10f44b441ef850e237c02085c505ca246c364892b130a189c4c1858f0d7a12bc3a6843313ce35a45f8888f0efe2d943e881ef1505125e35884970e7d266e3828d58910b1af4143892b130a1a4c02088df05ca246c36489650c4e260c44289eb0d62127c2978525133527ae143804111be0b9448d86c912ca24ac4c2862713061af439f8a3b0a5e266e4cd8968923322f4191832d124623c43838ab10a5e1cfa442c6bd16420e4418e888512fa193c2e38b7b1a362892442c6bd110a1ac424f87df8a1a14943ef48858d7a1cfc51d850d0fbf25a439bc4af0e9a10cc44289e68d270a1c02088df05ca246c49589850c4e260c45e82af0d261a4434b89eb06ae0dbc51883870716248c191873712e6292c2e18c3b0f8e1f340a6899705fa2f0c5f5857503f625f447885ed1a92193c046868a8e6f0a1c3138983008224ac4c289eb06de248c191838b070e0d5c46f82e512361b2410e895d12ca22f434b86bd0abe1cdc50280ed01f6120c1dd839b0fbe26ec15a88f103362cc42708bb516f625a467b863913ce161c44585ed12321e8c4be85c51a791f7e34886970f8e26240a6888905fa1c544f381fb0bda25a445c8a908e6f0a1c3138983008224ac4c2836f12460c8c1c5838706ae237c172891b0d92259434886970d7a1cdc2958525143225a44be874d086617144f38bf117c2220c0cd88f1029a25643ef49eb850e010446f82e512361b2410e895d12ca24ac4c28627130622f415786970d7a27ac07780fb16422fcc4b98a4b0b86289c4be8a9910921f4461d87e717a5289e14388df00820b9448d86c912ca24ac4c286bd0c9e2dec5134bf389062ce469c4b218e062c824f5c2870082237c172891b0d9208744b2892b130a189c4c188bd0d7a127c295852f0a4a25a44f589730b86289c4be874d08662fcc5f08bd3863a33e44784a27850e24ac4c288bd00821af43278a610e7a1c0c58249eb850e010446f82e512361b244b2892b130a1af410e849f0a4a25a4297852b12ba189c4c1869713360e4418e89e7111e1f4415b89bb016623c4241834513d634e24f3c6910e261c543a685ed12fa171c592499b917a09a45588a6111e225f419685c50e9a10cc3018ab492570a1c46f899b0081189e14386bd11be279c6bd891b0d922594660896917a625cc1578a4b0c4e12d4509895c8c4f0abc1438bd3149625cc632895d1aba01044f3892b06de248c1c3828718ca257415786fb17a6292c35e8d7b12361b244b28cc112d225cc34b88490fa20ad4542832111e2189c476492b850e31944ae82af0082279c37d8bd3149635ec48d86c912ca25cc35e873d144e1cfc32a897d0a5628946a58abd0f9a265c4954d4b817e338e27f88ec98cb0abc143804113ce1bec5e98a4b1af6246c4b986bd1a9630ec4ed87cd07f219544cb873d12560e1c4be8cb50e392f4e6bd8bd28c0b1814030822c97a70a1c35e89e712361b244b28cc112d21bec0208c6512ba12bc5e980bf11da0d246718d5498cb1bec63289db070e2c826bdc287008235e617288de9aef25e436389269787170454c4add850e22ec4a58a831786013c3cf8adc950712bc14388bb12962a0c5e187ef072935d619788ec958b2b143884d658e0a14ac3a24bf18d2e0c8c5f88ac89a530eec0dd858a9663200c5988a2497c31a441968be093cf0a1c46f8041130a266e361892785ca246a101c3a50405104e0bb816900ed0a1e02082f1050e0b9c493428785e20a1c20988d91a521af417388c5133623844f385b10b9623742fd8a991092210c3e8886918760c8c611870706de28ec39e88d70c7234f6219874d0ced279e2098b2d050e279c46c4cf995620e424f3c6bd19f21b924cdc2e7118a104c596828711b234a469e899b11a6357442488470fa2204c55e8cbd1aca22fc27b88d693371b8c46c85c305ce231459686930d7a30e427e85a1117e35c41b783871846279c19085ed133630ea69eca2f19f32f9425988d711a6284e5098d5c850f0b9c14344139a521af42e4855f13f20b9c17884a7050e2f9425988d70826234c24a8d3d11c235d467c88dc9aeb0f042af86bd08661d342e28d690efe1e8c5b283dd04e60e8c46085890b0a06ec0da85ed0c3618bc1ce8677002218e45bd4d3d85e2234c15786bd0df61cfc69e836f117e308c1908cbd15d9284e5098d649a530bc41738d608083010449c4cc18a4a330432a8d289acf23c43148617144934b63108cff8c2628925bdc7050a561cea582cb2b144925be6aa88ec8c4f1c744b78626949f1fd41ee496f8d26)))) (q (q (q (ReplayFast.packedGroup 6 0x10cc0928543126620cc5cbc5c912920f040bb4151819e24b405f8737121624e43708b97126e250449a8afd0f8e2aec55e8993033624cc18e8150972f24e439b890b17d624d436686e1172d033e49c88e5178624e439b890b0dc2033c6248937128224d40e88c3712420d04380871d09d60112624c90b17d624d43668b97925a242c624892d095e242c5f58433126a2a9449985c90abe25241e081770fb2226442b8b970e612a962e284af0f5220bc36040cf925a242c2868513125e1b3c58180cf05bf24dc4a086e5126a17345748932819f24b42578513125e143448586650e4a10cc49a8125126617244a483c102ee1f6444c80ce82ef17143bf87a307ba05dc6a040cf8abe1724367890b10ae033c0e3892105be169a092c4330b8a12bc28985170f520ea409287f507ba09d45524c49926e25043728935182b16c42e68b1912661ea43ea4b558896113c07449d981722d520a9c15302351c9639289d90d3a2a024ecc63f0b762d8c39289d91829266e03481bb13360f14077849c986f1bd418589d30e5d269615589a48f5312bc3d44c339866126a483c1c9120d1c963eb88970fb21e6c0e885bb0e4a2d8a619c6b517d12ba60d5828b03a22c642db85530faa1f643e488410f362af439284670ef1049625781248853024c5f8839c819f17242af86cf0e020d0442b8ae9038e169c0678429073a16140198b7297f30f1c4a44bf385560444675801097d72fac58c4bf189d613fc03481bb0cba00225f5c63f0fae225c39841258b821ea41d484330fea219c1f2867d07ba013c321863f007904362278ad480ff02fc3d8846d0f1a1d9c2278161021a150c03f8124969f07445a74be783a20c2a580cbd103b906b60d68b0097c306dc0de881e95d30a2435c8ae905a12de63568cdc8933031424c46e196f21b825efc1d115651b86370893097a717345d346e18dc2129c39b88e5127212ec697892f0a2627ac5e1c2ef11e927ae496890b123202fc4f5881507861f4449a8abd129224ca3d8c0bf0f6211b42278cfc977702fc4c946e18dc22de6260893892931b342e4894883bb14f40ee853889330aac076849896cb26ec47746e18dc224c2598c71d0bda30cc53f49e38b5616940c38be68dc304842538737127212ec69782ef0dc21b8c49488a9121623d4496892f0a26278c1b28363166224d44a489330356170c3d488190f5a20bc2478885059607d402783d10f3a14ea598c36306ca144c0e883c30b7a221440e81c50efe1e6c4168acb0b361e74391853c93c724b4225890b166224d44a489330356170c1d487a90faa215c0e385ab0aa2278a598c3c316322f7c44246978a261a5c6a149bd90221a644de49498abe2fa42d58007030e2522594c62d12552c061d8857695fb1f4c4488cf48933117424c4af3877e00cc2414aed9596315256ec1af05792b6e4cf88910b2e1a645c84a9981a62012548c0d3103d2a0e004805294cb156428c4a3b8d3a1a645bc4a278ac217aa475c93b11de29ec5fc48e991d229044754a198c4e284e2738c8a90db21b41488c9e9353248450689a8831f0a8c0c74a058a2214f24ffc4bb125d27ae05f8c368e4b1a64392859693cf154c1d489e3986615da4cdc62304f60902246cc73091a206c40c8433085a269c38987170dd6216a495c7011ae50776043879c831f063c0ee42df8dea2bf20c7c2df031e0c4a0eec2df0626096c0ee4919817e2c02483c09d018521b667e886c910b144c627486d90da0ad23efc4110edd1ea60d58791875221044c78b29152d1dbe5a3861f00a600cc553473785d224e2360c74b195d1af644e88950fa2210464e46978896225444d898f0ff2316a34ac5c90edd1a4e41685388d231ba44f1465b97761e42313c6fd1891168656d849d02aa053c09a459d80821b044834499822202c224bc4f9050d11460188588887b0d1c4ff42878012004c2ce42038e061c1400941778bda18b45bb867e82d300ec3d44051819a01440b68100823f0eec532404180820a1c46f8d77050e237c45e80410d7a189c4c1892b130a047c0bb816f02f605a42098a3111da25a432d8ca316421d043838705144a248c101897d14c22caa101c50d02ba1d34194888d106a10cc29f41ef8a5e1d0208fc28711be010415782e512361b244b2811f096a12e44ae896903de25cc5258a1283df0a1c46f804105ca246c3648965023e12d44ae8627130612e44b480ff094e24ac4c288bd0d221a5c35e81ef06ae0dbc51883870716248c2d0832312fa2bb44f385c50e9a10cc05f888317c223b40a688f100ce2bca0f7c28711be0104172891b0d92259408f84b512ba189c4c184b912d2129c49589850b1e1a4435e849708a22bb44be874d08661c4c4478889111a1f443fb883513de14e409d8adc823f0a1c02088df05ca246c49589850c4e260c1578693087a0dbc4918323023e25cc5258498823f0a1c45e80411256261421e8a3100f20dbc491838b070e0dd41ab869311be0b9448d86c912ca189c4c186bd0b4225f40f780e101da03ec39b8969040614942a788ed011a047a101c323050e010446f82e5123622ec4a589550d2a02fc55c87c70f9e1f4c0a68813059a11c40e483ab04051cde14385c50d221a5c3a6843315d62f8447688f100ce047a2d0c64f0b8e2dec3438d1b19fd07be14388df1256261402082e51236) (ReplayFast.packedGroup 6 0x164433389330d2e2014075842716051a5e0d583a3006600b432e85c311de0cac4dd86330f9a24dc4cb89411401199e22a811f0cce20120eec6cf0e961b9449b85b10b9617341e2893512662d2467841778e6e1b8400b893905de23d427e86cf08aa242c0bb80b3018e034c40281dd1242283437a84990f8e30ec15e8933033606942b188ef0c5a1a5a0eec455024a05442b189351266077462d41778e6e1b8400b893905de23d427e86cf08aa242c27384f9167a1bf40bb8921141a1bd424c87c7187624cc08f85611126186433382ad03161a5e5b98587126a173416f89368ccf03b46938b0289331f4c4488d5310c105de27384f9167a1cdc17788f509fa23943678455121612643e381768b43224c155880482ef1644145887d091e05dc47745918ad204920bbc6fd0906282c49b82df126a286415581771009126622a84830e6e242c3e981dd10c224d40708a1902a2127c1558427100a053c0148100891f0c7419f8b6485b71e1c39740d981b20cf406886b90d62115c22c8467073e13ec034800904260c6416d83090bda1c3a233c0d9067a1ae4358845708b20e7c18984fb0426002220fc94f0dd22e720a9c31302a60c6219dc3c7085107763e98afd15ce0cea0bbc02d006619720a8c567024b0aa44eb40cf89ce34e200bc6e10e6e24e4485892d019e0d7449080170e961d2439189371276250438082ef126a23d41458721125e119c5058bd30e3a23bc49985ed1345005e49c8bc302a224dc496812512761ba439b890b019e0d8c1b288a9125224e41458aeb002e24bc28984a90896077441681c5112227044428cd50aa2164449a86cd0b962e0200bc73712160a2c496812512761ba457588e5019e0d7449082cb067a024c1108151126e0d8c1b283571152249449489390dc21b3c24c8805002e0334034848f126606ac0bb89350b9612bc2e183a90f5216843d687f50a1a199c34b83c107ba2b2c20f8c2f0bea02e460c46978d9e30ca333c1f303ea013c5de45a1895e1ea441781dc82ef0a2c0e885b702ee1f5442682d316be03841e085a082ef16dc2a981ab05161f2442081770ef1123e24c8093100a1b3c19e85cd0c4606ec526858715de1abc35b8a38859724ec4778a7b19ae1c4a0a8c12512761cdc067892d12721b845e186e912160d8c1b288a9124a24a41458aeb02a224bc28984a908960f3433586710f6207743d7880f139e2244417846d091e33544d382b305961c3c33381f282a31ba41458aeb06c60d9445489251252054428685110e521a5c49981ab0b8217ec4ee870f04ea22245d4884312a11a5e367828b0dd222a449489f9126a0f140e8849d093612bc070844905a630443ea898f134e11b44ec8bb9018229520a8c6e9115224a40a88933035617042fd870f111e222444687d1108620d455e857b08d207720a8c6cf13f21b9449a85b103a21a5a092c7371216033c1ae8921125a24e4370870105de23d41458125125e054449b8941126a119c5058bd30e3a23bc49985ed008a08d4392c4eb06562392233c31d068231d44724151925a049449785131272033c39b890b05de23d41b183650dc2054449a89f912661704496892f095222a449483c708660ea43d489eb0fea20bc1f28b230a8110a62e4855f0d9a278c5b7861916e5054625485131152249449481d10b761c943d84125925a24e4067873712160d7417788f506c60d9437086cf0e4205442868729160604920bbc46715790496288850d125a248448588a9124a24a425785c508661e4c49a8125126617244a483c102ee20cc3ca87cd102201fc472842911de2ddc0d28c3d157621c443480c101721ecc3fb81f3159630ba3c9c5c5095e0a2c49088a9124a24a42c781d1078a12740708cf105a624cc3ea87d90fb61e4c3e4898f0f4620d461e807f16ee23940498bf110091c86367828b126e250437289350b62173449983c50356154c67883a90f5203842bb884d0942265c5a784490e4e1a920a8c92d12721cdc48582ef11ea1c8449a892d095e17142198151105e20cc3d48b9712651c860e887208f6320b440587c70a72077421c87b10ecd1c9631f8ada8e4316ec34bc433095e18fc4fb81510d322752067c92d019e24ec3a486970e4224dc49680cf12721b8439b8bc30d9e24ec3748749121622a4492892905161c9428685111606266c2e589f9126606ac57487c91082269c55e870f017203043038bc70ef2170c2334ae98faa225443088570e5a03840e3863916752a960dd88049337143449d86e905162bac47288ab126a2c6457487d51266269c58f831d14f62d44049899b10091c963a486e905162bac45489291626227444d87dd106a218442b81cd095e2c02390c92d019e24ec3a489390dc21cdc3904697925e12a434b472192160bbc47a82df126a27e4499812515490b7e3928bea819f24b439b89390dc2033c3a58937128224d416f86a70d9e24bc5e1844b09521d2c49b890b05162c643ea87d90f92263c3cd891911ca305449985b70aa62d3c3908778982b2f4c649831d16c90b7e48582ef0dca305447a40cf9272033c5e14151895e1b02067c92d019e24e439b890b124a24a437080bf02a2145c289892f0d9e0b7c3928935095e10cc0928c49126605842e48949078205dc3ec87cd1022215c55d89d9035230ba62dc7c71579312649a892d095e)) (q (ReplayFast.packedGroup 6 0x161c2c4847505522bf2580c70b0d752bf62f086bb15df1c2c69c45958ab21652574c51303b92b9e36789de8e6f010439b4ae18c521a3a16dc8910fa61bd416d864895b712f44a04acf89661b3c61c4ab38ac23422548c0c715212aae019839a881f01342074a999876229c58c459d8976130c2ce8428949b032c06b8822948708643f885eb04c607823cac4fb09d21e5251cca4111a91b6e36886da88a300240098ba4858f0b1c22889428d3b04dc5d0869d05a104fe44887d3027e04f452882d0823304645f04775889a1dd2511c44b08e104be1f8812e93cf03046a746918e921a42092c5b513cd00de3618124803300dc00c49eb8d8e27aa48cc4a9123112660208498825f01c409747a98b861ea22d6c6bf0b59077636281dc8d230cbc3484a0786c62c42092c35d186d01ee3628124803301ec00c4a0187322f1a456c04111591ec619e87b080ab0a4402a49eb8b6e2d3a4eec749163d27563648bde939f06ac56748b38d7e22ca4dcc5bd19e1268e1918ae08cd71d1c335499b8b9231023c9c6c50f2525de3628ab28f2b0cf43ca48618dae2eaa401c5631005215e02088608dbb010442b449f8dba127a4a8c6d51ac9243e36a8b7a92031b2c6b848eb8dae3512474c6d31641239e380890e83af075c5ac45e584b61792468c69f08e11b6e36d8978915f02e414882b680c3018409448858b0e250c317861b001121fe25589931386281a43ec4ab140d1f7e6ab85988f63139427a879597e61c24008411d823a02c23c9c44b095623423c8c6030c7e300a029c02d00a5127e22e80f3093d03ae075870e80c72cdc20c8b2b04be087a00cc01900c51e1e1cc83930af225123c0c5c30f211cde21488c8849f093c2cb47338c622cf2392c4ff1555011602287010dfe1bf450684ff1679011618e893714161c74477872500891ca63ef8b468e4313fc27582868d7b13fc38e84eb0d791b862b085868d7b185414346978f92343a06cc29101b1123e43f82b4891b1bcc288872e8853005c49e40558172307402a440f809e30ba18dc90115010b7e2b08d50859726e44d58a22821b23a447340eb9112210c4078c4508d5036605c810c80ab02e45ea401792621b8439b8017121624e4075893b0e921ba402a82ef11ea0a2c20780d909060e8c4fc8933035605dc49b87cb12ee2d420bbc5fb0b821c3c0a4c84514fd036639b890b05de23d449d828b0dd21d2422a892f0a2627e449981ab01b205dc1ab835d124224ec37488ab0596119c52387ca81b3115449d828b11561f1c44189b9187623bc52380d916a1015649c80551785049644d848f1131015639b890b126a0744075893b002e24e4370828b02920b7c497812506ae0d74490840f09060e8c18d8933023e0152207c93b0e92103a02ac51312761ba43a4892512520b2c11084ad0b7a0f0c02a8a47163e307c246405580aa0cf4457880485bf052416f440f816603445238b1485bf1b3c1e28c1b0942056463f414992761cdc485828b126a1d2422a892f024a0b7c0a4893285bf0d744908357089224ec14586e9115606ac2db85530e4223ac3e3888308ce290c472414988aa24bc49d86e90e92103c2e6847718e2188c16541258e92350c4e98b1881d724e45e1812501d624e439b890b002e1b8414582df06ba24840a489410d9a054449b874b0852199e0638a9888531c043668151085224cc2418a1909ce13e434b8b3c8853047c2af880506770aac35d41498e6e242c3708017127203ac09282df051624bc49a81d1029202cc06380d3100a0cec55e8cc30f8e1f4c390848905a50cee4998563085224dc51e85cd1a0d052639b890b126a07443708017127203ac09282df06ba24841ab828b055e24bc24183a3029224cc18dc1ab0b6e154c2bb883f0fa6267c39082d309122d7a0a4c4e709f22cf449a81d10e0213f408f85610c32103c2568a410b7a0f0c2e68667092224ac2c386ad01c206fc0c4800f06361e0403881491a490b7e27e892f12161ca44a086cd126e1d2c16f80c701a620140a88921141a2dd444e87d118760cec49942df92161ca44a089370e961b3414584fd125e120c50c82df09ce13e41d18933167a06ac2e086971242283435e8b748d2f13f4472859105561a5c4024729925e144c49a81d116321f643ed848f8f361fe40eec4ad0b7a0f0c648412581d624bc00b89390e6e242c37086ab0d62115c092874b05de24dc022866711ea250438e8933126a0c745ef8b7f1875049649c8bc3002e03ac49c87370dc2077409244298cca103a0eec90b06ba248449784291266123c49a8941126e242c14581dd0f9e20d4360c513095a1b02247c35d12420a2c224848f0e4316dc2a9899f13821c9c5a744298d5624bc3338665078e10a420741258e6e1aac075892f0a2624e448580170dc20b7c499812512422dd444e87d1187613f450642df9216199c16f89f91269199e4f48936824b0a2c22b86b1024a24d40bb848f8f8e0776247845908ae1ac435c84fd09f2239443e88ef1056054a0bbc6ab0d6a1f4c44888570e62071c31c8cde824b0a2c16f8afd008a1f1c247871c81d7005c49c873712161b8422a86cf05de23d414581dd02ee0d5c1ae89210e0203ac05980c701a62014154812502a2158c0cb893512660c6c66187330782306a075c2ef11ea13f447286cf08aa120c27384f9167a) (ReplayFast.packedGroup 6 0x264443188ef006200bc0d289e512662acc2c68589022617b431086af0d6a03fc4d1800901ba0bcc4908115032d279647a8af50166242c4648abd019a1f3c47288131539218e47785cd1266218c3048c1893231c341b488f515ea242c4648937005e00c44758933019a23945238a9d102a1f445dd4901957a270c54b48eb8b9a2c9a45cc87905e5221e2b189b490f30bbc5ef48618e122bba428caaf0e1d18ee6b184288b2b2bc4527449784ea09bc4f644798c060cc438b44518e121aea20dc09311810d560d2828b03a22c1c3f3434d89ce125a182c63b0b290b0e14681af063e0ad210cc21310f208f20e0c33d17ee082c69041978546221c1bd8861062a065c19e8b22837b0864189418d927a1bec0cd871d09ce0c7427e84f9167a06344778b77060a24d42dd893910760b0c47a81c1037a07cc3d687c911920ba43a1890a860b22e4474818905830c1412e821a837b158437d88ab038e074448582c10d7211640de8351132223ac39e821915c50b0635d886105820d420c6c4e709f22cf4455818d1266308449c8459002e0bdc4f28bee85ef1304464418d927a139c27c8b3d031a1bec38e8231117224d41a688f5067e2484146831d002e066c2b681c3056a00cc3e3899f127220ec17b863905890bde45c86fb09de2cd42f589010e76120c35b815b09661142162c9eb03af2bd4485418d8df61c7411888b9126a0d3447a833f12420a3418e819b036a063449985eb0c720ad43e3899f13d6357c48540179272232400b893d03ae24cc42882c5005e031c06888050ac606d40c5841b06a9005e0eb893310a20b1401780171192031c0688805036a0d5200bc8c90e3e0b1447a804109de005a0ebc851063a0b1447a8041005e02cc0cd856d197e075c23c871f14ee10a4277893b0b860bdc49b8adb17ca0ba449a892f12160f0c66144798b860b142b6802f127a075c65f847901b61304517447990a20b142b681c1005e070c0c6818b127a106c0eb8cbf063a23d4059819b067a0af461b8c5a83af0b14017856d0386062c0c68851038232fc47a831d0166066c2d881d7127a106c49d82bd1882316a20dc4791855075e18e88f500821c7c53b84290b6202cc25e84ef12760bdc49b8adb03ae0ba449a890b198626e41e180e115ce24ba17bc6650e3e106c37485fb155a0bdc5a1888894ef30e406d48eb91d61b5c1bd8a7690a30b1447a8c151266214449b8041005e02cc0cd8cbf18961c7c632893b1872036c5238017057a1f1c4c4899f11122c7c49c82e915b6242c49a8a990e4627aa634c35f05fa09343964c658e3e23d402084ef085213f406d4c4b858a305465f802f038607044998851126e312c62dc2c511ea316c523809316a1316e16288f5005e02cc0cd82bd0f8e267c61c80db127224dc41d84c105d2250448580fb126a0f144ea89df125d312e54a8a0a98931b4c6584c1590a224dc49c8bd3182a0b1447a8041005e02cc0cd82bd0f8e1f4c46480c7098220141db8189031624f42148adb13d20ba449a86a712162c641ab835d062624825f8c62f0c360042336c9eb0cda29e2428c939058a23d401780b3033621445f8893b182a0af43e687650b8a30e462485c9126a303c017819b001e06d406d8b7705d207cc0e8890a989330cc05982c511ea066c15e8989111200bc38b860311de06d4607c805018e23225f8c851181e286638e8d2b09ce186459e48518cca0b1447a802f0166066c49985bf0382070c65f818903162fc436f85cf1872036c174890b157a2144620893b08f22862620c5fb0ec130e606888c897e316fc47a80b317e2024c490828d057213f461bc93b16a217ec61982f697e323d405980db01fe0ba44858abd0f8e267c5f886e490a3291c506870110a130ce63e87470465307e520892e983b12cc1e34c15858a23d40178a4714f6032c0da8804981f1bf437f8c8a97e71a844ab4bf190761b3436889351166242a428c8ab10a2054a595c273165526fe4cf87d30c7e16ec0e889be97d70a2c57547318e561cc41228c4a97bf10a402088f490c724cc0d388ee89b31b4c4f141bd837a06dc1cf44518a6213641fc8450908b21142bd41438286215a323c1ab03f1108621088630c8d2c8e36b87071646221a5eac6210d1d2f0e38f8bc2876f1c7c0894035867a01a401a83b7042608da370c61b0dc12f1e6748d36962334e45884ab9959226ac55c4bc38966044c4a083c5159d2ef66808d3696fb18240d78b7c975706c464d4b978b02162a5c0cc690ae92d961558b6496f71c3c34c895696cb024c088845d082a11425afc07706fe33320c2c1cb03092d3e0d78a9e92130a2c14689088a5b14b439f4ac39282172c32785a90b4e12545614b499502303c5ae4b3b944a185c47845e7851a2b52230c4110c5628a2228c56b0d75097e2f3825f0a650f261e484508327064c007846088a300442284b2b8b82069c0f9419d833a072c5a64ae182aa136c2984283887e0a0c570495992b223c24f8c4db13e12c8e571873c8eeb1bb43ba4a01940215da14cc29903fe294a590c61f0e3910563848cea80a71054029476b8ed6161a284c4170a112c56350857894a31ba455649d78dea041428b8a51196505460a889d688fb250423e8b4694cf11f453349d793ae0aac1ce4b138c1a17e44034b118c42161257ec6cd0b92157c2d289e317d2))) (q (q (ReplayFast.packedGroup 6 0xc4c18882ab13e129de00782a913e20c52537c32d0c06319a21cc43904ea19fa4b6c88d108e2dea49ac34719d1236e4b68992804724d446d40218766008401182ba94d70cb4527c60318dd25e6146832305690b2e19682ca83832fdc0e0820b025a08f249ac97905e224d250fc19b0f95287614683009433009c04c4a118d52344a505c6d50e7911ee0af853c8523115c23d829093af0d844eb4a09821213322b9c6130c42002215ec58117610a4635a8459172e0e7a147c5fb0b7e15ca00ec93b005e180c49e86e90e8e0cb4388888f0f661f440d282731422088445489250fce0af455f828f052200743a887a70b8a30041bf863f171127863858b3c934716fc4cec02f127110a6020845b093629bc295842891d7010414686f5138122e60d282730576278411648ab88ba03b425044798e9a11e243ccbbd0ff31bf44ed47b78dea0bfc5298105020e2872399cb1914d62b22393c5cb0c9e33ea391c3c316911c6e52989228c77144c2cbc7d90fb61e6c3fc81dc8b2317b43b54493868e282a074c2d3059e0504074418198d2007c1ae86490616294c396809d030217721e9c90905690afe39988ee839f182c11684050af506366988a3b0d422b120bfc641039e166a02ac04f04ea07da028c4ef092617241e289350b6200bc49887230e3e1b2c02a84f914322bd44858b1703a21c6c0c684e7167a13f46148d4705be0e8c31d84a10936014428682bf01c223942b085d71216074418e8433115622a4494892511ea0bcc145811f01da03bc169880500ee1f543ec87db02fe16440ca80790f921f843b2879b106a24841a885eb044218e42cd85970d3226a443687b717b20bf417f8205024609bc29d83d303ed18ee498892f095a0f0c66886390b3631345044493945e13bc39144678dea2efa1dbc62f0c362cf21bfc8ef16ee0c5e0d281f282e30f0c24840558d5e1c0c3828d39167a21ac00b84170b1501462be8d390afe1c0c32c873d04ba17aa017c02f1321011659488ee805f2bd4017403189260f1a017c02f055e24dc48582f300621c9c02a859c806316c42e685cb126624d40d58c3b0aa61f1c3e6899f0eca265c631402f95ea22e40228a470062024c49d831d055e00bc49b88ab12160bcc0b8863b0e3e1b2c5b680550e4e0edc2e58933126a26e40708317078a24bc5b284a1100a1ae4028837e862f0a2c45588a9125233b41e183a307522d24496835708ce120a02ac9370dc634bc02a831685971d2416547978b7a25dc56b81f48e6718743994737892a0f1a18bc317126901564c88727126e22ac1578879033606940d588ef1266188c4ce8a1f0d5e1adc02a831d008a2d4452389c906fe1e5c2ce82f280ab1c9c51e872700aa05b617b892c80ab0f0c2de8727126e21e40cd81ab1266069447788eb0746268c4988485133a1adc35785510c46287c02084a7005e22ac4548929124a118c02a84c50e6e33f4174890b03a20a2c2cc8c7510aa214c47287dd0f4a324c0b68a8115962f6449048798e4e268c3938879147a0abc25388a9126223242ce871f13ca0f0c2de804103a20a2c24882b501ce1f1c3e787cd133e1e943b285990b362b2c5e78559084121e63938879147b24bc48fc4bb119121e639389a3008a2d440188a4701260abc39384a7126e2324260859d125a2db42258a3d024a1adc1558933154a26d2393c937115224a449288c905de0ba447a890b10f228bc49e81710e4e24cc48f89f90dca24bc49a86a90f6226760cd81a5136a23ba3d8c3c30b7a07441458041056a1f1c3e687d3133e1d9454082d30b3228cc1b2836301ca156c4ce4727919221e40b88a2f127a0ba448582ef11ea0a2c020893718761f1c3e9899f17ca2504497893503a22a042a98b5d13d60b4c2448727138105c617788f5005e24dc455831d008a2d445238031012605c43d8880500d204d427a84e5021e2cf4415827b0c2e08f243cc8c9145e21e20b6c33d02d928f643c86cb05de23d4017893711560c745a88a47006205b61bf816d0506019c280811502690dfe1bf8b5f0e7e055418a48b9808a2d42391c879119100be49b8723126600bc57a88c90c7603fc1db472395ea1c8c4c8487b959e12cc5ac4723805e02cc4858937046624d42e58723062e232469789408e470abc45c402f816624dc017893311920bbc26188f505d2242c1198941126908ce55e87cd132e1d942e181ab0aa6330c5198197879e15da018c04514f500be05989370b9a247c497802f125a12f400b84ef15b608cc4f4893519121aa43688a1f136a242c2f68991078624ec53d89930f8e26243e9899f1112296c2de81d116321c8c2cd402f86d224dc48f892f0956112c23185cd005e02cc47a8af51216232426189e919de066c5698aba805f24dc0178031032e24c443d89330b9a162435489e91347130c464487b90f626461b488f490f721ec4c88a47019a23224c8c99103ae06ac059828b07520aec3e7881310fa24bc46880b3032e24c450b85b117c921ee0cb8931006200bc059893713460da447a804515ea242c14584ef125a28f44a089350aa621ec1d485b5142f285c15d4a3d896e21fc497419786d200bc01881971276268c05988f51192034c496890113cb0ba448549a3926e24cc51e85cd0b19065e0cb8991925a218e06988c8832f0da429b846311ea1cdc38f89370166) (ReplayFast.packedGroup 6 0x1d6646787588ff7233c3fd4807919e201a3afc8cf0ebd1dde46787768ee7233c3b9406f919e01ba400c8cf10011d9e46787669637233c58d4a55919e29525fccbe71235259e6bc896717d2241438c89f503362a5438086e7121213cc491895d129622ec48d8ce314bb0d74257832104ba02fc63a87c70f9e22b406c87d3029a204c18582ff08e6072408283ab14b90016002800f037d2fa617588de91f30b8448d462b8dfa1bfc4fa862b00220024009880517d223e41768be097d327d437f86fd0c560024009862d055e06fa4fac6ff0dfa27d45f4862b167a2fde1788a8697d31c6437f86fd0d5e162c2088a8297cb1f1c3a14be385ce23125efcbc513262f3e4538be6978b0ba4178890a977f246c5decd79127127d64b386af0dfe32dc4fa4ba580ba01343b1497b91ea24143fcc2f111851fa618588c68e3313e437e86ff0ff2004400988050e321fa417689da8ff31bfc37e84f90011036e09080da8e331bf437f8d39055e25ec3fc82af0e3217225d0c2f112b91c6637e871905e20d3238ccba10e3221e25d0c6fd0dfe34e4006897b8dfe1bf435785850b1218ac31684df802634ea26bc4d712f5137626e84df0d752e5e332899c96cb1b5429284b909352d3e1ba8b438a521d02588c6d50a4a2f22570c077142a194434645198d861462539c32516850b6e36182da92db17ec4b64a518dea31a24b8c6ef12e11a7609c869c948b0cbc5b249f187e22c4209fc6c3027d235e1b789f082ff16ec0bf40558b8a015243ac5ff169d119e36184668a6f1d1c52845078a6e141a281c5370a05140629b8500898b14dc26244458a6e1112221c5370885109e29b84268a6314dc29845058a6e14122a7c54f11ad05e60bc88d682fb05f446b416b82d6235a290c52111ad139627288d689c7138c46b44e189c2235a0bdc17b11ad12c625888d6897312e446b45498a92235a2a6c54d11ad110622088d68a97152c46b45478a8e235a2a2c54511ad149e29388d68a5314a446b45238a46235a292c52511ad10ee21d88d689db13b446b44f589ea235a279c4f311ad13c627888d689ef13dc46b44bf897e235a277c4ef11ad130e26188d6896f12dc46b44bd897a235a0bac17511ad01d603a807110e922f652281751646163c3838ccf0d5a0cdc0b98b350ca622f45704955882e309a494c64b14e5233e4aa8929119d2e2661d8b7f13d524a6178892896e7239c4914a59865a29623ccc799062d26de19589b696df30743724b6d85120a3435d870b12451466396872b06c614625a5c5fb0b8206ac0c6448f969633f4060848e96b30ea46184ac7958e2d62296c7050a59060614683230dde01045648ab90f96220c3e9814d112206024f8cd1d16da27c212ac25519e52db65918a4496cb02fc56a4b5f8b8e157c5774b5d8abe1aea4c3c323130d2d663b082ba939b19842b389cd02a52b960d38ae49693187c55349698c9e1cea46bc8d712d114b6518852d00ed1ede06987b6968f1bf42b2864b0bd52d0e14c837884bb0a3419082b482af09741c0414b81ea055c0a58390966b27ec18a4add86562b72594c26914f10c5e13983168047157c36985c91a5e0ba40118be3141524c619082ba91af235c17889308fd70cbc4ee40f7838a267c07b46118fd618420a9c00f041e024c0a94b2588aa198c35d41c1856a26642bd400380060702148c0030521086600182189557000c55542db80060b6a209c00308252c8e0018bf6962f000c6044b0f80063082558c00317492206001888094c3000c558439b80060e6a1d0c00307410fd600183f487ef000c1fb439f80060e7a1f7c00307dd21d600188749147000c4514a31800628c2522c00314892096001882484f7000c13d4a15800629824fdc00314291ede00189fa80ef000c03b4379864a1eda186c55f0b921622184c32b06f104be001833d081a105c034810f15622cdc120830904160c3c186812f00ed2c1e686890a95fb145c5d0853c95e312cc12b4851865e264a12bc2570941163e32983730e81002e3a685bf075217ec005869b0d3e214226cc27306a9097e2c7825e8047136401147278e4e008a577cc4900452b0e561802288c31184011415182a2008a573cafd004511f623e802294e329c40114a438b1e290a394c729004504362c7810c831f163c0c749e393c6008a56dcbf900451a5634a802292932524011476f8ede008a313c62700452b4e2c78d6a91d323a4011497592ea008a562cb0f00452abe5b78022945328a40114aad992a008a4cdc99b00452a9e553802295132d1c0114a5794ae008a505cbe9004527e65928022937b2dcc0114941978a008a450c94100451b6654480228da727e401145a38b46008a0ecc1d90045194632880228cab1954011464b8c96008a2b3c5670045173e2c785ce8b93172401146cd8da6008a331c6d90045198636680228ba3163c2e841e18b1e0782299c58f0a6516be2d780228b5316a401145a78b4e008a2d5c5ab004516962d280228c9f193c011459f8b3e008a32bc58f0cc115ae2c7856a8acb1594011455f8abe008a2e9c58f0cc5077e2c781de878b163c1e245c78b8e008a2e5c5cb004500362c785d280170ea4257874d0cae26f42354003801a000c00588a1100922f61b787071415228645082f111792a96309868494ef0c845dd49f18e0e1cf439f8a7715c6)) (q (ReplayFast.packedGroup 6 0x3212656c77b18391e4613987909853115c1db8c28994b0fbc1fa850098a70a4c1ae8a5297ff156c0e58cac93631b3c4d84b27964e23024e9c6f506ba2f9c4e9873495e3125c60e42d38bc21692166c6610b92314a14ac2cd052a0b4a16fc2e905bd2b3e36283c3038a267c5ff879286830b9c3658afb08aa277c5788acf0efe02ac1a08d3899471c1c1b7873c993f17ec0d64c9d8502230264dc8c11022265c5724c9584d209cc1c88c93866a230213dc27b106d32462f685ff125724ac4604295852a2ea2254c4a908d5096e1cd858884372b8c10d825b0b4d322e2f685ff0e3a32261a388c098ff1d540738766938f12c44e34c7d8bee182c3fd4c478a22311a63ac44f089a2632127c253049d31c65ec86dc812f025c2224b7596ea24ba252c4fd12ba13f425244db934617fc26d4c6f808a24ca298c8df05d6241201bc513006d136e0d7857a837b1c2415481bc82ab136c0aa853089331154331849898d312d4451472582aa1c92632c56305521aea31bc55f0b12162c2e386368ddb050458d42978dd61bb4400401b8036007c0fa4259852e0962547c19b151d2d7600a8b5c8803100c20083e498c723341978c7710da31844004a058e063292379c3a307bd114636d8450810f14443798a051a2a021c57e879c97572eac40044518aca1142251c5bb0945314e2af85a5155e278c2f089bc9343074452f89a1198d2e7e0e88acc95bf0b9c5b789e291df1724514477f8d9e12cc22a82e718a51b260e88b9e81ef1b240e2899f01ee2b7c2cc80e514a910b62de83c303a21b24225846b101620440e2899f01ee1dfc56f859901ca0f741f0855b0ab210b4026898c918323bc46048f193562f2a477c8f105e223ba1bcc05d00b60a4c1bc4c5b8962277a1e5c3cb0ed531362b285ea989718e42d34c49821204144f64c418d421a6417f4931851a24c25b4c5530b6a2da21bcc29906f130e62fd8bca986f2a444ae439f88b20e7a1a8c22106a12936461832311c114f667e87668837231c45f841b1499021e043853c9863157c2c34a3f91a6237447386150699021e04385388a171d6451f418d8c1206320d6c74d0a15045e1558b35022e01da05ec0bd076223440d64c2f8ec230ea615c9fb072106360d7818c984f17242af85a6959b01045664c1385160b5458e82d297ef071c5564bdf86ae2c625a1c4b709351e363a68b4a809301240fc430386ba1bd414980010eaa0c0c529878d09960c840854b218b0a102c3424b0b93f60c4a1bfc52306fd2b860b3836d07210e2650a838916852b5e0b585270a9d2ace206854e92ef07cc56b8976954b041c084898c94e712944ae49c98b9a2722533c27b0d1528f60b5817d00ed288e220854e92cf0d0c4b38b2093eb01cc22249b1896e1b924d4c33702ea0e4249ec749127925ae4cc8b7c92d31bbc4d8493d865e1f2a48cc4b7078d1fe627184f3167906262af864b156629a430987090bd625d4002818915551c9626d84268dff05f40b58ae08dc72acc4b546d990761aea315c64b15490dfe366896886831b546a342f7897a1b92022c045125a0bdc028404591ea011431688ef005e118c1a088c905d20b7c48585bb03a22ddc0d28c128683011430c80bf0e4a239216fc6d915b5011601780150c5624b438e831d0dc61b4c2dd8045017e232447282e9069e242c477874303a21f343b2837e808b00bc37186d30b76005438e804511ca0d3c1a088ef16ee308c0d2828d16120b660e881d6808b18ac37186d3002a24b4020802f024201143e387cf0f9a1f4c40987650dfe1b7c1e28719125e2bec3fc84f3167a158416c847108da0e8c1eb82df1192066c5198bc485b31124351869f0942126c35d80e10a4a0b6449e8c1112151fe638c892f095e11b446484490d462f1425081d116151c6622584ab08d91bfe37286a90d9e161449783a314451b8e315892d094e1b8c37f872511ca02fc02287cf102611b42258a3c808b2394184804513511bfe1f985610ed518ae02886e314ce284a00ac01512ce0da400a82ed12cd005600a871912ce129649683fb85e2234a00ac9670df61a9c00a88f507f61b942ce88c887f7259c54a85c90dfa1c046118725141a239405f8bdf1191005631587190d5e00542c280dd88221daa00ac7f90e02259c611828d14e60d1c5e989f5037606d40cd8719152a1bec37f86fd0dce1ac435985c9078a043400a82f110461c8444f88cb01ba22fc2528a5d118904362798bf6802b246408684ff002a29041fd4919851a0c8405f82bb0f9e204c48c82f111a9129607984a50162055421347f98ff2259a539c96714e630863fc88f4983b1d2c61e4a7392ce29cc47782f11181305636984b715b529ce4fa89670e02308c37e86ff09be0c7c539862b12ce2a543808c230d5e30542e484110b09305654287c70fa62f9c5e7c2f117c529ce4b38a950e02308c4fa819b0df623242ce86d305d22f145e783d292cf259c49c48cf919e29ca3d8c8cf0f6105a64678168892f233c24b4731919e1cc21bcc8cf06f12c4e4678b12931b233c4c64a01919e2802207c8cf081d006646780188f3b233c3ce407f919e01fa21ac8cf086930264678cc89803233c617465b919e196a1cbc8cf072d1d3e467874e902f233c40b4b67919e2d9a5ecc8cf17b12ea64678ba893db233c4f6485b919e216a1f6c8cf07d9) (ReplayFast.packedGroup 6 0x230230dc61b118118c6110863480d301a4460420f841e23021a7c34f118106fe11081be843f087c460423f847e230211dc23b118108f611e88c080d701ac460462f8c5e2302316c631118108e611c88c08483090446046178c2e2302314c629118114ce31688c0867f0cfc46041bb83762302118c231118109fe13f88c0868b0d14460433d867a2302132c2650a651e662b487fe83471bbc2398815101e1f4444481a312611d4e05c87528adf130c211c54f081a108a0d1c1a30ade280a378ca7d126d06c617889368347203c444880b034606c402086ef051a280c4e085f50c0e31d221ec015087918f6181897c84a3212440a80bf1535082e10588c0828b094412986dc828705140a14237846e23020fbc6f10c7902163ce8081010a07da3c7c44d16aa1e263c48806844b0c9c377829303a22a043ea87d90fc2269c3b282fd0e2a089411181f28eaf0a2c3ab819f05690d1e1a3878f0f3223023abc28b056a264c0d487568f4300fc0148c051a510af615e88c08f1f0c741a389bb118101be03787c48eef269c631425980360964061475784b21d5a3acc1c70b510a063a58d1e80c718c41a3828100c50d3600a88d9069a06ac461872d85da237a1a6c46b0df6238c5438645118a1c0446382930dfa1b9c44f88cb11be13fc176834d117e230c52e88d28e4324d41a646bd86921af2322cb6b11bd188e2ff894c8abb10cc65389ec88d7237c086c10d1191117e34f8465089e11345d58a16870721d44cc82c2821b043446c86450686230c1a388c1063a188c25e838311ba0b9c462855d1829043631184bd11a60ea425b88d50896129c1c188dd08be043423589351935188e1c188dd0c46191446c82ed11862cb427b84ef08be043445f88d3126a322c65e8a9f1182266456e464599ca117a311c34711820d0c46182e70672231c18e88c5070623742ae86d311b20b0c3e6899710ea13bc469455d83a216ec284c3170f5a1f243a1438391be142422f861509de13dc45f84f3150e0e0c47188c90e3a239c2498343118e23044618cbd0aba069449887c70fa60b9c462835d163115762e589288a13117c30a84ef11a613dc45f84f3150e0e0c47188c90a9a237c38e88e711420b9c18e8343118e2314461835d16321f543e48bba87070e0c22f8a750a9a28bc46f43838e3e13bc22f88d31622235425588df107617342e58bc911b22b4c1e1850d07520e0a22fc4e308bd121e3108b2088bf13cc14344078c462302123c6a70d5a1aa43308b2512c9059633f82470ced051e3bb87a102c904fe44887d30a2e0d945e8813f0d3a051a19ac281066a0e42067ca89019e1ca21bcc2ed18410b362a78ad70a4228544d485090d1d079e5b782cc804b079c65f802486072374150c2f1005d079e0128665005e009417681d1004a0bc40f388e1060611f4150430385e21ca415042838e4222fa0f3c02503a216c433086e51586071c0e885b1004a0bc44718c210516079c141855f0543170c46c4283894e1ba43868c2100820bc433085ab0b4e2dbc48c86390ca20fec49e8749117e1f2c591831d065a0c8c460892317f627ec1ab828300ce1cb4280889509aa34d434b4025804a07b62e1897283d70bac49c41b989c604662798a24804b00946604033851624f2012ccd519a207442af8ac3127207ac0f385b10392073401d82c919ba00944918033118206e43118281066a1a3c17a844102f630aa019c9230e16261437489390066139426a88ed06621c5444787d10f822afc115890503f60ccc4fe410b86660462019c2211246261437484c70ada24e4361894b0b6217b458985f90c1a1eec400855d0216241414587e7065a1f1c3e689c10f7e28d438583f10abe28a4618876b00662204592896509e20e5c02e88ec82170ccc08c8c30804b3374561898519aa1ba466884c703a2157c4a581ed03d6079c2d881c900760a4c1ae810b1106223c3e9814d0fa21f04324897901c224140dc88c1064e0bfc08180a106f208b42f68b13145230c43ae83a317c20094150845f016602c2085cac3130a0d74149893919ba199466a86e919a2131c0e8855f0ada1b0c4a581ed03ce16c40e481cd0076337c3e9814d1122192424388c10372188c14089050d0e0c8c4bc863914a60bfc3e68735014204f438a85db10b608141818403080e1ee43b1878f0176042a243c7d30c9205341ae82930cca1ba4263856d12721b0c4a5832717d2294c17f8905040204f4243860d0e29121e44888010c8a1d642ae8735105223ac243844699bf335449c81e70f8e25e4298437986ba252c1bc84e511d93376561898519aa33440e8893903ce2fa4482828b127a23b4274890505161d241f8855f0b621f2c19688c10c461daa66accd107f20fc40e8855f0b62260c660861f13b61daa668c1d119a2171466a4a598c0629643f34cd58b6225f46968cd5144a335e2088a2899ab157c1f9876a99a316c40e881c70b8a25f4667cd2d145234e4661caad0c96198c1e385a8836b06d44604ac383a2071c5618b5f198632fe65f82f1199b171446e4a2b8e0e0dbc5154cc980260024008839c998f17144bf4cc383a2071c5618b5f198317144be48f18c060cb44788abe97db2fb44bc4ac38b8607440e38973158632fe2e2802e95871b34699872715860f1a658c1b911810e862b383a0995f1b3c4974c858d8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fa1e4c28b160d0e3e1fd82ed18420b9c08681ef012a0e3c47188c511c20a2c374874915d50e3e1768c2103de32f41fd810d05ce0254471889f119623141a6828b0926069418487cf10262a5c25788d91582187c52e8b72870b2b9c36943418d9e12cc4f4433b850a05cc1c2839085870d7449141978ebe2c4a086c1ef012a1994471889f11960434470802f05da0b9c61088c50586234c25e88a1032e23642e689b111aa0cec19681a50f610cee0f782c311a612f44508665012a238c017819711b217344d888d5078616f44f486a905da308417388c50516043447088cb113e327420389850d0e066c31c87b118160c74197835706820e420cbc33b03de199404a802f0586234c25e88a10b6e154c1768c2103560b9c46281d11ac230ec3e387cd133e1d944cb8599032e0b5219dc1ef0586234c332802f05da308408688e1065e13c445f42c38cca07bc01782ed1842043447082c3193a0e3c46c833b063a080c1978c23117e2b840ba88b109ca27ec27a806704f70a1c109827a871f199404a81ef11c600bc1618c9d08c60bb461082e7118a0a2c08688e11ac21ba42e68c15080e26c434388d5123218e422583c30b7a15445ca86a4867719940f7802f0586327408688e105da308417388c5035630ec3e387cd13121f4c0a689971112089419d88bf02ea22c41ab8a990dba215c2e58661038e0094556838f075229fa1c7c3570cca02540f788e3005e0bb461082e7118a0a2c08688e10dd2232c2f6868f088210ec4fd82871246131c32d433b83de04344708665012a238c01782ed18420b9c4628c3b131222240d587cd132e08943e788130fa20a2c37488cb113e02fc50185f50752170c128845f08e10b0e23181ef06760b0c46c434182ea22fa19dc1ef0cca0254471802f05da30840d2810d11c20cb417388c51196227c2e68c1513621ec446a42c383de04344708665005e0bb4610832d05ce23143a187cd132e06943048b5284b706bc304881510221f444cb8b1519a5089630383af191a15e2101c323118230820f7c665054102563328095005d044e0da8886814f0e7c19d409f8b7a30fa04ac37900820b0c17381ef0b2e17341c785bd012a188468d868f0c72194c21f840b146201dc2c2858d0aa228440cd814f07222f3c18e828b13962dfc15a40958586165c2e682af0226193404a86af0e0a080c12d800900220e6c2038584812b044c32682c30b2e173415786cb012a0f24004801100261adc1cd85850b12137c20340958ca607bc16185970b9a1b2c29682250d1e0254220808d16720b9c1c783c505e20e1c5e9809f0d960d044ca850509aa052c0538134844b0b9c0f782c30b2e0e3c2de82f10d96187c203854914561cfc49183571a1a08944704549834a199428685230a5623845618abf03a20f4e3e381c5133e077446a411385ce07bc16185970b9a1c7c08982f1055e1b2c651868d0d0e187c309840707a6152412d873d184a14ac04fc09f11c1096e35787050406002400884df04b50f4e39d8705050d0e3e38f81130d961c9c3278b5f116a1cdc39d858f0406076a0f7c2f105ce1b2c1c58a15193a0e3c46b81ef12460c7c13481a50b7a0f4c3e6876503e6074446241ef8e4e193c0f783c6858722f41e387270b8606ac38f866505e22f3c14581d1137200e446a89d50e4625dc3cb80e710aa091402787d10e9e0b0c03748bd85ce0bc446282e705e22f0c1fd856d121e0e2c50a852f0e8222f4327490f85e20bb4610859705922f0c1fd86cb0b860ea445e864f0b9627e445a8ca3121e17b4143892314fe185c4cc8a84917b22f411988e1017e1bec35e88be917b2cb41198b69017e212445f87d1117a25e449148b58c9e172c68d459785e2236204fc66515860a2c164835706de28c4491807915c61bbc1918a99163207443ea87c90fc21d0c4c983d305fa0bfc04f819b161e258c4a288b50b2e33f41e185bd0a2a302c1268766961f28c41c389c895c70f1c3934ad39a162672561cbcf13392a6e3a68302868312cc1a045df851a01040a689c10bbe2872108c569042217aa546c29317a22e6205bc44f016e11b2543cb9d10162eda53ec61d142529ee3a685fb18d529d63a38b7094cf1bf449a48c185da0da23fcc7f90dfa187438e47a1873e120a2c0c5810b0d10f621e88c08e431e84460406380c6230219ac7211181088619a88c0821708840854a619852230213dc27b1181086e110821a8c6f088431b4a3594ce2302517cd29118127264e488c091af088446b49cd939a23020a9c15311811e563ca88c089bf088426f400584420012148c291118124d649a88c08007000c460497592ea2302097c12f1181086610c88c0858308841604887910e23021dbc3b7118101b6110806c93fb2fc446047998f322302249c493118126d65e388c0806b00d446046e18dc2230220ac4151181221644288c0930b26d4460494d844229ea049c093118116062c088c0906f20dc4604929967e2302401c80311810dde1bb88c09233321c46049058442305a461cb0f118122c65fd88c0883b1074460487584422dda415c82b1181216e45888c0905329844604825966e23023ffc22115c51f1641288c08f832ccc460465d951a230231ac65d1181019e03388c080cb0194460420d841a230213cc2791181084e10988c084230844460461d8c3a) (ReplayFast.packedGroup 6 0x1d1c37482ef18420d361d4817685972924122401d803a0bc4177859c81271f1c441834c803b000c0d882cb00520efc54986e90e1a118c001874701260bc4177893311ea172434a855f05d20f1c485801d17d6091452484e5076e221427888ef036a06ec0398aab007e03b4062810089e3157c2e4866100060edc442876b19e60fcc32f8c2681270efc165809305e224ca049c3c50e1a00a454984f109560bc41778caf125e23d400e82e90e8e1ba404944f195260f1401485190da20bc449288a905de32bc48588f5078618fc3a38a0f09e114661788a930e1a00a417788f5003a1462049c90b17d62dc41228093124113c6225863f0d7e1d1c374828b09e1146617788f51152249431f86bf0e8e1ba45e2828b17d62dc41228921012624bc22583c3141e13c6251884d109e269c3bc88971772156428c409381260cf421488ab076e20140dd8069047e13d441542cb95260efc374802900062a6c178892511520bbc4ce893311ea10cc25786d300820f1431f8a41178a27dc497850d093a038416543bf991e0bc41778c6e80530a8401483bf191d122e4ce84330b86122c4f243bf8b5a13bc54982e905e2242c4ce85ad09e2170c219874b077e24bc28984ad0916173461d84e7057e13f44958a0c8b9b0bc44ce874b0f9e20d429c448b894a122c31143bf952616b426084f10c0a0bc44ce82e9121617343a584330516170c15784fd08aa09141df88a30c4e184c4db8b930c45189e49082bd09321f1a309c7250b5a0cfc27c84e71056109c0ad8310877f1154178899d05d215b426080fb01da2bcc1df84831426001c01683a30c4e18cc31a82ac8b9b0f1452085cd1371181633082f109de172c4ce44f18b5a130401482f109e114260e884a50a1113c649d8051126512661ae86f5112212645ba448b97261d0a150c2ef184100a601484c10b5900a601482a105e224b454982ef11ea010445489250e8e1ba438682e9121603445a589330da613c4122821b0faa213444a8b9f09462e441e0848b0a1a306c49740d189e2291a014c0030b5a00a431e4035865a06943e5402980062a6c54986e90e1a181433086d305de0bc437288f5126616c4219801d0bf62d2c6a68b51148e20bc43380d1193e09a4309892f08aa120c1df8af3005200d2309c513095a14e2302c2e915260bbc17888f5121618142e586e48c0b22a449286df078a290416585cd98ae24ba2e5ca41195d16b6178892c8b2f0344122458d8c022f2a01ac0d7006915e61a282448a93220c44787d30fa21d5a296c85f0ece147c53144a586561294122450589e20912258c9a70699124e67e897887f709cc30183fa891f0cbc05f8ac6846312b4481421b865e1f243bb41898ac2187c36d85c71692192c5a381891282086c118447d84e60694302445f82ea09121fdc5c503590af649181ab04b9091615e88ec828b051433c8243048a1b72160c1c7189505f60be8a22832b065416043d38962127a1e4cc931762083c1548861161609fc11c438f945e0e7a1c2c407154d0d364578c77119a3184247880086832f4460042cb8c7e1d1c3748041051607444df8b9f182216b43d5886511061f5c2ac836500aa30f45dc88971a461cc2161c77b03e50af645f82f111c909ee15586d88433000c6ba412f8006237c491816f012635bc13d881f00d204d408a812f0012185c10c427b8556044420a813500ce01ac4fd87c5144907be13a8c5482c3000c43c411393ea1a22086c1b5057903ae21d8bd4812b28544d4407b841608e2001c665005e07bc04a88e300f6044c0018345193a07bc08682e705da308407588c50e92227c46581811846024c5708795104613a403484fb04f5000e0f7810d05ce0bb46108003079201ec16588d880f7044c0758463094a07bc470400385ce2c1c075834103de0f1c08984fd0b9a0b9c1768c210082043404a88e3113e232c46a88e10a261ba43a482c303a218ec03d87e900061ec41968160800706942038002858719842af838505862b120b0c4070a59044e0f788bf03de0b9c462834d01d60d040f783c70b9a118c1768c2105ce043404a866511c6058423e855f07f6282c0d2811282c3235425685131196227c14585bd03a205c41e9863b00f6039436e87e906c628fc470832f0dd21d243488ce702c230221a6c34d071d10761ae8a98869b07bc173834d1189102e5338808869b03ac0f782e710f623641768c2105160f1c0758463008204340f780950cca06ac471889f119623541fd8513069a0cd451f832b136e248c3d887c70dea0d743e985cb11221cd436e86390eb10fee47183cb806623821c7c1ef117d03ae0f7838f01d622fa001c3370336069420e8c9d13f6000c1c840eb83de0bb4610845f11c2141419683cb11b2124c64e810d012a238c3a483fb0dd2102c19b82e7118a010425783a90f021f5444a80eb0bda000c296822117be172a296cc9d066e000c3438aff04410f2e64e840b066e02542e6840700061a3c343822106d610341e5449388160cdc1768c2103de124a282c10d012a07bc471845f11c21d24205833705ce0bb461083c90f96124e0cd8b2d034a26144e485cd080e2c9c64e86b70ac227ec32e8d031505102e04a81ef021a0b9c1768c21118a0f24491840b11c6227c465845f11c21d240c081a5149a1f2a22fc1ef069a1af2205c1ef071e)) (q (ReplayFast.packedGroup 6 0x17942f5444f864e248a215c1ed0b7a19944ce837f08561b6c001891b080e17b454986e9089a25ec19681a51a0a2afa226c00317d110ae0f680031a5a115c20385bd0abe0fb40f685bd0abe0dfc54985b105121acc215844d0b12113c5eb8be0889f25ec196859d09c1113614481ed06fe2a4c1dd8b17053e220448d897b05de248c012835d065a1d0c45382ce8857066c0d2858912f60eec14f43ed89a61aea0f6cd33000607b21bfc37f0b7a331c1bf85b10abe0fb461886190b8a25f43308b6f155d0fb62af837f0b6217144ce897d0cc22b7a1bfc5b1000616f44c1805b1512187c06783b50c96025c3154361870a2a9c19689c486bf188466b42fb89d6091216dc2a31601096e274824484330cb43a1420d86ba0b6a102c00311ba305446988d90b82123a0c4c2fd05fe081408483ec825f0c74196832f064604bc122412b83560d5c5cb800300b6260c2b2864b02562a4c374820d13f6248c4bc81a30f8e07ec0c487d30bd61b743538bf6841b1104142868a83470c8c31389788313000c2d8864b0aca06ac14585d7008222ec4a581fb0bd61a9c3848923064625e43e387cf0f9a1f4c0a687a50eca1b7442b8a8b05fe071c0e4813d014216bc20783c103f209a4345842b07be0eb42d6800080b3000c48d828b172e327402d898302562a4c37480411176252c2a58391044222c418e8923048a0d740d58c3b0f8e1f343e9814d10ae1b745458a5305fe04f405081c9081e000408480bb075a1d8c02c805f13d904ae5cb800300b6260c5a781890876110403b8a310b1e148c5128703140a2cbc474891b0d5204ac30b820d0bd506265cb8b4f142a000c02d89830d161a342f685b103120dc41b7891b12460c8c12d8219034618a210cc00304322cea12dc00300b6260c19184e5048a13844b480bf12b90866001805b13060c8c2f681a3835e1d8455f418980062e5c5a78a150d161a3446f80030b6217b45cb805b130605ec172839112360c740c2c1ab185d04ae0d7896b157d03c609580f1017e05f6272824481e3202c3e3800310fa259446f845b0a42000c02d89830972228c078891b1326139410c412b80060ea402d89831176252c3e988df09ca13442678245043202fc0958185152624e40be89230346129c25589651146038407886491235061600184e5048a02fc02d88df1306086426884d302320f142da855316ca2594567887f0dae246a0bec00302f6088417289fb1236110414581ab0b86153c2538028825702fc30481af0a32096c3e68471132e311208cc70506fd0206328868680b7138c02d406183fe08044c6405b800624e4001805b0b7a07b402d85b108c213bc3b7405b89ee091408c86130c2a1bf44c5897b000611944b9871d126a0c7402d83a315120f5c5fe892708d5016e30a86fd131625ec277800312ba02fc2328935034a239c49189310f9a1d943e788130ed21f1c0a6828d0e3a0c744b988bb1296175c0be8a9308e21a7c226844f174a016c467818506be0d8403089ec80b70694138805b025602040fc4185820a05344bd828d034a000c45d894b119e0d741af82fb12361d9c0c481850ea9119630a86fd131625ec277800312ba02fc0be8a93035618cc49189310f8e1f3c3e68813132e119434f83a908e1119647584650aed18ce30a88e68c27046430a861316e5189e3e3814d18a5184e08c86150dfa262c4bd832108d6046437e84ef000625744bd80bf0c2625cc49a8627034a24c2313c17d1526000c3e387cf0fa6204c239846d074611242258a8912ca0f1425c8aa117f1184e277800312ba25ec05f856d05ca246c4c987d11496094208cc003023118162aa85f70ae9174617e8cb303fa31222a6c68f0ba2193a1c4c4e3144905f600181b90c9a05f42a6838882fb19343028741172e05f451846058c9a18542a2868b0a5228545cb43898df6185434580030e3a0e2449c45cd8fa21d0a2d6c40f175a30022cec7490f95155e43a893688df1e8c49d83fb126d0efe48589b912650bbe02086c311e50aee2fd874d0f9a26244cb888916f50a86005899c83d327ec18841b3864e28820cbc6ef0fc6222417e82ff0e2a07f40848105032d06c61bf8a9280530ea415d8a170f9e1a7c409846e803b000c0d882a105e20efc0d98a93005200740f48925115200f45e241e98cc2130c17786e5178a308417885b10d860a2c49281ab075215040f489230dea0d743fc831d069e0ad412287c70f9a02fc3e9814d132e285c5458c5305fe2a7c5c78557040a04242fe83ed87da1ee22a0cae510921f444db84f189ee09120d9c2a109e2248c1df81b3003a2a4c27b824506420bc431f82e91712242a278c3bf0366007464881e909e221243e8801d05de308401484f7048a146605f8adc89e316cc2a9891083d324ac27182f1057d06ce549801d077e00a40f486f512460bbc6108c9103561d2c31f81b283d30a8431f81e911321e6c4f58bc483d307a417888a883d31d2c31f86bf0e56145c62381e90bde17f46488923051a06ac5b4883f10862e744348af083d32a8c421886918bd00f63d487f50b8212bc1d4843307ca013c1ee8895105e1f540f4864309e21b0401e44f18e9601040a1869d0a8107a63d487f50b8212bc1d4843307ca225443387d503561d2c02081b3187a311c2f785fd03d2125c1b286dc877f323c5498029003a) (ReplayFast.packedGroup 6 0x140e090850286a70484283424582420d4a08dc121023504d609a8244869f0d3c12244f589ea09120b3c1670489019e033824480d301a4122413182620912066c0cd0489035e06b824482e705cc122416f82de091227ec4fd04890cde19b824486930d2412240c5818a0912065c0cb048901ae035824489f713ec12244ff89fe091208ac115048904ce0998244821f043c122412d825a0912088c1110489109e38f84268be71c7c32b45d38e3e174a29ac71f0a6917a63a28a928bbf1cec54945dd8e7e2a4a2e8c73d1525172e3a08a928a5314a454945b58caa2a4a2d6c65915250df61be8a9286eb0dd4549437386e62a4a295c52b152514be2978a9286df0dbc549437186e22a4a2d4c653152516763268a928b23193c549458f8e722a4a1bdc37b152516063668a928ae71c14549456f8e062a4a2b4c6d51525157636b8a92864f1c1c5494325864a17420cbc327032d10b6256842c827f1b0c09f454d817e1d4a2a5c569148504763a3811c8a931bdc2ef4527873220f2292c5bb0f21148e35f89d28a43000c2b742518356094227bc2a9139913ae191896883270a344b841918322064a04fc6c5013d13a62e5883a879306d41e4447d865611f2272c5bf193d135e2e0862289a31afc5ff44c1836a1602258c74d1771128e36389ca893f1afc251418d865a0632228c70b134907c638481f080c70fcc03141538552054a1dec2a308a1008e1de8b6e803b008c00e40f98dfa03e2058c561016111fe0018d6688e3000c6964445800632d2215c8c103d50fb60018a9a81f3186451340ad81f2303405643898e3a34ac30e838887d716ec48d895d12f602fc16342558f92269c15a87170336095216fc2df09821b4a1f3c0410fa21f743ab43db80821522126c24d0bb90f663e484b086ff084c18843639176000c45b435f8a462a4a1a2c8df067b000c46e433b9296000c4a34333817602d44c642dd8006237a13bc2770c221f0a166c4af017e0cac13981a500820a3449887c70f9e1f340a688910df220d43df87a313ae29445b388ff08fa17cc2ae42c7851606941398c34854f0b94175891b043225ea00cccc1003216c42de855f15de1b343278a57053a0f1c22a82c7144a34b43718a691a8e2c4408983bb054d0b1e5da895103220b74640429d87e627c201cc03900762b34452429b867a091212ac5ed186108a609e878a83e3084c62641b387ce0fac30741758a4a2a4a08cc76713da1d54100829b1709025e04b868482172a4c4be81191acd03764be8071152611042a68a3481ab0a4c620830106b20002064c0410dde0a343be4095863e095203ac2af05e900660f6801900060074666406d88821a3a00cc939003200de6bc891a8033330449c85bd006e16c401282cd174e260c00c8a9300da0cc4374855f00ea17b469687151106223c3e987d106161d0c491897b053a042c16340758abe01d200cc01900db157c48c4019848a2a4c5d389830dd20b242af801912f60254491835d05260c2c19387d50fc2269c17f810301ba05d419d806d01aa03245f0894280db01b427a84e50ae61daa06ec749036502562af829d058e042c696807581ba28a200ccba713060a2c196874306fe1f1c3e6898912461f4c3b287bf11122b3436e814106ae0d8c0d2832d048a1ba43e587150e9218344d4809504d201d40f881fb003208a2166c02512722a4c199897b059a091419b834506fe248a166c33312f600dc18e802512ba330449c88bb129616f454985b1017e0e6c5dd89230f8e1f3c3e689890672324c3e988130eca22244c181a5159a1b744ee86e902820d5c1b18a030e3217b42fc860d12ca0b341af81f104d209c434389ed0c96131c512435f87b61e3c23642cd8b6210ec07586ff04d20b340f884a707b211ca199c31d0b7a157c01b8cc112722a4c2d889670666260c49186e907da223c38a835f0b210fb601287dd06150f4e18583230fa6024a1cdc30b114e29da1bfc30b114e2a12170cbe712450b6e1728938853f223c3e88c3b124d095661d88a70615079e175897a823b1ba404640f38b8a24da01bc0370b7a330433081ed0b6217144ce82e703cd02c630d8a2e811b069452c4037952607b41bf85b10cca26742de855f085630c4514803712f60954046864b1a72115c0798b6d01620b6c491897b03360c8c2ce40b183da16c400185bd085628a4332899d006e02343258d3904aa25ec618819b06fe02c454940f383da16c400185bd085628a4332899d006e02343258d3915260dfc12a897b1862066c36d80b1923600cc12d408d84aa28a41da8c31011a198c36d83c7022616a2046ca29076a0eec618855f0b4a169c1e38187022611541cd81bf162e03cc64e8b250d122184222808d00e202c469c84270bd2127c41b847f068a0472058c0f308aa137426b80b108fe127a12aca29077630c42af81b70d0e095464e83c7037e198c0c385a6836f28a432584e11a7100de0f685b1000616f42158c310cca26745f0803709c206da12ac6870b52169436d8254836f28a4618855f000634e4667864b0d0e11c42d28a1504aa0f1c29383d2806f2a4c0f6837f0e92000c2de85b1085630c40db8a2907760e7c14f855f196219944ce84d10216248c170891b004a0fb401b824689a3000c6188a29076a34e4667864b05c2044e12a811319e511c635386db08cb))) (q (q (ReplayFast.packedGroup 6 0xc542b58c2d0151048646088f500a224ec01788a9077e1bb447b40fd8536083c0a98115063103be49784550c1d024632087f30fee267c434859b048619f2028c029125a00bc07780fd024201442598c1e80a303f4014892d00a20da404888f4824300a4496836911ea03f425e80510123024449940fd95ea242c014892d09de00a4496836911ea184c49980ef005e1d2c07b88c90916139c15f892b124212643e382bd09f903de014816c81df075c4c882af18de0a2c54a883b005224b40178003124a22a42e08091035603bc277871d01ee10cc27e8a130bda155c25289b70bae178451d87c70f9a17440a687650f7e265c3d1835717660c5c0e78b57045619ec19281cd01fa0822077c029125a024427382c9152a20ec0778121067e0afc50985650b6a177c2e885eb02b6055a090c1ab005e170418e8c3b0f9a265c5c787a30f7e1d9415780030bfe136c2ab8bb302420c5c0fc822b05f207341ea82090cf603f63da885c81ef2a54014892d14fa1c72048c1ab0aa600bc07780910f92210415e8c9112ad03be01484fd125902463ea802f012218e431f883b152a17441ab8b1903ad024642682c4810b12840ac8426808b24542bd4029919200a449988c1008a02143084045808a00bc1a785bb005224cc46088f50866184419683ed149d01160228551069e230447a8041005e249445484dd1276232404283ed095e10cc048892f08960f0c2ca80ef10362f044c785150a1e1c6425489d901820acc15883a50ef20a5c3758755092e072c4034091869e0f1402286b50d52154401785bb118223d425d82e90936242c286828b03a232143494085869e0f1402286b50d52154446088f5005e130c174890b05160244497860f094203846084045805224cc4608045010903be25788190fea1e4c11883a50c450216017834f0b7600a449988c111ea010449288a912762bd4485828b03a203bc1f684af0866021458c8b9f0282040c07e892f08960f0c216859510360e941d58bc10c4603dc58d82070f560acc0f94103886612bc0e880df0c7e1ba450386010be227dc5ad8d23195a015207ec485118223d457a890b069e22a4492802f005224cc49d81d101de0fb42578433010a2e7c07083c501fa20bc29c850d123e127207ecb9f163205040e8828b0b7601044c789a707b2081c4ec8ac9056603a458d87830f0a07cc4f387e50f56156c1b3899f03a502162dd87d50fb21f6c10d87650f4620d45d1853913de04ec04240ef91822bd4485893b069e0f14014893311ea118c001862b0f920864048892f195e12dc081860f02ea1ac422e845b05e612742ee85df04ca0edc07e80ef04be16b41f988c30a420e045868067053608fa081c02f118223d41a783c512762bd44858091125e0b2c25b8caf0c561f2410c89a703a20a2c2dd80291266010449288a90c7e1ba43a3867507a6281c1b28bb907b20d5c490831d094615641dc80e10696128424e889d11361ae4358850d0f660c5402a81030eea27b21dcc67506ae0d9431f81d1008224944548b9f137e1f5c3d5889700aa1cac5b0850d098e126c5bc83b70d6211744948313100a20ac0dd83b90b150b2e0208855109e1f7444b8b9f01c20d2a048c62b134e230447a828b069e010401789251152112c1e184ab012218fc3748747140e283c4e88bb914ca1de2048c8c111ea0a2c255844b148a0d3c46482cb005e16ec0e883c30922039c07280e10c56263c3e48041124a22a404885f9104220743ee87b30f362c6402a817f0ece124c3a740918986153c2908091020202cc38c462b869e07441e2802f0b76230447a80410faa213440c889516322e7c1ab80e1069624bc1e18793093e18a62cd850d0c72172a1a5c4b7093a14340ba863f0dd2320a103c98f06962a3c34b41cb90961eec0e582070ee1188e1e185bb109a188a2cac4af078610cc2dd8595074a0104225881b01260f644cf86238fea0c140bf8aec89bb00a4309893284c3083c0cc870b12520c6413084dd0da2078220ac11108290b7e16f88c88953112c254434f919200a416f89328543232414589e48053230447a802f1192188c15086290c6624ec257862b005221243e88c3b178900a61d481ab0b822b9454f85770bda1a8438e8029017e0d3a319c2a10c46230447a802f07da2d2a314c2a11192230447a862910921f4461d89e48c53230447a81ab16d10a8618e86231192230447a81ab005e17042b688a905420ea43d484af086624ec3d687f507ba0f0431486610c561c7459885ed0d3e112c60c8957125e0e5442384bb08521fbc4098bc5057e279c0e483168c57230447a8623119200bc49288a9152a0ba401e890a8c5300bc00185cf09d208c44ff86e48c47188c49d802f118223d43148a5f10921f442fd88c9035615b445482e912f2242c47b83bf0d921bb44e746298cc223240178623118223d426182e912160a2c2e0893b0bf606ac24782cb00822a7c41f884910861f4c3e887b311122af415a80b316a2304c27a817d038e2cf438486270dd23362313c5650b6a177c2d78175078d188e46488c111ea06ac01785c105d2242c14583a90a821fe418e834f187602fc3e78a1710262342310c9c31539184e46080448c23011449d42658bbe09942ee460f907605d45a145f98a1a05d43c9892e8a0f185c51a43518b521742090c12106a1) (ReplayFast.packedGroup 6 0x2a449988c111ea03dc028893b005224b401780910906301422b8b3d09da105c2c285b1086629ac401838e812300fc04e80a91266230447a8041005224b4017892511520e8c69c83c504b613842dc84cf0866306c49783c3046212b43f987f70122267c4188305013723fc62a8538811f2324174802f0b76230447a80511276000c48580d31216074446088f5051600bc2dd80a91266175c1fc803f013e014449d8041005224b449288a9076e02c404786ad0d72026c402821102b218e4389888307b6267c628409b805203dc35683c51182242c01f809d11ea014449d802f124a22a404d82ab1156248449786ef16e21ccc5f68ab915920d5c0d4819f110617744c6839701861434504408f81621584047819b036a0e7c3e586d8811f02c4370808f073e1b7c449408f8f32084413181e0807f2324028893b005e1d3406485470e8e14a40ba8029125a03dc00784e109da2cf42b780a912661584282883b186616c446080db05d20edc0588121015a120c36c81010b0600fc047808b048208ec18382448193014449d802f0e8e00a4496874d09c213b459e856f107630cc1e285b1118223d460d85df0bba24bc31c8357078623245e2828b1815003e028893b005e000c00783f9019203bc3a3883b027503be01780c90b720f1400784c7013a230447a804100a224ec014892d124a22a4464859705d2242c07d81d1043603bc3ea884d0f5a0f0c58c8b9f00aa0c140bf814113d904ee2b9835f04c90326014892d0192199c46440c9805e13a41e2843300a224ec1f68029125a003c22b8017013e02740548933118223d402089251152158c0ac80c90746133c2c58c1b0bda24bc38884ad134e188c62c40c9801e00a44968457005e13a446088f5078a03dc4648429027624bc44487f70461003e0548933001e1584014892d002e1204064413b813e02a44998051127600bc1f684e902b21c4a077c029125a24bc6578c5a81b7230447a80511276000c07740d38aae0d52064c02f0b7202a449980511276230447a80030b1603241db400f805224b400b80a9126603dc69c800f076e162c3db88c8801f00a44968863005224b460780d3005224b400b80a91266230447a80511276000c007856301b616242d880ef8aae0d545e240d3805204ec496409f80a2230447a894d16a232ec18e80a9126600a4496802f01de096c04f84fb167902760548933118223d40288029125a00bc1fe809d063a32ec5a8894d01de096c59e809f81621c240a9839f0b41027604f80d300a224ec01786010b760fb455a8bcb04de09d444187d3111e1f4457a88c111ea2494454890b0516074456686dd13260ad40a0809d0a79027e01788c111ea010449288a9031e027c441888f0fa6267c3e887b311920ba448581d1159a1b741ed82b500aa050407283c319fa05fc3b3409f95ea014449d802f0c021c54377892118ce1a6407b8029125a1b9c0b680a91266027c1fe890b02ae13842be83bb0b0615fc59e854b073e09ec40240ef89d21412069c42f005d027e46088f500a224ec0178003013e16ec064c55706aa075a04fc3fd118223d40288029125a027c65d8b510196035c40282a901fa1c244f0409f82b602cc028893b118223d4014892d005e0f140c781ad0e9a1d1c15b87c70f9a267c3b280c901a619bc04f80ee81a700bc2dd82d903e5032646088f50166063c028893b02b600bc21781ad0e8e20ec15b87cd0f461f3c3d287c7133e16ec06486010082072c33d80d303ca164c1ef40d3933e00bc2dd8029125a005c0548933118223d402080f70b3223241e180d3178a24bc1488c84839716ec3378bda835b02cc0c788c111ea26b4028893b119a00ba0c7c8c1054223d20b6c60118ce2fba0adc6990aa200a449680170192014449d802f0c0202a449988c111ea056c18e80d119762d4421884b10196035c445880508120aa4107805704c20dda0adc02f0d321a8405980511276180446089af11e904ee2cb88c88193014449d802f0c0202a449988c111ea00a449683a3080a03242a886a10d3204ec05980170b16056c1db845709a6096c2708cbb09d212c446486bb111e034c3e882a51326242a0adc94d117104ee028893b005e18041fe88c111ea03dc014892d0906115c59e8121129a1c5444787d1034a014446088f50fce24ea090c459024103264648bc5015224cc4648051127600bc30083a30276101446088f5005224b414580c90e9a03440ab80b3002e031c0698993117220141488989168a0566028893b0dce1bbc632892082af074401785bb015224cc028893b118223d402080f7005224b42418455125e0f0c2cc8855109a1f4465c821903362982064c02f015224cc07b88c900a224ec30083a3027616ec1ff83fd118223d4014892d14d6055c06487171976165c241825b08b229844618b3c8193074401785bb00a224ec46088f5008203dc014892d1152220c444888b0fa6267c3d18b9f1632166433f80e102820f0458d89df0192122449741578b761ba431f870f15b2128a09dc0511276230447a80f7005224b4017883b0da231e43a386e9121602cc2cb870f13562142090c8c314c102a60178051127617ec2d9856d118223d4014892d0006173c6218c3310862224434898712422d2c18e80d1197625342748c5f035a0c9c09082a306f60ba407e87c1031e)) (q (ReplayFast.packedGroup 6 0x167429485450a0d072e23588e0838316042b7862683630c9c07e41ad864e0df41a8418f86de0cdc189417f853604d418a841900d22204280416d85360454087850100ee082c412406580ce04d408a81110a022094032820f1949059641d836f02b717741c88529105105664c0893282af123411440fd855203f20a4c36f0ba104ee33d863901e501fe03f814308f504c61b785dc82430c9c2e585d10ad20552086c111026903ee59a810f00ed03de0b9807681970c9c1be80ca81e70dc42ae85d081df16042c880950122033a06dc1750bb9035e4be85bf12e5034e2c085b50ade11942d740d18b4a02b41e3406580ca105c2068a190481033e2c885d08197082c18940c9812e153c34584cf0a6a163a058c9890161030e44788890fa202c64218c6c815b05d42b485de815306bc57b409b82ea15a44e3409780b6000c4c1809708e225cc23f85ed127211344bd832d035e170c57b4097800624e404d844d12e6025c4bd409d8faa21343ef409b8006016c4c185ed080e11c426784d309c205f44ae809b089a25ea04dc331017e13ac49183090f9e262440988890e321c544b286e906de15a42ee409780061384078895c812b0dd41b98076811302440d88581011102462c086af0ae615bc044ccc90b4902062b9856f1449004e22789828013005c2c88581152a177c26780170b22160454a85d106ea28541b9807701020dc404480091992004400983a103b616ba044c017152a0224680408f92460c7c4bd4089802e16442c08a95070e1742040c625087e1a2a031c27d0101014648287ff0b4d012e2b3851a806f0e4420982f4805325cc491891b012a25ea00bc029002e00da01fc04f04e2022201bc97b0686058200bc02f03da000c014802f12e600dc0b0833912460a3464481af06920c7400188bb1296016c4db835d0dea1f1c3e787cd029a265c6298cb3053218140fe8107020a042421a857b0c16088c500801700960222017c05b019e187c2e384610c96025a016c1af017e2a5c1958a2c805300a439480030a62000c02d82fb005a2574257897304a200bc46f402d8006257405f82fa805300a430a805b0dfa262c001872912f625cc4ae88df005a2a5c40a802f8fa22af4493402d8c2a1bf405f83490e3900a6226897b00062574001872912e6000c51283a900b6189427f8a9d017e205440887d1132e00a4031833f193a103420c868f048216c40cd8b408053016c27f8a9d102a1f4428c40178ee627b463e8bcc801f24e4003c02d001e00a44968007002e0c3449989a3005e014449d85fb0166023c46088f503562b1a003c08f005a014449d80f7005224b40178003124a22a443584830d72115422b892f000e0e7c079803f07da10cc256809b149e13ec08680fd167a24cc49085d70bf61bbc0548ab518b20e9c13781ee807f000c0078029125a00b407b848308aa0f1c003839f01e6115c602886b011e198446088f500a224ec01784ed167a00fc49985fb169606143a3890b03b2189a01fc6610159001e014892d005a03dc2418455078e115c602800f0cc2027404d84ed167a02c40178029125a014449d80f7001e00b44358007013a00fc490809b0906115c2768b3d0122023c4608b4b11e9024633087470121026e014892d005a03dc2418455125e115c047800f00a224ec46088f5005e249445483ed06a610cc25683fd082e23bc49985fb13462f2c444888b111a210c3d1883502ca23fc29c81ab171e315201fc029125a00b407b848308aa24bc22b8449011e003c028893b118223d4020802f124a22a4377828d007e2cf41fe84ed082e0fb42198329095a23bc439888b111a24cc2aa87a3106a17ec4d18165013500fe014892d005a03dc2418455078e30140078661007e02c649980ad8b920b4c477403f918223d4146805112761bbc014892d005a03dc2418449011e010401785fb13461c54441888f007e27043e8857112f1027604e8029125a014449d850507da023c01780030c061c5c237888a813b00b4014892d01ee120c22b84fb167a1414017805112760fb404788c111ea02c45a58932811f00b40078661118223d407b8051127600a4496802f063a034465d8b51129a0fb404e886b0906301412d84f709f611541cf8b3d105624bc1e380b1126606ac4b688350d8216d404785ae813b014446088f516a232ec18e8029125a035c065880509f6096c0988d191679023e19386b9011e0c4a016c02d0746230447a8051127600a4496802f013a24cc2fd89a308222cf412d84e1197600fc5e540a9918223d41468933134600bc028893b0bf6027e0d581c0805b00b404ec00f05bd02462da86270ba2023e1be837b03b500fe0178051127617ec460814911e900b649983a3007e003c2b28661118223d4028893b005224b401784770d76023c18e80d116a2253427b82ab04262aac402802d046e268c13484e510ce21044d38a7a811f00a4496800f0aca19841d1803f08ee1aec0178051127624cc2fd88c111ea023c1de890b13460612047c02f00a224ec49985fb12421bbc38a888f0fa20a2449988c1136623d201fc0511276230447a802f0dce1c242f1856f12422d443a3828d007e05dc499403f80a224ec0178747001e230447a8a1f1379003e028893b005e027c01f800f011e1c242b789210c7e2c7c441889108ce075a007c03f001e) (ReplayFast.packedGroup 6 0x133c2ee835706de248c48489310f8e1f343e9814d132e1e1c462809f864206ac02086dd151600940e4809f0aea28ec1d78555031105e602c803b001e322446f8a95000620ec0a2862d0c3a140c0b4c4cf04c9053e00780a900b205644bd8ba105ca345c05f8900829308dc4ae4125817e08ca08cc357012a1b7442b8079068103ee17d84248153003c05480f39ab6260a054c03b001e15e405481450c5a1874061c2fb050d02a601d800f05e2299c4b7403b801e00ec396842b007502964c1800312fd01761938148807701640ac897b01e602a401d8237029e17042ff832b035e030c0d6403b83722a544bd80f3065605640d78041024a16041a285ff04e617040588a3b0f7a11f45ab822d0456017407d8923057a0a340ff820103fa1f1c3e68b9d0eca265c595895700761a7c08c8179154a05a40ea81410f4e02943a841b9846e02a6079897b0372260c0ac8609065607b405441b982b20494007800912fa170413985ff152a22ec4a5897b01e60cac0d7858100b202c443487bd16ae03ec491828d02f20d5c2e88639086619ea07dc125001e002454a80fa823317fc0d7832b0e861f344cb89570d3e1d9459581cd0b82114c1398bb30f8e0a2c05887bd045a017423e8b570fc628ec0bc8aa506ae0d6c2ee81190a1a1332079c15912f6016407981b911be053c47083ed03b70cb45a5414f82b207b40a741b9801e0bc4079897b13060cb40928581001e01640ac81b912460c9c1b780cf0f1a25f20dcc159001e182419682a70243262444486ef0e2903ce4bd81250b02003c0ac8a9500120d240908145037217b427e80f30292023c17881ed121208a2090c1210e1a245a090c97b001e0494004897d06922a540ac85810706248c0dc814881f70dbc19c80dd03b503de1b78327066e03dc1c886ad10ee05cc189812101f608543ff41ad88f223820a7c00312fe0fb40c64125824a056446f833d180e090a07bc32706de0cdc0d683910bba053c07b413b8e3a0bec2224125801e0bac0078159024a25ec178898304c22df2092c1590b6e25ec0078059152a08dc09285ff19b609cc60384331086246c434813a824b25ec1b1897d048a0cac016895d02c20ce44918927051a2a645c48bfd046a094c1ad804f0bee1082016c1af005a1a8c0924245869205bc4bd81af12fa0584172895d017a1ea412287ad16520e4213dc4e51305098e17280bc84c32124128c7d1054d09164bd835706de023c54c42438c8a2312118c2ab0829051654a871c818b0334062881e827301a440f4137851605143ce8139026e0b42092c4af0249087e2c080ce817b2b4c48d405980b2003c05e82e508d506e638e8d2b043d02f602c846b017a003c17581b8843f178431841db91ce34ac31841b9801e016417881db00b605644be891b12f609cc2ff89cf01ba06e20edc059152a003c6448388817b016405e846a832306440ed41e79a56309205ec159001e0164278836f12462a54277809500f20d5c17882eb123625744bd81ed057a0a4c05f804106421f1c3e787cd115a2a643e98813132e160416780bd0bbe16d40dc40bd89de25744a5817512ca039c07280bd1801036e2b480da83c3117c19b839082370c44155811a831f117c2bc839082f317fc0d380b114761f8c3de82fd08fa080419240c986ea285406440dd8b0215bc2da85d0819305ec1ba80c9012900e616480390dba07cc0fa835b01b90326220817902ea032202cc05903c2260c0c7800f11be249c46f800f03ce06160ac860903da08c2085c29303120d6c4f6405983c2003c46f8927031e07844c1820912f60cbc0208a4b117605641648c3b0f8e1f343e9899f0eca042c2f685fb0bea34fc02c855303a22a642db8b9f14f2093c16a814101bb020c0374059801e32740ac85910d16037404a80590b95042e104897b02b20cbc61d87cd132e003c621818512fa08c40858c9d0b2234420c2c159065e17040c241e1801e0bc40e581e1043e063a118c32f0309087e00782ed12f60cbc0ac883b05ee16c41788345165a17ec57b41e1831e07844c1895d040e25ec525832f017e003c46f892702b230ec0ebc7cf0f9a204c4cb81d683c3003c17681e0840b08dc0e541e1831e325c007815903c225ec0018b8312c206ac2e085fb091d04c6193813083c3000c31e897b059205641978c3b0f9a265c0d5800f0bf6332c1788204831f14140078231043e08c45df897b0462078400781591586090c5c385c1031d090e0e582e91239063e1398609065a06bc05887bd045607ec1d48383013e248c1448327031d08c6007823105da2fa2118c1e102b225ec145823113062574196860903df05640f681ee84630784007823105e2072a11bc2f1001d08c60ac860912f60cb400781ed05e20a2c114c1ef11a5078628281e0843f230447c4165864e059417a41e1801e08240f0821f17c6237a10fc2f1124d082646082078856237a0f0c00f0af2117c0ac897b0516081c47088df068a234c2e085fb03c2248c10181ee840f25ec007857908be0564178898312ba081c3328c9d025e0e441ab836f012a0dcc54c8067021604ac10f420793060a2c007815912fa34fc2e081e112460c8c0f7c3a9013d0786193836f0722325441489cf0a5216042ee41d98c7217a20bcc1791445029605a80a483af05640f68b5883a715bc2ce80ac839f)))) (q (q (q (ReplayFast.packedGroup 6 0x5642e0802d04ea10e402788710f662b4200bcba10017005c001800b060500f617286448017005c4608c21007a02fc01681590356002c49186211261002e00b800b1182308401e80bf005a05640d58c91183100f60148017001e00f4005408385f6079a01eca6705e20a0a005c0170016325a00bc8df001e0b940058983041225ec041894b02b2246c01d800f024a005c4be88bb0079020e46f800f124e237c01d800f02de00a4104897b0082002c525898319120564145808712fa327400b896f0aa616dc0e883910bae0d5c18d8b190faa1f6442087650f36310c2bb82d519420ebc0418276810f252c45d820912f600f6016803b02b21ea401e884d1165002e0ac802d010e002c1a24087846e237c49c802d00761d24374870d02b2252c45d842b149625ec020809f065e04bc4be8d3f057617040bb896d05ca1c3c02c83af076220d448d88891576219c44a8843017211a40d080870319027e215897b005a00ec3a486e902b20a7c389402d805a29cc00781df05e200a400781df02f6027c07d84f113060b9448d842b12f60564095897d044204bc1ab8a9912ea03c427a8a248257077c01d80fb09e2260c374842b12f6076c0ac40fb83be10ac525800f05ca246c4bd8159017e075c55e409f83be003c49380290076003c04f857903be10ac4918a4b12f60a3437a894b02f605641ae818313060c8c4bc81a302c21f1c3e6898903f61f4c0a6899711121924112853712fa32741c887150bda196c095823d098e03ea0c1c4f1013f077c215892312f6003c0ac82bd0f8e1f343e9814d132e249c01481df085625ec146894b02b200ec1ae8183013e260c0c9805b0de1060e0ac80bf14ee1f1c275814d0bea181c0c141df8396237c00188dd118230840ac803b0dd2076e3a3834c83b300ec37481590e8e17ec387888f11121f444218bf30571069e118881e832705642fe85ef03070a34190803b0dea00a41ae839b18a609240c1418d807605644c6875103ee2e2c13a8ba8805b003c28281a705ca056401481a705e20634175897b02f6064c05e81b90f8e05343e9828b12fa13b401d86e9065e01044a58a4b03da00b42708af7144a17d40ec892306ba068c1858a8b0307060c0c441d984422f7c4ba402d8c0e00b20eac9fb0441064e01d82eb12f60cbc0c9815883730cbc61d41a7834e06be104897a834f14140e5832f068a05640e5803b03271d1c5a5418d89de260a0a9c70902a506160728c7e81f701ac51240d795f60216042849a816313fc07d4029805200ec058874702b2170406b800f031a0de2058c0b1040a035a058c00f01ae0de401d80290e9605642e081a701ae003c2ff818508c60bc421984d7016223820c2c03b00521d2c0ac85c1034e17fc219828109ae257c058c0b110d1035e0d780d7005200ec0c2815881af064c4c184ef001e14c40ac80290bfe10cc33280d704e600ec3a5867f10d2069c0c9898308c602c625280b0832700a401d81590bfe25740c986e90e8e286c5724193832606be103897a832700a40ac895d00760a044c181cb001e249c0ac802900760a041458540830b1d1c0ed402d874e211438a4029868a26741758345133a25ec014802d05ca061405e402d933a04ec01680a512f600a4195899d12fa0574004833912460b741318161807610740ac402d814a064c0ac897d00b625ec014899d005a0022014c99d027605844bd802912ba14140ac803b0e92170c0c6416182c2064e09d899c82c325ec014899d02c235e405e4161865a0564304828b03dd05764be816112b900a601480bd133a0b941a24029933a0294014813b800623ea014c2c9007626741a4897d0012074409d8028829f0c540878a1482771c0409d41378ad215cc29585dc8077082401d412d825a0c42054c677099e0762037c51f0ced01664d38841170101160628138807725ec0ac80a9001e016401d88df068a20ec1f6819312460c9c1b7805d0bba18e428683ed0bf617040d5896d106a10cc33b80450a7e14e4438815d07ae1ecc64a8646807725ec054800f00b2056417882e5123601bc1978c3b1312222461c891b12f600ec007897d193a04dc491832706de324c494821f027b00dc0ef820b0b52099a09bc97d03da003c01d8c9d02b202a41978c3b131222243e687650f8e05343e9828b129606ac02086ef15161c542fa8607007207440e485810b2206241ab80cf01ba15cc582406f82b202a445d891b0076003c2bc816f00de17ec02c874d032604f42c0892306de0c9c2e08665129606ac020870d12da20d42ea800b086604dc0d085750aa21a643878883111e222c3e987d10f661e8c55e86770582096209bc4330b8222ec020883f10861f4c434827b0cee09d431c813718f617a209ec1ab03a2273c0a786dd0dda2b3209cc57904fe20a413c810f022e04e409a406f92360a2c45d894b008202a401d800f02b225f464e812f072230ec1ab836f012a1f1c3e6892300f21f4c0a687650dde2a2c17f88570dba07b4050813d081e01bc32341ad8d5a0172054c209015105e62c085650b6a169a0a2c6dd120e215a054c0a9028a03cc007414f8aa61f543ec88410eca1e6c3368956828b00ec0078a95066a00ec0078c89152a0bc44da40a9801e03cc0a780a912f6234c322800f02f216040ac81ab197a00ec6448a9500b205142f6862d0a06) (ReplayFast.packedGroup 6 0x252c45d81fd06de324c49480a9047a08d4053881e815316040fe80a904b6086c43340bd809e079463840a9864e324c1b7892908a20fd411a85ed0151029622b8451044a047c1fa4097864e0dbc649815a805b24e4016804b85ca008a016c94b0059008e46f8007012e005446f866103d207f417386e50046278c50585ab0346012a04bc8df0cc207a400181fd1182001c17b82e711c20d141f686e5004633344f185a5037210cc0928639118e17b452686ef17e902263a180bc80eb0fb43a580a480e7137c10f4043848624e201dc1fd0366164401d808903a60f1a014c029043225f43e687a307f500ce0dd81b50b0207f44f1839d03b604ac0d0856f0b6a11940bc402d801e260c016891b006625f40d7828b023a25f43a3828b0a0a0cbc50f8747117607f4270823d012e08d408981a10302248c649815300e60aac40f4033805a246c03a897d0e8e06bc14588bb0086066c0198275030215e40da81bb1246069c034404392fa06bc145811d08660a2c45d846300860cbc49e89dd111e222444687d10fee20d44c986c1016608744b28247096a035c00c83db09060f040f286f28087165c0b7857900860c8c491806904261c240b380fd00e304e411c4043803210cc3a3828b11761ba402084630086296c55b8883111e1f4c3e887b3056a264c0cf81e304b1010e3a3816f018e13ec21988bb03fa118c2f6823502260e8c0ac84a7095a096c10e8965048e289404280710086060440f87f11245056600c828b117601042318b1f1106223c44487d30fa21ecc3fb82b513260f940cf81e504b1031e0eb8068812f05640eb81a0805b01d40d782af1236031c0f881fd097e025c01681e7078e278c355811f037e061c270822a83cf025c25f81f103fa115408f81bf0316061c59284d30455025e04b81e6818f06bc14586e90e92031c0cd8251065a1f2a128c0330e9201de45d818100ee248a063c26504ce09444474071818e12d433180ed1606096c080842700e2098213ac6e90e8e2962112c70b044901d603a81ae805f15bc0d0400b805e002a133c361001506ce14e800a802f005c0d940f981f2002a00cc0190015095612a800a84cb0e140054263802e149a075c0eb00150986390800a837706ec005425388e2002a124c8c300150916299800a848710f4005423d92b2002a11aca2f001508ce260800a836b06d4005422d91de002a115cccf001508a660a800a844b3194005421f8c6e002a10acb5d0015082e672800a802b00540054205890e002a00ec01d001508064aa800a83ff252400541fd8abe002a0fbc4610015008600b802083e3171c00541ef937a002a0f6cadb001507a62e4800a83cf2a9c00541df861a002a0edc9fd001507666b6800a83af1b8400541c38ed6002a0dccae7001506de442800a8357250c00541a388ea002a08fc11f0015068669c800a83272e6c005418d996e002a0c1c99b001505de4a9800a82e72c9c00541678c36002a0b0c619001505662c4800a8293005c1d941458c5e002a099c3b5001504b62c1800a8257161400541258b0e002a089c58b001503ee2b1800a81e7158400540f1880e002a077c61f001502c600585810abe171c2038591070a0a7408985a6813f002c2af858b186234e40698043038101ce005855f145e0f240f88861073e167c35d403b801616042af85c7053a16445388088805b002c2e38407193a06dc34340298016157c2e3829d0b02164407780910b4e16942ef807319e60f1c29586e2802f15b4005c00b001e0b9c5de800b8016005c469800b0291005e01d8017005a0564104897b013e02f43a58029123a0cbc5a54029801e00a4205409f841225ec0078029013e0bc405884f909ce299c14340b1802e00ec016815903560f2a04fc20912f600ec17780b1001e005c005802d005205644c18c8902ba1d2c46f809f057a248c3e386f506ba1f4c4488857146e1cbc070821d12ca1434634409f841225ec014800f0162260c644809e8163056401d8017005a1fac44787d10371027e38089b4802f003c0058017127e252c19d84fd05ce2304610890d05160564020803b07320e4c4a7841f107e0a3a03bcc9d0af201a430b8213047a019c09981e880d313ec12d8a2480b315e40b38173105227ec03b820b025a08f200bc01701620b9400bc09f002e016447088c500760564104897b13420d1202cc01701e208240798d0d00b200b401d874912f600a42bc84fb05e205644d0897d0302096c64e8923144a11fc1098153047220dc03481c281e3002c5394017807a005a058c2e711bd005e00b809f89fa002c0148a670161021e03389fa802f00b401d80f300b21d2400b405991760bc444f4017805208244bd800b1a1a00ec07986e902b206ac2bc802d0302248c04f808702de0164253801705e2165c123821d12ca13ec06b825b19921c244ba815312fa34fc09c81d902ee35341c883ad0faa0d5c0a2408780761ba4014820912f6002c0ac88d311be0d1446a841b0966115424183a302ed0166014803b0302248c005805901e229ca02cc03b0dd205640d5802d0b8217ec2198087002e0bc427d825b02ee016462c8a25074e225428885170bae2d8204fc02d1a1a12b401d80f3005208244bd81811246027c1a2801701e30bc427d825b12fa25d4512409f805a00ec0ac85130dd217ec2198c58810f)) (q (ReplayFast.packedGroup 6 0x24e446f82e50012002c00084f3004600cc51240238012138c005c93917d20004004801312ba260c48d897b05ea05ec01280bf065e002c4c987cf10261c644b2817509722acc586400b930625ec012832f0026257405f804100020024005897d0b02246c4a588bb098e15cc1af85dd06de025449180790dde17144c984eb15721f1c3e686730c0617c430087d3029a1d9454580230215009600080090b02004c03784f5010228942da81c101ba02b41b981908003246c4a588bb0012004c0fe89390002005402d824309e225f4279802512f60a2c1958049031a289438e88e70386175c49185b106ba1bd413981a513760d1c3e387cd039205343b287bf196607e423e804d1549012600484e30001009600a84e3031a262a000c93917d2260c48d894b117625ec145806b0096248c039891b06ba0c8c14586e9002625744a588bb00c602fc5dd839b09d61f1c3e68989039a0724012814d0eca314c17f85db020e0424024818900020e9402f804d03521d8a024c1a5032e1834111804900c1018e4be825303e2002400981fd09ea070a025c06b12f6246c14586e91272004c4ae800900c61d1c08e8aeb192608f422f82f509ea2894109870902a6031409c804b0471018e035897b0026257449c891b001225f40f8825300c628f417a806d04321f3c4098083144a10ec0758a15010a02fc38c896509722b5a042c2530106289400484f4810707c40fe864b19861c24232406d993a01b40ea40738e8e04740c0406f801205f2035c97b12360a2c374801312ba0024035874715d605f2035c3f112f6246c374801312ba24e400481fd12fa07c4097817d177626244448a030bda070a019c0330382168c2da81790bca03e2032c4cb0a99002e0f8800a80a728f404b404b84620922011c1c9033e07ca005c00b03fa16441028090801716040fe859101a1002610380231236004c4ae894b12f60a2c00584af12fa10cc2e28009017e24e412181a504e60cac584869701b21f543d6882f03f2103c0a1815f0a75002601180090b02012c49c80150692082c0414043841625ba004c93917d2008c49c800912fa1d2c48d86c3002625744a588bb12f60a2c02180531246023c1ae86f5150a17143e382cd0fa60534448864905fe33140ab4053802625742578043123625ec1458023127200244be874b0d86252c0d282730b8a012c05f832b16121a5c06c8ad50f5a20bc44a869b03f22bf4207404b9272239c17d818c8087010c011c023127100a65ee870e804708244c1891b03fa25ec01185810052069410c88f10f8e25f43e9859103e2012c0e386dd06ae033c10280808053260c01182f5123625ec009895d005225f43a68053017e0cbc25788da80a7260c014897d0e9a0104009895d129622ec25785c50076248c1918bed01260f6406c87d3105e219c67e8a8b151a14b43b385f1087100ee0b78579064e0dbc0d880c5027200ec0bf4023923625ec14589830e920bd401a891b13061d24009895d0dd22fac145894b117606042bc8923004625f4029806b00ca2592035c4330b8a12bc37487490082112c289866b0ce21df44068c5910361ebc40783ab0be20f3c4ec8baf04c5019603281b50376031440f845d02220aac55440658cc605bc00981fd00ca031407f80fd0552083c0cc86b10e16168c04240658af2019411e850100d608fc1208135061e083c09c405382de004c0fe8053019a03140da81aa80a715e403280530a0206d40dd806b021a0fba032c5790e1604540bf8087026900b633184850866171425787490dd22fac58f809307b20f6c44787f5105e219c0e3813f005a27ba011c01303e203c464e812f143e008a029c2010a01012e2c081fd0b2207c42d3403b80ca05b2016c1fd0b56169c1e08639159630f4137879c805316440f880f1193a1a1a011c17300a6090200fc4a10156095a009c023046e004c16d80228027004c014801f09dd00a60f58022803f004c00f8029078e00cc4ed40298026007c01d818d002a07f459289390026239c016401f802625ec005897d0052118c252891b003e259436085cd1071007e014801312f6002c4be874b08c6129401184b508aa007c491820d17c900ee2738012806707f40b080d2805b16040148013002a07f4273871d09f230942da80dd032a17aa00fc02303fa12d43318455014a047c00f40299272090c009401f804607f425a866302a20212009c00f0096004a00cc3230dde0a343a6832904362fb455c8883105e007c0cf80b5029a23fc2a187550246057c18082ff04961d9a009c02d005200ec01981af0032260c48d897d1246004c3018121043100ee0f8803a806706bc1578029003200b400781fd0046160425f80a506de03740d084ed00e500a600c8983035e246c0168029127100860998352803300b400c8023097e07f4270823d046a027c01981b5025a2a443d04019930606bc01680a71272248c058897d1236252c45d82af0b02008c23181fd003200842cb816f0af2096c27d823d0102309411a85b501a608441cf83c7073a1aec25a80ed015e040409a808b04c1008621983230e9a0a2c020832904362fb455c888f0faa1fd4433801f033e02d43e88a8b19fa339c3ae885f0fde1fb405e80a900420fa4201806e81530f941ef84ad0729029e4c1802d016225f43a681af0866003c2c08019064e) (ReplayFast.packedGroup 6 0x5e1728001130616e448d84d900021994006891b13061d344a588bb002e248c010801b895a00041e1832303a20a2c3a685b9008205c463980e5004a1fcc3fe87f5133e1f443d989a70b32264c00d858d14a9009600081d1051616e40b883c3004e1d342198c5d159601340128184804f00041ac8641181500960cf8bec8043000419181d1129622ec1ed8ac8802f15e401d836f09f6096c034885b0492075a005c01506720dbc47380270319001e01e800112f60044003897d01de239c491802504860f1448d85bd0002237c146832b0082252c45d874317fa1f1c3e7804d009e1f4c0ce881300422e7c5458107016a039405180e301c215244b288170ad232a453940078002004445d894b130625ec4be88df05ca246c14585bd025e0744003800b034a08645fe83550f8e1f3c4c4804d009e09ac3e9876911122e7c54081410e9e1d9c3778b4d0eaa1c5408380b5044e04a2005c001130600444bd897d11be0b942de812f000e246c0e8828b0082252c45d80f1193a002c3e387cf0f9a1f4c0a687690eca2a041ab801712461bbc5458039033606a40cf8021020e02d4094830100ae07ec11d40218ea21e0c0184017800232741938c93125204f2005c00112fa32740788011130625ec46f82e50b7a04bc003891b051601044a588bb078a21b442882b5177602cc05a819b033e29cc673800b0f06248c0188017094e12b44b2821d0ad20b8c24184cf004100c600087d315f200c200bc0010dde02d405d8859104e0a2c3f9882d11061c5400b8033009e2f6458c87d50fc20bf417f824d020a048c60583c307a2147429d4033800202ec05a875d0fda07442008333029229542ec83e109460f0c1f38854806300040e887d3038a267c07481dd078618a2003c00105ca246c0e8828b129622ec0b78013000e069410c8bfd06aa248c3e38989009a013c3778b4d0fa605344448b9f15022f643aa80a10e2a088c180401380020a2c2bc80f1193a0e441ab80951632019c3ea8a6d0481002e1b78c9300f600da003c00b01ee1a0c0034011802600444bd803111be0b940008033086616e43a5863f1236000413981d10cfa1dec18b403385ca00042318665006602fc12284330b721d2c31f84af129622ec48d800d006a15442518855109a214c4cf87d10fba1db44c7883510ca2e345d18b7100fd00d60e18411025500ce000824512de13fc079800d038500c60008013095e25ec4a588bb00221afc4be80ef0486009447380bf0656248c14686f50b7a069449887c70f9e05344cf86f9033a204c05b847308da0e941d5869f00c21d5450e803f05fa041412787668023004c4c1897b0022237c17280010e92252c45d86bf12360a2c08140118026260c4bd88df05ca25f44a588bb0022246a009cd79002500b607d81b50249004e4ae80010026237c4bd83c5005a19942dc874b123629045b8850912ca08744918c89096a035c4ed86ad0426085c2f980f8805b0004009897b1176252c48d815d05160d2419c8c89124606941ae8be70faa1f643e487e10eca0c2451980bb009e233a009c001002622ec4a5898312f6246c19787eb03a2220c1ed81c5133e2ba2009c00105ea260c4bd895d123600c42bc802d12fa29040098965043a248c25a806904b6047c118815307ed00c61458749006900b63a4894b00ed00ae301832d17e900a65cf89f3062d009e26a887700020fe40b44025802a0d2438e82fb02ed008e22f836f03620c9c02281e0803b00043a385790dd2117c48d80130cea248c1ab84f502fa289411e885b0e1206f41098249018a01c2009ca750001001e19b800b01ee0c9c00385a90d020a1408b86b705520494555812a802300040e887490dd204bc1e683db0e25002e19b81ad000f03dc1b78327029d00160aa825f06210006000800700260004005801d0cc207a400181fd05ce0bb43728229048607dc61084a7030607fc22180311992008c10a8b6d00220cac65e82b70f9e204c23983a303be00140c5839d055a014401580270672135418889fb071a0e2c04c4011801600040f481f70026060c17381ff05f63322005c001000e0004176800105ce000400982290002308401280110046002c1958013197a23840128001184219840f483ed0dca129c46d88c480230094005802311c200040f4801303da26c40128c2100220cbc1a288c51196227c016400b801623f4000400b8002002c00382ed0001002e0008013000e00940058228804b0bc4000400b8002001c610866103d2004c00586e5098a07fc24a81311846242401288e118420fb4377808d0689009600080070016308401188e10023000433081e90dca004c26281ff092a04c44848c23094e01040fe83ed0dde2ae41918bed150e02e40608255033623143ea882f036e046409b400b800201d4005801111c2000461081e90dd20cb438983cd111e1f4404488c51196227c01688d48017000403a80131842001c00181ff0782008c4708345118a232c44f8ccd0dd212bc21981811246002c0dd81df03de0e8c2f6802907b9002e2bc800100160514208822c8047004c46940118002308400180131226257c4ad828b0239002e00081e903fa002c15582a9073a282a005c0010cc207f4005841508a20042005c00103d207f400587090e1608cc6648a0a8017000433080fd156100261a480428003))) (q (q (ReplayFast.packedGroup 6 0x183c24e86b108ba036c1ba80f4800b001c173800705e2002c00980071842000c46e88e10486232c44f88d5118a10cc256802118460ce4002400b8002004c006800718420bc40058cbd0b7a004447088c5058e090a009c00705ce001c1788013000e308400683ed0082000c46e801b002a308c48483290dde220c5ce8433113e23542568018802b324c0024013800e0b9c000800700120bc42428c21001a0cbc1f6800b067a16e4465889f11a6004c462400d800e0bc400688e1002a0d241058d2b0185003600382e7000e308400b800d05e2006e00085b90046231200bc00704860bc4470801f000e002417882e70af2005c22f801b18420594611800d0406232c44f88c511aa0074469401f802e141200dc001000e002400183c5096e05d43078423093a117413f814a802f001c178824311c2001c2bc82e705e200346108017000a308c46288d5113e232c00d40058002001c004883b0006001200bc001001a10cc00383ed001215e417382f1107616e461084850016232c44f88c511a612bc009820318460dbc02e81310c7214342978539105220cc1c887a319c20162009c001095e0744145804101260f6c06c8c77119a31843c48030800b0dbc02e80050261003609d800680170004003800910760f142598c1b08aa1dfc295801f005e0762004c00705e2001c61080090022002c00b81ca8017004400380091842002c0068cbd03961ba43a3832f0e26223c3e882e713262312006c0010022001c0048c210af20b9c0e588c50dd21d1c33a8b7106ae308c0c7882909ea05f4087837f050d002e0008011000e00246108041078a0b9c28281cb1196227c686874704361f544268895173e127c07083c306962352004c001000e3084008863f0b72002432288c504e606940e882c31839002600080110b7210cc3a5863f0012001c61080410486232c44f88e111a61ba400684af01be27dc2f885170a22348c3fd8801183a1e7c432886710de263c4d3883513b21fac4f7800b19fa058c02683ab018201f43ad4011867a001a004c001000e000c1e2800914722372006c0010dd212c4300888b0f46317a005c0010e9618fc4cf889109a2311c4c640098d9e115425980d6800f237c172800111be001c4bd80090022003400583eb0002003400885b9123613bc0118982801b0004005891b051605ec1e28243130600344ae801312ca112c2558a44802705d42b484b915662bec586400d8002002c1218983065e00442dc866512360a2c0bd8463097e138411e81d1001a00b461b81930342075c0cd82b50f8e1f343e98765173e2c740fa40118002002c48d8041129622ec1e2897d0b7a016c0e88983065e0044539809b0026259410c835517fa0f0c3e3827104d601343e9899f173e16642ad81848023000419780bf17761f1c3e787d310262c6438c835700222592009c4bf019213842768a250b3a073c2e5400b8002246c2788983001616e4009802389b20002009c001001619942788983123605ec4a588bb00461414006892312ba0c8c0098965003b112c25585e7000216e414583c3004e0744255817101ca039c3778323018200743d587c700aa25e40cf8184803b0004060844b051601040a681c5133e270462783050ab6019406a401380020f140ba85690972126c0be8ab30d6a08f40e1400b800213c44c1891b02f6252c45d83c512fa16f409781d100261d0c0d2835517fa1f1c138826b009a1f4c5cf8b1906ae05043a78011169a06144b2400991be0b94000800711be25ec48d800b003a16e400480251306142423183ea804b00044bd832b0b7218fc45d86e90e8e29bc301802b1106300c21b842f112209b45b18365028e00945f5895c804b000445d87470dd229bc441889116c62ea41b280410c7e1cac447876d11120cac145894b09da138451285d716c21324265877d024e156c05d8c988013000431f800b123601044a588bb0486260c374832f0e8e074410d8675109a22541b2849f0e560f0c1ed8008803b0004003897b11be002c48d828b02f601044a588bb12fa016c4c1832f003a16f40e88355043206945fe827104d61f1c3e787b1008e01343e9876912ca0a5458c84b901c20d940808767028e02cc3c280e90142049a00ec001001625f402d8983065e246c145817b129622ec0788c9d0b7a0074491822103aa324c1ab836b06da110458c8a350faa174c3e48213056a066c11c401d80020cbc374828b17ce0d743ea87c90fc22144436825d18a60bfc05d80b5104e067c12681050212148c60583c3088d002e27889830016005c2788983003a002e005800109e2260c48d85bd06aa086413487c70fa62c641ab81e105c1002e000897d09e2260c48d828b02f603c464e8579001604bc1ab8b190faa1f243f082b50336090411c806703f6075438d401780020cb4292401182ea15a425c849b0d62036a005cc9d031d002663b8c61119a142a003c011000e199445d894b12f610cc46f80170486002c491800912ca12b4493802180020f0c0d2828d0b7207441f18027062e05c4026804f0f5606740c240098002005c00880090486237c00385b912f60f142b4802105ca0faa010c001195632a448d80e103a200a200bc8df000e25ec0088927002e00044c1874d0866252c45d81d104361f543d68867173e2c6402a8ba302821d3c00c84ad0041) (ReplayFast.packedGroup 2 0x4600083c30516009c37781d1065e0104428897910da02ec05a819f19ce004402a87ab0f5a267c4d3821b0b3619a438a401180021dcc5ec8185020a027416b87e1188100260008005001a001c004883b00060dbc04b8c9300ba04c4029816b04be0d7c08d80ca80170004003800505e200241e284b702ea)) (q (ReplayFast.packedGroup 1 0x2c46e85b9001a308402088d50786232c44f88c5004607440048c2300221f1c3e687c90fa6267c3b2809d173e166402a80e50ab62f643aa8cfd045d) (ReplayFast.packedGroup 0 0x3c104800705ce001c00282f10396000400382f10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h32 h36 h58 h60 h92 h100 h110 h122 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u37 Z1908 37),Z2767⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,(R u110 Z2161 110),Z2889⟩,⟨⟨Z594,Z4029,Z594,Z594⟩,Z1472,(R u110 Z2376 110),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z814 1),Z4164,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1600,Z2580,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),Z2791⟩,⟨⟨(R u1 Z398 1),(R Z3896 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1271 121),Z2220,(R u57 Z2927 57)⟩,⟨⟨Z652,(R Z4050 u32 32),Z652,Z652⟩,Z1506,Z2409,Z3213⟩,⟨(R u20 Z868 20),(R u101 (R u65 Z1704 65) 101),Z2626,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1128,Z2057,Z2813⟩,⟨⟨Z460,(R Z3941 u12 12),Z460,Z460⟩,Z1319,Z2265,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z722 7),Z4086,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1536,Z2460,(R Z3261 u128 128)⟩,⟨(R Z912 u84 84),Z1765,(R u20 Z2660 20),Z3534⟩⟩,⟨⟨⟨Z267,Z3823,Z267,Z267⟩,(R u71 Z1172 71),Z2112,Z2857⟩,⟨⟨Z493,(R Z3958 u12 12),Z493,Z493⟩,(R u92 Z1421 92),(R u110 Z2356 110),(R u92 Z3088 92)⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,Z1569,(R u121 Z2519 121),Z3333⟩,⟨(R Z968 u84 84),(R u36 Z1842 36),(R u101 Z2729 101),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1049 u5 5),(R Z1931 u46 46),Z2771⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,Z1235,Z2185,Z2908⟩,⟨⟨Z609,Z4034,Z609,Z609⟩,Z1487,(R u110 Z2380 110),(R u121 Z3149 121)⟩,⟨(R u65 Z843 65),Z1634,(R Z2591 u122 122),Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1097,(R u101 (R u71 Z2000 71) 101),Z2795⟩,⟨⟨(R u65 Z424 65),(R Z3909 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),Z2224,(R u121 Z2936 121)⟩,⟨⟨(R Z677 u46 46),(R Z4068 u32 32),(R Z677 u46 46),(R Z677 u46 46)⟩,Z1510,Z2418,Z3231⟩,⟨(R u20 Z878 20),(R u36 Z1726 36),Z2643,Z3501⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3783,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u7 Z1141 7),Z2064,Z2832⟩,⟨⟨Z472,(R (R Z3945 u12 12) u32 32),Z472,Z472⟩,Z1341,(R u37 Z2287 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z733 71),Z4096,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1542,Z2466,Z3267⟩,⟨(R u20 Z919 20),(R Z1814 u100 100),Z2675,Z3564⟩⟩,⟨⟨⟨Z290,Z3828,Z290,Z290⟩,Z1182,Z2132,Z2861⟩,⟨⟨(R Z515 u12 12),Z3975,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u92 Z1430 92),(R u110 Z2362 110),(R u57 Z3106 57)⟩,⟨⟨Z790,(R Z4150 u60 60),Z790,Z790⟩,Z1580,(R u121 Z2532 121),Z3337⟩,⟨(R u20 Z976 20),(R u37 Z1876 37),(R u101 Z2746 101),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1056,(R u110 (R u101 Z1936 101) 110),Z2777⟩,⟨⟨(R u71 Z367 71),Z3880,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1245 57),Z2194,(R u57 Z2919 57)⟩,⟨⟨Z631,Z4040,Z631,Z631⟩,Z1494,Z2385,(R Z3180 u58 58)⟩,⟨(R u65 Z851 65),(R Z1656 u128 128),Z2606,Z3449⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1107,Z2025,Z2799⟩,⟨⟨Z436,Z3922,Z436,Z436⟩,Z1294,Z2250,(R u121 Z2940 121)⟩,⟨⟨(R u110 Z685 110),(R Z4072 u32 32),(R u110 Z685 110),(R u110 Z685 110)⟩,Z1520,Z2430,Z3235⟩,⟨Z884,Z1732,Z2647,Z3512⟩⟩,⟨⟨⟨Z178,Z3789,Z178,Z178⟩,(R u7 Z1148 7),(R u57 Z2076 57),Z2839⟩,⟨⟨Z479,(R Z3950 u12 12),Z479,Z479⟩,(R Z1364 u28 28),(R u110 (R u101 Z2307 101) 110),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z742 71),Z4115,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1547,Z2488,Z3319⟩,⟨(R u20 Z926 20),(R u36 Z1825 36),(R (R Z2697 u84 84) u100 100),Z3570⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3832,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u20 Z1194 20),(R (R Z2142 u46 46) u58 58),Z2869⟩,⟨⟨Z529,(R Z4014 u60 60),Z529,Z529⟩,(R u92 Z1439 92),(R u110 Z2368 110),(R u57 Z3116 57)⟩,⟨⟨Z797,Z4154,Z797,Z797⟩,Z1586,Z2551,Z3382⟩,⟨(R (R u20 Z991 20) u28 28),(R u101 Z1891 101),Z2755,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1067,(R u110 (R u101 Z1940 101) 110),Z2784⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,(R u57 Z1253 57),Z2214,(R u57 Z2923 57)⟩,⟨⟨Z644,Z4046,Z644,Z644⟩,Z1498,Z2394,(R u110 Z3194 110)⟩,⟨Z859,(R u37 (R u1 Z1678 1) 37),Z2618,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3764,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,Z2031,Z2806⟩,⟨⟨Z450,Z3932,Z450,Z450⟩,(R (R Z1312 u28 28) u58 58),Z2256,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z713 7),(R (R Z4076 u32 32) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1530,(R Z2456 u46 46),Z3257⟩,⟨Z908,Z1757,(R u36 Z2653 36),Z3524⟩⟩,⟨⟨⟨Z258,Z3813,Z258,Z258⟩,(R u71 Z1165 71),(R u121 Z2100 121),Z2847⟩,⟨⟨Z485,(R Z3954 u12 12),Z485,Z485⟩,(R u92 Z1370 92),(R u101 Z2316 101),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z749 71),Z4135,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1564,(R u57 Z2499 57),Z3324⟩,⟨Z958,(R u36 Z1834 36),(R u37 Z2703 37),Z3577⟩⟩,⟨⟨⟨Z334,Z3839,Z334,Z334⟩,Z1210,(R u110 Z2150 110),Z2881⟩,⟨⟨Z545,Z4024,Z545,Z545⟩,Z1447,(R u110 Z2372 110),(R u57 Z3124 57)⟩,⟨⟨Z802,(R Z4159 u60 60),Z802,Z802⟩,Z1591,(R Z2566 u58 58),Z3388⟩,⟨(R (R u20 Z996 20) u28 28),(R u101 Z1901 101),Z2762,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,(R u37 Z1911 37),Z2768⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,(R Z2167 u122 122),Z2892⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,Z1473,(R u110 Z2377 110),(R u121 Z3142 121)⟩,⟨⟨(R u1 Z823 1),(R Z4165 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1604,Z2583,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1080,(R u101 (R u71 Z1988 71) 101),Z2792⟩,⟨⟨(R u1 Z402 1),Z3904,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1274 121),Z2221,(R u57 Z2928 57)⟩,⟨⟨Z653,(R Z4062 u60 60),Z653,Z653⟩,Z1507,Z2411,Z3220⟩,⟨Z873,Z1712,Z2630,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),(R Z2058 u100 100),Z2815⟩,⟨⟨(R Z462 u12 12),(R Z3942 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u92 Z1325 92),Z2268,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1539,(R Z2461 u46 46),(R Z3262 u128 128)⟩,⟨(R Z914 u84 84),(R u36 Z1773 36),(R u36 (R u20 Z2663 20) 36),Z3546⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3824,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),Z2117,Z2858⟩,⟨⟨Z505,(R Z3959 u12 12),Z505,Z505⟩,(R u92 Z1424 92),(R u110 Z2358 110),(R u92 Z3098 92)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4141,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1571,(R u121 Z2523 121),Z3334⟩,⟨(R u20 Z971 20),(R u36 Z1843 36),(R u101 Z2734 101),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u101 Z1932 101),Z2772⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1239 57),Z2188,(R Z2909 u128 128)⟩,⟨⟨(R Z621 u5 5),(R Z4035 u32 32),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1489,(R u110 Z2381 110),(R u121 Z3150 121)⟩,⟨(R u65 Z845 65),(R u92 Z1637 92),(R Z2592 u122 122),Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1098,Z2011,Z2796⟩,⟨⟨(R u65 Z427 65),(R Z3910 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1280 121),(R u36 Z2225 36),(R u121 Z2937 121)⟩,⟨⟨(R Z678 u46 46),(R Z4069 u32 32),(R Z678 u46 46),(R Z678 u46 46)⟩,Z1517,Z2420,Z3232⟩,⟨(R u20 Z879 20),(R u36 Z1727 36),Z2644,Z3508⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3784,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z2833⟩,⟨⟨Z473,(R Z3946 u12 12),Z473,Z473⟩,Z1358,(R u37 Z2291 37),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z736 71),(R Z4097 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1543,Z2470,Z3272⟩,⟨(R u20 Z921 20),Z1817,Z2678,Z3566⟩⟩,⟨⟨⟨Z293,Z3829,Z293,Z293⟩,(R u20 Z1183 20),(R (R Z2138 u46 46) u58 58),Z2862⟩,⟨⟨Z520,Z3976,Z520,Z520⟩,(R u92 Z1432 92),(R u110 Z2365 110),(R u57 Z3110 57)⟩,⟨⟨Z794,Z4151,Z794,Z794⟩,Z1581,Z2537,Z3338⟩,⟨(R u20 Z977 20),(R u37 Z1885 37),Z2748,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1058,(R u101 Z1937 101),Z2780⟩,⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),Z2198,(R u57 Z2920 57)⟩,⟨⟨Z632,Z4041,Z632,Z632⟩,Z1495,Z2388,(R (R Z3181 u46 46) u58 58)⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1666 1) 37),Z2613,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1115,(R u36 Z2028 36),Z2800⟩,⟨⟨Z440,Z3924,Z440,Z440⟩,Z1305,Z2252,(R u121 Z2941 121)⟩,⟨⟨(R u110 Z687 110),(R Z4073 u32 32),(R u110 Z687 110),(R u110 Z687 110)⟩,Z1527,Z2432,Z3236⟩,⟨Z895,Z1737,Z2648,Z3515⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3791,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u7 Z1149 7),(R u57 Z2080 57),Z2841⟩,⟨⟨Z481,(R Z3951 u12 12),Z481,Z481⟩,(R Z1365 u28 28),(R u110 (R u101 Z2310 101) 110),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z745 71),Z4125,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1549,(R u57 Z2490 57),Z3321⟩,⟨Z935,(R u36 Z1827 36),(R (R Z2698 u84 84) u100 100),Z3572⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u20 Z1195 20),(R (R Z2143 u46 46) u58 58),Z2874⟩,⟨⟨Z535,Z4017,Z535,Z535⟩,(R u92 (R Z1441 u84 84) 92),(R u110 Z2369 110),(R u57 Z3117 57)⟩,⟨⟨Z798,(R Z4155 u60 60),Z798,Z798⟩,Z1588,(R Z2562 u58 58),Z3384⟩,⟨(R (R u20 Z992 20) u28 28),(R u101 Z1892 101),Z2757,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,(R u57 Z1254 57),Z2217,(R u57 Z2924 57)⟩,⟨⟨(R Z647 u69 69),(R Z4047 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1499,Z2401,(R u110 Z3204 110)⟩,⟨Z864,(R u101 (R u65 Z1692 65) 101),Z2619,Z3467⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3769,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1125,Z2051,Z2807⟩,⟨⟨Z457,(R Z3933 u60 60),Z457,Z457⟩,(R Z1313 u58 58),Z2259,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z714 7),(R Z4077 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1531,(R Z2457 u46 46),(R Z3258 u128 128)⟩,⟨Z909,Z1758,(R u20 Z2654 20),Z3525⟩⟩,⟨⟨⟨Z261,Z3816,Z261,Z261⟩,(R u71 Z1167 71),(R u121 Z2102 121),Z2850⟩,⟨⟨Z487,(R Z3955 u12 12),Z487,Z487⟩,(R u92 Z1373 92),(R u101 Z2317 101),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z751 71),Z4136,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1565,(R u57 Z2503 57),Z3325⟩,⟨(R Z964 u84 84),(R u36 Z1838 36),(R u37 Z2710 37),Z3578⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3854,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1212,Z2152,Z2882⟩,⟨⟨(R u92 Z575 92),Z4025,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1461,(R u110 Z2373 110),(R u121 Z3132 121)⟩,⟨⟨Z803,Z4161,Z803,Z803⟩,Z1592,(R Z2567 u58 58),Z3390⟩,⟨Z1023,(R u101 (R Z1904 u69 69) 101),Z2764,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1046 u5 5),(R u37 Z1912 37),Z2769⟩,⟨⟨(R u7 Z342 7),Z3874,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1228,Z2170,(R Z2906 u128 128)⟩,⟨⟨Z602,(R Z4031 u60 60),Z602,Z602⟩,Z1475,(R u110 Z2378 110),(R u121 Z3143 121)⟩,⟨⟨Z833,(R Z4166 u60 60),Z833,Z833⟩,Z1605,(R Z2588 u122 122),Z3425⟩⟩,⟨⟨⟨Z61,Z3739,Z61,Z61⟩,Z1083,(R u101 (R u71 Z1997 71) 101),Z2793⟩,⟨⟨Z410,Z3905,Z410,Z410⟩,(R u121 Z1276 121),Z2222,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z674 u46 46),(R Z4065 u32 32),(R Z674 u46 46),(R Z674 u46 46)⟩,Z1508,Z2414,Z3225⟩,⟨(R u20 Z875 20),(R u36 Z1723 36),Z2641,Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1137 7),(R Z2059 u100 100),Z2829⟩,⟨⟨Z467,(R Z3943 u12 12),Z467,Z467⟩,(R u92 Z1328 92),(R Z2271 u100 100),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z725 7),Z4091,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1540,(R u110 Z2463 110),Z3263⟩,⟨(R Z916 u84 84),Z1791,(R u36 (R u20 Z2666 20) 36),Z3550⟩⟩,⟨⟨⟨Z285,Z3826,Z285,Z285⟩,(R u71 Z1175 71),Z2119,Z2859⟩,⟨⟨Z509,(R Z3965 u32 32),Z509,Z509⟩,(R u92 Z1426 92),(R u110 Z2359 110),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4144 u60 60),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z1572,(R u121 Z2525 121),Z3335⟩,⟨(R u20 Z973 20),(R u36 Z1844 36),(R u101 Z2736 101),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,(R u110 (R u101 Z1933 101) 110),Z2773⟩,⟨⟨(R u71 Z364 71),Z3878,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1242 57),Z2191,(R Z2910 u128 128)⟩,⟨⟨(R Z625 u5 5),Z4036,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1490,Z2382,Z3158⟩,⟨(R u65 Z847 65),(R u92 Z1638 92),(R Z2593 u122 122),Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,(R u36 Z2022 36),Z2797⟩,⟨⟨(R u65 Z428 65),Z3914,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1282,(R u36 Z2228 36),(R u121 Z2938 121)⟩,⟨⟨Z680,(R Z4070 u32 32),Z680,Z680⟩,Z1518,Z2424,Z3233⟩,⟨(R u20 Z880 20),(R u36 Z1728 36),Z2645,Z3509⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3786,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z2834⟩,⟨⟨Z477,(R Z3947 u12 12),Z477,Z477⟩,(R Z1362 u28 28),(R Z2299 u46 46),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z739 71),(R Z4098 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1544,(R u110 Z2472 110),Z3278⟩,⟨(R u20 Z922 20),(R u36 Z1819 36),Z2684,Z3568⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1186,(R (R Z2140 u46 46) u58 58),Z2863⟩,⟨⟨Z523,(R Z3977 u60 60),Z523,Z523⟩,(R u92 Z1433 92),(R u110 Z2366 110),(R u57 Z3111 57)⟩,⟨⟨Z795,Z4152,Z795,Z795⟩,Z1582,Z2541,Z3339⟩,⟨(R u20 Z980 20),(R u37 (R Z1888 u5 5) 37),Z2753,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1060,(R u101 Z1938 101),Z2781⟩,⟨⟨(R u71 Z369 71),Z3882,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2201,(R u57 Z2921 57)⟩,⟨⟨Z635,Z4044,Z635,Z635⟩,Z1496,Z2389,(R (R Z3183 u46 46) u58 58)⟩,⟨(R u65 Z854 65),(R u37 (R u1 Z1672 1) 37),Z2615,Z3455⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z1121,(R u36 Z2029 36),Z2802⟩,⟨⟨Z446,Z3927,Z446,Z446⟩,(R (R Z1310 u28 28) u58 58),Z2253,(R u121 Z2942 121)⟩,⟨⟨Z699,(R Z4074 u32 32),Z699,Z699⟩,Z1528,Z2434,Z3237⟩,⟨Z897,Z1755,(R u36 Z2650 36),Z3519⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3792,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u71 Z1161 71),(R u121 Z2093 121),Z2843⟩,⟨⟨Z483,(R Z3952 u12 12),Z483,Z483⟩,(R Z1366 u28 28),(R u110 (R u101 Z2311 101) 110),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z746 71),(R Z4126 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1552,(R u57 Z2493 57),Z3322⟩,⟨Z943,(R u36 Z1831 36),(R (R Z2699 u84 84) u100 100),Z3574⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3835,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u20 Z1201 20),Z2145,Z2875⟩,⟨⟨Z540,(R Z4019 u32 32),Z540,Z540⟩,(R u92 (R Z1444 u84 84) 92),(R u110 Z2370 110),(R u57 Z3118 57)⟩,⟨⟨Z800,Z4157,Z800,Z800⟩,Z1589,(R Z2563 u58 58),Z3385⟩,⟨(R (R u20 Z994 20) u28 28),(R u101 Z1898 101),Z2758,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3721,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1268 121),Z2218,(R u57 Z2925 57)⟩,⟨⟨(R Z649 u69 69),Z4048,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1500,Z2404,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u20 Z865 20),(R u101 (R u65 Z1698 65) 101),Z2621,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3774,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1126,Z2052,Z2808⟩,⟨⟨Z458,(R Z3934 u60 60),Z458,Z458⟩,(R (R Z1314 u28 28) u58 58),Z2261,Z2999⟩,⟨⟨(R u7 Z716 7),(R Z4078 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,(R Z2458 u46 46),(R Z3259 u128 128)⟩,⟨Z910,(R Z1760 u100 100),(R u36 (R u20 Z2657 20) 36),Z3530⟩⟩,⟨⟨⟨Z264,Z3820,Z264,Z264⟩,(R u71 Z1169 71),(R u121 Z2106 121),Z2855⟩,⟨⟨Z489,(R Z3956 u12 12),Z489,Z489⟩,Z1378,(R u101 Z2320 101),(R u121 Z3041 121)⟩,⟨⟨Z758,(R Z4137 u60 60),Z758,Z758⟩,Z1566,Z2511,Z3327⟩,⟨(R Z966 u84 84),(R u36 Z1839 36),(R u37 Z2716 37),Z3579⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1217,(R u110 Z2154 110),Z2884⟩,⟨⟨(R u92 Z578 92),Z4026,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1469,(R u110 Z2374 110),(R u121 Z3136 121)⟩,⟨⟨Z804,(R Z4162 u60 60),Z804,Z804⟩,Z1594,Z2570,Z3397⟩,⟨Z1025,Z1905,Z2765,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1047 u5 5),(R u37 Z1915 37),Z2770⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1233 u84 84),Z2183,(R Z2907 u128 128)⟩,⟨⟨Z605,Z4033,Z605,Z605⟩,Z1478,(R u110 Z2379 110),(R u121 Z3144 121)⟩,⟨(R u65 Z840 65),(R u92 Z1633 92),(R Z2589 u122 122),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1092,(R u101 (R u71 Z1999 71) 101),Z2794⟩,⟨⟨(R u65 Z415 65),Z3906,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1277 121),Z2223,(R u121 Z2935 121)⟩,⟨⟨(R Z675 u46 46),(R Z4066 u32 32),(R Z675 u46 46),(R Z675 u46 46)⟩,Z1509,Z2415,Z3226⟩,⟨(R u20 Z877 20),(R u36 Z1724 36),Z2642,Z3500⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,(R u7 Z1139 7),(R Z2060 u100 100),Z2830⟩,⟨⟨Z470,(R Z3944 u12 12),Z470,Z470⟩,(R Z1339 u122 122),Z2276,(R u57 Z3014 57)⟩,⟨⟨Z728,Z4095,Z728,Z728⟩,Z1541,(R u110 Z2465 110),Z3266⟩,⟨Z917,(R Z1813 u100 100),Z2674,Z3563⟩⟩,⟨⟨⟨Z287,Z3827,Z287,Z287⟩,Z1177,Z2126,Z2860⟩,⟨⟨Z512,Z3972,Z512,Z512⟩,(R u92 Z1427 92),(R u110 Z2361 110),Z3105⟩,⟨⟨Z787,Z4149,Z787,Z787⟩,(R Z1577 u32 32),(R u121 Z2529 121),Z3336⟩,⟨(R u20 Z974 20),(R u37 Z1875 37),(R u101 Z2742 101),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1054,(R u101 Z1934 101),Z2776⟩,⟨⟨(R u71 Z366 71),Z3879,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1244 57),Z2193,(R Z2911 u128 128)⟩,⟨⟨Z628,Z4037,Z628,Z628⟩,Z1493,Z2383,(R (R Z3179 u46 46) u58 58)⟩,⟨(R u65 Z849 65),(R u92 Z1643 92),Z2594,Z3447⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1103,(R u36 Z2023 36),Z2798⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1288,(R u36 Z2234 36),(R u121 Z2939 121)⟩,⟨⟨(R u110 Z682 110),(R Z4071 u32 32),(R u110 Z682 110),(R u110 Z682 110)⟩,Z1519,Z2427,Z3234⟩,⟨Z882,Z1729,Z2646,Z3510⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3787,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u7 Z1146 7),(R u57 Z2074 57),Z2837⟩,⟨⟨Z478,(R Z3949 u12 12),Z478,Z478⟩,(R Z1363 u28 28),(R u110 (R u101 Z2304 101) 110),(R u121 Z3028 121)⟩,⟨⟨(R u71 Z740 71),Z4099,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1546,(R Z2486 u128 128),Z3317⟩,⟨(R u20 Z924 20),(R u36 Z1822 36),(R (R Z2696 u84 84) u100 100),Z3569⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3831,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u20 Z1189 20),(R Z2141 u58 58),Z2868⟩,⟨⟨Z526,(R Z4002 u32 32),Z526,Z526⟩,(R u92 Z1436 92),(R u110 Z2367 110),(R u57 Z3112 57)⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,Z1583,Z2548,Z3372⟩,⟨(R u20 Z982 20),(R u101 Z1890 101),Z2754,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,Z1064,(R u110 (R u101 Z1939 101) 110),Z2783⟩,⟨⟨(R u71 Z370 71),Z3883,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1251 57),Z2209,(R u57 Z2922 57)⟩,⟨⟨Z637,Z4045,Z637,Z637⟩,Z1497,Z2392,(R (R Z3184 u46 46) u58 58)⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1677 1) 37),Z2616,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,(R u36 Z2030 36),Z2803⟩,⟨⟨Z447,Z3931,Z447,Z447⟩,(R (R Z1311 u28 28) u58 58),Z2255,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z710 7),(R Z4075 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1529,Z2435,Z3253⟩,⟨Z899,Z1756,(R u20 Z2651 20),Z3521⟩⟩,⟨⟨⟨Z247,Z3811,Z247,Z247⟩,(R u71 Z1163 71),(R u121 Z2096 121),Z2845⟩,⟨⟨Z484,(R Z3953 u12 12),Z484,Z484⟩,Z1367,(R u101 Z2313 101),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z748 71),(R Z4127 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1553,(R u57 Z2497 57),Z3323⟩,⟨Z956,(R u36 Z1833 36),Z2700,Z3575⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3837,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1206 u32 32),(R u110 Z2148 110),Z2880⟩,⟨⟨Z541,Z4021,Z541,Z541⟩,(R u92 (R Z1446 u84 84) 92),(R u110 Z2371 110),(R u57 Z3123 57)⟩,⟨⟨Z801,Z4158,Z801,Z801⟩,Z1590,(R Z2565 u58 58),Z3386⟩,⟨(R (R u20 Z995 20) u28 28),(R u101 Z1899 101),Z2760,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),Z2790⟩,⟨⟨(R u1 Z392 1),(R Z3895 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1270 121),Z2219,(R u57 Z2926 57)⟩,⟨⟨(R Z651 u69 69),Z4049,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1505,Z2408,Z3211⟩,⟨(R u20 Z866 20),(R u101 (R u65 Z1703 65) 101),Z2625,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1127,Z2053,Z2811⟩,⟨⟨Z459,(R Z3939 u12 12),Z459,Z459⟩,(R u92 Z1315 92),Z2262,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z720 7),Z4085,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1535,(R Z2459 u46 46),(R Z3260 u128 128)⟩,⟨(R Z911 u84 84),(R Z1761 u100 100),(R u36 Z2659 36),Z3531⟩⟩,⟨⟨⟨Z265,Z3821,Z265,Z265⟩,(R u71 Z1171 71),(R u121 Z2109 121),Z2856⟩,⟨⟨Z492,(R (R Z3957 u12 12) u60 60),Z492,Z492⟩,Z1393,(R u101 Z2322 101),(R u92 Z3087 92)⟩,⟨⟨Z762,Z4138,Z762,Z762⟩,Z1568,(R u121 Z2516 121),Z3328⟩,⟨(R Z967 u84 84),(R u36 Z1841 36),(R u37 Z2719 37),Z3589⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1222,Z2158,Z2885⟩,⟨⟨(R u92 Z588 92),Z4028,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1470,(R u110 Z2375 110),(R u121 Z3137 121)⟩,⟨⟨Z811,Z4163,Z811,Z811⟩,Z1595,Z2579,Z3401⟩,⟨Z1028,(R u37 Z1906 37),Z2766,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
