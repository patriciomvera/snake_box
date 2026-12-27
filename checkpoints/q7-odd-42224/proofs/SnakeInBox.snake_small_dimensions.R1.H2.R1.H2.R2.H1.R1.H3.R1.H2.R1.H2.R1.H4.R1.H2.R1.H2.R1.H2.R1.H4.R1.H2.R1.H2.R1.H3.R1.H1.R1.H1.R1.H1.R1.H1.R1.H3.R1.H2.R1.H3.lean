import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 286725) (lf 828761849185206420) (lf 141302345490653) (lf 3457353)) (node (lf 15944596496403) (lf 1441187619047604256) (lf 139104127393965) (lf 3441023)) (node (lf 2617548835) (lf 1679437) (lf 16980599003) (lf 139649252048936)) (node (lf 10994736874783114616866) (lf 16711885013) (lf 3211535) (lf 17047249022))) (node (node (lf 11074084997) (lf 1531963) (lf 7315677253) (lf 3490133)) (node (lf 117110136283269) (lf 46734412161093) (lf 140203773452463) (lf 17046683655)) (node (lf 3557072931) (lf 647239) (lf 69826975227967) (lf 12080144436)) (node (lf 3154468903) (lf 14967070875) (lf 3440925) (lf 2031823))) (node (node (lf 79791760533807327459983364) (lf 12953493677) (lf 131407277777063) (lf 3424613)) (node (lf 10404369013426501148690) (lf 15503794375) (lf 1007699) (lf 2064408)) (node (lf 810742502202319010) (lf 123709085524113) (lf 141304359002361) (lf 13893058618)) (node (lf 35737416605737) (lf 139103053766813) (lf 3391789) (lf 139653412798566))) (node (node (lf 647215) (lf 69823350956079) (lf 16040960235) (lf 3457393)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 141303956185273) (lf 16912711708)) (node (lf 1333091880732508196) (lf 1531274456545656852) (lf 3260675) (lf 16913006656)) (node (lf 3557187603) (lf 69825498701915) (lf 3440961) (lf 3557187603)))) (node (node (node (lf 1597573) (lf 104465954128038) (lf 9445746397715736690848) (lf 3195211)) (node (lf 46731190509587) (lf 12953526433) (lf 1957999) (lf 196615)) (node (lf 87650737709102135901454371) (lf 5436448781) (lf 17114816699) (lf 13087637548)) (node (lf 1053944579064430763) (lf 123709622493385) (lf 3358995) (lf 123158724870216))) (node (node (lf 13221666949) (lf 12819325099) (lf 195719646969892) (lf 3277149)) (node (lf 1261025489527668744) (lf 4899512325) (lf 7449976881) (lf 12080021528)) (node (lf 29139809902597) (lf 1695943) (lf 14093884496544902529086) (lf 13893009460)) (node (lf 7449600047) (lf 53332555816989) (lf 3162407) (lf 17047347326))) (node (node (lf 110512261177481) (lf 16980123821) (lf 1044962122311188646) (lf 3359079)) (node (lf 18143888187405) (lf 44535120437257) (lf 679987) (lf 98966515908636)) (node (lf 56628003282983) (lf 6107586579) (lf 141304358969537) (lf 16644522042)) (node (lf 3288702993) (lf 139103322218701) (lf 3375413) (lf 3288702993))) (node (node (lf 13825851536) (lf 12953575611) (lf 16846282987) (lf 3359091)) (node (lf 35736342732817) (lf 876623) (lf 140754200363192) (lf 102265856147496)) (node (lf 6789194545579406164104) (lf 990910679573217428) (lf 3416479) (lf 1695811)) (node (lf 12550840499) (lf 140202833862875) (lf 3547567) (lf 12550840499)))) (node (node (node (lf 872488965) (lf 12953526441) (lf 876643) (lf 3178833)) (node (lf 29138736029701) (lf 581699) (lf 8523735143) (lf 12482723847)) (node (lf 12013887651) (lf 14027432133) (lf 17249050875) (lf 116559775957036)) (node (lf 11068532859376786292772) (lf 6376104027) (lf 3424537) (lf 139651399532616))) (node (node (lf 581639) (lf 12953542813) (lf 13208400242012121219142) (lf 3408225)) (node (lf 1261025489527668744) (lf 117111747322053) (lf 1657385143260282928) (lf 1597464)) (node (lf 3557138469) (lf 53331750395977) (lf 141304358985951) (lf 16644472884)) (node (lf 16040452267) (lf 53332555702301) (lf 3326247) (lf 16913170516))) (node (node (lf 24740957888517) (lf 16980025501) (lf 136904835915945) (lf 3506535)) (node (lf 10478164982626875768844) (lf 114912455614661) (lf 2056371) (lf 13087506460)) (node (lf 127004935774371) (lf 1744981) (lf 141304224555201) (lf 13087801408)) (node (lf 4362477585) (lf 121510330736797) (lf 3506485) (lf 4362477585))) (node (node (lf 2214731785) (lf 17114325179) (lf 1941613) (lf 3277175)) (node (lf 53330676293657) (lf 1794253) (lf 2056315) (lf 109962437656616)) (node (lf 8560118009301034107016) (lf 14564352199) (lf 3547567) (lf 15033983072)) (node (lf 1482805) (lf 1843297) (lf 3162439) (lf 1482805)))) (node (node (node (lf 4630618117) (lf 136902151184565) (lf 15772475619) (lf 3375445)) (node (lf 46732801187861) (lf 1630403) (lf 69826438291503) (lf 15033171975)) (node (lf 24741763391523) (lf 13758931085) (lf 16980484317) (lf 16912842796)) (node (lf 8707655931444491223180) (lf 104576584825608357357961242) (lf 3195163) (lf 15034081376))) (node (node (lf 22541666230281) (lf 16980074677) (lf 131407277777123) (lf 3514795)) (node (lf 50031738724379) (lf 918844288368394372) (lf 974947) (lf 14227767320)) (node (lf 99517413499043) (lf 6510223377) (lf 1153061709118554334) (lf 12482797626)) (node (lf 3288719405) (lf 139103322218715) (lf 3506473) (lf 16913268832))) (node (node (lf 95117487743109) (lf 1564735) (lf 1925227) (lf 3342703)) (node (lf 6375596059) (lf 128107668971721) (lf 137454121795762) (lf 116558702215196)) (node (lf 15503515811) (lf 1531274456545771588) (lf 3187075) (lf 116561118134336)) (node (lf 864788446912544936) (lf 9298167940976811344028) (lf 3522875) (lf 864788446912544936))) (node (node (lf 14027071633) (lf 35738356162593) (lf 892973) (lf 3416479)) (node (lf 105563922071696) (lf 1794243) (lf 8255266875) (lf 123156577386536)) (node (lf 32438613270563) (lf 14967005383) (lf 3178765) (lf 2031811)) (node (lf 1387137825643986964) (lf 1585320401457348640) (lf 3342663) (lf 1387137825643986964))))) (node (node (node (node (lf 286739) (lf 1515699) (lf 9445746397716005191888) (lf 3490121)) (node (lf 29138736029715) (lf 1441187619047604256) (lf 138554371817644) (lf 3473791)) (node (lf 2885984291) (lf 5436448837) (lf 16980598971) (lf 98967589650476)) (node (lf 10994736881380318601250) (lf 15101272265) (lf 3244303) (lf 13422420040))) (node (node (lf 13221568645) (lf 11585104751532957909034) (lf 7315431461) (lf 3539285)) (node (lf 98966516703364) (lf 5167980613) (lf 1076488969238724782) (lf 10469212184)) (node (lf 29140078370853) (lf 778319) (lf 69826975096895) (lf 13087703092)) (node (lf 7449468971) (lf 9224371956933029675162) (lf 3490077) (lf 2064463))) (node (node (lf 79791760605864921497911300) (lf 12953493661) (lf 131407143526599) (lf 3457381)) (node (lf 12483526811) (lf 1035941177416278210) (lf 1007667) (lf 17046683672)) (node (lf 810742502202318980) (lf 1728595) (lf 141304359002337) (lf 116560715481146)) (node (lf 26941055115281) (lf 123709890928845) (lf 3440941) (lf 2064632))) (node (node (lf 9961593105864873607174) (lf 69823350956063) (lf 15906726115) (lf 3482023)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 141303956054201) (lf 139648446742556)) (node (lf 10920688686960707141640) (lf 121510599237843) (lf 3285391) (lf 139650862661696)) (node (lf 3959840803) (lf 69825498701855) (lf 3473729) (lf 3959840803)))) (node (node (node (lf 1597603) (lf 12953526453) (lf 9445746396616225063072) (lf 3244363)) (node (lf 46732801122323) (lf 17248559281) (lf 7449960551) (lf 10469212167)) (node (lf 15235063971) (lf 6241755205) (lf 9372081034554964132026) (lf 109962706092076)) (node (lf 1417261) (lf 136904298930389) (lf 3490067) (lf 126457259802696))) (node (node (lf 13221798021) (lf 9224227823600260169882) (lf 1603340847549022244) (lf 3318163)) (node (lf 153933775577108) (lf 5704884293) (lf 7315529777) (lf 12482723864)) (node (lf 3557105701) (lf 1827023) (lf 14093884496544902398014) (lf 116560312827956)) (node (lf 12819243183) (lf 51133398294557) (lf 3211559) (lf 123159530176596))) (node (node (lf 109960827576452) (lf 16980123805) (lf 1071984270166769830) (lf 3408231)) (node (lf 51129505521685) (lf 1477224663142154308) (lf 13651140118577370775602) (lf 102265050841116)) (node (lf 10846892702916925472774) (lf 1745107) (lf 141304358772929) (lf 16912957498)) (node (lf 35737416572945) (lf 123709890863261) (lf 3391797) (lf 35737416572945))) (node (node (lf 1187857) (lf 12953575599) (lf 16040943787) (lf 3391859)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 140754200232120) (lf 105564391079976)) (node (lf 8560118009301034123428) (lf 972894631594852500) (lf 3449251) (lf 14227767363)) (node (lf 1532083) (lf 17114603743) (lf 3178821) (lf 1532083)))) (node (node (node (lf 1409359877) (lf 16711688377) (lf 811043) (lf 3244369)) (node (lf 46730922074117) (lf 680003) (lf 7449927727) (lf 12885426183)) (node (lf 15235113123) (lf 15906513101) (lf 16980599021) (lf 123156845821996)) (node (lf 11068532857727317475340) (lf 6241869851) (lf 3473689) (lf 14227767375))) (node (node (lf 1122313) (lf 16980123835) (lf 13208400242012121219110) (lf 3440993)) (node (lf 1269787) (lf 112713432342661) (lf 202317522141232) (lf 13422362648)) (node (lf 3557072901) (lf 6510223437) (lf 141304358985919) (lf 16912908340)) (node (lf 16040452263) (lf 12839366271999406604316) (lf 3408169) (lf 139652204838996))) (node (node (lf 42334217805837) (lf 16979959965) (lf 128108608430249) (lf 3539303)) (node (lf 10805813397) (lf 128106595147973) (lf 1859795) (lf 109961632350236)) (node (lf 11745435815) (lf 51132995624981) (lf 141303956119745) (lf 109964048269376)) (node (lf 106114751783081) (lf 139103053717661) (lf 3522869) (lf 106114751783081))) (node (node (lf 5435957257) (lf 17114325167) (lf 893035) (lf 3449251)) (node (lf 53330676293649) (lf 1925325) (lf 8523833451) (lf 11274936360)) (node (lf 1400875) (lf 1777875) (lf 3178761) (lf 15435874371)) (node (lf 1387137825643986964) (lf 53332690051105) (lf 3211591) (lf 1387137825643986964)))) (node (node (node (lf 4630683653) (lf 136901614280873) (lf 15504007331) (lf 3391829)) (node (lf 99516339626117) (lf 1728707) (lf 110621361574202983892762670) (lf 15435874311)) (node (lf 29139809902627) (lf 15906611405) (lf 1153060609606910172) (lf 139649520484396)) (node (lf 1433647) (lf 14967087323) (lf 3244315) (lf 15435874383))) (node (node (lf 40133852274697) (lf 12550774941) (lf 128108608643271) (lf 3539297)) (node (lf 50029859659795) (lf 1630279) (lf 974931) (lf 15033171992)) (node (lf 95119098552453) (lf 101553310987325458780586000) (lf 1153061709118554302) (lf 13087752250)) (node (lf 35737416622121) (lf 123709890977949) (lf 3522857) (lf 139653010145376))) (node (node (lf 112711552868493) (lf 35738356244527) (lf 7315742763) (lf 3375473)) (node (lf 1318945) (lf 8560262142083443769540) (lf 8523800679) (lf 123155772080156)) (node (lf 1384489) (lf 1531274456545771540) (lf 3195139) (lf 123158187999296)) (node (lf 864788446912544912) (lf 9298167940976811278492) (lf 3350935) (lf 864788446912544912))) (node (node (lf 7674638256168252833928) (lf 1441187619047604256) (lf 7315497005) (lf 3359103)) (node (lf 123158188531868) (lf 1925315) (lf 8255135803) (lf 126455112319016)) (node (lf 58827831877675) (lf 122060287918278) (lf 3195149) (lf 2064451)) (node (lf 1387137825643986964) (lf 12986944728738600452128) (lf 3375433) (lf 1387137825643986964))))) (node (node (node (node (lf 9518817198302440767492) (lf 1564857) (lf 9445746397716005191840) (lf 3539273)) (node (lf 46730922074131) (lf 175926222913568) (lf 130307833036972) (lf 3506559)) (node (lf 2886000675) (lf 6241787981) (lf 17114816747) (lf 102266124582956)) (node (lf 102815948431523) (lf 16711950553) (lf 3260687) (lf 13893173320))) (node (node (lf 13221601413) (lf 11585104751532957909018) (lf 195720318304324) (lf 3359067)) (node (lf 116558702747780) (lf 5704851525) (lf 1144045712696787118) (lf 11274616856)) (node (lf 24741763391493) (lf 909391) (lf 69826438225983) (lf 109963242962996)) (node (lf 4228243495) (lf 1810525) (lf 3178785) (lf 2064591))) (node (node (lf 92918464454789) (lf 16980123829) (lf 1071984270166999238) (lf 3506533)) (node (lf 1286173) (lf 1646665) (lf 811091) (lf 92369446043676)) (node (lf 1368103) (lf 6107603027) (lf 141304359002305) (lf 123157785346106)) (node (lf 3288703017) (lf 139103322218709) (lf 3457325) (lf 17047683198))) (node (node (lf 1433745) (lf 69823216705583) (lf 15906726059) (lf 3506545)) (node (lf 35736342732825) (lf 647245) (lf 136904835801273) (lf 94569274638376)) (node (lf 1333091880732508168) (lf 119311307415701) (lf 3326211) (lf 13422362691)) (node (lf 3959840787) (lf 12913288357382577569822) (lf 3506497) (lf 3959840787)))) (node (node (node (lf 13020446852) (lf 12416622761) (lf 1859683) (lf 3260747)) (node (lf 29139004497941) (lf 9445602264933327044768) (lf 8523735147) (lf 11274616839)) (node (lf 11476983971) (lf 7315497029) (lf 141304224768237) (lf 11543371820)) (node (lf 26941055131685) (lf 136903762026697) (lf 3375385) (lf 16644636744))) (node (node (lf 73735) (lf 12953542837) (lf 195720318058532) (lf 3342687)) (node (lf 153933305774088) (lf 5704818693) (lf 202317522370640) (lf 12885426200)) (node (lf 2751766533) (lf 1958095) (lf 14093884496544365527102) (lf 123157382692916)) (node (lf 16040468655) (lf 53332555767885) (lf 3227943) (lf 126458065109076))) (node (node (lf 1155085) (lf 12148121757) (lf 1071983720075411622) (lf 3424615)) (node (lf 10477894764999764770828) (lf 1477224663142154248) (lf 2056419) (lf 105563585773596)) (node (lf 10847144907794593103878) (lf 14698586323) (lf 141304224751841) (lf 139650460008506)) (node (lf 4362477609) (lf 139103322218653) (lf 3424565) (lf 4362477609))) (node (node (lf 1140957193) (lf 17114341567) (lf 16846250155) (lf 3473779)) (node (lf 35736342700049) (lf 1695949) (lf 136904768684216) (lf 11274838056)) (node (lf 8560118005452542083208) (lf 990909030104334484) (lf 3482023) (lf 14228676692)) (node (lf 1466531) (lf 17114587355) (lf 3227973) (lf 1466531)))) (node (node (node (lf 2483101701) (lf 16711622825) (lf 7181492323) (lf 3293521)) (node (lf 46732801155093) (lf 811075) (lf 8523735087) (lf 1695751)) (node (lf 8338730055520019054755) (lf 14832738501) (lf 17249050861) (lf 126455380754476)) (node (lf 11068532859376786243596) (lf 6376087635) (lf 3490073) (lf 14228774996))) (node (node (lf 22541666164741) (lf 12550840493) (lf 13208364209366475784230) (lf 3473761)) (node (lf 32437673631771) (lf 117111478853765) (lf 202317387923504) (lf 647192)) (node (lf 95119098552483) (lf 6510223433) (lf 141304358887615) (lf 139650057355316)) (node (lf 16040583343) (lf 12839352759550854397980) (lf 3424553) (lf 126458870415456))) (node (node (lf 9887797112474236461060) (lf 864793395117523100) (lf 136904835670185) (lf 3359083)) (node (lf 4228128799) (lf 128107132035271) (lf 1859763) (lf 10469629980)) (node (lf 127005338443943) (lf 46734814781461) (lf 1157564759124213952) (lf 12885549120)) (node (lf 97318390276241) (lf 139103053652125) (lf 3359035) (lf 97318390276241))) (node (node (lf 5436088337) (lf 1144019871287689390) (lf 7315742765) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 1794255) (lf 8523833435) (lf 13892911144)) (node (lf 32438747504683) (lf 1827033) (lf 3211529) (lf 15436636262)) (node (lf 169328347856932) (lf 53332689952801) (lf 3227975) (lf 169328347856932)))) (node (node (node (lf 4630814725) (lf 136902151184553) (lf 15772442787) (lf 3424597)) (node (lf 117108525670533) (lf 1859779) (lf 140203773485287) (lf 2031623)) (node (lf 2751766563) (lf 8707854109071898083468) (lf 2089087) (lf 102266661453876)) (node (lf 3288719403) (lf 14832853203) (lf 3277083) (lf 15436734566))) (node (node (lf 40134926016521) (lf 16980074669) (lf 128108608643239) (lf 3375461)) (node (lf 50031738740763) (lf 12027628456416746422278) (lf 974899) (lf 15435874328)) (node (lf 99517145063557) (lf 123709085556937) (lf 1153061709118423230) (lf 109963645616186)) (node (lf 3288719401) (lf 139103053766869) (lf 3162411) (lf 16644882534))) (node (node (lf 647185) (lf 35738356244511) (lf 7449960491) (lf 3408241)) (node (lf 18144022470681) (lf 7969930299079227113608) (lf 205617131085926) (lf 126454307012636)) (node (lf 22542605918217) (lf 1531270608053633044) (lf 3227907) (lf 126456722931776)) (node (lf 3959857203) (lf 9298167940976408625308) (lf 3375425) (lf 3959857203))) (node (node (lf 10109185075051814354963) (lf 175926223028272) (lf 7315497005) (lf 3383707)) (node (lf 1008911880453062800) (lf 1925339) (lf 17114833147) (lf 16644374568)) (node (lf 58827831861283) (lf 15101272277) (lf 3244301) (lf 2064579)) (node (lf 169328347742228) (lf 1585320401457250336) (lf 3408201) (lf 169328347742228))))) (node (node (node (node (lf 1335429) (lf 1515687) (lf 9445746397716005126304) (lf 3162443)) (node (lf 29139004465171) (lf 17248559295) (lf 138554371571884) (lf 3539327)) (node (lf 3422871587) (lf 7315529805) (lf 17114816731) (lf 105564659515436)) (node (lf 837765199746654370) (lf 16711885001) (lf 3326223) (lf 116561655005256))) (node (node (lf 11074183301) (lf 11585104749883086422042) (lf 195720318304292) (lf 3178845)) (node (lf 116560313417877) (lf 46734143692805) (lf 7449976913) (lf 11543085080)) (node (lf 3020234789) (lf 1712335) (lf 14093884496544902529118) (lf 12080242740)) (node (lf 7449468967) (lf 53332555817045) (lf 3359011) (lf 17046683727))) (node (node (lf 110512261111941) (lf 12953428125) (lf 1071984270166999206) (lf 3539301)) (node (lf 15944730714125) (lf 44535120453641) (lf 811059) (lf 94568469331996)) (node (lf 56627600613411) (lf 5704933395) (lf 141304358969569) (lf 126456320278586)) (node (lf 4362477613) (lf 123709890928797) (lf 3522861) (lf 17047715966))) (node (node (lf 1695889) (lf 69823216705567) (lf 16040943843) (lf 3539313)) (node (lf 53328528777241) (lf 745551) (lf 140754200363224) (lf 98967321215016)) (node (lf 1333091880732491784) (lf 990910679573217476) (lf 3350935) (lf 13423370312)) (node (lf 1482931) (lf 15101321435) (lf 3522881) (lf 1482931)))) (node (node (node (lf 1089541) (lf 16711622837) (lf 843875) (lf 3342667)) (node (lf 46731190542357) (lf 565315) (lf 7449960495) (lf 12080021511)) (node (lf 15235080355) (lf 5167947789) (lf 141304224768221) (lf 13892943916)) (node (lf 26941055082509) (lf 136904298930377) (lf 3408153) (lf 16913072200))) (node (node (lf 319495) (lf 12953542829) (lf 1892455) (lf 3375457)) (node (lf 153933775577096) (lf 97926090784102505085681668) (lf 202317522370608) (lf 548888)) (node (lf 29140078338053) (lf 1712209) (lf 14093884494345342271550) (lf 126455917625396)) (node (lf 12819226795) (lf 53332555767837) (lf 3309863) (lf 16644735060))) (node (node (lf 24740957921293) (lf 16980025517) (lf 136904835915977) (lf 3457383)) (node (lf 10478164982626875818004) (lf 1477224663142137864) (lf 2056403) (lf 10469531676)) (node (lf 11342766243) (lf 1794259) (lf 141304224751809) (lf 12885450816)) (node (lf 3288670225) (lf 139103053717709) (lf 3473717) (lf 3288670225))) (node (node (lf 5435957261) (lf 12819325103) (lf 9224444023324234498218) (lf 3252619)) (node (lf 53328528744465) (lf 1679555) (lf 1153058409375531192) (lf 13087604776)) (node (lf 8560118009301034123400) (lf 990910679573102740) (lf 3514795) (lf 15033172035)) (node (lf 12550824099) (lf 1144037465621479630) (lf 3293509) (lf 12550824099)))) (node (node (node (lf 4630585349) (lf 106115288703145) (lf 6913024035) (lf 3342673)) (node (lf 29139004465157) (lf 1614019) (lf 69826438324327) (lf 14227767303)) (node (lf 1351717) (lf 15906480325) (lf 17249050845) (lf 16644407340)) (node (lf 15906218149) (lf 6376087579) (lf 3522841) (lf 15033172047))) (node (node (lf 40133852209157) (lf 12550840477) (lf 13208400238163494748198) (lf 3490145)) (node (lf 32437539397651) (lf 117111747289221) (lf 1007735) (lf 1695768)) (node (lf 99517145063587) (lf 53331750363153) (lf 141304358756543) (lf 105565599039546)) (node (lf 1450033) (lf 123709890978005) (lf 3457321) (lf 16644833376))) (node (node (lf 9887797121270329483268) (lf 1135012671697289372) (lf 128108541313192) (lf 3285391)) (node (lf 4228112411) (lf 128107132035269) (lf 1728691) (lf 13892812828)) (node (lf 15503532199) (lf 51132995510293) (lf 3162371) (lf 13893107776)) (node (lf 106114751733905) (lf 8265136760400524181660) (lf 3440955) (lf 106114751733905))) (node (node (lf 11879456905) (lf 1581121) (lf 893005) (lf 3219847)) (node (lf 123705863938193) (lf 1925327) (lf 8523833403) (lf 116559507521576)) (node (lf 58827026571307) (lf 1777863) (lf 3227913) (lf 2031683)) (node (lf 169328347856916) (lf 1585320401457348688) (lf 3260743) (lf 169328347856916)))) (node (node (node (lf 10000343173) (lf 1116998273120764072) (lf 1053968771877191842) (lf 3473749)) (node (lf 117110136348821) (lf 1613893) (lf 140203773485231) (lf 2064391)) (node (lf 29140078338083) (lf 663631) (lf 69827243532351) (lf 105565196386356)) (node (lf 4228259887) (lf 16846151899) (lf 3391773) (lf 2031695))) (node (node (lf 40134926082057) (lf 16980074653) (lf 131407277777095) (lf 3391845)) (node (lf 10404368998033204142098) (lf 12027736546106338197510) (lf 1007715) (lf 2031640)) (node (lf 99517413499013) (lf 123709085556881) (lf 1153061708313116862) (lf 12482895930)) (node (lf 4362477615) (lf 121510733455517) (lf 3195179) (lf 16913317990))) (node (node (lf 647199) (lf 69823350956091) (lf 109412288176133265261609002) (lf 3441009)) (node (lf 35736342749213) (lf 8560262138234951729288) (lf 141303956185305) (lf 16644276252)) (node (lf 26940786663433) (lf 12544200348022960848916) (lf 3252619) (lf 16644571200)) (node (lf 3557187619) (lf 1826911) (lf 3408193) (lf 3557187619))) (node (node (lf 1220629) (lf 175926223028256) (lf 139104127639725) (lf 3408255)) (node (lf 1335331) (lf 1053962173398220994) (lf 16980599019) (lf 16912810024)) (node (lf 10994520702001000833058) (lf 14564368585) (lf 3162383) (lf 17046683715)) (node (lf 12416622741) (lf 1585320401323032608) (lf 3424585) (lf 12416622741))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83c47248e982ce239e14187ef8fde16d2472c51109d1238e19a80f1059e0a0c470c7ef0bfd237e19a83fe8c8713f432187c48c17182c17548dd81ca09fa321c5110c85236e41188c68f9f1e043e748d98162200e2db86630b25190e02d820f0c85186e401861a919721442d9464389d60a9402d84fd1196190c2b6861f11b20944371808f0d8523661b083850f760ebc46bc2510dc5232e152805b09fa232c127871b024e1c0422887c108f223562078424919713f4152805b085a11e4459c24f0e351436122805b89fa1f1439a87810f5220e402d84710a1a1204459871b0b9e04c42b6864311861e4446982d9889e0b6421348c3854a10b245ec14502c1016e45e856900b522fe0198166917b13f4281874d0e6a07742e587e103ee04c404c82898e36094c371405b89fa1cd43e282890ec6016c2a687bb0b1e1b0c45bc095115b03c405547db828a22f2310c0990ad70ebc46342d9881e1f0202dc4fd0e6a22b427e82890ec6140c3a687350f8a07740fb85cf0ada190c02d86e304a61c6c09882d909ce15ac3c8844f0f821736207856f88f2109a2b5c71b05b2235c27542d9826207740fb85d10ade18842e7856d0c86172c2b485df070a1eec16c84e9070e1e4446188b685b30e143dd80f9054a1e4445f88d080b713f427f85030e9a1e043d488390e6a1f140ee81f70ba215bc31085cd0ad616842e585690bbe0a243b180c511aa1eec3ed825500b60b64361405b8ec607740fb85cb0ad2177c2e8856f0c4223543dd88cb00b61e4446bc1dd03ee17442b786210b9e15b432188b7054a04ac07cc429098a0d7202dc4e7018a173c2b68643067a113c22a87c10e02103c0958429053e0c7402d80f891ab0ebc07588c70f222344469c38709cd234622a8701119b0734142428989fa140c3a687810f5220e439a81dd04961b8c04c81f70b9615a42c786c305120f24468428989fa1f14281874d0f021ea441c87350a9e092c371809903ba07dc2e886390c421b0c2e7856d0c8617342b585a10b9615a42c7824905b20a2446688d18f76233e07380aa919b1c6c465887509ce1e4415284791015232e27288b885b313ac27482d911930e143dd42d9875e039c1b080d1053e0a94026831d05b21e42463c2a506c1231610a84e89187172c2b4858f0d86230607888b4917f03c436148bd84b2082245dc0e7116922ae0e688aa91730e1427348b7842a1c0245ac03f016122ce28184fd0e9a07743c087a9107212043fe871a9163045c0fc48af812a0d72456c0950d8522ae0b3803f0d8522a6124871a8c1b053c1044125824a059a2b1c2eb0ac618322cac6390b29229e07286c2914b082412c88a38156228613d889f8fde164244ec1dd0ffd226e19a82cc90171094216840f026204ac38a84510dc9156626184bd1015050e1e2838b06dd050604a81fc800f0504003814280eb01d40b08167034a018c2bf85590b4a184407a803f06750f9e1f3834f06f5226615883668c0f156430382ea912f103c213489583a2224e19c84b487430e841f74891812a07dc264835c8a5f103c26d84328a5b14bc25b852c911f13dc111488d897a130c295488b885222263f281f4910f04ac39841ad836606b40b7461d8ce61872442c4910959220e23881949103214c25a46098c120baa2d1c56f0b4521fe2a1887d87d614f243dc135022921e61e9834b06d121de24884b290eb0cf4205483989fe140417f464990721922439c80106b921c62a084e690df211c142459f8cf2167a436c28510d7211c0fe40f981f2102a434c317062a146a433c4fd0a3517de32b85f690cb174c0fc486384da14ea430c1f910bf1f94214485d8c86198c30f485b83a6054c0b748598ada173a2e2c6630b89215e0e9806890ab12d421688538cba214633c863e909f0b04224484d875e0d82425c6770b31170633c85c09093173433985c290470ffc411861a8fef1fdc31f48478fa6177a422c6770b7d210e3fb859e8edb1db400646418ce6190239dc73b0019210638f87330a9e1cc2405c80b04f920fe10784ea907b19ec140483b8bc215ac2c880aa907319f432d44938926122c41bc06305d6160433b8608906b0bf41ed4833841e20c61c084ea905f179c142482d878e0da2415c38b10530f141b4482787f220962f286378c7218da411c6790c6120862578527103f206432d480b8a5219ee405867a8c9b19cc326481d875e03ac1fc481b8166089240cc67d0cf5205e28184d8902b0394142481386961362408c38109d9203e0f38157041211242258419036a1292406c34d09b1202e33e85dc8ba715c42e9480986960dea403c0ad100b172c401c6790b1d20063fd85d08cd319a4265457380c6010c2bf86750ae5161e2fc856780c6159c2c347ff824607d23fec13103e91fee2b786208ff307740fb47f78cf2177a3fac20f09d11fce10d84e88fe319f4324410b8216107a3f7c6730bc11fb606880cf00a202dc05a87eb800a018c2ad86770b011fa606880cf0abf015c05b857d0abb00142af855c8fcf109c3f2c5cf0fc7198c32147e183ba07d22f3c5710bcd1f7e1de83cf05fd1f7633c861a8fb70ee41e482fe8fb30014175855d0cde182a3ebc3c50a351f562b585cc8fa719e42e547d181ee01a23e7c137027a00323e6c73d0e860a941ac42fb85f600323e5c33307620ffa3e4c1c704f9) (q (ReplayFast.packedGroup 6 0x25e62ef87d30ffd25de04a81f692eb11e44614973889e234a4b8c03f039a238a4b7c333106d259e2ff863712cd25b6238840b065e12d24b5c0f112cd25a6269837a92cf00fc19a88b506af0b3c1ab83fe91db070413e478181ce0ebc3c088ec92cb0e1c369496380161cea315c00b0c55258604788ad0f11257e01f889a92bb09644adc3df0a792566005865692af153c2a6875a8fd705d43f5490d824e225a477c7530eb60ebc42dc0e711761e0619a836511dd1df60e284b48ef312d42da865e8eeb0c842c382be8ee3049c2e64767889e1b723a8c1c709691c8e23884268e13227c05846ef824e059a368c49d08891ac626783688cfb1dbc3cb86990fd519e62b3862c8cef127420c846e8ceb077c0f0855c86370c6c18b836c8ce7011403d4671882616fa337c4d706d919b609586c48cd70a5c1b6407581aa01d217fc50110b50a661948298857f0c8415f42bd86420af215fc291057d0af614882bc8017002c17f400980120bfa006c7710019198e3be800c8cc31ac400646578ef2003232ac7510019193e391800c8c731dd4006462b8da20032312c78100191856377800c8c131c2400645db8ece003217cc2f900190a6e14d800c85df0bbc0064297852e003214ec29d001915962ed85648b63176c2d845ef8c5617ba301c62b0c29001632b80048b5b19bc2d645f58cde17d22f8c6770c11156e33b855a8af719dc2bd40638cea018a2dec6750b7916a633a85a88bd319d42f845bb8bd216ea2e3c5e90b8d17fe33985fe8b0719e42c1457f8c7215fa300c6390c05169e33186608b17198c32745898cc6180222fc67d08bd0e6633e8398821319f4084407d8cfa01f226ec67109b9132e33684ca8b0719ac265445f8caa117a1ccc625073104262d3810880fb162403e457f8b1601f2031c57f00c515862c18062800b158400245658aca001203ac31f00e9203e106880e8ae700b42b942d987860b6242dc34d12191296108885a829b00bc0a6414b805e052a24dc32509350f9619183e4855f0a3c1574043805a010a020c02d00810afe01882be857b00c415e433b863e0cea251c32d09450fbe19583ee85730a5c15c441f865a1292085c29d02150b0e14e841e85330a6416143a186560e824aac34100d1254e2488951881e10ca4a7c3eb0809253616084448b0b1614031494b83c2077c094855c929302543fc455b8ab600124a3c04502d125163f1842c8bb317a42ec45d58cfa17524a1c4c7084d19a626381f88b7f19f43344599817e089a0c0c3df06f5000e33b85990b7e02fc00181809283163c055482b905607da234c4690a7a054c2688208927f04ac352435586aa0d6249ec48909591696031857f0cea169249dc4910e8d24e624e853a926f1224259432786560c9c20449358c0e17aa2c2c6570b0924ce160837a926307e42db816086ab13141aa8428925f0cb4194844a925b054c104439d873a0e6c1bd492b84d601a2494c29f05b5215e0eb885688d314fc29e832d09a211a410481570945249e139806887bb0cd425a415582aa128422343d987ba0bc41ec4925897a12ec4004185830a0452491c1dd03f5155e33a8557000917b633785ec8aef19bc2bb492188361362400c1f710020d6a48fc34b06d9183e046891085d7183c175491d86960daa48dc21b09d9246604a8910922f155427549158256059a489c0af113e0a12488c0b1100a07da487c34b06fe0da2486c3bd0745242e1e3838906dd23be31983fe8b23122c3ec42e185c2112c019859091ab13041ad4859854a235241cc1f9105713241ad47df828216de42c85b68c87154c2e5c38509d516460a281648b03039c1ff45118a2207ca1b2c6730b2107ce27e81f30f761ea427f878100b61ecc3ef84cf06ca0df41b4436589fa1e043d4805b0f660d940f987bb09fe1f7c41c84cf0b020d9c16c82b70b2f034c051458189fa016c3d981f30c8515c62b8859686cb13f40f987bb00b61ecc3e284cf071620ac0ff84ea83e713f43e281f30e021ea427f878100b61ecc3ef84cf12160d942b6c38106d10d961b28569842a13aa286c58100c507ce27e86c30a1a016c3d987810f5220e4281874d12160ac43c8803f03e615a439a8245049e1d8c38d81c1024e059c2db856d0b2602ba2b4c4fd0d86140c3a6812b011a172c37185690496094c2d9876311de1c6a485c4fd0f021ea402d87b30f8a13fc3ef84cf07020d9a484c7d30bf907ce01f81f30e6a0914128824f0ec61b8c38d81c11176049c401816683e7077409581f3120f20140584905881e10c2286c4fd0a1a1b0a481c7e503f5143627e84ff0f021ea441c805b0f661f7c48187bb01b61432481c0e701e21b8c47fc24b0ec5234607887ba8b9707742e581f703ea023409882888c870df43dd450d86fa0b66267840b06220d9a02dc4fd0f8a23fc380850d0ec6190c3c8805b04a2144412786e30e36083c481812705b1229e22784e68c7f0e3c27542d9914e1f1446885df08f215a431f82d8920713f427487c4920315b42db461180c6184433a857e91ff13f4321879100b61f1410d88fd88aa0e1c27648fb841a23e60ab820891ef153c27448f581ce023c1d783ff06b612ac26284268adf13142b748f3870e13aa478c7ef02cd16d633985b491df07040b348ed811e22ea475c82507fd23962a687ba8c8713f43e2864300b6) (ReplayFast.packedGroup 6 0x139c4bb85d10b9e1fec3f1899b130127d610988f693e70e143ad49f18ff2097c4be49ef908e09f24f6c3870e1518ae004862a91a321dc04a81cd13da27ac07880e511a21a44365812b04a61c140a084790b9e1f4c48085c50fc6169c2ef8195101612d413e830f00e925b601680ac91a3073404a87f90b9e1f4c2d385df04fa096412f805b0a3611c425784890a7625b446849ed839a21dc04a89eb01e203944f687450d9604ac12984e70e0a0e3c0a084790e7a173c3f188c293db073404a87f90b9e24042738385070e1e2401f891493d704ac43649e98b6e059a4f3c1231319279643787f893c7097c4f0c7f901e225f6423827e90ef153c4be87370a9e21dc0e2870703ba255c04a812b03f217442e787fb0c6e1f8c47a82530d9921de0ee898509ee255c2a787550e9e1a4c04a8877025607e449885c90ba2173c40c85950ff624043f1898f122a03e401f82ab0ea6113c3ae840f0922136c0a484270a4e11cc4c8487783ba26142a78095025607e42e885cf0ff624043f185a7122a03e4019803f053e1d4c1c382df05c60b0419788770eb9277e2e889dd8b2a02aa4bec5410a9a02540e688d10e8a25f43a649db8bea19d415e81f90862162c2e749d9824621b24bec0f10e7e1ce434881cd012a236401a803912fa19d44db89bf050526de13082630ac125f604a812b03f217442ca88ac91b3236448a48d18ff21f4c2ef827d050a097c46848ef8c3e15be3f1842885c30b842b788ef0e3e25f410984eb0e06049c1c283870e5a26dc39248ef8ade267c10784eb048a094447786cc93ab16ec2b889ce91df023c1c2838711dd15be4cf81cd0ade1c7410784eb13aa17841b285b5139e00fc4ebc3870e79275610784eb039a0e143a289d381e20a122b7c56f133d260e394898293a3049c21349cf83ce059c08b820100fe02b2426c461094515be0e6856f139e17842f185ff0b4e274439a805b0a3611c4426872d12db0e144b6484d8bca18dc2f185a70bbe21440e680f1109a1c944b9872f081e12bc2138489024e14e438183df04a60fe41d786c893a3073412f89ad0e5e25cc392803f13921cb41c2840b065e0a9416749cf850a09f4078825904be1cb439a896180b621f22b7c1cd041e093c12884eb070a0e1c4e582850bc20d942b78960939b10bc22b49618f121b6c04788b48adf177c42887dd109a1b4c38589bb12c215ba4e5c0f101ca1b6a4e4c1cd01e2213414142e1933e0b8438e854f0e6e15343a280f1039a27243a3840f049e0a1438285df024e11e4428842692cf0cd425986670cbe19942b8896693931cdc3a280f1041e07344d2873d11af213414242e185c2210446b89850a9e1d74248840f049e1c1c0e2812708f2109c4e3c853095d27161f7837a938726bc25949c18c6e19924ddc08f075e0d6a46bc8d70a9e093c093870691af255c2a7820f134a1d4c1528855049e1c1a170c2e1133d16e610784ec85c307342a682e10b72083c0f388d7022e26ec10080f100fe0a144dfc5e106ca22b246bc5b903ce083c0e685410a9a235c12c825f04121eec0a280f102c224042f1828491af16e40e685410a9a09f42ee85e110320d944df89bd0f7622b404788d6937f1ed4456808f04a21b724dec4f7134116e60e685410e6a26b439742e1839a15342dc89bb01e20a144268961089e0b824ddc72d024e25ae1278712909b179431b85e10bfe0d944b542e1839a15042a689a5070e0b04107872d0e6a03c412f812705061c0c2ef85e10bc61f742da85a705c2108c12986c9011e21324d8c207089125863928127049e1c2a2dcc1cd0a8215342a785b91362113c39287890f2203c412f82830bc20d944b089b984a21b4a4d8c9b9136116e60e685410a9a00fc0b385b91202165430086370bc609f412f896b0f7526e60e689a5070e0b04107872d0e6a03c412f82830bbe178442885b5135526c60e687250f121e4410781e701e2097c27682830bc216d40b0814504120ddc13a81b508950b8625784b509120cbc17049ab82c2059c0a2803308920b7c206829f0851267e355899f135626c4356824904261a9c2758123070a0e1c35d86b3136f0a9442ac1c508f20cd442a49b5854a10a24d9c3a7075a0baa4d8c9ab039a24fc3f085cf0fa6169c2ef827d04b2097c361805b0a3614ec2388489095d26b627b825f04fa19ec4d049ab8a9e150435686c304be073413e85df0fa624fc3f0499f8d5226ac354820f09d60e1c35983850d760cd44cf89ac935f199431b83fe935b26b44d884b510a6230a4cfc1c5133d26ae355854f0a821ab436184f704be153c2a089af135526c612781270d4d26be35681cd0d8612444d086830b4e12bc4d6c479133d26ae2a786ad039a153435d820f0d7a269435989a9866a094435183af01d623ae4758280934f0a7c15d82ca934b0e1c4d1c44f09d9268626d84910a51267e12786a6933b17fc32f499b854a03e24ccc08f04861b824cbc3ad1321265604786e092c700244b14993889e111a4acc00912b126461f083e3106d263e01c80ef0161263601f8166821305e420b81089317070c0278194931307140b34987868e0d6a484c1f912120b3a4c2c54f0a821d8a4c1c00b0012193a4c0c3870ea525fe00580090ca925f6124871e92f717442d185c90baa033c06880b50172013c02985670fda0bac0bc84f90445))) (q (ReplayFast.packedGroup 6 0x178c2d385e10b6a0d942ef85c103ce083c3d289cf0066157c03f808f04021b8408b824d02c21c640a28479041212d40ca8273124e0cbc02681d900f5157e0e680f1050a17842da820f06ca273c01c80350bca18dc2ef859f03ce1dec34f88a5028a0584093811d0e32093437083af019e1f2c2af80d0850f0a1c0e281cd144f1c64511c2410ec1236e19a88da850f147410786c1050e1d842aa825f04fa26b42f087bf06ca16d44d1887790ee1e3a4d1c38f13450a1e36089990d82154c3dc8a1f050e23d63c7803f054a0cd416785fd0fba21444cd42878aa61ee427b820f0f461dec34f838709da113c3df849109b6103c14381450866192c3f8858b10a2196c3418a15084e12cc47a852708ee0ce41328990850f083c0f382870411287e09382410e3123d64de8a1e8c071d2c36087b10e66025430188f50ec207343fc89e50b9e1f4c07889010bbe09f412f87c70f7204ac4c6878f071e253a47ac6c1042625242e7890111ea1f1c136828d036e1b04095898d11e61e3a47ac2131292173c3f185d10ff6172440c8095144606dc0de81cf051a09644de87bf025623d44cd878f071e113c2774a23842625245118a258b961ee2511c3f103ba02542e885cf0b2a24044c78915025623d401f89310f1e05244b987be8c071b043d88733012a1d2c30187c70a92151c3b087b91423073407889e48c071b043d88733012a1d2c301876113df07343fc825f13dd180e3a587330d821ec42a98603037a073c47ac7b903ba02543d1877b0d3e04ac0fc85d10b9e16543fd87e3142603e450a82ab05d623d42b346038e961ccc36087b10aa61ee40ee80950f461dec34f812b0c0607e423b85d10ff6284c5084a1f870e268c3df4603825607e449885d10b9e1fec3f185a7142603e450a8427095e0aac305840f0826125403ac5ad029901be03a874900de180a50dc2530dbe258607280aa8fdb286c0fb46038fda1afc3d78731012a180c3af81cd0ff227943e980f10bbe1edc13e825904be25843e246038d7e1ebc50f8a230e62077404a8249049607dc38b86df0b9e048c480898d0c05208624884db0a4d180e0fb85cf0b4e1f8c2e2812308f210b421384b513160aac207841310420cec30185ae94470714510c2490e2d287e3d786bf0e62077404a8a1c8fdb1cc40ee86bf0f5e02543f6875f0aa21edc50ec24b03ee1b7c50dc5d11433039c4ee4a1793be07e250ac4730822109a508c1f90ba216544c785cf0b4e172440c8931140e0bac50880aa94270d141d3835a9423038c2b381a5092a12cc1fa852c940f123423984ae9403099c295482183f2173c2d384af1262069c0a647ed839a1fe44f287d301e2177c3db827d0a86097c3e245138bc20d94170c08f015501be03787490f421afc3d787ed09fe14040f98959048a093c12885130ebe1c5c36f81cd04be23742ef85e30b8221442d38479024e12d40ca82e108591fb63cf869d0eee146c122824f04a211c43af87170dbe0734072808f050a177c2f085e30b3e170442885b50b4e049c257898b032a06442138161034e014c0bc817b081e05343f685ab075617c2037c06f048a1d7a18ec49110410c2604788ac85c3013414f832f063901be35f87490d3a1ebc3bb81cd049e1c5c1708479024e177c2f085e30bca170442885b50b4e06540c88427085a058425a830900de05e40ba84c7098a103c156814d0b5615ec2ad8055010228024fcc42702c210340a2844685c323b4142825f01e21f142a187b680eb0b843a186b913f21cac0ee8a0700ea1d644fb872b04921c4409181c508f207d42e789010fc626342138787081e113c3d640758e8601d435c4a0f908e07d2505c25f11b901d639581dd0d2e07345058711024611e43ff85cf0fa624042e287e30b4e177c0ca842d096a0a1413e830f01e2039403a4a0d84b2122429d4a0b84a61b64504c08d01ca2792503c54f0a9a1d643d581cd01e20a142ef87d313f704ac3f049f98e861ae44fc824f0e22083c275824504a207143ac86d901ca0a142f083650b6a273c01f83870f0d27e6107854f0a9a15043ac87ab0f6603c412f81cd050617742f0881906ca16d44de87ad134a1e1c43bc03f139d0b8643b82e0933f10a432386450ba61fec0fc84c9115d23d607180aa91a306540c8805502f6181c2bc4877933e234443b809511ea04ac0fe85d10b9e1fec3f189f9038a1c1c109899b13db27b427549f9933e025443b88d111ea04ac0fe85cf0b4e1f8c2e289010ba217244fd898d13f21c1439e8479084e280e227840f0e8d27e60958167006a0584017898d13f2092c50287fb012a1c2c3c187650da611e4216842703220aac2628a0307560d6a502c21311e527ee4fe8123038a05042e78901131a234c4fd4a03812a07740bc817b0c1615741a38a01816e15fa4ffc5ed0af927f64fb870693f71d4c4fbc21309d125fe3ab897e91eb21dc04a89f704a609243ab87370d9a077409589770b9217442e787fb0c6e24043f185a713f223d43ad89fb08e2146c27f850113361d4c1c7887512fd27ee21388c3081e1d4c227875c93f3206409581dd0eaa1d3c34980951262245401a803f00721d4c227875d081e05240a3842708e211dc239851b09e207cc24884db137a12cc29385bf04ce0cbc1ef8991068e101c33e4807807e201c4bb49f7812a092439b81dd0256) (q (ReplayFast.packedGroup 6 0x172a163c15d0dfe11543c782a508a21efc20785910aa6151c3b087c701ca023c16381c70e3218fc3a582350e6616344a0463f941619ec4cc42c789b61244072808f050a17742f085e30fe20d942d3843101620b1c259458d8fa61f74448415d8b22023c31f84e109be154c2a387610f8e03940e688730f1e113c3df815d13d61cca0aec0e5039a103c24884db10e61e3c047858d01522054019840f0bba177c2f187f110a2169c21884b305760cbc0ae829f05b9266e141858b0bc5163626d8491039a16341b287f10bc210cc141814504b2079c104487394ce0d942f088148c7f164404787a30ef61a7c31f87bf089e1e3c1528651133e19144cd86230ae221ca4cdc2a5011e0d841ae899b075613140968a7a933f1654439ca67133e1d82328c12b0ca2131c262887303f118fe0ad8591085e115c047863f041e084c3998761025603944ef814081af033c06880d700ae15ec2864a7b884a29e608e8a4a933f1ccc46dc2190b951946095899e8b0f10cc21881490b0d16463dc83af01ce023c2c886ff08aa236c3c745918f721e043c7844f0f7e039c047859114f226ea0aec40f085210940ae84a70865164620787a30ef61a7c25d8345068e277432886450b2210a4212812d023a11dc23987d88b23103c15682ab0b220af42f9855b023a06322c8c4370862051c2c845878b0e0af253cca1f0c4529de1b3836914eb00a415c495592aa102a539c3b707d2101252dc47514b529c60f6829694df127c29d4a6d841e172a535c3650c6529a61b08a13054220da30dc35d0c3602b2533c08f01ca22d24a7c547070a253a532c2130c85298e10781e7040129862c4861e902b073440a40dd816a03740674493896a12bc19c8333092511161608445089227140d982fd083d297e392844f0e5d0e6605c839894bb0b043c44a5b8822274252cc4110849295e34586cf106d166626483470b3106ee0dd826104f928e60e580ed0509104e2098a3894ab09b443e4a53838e1b92245c48b0861049601a812494a303b42b04a4f806a04b40b3410182ce04040b24a4d829a05920c6ca15031a11dc2f84a4b88ee11cc21182eb0aca0d1c042835c8c23184419d4a498f4a002c0048662948f03c413f4a4584be290e0e6827c948317b42b04a3f84a61a8a51ec4ff0a0225fa0e1c1c302cd28ee0e281cd0e0d28e608e8426946f077c0f081290aba26da51ac0eb04fd158e18585629467097c4764a31874e0fe2517c02d015d28b612282510d9928ae18f8325096528a6182830306c1287e2b880aa9403093c12886c6938722b42ca85e504fd26be14d829d09b106a60de81a50352058421184ae932f06f425984b5034e108c0b0497b863e0c8c1fe493d86660eb41fb430b86b60c2c1ae45638ac618a41d948d78b56053230cc0e104ba09fa301c0e101550e661a283a707c20e622ecc293052a16fa2d8c4f707c6280222dc4f704ca1254294418d942a10b415585f080df01bc37f818d0df90a3637a8602833702544f8418d8dd2063437386f70d4a066c22d818d0dce083c2758583051a1bc437b86a501e20cd412782510dca1b140e383af135e01ea2c1c20f11e5116e12286ea8337083c0f386e90a9e15040cd86f10a9e1bac2a686f90a821c0407885b10d1a116c2c145b1811e0944362445b898a132419a825f01e21bb434686f3054a16c44cc86870cfe1a142f385d90fba214431b8281111e231c21283fd03a206fc22d89968b630a9419a825f01e21a342d88281038e093c37245b18976132427b85dd0bc2175440c85ff111e08942958529059e0b2c0d180d900761dd22c1c33504be0a941ae86190c46187c3ee88190bce1624318899905020b2c1fe81d1037e0f8c3ba419b8dd21c0427b86eb0dda1bcc16289a50df6266424884db081e19fc34188510b1610c421982bd028a17e42fa82090b6209d40cd814b020e04042c18427142a0d1430ac4770c15063637b818d0d49180e004800b0c29063604a818d0dd6180c376868d0de624f437888d70df20e1420283df12f60fac380497b812a1fe43e985df0ba21fec2e488190baa077427b825f13e209f4295852d044a038407681bf0976249424683930a1a0d7415085f0927b02540c686eb0c061fe42e785a70b92206437a86f3058a0e1c273844f0df625ec37c840b065e0d044cc870100b6249c28d853b08e224f24ccc25f137925ee04a87f90fa6177c2e787e30ba21fec0ee80f113ca246413f81d1037e09742b98017026603e246bc0950ff21f4c2ef85d10c6e03c419a89f104fe0ff4380805b12b9180e2a685410df2278c380418d8a9e084c275818d051b0e1437c418d83ba084c2a784eb04921b941c386f1012a1bb434686f3066a180c0db81b9051a092c12c826d0d8a1c041d780e707fe25ec31781fb0baa0634447460383ba084c2a784eb04921b941c386f1066a025403d86670ba604c40fd407b88f212d2037c06f00f61f0a143c27f03b317841b280ae80f71d2c36087b10c06083c0ec84e909d60a1c3b0807b0f1e157c43bc1cd01e2235a03dc76110ee1f1c1c7807a90ef0734107825f135a09f43df85e1089e0d942da8876850f1ec40ec86c1041e266414384ea91eb039c1d78335138522964e084b2850f287c143855f870a1ee2143c38711e9076636082870f8e15242a3807b8f721d840e680f1050a) (ReplayFast.packedGroup 6 0x1d1c22886e902fe073419a851f096a11e4382884507fa20bc31d4845832e139439b874501d62b1a28fc4e50e6e16342a0874d0722065c3a284ed11361d1c22886e902fe0cd44b1417f839a098413186910e721cfc28f85251572196c333865d0cbe179c42885ff02fe03cc142417f866a14344cd88450822296c239845f082605fa44dc2c50b1a15043a684e50e6e0e441308259032e1d143a086910e721cfc217849109b60a6456883df133e0dec3a184d70d56082454c81450dd2054c034889b081e0a940358991086611cc325885114b12b4626d8491066a098413186910e721cfc3e6852709e613d4452889b106d258e332863715660ff2452c0f303a222941fe47cd8d0a1a0c31b85a707fa09e425943918b1a15040cb84e50e6e13b43a687450d221ce439f83910dd2114422a874705321cf424884db081e0cd43e681d1037e226c4b186850d0618dc2c585a7086612b40a284731596264414f82a507ee1d0c1d28acf86960d9a4b1c491134214b4279899091370cd420784770546221442984248f9b1cf419a84910966196c333865d1032179c3ee89a10a5a0a0c26083df07e6267c3e6439189ca1cdc2c681cd0a82065c276874d0e8a1a4439c873f159e258c2488495091a1d1c227873d066a2b4414185e10bc617942ff85a70c6e12d41ff83fd08ee0e441f1889b13352b460cb874509ca2acc39b48658c0a01fc432499b93221dd415182ca92c707343a687450a5a266c39e8ab912c6199a4cdc3e3039a1a4439f82c5089e1d1c26d840f07ea12cc32d86670fe2179c2c380f305050fd60e6833907ea266c2c34acf839a1a1c4b1c5e712c5226e305803d0bea0afc44d4acd88ee20da565c67f0d0a1a0c42886010b4e10a416784b3022e00cc0db81689593106426c4abf877a0da254ec4f50a4d25be2c384f50c9a1a0429348ef867225ba462c08d11751cee09588968b1b1aac2728737118a071c382873b11de13ac54e84e50e6e065c3a280f1157e1cf419a88c5038e1c14152858d0c622b22477c8ef15592b261ff83af158f094c36548c5918a1aaa49dc45109d123160cb8745157e1cf419a88ef0dd2139439b80f1158e0a142f2863707fe0e9456484710a3607cc4628451127612ca564c1970e8a139439b8abf0e7a0cd407884b5158f13945448736918b23bc46286e8958b19242594ac38a7214ec1ef825907fa2b064128282957f23bc3748abd88aa234a55dc13110d92ae619a84b2956f211c0fb4ab588f212ba559c0f10d552ac61c688a691df1aac2728737032e1d1407888ef039a0a142ef87d308f21c1412782530e3a1b2c0958aab811a07f2477c4e50e6e065c3a288ef0d562aac469873c91df1aac477870509ca1cdc0e681970e8a03c4555873d089e1d1c2078a89095e1224248874d03e614ec12c89450bbe2144213812b0e752aae07881cd066a00fc25a8a038cce15c405748ef940623bc39e4a0389ca1cdc0e681970e8a113c3a3840f13a2191c32085e70cbe12bc24484910e9a07cc29d825912c71aac4a2c0f1050523be2728737039a065c3a28335096a199c2b886ab01e200fc05746498c9210c245ec42713a204ac382873b849e1c72272c6ab0a9e1394374821d10621d0c4fa84550e7a0a942288747081e065c3a2873b048a1c7412582490d961c141d7813111de231a272c54f058e0e1c1c0873d09ca1d0a39dc095048a1c72272c4e504961b2a272c1970f021d12232c2131551065e2a685cb0426065a189c38b058d065e2a6819711710ade152865083ff211c4bb41978a9a172c0ff84710e6e065c3a182b7049e094c38e86cb01321194374812b03fa1f94189446588a22aac3a343139186109c501873c856f065c3a181ff08e21c1418986470ba60adc55843138e0a0c4c152873d08aa113c374890d0e8d0c4e382842d1016049c38e821b0dd10ade355809504ab04c40fe4197842a1aac10786e90e3a04ac1e284e503fe11c43a0819704aa120423f825312c61b2c1a6808d06ce07f414f89450b9d095638e812b078a13940ff84710e6e1534382825503820adc189840b090a11942318ab302860d9c03f809d09ae07f439d85cf022a240445e4ab3853e0b5c216873d155f191c2dd898c862707fc238873701b6034c0a1829f085a20bc32342b7878a153418b83130286034c2054197832e001a0ffc54d0e822abc3a1838b078a146c267850109fe1ac41b384eb12c607fc15b82d98b2e0b62557c737154e2aa45578ab1841e1c72557caab0e8e113c228873d0dd20a943558651812a1942555caab155b08543744aab881e1aac095809503fa173c3ea87e30bc2109c23c870504a620543654aa98a9a172a553c54d11712a961c584ea95470f7c4cf49c1875e0cd407589c0954308644184a9f81e2073401f83350162164c1b285a70bc218cc25982830a4a0ff254ec3810e852a6e014829c9533073407889c912ce096424484910e9a016c54a4a9789122a562a0853a9527045c5314a918bc209ea4e0c3ff138212d2547c54109d52a362c48634951707344c64a8994f60a12543c54f058d2a161c0836a91e323c41424a83841a0802540c4ff09b1246e22a891a94ff0a0453ec4b514f7169c2f149eb84fe211c4a4499f87022022448c5470b951646048886d050a005438442c7842613aa0aec59102ba1bfc163863f842a)))) (q (q (ReplayFast.packedGroup 6 0xa860f582088093215c0ab8453109e13540ab84530091074e119806e82a7153c418404b858a0e041a5804b134e0d9a025c38105410086252815303a6012c010816a80cb11e42e688531109012e032804b094909be0f5815304de0822592c63706ad2a6e1b38a9b06d12c8e10484d706f52c862a78a048b9b04c42e64b1f90220d2c1c0845105322bfe4cf89c505e20e6c2b68a7506cd2b2e20786831596162c57f4b1d81ce0ebc4118b1b811e15aa58cc85d11852c5e17982b88b1b16342764337866e03cc1ff4b1587021ae2589c50904e214ea297c2a5066a14ba588c4fd0a7a14e40da84a305e60bf4230851b04a20f5a587c71f0d9a07ec0988b0d84a61c1a011c02302d12c2e09b813d0cc52c26078833514fd2c1e23c81311206225a1d1c3bb0745192632484ac960b20c435c4b039606135c1004b03826e04f414d431586d60da418a82b883b705ac03b81da9603054c139820882df05ac010816e95eb119c26c460d83da1832572cae515e90126104816f009224aa2bcc157088e15e41044aff828a254224cc4db04c212642944afd86ee13b257dc0eb0d451fce22a87f282e300cc0b84af98e32150438d4af78eb2071c3884af5841207b43314af3826a193a578c2c105bd2bbe3ac854f0f612bb64ab87b895d715042744ae987c614aa573c4db12a52b960a7866295c70cb4195853895c3071c353429385260a3c1af4749847209143a4825f0ebd00de0488037016120a61be882895bf0fa4283853c92fb25f40fe4a5d94ba1aec3d5816d856e1be203bc16b00ee05b229ac099011a1ae20d6c93b02ae14d2022c45109da163449d8045035a055c56ec17f0a6b135420c82090a6a107a2c6c15706ee1632022c45109da0ddc0ab8451125e163422484cd09aa106c10489af036a0114034462b8dae18aa56dc45109d92b661a5837d078a29da56bc12b03c2020c0fc4ad586ba13142124ad3892210ca568c1070e91233e04688ce8cd30d9c1b4829f00fe19a42144acd8aae17ac1574ac78852109c18682ae958b0f1442fc36906ce01fc14f885f03f92ace2d68560955b0fac1bd4a99824204cc33a855b1527021c0fb4a8d83ea2986263842894b304ac216407180e601c41fe49d7836e05ba2b6c34b0ad926ae2a3863e933b114422a829893370a7c01982de905b027c416496f896a2674167496380fe02a2483c07f1525241648381fc91c714342b0855b0cea020c0fb48cd90a222f64a181f4914b084c418489b842a24ea422c26d06ea14f2417c20510f91f7e09581fc8f9b04ac0b0473d88aa1ce61c684ec8d23125424688368c9b174c0fa4635866a22122c6c451089515e629a81b504e914be1b08a61059d041e083874a8a3f025449244e583ee252c0fe44cb8fbe2a2a20ac4db092224121fac285096a03b419d439181e223321abc33507f9065e55b8a46820f065c27287370b1a1504083835709c61d343a28215041e1ba438e86ab153e01fc04a808d0e8621e4365435789ca1cdc0cb87450722073435580f106ae1784142435789ca1cdc0cb87450b1a15043a683f50d5603c413082630e7a0e440e686910e721cfc2da86410c9a0d5c3a38491050a17742f188190b4e12cc26d849106720ccc2c384bf082a264429343f589ca1cdc2c6873d072207342a0874d032e1d14348873f0d5625142ee85df0bc2178c40c88510b6a169c1ab87470922136c4d0852d096612fc1f183f486af139439b858d039a041c27184e105820d5c4d54391955a041a1abc107041e1c7410a812b0dd10d4e41283fc863b018c2bc805485430d2c4cf836906ce0fbc01482f1057105fe1bb8448820f16340bf84df032e139439b85410e9a1d140838ab305420cd44eb42a187fa18ec31985e70bfe0a8424484910e8e0c740ab88cd0dd10c7622582bb070e1cf41658381054a1d0a150c3fd0c7618d42d385710c5e1fc425981b7039a1ba41508033015e1aaa150c16f028a055c2978746820f05fc1c383810e7a1d0c152873f0e721a440cb87450b1a15043a6817f070e1cf41c0874309ca1cdc35580f109be0c74150833507c20f8c1ab8a990dd2041c2c487e30b4e0b3c2598033036e06fc0b8850d022e0632083c4db066a03c434887390e7e178c31a839107fe158428683ad0b5a17c42798415020e10cc3f8865b0a3d041e2c9814b020e132c1a980aa8c2b0b2c21887f10bf50d5e39f87390d220a8419a83e306ae178c31a83ff075a0e443ba8991059617fc32f851f88e612b21c8c261037e0a0a1abc5890b4e0b2c25981bf0ee90a8619a83e309221254246877513220eb415083ff151a0b2a18ec33501e2074401d831d0966149415288e2863b199c32f86650ae217fc31b8357016105fe0cb84e50e6e16342a0874d0e8a1a4439c873f09da0e440bf873d089e11543a386e90922073418e83e10a3e03cc19c8a89096517d623986148a3f073426d8491081e098413189b70b0e17d43f882bd0cb62b1450388ee863b139439b858d0a82065c276817f0e7a115437481cd0e9a113c3a384db0922103c1c8826104c61d1434887390e7e147c3e6882f11de13cc239831c905f136c4b747cd832e1d1427287370b1a147c0e685410e9a098413186910e721cfc25987cd0cba149c42884f309ea2b3445e451f867222920bfc4e50e6e16342a0874d0722065c3a284ed1136) (q (ReplayFast.packedGroup 6 0x1efc0e689790dc20f1c1e583bb0f62292420c8095097a04ac15b89310f1e1d9e0a2884e8a3f0e941e283cd09b61d9c28f87ae8ecf15342738ac712f21d9c3694ac7807e073455b815b12f219b255bc4bd1652059a559c3a50f3a12ec25e87b912f21b6c1e989d78f56275604a880092f312f40468ab7102923d60e6812b0f09201617e83bd077d1e963de84d50f5e1e34160832d101227141cf839b09b20d9c1b487a1805229c23cec12b0f291e662b687ac87a303c425b84bd13e2097c5ae807f010617742f085e507a217541b28637044a28bc1fc8397000a0f8c2ce80be8f2b03c40e68785897a283c1424445865a11123abc80503f11d063d786df07a61f0a182c3f9060a0ff2394c3e107c6264452b869f07a61a5a1e8c7770d9e1dac3bd838110f10efe3d886e107a20efc524470f87a60ef41e7862a8deb15b43d846d789722b1a35bc5710bce082412c80af050600cc4eb432d8836134c160837f101227141cd8a9a83df1ef410a845510621e2c1ae87ac8027004c3d081ef09b60cb2009c0130f41190e10a84ec865712b4194cb5f0cb9004e00982150f3a07bc3218757065a12443d2854d0f32004c47e87850d6e0ca4195899f0f2a07bc394833501e21e9438781c711ea1da436b825f0de91ca619583290f4a1adc2a6899f03de1e6407887950f4a093c394819b047a1d023b4c76905051e7635b801315661e644ea897912761e72559c63f002525e600989d511fa25e43c249d5842a004a4bcc33506520cac4cf879503de124432187570f4a004c1528b1d15961b5c4cc86f5847e1d02321c1ef0f4a004c2a7821d12761e7447e86430f0a1e6419a82490e1e1bd40328728925f153427547a983a206fc2398477132107be3d287a909fa07ba46dc12111c520f6079878183a20a1237ac2450f490cb6196879c8027004c37a4525837e238a196c0130dea055c228892e85db2cec0fe406795660532009c7a10026019c3cc854d0f49019e0098067065a1d5a033c6b706520cac4cf879507e2004c03387290a4a1ea4176827701e215540cd8695847e2b42292c5410f490bde3e6841302990bd60a28b5085db1e9417682f505ee18ac03387290026153c3ab81cd02561a5207ec25f107a26f2033c5250026056c194806706561e94128854d0a2e08e407e899f00dd1496009832d8a9e1e92009c8db0f321e043ab81cd00261ca4194832b065a267c3ca883f070e1e1435b803f139203c412c89670a7e1ea42928357041e25e246dc01314da1ca23c0c6b7058e0e1c17682f505ee004c39482430c56236c3cc832906561e143c08b5a92f3275431d48db8026236c394401380261d5c16383290656267c3ca86b7070e0adc3c2401380261ea457184fd0f49004e0098b67039a12444bc870f0f4a26b45b4c23d15a125e62ac897904f92d9e0e682f505ee0bb412f8ad10f4a1adc11e823f0e1e18ac0918b428ed329ec25940138256073417a82f705da1e94009825f15a208fc315869596861ada009c12b039a1da434a827d0bbe17843e985b503ea07f448a87cd03be07842ac80130ab6125446b4b6581ce183a4a5c94b02812d8e09181fc96c3036c0554b5f90a221625aec25f04fd2d6e4cf8794911322242134b598382048c0c84b5782561cec57ec7e50fc105ae10a816a938f04ac444873a80ef08fc03b488190b21c92223c33511010dc60e3815083df0cb419587a90a8214e20a8c47902a105561c584e680ef01dc118876080ef01dc3df82370e6608ec38c81ef04ee08540a7820904e21d840e384790f8e12440a8c9c70b9901de10a841b02a2114422481ef102201dc28184ed06e2136203bc4510f6201dc1c284ec826b09bc034407795fa1d8409a8719038e11443dc80770d8203c40aa855516821ccc04a8aba82ab0544497841b02aa01a203bc7b902a2106c22884470912112403b811708f22d54160878e96ab230c320865f066a12b257ec21d083605442288afd08912cce5998896900704ac3974165807e059440180ac85c70e3c22782e296a7131c320842696a3084c13441818fe2206420a882105760602427c44f109d2d3e04a86be969b056408a413582a204d25a5c1cd0dcd2d260e686f8968f26843974b4580560a5a5a1c08d01ca21b25a0c21b12752cfe38b85470e352cf63b185470eb520d617988349677025c33a4b39812a0d6a4c3c085130d2cde0e781bd13212cd627a83e10a4e129c1fb4b338922271a598c2a510512cbe03f856c961f04bc33a4a698fba20e242ac209022a06bc13a450b935e0bec17c850a8627154c18945a58252046c2ae40f58b4a03d20c2c8cb118504d60f7841b026a06122ccc3450b3120a609388548b1b11442c64487869620a2241c48305e6121a149c29314d1124e515849292ab28b4587459989821662348c3250d2123be18f88ee864f0c9c4aa499186462642024c21100912a6e2698a9a959b0a3c5664a578daa295a596c15b00dd163610a858c80430844010439989f60e62084c1e3021112960ea84a492b3085456d4045842a01123bac0310ee919de28286768da31064368448b8f422562175c345068e15942fc82eb057a122a595c1cd02c12ca62db81f4964f04f41004171836e05c24d3c9df1291251e10a88fc89ab0d2c3d741d783ae251a1aec09505430a941ae426984d20a82252c13b128d) (ReplayFast.packedGroup 6 0xd74311861f0ba616242d381f9059e12cc08b81708d6f025425d84bd04be1fe40cb85d10f1206b63fd835c82ff055c10a858d08a209bc0d6817e8897114410a81570f261a5c3b587590f560e1c2c680f10f0e122419a844b0c76199c1ab84b3095a0f841f181bf03a211dc23988368897179c35b8b5d109d081e02586f9009606c41c386f107021bdc19a82070dd62c7412586c4840f012c078819b040e1ba21d0c1c7067b21bc4bb41b18096136c0d886fb042a0cf449787be867b136c0d887b5067a1eb404a804b0df6085425d84eb11fa1e2c1ae86230ae222b43ae854f0f7d0e7e10984ee8363012c0d883bb067a256437b86f1073712ec25e88cb06b908ae25d8b390c4615c445b41b18096256437c833d0dee025425d84bd0362087c227835d0c46174c0fc81310dca1bfc12482070dd6278c37441b18096256437c833d0dee025428e84e709da084c375855501e227c437485030362081e3788335163a08fc36241b183d60b0439484d308320dec10382050742112c11581b1083d0cf61cf84db00960d2c28e833d058a219437d8299042a267c418839b08022712432c39f0096256443283c50dfd21964ac839f009612f437c86ff07a61b143f6c08d0fd91d5e4ee85d103ed0e7e26d804b073e1d5c37d8215106215343df4757873e147426d804b067a0b140f888650eae114437f486586960d9c2a682d88eaf139c321854d0dfd0e7e28e84db00960cf4162839f0df6085458f439f89b6012c2b6834b06ce00a428e833d058a0ae417889c514e20aec14f807f115e04c41cf845108761be426c8335059618142e986ff0a061fe4374439f809615b403f851d1022139c32182130aaa1bac37c86e501e227c411e86e8867b1d5c10f839f1022190c19e86f08eaf1bec3c58739842a1cf21cfc21f1022190c39c86f0843f114422786f083a70da41b38029056229c432b848b08360e7c26c404b83e2012c44381d306a2136c28e84bd136221941be87b7043e1d0404687571175087e28e84db03a6012c4d8886506fa1edc19a803f0f8607c4443821f0ebe247c4eac8bf1441247e25e86470c8a174c30081f9059e01fc14f891e90cb074c02587c303e2221c1a884d5097a20143a083c5011a21943db4805897212f41b3880506d126c63e1835109aa1ef43c6837f0f4a0f144ea8366915f0e041a584b9097a15b41b3880580fe0a7c4304739865a1ca616089b08097087c0e9804b03e2147426d864d0e720b14394838106262bb416347298ec21d6c1a583810a9a17f61e282d906cd012e0e9851d043e136c3268739007e012c19a88af070212f4163854f02562d943bd834b074a0cd41f883510a3a12e440283bf138a116415d895f0c0a17f42ff85bb10a218cc4c6842907ee073c0de82a30e5122be25e83810ada2b3c03f829f059e22bc302404b8a3a087c0e984db0c9a1ce419a83f1097a1d84095804b07a61b34046886581ce285a025c4bd009621942b6473994ca1ce455883f10a9a2b1a326c75d0426193239cca65089e1ce41098a5c94cb1d4c3c7854f114929763a9844586960e0422249d789fe1404245464d82a61efa0e9c4db13ae2acc0e987ad056e1e2c59087be83a72acc0e987b10c9a191c45f82490e21193609584bd0c99074e55989d703a6299452e8ac787761ee2532cab313ae0adc37aca650f11074e04a84bd0dea2acc4eb84bb0ba216543fd89bb16720e94563809502b62a0456588b501b6074a565c24b0da52b1e2278387042613b2559c9d7043e136c25d84bd0eba1d6404a812b056e07e43a985d10b9e0eec3fd87e30eb626ec45f8761161a1b32540c2b70f1d29762a7897293af275c3d749ef96c22cb24ebc7c3043e1d7c5108095097a048c0fc899b8b9e1f8c45fc4b908f22742457c5d30deb04ac0fc43bb889e0e14276833d840e004c1c282c107ce113c225844908ce106c14e800905670acc19e82da843f1e7426d84b9097a0eec10f87c30f7e147c0e6812b0abe07e44f785cf0f1e24043f182c1089e24544cd84288abf01fc04a86f4843f0eec10f84db0abe22bc3ce87b50a9a12e425e812b03f2173c3ea87e30bc2109c238851b0a06291456848af80fe02543cc455f8f3a056c25e855f115e2b3c4eb87ab1692025452e812b056e07e43c485cf089e0b7c48088be93af157c3ce88af159e15344b989d693df12f40fc85b71515275e25e812b13ae1e1c04a897903f21b4c3ea85e1148a1a524ebc12b007e073455b48af870a0e041c38807900e1eaa2afc79d097612f414f855f070a0e043d588af1197188c2e989768abf0a7c25c84bd0abe02540958860900f0adc3c4455f853e1e740f884b90abe15344b982d90f0e073401f812b122a232c21442d9890e2b6401482d910d1157e3d5834b0ada01fc014800d03da106c26c850313de1d1210fc3bb0f3a09dc0ad84db0a3a07c43db87bd0abe201c3d784d5090e0d9c014821f0cae028c0f6841b02b21364281885504a6001a4eac48700520b04158865707ce122c0f6841b1501201e25e89770faa17842e7890102b609dc0f8821f148a201c427c1eb15a1201e0e687cd0fb71f6c521455f8f3a1edc25e837d07061ebc3c68095100d0eee3ce84bb097a0e941dd851f0abe1edc1e289d50f5d157e1d2879d097612f41c2838113ad147e2af87c28777136c559851f0f86))) (q (ReplayFast.packedGroup 6 0x16a41c783528b5312e43dc812b0e46219a2bec4bd003204ac0fa87d50bc2084c3ac814b009601240e6835313a60e3c3d5455f838e274a1f3c3850f1101d603a857c8297012c00c8049097612e425e821307ce1d6437589770ba2173c3fd87e30256109c238814b0ec10f9e02584e70032012425d84bd07ce1bdc04a89770b9217443ea85d50ff617841ae821f0de212b437c83eb086a0b542018409074a036c1af82ab0dfe0fac34686ed0de612dc25e84fd10fa14e412c827104e60acc56884a300d60f34111822508b21b1413d819d016a02e441b44ad897a25dc2e88595116d10d61f5837b099e20ba0a5c14b10cd0f9e02584e7095a07341f3804b09ce115c16281cd003201242af84bd12ee17442ca80950096006402484bb10020e942d48435067a1ee221ac7d50bc2173c2d381cd086a219a2d4cb61129d157e01a8039005a12f43d887930f5a13f409589c703ea11c423c85d10b9e146c38885a312021f8c1d28253047a1f3436b86d915a205242f6808d01ba158221ac471086912b600c804b0092113c1a9c1cd06a600fc1f3c12b156d0d4e25d84b9097a1e1c3c78977025613f42e885cf0ff61f8c21384710a36052e1d28b38803308541c0814b095a012c27383e708ae0b140a5834b06a212e425e82130c9a1d543a78761138e04ac1a9847708e611e456288af0ba2173c38384a5074a0f4c11e85a30fc61b345688429011a039c06880cf003202e449a86d68aaf0f3c4bf44ad84261baa255c4bd025607d43f284ac87cf0d2c02584e7089e012425e83e70dfe13f40b883d3078a1b143f686f887cf04ac02584e7089e10bc0a58049097a07d42e787e3095a0f9c2554523878a05c2256c78f0ea622fc124870a895712e410984a50ec2109c27e84710fad1296109875a87cf12f401f83e701de038c09581f5156e17440de86010eea257a1f3c03f097a04ac0fa83e70ba111262e787d50b4e17842598a0d04f90f9e2ca80ae86a712f40fb81f5011a0f420d2c0f106a609fa0a5c215029612f40d281f703ea02341e887b90dc20f1c2af43d18736094c33641a582960d4402580490b9e1f5448087e30b4e17841e8869f0f461bfc47a81cd1472290c0958a4f0f9a038454586d7034a29021e8c4fd07a203941f38471086a07340e386e504a61b1221ac4fd04fa12bc12c8a9687cf146c3eb83d313950f4627e828504fe2d240e681c704b21f5c3728adf08fe120414643b582562a2a0a5c0f1097a052c0fb81f5011a0854336839b04a623d437f439b826204ac372414b81e20d4402580490b9217442e787d50fe218dc3f185a70bc20a1413f81cd037e09641cd84e7042a12e437f84fd152a14f424483df076a12b4212842706660cd400e8121043e0abc37d85eb0bd216a415e814b08690ed623884ab0a360e861d283fa87370e3410a86ff0de213f44ad835680970854025433d8dfe12f407887b1039a0cf2025c0490a9215043b080490a82012c37f430584762b42025c0490a8e15043ce87b88093001410a8701000a012438d84bd13361ffa024c2150426012a009c0130091002600980088017004c00542d9802624aa159c013124d081e009880e80d3004c034409180261f42025c0050f8e00143b182530dc600144bc8700804300142a6879d0f75001601087c30042012c37e800509b61ef4048813507361e320d6c1ad0ba104d60ab845307060b041f384490832106c24582b30cad02460108091000a04d43af8013012a008426d87bd00961bf40ab84bb097a012442b878d054a0d7430d86230066174c4588168826b00843db8005012a12f407883a113c6040e5b487168123001401087b7012a1ca2002c02109b61ef402586fd02ae14740f884b90f5e13544d882c5000a0df41e283670896024432b81ed0836136428182d90aa2215408b8ac48123008402586fd04221d7c3d784d5000a0df41e2844b03de136c3de8157096e12f40488ad104be1fe42e487d50baa178411187c902e61c5c32b81ed083621ea048c37d078a20140988083847a1c5a002c02109aa1edc041809115a200143af8103011a1622081c0210f6e1354041809115a21adc002c0210d3a1ddc25b84bd01e2097c00289e28123004c01084db0f7a012c37e8157097a07ac2818269026a082426c875f04b2106c0788657094a1c5c0988a0f04fd020e01087b70d3a1ddc02586fd096e12f4108875f01e2148c568820704be00165ae8091011a020c2ee85df0bca17543e98637044608943f0810307a2155c00283930c4e16741da80bf07c60c12291c0210a461eba394c02100961bf4108875f01e212f43ab452380421edc28e84db1362148c04686e9847e1b7a291c02100961bf4108875f01e212f40cb81f70a462c942e846b78ebe12f450e458984961b7a225c36700520da2115c01310ad081e10889e30ebd07be03f808d10f21b7a0d8c3bd02ff0f3c245417186ce0da44348a748043136c01087bf09b600840d883810f5a012c37d84bb097a05c426f88cb03dd05c626d802103620e143da83810f5a012c37d8215097a23dc3ae80f103360e841158ad10e2a0ebc11d86dc804306c41c2817f08a208540b881b10a3a24ec1c3858d02ae15540108adc82ff05c402586fe82e306c4103821508a20e0447b84bb097a112c04a83870b1a12240bf8ad10d6e1d6c3a982a5066a) (q (ReplayFast.packedGroup 6 0x12de51f86a688930014356817f096e113c1a08541089112de0bf8341000a12f42a088d309ce0e0449f86b30d7207d43f284b68da312e425e888a889313f400284bd0d4a1aec49f86b303ea073419a84488d6f073455c44e181d61e120bfc00502fe138435f456f88a20e1432144e1800a01140ce417f800a05fc35f44b7897226d21ddc25f15a10d7e07589f082ff05fc1a0c0050d8105fe0bf8005097212f40ce83bb0d6624fc36b81f50d72173c152856e82ff00140ce817f0d8625cc35986ad0d761a9425e81cd127e07d42e787d50b4e17841a0417f800a06740bf8005097a1a9435d86c30d5a24fc0e681f50b9e1f544d285a70bc21acc1a0cab90a42290a0cec6c309b61af20bfc555000a1b0c26d86bd0d5a1aec34486af0d6a1a9427084e3097207340bf86b9033a24043f1893f122a10a4019829f054a2bc4359419d897a178c2e78a43107a07dc0fa89b7011616920bfc0050d4a073435d893f115e1e141e98afa803327fc1574005800a1adc0bf400580321f0c00c875f0d3a1ddc3cf817f000a1f141f581f1097612dc25e84fd0a86121c43e87af04b209c413982b3012a25dc568806b0b9217443ea85d50b461fec2f0822504460d743c683830682102420180db01220e941e483b904f61b7c1af848b033a037405c82ab08b220da2f4c4fd0a8614e209ac13506ba1e322d4c49d083211322cbc41b1535162646d81f482ff05fc00c87b70f5e02542f485970ebd0d4e2c487c282ff05fc36883530b510f9e046875686a700643de84bd0496092436f8717011a2c1a0f7c5cf0fc617320bfc6d106a600643e181ef003213f42a2834b04da05fc1f3853d07da0dd424583cf02e10efe1a8870f077d1c8e01d80ae87f70f9447783fa8da300643af85e980321edc07884bd0bd21c5c3ab80190f86114e04681d384a61b7a0bfc34b06fe0b04229837b0da20fb40bf81d28bd304c40e3878483df00640f786fc87cf14142f443c387860e2443a41ef87ce1adc0f746d7878a0d2c1be88048d6f006400287c50f86152c27e8a548c9b0024005800c8c73002c14b46278016002431c45e9893a218a0f7c0190f6e07bc1f380950032165e3e18925075e16220f7c01907ce1edc0f7878d007e1f0c00c824b0bd21b7a0f7c0190f5e0f9c2d4837f003207c425e81ef110e07e42e787e313a9121e2a183eb06960df41e284870896165c20243e780320f9c3e1461b87920ee424543e780321bf43af83e706a6150c0f88887097a13f430d87af012a07e42e787e30ba2165445f8a1b0e2d186e25c84bd0fae07d423887e68bef14240f584d88b5300643e144dd83da195a1f3c0190dfa00640f8875f0f6e221c3ca4353803200143e24327870a2ab20d6c3e70f21008604883268033001400c802109d60d4c0d684dd1192172c2be875a89bb06b400c802109d2114422785cb1062201c37c44ab856e1ec20d6c1ad09560d4c00c802109d613743b0857d84da2114268850504120dd429f81b30945137600287c6835b006401084eb000a07cc26e88450afa008400c8353097620c43ac81ad0c3515f62be8019004213a422a835309d61d4c1c085a88afb15f426e8021000a07cc00c884509d517a625e8b648b531e1c04a8925075e2b2a2bec02106a6006427584bd0dd620c41c387590ea60254492803f074a0ebc48c86cd01b608fc59644dd804200142558353003213ac3b18831070e1e4426e84791151137600284bb0f821ecc42c885d06b912ae00c802109d2114422785a909561bfc54087b08957006401084e90b521144255842f0976186c2e886010ff613741ae86f689bb00144af82bf0bee1372255c019004213a422783530956087a1f3c701056e1eca1a9c019004213ac1a9838107ce0e1425d84bd0f56232c2be43e7870e0f9a2bec35d0f5512b63d583cd0db1115e3dd83cd0dc50d4e2d48353095a1ec21a9c3530032008427484550b5217a42be84fd08ae186e25e897703ee07d404681310db2094c38845e9895a1e1a22bc0f10ba21f5431b85e106ae257413f435386a6006401084e90bd2115a024c3a5009117a600c802111e515f600c8021000a20c425687b2851b11fc14643538032008427584e9089e11442be85a906a612b437b45a980320084418457d800a1c043c882b707021eca1b5c57d1679067e03f80aa8043001419e819f009600841b585410a9212b43b0436b800a0cf44a387c70f22261407880950976287c311835c833f008400c80050bd215040cf85490ec1067e0028019004217a42a085a90f7e0e041a5873d0532267c29b860d0cc6003c1ef878f067a0cd43d1877b0d3e12e407883570c7618c42f385d30ae2214405580af0b9a01fc046803b15f20dac370829f047610a456881210c3206944e9819f11c517a639e833d07e22c7a2d4c38112b115f62a985490f7500860028021067b052c47287c6829715042a387b88043052c1a880210a82152419e87608043001438087c7004226120a5c0050096052c2a085490ec21e7437f414b800a1c043e38985025625e437183d3115d012e3d985410f61006610a8018809311c443340198426052c00c84bb097a012437586f712ee17443fd835d0de20e3c25686f88093084c0a5857d00920adc4c04049897612f42be809510020e944bb85cf0fc61f542f0814b0032012c02481cd13a6) (ReplayFast.packedGroup 6 0x165402383af0d9a0e9404a823f13dd01de246860a808f046c3ad81290eb21ab404a892b0ebe192c318867f028217242e885d50ff6038c37589c3018a05f439b8077008e19520bec98706c20d6c349874f0eaa116c133821511fa1d4c19a82a707fe03bc28682931096156c0be859881c71ab4071875a8353231c458404786c2231c14f875308aa011c1c382df05760b0420a875c81c70254495858f131e19fc32e86310b661a4c3a787550ca20ab415581a901c6188c30f85d30fc607e450a84c70cea109c59a860a81c70254349874f0eaa284c41c85d10b9e1f8c0c689dd01c61432094c11b0eb60d74356875912f204ac37581290e6e25242e48819128d04a609483af068708fc3664129812a1a4c3a78755100a163c318867f0686188c2e989770986077c446852907c6247c24a86eb0252164a4e1ca190d9925e608d875e86bb046c1ae875891df1d744b9875286bb23bc37586ad0ebe05042e885c90ff6206410a891f09820d724a3c4f7123d24ce46189470ea523be3ad86ad012a1d7c0a085d10c6e172440c87fb06860ebc36683ad14261654349874f131e0d7c27b823f0e6d0d761ae88b08687284c349874f0eaa0d6c260852b0a520f8c24a848d068623bc3a983ff01de0a4a48fc529134212242c6875c86bf14a44bc852a86870d6c1a184c10a5626841c383df12661d7208dc11b06be1ec248cc3af123116462c788b68b1700d4058411b86be247c08d810704be270a08dc35f0f72247c1af89c504b2098c13086c1012a15543bd869f0f4607ac08d86ff042a226c104858b0f7d046e07881cd13a621b42c885df0bc2046c3e983650b27263c471458b828a124445b89510b16164a4e2c35f13871b043abc99b0f710d7e41e87ab0d7203c448f89c3020e13dc12f8b5d0bba206429484890eae0d7c36c47578f561ae40788b5d0bba20644cc82530eae1c424e1c0f1047a08fc38886d90abe023441d488982561e723abc7ad0b1a1d5c37b483d923e20f444486ba90d70704091886b04f502fe1a28347017d22264e1823d04a61d1412f888893871c4c0e38393020e08fc36d83b382622d0a1c9c94904be1f542f087c886170c2c1c983b2936b25dc58781409113272c13f85dd0bbe20643e989770282130c4d087b5008a04ac37c483d923e20f4078819b020e08f411f80951112025440283af0d8e26c64df855e933703c404a89c293030eb419983fe92f30f8c348483d923e20f412f8107047a08fc35386a30a6a03ac1d787850d4a085447e86b311be259e4028630907b20f4129823d0d461aac1afc53506bd0f061ea83c100cd20f648f86a7107a1a8c11f86ab0eae1a9427b81c70f9226b42ee86bd12b7206429484890b1920f629a80eb075e20f4352821511fa19ec3594939900a177a49ac4550c8524ae3e98a68923f1f0c35f87b70f5e03c40cd8ad1123e0ebc3744927812a1edc45686be924b156c2ba8042923f1afc3db87af012a246640288898b1e22b2176c1e11111037e06f82ec91eb071c4d648e5869a2afa46dc555106122ee45d834b11fa267c1f782f1077a29da176c50d0ac22a6417648c98eb208fc129810715ee26b245dc99d09d922c647e87528ea311e419a8750915f23f439248a991fa1b4a444c08b111119ee0e38ac111bd05462488150888f11e40e3844712e9161e51a867b137912fe24881cd07c60a0c3b485dd066a0ce419987f11032161c25f849691170944129870285ef11e42e682f691130d1c400487589ee2b42096c12d10e901ce03983fe910f0734560835690f708e40834025804a0ae243ac2ad085121be152870a8c3b03ac30e437189220dc2432c4c3097e2222431c23d0e05215e0e689ac8aaf0ef42ab484f8bce174c415483d824621ac476482f846a1c62387c3510da21c3c1b4482b8fce16962d281e115251f9e0dd87e504fe1f9c142430d861a2b32387c70f0db120a61f08a30901f1e545ae466b8b9a1c6a30ec3af0c3a188224cc29b0cd5125e2948499092e2642403c9f115a120163e987dd10551ffe0e082848fdb18dc46f47e7839626da3f2c0df01d215822d2c5a505db0bb40fa4363877a0f3c1b186d109b20024005829c86ab0a9442887dd06aa231a30ec61d0c66237a3e8c85115191e765228795908e1f823c2c1c113b11d5e09187e1108e28ca09ec137027a195a18ac201027a0c52394c20f122d1b5e106815703ce106c09b88548da313fc564457d813e21e2290c0f1000a1b9c5a589c90a42259a270c0a1135d12f6098871280cf00240058660809300bc0334005800a012435f447b8a0a24e21a0c47b00a60652024c049068212f2204c40905ab0b5414c44bd800a12f4109819d0afa0b1a25ec0050d82001410982c710621ae41c386b3054a0e1435d893b0d4a20a412486a6886b136c3df43418092153c1a0417f89fa2a52024c0050d7e05fc21a821509c220c400284bd0d721b5c22a86b3054a1b0402486d103ee04c429a84b68daf001457586c089c315041a0444991fa1aca024c4bb097217442e787fb0fc60d640248424886b05fc224834109c20e141f58547000a12f427e8aa7151e21f435286ad086a096414c82d50812073449f80db03ea211c13d44e186820e141f58547154e2a3c2f4843f0869112600284490d5a0d0400284bd0d4a1aec35e893f138e00140e6847909c2))))) (q (q (q (ReplayFast.packedGroup 6 0x24042d6818d0f9a293c27a8345029a19d433841e98d821bfc09e804d0e6607a414942958bc6169c2f085b50bbe21440e68127031e11e424489f88527073410789a30f1e00fc148c2910bc209f2148c3650b6a273a0f4c733039a096412f810703d2083c10489a3028a08dc3c7899502c909be2f3826e83ff290c2ef87d303b304ac0a04185830a2a2a09ec13d0dfe1a7c3bd87a30f7e083c39986c1092207340ec827d0ab207fa0ecc0950922073413a89b70522173c2d384af09660c1c0ec4291929625da13ac0ed147200e438441d9809a0fc40e68491012a0984131812b03fa1f4c0ec426f8ba628e44bb8a37028107662d9865d131a059c25980390c2104f609e86fe835703b401d8912827b1efc36081cd135a041c0d58733012a07344d6810703d604f20d5c0d300a503d60e681bb14860a1413180f4827b04ac0fe85c90faa1fc42f087db12a502960f38209027a08e41288275014a06ac00fc01f02d1072e0c784790651063e0e38ab4823b0a4414a843081a7049c23c8b3280e704f437e4053847220ba026c04d0a3a09dc1a880470e5a1ee402986f910f61eda029c04d04ee147435d8351008e1cb402980730e26056c3dc82510db603ec047842a810b03b42864073849e1ee2029c2770a3a01341a880470e5a097c3a282390f71013628e827706a2011c029873100a6147413b8351008e1aa4399807307e6014c28e827706a2011c39986a9009a01cc0ad80f10e4e1c843478b4b128a17842f182a706ca169c2c5811d140e26cc2b28085114501ce354825f088e1c72029c07300a6034c0c787c28353093c38b418f84a2188c36f40d38d7e014e107804d022e01cc02980d314c601fc4df8a4681a71b0435282510d4628d407583af118e1792029c18f01a6014a04dc09b0dc1034e039804d022e09dc1a88a6300fe291c0e584bf074a2cb406980fa80a71abc3608689031e041c27b8073009a045c531824f04a206a403f86a70d4617742ef80eb075e20641cc859f01a2013c029835e831f01cc11c88cb0d8103be2aa87f480e7097c568804d00e608e43e1407384be041c10781e9022e080403f8239046a08dc360871913961b841d788ad0b1e0d942cf85e101a2063c142404d8a3a09dc1a8804701de0a4c399820f0a3a09dc1a880ef00e61bfc14986c1009a041c27b825f148e17742f0881906ca20e43c781d9075a14a4244852b01e21dec34f858d0f7e1c8c24b41d984be13dc52385dd103214a424480f10bca18dc295877b0d3e0ffc19b8331092e16343df404d8a3a09dc1a880ef008e1ccc36082370dc2188c1d7851d04ee0d4407780730dfe011c39986c101e20964137860d046e03ec370808f115a163c1b2859f0bc218cc068828507fe01340db832f00d219cc33140738a3a09dc1a880ef0d820a4c023873311d6041c03986e106aa20e43c7803f03b2093438c41d981e2076447648eb8a3a09dc1a8804701de0a4c39986c106aa232e31182370dc10d5612f874b046e1b841d780f10a3a09dc41c878f007e02bc1aa858e918f23f431b88df0d6520e61c389168b17024c2c5429381de1f0a04dc09b0cc503be07782931072231c46580c501f6046c475887b849e011438987b5038e26b443d48eb811e25ac215c2390e8a13dc07286f9038209ec2ef859f0bba206434c876f00de14a41d2842b01ba034405c804f00a61a42465c8390526094436d48c790721eda458c0e50ae20b822b1c56311a920e614980ef04a208e407d8839020e22c4039c3af011e097c03948b181e208e4083825f04fe17841b28a0104a222c402288f50db922c6107823904a21b1403780af0a2e00fc4b284ea90730a4c41c80ee9143079c421c13d040120e612886df0e92188e1d7808f00e703c4039461f866a2c72039ca3500e612fe2f2863701e212fa0e5c0f1131e072c45040738bc217941b2863700e602c22c9c1d1067223aa25fc3ff105217742ef85e110321f741b28a2f06c22354514828f06bd1126008831c88570a1442180ce86130a54147842a852703bc023872d06120a4c1f9825f020e111e11f823d0d921c0c04789b087e71b9c07884470d920fcc412827e888f1b9c11f888b020e13dc0e3855f135a17744ad872e87e70ebc07888df06bb0854457430981de011c39680f102b60a4c5a5828510ee17742f0881906ca0d7411f83090d910d76392810709ee097c4de83870a522d1c2958a5f09120b044a683df12d10a9e023872d02b62d2c07887270e421a3c4a289c90bba177c2f2872510321f7431b882907fe0fe41978333067212fc1af872f14be13041c382c112520d62149c0470e6106a6127827d03821a9a077c0470d521afc08d80ee82fb0ebc094c2510d45046e12f887a81df011c35f86bb0d5203bc352821b049e1a9c223844881df1a243578251049e08e407786a30d4e041c2ee85df0bca03ac1cc847909ee20642e086370f96262c1af40ef849e2b8413e404782361d84023812902361d6c4bc817d0e6e099c09581dd09ee1ab43ac81a901de1f4c4bb40ef874e0eb404a86930e9e163c33f80ab01de0fcc348852683531bac10a81dd012a232c0d4417d8eb61ab43ac8095047e1b3407383af100a2502071c48112fd011e08d875b0eb21ab402383af0d9a1d7c0a085cf0fc6038c375893308f22c32071c11b0d5a1d643ad81410ba2) (q (ReplayFast.packedGroup 6 0x3ac19a824f0d4e11e453f4083809a1aec0e683810afa1a8c07580fd04721aaa026c38b075900c6018802f086d000e026800500020304041819d15a21a743cf8949033613dc1c981dd0b92039407085d51032223c112845b0a5214ac1cb8085091a000a026c0c1009a0674398800109b61cbc066856f042a055c1ae84510b1a1cb419a848901e21da40db81c702d605bc5798702819b0134398800109b61cbc25c868f0e4e1c84060819d16961b9c066872d01e214844a28a5f0e4a177c2f085e30bca0e1c16087dd10a20d942da85a70c6e0402066c04d0dce1cc400084db01de067455382a714bd03061dd8083810603bc02680c1000a08fc36440c1810603bc00086e8810705940ce808f009a03bc1a88307000a20f400082db0bba177c40c87d30fba07dc26184c90106268409a87bc810701340b28307033a0b6c2ef87d30b3e0014000879f0eee1a7407782210106098c045808f01ca26d42cd89b7009e033406883ab01810c1e398800109b60c1a16dc165009a0b6c00284db0e620c1e022872e85b706740728285000203bc0e3808282cb0674026808f01ca03bc11e80a50bbe1f740b280010976001426d89bb0dce1cb44398a5f154d059639886fd0f0a1c5a052c0e5102a294c142404d833a0594077804d0dfa083412886df01ca0b7c1278717038e14741a882770506177440c82db02ae029445042db8f7a26f416d42df84be0b6e11c8ad082cb0134077819d0002083c25d84db02362aa4128820f139605944d280450de21be4362833513760ebc41141659396083c37d87b50dba093c47e83af0e2a19ec3c541018b1626044148a070be216ac080842514f210a2080c29f05be0b6c019832f132e0402026c0ef04a201340ce80ef02ca0c1c36f88dd0bbe214445f81a8860f05943a480ee809b0594077804d03d3094436f404d82ca10d425f81e915a213dc026819d039a03bc46e83070bba17843c688190b6a0b041c1852b0a520f7c244837b09a611340a28161024e06a20c2c127030912fe0b281cd0f7a07a44d68ad0888f036c596443584be07a456842938012002c4d741e9847203ba0b2c19d039a03bc000820f0976136c11c8ad104be07a455489a502ca1e244a285df0fba26ec4dc416581de08e4568825f02c907a60e68aa90f6a25142ef8851117e093c38a40ef897e03bc002873281df1f0c28e827701de10d42c986fe81df083c21a80ef15a2097c4d2878f02cb0674107803f03d103be11b851d033a10d40b286e104ee057414980ee82cb08dc0ce8435041e26940f382590412051437081cd011e05943c74435886a12fa0cec4470a3a067435f8611088e001435486bf041e14743608aa90d7615dc2d685648c23011435245ad839a26a22c9c56f0aaa2d022bbc6bf02361aa22b2c19d0d7e26943594041847e0102069c1c501a503ce0798592863300b418c42eb89760baa2b1c00513b50fd64e983f48ab307b442a4449870222ea18cc06d0891009618c802489eb130c0fb44c18472218a045c08b03c207da25fc0010f850b8607282e0827b077c09e449781da074414144638982158a223c0010d7d03a62a686bd01d21aca215c54d0c7d0ffe392872f01d30e3c453400181d201342a6863f000103d623182c281d303a41ff81070002013436087331292172440c899901e90ffe0748001009a1b0439980f5000201341b8871907e2147c321815d06bf08ec370408581c2021209ec67511c609bc3c040df8bce174c13e827f03a206fc06f40e98d82000402680e90002013409e80f486630e3c49a413d820e12444cc86870d06179c2d38a0b031e1c6412686e081d303a407ac56f0f7d03a611a821b11fa1e3c24881cb0e310006000804d027a03a419886e701ea1f542f083510732041c0cd8a0b01b60d7c3624399847e08f436286e50736071c5a140f592920504083823d073503a6352800181d2000444481068003013409e80e90002153407a838f114e08fc0f881cd0732200c5a186dc873308fc1cc81cd02562d0c0204399839a034a074c13d009a03d41c782c50732041c026854d071e0b141d68328800304f4026854d01ea0e3c45382c50002041c2a6838f114e0ffa000c23f073210ac0008041847a1b1a000c12b013207f43ea85e10b9e169c3f18901039a24543e6886d145606ec01680e90fca15dc2d68041000204b4207814c8857070421580d30db910ae091809903fa173c3ea89010fc6169c2f082f78382048c0b0802f145606ec3f385ad05ed0ffe42b86bc87e7215c38a43d1871e0eb6107892e8653215c19443998a9a08e411e8b4b0e06034c194ca5f09cd03d61cc813d065203d409581410faa17840e68a451686041c11f86d2873303d409e835506510d7e1e6806e86ab132c43983d0866f215c36e432986521c94198c04d052204f2194c0f5027a0a9c026430794ce227c50542a785222d2c01f835110e61b241e6823f00de036c478812711150a462a68a6c83d3073414840f5827a07a434486af0d6a1acc49f879d020e03d4323884f04eb08fc35140f592ea08f4353403d839a179c2dd884f01ea00f448a41e9809a04f42a68a6d0d5104f637f86c103d204f40ff426f81c2294209ec1e90d821bfc137813c82030404526426f8f461dec34f842f0256098c1308095039a050413782750b92173c32389b70a1a) (ReplayFast.packedGroup 6 0x1d2412782510e2e1b7c51a85e106ca05bc09a86fc82df03c4146413789ee02d41f1888d044904d6106819f114104ce01f83048237011c01282510dbe1d2408d83c506960df40b58367053e011c01282510dbe08e45688749007a23742ee8819049e1c5c28e8277137a03343de86d70df9046e01e88dd0bc20d9402382e10f5d03f60e380fc80ef097c03b411384be00f40238025029e1b7c129871700ef04c43ca87c8808f009428e804700ee10ac15c40df866a069203bc047004a09bc023811b007a147413b816f076601dc56884f700061a5c3b587ab01e2037c3d68b4108a2086c0f3858d040e110c2bc40df866a12444d086850d0618dc2d383570c6a1ea4259407784ee08d400187ab0e222bdc23c8b08808f00f4012811b026e09d428e8277026a1b9c002804707021bc437c80f10dda1a34379833500ee1b1443c823f00fe201a03bc00501e2023408980df034a065c099863b0d0e0f8426186750f9601dc2944135826e00f4012811b04ea000c37b83810afa1b1437886f901e20cd446e81a50bc217941ef85ff0c6e202446f82bb074a04d416542758a9a0e1414886e7000a000418386f684c31cac002839282df0a440124137807a046c012813704c22b4413a82a302de1c943c4812b06b905be1c081cd007e05bc43c807f153e0e0c39642758a3a0a8c1c0857d04ea1e2436985870f160e041a5820f03ce04042dc8831087613642878acf053e093c066870a84eb0e042be89cb04e9098611c82a3047e09840b7c9cb039a0a0c2f28637054e05bc1ab82bb15450a9e16d872c85470ecc01f8003039a1a5c3b587ab128a03c419a89710bc623a444387690546108c2d383e307c222543484137804a00f42a68385026e2b4414882a7060f0d2c2fe42a787e20dbc1d98355054d04de554854d0a3a083c18381368767000c3c343ab824624121c9c51d008e1caa1c1c12b13d227ea1b7c72b029e04ac2568447101d0d76078880e809b0e2c4f8880f00fe01341cd43058382239c37742618e4a1b4c09581128237009401e825f15a2140c28e8261023609bc1c0834b05ee0ae610a8448850f071c1d9426f8a3a09dc07480050856011a130c11b04c21bc4392812b047e073415c42618236098409b823f050e09bc281838106960bdc16d8304860f140c1c0834b05ee139c0f58101102e10ec14c4305847a1b9216dc1cd05b50bde2a6852285b700fc4e5812b11e109be11f834b070209ba164c9df03f909be09881c716861b1434586cf0daa00fc0698a8b03d6066c36e85b30e1e09bc3e9807f09c90a1e14384c0826f03a40028001047e1bdc36c812b026d0ae65a186d2851b00fc0cd42878dce00fc0cd823f01ca1b2213ac03f050d067600187ae804b00943e1419b824e06720a7c0e5011a27c209ec005008d04de00181cd102a1e1c3f7898c804b03040a786ff004a147413b819a804b053c37f8025018200f413a8133024204dc56884f704be0e2c34f877b0f46256414687bf0d0e179c2e989ad092e18642924137804a03040a786ff04ea04c438c803d026e1a7c3bd87a304761b84072808d01be09fc34385df051a1f4c27a413784ea04c438c81330d3e1dec3d1803d04b2098c13081370dc201140f58215011a1efc104814515ce194c2f385d3027a07da13ac03d04ea2b4412f84f70fc2172440c828d871625644d087be84eb0e2c0f5821512b21efc1b8871904761b84046811303fa09642e482090fe20514573414f804a1e3c01e80c1007e053c3dc80f1036f04ac0e688f0829f04ac01e838b069607345458b430b661b843e98851078e19a209bc25f060904d614f8ace822f0234482411381ca02344be4025818200f439983810696147413b81e7041e04d42dc8831105a1b8407281170dfe0c544ac899d01421efc4cf866309220f7c20081370c1a053c5678259004a0ae429683170d0e1a0c2f385a70502063c0db871900a6044c0cc41178f1e00fc08b419d838223c208bc0e5102a07342f088f106ca045c4b18a628337085446d416f839a257c470894482d70d9c225829682cb039436241138226156209ac3810e5104061c0834b15fd03be22580a281d3000c39540c180061ec201ec03d0d7d019e1a58170809b0f142a688e502861ac4434828d0fad00f602686a9000a000435c803d0d4a03bc360851d042a24bc224403d8d5203bc360815b000a000435c893f01821e7435581eb007a0f3c1de806706961b4201ec15b127e1e7435581cd007a1aec00280010d721ad4357868904ea03ac427828510da191c2ef807f0fa60dbc0fa829f14c10326333865d0ba62332060c6bd02b624fc1b8879d0d4e08f4355403d800a000435c854d078a0fc40ad86b50d5e1a2449f80c90d7a03a4558803d0f3a191c33386ab0a0608fc11e81710d461a9c26980c105ee16dc41540c982b624fc35a86af0d12103c42f84cf0a3611c439d8b570c8e1aac2f385d30b8e08fc11e81fd0d461a9c2d281c1131606544db80c904f503be354800500022c52026c04d041e1afa066c12708f223b43fb842c8183178c2d385e10b6a07340938083031e05843598489028a264a041c479024e177c2f085e310a216d42d3842d02ce0b2425a404d8106000c28e86b90d7e1a94360804d0891020e00186b90d7e1b0408d804d0d76020c35e81cd070215f44d286a30d66))) (q (ReplayFast.packedGroup 6 0x1f1c0298735012a01dc2c887d3100a25241d7874d047e1b8a04dc23f04a61d3438d81c713c901de00180470f8e016c0298735010a1eec2e582150e0201dc28d809b0e36048c0a084cb0b9e1e443f189730b9a1f0204dc4710006011c38087c706a208f43a681ad16ae25cc3e04077808e000c3e383a508ae000c02380530e6a025403b4085808e000c3e24077900a163c17040538006011c3e3805b04b2079c3e2883f0fea083c1b9820909b210f408780f5008e000c3e3805b00a61f1441f83870f221eec078851b04a20e9437188b10c76237a029c047000629b43e2404781360964029804702322b4412d825d029e09e407880ed01ca25242e785c50ba21fec2ca85c90baa05fc001805b0a8214f443f83ed0d321e5c4e5808504a6212c03b81310f2e077404a81350c9a118428d80ad074a0bb440083610b32005c0bc867c826b04d4056414f808e04640a74197879205962408866829f05945684135818a0c041ea83191106219a08cc00304b2011c04a805300b6026c08c85410a7a0f7c09a814f00820ebc402863107f1053e02982590006016c08c8047012a071c55d413580060964029805b10fe08f403b8053008e04c40a085d10b2a08fc17086da823321fc11f89ca8137000c029805b04b221fc0ce8119008e014c04a809b0b1e1f4c4028949075e1ba4568409b8136011a08cc2590006014c02d887f0f6d014e0a785070a0a292426787c304b2000c08c87b9067a22e409a815d07961b8201dc3570076014a0a7c259029e04660788047012a05943a5811901361b842c783af1009059604a89a6823303c404d83650bc2157c11d87188137025405540538cf20f92023c053008e1cc412c800300a6016c43f80470e5a15040bf853d09120f7c04d86c9103a22c431d409b81362d2c4e985e30b4e063c445409b842a24ec457872f0396222a023c2590006016c43f809b02ca1edc4e985e106ca011a084c12702c1011e128804681d304640a3810881371504074405380a6088439987c303ce09641a8827701fa083c3dc8209028a026c37f8197039a09344e987190bc216d40938b2a8137083c47e860d16161e3c5318335163a026a0cbc0fb07b201ba02cc0590331053e3dc804d0f85014e0a780530e3a1cc412c873310fe1cb42a0853d07be08fc26086c90abe209440e405395a2065c11c8052833b03c43db40538f7203c402982370abe144c3704197829e0964026887d0a861f0a0b7c3af019d053e27e85090e9504d62a383eb070a22e4193853f080610fc16a41138a8e226a06ac0d50155040e3bb869d0f3e122c180883681fb083c44840e98a7a0dd441f40778e262cfc43e404d8a8e21f201ec1e302f2223a012c04d004a1b7c01e873101fa013411f825315a201dc38b403d809a03f40f48025809a00f40728103004a1cc404689f115a203f402681350079009607e804d035201343db851d022603341a88025058a00f42af85e30b4e03a43d24103809a03f401e80e5029e1cc4046828713e2040a0a7c0fd009a053c0b2c1c70351053e01e80e5009a053c14185dd1032079c01280fd019a05941c483c506a208e456889990f7a165c26a84d882cb0e241e284cf1132275a0a7c2df01f9046e047883b04fd044e066837f004903f602687c2819b01340ce40c188960d9c052c2b10c7101360128387126a009405280cd04ee01341c3800304c2030401e851d01fa2b4412f84f7148e17742ef88190fa6266408980050a560f7c40482c113f61bea089c2c50e5e297c22240fd869600f4012851d047a08fc0f58817065a053c260872f0abe29ec074c491031d030606080cd814a08e4568825f04ee013401e825101f6272c1278025070e16e441f844f0a2e01bc567829f01d203341f940e98dca03f437d40c1814a013401e86f90e5a04ac5a4879d16862b4411f86da814b009405284550a3a013413b855511a5029628e804d04ee1554012803d01822ac405286ff0f7e073409580d310ae2d0c38c835f15a10296026802501820e3428e82770aaa20fc399404d81d210ac0898025071e03a42a688a7007a02940b78ad10236094c0cb81650099065e0e6812b16860cda08dc11b00ee1c520b7c23d047e053e1cc839b039a2d0c02083710db9044e012838f01d2153445380a5000a000401e82770f5a23241b886d90e22053c5b440e9804a0cc4012803d014a0b143d1877b0d3e1bfc09581cd0f3a2d0c56886e104761c6423c80d30f7e113c14a8a43147206ec131850d0ace185c07486470cce296425a830307e903a609585d30b762b5c0fa812503be156a052c0e9004a044c2a68ab102de1cbc1c7849108560094162803d0dce0ca4568823d047e1304364818f14f602920b7c02507a2044a08dc85714a626b2089c0e90e6605bc0898ad1007a00941c78719049a1b8450585dd1032266408d87be82df044c568825f004a0e3c13b818b04ae027c485829f1236071c13e85df10a21bfc23c81270859044e11b81130dc1046e22785b8822700f40728053004a0cc401281c7050a178c2d385df10a21bfc23c8127033612d40c7842d00660cbc248829f05c61efa074c025071e03a41d680c0808f0b8436f4025808e046c398802502262b42012c04702361cc401e8025047e1b7c09ac08d01ca08f438b81310591046e01e80470f1a046c3db80f1004a) (q (ReplayFast.packedGroup 6 0xec3c6837f01dd00ee0ee80f10ff224442e8863711be0ea401d40538f86093c003404780061ebc00387c3049e094c39886df047a023456880470f6e278400386fd0f86000c3d7825909fa14f429d834b07da014c23f846b093e119c03484d903aa137409d805880a706c40b2848a808f13f411e8253032e1f5c23f848b07d2030c17f400780a601dc2a086ff000e014c03b8047008a085439e82990a8e15041c0834b133e14c429b860d01221b8438c8057010902460f384e106290216143872c80af071c2af85e30b4e11e402b407780a6011c0038831042a083c36286e5050e1b9a023c00700061b6438880530dee00dc2a08047050e1caa029c0070dbe039438b87c300a6150c3db855f0bc2178c1b285a70a861edc00187af0e2e145c03b837f0ea21e3203bc34b033e0da2029c0070f86000c3d786df01ca1c5c0298731090e02343db883b0abd014e38b80070dfa000c3d787c304ee014c3db81e7041a1b7c03b807f108501de2af85e106ca2582029c1e70dfa083458084fd07d61f5c029884d0bd1013619a89371585011e0018abd0f0e086c2e580850f5500861c087aa800f000c010807709fa150411f825115a2013437b86e50dce0f4c0ee851b08e2001c1cd81f50b9e1f542e287e30bc2071c2e6855f03221bec37c817315620e2c02382f7013a134c26b8b4d053501362a0823f15a2000c10a804d10621c42026caeb08aa150449d84fd000602441e980110a3611c40e380ad0abe01342ef85e310a2169c25a83350b9a1e2a056c72d01161ed2048c72b0f5a022e0988afd0b9901de38c86ff08f2008401b82150e7a01dc2af85e30b4e071c02b40858abe29ec3a84077804200dc10a80110f7101c658183810629015e1ee878e809b1c9419a81c714fa157a01bc0030f61008638b87c304a21cc401087b7026208fc56887e10faa17842af40218262000c3d783d309fa1e7c34e80c50a3a150c3eb823f08e22b443f085d10b9e1f542ca85c50fc6169c2f081c7112e06540c887bd02f605d401b80db01c203b42b38659093601343c68389078629cc010848b04e611ea026c42d09620c0c154831c806f000c3d7879f0d3a031413d825904ba14ec56f847b0942122c048806906020f0c035831d006e1e32023c15502860a7c40540438262225a008c5471549000e0268003008e01c43dd80f104fe177c3e980110e02010c0ec87348087013400180710f76004438088770f2203c4023827f0bbe21443e287c7041e1c044d287c10ee222ca008c003009a01c43dd80f1008e09fc2f0836502b61f1c00886e304a222dc39a401181e2011c13f85e50c6e26042f083650bbe1f742cf85dd000601343bf87a7011e0ebc0b780d1103a02c430180f311be23541cb8011008615cc2ba857b0be2015c208847502ee123c22f4071809a000c02380710e6a01dc0ff870080ef013400187c507e2085419e85ca80e3013400187c507e20cf4536405b904e09fa029c6fd03ce055c029861b10ce093c47d82b316020fac2f4807303b6121421c833f09b20dcc2014053893a1b442d483790a71013602680e5008e046a026c04700ee021402685410a86266c3db404d810a0254001807700b6011c02680530d9e1a2c36d89cb148e02b42ef85e10bca09c43e983650c6e14f4045814101620f7c020812f023e01c41ab886b1249014e026808500ee011c11f8053020e25243ea85e1148e02fc1298712817f011c4a487d50bc2291c34c87970ede17443fd85c90baa02540e3827b01c203b405f409b82da1e22029c053129217442ca892680a71d1407880ac809b01dc02986df01360f241dc862b010a000c03b805b008e21fc1f58aa904e217a410a86cb093a1b144a4804d039a1f5406d8a908137000c02d887f07d60e144a782b300f2100a029c085012a000c03b805b079a08fc129886715a225240ee85c90ba21f542ea87fb0bc2026c02940bf83ba03d4111822502ea16142ce8629017e0c2c40040538006016c0238717038e09ec06d87770f3e0f341f8887f07d60acc2f4840708c20cfc24580f51036014a04dc3cd10fe026c4a740f589f213ec23140af8262230a056c04713d62b42042c077015a02142a08730810b02b4042872d008e03c413f87310bc6169c2ef88510d9201dc44587510e4a2af446986e70ee2297a042c0ad0d9201dc398888b038e0f34023808504f6036c4a7408591160f3443384710bbe214405786e7010a1dc41ff40af82260cc4440872e815b01dc05680af0dbe150402386db13961b7c13b80fb00ee0d443fa827f0bc617942d386370472280407a86c500de21dc1d286d307f2113c1ef8b1081eb1b6c10d8751115102be128807680eb01d402a40ad80ee094407e86de80ef011c03b87330eae1ccc3e189ab0dfe011c0ff404d8a8e0e1445c83eb0812151c2e58327099e0814026409b81ee0aca03bc0470f861b84107824d0e3201dc0e080fd0f7203c413d85e106ca02bc01f878f134a011c0e080f104f6177c42887710f7d021623c818480ef1b843e1820f049a1c6437f80770f72157c2f185a711fa1d443c7407781fa1f0a029c34f0745011e023800300ee1f140018053067a03c402387c70e6a025404d89190dc501de029804700061f1c13b8085067a153428b820f0f8e08e41a882510dc603ec03788fd0c3e1e42029c0470006) (ReplayFast.packedGroup 6 0x77448840d784ca041c3dd82530db61aec046818b03ba1a643cb838d03de21c422a86f9138e04ac0fb847108ee17442e787d510ce168c48085e1074a09243ad89cb16922cac068827b02ce293c0a4806d01ad01de3dd87b9067a099408386bb0e2609bc3ad800700ee022c0f74077824607043c4898d00ee16cc36d87d307a62cbc0fe426f86a2008601082c684cb08cc3dd823d0e2608fc36d86bb0eb6001c03bc08d02462d8c2e789010fc62a2c3c485cd03dd00a6330800d85de0be417d848b00061db4331829b052e00943128029001a0f4c0518a8480530094312866309fa01da006c4fd05de0be417d800d03ce0a4a006c2ef05f20bec32786570052195400180110eda09940b78499071a0e2c05185db001a094c01f80f107561822014c54109fa00a2132c2fb00fe02341df849884c710bc4264015914e0052130c8fb0029097e47c801484b72b6c00a423b86c6005211bc6d1002908a623d8014844316a400a421f843e0052105c9590029081e44d80148027004c00a41ff96820052022c045002907ee4d2801483df2ac400a41ed927600520f5c973002907a633b801483c7248400a415982b200520edc2c100290766220801483ab127400a41d3883600520abc157002907462288014839f113c00a41cb885e128a0dfc44d0029042e217810a837b106400a41ad885e0a620d2c1ef0ff9048642881208347048c55540158f7a1efc35e80150f6a06940d1875d000600943d684870f81068e00a84650f69067e27e826d0a8a14f200ac0150d7904863fe813108f2250a014c845058d0056014875d0f7a005401287c10a821efa014c015037a1efa00ac7bf0f7a00541098028802b00540d2872f0eba000c3d683d30dba00940d181cd033e2d0a014c029035a1b7407381a50e5e023400a83a5100a1ef431888df024106b63df801507a61eb4001824b0eb90486479878a80531eb441887bc802b1efc3de80290f32069439786bd012a1ef4001875d04661d1c4a485d10ff6284c2e787e30c0206b41c3878b066a069439780950f361dcc34d82a501f22b5416780150242292a0d6c7bd0d7a06b43d68003150e1d720d6c7bd005215b20cfc1a51006067a053c1cd021100a60d280290f5a1af405380030eba092c3df419d83da1362014c7bd0702069439780290e8e077403f819d0eba07dc2e485d10b9e175440c85950c021f8c0d681bb8a920b1a0d6c6bd034a1cbc0ee83f1000a1f0427b80ef0b6206b437d821d08921efa0d6c0bf053e0694397898f0eea257c3c582b114b21efc238854f035a146a0cec07f004a1f040d2872f0d7a28440ce40298f7e1af4014871500fe069439782330eba03c43c281a28053069411d80a3005206ea0dec54f0f7906ee05f87bc822f00fc08b4125838a04920d7cb19163506b628084ff0c4d06ae1d78580834b1ef40d587ad034a09143df413784ce04da0d5c20f0f7e09143ae80250f82150441841a98a9214f20d2c75d00061af20d1c02500221f020cfc7c1033b004435e419988f206644e8864702461ab42e981350ec106663af8761081e1d7420681c50d5a048c0cc85cf1202263405887670ea5066626386ad024607e403f80f5012a15b43ac4197800a077427b85be830f048c0e281fb1092065205ac4f7044a223c05a80b70fd506162828af50a75029615a80a482ef141453740e381c61c1a0b7c00b00120a5c14d836682db11f40ca830f0859059600180110f661f1401d870082ab053415785ef0b5d053e01f83828277147409d41438246058209ec54d0a82047a09dc381070a047a071c47f01c504d60fa81fd03ba02341a18736825f0854375411f827a1d8a08dc1cf037a20da08cc5ed0c250136078804c81b3099c11280d90a55044e0ee87fc821303ac14240fd8e0e28ec4f340fb804a1ecc00186c281eb0254046875907a61b32079c229035e061a077c2650446068c29440c3874a030a06fcb5303f5030e14f80bf87022b3a058c1c5021102b63f8881915ce10544d08821028a0aec12c83df1645024601287170a9e1c1a042c1270dd5016604f80590ada09443e140598696016203bc1e7135d01661e9809f018a079c1df850509b2107414e87c314c600ac542405383ce0834593404783ce082c10440118022001c007824f0dce08f456881dd04a61b1407283e68023003c00380470a82004401dc215106100462a0851d00061e4c34b82530db20394008823d15a2093c3958535070a1eac55e87f913ca1e1c3ea81bf0076178430c4011842a2a3a007c6ff00b2021456881dd008e00dc10a873d002220c4408899d133e0f7c29b860d0f461dec34f87b90f1e198c07880df00ee003c1ab825b04ba014c31d4085808e00dc003821504e218340f588f900220e041a585f715360b0c11d883480ef07440d54059808e00dc10a873d07020d2c4188811133a267c29885370c1a0244399405790220f7c4ce899e80a7174c2c44047800e011c3e180530e62114c398823d15a2150c3db89e10e62000c3d7823d15a2150c3db80f10eee1e7c34e851d04b609740e98057074a06c422c89e50ff207442e885670b4618dc31680cf01720fea02bc54300061edc39887af047a2b440e9825d04b60d2c3cf869d0a3a015c1b4837f00761e3202bc7b7047a2b440e9825d04b6147406280030f5e0d2c398879f0d3a)))) (q (q (ReplayFast.packedGroup 6 0x4159853c80871f1c19e82c5130a01ec38081e50e6a0b3406180430e36094c37180eb008a06b440486c307be233c53583568087079439a875108f2197442880430415030e26f84e3015501ee4c2807b01f61cd416a871b041a0cd4361803f05c2181431d82cf0186237a170c5710b7623044838a8a85b700fc50142d58ea2049c33385bb115501ee4c2807b0d850a263e987d080f704ac0e68b4300f60a22166c0fb1309019e0b58066855308440ab826885030874274420d8d86039412686e283cb07943e7826e83cb1f1c127871b041a1b0c0f280030f66028400687c50e7a18343c8883104b2071c23c8b09067907963e382450ec5007616c892d00d1006e00e801b03f9019e13c8066833309e428d41198b4e1f8c2168119096904ce102806c81ef03dc034408381061d6412287b081db13a447989cc81c3221440f89bc817b11540e780d30ded020e3d886b9004a1ecc3d7819d0dee02f4388812705aa1d0c0e384790d2e1dac04181e50f0e2a2c2d985c110a206440ca816d085a05d41548199026603b407280e105b5066605e87110f5e0b543a180250f661ae40ce86f70ed61a5c04181e504b205fc0f387f5041e27340cc41e583b220fa041c127038e11e407889d3033617742ef85e3010600e401a85d50b8221442d3819102da10b40c7817902f605d456682af091207942f5817f059a018c12c84fb0176089212bc277018a03ac12b828106ae07cc4ae42d584721ec212ec0b701720b8a05ec24f0f6101b613f853c802f04ac43289fb03ba17242e785d5120217143f189150322065452c816d002e05d4170806d04ba0b5405e822480f7048c0e28335131a16d432f807a81af023406b42c1855e17b4160405d82d604ec273403d80ba00f2024c05d00910b9602e85f48237017408d42e380ba1f62170c05d06310b7e02e82ea85b7017418e418d80ba063216ac05d11a10b3602e8606859301742f842c380ba159a031c05d00c50b0602e860a857301742b042b581ce24ac4a042a78ba6248a151cb4f0f5d04f62a7813c8017026419a83af12ce06aa004c97f0016002401440a3818a028a14dc6a700061c1a02ec05d0f450a660e784ec823f083c0fd4079869629da000c00100f20a42065c13b107d018610c805f82ca13aa02ec6b501961c9c122875505d20174030805f05ca0b9c1288a5701ca0a643d3819d023e1bca14cc0cb0e4e0094122875481df13dc07740d989ee0362057c479015d0a5e1f883da852b0fc41eb429387e20fba000c40500010a462018000851b102c0004287876e0002141c3e9000109fe1f5800084fb0f1c00040f781ee000213cc3c50001096e2a1800083ef154c00041b78a9600020b5c38b000104ee2a680008203154400040cb8f3e032c0b586f30d6a040409d875500061e4c0f78783007e06dc30285bb076906de190831f059904ee10981b70203040409d87a2836f06dc27441d9871e00020dbc16b0de6032c35a81cf0f060adc418879283330764104416b819607443d180ab02d61ad2055caeb11ee13a42a680aa82d7056c10e8755004a00443d34165870a000208fc1cd151228aa080c79f0a8e154c3d380250ea9032e3cf87a301961e4c08086f3023e115435a800313ea1d5208fc0cb0f2600143c1832506420c7c20782a50c290406080811f16421e7a080c321063e00143c186b5007e0b342fd86050fe2174c08084c712ed047e08f875481971e7c3d1832506420c7c00280cb000215341e281650f4e219c238840f0c9105963cf802506261d52065c0cb0c5e1fc4002816481971e8c4bd816b01960774568823f04661b54075875482d700142e487f102cb103c08040cb86460c7c1fb897b02ca1b5406581f682cb08fc39f811304a61c3209dc54f0a8202aa08fc0030d6904061908325086102ae08080ab004a03ec00086c3023e00943e281ef0f2203c40b2803f036d047e05580250f8e04043e280fb0d860d2c1c085110136003428b844a820302ac01287c501f604043c8838d023e0004361855502d6073409d416b8f220e3407882850bbe1f4c42885cd15f2094c371808d0fbe04ee49a8700820302ac01287c501f60b140d68100823f02ac01286c302ca02ac01286c3025607345a186e30f8e094c11f871b01162b42055c7610ec61d7c08f850315a202ac08981990b9e1bac3f185cd042a04ec12d40ab8002047c2818ad1161a02aa08fc0010ec61d7c08f827915a2077427b80ab07a60d2c1c0887902d601fc0fb85c90302026a055c6cd0d5a039c04681dd03ee17442ca80ab0d5909e611e87070ebe047c0cc82b90dd5035606a8ae884eb0744408426f83ce2a0a08cc303055e046419d414386ea11a2010c21b04b500063db81430eb6009419e80010e5a20cc010419d82b60042010c14300421d6a0a1c0010e5a09143dc410f955e230a05ac10f041100f601e80b48137074c0ce400180021eda03bc1c50285008604d87aa800300143dc80210f5601dc4ab8001067901de01087ab00ee026e00186ba80ef1ee401087ab0d7601dc3c484a511e501de04a875b058a026c132840f054a08cc08381dd049212f4430402180ee009457683510041099610e81ec80430094010875a81af048c5b1803f0b9e24044c440778f721eec19e86bb04ca041c03b80d704921d6c00882530db602344e58789007e) (q (ReplayFast.packedGroup 6 0xf020c7c6bf021a00940f986c30172016c35280ff03de1acc0c78335039a03ac05385e30bca169c31b86b707ba122423885390a360f7c1d0418f839a1abc351823f04a61aac0058479002d04362a0854f021902e635f81a504261ab401286c3041e1aa402d86a5127e02e40058479031e2d5c2448b1315a102e635f81a504261ab402d86a5039a03fc10786a9047a1aac4fd87d50bc2094c05c41a58d7e13ac274805b02fb0e1c4e64143849e002a02dc6bf01fe08540df86c309fa150457581ed08aa1acc0d286ad028609cc02d853904c6072c28d82f305fa00ec35c829503a60944354405b837e050c12c86bf07be03fc10a86c30a8207b40d286ad15d61154359803b0d72074c354825102fa1a8c075805a83a703fc105861d096d050e35f8215037e1b0c2a08143151d069611982450d561aa40ee81a4837f1afc10a80ff004a1ab42a7807b13ee099422a84910d660cd41c086b9037e0caa0ddc1c51569024628e8090826711e43be410d8d86009435640ff8d7e059407f86ad027600940f986c302662a3a083c165107d03fe0b2813b058d02e608486a2816f0134398400f801e002a02cc1d3053901164ce8810801f288c0868235020e003c02c86c101e20e9437088150bca18dc46f878f071a178c2d385e10b6a177c2cf877b0d3e0734527820f14c6010403f80a101ba033c02280b9016e03fc249855d05c9061600886a4801f288c0c2800f0d490616511817f833a1b02086c139027e0904006c661001a1952079c279159e09fc12d880905a20a42033c417028e2b4a026c06702ca013439a802503ae1c7a033c6a9009a1cd4012871f00ce1b24125873280cf019c395861f0309019e1c081e9070201340fa8734809b1aa403381bb0099019e0b28067070e1c92033c04d0a9203cc373806704c903ce01f804d0e660e04395810d04961b22033c54904260dd4079404d8e3e076c0f4817f0e3e0674033804d09fa1cca033c06702fd076e1c081db0e550616392838702fd013637380f116960b6c0264067830a1ccc162820d0e3e00940f986a90006019c395420d82ca06141634203845e002a0fac025058e1c7a0f4c17f030b1ccc2a08841004a010a0bfc1d70e3e009439a817f14be21c4399417f83ae1c7c012873502fe1504399417f8e6613ac102817f03ae1c7c01286a900061cac27587350696080c0c2417f83ae1c7c01285110d52000c39587250e6a05fc0e581b50a7a0fb40528983079e2b3a0bfc1d70e3e00942758735040a05fa0f1c47903bf08f400541db80061aa20ebc21300f61cca0eac247001501860fb80608393072437082771459072636f86c903ba1b842a78265034b09240d2800a837f11e40d941bd82ca01ea0d9c249001506c60b584ea8353023412a4009833213fc280800883130f8454e4173874e0d620b8c1c9112503061c680c082d31de44c64157826210b208aca1305c5044613e828c8037214400d409186fe024206cc14512a2055a00dc1f5151a22f40ef81e100360c32048c1db05262022020c38d0531002e38c86a70122002c383829b004a0364388871b0dca04443818a3b07362d0c36383d30082219a088c00b01220a6c38888330e2d04361d7808f0a5d002e00582450e05002e0488717042627b438b800b0dca024416386a7056e0e04388400b8e2e024400586a6820707dc163410182d60b1a079c26d035214fc2688505039606cc10440ef877a14041a6817081231c5c38c809115f1010628a80410dca1c5c35380d90e0e002e12586c7043a23dc27584550e160594418800b0e210366012819d0e35010638b85190a2a11c4077804101b2173c48080f304ee040414f89fd039e21bc05f8710820309dc2e787e3101627f2079c717025603ca020c0ef02561c5c28a80410d8e1c1412589fb0b9e2404079c7070d4e0a6c38881ef15161c2a077c4710e76191c2e980d900822d5c38240d9825607f404686a68167076400a40738a3213fc11481d503d214e4079811103c604341bc8220803f007c166801d803a007c3e182490f86092c11987170e621b7c01386be8057030c568402795a20234061402384662b4200fc75f041a1afa00ec6bf003a08343af401d8dfa055c108829700261e340398483056608ac1a580230362121418b831b003e0d9c104801d06ee09b4135841f037e074c14e802703ad008e115821102ae08dc26e8519003e00ac011401f89ba19bc013801e80e71bf414b82a902ae0acc03980b303ce0984137824504da09ac050850b0696074c08a809b08da0622059c2970e2e1afc3e1815704221cc4059825f09a20aa456881dd01b2146c125828b020205a436f80e70066183a06cc2a901b101ce37e82b3052e1c5c154821102ae1afc039804704be183426b84dd168a009c1b680d995a21f0c1d2835101b209e43a085d101ce1fb2039c6fd05660a5c38b807301670aa4568826d0f8a0b6403582590e6200140ee87c301b202cc2e440d982261cc2059c4f70baa2064111822501de0364294852b02e605ec059848907be0e5c17f810309fe06f423742b38dfa0a5c38b82a915a20acc39882cd848a1f0a159c7af03ba04c41518903015d0a5e12487c2841b009400887c4831f11e444b8853031d082e3a888530b9905be335873481870774583407b8a9e13aa022c2fb05f20bbc14b816e8003) (ReplayFast.packedGroup 6 0xa3c160406789b6019a036c34502e5018e0d9801a80a7000407a404b8142014a003c00715dd006e00387588023016c000c001004a007402580110036173c0d189fb0d2a01ca00dc025003a004400d80010006001c27e80ed08e2012c0e08123120217143f18a4f02c22a2c5ac816d121a296420981a102a9006e0788025003a000402580110382048c436807f0006001c00d83d30ada009400e806d0021006e012801d002200040258073011a0412000c025003a004400180070f861a7c3bd81cd003604ac0b5833d000201bc03f81fd0ba2173c48087e30f9a2a2c0b38a4f142a1e3c01c81ef081e225c0a48147085211dc1578acd058217ac0f0834900c602ec2bf406f8006247400340018f86009434f801d0022006c19e8003000e05ac095829f000201bc3c78139151501be14f8025003a0044001800702d6139c09581ef014a0b5c207816f0852191c2e981fd011a01cc07b811080db1a7400d404b83be002c568807300b6009400e8011039a282200bc0cf01a2014412e40078f5e0094003804b00dd001e003806d0f5e06142e686470ba604c413b8479034a1dac0ce878703b21ec449a86b90dee04fc00b419d80da06142e686470b7604c4012801d0d722a2c008418580da1ebc23c8277034a009400e876b0f621504037818501661e1c35c801101ae005e03980170d2906163d78025003a1ec42a0806f000f01b4012801d0d2e1ae400d800680db1ae4012801d0d2e1ebc0ce800d009a06140e6812b00361ec419e84fd001601cc072813f0faa178413d825900d906d6138801c827f07c409f81fc830707641cf417f843207ea0bbc1a9016d05be139817682b300dc3b0411182d604420a7c27f0039000614382830a0e000209fc08f011a1caa09cc2890b65027e04f807281f703ec3758025030a007207dc2450dfd02ce09d80b281f312441954045808a267a065c1d500e5007600e87c6808708c4039401d803a010c59087c4808704fc361801d0e021d8c00187b30e721f1200ec6c301961cd40b78073011a007407c80fb029d00763c8813f019600740218701042a07b40ac87350416030c09c40f9827e1c04065801d042a03e43c8416f8f2204fc065801d00861c0410a81ed02b21cd412587630416002a0acc7c7027e1c04065817f0b9e1f8c00e8215027605640b781ec82ff1f143e3813f0e02032c39a8215027605640df8113027304e43b141598f8e04fc3808215027606fc0a7c1b30ec504fe0658735029e04fc0ac81cd00e61dfc3e38479002e08fc3a6415980e6002c3e3414f827e01cc47f87c6827f1f143e3813f0ec626140d986c301961cd450280d70f2104fe0e680cb0e6a04ac5a186c2820b03ac3c240dd838a048c1a040cb8d8603743e280cb00c21d8a065c7c501ba03ec3e3816b0195037606e807304a21f1a06ec13f0ec6079438087c5001a1dfc3508081838a04242f185a70bc216d42ef88510b82167c001812708f21d44527816d085a02c40dd819113160abc0d3810508ba17ac56682c10b7a018c04083a901ba060a09fc2450f8d0486121807281e727ec56840ed84b60662039c6df027e03cc09080ed01e604840a786d90dc2056437184eb0d46000c03986cc82b303cc090814f0db21b8427481cf0da604fc36280250d9a0564026800d166206f20acc0f3024213a40e786d3029e1b6409f86c5056e1a8a0a7c0f310620486370854f0a821b8c01286cc81e71a8c10986cd00061b640ac820f02fe05ac026813f0cda1b8409080f30da5048609f86c5039a053c54586cb0b66077c3e9812082ff1a8c366804d027e1b14345801b825603c400181cd072223c42ef803f0fa6006a0acc6e3004a084c366413f827e072436582330dc104fe36680250dc60674351413984661d32085c1230171041e09582b481f3010c4184037806e1b02060c6b300061e1a044c34701120d6a02cc7530a9e1e3a006c11700b20304012800d0096020a060c0590006029a049c2ad012603e202cc1430ec100360068143144d00a646f8a6b1169003e10c8152801b009400681430f8d00360f3814302fe041c0a1800f00520164006834b0702136428280c1016b27342dc40598a0e2032014c20f1062133400681070a82003c01484e1070202fc10780b50b7214dc4cf82d3035900a6269836906da0e342718201027e2c5c085400d84ee00a409f8139001900a610781e714c6028402c802902b2082440985331061052e10781b0820f083c083814b00bd041e0da8106837f06c407d41b5827606d401287c6836b07dc0c5c13b0ec105be0c5816e834b062c57b40fd831603f2003c18b000d067e0c58a3a8017094c005418f8902002a09cc139001504fe09f800a8253093400541178482002a086c0390385036e0da81ca8173039c08b40a780b61b02037c0830e55016e35f810d017201bc10989f7039e1acc02d86a5160a03fc59881b280e70dd40cf406f8d5a01bc35481290d7e043405c806f0d521fd40e786b3107e079c02d86a5039a00940f986c301fe01cc35c82390476146c127847107ba199c33285e70c6e095a039cb31028501be07f86bf021a02e402d86a5031e1ae403780a70a6a0ebc49c406f8d4a073408680250d5e1a8c11f86ab00e611c403783c108fe005c005406f80de094c06d800b0ffe211c44e407383e61b0c28d825300e6))) (q (q (ReplayFast.packedGroup 6 0xd61a889c1018100b6001800102b6007c07687f2800302dc00080a6802300b40a48009005a004405b402d8012000c0ad802d003e086c0ac809f0e7a1b040338070805b02dc00480010d81006600480190006056c00f800d0022013200cc0090d82000c000815b016e003400f400380061bac00c8034800700d4004802101e2000c0e68037024e11e401c81090336177c01688510612020201cc093001100de0048035000600040a180b6806b016c001c6c100061bac00cc00101f61b9a001c6c100421d8434f877b00060204360876100021ccc00687c280071b043b08021006e049c0e080f1000611e4034839111e2177c01c80350b8221440ca842d02da006402a40378ec2000403987328043017c2888037020a008204dc6fd016e035c3c6405f8f86017c01b405d839e0e7a022c04315a100de02e8009006e056c0228001016e007c19e814a808b1afc19e804480bb002401b801b00061afc19e81650ad100de01b86fd006e1bac07d804d00021a9201bc03700120274072809b00ba0d44050800d02861f0a050c4790382049c0cd8285007200fc01a81190bc5017602e809c80fb021c03e409b8012006c001809c806f002404d80370f86027419e81b10002083c05b409d81fe1b0204dc0ff0127052402e405f842609dc02f408582ce0d2c4878091013a140404d82f880ff07641634021829e0082034c33502d1012e0258ae480cf079c02ec001016d014e209804880671f5432088bc804303dc09a40098ebe00243b0401d8912124406781b50221002600e801b070200cc004802100d21c7a019c01d0036008438f800900661bac09d8045842a06c2004c01d0036002402e80210e3e0024055812f00421c7c00e801b025601143a981ef0a2e0d2c00e801b071a008438f8085081a217a022c6ad00421c7c0958067008900a601f812b011a039c46288d90052163c1b283b110a218cc50a8b3706ad0026010871f003a006c0e881cf0dd61d4c09586ad00ce0024071818f077a0d3453b816b008b02e40054009803a006c35680210e3e0744375812b039e1d4c0028093008a05ac13c813b0332002426784f1014a0d9c2e485cf053e0c4440c89010fc60a444c68a5907be12a42934045839e1d4c0e886eb003a006c356803f00421c7c0958335008a077c39b81dd070215b4567807f053e2422022c3a502ce014c42d40218126007400d80a1027602a416280210702011405a40218d5a028409d80a9066a003423c801d00360d2c1c080210dd6067c01f896f053e079c05f82370aad02a63a9811f0126007400d838d001a246c0ce40a1803a20cc00d4093803a006c4c288330e3e007400d809301421d4c35686eb0a2226140958067001602e40cc816b01de038a050c0930dd6261400e801b03de0e3441f80330e3d024e4c2801d0076006a034c0330dd615a401986eb130a011600e801b042a24d4022813905e20ef403c40338256103c03480330fa6214407981e3084d01a6034873b0c8e174c005815502261cda034c479001500ce2d9812b003a006c3a786930066122424889850a2204440da80fd0d5a1cdc0798069011a077406185d100d6271c2d1847108ee12a40cc851b02c2293c07383a5028e1fa2019c65d0b66192c0958005081e007400d843105761ab404984b3122a263419780330ea60e3416e829f018a10a2049c64b0d5a103c0028433012611dc23984710cfe057c05081e3000a103c3a786930e6e03cc0ee84f7137a17242df882104ce0e5408d40a1811a163c00e801b130a14440cc80e70151024e32e81bb0e76191c2e981df01e5021600e801b071a0da41b387a1056228f426c4067824602842db80a4803b00743564015827a005200ec01d0dd6021438f812b06a21d3c3498095056e1d4c06d84770ec204f40f180c50e6e07740fc85c90126076405984eb081e04b408787f1032e019c05d410f829e144410281348127007437580850e3e04ac04a80db0ec2078c39b81dd03f2174431b87fb018a11e415b874f0d26284c328809305ca10840878563094e06ac005410f86a2021438f813d11dd036e042871f003a1bac15b875302560d443b0813d018a1cec0f540c58c8e174c052401d8d5a021438f8095042a043c3a98351003a1d8409e81ed09d605bc0b28335163a002a00ec215010a1c7c1a881290ec204f427581ed06ea0d44042871f027a144409a801d01b606d407e826305e60bf439b851b018a030c0054129842a017a087c455010a1c7c1a88761027a234a042c12902e623bc006812902e607fc375819f010a11e408786ac82e705cc0c287530252047a0c2c6ad0c3e062a094c185025226143b041298b0604a20c2c00d030a067606986ea830b083c47e812881b7007406d8134825304a43a9800d08f2216432386450ba61fec107818500be0a842b584c912aa1d820c2c6ad011e05ce516876080bf0dac02f41298ea60034094816f88f22164320865f0c6a27ca094c491001a20fc23c832b066a062a062c0c5052901ce09480728017002c039409d813a01ca0b3c3d300e5055611f807282930944039413f849601ca09cc51d0525007629c801c826b14f400e41118a760072082c1b7003903f6139801c81ef09b400e40f58a8a0072076c541003903462a4801c819f142400e40bb898a0b7a052c0010269028600080fc80df) (ReplayFast.packedGroup 6 0x1bfc3c7833500ca09d200cc001004a0024003801102a60016002801b00321bfa00dc001004a002400380110379001605b8003003600143c7401b816e001c0018001004a00242a7801500360cd403282650dee02bc42e86208037153c378878704ca0264119802a803300040128009000e08740fb8a24802b0004012813f00110016000833500ca04c423c877b0f620a940578b550c8a190424a848d0c021fec31b865f059601b40b88004800f000401280090f860914000802500121f0c003813f003e056c001809b0139001e3e18001004a0024003847900061e3419a801f038a12d432f81270065001e12280b6800b0afc3ba85f307c624f41644003800a00540038003000200940108008802b034c0004007800600040128009000e07dc0ec805d000e001400a8479121a191c2e980190346027200cc003000e07640008025001207dc01340078006001400080250012034c0e78019000e27da00cc00300020094004800501a6007400a83af000600040128009000a034c0e2812708f2026401786330cbe170c2578171140e037424a80190d3e1dec360899101ce0fe200cc1cf13e9004e0038082800b000c0008025001200140fb807e800b000c0008025001200140e7801111ee004a002c001000600940048011000a006405b40058002136c2078491058a173400d80648007000401280090f86091400f87c3002a0b140008025001202dc0018351000a08cc5688023011a0272011c1dd038a049c23c8923030e173c028804f0231001600f87c3000200940048023038a02dc0008151002a0014093847903ba1afc0468177126200cc0c385cf0bae1a0402787e3026e116c0294003802a02dc00f87c30002009400487af0006008c00a87770d3a026423c8127038a00bc2e1819500a206444c585d700020774491817502f200f42e78267120201243e6400388f202dc34e8777000200940048003004500be3ea80de803b05fc05b401991fa03ea00ac015003a0062013c83f016d00760ec8001004a040c0044019800200941a98008802b000401280090242005400080250012007400c80d30043084c0204019802a00040128009003a02dc00282c500420194248840f02a200642e64021808207bc10e854f0dfd007600a80010f86007c0698084802b00040128009024200040128009014e008400a8007017a27da00ac001014e02dc098800508f2025400a80d30ca20a3c155802703f2130c26384270c7a191c3228641103215c43fd865f01aa263c4b68a130d2206ea00ac0b7014e00041628021004a002400e8014804302dc09887770f5e0a8c010801f005b0504013c13108f217442e787fb12021f8c2d38a1300ee104c0dd818d034e235a010c00101a6007a00ac387002a004e00986fe803b02dc0988005000211e40328491081e225c00dc15100330ce4199863d03721fc440c8415006204740c482bd0be617e416482c309e60f8c410400382621cec00182a70c8d000e043809703ba000427b81310e7618f432385d501d2171c001855d131605d401e82670571005e0fb81008023084c00f40018022000400680270f850006016801b0e66000401080190f861b04017812b002e00740f780b90f1d00760ad89f7003a0b1a017c7c3003200ec37f402d802e006c39987b100421b041d78099000200b408386fe805b1b043e1815d00320a0200dc0110366000200bc01101960002008c0110002006400b801b15421f0a00bc01700020064008808300361f0c360821902ba13a200dc0270021005e00b80008033034407a87c2802f0484008c0190002008405b802d0022005c068802f038a11e409880330b861a7c3bd86c101ba065408581a900a21e3c2e885cf03de1fec3f187b10826296c00d402f816e00440168131000a006423c81c5006621942e180dd032a0644028803515a203cc0ee817902f605d42e485cf0bb224043f180b1084e00bc262825d029a16ac03e855a802f1f0c34e8777016e00440168131004211e435f80e7021602340bb80330ba2173c2d085c30ff624043f180dd024a104c213815714b6131401a89bb15a201bc1d48016806b08cc00040118002011400c80b7005a00440e2847902621b0408980330b9e170c48087e3082606540c8816d01620494086817500e900b601686ff0032000400f80d1040d00b605b81310032000401080f508f2004400f82650d4a00b4274821f035e20c437b402d8426000200cc02d0002006406887c28033000400c802d006a056c01b86c10f86086427484eb139a05741c68082806f00040908018806b00d409080fb042e1b0400f84e9042e05743d880f7009500d6068801e805b0064013c245000100761c689cc80370ebc04780890229006600080b70032006c3e185cd0c8e16ec04580b105ea2b4200cc01d0dfe02dc00e80010d4a006409f401d816e0014000801b004e007c06885cd0c7a1fc4360808d01862b445a8801d01b1009e05b801f01a2010c56880c30d82025401d87b0803702dc000801100b600661198026802304fc00040038326031c11340018012000400880190042000c01680370f86071c23c80350036086c075878f0ea20cd4332863700ae0ff201bc02d0002000c0ad80370036007c10d873c806f0d440ac402d80220064010800302b611e40e3802d006a006c00f80ed0075)) (q (ReplayFast.packedGroup 5 0x1ebc000801b0426000c006804d0012002c34b80070f6223dc0e786b900521e1a002c0010036004c109801700261b0400a838d0026000400d80050022000c08b80b70002006c109801915a203cc27b80ad0b910066000801b0006080a009c0130f8500160018001003606cc000801b000a008436080158006000400d8117016e004400380090d3e00a43c740058d7e1a7400180010036045c05b8011000e00243e18029000a1e32009c003000206cc00d40058006000400d8117000e001400440118002006c00f80110026005400bc00102a6006a00ac00900021bfc39e81ad07020d2c00c801505e201e2009c0010036007c001801303661bfa003c001000e006a009c21304e9003e00483510016000c007800d009a04ac00983af01320ad4053401380020d44009400f86a2003c3e140098006005c00480630f61004e06680128013000c0008017019a002406580230002005c06680090006027400e82b70366000400b80cd00121f0c3c781f702ba060a011c001002e0334004809d0046000c0008017019a06cc00440238dfe1f0c10e81f702ba147c27740178002005c00d401d822e02da00bc003002e06cc3e1401b804a002200cc39d002b04e41bd400b800203340048003002a1bf437f86f70d4a153c005861f0de200444794015803e00040668009043a003c3d886c10026187c47e878e8027000c0658008801f00040668009000606ca003c003019500161a5809106fe0ef4472844b0145000e0038001004a0024007800300c202da001c001004a0024003800f03ee040400780050006004c255809c800700040128009000e003c00186f48027003c002801501ae0272007c005038a049c0038001004a002423c80190432004c00d83350266196c333865d0cbe20642dd88510bfe22fc00786c1007e257c0b18145008e09a412c82d915a201ac07085b108b61dd2007c001000e009400780088037001c00080250012004c00c8219000601644184013800e006400080250012001400180131662006a00cc005016e006419a81330cbe049c23c80328033001c00080250012006400180591149006600280b7024e11e400c8335019204ca00cc005038a000405b8151024e000c3b287870d6602540164005800a00040128009000e018400280fb000e000401280090432006413a8001004a00240018005000e006400d84790c6a196c1a58381030208b443a40198002001400380250012000c0098019003709143c740198002001407d8007004a002419a801903fe153c360861f0241006623c80f9000100160038001004a00240028017000e001405b80030002009400480110032) (ReplayFast.packedGroup 1 0x10006006c0d9877b0002006c0078009000a1ebc005821302b6001c3d888f702fa01ea003c00f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h60 h62 h64 h75 h91 h94 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1338 u122 122),Z2464,Z3656⟩,⟨Z441,(R (R Z1630 u30 30) u64 64),Z2799,Z3883⟩,⟨(R u1 Z814 1),Z1905,(R u121 Z3137 121),Z3998⟩,⟨(R Z1046 u5 5),(R u107 Z2252 107),Z3384,Z4102⟩⟩,⟨⟨(R u65 Z64 65),Z1447,(R u50 Z2547 50),Z3713⟩,⟨Z486,Z1723,Z2850,Z3937⟩,⟨(R u50 Z873 50),(R u37 (R u7 Z1971 7) 37),Z3229,Z4020⟩,⟨(R u7 Z1141 7),(R u101 Z2317 101),Z3454,(R Z4127 u60 60)⟩⟩,⟨⟨Z163,(R u94 Z1537 94),Z2627,Z3778⟩,⟨(R Z625 u5 5),(R u107 Z1799 107),(R u57 Z2924 57),(R (R Z3958 u62 62) u76 76)⟩,⟨(R Z912 u114 114),Z2055,Z3291,Z4055⟩,⟨Z1193,Z2365,Z3528,Z4161⟩⟩,⟨⟨(R u7 Z316 7),Z1562,(R u101 Z2729 101),Z3829⟩,⟨Z764,Z1869,Z3096,(R Z3978 u62 62)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3323,(R Z4077 u62 62)⟩,⟨(R u57 Z1245 57),Z2385,Z3616,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u91 Z1389 91) u123 123),Z2486,Z3663⟩,⟨Z447,(R u94 Z1644 94),Z2806,(R Z3895 u76 76)⟩,⟨Z833,(R u37 Z1909 37),(R u121 Z3144 121),Z4004⟩,⟨(R Z1073 u69 69),Z2260,Z3401,Z4107⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1475 94),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3746⟩,⟨(R (R Z567 u11 11) u28 28),(R u50 Z1728 50),(R u56 Z2863 56),(R Z3942 u76 76)⟩,⟨Z878,(R u101 (R u71 Z1997 71) 101),(R Z3233 u64 64),Z4024⟩,⟨(R u7 Z1149 7),Z2333,Z3498,Z4131⟩⟩,⟨⟨Z186,(R u94 Z1541 94),(R Z2644 u123 123),Z3784⟩,⟨Z663,Z1831,(R u57 Z2928 57),Z3962⟩,⟨Z924,(R u57 Z2083 57),Z3297,(R Z4062 u60 60)⟩,⟨(R u56 Z1198 56),Z2369,Z3563,(R u56 Z1198 56)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u91 Z1580 91),(R u101 Z2740 101),Z3833⟩,⟨Z772,(R u37 Z1880 37),(R (R Z3100 u122 122) u123 123),Z3983⟩,⟨Z1017,(R Z2166 u122 122),Z3331,Z4082⟩,⟨(R u121 Z1268 121),Z2411,Z3620,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u91 Z1425 91),(R u57 (R u50 Z2493 50) 57),Z3689⟩,⟨Z454,(R u37 (R u1 Z1672 1) 37),(R u56 Z2811 56),Z3907⟩,⟨(R u65 Z854 65),(R u101 Z1932 101),(R u94 Z3188 94),Z4008⟩,⟨(R Z1098 u30 30),(R u37 Z2278 37),Z3434,Z4113⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 Z1529 94),(R Z2615 u52 52),Z3759⟩,⟨(R (R Z572 u28 28) u44 44),Z1749,(R u56 (R Z2882 u52 52) 56),(R Z3947 u76 76)⟩,⟨(R u50 Z882 50),Z2022,Z3240,(R Z4031 u60 60)⟩,⟨(R u71 Z1171 71),Z2344,Z3506,(R Z4138 u62 62)⟩⟩,⟨⟨Z264,(R u94 Z1545 94),Z2682,Z3791⟩,⟨(R Z678 u30 30),Z1845,(R u121 Z2941 121),Z3967⟩,⟨Z947,Z2117,Z3306,Z4066⟩,⟨(R u56 Z1202 56),Z2373,Z3569,(R u56 Z1202 56)⟩⟩,⟨⟨(R u7 Z339 7),(R u91 Z1592 91),Z2753,Z3855⟩,⟨Z777,(R u101 Z1891 101),Z3105,Z3987⟩,⟨Z1022,(R u107 Z2198 107),Z3339,Z4090⟩,⟨Z1288,Z2435,Z3642,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1433,(R u121 Z2525 121),Z3707⟩,⟨Z459,(R u101 (R u65 Z1698 65) 101),Z2824,Z3925⟩,⟨Z865,(R u101 Z1938 101),(R u94 Z3204 94),(R Z4015 u62 62)⟩,⟨Z1125,Z2299,Z3443,Z4119⟩⟩,⟨⟨Z158,(R u94 Z1533 94),Z2621,Z3763⟩,⟨Z609,(R Z1761 u114 114),(R u57 Z2920 57),(R Z3951 u76 76)⟩,⟨Z895,(R u56 Z2031 56),(R Z3258 u123 123),Z4051⟩,⟨(R u56 Z1186 56),Z2358,Z3514,(R Z4151 u62 62)⟩⟩,⟨⟨Z285,Z1553,Z2700,Z3825⟩,⟨(R u7 Z720 7),Z1861,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3971⟩,⟨(R u91 Z958 91),(R (R Z2138 u44 44) u58 58),Z3318,Z4070⟩,⟨(R Z1230 u120 120),Z2378,Z3596,(R Z1230 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z1614,(R u56 (R u50 Z2766 50) 56),Z3875⟩,⟨(R (R Z805 u76 76) u79 79),(R u101 Z1898 101),(R u57 Z3123 57),Z3992⟩,⟨Z1028,(R u107 Z2207 107),Z3372,(R Z4098 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3651,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u91 (R u75 Z1370 75) 91),Z2482,Z3658⟩,⟨Z443,(R (R Z1631 u28 28) u64 64),(R (R Z2801 u114 114) u120 120),Z3884⟩,⟨(R u1 Z817 1),(R u37 Z1906 37),(R u121 Z3138 121),Z3999⟩,⟨(R Z1049 u5 5),(R u107 Z2254 107),Z3385,Z4103⟩⟩,⟨⟨(R u65 Z65 65),(R Z1469 u30 30),(R u50 Z2560 50),Z3715⟩,⟨(R (R Z487 u73 73) u76 76),(R u50 Z1724 50),(R Z2855 u120 120),(R Z3939 u76 76)⟩,⟨Z875,(R u37 (R u7 Z1973 7) 37),Z3230,Z4021⟩,⟨(R u7 Z1145 7),Z2325,Z3456,(R Z4128 u62 62)⟩⟩,⟨⟨Z164,(R u94 Z1538 94),Z2632,Z3780⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z1814 u67 67),(R u57 Z2925 57),(R Z3959 u76 76)⟩,⟨(R Z916 u114 114),Z2064,Z3293,Z4056⟩,⟨Z1194,Z2366,Z3530,(R (R Z4165 u60 60) u62 62)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1563,(R u101 Z2732 101),Z3830⟩,⟨Z765,Z1870,Z3097,Z3979⟩,⟨(R Z993 u52 52),Z2144,Z3324,Z4078⟩,⟨(R u57 Z1253 57),Z2392,Z3617,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 Z1421 91),Z2487,Z3665⟩,⟨Z450,(R u94 Z1647 94),(R u56 Z2807 56),Z3897⟩,⟨(R u65 Z847 65),(R u37 Z1910 37),Z3155,Z4005⟩,⟨Z1076,Z2261,Z3408,Z4109⟩⟩,⟨⟨(R u65 Z71 65),Z1499,(R (R u50 Z2566 50) u58 58),Z3756⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u50 Z1729 50),(R u56 Z2875 56),(R Z3944 u76 76)⟩,⟨(R u50 Z879 50),(R u101 (R u71 Z1999 71) 101),(R Z3234 u64 64),Z4025⟩,⟨(R u71 Z1163 71),Z2336,Z3500,Z4133⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u94 Z1542 94),(R Z2645 u123 123),Z3786⟩,⟨Z665,(R (R Z1839 u44 44) u52 52),(R (R u57 Z2929 57) u58 58),Z3964⟩,⟨(R Z938 u27 27),(R u121 (R u107 Z2093 107) 121),Z3300,(R Z4063 u62 62)⟩,⟨Z1199,Z2370,Z3564,Z1199⟩⟩,⟨⟨Z334,(R u91 Z1584 91),(R u101 Z2742 101),Z3835⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),(R (R Z3101 u122 122) u123 123),Z3984⟩,⟨Z1018,(R Z2167 u122 122),Z3333,Z4085⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u107 Z2414 107),Z3632,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1427 91),(R u57 (R u50 Z2497 50) 57),Z3691⟩,⟨Z455,(R u37 (R u1 Z1677 1) 37),(R u56 Z2813 56),Z3909⟩,⟨(R u65 Z856 65),(R u101 Z1934 101),(R u94 Z3193 94),Z4010⟩,⟨(R Z1101 u30 30),(R u37 Z2285 37),Z3436,Z4114⟩⟩,⟨⟨Z141,(R u94 Z1530 94),(R Z2616 u52 52),Z3760⟩,⟨Z599,Z1751,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3948 u76 76)⟩,⟨(R u50 Z884 50),(R u56 Z2025 56),Z3241,(R Z4032 u62 62)⟩,⟨(R u71 Z1174 71),(R Z2353 u62 62),Z3509,Z4139⟩⟩,⟨⟨Z267,(R u94 Z1546 94),Z2683,Z3792⟩,⟨(R u94 Z690 94),Z1847,(R u121 Z2942 121),Z3968⟩,⟨(R u91 Z948 91),Z2124,Z3309,Z4067⟩,⟨Z1213,Z2374,Z3570,Z1213⟩⟩,⟨⟨(R u7 Z341 7),(R u91 Z1597 91),(R u56 (R u50 Z2754 50) 56),Z3861⟩,⟨Z778,(R u101 Z1892 101),(R u57 Z3116 57),Z3988⟩,⟨Z1023,(R u107 (R u75 Z2200 75) 107),Z3351,Z4093⟩,⟨(R (R Z1309 u28 28) u30 30),Z2439,Z3644,(R (R Z1309 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1435,(R u121 Z2529 121),Z3708⟩,⟨Z483,(R u101 (R u65 Z1703 65) 101),Z2832,Z3929⟩,⟨Z866,(R u101 Z1939 101),(R Z3205 u122 122),Z4016⟩,⟨Z1129,(R u101 Z2304 101),Z3445,Z4122⟩⟩,⟨⟨Z159,(R u94 Z1534 94),Z2623,Z3764⟩,⟨Z612,Z1765,(R u57 Z2921 57),(R Z3953 u76 76)⟩,⟨Z902,Z2033,(R Z3259 u123 123),Z4052⟩,⟨Z1187,Z2359,Z3515,Z4152⟩⟩,⟨⟨Z289,Z1555,(R u37 Z2710 37),Z3826⟩,⟨Z758,Z1865,(R u57 Z3010 57),Z3973⟩,⟨Z970,(R (R Z2140 u44 44) u58 58),Z3319,Z4072⟩,⟨(R Z1232 u120 120),Z2379,Z3613,(R Z1232 u120 120)⟩⟩,⟨⟨Z386,(R (R Z1627 u28 28) u30 30),(R u56 Z2769 56),Z3880⟩,⟨(R (R Z807 u76 76) u79 79),(R u101 Z1899 101),(R u57 Z3124 57),Z3994⟩,⟨Z1032,(R (R u107 Z2217 107) u123 123),Z3373,(R Z4099 u62 62)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z2459 u64 64),Z3652,(R (R Z1313 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 (R u75 Z1373 75) 91),Z2484,Z3660⟩,⟨Z444,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2802 u114 114) u120 120),Z3885⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),(R u121 Z3142 121),Z4001⟩,⟨Z1054,(R u107 Z2255 107),Z3386,Z4104⟩⟩,⟨⟨(R u65 Z68 65),(R Z1470 u30 30),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3733⟩,⟨(R (R Z488 u73 73) u76 76),(R u50 Z1726 50),(R Z2856 u120 120),(R Z3940 u76 76)⟩,⟨Z876,(R u37 (R u7 Z1974 7) 37),Z3231,Z4022⟩,⟨(R u7 Z1146 7),Z2329,Z3469,(R Z4129 u62 62)⟩⟩,⟨⟨Z179,(R u94 Z1539 94),(R Z2641 u123 123),Z3782⟩,⟨Z652,Z1818,(R u57 Z2926 57),Z3960⟩,⟨Z917,(R u57 Z2070 57),Z3294,Z4058⟩,⟨(R u56 Z1195 56),Z2367,Z3531,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),Z1568,(R u101 Z2736 101),Z3831⟩,⟨Z770,(R u37 Z1873 37),Z3098,Z3980⟩,⟨(R (R Z995 u28 28) u52 52),Z2158,Z3327,Z4079⟩,⟨(R u57 Z1254 57),(R Z2408 u43 43),Z3618,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 Z1422 91),Z2488,Z3666⟩,⟨Z452,Z1657,(R u56 Z2808 56),Z3899⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z3186,Z4006⟩,⟨Z1077,Z2263,Z3432,(R Z4111 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1527 94),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3757⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u50 Z1732 50),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3945 u76 76)⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z2000 71) 101),(R Z3235 u64 64),Z4027⟩,⟨(R u71 Z1165 71),Z2340,Z3501,Z4135⟩⟩,⟨⟨Z247,(R u94 Z1543 94),(R Z2646 u123 123),Z3787⟩,⟨(R Z673 u30 30),(R (R Z1843 u44 44) u52 52),(R u121 Z2939 121),Z3965⟩,⟨(R Z943 u27 27),(R u121 Z2096 121),Z3302,Z4064⟩,⟨(R u56 Z1200 56),Z2371,Z3566,(R u56 Z1200 56)⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1586 91),(R u101 Z2746 101),Z3839⟩,⟨Z775,(R u101 Z1889 101),(R (R Z3102 u122 122) u123 123),Z3985⟩,⟨Z1020,(R Z2168 u122 122),Z3335,Z4086⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u107 Z2420 107),Z3635,(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1429 91),(R u57 Z2499 57),Z3694⟩,⟨Z456,(R u37 (R u1 Z1678 1) 37),(R u56 Z2815 56),Z3918⟩,⟨Z859,(R u101 Z1936 101),(R u94 Z3199 94),Z4012⟩,⟨(R Z1102 u30 30),(R u37 Z2287 37),Z3437,Z4115⟩⟩,⟨⟨Z155,(R u94 Z1531 94),(R Z2617 u52 52),Z3761⟩,⟨Z602,Z1753,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3949 u76 76)⟩,⟨Z891,(R u56 Z2028 56),Z3246,Z4033⟩,⟨(R u71 Z1175 71),(R Z2354 u62 62),Z3510,Z4148⟩⟩,⟨⟨(R Z269 u5 5),(R u94 Z1547 94),Z2693,Z3801⟩,⟨(R u7 Z713 7),Z1850,(R u121 Z2943 121),Z3969⟩,⟨Z950,Z2126,(R Z3314 u120 120),Z4068⟩,⟨Z1220,Z2375,Z3589,Z1220⟩⟩,⟨⟨(R u7 Z343 7),(R Z1603 u79 79),(R u50 Z2760 50),Z3866⟩,⟨Z780,(R u101 Z1895 101),(R u57 Z3117 57),Z3989⟩,⟨Z1025,(R u107 (R u75 Z2203 75) 107),Z3352,Z4094⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2444,Z3645,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1438,(R u121 Z2532 121),Z3710⟩,⟨Z484,(R u101 (R u65 Z1704 65) 101),Z2843,(R Z3933 u60 60)⟩,⟨(R u50 Z868 50),Z1957,Z3211,Z4018⟩,⟨(R u7 Z1132 7),(R u101 Z2307 101),Z3446,Z4123⟩⟩,⟨⟨Z160,(R u94 Z1535 94),Z2624,Z3775⟩,⟨Z615,(R Z1787 u43 43),(R u57 Z2922 57),(R Z3955 u76 76)⟩,⟨Z904,Z2048,(R Z3260 u123 123),Z4053⟩,⟨(R u56 Z1189 56),Z2361,Z3517,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 Z306 7),Z1556,(R u37 Z2716 37),Z3827⟩,⟨Z759,Z1866,(R (R (R Z3024 u27 27) u43 43) u60 60),Z3975⟩,⟨Z973,(R (R Z2141 u44 44) u58 58),Z3321,Z4074⟩,⟨(R u57 Z1242 57),Z2381,Z3614,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z410 u11 11),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u50 Z2772 50),Z3881⟩,⟨(R Z808 u79 79),(R u101 Z1901 101),(R u121 Z3132 121),(R Z3996 u60 60)⟩,⟨Z1041,(R u107 Z2250 107),Z3375,(R Z4100 u62 62)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3653,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 (R u75 Z1375 75) 91),Z2485,Z3661⟩,⟨Z446,(R u94 Z1636 94),(R (R Z2805 u114 114) u120 120),Z3886⟩,⟨(R u1 Z825 1),(R u37 Z1908 37),(R u121 Z3143 121),Z4002⟩,⟨(R Z1070 u69 69),(R u107 Z2257 107),Z3390,Z4105⟩⟩,⟨⟨(R u65 Z69 65),(R Z1472 u30 30),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3742⟩,⟨(R (R Z489 u73 73) u76 76),Z1727,(R u56 Z2862 56),(R Z3941 u76 76)⟩,⟨(R u50 Z877 50),(R u101 (R u71 Z1988 71) 101),(R Z3232 u64 64),Z4023⟩,⟨(R u7 Z1148 7),Z2330,Z3477,Z4130⟩⟩,⟨⟨Z183,(R u94 Z1540 94),(R Z2642 u123 123),Z3783⟩,⟨Z657,Z1825,(R u57 Z2927 57),Z3961⟩,⟨Z921,(R u57 Z2074 57),Z3296,Z4060⟩,⟨(R u56 Z1197 56),Z2368,Z3534,(R Z4167 u62 62)⟩⟩,⟨⟨(R u71 Z322 71),Z1569,(R u101 Z2738 101),Z3832⟩,⟨Z771,(R u37 Z1879 37),(R (R Z3099 u122 122) u123 123),Z3981⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2164 u122 122),Z3328,Z4080⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u107 Z2409 107),Z3619,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1424 91),(R u57 (R u50 Z2490 50) 57),Z3670⟩,⟨Z453,(R u37 (R u1 Z1666 1) 37),(R u56 Z2810 56),Z3903⟩,⟨(R u65 Z853 65),(R u37 Z1912 37),Z3187,Z4007⟩,⟨Z1088,Z2266,Z3433,(R Z4112 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 Z1528 94),Z2594,Z3758⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1734,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3946 u76 76)⟩,⟨Z881,Z2011,(R Z3236 u64 64),Z4029⟩,⟨(R u71 Z1169 71),Z2342,Z3505,(R Z4137 u60 60)⟩⟩,⟨⟨Z261,(R u94 Z1544 94),Z2681,Z3789⟩,⟨(R Z675 u30 30),(R (R Z1844 u44 44) u52 52),(R u121 Z2940 121),Z3966⟩,⟨(R u91 Z945 91),(R u121 (R u107 Z2102 107) 121),Z3303,Z4065⟩,⟨(R u56 Z1201 56),Z2372,Z3568,(R u56 Z1201 56)⟩⟩,⟨⟨(R u7 Z338 7),(R u91 Z1590 91),Z2748,Z3854⟩,⟨Z776,(R u101 Z1890 101),(R Z3103 u123 123),Z3986⟩,⟨Z1021,(R Z2169 u122 122),Z3337,Z4089⟩,⟨(R u121 Z1279 121),(R Z2432 u79 79),Z3639,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1431,(R u57 Z2503 57),Z3696⟩,⟨Z457,(R u101 (R u65 Z1692 65) 101),Z2817,Z3921⟩,⟨Z864,(R u101 Z1937 101),(R u94 Z3200 94),(R Z4014 u60 60)⟩,⟨(R u94 Z1120 94),(R u37 Z2291 37),Z3439,Z4118⟩⟩,⟨⟨Z156,(R u94 Z1532 94),(R Z2618 u52 52),Z3762⟩,⟨Z605,Z1756,(R u57 Z2919 57),(R Z3950 u76 76)⟩,⟨Z892,Z2029,Z3247,Z4050⟩,⟨Z1182,Z2356,Z3512,(R Z4150 u60 60)⟩⟩,⟨⟨(R Z270 u5 5),(R u94 Z1550 94),(R (R Z2696 u114 114) u120 120),Z3823⟩,⟨(R u7 Z719 7),Z1856,(R u121 Z2944 121),Z3970⟩,⟨(R u91 Z952 91),Z2135,Z3317,Z4069⟩,⟨Z1225,Z2377,Z3593,Z1225⟩⟩,⟨⟨(R u71 Z366 71),Z1606,(R u56 (R u50 Z2765 50) 56),Z3868⟩,⟨Z799,(R u101 Z1896 101),(R u57 Z3118 57),Z3990⟩,⟨Z1027,(R u107 (R u75 Z2205 75) 107),Z3353,(R Z4097 u60 60)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2456 u44 44) u64 64),Z3647,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1446 u76 76),(R Z2537 u114 114),Z3712⟩,⟨Z485,Z1712,Z2847,(R Z3935 u62 62)⟩,⟨Z869,(R u37 (R u7 Z1962 7) 37),Z3227,Z4019⟩,⟨(R u7 Z1137 7),(R u101 Z2316 101),Z3452,(R Z4126 u60 60)⟩⟩,⟨⟨Z161,(R u94 Z1536 94),Z2626,Z3776⟩,⟨(R Z621 u5 5),(R Z1791 u43 43),(R u57 Z2923 57),(R (R Z3957 u60 60) u76 76)⟩,⟨Z907,Z2052,(R Z3262 u123 123),Z4054⟩,⟨(R u56 Z1191 56),Z2362,Z3519,(R Z4160 u62 62)⟩⟩,⟨⟨(R u7 Z315 7),Z1557,Z2722,Z3828⟩,⟨Z761,Z1868,Z3095,(R Z3977 u60 60)⟩,⟨Z976,(R Z2142 u58 58),Z3322,(R Z4076 u60 60)⟩,⟨(R u57 Z1244 57),Z2382,Z3615,(R u57 Z1244 57)⟩⟩,⟨⟨Z440,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2788,Z3882⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),(R u121 Z3136 121),(R Z3997 u62 62)⟩,⟨(R Z1044 u5 5),(R u107 Z2251 107),Z3382,Z4101⟩,⟨(R u94 Z1326 94),(R (R Z2461 u44 44) u64 64),Z3654,(R u94 Z1326 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
