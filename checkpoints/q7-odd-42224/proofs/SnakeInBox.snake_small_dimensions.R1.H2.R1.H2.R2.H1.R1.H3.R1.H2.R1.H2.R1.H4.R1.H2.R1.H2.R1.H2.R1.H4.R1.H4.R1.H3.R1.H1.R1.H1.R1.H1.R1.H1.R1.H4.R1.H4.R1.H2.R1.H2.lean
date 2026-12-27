import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105565330604086) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 15906480269) (lf 3187075)) (node (lf 1140957193) (lf 12819243183) (lf 6376104027) (lf 3359035)) (node (lf 100615985488019) (lf 135801968320663) (lf 811043) (lf 3441009)) (node (lf 53330676293661) (lf 106115691372703) (lf 1007667) (lf 105563317338136))) (node (node (node (lf 9463472261) (lf 123157785346106) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 696403) (lf 3383707)) (node (lf 10134659219) (lf 4362477609) (lf 68725987057693) (lf 3539273)) (node (lf 119307280490633) (lf 4362412057) (lf 1062977070778040484) (lf 3441021)) (node (lf 8264866511433774596240) (lf 565315) (lf 16712130743) (lf 10469531676))) (node (node (node (lf 1677795333) (lf 14228676692) (lf 1677795333) (lf 1677795333)) (lf 10994736881380318601250) (lf 117112149942421) (lf 3522845)) (node (lf 46732801187861) (lf 3557187619) (lf 121510330736797) (lf 3408215)) (node (lf 981886983952629915) (lf 16980074653) (lf 15906726059) (lf 11275395112)) (node (lf 29140078370853) (lf 1026932878448541828) (lf 8255135803) (lf 13892911144))) (node (node (node (lf 9887797121270329483268) (lf 2031823) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11068262641749675245580) (lf 5973385241) (lf 3457325)) (node (lf 117110136348821) (lf 3557072917) (lf 12986944728738332016672) (lf 3391845)) (node (lf 10805829787) (lf 1564735) (lf 130307900350637) (lf 14227767303)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 16980599005) (lf 125355869110316)))) (node (node (node (node (lf 1335429) (lf 13893025846) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 778319) (lf 3285391)) (node (lf 10805715085) (lf 16040452263) (lf 104576584825608357357961242) (lf 3277119)) (node (lf 1253401) (lf 1107986125593821334) (lf 1876069) (lf 3359091)) (node (lf 88521357631641) (lf 860289795624386718) (lf 1666398938913718322) (lf 13892780056))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 128104447385737) (lf 679955) (lf 3211535)) (node (lf 7748434236364146507923) (lf 97318524526761) (lf 68725718491165) (lf 3260747)) (node (lf 972865490711134344) (lf 11585104751532957909018) (lf 2932834) (lf 3359103)) (node (lf 2885984291) (lf 1728707) (lf 140754200477912) (lf 123155772080156))) (node (node (node (lf 2751668233) (lf 15302418532) (lf 2751668233) (lf 2751668233)) (lf 129205167038635) (lf 990910679573217428) (lf 3309861)) (node (lf 117108257235091) (lf 3959840787) (lf 6510338139) (lf 3539287)) (node (lf 51129237069845) (lf 12953428125) (lf 1941613) (lf 12080701492)) (node (lf 29140078338053) (lf 1477229061658411016) (lf 16846250171) (lf 16644374568))) (node (node (node (lf 9961593105864873607174) (lf 125358553464916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 6510288981) (lf 3391797)) (node (lf 7822230220957885309074) (lf 99517749035156) (lf 141302345474209) (lf 3359079)) (node (lf 12819095703) (lf 4362592303) (lf 1135037413930598604) (lf 15301640199)) (node (lf 125905424130181) (lf 7315529805) (lf 1153060609606910172) (lf 102266661453876)))) (node (node (node (node (lf 1335443) (lf 16644489270) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 1712209) (lf 3391749)) (node (lf 11879587985) (lf 3288719405) (lf 1810525) (lf 3473729)) (node (lf 1677910025) (lf 3691421737) (lf 1603340847750348836) (lf 3506547)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 2023603) (lf 16644243480))) (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (lf 1044931881915957384) (lf 981901281160872082) (lf 3424531)) (node (lf 29139004465171) (lf 97318390276241) (lf 139103053766869) (lf 3490125)) (node (lf 32437539397651) (lf 12953542829) (lf 136904835899561) (lf 3473791)) (node (lf 11476983971) (lf 6778626117) (lf 1024123) (lf 94569274638376))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 1053937981860438178) (lf 188022797303890) (lf 3260711)) (node (lf 86321931657349) (lf 12148170899) (lf 778271) (lf 3375457)) (node (lf 10537361557) (lf 16980025517) (lf 8389501029) (lf 12483354682)) (node (lf 88255274378863047984037892) (lf 1679555) (lf 1711436586065690716) (lf 102266124582956))) (node (node (node (lf 1695889) (lf 16644833376) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 136904298930389) (lf 3522869)) (node (lf 1677910035) (lf 4228309015) (lf 9445746397716005126304) (lf 3506535)) (node (lf 18144022470681) (lf 4228341791) (lf 16040706222) (lf 16912449543)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 25636356158) (lf 12080242740)))) (node (node (node (node (lf 1089541) (lf 13087752250) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 663569) (lf 3482023)) (node (lf 1543675923) (lf 3288703017) (lf 68725718605853) (lf 3408201)) (node (lf 119307280507029) (lf 3691323417) (lf 130307766132933) (lf 3219847)) (node (lf 106113677861009) (lf 141300197744817) (lf 1859795) (lf 98966515908636))) (node (node (node (lf 1237127) (lf 138551351017536) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 12544182333624451366932) (lf 3326231)) (node (lf 46730922074117) (lf 864788446912544912) (lf 123709890928797) (lf 3473749)) (node (lf 87421711769747) (lf 12550840477) (lf 1925227) (lf 10201653272)) (node (lf 1351717) (lf 125908377247941) (lf 1007723) (lf 105564391079976))) (node (node (node (lf 1155085) (lf 15034081376) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 188022797254678) (lf 3309867)) (node (lf 117108257235077) (lf 12550824099) (lf 1843297) (lf 3490145)) (node (lf 2214846491) (lf 1135012671697354924) (lf 8389500973) (lf 1597575)) (node (lf 99517413499043) (lf 1925327) (lf 208915598770268) (lf 11543371820))) (node (node (node (lf 1695903) (lf 16913465468) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 123159866671256) (lf 3211577)) (node (lf 84022336846697872777953286) (lf 100617327796375) (lf 827491) (lf 3457387)) (node (lf 35736342732825) (lf 106115691405495) (lf 24696717360) (lf 94568200896536)) (node (lf 3154452519) (lf 14832738501) (lf 141304224555201) (lf 125356405981236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 8707854109071898083468) (lf 3195139)) (node (lf 5435957257) (lf 11745452199) (lf 6241869851) (lf 3391803)) (node (lf 711652314142883974) (lf 855784546461073558) (lf 15772459235) (lf 3457393)) (node (lf 53330676293657) (lf 105015911309487) (lf 811091) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 125356808634426) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 6107603027) (lf 3211529)) (node (lf 10403094675) (lf 3288670225) (lf 68725718556749) (lf 3162443)) (node (lf 720660063086346376) (lf 1405152774043533336) (lf 1044961022799544484) (lf 3473789)) (node (lf 8265006124671624773776) (lf 680003) (lf 136905775456473) (lf 13087506460))) (node (node (node (lf 2751537157) (lf 15033172035) (lf 2751537157) (lf 2751537157)) (lf 96218878664867) (lf 121510599237829) (lf 3178785)) (node (lf 46732801122309) (lf 3557187603) (lf 139103053717661) (lf 3424599)) (node (lf 981886983952621714) (lf 12953493677) (lf 16040943787) (lf 11543085063)) (node (lf 24741763391493) (lf 180325813190724) (lf 16980599019) (lf 116559507521576))) (node (node (node (lf 774704907479523460) (lf 16912449615) (lf 774704907479523460) (lf 774704907479523460)) (lf 11068532859376786292772) (lf 794713) (lf 3522863)) (node (lf 117110136283269) (lf 1387137825643986964) (lf 12986944727638820388896) (lf 3424613)) (node (lf 10805829783) (lf 35738356244535) (lf 139104127590605) (lf 14228185172)) (node (lf 125905692598437) (lf 1679437) (lf 17249050861) (lf 16644407340)))) (node (node (node (node (lf 1597573) (lf 116560447045686) (lf 1597573) (lf 1597573)) (lf 783718705347707014) (lf 1712335) (lf 3293443)) (node (lf 10805715081) (lf 16040583343) (lf 16846135515) (lf 3350935)) (node (lf 13745439023113) (lf 1107989974220062870) (lf 1603340847750594628) (lf 3391859)) (node (lf 106113677910169) (lf 1581121) (lf 2056439) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 14698586323) (lf 3244303)) (node (lf 1220629) (lf 106114751783085) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 972865490711117960) (lf 12819325099) (lf 24025776166) (lf 3383707)) (node (lf 2886000675) (lf 1859779) (lf 136905708339416) (lf 125354795368476))) (node (node (node (lf 79790579942186610048679940) (lf 2031683) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 972894631594852500) (lf 3326245)) (node (lf 99516339626131) (lf 12282405043) (lf 794719) (lf 3359067)) (node (lf 10478164982626875818004) (lf 16980123821) (lf 7315742821) (lf 12214255623)) (node (lf 55528894341157) (lf 876621) (lf 16846119099) (lf 138549740404776))) (node (node (node (lf 1187975) (lf 16644735060) (lf 1187975) (lf 1187975)) (lf 15906218155) (lf 53332287332377) (lf 3424565)) (node (lf 7822230220957683957892) (lf 1499191) (lf 9445746397716005191888) (lf 3408231)) (node (lf 14966579351) (lf 4362592287) (lf 1067481769849749676) (lf 15301927012)) (node (lf 99517413499013) (lf 6241755205) (lf 25636585566) (lf 105565196386356)))) (node (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (lf 2751782949) (lf 663629) (lf 3416479)) (node (lf 14027202705) (lf 3288719401) (lf 53332555816989) (lf 3522881)) (node (lf 84628054144109948558278664) (lf 3691421721) (lf 130307766132963) (lf 3252619)) (node (lf 106113677893785) (lf 12953575601) (lf 2056419) (lf 138548666662936))) (node (node (node (lf 188423) (lf 123158187999296) (lf 188423) (lf 188423)) (lf 1044931881915941000) (lf 1744981) (lf 3522835)) (node (lf 46732801122323) (lf 106114751766673) (lf 121510733455517) (lf 3375445)) (node (lf 50031738724379) (lf 12953542813) (lf 16644907236) (lf 3506559)) (node (lf 12013854883) (lf 6778691653) (lf 8389615723) (lf 98967321215016))) (node (node (node (lf 92919001391241) (lf 14227767375) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 1540282755513466902) (lf 3375401)) (node (lf 99516339658901) (lf 12550856883) (lf 123710025195679) (lf 3408225)) (node (lf 14832345237) (lf 16980025501) (lf 7315693645) (lf 12885426183)) (node (lf 95119098552483) (lf 1794253) (lf 208915598884972) (lf 105564659515436))) (node (node (node (lf 1302663) (lf 138553498501216) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 123709622493337) (lf 3424567)) (node (lf 2080579607) (lf 3691307031) (lf 9445746397715736690848) (lf 3539303)) (node (lf 35736342749213) (lf 4228309039) (lf 7315529777) (lf 16912539772)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 210014908956734) (lf 13893009460)))) (node (node (node (node (lf 4630683653) (lf 12482895930) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 6510223377) (lf 3490053)) (node (lf 1812127763) (lf 35737416605713) (lf 68725987057749) (lf 3424585)) (node (lf 88520954929289) (lf 4362510377) (lf 130307766132901) (lf 3375485)) (node (lf 123705863905425) (lf 17248559281) (lf 1859763) (lf 100066027552796))) (node (node (node (lf 1368199) (lf 1695811) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 12544200348022960848916) (lf 3490073)) (node (lf 46732801155093) (lf 1466419) (lf 139103322218701) (lf 3490133)) (node (lf 102815008792731) (lf 16980074677) (lf 7315742763) (lf 10469212167)) (node (lf 29140078338083) (lf 125907840311429) (lf 1007707) (lf 11274838056))) (node (node (node (lf 24740957921293) (lf 15301640271) (lf 24740957921293) (lf 24740957921293)) (lf 26941055131685) (lf 1777753) (lf 3326251)) (node (lf 117110136316053) (lf 12550824083) (lf 53332690051153) (lf 3514795)) (node (lf 2080595991) (lf 1135012671697289372) (lf 7315497005) (lf 1695751)) (node (lf 125905692565667) (lf 1794243) (lf 141304224768237) (lf 13892943916))) (node (node (lf 1695919) (lf 11142112670088899674150) (lf 136354006204568) (lf 3277113)) (node (lf 87421443301523) (lf 105015642742935) (lf 7181475939) (lf 3285391)) (node (lf 53328528777241) (lf 106115691405487) (lf 202317387923504) (lf 98966247473176)) (node (lf 3691323431) (lf 15906480325) (lf 141303956119745) (lf 16644472884))))) (node (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 1695823) (lf 3227907)) (node (lf 5436088337) (lf 12819226795) (lf 6376087635) (lf 3440955)) (node (lf 819742003801809030) (lf 1107989974220161190) (lf 15369789603) (lf 3482023)) (node (lf 87046200935750735069642768) (lf 105015911309471) (lf 811059) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 16644522042) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 5704933395) (lf 3178765)) (node (lf 10403111059) (lf 4362477585) (lf 51132995575837) (lf 3195211)) (node (lf 972865490711134356) (lf 1531963) (lf 1062975421309026468) (lf 3506557)) (node (lf 1335331) (lf 811075) (lf 141303956185305) (lf 13892812828))) (node (node (node (lf 1677860873) (lf 15033983072) (lf 1677860873) (lf 1677860873)) (lf 102815948431523) (lf 119311307415701) (lf 3211553)) (node (lf 86321931657363) (lf 3959873587) (lf 9298154428528259072156) (lf 3473751)) (node (lf 1286173) (lf 12953493661) (lf 15772442795) (lf 11543830572)) (node (lf 55528357437477) (lf 180325813092360) (lf 16980599003) (lf 123156577386536))) (node (node (node (lf 918820095555379332) (lf 16913129596) (lf 918820095555379332) (lf 918820095555379332)) (lf 11068532859376786292748) (lf 6510288921) (lf 3178801)) (node (lf 6641530511650192507012) (lf 12148170917) (lf 141302345474265) (lf 3457381)) (node (lf 12819112095) (lf 4362592315) (lf 139104127590573) (lf 15033171975)) (node (lf 99517145063557) (lf 5436448837) (lf 17249050845) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 819750800901554310) (lf 1827023) (lf 3326211)) (node (lf 11879456905) (lf 8781505959783715651750) (lf 16846151899) (lf 3375425)) (node (lf 1677910037) (lf 9076653868811560468630) (lf 1603340847750594596) (lf 3424627)) (node (lf 123705863954585) (lf 4362592305) (lf 2023651) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 12885549120) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 14295916691) (lf 3260687)) (node (lf 15944596496403) (lf 106114751783081) (lf 123709890978005) (lf 3342667)) (node (lf 1269787) (lf 9224227823600260169882) (lf 24025776166) (lf 3408255)) (node (lf 11208532131) (lf 1613893) (lf 140754200363224) (lf 16644276252))) (node (node (node (lf 84122371432581) (lf 2031811) (lf 84122371432581) (lf 84122371432581)) (lf 129204361715875) (lf 990909030104334484) (lf 3211559)) (node (lf 117108525670547) (lf 12550840499) (lf 6510338079) (lf 3277149)) (node (lf 10478164982626875768844) (lf 16980123805) (lf 8389501035) (lf 12214919222)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 1135045110511911098) (lf 98967589650476))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 5973385241) (lf 3473717)) (node (lf 7822230220957885309060) (lf 3691405351) (lf 8302034753247350751392) (lf 3424615)) (node (lf 14966841503) (lf 4228341815) (lf 1135037413930401964) (lf 2031623)) (node (lf 125906229502117) (lf 7315628109) (lf 25636585534) (lf 12080144436)))) (node (node (node (node (lf 1597603) (lf 105565599039546) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 794705) (lf 3449251)) (node (lf 7674638256168252833928) (lf 4362477615) (lf 68725718605909) (lf 3547567)) (node (lf 88520954929301) (lf 4362526761) (lf 128108474425541) (lf 3449251)) (node (lf 123705863938201) (lf 12953575585) (lf 2056403) (lf 92369446043676))) (node (node (node (lf 319495) (lf 125357211287616) (lf 319495) (lf 319495)) (lf 1400875) (lf 12544200349672429731908) (lf 3211543)) (node (lf 29139004497941) (lf 106114751733905) (lf 123709890928845) (lf 3391829)) (node (lf 50031738707987) (lf 16980123835) (lf 15638233256) (lf 3539327)) (node (lf 15235080355) (lf 5704818693) (lf 8389615707) (lf 100066832859176))) (node (node (node (lf 684626317392527492) (lf 14228774996) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053944578930204834) (lf 188022394601494) (lf 3195179)) (node (lf 117108525703317) (lf 12282388643) (lf 123160269275294) (lf 3440993)) (node (lf 8117288054694580748428) (lf 16979959965) (lf 7315693613) (lf 12886007872)) (node (lf 99517145063587) (lf 1925325) (lf 208915598884956) (lf 11543273516))) (node (node (node (lf 1433735) (lf 16644866148) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 136903762026649) (lf 3473719)) (node (lf 3691192343) (lf 11437260579116744491030) (lf 9445746396616225063072) (lf 3391851)) (node (lf 53328528793629) (lf 4228309023) (lf 24696946768) (lf 85772107743256)) (node (lf 1368103) (lf 14832771277) (lf 141304224751841) (lf 116560312827956)))) (node (node (node (node (lf 4630814725) (lf 13893058618) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 114912791199888) (lf 3514795)) (node (lf 5570256915) (lf 4362477613) (lf 53332555767837) (lf 3457353)) (node (lf 119307817394327) (lf 4362510361) (lf 128108474179749) (lf 3391869)) (node (lf 123708011454617) (lf 17248559265) (lf 1728691) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 12544200349672429617172) (lf 3522841)) (node (lf 29139004465157) (lf 3691421747) (lf 139103322218653) (lf 3539285)) (node (lf 102815008776339) (lf 12550774941) (lf 13355992207901063921706) (lf 10470088732)) (node (lf 55528357404707) (lf 125908377182341) (lf 1007675) (lf 13087604776))) (node (node (node (lf 24740957888517) (lf 15302516836) (lf 24740957888517) (lf 24740957888517)) (lf 59926403964965) (lf 6510288981) (lf 3375405)) (node (lf 99516339626117) (lf 1482805) (lf 12986944728738600517712) (lf 3539297)) (node (lf 6375596059) (lf 1135009372759752860) (lf 68726792429613) (lf 1105999)) (node (lf 125906229436579) (lf 1925315) (lf 17249050875) (lf 116559775957036))) (node (node (lf 927837191354318982) (lf 11879702699) (lf 136354476007576) (lf 3309881)) (node (lf 100615582834835) (lf 135802505322663) (lf 6778806307) (lf 3375473)) (node (lf 35736342732817) (lf 106115691405471) (lf 1007715) (lf 100065759117336)) (node (lf 3691307043) (lf 13758931085) (lf 141304157634752) (lf 138550545711156))))) (node (node (node (node (node (lf 1204357) (lf 12214460470) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 663631) (lf 3252619)) (node (lf 5436219409) (lf 12819226791) (lf 6376087579) (lf 3522875)) (node (lf 819742003734659206) (lf 1107989974220161174) (lf 15772442787) (lf 3506545)) (node (lf 87046201075363972919787536) (lf 864796144299262110) (lf 679987) (lf 10201194520))) (node (node (node (lf 13221568645) (lf 138550948364346) (lf 13221568645) (lf 13221568645)) (lf 128104447402121) (lf 745555) (lf 3162383)) (node (lf 14161207443) (lf 91880723694654925561987088) (lf 68725718556701) (lf 3244363)) (node (lf 972861642219094152) (lf 11585104751532957909034) (lf 1062977070777794724) (lf 3539325)) (node (lf 2617548835) (lf 1614019) (lf 140754200477928) (lf 116558702215196))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 129204227498147) (lf 990910679573217476) (lf 3277089)) (node (lf 99516071190675) (lf 3959840803) (lf 1826911) (lf 3490135)) (node (lf 51129505521691) (lf 16980123829) (lf 9224444023324234498218) (lf 12080021511)) (node (lf 55528894308389) (lf 180325813190664) (lf 16980598971) (lf 125355600674856))) (node (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (lf 11068532859376786243596) (lf 729113) (lf 3375413)) (node (lf 7822122132367603810436) (lf 12148056213) (lf 123709890961569) (lf 3506533)) (node (lf 10671579287) (lf 4362592311) (lf 130307497500845) (lf 15033491552)) (node (lf 125906229469349) (lf 6241787981) (lf 16980484317) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 125356540198966) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1958095) (lf 3350935)) (node (lf 14026940553) (lf 1450033) (lf 9224371956933029675162) (lf 3408193)) (node (lf 2214797335) (lf 4362526773) (lf 1603336999258325028) (lf 3473779)) (node (lf 123708011454623) (lf 4362592289) (lf 2023635) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 13893107776) (lf 13221798021) (lf 13221798021)) (lf 1044928033423917192) (lf 14698569875) (lf 3326223)) (node (lf 46730922074131) (lf 106114751766697) (lf 139103322218715) (lf 3440973)) (node (lf 32437673631771) (lf 12953542837) (lf 2932774) (lf 3441023)) (node (lf 11476967587) (lf 5704884293) (lf 2056315) (lf 138548935098396))) (node (node (node (lf 92918464454789) (lf 16912449603) (lf 92918464454789) (lf 92918464454789)) (lf 129205167022243) (lf 990910679573102740) (lf 3227943)) (node (lf 117110136283283) (lf 12148170915) (lf 778331) (lf 3318163)) (node (lf 10805813403) (lf 12148121757) (lf 7315742765) (lf 12482723847)) (node (lf 88253503491431971867082756) (lf 1695949) (lf 2072701) (lf 100067101294636))) (node (node (node (lf 1433745) (lf 125359358771296) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 6510288921) (lf 3506485)) (node (lf 1237015) (lf 4228309031) (lf 9445746397716005191840) (lf 3457383)) (node (lf 1318945) (lf 4228341807) (lf 16040935630) (lf 2031751)) (node (lf 125905692565637) (lf 7315496973) (lf 210014908956734) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 12482797626) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670247) (lf 6510223377) (lf 3457285)) (node (lf 1204243) (lf 35737416605737) (lf 51133398294557) (lf 3375433)) (node (lf 84122774184073) (lf 4362526745) (lf 130307497681061) (lf 3187075)) (node (lf 123708011454621) (lf 17248559295) (lf 2056371) (lf 94568469331996))) (node (node (node (lf 1122439) (lf 16644571200) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 12544200349672429731860) (lf 3277079)) (node (lf 46731190542357) (lf 797232803100295312) (lf 139103322218709) (lf 3424597)) (node (lf 10404368998033204142098) (lf 12550840493) (lf 16644907176) (lf 10200743943)) (node (lf 8338730055520019054755) (lf 6778560517) (lf 8389615675) (lf 102265856147496))) (node (node (node (lf 756683911430455428) (lf 15033172047) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053944579064422562) (lf 188022797303830) (lf 3244331)) (node (lf 99516071190661) (lf 12282388627) (lf 122610177917086) (lf 3473761)) (node (lf 1302559) (lf 864793395117523100) (lf 8389501005) (lf 1105987)) (node (lf 125905424130211) (lf 1794255) (lf 1711436586065690716) (lf 13087637548))) (node (node (node (lf 1433759) (lf 138553766936676) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 136904298930329) (lf 3522871)) (node (lf 3691175955) (lf 105015642841255) (lf 1859683) (lf 3441003)) (node (lf 53328528793625) (lf 96111964126363120197550110) (lf 24696946736) (lf 92369177608216)) (node (lf 2751782947) (lf 15906513101) (lf 141304224751809) (lf 123157382692916)))) (node (node (node (node (lf 78582687194285503361908741) (lf 116560715481146) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 92919941079177) (lf 1728595) (lf 3547567)) (node (lf 82814444134824463330082835) (lf 3288702993) (lf 53332555702301) (lf 3490121)) (node (lf 119307280507017) (lf 3557105689) (lf 1062977070778040516) (lf 3416479)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 1126035161941164210) (lf 105563585773596))) (node (node (node (lf 1140924421) (lf 14227767363) (lf 1140924421) (lf 1140924421)) (lf 10994736874783114616866) (lf 121510330785989) (lf 3326235)) (node (lf 46731190509573) (lf 3959857203) (lf 139103053717709) (lf 3359063)) (node (lf 981871590655615122) (lf 16980074669) (lf 16846266603) (lf 11274616839)) (node (lf 55528894275619) (lf 954875284410613892) (lf 8255266875) (lf 11274936360))) (node (node (node (lf 42334217805837) (lf 2031695) (lf 42334217805837) (lf 42334217805837)) (lf 59926672416805) (lf 729173) (lf 3440941)) (node (lf 117108525670533) (lf 3557187605) (lf 12986944728738600517664) (lf 3375461)) (node (lf 6375858207) (lf 1135012671294636188) (lf 139104127639781) (lf 1695879)) (node (lf 99517413531813) (lf 1925339) (lf 16980599021) (lf 123156845821996))) (node (node (lf 1187857) (lf 11879702695) (lf 1794139) (lf 3326265)) (node (lf 100615985504407) (lf 135802505322647) (lf 876643) (lf 3408241)) (node (lf 53328528777233) (lf 106115691372719) (lf 1007699) (lf 102264782405656)) (node (lf 3691372583) (lf 15906611405) (lf 141304157438144) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xefa02bc03700ad015601b8054883b102c20e41038072040a083c039020d041601c81048adf0a0c450420b8076082a106c03b041910c61d4843087830e9c1e0440f881e15ba2b8c40f0ae1135e20684d689ab103426a49dd881a102c4ee49e3882215e2344c99d0ba918b6316806886ef1a241bb49e18b1a1492301c6030005013e027822a93bf1a0c38f872c93bb13b442c46878d2a1a1a340c72b0d01244e048891293b714140db49d98b0a1432384c72b0e11196e12381b686fb08fc1e6837d0cb5275e4cb85d48e2f161c03e82d3007200ec1814587903a161a321c4d1099e2372313c0690c4e1c5c32149d583c6149a1c4c06f00da0e224e9c40d081613ca4e8c1fb0a5d1bee2d885d4898b0f3c1eb84c48d131a24034462d8df618b24e7c36d104127362658820933310844cc493f860e0c1407f893e93970e041bf807c92130ad4484409580a602524e4c42108a9161e3a8807c85bf161c16f8438938f07a429049c5857e0b8a264c427099211424e1c5b10bdd27061e18451137f1afc34b49bd912a1c6a4ddc8950ca526e649485aa936f16dc25085d48d5b1ab41e649b58bfe16a24d9c58f088d26c6261844892230c241838287122126be181821f05d126b64cf894b0ba926ae174859d089526a62c085850bae269e372850c934b108422f83b30872247428549a3876a14a44d0c4ff0a0222224cfc49b086d26762bf84368d6b1ad41e2871f0d31266e0fa830892df0ecc4b749998bae265e4a58436932b174c4c9c8cb0af5264610288da8ccb14c429142b385660aac03e42a7854e1994034498f8dca142a492c17b09c51b9649286e4931b11bc45b49158b1611c42fd85a88c77245431d463d8aa2174a30fc61f0c7918a63148068931713e4294498986c20e7a4c3c58b130b17dc2d348938b2e162c00880a111260c24143830693070ff4292498181de0d8418346a78d4e0f324bfc3b30a2125f61d988fe92f7078c290497988ee16a24bbc0bb0871046e08d822a9117158c29046a9840a0c12335c3b90a4918261e686090d5118662c98503111617a230ac66b0cda185430c87210dca175c2be850c92e725840f4897292eb0b2c1844973845e148429183fb004e0efa453c18d114d25c620a83c692df13e4285496d80de0acc1c4839e92d714342be85d292d3167c196842b02ce04fa4b3c4cb0af2114437e86bf8e561afa4b2c199056a0e7a344c62d0df61a224b1c53103d208ba4b0c1e9077a148a456c8ad0d01257e21584468d47036422546018c021a8c1e6495d899617c24adc4f90a1925662d885d28d770afc17186bb0ba5255e210845281070f1404183c292ab13e429549538b7a0c9a4a8c7fb038e21d24a7c193032a20ca4a6c58b0b55252e39086b78e2a1ada352c6a5079925260f382e88c27184c35a84388c73074c115460f8c720f341bec60f0d590dee1bd837c8e53132c2f7415182a20cb2310c5bd0996188439485ee928f081c1c18302928b16642244943917a1c6a470c231035a08ca374c8e10dd125061bc8306927f081c03e493d88ea24f2448c4f9112124f606a8126927716842d549398aca148249bc3fb07f217a249ac47711e924ce2d8855d0ba524c6253892f8b6e1752496c45b11fd24ae44b850e9253163429049278b1a148a492c7050e45248e10282d5061124860ce84770251247e287890b92161b92448c8910a1d0df61be807c923b1b9438286b89237081c487c90f06fe24662c8830a922f081416a8302922b1b6c3924913850224460b2807c921f0dfc181490d855a081c118490b85c6186433646418c3e1902330c7050cc12426156807c920f15ec28886ff0dc31c7c3704905868e21e2481c42b089124062d885ec91ff108421c48fd894e175a32fc66b0e2a197a466c8cd0d6923ee15781df045523e60f1822a8cab1c6432a48f78dc2184c37f857a9083210400b48f58bea16b2479c5f70b5923c63b1885500f91b8e38a86e2903320643a8801691df20d40ce886e91db1fac3fe85f70ff5194637d865091d716842d448e98a6216b2457c8af0721239e2f588e5917a1b42471c58b0b51238639586fc91bf0db42f748dd80d20f3431487190d49236e182830902d2040a46cc59105d1235e25c844891ab11c425b84488db31b6c36c48d38b4a147422548d188ea16aa467c4df0e3b1c74466c71f0da5232e44d86fe919318643818576918f15dc2f588c5917a1bf2461c5ed115f22bc39446ed8e2a1bb233bc61f0ced23062988520917f12740c084de917b1cac39448bb8dda1c5439748b985960c1a45bc4cb09bd22d626385ea8ce71cbc38a86729167114c458c72f0d871c5436148af8e561a32338c61f0ce122b6395871a9157032421684489153129c2ea48a7833601f2384c7090b11229624885d08c5f01a4307862e9147128426f48a18362083244fc3ad08711aee44287208c3b187435d489d884210da347c68f11371c7c38e489988ea16a244bc6df112b1cac3744893802e082c05083088c0f000c03486030e3218a2302c0030c0e1812448c66d111f1c1437246938c3e1a4a446c71f0d69222e25784bb07c1222600183cd0c0a1c4c3534887896e17a2442c6150cd5220e2db85d28cd31c7c33446658c4e1c5c33248819046207c1d9843487bb0f7400b487f83fe14aa43ec30f0ff521ee18783170ef5) (q (ReplayFast.packedGroup 6 0x10cc0a2810908da168c363832110720c7c3fe89c901de03d440985a105962a54450830906fe280a2d1c31f0b45250616989408b4728ac3fe804908da218c3b885a30c3e1a822d1c6f10842012423688b7016e218c3b883191526204c2d183430fca2a64077811308aa05bc36086c5017e1a741e38411084203bc22a86c1111a02dc084889d07d6124424b84f102d6040c04b8a9b917214a254cc2cb06122a5e0fa852e95270c644758812916f21cc24e817b08d622dc24e80b715252a561658a6b11420c240d6837f04152a4e369888d11392a46239859d151f12e406a84488ceb1abc33a4a8d805a0f02545c42708522222544c24f036d2a1e16a82d7074d181e07980f10c0d2a162cc844a95070d143ce4a818bd623142ba49bf89de13d4263841108a226fc1e34a7f8aa229f64ac88c991921c8a53dc5510bb1284e509855d14f3223c39185d29197174c465857494ef22542944a65816e129c5328930942715745094a758a16160c21a463f8652026c09bc327065214ec09b863f0d5929ce2ac82991329239e47384dc94e31f7c1a487a894df1e641a487cc94db118447f4a6b85960ba2534c3190642200244ec461113905c609781710295299e23680490aa20ecc2e987210d360f12532c7210d6e10f252bc85714ad1096212843894c70b24212863294c307d41824a5f8d4e13f43024a5d8d2a291c2f64a5b859e1c0a52cc4230869295e3b2884311b929563d4834f0fbd294e1a283430f2d056e0ad832894a3128c2ab85d0949f0b4437b4a4d8a0a1492525c41109d9182e42a860a933703bc4cd4a4985320a843e94a4786ea0dcc3144a458196037440c4481890210dc1f584aa94871f7c0f6886e940f0d1c5034a41880e15e2366c3e707ca10f2304c3a90756167a1f5c43707d610e2255c6090d9a12aa244c4230266125c2408488947f0e8c1d084388903108c2408436947b10242f54a3b8b7a0dbc2f64a318f8228c251cc7310d5e14a251bc6630e5d28d645e8a2e94670e4414e83510f6128c6005801500261b2a517c36513fd28b62de8708912322441714a2b864220e2514c4210c65289e26585ea944b0c7c3fd4a238a9613ec28648c78996231a510c9ff0c4b23142bb460b8016182a300c6010c4928061b08a009437286c2f44a1f8f9e28762d085a69437162c2d349e7905e279a388c00b0e2128661b4836b00d11a8621086a10d921bcc1e383c508a211542948413076a133c07888b8942f158c2af89e8942b16f41b2872893d31fcc4f44a13838a1432508c305061205a4507c0a1020528360c181790f51282e190881494130a1c0d6820a8e0f1b643834a0786a61e7a502c2870415280e10580110012039a500c8bd13ff16f42f649fd8bd627ee4588450920f0a642aa8415120d27e61d9850e93ef136423c49f58dc21bfc2bb49f386321e4a4f8c69b0e0127be34d872e9057002c41547ef80161fba4f6c72f0bd927ae212843693d30054009800b0ddd279e00a801300161bd24f2c3510ff5268e06e80cb0df1224e2aa897e90a3000c32c823e909b08ec444484986a61fca422c5bd0e51210645e85ec907b273426f482b802a004c40c4711802a004c36d460b802a1c420e1c3470f7102fe05f805d076a010c0e1860a900b0d1c3fb47ef802a004c37c47d78bee17d441947bd90f20d1c3fd47a3846e181a3c2c815104e0d1c3f447638a4614843acc3fb077d08e611c89528e7b0d1c41842b780da0ada395c167014a041a38fc59508911c5e14a854d11b90aa615882a90e2d0916169824503a608140db858d06120c1407f838300fa014c158822a81f7032407e80fb02460804029807c8e33140c2cf42db85820b0c30240fb85b610b407d813d01511c562ca844a8e271674226471180261c2a387c4cb13851c3600688928d7716dc35d40178ece005a382c7730e091c0e39c87028df31dbc37c46f78e9a1bda37ac7550de91bbe3a486ee8e171d8c42046db8e7a1b6a367c76b0d9d1b2e3a086ca8d4b1d1435243e18ebe0f822b7c03b0add1a2e3af868a87c31d641f04015802a0f82005c00b07c1004e00983e0802f211400b470590a2005a381c785002d1be642680168def201400b46f59056005a377c7ef002d1b6e3d180168d9f212400b46cb8f7a005a352c7d7002d1a2e41e801687b70f6c00b43a98752005a1e8c3d1002d0e9e1d3801687570eac00b460d8d16183233fc68b0cfd192e345864a8c7f1a2c31f43cd8d9e0f32001c6cf0005193e389864e8d2b1c6435246038e32180a13dc69504f5027e34a809e8cc71c5433146178e2a185a34dc7150d3518ce38f86328c571c7c315460b8e3e182a341c71f0d05186e36d861a8c231b6c30846c78db61b1a34fc6db0d3d18c63828630803f1c1400f46b18e0a1c0a357c7050ddd1a76382869c89131cac24445898e1e1622355c7110b11198e38685888c671c2c2c4453d8dee14f2318c6f90a7918ae37a853c89131b2c24443f18d5e0fc230dc6b107e10f3635583cc84f7198c13d409f8c66027a30bc631013d01a63158068803f185c00f46118c36007a305c611003d000e30580028c1b183400149a1875e268a4b9c46308a1224e009889292db002c4b9494780da25b245cc3a5134118661d5861884030b4c4a340f9806a0802025c03301f100c6018804a9143168445c43bf874e) (ReplayFast.packedGroup 6 0x1dfc56685a10ea2205c40d80ef014e1c1c557881914d62bfc00c80ab01ba207c218879d06b611fc253817904b210dc35e86b70c3e19043908113029a17542ec806181020fbc03085b30c012c062cc874f0efe0c743f482cb06421edc12f88270b420c1c1b085b10bda1cb444d89590a921544411853103ce148257fc42d15661c1c5354afd815629aa551caa30da52bee2a8899495371c742ec474f953617ec40a85a108ee16ac12f88270b622b343a7881710362b9c41185310f6e0a8453e854d15f2155c4f8864313fa17ac2c18a3893e3011c20c83c713e215e257cc36915ef07e457ac5ed117614ba573c55115cd2bce4de895895e327342d8841511cd026604c804a95df1084410849b139a16c42ea871b0d7e25ca576c5d10e3a137254dc25f104e16c4410825f153617fa574c4910942112406a879c959b2b3422f881e959b2b342d0845b0b56097c41384670efe1d4457485510ab2208c3e885310f6e2bac18d87e895d7036c0f689aa95d3097c4138ae9104614c43db82a114f92ba612f882715cf2564560cac10e352b9626c85fe959b20542fd8acc95c712442ea4ab58dca176254dc4d9099203bc4e68463144e22c422b49ef956a29aa4cfc4a10df5243e2d08ab08993097c413881d0ea213240b7818b033a06640c9882100fa1e742318415121e12840fa84e30da21b4c44a889b0a5a15f42ea44c984be209c4f7845b08ee11d4410881f082a126c00d83c7007a048c05589cd0f09006e12f8827103e126c210874f10361a5c34c86bf112a22344e484c9133e10d404c83af00362a6a4f7c25f104e23ac09485fb007a208423184150b620f1c4f78a2695572aac22b4adf8a0a148c2908563077d2a7620a84e092bb17b42be852886af1b0c39785f084bf097c40a835710422b7c231838f12b9259e44a852e92bb208420a895d153a0e342c1896691670c14184836101de22cc2f84ac5958a147a570c129025602840834adf9042118c4ae4add85420e4256dc59b060d2b4e2dc8ad295b310842284ad792aa208a56ac3c30a52225434b4ad38b762372568c8e509c1257641089cd12b92b3e06c844b004e049a566c463104125764ae87330d8e1cc43578acb88a22b262c18528958f071c4ad4ac5805e0efa561c9cd08a1280e27c8a028daf1b5c2bc4abf882a11a42714aa3911a10da4e0c4f9082a1b762ba86d78dd214a212fc357104210544e0877f06ae20841a6879d02f60d1c3f480b506961f442328821139a138436886dd0dae22f433886b10bd615d42bc858104be0b8a4e0c35710422afc22d8475103e10844e087b7082a0d2c5514a038d821b14370869d0d5e143c1e282150a59270655f8475103e1084501845b06ae208429888230766270255fca030bee0d5c41088eb0ffe273455f87b70a62208c27c846315732ae42944abf86ae20840fd84630a5e2ae637886ed0d8e1cbc228857f144d03b637187010ae903a6074800701d9280e2fb8a1d0ffe0d1c3f48357104223cc4e6834d0f3a280c06080b5103e11d43bf4a0388b60c4c3bf8475103e12743c2c421086e114444686c086af0d5c4118785103e17d42108a0308be27e42a485e909222b0c440435786ae17d41a387e9157214c43db8abf0efe11dc47583110ffd2afe1a3831f0fd12ae62fa8357068e1fa450e88f30ffe11dc55c4a038b161e1440f83570bea0d1c1a687e90f3a03044c385a908ee1dfc501831f0f6d280e2988a9310451e162fa835708e223ac3ff85cf07161e145018ab986261dfa501c4b708e217d40ce889909ea23cc48a858f0bd2111c46a83f70a322a321abc5f506ae205450184770efe169c2d083170ffd280e1ab88f493f313e4210845f13f20ecc248850b11c7247421a435786ae179c471881f0bea152440a89f9104614c43db8321157127e622f842109f20ecc4d2850b0dbe1b9c35f869f08aa11441e183c5098e104408584eb08ee1dfa471c3570bea11c425b85a90b1e111c46a851907f62a321abc5f506ae207c23884b711c617a21abc35713f217d44118421140616a422d84770efe0ecc55f85e90b2e2b0c21c897701560ba43f44ac38d662b0644a898a957f208c25e879d157b02dc5494a038bea208c2c585e9092213e45018a1a95771c2433349f98bea0d5c40a8abb0bd2162c0dc88230bea16a422d84770efe0ecc4fc879d06a60c743f449f9884227e405b8438957706e41ab8823092227e450dc4210866117c44049f98d72223c30cc4f913f10d5e2fa881d0c322aec3db85310a42079c0f18357097a286a55dc5f5102a282c55cc77f12f2168455bc3150ffd2ad606b80c710312ace06780e310312ac623885a88af7127420a8469030215ea557c2cf13212ab629085270b1a11142d54aab8d8e1bc2554c975140a2282553c1e70a620ba42c885a68e0f07940ea88188af7138c383857a954b16842f285a8938310544e689c095471f4414c8966953f076c0f783dc93570ba44d582d1059e2a7a41ec82108b620f2550c59d08912a7e1de83a6827f0cb4199813e8d230e442bd86b10d21265e05b84a7132e24c2347c29d0ab20e4434785d284a30d3c3e941b1850606c41284a9d899614a427086d90de10dfe05b837f0f9614c454cc87715270ecc27c8a2b94da280e53b86b2916f27d4285437f916e0dfc2fd8a2a8b470b2c182437f841e))) (q (ReplayFast.packedGroup 6 0x207c238883d09422082040c01b0ffe132418987e9062e205412f8827120202044ac49018e3622f44804b1784be209c2d8889b0ba62c5600d87ff09920c4c3f4831701022052589c25f104e0a3c0408a7c962311942644aff8aa22562541caff0992097c413889d094e2a0a57fcaff099122ee45d898a961f1c6c4ac4717854a155c38b4b0d95062052585c5fb0b592c0e1d6844695ff02dc5414af180361ffc18c84c895d30ed421c46758cea14b246bc42d11ad2b362f788e509bd2b0e07a89c8956f1cb4370850a916f154445b4a67815e02e430148e7892a2372312c6250bd91d4606a844e89931dfc26487b70ea2208423b8aff00361ffc12f88270b5a17ec40a85b1061e0d9c3f485ab0b1a299c30047518ea2136412f882708c62adc40f84751436163c20a8ae9139a16c44734ab788c6136412f8827084227342d889fc952b13e436e4a678a9215642a887d11046077c2904a1b8a6216aa480c25f1202209a505c19301aa04924dfc58f089526962da85d4910322f4480474f8dd6223421a44c989921dfa2bdc3b5075e22e2264c4c9102a006c55b44c984be209c2bd84c9103e1d3c4108463139a16c44408ae9083e27f2440c57b0992207c3a788809327163c44c48819042118c12f8af1104d1d3e10785fb033a22642c78881095a1d3c095844b004e015c036808f09ae13ca3a7c01b0e9e1ffa440c01b0ffe11243a7c0db06221fa2264c57b00361ffc0fd825f104e108422f84c9104217ec0ce874f0922129c4df84ef0f3a00f40958921018a05ac083474f88be108412f88270b6227f429784c70dd61bc4279888d0d3e104421b83c70e3b02ac01e812a8993117c21084d9099115ee22d847708ea207c21084c989921b1456144c980361ffc0fd80618d5e14ba02cc6af0d71006e12f88270af6208c2d88881102a1d3c3db871d0fd2097c413801b1042105453980608037220440a84c900361dfc3a787b700b216842d4825f104e11c440f8acd14ce20662be89a48af71d3c3db801b0efe1c743f48059143a15ec0ee81ed03e2147440c87d114161c743f48a830e9e1edc14c84c900361dfc02c871d0fd216842d4825f104e286c0558acd152a207c0538471089a20842488415132515ee38e87e90e9e1edc53580ab0af61f4414c8881102a0d143ce8a1b899201642d085a904be209c50d881f08e2208420a84a11325286e264801b0efe097c41384a70bb227be39086b71139220600d877f0e9e0c843db457b8e3a1fa400d877f0e9e1edc1a18a0a8993006c3bf874f0f6e1c743f480811415006e2d0871d0fd201642d4845b04be209c44c8477103e208421084151102208c00d83c3075a13242a485590fa207b452689ee8993016438e87e90b4216a423b88211132207c3a787b71436046406984c90f3a2054150857a9437097c41385a10e3a1fa402c85a908ee208422d8899103e10844408823082a126c3a787b714d607b43e8829913251d3e02c85a10b52097c4138b09104615443a7881f12de1b9c30e8b030efe11dc410849b14352c0e38e87e900b22874584882304be209c2a8874f103e25bc37187210dce187436f86bf076616842d4845b059629b40558a6b04420c242e980ef0afe11523a7c0591612208c2d085a908e21d3c4104aef8b4222624fcc551158d1c7638e881513f2207c02c85a111320c743bf471d93f2207c02c85a104be209c475889908e21dfc4108aef0fa20d243ce84a102f61c72577c9f9103e016447584711042287412f88270b62105457f8a730f6d1c76238871c93f3016458189f910462c243db8aef08ee0c7c3bf4b098b422c1e29885a695df097c57788269327264c2ec49f984be209c2a88b0308b60164210888113f22082440c3b30aa21424219849b11021ae435b888f0e42142c2be85d0960b124437d4b0380b223aa580c6e30e42256257fc25f104e14c45738822884f109c26789fc959b02ec05b8a830fd129162a68a4495670a5438b88dd148b16cc2e949c18b6217aa4d6c4cb1147228c38d49578842126c4d648cf919e1752451c8bd0bd51c7612f88270b6220f438e85d49037008c015822e902f009c017822e8ea3208c3a7c25f104e1c962a889c08a8b14c40f1822c80b3097c4138059102a16c42fd88210e9e1dfc56685450fd20c7c3db8a270e5a1ccc44d869f0e4a15642a887d110460abc29881e3046600f44b8472584be2564413454584be209c02c88150b6217ec4e688210e9e1dfc56680810ba61c9436c83450f3a095e0bd88a28103097c413855900c30d0c3e840598e9e1dfc2d0825f104e0e2c18e83210fd21edc165808100c20c241838205040e2bfc1b08a6b01562acc522881f0f3a0d6c2538179113a1af435b86930c821c841c8814d0baa176414780590b5e15242cf826f0a8a095a030c74f0efe0c843db831d0fd2097c413838b159a205c40d80ef0ea2081457f8a6b01562acc52280a1103e1e741ad80e7094e05e412c8019113a1acc35e86b70d7e187c320872112ae044c0a5814d0baa1764243806095ff1d3c3bf83210f6e0c743f4825f104e06e40ef81e70fa2208c2ae84f904be209c4d389588ea31d3c165825f104e16843a888db060a02841b08a6b03be079c3e888230aba1c1e2d8860192b20fbe420871a81031d3c3bf831d0fd20c843db8b01083e097c413838b0e9e) (q (ReplayFast.packedGroup 6 0x1f720bbc177153903b62aa80ed15a1243603b891b121a001c08148db9536236a486c06f00aa2432581cb1100aa08ba56ac2d3040e0e0c1824ad1839615544ad4aa7855e151253dc7fb062620423acc313063e1ed2135c57304d61ce45c9875915062e323acc98b0dd61bc4370889b0d3e1b1c3ac8b8b14f611c42d48aa70b1e2c0a53dc491096e29ec5bc4aa788ce13e456a83c50822044422b84c709d6142c25b855116f11d6623383b316591ce629888e9160e079c553858d14be148c29084450eb109ae2b9826b0012079439c8b930a62297c174859b0a4625b401388ba94bf0024011881b117708cc13f820c8e7315cc13588bb0e72006a45dc1e5059a0ba419d833901c62de45d18b8b0b62154431e846d14be1c8239cc739100222ec51747398b7a0db4348c8bb0bd909ae2b987390d222b4413585fe96d322ec4ff4b298b620bd42e9426b84d62e4c5738b78928706e45ba426b96f216c42b9853103ce2ca45d1826b059a0cdc1748943019e2e2c2368b5892872de43e985590ae60b341748ba30b622004416875310521bd40738505155a148c1fd83ad08ce15b42138539151207d429786eb0de21bb444d869f0e5e176404184a914b909ae2b98b2917462de4400873900360db44a184711356033c37a826b06b5250e5c5867392620bd64a189fe84d70b141b68573059e1414290826b036e07d407a89ff0ce60bd2594c0cb0dea0b3c28282e90a461484070875895a315cc39c86910fae105423788010ae60cec503801b02f616f41b684cb15a21ca2348c691175617fc5c6835106762ca45b4801a975717d45bc8ba9172614c45d58b8b08e226ac556854910812eae298831708da21042a485590a4e1f3c1d68337069e006c5328ba2975315444204691862e06e40f381df17262ca43e785550d222e342fa8b0116f11a4626c86910bfe2e9e1b28ba58676006a599cb330e592e8e3cd83170f3d264600889909743079453580230465105e20b84e0973f07940718a6a973b0ec41db88888e731d543a683170e712e6e4178789062e20225ccc3b309f22cb42964b97861205a41824b2d8dd61bc444686c714da04344e44b2b965a1e222b9cb2b0ae61e025cac02d077d2e4e41a8317101d2e463c9831310252d3e3d580dd169d297e37186b7076602dc52f4b8f88aa1aae36386aa8a7b08ec29e4b8d901a0c5c4194b8b90160c5c4184b89804e08aa5c3c6c70dcd1a460c184150d2119d633a82f4921715540e5890b12b52aae07a8aab0a51138e237841509c529d62eb87210d6e1b8c53a4b8583960b8a5c1c34b0ef12e062168b710b3a0ba25b8c1d503ca0ea2260c961077a2dc428184c10966002a5bfc89b092217625bec44b08920eb42488ab50a152dee225844907f20f0259ecb3d0ff92a6e01c803b0611032e16880cb05d1138e0bd84a11536138a5bcc813062e20e25bbc22d16220ae25bac55114f221ea5b9c22d004a08c24c8c2d513211aa616a86a896e3258406f859908992dbe21680a108992db6050830696d71fdc18e88328dd31ba42bb4b69942a1cd4349836503060e425b3c55912b12c960528b2496cb2cd43fa4b638aa22d6c2bb83610dfa0c1444a81f512a92d863fc831d10692d7e319872d144d2d761b485ec89bf060424e84de96a30d4c5a881810ee92d6e2d885510c4922c645885ea96b310845a94b5794fe203a5aacb0110692d4e05b84a713ad283619d835300362834461c5bd06ca230c1c84b518676006c50a8365115d2d3e36780cb0f55233e1c788ce92af11744ab8a6a969b20c414e87dc969720d414e87e096031544580887a93df129c4f785d4969320c42fb886c968f0db44ff4b458fae21ca594c31716512d0e40583130fe92d063fb8b3f8626203259ac31d10612a8e2d884cb166921ee2a8895a89bf2a8c26f457390f61df226ec5b10996289c396873311361b642e8857309b9255e0558956967b0c7441c4a37946e17b259dc5590f9d26f64de85d096731fcc1898808965b1fcc18e882e96572cac596880096570c745954b378dde0c7437a463b8c76044a59ac4a102f6233a599c89b12652cc638d889512a92cbe162836d05e92bce2a88af312a92cb63f583130f012cae43d87e696530a743e74b27866e006a412c33b068e20941b28836964b059c0814b2380ae04a2590c125004604a2420c5b112b229f438d838d108127664ec82e2963f2c743dc831d0eed2c7618d831f0f012c6e58c87b9061e1ed258cc31b162f0c444004b158f8611743e24b13894e2272588c22d011a08ba578c0c1016a1e2a56bc181099616c448cc4a1119d1c463d28710860724641814ab98dda1cbc37886c708a215fc2f54a8388c6132c55c857d0b0627f24c1c8610abe158c3f744018802260a217c42f0146123a52fc4390b06142a4e6c1f50455269e20a84dc89f713ec52f430b856a0ab44e5807d01fe0c2a4d2c9a71265126624c89a4920303fc094483d8256058c09344c98c9e01a212fc0b10c05095e0e385108103209400dc01b0ffe132418987e9062e2054589801b0ffe02041778af10f6e2c5c37582570a622b5a12bc01b0ffe132418b881501020d8458b86d304be209c2d88b150ba61c8435b883d0bf6208458883130fd20d143ce89cd04ad20f600d87ff09920c4c3f48317102a097c41385ad073e0d140b7879d1506) (ReplayFast.packedGroup 6 0x36c5cd40718f8201c4430853101ba1fcc41581e714be16ac03d822f0242015203dc7c10a6216ac0f38a5f00f60f3c10681b50a4611141df4b778f8214c403d83d9079e15b45bb8bf704191f0620287c090571fcc415885d10c2250e20287c103ce14c4174859b059e0b44601896d0d1520ae4158c29103920ae2d887f3059a10143e0882b12922172415c7f3059a250c17440dd8fe60f641eb83cf01ba20ac19b89ef8fb61c4614e8c1e81bb30042e7838b0fe60c94614885d18561e2416584050f82079c17480ab0b620f5c1ec83cf01ba08145ff871113de1a2c0718b9d10a927be05585b10fe6033c4f7885497ff032c5ff40dd871630ac16584050f82079c174807b07b20c240508c27069e037412989db0d15309e16584050f82079c174838b06b630b4613881a985b0b2c20287c103ce01c43458505036e09a402a822a98570b2c20287c103ce0ba406b80d3018e0d6c34582050a0a06dc1848269022e08aa614c5b10aa2174c530ca350e351fce530881d0fe628ba595c5a10bfe2c1a530cb2b06c20d9c40482d3185221742a889590e36218444a85a114c22552614c4050f8230a44ac871b10c2168450d830708b603bc5d64c29880a1f042a485590fb6078c61489290a4e30ac1c585cf080a1f042ff8b0910c130ae20287c100f20f3c4308a1b060e11dc2388103000e0efa614c4050f82309e2988860965716c42f687f38b621fcc1c585cf080a1f04396889b0ba60c3c595855110c2202442e85a11612286c23b85fe984b0fbc37d4c238b620fba60cc5570bb110162028860982f155c25485d8964b15642e94a7383f62552350cb25060510c61998080880b10c43f98405063620ba202c6a1080927760e38b0092af2a5c1824431880a0f5c1ec83cf183220bc150843110ca0d4c2fa833b0e22216440e8181118510c660c882f0542305c202875f07ae0f641e78c2310ba10c419c83370e221f6c2ac83210f12234c42a84a711921762469c0db08ea23444d588d303ba07c42e6c42d075110c640e8c2310ba173c60c882f05421014107875f07ae01ec03c83d912ae17341c3831506ca27fc53e880906421cd42ac84310f121a4c3ed85a507220d3c575816f13b9255e2db89570fb6105453949578b6e308c42e8c19105e07b418a880914d60c843c480db12ae2152611cc19105e0a8453f4c19880a17dc4328c1918430a6460fc55914f9305e2028c1f105e1a862fd8c12898b0cbc0404405982e1fcc541885918421e24190882f06322024024890f10aa119c3ad84050d42187c262816f18451316205840d09e20d1c1a284c49847243c42a83d707b20f3c0cb8711016e044c077839511413086541885913a625e44178c1f8b420c544044c1d8766154421a8c1b9296174260cc3430fb5305e18d882f063e1e2460ac9d318272a0c42c4c11866a0202607c5c10bd5274e23b89d2981b03bc22b4c0b81fa0c22604c44d0a3a00bc1e04c07896e13aa4e9c19d13a510c62d083d700f624ec16583050416004428281ad0a46167c174844508613016370896e980701ec16582cf041930062d0886097ff03743454bfd8bf2065c25e84f093eb0d044fa4bf78a0a2fda145c28b0ae123de20a88f697f72a0c3fb8bf50fbd2a26541886e93eb0ce419e87fd066620e43f2829d13ea21dc28281d70a62148429183fb0ada2a241028bf9861e204a4fac55513ea2b425fbc1d711812fd656886e30e022fce2aa829d0aed2fc65cb8ad500f925fe4bf86e30e0210542ba4bef93ea256a4b5c66d110a223c390896a97db0c444084b1996321fac5f5c3150fcd2b1e4fa8ac697d311dc2764be781761e425f2c8750aa221e25f1c2a10f652f8629a85aa8cd7076c2b3866a97bb15845ee4bdf950620ca5eec56700292f6e54187c497b31ca44064bd7901e0c5441a4bd58aa214425e9c0bb086d293e1678a4e97a311dc2d64bcf8cde187444e4bcd86ce203a5e5c4a10302132c2318acc973b129c210845f13ad277626289dc850b2e5c18281b7050a0e1a1edc60907ba0f6c2e64b998ab2129c1d9845f14e9243e2fd890e8c4f189c0c24ab380a6048a240ca3f090127c615189f0920f071448340fb801a03ea545c00f1515091600782449513141c54449ad893616c44d685d494bb0a9455949a1947a2972350c45f0d411206204848087430e844d04adf88ce2e62555c3a11739190e2338aaa8c0f00cc30345c18812190a244c5c109112abe0048ade884f16ec2134a8b80222aba1d1c3a31515244654d89109323003c4c8473996121ce2561c45f15851c36003870c97170ac45c5426b821209aa544c2d915112a3e2398a8e944b28943e44a6f94a629ba415c81d10551fbe43087ee979315241d689e0978f13e4210845f076614b402cc05908712f1622f842109f20ecc28786df0dce1afc34f861d08aa0f1421c80ef007a02ac0934bc38b1a1d8a5e0c0511176258a5dfc7090dbd2ef606b81e505d12eee36f850e97730b842874bb588ea2ed25dbcbad0dbd2ed600385a10b1e0364567c051159e20f40834bb3824a022c02b41518b1616440a84bb180da014c0838128951f163c5474baf87e6107209fc32d02ce04fa5d6c6bf112a2b2422a4bab85ae1be2027c2b5009d2e8e05d83b3087103b620a80ec971707840274b2d8e5e27fa44fc4f70b06227c2914b118696)))) (q (q (ReplayFast.packedGroup 6 0x11d454188670842005c09d8051104206242de82bf0a6221bc27c858993160a1e357858885032ccc50a41898246064455e818905020a1a048cb070a6208cc04885ff12220ae20b2c16510ca0e1a09dc19105a6080409d8385153601f20f2c1d503ca005a51ac0c701ae005a471c0d111c5105e45e841691c7031400b4849904a21e23afc0d705d1105e35f889508a215fc2c185ef0ebe14b21eec05101a20644091818900f904ee1698191122e1fcc1818287060e062409d858b02460cb419e805107ba06c20c8c0530322048a143c7f310920c0a140c2d305ee0e1c140823082af2f7c60a8a83184e11d4433815710e616c41438a6b0156034c5ce87a8850f2a0c0ab88730b623054613847510ce1684165845b050e129c3d48a551672105c07780fd13921b0444d893310de07c40ee8016882f168420b4287837210842d085d50a1e1c6c43786bf03ba27240778aa882af2a0c3e28c15184e0d443ef82970b420cec04083650b7a0d4c3d4847510ce116c4718497094a28d45358119114225d4143838702ae2be4312854f13e2295a51ac5a1145e1ccc36389c901de28264508a0912e9238e6138c1506760204541847510ce108422d88e3015610dc51a86b291c7168453581b90a1e21bc0f881dd002e03f44508975050e3002287c4f90766238c2874c27950621c220bc8a112ea0a1c20b4ad98102285439986c715b122be1a987ad030222ba26fc0ab09bd30565ef8a830fee0c6c3e24a3789fe28da501c3b3140528161698079140a0c1a609c7ad08ea1e9a603c2490a8d24660c0891898030b2c183833b070e30041744bab96ee1f2a20bc0d305960c1c5d5812282ff05fc20b4ad989962b62019c03313910b0e161804a98070cec43c48af904a0d4419d87e301020a5c4578a14980301b40b28123004a015a5ffc0c701ae1be25d5c0d306720ba41c3802517552ff61a98bf1935a21e25e5c5b117952f763728510975701b402b4ba38842030424e84370d6e1b544d34ba1935a20e25cdc5b117392e563e187950996274a5bbc9ad0f8525ce21087330d8e25ca59cc11d15792b7e18d87fa93a710844e94abd8322101231fc1d503ca1be20adc15b0c7d2ab617481e516f52a9e06780e30c112a3620888ca93df014411549d38182137a4e5c4bf1191271e3f283490f5d250e01685229193002c00a88c88d470ef4351493f877a07be0f78524927310e401e80ab024524de0cc818b00f92456049807c922707a40eb86f89223078c49c49098ace15843f748c980261c0a453c00b0026005436744b389660ee2447c191024618e606880c50df10ac65c582b10c721be23a8c4c30ea1221e0ca87ac90cb01bc0d148619192174a0a3c1470651217644d86fa90b3157c2924855897e20ea424c20700f920ee009800b002a005a417c00b03e50ee61de83b907c2004c00a83a6905714142cf481d81420392404c2d517551fce01c803b06051f6e4b7891d0e9d1f064b7886e8f4b219c25e87a68f1303bc3afc1f506c20c0a1e4c3ad07911d6e09988dc8e9f11b45d1443f8b3210fc292468b8a3217a2038c07117e1192603889088b4701c45ee430b80e20c2a260c0710981002e038800a802701c400940fb80e203ea159c07105650aa603882a8848b01c4122401580e200522b5c071139510360388912881701c449f440580e224421ecc071114d0dee038837a80fb01c403e43d7888e00b422443cf896212fc3f7439b888e112449b8a8c841b223c28541cf811e024c11841418b8617143f741058652020203cc2d3061101c6430807110ca102c2068a8310b217d403c885508e2301a03cca8310b20504082807110ca17d403c85a70b422e6a0a0c1050f1201c443287c10a62217455e8a930f4a02ec424410580e221942fa87c10816103423b893509d614c424884b710ba21544c583b308be10843a74079841a01c443285f7182a01c443285f7081610343c4807910ba2a0c42c8bfd0f4a2af442a8915110d03a63708ad080f3073c3e0807110ca17dc1eb80790a622c1c5848bf7130e23cc2c685910b1e04142f489c70a3e0d1c1a6868b0886050407480a8841b01c443285f70f820f641e7834b0ad62c241a3820d16721e22106c07110ca1f0429889351825073e038833510c903762fa85a8813b193c50c407180e2218203dc98b112e25ba038c7c100e220bc2e783d9079e01ec04e885d0a62079c06e8929068615b206ec07b0f82027442e81e70a6216c41e78943160e03742f6872d1136174c2a48527155a2e5206ec7c100e220bc197881d0b9e1d7c1b0836d1012228435482cb01420e6c5d083da813b16c403d8071105e15444ac871b065e225445e881d12aa17b41b681f506c220242d085a280f702743e08071105e16c42f6807b0e5a07d444d85d30aa2156442e8aa70fb50276038882f00f20d8403d81f505de20242d08303060a0b5c54188590bf6274c081407b8f8201c4417807b0f122ce454185a110b217ec4878b0710aa2b7c42e407b80e220bc54188590bf6274a038c9ef01ba20243f98337103a0d8c2db82c500e221742a885d30e361a0419383290e421b8c12c82dd080a20ec3ad84f910f6142c384801d03520274001c0030c92073a038c8610f821fcc0f380dd101201c41c585cf11b216c41b385ed16ee1cb419b834f113620743d2893110aa) (q (ReplayFast.packedGroup 6 0x2cc21248f7881217c2467c555053a23dc449445d899611744e9483d907a041c09348bf83c2074c37b484586721ea2053c0a710661f140488844814f029c5ef45ab8996118c4d340a7917e029c0488b1b0f66036c3da8a3316be16ac46744058b3a10b420282e8919f1f2c1b3870f0e5a226c2d885d5092211242c789b4814f28cc45f85ab01220c5458c80a70f360c5426588130942118c46740a78122204c2d8833902ae2f6439a872d0d26226c053834f0f9d029e19c81570b62036c3a6829712660e44407816f13562ce40ea80a715c61122519cb5f01222b743da836716361ecc19d801b142a1cd434983530f2a06045194add96be024418a8b190676006c0ab8353142a1e6c39a81810d262b72566c7350bd918fe31f87c89553030c45c48bf97be2d7c04888bf0f6a2aa458d87b31756132c3e18367162a12740c08bf115992aa645f8aa917552b6e56985ec955322fc3ca8adb01222c6a4f5c0b313d522fe18a88be9387226c4cf48bf9386024440584cb01222aa458d87e7117e0cec0ab48bf8be222fc39949c3862a270a59cc0d30249270e048880b0f36132c0488b1906a6204c24d845d119f16c446789c310bb217439648bf8db2132c45f4ad98b7a0cec0404855896221522d5cb71012216ac59c4845862a20322d5cad908b602445bb880110621e7c2658b950fd62e8426585ab12e620e4422833b10292e861b6881506762e825cacba310612dde56c845b01222ddc3da87c30f2a0d9c24e81810f922e543d984cb0b562b343e58bf18b7a2e925bbcad908b602445bb8bf117f60c5456b881297f71e6c60987af06ce16aa5f8c3151632202c3cd84cb117e1b4445e8a1517492dde048892295b32b645b8c47516bf024455241d583ba0752014c02907812b660488ad9167320343e28b33862a20ca56cc09116362ccc41887eb09960d4c56c4b3381222c6c5998b770f660d4c3e54b3396320c54405835315512b6e1a987b295b320e42d889730bd52af61a987ea955326b44094aa58f92248e41b863f862a20422e6c0610d8916ae26589730e1d083635c857d0419137e1d987e0880b07c40ee86ca83ab07c437b415786ce0d943ff414f83e2077437c40918122055c2d581a3029e168450d893b0b5217fc54483511506219c3ef81890aaa1bac37087c083470b2c0b0861314ad053e41b85ab0596055c048863f029e0586028803701b60ba40ea81e70b9a2dea0a7c1570c7e014c2d582cb012210142c784df018e03f4054812502c2053c0d144df89be21c2202c1570c7e014c2d582cb0122248c06380fd080a0492491c1570c7e16ac438805300a200dc165846312461be410280708c7f16ac16581570122184c31f8a5781b6049c1748bbd007207545b883a7089518fe04881570b5621c430984df94ae132c165863f10d62ff43d682e90842137a52bc45d10d528d644a88bd0a5615f42f549b7840a1aa42828285065606da309c0c701fa049a2d5cbdf0122055c6138a830fee168450d886f0b562bbc46885ff03122fec376872f145e0cfc41045ab90ce168450d886f08be2f142d582e10c2526c606a8127024a064402884050b3a2a1c22543bf877e147a4bac0d51361258e06c86f8925700e401d807300ea1fcc03c838692472b6443541579246055c2d080911369248e54188330f8a055c0488c1506a605943d48867067620841b285bd054228bc31287350e661cc434986c70d5e1ac41c8857902fa0fa43b288430842117c2288af9122314a427f85c091c70cdc0f581d916f610b41ed48e183722f120b2c3530b420b2c54d80db154a0cec174844f089200bc21683a9035a2e5c182838702ca01bc02b812a917f117445f44178d7e303420b48af89f210845af48a385422d8a432c33f0f991ba611a81b6850f0cdc3f2415790e220dc0ab82870f921ba406d8ade8dd302041b28091142a1cd4396869311362b7c16582e9115e21e437487e3069e26dc3d646e9852e24cc1c8887502de07c40ee8125081b03f437c428789960a1c43c813b06720cdc3d687e309421034307c5590bb110362d888a2827704ec3fd42878f920cec56f415782ae2fc4435415782761f2445787fa82770c6c3e441218cc61a12048c157184e168423a8a831066219c1438923012225d40fa8121146a29aa090c1b903ce21bc27c83b312562552048c157184e16845418833050e248c23a88670842210c42b845b05d604243fb8091015604844718613084e0164437813b081a03aa09dc81b005600b40fa82330a4e14bc14785490dd1024661384751506219c0ab85a110660a1c49184210ece210c42b845b05d6042409d87a90182184c213805910de024400b840d812e0b5c184830703ea0d8429786eb0de21bb455c888d0d8e1cbc26883eb139217b402585b90c1d024602880910245016621083b300b2262a048c5a112c607a410382330122103456d4613884214c40c4886f0dd60ecc309428788ea219c3b2884308b603bc07e811f13921b1436186af0d621cbc0c48287051e14a42bc857d09fe10642098b5d181d0a1e47082310466005c0fa81e912aa21ba0c4c531131621ba09dcc2708ea2a0c43384210ece16840ab81910276001c16b8b3906120c1c09181f5040e089c10f807d070a04e441080a90b7a0afc2cc876310de13e414389548277055c61385a11246) (ReplayFast.packedGroup 6 0x9a62d885ed0e621ac42bc84110e661b1c396889b0e6a1a4c2d885ff0baa0e44248816f17d2131c117c42108be11420a8c791014617fc1c585a102a21dec58f822f0f2617d406e8b0908b61e3c27c83b300b225741708bba845f0e2c58f85b10bda210439885490ab2154435787790f1e078c298852109ee14a20a8c2eb014617fc16e8151041e0c8c33c822f0f2617d41a88b090ef21e3c03dc55500f508be3c38783036316c42f688410e5a155c2a6889b0d2a12542ea415181461ddc0a887930bfe168406e842108b61ddc16587870f061cdc150895d0dfa06c418488b301de13442e689c903f21b143578118836307d429786ed0e5e27fc36941518b62028c15085ed02a229f4396877f0ab2226c4988779069e1dd20a8c841066e15643bc40a38bfe0e2c1b387c102a2028c2b987e710262c6c4088477126a14c4407813d88be2f141708058814705441b287c101020e341b5836906c20b4c506884901460c0c077813c835b0c0c07e813b0102091415481e10df104f642f876d1096117c4e486c50d5e1ac408cc4270af215dc29483e9083213fc46e40eb8922292a051c36106ca0204169884902761fcc1c685ff03ea081410383d910f2046405580a301d6087c015840d025103ae0d680eb060d04663f9820707b208140fa813d0df2014409180eb81de1732051c5c7027607d421982d301560464183858d178e21d40d68221005603ac0f180a3065a06c41ea8541077d06b622f842100b214bc43a86eb112a223437e8439179215da0a9c54913c105461b287c101020e341c783670bfe10cc1c581530ae61f9c58d881108ee05440d6838d06ce29fc5e6884103c62cea0d6c301045e014413e415186ce11dc13f874d0b9e0d841c581510442087c4a681ad0256049c1ec819505060cb405288bf06bd06b60d6802b0dee15bc051832c82a30d9c23b827f08660544134427f8b22286c5ab426988ee09a416d84770e9a04ac1ec827f04660c062988b5684d3002456e8b5682a30d9c23b85b106c210cc1c5826902a20b6e113827d96ae09b65e18a1a82a311dc2e78361071615bc53f8bcd0a62286c494823302a209b41af42698156173c06880230f36129c2ea87270e421904371814b025a09a4298880f0aa225ba134c233129a0cb4134835e82a70d943e0808106c22ddc5ca813b02a606e413e830301fa0b6c37c824503ae06ba16dc1b9027616c40f48b7510e906be3f1887512661574372895a81d700ac07586f9035e054213ec1530f822ddc5ca836501020d8409d82d30fe60e342ff81ad040e087c1ec8ba3024604f418086f903d22d8c43a41538f822ddc5ca836501020d8409d842115be0b4c3f985b106d60da41b385ff02a62454102820707b204f437c801900a2048c09580ef0602116c205827d00fe212c3b6885f14320b6c4e48b8f0d8213fc44d89590baa0fb44734915855219ee38887e28bfb1c443e642a9860603fc07e813b0102091415489ef0df109f61b0867a827b0b4c3f980fd060e048c2c78053015204f403e415381020b4c09d87f30b9e0e2c5d18305060603fc08c8115022e08ac154835f0bfa054c0a884f504fa24525d1c0ab174603145d04ba38276081437c80d101562e865cd87ac972b0d9400d82d306c221225bbc36506c21dfc1698a0d8f2221262d08b77060d1f061b387c1141a1f041b08849171b0b2c2d088a116ef0c1407781f50b9b117c2e689c8838b07145b8c55517dd2db63bf833b0f2519ee42f867a94cb1fcc2058053033604aa33dc7f30eda1f24191840b0cf601fc31647c18e220d943e08287104e0d443e8428786760a1a506c1570676204a3e0c36706ca1f045068157066e1f3a506c36501020e341b0833706721e5c3f185b105961684450830501fa283453581ad0d4a07c45b187e0941b02ac5ce47c18efe0cdc3bc45ff95062db43e2838b086611743fb8aaf0f1a0e2c5c6887114ca0a742ff8a0d10e517fe2e785590bfe256458487210dc61f02532c46d0fbe29541a8833710e617fc00d8b0914ca0ecc4374b6d95060e2c55783210f192a764728a9c96bf300c0404b3593461eb255fc361179a1b3c2d08b6c919f09ac3da423d847a18aa369c33b0efd11e613c852a88bb2f7c23c845d155e0c743c689ad0f25117622e8479955e2cd43c5445d955e117418e878c88bb0c745af8aaf08f20d9400d834108b911e6557847906aa11a43ba8af10302127455f86d10da622f4446899d0bd911e65af82dd155e1de418d87770ae6168423c85a10636233c3bb4479839611e2467c8cf08f31e3c23c8a1a88bb11743ba4b5f955e0c743c84b158b7217b2567c629052a15da557c091014e2a0c3b38aaf162a1fdc06d8b8110e211d45678a32955f2a0c55788730b6220cc048880d06ce219c58a87f707de1bec4ac84a70ab2295259cc59b05d12cbe0048adc93bf277c4a94aaf9506029c0488aaf162a1fdc438847502c22b3e3b380db17020b441678acf002d257644a88bd12b92abe5418833012220341b380a7184e2c543fb833b155e20841a8886f0b7a26d43ef4b1581222a0c419830f10192abe29881e7155e2b7400b8ae385a2031c1744add8a622f0242cc50310b12ab623a883694af16442c78a329357079c4d5416181b6058452b842d14670ba40f38aac93a703bc59749b5853a269e2aa8624884b))) (q (ReplayFast.packedGroup 6 0x21dc3f2829d16e102ce2d8829b1696307c3f040a38002019c055810907160c8418b88cf0b42264454c80ab0b62028c5ce8b4e814716c42a883b30ba6252c536406786421f2c19088410b6215643d8834f066e1e5400d803394c222a2000c001014600cc033809b90fa2042042c8bb102d019e033887906762044425876d10be0d4c04087ad06a216f44ff82c50fc61cd4398829d0d261a1c3588577072205f44a983290a9e156c0b982370eb5019e2d888410bda1564396889b11520aa2019c0a30002019c05980eb0bfe11dc04d853111ea028c00081510b6217b439886af0e661b1c22f822f04fe00cc2048084813706145d48151013625742de86b30dbe1bf40a9801a830b1fe4187880e82a7117c1618bf310c905465fc87fc820b11dc061c1e70a62286c0618a5f11b103ae2ff8477086604144ae85910dfa2ef406180eb013616f400d8151067621da0a8cbf3050d026e22f85ed01361cc440786af131503ae2d880ea827b1c8408cc6e312dd04162ff84771436037408285b10b7a21dc00d828717e6155460286fe820b17fc23b8a1b01ba17b439a872d0e621cbc34386e10d5e1ac413f80eb10ee218c40984f917e625bc4aa887f050e152c2a982ed03fa209c331895308460df2075c5ed0e5a226c5d488a916ce0c02061c1e70a6209b2059c00101460e2c3be857308be026c2d885bd16d9026e2f68af50e660bcc04cc6c71391019e00080a3071601e40338aa480f32c6c58c87b280cf01e42d885bd174a019a03cc45f084217b44ae8af50e661cc44fe86fd006a1b1c3578409139209fc179827d0f69019e3e5804b862a204a018c053025500061c6820f04d2054417580a30bfe136408c87fb0ede212c3b6885f036200c4210845f009616042be85b90b7616f404d80810cce1a3434b86b30dbe1bf4161887500ce14a43788ab90d8e131c26889c901de000410083c3086a0f64075406785a6117c210876f0bfe2b5406183d90309012e22f842104d2217c3b6884b0ff60e34107815105d6028c082887500ce117c21085ff12ba1a5c3598079078a10e401e80ab0182221c095403184d2217c3b6884b0ede1fec1c6820f02a20bac05185ff09b2116c2108031016616042be85b90b7616f404d80810cce1a3434b86b30dbe1bf416188750a521bc455c86c709a22724077820107b2000449c83c480030eb41da83af0d2a1ab431a864b0132012c1718481000206e40e8817d027902ce134842108b6217c3b6884b0ff60e3410782eb0146041443a80678bda109c4ae89fd0e62199c34b86b30dfa134435785290a5e019c1e18439084a104c55440678a0213fc2c283ad076a0ebc34a88b90c9a02cc07c82e300ce06e409ec153159d04161c6820f020a1acc36f82c2820b13e421082eb112a22f4384813d12aa2d7416086370ca203e2018c2690bfe108422d885f10961fec1c680a309b200c42c0857d0b7216ec2de808105a6026c333868d0d2e1acc36f86fd0586030c1e18439086a03041f384aa8187108442f876d1096083c17585ff09b20ed41d786950d5a18d432585290de61bc455c86c709a2272404c80ef00960b8c2408309000207440be81f5053a18a4567825d04f5026e2be8a76806309a4210845b10be212c3fd838d041e028c4ae86970d6601e41e18083078a0b7c21c8435146e030c1f380310c46109c34a407990be1db41da83af084e17b439a87330e621a1c36386af139214a429780ef0b0a22e40fa809b00f20412161c4f907662ee44be41b18232217c3b6884b08be02120c2c3c50e3a10e2042c4210b62028c2ff84d9010904f621082eb0d7e105c38489c909a20b0a08cc38d04d205442ff85a108ee0c8c06e81190ffa04f443b41198b6217fc0a8838d0646028c26c8ba90ed2211c42d8118810b210421381b112ba27f42ab86450d1a1bf438d84d1115229741c88579010a06121c6c269027616842ff815108ee03741c6838f8ffa0c6c3e5438d84d216c405185ff09b20e3439f87bb0f7e04660d8842108be21042f684270c8a25744fe85570e621a3437e871b09a21abc4548a5d02320e440338184871b16c418d87470fda108422f884113e22be44fe85570a9a17021afc5f512f10c8e2d0847714350a6e1d9855114f22f520bec17d05350b862aa8a2085370a6c1c8426986be083c170826905ba0bac05188791096217c19183510cfa1f8c19d80810b7a117c14e84270c4a153c2ad83cc86bf0b8413480a310f20d443f183530f5a1f2414b885f0eda212c22f89f1084e257434686fd072215dc0b9855b0a9e237456c8af885c309a405185b10bda1cb444d88a905c10c063d5834f0fc10b862d885ed0e5a226c5b382a98fc60d3c3d642838b9e2f92134c2dd02a20bac05185ff0b4211dc06e8269041e286c1918679050621dc5e2845f03722bf402c42839752211c42d81b084d317fc0a884770b42037405182690f960a8414182a90be20b6e39986c7045d0aa62dd85b90afe15f4431884f0bfe0bac263845f09a2257429486d70d1a1acc378841108260e44363869502de115431a8be9013212444ce42838b4217fc23b80dd10c6213c3b885ed0e661cc436386af0d6209f6150845f045e134457c811884d316c4051815105ba0bac2f6872d113609f4134427f874a14a213eca510542175452287bb0f7e0c8c24a867f0d59) (q (ReplayFast.packedGroup 6 0x15cc2d080dd02a5024602580910eee0e2c053878f0a6224ec2b940a7813a024618d877a809700043c5847102a500ce000838b00660244025886b0ede036c5578473014e21e425b8449170218fa053c0910002012c435838b155e11cc06d876f014e1f244d5809d10e9029e025838b0066248a025c09100660e2c075804b014e2abc23a80db03021dcc3e58b8103460414224816502ae2262053c38b014e2aba0abc4e90255041623a80db14ad029e06d85b108ea029c08281a307de055a0d1ca1b03ce23620abc0db0e82101457584490f621244307410582ae0d9c16689490f69029e053810482cb01445bd410581b616c423a809d0bda1f1c3b5872d1702226c224844b092217642ac87e103be0ba446c82cf05a222640b286ce814f02745e6404b812203ac019838b041e041405380db009606061af858f11a90596274816482fb0b941744165804e04aa082c09101d611d4019810502ca16c418a82a10e9a18945758b3a82cb00cc18a82a116b6203a082c0db02ae0d9c16682e905420cdc53f87cf101e15640ea857711562dfc37f40eb80020244019838b10160d9c55780eb0f860414434809d10da0cec1a880810fba2d3417040eb862a202a048c03305ba00043c587910efa0d9c0be877701221e4c19d877f0b7a054c13d86910f1d0246048817d0efa0d9c2d88777013a1e3c50d81e70a62164417480eb019707d457a409182fa1ddc3be836708b611c43c684cb01221e4c1a9877503020cec3bf8099953a2852048c4710f1a1c3c5e5872d0eea226c070834f0ef224cc3c781e70a62130417480cb14b500ce000838b006602640b2886b0f92068c239809082cb02640198001071606c4140847503461f2c0a3816485031684436835f012106c616585a11536000404c803303622bbc23a88d3034602743e341b187161f0c5578323013a21a204cc03300021e2c3c880990f26051c0a9ca830f1902662d087770132286c04e878e81331684165845b08e21e345458099036225243c7403385960b7400080330502054c435887901b60b04174833b104a02042de829707162abc23984b71156053c4d3887482a7000401982810596168454d820f07162abc0a9847706be21b44698be085030004019878b0f221e4c150814716a21e320d8c0e3019e1c0a0a3c4710361026626585b112321dd419c834f0efe0a043bc4033871600cc5578001050602642d0886b151e1eb204cc283071600cc55782cb0002051c04c82e903ba07b40f88c2105521e5c35287dd08ea235a141c38b00662abc10782cb00020a0c2d0886b0542036c2398a7f05d221d40f8814f01fa2ecc3094283828a00cc2e7820f059600041c58a9b028e026417481dd03da07c41ad8a0501fa053c30483a70e1611d438a4099800200cc0a382cb153616c42e78c21013202041b282a10c4a29fc461828310d21f840b7847514d607ac09281d901fa0f6a04cc2a114fe02620a3c38b0b620b2c06d80d7018e1c2c1508b63184221a43ee81dd0a0a0cdc142881f03ea0d9457a403380021e2c3c880330eea0d3c6108778806716842d885cf05960e2c01982a10e221de40f6833714d61dfc07180cf06ca27fc46187030e6a1cb43988505050a1a1c44d86af03ea14ac2c281470ba912ae01a852c89030c8418e87b287970cec3fd42658796156c02f824104c90ff6018807c85cb07b417241c5853207121f4c1e9165d01c6169807087bb153c1ee42e585ca238a1f3c8f715b50a1616a828480b3117c02c43a5874a13ea038ca9b00e10f762df853c87ab00141ee40a385ae028a1dfca69119d0e360cc8ab28603141433542ed896e215216fc5fb17a100a61fe802885870b2c52742c193ca1f8a14ac5ed09f22ada143c54912f509fe5978bc284fb17d439c427b8bea14c439c89350ef509b629881e7160603ac59c896c84d3117c4be41a7841e02762a885b112b22c0453f88cb0e360a9414a8407112a22f44aa85ed006a069c1b3809c84bb193c07c41d18e221f820d8c5a101b905f618a877c82e7108420489fc82a716844bc4139947a23145204111866e043e38887b0813b027407c40b3964e1f9204cc3370fc100ce3c988a30f1d00060008099016600ca086c111078902ce18e87fb06a21f8c14e85cf16be0d4c3d68179118502a6011822a8147040409c80a88067000404c88790b620c743fd88410ab21f8c19b834f010200cc3d6409980020c5c190831d0bfe0e2c46780a30f6611b40598b3d0bea2c245b08a931316043404c86f08167028c000831d06421ecc1c58317119e02cc2cd82d505ae2cdc42085fd0a9215440f088c10ff102ce1c580010b620c842368317119e168408781f5060a0c241b080ef016617b2087c5cd13022bd2059c0990e65028e00083210bfe0e2c18b88cf0b42028c06e845b059616845c6836101660c24077833b1392006c3618b2c81670d840fa8bf115e9028e000810900ce028c0f3853107160c8418b88cf14d603ac0fa80ab08da02cc3b8884f08422e341b0895d0d1a1acc44f85290b9a2bd455c810f0b720e441f582a5052a1702075c81b160502ce1c5800106420c5c46781090b62079c1c582cb0b4226dc5358531125621042a485210a4e13dc2c9802d0c122c0c05081f5114214ac1b086ed13d9028e000806707160c8418b88cf014629ac0dc81df0166) (ReplayFast.packedGroup 6 0x1e44019838b155e01e4239809d014a12dc07d81510a0a04843e48071014e026a038c04b02421f2404e879100f200cc3fd838b155e11cc05284b702a201c40dc833f05b21f8c0e4829d01d6026c25b833f0fc611cc0a882d90a0a06943b7885f0eda08140db824b07b2257437e85790aee0cac20884130a9e04ec48b40eb809604843e4809d0f2201e41c58aaf08e6029425b81510a0a01c40dc83671022081408a81b6814b012c01987fb10f20294040885f109606aa053c03300961fec04082bf06ca01c40dc8809040a06dc11a8156814b029c02588790b62027405280eb09223092075c04b0066026c025879100f200cc1c58aaf08e6027445580a710f21dbc0d680ea814b012c43c838b00e206e43c88aaf00f211cc1b0836710220b4c38887e3048a054425684b512121fbc21f85030b9209243518547065a1be42b880a50401054607d88ab0df10486025803315bd0276038804b00661fec43a81cb0fc6027419f808106ca052204ec04b006601c443a8951013a21e2038c0330096026c053804b0f2201e401987fb07162abc03884b708e622ac09080fb10121be410281d70a0a06dc11a811502a2020415f815793be28ba0a8c04b014e01c41c58791155e048403c84b708e622ac07d86f903ae20241028505036e04544ae86fd0cba08d40d2876f10be1db4122824b0fc60f6414e826304c20d042bc855b0a9e0cac3d68411122e017409dc4ed01de0e8c263835708b1045610281a500961e4410782eb00f20e2c55784b708e61dbc42f876d10960d841b2836b06d2054448b808101aa03fc08b8115048a092c3d6822b0fc601f4147809300fe13b450c8629098e193c32a80f90a5e28d4376865d0e5e099456985ea824301c4053813b009621d4090814996d20202090c04b0f22029c03c838b155e01c425b84730ede0b4c0908151070a0e0c1ec83fc8243012c43a8071014e00cc3fd879100f20e2c5578473096e22ac090413b809621d43c8807900661fec1c58aaf096e11cc455836106ca02041698151024303645fa86f9048a1f8a07dc3bd02ad01c6019804b00f20e2c3c880a701f61eb404d8aaf097211cc06a894515220654547876f1362299409580fd05f6014402986f900e20a140e9835881f7012c01987fb030a012c053879100f200cc3fd838b155e11cc07d88790b62217c3b6813b184625642ea849907da124445581ad01020afc440866705c602ac05880bd0292112445c8329083e04820d6c04b0f2221e41c58aaf00f211cc3b7838507060f6403e805302520bec158867a8277012c09d80a70f2201e401987fb07162abc23980fb10f21dbc0758081184624bc24888810cce27140558aa102a103ae239832501d5061618788108277012c43c813b17ca25620abc0d9089d04ee02580fb184621e207dc0a7027603ea0a8c47314ca163c224413b80961e441b3881106ca02041b0803310f20e2c557807908e61dbc075c13b01d604ec48a830303d2103209dc20503ae245207dc361014e0d94040804b06ce20443c8803310f20e2c557807908e61dbc0d78245035a03ae10383d901f609ec37c40a7809600cc09d4091805e0e9a03cc04b000221aa025c0330716012c04880eb00f214c455789350a62286c2c6893b014e0c3c0a8871110820a1c3e740a78a621f9c3fe836712ba1c6c2d885d3050e17f203cc0330096029c1c58aaf02ae17d4577807882af00cc1c780330096029c07581850716024414080790f761efc3a0838b155e168446887110f6206ac3db82d302ae12b425a8a310b921c642b0842d153e10fa0d5c7110b620d9415f8a2f12ba2bd439a871b0d0e256452286fb06520c9c2ab8483035609dc1be42818066012c053831b0309055e45582d303620a040ea840f0516150c0ab8306850322ac16981b103aa166412e8561180d097621583b9089e03641d483010029075622385150b3d06c62ca85c90b96069e1dc8446830b0e2c55787b3030a1ff42fa8aef17d506163d985b107161fb43a3809105420c543f385a115f20414297852903ea160c27f8a7d0aae06142f6895d0e661a3437e871b0d8e0e442bc86fb02de106424885c111561164077830916420b54377418586c20d9418282d30fd104162d888950dda1bf439785770af217ac2a6855708321702075c0a70716012c0488aaf030a03ac06e887681d70614019804b014e03ac1c58aaf0122069c0d8815101bb17d425b810501b906c61c58aaf0b4224ac1af898b17ea1bb43f2872f145e020456a824507b203ec13d8704834f00cc1c5804b00f20e2c04881b0830b00cc02580a7071602440ea81a7030a0e2c557885b108e083c2d882eb0b421c443f082810bda257457a87350e621c6c0fa86870d5e256437d8a450a52155c24885850a0222ac141808106520c9c241827704ba1a9a141c24500e22e2c36742818b420d841b286a901020b4c53280d9157d069e0d381d4805300a40aa427b80a2036409541d580962ea43e3838b01222f5c0d8c5a117c1055e2cc8595067a25a2075c38b01221fe455780eb0ffa17d425b8153913204162c7858b073503ae0d38be314fd029e02580a7000203ac187880a81d700041c58aaf020a21a419180ea820b00041c585a1155e0d7c43681a7000203ae18d87c2814f00cc00087f4812311dc557404b80660e2c02580910f26))))) (q (q (q (ReplayFast.packedGroup 6 0xcae2de823b0c610c8e07a86b30d7e2722190c2bf1459099e0e0829905c6197c13342d185a217cc2c189fa862f16f41948953025e04c43d142e596422c8a061cb7b0896001c06142e18e1e270c39642d1947217ca163c2d1019e28ca160c3e1002a002c00983a70752111a15cc1f90a5d0ac61588bdf096e17d40ab85e90ac6157c28c85e712be279a158c8f517bd0aa62b3856113cd09d613a879e854b0ce43cf426b90020c6413587b88543263c2e84293927604f618c8800817f02fc09e8834817f02fc41c85b1008620c423a80db0eaa2bac0d187d30f7215640c0c29910c104f605f8839027a2004021883108ea036c3aa8aff0aa21c6c44a84f914e62df45c087b8827b02fc41c80431062036c3aa85a115de29ac46981b916a9030e013883c817f010c41880db03022aba021caaf008620e406180bf06bd010e061813d08ee02fc50d85b10f72010c253879f069e1f4c524855910c1010e061813d017e11dc50d87b90df61c6c391889508be010c297413d935a20ca093c2a305262372063caff04222cc2061c83501862abc23b80c710720d7c2c888e105d1031e41a8551027a2bfa061c0ab00b220d205fc4330b4220042c884770ea620b441480c308be1ee40fd852f0b9a1bcc37586f101de03dc343888d0d8e08bc26781270156034c06380d70f3e1bd40d28b9b10720cec1a888150fa60db416285bd017e0c9c302823b0d4e12942ad83af00be1b3430d412785d2049409381f10336015a13ac1ab0d6e1c844cf4241911a226c344415d86e20ca40ae85ee843312c44e5421585962522109c53113a905c62fa845c808707ec40085a103ea0b2c18480ef1392280c41a86c1113622340fc81f70cc210840b880490086085410c8781048209d441c417183f620042d081f505960c2407789c9140620d4360889b111a1b2432081f903ee1a7433084210ea620b441483c7078a25c420c83b51066085c109824110720d7c3c088db012e0cec3018081140e18a405b817084831d4c4148437015629ac0f881dd03da1bd43e980970ab218142eb82630cae16cc2db8240852f2c7c3f5428b960220e2143c5a111a10a0e2fa8aae850311c45ef427d95a209ee44b898a84ef162c13ac35f155d099648e826884c317ac2f8827515a5037e06f80cd0de9021601380848493058c0814245882610641f342398d921bcc5654203889612cc22442018aa221a20efc55109c5074e0e5895a83a3233421e41af891a135a0d6c697078906ae05b8b12834f0af415f87fe830b072c0e0886f16121f120c1c82106c620320bec84b0eda217c3f783e311b905e648487e281d70c5c07588108293128c60c4147947a16c4431413b858e08e2070c203036d02ce56285208133125452c4067801a0014381403381660204033809900660c743fd835106a61f8c3d68179053a230a059c09900ce00cc18e83ca8133026401980e1028e02cc03380330bea0e2c584826a8167026401980b301c30e2c5418b6a816704ec07080668133051c09d803302120e2c04c826d007609ac04ec5a1151602ca04cc067028e04ec04c833b010205241a885bd151226d404e414984fa038209dc149027600ca0a4c14700ce052413e80011506219a0a4c09900ce0004434833b0291051e033803306422f6c00081470f85055e2ca85c30b8a069a0a3c14701d504ee000831d0fe902660338099006504862c6851e81c311c406e409d95061f7a04cc38b063a03ac2d08ba715061fdc2fa8ab100022d92033c0670132204418b80328137038c06786f88133019c0198099063a1fea04cc09900ce026c090800110d600cc084838b03ce0b2c17480e10f5a05e44ae868d07220a3c14e87e3066e0272090c36501020b4c1b0809b0132019c019810907160c7400087fb10d6079c19b82e901c6033c37c82050a0a245c0db8103049601b402a82b90455045635a84388137019c04d87c88223172438c40cb892a108c4eb409d8596077c17480e3019e1be44c882050b1a08ac0db8055048601b41c38a0f122d0266033887500ce2ea443c4071839601e2033c067013a019c0388099000221b42388531127600cc1c58b788133019c04d87ca80cf01c401980670132032c1c5826a81970e2c59540b38a6224ec0f38a6b088a038c06783ab0a450266033803301660204233809881670c7454180b308ce032a04cc3210f8a060c2658098821f13fc29440cb95ae0c843e2406780ce11c403880330716032c298893b04d5032e01980eb0196019c238803309021684040836500ce16c4038803307160b2c495809b0f7e1cfc3dd810f0bda0d3c0f6817d0e6a1cb4398879501c6033c349868711361abc0bc86cb0722141414281f50a5616144208499065204bc38b40eb87160c5c1df40cb80660c840888480816721143fb406780e200cc059808106ca019c000883f10a606aa033c1090196019a059c31d0165032e2d880010fea032c13640b380021fd419b87110fb9019e190848100ce1f0a04eca8310e501c604e8070814f10b45bd40a5854a106457d409d863a00ca038c0710ffa21dc4c588950dda1bf43978bf3145e02ca038cba90ff200cc038809b0f8e2a24084838b172611c43b585a105962a2c0e8833702fa038c06783da81370c8401940798aba2692038c00110d200045d4886c809703244b140338096) (q (ReplayFast.packedGroup 6 0x20cc14e886086cb0a6440680470aa202743c687651086215c2d88959155e284c4ca871b065e0d142c284fd08321a0400d87a906da0c5a179c2f310de011c0dc8b0085e702743c680470a12079c0f88a430f8a005c179880d155e0cbc00d836386da0c2e2d8855905321892179c5a101fa282204ec09d10ce00cc41983430fbe011c1a287a90b6215642538c1b03550bb62d08a8a813b0274437803310660bb40e283430fbd0bb60238551006620cc2d8876510ae0cbc1a18a7f12b22dd400d87df053e0a4438d81bd112a22f44aa85ed168e17ac07c815f09910276084804705da0274136880d03ea00cc419832f0b62006c1b68af485db0b643e282e1808e0d0c3ef8559053229f4023c04705b300cc419404790e6201402388708573167416a82d70d46005a048c091171109fe09d831684c717941cf424b80ce00ea0c4c067073d06161cc817702a703fc181412d81fe00da023c87302a6219c02380010fad011e0a988670002054c439883310ce011c437834b0fbe108419a801b09f20c8436f8ad0808f20cc6088867008e124441982bf025a1e3405d834b0bce1f7c0c281b903821f141258531125106165e782e2825b219c0c482bf09221d9442b818505c604b41a587de831303041a687a8830b117c21085bd057e199c33786bf0e121874117843513d6133c2bd412d837207040c287c5160e14c413f404790661d94421833500360afc02385e906960d342a487df0f52030409685310f8a070414c826705c6017c02d86670cda1afc3308263046e08ec2e0822e825b0cd400d85e90abe158c41d85bd057e2874406836d130a16b42c7845b05a2131c247812d06521a1436186ed13920bcc297404790660cd400d858b0b8a170c41d834b07c60d343ef87a9057e2c1c3e281c101820b8c337869f0cce225435f8765108616a422d822f021e0ae42e0804708320f1a0a9c87300662d140a98189160e0b643e2418983120bb40a982b30f1a0b742d08b40856711d444c835902ae1a2c4d9415383120bb4159847502a50ace019883306961f7c16e878d1682168415942d9863e1e345778311101906262e181890bd2157c437803310660d2c161c27d0fbd0626019883306961f7c161858d0b42203459f878d06b2062418887c4831300cc41982d9031203a443742d98abe14c428f844311e50b0e019883306961f7c44c878d0567092c437831f0b4e1f140c480e981d21baa125cb07063e1f1208ec5bd06de0b42070c2d90496038204ac2b501290016002811c81230014048409d800a027212ec00504b90a860028b8084c3001449b420d800a2a9a0bbc0050c91056e00283da826f00141854121800a2a1a06ec005153d01f6002860880eb00141594073800a0ea2035c00507a1019e002856a807700142054039800a0dea01bc00500f9003e26385f2801b126c1d98551041a15fc2c182a0800b003c002800d02ee1dbc0078005001a00dc23b870300ce1dbc007800d000a00dc23b870300d601d4039847111e200cc37a85fb08b604dc1b183130ddd00de0078005001a0d9401b876f0076003c002800d0bf62c2c29886cf07820b8406e8ab10e0a26cc4c585510b6212444de4037801e0034002876f007200dc0ad89210e06019e16186ca8077098409085490ede04dc01d8037001e0014006836708b611dc23880670e1600cc3aa85fb06d21d041b1874901760c8c134876b0ac614c43b98231051e29f21b4c00f04c21dbc23b82c300cd0d9e0078005001a0d9403983d304c204841fb83ff0ede17ec26b84ea841b0ecc234849b183a083421a4121824209860078005001a05da090c2610e82003c002800d02420d943b78471096a0f4c03985fb0b52135c4d983f309d504863b78137001e0014006870b08420b8422d847700ce00cc3aa85fb06c61d2405d832304d225dc3b583ad160e14c4090436380661d5409b80f50ede00ec01b873911f61dac3a28555061b2edc4b742e1801e0034002870b0ede00dc01c80330eaa248458580670a621dac54980bb016e1d241a286da84c3003c002800d04c20d92161c319026d098609b800f04c21dbc01b800f000a00e4006892102ed098618c8066826f1d34130876f026e056c3a6800f000a003448781779506005a09bc74d02b60b0c3a4800f001a0014385813702ee019c05d831f0ede1d042fb8b0915261daa0bbc74d007200ec0ad830d001e0034002870b06060d842de80370ede248400b84cb12e61ca20adc00f001a00141b24137861a1dcc019875505861d242db874d007600dc00780050072003418183610ede04dc3858421135a1d9c2fd892100ce17b4396888d0e9e0c7c3b58b070e8104de3aa874d007200ec1818361061a0afc2db80370eae1d740078005001a243c00b82e10e52132c36d87350e5a1ccc49e868711361b1c36c80670652174c2ea846509060fb40ad8453085205dc09b42c38e9a00141618a9a861b1d3403a807300d600ec0078005007200342c382d306c60c341bc836580661bd21b1c74d04c316843b7417f8b6e2c920bac4150b56132c24f84e102fe05d41308578823b24dc08e891a819716d4065435988ea16b201fc5bd11bd00be017851d16f5007e01f801e84cb09944494357893a24921a0c329115a174a141c5f705050cf62d18a4c86731544285432d984220e20c0c5b10301) (ReplayFast.packedGroup 6 0x9dc4f383bb01cd086601981570b8a164c2e788ed0fea285c3f587fb0f660d3429288eb0f320eb408aca8308b60aac3bd8049016e108408a4095812a162c2cb824a83bb01dc15b41578b8a170c2c983b90442170c2e283b90b2a0ea410c84bf089a0e440ab81dd019e01aa0abc157054508662e185c507720ea40ab8013002a00cc37a8219068e27a21d4c5c50b861654015800b097e11321d3c03313cd055e2e185c50772164c0ab85df0a3d03960a280e482af170c2e283b90b26055c110c5df0a49055e29885c303d2075c11081e7074e0f3c0ab43a78b860f3c2e185c507721654226858b0b2e1e4437c80a1061229ea0abc15707472a0c16c421987220e8c16e821887470c7c3e4439195060ae40d98156871f0e3c18f87c2871f0b7410c878b10d6162c2fb838d8b520e1e54182aa8433170c2c582a30bee226410c8157070b2a0c0d942a38b8617141dc85370b8a170c2c9851f0a46158c2b28015105d084e1a7820b80661f4a0b9c18f006d0186105885308be082c429806110c616c40b9420b9506084c42f82170415084e030886304260a8c42d4341833a0492109c85f00c206cc47588e90426201a030c0610fe200cc1a3882c856716dc1a0415d8b7a05720ccc5f7056502560cc809487070ae43d241a189b206821bec4d908f90dee26c84d4800713cc001436b89da000a1b4c4f100050d9e277800286cb13ac001435f89ea000a0cdc19b0005067e0cf8002831b0634001418f831e000a1adc4af00050c7625680028637139c001419d833a000a18ac4d300050c3e25a800285e712ec00142ef8972000a0cac19500050b8625e800285bf139400142d988e6000a15cc4b700050aae23b8002842f17ec00141b388e2000a0cbc197000506a62fa800282b317e40014147930a169c2fa815880c3082c030885b13161bac37686e10e5e2b443ec840913820d2c431406190be01843c3831f063a0c4c3df882d100e2c2409cc5fb0351018610581b30f7e0aac43185b1028e04e4398821700c10aae42f81b30f7e0c4440385a106be06a2151c4070545051e2e781468547154454a42138f7e07ec29786ed0e5e051a105c033105906ce42f853105be06a65418002830313640acc03317bd02962d0826a813b17b42f583730b8101d6008800901c9011e23383c6800721c404e87c500061fdc188880d063620cc18f878d030201d44a781990f52019c0238867014a0cc441040179352005a023c871013a1f1400187f7063e1e3418d8075129e1ea406080471066060419888210b6e2e7203ac871013a1f1400187f7063620cc0c082590662208403a8a71014a219c0608158814b011c43880030fee16dc04e87c5062220342d088430eca029443781a9060a07d457a852f06de1bac376810511361cbc1518a45182e303a0d4c09d0f8a21c400187f7063e1e3423a831105722032052c04700061fdc04e89dd0f8901d604e87c510e2000c3fb831b10660e5c438809d0f8a000c3fb8311101a0c6c4198075008e0c7c3c681810662208412c8aef073e219c53883610ce501d6438809d0f8a000c3fb8311101a168418d8833063e1e340c08075055603fc1c08303060e06cc105409d90e202943c6809d030209640018a7116d5029604e818104b229c4557409d84262abc0238181066220842db80a510de21c4109809d10ce11d40d440a5808e21c400187f7014a084c14382e082370984103811b123502960528870813b000c3fb80c1008e129c16c855107660272052c181101a000c3fb830f10660abc02380a510de15142d881f515ea0cc44e742e190ce0b3e0608b9c814b011c2d880a484271e3416c8181008e21c40018b6b055e16c416780470302078c2988545046607d401e852f0dd61bc444d869f0ba60f142a483ad04250b6643882d908ce1e3216cc45b08be219c0d4c04703520b3e573886e83530b3c0238287101a25640d48706859f060402385490aa221bc0f1853113710b361d9843b0b060ce2143c531050d0b0e16b8c0a830306043fb800310e10a762ae85b7094e2662018c19900610846165891b071a098403389af024506060c08870830713e45df895a8303060c40685a1008e1f7c4218765058621bc0c0845b03c906060238559143606043e241e58ab216c44ac8a7d0e36232c148829f112a105c209891083071f7c0c180470ab225640d4c71b112a0bbc29741838fbe011c2d885590c0105665cd804681af1c6c108896681a703fc17240a5808e18f438d8895117a17b41778954813b206453a40178c2a0b8a001c09d0f1a000c1678011002e1f140f282e901b6219c02380d30f52129c00480a50a0a14c43b140a590ce011c4378551156a25ba00bc2e105b1000e04e878d05e62b8c00b80d714d62034023800310de0fa43e28c210fbe0d0c5994003813a1e341798ae3002e1d7c2c880d714d6006414e85a900060d0c1ce87df06ca04ac02887c480070274179878d15c6005c06b8a6b0ebe0aec166801b014a1ea402385b70c7a1c84371871b0d021544406801905ba173c3b2884310660d6c0c1825906820c9c098831510f606a400140a5808e16dc31e871b0d0215443b28857028a0d1452a8833030602943478341064e056411b8626853b011c2a8809d0f1a0bcc57180170ebe0b3400d85b708b611d443383b314ea129c3d48a55068a))) (q (ReplayFast.packedGroup 6 0x386156811a81b3047c1cf4005800a0364102820701c202ac541821702b20484120411f920205da070c261006204b409240d9830a08ac0298067060603fc01b8117005a00ec17480fd0b42163c2c68051000a1be407081b70486093406c824b10f103663f185cf06ba028c435820302c9028e3b6884b08be0792002ca83000a116c01682ab05b2056443588790b62070c35980d9023e07d410382050b9a03bc183858f026e02ac10881230ff6014406086f901461eb209bc86b084209a421b8875094e1eb431c812307aa089c5e1411f830a0c0c08f822a81b30d84033839915ea014c4e640d192862f0a016c59b05aa0efc068822b0466046c17c82f7073e04a409185a5005a036429281370483012c43541378bc602ac090c639174221e2074c4a7048103662d28532805b00b409040d182ee062c1df80ff024602ac4808591026e08942cd80e901b2034401685230596116c2c88137044a0abc16983a90fd21fe43e687f50f320a743fe89850ff50ea62c88137044a07d415782d30782208c2de83a90e5a21d451382aa8753226c43a82d30b2226141d443c185a60aec4aa84f90dd61b8456887d10fba16f451440e98b2204dc11281f5055e0b5416b82cb0b36048437786a50a461b3c0748954877f16441df8223026d0efe029806702360e7c0288a83042e20221ddc7fb010221e45f286ba8757030413243a990ee208c0bf87e0874f08ac08d805303110e962278baf011e04aa0c6c19b031a00da039c42d00e50e3621480f708a50a96586832f05490ab6156826086770d343cc419186760d1c40a40c58fce0d143cd40a381fa03140c880a3006d0d8e15c85e8838722545d6895d0f1214ba0abc095071a202c0ab87dd03861f0c197881f068e0d8c43641c390d61ce40e1438d90d600cc41881c302ae1f7458487c305320d1c60f886c82030e04080830286a70bcc2f441c3806620c40e1834710d907c62ba88c513fd070e43481570fba070c40f8ac102fd070e019832f106106be09881330741055e0198343106104360c780d3833e00da04ac033106102261ad82f3074d018e03680d28087023c00140158842117c21b40018b160054000801f8a62051a000c033003e070c08680150066025400f815700861e04236804903da29240f885c30b8a0e9c00081b90b16165c18c88010bba17841a98a83143a147410c86530d2e086c02381f508222e5c20181af00c602241b442198b16165c44a8bad133614ba0abc347003d043600f803302ae1cf200fc03302ae007c10c87f4803f00cc00f87b9074a1faa00fc34b002a00cc04a81b90b16165c2e7801f021a23b43e687b305320ea41c6877a8753042402483190fce236c0fa852f1376086a086c095003e00cc08683a50f71043600a8157021a171c00d80950372162c2cb834d07560afc2d4831f0776030417183a90ccd0eee1c38774875316a444a8a8305560c4454b83a887570afc3ca80c105c6199c35f8895152e0e343bb88db15861ed21d4c8db0ef90e9600a8033063e09dc3c04015802a09fe019883680c3018413f417580c205d2093c061024d0c5e030831687430184444439180c20e921bbc06106ed0a9e03082a6871f018455542b780c2181a151c061148d088603088dc83e701841e641e980c21ab20bec0610c5d05c6030862c829f0184314414180c21a9a034c06100d1045603088b880d701841d0405b97ce21aa00ac157068e1fec2e38081057e02540dc834d0f5a21ac06082e30cde187400a820f0002164c210845f08720eb429b851e802b00543e4401f800e00440f94015868e05041a5834d07c6055c04a81b90b8a170c2e385af0b16165c0f481d700d6025c040886b0fc61fec3d682bf01820b8c333866d0d02225400a836106da255c408401580c21db44258329064e04ec0978133046e08ec0be888900b60ed400f400b947e10841f585c08003170c2e280950a36158c009800b002a055c30580010dea045450b8987029d045604a858b0b8a170c2b1800b002a15942ed82dd03e62c1c4c1410d8bee05c204ac095022a00cc0ab810d04330e3c418410d822a08642c985df0a4a0eb42ee80950b8e020401985c50b8616bc2c5822114621ee439f87bb07c60d341a587950f6203041c6877708da0a8c34c85a908da030449686b3021a2eb2110c1150432164c2ef85250bba171c040858b04420e3458e834d063e1dd2110c3ad057e03041c685a904421af433882e3163a0c7c0e08b828443116c06088fe843302542e28593130614dc2904095822a171c04081570b8a16bc2c585930432088443589830282212c3b6852507c610041d683f307f2092c1a687ad069603043f1809510220db45668061057e19c434382e306520c9c09d81c9026604c4426409590d603043b6884b0b5e02543c8846d15060a8c39685eb098e11ec1b242a380c20afc334888d05c610944bb81c90376160c21188890476153c315424b95060562110c5f7160d086601985c50b86164c1104115806617142e1858b0b26173c08a8219068e088641b89e70a62222a10cc8ed160e1fea08ac03302ae17142c585930b9e086411088ed0fea285c3f587fb0f660d342928799075a04542d44221868e00cc0ab883710621ee40218a690f0108660198219068e20dc01981570b8a170c2c98a6b0bbe0d1c1a9870d0a4a) (q (ReplayFast.packedGroup 6 0x38402d802100221e44009846d06c20de404085bd057e019c03f876d109606e4115808b011e0d2c3f181c9150605641a687ad00c21a1434186b70e5a17cc2638369007a12442c18bd2807b1084331401386f202041b0846d10f204b44ff87e30e5a03a408d40118f2211842108011066202041a588790692265c3d64011860a10843c884610d421fec3b6884b0fc6004c0c2801102de12445e9834d066a1acc35e87ad01020c8433886410a0213fc4e2814d0296072402f81ae80472d4c3d6401390f2028c3f140118b16163c18187fb030a058c1248335073a17a404080110fc600b443a80130abe123c12a840f06f60a34069402181ce00ac3fd80e100b621ac3e4827f022e1e442cd82d705a60b544048b73012211b402780670606015429989130456149401e8023004202a412c81130bc603fa089c54901de020443c88830e4e187c089816f06ba05540b3814307a60f7c2b640a98f92045c13f82d705aa202404880e70ff600ac43580e100b60b4c0408b730f2211b4299859b122614942a487e30aca21e42db8999094e046a027c8090576048c0278875037213e41d9891e80ab12443c8886b00b611b416b82d5101202445b982d30102166c02a88790b6e14cc48985250a92266202ac30305ae0924131402b81ce1f2413f811701c21e440158879015204dc02a82d70b3a0c0c124839f04c605641a6837d02a5015618183050b1e162c0c28163049200dc5078007121a0154115818f02b20ae41b18b6f07f630220c7c163069a06820c2c24b073d04de3c880a910f22a0c079412385ae2024489804e81e7067c0ac839e815321e43fd8a8306f202042de806706c2067c0ac834d06961eb43f180b500ea08ac118802d10ea000428d836280eb0ae4047835f06d2116c26382d08057039c3e4827f0716045c07087910eda212c09187e300560d84033837900fe02042d880a900ea067c1cb818506d20d7c263845b026e03cc08e82a7020a2b244fe4185839e023c47c853280eb1f8c03a84a1023502a62488379010224bc500871a80eb020449786210e3500ae09187e30ff61e4418180ef00ea0c142ce880903c208ac01e8023004e00ac225845b033602a408dc3490f5902a605a811a80eb1fec09187e30662020415f83030f22163c1a487ad016a04bc03a81850336112c1d6818f0151066e16f831b073d063e1d6803d0f2206262338176830b0c0c03a87fb0f221eb405a833101020afc0a9844d075a02a401e845b02ef070c0d640a9845606e40f1889110e901d603a80a10df20784054415387ae207422441378b6e22c422b412f88ca2a8a096c2f502fd048e3c881218eda212c23381e482070e7c0cb835c81cf1f2413f80e70203079c43a81b916022412073c27f05961f2408b80e10456040c174809b10d60d1c43c879113462cd401180e70202028448d830308c210840d5803706c21acc045808f0d7e22f41cb847b08a21c3c08fc4c70005040e13f82cb0f9203840088009151616340db834305d20cbc1a280e7023e094c03b81031235047e0048011022e1f2413f822b045a0f7c2a0811f122e0e040338395072e135c0478533150627842228002823f045c3e4822b01c2040c0368054823705ec31d899e822f0a3c07087910f9209fc1578177056a1f8c1c0811b0ff6047c080830301de05ac0b1846702422e5c2c6811682431e44233859b022f045c5418bad02b21b7c5688875122604845d7841d0ac61492090c36900060ae423d411f855e1f8c15a8177051e07d410e8225023e166c4048117150605640c7852f0dd61b8456888750a42148c4b085e7175e11ec1af411f8702045c5418159031e14bc37586e115a221d408f8baf083a158c293411f823e0c1c49485e713060c541b4411f81de05ac2e68369057221aa08dc7c904fe0abc3f1828f068e045e60f88788137026c535402b90121c4c01580a881ff09241cf40e18f92001413f40138ac6157c00940d1826604bc110403b80a6066c094402d857e242a012c19d05b204aa00ec5f70b51001601d8005004a06e400e80ef08b603f44898875005a0e8c435403b870e0092016c9c9170e1862012c025005a2a0c0ce4025803a03f400281b9004a014c114811700ce24ec40486f90076075c2c7887516f62f14435402d950604ac00e80ff02ee00b417d82ff04620014015801d01fa034406cc2170b51034637c81d70a6500b6002812b005603f40dc80d902b2085c43c86f91602075c43a401d9236098400e8129000a246c130801d024602ac22d838710961db454182d910d600b418181f5043a2f1c1cf887502b2078c43c81e50fc500b61c38a8305b221ac21080051236098400e81230eda212c22d80ab03720d84033837900fe020402c887503ce078c0eb87fb0fc6223c15f87ad05c6199c33786810c3a2ba4030401d800a087c02980670605001609080e1023604a454182ab05b221ac090800501c200b408f811b024604a422d8a8305560b64068837900ce0d84055820503ea1084425876d17fe223c04087fb0f5a16f429782bf0de61bac3388687111a18cc171832908720fac28084ff003a06ba092c66307b9034605581f5073e0c1c11280d110ea2f1c43540d18b1a0342090c11f01c2001402982230311046e08f8207000a046a08fc005074e05dc1c98152823703fc17d8965006d) (ReplayFast.packedGroup 6 0x6415b4083809211b45d689c90b9a1a5c36281f9008e0f1435783e508322442005ca83001a1dec23680330fd6085c3f68747161214c458387e70b1a2b0c07a86c10d8a1b0c2e6888d0d3a1abc39781f503fa07fc0578529021e25b458187e90afa075c1b686ef0be6025c267800b00d6020a021c3190f65003601987eb1506085c3f68747001a0aac0ce85ad11d614c43f387b303f6274402d86f10ffa1b1c09087f50b9a08bc07784c70252010c172412185720662086c49b0ba102e60408ac300661fac360888d015e1ff40d5810c815f00cc19a87ea81330ecc210888d0dc209a421a8099067202e405784a30721047e090811e801b0aac0064121824206cc3fa82ab0ef61ff454980b706750486284802882030cc401540298ff200a4080400d801a16842d48029950600a2006c123001a00a610b811e801b1fe40918121001a1fd420a85510b9e2b942d8846309962bb424884a10f32064c50580d50e5600a4227413780da062c0b582e482471fe4080c0330fd616a42c7858b02022b9c3fe41018ff22a0c080898b008a1bac60287f4824300cc476411f80661faa08dc555022f0cfc015400b89a21184005811394ce053a086c3330f3101e62a885b70716083c27c80790c7a1c6c3918895117a1ac42f68a3b09560dc40484105842e00f207cc349005501e627c85510b6e01c4096807914fe2bcc465874704f20db41b881bd010e01a603480f881d31eac074810515ce1eba082c38b140d03a607487aa8203155407f40e98f3203a43d7898b0dd61b8456880ff869600aa074c7990aa2220c39086e301d22b4401540e9871609642a888830e461ac438d88bd0d020afc39d820f01cf057451d809081c30cc41a5882681bf16f4194813b035d034e33886e113b1028e051834d1061028e1a680a2819b0b745128790819729ec3c840a3957a130c05180cb155a1d42065c2dd163e15cc41b85a113222a0c06f81b3089d028e261802b075a032c05180cd085a11241c2883681971ee458d8b1f106e11d457782b10352241c41a40a385ba00ac05186f5019615cc41b85a11321032e01580cb0a92155441a8bf7106d032e01588370b9e11d415889f512ea20d440a841f039616f415f818281470eb41de883501461b7c44a83bd131620d2051c555014502a600888108147072c28840698c9e01a2048c577012215d204dc3b50741024604382a681170b5441540558b621374463402b950600aa01ec1b30b5100ae3f1808b0fca082c10b803d0136116c0d987dd0842015404885e9068e0d3424887cd0f2e2f4c1918a1f063e1ec4298802b0fc102463f1808b0fca082c10b803d00021f841a683470f2e00ac3e640558a921f8c04d81b30fba1084105803d012201543f040918fc600f404887cf0416022c3f285a1042e2c1c3d88347063e1f32048c5490fc6026c0d987dd08b6082c10b803d01ea0c6418687b10fc21ce4048409b84161f8c10b88eb0f9e022c3f2820b007a0d1c048408b8fc6082c10b808b0b5a00f404d87b10a621f842a884f911d61f3c2d8898b0dba190c3758411098e226c45283648137022c3f1820b042e00f447583190f9d022e3f1820b007a06cc3ee808b0f620c7c3e68a5303561adc197872112621f42045c7e30416085c045803d0a621ce450f809186261f32045c7e10aa21f8c0d987dd0842082c01e805595261f6c05b8a6e809f06cc475403d8fc6013c54187790fc60aac02a87dd007a1ec401987d3033a23ac3e7807583f6173429780ef0de20b9409486c7011e047c11740558ef2015403a87e504161f8c57787cf007a1ec41a383110f9901d63bc80550fc62bbc3e7803d0f6200cc3e981fb15062bbc3e787d50e8601860ce805b8b6214bc57a836106e60e7c147810480ab1f8c027c03302721f4a01ec7e3007a14c43f084f900661f4c541819d042e013c3ee84df00aa1f942a885b1116e0a54147898880ab00143e784f9066a1f4416285bd08421622027c21705561f8444c858f0b162b9c3f2804585720e6a01eca830fc60aac2d68217041500ae01585a106261f3a015c0b50b522a0c02c81b30fb9008e16c834080430db426240118f9209fc010810104fe1f240088021040a03843c8834710f216c404d886b08c210841a2802280431f24070811704fe00440fa802b10f20d2c0fa8021005621e443587fb0f221f8c541820702b20ae4009810d069a0cd41b082fd05ee019c3d68081016a16f4016807510ea00042f489830856167c2898517046500ae3c8802b066204843f1402b8ff61e4404082bf00561eb401e89670e3500f65228c170932212c3b689670d2e14bc37986ed0d0e1cbc51d815d0442106402280468057259c38d817f06921f8a010c7fb0f22008443c846101761db442580cb00561eb41a487e30862156405d812d02fe0dbc1b887210e461adc358889d094600f41108041853e15da01ec4ff065500ae2d88b5880433044103802b06c20082015c7fb057e1e4405d820703ea1db4425802100ce01fc1a6834b0f5a1f8c02081c903760c5c34286ed0a5d0086541801382b203cc0b9839e8023045c13f80e101ce00ac43587fb00b6008400880670f22004c1b0837901020d2c3f1807f007a01063fd82bf0eda212c17186670cde0d3434087ad00c201741da80410c2100f63e4811704fe039c3fd802b10d6)))) (q (q (ReplayFast.packedGroup 6 0x15c036808f06be000c18e84d6823f0674012844900ae0c74036808f09ae000a017c2170b5a002c091889901b616442c782e9005e26fa08ec12311d22b4443440f981f20182074c20902ee276a00bc4a70182005a062c19700c301843d6408582b20d8a030ca8300661e7c06280610f5e02143d38383007a06cc19a858f0b1626cc479844900360d8c1a380ab01fe1464005802d0f550216019879f010a1e5406280e90556067447580750f3503a63ba80610f5e00cc3cf80850f2a0d1c067c31f0015031603087af0bee0472030c0e9010a1e54067800b0056156414c80330f3e15dc37e80610eea0c640628467038503a6067800b005615640428795053216c446340cf819e2a0c030c0850f2a03a42d0879b03f600cc3cf87a10e76085c03040e980661e7c54182ab01b1033e3ba8085063e1e52042c11d010a1eac074879d020215541c5898b0dd61b840e982a500150216067811d150600262988217160e2874474858d036619943b180090109033e067811d80661e7a067c1e7001614c406787af11e6051c2d0879b15060aac1898774819f14c4067879b02722872067c1e700160154019879f0b6215644ac83130e361dd445e85eb09960aac10b88e8818f040404040a5800e015c050406b8c321b9c34f86df0d7e0ecc5e2845f084208bc15583c309b6143a023c50702e6151a015c1530066011c0158043106201ac0aa82751071011e0358153014a0474019802b008620e405780470942059a023c465008d02960a18153019e00cc05282cb0241029602180a5018e0ba2067c033005605540a9883915ca010c052879f019e1ee458381df015d033e0678725015d033e28284a1008605ec2378049131a138c20a86d5023e1a6c1e440c781c6033c0ad407d93e6204a015c03302a6048401588eb0366116c0158157006610840a9804300d6084c41c879f132e0662015c1990066058c10b81a9017e010c41c819b100209443cf802b12621c8435b81aa8057168416582170352025401580cf01c6031c03e859f036a28420cdc21705d604820b3c2130f3d058e10b816314d606e408e80af0066085c0d4828a82c7085c019812184d6010a063c59d018e0484039816305d104862ce816705d1031e215859d042e08342208167024202bc019859d008609ac17680c70f7100ae10b8033106206cc10b8033008616540cd87b9005614fc0d089e70ad2122c2238519052506861fd83ff088d066e50d8ae7015d00ae01980430b2e00ac05780c714d106660a18080818f2d8c0638b00805700cc0218593023a14941d68049031229a2013c0270055026604c802a8207096408140a384b2028a0c9c93f0055063e12c81dc83170aa401540ad815a00aa0c3c25d00550616180802a81bb0374015418384b229220bfc947005505de121802a82e7091c015417186aa00aa0b7c2af005505ae137802a82cf0764015416383d600aa0aac34f0055054e1a1802a815b141c32d409f859204c40568429013e1b2422a414f85560536001836707ea10720a1c337005504ae0df81cd10a1028609480a10255009e02b8027150a24fa091c1570fe9048619e802a81671aac228406b86a200aa02ec79100ba00cc3c0405d8352048c0d9878b02861e3c000834d068e0cd41a587750ef61dfc0158af100ba17a424882f30242005428186bd016619c429889c503821dda02ec1a902861e3c19a877f068e1dec15f812303661e2c1a6877515e20d2c015845b0a92158c2af88c908fe01ac3be8b090eee070413382e300be01743338885029901ae210806b0cce1acc4e28311087206e43bb83ad0a62249c583406b857e108439b86bf112a115407b806b08721af435c86b70ce21a744e283c30392104c0a6c6810e6e1e0c01480df06da070c3be414381fe048c0d9878b068e1dec1a681cb0eea2bc41324123835223ac3be834d068e0cd41a587750ef61dfc015801d0b1e048c016878f11d204d61888776824702ac57882b9089104861ad82f31191047e2a485590a4a04760f6802a81df21dc29887ca81c305c43238186817307dc10d40af806620d204cc36d0662020204bc1db0055020e13e887680cf0384015405583c600aa023c55100a9010e05f8780805313fc1ee401980161fea006c2c506da254a005ca830e8e00343bd800b0ff2047c014845b03661fd44c580990dd5002e006877b00661fac541821700161fd40d988eb0fce23a4021400b801a1dec01987eb1506085c00587b316121f9c56186c30e5e2d1c05c400b808e1344006877b08da002c3fe84270b6200cc3f587ed0e8e012418c808313e21f9c07785a102ee250400c83ad075e0ed43f48af50a5e1bac3768066808f002c3fe85b105b617aa005c00d0ef611b401987eb0fda1d1c210800b0f66012418c87e70b420cd43f485bd012e114411c82d1023a1b141b8869d0d5e011c1e2852f0a52043c1f28419076a07dc00c85850442053c3018a67026a027a04bc00d0ef6002c3d983190fce168401987eb066a1fa4024846d0fda1d1c26784d10106006429786eb0de21abc34f8047078a0f9420c83ad076a1bb4033873113fd019e006877b01e21d1c08a80ef0b7a16843f6836106de0c1c11080670b360b5c16a83dd0a921bbc0f7802a80cf088411e82b6803303bc3f681f503ee07e4184830305ae0b5403386ef00fe) (q (ReplayFast.packedGroup 6 0x1c8435b871b117a225441487530b6230842f685eb0f72057c29881e704da11b42bb81f50aea14ac0438291113e140408940a58aaa0292032c14500c9018617080608163072c095409f81e2027a056c2a11465019e0008066814b117c18640a388d60d5a050c42d058d02765888094803f168400f409980662d22046c0eb011901ce0158072811b09ac41b407f817a02c41d04079800621d203bc0b50176028c030407588560b6418e844880e700cc0a9883680e300bc43c406786c6158c2af8066801f0c9c194823f0266003a036c0b7091101ae1938329046e0342033c2b905b20b0202bc0370f9200ac1a387cb0ab20cbc040834500c2015c3e180030eee138c0d9821711d61ed402cc36d0259015e3e4802b00ae1f2c2ac80330f720d1419780610102129c2db85d70e421adc00181ab0eed015e1a3803780661ee2007c1f30cb1000e01b80330212015c0078003006e019c040806b02e20184060805880d713e456886df08420c82033c037000600cc192811b022e09ec4ad81cb0322002a02bc00b068e010a01bc003001e00cc02b800b006e019c2d88551021a1c6c3908723112a22f437186b109f22b444fc84ab0bd617b42ba8577099a11e420d82a680cf00dc007800300ce015c00581cb0aaa25fa033c0331072031c0078003006e015c00585bd057e22ba01bc00f0006015c005803300ce01ac41c8101010200dc3e581c7057e16f427c89c70182108455d89c4806f003c0018057001600cc035883900ce085c0808081057e16f40ce884f0ee200140b7881302fe0e7c04c84f9029e271c1d984c702da03042f98037123e1cd43968271039a06fc34386e114c600344b7853b10a101ae0018aff0e4215440018119001d019e001800f00ae002c0e5806a80af01ec0154003870e000a017c34d00c10076610802a8007007401785b1001e000c0198835042e16b429a800511de108422f89fd098e053c029c05301422ec2001c00f08be000a023c34500c1000e2d8800f000612442538061032a011c10b88e911d60d7c1b38411098e04dc26b8a8107a6156420e810102fd011e0078003094e01840ca8495094612442d8803310521d4c05f87eb00ae286c3dc80470842070c4fe86fd0e36131c2688a4506d6049c4f140478f721fac3a98829008e200202bc0330ea620a42d885a11002108402389fd0f72131c2988071151a0daa001c00f0b6200cc02b85a1000620a43a980bf10021fac02387b90a6201c42e8871b00c72eb4178895c808f27c402340038b62047c10b819d0b42053c001806d011e2b8202dc43100c1015e06c8a1b001e00cc05f87eb0f721d4c41485b113e2011c40081c30e361752023c4210b620af44e886eb0dda226c319872f14a213fc04e402f801e26b400eca83003a00cc0d4802f017e02bc2d685a90a62168458c87b8805f00740d4800f033a23ac017833511d2020440785bd06da117c16884c7029e0e244b2402f833a03fc0238057020e028401780a480af01dc0b4818f0025011e0ce82e5025200be037808d00260cd41c4401d801e00cc41c88771506085c0ce88eb0b5a23a4409807501dd003e023801d00ae11d4007820f006600bc41c401d80b6142402b800f041e00741418898803b14d42c58475003a23cc0c0405b80ae11d4007820f008e00bc0198839056202ba02bc04700662d24007812315060aac47583111015003e0238033001e21b45a488310f862a0c15588e910d2262c37586e1023a03fa007c047006611d40078839056209dc541801d88ea06a44c98044801f003c00e8475005f2a0c02b401d88ea00742c5858f0bee23a45418044801f011c01784750f960014409805b00ce16f41b6813911320d64474858f01de030c541898b019206743768bb10e5e003c0a7405b82720d6413e80ee805f11d40198109001600ac02180db065e00bc1a380810f9600140d1881310ee0db42aa841503e1011e1c385cf00662a0c02d883100c60bbc06a88ab0892113c4818aa10e3e163c1d68079015e03ec1dc8a1b00e61ee4196818b01ba02b402382890ae101e601980bf0fd616c42a88aff0e361c843918895117a1b8c358825700f1018e01980bf0fd616c403188350aa22bfc38d87210e46225445e86e30d6227e403cc033017e1fac3a984f90bd617b4568847902be0242031c0330ea620a42d880630f720a1c50d8531100201c44ac88cb0e3610642098895117a043c04e40718a92156402a892880c700cc05f87eb162e00cc03888150b9e0cb410780610ea620a42d885a100f222ac07d86f50a0a025c16a80e9050a06340fa806315ea14bc01b836f06e21bac03f889b02fa305c24c8a4503d101e6248830f063a1bec4f3818b0e36140c0c9889512ba14bc1b081f5060a0b0c16a86f480e300cc05f85cf065a2c642d082d311a201c4187831d13ce062c2818111032610fc04b807280e30b4c2d08033115606c407d81d50dea10ac0c3809701d2062c2b8804680b72a0c2d88217033a016c577889900ae163c5da88e916f603245d8814f098e17ac396889b0baa12444d98baf06bd016e02d8a83005e0b7410b87c311d221a403c84f9010201c4080405b9506085c0ce820f00ae20fc3b088eb101607ec02d411f898e21742f54057842e22642c78aef0b5a067429a86a3023e032402b8129020e01b409b814e80af) (ReplayFast.packedGroup 6 0xc4a88b01008500de003803700e6006201bc02d041e0c44066831f008a1df2016c02d006e00b401f80388047032407e8022807300b43bb80070f9201240a9800b06261ed2016c04f000609fc027800305b2001c0218039005a03fc5f2884b0eda02a443c8019057a16c457f871b0e421a0445e86e300a202041b6800d14760acc58a8131026602c41dd80a30a1a02f41c84051800e0402027c033000e013c00f804902a6006407f8b90809f001c0218551003e01240a980190196040400d81a711062bcc53f871b0e4600d41398681117a1ac40ae809080930044022c5a1020900fe00187c8807b03fc43c4039800e03e2016c00502c2036c2ce80c2800f010c0e28033003e010c01680070b6213e40538895117a12ac4aa85ed0bd611e40af832f01022dd453f8059037a0a7c0344007805a015c019801f000e010c54182170006017427c8039036600f402780a10b1a16442c7858b015a0114071832f05ce204c3828081131603d4162836d0de619d434381f50dd2003201cc043000e00b4541800300ba012404c402d808600640e58b010032001c019801f0086000c01c805d010602cc19a80b5005900e600c80ed008500b6016808080630c4c001805c800f010c0e2803f0b62010c3b6884b0066007c2aa80a9000e011c197895901021c6c390836d058a1a0445e86e305660c9c09d8b1502ba28ec0988133048a0e3c57d825b17a9001e038803f0f9202a40088043011a00cc00f85550032032c0e582bd05b225ac4ac8b850e361c8405588bd0dc600940118511075a113c38a8b47063a0c3c04087ef0066007c018803900a2001c0b286f90b3a093c09f4071807e16c40218555082a232a01fc033003e21e404380430aaa00fc14c8ac6807f023443c8033003e010c0548011068e006403881cb01960ae4019801f02b20af40ce82d9066a0d7c1b38081098e00fc17180ab074900fe33388bd007d01c6054876d1096010c2aa8019039601c405b85110a1a288c1d883b70afa160c27e84cb08c60294249839100fe02541c640a588c6132c05285ab0da21afc1788452816f1db442586df0dce1b8c45e86d90e02118c0ba40a58e5223942d5408d808621ac04685b117320234021886b0b6202940e5829a811b00cc00f8879010e010c4358879011a02ce019802f003d02be1a38812813302640ab40a78086155458740a5803200cc023801e80e300cc038801e814712a41d88bdd0bad00a601486ed021d014e0cf82d900a5005e0e38551002d025636480d30d8102360e583aa80bb01743c940798066007e00f8836808721d4051804310ee025443a80a3011a1fe40528079006620d4002878f016a010c43b85b10b42085c01e8b9d10d101e604687f90f8e01e418f878e814b029440740a39506010c43b80a30b6200cc41a80c510ea085c2ac80a70e3629f445e828f131217b2053c04316ce21da051c0f9015d010e05780430bee21d2021ca8301fe01e43c78875008615241c5808d0ff2211c3b4807708ce028c4348421066a208c01782bf013e16f403682e3039206ec306809b099e017c05381e880bf129402f83af07d6104c35b83f0813710843c280b3092e129408a406d88ce027c21086670cde2214190861d005214040368a6d07d6026a051c1b3007a177c2c78044808721d4001808d0ff2010c2e185e9092200bc3c780b5014621a42368313113a203c0e186b28147010c2e18a830109010e05188a7016e21a425f85e90b16010c43a40b78146229c0528875066a208c2de880f011a1fe401782bf01820f8c423876911d6116c54182f3000603fc2f4878f0842086404f86670d660b8c44e81bb0392125c1d080a7822a0492052c875011a1fe418980030f1d028e54185c506b617a2046c08d10e90256001812f0f1d0236015809510ee023441a832f008e208c05180030f1e04bc10b81b311d6016440740a3812a21dc0468835065e208c2db80470056156443484a70bae1c8435b809510ee000c0d5878e812b02341a38834811b0e2c057406183660182044c00310f1001e00380a680d70db40354087868e0062030c31d1205007e0308087106a007c3f580890212023458f85a11435007e044801f012a02fc05187b902422e7c05082ed0de9021e0438ae71071028e0158183010e031a044c01f05020252043c01f012a000c3c0808d0b42010e54181a90079007e001801f00860a5a00fc061003e20d402187eb00f702ec549401f80061e0402187eb00f620e400f8313100101ee043807b0a6225642a485270a4213dc1d680430fd6000c3c080bb1455021e02187eb00061e0405d807b0a621c6c39088950d6e0c4c400893b08b6227c294407b80c201ec2d0808c80f70154298804310521d4c0a3883900061e0423681e50ae501860018780809315544b786e70d3e0ecc2368a93014a042c1e2404380860234024804308da00ac03d88350a621ce40f382150156018420a8ae50bc6281c293849d01460eb40e84061805606a441c8559010e2562024c0d10f7202dc06a8043009200ac0c1846d10521d4c213818903860eb41d983af076a194c37e88350aee15242ac854f107200040d485e9032202240308859013e06e405c83a081ab02fc21989f681a31ee405b802b030623ac0638a830351031e60f8838816f04f40214087808600ac05f87230d62))) (q (ReplayFast.packedGroup 5 0x85c008886d06fe1f2c50e807c80230014541800f0016001c07c8af10b620c7c5ce87c2801f01540044007800a2a0c10b800b008a06cc0278007026a005a003c0051506085c0d9804f008a1d64005400580322a0c03d800f002200140e08015005e0cd4040800710d603044e2866708be070a003c159006600040ce82d90572001c021835f0856012420e808f00de024c09482ff002500566108878800b001429b801101fe040443c8081002a008c01280ab009600ac2a4888314fa035c35d402585b201d40128069004e013401586f8802b16c4008884b0eda21ac210845f13fa27c40e1842709a21c6c522814904420dbc57b400f803220441888a83071601ec0ce881100320164007803b10f2056401987c9066a02042de836d007a21ac060803f00a210740a684c70be61cb41af888d0029014615a838901e500fe060836d0b7a0af4425876d08b610841688029099e018c33386b3005a27141f581bb01be0e840d7868501ee185a01ec1590066067416c82b900a610741af403b803204243b685b116ce156402d871b14fa106420988bd052217b41ba80e100e21db42d88b670e3622f42f682a30bd61c9c3208721057a212c16c805109220c3c18e87ef0a72268424284870cc6052c28080bd04bd003e02c881117da03fc43c85b1057a01c43e4805502de03fc43c85b110960b64080808106da2d1c39a872d0cee1a1c44d800d148a25645828c17046a152401f804302d6069401e800f00ca07fc4e9803a80b32044017887900b203e203dc01901961e4418f801080a316c42ac805b12b2104438d836b117a22d2016c0bd03922712015c02b00a200b202dc5591195016602c805a802b124400a4071859e21aa033c4c7085d00ce000803306a5001e0338006801300240034027804e001a02ac055000d01a60bc800680a3025c003404f91d2001a024c08b000d0006000800680870544003403f81f6001a01ec185000d00e65848006806f157c00340338ac6001a016c521000d00ae2828006803f079c003ca83000d005e40880030ef9001e003802d002e007c04e886c803f005c016800710d600ac0058033003e1d8410080370202207c15f88830e361c8c34088bd0d62039a01bc02d002e21ac01b878b000e00ac0674037805a005c001886a802f001c02180170056002c01b803900f6017201cc007002e00ac0058033003e010c2d8855101f2030425388fd0e421adc37182cc806f000c00bc0070066007c08080070066007c07c800700e6020401b80190066007c02180ff002e21e201bc0070066007c054836d01fe21e45f28b28805b01e401b8003005a001c01e800702a6) (q (ReplayFast.packedGroup 4 0x260038a830002000c0228904800f2a0c000800302a6001c10b80391842015a003c00305d602a40008c2102a5000e003800900020b7400187bc8013001c00080af000e0024541831900b90026003800100ae007c54180091209001e003800100160074408400b800e0004039800100420c2a003c005150616c40008057003e0cbc004808110221db442582c5168e1cd439687310d0e226c358800d182e054c2ac823b008201aa002c047000300040018004800300145418217000e000402e8b6718421c6c3bb8039009e1df422d80628003001c0028a83042e002c1c5800f002200bc03b831f0002011401c88eb0f861cfc3dd833508b6006c21082bf0b7a01b404f802905c600b40dd809b0c0a133c0a0855b00bd0006003800500160e2c541800f002201dc017800100621d645a1874b100600240dc8335003601b44e24001800a002c541800f002200bc18f8217006600040d982b9010a0cd4027803700361ed416085bd06da018421583d701ca119c03382d080230014005831f000a085c00587cb00722e42007c007000a2a0c10b800b0716173c2d8855916ce016c53e871b08320a3c1488895117a17ac2f6836102be0c4c081832506ee00d42974007800a2a0c005800701f22bc4007805d17361e2a007c0051506003c07c800701fe) (ReplayFast.packedGroup 1 0x1e400083470006001c0444003800e2a0c02e80010012002c0ab83470016001c001800510f20dfc50e400b800e2a0c0ac821710f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h43 h51 h56 h58 h60 h63 h64 h92 h94 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4035,(R u1 Z15 1),(R u1 Z15 1)⟩,Z938,(R u101 Z1941 101),Z3318⟩,⟨(R u7 Z335 7),(R u71 Z1163 71),(R u37 Z2278 37),Z3589⟩,⟨Z531,Z1387,(R u57 (R u51 Z2503 51) 57),Z3828⟩,⟨Z774,Z1585,(R u57 Z2925 57),Z3945⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1000,(R u57 (R u43 Z2067 43) 57),Z3341⟩,⟨(R u65 Z415 65),(R u56 Z1200 56),Z2345,Z3660⟩,⟨Z587,(R u28 Z1411 28),(R Z2589 u122 122),Z3876⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),(R u121 Z3029 121),Z3966⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4086,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1049 u5 5),Z2152,Z3458⟩,⟨Z459,(R u57 Z1244 57),Z2373,Z3718⟩,⟨(R Z649 u69 69),(R u94 Z1536 94),(R u101 Z2736 101),Z3900⟩,⟨Z875,(R Z1761 u100 100),(R u57 Z3124 57),Z3989⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4127 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1097 u30 30),(R u43 Z2227 43),Z3531⟩,⟨Z485,(R u28 Z1302 28),(R Z2460 u64 64),Z3776⟩,⟨(R u71 Z733 71),Z1553,Z2786,Z3921⟩,⟨Z902,(R u101 (R Z1904 u69 69) 101),(R u94 Z3194 94),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,(R u37 (R u7 Z1973 7) 37),Z3324⟩,⟨(R u71 Z362 71),(R u71 Z1174 71),Z2299,Z3610⟩,⟨Z546,(R Z1391 u92 92),Z2541,Z3833⟩,⟨Z785,(R Z1605 u127 127),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3950⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1012,(R u57 (R u43 Z2080 43) 57),Z3384⟩,⟨Z436,Z1209,Z2349,Z3666⟩,⟨(R Z597 u92 92),(R Z1470 u30 30),(R (R (R (R u51 (R Z2615 u35 35) 51) u52 52) u55 55) u59 59),Z3880⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),(R (R Z3101 u92 92) u122 122),Z3973⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4092,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1058,(R Z2166 u122 122),Z3495⟩,⟨Z470,(R u57 Z1254 57),(R u43 Z2383 43),Z3724⟩,⟨Z659,(R u94 Z1540 94),Z2753,Z3904⟩,⟨Z881,(R (R u36 Z1844 36) u52 52),(R u121 Z3149 121),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4134,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1104 94),(R u36 Z2234 36),Z3564⟩,⟨Z489,(R (R Z1338 u92 92) u122 122),Z2477,Z3784⟩,⟨(R u71 Z748 71),(R u63 Z1562 63),(R Z2800 u120 120),Z3927⟩,⟨Z906,(R u37 Z1908 37),(R Z3205 u122 122),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4047 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,Z2011,Z3330⟩,⟨(R u71 Z368 71),(R u56 Z1186 56),Z2329,Z3617⟩,⟨(R u28 Z554 28),(R u28 Z1396 28),(R (R Z2567 u52 52) u58 58),Z3840⟩,⟨Z795,(R (R Z1630 u30 30) u64 64),(R u121 Z2938 121),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4070,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1021 u92 92),(R Z2112 u107 107),Z3405⟩,⟨Z446,Z1220,Z2361,Z3677⟩,⟨Z605,(R u94 Z1528 94),Z2688,Z3884⟩,⟨(R u65 Z849 65),(R u36 Z1724 36),(R u63 (R u57 Z3106 57) 63),Z3980⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,(R Z1072 u69 69),(R (R u43 (R Z2191 u35 35) 43) u59 59),Z3503⟩,⟨Z477,(R u121 Z1271 121),(R u63 (R u43 Z2401 43) 63),Z3758⟩,⟨(R u94 Z684 94),(R u94 Z1544 94),(R u56 Z2764 56),Z3908⟩,⟨Z887,(R u101 Z1890 101),(R (R Z3179 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4150 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1129,Z2261,Z3570⟩,⟨(R u43 Z497 43),(R u28 Z1347 28),Z2485,Z3791⟩,⟨Z759,(R u63 Z1569 63),(R (R (R Z2857 u115 115) u120 120) u127 127),Z3935⟩,⟨Z910,Z1931,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,Z976,(R u56 (R u36 Z2030 36) 56),Z3335⟩,⟨(R u1 Z389 1),(R u56 Z1195 56),Z2339,Z3653⟩,⟨Z576,(R u28 Z1402 28),Z2579,Z3868⟩,⟨Z801,Z1641,(R u121 Z2942 121),Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4077,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R Z2141 u58 58),Z3430⟩,⟨Z455,(R Z1232 u120 120),Z2368,Z3712⟩,⟨Z626,(R u94 Z1532 94),Z2700,Z3896⟩,⟨Z864,Z1755,(R u63 (R u57 Z3116 57) 63),Z3984⟩⟩,⟨⟨⟨Z247,Z4119,Z247,Z247⟩,Z1076,(R (R u43 (R Z2196 u35 35) 43) u59 59),Z3524⟩,⟨Z481,(R u121 Z1279 121),Z2435,Z3762⟩,⟨(R u7 Z707 7),(R u94 Z1548 94),(R u56 Z2768 56),Z3914⟩,⟨Z895,(R u101 Z1896 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4165 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1146 7),(R (R Z2271 u100 100) u107 107),Z3582⟩,⟨Z514,Z1381,(R u57 (R u51 Z2490 51) 57),Z3806⟩,⟨Z770,Z1580,(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z3941⟩,⟨(R u51 Z924 51),(R u101 Z1936 101),Z3306,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,Z1957,Z3319⟩,⟨(R u7 Z341 7),(R u71 Z1167 71),(R u37 Z2285 37),Z3591⟩,⟨(R Z541 u107 107),(R Z1388 u92 92),(R u121 Z2519 121),Z3829⟩,⟨Z777,Z1590,(R u57 Z2926 57),Z3946⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1002,(R u57 Z2070 57),Z3352⟩,⟨(R u65 Z418 65),(R u56 Z1201 56),Z2346,Z3661⟩,⟨(R Z593 u92 92),(R (R u28 Z1418 28) u60 60),(R Z2591 u122 122),Z3877⟩,⟨Z808,(R u37 (R u1 Z1677 1) 37),Z3086,Z3967⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4089,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1050,Z2154,Z3469⟩,⟨Z460,(R u57 Z1245 57),Z2374,Z3719⟩,⟨(R Z651 u69 69),(R u94 Z1537 94),(R u101 Z2742 101),Z3901⟩,⟨Z876,(R (R u36 (R Z1839 u35 35) 36) u52 52),(R u121 Z3136 121),Z3990⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4128,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1098 u30 30),(R u43 (R u36 Z2228 36) 43),Z3543⟩,⟨Z486,(R (R Z1313 u30 30) u58 58),(R Z2461 u64 64),Z3778⟩,⟨(R u71 Z736 71),Z1554,Z2796,Z3922⟩,⟨Z903,Z1905,(R u94 Z3199 94),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4041,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z966 u115 115),(R u101 (R u71 Z1988 71) 101),Z3325⟩,⟨(R u71 Z365 71),(R u71 Z1175 71),(R u101 Z2310 101),Z3613⟩,⟨Z548,(R Z1392 u92 92),(R (R Z2562 u52 52) u58 58),Z3835⟩,⟨Z790,Z1606,(R u121 Z2935 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1017 u92 92),(R u121 Z2096 121),Z3385⟩,⟨Z440,Z1210,Z2353,Z3668⟩,⟨(R Z598 u92 92),(R u94 Z1475 94),(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3881⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),(R (R Z3102 u92 92) u122 122),Z3974⟩⟩,⟨⟨⟨Z162,(R Z4097 u60 60),Z162,Z162⟩,Z1060,(R Z2167 u122 122),Z3496⟩,⟨Z472,(R u121 Z1265 121),(R u63 (R u43 Z2388 43) 63),Z3733⟩,⟨(R Z675 u30 30),(R u94 Z1541 94),(R u56 Z2754 56),Z3905⟩,⟨Z882,(R u37 Z1876 37),(R u121 Z3150 121),Z3997⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4137 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1111 94),Z2236,Z3566⟩,⟨Z491,Z1341,Z2482,Z3786⟩,⟨(R u71 Z749 71),(R u63 Z1563 63),(R Z2802 u120 120),Z3928⟩,⟨Z907,(R u37 Z1910 37),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z972 28),(R u56 (R u36 Z2023 36) 56),Z3331⟩,⟨(R u71 Z370 71),(R u56 Z1189 56),Z2333,Z3619⟩,⟨Z568,(R u28 Z1397 28),Z2568,Z3854⟩,⟨Z796,(R u94 Z1634 94),(R u121 Z2939 121),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4072,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1022 u92 92),Z2117,Z3410⟩,⟨Z450,Z1222,Z2362,Z3707⟩,⟨Z609,(R u94 Z1529 94),(R (R (R Z2694 u100 100) u115 115) u120 120),Z3885⟩,⟨(R u65 Z851 65),(R u36 Z1726 36),(R u57 Z3110 57),Z3981⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R Z1073 u69 69),(R (R u43 Z2193 43) u59 59),Z3508⟩,⟨Z478,(R u121 Z1274 121),Z2412,Z3759⟩,⟨(R u94 Z697 94),(R u94 Z1545 94),(R u56 Z2765 56),Z3909⟩,⟨Z891,(R u101 Z1891 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4002⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4151,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),Z2262,Z3575⟩,⟨(R u43 Z500 43),(R u28 Z1349 28),Z2486,Z3792⟩,⟨Z761,(R u63 Z1571 63),(R u56 Z2875 56),Z3936⟩,⟨Z911,(R u101 Z1932 101),(R u63 (R (R Z3237 u55 55) u59 59) 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z993 u52 52),(R u56 Z2031 56),Z3336⟩,⟨(R u1 Z398 1),Z1196,Z2341,Z3654⟩,⟨Z577,(R u28 Z1405 28),Z2580,Z3873⟩,⟨Z802,(R u94 Z1647 94),(R u121 Z2943 121),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R Z2142 u58 58),Z3437⟩,⟨Z456,Z1235,Z2369,Z3713⟩,⟨Z628,(R u94 Z1533 94),(R u37 Z2710 37),Z3897⟩,⟨Z869,Z1757,(R u63 (R u57 Z3117 57) 63),Z3985⟩⟩,⟨⟨⟨Z261,Z4120,Z261,Z261⟩,Z1077,Z2223,Z3525⟩,⟨Z482,(R u121 Z1280 121),Z2437,Z3763⟩,⟨(R u7 Z716 7),(R u94 Z1550 94),(R u56 Z2769 56),Z3918⟩,⟨Z897,(R u101 Z1898 101),Z3186,Z4007⟩⟩,⟨⟨(R u71 Z332 71),(R Z1151 u55 55),(R (R Z2273 u100 100) u107 107),Z3585⟩,⟨Z520,Z1384,(R u57 Z2493 57),Z3823⟩,⟨Z771,Z1581,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3942⟩,⟨(R u51 Z926 51),(R u101 Z1937 101),Z3309,(R Z4031 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,Z1958,Z3321⟩,⟨(R u7 Z343 7),(R u71 Z1169 71),(R u37 Z2287 37),Z3593⟩,⟨(R Z544 u107 107),(R Z1389 u92 92),(R u121 Z2523 121),Z3830⟩,⟨Z780,Z1591,(R u57 Z2927 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4062 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1003,(R u57 Z2074 57),Z3372⟩,⟨(R u65 Z424 65),(R u56 Z1202 56),Z2347,Z3663⟩,⟨(R Z595 u92 92),Z1447,(R Z2592 u122 122),Z3878⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),Z3095,Z3970⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4090,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1054,Z2158,Z3470⟩,⟨Z467,(R u57 Z1248 57),Z2380,Z3721⟩,⟨Z652,(R u94 Z1538 94),(R u101 Z2745 101),Z3902⟩,⟨Z877,(R (R u36 (R Z1842 u35 35) 36) u52 52),(R u121 Z3137 121),Z3992⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4129,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1100 u30 30),(R u43 Z2230 43),Z3545⟩,⟨Z487,(R u94 Z1319 94),Z2473,Z3780⟩,⟨(R u71 Z739 71),(R u63 Z1557 63),Z2797,Z3925⟩,⟨Z904,(R u37 Z1906 37),(R u94 Z3200 94),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z969 u115 115),(R u101 (R u71 Z1999 71) 101),Z3327⟩,⟨(R u71 Z366 71),Z1177,(R u101 Z2316 101),Z3614⟩,⟨(R u28 Z549 28),Z1393,(R (R Z2563 u52 52) u58 58),Z3837⟩,⟨Z791,(R u28 Z1611 28),(R u121 Z2936 121),Z3953⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1018 u92 92),(R u121 Z2100 121),Z3386⟩,⟨Z441,Z1213,Z2356,Z3670⟩,⟨Z599,Z1499,(R (R (R u51 (R Z2618 u35 35) 51) u52 52) u59 59),Z3882⟩,⟨(R u65 Z840 65),Z1712,(R (R Z3104 u92 92) u122 122),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z178,(R Z4098 u60 60),Z178,Z178⟩,Z1062,(R Z2168 u122 122),Z3500⟩,⟨Z473,(R u121 Z1268 121),(R u63 Z2392 63),Z3746⟩,⟨(R Z678 u30 30),(R u94 Z1542 94),(R u56 Z2755 56),Z3906⟩,⟨Z884,(R u37 (R Z1888 u5 5) 37),(R Z3155 u127 127),Z3999⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1117 94),(R u36 Z2238 36),Z3568⟩,⟨Z492,(R u28 Z1343 28),Z2483,Z3787⟩,⟨(R u71 Z751 71),(R u63 Z1566 63),(R Z2803 u120 120),(R Z3933 u60 60)⟩,⟨Z908,(R u37 Z1913 37),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4050,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,(R u56 (R u36 Z2028 36) 56),Z3333⟩,⟨Z386,(R u56 Z1191 56),Z2335,Z3620⟩,⟨Z573,(R u28 Z1399 28),Z2570,Z3861⟩,⟨Z797,(R u94 Z1635 94),(R u121 Z2940 121),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4073,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,(R Z2138 u58 58),Z3424⟩,⟨Z452,Z1225,Z2366,Z3708⟩,⟨Z618,(R u94 Z1530 94),(R (R (R Z2696 u100 100) u115 115) u120 120),Z3886⟩,⟨(R u65 Z853 65),(R u36 Z1727 36),(R u57 Z3111 57),Z3982⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4115,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1074 u69 69),(R (R u43 (R Z2194 u35 35) 43) u59 59),Z3519⟩,⟨Z479,(R u121 Z1276 121),(R (R Z2433 u107 107) u127 127),Z3760⟩,⟨Z700,(R u94 Z1546 94),(R u56 Z2766 56),Z3910⟩,⟨Z892,(R u101 Z1892 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4155 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),Z2265,Z3577⟩,⟨(R u43 Z503 43),(R Z1367 u59 59),Z2487,Z3803⟩,⟨Z762,(R u63 Z1572 63),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3939⟩,⟨Z917,(R u101 Z1933 101),Z3302,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,Z997,(R (R Z2060 u100 100) u120 120),Z3337⟩,⟨(R u1 Z405 1),(R u56 Z1197 56),Z2342,Z3656⟩,⟨Z579,(R u28 Z1406 28),Z2583,Z3874⟩,⟨Z803,(R u94 Z1648 94),(R u121 Z2944 121),Z3964⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1041,(R Z2143 u58 58),Z3439⟩,⟨Z457,(R u57 Z1239 57),Z2371,Z3715⟩,⟨Z637,(R u94 Z1534 94),(R Z2722 u55 55),Z3898⟩,⟨Z871,Z1758,(R u63 (R u57 Z3118 57) 63),Z3986⟩⟩,⟨⟨⟨Z264,Z4121,Z264,Z264⟩,Z1083,(R u43 Z2224 43),Z3527⟩,⟨Z483,Z1288,(R Z2456 u64 64),Z3764⟩,⟨(R u7 Z720 7),(R u94 Z1551 94),Z2771,Z3919⟩,⟨Z899,(R u101 Z1899 101),(R u94 Z3188 94),Z4008⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1158 71),(R (R Z2274 u100 100) u107 107),Z3586⟩,⟨Z522,Z1385,(R u57 Z2497 57),Z3826⟩,⟨Z772,Z1582,(R u57 Z2923 57),Z3943⟩,⟨(R u51 Z932 51),(R u101 Z1938 101),(R (R Z3312 u120 120) u127 127),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z948,(R u37 (R u7 Z1962 7) 37),Z3322⟩,⟨(R u7 Z344 7),(R u71 Z1172 71),(R u37 Z2291 37),Z3596⟩,⟨(R Z545 u107 107),(R Z1390 u92 92),(R u121 Z2532 121),Z3831⟩,⟨Z783,(R Z1603 u127 127),(R u57 Z2928 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1006,(R u57 (R u43 Z2076 43) 57),Z3382⟩,⟨(R u65 Z428 65),Z1203,Z2348,Z3665⟩,⟨(R Z596 u92 92),(R Z1469 u30 30),(R Z2593 u122 122),Z3879⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R (R Z3100 u92 92) u122 122),Z3971⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4091,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1056,(R Z2164 u122 122),Z3472⟩,⟨Z469,(R u57 Z1253 57),Z2382,Z3722⟩,⟨Z656,(R u94 Z1539 94),Z2748,Z3903⟩,⟨Z879,(R (R u36 (R Z1843 u35 35) 36) u52 52),(R u121 Z3138 121),Z3993⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4133,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1102 u30 30),(R u43 (R u36 Z2232 36) 43),Z3563⟩,⟨Z488,(R u94 Z1331 94),Z2474,Z3782⟩,⟨(R u71 Z742 71),(R u63 Z1560 63),Z2798,Z3926⟩,⟨Z905,(R u37 Z1907 37),(R u94 Z3204 94),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u101 (R u71 Z2000 71) 101),Z3328⟩,⟨(R u71 Z367 71),Z1182,Z2325,Z3615⟩,⟨(R u28 Z552 28),(R u28 Z1395 28),(R (R Z2565 u52 52) u58 58),Z3839⟩,⟨Z794,(R u28 Z1612 28),(R u121 Z2937 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1020 u92 92),(R u121 Z2109 121),Z3390⟩,⟨Z444,Z1219,Z2358,Z3674⟩,⟨Z602,(R u94 Z1527 94),(R (R (R (R u51 (R Z2619 u35 35) 51) u52 52) u55 55) u59 59),Z3883⟩,⟨(R u65 Z843 65),(R u36 Z1723 36),Z3105,Z3978⟩⟩,⟨⟨⟨Z179,Z4099,Z179,Z179⟩,Z1067,(R Z2169 u122 122),Z3501⟩,⟨Z476,(R u121 Z1270 121),(R u63 (R u43 Z2394 43) 63),Z3756⟩,⟨(R u94 Z681 94),(R u94 Z1543 94),(R u56 Z2757 56),Z3907⟩,⟨Z885,(R u101 Z1889 101),Z3158,Z4000⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4147,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,(R u36 Z2241 36),Z3569⟩,⟨Z493,(R u28 Z1346 28),Z2484,Z3789⟩,⟨Z758,(R u63 Z1568 63),(R (R (R Z2853 u115 115) u120 120) u127 127),(R Z3934 u60 60)⟩,⟨Z909,(R u37 Z1915 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z975 28),(R u36 Z2029 36),Z3334⟩,⟨Z387,Z1193,Z2336,Z3652⟩,⟨Z574,(R u28 Z1400 28),Z2574,Z3866⟩,⟨Z800,(R u94 Z1636 94),(R u121 Z2941 121),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4076 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R Z2140 u58 58),Z3427⟩,⟨Z453,(R Z1231 u120 120),Z2367,Z3710⟩,⟨(R Z621 u5 5),(R u94 Z1531 94),(R (R (R Z2698 u100 100) u115 115) u120 120),Z3895⟩,⟨Z859,(R u36 Z1728 36),(R u57 Z3112 57),Z3983⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4118,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1075 u69 69),(R (R u43 (R Z2195 u35 35) 43) u59 59),Z3521⟩,⟨Z480,(R u121 Z1277 121),(R (R Z2434 u107 107) u127 127),Z3761⟩,⟨Z705,(R u94 Z1547 94),(R u56 Z2767 56),Z3913⟩,⟨Z894,(R u101 Z1895 101),(R (R Z3183 u30 30) u58 58),Z4004⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4156,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),Z2268,Z3579⟩,⟨(R u43 Z509 43),Z1378,Z2488,Z3805⟩,⟨Z765,Z1574,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3940⟩,⟨(R u51 Z921 51),(R u101 Z1934 101),Z3303,Z4027⟩⟩⟩,⟨⟨⟨⟨Z61,Z4056,Z61,Z61⟩,Z999,Z2064,Z3339⟩,⟨Z410,(R u56 Z1198 56),Z2344,Z3658⟩,⟨Z581,(R u28 Z1408 28),(R Z2588 u122 122),Z3875⟩,⟨Z804,(R Z1657 u92 92),(R (R u121 Z2945 121) u122 122),Z3965⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4085,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1046 u5 5),Z2148,Z3449⟩,⟨Z458,(R u57 Z1242 57),Z2372,Z3716⟩,⟨(R Z647 u69 69),(R u94 Z1535 94),(R u101 Z2734 101),Z3899⟩,⟨Z873,(R Z1760 u100 100),(R u57 Z3123 57),Z3988⟩⟩,⟨⟨⟨Z267,(R Z4126 u60 60),Z267,Z267⟩,Z1089,(R u43 (R u36 Z2225 36) 43),Z3530⟩,⟨Z484,(R u28 Z1291 28),(R Z2458 u64 64),Z3775⟩,⟨(R u7 Z725 7),(R u94 Z1552 94),Z2784,Z3920⟩,⟨Z901,(R u101 Z1901 101),(R u94 Z3193 94),Z4010⟩⟩,⟨⟨Z334,(R u71 Z1161 71),Z2276,Z3587⟩,⟨Z525,Z1386,(R u57 (R u51 Z2499 51) 57),Z3827⟩,⟨Z773,Z1584,(R u57 Z2924 57),Z3944⟩,⟨(R u51 Z935 51),(R u101 Z1939 101),(R (R Z3314 u120 120) u127 127),Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
