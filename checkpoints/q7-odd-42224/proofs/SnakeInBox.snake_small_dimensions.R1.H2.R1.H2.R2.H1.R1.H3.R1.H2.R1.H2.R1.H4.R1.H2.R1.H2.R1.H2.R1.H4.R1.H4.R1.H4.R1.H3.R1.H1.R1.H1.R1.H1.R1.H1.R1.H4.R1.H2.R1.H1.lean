import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2460966 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 126459138850916) (lf 15369281699) (lf 15369281699)) (lf 119310502125765) (lf 16712081641)) (node (node (lf 95118293082253) (lf 14227767303) (lf 95118293082253) (lf 95118293082253)) (lf 130304812916909) (lf 114912724066449) (lf 13577312605488510992464)) (node (node (lf 30238247673875) (lf 123156845821996) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 6376087579) (lf 1974465)) (node (node (lf 990895282651873420) (lf 13422362691) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738356228145) (lf 15772475619) (lf 3211569))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (lf 12282290339) (lf 745551) (lf 62129722712165)) (node (node (lf 1695889) (lf 85772107743256) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 1531274456545656852) (lf 991335)) (node (node (lf 7895918115861830975622) (lf 123157382692916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 138001528627387) (lf 68725987057749) (lf 3350935)) (node (node (lf 14966841503) (lf 16107724912) (lf 14966841503) (lf 14966841503)) (lf 869299194305052832) (lf 128108474179749) (lf 3326271))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 127555161342088) (lf 6241755205) (lf 132507057873125)) (node (node (lf 9731940489) (lf 131951596797976) (lf 9731940489) (lf 9731940489)) (lf 16174686383) (lf 999917878962176150) (lf 2056411)) (node (node (lf 118757994471574) (lf 125356540198966) (lf 118757994471574) (lf 118757994471574)) (lf 106115557073053) (lf 139103053717709) (lf 3211535)) (node (node (lf 106113677910173) (lf 14362001487) (lf 106113677910173) (lf 106113677910173)) (lf 117111747322053) (lf 127008828350631) (lf 3408201))) (node (node (node (lf 110511187370117) (lf 12080021511) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064422562) (lf 778319) (lf 62129856929895)) (node (node (lf 115459056910483) (lf 125354795368476) (lf 115459056910483) (lf 115459056910483)) (lf 1540277) (lf 123709622493337) (lf 2056383)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (lf 11732412989545260630046) (lf 14967070935) (lf 3277083)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 56630687899719) (lf 66527500738633) (lf 3490133)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369347237) (lf 131956831289446) (lf 15369347237) (lf 15369347237)) (lf 119310502125705) (lf 1925227)) (node (node (lf 112710479093893) (lf 15033171975) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488486540) (lf 14430150867) (lf 13577312604388730732592)) (node (node (lf 47832447000599) (lf 136350985551916) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 14832853147) (lf 16712081601)) (node (node (lf 2080595991) (lf 1695939) (lf 2080595991) (lf 2080595991)) (lf 11806208975238511067168) (lf 1876069) (lf 3391797))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (lf 15503646887) (lf 1679555) (lf 59930565189677)) (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 990910679573217476) (lf 843831)) (node (node (lf 18143619751945) (lf 136351522422836) (lf 18143619751945) (lf 18143619751945)) (lf 1126003273486385306) (lf 68725987057693) (lf 3514795)) (node (node (lf 35736342749209) (lf 16913031292) (lf 35736342749209) (lf 35736342749209)) (lf 1630403) (lf 1044961022799544484) (lf 3440961))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 7315496973) (lf 139104396091621)) (node (node (lf 11879456905) (lf 98966515908636) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 123709622509781) (lf 2072701)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 9298167940976811344076) (lf 3326223)) (node (node (lf 106113677893785) (lf 15301640271) (lf 106113677893785) (lf 106113677893785)) (lf 117111478853765) (lf 1044962122311188646) (lf 3162443))) (node (node (node (lf 13490069641) (lf 12482723847) (lf 13490069641) (lf 13490069641)) (lf 59926403964965) (lf 1827023) (lf 13503516619794991923246)) (node (node (lf 46732801122323) (lf 138548935098396) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 136904298930377) (lf 16846282975)) (node (node (lf 10478164982626875818004) (lf 13087801408) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12953575607) (lf 1585320401457348688) (lf 3522845)) (node (node (lf 1017906985415508131) (lf 138552693194836) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 8486430125394151096454) (lf 136904835916005) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 138554572243056) (lf 99517413499013) (lf 99517413499013)) (lf 8560262142083443769540) (lf 15906726115)) (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 3288719403) (lf 14430134419) (lf 16175194289)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023577) (lf 16846119067) (lf 3187075)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 11806208975238511067168) (lf 1603340847951945796) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3342711) (lf 4630814725) (lf 4630814725)) (lf 11208532105) (lf 1925327) (lf 68727060930637)) (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (lf 35737416605713) (lf 120960776315076) (lf 8121032761)) (node (node (lf 10330428900450345598996) (lf 12214362166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916399665309) (lf 123709890978005) (lf 3211529)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 55530505183301) (lf 7449944167) (lf 3547567))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 15906513101) (lf 139104127590573)) (node (node (lf 14027202705) (lf 10469531676) (lf 14027202705) (lf 14027202705)) (lf 1482805) (lf 123709622509769) (lf 208915598770268)) (node (node (lf 10404368998033204142098) (lf 109963645616186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 53332690001951) (lf 3227927)) (node (node (lf 106113677861009) (lf 16107044943) (lf 106113677861009) (lf 106113677861009)) (lf 125907840311429) (lf 62129454243941) (lf 3293515))) (node (node (node (lf 24740957921293) (lf 1597447) (lf 24740957921293) (lf 24740957921293)) (lf 59926403915789) (lf 62128917192781) (lf 16175194287)) (node (node (lf 29138736029701) (lf 105564659515436) (lf 29138736029701) (lf 29138736029701)) (lf 105015642742935) (lf 9150593986187843240136) (lf 2072825)) (node (node (lf 103914386186381) (lf 116561118134336) (lf 103914386186381) (lf 103914386186381)) (lf 105015911309471) (lf 1585320401323032608) (lf 3178789)) (node (node (lf 55528894275619) (lf 131955757547606) (lf 55528894275619) (lf 55528894275619)) (lf 57729796874309) (lf 16175145191) (lf 3244383)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 8560262142083443769480) (lf 15772442795)) (node (node (lf 9961593105864873607174) (lf 16643981319) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 51132995510293) (lf 2056419)) (node (node (lf 118208171532435) (lf 12080242740) (lf 118208171532435) (lf 118208171532435)) (lf 34638576050203) (lf 68725987057755) (lf 3260675)) (node (node (lf 10671579287) (lf 15302418532) (lf 10671579287) (lf 10671579287)) (lf 12953575613) (lf 13134568226422339960868) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 96768164659336) (lf 1053962173398220994) (lf 68726792429613)) (node (node (lf 5435957257) (lf 117657945423896) (lf 5435957257) (lf 5435957257)) (lf 11215908654132681342992) (lf 122610110881991) (lf 2072827)) (node (node (lf 119307817394327) (lf 13893025846) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021021) (lf 123709890928845) (lf 3195149)) (node (node (lf 53328528744465) (lf 136352864600136) (lf 53328528744465) (lf 53328528744465)) (lf 55531042021381) (lf 131407277777095) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 10469212167) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129204227498147) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 1812127763) (lf 13892812828) (lf 1812127763) (lf 1812127763)) (lf 1387139475112755220) (lf 119311441666201) (lf 16980353213)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 35738356211759) (lf 123710025195735) (lf 3473689)) (node (node (lf 1335331) (lf 16912449615) (lf 1335331) (lf 1335331)) (lf 8412634141899923931268) (lf 62129454243913) (lf 3211601))) (node (node (node (lf 9887797121270329483268) (lf 13422878792) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11068532857727317475340) (lf 62128917192721) (lf 1974385)) (node (node (lf 46732801187861) (lf 11543371820) (lf 46732801187861) (lf 46732801187861)) (lf 12282282134) (lf 9150593986187708924056) (lf 2040049)) (node (node (lf 846764701413228684) (lf 126456722931776) (lf 846764701413228684) (lf 846764701413228684)) (lf 12819292335) (lf 8302034753247350751392) (lf 3457325)) (node (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 12101532526851584983048) (lf 16175145189) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (lf 110514274869385) (lf 16175145161)) (node (node (lf 112710479126669) (lf 14228185172) (lf 112710479126669) (lf 112710479126669)) (lf 6936768500368374268044) (lf 123709085556881) (lf 13577312605488510992432)) (node (node (lf 47830433718291) (lf 125355869110316) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 1558297154291458074) (lf 1843393)) (node (node (lf 990895282853224588) (lf 13423370312) (lf 990895282853224588) (lf 990895282853224588)) (lf 35738356228129) (lf 15504007331) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (lf 15503515811) (lf 876623) (lf 68727060930667)) (node (node (lf 1302663) (lf 94568200896536) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 1531274456545656852) (lf 991319)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855787295844155546) (lf 53332555767837) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 16643981379) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 565315) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 127555161325704) (lf 7315497029) (lf 139104127639781)) (node (node (lf 10805715085) (lf 136349643374616) (lf 10805715085) (lf 10805715085)) (lf 12953460909) (lf 972895731106496662) (lf 2056379)) (node (node (lf 118757524684936) (lf 126456051843126) (lf 118757524684936) (lf 118757524684936)) (lf 103915996946589) (lf 121510330736797) (lf 3244303)) (node (node (lf 123705863954589) (lf 14362992726) (lf 123705863954589) (lf 123705863954589)) (lf 125907840344261) (lf 131407143297191) (lf 3424585))) (node (node (node (lf 13490004101) (lf 12080701492) (lf 13490004101) (lf 13490004101)) (lf 1417261) (lf 909391) (lf 62129856929839)) (node (node (lf 15944596496403) (lf 126454307012636) (lf 15944596496403) (lf 15944596496403)) (lf 1482916) (lf 136903762026697) (lf 1958111)) (node (node (lf 981886983952629915) (lf 136351925076026) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405495) (lf 14967038111) (lf 3391773)) (node (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (lf 98531217821735768159698950) (lf 66528037642313) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 136354877866086) (lf 12148056197) (lf 12148056197)) (lf 119311039013061) (lf 7315742763)) (node (node (lf 112711552966797) (lf 15033491552) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 14698586323) (lf 16175194349)) (node (node (lf 84023517546408279781031942) (lf 138550008840236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953542169) (lf 16846151899) (lf 16711950529)) (node (node (lf 4228112411) (lf 14227767363) (lf 4228112411) (lf 4228112411)) (lf 1441187619047669808) (lf 59930430971973) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3228023) (lf 4630618117) (lf 4630618117)) (lf 127005875298467) (lf 1794253) (lf 68726792478765)) (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (lf 35737416622125) (lf 120960776315090) (lf 712759)) (node (node (lf 31338296188949) (lf 138550545711156) (lf 31338296188949) (lf 31338296188949)) (lf 1126004372998013082) (lf 68725718556749) (lf 3522821)) (node (node (lf 53328528793625) (lf 13422420040) (lf 53328528793625) (lf 53328528793625)) (lf 1728707) (lf 1062975421309026468) (lf 3473729))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 100344827939109294114897932) (lf 132507057823949)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (lf 16174817457) (lf 119311441764553) (lf 208915598770268)) (node (node (lf 32437673631771) (lf 105565599039546) (lf 32437673631771) (lf 32437673631771)) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 3358995)) (node (node (lf 123705863938201) (lf 15302516836) (lf 123705863938201) (lf 123705863938201)) (lf 125907571875973) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 13490135177) (lf 12483354682) (lf 13490135177) (lf 13490135177)) (lf 26941055082509) (lf 1958095) (lf 132507192090855)) (node (node (lf 15944596496389) (lf 98967589650476) (lf 15944596496389) (lf 15944596496389)) (lf 4228325431) (lf 123709622395033) (lf 16846282943)) (node (node (lf 10478164982626875817996) (lf 109964048269376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12953575599) (lf 1585320401457348640) (lf 3359011)) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 128108608659657) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 138555109113976) (lf 125906229502117) (lf 125906229502117)) (lf 7969930299079227113608) (lf 15906726059)) (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 4228259887) (lf 14698569875) (lf 16175145137)) (node (node (lf 118208171548823) (lf 12080144436) (lf 118208171548823) (lf 118208171548823)) (lf 11511308769138242404404) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 1441187618644951072) (lf 1603340847951945764) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 3375481) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15637733541) (lf 1794243) (lf 68727060930605)) (node (node (lf 5435957261) (lf 10201194520) (lf 5435957261) (lf 5435957261)) (lf 62126769446957) (lf 1761367) (lf 206716307046456)) (node (node (lf 10330428900450345598984) (lf 13087719478) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139100906021045) (lf 139103053766869) (lf 3227913)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (lf 55531042054213) (lf 7449927751) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 14832738501) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339638464533) (lf 136904298930391) (lf 208915598770268)) (node (node (lf 10404369013426501148690) (lf 12482895930) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356244535) (lf 12913153249393756454942) (lf 3277079)) (node (node (lf 123705863905425) (lf 16107823216) (lf 123705863905425) (lf 123705863905425)) (lf 125908377182341) (lf 66527500755045) (lf 3342667))) (node (node (node (lf 24740957888517) (lf 1105987) (lf 24740957888517) (lf 24740957888517)) (lf 11068262641749675245580) (lf 62128917192777) (lf 16040943847)) (node (node (lf 46730922074117) (lf 11543273516) (lf 46730922074117) (lf 46730922074117)) (lf 104465886920854) (lf 8265118743802991411352) (lf 2072817)) (node (node (lf 121508719730843) (lf 117660629778496) (lf 121508719730843) (lf 121508719730843)) (lf 12819325111) (lf 15101321437) (lf 3326247)) (node (node (lf 29140078338053) (lf 136353804124246) (lf 29140078338053) (lf 29140078338053)) (lf 44535120437257) (lf 136904835915977) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 30239724199971) (lf 8560262142083443753096) (lf 16846250155)) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (lf 91277957943850287122169894) (lf 186923151433796) (lf 2056403)) (node (node (lf 118209782145171) (lf 13893009460) (lf 118209782145171) (lf 118209782145171)) (lf 172627486793770) (lf 53332555816989) (lf 3285391)) (node (node (lf 12819095707) (lf 15435874371) (lf 12819095707) (lf 12819095707)) (lf 12953575585) (lf 130307497681093) (lf 3473723))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (lf 127555161342116) (lf 1679437) (lf 59930162339885)) (node (node (lf 3288604689) (lf 123155503644696) (lf 3288604689) (lf 3288604689)) (lf 11216124826914795126800) (lf 119311441649815) (lf 16980599019)) (node (node (lf 119307280507017) (lf 116560447045686) (lf 119307280507017) (lf 119307280507017)) (lf 106115557138605) (lf 139103322218709) (lf 3244301)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (lf 97926090784102505085681668) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 10470088732) (lf 84122371432581) (lf 84122371432581)) (lf 129205167038635) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 1234000593027235859) (lf 116558702215196) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 169328347742228) (lf 136903762043033) (lf 1139548160517701820)) (node (node (lf 120407060603027) (lf 123157785346106) (lf 120407060603027) (lf 120407060603027)) (lf 35738356211743) (lf 15101321435) (lf 3490073)) (node (node (lf 2885984291) (lf 16913129596) (lf 2885984291) (lf 2885984291)) (lf 8412670170696942895236) (lf 66527500755017) (lf 3391829))) (node (node (node (lf 86321394720901) (lf 1695751) (lf 86321394720901) (lf 86321394720901)) (lf 11068532859376786243596) (lf 101553310987325458780586000) (lf 62129722695729)) (node (node (lf 46732801122309) (lf 13892943916) (lf 46732801122309) (lf 46732801122309)) (lf 104465886920854) (lf 1794139) (lf 2040033)) (node (node (lf 990879889489084556) (lf 131954281152576) (lf 990879889489084556) (lf 990879889489084556)) (lf 12819292319) (lf 15504023779) (lf 3522861)) (node (node (lf 10773348923200854310916) (lf 131956428636256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12101532530700077023240) (lf 136904835899593) (lf 3408225))))) (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 136354743648356) (lf 12148121765) (lf 12148121765)) (lf 128107132035271) (lf 16712016073)) (node (node (lf 112711552868493) (lf 14362001415) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486564) (lf 132505178546321) (lf 13577312605488510795824)) (node (node (lf 30238650343447) (lf 126455380754476) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558553) (lf 14967087323) (lf 16980582625)) (node (node (lf 2214846491) (lf 1695811) (lf 2214846491) (lf 2214846491)) (lf 35738356162593) (lf 15772442787) (lf 3326257))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 12282355879) (lf 12175328519692063703106) (lf 62129722712109)) (node (node (lf 1433735) (lf 98966247473176) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 119311307530437) (lf 991287)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 1126004373065261226) (lf 68725987057741) (lf 3449251)) (node (node (lf 1318945) (lf 16644595832) (lf 1318945) (lf 1318945)) (lf 581699) (lf 1062977070778040484) (lf 3375425))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (lf 1400875) (lf 5167947789) (lf 130307900350637)) (node (node (lf 11879456909) (lf 138548666662936) (lf 11879456909) (lf 11879456909)) (lf 11879686289) (lf 999917878962077846) (lf 16846250171)) (node (node (lf 972865490711134344) (lf 131953610063926) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100905971885) (lf 139103053717661) (lf 3260687)) (node (node (lf 106113677910169) (lf 15033172047) (lf 106113677910169) (lf 106113677910169)) (lf 112713432342661) (lf 1071984270166999238) (lf 3457353))) (node (node (node (lf 10268844169) (lf 12214255623) (lf 10268844169) (lf 10268844169)) (lf 26941055131661) (lf 1712335) (lf 62129856897071)) (node (node (lf 29138736029715) (lf 131951865233436) (lf 29138736029715) (lf 29138736029715)) (lf 12617949348) (lf 119311307448473) (lf 1958079)) (node (node (lf 981886983952621714) (lf 138550948364346) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691372719) (lf 8265145767599913156766) (lf 3440925)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 13282196226605860044872) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 138553901154406) (lf 15369412773) (lf 15369412773)) (lf 128107668906181) (lf 1630363545496281130)) (node (node (lf 918828892453707908) (lf 15301640199) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 14295916691) (lf 132507192107185)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023605) (lf 14967070875) (lf 1135043461647171776)) (node (node (lf 6375596059) (lf 14228676692) (lf 6375596059) (lf 6375596059)) (lf 1441187619047669792) (lf 59930430971941) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 1925325) (lf 68727060930661)) (node (node (lf 927837191354318982) (lf 10201096216) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688749) (lf 118761551708356) (lf 1684412238180040758)) (node (node (lf 84626873552489231146975240) (lf 102266795671606) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115557187765) (lf 68725718556701) (lf 3547567)) (node (node (lf 53330676293663) (lf 116561655005256) (lf 53330676293663) (lf 53330676293663)) (lf 1859779) (lf 1062977070777794724) (lf 3506497))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 14027432133) (lf 132507057823917)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (lf 16174686353) (lf 136903762043093) (lf 25502392428)) (node (node (lf 32437539397651) (lf 12482797626) (lf 32437539397651) (lf 32437539397651)) (lf 9298023808194401697948) (lf 1826911) (lf 3195157)) (node (node (lf 106113677893777) (lf 15435874383) (lf 106113677893777) (lf 106113677893777)) (lf 125908377247941) (lf 1071983720075411622) (lf 3244363))) (node (node (node (lf 7379382255801213173892) (lf 12885426183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416805) (lf 1712209) (lf 16175194347)) (node (node (lf 29139004497941) (lf 100067101294636) (lf 29139004497941) (lf 29139004497941)) (lf 4228309015) (lf 136904298930329) (lf 16040845503)) (node (node (lf 10478164982626875768844) (lf 12885549120) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953575583) (lf 12986944728738600452128) (lf 3424547)) (node (node (lf 29140078338083) (lf 125358687682646) (lf 29140078338083) (lf 29140078338083)) (lf 1646665) (lf 15638257893) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 8560226109437932765320) (lf 16040943843)) (node (node (lf 647199) (lf 16107044871) (lf 647199) (lf 647199)) (lf 7449485359) (lf 8043744303020015894674) (lf 16174948529)) (node (node (lf 118209782161559) (lf 13087703092) (lf 118209782161559) (lf 118209782161559)) (lf 11511308765289750364184) (lf 1810525) (lf 3227907)) (node (node (lf 10805829783) (lf 15033983072) (lf 10805829783) (lf 10805829783)) (lf 106115691421873) (lf 1603338648727093284) (lf 3211577))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (lf 15637733513) (lf 1925315) (lf 62129722466349)) (node (node (lf 2214731785) (lf 13892780056) (lf 2214731785) (lf 2214731785)) (lf 62125695672337) (lf 6376054807) (lf 16712016089)) (node (node (lf 10330428900450345582600) (lf 109963377180726) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916399599773) (lf 121510733455517) (lf 3326217)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 55530236715013) (lf 13208364209916567142438) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 10200743943) (lf 40133852274697) (lf 40133852274697)) (lf 102816082665643) (lf 15906480325) (lf 139104127393965)) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (lf 169328549208100) (lf 123709622509721) (lf 208915598770268)) (node (node (lf 87421711769747) (lf 13893058618) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244527) (lf 12913153249393488019486) (lf 3408153)) (node (node (lf 8265006124671624773776) (lf 16643981391) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8412670172896167502018) (lf 57731273498697) (lf 3457357))) (node (node (node (lf 42334217805837) (lf 1597575) (lf 42334217805837) (lf 42334217805837)) (lf 11068532859376786292772) (lf 53331750363153) (lf 16040911023)) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (lf 12752183462) (lf 9150593986187843240088) (lf 2072801)) (node (node (lf 121508719763613) (lf 123158187999296) (lf 121508719763613) (lf 121508719763613)) (lf 12819325103) (lf 15101304993) (lf 3326251)) (node (node (lf 55528894341157) (lf 138552827412566) (lf 55528894341157) (lf 55528894341157)) (lf 57729259970569) (lf 16712016103) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137507) (lf 647245) (lf 9224444023324234498218)) (node (node (lf 1302673) (lf 16912449543) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 186923151433748) (lf 1859795)) (node (node (lf 118209782210711) (lf 116560312827956) (lf 118209782210711) (lf 118209782210711)) (lf 172627486793754) (lf 68725718605909) (lf 3293443)) (node (node (lf 12819095703) (lf 15436636262) (lf 12819095703) (lf 12819095703)) (lf 12953559201) (lf 125909316706469) (lf 3522875))) (node (node (node (lf 882795696314450053) (lf 3506553) (lf 882795696314450053) (lf 882795696314450053)) (lf 1044931881714614408) (lf 5436448837) (lf 68726792233005)) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (lf 11879702701) (lf 122609976533143) (lf 16980598971)) (node (node (lf 87971199107208) (lf 117659958689846) (lf 87971199107208) (lf 87971199107208)) (lf 106115557138589) (lf 123709890928797) (lf 3326221)) (node (node (lf 53330676293649) (lf 14227767375) (lf 53330676293649) (lf 53330676293649)) (lf 97926681079912863791333380) (lf 131407143526599) (lf 3260743))) (node (node (node (lf 9731907717) (lf 11543085063) (lf 9731907717) (lf 9731907717)) (lf 1053937981860438178) (lf 663631) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 1387139475112755220) (lf 123709622493385) (lf 2056431)) (node (node (lf 120409073885339) (lf 125356808634426) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148527) (lf 15101321431) (lf 3522841)) (node (node (lf 1306066984232058915) (lf 117661971955796) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 8412670172895966150788) (lf 66528037642341) (lf 3424597))) (node (node (node (lf 95117487743109) (lf 1105999) (lf 95117487743109) (lf 95117487743109)) (lf 103915728511147) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 83418980840616371454885892) (lf 116559775957036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 104465886920854) (lf 6376104027) (lf 2040001)) (node (node (lf 990895282853224602) (lf 136352327729216) (lf 990895282853224602) (lf 990895282853224602)) (lf 7084410014100092207262) (lf 15772459235) (lf 3457327)) (node (node (lf 11611185315) (lf 136354475212896) (lf 11611185315) (lf 11611185315)) (lf 12101532530700077006856) (lf 16712016101) (lf 3440993))))) (node (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 138553766936676) (lf 11611185285) (lf 11611185285)) (lf 128107668906183) (lf 9150666052579048063176)) (node (node (lf 95118293049477) (lf 14362402902) (lf 95118293049477) (lf 95118293049477)) (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 13577312605488242360368)) (node (node (lf 47830836387863) (lf 131952938975276) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023607) (lf 14832853203) (lf 16712081633)) (node (node (lf 4228128799) (lf 1597519) (lf 4228128799) (lf 4228128799)) (lf 35737953509409) (lf 8634112179769926238370) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (lf 15503581351) (lf 1695949) (lf 68726792478821)) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 121510599237829) (lf 843863)) (node (node (lf 18143619768341) (lf 131953475846196) (lf 18143619768341) (lf 18143619768341)) (lf 1126004373065261210) (lf 53332555702301) (lf 3482023)) (node (node (lf 35736342749213) (lf 16912449603) (lf 35736342749213) (lf 35736342749213)) (lf 1614019) (lf 8707908163813707907236) (lf 3408193))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (lf 25841543503907) (lf 7315628109) (lf 139104127639725)) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (lf 16174686381) (lf 999917328870719638) (lf 16846119099)) (node (node (lf 118757994471560) (lf 136351656640566) (lf 118757994471560) (lf 118757994471560)) (lf 139100905971869) (lf 139103053652125) (lf 3293455)) (node (node (lf 88521223381137) (lf 15034081376) (lf 88521223381137) (lf 88521223381137)) (lf 125908377215173) (lf 1071984270166999206) (lf 3490121))) (node (node (node (lf 110511187435657) (lf 12214919222) (lf 110511187435657) (lf 110511187435657)) (lf 24741897609229) (lf 1695943) (lf 13503521126143398363182)) (node (node (lf 46730922074131) (lf 136349911810076) (lf 46730922074131) (lf 46730922074131)) (lf 12617949348) (lf 136903762026649) (lf 1827007)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 1843297) (lf 3490077)) (node (node (lf 15235113123) (lf 136353669906516) (lf 15235113123) (lf 15235113123)) (lf 7896134315035445444742) (lf 132506789404901) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 136355548954736) (lf 15369281669) (lf 15369281669)) (lf 119310502109321) (lf 16040960235)) (node (node (lf 253969) (lf 15301927012) (lf 253969) (lf 253969)) (lf 1433647) (lf 14698602707) (lf 16175194345)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119897) (lf 14698569883) (lf 3162371)) (node (node (lf 4228112407) (lf 14362001475) (lf 4228112407) (lf 4228112407)) (lf 1441187619047604256) (lf 59930162274341) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3277175) (lf 4630683653) (lf 4630683653)) (lf 11879637157) (lf 1794255) (lf 62129722662957)) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 120960574963908) (lf 2039929)) (node (node (lf 10330320810210796666888) (lf 105565330604086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916399665325) (lf 105181121517887267174711324) (lf 3178761)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 1892455) (lf 3522881))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 14832771277) (lf 139104127590605)) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497320592) (lf 119311441764505) (lf 25502392412)) (node (node (lf 50031738724379) (lf 13087752250) (lf 50031738724379) (lf 50031738724379)) (lf 9298023808194401632412) (lf 53332690034775) (lf 3211543)) (node (node (lf 123705863938193) (lf 15436734566) (lf 123705863938193) (lf 123705863938193)) (lf 117111747289221) (lf 1908841) (lf 3260747))) (node (node (node (lf 1155085) (lf 12886007872) (lf 1155085) (lf 1155085)) (lf 59926672416781) (lf 53331750395977) (lf 16175194343)) (node (node (lf 46731190542357) (lf 102266124582956) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835849238) (lf 136903761928345) (lf 137454927200446)) (node (node (lf 103914654638235) (lf 13893107776) (lf 103914654638235) (lf 103914654638235)) (lf 105015911309487) (lf 1585320401457250336) (lf 3457315)) (node (node (lf 55528357404707) (lf 126458199326806) (lf 55528357404707) (lf 55528357404707)) (lf 57729796874311) (lf 132506789404873) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 8412526040113556504708) (lf 8560262138234951729288) (lf 16040943787)) (node (node (lf 647215) (lf 16107233392) (lf 647215) (lf 647215)) (lf 4228243499) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 100615985488019) (lf 109963242962996) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 53332555817045) (lf 3252619)) (node (node (lf 12819112095) (lf 15301640259) (lf 12819112095) (lf 12819112095)) (lf 106115691421857) (lf 1603340847750348836) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (lf 15637815461) (lf 1925339) (lf 68726792429645)) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (lf 62126769446929) (lf 1540282755446259734) (lf 16712007896)) (node (node (lf 88520954929289) (lf 12214460470) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021037) (lf 139103053766813) (lf 3178765)) (node (node (lf 35736342700049) (lf 131954818023496) (lf 35736342700049) (lf 35736342700049)) (lf 55531042086981) (lf 131407277777123) (lf 3227973))) (node (node (node (lf 9739988966106397196292) (lf 10201653272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102815948431523) (lf 13758931085) (lf 9298240007368016167116)) (node (node (lf 1812111379) (lf 10469629980) (lf 1812111379) (lf 1812111379)) (lf 169328549208084) (lf 136903762043081) (lf 16980484317)) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244511) (lf 12913148743045081579550) (lf 3424537)) (node (node (lf 8265006124671624741008) (lf 16644694136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7822338331541218279556) (lf 66528037642343) (lf 3178833))) (node (node (node (lf 9887797112474236461060) (lf 13422362631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786292748) (lf 62127843385361) (lf 8855513644349823500462)) (node (node (lf 46731190509573) (lf 109962706092076) (lf 46731190509573) (lf 46731190509573)) (lf 12752183446) (lf 9150593986187843141784) (lf 2072769)) (node (node (lf 121508719730829) (lf 125357211287616) (lf 121508719730829) (lf 121508719730829)) (lf 12819325087) (lf 15101206689) (lf 3391789)) (node (node (lf 55528357404677) (lf 125359358771296) (lf 55528357404677) (lf 55528357404677)) (lf 12101532530700077023300) (lf 15638257865) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (lf 10847144912193109417990) (lf 876621) (lf 1941613)) (node (node (lf 1433745) (lf 16912539772) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 186922681532436) (lf 16779067602)) (node (node (lf 6715326495144419672198) (lf 117659824472116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 172627285327898) (lf 53332555767885) (lf 3326211)) (node (node (lf 14966579351) (lf 16107044931) (lf 14966579351) (lf 14966579351)) (lf 12953460897) (lf 130307766132933) (lf 3277119))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 127554490237064) (lf 5436448781) (lf 110016382146554406048989228)) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 999917878962176198) (lf 2056427)) (node (node (lf 972865490711134344) (lf 123157516910646) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472885) (lf 123709890863261) (lf 3162383)) (node (node (lf 88521357631641) (lf 14228774996) (lf 88521357631641) (lf 88521357631641)) (lf 97926681115943859833552900) (lf 131407143526567) (lf 3342663))) (node (node (node (lf 10268778629) (lf 11543830572) (lf 10268778629) (lf 10268778629)) (lf 1053944579064430763) (lf 647239) (lf 1957999)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (lf 12617949348) (lf 136904298930389) (lf 2056415)) (node (node (lf 120409073901723) (lf 126456320278586) (lf 120409073901723) (lf 120409073901723)) (lf 34638576148511) (lf 15101321375) (lf 3195163)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 1630279) (lf 62129454227529) (lf 3473749))) (node (node (node (lf 112709673787525) (lf 1695879) (lf 112709673787525) (lf 112709673787525)) (lf 103915460059301) (lf 123709085556937) (lf 62129454063665)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 6241869851) (lf 1974497)) (node (node (lf 8117414157133615939724) (lf 138551351017536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1581121) (lf 15369789603) (lf 3178801)) (node (node (lf 12148056227) (lf 138553498501216) (lf 12148056227) (lf 12148056227)) (lf 114912455614661) (lf 15638241481) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2460966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a225e1c22115752f06404859095f31b2c404caf910112efe3fe8baa8ebb18b4366475790721d5a391c5dd0e460b62396c72d0eb92ef6159831115fd1d063a08098951b2a3409a4bbb86222ee61598bb0976f11f404c87d710821cfa5dac7af071d2ece11482f4976306d457fcaff0d652ebe1a28a30975b179c2d24bab88e615c25d4caef093d2e9e2e786b2972b07ac17147cd8f9a109256bc1af07192a2e56b8b948fb72a2c3ed4ba58c0a2e825d1c3b30bbe16625d0c4ef0d6d2e7e0dd813096f703745bd4b9d89b61ada5cbc0f9172d2e6e291849c97330ecc24f4b978a462e561d984a2972706ec1c64b91841216925c7c0ff05ed2e362ee878983ea1e225c5c1eb05b12e260458182970f046c17c4b8581ea127a3c4c2d50e471e2439188350d652e0e08a82f6970308a45b84137826e08e25bfc22105e91f3e52186b28e37109438d87ce96fb0a840f2826096f706640b24b798d6604c441e8b7790021d6a1c4c2f905ea03fc1a8813107122936526875696eb1e2c392c72510961b4a5a8c57b0bda2d425b9cb57041e08fc2d285a908aa00dc1eb4b71822a0be25b7c57b07ca17ac2e44b6d856618cc5b44b6b8bda08ea5b4c35316cf1b345b2ca5d07152d8e0dd8b6195621b325adc53316b51f9642987e496bf02641b0874510321e7a51cca390d992d76107823e96b7122c2574b598af60f1c2f585a896af083c1e985a88ab315645aac48f097d2d4e24584a896a308042d242c1858202b22edcb510bb623925a8c6b30b9e17742eb85e311c2238c46a857b0d461a9446e88cb07ca2d3e11485c88bb71acc2ed8b4f11a9018603083c9082d2d3e2e786a10d461a9447188dd119619bc1f282290b95176e35985cf0bc2176c47088e30af61a944658b4d8cde08a42e347c9819a0a7c05647118e221f242124b4b88f21a225a4c3eb0bee0f9a5a3c83910952d161fc80b907ed2d0e07a82d6948f165452382d496830d4c59fc6cf14ba0e3a59ec84b167720e43ee4577832a15da59cc2c3165104fe275813e86e31d9c056815706e20c9a3b3c2550ecd2cde28a84ae966b0a941204b33878e168a598c57f0b491f2e3e58424965f0d4c18e4b2d865e0c9a3b3c36f06491ca6394876696571a9449d437787261e9c39187db093d0dd61ba837701592ca60fe8238964f095c1944b2586a21b0c1934b238a8a072e24484aa827f072c09f4b21857a02b258fc37305ed0db634e84aa86d70dac1b680ac963b09040ef8242963714842b84b198c0a1ada58bc22501592c56543849e9627080411f4b118af6168a424c6510b491d8e4248762961f15ec2d44b0d840a2c2e163824296130dec17b4b07845208fa582c2dd15472a8c3c447bd90321ef2581c6c306552c061f284c295ff20dc39287a907252a8e3918aa295fb18e436645778aee075257dc27b15d61b3257cc82510992bde1e385a895eb088417c47278e4e2022579c01d15e30e9c1d4841695df202441287de95db0a740cbc19701591c9e16d87270f191da6396876895d721343bcc8250ef12ba615f80ac95cf1664572c81f100b21244024ae3848a0ca2570c8050e46207c3444adf8e461fec2b84add8832105c22683dc95b715c439287fc8e9f1d3c3afc8430ebd2b663d3877790921dda56bc571154b2a943ed4a6394c6201256ac2090bfe08f2569ca370f4d2b462728142959f298c3b1498d931a0072559cab3122d2b3627784e513cd2b2e1e385a30d3a12a2564c48d01c12b1e41c8806929f253c435801c958b1c943ee84a29587277c37d89e6958313bc26c89f2957f161434f4abd813210943a088430f952aee17a82f9033a048255cc3af09592ade34e84a50b512ad629e84aa956708344d94ab194ba0e4a557c7ad0fff20043ff4aad8d6a16842564aab89ce1ada554c56b154f211c552c8490ff52a8e3d38392954312242614a9f94b6207a54ec5fd0b492a6e29181b50ad52a6641c8836952f123434f4a958af617b42e34a938332037408f4a9185ae1e463968790951f122425f4a8d8f122a2e42487549513187c3664a8794d61e3a542c48d09552a0e29686ce950301440994a7f8132016439f88410e5d1d26040828c8e430264390874894fb14a42b54a7b83d60b5253cc08101a529de0fa82d494eb07941164a73858e08ea538c2cd00ca0902537c4db135d29b651d884a94d71ca43f04a69851a0a240f0826094cf06ec5304a6594ba0e32531c8490f4d29861c68a5f8d9e29763d38a5b9092211a52cc20d05c5295e35389ae8927124c34f4a5583d608ea407c853101d294e35489348f27214c3c94a5183c6161a527c38d106e293641c87a8949705b40b48073029a052c524c00901321c4c42187408e2f05b40b48079029a1cec38ac0090e2e1c52523c78d148b20944044a43906a2906391878905ad1ebe39687ae947f21243ed4a3d8012109438a882d0f9928ee392878a8e3f0024390871e9473211c4248834946f21243c44a3581320aec39f88410efd28ce102828c9463081416f4a2f839e070c0564a2d8be208a41204a2b92a225744ab8a298766126a21ac4350039289e23885270ae1289628d854f0ad5288e4a185d7128928861e384a8943f287c50085d71405287e2ee85d3141128764a085dd1289286e4b18909141e0d4c50cc2b30715285e17f83071251285617f83051149) (ReplayFast.packedGroup 6 0x95612a825708be02b20fdcc1b0e2a1dc43e6863703f520c61868a4686e30cd41b8401d912e0072416c88b105920ae44f882a904b215c41248239136208a40cc8671031204e43788129023218c408482f91062632400c88710011fd644987f48fdb216c3f647e9911e1fa23f3c85f0fcd1f5643c87d48cd3119c334443990fe10e23e5c87d0f951e8e01f87a28753013c1d447d1809a29d21f5c46707d50f9e23383e687d3119c1f4445f90fe1f42023c45f074a011a21cc8750871006e00d84388023004421c4019803210e200ec9a1003920b64ca801c905726a400e4825915e0072411c9a500392066499801c902725a400e4811922a0072400c99100391fd64ce801c8fdb234c00e47e9933200723f3c8f500391f564c1801c8fa3262400e47cb930e00723d1c871003910ce219801c87530ea400e43ab87560072214c42900390e9e1d3801c875b0eb400e47a18f461e823c2c7a30f091dd63d187748ee71e8c3b9473d8f461cf239ac7a30e6910963fa842481331fd404c40098fea002238cc8190e311ab641686ac8f8f20b44084751905a1d423ddc82d0f751f1642187ca8e27210c38947b590861ed23a6c8430e991ce642187388e57210439547b190821fb2019c7b100651dee3d8877a8e8720e43a147c390721f0a3a3c8010e8d1df640087c688972094225429b904a0a6a39fc8250e7d1dbe41288228edb20943e2460d90a618320eec85303b9036e42980da8d5b20ac356476b90621ab23a5c82f0d591836409860c8a071fa428147478fce140a225c7d5089510963e8842485371df414d41dd8ed607723a1c76d03b91cfe3b781dc81b71d2c06d40998e8e0262395c73f01311c763a1809880671cac01940098e3a002238cc71900112dce0218bd895e300445b94adb8bc62b6a56ecaf115b929fe0208a7e9693180c60f45a78bda169a030c4e500c119a61d48b488ccf0c3416a4577819e15da10fc4630ccd0116022821e88fb117423e43bd87460ef22abc4630cd1154e230855687c711842a943bf87460efa1ddc3a307750166020805880af010402b4047808e0f8a23dc45d08f5155623085548217010c08547c986e632c2243c46b0f910f5e1d383d680db0124036446588ca121a090c04b0241048e0258122823f012c08f4a75854229d233bc46b0ced08b6026822c892b0eac24a43d5874e0f521ecc3a707b10f6e1d383da94a30eb45284587875a161a2b2c4690ac90fae1d483ea87cf0ea41f343e987520fa2613c2a3184d2a4e0258a92997303e45e84cb786d21a845d988e2996b01941b24cb387ca17125eec3e517b91d163a2809899631b0c3774b0f8bda2c3a657c57b0b4932b608489588e271c4c0044cab81ea32a62908c08994f017411c4ca58a9a1bba3cec7b10f391e5e429879695db03345764b21858a2c82651c11b05ed1c3e00481fb0e1e21043b84c5998b2314a650c6a312e531f62968c7c993f095c1924c9d8d8a0c9253cc06714f1326e16280ac99332dbc4b54c97823a0bda64ac55d0ddd324e1038238992304542624c8f85e602b2646c33519171b1412d832499132fb44bb4c878cde172a179c04b009a0bca642c0650279320e35985e319031c044a24c7f841216b263ec0f9185531ee28a86ce8e8b20643a24c7988b2152253cc48514f131de181830f114d31d6103824287bb0e9c1ee4c738d4a23b2638c06901a531be1d785ac906f043c26047258e4a20da636c209161d169e104857b0b4d31ae23584670b952c5e17b82f502222c5a634c10d0279319e11282f498cb175c2f189b498c7141c28284be98c3114c227841098bf0d441b3c0ff05f50d961b3836501593176026804f0b952ba61648ae898b70de41bd80ac98b31a8c3508973170225e262bc6a30d4a24f262ac6410afa1692629c6a5125d31463508978989f1a944534c4d8d4a2502403cc390daa1ac64258839100e1ac42c94c4b86f60bd2624c5dd0b25311e35188b8988b0ebc24d4b47968e20da621c6390c66280a620c6d5187f212c3eec8390fba126a61ec4730d1130ee11386750b8d30e63c582d4986f212c3674c358af61712619c6a5127d2d760318b5c986308a45b74c2f84520be2616c57b181930ae16b878b8f162d1e5a386ce985303fc2a684c0984f185c12e4c25841e1692611c1fd04ae0a0a610c25703d1307e1668c1d80d2090260dc8410e1e00223dbc82d0f6d306611485c7182f1b9417a4c158452304e0358240982320dc41c88208e6720b43994c0f89de1814035841a981b19bc2e24bf78b061a7a56fc30b17ed211e56f8846981703e4604c2d7150f2a1c24e4c078a8a301625784b1091213da601c5290d9d300611482fa8fa71f4c2124bff89d21ada5fec32f05c92fee0998a4d07252fe630f86da97ef03d43adc1350eb620043c782d697eb138c35b4bf389c62c625f8c489099612aa5f7c53d09ba12c2152c47507f5065e17c82f7054a065a5f6c5dd0c5a28e43594beb8a421f845ed4be98d3a17325f3c35105f92b6e23986b315b620da5f2c8090b252f8e577859097c30cc416f4bdf89de18145eec06b082d2f6e290849c97b304140808a4885bb0c2c16e4bd7876616425eac34305bd2f4e23983fc97a312743f0c7e11002213c3674bcf81fe15342634bcd8da62cf659e849c9797135c58c4bc988e62f1e3668bc5953e)) (q (ReplayFast.packedGroup 6 0x1b3a6b0c7af0e5a0e3462f8132969f00dc01d823e960735746b086b71b5a366c2598b4f11521bc44b2886b1606243c655895709c60f9c6d54db38fc61e445a14db180a209026b0cd611b3536b66d68d5c8c27081c043828d0506184c1304daf836229f26d6cb4f11520c2c4878d9b1606357e1148d5e96072d3c4548d9b09662c0c6d5c2f50dca36a46af4a6394c60e3a6d4c5f50b952c0e378896512aa21ac1f583e70cd208a45818b1908120bd417c8241047e256c2718351033a0aa4102820d0376255c160838f11de310c2908da78f4e369652d86d49b3735b44ac8d9b1ab9367631685df178d366e6cd8da51b3a256a6d2cd9b169e22a435b81bb0de2259426b84cd12a2255c2398da38a422c6c6d0c7fb1b3f296c3674d9d89a61ada6cdcb4f11521ad437d895b037617d46ccc5cf0de2259443586050bfa25441f4895d0c5a36644ab8a8f091215346c087fb100a296c2c886d5075e14542544d998c5a11cc5eb8b1b0ffe202a6bcca5b0d99358e366880917ad2d3e37d8b4f1abb1bf44a54b4f8de225944ad8d6309ce255c26d895910d613bc1f386b50df225844a884730a421b3c425884d0f862cec3b78d5d09362d3c1fa8d790cbe1a9c61a895e969f11cc6cb895f0af62d3a6cbc5d907c20fea6b6c6f912c1358e35b8d630bea21ac6b68d95822a131437382f69ac7358c35b4aa78d962a9c2b44d938c5a25726c8c5fd0d6d363e63d84aa9b1b0b8c0f58af90b25362e1d785909b13148436a4aaf955e15ba6c3c3eb09ae0fa26c2c72b0e6e01da6c1c5f50d6d3606239856e9aff0adc1c94d7d89760bea552caa5093535ee5c781329af30ebc1d9895d0d0e1a04159861f18fe23ba6bbc489095135d61ef8d7380a20fea6b8c5810d3d35be29984aa9adb18141f44d6b879212b24cac47913292ed65da88029ad306d407c8cc695a72b4c16b4d678c5e1a0a545c47301de06c42918a8a9acb1aac4ac4aef8b222bbc24d4d6392b235862fa8d5f8d4e257a3edc1af093a1f6c0984d5d892e28aa65dc52308e606d465d4d5b89121a7a6acc1b1026132ee2b88cbb0d112a7e2bd85c88da31b4454f86849aaf0d6c0d6838c95bf06ec56f4d55871e354e3448d518ede1eaa59ec0ef0a5a2cf45414d4f856618cc1c78a5d0d99352e2668a8e85430a846a542d981e2009409a8755146e28fc16c8031170900960128027162935360ac83269a97079412e42c1859a0b0266cc6fb19b135261028bfc962b2c5416c4d4782d205b40c580790e721d026a2c7bb0f99336607789ff0362148c30086050bfa28444dd8cd9140d350e4208453115d041e08a8aa08207041c0818a489a830eec3da87309a7f1a742564ab195621b5269ec33d119934ee3668a9f0d0534e61a182e09a6f291442686cc9a6b1b3454f86809a671b3453682d4958b03bc2968ac5150534c619e82e09a5f346c1704d2d8a3a30fc3674d2b823612445804d2988f206e458d4a6783d6164a1afc52114cd0d761af835d0e392b16562884a9a4327146904d27837614842b8849b087a11f2692c95d16de25420c2c357071a061418e481590b2234455e463f821604ca212c63f084a2052691c895133e2af2690c88913262af268fc1b7072534764728343120d346e46f83431201346615486829a2f0da417b4d158a5618c43654d1388ba11842b44d118746126a687c57b0bd61692686c8f910ba23cc55e4d0b9392265c4468abc9a13123c34f4d07836e1c72682c0870079340e0d4838c9a030da417a4cff93b6006c0088019105520e64df883899fb06bc57f4cfb93a6006c0088019003933e60dd8afe99ef06d41c64cf5808601040994cf3867e0d1c4674cf18dea1bcc4fd4cef88ba118c3434ced868a0d1c4634ceb8aa615ba674c3ab075a1a7a673c45d08c215ba672c6f712d9110624e8441093d338e0d483570719194632886da99c306a40c8813099bf127c1dc871299bb197c2e34cdb84220b9a66cc47315152c0e2748b0287330bd41cc82e099af17ec26b86b699ab18842c94cd38a2e1272668c3c30bd6168a667cad305a920e60088838999b09ec13a8077049e1c4439b4ccb89760be24d2c96f13493326569838a930700444c14cc795460b5a662c65f0b89330e40287c0901b20342ca49a9923626a2660c1bb035e237a65fc9390036004400c8818997b28fc5cd4cbb8ffe209a5cdc0ef173532c62bd85e90b49327638f8c1f8a2e147c3e94be98af61db43b786890d0e187c32f85a30b8a0ebc5ecc3df07ed2e8e26b8b038be61ada177c0ff05dd078e0f1869e929f00444a74a7588da1a22499c0111265291e5f484c683bb092c0ee40db8202036a4c6c011131926a600d8019002220424d2c01b0032004440949a18c5e2e8a4ccc4c509861b8c4cc499d8eda1d624ccc69d0b8926562388abc93231aac48f498d8032006c3f3498987ca17144c3c69d097d253e00d8019129d260e00d80190fd920e600d883892d3145c2a9493380360064411491585661a2247ac5e90af60f5e2d485a508aa0f5a469c6730b8922be34d84aa911f0abc3118abc8e930cd43a448878e421fda30ec6730b0218721d0c2c30741220e12b8c9d003521e6363851290eb15f434f487186e62c0a42dc45908aa12ba429c3730d860c92421c05d01a5210634d84ac82c305842194839803220ba3b8c3a7095d) (ReplayFast.packedGroup 6 0x37fe3028dfd80d2090a6fdc1bd070a0c6c0ed829114910226044817a8333066409044078b8e101c2e64df381e2014c09a4c9b982e172a1ccc23b019208fa10bc04f05f212ec6f68abb047e09040068017058a085a0cecdf5033a17d435b8df3045217d46d48c5d07ce13bc55d419d9bea0e642fa86b7045231ac0068013002e0be417a819d1be636a42e38ded0af608fc1208217053a326a6fcc1b50a522aa26fbc30b071937d62fa86b71997332c6f9c229182d332e1148ccb1b5137c62bd820f04020ea42e44deb84520be402585f50d6e2aec5d0813b07ce2c1c2e4820b03fe0eb21ccc22905ea0b8c1708399040a37aa6f6c40907cd37ae3788373069d260e51b82d491b323644c14aa5954a15a26f4c9d70c86193c4994d098bee0f942e54ad18d823422313c4390032006c1d583a91002157426384bf09aa047a165c6270d99041e1658965020e1bdc4a54a4385920afc1b280ad100f044417d4303821a2b4216ec115099e2a82165ca4312b6041c4a5810512c614a416e82cb05862584477862d03ea201a16ec10512c6290c4ad8de90a52041c4a582dd12c218b436a884b15322ea4181892d0d42257c435c36917650b76083894b020a258c521895b1bd221ac16e4cb58a520c3c615c0ed185521ae294810512c6255443586cf10962a645d486a306060c3c4ac892d115204541148a2d196a0bea6f4c10512c6041c4a585dd0e022582521c1070e06252a4a8cbe515f9041e0828963020e0b76350895e820f041c4ab8951020a258c18685f701f204144b186a30d4a30244ac892d0a460f94114895b0b9213442ae8986820f2544521895f05ba041c45442dd85ba290c4af89510bee07ac0828963061a03b40d78ad307260aa408289630d4a1d6c4968051045208f216ec10512c60c346f58de91bd628ec3d4878f16ee25440828963061a21a44a98ded1be222a40d7838d072604c416e82930d4a063c05b8b5e9be304144b185d312be041e272810512c61a8c3528959020e24b26f6c10512c617744b085d312be173c4a8895510d603b445484e500d637b46f34def828e06540a14ded845209040a38143032a0b026f5c1050cce258a221c5950b26110c1dd4de9946e20d45d44de5852615c42b580bf03261c724a8c95114870414350896292a304144b189510bc2257c52180ed1bc9379e352892c948704144b1830d14862ea262fcc5f07193796454810512c61a8c3528959170224b26edc06b048537160f887149b5b07d415d4d938bce2c426b2c53d095d357633585811965349633585810b8d2e46114810512c6178c2ee8d248c9b15ec3268b90985b179c6164ba9820a1acc4b1410787ca041a05ac0b9016a15ba581c06908290416581892d1b8a04141828d5c908f211c36a41ab87662ea2082cd5d1b5a254c4a688690de22594581892d1b26041405b8dc503760aa40288d6503560d641ad877f0e82214442787390f221da43ff82d7121e1be44b082b311de08145ea8243119a1814294895102da014c513807883571bc44b28dc50376159c581892d071a1aac3d389591bba06ac4ab4d998efe0e326b2c105004637140dd8d93016e2c0c49689531b32214442787af0ffe355c1c6835914fe376c581892d0de2259428a852112ae35946f1c489099a12aa6ccc6f112ca2c0c4968d9912ae1aac4ac8de1891213346c7477f86b20d6c390872b0efe1b3c28c85251abe1f4c15d8ddf8c561b326ccc6f11b8625926c9c6f112ca36643d38a5b0df6256c6c98dc312ad37361f98a7e9b272c0c4968d93099a35926c9c6fb12b61adc37889650b9e18046c9860512c22f1c23989509b3337146d684d383760e4a082c6fb0dfa252c0828dc5160624b44ad81bb07261ea43ab84d30de2259437e894b12b637140dd8105195a255c2668d990de225946e281050dfa252c4ad8cad12ae35b626686b6995b06ec1c987a71457296c6e144d3995a04ca082cdad020a3714269890f0de232ac4b244d39b9a25640828bcb09a6256c5158a5912b928ae378896512a228ac6b644d397962544378896509a61adc6c885cf1b26358c4ae4ddd947e2f6a082c957020a36b26ebc0e50e2504166ae85671b8a06ec5f98951020a25640d5c4cd1bad04166e286f112ca06ec0828b03125a21a44a68953021204cc3aa875714b61ff437c8961056e3604366854f035537663c881f105a9223e15b81ab8c62223a082c6fb12b637646e6895909ae25442668957160624b46e28105035604cc3ab87fd0de225942908ddb8ae211cc6b64dd99b8a1bec4ad81ab1b9a25646ebc95b0d6e36662fa86011b3225826eac5190a4a1f126e9c1eb0b5126661f289989ba306ec6e7c5210ad5373658186ab1259372e40285909b93039c07987129987164466183f69b8f2e542c94d938de2259430085fd1b2625826e2c8a9160624b435586a912b2257c26d8d829b8714843674dc18a321b3a6dfc6cf0d9a111c28c87cc9b7b28fc24d4dbb87160e4c6ab8359037a2af26dcc5510a9e2af2546c52917890b7618580ed035e2a3416e4db78a2a12aa6dac7410e26039416b4d0f8eda365a5e2cbc50da92f8e31986d494570ecc2ef83ed0c5a162424b852117c628aa58ac57b1a1e168c0f583af16292c0e5818dad8df6256a6cdc6230d99357e44786cc9607366c6af8b029b5703d45ed4aa99552))) (q (q (ReplayFast.packedGroup 6 0x2cec13d8275093a126c0158445048a03e41de88a10f66306c12581050d860dcc0ac832a98ff22d442b8605047637fc1108225015a2094575c11716111e560318217841e090a095c06f01661bf44558a15114e2fcc45b86f1118a229437c88c1117a18b472388bf0256386a037cbf3116e1bc446285210df21b3c428884b0ef62cec05986fd1156285445386f1118a23044528bf3116e1e2c302849d093603e416983af114201bc45e8e1d117e08a445a885705ea316c64d82170d6d01be30288c1118a0c4c45a88570f2a08241078201045e228c412827b00de0be417a80dd06e62bb41a581788f2b335c45c86050b5215ec18ac6a7117d0c4e30f86330c5a228c63f88bc825714841698e3881672f2c09588b901661e2c5f988b70df61bc445d88c506261aac453431385a21abc17483150f2a2bac18982e095d714840ce88bf05c607ac1068e4d11790c4e29088ad10aa0d0c19888a3020a18cc36982e310a2212c0f581ff04161dec59d8afb104a09d424d802b01aa092c389412b81660b443c586050d5e04ac71a82e90d6e0c4c5f984e90f2a1bf44b3886d1ca225c44ba852105c22fac0778dc905c6233c0f5820d040a0cc44bb88f1020a18b412586d315d609d271ac12b17960b7e37e829d9c6a25ca095c0b317960c14095829d17e62c6449d84e913be06ec5f982df1c131a9c4f1485f8cbe1a1216fcbf30452067417a8d3906a223f43788d4f13d10a765f989dc825702cc5e5812b1c122c6427489eb03760b8437889f5053a08a40ce82f506860d446a788fe853b2f2c58c84e913d61bc44fa852113de0b8c0f5820d1c9a27b2095c30501661e2c378812b10be252473682df03761bc433c82e303d607fc105820d1056281c1708e710662041473a8d1102ce098c4d389d913b6227c0dd860506fe08a47238c1705f20bd42e5829d15da0b3c07f80dd06a20f7c05780c502f60e3c28a87a50f4e127424d87e50eee03cc1db84b70a9e333273ac7e30fbe1ebc522838f1c360d44739cbb3141939c6474819d173628343ef8a451c3539b6378885f016639b43178e6f94b2281a736c6f110be0c144a482df9216081416f8343033a34463538a0c90bf04ac18280b30f16344442f862d1bd6399e52c890290bf1e2c095852103761b54428884b109e1ebc59d87ff071e126c58d8351075e11b442f8deb840a0b8a42fc78b01660c14302812b1a222f2c476885f05c60bd4114823107d61052688c521037618cc5e686d51096213c59d8ac70ffe34445ed849b1a52339c58d8dd101e610f42a78deb020a0b8c0f5820d1cce39a619882e09ccf232c0ce88e31c3623826f5c5210c661b54428877b172a3332095c6f10df60c141bf80b30cf22f2c3c582e1127e222c4e389ff1cd2098c3198bcd11be399c736885113f21ebc1148e471bd60be417a829d15da0b3c06e8351018a0e3c0bd812b0a2a2f425e6c0ef179939b6733884b158e39ae17181eb041a386c4fb4e69967a346a733c6cf0d9a14b43198d2e997b32f43d34e658d7a0ccc1934e63919639861a382e09cbf082c17340b3816636aa719c84b158e165a059ce330f16396437c88c1112a274437d8bf313f627940dd852105c607ac10682051406241c31c86d510a2212c42787af0ef62cec3ff838f04f609d45ed8b9b0936373c2b88297016603cc1db85511b09397602882429c672f2c72e4e09860a2f2c49e478b9c662f2c3c58e091cbb1be44f84e5b8df2280a704c2a90df21a9c7044d278e561f5c6934e598df2395e3788a109c13391c504478b8f1638cc5e58e09040a0aa472386fd1c821a9c72ac973056623fa729ce4f05663946378897e9c9f1bc44854e4b92e20acc47e4e4192f20acc4824e1992ee0acc481478b97e6386470481eb1c820c2c72586fd12e203d437d89750a421e2a726c62d15f23872725c30b0de2392637e897e9c8f181435b82290482102464d4e45848201a41b282f49b571bf4385c6f912f51c1e383870b12f51f8629087e11b55390672086f9124d39067208e438de224aa720cbf3123a07ac37d86fd124224442908387056623ac10489230c5a1b54425884f158e1ffc58d867f0b2538fe5e5891e9c7b0f9420b4e339c3238cc71dc6fd1c0d38e6365884b16762f6a71bc84b15f938ce30286b71c12386426b8e33040a1bf437c8e051c6b1aac4974e05860a3812719c93d060a1bf44b94e2b9c562e6a718c713049a18325e6c52d17991e2e3c582da9c5f012402682409c5b0c2c4b84e2b9676212c6e14e2993ea389e35589489c33386437888c49c4b18b445e4e199c32388637c88c09c3322d442b8e090552181471088bf0dfa22ac70c88a7045209040348c5b05e9388e2908af89c43382471086fd115538860f582b31146082445e8e1f8c5a34dc70ec62d1c3717442c94e19942a0acc10288a29c2f28544534e098dfa382430282a9179622e411d88ab0d4e22fc11488a705c6285270ac30b124d384e185897e9c2325cc185891e9c131814154824300c608ec6ff86fd05c63824705c91b061625ba704ce07044a013470480ac9c0f381c705892e9c0f0c2c7034e0984423824584811710253826026830b1c0e08841128c5b102238240564e0f94b62bf2706c5210935382e48883011155382608b82f69c0f28544864e0591da0acc4a24e0394b62a0a700c6051bb5) (ReplayFast.packedGroup 6 0x329a5ffcc7f05920afc7444b398586275c44d8b871672208c0318c9296732dfc5ff8b3896bb17fc5ae4c7f845217dc63f4a9f8bda2a7a746c62d1a692f260d8852917913a2e13082869577332c55d43e7809e0f9a744c365192e02b2743c39900da08fa1b7c22506de0bd2742c03704853a0e0fa862f1c35196e02e82428603196c180830f128d196e494830912190a06140860f0cb538760f58e1c9cff14843678e7b90962cec5144bc3802e2f0a73bc5d51b1939c6248811b098d39161d98c3f15f911d623a81bd0ae138fe1658dbe9c2f082c1714e0b9c1622d2703ce071c2e22aa71dca090d522512712ca091c471a9c4f84e099c12277270ace5305c5384635389c29bff237435388e29aab24ec35489e294a7294c4da4cdd927e1aa44fc4c378d4e25e250ac1bb08e63552393c62f03ea1c9c70d412b941a1aa44a440b38de21bf437c86fb0166231445588c1117604ac50a8a5911792f266d08570942b01bc45884730c5a0e1c45082e1068639c44514847891a0b8c370c1ff04160eaa1c3c529036a211a095c06f016622c437d88bb0df2230423986fd11561bc4462812b116e0e1c2e785fd1c4a2f221c3c6fb016622ec37888c5025622dc290806f11621bf44558a15114e1be446084730dc208a461b83130daa213c66e87ff070e2c6a66ec6d5109a1dbc5e285df117a15ec66e8684986f08a45a783db10af15ec60c46e18df602cc45d86f1118a04ac45b852100de22c437e88ab142a229c37c88c108e6215c45f83e90bb22f2430f86330c5a228c45e82091b22169427986990d3a15f43708e470cee367c3fd85690a9a1bbc17884c6979314845e286d5070e213c3ff8b1a825702cc37e88ab142a229c037812a8dc317f437c88c10dfa22ac37888c5116a215c17a86e118b61a7c1cc859d04120c4c45182b3178d0c5618a88b882571be446086f1118a215c09586b7099a22e41f38e3f06292ace5ab83d31c7615f43cac5430a6a0042095c5cf0d6a17f42fa88bd117e18b470984890d4e22e2059c6fb0df21bf4378806f1792173c35a85fd0bea2acc0598e4502561e5461b8e151c4618b46ff8e1309121a9c7084e59879e00f2709c4ad09560ebc28a8af995f21642702c48d1b4712b4255845307b130de709892a95672f240378ab3186d332e025804d05f12ace6658ab305c5361e2398e7c95670b442fa85fd0df61bf437881eb0466081417a83511565332e2fa85fd0b9e1bec37c8e5913f6280c171823303fe082c10282f9003a241c08d86391996363429089e4986f2f242fa86fb0df21bf43788c371b560c144a24c379cee39ec1714bc98df61be437e86f100de368c61b8bc91cee0b8c0378d8703d608341028e7f060a381449f89411d0311cc6ce4e7f92ee18b42ef8be597ca1b3273ec1b10a52211a73dc205041a07ac0378d871cf625e472989769cf70c14702893f1282250c239862d0bbe2b8470e4e7792920c144bf4e5383d6387a6c3c96b060a24d25e4c6b705a21bec37e86f105c607ac0ff820b041a08145e482f905ea012c1a88e7702360f9c71f8ab39566394c4bf89bb13fe28345038e4f03760e3c23985d90c5e354a5e4c205041a082c0ff86fb0dfa1bc402682291b0e39dc5e484f30236124417b86e7098d2f263788229099a2f246884e198d4e27d25e4c229040a08340f582d10df61bf4559cbc91566387c4da4bc9979227dc4818a011c3211cc3198e798bb22f1a5e4c62d1c3e177c4fc8e41179139de40987d5105a20ac3f487e71ceb11cc738c2b31b3939b63fa86a71001393611d8399059d391e112837905e930de6d186f900de36ac1828945186e29645014c378df2225c35b8c3713ca13341f389f11c7e1a9c5044ccb8df226dc50485d51cb2162444b8abb05ea003424686e105c61a7c1028a51120e10b431c83d9166e363261bc6f9136e1bec4fd8e59092e13cc61b8ccb141130de2908c370baa0ecc5638b950b29385670a8daa9c4718b42e88e2317ad39164b5830b122d368e37e8e0700de368c4378e4707ce39147084d9780a2365a723c6fd12221adc37d80b3099a37fc37e87e11ca1368e35b86fd0df602cc37c86f100de0c2c0dd89171256249c2398e47099a368c6ff4e478dfa01bc18588631c0e0f9c48f8e458d4e1e5471fc229193538ee5ab869d095d1e2e24684ae81672484185897480df1bc4037878b061602cc71cc6fb0dfa25d2059c06f0f160c2c5f980b30dfa37fc3f0897e8f1702cc49586fb12421be40598e3f0166249c5f9891d0a42246443089130dfa24443c586ce967f0b143a4478b8f16148403781bb167e2114428884b109e1ebc59d87ff17b637446948b1b01ce03cc23886051c72153403781bb096602cc3c58e3b0dde197c72282f505ee08a411281990cee185c1954e458aa204141c783551b721c74311871504a2183271dc69918321a9c3ca4b3f86a22cfa71cc06f016638ea71ac61f0b4538be31986cc9c5b0ebc23680510829066606e81989bff38b448e4d119a2227d263fce2f1c892ffe03483648f2b249418589788257248c185897680df18140378bff117501be5f988b70de22314290806f158e30da037c0b30dfa22ac50a88a717e622dc37888c50a42229437c88c1115a21543c5860507da01bc09585890f2a31fc0f582090402228c412863301aa1b54428884b0ef6)) (q (ReplayFast.packedGroup 6 0x255611485f709a234ac1f285590b9216042c1893312aa208a614c13118523602635c0ed1646239a593c533164315044994af19b66324a551c5df1d19291e2bd8c7f15e23a1a4edc8831935275e1598aa31685032e06580d10481274e5fc8590939f17d46b649cb97e626d24e3cd911401270e6ae85ef07ca2a3c6308505126526fe2658a20930b07ac30f8cb090f3123c43c474f81b205443a7810a92df0ebc71a4955878a11fc208493987960e9a48dcccf072523ee47e865113c123664f388e70a8a284a45ac9e911d2150c29a8cfe90ff1514299854111b1119e4fa8de313d10df61d78dd2850b282c3008a08805b00b423389d6805b00b44ed828506fa173c45a86f71dbe1bd44b78351138e0c440dd8a4f0d6521ee2fa8aaa88d72b9434044699da60e42233c02d0de2276a22fc02714fd116e1838353071510c60dd8bbc885f0f8474b442783e236d2050c1bd1afd00b605089d7005a25bc234846b1d8e1a8435289cf12722c9c770437d9d8e1a8435186a5139e270c49c8115148d02ae52d8d8e8153136c6c840a1805a1bf44b7402d805a116c21380a9014202ac1bf837d08d211ac377802d13a6028449c86a513ae119c235869905c607ac70f89cf0bea1712213c02d08b6274c31686cd10a21ebc01680a1127210bc218842705c2352419888fb11b20acc75f8d4f071606d418389c70df6275a050c02d0142116e52c89ca8143274c31686cd10962b1c016845b0142273a22dc9d31c2a00b2050c22918d6173c6e3402d93a6246c4df89cf10fe272c016893908be275c1868bec805b246c4e980a112aa21fc4e5862d0d9a21443c887af108a1e5c4c2887b08b60bfc1a98b6905ae299c0c2831d056e0abc01681f101ae292243fc9bf139e3b142f6887e937f246c7058b2108ce11a435486a71272270c6a58edb137e3b7445a4e0b92360dfc18682ff1c16275c49c8edb1c211e5628c888e8143028448d445f845217d463540a188ce11a423587c912720bfc76a80a108be0e3435286ab13ae270c37d8491138e131c0dd810f1169117e75f89388143274c23584690f9224e476a8ee5056623ec17f86c908d611a43e4893913a619e42178431084e1a943548ebf13ae273c1c686fb1d8a1e544e3865708be06d410388d9066a028276ac93913a61e9c52d86a50d521b344eb89cf0c5a3b52772c2ff1d7e0e2a771c0870301094e129831e9dc30da43774a4788ce11a42358a469dbf11a423586b90ddd3b7637886fb13b632ac4e34edb88ce11a426d8c90955b2aac1718aad0406085476cc48d07553b5e1d9862d18813b5676289ca9da735443434ec58bd23b1275fc469084e11ac75f4ed1821a0be243fc9d7050b1a847638c6b139d095628a86da814321fc21780a9014210c4213838b071a0aa40da8285051a236404382549d9f0ccc17045a1895e12ac2d0803b081a0f62766c521168d3b2e0f582e69d43081c7504b2788ce11ac34c85cc93a7274c59386f913ad2c9e4e98b271d8f1a843528ec69d930ac455e4ec7939e08a449c4ec588ce11ac61a4d7b80a235ea761c31107153afe1a88353129e1bba593cb270d42273a611c7c505560ac43a04bf58d3a131a593c5f118d52c8635089d6953b15fc54e4ae18bbe11cc5704a9d84022a72533c2ff05a9220e6b68bf507cd1166625836f01590ca6239868086471484558428b93c203d445e425793ca249c4608cab13f505fe1948335002a095c441832318462bb40fe8a670516055c0bf4323866a095c4418b2106450ca619a8b2704ae220c00d8b21065108ae11582f482ff11640bf4883964e0cd40458ebf11051e5611187949643055c533c0151642308a144c2890506187c5334ec1940a283c3168a128af314f42bc4ebf802a02041ba4ebd8c5a166275dc3c10a8612a2582c0ed035e2c1275cc4db09de0f9a75bc6fb11113ad637d89749d671bec49f4eb18df622ea757c9fd1d5b1bfc5074eab8a66150465f4ea9891a3a742574b27866a05743638b269d4f138c5104ea581ce1272392c7250d653a8e38a8dbe9c6f28ec71b4ea1810e0a3274fc20b10310ca636283289d3b150c29a8cbe9be31b1c0ae8326906f124441b4de58e8a1d4c08546378c6e149436a4db98a322af2610c7350f7d1e562c181fd1841067e25587951b45047e2448a8f033e368c006811e90f3057443c4d5f8d3a168a3edc0ef0fb5036e07380da929f1b0c35f86c1129d348e15b8d5e962b17ac58a499599ce3792326c45d1329184e2308db88207010c081402581f600922f3c5e70c99003e007861296bb2744691481591ae20520cbcccb032d2bc65ae8af098ff17b46f84bc3802a2f0a346c2c518fd0a0634682809bdb17545eb4d93824a02ca5d6c57b175933462bd8cd09abb17bc6ae46498c92364a30ec6bf0c39234e2c088d2931b23ec4c6494f92aa253a499c9d71265258e0278dec8cd3013c33443eb809e0faa1f4c04f07d1041608289628fb714b43ed4a8781f2148c54382da933b267409941239bde048a74dc1bb05662ac22bbc06b028e10642bb81429ab304246ac4e998a521b5274bc4730bb20fda74ac5310a72006a749c3b503f216526d2c6331b493a461a882f69d1f279c24489f2817b17542c940bb817a02ec3424ca784522a7a164c9d7113617fc74482c91bf9324e07a8b9886c70d8c17a4c7f840e) (ReplayFast.packedGroup 6 0x63c099468780da16541858d910bfa357c266888305ae0b5477280ed03d63bac70a8ab7196215ec4698a9f1566216c2e285a9009a088c1d380190dc61b742538f0280db165436486fd00da36ac75a8edd0dfa2fcc4ed83e912d630dc23984cd0912352c6c8854d12ee03063168db7154d01b637d86f9024a02cc2ca86af05a2271c12b806d15862d0c3c78a3b14d6212c366861f0c6618b448089f7041217f4373406d824a02cc37c85950df60b444e38257037632ac4de898b1102215c4f18e09179626b4239806d1e1e2782036c9c7024a02cc2ca8cab0df21bec168825710ae38245e589ad13c61bf42fe8c6f0c3e18cc54e88fd0412273c2d285ad01da15f41d788db1c8e1a1c1548243006e01b40608e8a8d0f176423984d30f521eac3e1876f07ee16cc3434c6f8bb211cc3668b631a6a212c1548e4b0b661f0c1048e5d07f5215e0dd8125016617d4114885713c218b43668b6310a20aa46d88d60938f165437d86f917e6276c4e389fb0376378a4e3c9db17e6165437d89c713623bbc4fc84cd091217646c889cb13ed271e63785fd0d6a173c0dd8bf3024a276c1f485950166271c6468ea708e61a9c0dd8eed110a27044c78f0f8c5a387c6ce86cd03f207c415b82af10a2213c3d787910ffe37dc77bcdb51c93064c6c04c8d94ae26cc24489cb8c5a384a4e3c9cb138e11cc31686cd1096213c56387ff0b2215c41d78ef698df06ec09289db17e616540598d6d14ae11cc6378eed0bbe18b46ce86cd1a6a0adc15788511096213c23187af0f221cb456387ff1bee0b5467a8df30b2236040f883a3032636d2637cd6d03761bf409280b31c921a9c63781eb0412395448d4c6f9c921a9c09289db17e635b452b8bc30d6e06ec2ca80b3156e273c0768dff1566200464684d31bee31bc15483510eaa090c17b8a5b00da031c06081990d9e14540bd4e49824a276c5f98d6d14ae16540598891133627bc54882d503d635b409289db13de266c4488bf314ae2f0c35b81bb0b2a02cc55b89cf01da238c55987f5191a134c0508c6f055e1d543ab8a5b0ffa1b346cd8d810c62184a646c7a70f5a296c3ff86cd0d9e360430f85150a9a16942d686990afa0f34781801898df06ec2698df705520d446bd8242952311cc0dd878f14761ffc3d4884b0ae2360426980a11b3614941578612939f06ec16b875b147601443d482430552134a373cc6f1709165678685951e0e049405986f90de21bf472b889d12fe27643738a0d0d4e27d45e589bb037603d456f82d7181201543c78a3b0a2e2ddc3ff87a91ba6360426981910aa60abc44346e78b2a3c1c37e86f112fe049405986f91cae3c340dd89d71c9e276407a85f515221f8c5c283af18da281c6498efe8b2b16543788e29139e04aa2cac6f11c921bc437c89db141a1a9c4fa84cd09122fcc1f48d4b0dce2dfc550811b105612ac00f8d91140e03fc2a689bb1cae1764786847313b2269c44e84970d5e0c2c0dd8d8110061fec3d787910e5a201409881331d0603b402a8e4f095a23a445a83af191a165408281f119c62abc26982931b69276e2fa822913b53b6e0f58eda9d4f352c244854d01561fec6c04de387d238946a58ea71bc53c363788f0b8df627fa784c199064d3c1e37889e89e0b2a242d14f0382b6144a176c1bb09a60284673838d055e0bb40c786ad0e39135e26b84e90cad3c0615984d29dff2d0c51d87a90f1e2ddc07a81bb15be2e7c16c838d01420e4c77ec18f052629fa77dca010d52250277ccee51dd530de61b89729def14542584e8b8e923a2a52bca57136926160dd8b63130a246a77ac9350d5626ba779c9411de31aac4f64eef93f21a9c4f54eed93da1a9c5004aaf83762abc1c64ee58d523b92775c9430d5627ba774c9450d5627c2773c8ff0d4e2412772c6a71279366626684df0caf27ac355893e823f122408f84c2879f1ebc6ab428d83761ea442580a11b32134a141c88d14760b540f582d701ca03b407881bb126e24c443288cb128218b453b81f116c61b34476871305520adc157884510a21d043cb87af030a0e3408283510d8605fc19a8d4d1032021c141828d04b6195c74e83ce911b1ea442584d30d9a1b3c31686310a3225044e4888d132e355c6914d5f83761e3c51d8b770ffe1ea442580a109a60e3436686cf1b360abc30f86310a2a14646af8ee519ea339c6c081930e422af43fb89310d56154a772c935135621dc4c0877e9dc311cc3c78a3b0ffe1ea46ab80a107260abc39087f71b023b7e2b884fd0aa53b7675a897f0fc225c276dc61f0b493a9e28a854d1551357e1e38d5f1d4d3b560dd878f14762ddc3d4884b09a60e34176877f00aa04ca769c2ed0719116624489be805b00b422c417f805a05fa0cfc02d033d2ffe0168bfe95d300b45744e95805a3a52521c02d1485189e01686269d1300b47444ab3805a2aca160c02d058100460168010803300b400c401b805a006a1b2c02d06c92bb60168aec98b700b462d4375805a0dd21b5c02d06d52c5e0168b16991f00b46474197805a065a1b8c02d06e102b601680ac945f00b45174ec791da1aac47f4ec5855e0e2a75fc5211dad38f603183c51c7938d649786a912f1385646586ab11b9384635589f4879f0f3c2584b6b98fe2daa705c2cb03e207ea6e9c0f506162e7a6bfc0ed156a239a667c5ed148d)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c3dc88750afe301441185430a6a00623b5c06d141e122436482d71476212c3668ec118de26e41f4874a8d5b01b44be89fd03f2040c0dd8899134627542f285f10cde1ab44a3876b05ae0b5407880e503d6270c5028a7703e2242438a82c71c7e090c42880510f5e1cb47698132938717c42bd8bad0b5219043e3cad11bc51ef62658cb313860db23b5c9471132268c4ea8a3b1daa212c4dc86cf099632cc28a836c8d5b16bc25981bb00da22644d189d505d208a4356876b0b8e15ec1418a0501e2039471f871f1bb221422f2c06d03f21b24386446b82360bf2221c48909960f942fb84bf11a6158449983c106cf31842584103837601b444c89a313aa125c4f986a70d56282c4a38229020619e42f8866f0b96171c1f3857b07da281414180f101ca0d9c16a8a7703d62424163823d0812100c69f43678f1a28ec522884b1c7e1edc3e387150bca07c4221428385ae1e3c51d8b770f52317c098410380da27cc3538a0b0d56251c11481bb1132268c4ea8a0f020626e41f3847305062a4454f80f101ca0b5450281f11b3a1d7438a82af056e213c38e87ff0aa23602081c06d141e1a9c50586ab128e08a436481bb1346275463785f7140a3b043ae8b6310a20aa415782b70f221cb416b82d501e207ac0f8823d02062a020fcc06d12fa284c0fc82ed00da125c5098a0b0d4e27cc74786a9128e1ae44fe81bb024a0d9c4dc83e908e617643a580ed11ce236460383af0f72281478789091e260d242d986db0c3e11ac2c847b991360f4c1e6869f10ea15fc49983a70ac239c23a5c2d70f1e2ddc3ff81310c9b2f3c6c04367892e01b43538e8f13e61aa450981bb099631ac16b878f14761ca43ff87a9072602841c682af0956284c44c89a313aa125c28a88d90a8214cc0b48933031618245af8721029e1fdc2a9864d0ad907e60368a1303f20bb63798a0e83f316bc0368a1313fa25f40dd8899134627541b384b30e96251c59089b90f7a28141768ee1008e299c16b87b903e207e46eb47bd80da284c24486b91e211d2e24484b30b5e01b450986b905d21d2c3de804716423c4450282ed80da26e42ef89fd08e6284c35c81bb11323c3c4848f1305ae1e3c51d8b770ffe1ea417681309e2701b44dc8a13092e049407688e711b20d2460386db075e187c6614f118af61a7a590c48909960f942fb8a7b897e234c2b08b2109550d9e03689fd12fa284c0dd8497024a27cc355894704520d9c4dc83e709ee0a0c54f80ed140a239c46c8f0f06da24242e683490dca3c421b3c06d12fa284c35c89f30d56251c11489fd0376226c2fb8a97140a3c3c484836706a2316c6fb8069058a1e9c11e8a3714f50d9e092806d12fa284c4f986ab128e27f424b836701da239c46c83491e230bf40cc81949e1f07d4159891a832b05f40c081950186075a775c339064d0d9e0dd82d70f1e2ddc1b38130952f08a42bd8b59152e31fa772c5e30f9d295652a82d4971703d407f811b1ba633a43aa8063146e2e2c11e4edd8bee08f275dc48909963aea75acc7f09221a7a753cc050f760ebc745c04707ed3a1629c84c91d2a004400c83a9151d397600c801c9aef13246f18d769c6b15ec6ad4e158022006400d880099a30064008801b10592cde70a8a0c937f17ac4df84cb07ca31842a544518d6620d452d869b166e1b3a01acb6f009a0f942f5857b091e12441d588390796334422885a9006a105270ac9f9196a238a6f1c3d3079a10e46e2c01900360e9a654cca9142536ce2a189329b631bd437f8a109b33279c50583e90d4e27cc747855d099212fa6b0c9e713e63a3c2648d7e9abf277446d83e50a8e14dc46988389a67296c4c18dc51c7d3276361869e991b12bc1e983cd10ea332c34f89330afe0eb42b08f0298df125c1e38c3714161a9c4f98e8f099612b261bc5eb0af62d6459981eb0c3e34ca5fcc34917f12bc6265848913b70f1c25649cf891624ca4e3c04b009e130a4c2c6211939223650389e915e226ea343c9dd0d5624ea2cac97f195625c226bc9df1b66277c64989f6851b0c2c4d689ab1dfe26da141c2d70f1e2ddc3ff8131096a3602036c06d05060a3416fc6fd1c690a3603682830bea0a342ca86c90dfa3b72146cd6d05bd0a0e03682831d661aa4343828d0df22822146c6870b2a0c2c357828300da0a345618b431476212c366861f0f1e29ac2fa86b709ae2e141d78b111cb6324c42bc6f9136d1a1e2ca830b0d5e0a0c036828d15862d0c51d884b0d9a187c3c78a6b1d661aa4319862d079e17f45c283af162216b41048904879f1bec4fb428d9d661aa46cc86fb0d6e17d44fc42838b2a0c2c036812505a2159c0dd8cab050626f44c5888112761be4355825713ba0a345e58757147626b46f982d705aa11cc072868713c218b40f88d9d0d9a1c5415b82af10a20f3c38e46878b2a0c2c655806d050624ec4c589bd110204942b382d10df2095c1468a3b05aa07ac35589dd179635542fa857b130a23d42d482a91d090a0e03686af0df20a0c77489451ada1aa42fa8284850701b437c8bf30b2a0c2c36486af024a1a1c42b86b50bea0a0c1f486a9023e3baa42bc595061601b4343888d14760b540f582d701e22b1c3ab8bf3037635b477a8ef319ea11cc31685df03e2367436685911a6a0aa415b82af10a20e8c23182431b6a1ebc0288df70dcf) (ReplayFast.packedGroup 6 0x12bc2238de2800b06ec13486a30d4227bc4e6899b11221a945788a01000a03c4072812d14762a6416a86b303e2163400487190e2a1b345b187830fe6214442787af0ffe0e3414989951b5a146404780bf19d509a635186a113de27344cd889117da280457889b518ca1e12085c1f902061a943518775021617c43378269127e21944988937196a232c21289350f4203c4072858f09fe25022c7c5e10d6634cc41a44ff8cde17c4244857b185a2acc2e382231032111c74e8ea90956378c25c86c11e05111e35f8874884b132c6ae8cb31d3a0db2134c10b0cde17c433c877503f2040c11486e90b8e34942e5857b07be09a44d889f70bc21acc3c4883f106a20f4480879114b61df416382d50d9a07ac2c7823d00a20fe2134c489037632d413484250d6620fc41a87af01560e3425d8be6884b32d40dd84890bc223540cf84bb05fa0d446fb87a714b6260c2c686cc84d312244e4899711c2067c25d864f05fa25741a88df70f4a1e9c3cb8a3714b60c7418d82d50d9a1b3c27f82690c16111c212410b83f2040c352810b127e21944988937128a06ec5f68941186e24d42f187858d662b6c57f883f106a20f429285190f5e296c3ff8d231c920e32085c1030eea1ba4114848903f2042c4fd89b117da178c4fb86b30bda15ec54f8f11106a171c3758d7d0155042e374848903761e1431f87cf0d662bfc07880e5107e20d441e87af0f221cb452d87ff071a0b5467a86cd0d9e339c13685150a3212bc1d7810b1406267c7054785845212242f6857b153e3c442e386bf0d821bac6f182fd09762102374c2290912132c69583e50bee34244e384bf0b92234c2b086e90b0633a471e80108eeb07e408186a318ae27ac1148cb511ba1d4c4f68bed13e217c43378d250b96171c1f3869d080214d42a18e14880312ac20084ae8ea730dc1f38a9e83f307e44bf87530de625ea3a9c1f902061a844bc86a312e612244bf86b91e2225dc4ba886d12ce17743e786b301e203b4072883f107a233c3c8877d0a8a2c8c16a84af099607c41d7896b0e3e11cc3df8e8a83f3040c35081f90ea61bcc50647538d4a1d4c3adc6f312911d4e3a584890be219bc1148d251a12171c2e586990af61bcc4ff8a07137606ec2f086b3050620fc07687af05760e34255835109721bba3a5c6a30d5b1bcc4fa41f982061a84036812503f212243568a0d13f2282435c81bb0eb60fa44da8c650e961acc56d8aff01e203b4072883f0a2a390447187af0ea630123adc6a109962bc450f87cf01da2c8c47146ad89121a9403681250d5a24fc4ff89fb04521ae43ad89b10bc61acc3e7883f106a03b43c8880511be0b542a28c07075e3c444fb81f50b222fe4480475b8912132c1f285f7097e1724469856106da1d462a08cd08d5b1a94036812503761ab44a489450d721d4449a85e315b61acc3e78aff177a145441f80f101da03944768c050f5e232c3a9c3490ca20ebc085838c8ea3122426583e50bee12ac4698eaa8d5b06ec35687510c7e1f3c57f86b301e203b4072883f107a1ebc3c8872d0ffe0e3416a8cf50ea60a4c0dd8ce7134e284450389bb056e07c477b47538c7e1acc41e87ff03761d4c28a85450ae2239423988d48ea71ae431f86b3106a20140368125180a0ebc0858a0311ca07d42c88bf9120d042e14981bb0d6620f43ff8ce7107e1cb467a8835100a1a9435182b70eb6064c3a287f30ea6154c08584fd02662eac53f475b9b0215bc4d9867d0b2118fe31f8a030bc226da3a8c22909960f942fb85c911a60db414180ed05751ab6114806d024a17b42bd8b6f0b8e19cc1418ad101da378c15d8c048c9f0dcc17e463f8bc617744d942bb892e21fc45a41f982061a8c350806d024a315c4f589ef13ea27c411481bb0d7207e41f389af153e178c56d89ed0d661f3c57f8515106a03b472a8c05100a23741a483af13a507e60dd86a30d4227bc2fb81f901da23742a282bb13da177478786b311fe20d41a488050db6187c32a86470b2238542f2c3af16b50aee2bd83c716662d6c321864f1c2907e60dd86a30d4227bc62b82290f9e2b4c3ad85dd1e02134c02889ed11fe0aa456a410380da27544d1889912fa27f40dd81f9020612cc3568a0b0d52251c2f286790eea26e41f487a101e203b407288e70c7e0b540f58751140a29dc0f880090e321c543c187531c7e21443d7872d09a60e3414982ba8ea304942fc8b208c7f01b44ea89a3113227f408184b313721e84072894703761e3c51d8b770f52212c269838d0d9a1b3c14984470a2a146462f8a051c7e0b2c31c87510fa61e1415dc2bb011e015431f47a183760b5c3ad87870f1e28ec02a879716ee1ea4425813109a60e3436686cf1806063c14984470a322d7c55e874f0c160c7a3bac67900da040c25981bb1132268c4ea8c6f140a001407880ed01ca239c0968a3b05aa29dc0f880090e2a1e0c71f8851109e1ebc3ff84d3071a0d4414982bb017e132c2448ebb0956145429a856d12661534129c6bf0cda1bba096c4cb0912212c6c7400583760b5c3c3878f14761e5c5bb87a91096134c1c686cd0d9e300c71f82cb0526111c31c85190ea21f4c3ba87850f420aec04780b706c204b4085874f000a094a62fc489024a30141e687b90d7e1b044994bcf9b422eaa590cab313861a6435f8a918d82378c2d449c38912)) (q (ReplayFast.packedGroup 6 0x1e4456382d70b2203b41d78d6511cd101e114800500da17dc20382d71476212c26b86990dba171a26bcead152e109e3ae8a04880f17dc11484dd01da35fc473869d09162fbc2e383c10ce624ca194c2290bda15ec75a85a885f718fc35942d989a217dc1f289870b910a3637a8004850701b44dc83e7192609a654f8a0481e319cc2c08406801f173c2ef85cb0cde283a004c6730b021732002c00500121a8400780f113c627e407a8c090a421bdc50640f1801e002435286a3000a049407889eb127e08a41b482fb170e012c5ff89b1199e135a078c00f00121a9400280f1127603d4604852104d103c6435800f80121a9435186a1000a003c4fc89eb127e277c11480f501e217c43378d090b8e26c42bd84d681e327ec3e785dd0bc627dc5b789b0801f00243508005001e278c1468978801f0b6400486a50d460014114800f0b2a06ec14689e913ba26f44c58881065226b43d080f101ca163c4f085ed0af62a7c2e383df0cde27943a7828308e623f43598aff041220f4154877d1ae608f2194cb6f1a1227843378bed13c9003e16c822900121a8c007842716860a343c7878d12e629ac3b7832912d617dc1f28d090e321724376804b17e90ca65c283af192625dc2f6857b0c922c442e3897b0c3e197c2f183288e330b640078c5b0012109c5a1878f14d62e141d786a3051a25cc35c82290bee0f945b78d0900d2172420a866f0dda1a742c180d10e32131a213c2d9001e0d441148009000a25c40dd838d0f522a6435986f305050b6600486a5000a24bc146893a801f1bcc00486a30452003c07a828d12e625ec3e785dd0bc632644bb428d96861e3c5358b8514761ea43ff8b7701ea06ec56f8dd30f9e0e4c16c8ce7071a0fd405b8efc801f08a43798009000a25c44f281bb0e3e255c3a788fd05061f3c3598aff01da20fc15488db0f220d2416a8427001e07ac14680491db90a0e4f286a313ba1774141474f8376002400289e50d4627745de8f0f0507178c4f08b6f0519003e0028957037600244f28229084e0a3400788db01da0a0a213c1bb00120014440898b137a1ae456d85e30a2a1f3c3598bbd15fe23ec0788833107e0adc15787970f5e1e440c2842705a9003e35189dd045217dc1f28b6f1a1217244f086750b061b8c2ee8f0f1ce22bfc47e83ad0552003a38fc1bb0012001437989e5110226f411486b90d4a1a8c18b828301da236c19c8eeb10a6057438f828d0bc61acc57f883f107a0adc15787af0ffe0e346c0872383262d7a38fc9dd04521ae42fb83e51a12357c2e488d30cea1b6c2c188390caa097238cc0f5047a2e2c0f5897b0e4625da03fc2c500fd0026002806d13fa279c07a871900da002450586a9128e13fc259800513ce03d44fe8b4318121e1c3c785230a2e1e5c5bb8dd30e3e0d441b98105063a06243a7471f80da27f400289e70012282c354894716861e3c5bb8b8f1ba501fe32a8748801301b400289e701ea27f403f800885df0d44177400980da27f400289e7001225f229bc5370a8e24ca004c06d1956284c0048a0513aa2d0c3c78a6b19263bfc176400980da03d4004871992fa01fe37b8ca8801317b403681bb1956284c5a1878f14d62e141d7864918da283c4eb8908800b0014004807f0d421c6450086f7141a2fb438f476b9c6e29da38cc07f00121a8400287190e3f1c045044719801201fc350800513f21bdc506806d09fe2bc44da89cd133612cc0928c6508e61acc41a883d14b61df43678d9b0a2a3a9c6df460b8c8616aa03fc06d001213fc00289fd14161bdc03f860b0e02186e5058a05137217545098a0f1d82181c2398e1f0d9a367469a81eb10960aa42d982430f8635ca305c701099601b45028a130912283c76085d11c2501fe03680050012282c354894706d22dfc44d84ff0c161afc36082f71c8e3a244998de30236208c107805d00fe00f2305c0050e0201b44fe8005001213fc37b8a1314161aa44a38c6f07d20da40928a0f0b1a239c07681b10ed516364dc89fd08e612243dc89c3041e323428a85350a861b3c499884f0afa1ffc2d585690c1e329227fc1fb084b1a8414ac6a313dd07ee4f986a7141500260fd86a50012001414a886b084a25045f68c80884b1a942f6857b15e224d464182b9907e20d43c88a5b05aa3b6c3664295800a07ec352886b04d31bdc4a441fb8012001403689fd03f61bdc1bf870100da28145098899134612cc2d78a0f1d821b34428884b0f221f0c16b8a7705aa03c407680e503e2239c38f87130f7e1e040238269137211cc2ef8d9d07f634d402a8295057109a624484cb07ca17dc75d84ab11a614d449941fb80da12242f68e350d7e1b046f1893310b62c420fcc3510ddd04b630f86330b4a08244844009800a00244358c5682072fb44fa400980da27cc355886b128d001608186a10d461a940fc800512da259c436897512f225cc49784890dd225ac00489770bc21acc3c4883f106a1e444028a5b1d261f3c16a86cd0d9e0b2c07281f10a3207ea085cbed12f5002611485ed0af63c442e386bf0d8219bc6f1897b0bc61142002c1f90d92040c35286a30d42042c4a1889113f2266c4e68b3713de06ec2448269141200141f489b50f4203c4072858f140217e455980090fea08842bf820103d216a434f8ad10c36378a004c4891ce215342b08aa90a2a) (ReplayFast.packedGroup 6 0xb54144c37d093509860da891a80db18b403641858d6e04a62fa860507d101b61d985df001f2f043ae400580da0014187830b12fa1c0c00740f58c722dd2007c06d000a0c3c4fe800f14160c2c4be87010dee283c50980f5140a3b042e88e1f0d9a0b4c422884b101e2cec5638bdb0b22186c1d7806d001e13fc2598005061e3a3c4f3830b12fa0b4437b8a1306021c045078a0b1c3e07d448482c303d617441b48b7f0216226c0318b390486086411281290ac602b403ec07d007904a626582c306d22a3c26083df080a04742da80ad0cbe01f43e486ef10861afc1ce8261051103d603682d1000a0c3c185897d06021bdc50989fd001e03d43f089e681eb27f437b8a1306d213fc09489b90e02283c2398bc911ce0fa409280f50dbe1632094cb7f0216083c17a82250591042e651882281eb13fc24489fd06d22dfc09280f513720fa42398e7110460f4c5e488e70b1a1afc3608db3095d03d62448b7f09960bd4260822502360b241078822801f0014187806d05a20c04185886b12f900160028703000a003c08586a1025228040c289e301ea2d0c3c78a3b14d6212c5c286f5141a1f3c2c586cc830b001437f800f000a01b427f855d09922a3c1f4810b0d421bd450681291402282450f875d0c5a21444258791158e0b5c2c880ed075e2fbc4714129801e042c350800500da13fc2ae828d141a04a44f180f516861f3c3c78a3b0b9e29ac4258b850d9a0ebc30f85ad0412241431986ff141104a62648489151e276c1f4410b80da0a34509810b140a00142b3818513ce2d0c51d884b02510616146810b00da003c5058005092e366437f806d142628140028a0f1d8217443ae885110961e4456382d70b2203b41d78bef11cd042e03680050ace3abc0368005001e25f41468a130216279c5a18a3b10961ea43c3879701ea282c3548947113622644d189d51a2a31f436686cf11ce187c319851d1212061410481050d860a2e59f8370830b06143668d9b111e331c1c581b706aa2af2085c49718de3662007c005001e042c14586a518ae24ec5a1878f14d62e141d782fb1282324c49a84d10bee0f942ac88d3082211fc65f42fb8516003c08586a512762d0c3c78a6b170a0ebc51d884b0bda15ec1468f0512910a2e085806d000a279c5a18a3b10960bec1458a0485f701b42b38eaf0dea1d74509428b968628ec425878f14d600140368567170a0ebc37a8a131d5e1b3430f86330b4e2422085c00f000a042c3528c570dea13244a4828b12822fb437f8944851715ec08cc4890d3e2b446a186bf197d042e24b806d001e0494002897d128e1aac4f98e8f0aba1bd426484bf14260f944dc81190cbe19bc2e185bd0b72283c0858a051d82177c3ae8851109a1e443b78a670d0607ac154823a821727cc264855d092e3a3c25f83e5148e005c085411980da003c4a38005092e1bd4509828b152a1bfc5028a0f02321d72145c49700da003c4a386ab1d1e00144f9855d09921bd450984bf0ace088c2dd85c10216281408c81298eba3aba08cc00500da1aac42887911ac20b5a085c4971d1e27cc2ae84c909822d5c41181190d3e2b4435f8d430c4d003e0028229051a003c351810b025225c44b980f5168615743c782d914d625ac6498977152a19bc772897a825308a400282fb0aba0b64235866f09ae04a431f828a825308a42f6857b153e0f7c09489e516861e3c51d8a6b10962e144b786cc825317b42bc85e30d661f3c41f8835107a1ebc3c88a5b0efa0b5436681eb0c3e16b41d783f907ee04a433e83928af326b45a1878f147629ac4258b850d9a0ebc30f86330b4e23da26bc9bb13d2284407a8ee488d7001417d855d05b22a5437f888d08d60a2e14587cf17da03d44f2428b824a0a2c3e7446b8dfe18fa17dc6a313ea277407a8b430f9e1e3c51d8a6b10962e1436683af0c3e162c4f68a950b4e19bc47f863313e10a0e2e686690b8d042e00786a3051a0014141897312fe15742648a8f021619cc33785b90b7a25ec2038c8882171a8c4b98229152a11ac4bb85f102150a0e11480050506157426486e909122a3c26b80ab106a15e4339866f0b7216f417d8407891213242ae84c102362a3c5ab8f11080e0ea22bcc00509921224055883504522e9c23544d7800a15742648a8f07be122426080ff1376135c16b878f16ee1df409881a5035e23a429e8579095211b41d78db10bc60fda26bc489099203b455a88e888d713242e3858106da14c474242838d4627d43a989ed05060f9c213cbed13e20ca62f88c8685071a8c3a989ed09ba0ca4339866f13e20a0c2458e150a720f0425843298bee1374351875313da171c34e82830dfe27c2141c5dd1395003e146806d1426003c4f38b430f1e29ac114800500da0a0c4aa89b919262e1450283af0bda15ec19485a90b8e1bac2358c7e85072d0c51d884b0f1e29ac07a800500da0a0c2c78a891629003e0368a13001e12cc24b800500da358416b8a3b1096135c2f885ed084e283a26bc4d70b1f28143ae8eac89af1224264855d0982046c547857b16ae3c441d486bf080f1b0474a8d76801f01b41148a13080e26e41f38a9f140a003c002812509ae17c45078ec10eba21444258791158e0b5c2c880ed075e239c29e84af091a2aea26bc06d153e281450980050b92172c34e866f141e3b043ae88511096))) (q (q (ReplayFast.packedGroup 6 0x1aac4f98005118604b426784d513ce27f42908dc310a2212c3c88b3b0512299a096c18512fa098450980f1128e1aa450586ab13e617b42bd82ff05de27f4757855d025a1b3442887af0f22299c0f585a50b52115456884051266242435f867303f22862177c18512fa09845098005118603c44a386a914161aac4f982ff0ace11ac38686cf0cde21144288a950f261e4410c8a6703d62eb4325864112661b042b0848f0dde0bbc2604261830a03c44a386ab13e600144618339099e098219cc1850de6283c4be80f1128e1aa4505857b0bda158c48482b30dea27f435589f305fe279c6b488e706721e9c51b8a6703d616945688de8867315ec2f6856312121bcc50786b905fe226c50d8a1906720d446a6863116a22c4461283a68c631b5c6f4856110f109860c286f3141e25f407889470d52282c2bd85ed0ac6242415986f513fa1aac4f982ff09122c8c473826103d61694313c6d70955158e1048848882f17b426c83e500d62dbc4cc84170446043c49c44058ca61914499418581e2061400285631df2136c6c88efb0df21bec3788e3b19ba04ac316862714a639fc2ef84051aa9189e5e58ef88c3707ac2c88e01075e0aa453a8c0e8ac7229c35488be830b03c400285f5030a22ac5ce829c830b03c40c2449d80322092146cdc30a420a320c2c61b030a17d437c86fb0de212745ce8562828305040a3811300ca02b22b1c005118a22ec45e88b1118239fc31685df116e1334202449d830a17d4054857b0de21bec37c800505a222cc4568855114e381c46288bb118212740f58cb10b52187c1d786cd10962cec2b18e0d116d158e2bd848915a2158c34f461b974606122dec3591d8906162fa80050b7a2aac343861b07ce3bd43788e290df21bec77481851cfe3bcc2bd8cc508e6370c290884b1676126c1d78b1118da187c76382b30da1186e2fa8005174216f22e1c1c7015916f645386ab117116ee37c86fb13f5127616a849d14761ea44258d570d9a1e5436745b98022006400d87e88b6b096c30e44fb8a6a378a24ec2d5123628ec0d681bd0f52212c1c586cd0d9e366c1ac86311b7111260088626830b3acc35589ea81e306144be8005118603c408a84490223044426b4449800a230c0788b811416045458f8105099e136426a89e7137227f426b80051186226c44c89a3015e0274032826911ce06d407c8523093a29ac3f18b3b0f1e202c3b487fd05b605b45d581eb0052283c16082430bf228146f681f503e2112438b4269838e04f2123c4d7022a0446032814281e30014461889b09fe08a42c780f113fa091c50984fb0222043426b806503a615e42c58909141e18cc366884b158e051c27084eb13ce26e41f389a104d1091e078813f8dea27f2078c005118613fc2c7822913e6226c44c89a313aa13ec07880ff0222043450984d7015e01942bc89090b16283c159813f0c662bec2fb85b50d9a2c1c0658acd108a21444258c7f0a422fac3f2877b1676281407d80f901d209d424d83af076e105403b83df0e761cdc25b87150aa2091c39545b5845201942bc89090bee2d2458380cb141e31fc20d8633140a16561d78e330d99163e11482f903d608a408684d700ca15e41cc89090bda07d4502458b858228b227dcc2f09fd03c600288c309fe08a43798a0f185e043426b80af00ca15e448482b3027e17dc2c58b0704822b34078813918fe0314502862f09f62a1c47344fb9132268c4ea81670a6e05ec0c18149067204145bd84fb0b1e0b6c07d80e90b2a0c7418f835506ae092c52445958f321e6c56387790b2e0edc666458f8f0e1e343cb8779148a0c7413d859706aa0d5c2c6c4450056361209fc4ff13720f9c2398a9f140a177c317813e8b17019411485f7160e032c20d803b1046160c60c45798d1a0b145948822827f13fc2c98ac710421a04344865f05520acc14182391212160c103882280cf019c09f4577838e29e22b1c6bf1bc511ae259852113ce3a3c1bec4cf1b6d0c4e6cd8d150f9908d63608de2830b08d418984db030a0df2189c6f10df208d400288ab118a3ac446083130b9e18142fe86b5116222f43168ebf116e10162448e12862700146fa88bf016635b445b85210d9e21443c882d705aa03ec0748313117a3afc5e588b0862b02b462d8c96862735b445b85210d9e213c3ff884d0ede212c59d88450f2e215445688b319ae22c423985d9179e126c2b483af0a9a0c4c3408bc50cbe0b4c3e488a8846b1bec2028eef000a0c5437c86f11c4a344411a84ef09ce1ad452b8e091d7e148477686cf17a22f3c42580f9034a2cec6ff849b075e11ac26bcccb08ff316c58b446b80ca04f408684651cda08845894465841e01ec01e4235880a1bc468886f91c4a3bbc00283151b223bb43ae862d10962b1c23285cf0c0a16442c98a57075e07ac23983b31b3a382415484ad091a332c723823505ea08e40328c5a846b088411a83ab1bde051c01e80c3015911966c88eed1c4a3bbc1f58aab1c123afc52b806b17be106456e83c50aee0b242324405880a104611485f51b063ae464d4405800a0e7445e85f50de2231405982290df223043ae88510f220b540f5823f1936258c6c1439d8452305c54a437d89b6365217dc8751bc5016e02d81468593019c16442d3835a37ea164c1c7028d0b0e2b286ee851b214442587911676) (ReplayFast.packedGroup 6 0x7c6002813706e622a41a88025061a22ec35188b910aa22b445986b909121ba478888b1117a178406bc6b30f9e20cc41f88350f2e1ebc3c88805063a0e2c1c682d51d26035c1694137804a0c34002822911761a8c45c8855115a1bcc4608137116e0ce445e85dd0d661f3c41f883d01f603a43d787910efa028416a81eb03ea07c44518c1b0e5e015c1ae88b107662f4a1aec22907ca34242fb86750b92160c17982fd0236047441280ad00c60b1411e43398af617b45b785631162228c2f18473056607663598be9107504de00280250de62304186822911761a8c45c86b90d4212243748f11116218fc45e86b308e620fc41a883d0f5e20143be80a11d26076411583af095e2d6c2a0813684570fdc1fe80471842015a0ecc4890ce6002437783df09722ae41fb41c9800a22ec01281c90d821afc0128de308a1072645b8521168e1aca0d1c57b000a00943518d5b117104ee0418182826f004400d849c81e319bc46040bb8d7e1b0400d4025800a03c44618025017613fc50586a90512251a05dc00501e2230c44d80250e061c0437b89fd141e284c09b84970176281475f89b900d617dc09d89470d5627cc56083e513322f7456e811300762ba4121413b8452290c12040bb81e2009438189fd0dee284c09b8521000a230c05d81c91972239a05dc57b01e2009438189fd0dee284c09b85210e02283c00288c3113608ac19c84d9137202ec25d813b0226043c3678bd1109603e459d88e709360ebc2f68c3b153e02b41118465104502ee1cf84730a42001407888c30d9e2f44422884b109a213c07d80f901d21e5c59d876f0ffe239c24d8b1b0ad20ebc2a6813d01e2251c2bd80051186226c44c89a313aa00942f6805f187601941b580ad034605240aa8157104604140ec822304020c7438a8a950b5a0d7432f861f01750e7e00280f11702230a19cc0f1004a1c0c37b8a13026e08ac0788005078a230a130c57b067108ae24b80f113fa09842788261004a03c44f986ab128e0da400288c305ee043409d822b07962fac07c88e708ca135a130c02501e227cc355894706d2001420288c2826f03c401286f714261c04507870313fa0014461889b13ce09845028ec10886133c2448475034a07440e481c5073e239c05685290cea1b2c425884f158e1ffc1138d09137211cc2ef856d0b2615340f58137098111d6078800511861224267814708d7017c0358da2888703c400288c3004a27cc35589470886074426b444381e227cc3558947140a283c00288c3004a110c56689b90bbe163c5f2444386d2101617b810d04560e6e02f814684c303c44f380250dee284c3808a0f0e0627f400288c311360984267848908d610140d281d1039207141cd80ad0cea1b3c42787ff088626fc4dc84730ada153437786bf1bc612b2221c6c10ac21bba202c0f1000a230c26783c58af6226c19cc5ed18760502144c36917050986078826113e508ae115882284c303c4355839d128d09663618d4c833f114c2a4418583a20714056412d818a05ea078c6fd004902d64a089351d7e24ea012c18501e2251c35589f312fa0bfc3548005118622644d189d5025a28140cf84cf09b213544f389b913fa0ecc73f8a130de6283c2ef8473004a28dc51f880514ce0b5c24d85911d2607c40748984804b00143e087fb07ee0ff402380250f7e1eec39a87f100ae023c23a89690169067e0c2812d140a03c44a386ab033e27f475786f50dfe284c760875d10962b1c12c8261137109660c280f1128e1aa450585f704b109862ef8591075e0ecc4f38e8f095909660c2819f13fa04b407889470d5627cc3548a0b000a230c1f2806b08862f742ac88d315ba0f144994255821e050a0cfc185025a281407889470d5627cc3548a0b12fa0bfc00288c3113227540cf86b90de6098412c8a0f0942242419c8207051207f4473882306920954202419f830a03c44a3812d140a25f417f8a13033e1dac484419f830a03c44a386a91416159c38685f10cde284c0968a050d5627cc4be82ff000a230c44d82c7033e31f473f88e7137226642bb8d090226089c056419f830a03c44a386a91416159c38685f10cde284c35589f3025a25f417f89e71d1e02ac3d387bd033e10d635f8d70833f12b42558453033e24cc47386c10ac206d43778351071909660c280f1128e1aa450586ab13e604b4502897d05fe0014461889913aa1ae43798a0f04c2125c250890906720a2421a88e70bee0d2436d85150a8e101412c44a185fe07d43178f0f05660b540d681bd036a1e3451d8779148a1ea413d85970b7a163221ac261092e06143798a0f0d7203c44a386a914161aac4f9812d140a25f417f8005118622644ea826305120ce447383490db6145429b85470ce616042028cb304b30f5412c4405821e124458084c11372153423983b315490ce60da8d6901f2148c15b82af05ae1e3c51d872914d61ea40b684a1071a1114177c02b1a8d096635c889b06921b6c29b861d04b210d402f8d048513187c32a86471266158424784bf07be0f944dc85df08e60ecc6614261830a1bcc50780f1128e1aa450586ab13e604b4502897d05fe279c7478b2311ce06d478789090c4e09840828353071a1e943cb831b048a187459384aa84c31ae419b85b5164e1b6a096c18512fa098450980f1128e1aa450585ed0af6)) (q (ReplayFast.packedGroup 6 0x1af41938c8b0d7a218c0ae837100fe26a22e6c1bb01de148c2e64649918a0c44509464180863792318c49102361302313c7630ea9187610581ff003902e63d487ad0eae1ffc05c81348c1700846c245cd87262b3c0b44499975e242222fcbab08bd0ee624c83b914fe04d22e1c1c908e916d60ff820b1049169e3af87408b1f377c764458d8a5a298228fc51f08e215c22bec2291c9915de52087fa8ad3195436d45499aae308c6dd40f581ea29da2a3c57d0c150d762458d6e86730d7419c848d0a6f0b8c106804e8a13293c2ed44f182fe2042262ca3b14cd12e62ef862f08e62452250c91f1796245a24ec0bf0ae111fe1598bb5175511d602b82e688cb081c11e445183ea110e31782b315c22682213c491021e1adc09484c283fb081c0fe8818882f07fc74f4407836a14a453043cb879616b2089c113098910162f98ba087fb0d1c1a488ea878b080c10a8822817302e42b8419f8a661d4201cc03907b105e6043818302f200f4284819e839312440e4439f9b4600ec25643799bbe1b3c6ea874086d70d7419b833886bb01ac02f804905c607fc1068ed91b450ce60a182e31c2e012c0ff86e1074e12b219bc10d02850c4e3008b0a80cf06d403342d98c020b6217ec5cf04850b7611485ed18fe2c1a16cc2c104810a36301828c85a71a9c4b942b9866e23aa146c48508310986197890a84570ebc74b41f183fa08e415e82c50159019e2918067172d07960ff820b105906fe0ff820b1025068e0ff820b100104de1d58770823301941344103837e170a07dc9f309ce2772078c2fd03ca0c92074c5831c2e0eb206bc7ff175502d61d98dbc8157015c171406796762efa02bc1ff0416208a027c2e30416368a012c6bb1ae1001601286a100ae02ac4fc870300ae009435080ab13f2001445f86af09fe13543528943022a1574262804f07d21bd450684c10912278c4bc830d18fa238c033847e81570094357805709fe1a843528943000a22fc08a8d17004a1a8402b86af09fe001445f86a5128602d44f18979022a2c7c4af89cd133622440558a090de6283474880e88157009435080570d5e13fc00288bf0d4a250c05a89e312f2045458f895f139a266c44880ab09b2035a055c0250d42015c35784ff000a22fc3528943016a278c08a8b1f12be25e44e6899b112202ac06bcc651d220ce205ac115099e0b741f480ab80d6050a02bc0250d4a02ac02b86ff128a1c0c02b80250d4a02d44a0892f061a02ac37a8bed129102d601286a500ae24bc62b8005114e04dc49a85e3061a02ac2bd85ed0dea252415c86b280af08a406b8b7101561c0c37f80051182009400288ab061a015c45e80b517da231202bc025000a22ac11480ab01ae157416c88b10bc60c3445688b3153e0f7c37a88c501e222dc3e786b301f620d441e8a5b0efa1b3c24c851d07f22d14189873300ad03c61148a950ce617b42bd840681af02ac01286a30dfe27c438180250d4625cc1868005117208a45d9835103e20f9c54f89ed020602d637a80ab804a1a9407880ab1902009435280f118ae00144538137126a04644a085e1015624fc06b8949016a18b423984cf0d9a34d45e3884b0cbe0aa43e18ac70b2231241d781eb1a7e068c2e68d750471068e2678867044e06140a041198156009435280f11902009435280f1000a229c06b89490156219c2f6857b1876061449f8c57026e24d423985e3023224ec29085ed0af604dc49a88670d9e212c3e18b3b04c2126c1d781a30b8a197c69a861f0c66169c47641a387be12ec1fd80510279046601286a501e2315c00288a70156219c2f6857b1876061426781408157009435280f1127e001445380d7129224bc18680ab128215ec2f68119034507260ac80e0823315ec62b86a5099e0462055c0250d4a03c4497830d01ae24fc62b8005114e04dc49a89490bc239fc359893b106a133c24480aa83470a3449d40f18452340411480f116e208a407880d7004a001446288ab061a068c45e8bed118219bc2f88d090b9631742e388b10d321784359883f0392316c3c882cd14a9072637784bd05f9068e012830d01ae001446288bb16de2a54458866f1182178c35981c9106a068c52d8dc3116d03a6012830d1b8614844228851181230e43cb87af01f603a41c582d3071903c61148d01004a1a8c11480d713ea001445c8973061a2ecc1a881f107ce2a7c21389ec81af009435280d701e21bdc49740f181ae009435280f1127d0766379894481e3009418686a518ae00144538137126a1a8c35086f301e225144a08a1d08e61acc41f8835107a1ebc402877d1d26076449d83b3014208aa0ecc30d099e122459188cb036a36dc56d413789b20f9403585f717ba234c20c844d197e15845aa40f18de625142bd85ed0ac623b415980f1126a178c23981d881e3219c20b40d78dee03c45c080f10d9200943518973110a27044c789eb061a1d2c4f88bb306a20dcc1bc8959026e27b42ee81f101ae26ba0f8c229061a01ac2fb8b07048207ac1548cc90ccd04de114857b0bda158c7268c7f021a30ba078c00501e21bdc45540f1800a08a445d80250d4622e442a88ad11660c3409b835106e622a40f888b701e222f419c85e10bba22c4460866f1a110ce6012830d0d661f3c419883f01f603a43cb87af0f220e2c1c682d305a903c654a833901e1) (ReplayFast.packedGroup 6 0x8c1c18385037606dc0d481af062e0264093833112d2234442c85db0c662d7c41f8835052e1dec52d86751bbe01dc136412786a20c9412280990002008c1c18385037606dc0d481af034a049c66088d10bb620fc41a86ff0ef6296c47286751bbe01dc319826d8fa61cf406d412786a20c941938263062e04946a68157024e24f444289eb03320bcc5af80f1051e309c40080ad00f71f2403d85730305049e1a88127127e04ee3508852824f0c9c0ab8df1064a098c2ae86ef0546185c6138015003602b429f813a81331a940004091931e221455e40778a5618aa000c023035e00044af40298a5609e2000c023070a06ec0db81a9035e0c5c1a880010c7a18cc04c841f16be1b3414b82990c662114428884b109a1f943bd8b3b0ede09dc13a86850d0600a421f80770e6e1ce43d887d904da0244696849f07de0f8c09384b6883f1b0c01f885910ca0d861988d4d16fe397c674409986a21b0c31e8633062e255c3b9886d16be0c9c0a480990d99036e13b8275005201da04cc297053218cc4228851109a213c3bd876f04ee09d43428029087e01dc39b87b10aaa147430687108003008c1c2835106b206bc36181bb036e06a44ab875f0caa255c22286330ee621b419383250292091406d80010cea377c68a87c480030004319809910362144426877b0ede09dc6c2841f0a5610fc5e286850b62155a06dc0db0cea377c34386d481b7211442880db0ef61c5413b802904e9062e0c5899e804704940118311167a0d82150c61705410d8617083310166239a137c311060a364c4a3409181220a643a8426d81220a64342868307e211ea011c0230e76008c18b829304da1a943ed818f06c109b64358293004614b4137826d031e1f6a137c52d01de21443b4816d04de2f32011c86b0e860e4c3d38a5b1c5e008a436c9a30df6264a40bc9fd192a27ca3b9c33111be1bec4734445888a1b0c17285bb0dd91c8e6e18851109e1cb43ff8cf50e46373a376c6ed11cd1d0e43582b30047008c31ec44505c109b633a826d0c5718f436a44458662239437c88e6808b01144f84279888a126a136c2b10566377c5ae818b0b1e1be444c418b8df2268a022c6f913e5008e435802305260112011c86b004601161c987a714b61b34367863310f1008e435831706a20acc15886a5132e2114428884b109e1cb43bd8b3b15321ffc67a85db16be0cc4350818b031e064c28e81330262374401180e70d86261c022852b0c7a126c2228278808b1b0c1928245102e18ac136886d147a1d0c3b98044902f1b0c1928245130a183410f88170e72260a4cbc6cf10f314843668639132e1bfc46f887913ed265e621887911c9261e4c986ff133d26163888737130701dc13c49698662239437f88de84f30c941228ecb04f121ae18b812512be21ac4b48d4912df02cc484496992be380c3d3896905260e4a4b4c95f00871cec3ed80430a5a03bc541885110961cb43b48b3b026a05b425180b7004211146a3486b862221ac149873b8e760e4a435c3110fb6063c29686a506c21e7e52f839286c314b407783610f3e367c3aa8cf5026a02dc3a247479bba1fec6e7451d8a3a1d1a220c86b08822af24afc32f05c1255e75b88988f0f1e1c47645598ab232fa49cc6031271255649283e5123d25465d989e2927301ac586491b9766257a2a3c547164d126615984988f170f1c44d85ff1566246c100878b026d246e1e38ab7095d0f2e1108822878b05741e283cb10450a46148831a922b001449048fb89a62b6413a48b5865e232419a88ea865f0cc419788c6915b1904124831a91532f840be815900ad223e2398aae911b0acc0fa87bc90ff131c549851290f308345f0486d8c7a18ac3e9486b8a3a2f42429cbb313f111de15b84771b39212631c895090730014494480f8c060b0458e480d80760e9a3f0c00511491f3e273836a8d77082c35d407f80fe081c40841898312036432047c18c32079c2c347bf8fe21ccc02c47998022006c67441c982360722173c66705cd182e30588ea8ac717b42b1460b8b9e175c2ee8798806703ac019407f975e01fa01ac48900690106020860a8f7b0c2c58241b98bee1ef2019c3b5006501fe1a4807e817306e405c460b8162182a016cccb005907c600a81f08f7b13645ee442789b6109a3ddc4e51ad50a36034828c8f7317b463647a186863b8a29dc30b195507460e88c84833f14ec0cf4457867628c201cc45700711e6e2e78a1f182a18fa3ccc923124a158e2bd856285730ccc15c47959722257a025c04b023a02b20d9c2b703660e4a3c9c1af01de04c23c7ca07186226ea3c6c5ed195d1e265c388fe8f0f2ecc4824087997e021c38f478585662d9471747838e9623ba3c0c53f17111de6079877580b204ca3b8c6530c8a26a23b5c3b30bbe164232ac1a90ca91d7e0d48d068ea70e8c2c8475188f61a123a7c8e30e97084c5ea473b94ba2a0a39ac0110e3f14fc0c1403380e607dc029803310191c6630182c10e2e089411d4155822e055407047178c060b046fe80ac8ddb353402b46e996fe042a370c6a713e51af62ef86bc8dbf24d418389b88daf0c1c4a446d18566359a365ce1719d11af61d9862d1a6e3af235dc1ff10551a1e29587c48ceb1474367426186660982333c20503fe082c3f3458f8556163a32ac1b70e8105761018b3080ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c3198425023604ec33380110b720e9c2d5413b862a046c0578429102a1e84686408b822e0004041831106a201ec09d8ba9106a296c54188cd17da25740458299052634ec31987828277175c48d408b8006253c000894d12a621a403d808306222ea441f8835051e1ebc52d818707262a0c3668bbd0552233430f88ef0686022c519411780f6020c18880030d7e1b0434c811706aa0d5c1a98bed197e24dc4988865128209b414788ed0d66084c32985cf0b49045e12d808280f7020c0008351022e04ec4b089fb06aa0d5c1a98ecd00f6251209dc11701060d440a8825106aa0d5c09d4251822e05441748083000221a44a9832e82a3020c18880030d3200046f38353127e06ec2908ecd0d42370c35989431096213c2e7866f16761ffc24d857107e2315c6598934822f020c1a881170dfe05440fdc6a313e105e635f86c1002202ec72e415185ee046c150411780021bfc4b08353128902660a88251063d020e001835101320bcc000810506ae0d5435f86c10d92125c1bf81251766391c17a82f7043203fc5bd829705ce0fac0fd80b30df20b84171817903d608141198231041a107c1a786b7022e006427980ad07da120420a80af0106114c0bd81a507de14845548d9f0eaa04cc5cf80f308c229fa1f7c9f91c3e27da0bcc18b13f622544e881bb0a4205e436742e785ee049408d82e70cf20fbc05982e3083f079433381bb056618cc19143ef8d920dfc38642e781561be4150c61d05c50a5e1a8809904ee2ecc37d8a0b05c607ac1068e1f140909de37d8eac82f3211442887af0e5a0e4c0998131016e039c079871d146a0b8c38a81eb03b90266000810506a605e44a3400381321abc364835106fe09dc150835506ae000c386813b8cf201ec41f88350f5e296c33a86cf0a4214ac4e289931506222414b8d2e80f70c44359813b1b8606ec29083c310a2212c4278aa90e5a2cec3ff846119ea126c2b8843d07e202fc5db400386221bfc00181af036e0b9c5f683e3106a296c33a86cd1b363454685863300f50f8e35083110d662ecc1f1899b139a224413642e78d420f12001c6ff0622000c1c98aff0f4e1a8452d8b3d0d9a0f1431983e28007000c003407b902a1d2c68640078d5e049a001c6ff06221574377865f07de20fc41a872d14b62a0c33a86cf0d9a14ac67a800308ba024c21189d111ae01ec69c8d0c800720f43be883514b620fc39684b305d20c4417382b7051e19ec33e872b074a000c00383a30e5e19041fb877485cf19d44cf858f1a3a0bdc08d82e687df0c4435986a1167a0f1415983e385d22ecc3c3874f143d0f165d98a08865f256c047c1bb06220f0c149832f011e1c8a1e1c31119590cbe29081bb06222d7c6cf87a70ff6127426942c38bae1e52150c00104ee0d4404c86a1123509de04c86af0d920d441bf827705420d4c49f81bb0a421a8455489430a9a1bbc337870c8543096c04c4277813209dc62b42978622377c2c78d1f157909de04c831106a2157437f86ef04b60d541ab8353126e24c4432894517da250413688ed051e09dc359428f862220fc41a87af14b609e633a8d9b1a2a2af46918d1e84ef251451185e30ce61ee449a83c309a20f942ac426d86220acc31986cd10a21ebc1c981af0051096e0008de683c31be44a24099800204141a98351013205e404c86fb03c2060e17b8bb316fe060c06f811705c61a7c1068587086e18541614211869e0b820f0c2f70236060e1798b7f0d9505e61aa83530df6364c49b893f0376148436788510f5e1be41c98945056623b40218d391195026604c8b3d11cd02664a386c906fe02644fe81bb0a422aa42a686ef0e1a1a3c348866f0ce213fc0abc89b0dd20c54105865a8133251c69c8099024f2ecc27f40f1858231c204cc9090ace12cc40b8eaf0dfe197c31982b30d9a21343b7868305ee046c2e78bb31c8e282c33b85d10bb2183c50283c5137100a6366884b167621443bd81b70caa1ce404382770052036a043c24f04963724220400186a20004230808713aa1bec4e281bb0132235c07787468133275437d89c50d8621f42118421083a025c04a80930662353419280991a1a327c66d8ce8813306ec67387fb14b6148443e86d50c720b944e481e1042a33a2043c00106a2021c4e281bb19ce28ac3fd40878d46270436184230842107404b80950126118c22e855d0dde1bfc4e8807b1a1a021c59688d7029206bc077852d02d21ca44278a82810f21f41988df11a9a0c9c19281570546185c0568a2f193e020439a87ca80f70acc31986851af2207a011c167088900061a88023034a06bc0dd80010d860cbc19381b703520c5c0928099024e2d7c14781790966066403d8b1f119501ee361832f064a37c46a6807b193e096c58f893f010e206203dc32702ae3534192890111da0bcc32780f1015a0a8403d87e682f306940d781bb0d860cbc192849702f2330446388cb11ba096c14b41798d860cbc19283270d9237c46a6815704da327c12d827905e60dc404083e3105a060c1088c7902f203243a443e38d860cbc6f8832702ae0c9412d827905e60dc404082970e3e385214bc55d0f921bfc5d9867684f324fc3c0844884db240447f88ed0aba1bbc15082f4824f0cbc192803f10ba21644328889193e096c1b88df11a9a1e8c040873480031b0c00086a30002) (ReplayFast.packedGroup 6 0x389a003c06306a60d4403d8081127a1bc400389f2810301ec35c806306a60d5c1aa86f5013224644308913124224340dd818f03b224a4040883f106a20f43d7872d147e20143ff80a11e021c84475860b0fee095c46483fd0426145428b8c1f0ca2154c4918d810c420ee42c8421395b615ac75285530c82094466941d98de201ea0c7c6f3124d02661a8835306aa02640ec8351031e084a128c13301e629fa109c6790dea24fc49b81bb0426232c077825111da095c51185631439095e07781bb17621acc5bc82b7107e06243b4817e84a319e41598bbd06ee288c50e83af041a2c3a109c1671cc507661a88353031e07620e4c0190f31063e17986b905ee2dfc08d86ca81331bd403f808b0de212644fe84d30f521d5c17b80ff1cc21e4c473408b8de2251a03fc6f105d901ee0318001125627d40008353129200041a882f702361aec171406380c60004021835100f624ac48c8861121e1bd4490808b125202644868081107e1ebc39680a11e02134c15c88eb0526327c5af818f0f26232412c807e813301ec048808b8002390a03dc063000201ec4b28959020a1bd44ad81bb013224b41618baf177a23ba03dc063011601ec767800106a227fc0dd82e104c20cc478088e90f5203bc3ab8153971e04c2045c001011627d462b86f113e5022e031807b01161bc40a981bb127e1a944fe415380c6022c1a886f11cca052403d8153039203bc619817f0eca2cec5cd41c98d4a398a0a9c12506a23994549814913fa251c4ea835906b6054c077852302fe1d943b1875716761e9c3fd81350946028422f41538666170c473408b80f60004021889d13b225244ff835906b606ec045826106623c0415988e90f521eb407785230b9a1d5c3ff8b9f017215ac06c85010b4e054a045c00113fe0d4419381491cd23524474890b0566173203dc00106a21bec03d86f514261a84739407b80021bd44a486fb00f5018e0008db10116018c50889271d9e25820bfc52302d1018e00086ad02fe1be4031417f8de62592031c00100c603bc0bf86f31cd223a2031c00100c605fe379892a80c7000403186f303760d44179800114260dbc17b8b7f192e323c07f811b10560b045bc86bb00ba0bf2045c0010116395c4a281518d4a283a045c6f901150266352810481170004045875a81231a94494408b80021a943798a1280f71a9450940638de627fa021c6b90d862592000c005000201ec36186bf0d82010c03182e9123221844898921121e26a40dd852106aa0d5c21d8aa90d9e2114428884b109e1e5c3d7872d16761ffc7528571011624a46c98393012202fc5f5854f0e8a1d043098b3d1b921d8404c409183760e4c05f87450c821fcc09881330aa603cc6e68d2c811706ec29086cf109e1ffc2b8884b16763a9454c88510e5a0c441e186b30d4602fc5e8849b0c8203cc1f88a7f026501ee002807b008600040928919124206ec290808b06aa0d5c5f58aa90d9e03cc428884f0e5a1ffc0a886f9124e2eac6948a7f016612d4099408b8002010c490807b0966018c1a8890f0116023c49385210376049405982f701fe06643ed8327116a0acc3198ab0811f1a8c494408b8002023c045407b800a0004092807b0002010c49085210376218448c806305d2125c09281510df2095c048835506ae1b3c428884b109e1ebc3968b3b0ffe134c0508ea5132a2eac32087330ef22e7a048c1510d5e041400081250086125c48f81510df2095c49085210376018c1a8817f0a9a1bbc048879e82ff14840dd8dd10e8e200c3fd80ef0f5e296c46484d31e021b540e482a911d622d430f8ea109e1054600080430d920dfc494870d0002010c490852103760d4455486a10a9a249433786ee811f0004021892110c2246403182e9011d010e0028001024a010c03dc311016624a2021c0011226218448c806300f6010c361890f06aa0d5c37f8151124d010e03d86a300021bfc493807b1226218448c80630086020441f88350f5e296c1c986751b3634543e286550002020441f87af072606bc4648355121e020441a8a5b10c62fb436689230c3e18cc47582090515020635986a10bba178c4928923122e255465340438002249c48c886306a20aa41c28293056623ac02188c904260d5c48788b506e2322c0bf8df11a9a073c04089a91022120c42142138002244c430891902a30a3c09dc6b30d421774492839d1245045e351891e81230004493891906a20a4c1598043124e0acc47588b517661d9c645867680f7000437d892880c7000404186a50002018c1a9813b0df6251a031c00100f604ec1ad835906fe0494703809100c614ec5a189c51326222451d87a91096366c68a86751a46347c69040638122000403d813b06b2045c08286c306fe04947038351123224840dd85210d9e214442787af0ffe134c7808bab055223ac0218917119222d4302817f1a9a20440318c748277243429d893e8123000403d8090822f24a429d89fc812304941bf8e07092e095c045853b0b7627f2045c6f9125101ee13b800106fe0494703807b01070014486407b80020d641ad86fb134622644ea8929168628ec3d4884b04f1000e4e08090800301ec04180030d7e1b0434c800106a2045c045835506ae0c445f682f30cf22ecc5bf82f71c8e03fc5bd87db07c620d452d8d9b1a2a19d436786cd0a2a)) (q (ReplayFast.packedGroup 6 0x126423f838f13721e943d387a90f5a1e5c3b18a3f0eae1ffc073816d09462a6c2b88149031a1404038802b075e1534236807b06e6316c0828069029a042c25984f5083619a4209410b915a154c3df812e80f706bc000838f0f561ae449481671cca0bd437781050432197c03d8249053502de05c8125016d0366092802901721bd405bcb3d016d02e60c880ef035e00041c687a70f521eb43b18a3f02161d5c3ff8a0f036e27f41478793026a289c29180b902fe03fc06c8a411756128c494838d0f4e1d8c0b680210f4a268c44c8059175e1cc458f82f912121ed4389810504320ef40f781dc836f00040d7838d0f4e1bd47018a12832303bc0d7800104de251c1c687a70f521eb43b18a3f0eae1ffc0858a0f036e1bd44fe8793026a2a6c2918d59017205fc0c8816d1756128c280855300561efa085c6f30dfe042a147c9fd01de000408587a719ed09c635189f4836f06bc00081b7035e00042c68a12836f1a942c6894883531aac4f9412787d209c2023c1af00021632014c125008e02cc023826f06220c2c000849706fe049449488e71132226c4ea825b05c202dc1a1896f00521c344fe86790376148455486cf0a9a2144425884f0f5e2cec3ff838f0ae20ac4155846d05c6015c10681b7140a27cc3ee85510766349a014c125008e0c2c188825b016e24a447382e1066204141a1896f1346275444c80010ace3abc0938d4f0c6606a436688510ef600a212dc9291cc2239a0dbce47062a0274248811b0c62038427c816f02e203c2014c2e3005207ac1248274808f0014023413b84b627ca023c047000206dc37886f50de624a4490892703760e3435287a9121a2a6409d892884e3123c2b0887e836f011c00081b704e2330428486f111cd0a2e37c88e484f31a944a242719cc2011a0dbc6f5008f011c0db8257800a24aa0dbc04704e2011c0db86fb0dfe001448c8861122624a4493813b000220fc41a87af14b6095a139c66d00c506de02381b70df609c60c78914836f20e40c4c6a50105021e00288c880ef001448f4047836e23a402380771a72242c1388965134e227c44e86f914220acc0c489ff03763c043d387ab0eee28fc402876f02560fb452c8a070c5e0b8c0f586bb1c3609d406a8a0d0496021c617822917661cc407f838918b62fec07980af00b104ae4dd84b91cdd011e0db80770df627fc0dd8949134e276400086f914220e343d387a90f5a20143e187ff0d56147c4fa8bcb137611cc5d58517025616bc52c8a070bbe0ecc5eb83f70c423514023427199961b0c1b9836084c326741fc425186e60bd20dbc1b700ed076662182b316cd06de00082e106be1bec68d86f90f0a27ea0c4c6fb00ed021e6e48cde80ef0b840ec8077000223a4509833112ca0d0c48586a313ea021c50882b307161ea454c86a10d6628342f185dd0f1d021e44f8e4713ea0c5404e80af05821bfc4ff81bb13b20ba41c687a50f521e5c3ab86a106360c74506824903122a04516407785a20004130808711a2216446b85db106620fc41a87970f5e296c1c6838b035206dc09f8077116a23341488a34810f0984351834306620984000827304e209443c2808713e109461bf8d1d11e623e442e825117da1a8435989031c8e24142e7820d0af9021e000827119961e1444a89d1133e391c18a80af010e1b3452c8c4284e7332c0c782730dfe27ac7238315015e346c0c78889138a264c04386cd0c7229644fb408780022114428884b0f2e1ebc59d838d0716338c04342738662063c37f895a84c30004473835f13fa0d0c1308908810f0aac32a80870635098637f8785141d07660ec826104e609de35288ca84e709dc1a186ff04e509de0c78c3284e7000435288ed0f0a2512138c8ef0f0a2582136ca650d990986473833106862424000810506be251c5b68eae84b71aac4a34257871a0e2c0d4813e84a3000441f88350f5e296c1c58ce3027d084e3548a0a83b3284c0e4c6a51291063e000835e83071a94473413f9a2a19d4691412792120acc757407780ee19d42c7410b942637744fe40e7835e03bc0b440998dea1592003cd8100aa0262000c005000e0c440008d93125100060928001000e02dc137838107060c441a88e6105c20ccc1a2810512de0d541ab86f100f7239c5d98a0b027e1a9c29182f50442391c07788991346275410c82f701fe0bcc4f9810b062a007c05787210fee1bcc507807b0ff2200c3fd872d0ed228fc097816d1496128c53f83f503ba09c465d407b8a4603bc54d8bab0aa629fc280807b025d02de05986488133221c2a940438b0e1a7a020c3531291001e00380410086023c3788040811702dc53f40438d46010a040c617054619da021c04306a212cc378812680870d4402186f10dea251c4fe8353020a399419981490102239c12c8474810306ec077879300f7189c0bf406388720722021c1090115010600386a3000224ac4ec889d000e12cc1a88a1300c60bdc07f807b0d821afc0218cff06aa10ec37c8a11010206ec02088e901de1e4c29187550eae1d8c51f87a902da128c78080a105dd01060dd835706aa0d4417b80ff0002269c4ec889d02ce34e44858f0105661e9c3d487af17f61ddc3ab8041173e039c07982e303d609cc1278319049628f428b854f0a0502060008f0a80f7000450983511e1a159c0c140638002) (ReplayFast.packedGroup 6 0x180c2c8859313720ed40f7826b0e2a038c0b64071804601c441c40b581da0b5c51d87a9016e02d467b40719212239c5098947041a01c430f8633141e2eb41094071921206bc038812b85662d82038c20d035e251c00089e7141e17e475785290daa214442787af0ffe33dc1a88353020a15ac2a68c5500f6226c03886ef184e1a2c19585ad07a605846f1407b8d322a42038c15d0afe192c4e7869e804701ec378807b004600041bf81250256242c37c890700e2240c316812b121604941bf8001004601ec03889030df624040dd86f9120e035c17482e30d9a07ac42887af1c3e0e341a8878680e323f42fe8a59156635b45e187e7091a391c223848d02aa004c056825d00e2150c29a898c825701ec011812b025e1be46218a110c5e281a0adc9e90c722782097c61f0bfa296454e86f90df604bc5f98ab302b61a6436086bf1bc6168a0adc16706fe056c0c086331e02189431a89d9134e26ec3d687ff02f9060644b801d091a05547238875015a097403885430a6a33ea097c001025e27a2095c07b004606045f986f9032207b40ee81bb05c607ac0ca8f010f4e1eac52d876f0255065650189b7032a214442587af158e0e3405e8351078907b637d89ff13ee16ec15986cd10a2212c3d78791158e0e2c53b8351124239ac42941dd800a245c4938923036f3c046a884b882571b3409541958d9a28420c8c6f90df62fcc1bf81250bfa296455988831ada329c5e1818d111620b40ad848d02aa1b0c36086bf1c8e02b412f8cd10a8601c20c6c0050319039e4dd80e71419063e1d283a313023a5c4cd418d922e249c492847305663c042ec8d5282b7222c416848d02aa21d472380ad04ba01c42a1853519a101c624684af1bc6056c438834b00e1060603d800113d21be403d800106fe279472586fb16c6277a097c0010df22b0c06c89e480f7242403d8e61125204bc50286f513fa07d416a8a3b0f523c04176412f8002279c2a286b90d92268c4ea81670de6283c37a89fd1e021eb43ff812f0c3e189431a817d13721e2c2ff8aca82fb06ec0008d81175613f438d87eb0a5d04be4fe800113ce39844948f010f561dbc3d38a3705661514092812f02fa0b540f5835d09620db46f483c70b4a26e42e78c3c82fb1e2c27b412f8912116478889b91416039e23985d90d1101ee0118909142620e400089e711360b84171884700ae0834502863901ce1b0435f89330a8601ea073c1550002279c34f807b0a2a14f42a1853502e61b4c4fe8019159221440dd861502361ebc1c6856503f101ee50281eb0b2a12ba011c0230de2008c484807b107102e60fa8a6680f71bd44fe800113ce059c36488d9128e1ae41a386f30db6283c78087ab0ede1aac4f98e8f164612bc26589b9097228146f4859b15a1008e011807b017223b44a481e101b318cc07340b981b2008c03d80b901ad042e26980a10efd0366011807b0172095c06c810b03760e343d38a5b1bc200144c8410b80020396002891c81b3036407240e785662d8a06cc0e70d5627044c7891f110a0362073c4cd0df2072c28a80e7021636943d3410b924e267c4e8889501b1039e78084d3124e267c4e888950169039600089bd1102262c48e80d9816a02da05cc1bb0172036448586f9071a241c3d38a5b0eba399a06cc001017206ec06c89e90df22fcc50889bb08fe1aac28a846681b302e40dd838d0f4e296c52c86cd0df2310a05cc3531cd2041203dc0231212251c509807b107102de26987a7146e296c16a82d71bbe07b40f980e51d4502d61ad835905621dfc53680b880f700044f381bb0ace049403d810506a60e343d38a5b016a2bf450240b586a606ec1c686ab00023a3c3d38a5b13ce02d47178a0e816b08342fc8c55016a1a7c2bd821280f7059c1bf86c306622f8402b820d0dda05645648a0506a2065431c838d0a2a369a011c02300f602da06bc00511d5030e0fa80bc81730b540f680c28047251c4fe8a131212008c0828b6d1d59008e00089fd13ce14f401181a5017220e2061c2d503e636d205cc331115102d634c869b0d82169442d89328047008c05a80b7820a16ec37d89ff127e2db448040b58002279c4a389fd0a7a1aac4f98e8f099212aa011c02300f739a400286fb1241008e4848a130d86008c159863307261e9c3bb883906622f840f5805704ea056457140238002279c41c89fd0a7a226c1988be10046015c1ba815900e30604061817c808f07ac221402b816a1fea014c62d0ed50006092802b016600a4023802b02ce067403d802b016e01c401483eb0de2148c00081af01de163424b812519b20e3435b87a70f521eb42798a3f0eae1ffc25181351c5a15c203dc02b000200a40d780710b1a1bc44ff404780e2011c015802901de06bc000858d0cae1bc405c404781ae00ac0238ba300f5035e05b8ef8817306bc4a489f51ab229341c640b7808e00ac5e5807b80e200ac01481af00021bc41c6858d00f627fc3d68e570a46035a03dc9b1031e26ea038c6fb0055011e37c802b805203bc0d7800100560c44023838d0d421a8c35287a70f5232f451f87571532127c3c981350d6603fc2e783f500e201ec61789f880f71bd450689f5137613444cc407192921bd449f402b805203bc0d78001092e049444d89d503220ba405c830b125203644fe8523016e1bcc5d78a0f12de))) (q (q (ReplayFast.packedGroup 6 0xb143d387a914b61f0c3ae8923041217f41ce82431b2e2492057c6f9124e1bec4908bf3122e11cc0dd813101aa0e3444787a70aa2296c3ae8923073a02bc49282af0cca176423440d582621be449386fb12422fcc48b84730376244c430835506ae02bc491875d0c5a177c23b884f1a6a1ffc32f8bab1b021454292854d0c261bbc3308699115e1ad42e28924815f059c5f9891710c624644308001024a08242fe839d1b222adc559892510223a1c2ec83e101aa055411282f7015a03fc05782c50e82090c3a6805101fa00bc13041318df2249c37d892117e6245c23981bb0262248c3ae88510e5a054a098cbf3122e218c09282090bfa0e746c88ab7156624944088e8702aa089417b80ad01fe0b1409882430eb2014468740e7824a1b0c6a48373163e039c4958921122e249c0cc88c9198221c4193852904fe09f40848bab0486200c3968d7a81831be45f986fb096613342448d6d1b2204a46a5854d0a6e24ac2508921124e248c23980c0821318142fe8108817b02f43d3412f8252352a093c03301da001c0938deb025d055e2948baa825f26444864127824a047e2668b191ada3644094811e8213248c080c10b122d03b600080071bd60392073c6c306e62c7c19a8f08817b296c60140b583b61c3a019c0071bd620e2011c353080d001e01180330df6330437c86f10202001c0ce8bf302ae039c09780bd01da04242c480b481db242c48088f711d614a40768577175502d600082b307261e9c3d487ad14b61d5c3e187ff024e02d40c6818f19ce289c4fa8a0d137624ac3128a2507c237cc3e68e970f6e0efa093ce2f1e19039e0198007004604040ab8bf3033a1bec3788a5902ba02f409386fb0de2039c777415d8df21bc450885bb11ca241c50489b71cb6310c2948e7682af06745f986fb0de213342448d910a6e04bc05e81270213039c08483ce825f1be4095c005124d049e4858903120223dc085c62d1b0d0426446892081cf0acc78087ab0ede02d4503862f01cd02f605e88de820300cc37880230002236c47e803313d21be456189e5016b14a408440338046242447381af006627cc05a86f50de627f45078f010f5a1ffc5128a2710723c043d387770566268c4ea889905c20ccc08282e303d6015c10680d5140a18bc47d827b0496093c0398a3c816b00cc011800113ce001c1bf81251072226c1708bc3069e0dbc58f819910e2211c12e8619193901c611483288067008c47381af121200044f38007091200cc35c86f50de627f45078f0105661ea43d587ad0eae1dbc3ff80b5125203b444687bd140a07ac7888071099604c44dc83e90c9902d63798a0f0dea27f400089e712120b8436c81cb099626e425c8a59140901c62448c291372040451040338002279c24488e7035e24241bf8a13006619e415986330e1a0e4c26487a714b636dc36a405386e62dfa019ca1311ce0dfc5078eaf0a5200cc44d82e1069e391c18a8373059a0bd40ab823305c500ce6158928800f00cc37880330046000444c89d51346279c484894711ce0bb415986f513fa3c043d4875700a624a407687bd111a35640f58a0513e6001c08589b8800f3c043d487571ab21eb43ff87ab035e2eac513851b000d014e4a381a9128e1bd44fe80711e021eac3b787a7100a00044f3848900a6281431784b91372132c0938a0b0ba202d2093c4cb09120f9453d40538002279c35c820d00a6042e22c8101878e151a029c00113ce12244fe8f010f5a1ffc0d7812513722eac28a8c05079a1a7c43a857b024e24ca003cd81056604d40988ce1000e014c080855306b21fc43f787150f8a086c1268663053501c60d485cf1e021eac3b787a7100a00044f3848900e2281431784b91372132c05acd8b095901c62f682128067008c0388033016a02f4085890b1e021eac3b7800113d22fcc4dd84b9140e17f46b68e28821714a408488ed0a52042447c88f310ba000447e81bb17e623dc5d588030ff61ebc52d810b19ed04263198e9a817b000446d88e9118e18cc1598f010f561dbc5f988d508e612e4344868511c2173c2ec865f110630d447140b5816a3c2c05e86fb120102f631980bc816b1bec46f403380e200cc37c8a10806701c4019808b8df2241a019c0710b76022c08481e10a5206ec00080b50df2310c4f28895133e274450186d5108a21444278ab10f5e1cb43ff82b105561adc6ab87210e821334271881d1cfa36bc4f889b708de153c6ac80330a9203ac071821f1c6102d637c8895133e274452c80b5124d042630086050bfa17d44a2899f13a2280c4db80330509022e011828a80e3008c48488e7142601c4502808b0c7202f60d7812a8117284c0388a05121218e401188e7128e283c75785290daa214442787af0ffe33dc1a88353020a1b0c0458a0b0cde02de377854d1b5d022e4a380231212284c0388a051d5e239c31c85290daa21443d78cf706a604140d78ab105560ac444c89d51aae1cac3eb83510e3a213c3ff884b158e1da439682a9141e268c00081250b5e02dc01980bd0212356409980eb011502f64dc86c3141e279c4f98e8f09961a7c05e86ef098219b4549858703ce0caa05ec54d0dc615b4236847d0d2e10ec308865c806718e429486d510962b1c428872d035e2ac415582b10baa02f401983870b2207bc1f98b73026502de4d188990b9e) (ReplayFast.packedGroup 6 0x445f84d700ca027472382e10216159c36485210e1a0b340a98a0103b6241431c86d510962cec0ee81cb03b2043458f834e83bb224c38b8a291369076e0a98a010a420d0c49c88e3136a39ec54141d9833a072a085c10b0df627e2085c10b13c61bf40ec410b8de21abc00388e3141a2fcc4da87cf117e2964500810b14121c24059803312f107664bc8001117e1bc450681d794b228042908ba50df226d476b8a088397385c0ff87f4833b043408c84d683331abc0a188be832b01ac2fb823e821f124408784c2832314a45f141719b4612b40068170831f139c58c418d87920f046e24117800a045a0c3c2b30d66304434441819b9620d20bece2b119d05de19888ce82e7139c6c8416f82de25c443788470de225fc437816f12e22ab44bb8dab0c5a2aac2e784e71c2505c601b807a82df39440b780a902de17f40b883e70d9205bc16989790af617140b7857b092e0b8410688f50b52169402f83d10502090a0b8c10302df2e944bb816f02e21c144bf417192ee25ac0b784ed0e0e18b43ae884b158e37b46c1897882df25ac1d989750de225fc290849b1676212c366862d0e1505760928143816600ca098c6c50d3d04b612f81e8824706d41c9412185ea2d2462d41038bf62e82078c0051221031e11081f0818317c45a640bd8a522d1c0608263062202f426982930a5206ec3598c031bf22144427846103261cb43ff8cf50ae202fc33f8a3481830c4405e84d3052614a40dd80c105621a8c3528c031bf22114428846103261e5c396876919ea1d145af87f30aa6140418f826502d503061a886a10d4a1e1a015c1b50a4600ac5d540bb899e315a051c97712fe2bf4478407b8246050a003c07b1996001c42384ae80870854051400799960b8c03d800704061674406848d0175001e171803b05c20cc403d80c117e60b8c1708347199601ec69880c7078203c44068e47000e211c0aa84ab0b4202b426584e5081e13742058103045208bc02180d302e22b240c082f10032094c386410385f209040cc812c81e30f0466582e3002e04c40ef810306f6316c17c8489094a0b2409040c785c600ec170833100f6030601c83d908561134003817c817712bc22382350d3d028e10183aa80f701ec665884680f70b840b983430a8614d429e8d3102ce01ec52c80bb001a005c0aa801915921afc21a811b05c61a7c02186150dde03c425383d91632028a05dc0bb0d7e1a7c2c28e1719960eb205dc515057633444d289330022006c4c685b90d9e213437c8bf30ede007425c87d480f7150c29a85151a62059c0ae80bb088e006403182bb0022006c06083a9194e05bc2e7820d00f502ee29a85430d5e05dc0bc8e170176005c00c86bf05c6031c25380a2817705e405d8187157e018a0c3c7f50ba61fa205dc6bf017600442dc85d30fe905e62e784350032018c008801b0b721a641d485dd181a05e20bbcd310a2a14d42a1815d02ce05dc21a801900c60aec008843900361b3c1d3884b10822a6435186b31c2a0c44267882482ef1abc0bb82e3014712b417081730a8614f42a28d3102060e7c01d8ccb01460e9c5648e47023602b41f5828d0e1905de2a28d310a2a14d42a1815d0d5e129c0b78cff0d7e1a7c2c282e30d76031e17081730a7a34c40aa8ac901e2046c02180c682df1abc367884b0d4213fc54c84cf0d660c4445f415d934a10d462840c78a6a14f406341038176078a078c37b0026123462d84af095a03c4081811b159205cc170410385c2150c29a8019091a14f417181eb086a15141a88d3102e62b2408684f702ba040c4bf8dab12ee387c4bc410381661abc1a180af118a228c0ec88c081e31234257853d0a8a12b40098d31000e138c386848505c205dc07840c78dde15142a182730e19028e0518155074d001e69882e11c8e332c1718347068605bc0ba8103145e211c0f5820b03fe12ac2578137075e2b240aa80070236075c27b80cd018e10341e0824105e208a4021870d0302094c00c41818d82144a021c5650a1610dc02140078d5e138c37c80b30302001c45888c51176228c45e8e75118106064bf896b12f623c44bb86330eba177c404859882fb05ec5bd82f705f2332c62d822f0462034a0aec6f909ed056e0ad816505f600341ec415b891a122c0b24153841a17e4121413183be0bd2084c1870dcd03f60738033021223b400286a118ae24344a18489026224d407e86ff09922ad44a288cb0566178c67e40fd8d5e0dfc386893f0be203f435985e1128208342bd8c5500f61a7a098c489099617dc1f288d3097e158425684ab08a632fa07ec83f0f5e2e4c26982ab056206ec49b8865126220d441e8a5b0ffe04c407e892c82630d4449b8865062e2d7c0c98a7d11960cc45f08259082d049e1ad8d0281db38bc09540e7800223f44f481091276039c4ef8005123a00cc00089e901da1b3452c815a81cf0004084893b0dfe000401988fd13ca18cc1bf8e4b0d9a21443d780e707150426352803281fb338c1bc40ed800221443d78b9301cf0d44350895081ab1a8c4ee403380661bc405740c1895a13ec25540af800a00cc0768007024a049c37d8bf30df203045e183e701ce04146f5892b123e248448b8927037611cc06a80af033a232449285290212361c1f08bab0c3e18b43fe89230f86082411585ac81ab218c1a88c5b071a)) (q (ReplayFast.packedGroup 6 0x1a8410d432f821a2c7a143c06509ad08463018dda833f2df41434143922a37ac0cf86c9000a24840a189fd065e22ec19a8975062200044ef835f04221b2400380fc86bf0cbc45d833512ea0014490835f028627f4188819f0d92094407e435f800a24841af814313fa08a461943358e020014490833513f60dbc0cf814313fa2fb410689f686df0cd40f5819f000a24840a189fd13f62404319820d13ee1ac436643658d420d861b482ce865f0014490814313fa0cbc6194359899e0ce2197c0051242050c4fe8359065e0be21acc00512420d64114435f800a24841acc1430d4227f21a5c071058201ac1f3433b88a6113c20d41e589ce0ce20a1c2e3028622ec0cf81eb041a27dc2dd81e505fa26c414d86bd13bd079610689f7033e394c2dd400b8dba1a7c246800b156d050e71c81250d5e050a0cfc19f1e1a27f2087c235021d067e619800512420cd40cf81e5021a1a841504335800a0b8c490432f822a0cea0cfc005124227fc0cf8baf1201067e19a819f13ee1774197897511760d7c4ff80051cc224820cfc335065e25d445d800113be001449089ff041a0cec1a5819f08b226c42f1835912020d7c1a382e486bf33045de4359868a1ae4328434b800a248410689ff0c861a8417d433b8d4627aa19bc21b03d90cd667889fe865f1bdc4ff429784520adc246829686530c345c641a786ae069c1c6431f84520652152c227015901560958489099a14da021c0550549002e0058042831b002c0c641218016048218cc00b10190c5e005880e862b002c38c42d98016211a164c00b05b103a600580e8830b002c0c2414180160502160c00b05910a4600582908333002c1604161801605820c7c00b074d056e00583ac82af002c579415380160eaa09fc00b15d904de0058c5a8167002c24340ad801602b2057c00b15d100fe26584be8057002c6744015801600ac00a882a805704940158823016600fc015c00b075610a421983a9062200ac41a8a5b001600044178c7b026d00ae35986a50d422064173802a807f1b2405740158d7233a2009c603090a2c0a005c00b0d5204fa005c157002a002c009815b105a054c10b818f102600fc0cc882482a7054c44d41798b5e1f02040c5af010100ae0bc802a85fb101401542fb8f1a00aa0cac19500550306060802a85e710d4015407180e200aa177c98900550bb6208802a85cf329c01542df873a00aa074c0e900550b7616e802a804b009401542d78b5e13fa16aca9500550b3e5d9802a859b16bc77342c98b1600aa161cc01005500d601a802a8013002401542b79e2200aa151c7b9005506e60dc802a854330bc0154283850600aa14dc87b00550a5e5b5802a852b360c015429197fe00aa147cc1900550a2e63f802a850b23d401542818bce00aa13fccb3005509f65d1802a84f7357401542759b5200aa139cb0700550996658802a84c3234c015425997d200aa129cbf7005509365ac802a844f089c0154223844600aa11ac3e5005508b6335802a8457160c0154229845200aa10fc5e90055086e2f8802a843317b401542178bea00aa10ac5f70055084e2f9802a840717ac01541f98bde00aa0f9c5af0fa107c62d7822c83db172c01541e78b8e00aa0f1c5c9005507862e2802a83bf19bc01541dd8b8200aa0edc5b70055075e2df802a83a316bc52841ab8b0200aa052c57b0055026e2d783ea811b16bc303404d8b5e0fa2024ca2d005500fe0a9889b002a004c0058813112e04fc052809b009a0124439887d007e2aac120823f0de220bc16781eb040a227c43182ff098a02320ccc15302ba226a0c7c1530dfa226a0b8c6331af1056e0a986fb1135055e0a986f91135054e352813f9996219a02ec05d08c902363d4884b1aae04fc046414b836a055a094c05f042d034e24484cf095500ae0158005124902366cd8d150cea36ea015c02b1126023450581530296283406986fb09ce2aac4fc8aad0df22804504875d109e1ffc58c8129108e26d40ad846b097e12ac23981470a9a14540d2856c82b7139c0c7884702e1034e0698979011a06645054153811a282c0a986f11419054e4f1808d1416034c4bc8001117e1bec0eb89f8829702343788a0a825f04bc6b6410b83562682069c08d14160dfc01582de811b00ac35289428077052c18e402b821613fc0ad88bf0076278c01582e11a620cfc4718b3d141900ee0158153007613244fc802b1a62238c294815b117e06c426583e915521534738836916fe385c3fa403b891200ac698889305c20b8c25684ab067600ec229808d01a6046c0ff880c81a70bdc5508365072a0e5c1f483ff0806034a0adc02b11262e0c1b2811503a1054e506833f05c100ae01589f90dea25e40ad89e3000222fc0a989790216056c4f18001117e076c1b98b8309fd076e17081d99bd60d3a0adc15b00561bd44fc415383b20b8a015c02b13c6054c0adc15b05c5072e18880bd817a101a0adc007041a08140ff820b0fea0b84246834f163e327406e87c110e1054e4bc802b13c6001c471810b1416224c5d786f30d72241450482e114b2211c1718e171d9e1b6450f869f095612bc0ff8bbb075a161c45f810d159210b421b84e51612056a015c979000222fc26b806502a6283473086f311c628241718001117e042c50581cb041a0cdc500802b136a136414a415392f2) (ReplayFast.packedGroup 6 0xa240618e5511fe25cc033810313da004c33485cf045200247688e47059e094412f80cb01d2045a065c3510506197c37586d110521ebc1c5830d123e385c0d181e90055030e06182291da20a1c26b8c4b0d1a031c40040c38d42019e03384d680fb12e45728e8280cf004c4f9860113e219a45ef89af042e040c4f6828912e6019403388ff0c5e01f446e81c701862b1c41084b9074a051a061c0c31bda247c4ee80fb06d501f64f889ed11fe25cc1c484b9103e296c378819113e9019e032809d13e619a45ef80c700ce081c03e406793e618044f889af13da0a244b988011da208cc0ce88dd0196019c171891e819720044ee80fb1c09019e03383888027004c022c0cb135e040c4f686a113e601143788aab13ea277475f83888197135c032809d020627b4144897304520d2c1398ed1048227c417681a302e5004e26b801313e201ac08189ed051225cc0a58229032a3b4406582410346303c0b9c2c5123e27cc19488fe8297026c5ef82d68027135c0908013013608a2081c14b00d60b74081842882970f9c173814b0442080426b83990bfa0b5a0a5c3e705ce26bc1448973084a200435089f302e6103c37c89dd0de227c44fa8dc3109e1ffc0a5819d11b910a635089f2884b385c03b441f923e23744f688ff01f21c9a144c289083e0d82211cac114de26e2210c06b0786051220fc3650d4e1bf44f9410b925226e450289e71212239c07c810a854f1a84351822916e227c2025c2e705ba024c15082cf07ce0194153804a82a712340a9432d85620aac1114177883e0cb40bb441f9a7a252a20ec06b09ca051a1b1c22906c50a7e2ff8af6852f08a415b809304320a5c625848d053e066415e828b1c99104e31c86d4882308341e380a50b510b061148c4b058108b62f08bd682ab086c1164119821a04640aa80ac881f0e946c842dd8542043416e41cf839e02b2205c09316550d561aa8378845b06ac116822903cd101e0ae89e6880b12e46a8838e800705340a7800288071a8416743ff840a08a410d8a7287fb1a8411443f98dca1a5a1fbc54d007f122401f40599a8201621fac36d1ab50fbe3198a3887d7034c542807a8043008421f807887d3197c0f04003800628f21f1c0030a910e0e001877e86f3000c55e4371800633321a2c0030f890cfe00187d285e7000c39042d580061d02126c0030e55088e001871c812f000c5b940958006292a049c22905a9002e28785110d3d000e19f89ab0446276400589bd049a0bcc4ea86a10846024c04b8095083a10843518003046a1a9449b800b137a0f141a2839d19220f8a19fc2f313aa002c4de84230842107404b809501260cfc35186a5000624dc1ce896d000222cc1e48246867f0bcc4ea800b137a088c4ec83790ff628fc29080051232108c210841d012e0254049846108ba1a845148aa71a16187c052820d04321692179c6af0446276400589bd07d209362908da11a25002e19f82f313aa001448c84230842107404b809501260e0c685824d014a087c1b883e703c2002c35b437185e60dc44ea424d85e627540028919049a088c4ec84230842107404b8095012611843548937000e1bf440a8df912d90e0e19f89ab07d60e0c4e843eb84462764231845d15450e0e17986f913a90cfe1798bf313a90bce12684230842107404b80950126001435086a5123224dc0038815044627642308df906c225b213dc4cb06da08d413d8c630319093611189d907d2108c210841d012e0254049846308ba0eac4e8833f049a1a84351800309120e0c1798e8d13910bce24482f3014a1f1a126c3e90846108420e8097012a024c2ee8d0b000a24641f485d70bc609321f4c38913a90d162118421083a025c04a80930d460d12126c24d13550cfe1cb83cd067d0936106824c87cb080c0528b32870712a41dc83cf05e60e0a01fc235007d088e1f286a104450d161de80028447088c1fa433f87d22752111c3ef1166088c4d5800512320fac1998953067e25b41a288f907ca0acc2f18cef10521ebc22d893704522dc41f443ef8846024c04b8095083a108411189ab000a24641f58347102a0cfc4b6834511f206bc1f786f313a2178c5de43ef800a24641f5833f12da05744ea43eb800a0b8448c43e392da00044594223842a0f8c4b683e507d626f400088b307de13641f441e38456088c0f143ef87d60fbc4de43f58de627421f7c3e312da000445983e50846108420e8097012a024c35180030d4a091c49b43eb87ca0fac2118421083a025c04a80930d46000c11a8489151e09842558505031a12b21f5c4cb07d31a8c4e043e58de227521f1c37f19c90bfe17f8c0a824f0c14093410f89b2043a0eac56703a90f862b3854a87a7159c27b41d38ace1c320a1c1d30285070e0e1814287a315d40a143cf8a62050a1e6c4c902850f2626a8142878b13440a143c389d6050a1e0c55f02850efe2ad8142877b15740a143b98a72050a1d6c53f02850eae37f8142875314f40a141cf839e050a1d3c4e102850e96276814287471bd40a1439d8e06050a1cbc4df02850e56382814287131bec0a1438589ba050a1c1c01b003200443e541e3846a078a1c0c20905f50de62908d1286ef13a40a143759c9627921b8c4cd052902fe2b8856b017e184a1b7c46f0a4a15c21afc61f04c909d660b8274857b0b1415e80ac866b)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2a065c0cb06022292065c2d1060231dc46140c9844e08e2062c013128d030e1138c12816b12241e684aa805f0eec01780270269026600282b8812b187c2cf859b07d21a0200bc01718e6001447582e30cce005c35086a304521e22047c21503c502362bf829e811713941b5405b835604c200bc90900b61bf400b88f08113198469d405b80b6228a033c53316a5016e484805b00ce18042fe89071206393c70f81eb05c6035a033c9090de2242c044805b1212019c37c8aab120e23f475f862d0ba2148447b86d510962134563876f0c36386a044c90900b6240c05482cc80b7242402d890305da02a4763405b9212016c17e88f680b7242414d88fd00ce016c4858ebf0115019e1c4890880b71bc4484401782ba2422009c83900260da400b8ca30155005e370801680270024461897d002624a4171806700b625f400488c3002624a4128800113ce0b840038205041a015c105834f170e12346d183d30745019e00488c312fa004c49482211c2e0b8c00a8aeb040a0024461897d0002279c009892905c2001c00b820d00ae123402f834f163e327406e817910e1017e24680070d723b3c34f81d1086e18540b18ac905e2046c04c86ee80b70024461897d002624a4723800113ce0b84003805b002e094462580ad00d208e41208205041a015c1a7848d0d721a7c0e8842d0db2168202dc0170012230c154805b1372019c4be80010026279c494805f000e04847238c4b05ea239c50782bd015a0d440d78909019203440448a050c5e174417181eb046e015c5c3809b082a0ebc5318598811317fc1068e4c80cf005c0578d17023a0b5a02dc83900b602bc02f8c4a80b70024461897d002624a402f8c4b00b60664507405f845e0b8a02dc009118625f400989290552312c15e8a5912fa002446180131252094400089e7000e0b841a7890905ea0d4400b85d9140a18bc02d40178012230c11480170cf20d844be80010026279c494800705420b3c1708c4b1c8e09441a8806705520af4484834f0d720a5c502862f0112017c4dc4089842a393402b80df004a2c9c20086e503d9019e16781370452019c4dc82151839019e461897d0002279c170822904a2001c0ec88c312fa00044f382cf06a22ebc24c86b912120a5c502862f00bf177c02dca15074500f61e683f48067002c2894017941e086c11488391896066411d8057170e01c409083e680270c2c01940098012283c047800d8452086c53884d68013003c04a800900ae019a004c013001e12cc0068e47002e023c11481951da20f9c0048822802f0cbc1e58250801308ac004812c801b135c00784b3002602341f389b900be2424047822905ce09cc11c8a050b9e0334062800d0856005c24b83d50079005e317805f051225f44f38e1700b600f402283a7075e07d457384b8801b017c04782290472031400784b3011a0f9c0048011001a39644f3400d801a0274047822904a2059400784b3002602341f38009002224241738a0500be08e406682730b9e26e424b80171c2e01140fa810b075a022200bc013121218bc144897d0566114475f8cbb04b6284a009c0170026208c70b80668027003c0098ed0812b12cc76882d70451005e1438016811f003c25982d6811b003c25982d7063d005e00b82210af2135a042cced11d101f63098a9a80cf0014022c045001e1a9c176404d8d46003a022c08f001d00ae38a80f70129007e61f8dc280271a9c114400f801e045403e84d9002601341504013801e019c00f8b87044a004a00fc00f022a01f426d8af5003e0214411401f801e045401584c7010a017c00f80670a9a003c03e84cf09b2136c03b8351008a04544dc89e7163e04dc082826911ce06d454d87fb147e200c70b89e71132268c4948b9701f2148c3c8879d0ed20b6c0b6817f029a0c6c13380b48057003c03e84db022a2bd434d84910056385c41c8085801e0ff45b8407d848e003a03bc067001e04541e48b71044a08a403b8197015a10840d0804d192101de03281430289019e5c1800e809300144914045801e0a24078811515ea0a2415082f905ee089412384d9009a004c70b881280270454248811901c239c40cd850d163e058a007c1030092004c0228221050e312c21483af13da0b244f8800f0de227d2024c04504422dfc11586e50505011600983af020627b414489730092098c0228ed1050e0c6411c823f0552173c334807713e2019c004821713e6391c17a825d019603a448f81f51061019e0228ed1050e004c18c807713e208fc024810313da0a244b98067135e0234171891f00fa0e2203bc23f0d2608e2033c013008a3b441438319047e08e42068147027e0bd2022c013008a10940c7404584520124131801302060034086832f033a135c584806500ee10ac0b18045159227741ed831513e20b8c20f4045845208cc0228ba105ad012600983af020627b4144897311fe0124086832f1da2067426b8e4705ee01941628077085a1154042844d00ce29a40f58233040a0d3437883f9123e27cc3cd883080ef00341ec830307b9019e2168455010a067a024c8ff00260a1c18c818f009208e434682bd026e201a024c8ff050e01244f8822900260ebc08189ed001e019c4fa400f8ba218b40074067975e01da024c313058e27cc35080488027004c06189f1066a019a061c0670d42) (ReplayFast.packedGroup 6 0x8a4190802d052e2d241cc88e111aa07ac2f0884882c301dc46d82e1010a04b4472821b00be1b240c188cb04520a840aa82c103be0aec0f381ed06da12ec4b1412d91ca02a447381f104ed02160a280850d920b8405488e700be04b413b408594b223840b088cf0152239c17080850c5e0acc35288cb059e08a41a8817d0f5220847618683026a197c7688b7101d20a0a0becac71b8d058603b88db0152239c2e785dd0bc6238420888d4825b02a4473807711b60b8419988e9031e18cc16783211c5e0a5c42588e1158e17746e34077825a23a403b8161114203e40be41618306232c054804d11cd01de05488e704ee01dc4508001073a233a03bc0a911ce1a8c03b415f842a01ac047810f02ad01760af816103c60174056412d8152239c13b80a911ce04b400288c919e6000402688a0825b04b437b88ce825b04b405488e700021ae445086f311ca063436d86a511960b84107822909ae0b7c46485071da223841868208831b02a447386b90de623940c686a5041f04b424b8001114202a447388cb05c208a426b800f05be232476884b311c20c3424a8209971a094c104418d8152239c09686f30002228413b8437085608a426b82df1da20274032818d018e08260de87ec830702a40c1412d81521a8447340a981f2233c357815d114202a45f984e7000a0ce407d40a98152238407c88cf07121abc0ae88a111b604b45d288d4825b1be44728ebf0de223a2054c6fd0bfa1be447286af119e057445080a9081e2e9455586f111aa0f9c46d88e908e6148408e82b30c661b545e2884d0bb21dbc42f812c823b051408e4207801e24f2102c8c5000227a2100c8c5116e14846204129916200044d6401b82520902008c01b002107f6497893b0002229a0fdcba5136505f6000817c83f32f2c4d9414382862782008c019002200544124143828625da00bc771002d07d62b4801683e30ffc00b40e784c6039a0f4c26306e9078e15e801683c30e0400b41d98546005a02ec05d002d031e06380168147098c05141d183fa005a0e7c281002d071622b80168387327c00b41bd8d1a005a0d8cbaf002d06b61d080168347322c00b41a197fa005a0cfc767002d067632380168337191400b418d84c619620a8c349002d02f6329801680bf098c1a74055840a005a00fc341002d00761a18016800f0074507801f017a063400e8a0f00be28440a888c1017a007c00388e506fe00140008311035e249c4f28055128a0b3c6a482e106a20c8400b8297188609b207ecd4901f906364bd836304f1016e1d382d9095a0ce4255805b079e063205ec01d0d42283a02fc01f000a3b3c493401f803a283c00f86a506ca251200fc97b03360074507801f033a09e400e8a0f000e23940cf88c1062202f4508801d141e001449382e30c3a017c08d81fa80bf2bac17182a100be0be20cfc01d054e283a00fc005003d066e002892703360b820cec9e512f600040a888c0833700144938deb000e33c41a740078256001c698897a800f0544460801d141e00044f2800704f1054600e8a0f00aa0a9c4a2405582a200760cd897b0d5e0574460801d13ca0154711829a803b1abc0cd897b02ba23045d289b70712067400e801f94b2249a00ec01f0d5e066c4bd815d11822e944db838905da25140ce80a5042e395c29082ff11ca068424d83af0b52067c536801c8343395c3f18b3b0f22212c00e835f0da9067672b8e7f1405007e357819b071225ec0ae88c1174a26dc72b85211c4602a450183b3003d00760cd897b0d5e057446081eb0402083c533801d033a25120cfce571b860e220cdc37f1b550656114827480ab2f2c02a418f9a92005a0a0c0a7038a0502030c10f046a01ac10a808f00c2055a0bfcedf0add05ce62781350de2230a0b4c135114d059611482150731054e0fc827e826b1a8400288a50d4622e41148b870b6a0b8a085c11b054101c63508070811b1224246815307ce0a2c04640b188e618b41c3402183622ddc39487ff026a05b40b4856b0ae202c4010843f0a02042a070c0fb12521a940b2890d123a0004070416582ca173c07d89290d421a8c3528117121a05cc48b803f12aa132c2b08261135206341b3417381f624a42f085e31246249c0b7c0a5018105960b180fb0d6624a20b1c0fb12520c4445280fb12520c1c0a5c045121905166f580168287000445e413f917200044ee41378412005a094cb1d03e1047600280fa823305bc4554091812203ee08e88a501f62474273811881f71be4493811d114a03ec1c484730de224ac1f686fd12223afc29089230252005c1598633178a1b542ec884d0ede02a434283e70263197c09641298de224ac37c89270712047445280fb1d7e248c09480a9123d04a609483af0d4e1bc449586f9124e0e2408e88a501f63afc151892282531bc449586f9124e0e2408e88a501f63afc4918521092e11cc1f6849b0fbe1db43b780a90bfa082448f83e7085e04b413282850cbe187c09482a90d0903ee48b84ef01f5047637e811c825b029410f81e0823b1abc08e41218002229208ec15d12210466022890d0d520a52085c73d067d040e2948102819f10640678146820706d455840fb9632245a07cc0f90dfa239a07cccb704ed03de314863b0689038602288a481bf15c427e856e81af06b40de82d481a3070c0e740cd856a)) (q (ReplayFast.packedGroup 6 0x4344bb8111140a1a944a083690222100c5024111821a1bf44bb410d828a04e450286f914060acc088810d032a22f40d7826f07261e9c52d86f902ee280a0cac1450272281408883890de206d437c8a03140e14a40c8884f0ffe2eac0fd410d827204440a2810d13da003c50286f9140622f43788389140e310c6c381f8821b04e450286f9140604440a2810d0f4e296c0bbc38903221bc4503410d827228140a286f914060acc088810d117a06bc1c7835102871a9c167410d827228140a286f914060acc0888389036a0e3c1a882f7021a385c5bf87e88273313410481f10222050c45e81af027205145f880b50396281c0bb8bbd0de6280a0bbc6f30c7d050e09c80d303e104e609c83cf077216e40bb81f109121a7c35081aa8273044409c88bd0396050a09cc111028a0dfc0a186c90d4a250417182e102720cbc02f4143940e1b64170411186fe04440a18145041608341078a050df202545f98c43056626cc02c8397099a11cc1f38e790329083e10582e302721a843518229170e27b2105c11112820dfc0a186a5140a047c77841118416281417181110272109c779420b8d4a04444a04139841607fc3f4411185c6385c0ff87e9021a3b440888231027231a2106ca0702bb0574170420986fe01340a141978d4204b20b1c6a30d4a003c4a4411387920f0408941398272058c0cb411988de0462001c003063901060208964840b1a9449a42038c7e001c50285df137105fe07d891707a611cc259817e8187030c0c241f5859e25220f8c6a313d907a64dd8a0713d217841d98aee81fb004c07e41e3800204d20eac6f90cf20304000897c839b1b5c4bf41c781d222ac453830711850706324897e837b00444d241778d821afc2dc4167809a004a08dcb490159046631d852700ea0ec422540f785aa03dc2c840ff8bba1b42079c02912fa1a8c35080050d4a25cc488892f0542046c0df82e280db01b44bb40ef83be0cda04dc489079a0ef4260408189b2026a014c02901e101461b987c901020c92014c051005200d458c805880a301440148035099a138c1f38195053901460148035099a0b4a014c0f114b225dc17081450e1603bc679897f0146212c563802905c203bc6798977028a028c42787ff0e1604644bf805102ee25ac0de8d290a42084c4258b3b10a21dec42287e50c5e259c14a827d12e62fac24d80f3076e1aac49782e3054208a407f8c1703da0f7c20484b70482153c15481eb06e103be4bb805101de25ac0b381bd86ee0a52077c0ef0231059e08c8e2b1ca103be38583b315162b141ca897e80a301445e582d280a303bc385896b0bb205142fe820d1c721bc4239897f0c6614846c48bc510960aa43e182431a6a01442d983fa81df25ac0a2870b12ee18bc6f6880b14d62e6408c80ef0e1638e475f897f19e60b8200ec01d05c1017e0b3805e8337059c0ea417b82ce0f82016c17b0059007600e802c82a30544016418f838200b20bac175005905c60e6802c82c7071c016415f8a8a00b20aec3470059056619e802c826f150c016413182b200b2044c6230111036618880d880b30b6429b4027804e0162087c6c7092503a613780e8806b00d44b840e9925e364c184897c81cb215c4dc40d181a200b201dc3570075035644c86f91129031e32f8ca4817b02f40cd801081833884461409d8a8207d2049c0350002230c047c005006a00044528045031101961868162806b02744f386a1006900de198802c806b02744f380d500ca00dc10180e5014a08d4130808f006a1a7a01bc09d13ce2cac032810f01d226b4052809d13ce03040498229000e197c2f186b310761dbc01b83a3018d00de10c80a5026e076417d83d7006e187c68c823c821f0194052809d13ce0c1c49d8219051d03a604e89e7135a019410c80e9000e11cc2f186b310760964159813703b201dc17d40e9813a279c03280a501822caa072c09d13ce1b742058064813b0e2404e814501c9027678386f913ca18cc1bf81e90d5e01940ae88b71b2213bc75c89ad08e6027440f86890d0a1764098409d8df205c44f2406586fe2784032809d13ce1be44f281e91e0e0e240748e81135903a604e89e702ba2e9445b409d813a2caa073c10f01d2054a04ec09d000e0194351800f116e0c4437980e6813b019404e80c7060e24ec188804d116d031e07388b70d461a94007893a805f09343d9802f0301027603282b313c21774352809d116e0c4467c83a2813b013449d4065831e1a840c7815f116e2cac11484d71da2027403281bd018e20ba0c7c11d13cd057e203815f13d200140d8891c82bf0c444f0815f17da001a0afc005123a1a9449d86a103e101862728060819f27cc11a821500d62b040dc8def019e057c1528b4e801313bc3558009128d063629a802c830708144bf417d800a04b20b0c6290b2504b607d892881fb1aa44a340918122243207cc1b9127902a62908e44812b1be4003401f803e00b2046c4d902bd021e17382190452029415b8b57011902161d4802c80ef0ebc41d876f107a1df45ec809480b70f34318402d81f202a447386a1010e01dc46d88cf0152239c468885905c202140968161066623a401688cb060e176c41f88350f5e296c6ef80fd1142016c52c8dc111c218dc1f1402d8152239c03b88db05c2058419988e9010a04b4472821b059e) (ReplayFast.packedGroup 6 0x1a84011c3af037224d2010c04501210026005802d009200a401080950316035450980c5002618e401180090182071c0dd803101560412018c35304d90026024802d001600a401080950316035450980c50046002417082d9006210742728175095500c60058029012a0314024802d0316035401183590351002601480950316035450980c50046001c01a852108262114425884f0f2e2cec3ff8031006e04141a9831b0492093c05480e500d6180c0048b410552090c02b803913e6108c12a403989360edc05f4009834a051c004842280630254509818b01aa03141708023825a285c05c8a3b01ea1ea442585250a320b2c1f140218052002c01680490c5e0acc0be8021018a008c0188bf3007223144a489bb0bbe016450a84cd06a2050c4fa4039856618bc3668851109a1ebc3b784b9116224d40dd82e3071e07ac1a88e1f059d00c6159862f006a07f40c18d891d7e214442581290f5e2b1c037838b06a20b3c70e82e2804705f401080c5005200b40058049174a008c01a80311376011c17140319d7e24d41718e5305d900860be802900160acc024862f005a0ba401080310072284c46181c716c500e6174811f17e60b8401b81051c220ba431786cd16da2134137876f097222c2018c17d0042002c024862f005200b41708037020a0d4c0118a130d9a21346a7876f034a12e420e89b88047139c5d28338804305f4014800b05660124317802d006a000401088c5118621546c48ebf10a204a43d7877b00de16f4050838b07262da410080d706a204141db873900a6091406d4021809200d40be802900160acc0168021006e04140118a130a423afc5a089b9034a01ac0a386ab0845008e0248ba5172a0ba422189bb1c3e0a5426d8ef480430b840be400b8046002c00ec6f3000d002e0218023005a012402a801d0362016c03185dd036a1ae4032808f092e00143f0886112262434070883f106a20f441d87af0ed220143ff876f144e002c04c8aff03660e3401c82af06a20d5c11182d505e61edc39c80210c42164466a8031077611cc6c080c70d01002e35c808f000a06d4070883d0ffe289c41a8805107e1da43d787e11226218424b80650bba19e404e800b007233dc0d38aff03660a4c11182d505e61edc39c87f700421824310859119aa06f41d780310776019c1f6817e80430cfc28d814f004205ac075807880170dcc08681c3033e0c9c0de850d00161f2402881db03ae0172031c1b10145007602a80430046012408e80c50bba00740d880c502a21ae4049806502be027436d861f033a1acc0318835100a17942c8401d803a028e002814a81371a940be40558d4a008c00281b10259010e011800503622442011c023000a0514495402381e6026c01680050092028c00380950046072c00e86a5121a1a84008c1cb000200d400281250436077c0aa822903ce07b434e8043122e0044200404387be0014070883d0ffe1df441a8a5b107e1ebc4898861062206ec1f685e106de010c1f38055121e0e341658dc119c60d5202ac3730f9212f41614011826e06340084023800a04b40628055003a0c1401181a10209028e079802d0092026c002862d00b6072c00e80f08137016c04d80050d4a05140a5409b800a05144524085826a071a036c0350a421c92029c6c3006e0c92016c39d005900f605980488073041c487402d874600f403680050146014c49589491c2e0b641708e47005a051402f86c306e62c7c34f82cf16fe05e40ad80dd065500b617082d91c2e021405a803701a212bc1c2803907b21a84016842b16f60a82029c053007a026c09d8048827f315c1368351059d04ee09d831117d904ee1d5800681e328e407040b5810a12aa04dc03d013605a4051c6a50079026e01e806d0136068c036403d874600f41c480c4807b016c051806d00a601241748005025a0e244618a13038e18e405a8eaf16da0acc08286c3015606bc5588515007902d61c481a8815700dc17040a380da0e9c0028195025901b61d1806c811b1a8c103406d80a600d4000806d016a04d40008c4e80db01b401a80ab02c6012408980a301e20f241de88370966003c10286a5082e0232089c6390bc2358a078c4b3001e0622055c0a307920ef441b8389000a02ac09640a38146013462b40a381460e2409d406d80a600d4000806d01e204d401a8001189e03c601a80b580020e24461406d8092014c02d816300da12cc007805b077a0f2441b80350756001c31680b50a5a1b544258ac70d4a07441168935011b1a8404640b5803a0622036c03500020e24036813f0d46230a036c16700d9028e1c4801280db315c02dc14502f9014e02481ab027222ac089806d074625fc31c8bcd006a05dc1de805b01e2385c170881300a6017a036c06d010a00a405a8ca080db0e8c09c88ab005200d408981ab009225fc1d580070bba01b44b58177077a0f1431880a3061e24440df81f11c8e02b435081648147028c01441f186f6325a051c6b3106a296c051411398a600a2059c5dd000d02361de806b07860854046823505de090c1cd8113016506ae0a280f083470e9c0cac2d908d612ac1e8814682ef3284014407187ce01c209ccc590051048e1bd80ac822b18b43924029805225f204dc11701360622088c7a91096048c67b82b10705026e08a809a821b0dcc0d140498092))) (q (q (ReplayFast.packedGroup 6 0x40078927007a004c00883610195004e1f786b280230a240c4400f8e020002006c06b042a2b3420e800b9bde02bc06140098d42000437e80fc80071bdc000c0f30012002c016804900220004001800d0bba2eec00788b102e602c4462400f8566177431781b5002a0c1c0268935097232ec41380350ffe2eac16c837d18ad0036001802d00021abc004800b036a0124003800d003a003c2f086a10436077c009861f0c7618e4314889d134e07043598bb1107e20f415482ab05621ebc3ff869719ee11b42b780df03260de2009c6af00b61a842f081b517621acc15582b1107e20d441e883b0f5e1cb44028a5b0ffe046467b87531d320d4444e88c5059e01044a486c306b61bbc2a6856b0ade146c1f180f702c20ed400d400f9376072c458400d8002012400586f30d42003400980490022000400186f30d5e003c01a82d900321b7c0e685e10176384a00cc2050bc21acc41a88051b8d003e004802d0a46125c024800b0002000c37981e902261a940294003805a000402486af0012002c00186790bba2eec007817303a5003e001867900021abc01681d300d6004400180010012002c01680490d42085400780350116139403082d906ba0fac19d807b004a0062007c5dd0c5e148c35286a315de0ebc00780f8800700b40008009000e00740018027006a1a840ef804304e2072c6234027892e1a9402e40038022000c00040138c72058a001c06b000e1a840ef805080030044004800b005a06d402480030002004c31782b30042009c0158e990a52040c428884d0f5e1dbc1c784b906a222c413782cf0ba23632015c2b30c5e00e401a81b5118a26ec2ef84b908e62854414882706a21ebc3ff84d30ade09bc2a682cf025e3862013c02703ca00d2013c2b30c5e009c14a82ed09b600dc77a40278a460acc31785d1197626ec43b89811d3202245e2884d109e11e4238876f0ffe1b4433286a9126a01f400740218cf2080c4dc8a1308e62a3200dc1ef07e6025c0994013812a284c31c8e9910962b1c07282e303d60e1c2c983f10b2d00060018009005a06d400580490036004c31782b3000200d45f980c51186284c18281028003125c0008183118601bc191401387da06d400380950316035406081d5018a004c50980e90c723a64294810300620444428884d109e0aac1588105158e1ebc3b487ff0d862b5c0938351044600840ef80b680431edc010816b02da052407580e306561c5412281ef043a1cfa010c07300ea09ac1dd85968037002c00d82b3005a01243178003001206d45d280c514263a6408188510f5e0bac1c7401b80d600440018009001600b400380950c06004c0108035159a0b8420e83eb1bde0b6402f819b0676066418b87bb0d862d24146817b0036055c0ee810e804300b4024800b00060254509863900123a644258b3b10a21da442287970a52031406a818b002206d401581050d8600a4003860300d6006c34a8c45004d006e04a8013000e180c03582110482006c010805703e6027c053832b0336037409e402b96820d4c18d8b2f00760aac158824b029a00ac1964003801600b4024800300fe00bc37880c5118626e418281b68073125c09480378bbe32ea017c011009200b4005800300fe1bc44618001006a230c06283051e021e9c40280010c5e1aac74789f309962fc425686d9164e0ebc172802503d617442cc400380220024005802d036a012403f82b300061bc476780c5137204141a984048007002c03f802d002200240358003006a2b34170808b0db20faa001c049174a03144d1889905c20ccc082800300531aac0674003856606d41a9838f0f561dbc3d388050f4a1e5c3178e1b0ba216440f781f70da20edc3308002804f106c040841480432cd400d40118012002c016804902fa009c003801d0042004412b402780ca00562ee8bb88013002400a800502ba244200ac00902ba00540168029009200240058065011e125c3798007007a18bc19482b3114a21840dd80e1030e20fc41d847308f211c43d7872d0ede0e4407f8299005e04240138180805f20fc396802e805304e4004815d002a0024047815f01a6045a00ac00902ba05f2004c00b005a012400486af0052001c0238039002a23140e0803713761a944a48e470d42016201bc005125606ec2f086a10d6620fc3d7838d06a207d41748041006e0b9459281310d75005631c80110d4a005402e86a10d5e077c0218063038e0b041678e4700a9018e0b481bb027d017601a81e303f9016616082cf00ab01a409140158d5e015402e88b1126a385c171805903fe0f4c350810b0029017635785e11c1e20d4359805b8622021202ac035022604a2021c4890996054c13d84ac8023026c04186a1002204d201cc03902c6002201cc0490016002401480070042015401a82d90086016c024800b001200a4003802100aa00e401a405b8d4a002202ac1130d4a1a8402981df01ce0232029c93500e212cc007405181ce0b0462b4021800a0082023c029000e002400289110d4a24bc1718e47037e1a8411480ef18962e1c08d83e680530124004800b005a177401480f3008e10c446240478d4a03640b44029805a0024005804902720ca4010802905b21a9401c8043883a1394255817505c100e61ac808c8053058c01a85dd0c5e01b408985210d460c1c57c800f127a) (ReplayFast.packedGroup 4 0xf9400b848b031a12ba005c0070121000e0008911025a03840e780030255002636083bf079e122c019400794b20002001c001122e07840ec85e308e601da000c007028a000c016800b000a04b400480fb00020124007803d124e003418081010d420a4408b400d8a520452005c001000e001400f809106d206b40c7817118ce02b2004c17d00221f82001c0070006071400040038006095a003c0490006003c003862f001a0054000800906c200b400580130322213c3ff801900361a944538d871269006e35186a5114e24f449d83f71b5d00665e68c4e80270d840e4400b802a0004004801306c201240068003005a003c003803d0c5e058c29486a30036002c59582d918ae133c1cf846b0282051c05780c90309002e00c89dd09b201ac10a800b028d006e75f8af90d4a008c62b4019842a10740c282bf018500360018009000200b4024800f000e18bc00a800d0dfa031450988c30322361c42789b90ffe2f344f38daf0a9a00fc0d4400d802a012400780070c5e004c0008003001200b437e89a31132031450985290322212c4268ac70ede00644f382d9001a013c4dc82030042133c2398119019a0ab44f98aa70c262e540b04019805a01240048ebf005226e200ac01300020564170401180220002009c17d000a000c49586af0012)) (q (ReplayFast.packedGroup 2 0x622001c00702fa003462b800300121ae46ad400d80061ae40064003800a001c001400180960002006c0870001002e16e8000801302940004003801624ac00780451222038441a8a5b000603b40b780008007000448880a50006002405e81e0800704b448888a503960034001400f86c2002a006c001078e) (ReplayFast.packedGroup 1 0xe00140cb80070012000c000806b0015000e0078003006a0014006400f86c20022006c12112210026003817d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460966 : (runProg 6 (evenMask 217) (s2460966,get4 s2460966 0) p2460966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h44 h58 h59 h64 h74 h84 h89 h92 h122 h127 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460966 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z4153,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1846,(R u84 Z2691 84)⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,Z1117,Z2050,(R Z2880 u64 64)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,Z1397,(R u37 Z2291 37),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R Z703 u74 74),Z4079,(R Z703 u74 74),(R Z703 u74 74)⟩,Z1611,(R u121 Z2525 121),Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z945 84),(R u37 Z1879 37),Z2754⟩,⟨⟨(R u71 Z322 71),Z3939,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1167 71),(R (R Z2142 u41 41) u58 58),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z541,Z4027,Z541,Z541⟩,Z1477,Z2341,Z3328⟩,⟨⟨(R u71 Z751 71),Z4096,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1653 u92 92),Z2583,Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1910 37),Z2780⟩,⟨⟨(R u71 Z361 71),Z3956,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1215 84),(R Z2219 u123 123),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4044,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,Z1540,Z2372,Z3384⟩,⟨⟨Z787,Z4116,Z787,Z787⟩,Z1749,Z2636,Z3653⟩⟩,⟨⟨⟨Z182,Z3903,Z182,Z182⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3974,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),Z2262,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z644,Z4061,Z644,Z644⟩,(R Z1579 u63 63),(R u127 Z2420 127),Z3446⟩,⟨⟨(R u65 Z843 65),Z4134,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1773,Z2661,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z903 84),Z4158,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1853,Z2700⟩,⟨⟨Z291,Z3925,Z291,Z291⟩,Z1126,(R u121 Z2093 121),(R Z2885 u64 64)⟩,⟨⟨Z503,Z4014,Z503,Z503⟩,Z1404,(R u101 Z2311 101),(R u128 Z3308 128)⟩,⟨⟨(R u7 Z716 7),Z4084,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1627 u30 30),Z2541,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z952 84),(R u101 Z1890 101),Z2760⟩,⟨⟨(R u71 Z331 71),Z3944,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,(R Z2164 u122 122),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z557,Z4031,Z557,Z557⟩,(R Z1498 u89 89),Z2345,Z3337⟩,⟨⟨Z764,Z4100,Z764,Z764⟩,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u37 Z1915 37),Z2790⟩,⟨⟨(R u71 Z366 71),Z3962,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1225 84),Z2250,Z3158⟩,⟨⟨Z599,Z4048,Z599,Z599⟩,Z1546,Z2376,Z3390⟩,⟨⟨Z796,Z4120,Z796,Z796⟩,Z1753,(R Z2644 u123 123),Z3661⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3907,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1083,(R u101 (R u71 Z1999 71) 101),(R Z2832 u63 63)⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,Z1341,Z2266,(R u127 Z3251 127)⟩,⟨⟨(R Z675 u30 30),Z4066,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u127 Z1586 127),(R (R Z2456 u44 44) u64 64),Z3458⟩,⟨⟨(R Z859 u89 89),Z4138,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1814,Z2675,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z4163,Z907,Z907⟩,Z1865,(R u101 Z2732 101)⟩,⟨⟨(R u7 Z305 7),Z3929,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1132 7),(R u121 Z2106 121),(R u128 Z2894 128)⟩,⟨⟨Z525,Z4019,Z525,Z525⟩,Z1413,(R u101 Z2322 101),Z3318⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1631 u64 64),(R (R Z2562 u49 49) u58 58),Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z999 84),(R u101 Z1896 101),Z2767⟩,⟨⟨(R u7 Z335 7),Z3948,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1196,(R (R Z2169 u74 74) u122 122),(R u59 Z3061 59)⟩,⟨⟨(R Z569 u44 44),Z4036,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1532,Z2356,Z3352⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,Z1724,(R u59 Z2599 59),Z3620⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,Z1041,(R u101 Z1934 101),Z2797⟩,⟨⟨(R u71 Z370 71),Z3966,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1288,Z2254,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4053,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,Z2389,Z3425⟩,⟨⟨Z801,Z4124,Z801,Z801⟩,Z1757,Z2648,Z3668⟩⟩,⟨⟨⟨Z261,Z3912,Z261,Z261⟩,Z1095,Z2025,(R u127 Z2841 127)⟩,⟨⟨Z454,Z4002,Z454,Z454⟩,Z1384,Z2270,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z686,Z4070,Z686,Z686⟩,Z1591,(R (R Z2461 u44 44) u64 64),Z3488⟩,⟨⟨Z873,Z4143,Z873,Z873⟩,Z1830,(R u84 Z2680 84),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,Z1869,(R u101 Z2745 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3933,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),Z2135,(R u121 Z2939 121)⟩,⟨⟨Z532,Z4023,Z532,Z532⟩,Z1461,Z2332,Z3323⟩,⟨⟨(R u71 Z742 71),Z4092,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u128 Z1636 128),(R Z2567 u58 58),Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R Z1904 u69 69) 101),Z2771⟩,⟨⟨(R u7 Z341 7),Z3952,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1203 u20 20),Z2201,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z579,Z4040,Z579,Z579⟩,Z1536,Z2366,Z3373⟩,⟨⟨Z776,Z4111,Z776,Z776⟩,Z1732,Z2626,Z3644⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3897,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1056,(R u101 Z1939 101),Z2802⟩,⟨⟨(R u1 Z398 1),Z3970,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1312 u25 25) u58 58),Z2258,(R u128 Z3200 128)⟩,⟨⟨Z631,Z4057,Z631,Z631⟩,Z1558,Z2409,Z3436⟩,⟨⟨Z811,Z4128,Z811,Z811⟩,Z1761,Z2653,Z3690⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3916,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1101 u30 30),Z2031,Z2859⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2275,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R Z699 u74 74),Z4074,(R Z699 u74 74),(R Z699 u74 74)⟩,(R u127 Z1597 127),Z2483,Z3531⟩,⟨⟨Z884,Z4148,Z884,Z884⟩,(R Z1842 u44 44),(R u84 Z2686 84),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z4154,Z899,Z899⟩,Z1848,(R u84 Z2692 84)⟩,⟨⟨Z288,Z3922,Z288,Z288⟩,Z1123,Z2052,(R Z2881 u64 64)⟩,⟨⟨Z497,Z4011,Z497,Z497⟩,Z1398,(R (R Z2299 u41 41) u61 61),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R Z704 u74 74),Z4080,(R Z704 u74 74),(R Z704 u74 74)⟩,Z1612,(R u121 Z2529 121),Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z947 84),(R u37 Z1880 37),Z2755⟩,⟨⟨(R u71 Z327 71),Z3941,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),(R (R Z2143 u44 44) u58 58),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z545,Z4028,Z545,Z545⟩,(R Z1494 u89 89),Z2342,Z3331⟩,⟨⟨Z754,Z4097,Z754,Z754⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1911 37),Z2784⟩,⟨⟨(R u71 Z362 71),Z3957,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1219 84),(R Z2220 u123 123),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4045,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1543,Z2373,Z3385⟩,⟨⟨Z788,Z4117,Z788,Z788⟩,Z1750,Z2639,Z3654⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3904,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),Z2810⟩,⟨⟨Z441,Z3975,Z441,Z441⟩,(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z2263,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R Z649 u69 69),Z4062,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1580,(R u127 Z2427 127),Z3452⟩,⟨⟨(R u65 Z847 65),Z4135,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1791,Z2664,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z4159,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1855,(R u37 Z2710 37)⟩,⟨⟨Z293,Z3926,Z293,Z293⟩,Z1127,(R u121 Z2096 121),(R u128 Z2887 128)⟩,⟨⟨Z519,Z4015,Z519,Z519⟩,Z1406,(R u101 Z2316 101),(R u128 Z3309 128)⟩,⟨⟨(R u7 Z719 7),Z4085,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1628 u30 30) u64 64),Z2553,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3853,(R u1 Z42 1),(R u1 Z42 1)⟩,Z958,(R u101 Z1891 101),Z2762⟩,⟨⟨(R u71 Z332 71),Z3945,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1184,(R (R Z2166 u74 74) u122 122),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z558,Z4032,Z558,Z558⟩,(R Z1499 u89 89),Z2346,Z3338⟩,⟨⟨Z765,Z4103,Z765,Z765⟩,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,Z1931,Z2791⟩,⟨⟨(R u71 Z367 71),Z3963,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1226 84),Z2251,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z602,Z4050,Z602,Z602⟩,Z1548,Z2379,Z3401⟩,⟨⟨Z797,Z4121,Z797,Z797⟩,Z1754,(R Z2645 u123 123),Z3663⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3908,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1088,(R u101 (R u71 Z2000 71) 101),Z2833⟩,⟨⟨Z451,Z3999,Z451,Z451⟩,(R u59 Z1348 59),Z2267,(R u127 Z3252 127)⟩,⟨⟨(R Z676 u30 30),Z4067,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u127 Z1588 127),(R (R Z2458 u44 44) u64 64),Z3477⟩,⟨⟨Z864,Z4140,Z864,Z864⟩,Z1817,Z2676,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4165,Z908,Z908⟩,Z1866,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z306 7),Z3930,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),(R u121 Z2109 121),(R u128 Z2903 128)⟩,⟨⟨Z526,Z4020,Z526,Z526⟩,(R Z1416 u20 20),Z2325,Z3319⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1632 u30 30) u64 64),(R (R Z2563 u49 49) u58 58),Z3572⟩⟩,⟨⟨⟨Z61,Z3858,Z61,Z61⟩,(R u84 Z1000 84),(R u101 Z1898 101),Z2768⟩,⟨⟨(R u7 Z338 7),Z3949,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1197,Z2170,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z571 u44 44),Z4037,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1533,Z2361,Z3353⟩,⟨⟨Z772,Z4108,Z772,Z772⟩,Z1726,(R u59 Z2611 59),Z3632⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,(R Z1046 u5 5),(R u101 Z1936 101),Z2798⟩,⟨⟨Z386,Z3967,Z386,Z386⟩,Z1302,Z2255,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨(R Z625 u5 5),Z4054,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1554,(R Z2406 u63 63),Z3427⟩,⟨⟨Z802,Z4125,Z802,Z802⟩,Z1758,Z2649,Z3670⟩⟩,⟨⟨⟨Z264,Z3913,Z264,Z264⟩,(R Z1097 u30 30),Z2028,(R u127 Z2843 127)⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R (R Z1388 u89 89) u92 92),Z2271,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z688,Z4071,Z688,Z688⟩,(R u127 Z1592 127),(R u128 Z2464 128),Z3506⟩,⟨⟨Z881,Z4144,Z881,Z881⟩,Z1831,Z2681,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,Z928,Z1870,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z319 71),Z3934,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1151,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z535,Z4024,Z535,Z535⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2333,Z3324⟩,⟨⟨(R u71 Z745 71),Z4093,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u128 Z1642 128),Z2573,Z3594⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u84 Z1018 84) u92 92),Z1905,Z2772⟩,⟨⟨(R u7 Z342 7),Z3953,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1205 u20 20),Z2205,(R u121 Z3136 121)⟩,⟨⟨Z581,Z4041,Z581,Z581⟩,Z1537,Z2367,Z3375⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,Z1734,Z2630,Z3645⟩⟩,⟨⟨⟨Z178,Z3898,Z178,Z178⟩,Z1058,Z1958,Z2803⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3971,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2259,(R Z3209 u122 122)⟩,⟨⟨Z632,Z4058,Z632,Z632⟩,Z1559,(R u127 Z2411 127),Z3437⟩,⟨⟨(R u1 Z817 1),Z4129,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1762,Z2655,Z3708⟩⟩,⟨⟨⟨Z284,Z3918,Z284,Z284⟩,(R Z1102 u30 30),Z2033,Z2872⟩,⟨⟨Z460,Z4007,Z460,Z460⟩,(R (R Z1392 u92 92) u123 123),Z2276,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R Z700 u74 74),Z4075,(R Z700 u74 74),(R Z700 u74 74)⟩,(R u127 Z1598 127),(R u121 Z2516 121),Z3534⟩,⟨⟨(R Z887 u20 20),Z4149,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1843 u44 44),Z2687,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z4155,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1850,(R u84 Z2693 84)⟩,⟨⟨Z289,Z3923,Z289,Z289⟩,Z1124,Z2056,(R Z2883 u64 64)⟩,⟨⟨Z499,Z4012,Z499,Z499⟩,Z1400,(R u101 Z2304 101),(R u128 Z3302 128)⟩,⟨⟨(R u7 Z707 7),Z4082,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1614,(R u121 Z2532 121),Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z948 84),(R u37 (R Z1888 u5 5) 37),Z2757⟩,⟨⟨(R u71 Z328 71),Z3942,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),Z2145,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z546,Z4029,Z546,Z546⟩,(R Z1495 u89 89),Z2343,Z3333⟩,⟨⟨Z758,Z4098,Z758,Z758⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,(R u37 Z1912 37),Z2786⟩,⟨⟨(R u71 Z363 71),Z3958,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1220 84),(R Z2221 u123 123),(R u121 Z3149 121)⟩,⟨⟨(R Z597 u92 92),Z4046,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1544,Z2374,Z3386⟩,⟨⟨Z790,Z4118,Z790,Z790⟩,Z1751,(R Z2641 u123 123),Z3656⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3905,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1079,(R u101 (R u71 Z1988 71) 101),Z2813⟩,⟨⟨Z443,Z3976,Z443,Z443⟩,(R (R (R Z1339 u74 74) u89 89) u122 122),Z2264,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z651 u69 69),Z4063,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1584,Z2430,Z3454⟩,⟨⟨(R u65 Z849 65),Z4136,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1799,(R Z2672 u20 20),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z4160,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1858,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z298 u69 69),Z3927,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u121 Z2100 121),Z2889⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,Z1407,(R u101 Z2317 101),(R u128 Z3316 128)⟩,⟨⟨(R u7 Z720 7),Z4086,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1629 u30 30) u64 64),Z2554,Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u101 Z1892 101),Z2764⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3946,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1186,(R (R Z2167 u74 74) u122 122),(R (R u59 Z3024 59) u63 63)⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,Z1527,Z2348,Z3339⟩,⟨⟨Z768,Z4105,Z768,Z768⟩,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,(R u101 Z1932 101),Z2792⟩,⟨⟨(R u71 Z368 71),Z3964,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1227 84),Z2252,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z605,Z4051,Z605,Z605⟩,Z1549,Z2382,Z3413⟩,⟨⟨Z798,Z4122,Z798,Z798⟩,Z1755,(R Z2646 u123 123),Z3665⟩⟩,⟨⟨⟨Z189,Z3909,Z189,Z189⟩,Z1089,Z2011,(R u127 Z2834 127)⟩,⟨⟨Z452,Z4000,Z452,Z452⟩,(R u59 Z1360 59),Z2268,(R u127 Z3257 127)⟩,⟨⟨(R Z678 u30 30),Z4068,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u127 Z1589 127),(R Z2459 u64 64),Z3481⟩,⟨⟨Z869,Z4141,Z869,Z869⟩,Z1818,(R u84 Z2677 84),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,Z910,Z1867,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z315 7),Z3931,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),Z2112,(R u128 Z2905 128)⟩,⟨⟨Z529,Z4021,Z529,Z529⟩,(R Z1418 u20 20),Z2329,Z3321⟩,⟨⟨(R u71 Z736 71),Z4090,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1634,(R (R Z2565 u49 49) u58 58),Z3582⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1006 84),(R u101 Z1899 101),Z2769⟩,⟨⟨(R u7 Z339 7),Z3950,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1198,(R u59 Z2189 59),(R u128 Z3095 128)⟩,⟨⟨(R Z572 u44 44),Z4038,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1534,Z2362,Z3359⟩,⟨⟨Z774,Z4109,Z774,Z774⟩,Z1728,(R Z2617 u49 49),Z3633⟩⟩,⟨⟨⟨Z159,Z3895,Z159,Z159⟩,Z1051,(R u101 Z1937 101),Z2799⟩,⟨⟨Z387,Z3968,Z387,Z387⟩,(R (R (R Z1310 u25 25) u30 30) u58 58),Z2256,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z626,Z4055,Z626,Z626⟩,Z1555,(R Z2407 u63 63),Z3433⟩,⟨⟨Z808,Z4126,Z808,Z808⟩,Z1759,Z2650,Z3675⟩⟩,⟨⟨⟨Z267,Z3914,Z267,Z267⟩,(R Z1098 u30 30),Z2029,(R u127 Z2850 127)⟩,⟨⟨Z456,Z4004,Z456,Z456⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2272,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z694,Z4072,Z694,Z694⟩,(R u127 Z1594 127),(R u128 Z2477 128),Z3525⟩,⟨⟨Z882,Z4145,Z882,Z882⟩,Z1834,(R u84 Z2682 84),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,(R u37 Z1873 37),Z2748⟩,⟨⟨(R u71 Z320 71),Z3935,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1163 71),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z538,Z4025,Z538,Z538⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2335,Z3325⟩,⟨⟨(R u71 Z748 71),Z4094,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u128 Z1648 128),Z2577,Z3596⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3863,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z1019 84),(R u37 Z1906 37),Z2773⟩,⟨⟨(R u7 Z343 7),Z3954,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1209 84),Z2214,(R u121 Z3138 121)⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4042,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1538,Z2368,Z3380⟩,⟨⟨Z778,Z4114,Z778,Z778⟩,Z1735,Z2632,Z3647⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3901,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),Z2804⟩,⟨⟨(R u65 Z424 65),Z3972,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1314 u30 30) u58 58),Z2260,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z635,Z4059,Z635,Z635⟩,Z1564,(R u127 Z2414 127),Z3439⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4132,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1763,Z2658,Z3710⟩⟩,⟨⟨⟨Z285,Z3919,Z285,Z285⟩,Z1104,Z2034,Z2875⟩,⟨⟨Z465,Z4008,Z465,Z465⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2278 37),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R Z701 u74 74),Z4076,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1600,(R u121 Z2519 121),Z3540⟩,⟨⟨(R u84 Z891 84),Z4150,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1844 u44 44),(R u84 Z2688 84),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z4156,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1852,Z2694⟩,⟨⟨Z290,Z3924,Z290,Z290⟩,Z1125,Z2061,(R Z2884 u64 64)⟩,⟨⟨Z500,Z4013,Z500,Z500⟩,Z1401,(R u101 Z2307 101),(R u128 Z3307 128)⟩,⟨⟨(R u7 Z713 7),Z4083,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1623,Z2537,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z950 84),(R u101 Z1889 101),Z2758⟩,⟨⟨(R u71 Z330 71),Z3943,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),Z2154,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z547,Z4030,Z547,Z547⟩,(R Z1496 u89 89),Z2344,Z3335⟩,⟨⟨Z761,Z4099,Z761,Z761⟩,(R u101 (R u65 Z1692 65) 101),Z2590,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1024,(R u37 Z1913 37),Z2788⟩,⟨⟨(R u71 Z365 71),Z3961,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1221 84),(R Z2222 u123 123),(R u121 Z3150 121)⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4047,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,Z1545,Z2375,Z3388⟩,⟨⟨Z795,Z4119,Z795,Z795⟩,Z1752,(R Z2642 u123 123),Z3658⟩⟩,⟨⟨⟨Z185,Z3906,Z185,Z185⟩,Z1082,(R u101 (R u71 Z1997 71) 101),(R Z2831 u63 63)⟩,⟨⟨Z444,Z3977,Z444,Z444⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2265,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z652,Z4065,Z652,Z652⟩,Z1585,Z2435,Z3456⟩,⟨⟨(R u65 Z856 65),Z4137,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1813,Z2674,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z4162,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1859,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z304 7),Z3928,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R u121 Z2102 121),(R u128 Z2890 128)⟩,⟨⟨Z523,Z4018,Z523,Z523⟩,Z1410,(R u101 Z2320 101),Z3317⟩,⟨⟨(R u7 Z722 7),Z4087,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1630 u30 30) u64 64),Z2560,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z997 84),(R u101 Z1895 101),Z2766⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,Z1191,(R (R Z2168 u74 74) u122 122),Z3052⟩,⟨⟨(R Z568 u44 44),Z4035,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1531,Z2354,Z3351⟩,⟨⟨Z770,Z4106,Z770,Z770⟩,Z1712,Z2594,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R u101 Z1933 101),Z2796⟩,⟨⟨(R u71 Z369 71),Z3965,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1232,Z2253,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z609,Z4052,Z609,Z609⟩,Z1550,Z2383,Z3424⟩,⟨⟨Z799,Z4123,Z799,Z799⟩,Z1756,Z2647,Z3666⟩⟩,⟨⟨⟨Z247,Z3910,Z247,Z247⟩,Z1092,Z2022,(R u127 Z2837 127)⟩,⟨⟨Z453,Z4001,Z453,Z453⟩,(R Z1362 u25 25),Z2269,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z681,Z4069,Z681,Z681⟩,Z1590,(R (R Z2460 u44 44) u64 64),Z3483⟩,⟨⟨Z871,Z4142,Z871,Z871⟩,Z1824,Z2679,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z915,Z1868,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z316 7),Z3932,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),Z2117,Z2908⟩,⟨⟨Z531,Z4022,Z531,Z531⟩,Z1447,Z2330,Z3322⟩,⟨⟨(R u71 Z739 71),Z4091,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1635,(R (R Z2566 u49 49) u58 58),Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1009 84),(R u101 Z1901 101),Z2770⟩,⟨⟨(R u7 Z340 7),Z3951,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1202,(R (R Z2192 u41 41) u44 44),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z577,Z4039,Z577,Z577⟩,Z1535,Z2365,Z3372⟩,⟨⟨Z775,Z4110,Z775,Z775⟩,Z1729,Z2621,Z3635⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3896,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1054,(R u101 Z1938 101),Z2800⟩,⟨⟨(R u1 Z392 1),Z3969,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1311 u25 25) u30 30) u58 58),Z2257,(R u128 Z3198 128)⟩,⟨⟨Z628,Z4056,Z628,Z628⟩,Z1556,(R Z2408 u63 63),Z3434⟩,⟨⟨Z809,Z4127,Z809,Z809⟩,Z1760,Z2652,Z3689⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3915,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1100 u30 30),Z2030,Z2855⟩,⟨⟨Z458,Z4005,Z458,Z458⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2274,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z698,Z4073,Z698,Z698⟩,(R u127 Z1595 127),(R u128 Z2481 128),Z3528⟩,⟨⟨Z883,Z4147,Z883,Z883⟩,(R Z1839 u44 44),(R u84 Z2683 84),Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3827,Z35,Z35⟩,(R Z942 u20 20),(R u37 Z1876 37),Z2753⟩,⟨⟨(R u71 Z321 71),Z3936,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z540,Z4026,Z540,Z540⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2340,Z3327⟩,⟨⟨(R u71 Z749 71),Z4095,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u128 Z1652 128),Z2579,Z3610⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1909 37),Z2776⟩,⟨⟨(R u7 Z344 7),Z3955,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),(R Z2217 u123 123),(R u127 (R u121 Z3142 121) 127)⟩,⟨⟨(R Z594 u74 74),Z4043,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1539,Z2370,Z3382⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,Z1737,Z2633,Z3651⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3902,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨(R u65 Z428 65),Z3973,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2261,(R u128 (R u127 Z3240 127) 128)⟩,⟨⟨Z641,Z4060,Z641,Z641⟩,Z1565,(R u127 Z2418 127),Z3443⟩,⟨⟨(R u65 Z840 65),Z4133,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1765,Z2659,Z3712⟩⟩,⟨⟨⟨Z286,Z3920,Z286,Z286⟩,Z1107,Z2048,Z2878⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,Z1395,(R u37 Z2285 37),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z702,Z4077,Z702,Z702⟩,Z1606,(R u121 Z2523 121),Z3545⟩,⟨⟨(R u84 Z892 84),Z4151,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1845,(R u84 Z2689 84),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460966 ok2460966)
