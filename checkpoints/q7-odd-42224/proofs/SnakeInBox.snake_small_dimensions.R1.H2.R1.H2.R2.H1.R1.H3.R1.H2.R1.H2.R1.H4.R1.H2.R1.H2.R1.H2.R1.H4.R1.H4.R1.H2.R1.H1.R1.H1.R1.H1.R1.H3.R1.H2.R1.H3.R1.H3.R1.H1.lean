import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 5704884293) (lf 7181459499)) (node (node (lf 1187975) (lf 125354795368476) (lf 1187975) (lf 1187975)) (lf 26941055131685) (lf 1712335) (lf 13651140118577370775602)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 123709622509781) (lf 3490067)) (node (lf 4228112411) (lf 8389107757) (lf 7181475939) (lf 3424585))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (lf 774711505958748292) (lf 98531217821735768159698950) (lf 8389500973)) (node (node (lf 82209907429036952849055752) (lf 126455112319016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709974640019669132) (lf 6107619411) (lf 8255135803)) (node (node (lf 10330573015638421438472) (lf 16912449603) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 65424633159703) (lf 14967070875) (lf 3359011)) (node (lf 35736342749213) (lf 1564735) (lf 13134568224772871192612) (lf 3490133))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 647245) (lf 7449960551)) (node (node (lf 12013756563) (lf 139649520484396) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 117112149942421) (lf 1040509)) (node (node (lf 102815008792731) (lf 17046683727) (lf 102815008792731) (lf 102815008792731)) (lf 1499289) (lf 105181121531399715726917660) (lf 3391797)) (node (lf 123708011454623) (lf 140200686117051) (lf 61029808136231) (lf 3514795))) (node (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (lf 15637749897) (lf 7315529805) (lf 893033)) (node (node (lf 5704425477) (lf 13087752250) (lf 5704425477) (lf 5704425477)) (lf 3288670225) (lf 999917878962176198) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 139653010145376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 855787295844221082) (lf 140202699579551) (lf 3211583)) (node (lf 87650737709102135901454371) (lf 4362592289) (lf 7047274597) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 6778331173) (lf 6778560517) (lf 16040943843)) (node (node (lf 1433735) (lf 94569274638376) (lf 1433735) (lf 1433735)) (lf 97318390292645) (lf 1712209) (lf 15168323762)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 14564384921) (lf 3424537)) (node (lf 10805829787) (lf 106115557187741) (lf 15504023779) (lf 3162443))) (node (node (node (lf 10000343173) (lf 1105999) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 4765294601) (lf 139104127639781)) (node (node (lf 14026940553) (lf 102266124582956) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 14295916691) (lf 14020088513050138345532)) (node (node (lf 10805780629) (lf 14227767375) (lf 10805780629) (lf 10805780629)) (lf 11437512780695877238806) (lf 53332555816989) (lf 3375401)) (node (lf 35736342732825) (lf 35738356211759) (lf 130307497681093) (lf 3473751))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 1679555) (lf 110621361574202983892762670)) (node (node (lf 1677893651) (lf 13087719478) (lf 1677893651) (lf 1677893651)) (lf 26941189365801) (lf 972894631594852500) (lf 8523620417)) (node (node (lf 120409073885339) (lf 125358553464916) (lf 120409073885339) (lf 120409073885339)) (lf 105565331456152) (lf 69825364451415) (lf 3522869)) (node (lf 106113677893777) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3424613))) (node (node (node (lf 42333143932933) (lf 92369446043676) (lf 42333143932933) (lf 42333143932933)) (lf 32438613270563) (lf 6241755149) (lf 663601)) (node (node (lf 86321931657349) (lf 117660227125306) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 999917328870719638) (lf 3514795)) (node (node (lf 103914654638229) (lf 138553901154406) (lf 103914654638229) (lf 103914654638229)) (lf 1548349) (lf 1843297) (lf 3375425)) (node (lf 15235063971) (lf 12953575585) (lf 7047274537) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 6778298373) (lf 117111747289221) (lf 1941613)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 663569) (lf 7986798679)) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 169328817618980) (lf 15101272217) (lf 3195163)) (node (lf 10671579287) (lf 139100906021021) (lf 15504007331) (lf 3293515))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 5973254153) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 8043744303020015894674) (lf 16980476092)) (node (node (lf 1269787) (lf 15033172047) (lf 1269787) (lf 1269787)) (lf 12282388647) (lf 53332555767885) (lf 3506473)) (node (lf 53328528744465) (lf 69823216705591) (lf 128108474179749) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929636) (lf 1925327) (lf 1144045712696983758)) (node (node (lf 15944596496389) (lf 117659958689846) (lf 15944596496389) (lf 15944596496389)) (lf 4362477615) (lf 103367511432038939215151174) (lf 794689)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 105785658223678075989245982) (lf 3473719)) (node (lf 123705863905425) (lf 140200551866527) (lf 128108608413863) (lf 3359079))) (node (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (lf 96218878664867) (lf 14027432077) (lf 974931)) (node (node (lf 702645114753925252) (lf 138550948364346) (lf 702645114753925252) (lf 702645114753925252)) (lf 864788446778294416) (lf 48934106603545) (lf 3162383)) (node (lf 846764701413228684) (lf 4094124061) (lf 123709958062288) (lf 3522881)) (node (lf 12013887651) (lf 581699) (lf 7047258153) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (lf 95119098552453) (lf 1026932878448541828) (lf 8389501029)) (node (node (lf 5435957257) (lf 116559507521576) (lf 5435957257) (lf 5435957257)) (lf 6936768500368374268044) (lf 1728595) (lf 1900760)) (node (node (lf 13745439023113) (lf 15301640259) (lf 13745439023113) (lf 13745439023113)) (lf 169328817504276) (lf 6241869851) (lf 3490077)) (node (lf 14966579351) (lf 139100905906333) (lf 59930162274341) (lf 3375445))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 12101532530699875680264) (lf 1135037413930598572)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 12544182333624451366932) (lf 17114710238)) (node (node (lf 50031738724379) (lf 15435874383) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 68725718556749) (lf 3391789)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 13892780056) (lf 92918464454789) (lf 92918464454789)) (lf 11342766245) (lf 1053962173398220994) (lf 909421)) (node (node (lf 46730922074117) (lf 138550679928886) (lf 46730922074117) (lf 46730922074117)) (lf 4362477613) (lf 103367511432038389123694614) (lf 3252619)) (node (node (lf 51131384602653) (lf 139652339056726) (lf 51131384602653) (lf 51131384602653)) (lf 103916399648923) (lf 123710025162911) (lf 3391803)) (node (lf 8265006124671624741008) (lf 9371810785588483047582) (lf 1044962122311188646) (lf 3539303))) (node (node (node (lf 112711552835717) (lf 13892812828) (lf 112711552835717) (lf 112711552835717)) (lf 129205167038635) (lf 663631) (lf 1007667)) (node (node (lf 1237015) (lf 12885549120) (lf 1237015) (lf 1237015)) (lf 417827) (lf 6510288981) (lf 3293455)) (node (lf 2214846487) (lf 4362575901) (lf 1013431976446263456) (lf 3211591)) (node (lf 2751766563) (lf 1630403) (lf 15638257833) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 6778626117) (lf 16040960235)) (node (node (lf 1302673) (lf 126454307012636) (lf 1302673) (lf 1302673)) (lf 90673421238059478307651620) (lf 1695943) (lf 1859795)) (node (node (lf 47830836387863) (lf 125357211287616) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 14564384981) (lf 3522835)) (node (lf 4228112407) (lf 8389107741) (lf 6778806307) (lf 3457353))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102818) (lf 963883583311200390) (lf 7315497005)) (node (node (lf 10805715085) (lf 138549740404776) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488437388) (lf 5839151123) (lf 2072701)) (node (node (lf 88520954929301) (lf 16913031292) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 14698569883) (lf 3211559)) (node (lf 35736342749209) (lf 35738356244535) (lf 13134568226422339960868) (lf 3539285))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 745549) (lf 7449960495)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 119311307415701) (lf 8523849793)) (node (node (lf 120407194837147) (lf 17047347326) (lf 120407194837147) (lf 120407194837147)) (lf 1581225) (lf 1826911) (lf 3424565)) (node (lf 88521223381137) (lf 140200686117047) (lf 65427854647335) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 6241755205) (lf 893009)) (node (node (lf 86321931657363) (lf 12482895930) (lf 86321931657363) (lf 86321931657363)) (lf 4362477585) (lf 999917878962176150) (lf 3449251)) (node (node (lf 88521223397525) (lf 126459138850916) (lf 88521223397525) (lf 88521223397525)) (lf 855787295844155546) (lf 8265145767599913156766) (lf 3244351)) (node (lf 11208532131) (lf 11806208975238779502624) (lf 7047274597) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 55530505150469) (lf 16040943787)) (node (node (lf 1695903) (lf 100066832859176) (lf 1695903) (lf 1695903)) (lf 97318390292621) (lf 663629) (lf 8523800679)) (node (node (lf 47832447049751) (lf 647235) (lf 47832447049751) (lf 47832447049751)) (lf 12550824099) (lf 15101272277) (lf 3473689)) (node (lf 10805829783) (lf 139101174472891) (lf 15772459235) (lf 3195211))) (node (node (node (lf 13221568645) (lf 1695879) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 5973270537) (lf 130307900350637)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 14698602707) (lf 2072812)) (node (node (lf 10268876937) (lf 14228774996) (lf 10268876937) (lf 10268876937)) (lf 11437512784544503480342) (lf 68725718605909) (lf 3408169)) (node (lf 53328528777241) (lf 35738356211743) (lf 125909316706469) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 94568200896536) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 1794253) (lf 140203773485287)) (node (node (lf 46730922074131) (lf 12214460470) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622125) (lf 117112082825364) (lf 1024097)) (node (node (lf 102815008776339) (lf 126458065109076) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 52232909938719) (lf 3359031)) (node (lf 123705863938193) (lf 105015911309471) (lf 108203214782563847118569510) (lf 3457381))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 100344827939109294114897932) (lf 13577299093589848621104)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766673) (lf 1777753) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 139653412798566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362575931) (lf 53332690051105) (lf 3408193)) (node (lf 11476983971) (lf 12953559201) (lf 7047274537) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 125907840311429) (lf 7315742821)) (node (node (lf 1140957193) (lf 13087604776) (lf 1140957193) (lf 1140957193)) (lf 130304007577765) (lf 123709085556881) (lf 7986798647)) (node (node (lf 7896026205551489900678) (lf 14362894422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 169328817618964) (lf 1008925627905638552) (lf 3244315)) (node (lf 12819095707) (lf 106115557073053) (lf 15772442787) (lf 3342667))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 7046995977) (lf 130307497500845)) (node (node (lf 1204243) (lf 13892943916) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 1744981) (lf 16980476092)) (node (node (lf 32437673631771) (lf 15034081376) (lf 32437673631771) (lf 32437673631771)) (lf 12282388631) (lf 68725987057749) (lf 3522857)) (node (lf 53330676293657) (lf 69823216672815) (lf 1062977070778040516) (lf 3211615))) (node (node (node (lf 1677860873) (lf 10201096216) (lf 1677860873) (lf 1677860873)) (lf 10920940888539839889416) (lf 1794243) (lf 1076488969238724782)) (node (node (lf 1946361877) (lf 123157516910646) (lf 1946361877) (lf 1946361877)) (lf 35737416605737) (lf 103367511432038939215151126) (lf 3187075)) (node (node (lf 18143888236557) (lf 125358687682646) (lf 18143888236557) (lf 18143888236557)) (lf 94905178124558541550600218) (lf 123710025195735) (lf 3506487)) (node (lf 123708011454617) (lf 140200551833775) (lf 131407143526567) (lf 3408231))) (node (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 15906480325) (lf 974899)) (node (node (lf 954848893111279762) (lf 139650460008506) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 6510288983) (lf 3211535)) (node (lf 846763051944411276) (lf 8389107771) (lf 1013431976446263456) (lf 3547567)) (node (lf 8338730055520019054755) (lf 680003) (lf 860201) (lf 3391869)))) (node (node (node (node (lf 2483101701) (lf 12482723847) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 1026937276495052932) (lf 7315693645)) (node (node (lf 3288604689) (lf 117659019165736) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486564) (lf 5839167571) (lf 8389615675)) (node (node (lf 10330573015638421454868) (lf 15302418532) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1499191) (lf 6376087579) (lf 3522845)) (node (lf 14966841503) (lf 864795044787617948) (lf 13134568226422340206660) (lf 3391829))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 88859811120685952352403462) (lf 12101532535097922191368) (lf 1067481769849749676)) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 12544200349672429617172) (lf 17114710206)) (node (node (lf 50031738740763) (lf 15436734566) (lf 50031738740763) (lf 50031738740763)) (lf 1581239) (lf 68725718556701) (lf 3440941)) (node (lf 123705863954589) (lf 106115691405495) (lf 1062977070777794724) (lf 3342687))) (node (node (node (lf 684626317392527492) (lf 116558433779736) (lf 684626317392527492) (lf 684626317392527492)) (lf 15637749927) (lf 1679437) (lf 7449976913)) (node (node (lf 5704458261) (lf 139650191573046) (lf 5704458261) (lf 5704458261)) (lf 3288702993) (lf 119311441748167) (lf 3285391)) (node (node (lf 85835946946058649289785356) (lf 125359358771296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015911276699) (lf 140202833862815) (lf 3440955)) (node (lf 1335331) (lf 1581121) (lf 1071984270166769830) (lf 3211631))) (node (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 647239) (lf 811091)) (node (node (lf 17044108140563) (lf 13893107776) (lf 17044108140563) (lf 17044108140563)) (lf 417811) (lf 53332287332377) (lf 3326223)) (node (lf 4228128799) (lf 8389140541) (lf 123709555343520) (lf 3342663)) (node (lf 55528088969251) (lf 1728707) (lf 15638241449) (lf 3506557))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 6778691653) (lf 15906726115)) (node (node (lf 1433745) (lf 138548935098396) (lf 1433745) (lf 1433745)) (lf 90673421238059478307651596) (lf 1827023) (lf 1859763)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 15101272279) (lf 3375385)) (node (lf 6375596055) (lf 95509714830349899919622172) (lf 7181492323) (lf 3490121))) (node (node (node (lf 78582687194285503361908741) (lf 1597575) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026913085091496068) (lf 1035941177349128326) (lf 68726792429613)) (node (node (lf 14026940557) (lf 139649252048936) (lf 14026940557) (lf 14026940557)) (lf 1433647) (lf 14430150867) (lf 68727731888189)) (node (node (lf 10268893333) (lf 17046683715) (lf 10268893333) (lf 10268893333)) (lf 11437512784544503578662) (lf 122060489244826) (lf 3227943)) (node (lf 53328528793625) (lf 35738356244527) (lf 130307766132963) (lf 3359063))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 8523735143)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 118761551708356) (lf 1040481)) (node (node (lf 102814874558611) (lf 117661971955796) (lf 102814874558611) (lf 102814874558611)) (lf 1581209) (lf 53332690034775) (lf 3473717)) (node (lf 106113677893785) (lf 140200686117039) (lf 108203214782563847118798918) (lf 3375461))) (node (node (node (lf 42334217707533) (lf 138548666662936) (lf 42334217707533) (lf 42334217707533)) (lf 1400875) (lf 5167947789) (lf 892977)) (node (node (lf 117108257235091) (lf 13893058618) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 972895731106496662) (lf 3457285)) (node (node (lf 88521223397517) (lf 138553766936676) (lf 88521223397517) (lf 88521223397517)) (lf 846779546229620890) (lf 9371954918371161129118) (lf 3277119)) (node (lf 11476967587) (lf 12953575613) (lf 57731273498665) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 3020201989) (lf 97926681115943859833552900) (lf 15772442795)) (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 130304007577771) (lf 794705) (lf 8523800663)) (node (node (lf 118208171548823) (lf 14227767363) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 123709622493337) (lf 3490073)) (node (lf 12819112095) (lf 103916399599773) (lf 15369789603) (lf 3244363))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 10000375941) (lf 10000375941)) (lf 56627600613411) (lf 7047012361) (lf 139104127639725)) (node (node (lf 14027071633) (lf 11543273516) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 14430134419) (lf 16980476092)) (node (node (lf 14563877013) (lf 14362001487) (lf 14563877013) (lf 14563877013)) (lf 93696104730988573316399126) (lf 51133398294557) (lf 3424553)) (node (lf 35736342732817) (lf 34638576148527) (lf 130307766132933) (lf 3539287))) (node (node (node (lf 1677795333) (lf 100065759117336) (lf 1677795333) (lf 1677795333)) (lf 22542605918217) (lf 1925325) (lf 140203773485231)) (node (node (lf 1946329107) (lf 13893025846) (lf 1946329107) (lf 1946329107)) (lf 3288719405) (lf 118761551593620) (lf 1024065)) (node (node (lf 981871590655615122) (lf 138552693194836) (lf 981871590655615122) (lf 981871590655615122)) (lf 94902964506261946789871642) (lf 69825364418591) (lf 3408183)) (node (lf 123708011454621) (lf 140200551866551) (lf 108203214782563297027211302) (lf 3506533))) (node (node (node (lf 9887797112474236461060) (lf 100066027552796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 14027432133) (lf 1007735)) (node (node (lf 117108257235077) (lf 125356808634426) (lf 117108257235077) (lf 117108257235077)) (lf 864788446912544936) (lf 53332287348821) (lf 3178765)) (node (node (lf 720662262378037388) (lf 139654889193596) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738222026781) (lf 6510321697) (lf 3440961)) (node (lf 12013854883) (lf 869299194305052832) (lf 860261) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 125908377182341) (lf 8389501035)) (node (node (lf 5435957261) (lf 11274936360) (lf 5435957261) (lf 5435957261)) (lf 130304812884133) (lf 123159329751244) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 15033172035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328146415636) (lf 1794139) (lf 3277083)) (node (lf 14966579355) (lf 139101174472877) (lf 8634112179769926238370) (lf 3490125))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 12101532535098593296452) (lf 139104127393965)) (node (node (lf 82814444134824463330082835) (lf 116559775957036) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 12544200349672429731908) (lf 2089087)) (node (node (lf 32437539397651) (lf 15301640271) (lf 32437539397651) (lf 32437539397651)) (lf 12819292327) (lf 53332555767837) (lf 3195179)) (node (lf 87046200935750735069642768) (lf 69823216672799) (lf 1062977070778040484) (lf 3244383))) (node (node (node (lf 2751602697) (lf 13087473688) (lf 2751602697) (lf 2751602697)) (lf 10920940892388331929608) (lf 1925315) (lf 1144045712696787118)) (node (node (lf 46731190542357) (lf 125356540198966) (lf 46731190542357) (lf 46731190542357)) (lf 26941055115281) (lf 103367511405016791359471638) (lf 3195139)) (node (node (lf 51129237069845) (lf 126458199326806) (lf 51129237069845) (lf 51129237069845)) (lf 94905178115550791936065562) (lf 140202833862875) (lf 3522871)) (node (lf 123708011454609) (lf 140200551833759) (lf 1071984270166999238) (lf 3457383))) (node (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 13758931085) (lf 1007715)) (node (node (lf 954846693886673028) (lf 12885450816) (lf 954846693886673028) (lf 954846693886673028)) (lf 450611) (lf 53332287348761) (lf 3244303)) (node (lf 846764701413179532) (lf 33539064438813) (lf 123709958062240) (lf 3227973)) (node (lf 1351717) (lf 811075) (lf 15638257893) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 1630279) (lf 7315693613)) (node (node (lf 5436088337) (lf 123156577386536) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 6107603027) (lf 8523833403)) (node (node (lf 10330573011789929414664) (lf 15435874371) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307581975) (lf 104576584825608357357961242) (lf 3178785)) (node (lf 1318945) (lf 1135012671898730652) (lf 13134568226422340206628) (lf 3424597))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (lf 96218610196643) (lf 12101532535098593296392) (lf 1135037413527748780)) (node (node (lf 10403111059) (lf 126455380754476) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 119311307530437) (lf 17114579134)) (node (node (lf 10404368998033204142098) (lf 16912449615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282306713) (lf 68725718491165) (lf 3457325)) (node (lf 106113677910169) (lf 106115691405487) (lf 1892455) (lf 3408225))) (node (node (node (lf 756683911430455428) (lf 117657945423896) (lf 756683911430455428) (lf 756683911430455428)) (lf 15637749925) (lf 5436448837) (lf 7449976881)) (node (node (lf 1946329093) (lf 105565599039546) (lf 1946329093) (lf 1946329093)) (lf 35737416572945) (lf 122610110881991) (lf 3293443)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 140202699612375) (lf 3244349)) (node (lf 2617548835) (lf 4362592317) (lf 1071983720075411622) (lf 3285391))) (node (node (node (lf 918820095555379332) (lf 117658213859356) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064422562) (lf 778319) (lf 811059)) (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 5973385241) (lf 3440913)) (node (lf 6375612447) (lf 35738221912093) (lf 1859683) (lf 3375433)) (node (lf 3020202019) (lf 1859779) (lf 128108541542568) (lf 3383707))))) (node (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 2751766533) (lf 5704818693) (lf 15906726059)) (node (node (lf 1302663) (lf 139648446742556) (lf 1302663) (lf 1302663)) (lf 90673421238059478307602444) (lf 1958095) (lf 1728691)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (lf 12282388643) (lf 123709622509721) (lf 3408153)) (node (lf 6375858207) (lf 106115557187757) (lf 6913024035) (lf 3539273))) (node (node (node (lf 9463472261) (lf 647175) (lf 9463472261) (lf 9463472261)) (lf 1026915284316102788) (lf 5973270597) (lf 59930162339885)) (node (node (lf 11879456905) (lf 100067101294636) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 14698586323) (lf 8389369917)) (node (node (lf 10805780631) (lf 17047249022) (lf 10805780631) (lf 10805780631)) (lf 11437512784544503578646) (lf 53332555817045) (lf 3309863)) (node (lf 18143888220177) (lf 35738356244511) (lf 128108474425541) (lf 3408215))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 8486322024707362447494) (lf 1695949) (lf 7449927727)) (node (node (lf 15944596496403) (lf 12214362166) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 118761551708308) (lf 1040449)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (lf 1384601) (lf 53332690001951) (lf 3506485)) (node (lf 123705863938201) (lf 140200686117023) (lf 108203214782563847118798886) (lf 3391845))) (node (node (node (lf 24740957888517) (lf 139648178307096) (lf 24740957888517) (lf 24740957888517)) (lf 32438747504683) (lf 7315628109) (lf 860209)) (node (node (lf 117108525670547) (lf 116560715481146) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783085) (lf 999917878962077846) (lf 3482023)) (node (node (lf 86322065875085) (lf 139653278580836) (lf 86322065875085) (lf 86322065875085)) (lf 855786745484361882) (lf 9371950412022486253726) (lf 3350935)) (node (lf 12013838499) (lf 12953575601) (lf 860263) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 6778363941) (lf 125908377247941) (lf 1071986469458690218)) (node (node (lf 927837191354318982) (lf 105564391079976) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915460059301) (lf 6510223377) (lf 8523800631)) (node (node (lf 6715326495144419672198) (lf 14228676692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 837769598262853778) (lf 14564368537) (lf 3522841)) (node (lf 14966595743) (lf 139100906021037) (lf 15772475619) (lf 3260747))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 5436383241) (lf 139104127590605)) (node (node (lf 14027202705) (lf 13087637548) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 14698569875) (lf 2072764)) (node (node (lf 7969714099905612644488) (lf 14362992726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819292339) (lf 68725718605853) (lf 3457321)) (node (lf 35736342700049) (lf 34638576148511) (lf 130307766132901) (lf 3359067))) (node (node (node (lf 2751537157) (lf 102264782405656) (lf 2751537157) (lf 2751537157)) (lf 57727649128487) (lf 1794255) (lf 140203773452463)) (node (node (lf 5704425491) (lf 116560447045686) (lf 5704425491) (lf 5704425491)) (lf 3288719401) (lf 1761367) (lf 8389402689)) (node (node (lf 981886983952621714) (lf 139652204838996) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665770) (lf 105785658228184424664121374) (lf 3424567)) (node (lf 106113677861009) (lf 140200551866543) (lf 131407277777095) (lf 3539301))) (node (node (node (lf 86321394720901) (lf 102265050841116) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318601250) (lf 15906513101) (lf 974947)) (node (node (lf 117108525670533) (lf 126456320278586) (lf 117108525670533) (lf 117108525670533)) (lf 864788446912512144) (lf 5973401685) (lf 3244301)) (node (lf 846764701413228692) (lf 4094124077) (lf 106389051217826615441096736) (lf 3506497)) (node (lf 15235080355) (lf 565315) (lf 7047258153) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 954875284410613892) (lf 59930565189677)) (node (node (lf 2214731785) (lf 13892911144) (lf 2214731785) (lf 2214731785)) (lf 130303739076749) (lf 114912791199888) (lf 1908953)) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (lf 1387141673934684180) (lf 6376104027) (lf 3440925)) (node (lf 12819095703) (lf 139101174472861) (lf 1876069) (lf 3539277))) (node (node (node (lf 7231862348606289805445) (lf 15033491552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 12101460473105837752328) (lf 1135037413930598604)) (node (node (lf 10134659219) (lf 117659287601196) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 12544200349672429731860) (lf 115457101795695841518534718)) (node (node (lf 50029725442067) (lf 15302516836) (lf 50029725442067) (lf 50029725442067)) (lf 12819292311) (lf 68725987057741) (lf 3309867)) (node (lf 87046201075363972919820304) (lf 96114251527134608856825886) (lf 1044961022799544484) (lf 3277151))) (node (node (node (lf 2751668233) (lf 10201194520) (lf 2751668233) (lf 2751668233)) (lf 10920940892388331913224) (lf 1925339) (lf 1144045712428351662)) (node (node (lf 1677893637) (lf 126456051843126) (lf 1677893637) (lf 1677893637)) (lf 3288703017) (lf 103367511432038939215052822) (lf 3227907)) (node (node (lf 18143888187405) (lf 138552827412566) (lf 18143888187405) (lf 18143888187405)) (lf 105016045559987) (lf 140202833862871) (lf 3359035)) (node (lf 8264866511433774596240) (lf 7084410014100092207262) (lf 1071984270166999206) (lf 3506535))) (node (node (node (lf 112710479093893) (lf 10469629980) (lf 112710479093893) (lf 112710479093893)) (lf 129204227498147) (lf 1062963875027648652) (lf 1007699)) (node (node (lf 954848893111279748) (lf 13087801408) (lf 954848893111279748) (lf 954848893111279748)) (lf 483379) (lf 5973401625) (lf 3260687)) (node (lf 2214846491) (lf 4362575917) (lf 123709957996704) (lf 3342661)) (node (lf 24741763391523) (lf 1614019) (lf 128108608659625) (lf 3441021)))) (node (node (node (node (lf 1409392645) (lf 12885426183) (lf 1409392645) (lf 1409392645)) (lf 125905692565637) (lf 6912925767) (lf 8389501005)) (node (node (lf 5436219409) (lf 125355600674856) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 5704933395) (lf 8255266875)) (node (node (lf 10330573015638421454856) (lf 15436636262) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 65425170161687) (lf 14967070931) (lf 3244321)) (node (lf 18144022470681) (lf 1135012671898615964) (lf 13134550210374361710628) (lf 3473749))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (lf 127004935774371) (lf 12101532535098593280008) (lf 1957999)) (node (node (lf 12013723795) (lf 138550008840236) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 119311307530389) (lf 140203706269886)) (node (node (lf 10404369013426501148690) (lf 16913129596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1499305) (lf 105180088500219139439820828) (lf 3375413)) (node (lf 123705863954585) (lf 106115691405471) (lf 61029808365639) (lf 3490145))) (node (node (node (lf 756688309476966532) (lf 123155503644696) (lf 756688309476966532) (lf 756688309476966532)) (lf 15637815465) (lf 6241787981) (lf 909361)) (node (node (lf 5704491029) (lf 12482797626) (lf 5704491029) (lf 5704491029)) (lf 4362477609) (lf 122609976631495) (lf 3326211)) (node (node (lf 85837127663780156267462668) (lf 138553498501216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 855787295844221098) (lf 140202699612319) (lf 3309885)) (node (lf 2886000675) (lf 4362592305) (lf 1908841) (lf 3441009))) (node (node (node (lf 9961593105864873607174) (lf 123155772080156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 909391) (lf 679987)) (node (node (lf 47830433718291) (lf 117660629778496) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 6510288921) (lf 3358995)) (node (lf 2080595991) (lf 4094009373) (lf 6913040483) (lf 3408201)) (node (lf 6778298403) (lf 1613893) (lf 7449960491) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c19c4adf91ca2b7a586c305071a2c22585c305161309e41af4b07909208244304b058c061aea2a6c38306e621ba2a4c54d0a92270238ec07f0de21fbc38e4b0381b6219a580c64b0d752bfe24284810af12bf611986450b951f7616782e10ecb0edc3b2807e8def1f7437b4afb841222ea57cc2f514792bde1c383c107d92bd64fb808f05ce0fb2579c31515e31cbc1284aef893612da576c2630dc60c42575c20f0402227a574c2f513452b9e06f884695cb0f4c1ea808e95c7126c26a4ae18b12175256fc81d011d2b76305827a95b7084c13a829895b309d40f94ad785ee0dcc18b4ad580e6070c0ba47758fd61dd2569c10502392b463658900959f03f408e4acd8b221a22197c32f0d752b2e2f3841f159310d426882270ef92b1e27284e709561592562c96b0d26236a561c9590d2a236a560ca910e96047a55fc50509c52af618989ab096d2aee1bd89089573034c55847938f26111255bc4a509912ad627d80db15612ace10485ef04ad29ae2bf85e5146e29ac2ce4ab182422abe3a08312955b0bdc1b5831295570bd41944aa9891e10f2553c6830bb9098e33c867d0d52098c2ce4aa5893613bc20284b913c2166a551c5e7080e2a842e485c5046a19044bc4aa18b0a161c4bc4a9f8a6612da4c9c3a305fa0f8c4c98a90953b19dc25b4a9b85ea28ba36bc07f0dea1bc43f587ef0dae1c7400080c7036d2a6608080fd13192a5e1048a9585ea0c524cbc373132d29a62028a68952719fc25b49dd8f4a1cbe4ee872e8f3b1aa43ce84b69523041434a8326951f17ec2db4a8d883e1722545c2eb05ce023a3e5c6190b35098e13187ca949b13fc52647098fda1c22387c50b09891bae375870e8de71bcc03f4a8992ea1dfa543c74102412a161a18a5295070d144844a81883e15fc2e24a7f930e0c5a53ec0b9029d29ee0ca814e94f301ec15046e78dce1cba53bc67b0b3929d623786b28e5b1fb43964a7381aa2932538c2fd074608cc51e89c504a91e363c6844494df06cc536c2df00ae095c09089ad8e5e1f8c385479b935a1e6a535c7c70e5529a62bf859a94cf1d1410786e70f9629922b5c56b0235299620285ed0b45298e114825094c313ec0d9811a94bf037c52c4a5d880a296e2cf867b0971296629a8a5589f2295252bc40513ad295620284ba94a71b444844a4d83562932528c6d112c1293e27e8a4d80ae0482525c3950d65292606d84b8948f103c2dc4a458406095a3c7c7b10db7111436d878e931f08bc1d683248e1b1f043864743931e1c22371c7430e8a1b8c37387f70f961aa433a859c948714244e44a4186de0bdc4d14a3f8be6123421e4a3d8d2608cc1924a3b8bbe166c2d1857f041e082445e85f9111128e601e803f065128de2f2823304a128d63448367094e06440a64a33846617ac1294a318a1613323d2c0db0631089e3fe87a48447088c0038226945f0e041884a2d80fe0ee43b2c6f70fba1d92515c40f098928a625384ca944f087420a85b6944b154c25584e08f13129c26246d38da61e242224a2385ee0dac1884a218afe167250fc327064a042411b823513192876301865505860af41af40998876026421a4a1b81b613f4189867f0971286634e834e942f19d433c8a158b3e284e4c38310942307140e389008f3b1fdc3f6879c941f1a3c1d8832687970f24047814107960d821e4c2730791283630882868f171e2c222471985fa0e8c1a843c987920d7a374c6e90e31282e1b587f894130f3c1e8808e940f155c35e4a0584ea0d92501c4a5098d278e1de89e293df0d841b2818d13dd2806172808e93ff0e4435749fd8d06131a4fdc3970d5d27e61bb836b115127de1e283c7011d27d64d584b893e70ddc1bd88be93e326ac18b49ef8576023a4f6c5890b6527ae30886aa93d311cc35547f987460f8a131c7e30ff108f610982e5047a098a4f3c31513cb261c2cf49e3877e023a4f0c7cb0fc61e7a4efc2b5031a023a4eec6e70e891c6e375871a8e7b1f8c39e47c78fea1f1a4edc3c106c1276625384c693af126c25c49d5870614ec35447118fe21c4239cc7f50e71274e3a187ed0e751ef63de879a93a318c435649cf92ea1daa39ac7f10e69243e4878014939b20bc495808e8f931fb43e448e191c2207400a49cb92b6259c4a985570d7127262fa8698938f0ca44e2c9910e51270e0ca814c8e971d2c3fe8704938301fc22286f30fe21e2a4dfc683097a16da3dfc7c10f7d1ef63fa87bc937b129427247558dd61d524ddc191017a043a4dcc7ff0e9f1fb43a749b7894e1a224dac4890cd526ce11985c68e931bac3a449b1894a13824d7c11d0e831d044d6c7f50e0d0f0e1e186bc93571e843a349a981ca12a426347e78fce1a024d3c07305451bee3bd86e180fe1b8437d49a580e6023a4d1c201062126861c0899f841e0c424cec2090621266e17b89998d520c4c4bb87f68f431ba43d0499785ee0c4a4cac2a3053e079413e47f38fea1fca3e8c7fd0fa1264e3b489918ffa1d2a4c7c7ed0ed92636000807f0daa1fc4379498b80021b6636c86d6931316744c3c745130b1f8c3e54983895613a24c0c2f506251dc6375877092ff03e4193497d8fea1e6a4bdc083010a0f5a4bcc001088a1b5c3f5878c92ef1b8c3a149758fea1d024b9c1cb0376023a4b8c393039a0fb222ac455002925be11b86470b8d) (q (ReplayFast.packedGroup 6 0x2d3a5e2c3a10d750ed616b82df11550ece1da83b30de52f0e0fd859c97832eec36d4bbf84a2006c12a46438daa262c37986430f192ef65d882fd118d1d7e1fd83fd0d110006000875e977712dc23184b88db71b6c3d885409773127409c852d176a14725dbc1a3030a046a5dac49d0a2e12da5d9c0db155906de38e81b697630fcc1fa87e6975b225c5d64baf8c361e325d6c009002600443c14bab872e21a25cdc20917352ea6392823a974f02e407a4ba58c2616042ce4ba3893a149c25b47eb80121faa5b2cb650e552e862cf87cf0f9a1d243d083150cfe2922378c13506a903ee10087a50e8a1cf43a38b5d050e0a0c035806701f51b4e143828300da09ac36986ec81f7036c17b826904ce09ac3c6879313161b8424f813501f61bc25cfc8ab173b0cec4534b5991f62d625cdc4fd14b92e663d28b978e82293a59fc009167d2bee1008afa972b1d1c3d08a48972700f401d811c97231cbc12b4b8f84022d825c6c6ff0e892e2e2bf85e50b392e2621d859f170f1f1c3bf4b85930a167a5c1c9850b392e06102859c96ff180c3294b7d836606a443f4b7b919a004c00480110f5d2de62698b77844e1c125bac4fb01aa14d425b4b738b1217d42da4b718baa1764160865496df15fc5b6c4050b3d2dae2a184890aed2da608287470e1a015c08e456b820a126c27d873f0e8e089c38687a10ad52d9e11482528fc3036c18a87450dce015c51980db062a1d1c3a2870d0e061b9c27d8b6300ae17cc5278253147e069411786fa8ad71f842b584b694bb17c452e4b6592ea29025a1c00916852d8e02881b102412d8602b85f304ad2a9e55384e896bf09a42c381e096bb0b540318286804b101c0124b5b8a0a2c9a5a3c009168d2d66009801100121eaa5abc7330f0d2d565a5812096a70e543574b5181a60c4a5a7c0db06252d3630e8a6496971bf438545ff8bfe2d26000873704d92d1e00880130ecd2d161d8868f05fa192459b83249687004c00888e09683015c51f4b3f802600443c84b3d80ae13fc51f47eb80261faa59bc22f166d2cee54887e10742150c35e466d875a19b259cc26713192cde1158a98966b101c25d4b338ea61c8426a4b31845607dc12946fb88f61bec20b4b2f8c221672596c5f50b122c962db85b5161311cc02e4aa3840a095a507c68f064919b617e822f04ce0c94336834e924f192c2ea4923912a22444c6491f832202f408a491b871a01cc14c4917922a24c441a898c9227192c2c7860e8c6f105401a86370545243e1868b09002123de17a87ef062623264ba874c915f162c3444893860a0f341b34875861a0c2c22942f985f20bec4c5485588e6132a417c305079a0d7a173c38705ce0bac406482b8b021f9a412c619113d20364f1808f02820d8a3fec30b06c91fd634384ca8fe321a410488808fdf0bd419347ed85ea0c923f5c0110fa91fa61fb84ca80fb00bc03e47e38d262a8a1e5c38d07951f8634a8a0e802b20dc00a47c190821f023dcc8090f711ebe40c87ae8f5720843d547d5905e243a3cbc8330f2d1e5641e87948f2320343c8478b90761e2a3c2c8450f091e0e40887828ecf20543b34459905611621fcc04907f1108e2418422884b120c212441788f60fc420b4459904a1162009c01308b1002600484588023004422c4015922e00523e0c92300291ee642a80148f5f232400a47ab91ee00523cbc91300291e5648f80148f2321d400a478b923600523c2c92700291e0e44980148ecf22bc00a445388a600521fcc3f900290fee1fd80148893112400a43f787ee00521fec3fd00291b7e3b386de888b1ee4222407f8f7201fa000c7b900011c963f587248ee71fc43c546d58fe21b52372c7ef0dc902d63b980b48e671dcc39947818fda1e023acc7f50eb11be63e086f88de31f0437847218f821eaa381c7c10f0900963f180248e031f8c3f046ff8fc61f5237ec7e30f0514763fe851c83c31ff40f046f58ffa1bd2340c7e90d0114763d7851c88d71e5c23546f98f2a11aa222c7910889078639081e0816b1c0c05a46f58dfe02d2378c7010169028637e80a080ff1be403f46e58de201fa36ec6f500fd0096372802480031b7400046df8dbe0002551c4011545287e3488a1e8fbb0b7c3ee4a6f8be629ba565c69115952a6601e8a9894db17cc53643cb860a0f2a550c3f5154129ce27c8a72943b121c50e4a0f89e22c924b7c69312dd0f2618283c88c930bf4507423b807e08ea11cc03f0471154623f86488a9f11f42a8442188fa153a206c3ef0819105e020842080bb0fdc20b40438086017202dc04300b5125e2408496892b120424a4111808a044208ac0450229043e022810e822701140894247808e091a122c0470489194e24386528487011c1214565890a1592258c3fb096110661fb841888370fdc20d4651890e194232ac4870ca9195e24386568b2b0ff42ca4567890a159a2b1c4850ac5108e1fc8422884b0fe4212405f8086017a56ec2bd15b926ee02289ba96571914594c57f0b8d2c9e2ab8574964b126c08284d28def1bdc03f46d58daa0002591c23304a52c8613b829a963f04ac05849df930a168a3abc7fd0ead02ae05589de963b16340f94b1b8fee1aa258cc67d0b391f9e3fe87e6962f09d41af4b1584ee07ca589c0e10db304f400086d90e252c461ae829895272a4c1894b0f808a) (ReplayFast.packedGroup 6 0x46447786990a22213c0828695103a108c35586af0c5230b42c483690baa176416086550aaa1af41d08aa482331aac308860517fa23a408c88ed0b7a2f5446e41198bc604625eac629185a1b1c4798b438aaa1af435c82c30ca52a9606d88f694c71cbc5b0411989de107c348849b0afe1014552859b0f8a1f34113870309aa134421a843b0a86122408c85710a22213a302c5df0d56237434b86050d5e30b431885f50b5a17ec45488ef111a298c3c488e694c70b641b4820114361d14373825116c208cc5a14a1b84022f544d146058d56184446e88ed0c0a239c357836914c60e6443780df143622341048319187f261c5324a1b868e17e442788ef172a286c4744a638d5e0da430288e711da1aac30888a914c61f3c3a4820f06222f563d28c40968730fc4274a63880a28ea472c20f0631181647686970bbe1aac30888e50d5e0da4302833f068e17e4461884f11de0bd42bf8a6307fe11cc20c859b000a001c01987cf061e27f43a489b706222d0c107862d1151298e34982f5146213140628499094a0c4c474873f020a13dc20f8bd48c0b1aac34b86af06d223b42ef861111ca2234302884f0682230c10482f506221d144c285a307fe28c426280eb094e0e6c31a862d16851816357888d11da082434b85df0d56184447283691886181431a862d07322d0c43784a701a6131418c83ff13bf277c3a2460586d223b410486970bbe1aac30888dd11520e6c1698c450c76181c3028c471462131406280e701de1a1c18c88e10e8a07cc3738a62988f177c1ff85a30f9e1ccc5b04c4588e611bc51881690af5310e14a82228f7b13f406d87bc943720742de8a1b111a0d1c2128b6b0d8e23ca50dc57f0bbe0da410484050b3e1f3c3e687490f42286c1888c41909e0bd461fc341118530f60c785668f371e6c08d4c3b8fce1cfa5cac4ef080a126c5ca886f01aa06a44eb87a30dd62fec08d888d020a0cfc4614b9586d20e64454820f172a1e9261cc4d316ee046a61bc5e9046619141948c170b8d30d65bb84d4986706ac08d4c318e421f5a617c2df16c1301660286b8985b2394314862f168530ae2c485d898531a1c2634c2786ce0d7c1c4814c984b13ec17a80db153e308e4d58312984306cc55a4c1f86e623725f0c5031361295615f82c10d75006e06b801b02421c1c4ba897d062a008c524401b8036007452a4ba187861f0458bc30b162d0f0e186814506c105662ef8117108203541e18159114617e42fd8969084a259432d895716d625b41a186c7120d2dae282855709c2139c2568a07067e065c087465b880a15fc27e8691083e2a944eb87990f3e1f4437e85c50cb610d2200c76b12ea25f450d41598786177c4208ba112ca17d44b4842508021c3438187a10e422fec483805709fa035449e883f149e04740ce80f916d6255c282833b09ce139446c855709321a4c11982f501fa25b452484b717761914203852d02b22a841898b8d0b8d2dae27e876f8d22126c20f843d16d61342200cba112ca17d44b483c30bbe1dbc3a987310e8e10044838057127a248441f8c1f05c20b3c19d88d90d2608cc17a83291466040407e820717c1307e02b82550466307619d88d8880313f406a893d124220fc0d482df17f60de438386eb06260f8c4be86c70ce619f433f83a1096e25b4503852d0802255a5d0c0d50bbe13f420287bd84121ef433e867b14ab27d418a496f8b7a17f23e1c2f515e51ef61048ba08787257c1e188d90f86228c2fd87bd12c91f0e06a85df0f7a25942fa89690d2608cc02b8a4d0e0a1c1c38587d112fa1b9c12a865f0b8e19ec5ba47bd8a6a03544b78a548787257c29a81ab09f603543de88a30f8612341e147bd89f617ec4b2848d14aa1ef41e147c38f861bac52743c38ade150c36886c5120e0f0c4b6496f89f61e8c37581ab0242046c3cf89850f321f442ef893d124229342028053009a228c2fc89690afe1a4c2cd896f0b3e196454c81dd0b8d306e0c5810e983308cc51e85cb182f1bfc3a84c15898a131c609c033083130462aa857497db185c5f64c0f8942128c4bc454b89aa135c251898b0a950c26183830907ed152e3c6854b0db9303608180ff1319302e10282d70c3a29aa604c5571361301e32686ba8c8708242ce4401883e13f402b87870f5a1f6421d843d15c617242e284070802124407f8103045a190a602c63f0b89300e4d182010e8a1b9c5194c0187260fb25ffc5d90baa0b041214bfd8a0a1a625fdc0d50352293a584c5f516112fe61138bf78a861342599c69309fa126c20f810516660ca2584c5890bb217543278243000e078c5b98b090b6d2fd645c839310fd275e27889d695df13c4577424b8496171a5f9c4fb153d2fc61d783ad0db9269e17589a697df127c25c4bed8b022e025f5c1790239263e17e898e8f270bf4080879297d319ec2e44be786aa06041a74be58f1a160c4c54be38e6a1bca5f0c6f317bf07e436a4bdd85fa28f23c7c1a50202047a29fc78f0a7d2f6e18e8350947328e440b4bc38b062f0a5ecc4ab0d112f5e029812097ab089c26a4a45809629125e9c1f7045609425e8c22f06492f3e2c685b88fb7095c0ee82548f270ebc19345518fb615422ccc61b0c2616643c986df093e032c25c4bcd927e004c00480110f811fae49587ea97970b5412b4bc980a2069c0904bc785ee))) (q (q (ReplayFast.packedGroup 6 0x274446811911e20d0c641409f834a151c5bc811e813b323464288c3023223c404f88ef07661ffc34a8105103a177c2fa88ed00ae13dc30c8b870f5a1f3c04e82090b3a19ec269817d030e2b0204ec11911e220743608c8d00ae177c3ff83b3190a230c40d88e3013a1c1438589910dce26c204ec09f11de20742fa88ed0bbe04644788619170e1f3c5e187e50f5a1b044798c8b18fe32343ff84f700ae321446181050d2a0ecc40d88df11c6047408f86430cf6134c2a1809d0ea21b9c62582e1059e0342625cc8d103a015c2ef8c8518e2230a04ec1050d2a2a4419483a10fba08bc35f87650c7e02743354b87823223c440e86c1191a1ffc27b80570bbe321446183b31036238c3aa8733131a26c654887dd18e11ece3d98420931b04143758755023e05ec54846d7935e2a5a068c6d701a206da473c22f0456263240ec81d11ce286c643481d990a230c64687ff020a1a54267809f11de207427880db0846015c62548e98332043a3ffcc8b11ba23a404f88ef191a3214461811911e2015c4d885df0d2e17d447687bd0c32082447384a50ffe15345ca88eb09fe313424680c509920ffc21f8b870b451ffe1048c85118631443a289850ffe326a5cac4c7039a13142bd80ef08da10624d8c8e918fe2ff447547ff87fe13123a7c1f50b6d16fe4c887d10652172407c841d09c9027e64288c3191a08cc2f58cad11d204644788c89013d0ece64282f51185027e64288c3191a08cc2f58cad11d2015c2de881d084a0ecc394879904aa094c17082cf0b7e0bd404f45bf81f2139424c81f91961027e6468c85118617ac02b823307661ca412a809f0d260ca43a886ff0cbe171a1d9c09f190a230c64682330bd632b447485bd103a10943498c8b11ba26443e885c70c8a23cc5ca88e7137a03e4555409f990a230c64682330bd632b447480570b7a207421286931916237408c88f10cfa31d404f82550e52264419480f9137a0ecc473409f990a230c64685bd103a10942f58233195a23a463a857d022e027c2df88e7094a26c40cc810f017e1a222dfcc750bd6322c46e811911e20ece5ca8c80813f3214461867d0466323434985bd103a10942f58cad11d219ec2c38c7511c6206c08c88f100ae19d404f85bf195e25f417082cf19620ca43a787ff1916237446f89bd09ce239c2a184fd172a1d2c4798ca307661ada658cc8d190a230c46f88e301f22a644de88e709fa036420384b8995f08cc349874d0e560ca451e825502021b043ee4c75990a230c64682330bd632b44748119191223c204fcc851186323411985eb00ae1a4c04f85c90b9619f431f865f04aa1ca44c88a3d0742191435d88f2813f321446182f50bd6323464288c300ae08cc3ec873304a609543eb87030eaa32b447485bd103a10943498329147a03e404f84eb09fa26f4473409f855232144618c8d00ae237c471843b087a008c04f8c74995b1a4c08284f7083e32a426a867f0cf60ca4655cc170b9132a634987ad0f521d5437f83290cfa17220cbc55709c2139c256810f032e1af2653c67f09a932963498105083e2b8a651c0cb01b21b52650c5570a0a139a64fc0eb099932762cd8b870869323642783451919326e08c88f1193318642d14ac9880a2b222a2c5470a8a2702602c5431809325e20f84d4992b034c0d48a87950e0c62649c6f30dba1b5417c80c90625324630c820915661cac4ba87c7191f2c641884a218c3208245104c8d91ba322e08c86cd11e1063e0c786bc990f046464388f099131414643c6cb11d5321608c88f10676320e36688dc99031b044794c7f82321b2c4784c7d93ea0c6263dc2a30532181c13e4c7993ba30ba639c5e7083e10f2595c5e116552a06346864515012e5619d8343068a230c446884f01b61a6446f88e309fa015c6398c7105c20b3c63b88ef0bea2e5263bc05705ea1a4c1198a330e96081c63ac1f9153131ce02b84fd01b60464478881d0e561cc44ba897d0e1a2a5c08e88ed01f204142fa88e9084a139427384990aae2fcc4754c719566095447682330bea23ba637c30704820ce2636cc3109ad31ae2c685b70b6a18bc02e4c6989ca13840cc80b7021d319e100825698cb1624226862918af2dcc376cc570b651b9637286ed00d92ebe3188bae98c7126c2684baf84362dca309c613175d318625284c498bf134462ec67b0b892e6606d8b9898b7034c5264b8b84122e2a62cc5d903c62ffa62bc03500b93156557811a98a7107c2e24c418a861ae23bbc6df0eed046608c88eb18821b4446e4c5185ea267207bc7cf0e920c62079c0f3000a03da627c503140531362ef88df11c617d44768a970412123402b84ff0e8e1d1438687030dce04745b1843f04a6102459b4c4b85ea1d2c08e82290e0e17644ba8589152e23b2624c5030d3100060fc820700020e123a5c3290e960472623c49b096e13444be87a6988b1c843a34c438bea2ff208cc11918832d4c4548343111a080419d88c3068a213c17a86af06d230b64d18bd58e8a1b9c302c2d716c10466302811911ce286e28586988233181434c8511109e0464461833f111a286c5cac8ed0f7b17c43de4a1b8c0a0464461833f111a1a64288884f0d562374357863106d222a416c8a1b0402298a3dec4050f79046630286990a22213c5fe88e911ba04644768b950d5d04663028bfd11d2) (ReplayFast.packedGroup 6 0x29e285891e80b734bc1858275001a001c502838d00b603ac28789a50d060d7c1b283d903260cf4053829f053208f40f18c9b15aa282264dc50f1236247e2fe8698814f064c05582b5011e029c0978337123d0cf61ec8275071a003456d833d05d2282453c405b871a016c58b4a47842e18cc52346b185be227202dc00d00b609d417386b119361b446954d2f894a140c4d24d058d961b444834a1d8be617b444f423d8c5634c2042c2f51521016e1ec86b1061609d40068007140a0e3402d823d00be0a7c14c85af03c607a42fe8d2f00262874237808501620ecc6678d04943b282448dc689143a246a697c6030d12246e2ee84a508450f6613a800d000e28141c6830b00f601cc00989e31412164c3fe819307960f6415f82c3052e183a11ec275001a001c502838d0616084c56d891b00f6004c2c987fd057e34ca02dc275001a001c1c68d2f0426246c02d823d0ffa34ce0c9808e9a5f1ac413a838d1a6620bc1dd8d2e9a6f015c31e4d33800e017c13a800d071a0d241f489e300e60a7c69980b08d6300340038a05071a1ac469ac6350c5a004a699c46f092934c631980129a5f32346954a79856a29e2669c2f519a628f253cc2e707b1269613a800d000e28141c6830b1a5a29e410b858d057e131420780130c561ff41508193134929e62628275071a0c2c003841908e629e40f486889a5b0e3458b4d2b9956257a694c50908450346688811d01a21bca507c3b1141d349e35786ab0c620e6a5d5c89d114614d45d54d2581ba0be2691c741063128161c6814910ea281257ac39302e201cc57a4d2181b612da68fc3c106bd34761de83629a3711b42664d19841a0be268bc84d0f7a233a68ac5330975344e134898a9a2306c4028811e9a1f1ef44454d0d84e60a62685c14906c1342610381f91315341e2ab85070ae91c7638e81b49a0b07240e58d03920e2e86368895e8827104c49fc7bd12c9104e368895f071a2c2c1828d03071a24fc1b08ba10292104c0044d03871a2c2c1828841127e0f2c1b08ba100e605240048633092611da680c6c712d933fe1d086bc99fb0c2c2c8821315b12a8e2f88aa299f7129463484c699b30e341b04cd38eaa1f3a65bc14902e5324634185b28c7b17bc6484637882218da247c053091d18e62528cb685e318e4226863c85db0bb404282f08fc713e43f140fb86fe03ea3f0c2f50fc132a62f58ca897d31a545f44c0385ea300a31bc02f0c6d123e27f848e994b0fbc6694c6d89ee31b22a2c47d0a89239e01f88e6986f1a3c61b4c0d807a303260cc6931831152623e854897731a845dc4c5d8d22317264ac68319b128862f48a2098d7001c6354c1f86f232525d0c38d1741303e1f98c0e8cb7179c32d480d87122032491c80f124508762fb821c950317845404b5f89de3292590c30116bd29a63158b208bc7178c5344b4786f6307a4d3c393134d1bee02086fa924f163c49348b391662d1a2e8c0470ba101f623a807c884b01242124b21842e2c8267cc38d02ea05bc03a81450f0933964a1800919c933de2f482df04a133d63978310995328cc5ab843c8fc71cfc3a387d10e061f8c654448f891e06c421e8b4b023d33ce13c836499e30dac1d188f69867041427a8c32995312342f3843497d30ca4654875109aa1bfc5f44bdf86260c4406e8bde99d308cc6744cef881208442cf4ced8c621aaa675c04f146533a62f58cac99cf13dc62a4ce59286004c008878499c711b424b4ce18a1612944a84cdf8bce107c62ec2270fa2317426a4cdd880a12e24cac07b1329336e2fb8c2a98af16242ea8b71089a180c62b44238092108a66cc4c5098e00cc05b83fc99af083c30e8cbe997b313c60984c485970b2c65e4b6f8bc62dba66ac38d028a05ca546c5e30afe2a32669c403081225e2361c86710a21b0c4324cd1879a1aea667c6cb19571b34480468189aa1c84340432d8d2632ac1964c4189ae18fc6204a7f8c3a083c53f8cbe98db1a4c20f810518da1712666c381041e0c5a665c06f02d53326366886483231b2c46c40bd817a0642663c8ff05b222da662c8fd05b222d2661c6cb10bd330630c8cbf8afe17842ce4ae786d20e5c573831696571a2c59544ed89da32fc4a384f5128932fe27d84f112a113b642d885f09da217265ec6f70e2a270409e869f06a132ee0d98c82832306440884cb981ae01340904cb78a02131a65ac5550d7917462e88424996714ec5774cb1913a32be3de895a99472584360895e99372b444834c8d8da2322e3628908991300140078224990f037c069885a87f30e0c1bc8906843b162410e821507f2176252dc97d0f8e296a59fc9750fe60c4433c86a890f321e459f4c85894a140460a4c8380ae13fc09042bf85760afc0f94c8186ea0d4263fc4590022004c1fd83f90f2e155c27484e10a0e043a626c013189912be25780b90a4931d6008800901e131c6100884b117a22dc1198cac989b00440048459061e1d7a625c20905f6032418a4be5897219ec2cd4b878b022f925bcc64f078a1aea560c4c7098a03141ff89e5063126c639286dc82b7056c0b08519027d0aae15582a70b8d22360ff821105f21b5440ec0cd0625206e188867d0b3d1ffe0ff898a8c8708242d143b3839206e404741a58a0a2dac34c85f908490466278810505ea036c4d78b4e81a3035c06486d4813b)) (q (ReplayFast.packedGroup 6 0x321242cc95f0a0a255a417c67319ea095a3a7c67306220c4c104874e901b2554627894a8e9f03141748c4f12a51d064a98631116d012e339804b01ae04843a083148caf255c627894c890f292418a83ff0e9d12162028a488117195c04586c711f5022e1a1808a89070e2c3564451820a2a92045c08b112d113e20f84d0888f09040f941d39a4a0c62046c9b10475022e32b8c3f11f6022c42c81d31019022e32b808b011a233436289330a0a142c497892b19d21ef449d89a5126d023661f833b11f5022e61f88fb067623340458483090a1384497810519d224ec4d2893709ee015c3de892b098e031436b408b822e111c1d08657187e23ec1248483089e023404584870d061a1c19d88cd07620274228892f19d224ec2ee82430902003c613448183d6090a228c483011612145814447987e23ec22382f508a1111e61f88fb088e114619d88cc888f111c2278451187e23ec32b848509021b14499882f10f2074c42c80d30d1e2a9c3a68975152e24dc4d28c8d127629e4282823312562ccc4974c8d8cae121424086c50ae224ca553caa7152224ba61fc6c70cad26962fa89a49607139c256810e83a714440e94a79890612145f08a79125d2bfe1008318941f0bf45074aa7890612142438a3d064a0c9c49d822901f22a9a0e9c1d315fd2b863a286e715b717ac1284a798a1e33a442c4a058412094a4d2c483090e2b824a1c2d304020a0a17fc2ff01fa0ca248fc2091716261c511491b8412284c5c5482f839a15da406c6c51265195e24384850d72250a328c6d112b915ce1bb82f509b7335c1078a1287b31b4446942ef85ea0c42149c4a51299072626d84228387141421140a78386029a095c1830235029e149838d04ea072441780a7089a194409582a085d3252406d886082570eec09541c9814e113402d838d001a001c13a83d90616003c17482e71a3e0a7c23786510256278c0e4817514f203d2095c275071a0f6400682e70532078c053829f08de016c003800f058a20341d980b102ea04ac07a42e985260e3400683d905de34b42b980ab0cae0ba43fec14102e1195e14982ef163d15ce56d8b1e85df0e340068007140a09d41ec891b05262c5c1d087fc814f0a4c1c6800d000e281413a83d91236004c58b85930742029c14f860f05ce0ad42b982ef0cae20bc3fec6cd13490bbe0538275071a1ff40a08c3f05dd15ce13a838d001a1ff40a083d9014e0a7c17382e91919029e1c683d904ea1ff40a082e905260c2c67e8573111e347c0534573871a0f6413a800d000e281467e891b0ae60e340fa829905ce0824481457399fa0e340068007140a2c5c1d0829304ea0f6448d857303862414150882f123d15ce0068007140a18441c683d904ea2c5c1d0829300b6246c1858d1f14020eec2b986c112cd15ce2b98cbf0d8225aa2b9c7cf0e921f146808b030ae534064c88af90d82236a195c20912c50c8e1958673064533f6366829299a71ccc12a41c39402070a646cb1f052530fe13a838d105e28041508292963f1b344474a01871a28041dd8b1694030c2c13a838d0526280468f80a7163e0c2c13a83d9071a00340038a051236016c14982e7053207d414f86111a3e0d1461f8a951a2e235261fc745130a1b044b38a65129d2c7e1858275071a016c1498d1f16070d143608b03129d29e61f68b1f13c528de3a0811a92271a8c3658ca283870f6402d8293071a00340038a0504ea0c2c00782a106be0f3c50481c301ea05d44b98cce8387070c4898b5b199d244e00784b115990bbe13a83d9071a0a7c0068007140a004c58b891314f10a8636686c112110a4e02d838d001a001c502827507b2246c1508d35129a25941498adb11460bbc1a287bd10c90bbe0068007140a0a8469a8275071a0f641498adb1146246c4b2805b129a30fc1c6830b04ea0d9451b816306be00340038a05054234d41ec8293053207d456d891b00b62534308838d05de036c4328ad5038e2824646895e987f1ef41a08864946f0e3413a83d905260a640fa8adb001a001c50282a11a6a246c02d894d0c22003c0ba80c501ea0d04177c8a312ca236461f8a968527001c1c6800d140a09d41ec891b054234d4308830b05ce0a4c17788a305d205041b242ef920e0b1c4b2838d05dd106e33e866f06490bbe2f78275061608241778a3704a208a40f98591083528de10487290e5626443e38b8b0b3a25a42be866f03e608a412087ed11b10bbe1d08b1685430e340068007140a09d41ec891b06160a8414f81f504260b1c1738cd312ca228c48382ef083725a4680882f06be23641d08a3685df0e341ec82750542084c006829f05ce106c05782ef056a2c5a20dccd3071a0f6413a800d000e281448d805b08360a7c173890708ee004c4898d0099a70e343564a37946e271457c4c9b86f623121ecc38d07b22c5a500c23f19f90ba60068adb05d228024d2c905123f240c4628cd3144115ce4b18a9711ad0cf636588a2814f1b04452405b84ea0e34185800d00b6142c4d2868306be0d941ec8193014e084c56d82e9057e023a053c38d001a001c50282750616016c28589a506be0f6448d86831a5e15cc19e80a69237085c11e82a08ae70f3c1e6897302ea03ac1e08348867b0c2c13a835f06ca064c0068567067a02ac15a8573015e023a19ec27506160a7c14c81e31235) (ReplayFast.packedGroup 6 0x19cc487896b0c0e0e3c1cc8d2712ce27ac48d490f80be121c3038399110e034c0d4890f1392259c10488fa921f19cc06984eb10ab015c55846078cde19cc35689d10c22259c10485ef0baf2624188405f80be0d0c19f8c3f0c0e1a4c3fe85f90bae2ff4681837b15a11ff64b4837b1209181e64d88d88baf34e41bd83bc89bf23143498904892b21b4349888287931b4443f43bd918a1a5447f427b8da200520f8c62d19c9017e1b48487022e30fc1e4834900be0a4c0f8837307060e0404e88a710d60f04349869507861aec35e88bd116e192c3278561021e0ef424a827b1a3e25c42e784dd0d3112561858acc877b22dc2ab88b91026222445384a509be22d45848afb0fc107c6243829311b2228c41f88bf1a721a4c34a820106de25a404e83c1140e257c0f886990fc2140c4a6429391820e044b6405f879230fc1b483bd013a0dcc1b8805f110907c62ef85f512ca08243de88971299017e04588d90d2625a408b8349090e25b469c884116f20ecc3fe83e7078e27dc039805f089605d453e8af480bf022c039884116f20ecc451811703e2017c0ba803118f5017e039805f092a02c20f8c08b0b220a4c14c81f104ee2f640094293842e079c4b286890f7a0a4a24ac0730486125413e860d0c0e192c4d385d70bea089224ac299044a17d45fe84948ffb121c4b68d39121e1aec35e855d168d0ef6045811707920d2461f8369090e0ef43fe83c107d20f9c4b6884511b60e0c4f18693110e01cc4b58a0110aa157c1ae817090ab11240a281708ffb0ef408b83c9069230fc1b48855121e0e0c3fe8d3b140e1b2c43f47fd822e0d2458b83c30ffa000c40c86950f2e281c69ac6cb002934ce10486190b3925c6342868717fe1a5c27247fd811601ec1e186bd0d762c5c69a897104e60ecc57b87fd151525c6045807b08960d8c17382990abe05044b8821f1a660ecc3278b0b0d261b2c4ae4b0b9116235446780db14f1243e04586bd0ce6236445188411a721a4c503856112d2257c5458b7907da023c1d980a3110a034c526870712ea0c5454b81f512ca18cc151485581160da41de811707920d2461f8487114a25b442288db07061a4c34a888712d601ec42a827307660fb4545828d051205045b9816b12ce031453c485581162c5c1e1878500f6211442188a506be0b9c14c829f0d0e25c40fa803112c21f8442a894e8abf01ec14c83bf806205d21dec08b022e0f241a48c3f06d2121c2af83c1077e0ef41f483e712da211446d8383011e1a4c34a888700e625ac4ac8a010486243c672814902e1243e452858f04f20a6414f86030c56175c4b382250d2e1ef401a8c61129d157e1b48b1716161af448785210aba157c1b1836104e60c3469c83831a762bd400188190d2a1e5a57ac08b07662bd269dc86d0d2a21f269cc8d90d2a255a487c08b0d760da458b890f168e0e0c69d8d390006206422c86930c961e5269dc86d10f21a4c32588829a73022c48786bd162e34d4004807504f22c14173829e9a6b022c3d786930d2a1e543cb8b790ac20ecc5458af6968f23645e686930c9625a2585c08b06d22c5c24388a512da211446d83830d2a221c4ac83c30f0a01d45858ce502920d8c13983b302e12c2e0458487162e0f0c3c28075108a09e41af82e705321a1c10f803512ce29e406d894f0a0613121e4cc3f06760f2c1e4847793e6241c1c088aa879702745a3836b120d0f260458369187e0cec69780a7090e0c1455d83cd161e0d840a48b0b07861d7c1e5807102820f2458686710ce61aec35e8d331a6a223c48388fd01b634e469d83150e8e1e845f98477120134ee0fa820912062dcc3294d398c6629e44814d359a66104a23bc973092605d401984769a6703bc6278d310a16158a209c37b1146104c4a64d3181de10442664d2f87f222141bd887095772aec4b64d2d90e20dc404e4b0b81162c2c48780090ebd34ae1ff84cc9a2f13f468b8b4e94c3036c5304d2581e2131a68bc9ab090933d62628033098d304e26284c713d2304a243c68f1a2e33d434688d10a0a234c243888b06861b244624d218ce213f46904cf58d161a3c2438cf51a2f121c19f833b19fb1b1c4474cf591ae222c646c5f90d312cce05d830b0f5d28762fc85f5113d279e19f88a08e9f19bc33984c50e9e131a44bc503094a19bc3398c4f098a1d3e06283ff13cd121e36086c7090e2ccc08b80570d8a1a3c3468249112e28743a78c4f094a140c2628033083211cc19d86ab11b1225e47f8907120212942818897098932161b88ab08e9f1a34337895712a6082461f874f105e1d1416b8985116e167462bc611149530fe1b486ae951319cc2d985b507fe07d421f8a8906212cce363868b16662414243868d136223fa599c4870d1a1a3c345833b11ae23444d8c5f51891121e347868b090e26c4581c33b11ad26c6243868f13622ae619d88ce93631b144d885f50d6a315c2118bfd0d1e121c553c33b11a529e63378673041217bc30c8989062926c63de84870d1e0cec46a49a58d822592243c6c70d1a1a2c35a890511fe23f4243893b8f7a240a243c5f5090e2ff448044878bea162447e80db0ce219cc27d8c5700ae107451f87870efe1d244be8486926f25143de8952925f19bc49749338bde1672497c61d0bde2e02495c1a9157123ee3398315119b1cbc617489793d2)))) (q (q (q (ReplayFast.packedGroup 6 0x19c43398699136229e444c888b169e1a4c3a388a10f42121450e4a799362045c1a48bd90d32177c2d4804b00be19c43398c5716161a5449b8d3d01b62d3c6128a790e8e256c3868a4f033a2c9a69ecd3d1291315e339805718ae036c5a784fd0f7a1d1c3a2896511aa1c34373811d0d5e0c841ca88fb04a5315e33788cf129a252462882090e8a20bc4c282d70b3a315c45a4bd987b616a4025805f022e19c433989c9084a326c0cb80571a42036c5a784fd0e8e1c343d0811d01f213942558d471a962fcc5ec869312b9352e4b4869311b1351e35586af0c5218bc1c58a8a9a43233c349894a936316a419d89b111fa223c49d867300be16a419d88fd169e1d1c3d0870d01b60c6c02589c9084a326c5a38a4f1a4215b455349b18b52012c02f86710ce626c444c8b4f0e8e1e846a38485113d352636688a2890b13f42424d479392109463a8b471a8b1b4444e49b18d9a1a644d885fd084a1a642ef85a90096017c16f8057105e08045c18d4309fa13fc5a389469a87015c2d4804b00be19cc4958c7f01b61b44558819d16b6257c67688b898ff253445a887b185b0e644e8492b8ce624aa5c1c597185a2e0c34889570e821aaa5c1cced12d12d1e2ab8a0715130cdc27349b18bbe16a402f85f50d9a0ba616f8057105e082417484fd12910ba608b8673041223ec4b282e9156206a448988808b53045c2d48a89067e0d0c46286930d2a23fc28189b09513012c2d48c7f0a062bd402f8057151230842f88b829513142c5448d430d962d1a6a1c31b0d962a9a544c50319361a5c21185890bb2249c57a850b09d62a245ff81ed03c626fc3444a8986360cec1988aa7120e12342f98a89136e18bc5ac4d41884a31a264ac9630d26235263fc69918fe17f42d48c9b0d32045c2128c949a7f0cec6674c95894a13844de8199192a31a408784c9017e169c3444c95808a0ccc344858d1929326e64d833b1a072e8c6244c9b91fe1a444824c7f8d3216a4025811718fe1b2c681888f15ea326c44e4d03822e012c2d486990d96340c2ef805f1a7b015c5c14d038bea240c610895b19370cec0cb85570b9e1ae263fc6990bea16a463f88a318f62bd263fc6990bea177c2d4805f00ae2e0c4b28c7b18412e0e337867304120c4441787450cca2e0a610c90306762152553caa712012bd6447889b06761a5444545a98d9a16a24f3c4f712a916a602581170b520cfc3688c2090ab235434a89528c0f129c60945a987b6045c1a486d110aa1a5c285895f0b521d14373860715e92156368804b00be1a642ef88551146257c16f89e712ca082402b882e93cf272421289690d2230244ab485593ce215463dc4a5182521564f383db022e0d242d48745130a1b9c34c85df00be215263ac8a10d22226a626c95d0d22254242acc4d11f6244c3f880d3035221543558c130c5a18d42538bac90ab19cc104895309ee2152626c66f185e2cbc44f49e787b6045c1a485a90e8a1b9c34c89c9084a279c25289bd06661a242d38c608b53012c02f867306260c4406280d30b51279e2cb89e70d22226c3558c2f04021d024f3c9c913ce1aac6178631040230b25d1c6931745312646b869512a92cbe59786aa985b22dc34888bc98432d1c34c85f9084a2f64349869513612f6646988d7032e2e8e34888d0968f140c28589510d2a234a2d4c1f50b5223ec48987f08b5316a434b88e895eb142c44e895b15cb082461746078d32140c2858951113a1ac43488b6112ba07d430349b18d3217e42128cfb12a9244e1cc86ae91f72bac57d888891d313342d686aa8b531a644df86070d56132c31484150b521a2419783090112194a303c503084616242db85d9097a0cc43444487861a0052053c8e909c1012e243804b12c2181c05388a48c0f0cfc46d86930d2a25ac4ac85f917f9029e24380a71182017c3398201185914c619085278be6094a165c0db11f5012e02f84870ce2012c4b682cb114a0cfc46d86930d2a30944b58959129e0c7e2fc8c488597121c025896d1226236c19d86cf1211012e24380a711822504492884300be19c4339804b067e0d0c46d89090d261a540d9896b12b217e434c84eb0a06253c06d8b4f157a308439f874712ee14c429a852700a61d5c386876d0d5e221c5308391063e040407e809d05960f8a025c487014e23044a0892500be19c433988a50402268c3a387450e1a1e8439e8607129e036c27d8bbb17462dd45b188870d5e1aac1cb83910c22242404e82d30366012c36946078ce6017c24380a7118222944d18745130a181c49789668c0f121c36889090676236c349869512d626c44ac40a780be121c3388673014e0cfc1a188db12121a4c34a896b12b217e434c8bfd09d6140c4b0894f0d9e2d3c4b68747175e1e842428966814f017c24388a5014e0cec46d86071227121c34a89590d2625ac02f866f12da244c5fe85df0bea259c1048c510c322622489c487122625b2303c3950c0d243e30c891a814f121c48782a112d9022e04580a6847b022c11e405b8116016a568c08b18e92b1e0458c7e9517022c62643b381160eca004c08b00110046045801094fb022c54542e781160b9a009c08b002502ae04580aa9413022c5724a01811628224fbc08b13ed27be0458ac693c7022c4f749738116278a047c08b011d25c60458972921f121c48488a500be) (ReplayFast.packedGroup 6 0xd0469e492780962b1434686c906822b0c1a0804b1092249c4308b070cde19cc61f83110e8a26142f88b2e924f012c2fa85891392108c49385d90a160cd41988cb519922e0c34480110961350e4578ba29a7b21743488862942b19bc3398a148d931b240258ac586822142561c04b19911b2602583410d871b4442f468d8d86012c69d83470d1912d6338840509f212d2346c68d158a2b0c3648d43114a236c69e85df0bea259c6a386cd12d9351e104874f129e2db43e78749187e31426a1c6c7158534f656186c917fa1a32562cac50d161a3c46b4ac392121a3c46246c994a21a3c36488d28d1b2b0c347868d11a134ee433868f10991b0e19f86c29a6717e42124b6d8cde17c45b64d1b81c61eaa5c2c6cd12ad1b0e5c2804b06821b0a5c2cd33009619bc339834110ce346c3468c3f10ba2ff42ef85f510c22c1c3a7831110b61d142028b849a67012c1a0886710a21b2442f4d2d8cde19cc4a68965041210142f88a149a37219c34588629a2f157435e4caf8c96163c2ee4cab879a281a64dcd2d192b0de41b5886e98eb23f41bd894c98af18a42dc4c4d98d21322624c9870b413096231843498430f34182833897e7184464e4bd99a3615ea3a7c4a50a021d3a5d5c0090022004c3cb4ba98022002400980149747105420784590022004c1fb4b998022004c0048794970718bc3554b758cde34ca5a0c58d0d112c9e2ab84a50a0218e42718cf50d5e15d405b816901e12c2e05b80f095eb0c143444a9f83ea16e253cc04500921392530c7bd1175287636889b18d9a257a4c1c9450d2a233a49fc9650f7a25322d4c6cb120d034645280d112cd14c643d8321922622d2174c94d127e228a068c7bd129d017e3168bac809719c4339805f01a20cfc1748b4f0e8e1e8419080d1067e0ba433880db0ce6017c5a787470f42012c5f983430d3213ac52483ff13062ff4655404b8ce6017c1748b4f0e8e1e84068833f0ce20c84068833f009619cc02f82e9169e1d1c3d085a90ce21a642758a4907fe260c2678bfd10b2234c3558693090a25744ad858918ca16dc12c821d19b612b426e8530930719c42118ba3090a312442a858919b609642db404b8ce6017c1748b4f0e8e1e84068833f0ce2012c190c5fb0bf2121464a404b822e16a4068833f0ad2017c025834305d20c844d884251a961aac35784df0ce219cc5a787470f422dd424a83910e1a298407c8485192a18a43178a8b0aba260a4d8c1170b52034419f856900be012c1a1867305d22d3c33887470f422dd427d832114920ffc368890710e21aac24289030b12319431785b716b2096410e855d0956051c29245318c5e1a2400880c10a490c862898ba30d3217e462442e98b5203441a188fd067e34842fc88cf0d2a25145fe82cb8da2251a068c5a900be045c3388673136213ac34b82cb06920f6c0688af511322ff406d8abd113a14cc4518bab0d5d03464d884eb00be19c433980d101b62d3c3a387a105d22a7c19042e981a214c408b82cb06920f6c4d8869705d21ef4610432181a2036c4d884eb0ce6017c5a787470e1a2e4c3d086710a62045c165834916ea0c84267893f0d5e0e541cb88fb0fc221b2190cd3913f634ea068c531059626c434b84eb0b52017c4678929105a24344a48695041231444a287470e8a2ff438686e7128e015c2f8878f04a608bc190822b01a114c608b82cb06920f6c4d8869709d616a4025805f0ce219cc2988d211936036c55e8bfd0ada352c29985c392ba1a4c469456d943a15746a34531859626c434b84eb0b52012c02f86710ce616242e180db169e2af43a387450e1a1e843738a4907fe16dc0fa856d0a662c240e188d300ae14c408e456d8b1226c434b86710b8613ac339805f169e1d1c3d08a4907fe16dc0fa80db157a045c16583490b52012c584842309ba133c50e88590ada2e6250ec6af07ca1af22e1c11705960d244d886970b52012c02f88cf0d2a25145fe89471612107426e85c312771b2c4a645c389d619cc35e83e5168227443c388b50e92268a174cbfd195d0b2e16585a900be19c433982e91132345c44f45278e8e1e8424242e985960cec293893b0d9a0b2c2d4805f0be60ba2293c33b0b5223f4366805f059616a44a4833b11fa17bc17442cb867626c434b82cb0a4e223c63a8bfd1a89149e165833b13621a5c27585a900be19c433985270b8623f464d80db157a2ff429989008b8726c419d82cb0d9a149e34b85a900be19cc29388fd120e326c4828b4f17fa17a43a3874512021c0c37386ab167a015c31885c3076a0952293c4eb0b52017c2938a1d0a0a20bc5c14a1d80be1b446268d43105f080463c452792961b4434889470a0a2512165c9b10d2e13ac2d4804b00be19c43398589059622645a787470f4229241ff85b30676223c6a4833b111e162434b86290c5e2eb4368889d038632d419a85d88597162419d89b10d2e13ac02f86710ce620bc06d8b4f0e8e1d143d086e714920ffc2db81f505962a7c36689010386176402b82290a4d0b2e2c486970ce213ac339805f169e1d1c3d08a4907fe16cc2db81f50e8a1b9c19d82cb120e18c41da8b608597162434b867109d619cc02f8b4f0e8e1e8452483ff0b6e07d4165492b97521bba417c5a913620cec47e86cd09d616a402f8057125631fc10082d30be620ba4d8c5a900be)) (q (ReplayFast.packedGroup 6 0x28c44f4805f0d5515260278c568a470314695415782ae0f8a11cc54909a1082e46f869d177907ee06a85ef09fa10145fd82390e0e07ec105897d0f8e12e45f2849d0b31030e0618522970f0024009875e943f037c1bc898089eb0e441c7886a813f13d404f4019807600622f2c6930bc90c8e1918a1e893f0ddc24f409f8206027a00cc09300310fd61fa8b8699bf1a4466f4bef811633e247bc04b11ed2c261c68d4685f70bec5f745e58bca2c22546c6951519114634a845094d708245354cf1809633c2632c5f518c92a960258aa48bef16242fb4b338d2234c2597c38d165d291e2c68a468fdf012c3f747ed80961fb250ac3051665120623a8a1485730ae42404d63819e358617d83129abf06a406a811a9abb0f6c1e546e58cee1b926adc5b5164a18cc315800894af13bc4c089ab14ad356627284990909355e4ff887c8f3713f40d480d50f36295a6aac2f5169d354e0628d5189de295a6a6c62f1165310e6218b6c9a9733a44b44a5b8836172211cc5ef09fa10146178a5b0e55077e0ef823887df0fbc1fa859a9a8f05140b74d3b80ae0952685cd0b179934e64c28b4c9a63126c277844e9a5b10144ad402f805e017268dc26505052f065718b7702391b965e08a9c803300643724d1987ea0fbc2d089189a0f18d45ac49cf93fe21c224fc2d304020f8c4e78318827b127424f813c8a832eec28c854098472d3c68c87a496530bec594471387e60fbc4868a4910a5119e23184670b4504fe389813e97df033c6118bee99e72794177423f8bf2164411f4cc3846633da62bc05511cd22362c58c568bef17dc2db41d38de61b7444681d283bb077411c4b29819e2ca25f7c0cf17dd27461c889d0847f08fc2ec42e585ca343263ec37713452fce457830d0f55016e02d838d0d0e129c25483fb06be34c413c800883270d7c0c9836496eb0c2c3444193832605325b6c42313112cbe186814519e60042594c49f15792c261198b2895cf08cc5074a8d84662a32549c0df13010c8e01e803f064528560178418931317d44c449f581d2346a4e8c14902dd26262c48bff0bb2001c0f18b2c930718c435a494380ea05d240ec4051175175e33c86750bad148e29184b08ef31de417d881c925f0ddc57f41eb860a07aa071c0e901c600523f4c3fb0fd1206e4ba897d152507ae0f5881a924f00f402084d6912f0ddc4a141eb867207ac1af485586f221aa40dc33906be0ae412241ad834206b436e47799a12074a364c03d00822b8c41841d383a60c42361c37b114501de03b81748d1b08242028c7c8ce719cc52989608ce71b1436389008ce31f1c40d466f81c603a43e0462386f20c62120c5910481073e0e786bc8b8722fc1c988848adb0e544e845338012004c3bc408d807e023225ac887185a23020e7c561011d01ae311806b050d06f620a821f0b7104360e781bd011d012e0868345009612d419d8670896b0d142e1804b0ada2184346834306762124426866f10ca12d42ef8b750f9e1d246288373013a0f045038cc2896b012c33788650ada0d0c58388490b86218434c8bfd0a06217c42d8533096a2db2337c04b0ada0d0c58388490b86218434685f10ce619bc42d8405187e2852337c697009621841a188490be20cec4268b070cde33ec4fd85cf108e1aec1e083e5013a1ab41b8861113123142339c5f1009619cc34c850310b610144938ae70d5d170e025833b0b8515b6346804b0bea0cec1a285c317fa217c2b686cb10c915b61a2804b067615b42e1468d80961a3225ac9e109691a361a2833b1a7507fe2ae86b8821b1b24025810d03fe0d1c338c84d0d26218a0ffc10d009607fc26fc34710a107fe08686c909be1b0c1a3868d0bf2012c43081ff10ca1b3c5fe885e83ff012c26785f90b7a1a645fe84eb0a06217c42d84050ce2321c06780e103fe211a3bcc0110f7107fe025880710a619bc24685ed142a083c0ff884b0daa0e643bc86ad082e2fca361c6c9021a1a34521804b0bf22ff436146718ce219cc4fa83128d1b012c1a385c3909a1a5442e44df821a012c1bd8c3f068e2192086c6c90d1a0d2442a810d09be142421286d11a72170a086c68d0d920434497834910aa223c52185f31206082450a8405112e23f2497c10d0d1a1b241a48855187e34bc2d489011422341a086c68d0d92260c0868d490d1a1b244c1810d10aa0d24521892f0412272e3668964925f1b242f9868d10aa1b34696889712c91d3e004801100261e2a086c8550692142434c810d0da222742ab86b90b9e2c2235ac38f0d5904361a488550a121a642ef8a430cde19cc368874f021a0824597410d899e1ad44e5895b0c9e173c2ab8a0709ce04341eb474f8bbe19bc3398d47041228541888745130a167449786110d5a0e3c45c84050e9e22d26a3c4cf0d6a272c4ad85cf1a73155c584c4e7024e341a563c009158d260e34686c906f60d2442a83690d5e34bc368895f038e341a42ac349077a340c6a38d4b1a52143c4c18b0910aa17cc10484050d9a285461f8d389a97351c1de8d4d1a95353e2fa8c2a9a9b17cc681866f0ce6272442a8209187e2cbe1888745130a2cba6a5c6cd1a71351e44586951135090612085d88d930cfc36449278cde1d144c289eb0b351b2634686c9124e34f65618ac58a0a10945a34ac38a0a155c5fe86b90b9e2d1a493c04b124e) (ReplayFast.packedGroup 6 0xee60e58a08874b1414646834886d706941a442af976e1ed4210428588a2235a122cd5503330bd439f8ab11322014c0268d8282b71f3c2d14121833a1dba07dcbfd0aae364c5bb86b880370f7400d815103321b1c366812112da0f6c122828501f60d2c1cd86310a4e259a07dc2850d8e04840cc801b0352365c46d80d5093613c40258d99048a1844366896d11e60e3c46083df01f60cfc45240fb833206a46cb84f10d8e048449289411086367407d82af0a5a2ca40ad428582421b1c36686af12d9006e09086c7110e0914308819909e2126c366896d124a250402580db1b321abc1c8839911e623041d28bb305ee1d1c3a2870d0f421cf45dd83e107be2ac400d811b00320a141348d7a848b1b1c36681210d5625b20f7c2f71579066636381210d9a25b40cc8c3f067e229435581ef105e23020f7c6c702421b344b684b30c62034207dc0db0d8e048449289411086080407d8d9d0f4a307c157874700a21c346cf41998d8e04844ac8a510d8e048446d83a311e60f6c366896d022e27fc44382f506f22d3c3a2898517fa14141a48c8d0bf625ac4b389eb0bc5048636883e1024105ee35e86bb02f61abc05e8199071e224c088800f15b90486259812109e20e842e686bd0a86126c06d804b099e30e407c83b902f602741b584b882f71af435d830518421abc19f81ef071e091456e85d302f50ee609080db0936012c27883a10b9a1af42a18c39020a234c65a8c3f07722dec5c18ac711aa229c10787a50e8e15863d08d508773360435d415b81b60ee451687630ec2018c61187110e8e1ba40ad412187c2158404e83a7074a171c1d085cd0da202745d98745130a1aec0908951196a36045d58a0d158e22da506cd0b1b022eaa090c4fd0d76281c35e855d0d5e02745d987450e7a1d1c38680db024236045d48a0d1b162b1e31a86aa941b24c404e836b07b609fc6ab82d90736054422d8019141a1aaa2b0c5c70b9a0e842598ac71b361b4436383a10b9a1af42b084b30b8e2b1c357838f1b12362c27e85cd0d8e1abc1b48d570f4a1d1437387470e1a0b641c8887f12620d2c06d812b1abe03e46108b0f067e08a4157889d04a219846ce4d5784020cfc44e4ac7860a1aec5038609140e32d419f84b1170624da2e3c3dd0742171c04e83a311a2281c3688da68b8f17341d08ac70b8e234450383d8958f06a456389ff16f92b1e5038d568b8f35542e684fd07422b1c2e38d9b8da225422e3c5cd07520eac357838f0da20e8435e855d1aaa1d1c38680db023603f417a8ab10e8a261435d863f1b16171c65c8053149e245c44e81fd0bf22d344ad8d9b16022ea26cdc9e90c5e27b22e3c0db05ea2ac44ae80530b8d2b1e3a289850d761af45038cb50ab61abc1c788b71a162b1c6c0c6030d55342e5c18953172f083c5a64abf8aae2afa2e6c3dd07c217343668dad11b20bcc5a78b970d9a0cfc45145cd87ba0e843668da301b6012c2598dad11b236ac267849b07c21af435d85430da230e44af80f9196a0cfc19c88a3172e1e946c085cd03ea08044b28885117e056412285d31ab52e5e06d8b968b9b1b341d08da31b5a36ac1f086bd0966036c46c849b0da2257c19f88a30096150c61c80f90672295468583a511e2133c2e64d0b8d9a21042ad808f0122036c025849b1b3224f441f86c7145a2ecc17b873f0e8e2ac411387a11b36275a2e6c7a51b0207d41008965117e0e3458682450b9a342a6d5c6cd074236aa6d1c4fb09e2368a6d6c3a10d9a2cec6d5c6d11b452cee6aa873f044e264417a8b3a9b53194c35d4da791d60e8c46942458d7a091419c460b8c160af43294b878fbe19aa258c459170d091652a824503df003c0f786890a3e12c26d2c49d096d2e1e0088b86964317bc102825083ef07dc1168b209b47255c503895e9b43065429085629b3f04ac5164d9d8402225c4e987a49b37150c2148c6289732ecc17b873f0e8e2ac411387a118c610a425c4b0f86360e8404e8a2d060a30840488b0f14aa023a5c9c47d1b212dde2e784248d9313c426786c916ee2e4a6ccc1871b311826305860902f7224c0618af4825705ec09545cd8c662dca2e3cd550e8e1c3439f87d105ea036c0258ab102360c7407e85c70cf6161c00d89168b8f173421685c69b3305ec0c18c389b2f036c6aa84f11b2b041451b4937926e226a6c9c505032d364623d8c631259363e1138b32938714844e14d8d95ba1aea6c5c8b9140e22da6c4c843106a281c4184d87860209a450c4cd582e605bc03989e288eb335403d8b2e805f11d401746ed8dda16d261dc2f71876265a311c0df0c45361600580030f71360e1928327046e08d454c45a18cfa16826c0c209063135fe45e808b165e1e526bec4a90f81074e17181d29af7014c60645278936149c5d94d7992b61ef44a34d7784022a1a5c8c2090be22e446bac209144535ce43e886d19d2220a6b8c0d3150d169628586ab0d3218bc31485a511d226dc5684d6f92a2234c674895c9adb16142e24ca7820a26441138ca69ad71b3c4694d479a8e131a6b4c0ef02e9359e07380ef0029359624084cc994f329c5484d47898a33d407383f69a63140c67d4d2b89fe13dc4a845178a2e12842684cf989021064239829c98af105407684cc977b19142f385c491bf00d41fb4599894e2e8c26680ed07f6291c009405f93b2))) (q (q (ReplayFast.packedGroup 6 0xffc51d4519803622d42fd8a1b08271b4445c43e180360b441bb83e1111627fc04e841311aa083c5118745130a1b4446788d30a16335c64688d68827006c46785fb14360f621f0c2d102a20f6c08b83e113fe0274209834907461b4424f804b096a0414042874d0ea625d439083dd12b6142c6468c1312c6126427b8c96896b25444a9850b0ae632344aa449f8a0631ea209c6ab170618a454586d1094e1aac20985fb0b5a1c3c44e44138a2a0e8c34c8a1b0a06254416c8105010a264c3a681a3035e25d43ac8835122a0bf41d18cf105de035c06481fd122e1b64133834c87c30b44368801b07b6251c35589ff07c202744a283a3198a02144c9874d033a25d41ee89491706174c2aa8cb50aee10064bd849687bb083c17742d185a215a43678ba08793140460442d187b6045c1a48331074a0b444d843a58d9a2362198c6cd117d0b46157850b143632342fd86cd12d215cc4b242af80360a16366894c848b0e8467f86bb0423150c31f8c6c83ff36544c040d184221ffa00dc6c7003603441ed8c3f157506961bb8854827b08f42dc40fb82e6028c0b7401b803630fc068401b81a235744f983790d9a221400d86c301a212cc08b893f0da2257c07d8957084604f41e68412827b23644c48d4a81f732ac07d401b80362e8406d804b1082045c0d2833f12ae236424d84f1020a1fbc3a6875312fa1c343908a49023a04862148ae280b3016410c803681a304843638a5102421b1c06886c70242006c09e895908a2074e19f88da827b048436381d301a31b344b686c70242229425980d118f204f410084b483a70cfc09086c70a0a006c1ed811711b63554552874701f21e845fe83490bf634cc6ac89668333147c2b341438fb609541188c0c82431b440a18121048a0cfc0a1801b03321b440ff419983a6050c09084cf0d9a066427e86d10b7a03540d4801b11a609146aa82f5154a1cfc3a38977156204044c887030eda014c3f683e3054e199c16c86690df622e421a8baf1a5907fe0ff88d283a7050c32884fd0286048406a81a900361b440e94245827a22720e9c04b122a24c412288d283332e840a1c4fd024212cc08b814303320cfc0e984cf05a2108c0bd809d050a31942c485f51706176419a8331196a12c20e9c19902860cfc09080d5035212cc0e982af158624da157c01b0966165c2c489c90bea2e0c28286ed1136127c3a041d38242074c34c86cd02b1074e2b486cd10b106660a181210966045c0e984cf03320e94157819905a204821d2c19903a6133c0a1812102a212cc1ed811705a205ec69342d1827a3522157c17b013a0a161428bfb0e0e25d45d942858a4e227a0fdc0d51965074e0a18199024210941ee813d1135066619f8142827b06a400d813c8287048425983db022e050c0cc83a508460a140e98c43079223544638817119607ec44541d381aa06a400d83c9118e205c46582af11aa1e6c6a881030f461dc43a483e305a2074a157c01b175e336c453825905b217dc1f183ff08010a1621185bd01aa06a400d88d115260bd4552873f0e8e25dc558810113221c0c3b6805300ae1fb41f1889b04520a9c334866719b61bec21a840512a5066608b8143024210946c98d0301aa006c0d481990d920a142b486c70792231c32d88d519da229c16c83e30ed21dac3b6822712ea25f43848b3318462ed4157413d85be04f21e4c01b08a1066668180d511a224b4488895503322a4a0a1c12100361b340ac88d917fa11444ab413d87c61d0c5fd412182860f240a181210d4627fc04e86d1027a0dae48988b8827b006c5d989770eda1b4441a8931122a1d1c3d0873f0eae036c16c813c8287050c090836b01b612cc1ed81170d5e1aac69e887d02f621bc1cd8bb30c621d1c2b0888082f70f340bd43b9941202b42b8436b8ad2050c06d804b02421a8c00d84b3022e1abc4ff8399013a2ecc17b873f0e8e1d5c11387a107720dac24d84f115de2eec389851886d72ecc4bb876d0e8e1e8439f87570ad2036c09086a300360f6c418892d122222dc663813d87c6068c0d784fd05ee0dac1a7835104ce1bdc38a87b1027a150455e4519972614621dcc3dd140e2d6c02483b88a330dac3f3834f06a2180428c86da86d71a7c35086e48287048400d83db022e050c436845110fa1b4443f836b0092364a0a1c5c700360f6c4ff84b9169e1d144c286d111a6050c0ffc45112a1050e35586110d5e0e644ff85cd0c5e18a45d481ff0956157429286bd028614b22e6c8b90b9a256a2e3c01b07b61abc4ff83990d5612e430883e1169e1d1c3a287a1130a171c5c185d30aaa32d435c897b0586125c1eb818d0aed171e06d85c7116e17344a945d3970618a454545cd841e29922e3c45113ae101446a43e1940e155c1f0818d0d7214b616183d689730bd417b88c287c3281c2ab857712f611bc24b42a58d2a329a0e1c18d07ad0486366888517420f8427e833f114612cc49f8c7903ea080445f8121139217d42c481c30bb2356c19a8cb48243006c19f88a305be17cc02b84b907c606bc0d18c79040222fc10381f9124224f441f8969158a255c152873f0e8e089c3818120854b2ecc649809d054a0f345868da88973036c3b5876d12ea1c243968bb3023a095404e80f9045230821f0c84100360f6c08b88d908a20dac4ab43df8d3630ea1eec505168d) (ReplayFast.packedGroup 6 0xa546448369018a07d42ef86ab120e0854078831902d21d1430c8985197e241434b8240842b04b40ed859704460a54018822503d2079c0fa8c89063e242435589070bbe078c147888f018a03ac287839d042a23140948a9704821d1430c8905130a2e2a18fc6ab04bb1b04483421598420f3451a41db83b6003c018812d068e03c4062836903ea0c643a28985042a0c7c48141db80621eac096836903ea097406283190e8e1c34073887101ca214434c85030a160cfc48088c5186623fa096c031018a07d409686af120e0fcc18c87470e8a1c0c37381db111e17cc1ec84b50bea1a5c48284250a321eac05b80e5137a214447f805716c213dc3348c728a3300c40fa800f042e03c41da834104a208cc46243d9806207d407580e710a21eac5b082170769076e12e84b4825b00c406281f5120617b428c888f0446089464481e303d204b42fe86970b7a076c07881290682231454b824107731abc48342418e8a26144108c9907fe0a84667857b07b2193c32585751822156c5ac8493011d076e0ed827f111e17b4062881f11f203ac04588510692237402b831b05ee0c5439f87450eae1b9c4c28b6104a62e9417082cf04761c8c393873500fe09b4357890707961a6c5f3412d911e17b4062812d01d6022c428834911ba0bdc18a87450dce26145b086651716168c48283ff077209022a0c4b5120d04b6078812d0d31146648180c503ea0d1c12e833f118a2a543a28985063e1464438431f8062039c3d582131156335c482823f063e108a28cc0c5118a2a543a3870d118a214450d89011866158447f44b59436333a223c50308450fce0188d2f08ee039c10b87aa87e3112c22b863a87b317741dcc423071f140c630436d93c235421b3c2d716410b8e1d18bdc859712a4253814e830b06143f742af8412095a0d4c9c306cd01c61f883f309a9017e6c68892805b006c08b80f7005a01c444c83d91a8a244c408850b158e1aac02f862d15a2155465a83b9182101c619f80f7005a06a448983db022e15841228c9b00e2142c56386ab0c6218b460984a7151506a600d8913055e091404e82cb0036045c43d8c8706da13ac0d48505128a07fc19f88ce855f006c489887b0352243449481170d32323419f85df0bf634844a588cf129215fc1bc8c8705ea260439f874512ee26444c2876d19de091404e83a314160b8c6c14245871e1aba016c02d1a9101663d687d918bd00b619f8a1d005a027428c82af0a161a6464685df0bf60e9402c824501a6096e3668884848b0f6c1e58059018a131c26684a9094e0ffc2408079033a1b344ab896512d2264c27b841f0afe19a43328c9c80f305b453d857480b333c40828b84805b0abc122802d0a1601646b588d880b30abc1ed8d2f0da2142c00d887f0b8e111a016c3db048a34bc28c82af01ee00b402c80718da221fc06984b480b30e9434c85fb04be09742ef825b191a0f6c6978541000601e4500860d0b2a01c402c80d30e9a0ffc442888311021f1c2bf87ca80f3000c65a85f70d7a1aec03880790ab60024326808e8a83131c2a086378d0e1a0c56c45418d9a1502016c3db048a34bc28c80c5005a1b4425acb7d11a6254469581fe805b091415780f7022e00b4078800f096900b6157869904be097464683db018a0914697851901ee00b42fb83a50c1b260446485948bef001465a86bd0d76270c2fb800904f2180c14e45f7889a194c67a82730d0e0d9a2cac2f5002e000c02583a114020214048892d1222360c4aa44b58d3217ec12f825d022e03c4254830d0d1212d43068cf90989091615782450da2142c4d845419afa131a122c2af0a32091407b42e5871a01d401b863704f20a62122c527071a022c34c8c8d0bbe097412f8245099a120417282a302e60a645bf835d0d75091606280ef01ce1e543cb87c10f5e1e2c2bf810506f6091447b45278bf61a6228cc2af022e158225aca1b0a1632342fd859485a328dc4c040f78a4e0b442a080f710d2222444d81a906fa1b3445180d30a32227c47d831912ee1db416c86d10c3a0f8c44e83a10a161af46098543093212d207bc33f01ed150629380f7022e0cfc36688a3164e3512293c01b01ee0cfc44c44b586321d144c2873f044e012c27b8a8709a210a421685a281ef0f6c08b80f706910f661ed81a5822e0d2207bc2d10a8219440d284b5114e034c07b850b07b103de34c8c8d0bf6235c46a8cd7041e03da25ac5f7035212d429388b6896b196c25a45c78352171a32dc1a90a4d12d63688951096a17ec50d46518bee06a400d88b5119e25141be85268c0313dc0ff45f78036045c2b086d1128e2ff46998b6a8a830b4400d86d10a81173606982f5155e30ca2e3c2f501a604142758c548ac3140c34c8d331a61150643d886b10da21fc2858a1b191a17ec4418573110114b607c88f68a4f041417a80d319cd111e4a3850312a105560aa86a887c31aec10886bc85a3006c16883e113fe02744fc833f1132204444482f70d56184428c889f044623ec18887450e7a261416c8cd70da20a0c450889d04ca142c2938c1301ce03bc3418687088e0fea28cc6ab003622645c18629175a129c6a284138a16286c2d684c487c3352419f82d180360b441f088b5114e22244ff86ab013a18441d185191176127c45b8105010a33c43a680c50f8e104c293ca1b1462)) (q (ReplayFast.packedGroup 6 0x211419c83bb0d8e1eaa03cc07901e627ca2fbc20f06d914b631286e304c6268a14fc6bb0d7a0a7c56e835f06570d8c18689c2853f003c18589c306c103ce195829f01e6091445e40f38a5a03cc4ae80790d8e0d1c50d896b0d5617f4079895d1706245a296c377053e01e4079895d12961b1c4b58511068227fc46b83471106228421280df152608043a387450f4226142fb84ef12aa281c2ab852d09cd17de03c80f312ba0d1c450896b14ba258c5c184071732174e31486aa8a5b0e84296440788ae2d0a14fc07901e625743638511068225ac34c83470d5617f4079895d0c522d0c2e940b9870614ec40d407990c601e44508859141901e6203896901e6257441e807906d223ec1c1837307021ff444188ef117a073414f81750172223203cc795129601e4079895d0bee0cec46b89810e8e1c342858863084a015c67d866910c51e562fb840712d2218c21280570d8225ac19d886301e6257446b8d9302322552334c95513ce2b4a2fbc905080e0cae366896880f3218c06d894b018a03cc4ae80d31106142c26384a9094e1a1c4fe84cd107a1a642fb81f504020cac45e85ad081e19a45d187951afe09dc58a860f058225c42bd807900e6125a2fbc40712d217dc36689048bef218c06d894b018a03cc4ae80d31106142c2638499189e203402581cd067615d446b854305ea04144f38311188a134a203c86301e6257420389050036216461f894b0492286c28586ab0bee24e406285610bf924e6431891d919a0c622fbc201065618c445e440781e62574203894b187e0cec46b850b10c61a641a185df11422474267810513ce015c4fd86af11060e540698c710bed2476079895d1296142c4aa880d094a3502203c0f312ba218c212840712d60cec46b8d9312aa30fc59d4407960603cc4ae88630686228461f805709fa109406d82f513a62554282898115621cfc3a389910e1a047407c84e509321e8427e8939123a292420389e513f623bc44181a71689274e4318c3f023120be53b84d28f1b267c107861d163103ce07989e0853f022c41e829e82cf1e344bc8d090fb61cbc4e740f393ee218c4fa80f3187e27e440681671142216448289fb1106034c0d5886303fe0cfc46b416793a627dc4318057187e27d44fd8883105e0cac100816693f327dc43180db187e006c48289e511de2f1c3a3870d143a228452689f8943b006c506c343120927e64fd888293e70d1448240f58dba03d44e041678ada22f207ac0d1174903ce4f9894b13ee218c079801b120a1b2c4fd8968817303cc0b180b90282059c07a8a7d00622c441f6416382c609024fbc34513a527ce4f989f58da224141a284ff10c527ce4f988ef13ee1b44365890512d20d144fd8863110606ac4fc8503094a27d24fcc863018a25540ff8b0293ef0da41b986af12d127d619d8d4093e71b2c4b489d313cb0e2c35749e18d9625a24e9c6d11209273e17b83730621073e4fb81ce853f01cc03a897307861e520b2c3b3048209cc0b2829e93631e3c17a804b1a22047419480d70192239a4d7c4ff00ae35c22cac5950e8d264e16b8a44823704040cf811a86db0db45a649178c522d0c5cc413d894e130409e48fb92d20da41c0838306e61ff445e888311de073404588c30f2a039c58448c380ea35a2446c38d048205c23b8c4c5179e2234253877090b31b1c016896a847b08f45e7413d8d0612a409e83fa8b3718642f6859a90ab16a416b88510402298c42882010e821aba417c1ab1ae11e660648d608e4f0f2c23b808b13ea0e34045817502de01d40a287aa8ce712ac2708a250aba19ca0eec52114f501fe08280db05ea012c3cc87a31322089c3a486eb010a0ca45718315023a046c09582b3012e01fc20f872703b91ffe10082d7062e274c14347cb8d3a0d4450c8133026a2ce204ac59d174a19ac2c1809502472f8c13740b7824602dc60d47b59912079c46f47b190420dec420479b84521fb23b8c62f0ed51dbe16b8af28ca31944455476b88b2004c00480110ec70fdc1fd84c48c4f189c14384650b451d0e02b8b9083bb09340ee474186d20c4418c82f701a623741c888708e2b191c11885ca8e270154388c2e104a91c3e34c8b830d5618a42d6878916b11c261ff84368df718cc3158b588dcb22ac1da86db84020942361c41f17d119a607784150999199e02981b1023d196e0698c328ca318b4683464d8b12272425e868881b3036459a46418bd634ea306c31106320bdc06989cf11b917de4d783188b8f31145af45a593ca0c5a112c201044916563d08a5e8ac323a434c454185c20b3c4e0451986be182c35d43f384020bd41198af1145d0f664e4833b0a16310a1cfc33f0ac10c7e3208d6c852b0bdc107836f06210a3e13c82e7053d09061c683b304e63472112c057150d085637381e391560ed45c741db8d8e253c00d8866825b076c447812d06d200c406281f503c6240c10a8909044a214418c87450dce2d841ec83b501e20a3c14a80b906921aac449839c844b078c481812d00620394075850f0f561a6410b85af0d560e7a10ac25d03c6240c0ed888f025a0da401880c503ea085442883190e8e1d1438686e707b221c40788a4d01761694480421583c6240c28786ab0b5e1a620f4c50f0d31078e09681db0b2e088c14a86ab0a82076c0188597044a07a40f1812d0446) (ReplayFast.packedGroup 6 0xc005814f00ba02040448087139a104c20787c088270034001800b00f234d2207c00d0006002c03c801501e600e43f081f50402104c2dd427d801a002c00180810112021c4e687831046065e3de878a80f30034005800300f214443dc850b0a0a09f43cb4079801a000c00580790492103c1a18079801a002c001804500f20d143dc878301e60c6c0a78049106e206c1ec8ce90f2e139c0cb855309061164314862b0f821d9c41dc2d707e5206e006800b000601e41a287b90f06015c079831b029e0224043808100921e2c20c87bd139a34c43cb810509ee1b5c3d8c0c5099901e6001800d00161e0c006800b00061eac36387b10f1601e42de800d0006002c3c2814f0d56101c31484588f63003400580030f56053c04084970d8e1e1440d87970092011c3d8881108b215542b845bd8d9a1f0203cc83b107a01e2203c5bd080d182e2de860a87b30f6403c464d8c9a01e228cc5bd0a31218e2de8b7e908b16f46b748418b7a35ca419cc8d00f108fe11f807883d716f40f5482998b201e2410cb6d00f120664c48078902b2c0403c4811995e01e224ac5bd0929203666d8078843b087403c480996f201e23c8cb2d00f11b3e5b880788d1b31bc03c466997fe01e2329cb7300f1193e56680788c97290c03c45fd939201e22fcc64f00f117d632580788b23164403c45cf8b9e01e22eec5f500f117662fc8078848f16f412345d58b7a194a2c7c5dd00f116262ec80788acf175403c45658b1e01e2225c58900f110962de8424829f1b3c006814f0a22142c2828d85106609f6006800b00061f5400d8821068620444118668829f1b3c0a7846f001a000c005844b0f561b1c3c2881b0af615c441985430ace1f5413e85651021159e0798695033a053c239800d099a131406281290932361408284f718711596367800d0006002c3638785103620cc0a780f3003613bc24d8809038e1e4440c837901be14ec34688410c5e20ea225c5fd0016021c22586cf029e11bc2bd81cd029a000c0068791033a01141a28d850ae203cc02480570aca159c4de8a790faa1a1c1f483eb09fa03541b082f5190a2382367c80d001a000c0058015029e11cc0448087010220a44e6838f1066195442286350bfa205432a8859107603cc08284ff00ae0b5c55187290e62264438686ce908b0034001800b108a005242cc0f3107a01e467485fc907b01240238d4e9053203400d8821001a000c0058015029e1844414883b0d96210431a89e5102a2384533829490530034001800b002a053c3178844904703cc18d8049049233a44c4883c901b20241a2800d0006002c00a8655801a002c001880c8bfb0d0c408414f829e2044006800300160d0c207c7ab0d8e1e141a3802d1b0909f6006800b00061f5400d83471011053e355800d0016000c0a785fd0f55053e411811701e60c6c024800d0006002c207883b029e34c4414414f881e20ec0068003001620a4419827d0896021c2858563029d0ce61e086bc829f03cc082840f107609f427580570672112c043800d0006002c0a7440f849203cc18d8655106633a441e8b6d0bea103c4f6465584fa03cc08b83390492113418d808900920034001800b1b26140c00a87d5131201e432985db11c20bf432a8bc51479211636588408cab03cc119844d01120034001800b0ea21d4c373870d0c8229cc16382d70f221d9c1c989948bb70f0435d427d867211340798089009200e40068003008a002c2b280150bb6272403c865319d220cc4de87d50fc21aec0fa820107820f9c1f2827d0ecd176e006800300160ce42b2801509fe015c08b844b01e60c6c04480870102012441d87bd139a34c44198563020a053e36b80c501a61e4435e83c107d20f940a7816e8acb015c0798089010e020400680030016206c4198ce909ee041441e89c910761ef44e686d7018a034c5ec81cd0f210ce62268089010e02040248047001a000c005865510b215942ed883d0bba17d4341883b068a361434b83390f7a27345ca8d2490531ef43ea4339801a2114001800b0671176e2ed8823868a20222edc84501e60034001800b19d220cc24185050671120e0798ce9106621141198049104620a40068003008a002c4de87d509fa036c24187290c821c4c1678c76890703cc04480870102264450786c115be120c42045658112113432a8859108a112c0248047001a176c03c83451b0a218c41d869901e633a44198057010e01240068003008a002c2758505002a159424684e90d0632442da83ff03ea10fc5ab879490c703cc1198b2b0fa61f1c3ec87550112021c0408a0f15be120c510884090b3012402385df0bd2176c41e48378bbe012402385eb0be220f4615883a8f6303cc54687d90e92314461f87b0903701240228ca090330bd41bc80df15791ff61b88a9288e311c424b479580ae2c8a367c0f3104620a402b89b0882718c43b340f3801a000c00580f30faa206400683411b0a006c36740f38f2a03cc40c800d0006002c1a08d850ffa20dc19d833f0f56204435582df0e8620ec2098b830c52129c22c47fd801a000c00587fd101b1b443d547fd867620623cac8190bfa1b3e19d88208cd31ef441d45fd8d9a21021ddc6cf00290ce63628014853701240228503137909f613e829a81e7206404480870102011c0068003008a002c56f83051842))))) (q (q (q (ReplayFast.packedGroup 6 0xbac1318961039e251c4a8849b012a038c43f838307b62a9c1a282f509da1ed2071c09b11d6098c4b0878d070e0f0458b894702460f0c00a807502ce0a2413e8273051a269c047814113b605ac34280e3006616e4658885e851b026c475878d04c625841c383c1162e0f0c00a807502ce09f4144828d15ed09f61c3827d05310a261c381b907660eec6864167813623ac13189610f1a0e1c1e08b17078600541ed8123113a087c1448167142235e442f42898f1a00c41448075070e05940ba4289851209f2131c6c10129059e3c6809b11d6022c148829706c605141df80148137251c04a83730f5e217c5e3873f1322012c66782630676234c3c98123113a263c3a3870d01b61b3434d8931122a20d40b3852b149e06dc04d85f3178e1cfc4c8804b0f261d1437387470e1a1d5c06d82f716c2081c02b84fd023a1f6c12a80fd0db22f6a0b3c947012a0dcc3d7885f178e25dc3fb87470f42036c34d8123113a24c448a883502ce1aa2131c947012a0dcc3d7885f178e25dc3fb87470f42036c34d8123113a24c448a88350a7627540b3c61f0c2a199433084fd00ae03646d28b2902cd065e13187968247208c091416f8f1a0e340458487002a051407dc0fb032e05ba411c6cd0129206e31f858e8fd30504047478d8f1a234c3eacd3f01291f2e07284c88f6b037c29d8abc8f1b22e43d7885f012a0bd43da8a2f0e8a1b9c3c6860511391ed642f8201113a1e363c681228f5f02541a28cce8f3b112c344479b84fa0eec145814108a91e5e37183168f1b1b1c4b0878b849200b23c1c20516991d8e0628a288ebf0bdc1b883108db7053c1b046b186fe239232ac2d70db5121e185848686d70e843cd417f86ee1e3204ac095128e257c0bf801b10be195445c836b10fe037c1a3889d0d62256c4c181a1013a2ab439f89910682234c6d38af88d6308243118745130a10142f889eb0b45195604a894702fe257c358895b041e19541078d390e891ac61bb89470036217c0d08347113a0804169834111a62ba41198ae08cab188c511887f0b7727fc04e459984020ddc574829f8e5e330a0d0c44b0bfa17746948341068e20a4635866882ff24041a2895f012a24044a3885f154e048c0bf88b90ada32c20bfc0db113a08045ea8a94812b257c04a86c712022d4c45c8345034103de07b829482470d0c48040f78e8a1b9c2f8829e812b257c4b0809510be048c04e80f716a62404016817f19da256a241c4a5137a0ccc457417f84921ac43a140f792c2257c04a8123013a217c45c81a1120203dc10082d305ee05fc5b04459866a162214fc2d7055d068642f89fb10fe034c1a1889d02a7080416b8a6300b9048e4b089ff048a048c1e0838b053d048e4b08245117227fc43f809510be240407b80d30402233402e409592c2045c1a2850f068e0d044808699113a234c2ef81a11172054c1a589ff10fe080417a86990bbe20d4498812307420eac1d486bb0c7e02544ad85dd046633dc0bfc72b12ea31f204ac37704020b4c4cf861d0e8a1cf44c28701112e0254143412386ee080416982f5106a24c422c85fd12b6267c30e873f0e8a25dc4c886e70e7a26143b687ed0fde2f4c44b8b5d174a0f8c11781790245054e1bb820105a6234c17a804b106a24c404e8da708b217f44ad8d751722187439f874512ee01542eb89910eae1cf43b68351131e1fbc1438a0b02fe054c38e4459846628f44e28cf68343244c43f8341068a240402582451b4e325404e827f11a60bd428786990bbe0d1c44e8835122a24c416f84590bfa256c6ba820917221cfc3a28977009e01544c88757130a1db43f6898f174a282c11581ad0342262c37981350e6a09b41a6445999da25ba178c0531551064e00782750116064a0b1c27f05e1000e0018162839f000c0e741658006059209ec00302791156001888c851f000c147424180060902229c0030f69112600188de8827000c66a440f8006351a1fec0030b31016e001805a821b000c08643b380060eca184c00306110fee001875e87ef000c43a43bb800629f2173c00307ed0b9600183fc8537000c1fd427d80060b9a055c003015509ee0018a088367000c50041978006278a0a7c00312e5023e001808e81e7000c0778415006a00ac1788a7d05c9029e4e186bc81130dd43e54087889617742db405d86fe2bfa024c00300ba1f041fd83fd0d8e1e1404387af15ea0122043c6c70f0a00b4124811707b6020618d834880f3140c01c405d80361f5402e850b07750176001801b0ec61f52024c003022e0fec1fe844908a6115434486af061e0da419d87ab003600b43ea80490ed61fa4275850b01e200544898057036635dc3b34049800603143f4404781a601161c189808073029c272400d953a1aa2005c6790cfe1e72001c039001a000c0058079002a0d0c32a4039800600340058079002a00e436587c080730034005800300f20054362800d0016000c02287ab00720a6c3cb8783029e03cc02480470f0a0d144fd87b910b233a420c881108b203c451440398016000c00680390f720d143d58045801a000c005807904f500e6006800b000602040448087139a1e0c0cb800b000600340408089010e273413e87970f0601e400a80f3029e012401c804500ba103c34b84e713de13943f0855d0d0607d410084590b7218ac3b3440f801a) (q (ReplayFast.packedGroup 6 0x286c0a5417d88f611e421e843909d613dc1ff8ab7125905be0918857021a2254071816711f2006c49480570d8e25041a4847b08f205bc3c3817d031e24d42f8843d09ee13fc4968015140e129419b8abe831f006c49485dd0bfa286c2758a6f002905f60918857021a2254071805708f611e40fa8209126a17f404384eb0e1105be071812310ae059c47c801b1252043444a86eb0e6632ec00a8a1b02d71774572893482cf043444a812310ae038c19d88cb05ea059c49480db0f7a24d422585dd07b200540b587870e921bac18a8d55149a320c0fa820106d221dc0ce85b70f2222c4019894282d7038c08688950246215c0b389290f7a24d41ec801508f62cf20b3c33b02ce24b40918857021a225402b847b08f2140c34c85df02d610e41ff838e82d7043444a80e302ce24b428185fd126a232c3c38749152e031450141678246215c086889500ae232c17a890b0882209c23e847b08f2012c27b810509ae1eb43d486eb0eaa1bf408e8329086e10f406d80c901ae08ac2f887770819048e1a288f902461b3449e4123868a23e41a088cb05ea043444a80e3009617cc09185fd126a0824086889505be11fc23c8c3f0d560c4430887450e0219aa091c47d08f611e4275850f0a1224a40d0892d126a126c564410d868e215c124834311f21b1c016894081c7043407186cd11f1038e1a280e281e731445c685e481c7038c08686cb0029038e42b8123009613ac282850b125a24a400d80e301e623e2091c857021a012c091833b11960bd4360833b119611fc23d89410d32177c1a18895046630642e583a10fb21d541948105140e24b2091c857009623e400d86c7125225040168123125a13dc0714123884a0f22086c93d024613ac212810d10ae13fc27e84f7002a24a449684a5164e18e44a08c690d8e0cec47c410d824613ac34c817d02ce048c49e810d125213bc496834502d504362ef847b009611fc1a088cb0466172c3ec8749068a23e43638c3f12823144086893482cf109409184eb08fe11ec025801509f213cc494892d06821294272834711961a6407c889505ea08cc2ef85cb182e0ca2091c123125205bc44a818f10ae006c0b3418f824624a40b7817d868e22520b7c47d08fe11ec025816f125a36443d486ff0bd6038c2e5885704660d04465416f88fe11ec23c804b0bd605ac1a2885700ae10f43be87d10b9608cc19d88ca82d717ac23f847b11f21b1c00d894110ae0d0446582f518320e84503814b8da20052091c93d024600540a5816b02fa24b4212816f0a060d1419d8cfa82fb048c00a804b01c6215c1a2816f8da223e20b5c941112a0d1c42b802d02cf0d0c47c414b927a048c362801481c711f423d847900ae17ac21e877d044e1f44268867b01c5048e23e847f0096048c36388f913ca0cec47188cb0d3a0ec435b88050eaa2be407941238a1611f423d89411436043421285df126a304c1e4857f093224b40718c3109a104362858b830ba6101c3b540f386862252071c47b08fe1712053c96511e235d4451409b888e1a6204ac2f30d11016e045805b081d001e007800701e1005605387d5002a0254667809b068a10940798503094a31a2053c015012a333c04d8123014e256c2fe84c30a06021c211814a814f0254667809b068a217c091889d00ae17cc3ea88d3002a031449889150c32082454b87450dce26145028b610c862f0c11782e107fe102454c86d709d6318469540158136313c04a86cd154e025466786a319460d1442f8d2b12a2048c44e8057002a256c10485ef0c321b043c6827f126220d408286d701a621fc5fa810d0c860ffc07188eb0782029a086c2f500ae1f143e789910e921ccc4c68085139e1f745b04015802a0254667809b0246043422585dd010e17f419d84bd0a061a24211866903da1622086c09b189e03ce04a8ccf068a217c09181671139005604a8ccf01360d1442f8123113a1e34079895b043e085c00a84a9021a132428184230296059e19d88448297112c2ee833b105104363c68217012a333c04d83450246217c44e85b10b561a6419d85030846211433440f383ea0254667834510be048c44e878d04fe18642f780f317ea0e1c06988eb15ae1d144c2864307fe038a079c123012a165c644889d0bde18640fa86a31946333c07983ff0892114c32181e50f9e347c3a489cf11d503ce04a81f50d46328c667809b01c623ac1e086bd0fea313c6d089da81c7048c44e85ef012a18640258ccf01360d1442f86cd1262245441a89cf0e7e1d1c3a282270e1a1b9c4c284cb099a190c5e1849919c213ac02b840916c20b3c1708c0d023e134c08e817d01a606da053c78d0f36026c0458d67012a1a8c1e1816f00ea230c65b81b90766059407982730fea309a051c4f718e5026e04a8ccf0f1a026c475826312c20e1c1e08b170146005424389db02960eec0988d1f04e602544a380e310fe14ec1ed838301be2bdc0ce810d02ba217c38b89771aaa2a9a051c0e3013623ac131896107821e341c380050146029c1b140a3812a038c43f838302ce026c475878d04e6251c29d826312c20f04091889d15ee0674086885f031e075c051816b03ea087c3d2895b0c3217bc371416b81c621fc4a380df012a0e0c0b3878d013623ac29d838702462274151861109fa015c0058ab082cf026c475878d04e6) (ReplayFast.packedGroup 6 0x154a001c08b0006113422b8b2f0f0a09e403a827d070e0a3c316896d00622fbc365810c80070e1c3cd8165000600a4672814908aa01cc03a83f70db500a6045807b02e205140a087850062157c01482a304e611bc058808e82cb1e6c1c38bef048204340b2814919ca18d4365896c87ab012c555402380a21c42010c02300420c621d3c2e31192288a199c16709c10cbe0dc84e6865305f404742ef826a04e42ad42d587aa072c35e42c9837213820eac1c103aa023a101c23300ae0f7c3208b3104060b2416a8322859b059c34c429f86fe0a060d589ae847f0bd402589c7140904ee34d899a812706e435e401d8412175c6ba82f70e7e1d143ab86e70e7a26141578283050e190c313801d04ce006404983a70a1604ec1a8421d91fa31d41bb83790a6107f614f82ee82a70e0c0ff414b82ce108a07dc14901f5048610082d701650466069815281672d845ab8b3c803f27ac03280b300361b1c08c8121129e20b448688b5005a0ddc100848b09222d84395873912ea225c1438319003e034c064887b00da27fc3778d1301390486363812109121234091828d0d561a6431786290b5a113c67241218242051e3688122824312243688b830ba60a340e3876a8233019408b811904920d2409081470fca1f7c3a487330f02052c5c1842503fa015c05188b70a062f844de855d09060ccc25841fd86ee08043688319024603142b0414b8166006c5c788b4828f0484059866b0c7e1b4435c832f038e2e0c2e984b082430464059801b0d8e253c460837704021b440a5812311d2031423c411980361b1c016894f114a17ec0a540c182461a62059c6c705be0b6401688c080cb207c47a804b0d56184431786290c622d6403288fd0e1e13ac091850f0a061a5c357885111fe108c1b4848d0232223c19f88c505ea041405985e7195a1b1420f8235046e242424780c10ea61d1c54883a10d7a0f842a1867b159626041ff87628183107c24687030e4231cc26a84d7009a128c2a3898b099102ce387850311fe143c428810505ea13ac2118123091a046444786af06d2129c28a88ab009623d440f823f089620342b38a27136e08a431f87ab01820fdc19480b30a4a02741cd874d0ea21d4c2a1815112ea1d64380870d0e42135c1df84d30cee183410681fd1316144c1a8834f0db20a043c7842d0cd504661da85f303c6015c398872d0e061f7c639866b089618fc2b340658d5618c445584b300ca04644288347068215c444788c50bd208cc1da82010f8504660a3821d11fe1aac31888ab00ca13c41bf804b103e054c447833f118a355403f8119020a1cfc4eb82270241087635584b30c5e18a45ac82cd10a208742ae8c8b04c50b361a383410ae214242128672843b133c355863111560dfc032862f0c522d6428a8611103e054c27e888f0bf60cfc34c88c502ce0bd46aa81ab0d8a123429a87470e8a2ad416889090f421efc380805302021ae425d856f0c7e10cc2a7866b0f6e0b34280414780ca12cc355862f0c522d64318881f10e227fc357809d06d20bdc189873f1322124c44785fb067e0d1c46288510ad623fc25586990aea23dc3f680f9045215dc2748525084a051c225821d0d1231ac187457782ce1574645457587420ec468b89088ad7012c17b83130e7e26443c9856b1522365c08c83ad012e06da249c2f706261d1437384b311560ed41008575118a0d0424988508aeb092418d83490ae217a411986e480cb12cc355862f0c522d6428a86311156184447a881f019e037c07080db10e221444ff834706821abc04e888f118a0da452083b504021cfc3a289910e7a0a0c143826904d6262c2ad80650a262be42b8c64b104115a624d84ef096d03d62fe81671041038e07180f4811b038c046407f81c601fa2b1c0e30c25150607185408113038c044414381c6050a2adc0e312f110f6071843c8a93038c2a4401981c600621fac0e307e906b607181ac8ab3038c38e455781c61f8a2aac0e31949154e07188e68a97038c607453f81c6152a296c0e30ec9147e0718c0c8a27038c5f841b781c606da288c0e313811436071853e8a17038c369444581c61112283c0e30ee5141607186e08a03038c37b44ed81c61bca265c0e3166d132607186dc8987038c3ee44bd81c62a82191c0e3153108860718322800b001400782208927036c5318316890f0fac144447f86820d14462447d90da037c467447b90f62d3c42340f182a203c223cca630631114e425801b1155113e28f84c4888f129465e40ad852202b4146444183721ae221ec6931b0510de100852c880f0e0c3da43df8bd61e5202cc69100b10f7602583de85e313fc17843d98d22113a1e4c5e90e290f0e2f98712877f13fc333405f879a017a1d9c68b17790cde1bb83dc83b315a40ec43158ad2144a175c5690ac500562bc8014852f15dc00a42918aea0052146c57100290a262bd801483a3074400a41d583aa00520ddc1bb002906fe0df80148383070400a42638aa600520f2c5010029075e2838014839f124c00a41cd8ab200520e5c55b0029071e2aa80148373155c00a418f838e00520bec1cb002905be286801482d7144400a41678a0a0052091c50b002904360e6801481c7038c08688950246215c0b388f9003624a402b816f018a17cc0be87870e6605ac091885702ce23e400d89290297))) (q (q (ReplayFast.packedGroup 6 0x16d60e380ad04f61af22d7c815066a20422d5cb53010515ee53a84968af30b1c16b83ed070f0e1c04145778c22187435a80828aeb0f3c1af456f86d20e5426d80828ac30e5404144a19316042c2644329883e0f6426b84a1020614420ddc1bb0651157e11387c7105d085610a89fb11f9151e16b8b610e5625d452089e5013914c6211881a842b020c3578391072e23742a3821510a205bc298454f8bda1874290421581061abc2a383970722237417b836902461c3c48184db052a20cc3a28215111d151e1cb839111ba0da42a3854f0ab70194481454f90a20bdc2f6820f0c3a136c14a88550e7e1d144478991130a17642d1859d07fe15f419f838f118a23fc21181050b1208a41ea45478a1e14c664f870f07fe240c2f6820f0c3a277c14a4521841e168a175c4a9094a04520cac521032a0baa28ac4a503ca131a193c3ab064d0fde4e880e907ed142639284c88a0316345ba44e19376138a183c3071681124e0f28c60891f17a457e4331967a1e1c3a4807b0e66015c2f980b3152a094c17080c90aa507a622585670d9e20a43018652810707a445f86cb01050c8e2a980c909961b5a154c23307a90a9e28184a5067631320f4c1e911561b4404141e9973a07a44fd886a83d307a415388bb0106034c1a18889152e1d1c3868c5a854f0d0c19d89fb10d6222445382a703d2034c04188ad00ae13fc62d87050e16264437386fd0552112c2f9848d147e10fc20e83ff105216da154c4ff00ae0bd402585eb04662be4519874b0c820aa40fc820700460c8a153c2f503d2034c0258083115a204c2ef85dd0466015c27f8c5b0e961c14385810101fa26443738af91466008c32082a90481020e198848f0926020c0a58123054e0cec40c42a78106048c45a8493111229840f4408389c2020c45f848f092622242fe82a689c3020c35588be891f123c453833b0661123e2478123116a059c45b8083117e07a45af87ad0e9230fc6aa448f8662020c45f833b114e1a4c0f486990bbe0d0c444823305ea123c45d8425195a015c45b84e1116a13f406d874b01f2139c13186ab0c523532270c6ab0c5e1382247c3310686222411981e90b2e1094656848e890701fc2424083866207a41a1833b1112229c0418167024622dc45a845314c1020e34c83310676229c17a804b068622240f48057010617742298425046622dc24188b501b613f43a580f909ce06e428044f5804606da241c1e906620cec1a18889114e1a640418453116e177421282c90a01020e444805711761ef445a8483116e041427b86d7018a034c435810d0512131c2668ce3014a020c0ba816d07120b2a241c117094a13d436088c10372120c27144f5821a318422384d188da0a22247c8b7066222ec0f48117067634c43de88b488a709242678ce90bfa048c410433188a60cc4455445388a6165c45581e9091e1344444445383d2045c22988b502461a642ef88bb0bfa13d400f88be89eb1b3445544ab89ee107c28b84d507b2141c08187b283d312ac45586d103d112ae1a2884a83d3212c27a8347111212ac0f484d18d560a9e15386ae83d307a445a884b02d613d4460834511560d0445383471112068428487ad09a22be43a68975143e21ac285c6ab0ba627fc3178a8b038e063c14844d18742134467f450983d222d442584f5068a22ac1a088a7068e22243a48755143e0b8c2dd886a8957212c36384aa8a031b0446044f590960cc425544d18126150c59988b683d3212c26888bf068a22ac36881e889c318a42d68789116507a60f4850f068e222413e86ab0d5e0a9c62b85ad0b5e1dc43b344d190961b34255c3451155124e1a183471156212c247c6c70f162302153c8bb0c220da44568afb0956123c39f87470e8a089c38686e7130a124c1ed83451096034c26883ff09c2177c5e1881d00ae102445a8b6104a60e3c15382e1116e147c274c4f7023913861ff8699173e13ac40e8b69116a0e3c45b44d18e8a26142f8864289272bec45d804b0c2222ac24985f10c8616741ff881d0cf622d4287838f099a22dc09483b5055e1b44214843117ee0a42255cafb1176184427a886b11520e5c4558d750e8a1b9c4c284930be2190c1ff881d116a143c64f4493915630bc425448f917631444538afb0632034c1a0884a8113063c0b7829080c7019c03182fd01110ece20f86450d6e200c40087210dfe134433d83b2890733d458584c688f31d1c3a287a1130a2f9222ac62f0c520042227c31f17762ed4219c5070f650f8609c81330a210d4e33e867506a10d361a6867906a50b4617b82d0863b1a84250868085bb1b1444340899b0e0222168c36f14fd0b260f284a5059106fe0e881bf011d0ace254829a8387075c04986b9015a070c148429384fe0e6a147c6b90d7a070e13d81b30586070a0c6c18d011d06b64c581ac84fb05bc4d442419a1213220f8c4a30212134a0ccc44b0b69046e02a82dd055d02c6091896d0b2e02c408d8c130d5611bc46084a703e105964ba8670823725b42cb811b024602c43558c1308de129424b8083033202b208dc61d040a253c53287cf0e661d2416b820516c2219c1a0834511b60cdc48440b18246304c144828d094e129461e4097863a0acc06989810e8e1c3408d811d05a2025c29640038d460dcc1c1829311e6000c443407b840e035c54a40298f1e) (ReplayFast.packedGroup 6 0x22142bc83f284070cac28c4001908e1c8443488870d8e21c419d886d00960bd4319864504660e6c212805705ba059c3a980db09fa1d2c07c84e509ce1a1c24c84ad0a86270c309886f04060d841d080011479080e1b48c03070d0006390886900961914309884701b60bd402b823309fa1d2c07e84b30bd221cc405874d0ea225d44be86e708f612dc10186a700011d4e0b38cfb10f51bee423872110d2220469887bd10f518ce44386c710e20cec423863310f6221c39088690f7a22042ee86c50df519862ee86fb024215b2319c8870d8e21c419d88470e4221a402b86610d82221436280f791021c8443481230c0e279404e80f70c661ce6316853310f11c9602b887307fe102424984cd099621f406284f70dad198639085dd0cc11c861a38343108e21c43c586c7110d1c762f6859c847b085c11e471781a6041402b86d68e2b036c29d8383097626ac6aa471391b633a4452471191b6259c23a89588e130aec45146fb818203d22e3c5c71aa91686312840501b6083c2d084850cfe19ec6248ccc8b43083c31287a30f3e1d244c285a1199915ae06d856a853f080414f432782160c9a116c235045a222a0c6c18d10991bde432801b12991bce10082d316ca095a377c5eb18a50886094828881530bd44c882271666150c05486bd19fe08840d945938d3205ac241c00710c911d627b849b0905054e06981528023004c00843f18b2609dc30740498966085435a40118022002402442bb91b20aec432439b9082211a024c0490f710af60518057111d0aee6748956856f0ad435d82b7057a016a15ac2bb056a016a07dc0fb08e9020e1cd808284ff09fc1f8421584fe0852376cc2d0105007e13f801e837b06f4041447588ea020a0c9c19301051b9613f8cc4800b09fc002413d827a020a370c8c301051b7666c80828db31bec04141e384fe078a063c0c7010518de31b80828827104c04146d399f2020a1fec3fd01051b3e4c180828d6f356c04146b59226020a23bc27f08ed022e04580828d4329a40414693962e020a33bca4701050bb613f82ec8adb15b404143b584fe0ed21ddc3bb010519ce57b80828c7709fc56e463595aa020a319ca4b010501ce039808284e309c4041428b8516020a13cc279010509de13b80828c5b18b4041462b8c56020a318c27f0c7501d603a808284eb09d404143998732020a14ec29d010517de31980828a6718d4041422384fe088a151c2a30105148631880828433086404142138426020a10fc21f01050e4e1c98082871b0e3404144d580a22f2a065c0cb159d0a6639f899107a909ce16185d4818f164c58a40b5860604d406384a3016a1eb426a424381a623da067c0cf162506a60b58290830f08a415c8a550fda090c1d083a319fe003c0d4809c830b09cc04140a9830e061202dc2990105000e35180031575010e02d8082805705bc0758289099a04bc054802b008512a6423810510f90e6e1dd8c0086db28f41d0809285d71094273429783960bac263423d847a020a0c6c33b10a205ee368800786da21443638867000e020c0bd86ab0c5a18d429981c70d7a1ae414880ad058606320bdc17b10c2048c42d85ed080a13ac14b884f000e020c1b688510d561abc3088399108e321c23c8aac852f001c122c245010505ee003816999da020a02fc1b91512024a003c17b10b6048c3558699000e2e0c2e985ad0f1214ca003c36d10a21b1c0bd885b0d56048c357827f10ce21841f882971066304c25284a908460d242d7853313d211bc2668289051a05a44e1839b000e017a14bc36d10a20a5c19f857310990a5e1b6817b10b6048c34c85df0d5618443578369109208142bf88510d8e219c1a4891f09b62b0404e82f3095227fc1e68cd10d7a182c0d4417b86da2144363886702f621740b381b901261ae414b8861172e0e543e7809d0e920f3419b884c852f0b0c2fe88630d5505ee1b688510d8e219c267842302f6211c4ff86ab109e0e5443085d30c5e14cc0e386bd0d720b0c2ea81bb0896177414b8589092e0cd44bd4395972e261c14a417b899e12cc0a88c8702f617dc430417b84fe0db442886c710ce1abc1cd867302f617742fd884d0b3221221b6c36d10c21abc1ca808306d21484091833b0686213407a867710910db62d585210246059c42e885b0d5e0e5c1078847190e0db2298c34310911486357839501060cec1c5884f06d221341a1884904020b5c33b85fd0be6218430e82950e8a1b9c4c287010caa2acc5cb89330a4208a4217885b0afa0ffc3358c610a6119de11985e90caa1cac4ba8ae8844302441104673908e19cc42d89e50d56214431785330cee0d241e68d1702f519de2fd833f109a1a6450f873f13221b440a586ab0c5e14cc0e386bd0d7233fc1e788630fda08a44064673889a162c31486ec8ce325942fd88a2838706e40e1466792ce1b1c4814661813607a2329c14b0bf9085e10b80828b2313c45e042e58b220b92325c65b01a6348a2dfc6930b7d00a668880288003036c00d8d5500022a5210dc21b010518e601688488c2b0bf41d88a188c271a741d88ae713721ada0f4c5dd03d1183639482548ae30d1c1a0857088371a4c4c887d10b96172431f8bc508351716348841f044e1f446028b328a8b0cec69842ab8d22107c18f82ab0a8a0ca208fc691023e1c141138c4118b9)) (q (ReplayFast.packedGroup 6 0x11fc41983450bbe1a3c17a888f11ea08242028239048a027434e83b10d5e0da41cc831100021cfc3a280df13221d5c4c285a5131e18541a88a65174a160c13681390c360a862228736847308243c187cf0e9230fc18842158006020c0dd86450d8e0d14357836906820d1c46280f3111d06ee00186c1037507a60c780008107020c1a281bb00061b1c03286668377000c36381ba821b020c00186c7021a06ee1a28906821b04340f485f10412165c02581bb0a1e000c3638341068a23d440f88c50c0e1aac3088651042a0ed40ed8ae900021cfc3a282270dce1cf44c28c130caa2a8c0358b5d0a9e2e9424c84a5045e10a4218823911fd07a60dd850f01060d1400186c7120e1c3c33341bb80061b1c1a288fc821b000c3638345068e223a021c3cb008634ba041c6c10005007e07580008007000c4a7808306620d1c4334003803e25b400185df0d960302058c0010566103a041c0030be6229200fc0030bbe007c18d88430d46020c34c82cd016205ac4a788670e220cc40f44083800617cc54288a480931a642d687888007020c4a78003021a219c36886cb121225b41a18049114a000408c85aa821b0434001404381160e34021840f056603bc03a86e1099a06ec01a82b48007020c4a780b1000622941a182a08007020c4a780b100060d1415040038492020c4a780b110ce000c4338123003e0c6c389842512b2129463485148007000c091801f124a17f44b380570412314431e87470e8a0b8438686e7130a281464c83ff08121ec463084cb09d22562058c96d0d5e02c44848049068a0d0c2b0800110ce046445240b182461a644b686ab003e02c42fd85fd0a42166445240b182461a644b686ab003e259c05888a5068e176430385730a6618b400840838106219c195896d068a0d1c48488a50726259c61f833887270d1c4528345121212cc00f85710b321bb4367800111e6287c46482e286730b7c00f8925108610141048c5119e6285c39f87450b0616043ab86e7130a0abc5328783009e186c2bb86b511e6000417787188657020c43386cd15050bae1c98000821b0d14529408380362424195800101061b2c08640838656000400d8909010604364fd896c8107006c4848343003e000c6aa8745130a1b9c3a387a10e7e0cac000801b1212036c25988a501062e6c4b34083914a2644086801f063603d4680823305520e8432a80f9020a020c4ac81cd02ce0baa195c01b1212036c259801f06360cac4b38331114a0ce4001853b0d9635543a3874512ee03d43d086e70fee08cc27e86410cca003219cc96d023215b2198c01b06610cae00d890901b60cac3a38745130a1e8400d80db17362294198c34312110cae00f8a97068622920edc37706fe074e10a8000803f007c0e988a4803f236c00f833b1211007e1ed82a10da225b41a081db0246007c05889668647034c00042dd9a12273a00fc6ab06821a642fe852110ce177c00f42c3870614ec06f819680d70b5c100806a84b71bb40004203821a00020f4c95908461c4c0f441af813a08243af41878a2e143422f8c24813f1a7c415400180020d1443886d100020d14438825b0d5600041a288710d8e221c0b5809f038e1af435c829102ff0b0c0df409f8d5e00041a2809f05261ce204fc001068a21c436388870d5e070c3088c3f02d61c8443482df068221b404f88790c5e11bc440828914d607440df81b30bf21aea04fc61100020d1443886c7110e1c8443482df068221b42e9860311021aec6288a6b06ae1cfc4c88423030e204203dc985172d00064238001067621c400d887b013e048c34c85df0e4206bc44087f100f61c8443482df0e8630bc437872b048a25d43e3817e835f211c000833b10e2006c43d809f02461a642ef85fd0d9a2214355801f0a41068e16f804b00ae03dc27b801b035e068c2648775040630bc3ed82071a12147c06484a3186a0472101c72b0e6225d43818c7308761174010840c81ef0f241188cd30fb1027e368887080f7096c43840018e4221a44238203065621ec02b82dd110217bc436800110e6202c1a487f101ee01ec11f84a902021bec20e833080f70c8c625807b09fe015c11586df0ef6027c385878f0662154c20b8105077d027e191807b189608ac36f877b09fe123402580570bde1b9c37e8985156628fc21f8ba505c2105c20185530a96027a191c4ff091a015c2f787470e8a1c3438186e70f1e10fc5028ab308120b8419140f78e421fc44348057110217bc07b8123110a186419c87450dce26145028ab30c860b84392433985ea3144517854d067220240e581d5077619ca195c72110d20b7444087bd108d0b7610188470e420b7443d80f50656107400d88710e4221a4330847a86571c8440c82dd8bba112c04d86691052162404381ed0c99080e43680010e420d2410183eb05ba1abc44242dd90da0bd439088690a9a0b74487888085bb0f6c43682f50e4221a41198495108e202c195839b084a2f8402b82dd10f60b3c17080db09fa1b2c3a58ab1020206da1f5c00110da1c841a482f506d20f941f5888106561af223dc6cb11090fae1b4872110d215bc48d861911090cae390886907360b740dc86cb05ae15b444242dd90da0bd439088690466211c4208641084a1cac2a2897508f5080e39088690bd20f0419c85db0c16080c1c583eb070e) (ReplayFast.packedGroup 6 0x338c17380af0d41022662b86830d0e0ff415982bf180e09dc1238b1c8057063c04480eb052e00aa03bc09d0022020c025801d0d9a20fc49088d911460b7c2cc83a707460b8c538820703f21d343a8899100aa25d43ac86ff0ed2358c5498a0b1a121c7c0da817706a60d344d982b10bfd01be016804980223322016c01102f61b443638003005a06841a380490bce2244212801d0106012c1a0816b1116142c17a800101be2a4c39f87471322089c3e887a100de226c0dc832f19fe25fa037cb3309de107c193849b089d012636380030da20d040b5850b00021b441a080490e8a1cf437387470f421cfc01681a1003a05a406f8991007a1f4411382df0bd61b1c001808300960f6c100806f0caa01ac12b88c70462015402781c311a22ccc277841f0b8a2ed418f8ae3020e12f2024c02d003a012417a84b90d9e24bc4ff847c8093020c1898c7d01be096a016c0110da2001c355812300920ad2008c3db022e006c00e86c7000600b412480770da21aac0498b830c5202f4008409380ee1b1c0018093005a080446683db022e1b1c001802d04921b4403b801b003a0d2409186990d56024c13f892f018a09b426689e9002225bc21185ae80ef1b343638003005a006c00e808301d225943688209024601dc07b80c5123903de00d84cd003901de3638083000600b407489650bde08241ff8077185d03a6363801b003a000c016824907b603dc2f980570da210541ff8003022e012c09186990bfa03a41a485a7084a2e8c18482c904721a244ab82d5093213dc20f808f087602b45fc877c81ef006c00e80f7028e131207bc11f018a006c00e838f12ae248441f84bf0b2e1b1c001802d010613dc2f980f70bfa107c0d140f78036007425386830d8e000c01681170106089453680f7153d047e00d801d028e1332081c1c7000503ee34184c10b71024e00d801d022e024a07bc5f70c560042049c17b0d8e000c016824901261b1c00183db0da202f609185b50691024e04980110a661aaa049c62d0d55020e61f80928013002404181b306561fa436e409386f60f6c1e583790002024c0048377011619bc1b4863508260504047832b0105024e1bc800106ee0f6c1e5837b06d203ec04586f7012602f43e0807502e61b840c4808f01ee30a40dd40fb86f60de4000837707b60f2c04586f701260da405e87c10dc21b440be40f78dee0f6c0ec8122817b0c3407d409381de039c3e0409187522f4201ec03d007e0f5440b408187460c9202fc0cd035901661c68000803b0c8442d86c700061b4400e80590ca6177422585890f1603d419a85af0d7a071c05e40598d8e000c368832110b60f6c3c58081119e0164212816700bd016648689450642216c363800307b61b4401685e9043a00742cb882d083e068c02582df00ae03dc27b878b0102233c049809d023e016407f810304f61b34379809118fe13240698d0914d9016636886c707b60074001832110b61e2c0168081119e0b5448689450bd208742cb882d083e068c27b86bb0d7a18fc2a182850472023c048814300b21bac65c41438bd20b7c02b84f7083e068c02c811f0e66050a142c6d10d8e000c35e81c7003a02f63f58b830509024e1e68cd10126182c30488930baa02f452a8c20864300741a088cf068e22642b882850b3205a200ec321129218741ed86e50d8e000c4868285043a17b4198885b005a0464000801d0b750cc64a486d10bda1b1c00183210c3a0ce435d83a106610cae0c28574864325242f6832110b60cac366894d13d61b4419cc63f07b608744a486c7000605ac1a08699119e0d1c44c896f05be31442fc8745037e1c044da8288820f041c288432b86560c8442d89490da20cc61ed821d00961b1c001890d068211044678347128a0bd444c82df18a21cfc3a289910dce1fbc19387ed156604242a4432b8642216c1428341119e0e8c122809c864325243638003022e1e2c31c82090d9a25341908001119a0de406983188603117423085a2849f06e400141d381a6036c0e9405d81a601720f0c2050b0609a41808bc303c2093c1414303899214444c5826b06061bc2191c4a702de131a18bc2fd06a60d541d68b48857f0afc1eb417582ea00020dec62b03790ae615c860e856b1aac3178629025d0a861c08ae8851f098c270852484db031428a423987a6301a0fdc1191115062e46788d103f6213209cc84901ea216c43085ef0585044600781110d19044e1a7835104da04e415040e9838e03a205bc18b016e145408942158b02185c2ce40d581aa2ee20e2c34f1902099c1f0416586d20e5c1918980825f05bc3b54115911e006c44c40e9852202b4147407782ca1caa037c20104662b6a005c0db09e2126c0058abc80130c341858009068a1eac36689ff0f81009e63388a2801303a40e2808304720ad410a830d06160c1435d863b00120d8c1c48d0501061af4074816b0126072c08a812f004e05b2004c06f010603a40e2823906b205040a4808f180e01dc004406f81d20714037831706b205d218bc0e9038a01bc0b6423983660d5c11c42b581060714074839107ee01dc00486ad160a06cc11cc35b199508561c6807501d205d40e2c9ff038a063c2d486d1031d06ee0c284cd06be112415a410d880a0c5c2d287470cf61e8466e408383760854001810d01061b14363816b0d32)))) (q (q (q (ReplayFast.packedGroup 6 0x241c0b9802f111e015c06d80d9084a024c341857d00961b2c360823911fe126c20f8ce907ba164446288dd01f2068c0f5417389fa036c093890701b2109406a89030126162c341857d00961b2c3608239048623fc2a1849b083e311c1ee853b00b22372093c0d50ab5024e06a890300ca024a061c20101d21cbc0a14093920e1b2c0178093118a241c06c8425014a23fc0b3825d049e0d2427381270351029636082f509de126c203802f111e0364674885103d217a4119841f17d2042c08480a512ea012c47a881f035208943d687a90eaa1ccc37f8af907860f2426482dd0a59029606c802f111e08cc21285e900961d343e987a715f20aa41d080f9018623fc20f8b33014a172c0a5c5430c7e072a061c16709ce1b041274093920e0364212802f111e17a42d4834110a2036c02b821d09fa1b0404987d30f4e1c1c3bf8225023a03e4061816709cd030e48386c1009612cc47a88ff0296126c20f80a3063e198c24581890015024e1a0885109fa036c25989750126265c46e830500b2068c03f80c282970da41e583050346030a08bc4fd00ae2fac52740d981b2043606a81171205036606a890300ca03641e58369005e12cc22585dd059a03d421183050b120cd4061c0c30d11036606a89030bba0194483844b005e223c25980d903ea08040cc86d90d961b0416680f50206108c22c81d881b303643a286e701aa240c2ee8065120e112c017888f021a214436585fd0be6052c02b8b670b11043606a802b120503663d2831110a20bd41a088c48187030c1b040d5805e223c06a885101b209640b9890709f204343e7874918a211fa086c405041217bc3c18a650b3e184433e86ad021a037c0fe425986d2036436583b882e71b2c06cc0d510a200bc44781730682231417a85ef120e186410482c303d229943e7874901b20c4210dc565038a000c2c7824f084505ce06a8851005e223c1048341118a1abc1b48c510e8a26140b8c9eb14c9035601787bd111d01fe12781a303b100be0178903080a17b403f834710a2036c27e821b103e11d447f82f511ea05cc0b381710c32241c2bb86af106623741b481fd0afe355417d85a50e7e1d1c06887a101aa158a0b8c81f00fe00bc481834710a211d447f84050bda036c27e821b02e611e46aa836904b21f343d0848509320b343578d3302e10966017890300fe0d1c42880db0bda101427e881f08ea23fc10d817302ce178c4194173805e240c365890700fe0d1c42881730d5d086e30e820f08f22a520b9c36903fa16546aa417184ba08e203fc33f118900be0b98117068e086c0b885fb067e0da43578477120e214440f88c5005e15f403f82cd11fd01fe17a84fd01b6012c24d807f020a107c2b486a50d01045e03285a8805f12cc2db8b250d6e0ffc0178033022d086e10d806508ee05ce1a388510bf601944838171067e1a6446285c711fe1b2c0b3417189be17ec032817304b205c440641738bf6019419f844b09660664043879107fe11cc0178033022e2d64301856702e305c42114117918a13f4483871501b6045c0b989810e8e1e8468a8a4913ae126447f8167051d05ce1b483cb029205ca121c00304e6076211cc24f066508c620f82270fa20c7c0c442258a86093c59988fe843b03a423b820113b905c62d482cc82a30544149414d82a20532000c171000105b60b6800082e705cc00041fd873200020bec17d000101ce039800080eb01d400040ef81de00020f8c3910001078e1c4800083bf0e5c00040e781ce00020a4c149000105060a08000828b051400040038d72000a0ecc6bd0005074635d800283971afc00141c78396000a0e2c5f50005070e1e78002837b0f4400141bb878e000a0dcc3c5000506d62ae8002836717e400141ad8782000a0d1c3cd0005064e493832880e301c429f418f86ea07120c4c6910955018e1ba806282f7006c2b540cf81be033a0b4c68b0765051e18d8452828700443a0404388ee010a09dc68b0c25047e27b8716816b03fc05a410786e604ea07bc08303f903ae1c0843680ff13c403f40e98022078a06cc7271a5d020617e8080817b1a4437740b98d2a0c9a035c37f00d502a61c18242814b1a2c247409381be02e2048c5ab0075022e185819281131a540f8407d89fa036203bc58b037901be15681de80bf15842e14041814a11c201dc01d11f900b6091848680131b44004402b8ae2143c2fe400980ee1b1c001802b00de05ac2fe84250d32177c1a0802d05be00ec366892111b208cc00480410592255c20f841b0e521cfc3b483c319862efc0fc82f505be020c02583130ef201f43a886ff0792132402f83ab07c501f604883270991010617a89210d8e000c041801d03fa2a4c103873f132202a41b68956801300b4037834102d617f401580770d9a23640008599071a022c004866f0c6900ee020803b007e205c20d860c80ef01bc0b58699005a165c03b402b80de05ac34c802d0b2e00ac03bc6cd0ce100ae037816b068200b42fe802b0b320e92015c06f02d60d041a3802d0bfa1a642ef8077005616c410f82170b7a0acc3e5402b805a0f6c363800300de05ac1a083470bfa1a642ef807700560e7404481d1037e04a415b807d09990226016806f0d8e000c1a0834702d617f434c85df00ee0f6c015839d1352315c1488289038e072c04484c51746) (ReplayFast.packedGroup 6 0x1dc5d184cc804300dc48180a500ca00bc01d845b004201c41b483cb08ee27645ac807780ee022c1598bf280e301c444785e901aa122c010845b006e240c02580a5005e00ec2668c4f098e2764614841511fe0acc5ac86d9083e085c1f880c70c7e0b0411482470b960d043eb88510e06052206ac065120e187c038888f0bd208041da80d507e611a4462828706821cec428872d01d1035606a8703091600840328907014a00bc01d85e9076a0fcc23f88510292131a06ac065120e187c01b8903014a1fec3a386990d5217ec33c89a3111d00860328907004201c444785e9076a0fcc462834100420314032847700e2223c1008851063202f63a286e701d10086032802f007600841fc83cb00ff039c07787ab00870c2c0794021808603140328907005e00ec038888f084a01fc36586c106261cfc3a287d10dce008409e865f017a035209ec5e916c20944428823308fd0086062807100fe0194483804309160c4c3a287010dce1d1c381873f0fa2223c2f480210c3e012c0a1866b027a09342e08438827b1f442f4802f007604b401b89030096029432085c910a2107c076847f11fe04f42df41438bd2197c125407f80ca241c36582f5118a0d0442882f711ba19fc245802100ca241c36081a300fe076447f854309ee2b2a038c037120602942934043805e00ec0328907006e240c021888f0bf612d2021c02f0076019448380a500e219d433e80c500ca241c30f804308d22662021c6750cfa00bc01d812d00420194483861f006e240c0a186d901f6010a0a1c6750cfa00bc01d802100ca241c30f84a700871094245814300861aa20a1c48b018a0194483802f007614dc29e801f10a2015c18987470e06028c360823911fd010e37c87fa80430084428847f006e240c052802110a20194483861f07fe118c1a3888f08ca00bc01d82f50d96010c0a180c5025a039407689810ffe1eac09e897716360194483869b0a0223720a1c0a5005e133401d413f803e1332010c46508ba118c1ff8065120e187c22180a5005e00ec47a881f02860fe4069810700421e1c0a484c48043034c3a4871b0f320084189815f02c20be40bb813e82870ffc052802f0076050c26287470e0611740a4c02f0076129447f80371206019448384b50bf60af20a1c3ff006e240c093c0a500ca00bc01d84cd098a031409680ef0d062a3c09e888f040211dc18c403780ca241c2cb802f007600dc4b784b4806f109403289070c3215fc2f0804b005e00ec47a881f067e231417a834710a234c447f841f020a13dc6568237021a1b0401b80a9008e034c0a980970e8a041c0cf81a7016a0c744c2853d01c504360528065120e00bc01d80718d96010a01bc33f118a00bc01d83470bc221442cb84251a6223fc656822905ea15fc0328907014a00dc06c84db04261b0434c825f0d9601c420c846d0da60a341448271038e05f40474071814a0194483802f0076133426280c5093218dc1ee88dc806f0d1c017803b01de005c19f88c505ea109403289070c3215fc2f0804b014a207c4288d3109b623fc10c8075083e041427b8cad0d3208d411b8261006e0ffc2cd8c9d0f8a122c24882270fa20c7c03840f380b209d4045814906c90366052802f00761eac15980e7098d035647f80b3894a08e2056c4f715a50296017803b0246024e2d4806581661b14017803b00ca048c3878903014a223c1a388510afe178405986450d320cfc69988c519f60bd447f8a8118da1f642a18749051a02b4049857a80cb00bc01d806501aa0302061c3ff0f1101960328903005e00ec2ec888f041203641a080c310a10366017803b00ca127c462802f0076176444785df00ca240c21180d50246181c35586110ca2076c57483b50e8a1b9c4c2870118261954551854f0d0608a4217881b0cd5035636280b380ca00bc01d80b301aa23141a08851111e240c10480c38d5e0da406181fd05021aac09186070ca103562ad86af005e00ec059888f014a165c06c88510a1e181c1b48c510e8a261407980d5041217bc1b48c510e8a26145d287010e7a1b9c30e854f076a2f4c0a8865504ae0a0c1a5822f085e09bc33587350aa103ce017803b0a1e007c0fe84cd07fe153a06cc0b306360692059c02f00760d1c428839f11fe019419f8903118a0bd405983a1010a1d344ba80930d5d02ce017803b068e21441cf88ff067e23140828065120617b417a83bd0166048c27b81d90a861aac357861101261cfc3a38745044e1c344c284d30cb607f41078a7681270da45a88092816700bc01d834710a20e7c47f84f70e1e181c34c883312060cfc2ef841f0afe231405983a1054a1f1466b80d48167076410881d0814b15fc2f0802f00760824059850f0682231417a8c0b014a1944356836901e6196448d40b3805e00ec104857f0bc223d440f885101b20434275850311fe123402b841f01462e24059877d08060b8411387d105550366104857f0bc2036466b86af0f9e1d240a140d9805e00ec09180d8821b08242bf85e110aa036605280d58ca21aaa052c02f0076129c35783691581024e0fe81f1052a2372017c0d5120600bc44780a501262144032821c81270354481810d0126019448340a5824e241c0b988510d96024e06c842501261a0c2be802f111e05ac1a088c505ea029447f823909ca03e461b4173824e)) (q (ReplayFast.packedGroup 6 0x3cc07d80f6823b04740a2c33b0259050600e89a4823b23540a088610022240c08e8343003a259444f82a10e8a1b9c5758604828706b40f1835e8283049c1a28902827b00743658964825313ec02b81170fc2032c120411d803a2594365811c805f0504017411d823a04a4096c127120504a6476801d12ca0bac101812902460a4409683ed07761b040e3412d91da04a4091820305220a24175801d12ca066c09586c100e104ae01981cf05963052094c949003a259436082030676235400e896506e620e41a2886102f6254c045c167049e0a4203ac16b03d2016400f80af098e05d404580750565047608e8127803a272a08ec059003a259448182030d8203de0d680e983b20fb40e383ba803b007407486d1120500760748903003a0b64351801110c2020c41c83470b260d0444f8aeb0bbe235417a8c7d01ee1cfc3a2897711da26443ab86e70eda0e8c33687ef04ae1fe402a81790ab2054435740f78d4603a448186c7002221841a088d505ea164c2ef801d068e2bac176889f02d60b640418c7d01ee1d14373873d0caa08a410d86ab0c2218c4141846f04ca0a240df81c303660b12040c47308de0884266401d81d2240c36880e912061b1c086801110c2020c0258347068205ac44f88d505be047400e8a1f0e7e25dc4c8876d048a23b404082e30ff208a40ce821b0d560a4429981030e9d04760748903002221840b586c70d5618b4299874f02230c8c0818129052104360fe86ae81f706cc0ea40e9868603a2079c1ad03a103a644f834510c216ac575854681cb01c41f640d9835a076206ac1dd0001031e0de80c68157070c05540c780b205041b040bd849e076205dc1c50572163a057c12313b102ae0c2835e80bf017c0398075029e1a4c3e0830d028a1b6a052cd6502e902660f886ae812725dc3e48c8e8007093c001407f841e2bb203cc74d0fa6296a038c1bb0372023a032c20f01be29641bf89f0806f12940f2824f09c500d64f28064806701cc000402f80020a2c1b1402182de007c263400f903e00bc01d8065120e0294025800f0066043401a80c5025a021c48186190bda00842628c61093223fc01b888f04121b2c18c873f0e8a089c4c2864317862e94038813f025211fc29782910aaa150c08484d9084e0222038c033001e00bc01d8035025a021c4818037111e082403289070c32031408680a506321d144c289330cfa17b45e186e70e8e1c3463088ff10a20d2402b8b6109ee0c6c1298ab1023a0b3c1708179011900de01980a5005e00ec630842311fe13143418035018a04340078347067e176442888c50b1204144c0822905310086019800f005e00ec01a812d010e240c2f68065120e1864062810d014a065c1048020806b00bc01d8033014a1332019c035014a00bc01d8037006610444ec8b58806f00dc1ff841908da01c403c806507f20f2c23b80f301b101e648185ed001e029403c88dd004201944838619001e0294017803b041201dc36586c10cfa0bd414681c71582231423f824f0566068c088407985ee240c2f68065120e186400780a5004201de1048a130c8501c601b89030bda0194483861907fe003c052802f007630a405d80c50f560c2c46e89970e8a26143218020806b00d401bc00f014a17f201ac00f0aca11341ff8065120e0294017803b120600d422380370d82071201bc423001e00dc2b3858f0f9e176411487490e66223c62882090bda094c02b8076806f01944838619001e108c2f685670c8617644474035889a0294032802f00760da41fc83cb08ee09e420c8c15090203bc01a868702ea016c055835e804320cc447400f801e00dc48180a500ca241c017803b096a177c2fd89d9099a131c61484150b622e8c2d682b3004202f41a080c707e20b041234021806e240c017803b00ca241c25a800f189e23fc20f80a5099a105426382b3093227645d185b107fe30a436085fb111e177c428834900ae13dc21d877d0f0e089c39983d901d2150c063833503b1003e0328907001e115c04986c10206090a007c065120e1b2c017803b00fe03bc07387ab003e214401b8903001e162c096807100420194483804b014a23d42f380790b722a3c11e84c518c2184444780e9093223fc36082010e521cac1188b3e80f300dc481802f007601fc07780e70f56007c06283ff098201e418388c480f3179c212885100e200bc01d881f06360bd403c831311fe1cfc3a3841f09ee32b4386870303fe0a9404c812b046e06da03fc0371206003c2c5844d005e00ec09680a500fe105426080d50db203ec07287ab04ee024c09482890082125c057829c81f700dc48180f1017622ba06ac0371206162c06a80f101761a2206ac5e7017b019448383470682223c46283b507e501fe2f380371206019448385b9151e1b6444783b502320fcc03bc47f10a1003e017803b025a00dc48180a516b22e8c00786d901f628aa007c077005e00ec096800f00fe03b4428407f806e240c052802f007604644478a2b0d062a3a007c03712060294017803b001e0acc515400f80ee00bc01d812d006e240c0328907001e16340788a8f0b6e223c2ef83b507e611fa03bc02f007604b401b8903003e039c07788510f56163433b8a8f111e02f4093407180ca00bc01d83f9079611dc03f806508ee0f2c1b4803712060294017803b13b2) (ReplayFast.packedGroup 6 0xe3c2668ba5081219ec1fa885d018a141c08486f50ec223dc1ea8135030208bc1db400b80e2002c0098003001a01440068625041e006c08c889900420b0a00dc003003601d61a2884880370bd418d800d0c4a083c1bf80031236006a005c013001601c64a688a3001a1ef400888648017000c006800b00a3014419d888a80a32ae400ec2090bde1864161400b8706000c00e8899104a14ec06f83451092002c083889b013a093c06c401d8006003400e804986360e0c628873f132200f43a289850412012c2f7861919822bb41f78ba508ce03ec297809d0a0e263c3c984ed0a82014431e401d863600341c18c510e8a261410480030c32330400dc3450271004e006801d041e006c001833b0182058c2ef8049111623641c0862500260b5c04982f309721cec68d81428093000c101801b02460a4412785430182177c00e8163068a0034107804b009201c4451882511362a6c082873f0e8a089c4c284f7105d01c617a820302460a4412785430182177c107804b0026255c30e82d7020a2d8427b87290abe1caa009c20302460a44081824f038e03042ef828906760e04312807712360ffc26684c5084603bc34182b30176004c0e78071011e06cc0e8404985ea083c02584b310922194429885d0c3a0b5c1c082a101d618f403b873f0e8e1d142188429044e1c0c4c28215030d006e00e800d0036012445185a11131012600d801d001a01244a6838105ae34da024c01b00771ef4006401b803600740248075007621241a0888a80eb216c1a088ce809301d4241403b8042000c00682d70c4a0e0410780930e760a0c1328405072a01dc04e82f30285006e00d82e900360bd400e800d041e26843a286e70b42181444c401b803a000c00d801f868a120a00dc00d0c4a0e040018021068a0bd4424801b10b5007600e800304060bac09180f705220a240e383bb0256039200ec00d0006007400f8ab90676343a00fc01d05d2000c101808b0006080c17580f7013a0dcc0068937003e0e841f682c7007634dc44c403b8096036c364817a803f0214228874d113225d4628401d800600741a2833b1099007600182eb0406003417a80111092219442d85ef0c3203dc04e83730037101403b4011868a000e0248347001a006c447801f00fa228c00186ab002221240b783410102222c3188573066e180c39f81d1043626441b54003803e003400d801d022a212401d888f06fa0d040b580df000501f600d8b1e803f006c4478011109205ac00f803b0d9a228c355862d0a6604445d6401f8036223c006801f0039000e001888a803f004442483411116037c041816b0007295c001889a8037003c00d86cd00f9006e00782df001a17bc00d801f003a020c104809900ea1abc13e86ab0c22024c39d80b302a209fc44b822304ca02e406280ed142a1ac43a286e7130a094466b822905ca07cc1fd40b981060b7c3558611041217bc049873b01660a1c3b6816f099a0ffc4f48643025e1f3c301874903a20c641d0815681671aac308816f048a18b4299809d025e0bdc3c483ff00ed0266006820901060b7c2f7816f18a20bd43a286e70e7a261412882290132088c30e8283170201dc132857d07fe02cc07684c50d0e07cc15940b38bde020c17a80990c3a01dc1ff816f0999026617a85ef010605bc05980990d561844316853300ee030c09740998636020c628873f132200f43a286e705ea17bc16f8921024a00dc08d809912ad02ce16f816f064602cc3558c290c5a14cc25840b3810631443a286e706361cfc4c8803d05ea12cc490811b0cae026605c8098814f033437a4099844e0bd4104804b055e094411785490a0a033425181090f761bd409b8421011210ac26c401b801e00ec04c801b0d9a120a04cc09903ae000a04cc00f00761b34007801d001a082431187470f42037c3a289851aa208240b889568007093c001829102fe076203ec0110905007600e8049801e01240088006809301240074061818a05d200ec01f03d2007403088a302d60d0414486af0d5607c423786310c0610040e84061801e007c041800d003a17cc030803b02de04fc1ff807d0d560264308809d05ee01da03ec20500fa18740ad406180c2003203ec749066e01d2030c1e901060b4c102861d01261cec143806100fa1f3c5cb407d810608143a483370632288c062809d02ea07c403a401d803e007402cc10d1145007600f800f00b2007401d40758682236202cc2df001a17bc10481e9080a01d402c81fd014e05ac3a286e7130a09445b7859f045215f410d82890522071c127810308462f342c781cf0366023a03ac1e9010601f430880750e8e1e84359816b05120a44020824f02ea354c4ab40758412020c18c8a230622031404e82f30156031c03a407d8bde08242028a6500ee1f3c17982f70e92027418c80590156031c0628075811e01cc0ba40218bda003200fc6cd001d00760b581e9003e04fc1488021038e01d4165848102d9003609e8141001a049c1a18902801b051400e800d1291007609683450182218400e88d5023a259402387470e1a034c44f896f00ae02b44a980b3006e093c2e780f903960e84054400d91aa047400e896507062a4c4bb87f70e8a1b9c3a387a10e1a037c29d812d113e24642f9834510c2015c27e811700fa032c5e4800d0aa6199412a40fb870e))) (q (q (ReplayFast.packedGroup 6 0x32005c20305d600741f3814f00e600cc005817506ba00c402d401d8406007401b400d80061b04006401d85d600bc1dd400d8906004400186c7001e007400683430f7a016200ec0030d820034241801d0f7a000c363800f068600d4451401d801a0274013801d013a009c01d8482804f0034013853b01be1864083402780061b1c00780130022000c36385ab001d007e0018029068a0084008833b0246007c1758203014a00fc144829101de039c14d80410086035200fc48301a600b42f9800d009600440018027152e0bd439f87450e9226443ab8985007a007c04e820b00a5009e46c8561004d014e0068209174a0dc4001869d009600441d88649141e18544c780fd04562d24089861b0816119c180806908d5009e35788d8803f120c069802d001a082400883870d5e23640918027023e2a5c4ab87450182129469886e70b9e17445b082c7007e07541f4801e80a30424250403f898a134460a402d8006014467e8051002216ac01088a280531b1c00740218d82000a00fc1850589006627f805303622d54178401180061b0400880030d8e003c19d802111b1004600186c7001e006c00882d7001a0814605801f068a048c241802102322d8410180190e560a2404e89750082078c0308a96803f000c363800f00360044010893f003d008600d801100061b1c00780290232007a008c0030d82000c363800f004200441a2801b09060cec01f8343005a222a01fc0030d8e004c007402d85ea000c363800f09660034107804b0c3a1abc01481db071615bc0b280930bae02741a1873f0eb62ec41d8802d101e01bc0318489034e0b6c02980a0802300fc00186c70022003a01fc0030d8e003c01f801280a3000c3638343001d00fe00680030d8e003c10782f500520dfc18883430e8a01ec44c402980061b1c038800e80230cec008401b8d8a000a008c3431115000e03e8002800f0d142984003801a006c0038003068a219400982090022034c62d870712ea2a5460e4027801a00fc60e4011804e006c003834510ca00340018011002617bc1048921107e0f6c60e833b05ea13fc02b80510192035c0328957020a08fc115898b0eba00a438287070e1626444ba86e7010a26745b0838505c2144a032c003004e006c00383450026307419d8051018a313a028c86500ae13fc0068a970dae1d1c082870312ae2cf420e8d30807f08cc2bf82f50bde082454b8af30e7e1d143e889850bca19744994027800e006c1a28865000e0d0c174401b800e00442d540138686228a008c0030026009c00d80110d960a7c432401b804e0dfc009800d041e012c02880030c3a0b5c2f780930bae1cec0358b5d050e0a0c033806d013a06bc17b826904d6099c39f874517621b9c4c28367126600fc33d806500360bbc046823b03061c8c05386d480db279400340658c3a083c1bf8ae90e8a2614499867b0dce0d9c11785ef17da0b5c5e9873f05ea024c39d828700ce01ac5ae875b0bae006c17783a1075e076418185430a521472013c013001a083c003800300ee0044013809d01e618fc30e85ef0d960b5c4328b61091a1cb45c34027801a000c028801300ee004436580198bde0b5c30e836f0492083c0258865052a024c39f87450e762644373898503c20a1c1418627004e0d9c4c984d504ce006403687931255004e032800300260cf203ec6cb000501960088077000e0d0c424800306fe0034107833b1116192c032889b093e2262032c2f500c901be17b837f041e0c442eb80930e7e1d6c4c8806f0fd9017617e8513087901460038003001a014402e8c0b0676064202ec0510022003403b8cd718161f3c3a4805d031901de003807183be1aba028c00300260cf40068013000e004442486af03be0e2c06982d10139004e1a1800680230d14003c0030da2003a001c0030686001a005c033174e05d2003c003067601c40ec80770016000c0388011000e1abc0ef81fb0006002c025838b097200340ef809d052a1cfc4c88a390e8a26143a3870d044e083c06981d10206071c2a180bd00fa004c0d98a8b011e073c355802d0c2224dc68c8051152101f606982d080ef002c2d5800280e3000c00583e50d5d01be1a7835104ce01bc099850880a31a5408284f7015a022426984d700a610b4214867b0a2603442cf404986c60c340a6400b80160d0c001403784060bac1f6401b8c3a081404985d70eb61cec1a7806b04d6063a009c1c503a1002e00580030676006c46c800d1146004c1a284830246047c01b895680370034001800b0182177c19d80130706006c06980491116209402387470dd201c403f805080e30034001800b0026006c19d80491116011c3a289850e8e1c3439f880f11220e0c06085df02460d141ed852f0a7a00dc44d8991020a0f5404280d309ee01c404b4037849e00dc05b829080e3012c4c8879305ea021405683ad00a6144407184a3013d01461c18107013a06b41c380f701f603cc0ce860b02ba04c41b1404980360464001833b0036034c1c1800d04120c6439f8991007a1d144c280c10bbe012430c8c9912662e9451086e317860ffc33e867b01f614bc04e84930aaa234407f81350de9012600680030092006e0018383001a03042ef812306760d141ed884d10a6201c4248b0705ea314430c8aed00ee1cfc3a2852f0a7a0ffc4c889850e3a) (ReplayFast.packedGroup 6 0x1c1a28009001e0d0c00585e7001a107c1c1804b01a6046402b8ce909ee231c009809d0972265c558873f0e8e069c11387d10e061e841e4831f0146122c0c581930246150c00840138002034c1c18007001e01841c38067033a02ac1798ab0802300140078001000e0d1400483430bce002c00684f700ae034c1c180d9013a12e44cb8ab10e8e067438180150912028a006c00500962174488883111a2011c119873f0e8a26443738af905520bfc1ef86410046060c68485130985002e002804b1136222c424841f09ee011c082802e801300140038345001e10940b3824f0472139c25680bd0376043a003c33b068a001400480070d9600041a187090b560464429880710ba213424684f3005602741c580188013001c36580010686228c44d888b0b560dfc2e68074800f00143658001068a004464380070bd6002c432884d0b560bd4004400b800a1b2c00783450022001c0008c5b02321c14383870b0b5626444ba86e7107e23644a68af9055208cc3fe818309861902004c2330015001e0028001068a004464386cb06862124451880f1122222c44c81ab09fe16ac17a853500d20dfc3a38b29157a2ad43d0849d097610a42ab4001800a0d0c000800700e2080c006834506761c2400283810c42179c0258013040200cc46388d1109a107c27b80090e521cac39882270fa225d459f8703063e1e940c34013800a012c424889b1116107c08284f70b8e22640918289052212242a184d70f5a1ea43a486fd1302148c21a400d800e080c00d4007868a0cec002800d0d96001c03882ba801b0cec365800d00e22192006c0050d961234000800705ae003c2f3842509fe015c004872b0e621cb44ba87030fbe10fc1ff801301e618fc305866b028618443428687003e1a5c00640138002290404e4007868601c44514001800a0d0c2d583450676004c101801b0e120014000800f068a0cec17580130406006c07b84b9013a0d0c2f383db06e6001c00e8853100e213442e885b046613bc24d80310d8607bc1ee8997021614ac29c85850e7e10cc6c7401d800a0dcc025801d119e231c46884fd01b6126c5a781ef0e7e14e4118401d800a015c025803b0466251441884fd01b62d3c3a58ab10e7e1d1408089910dce263c27a40018026048c000401b801e022a009c00506760d142d583430bce012c1ed86cb0026219460e883f12421c2427f805705ea08cc6748011129a036c3f0874b040e07e408080fd0daa262c3ae801b09da0b3c32087290e5626444ba805d070a2d3a00dcb63135a008a00cc005001e06b4079801901b10046002800f084a140c5f084a5054e06d4014400f868a1b1401b833b000a003c00d86c50d8200d4038811907b6074c1a188991116203c44884fd00d20bd439f87470e8a26443ab870d005a279404e83b1087a018c106804d0049003e002801b0d8a1b0401a80710232004409186ab13ca0d0c00e809d11161dac34e83b1015e129c0078cf5113603c427b806d02d100d6009800904021cac4ba833b000a092446c8709152a036c136894c80371b1401b80050d8a0d0c00d80350b561b044a6815911460b3419d82ba80371b1401b80050d8a0bac1a1833b006a16ac322804b084a1b0460e894d0e12228c17a823309fa036c0b380570e9603e427384e50a860734131813b0776006c04e805f0072016c15140378d82120a01ac0050d8a048c1a1833b0b561094360870917c2129415382630053007c014400184060bac1488289008205d400080e701de077402180b0806720ec0024031800a179c17a841f004e08cc27786c30212042c34d837301c200c4394873f0786273c0fc805080630014070849b05ea012c3ab82270fa21f9c631831f0b0e01ac18b402f81521cfc1d0822719be052c26b402d834e2f5a015c005083e080417b85e7046632a401386550d86013c02a872903ee0142013c005075a191c60c400b84021dba003c88b1136001c4078899001602741b9817a803306543058362800b000c0138019006e00bc019834306761a6402985ab09d600d420e81c900b200f404a802b06fe321c29a83130e8e1e8425d83ff005a00140f389e5061d00ae038801980060cec0158027003200bc1a1803500621074166806f00e621944518b3d169629ca039c02f004e0d0c01886cb0599006600c833b000500660138003005600641a180528033000c0138343006a107400c86cb10ca04844514059804e216c09088988033000c362802f0d32009c18a8343006a137406c809d083a133c025806f0d9620fc49088d910ca016406d85f3167a00643be878713221bac4c7812880df009c49d406d8a8612ba008c0110d5501ae28d80ce80d30dfc549406783aa018201cc4ad00860a6a00fc4e5017e00e200dc01b003e2f32032c103052101860d6838701d1009e001833b000600bc019869901360d0c41486690b12009c0f6864e801f129c0f2828e8007000c007400984021812001c0090005016e10f800280a703d4001402b8056000a01fc455000500f63ce80028077051c00140378342000a01ac819000500ce225800280632084001402f8bba000a016c087000500a66a18002804f26fc001402191d2000a00fc62b000500763148002803717dc00140118c5e000a006c5b30007006c008801f00060084048894c8007000c363800f068a)) (q (ReplayFast.packedGroup 3 0x1c242d5837f0906034c2f3804b1136222c4f2841f09ee32b430085c7013a08dc116819d033e069c44c80b51246048c06086ab002e0194010803f01e1002e002800f06860d1400485e70002012c005800d083e00444298807109a00cc1198013013a005439f874512ea26443e886e700f20aa42e483c30212161c289898b1a1233aa00ac005083e0bd4013869b046600cc1c1804b008a273c3bc80dd019a07e45ef801507861ca439587570fa21fcc18f85cb0b9219640aa8316802b0014276851300a204cc03c832d0eb20d4a009c005000e000400781ad00c20e1c07980d900ce07043058103009202aa008c0050002) (ReplayFast.packedGroup 1 0x60cec0028007068a00041a180090016120c38485ab02320014000800f0686002400383450016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h36 h56 h58 h64 h90 h92 h100 h110 h122 h123 h124 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z875 26),(R u36 Z1723 36),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z319 71),Z3974,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1077,(R u101 (R u71 Z1988 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,(R u57 Z1253 57),Z2250,Z3408⟩,⟨(R u7 Z719 7),(R u26 Z1518 26),(R u57 Z2493 57),Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z911 u90 90),Z1791,(R u56 Z2768 56)⟩,⟨⟨Z360,Z3994,Z360,Z360⟩,Z1127,(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨⟨(R Z572 u28 28),Z4099,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1361,(R u101 Z2317 101),Z3477⟩,⟨Z761,Z1553,(R Z2566 u58 58),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u37 Z1873 37),(R u56 Z2807 56)⟩,⟨⟨(R u65 Z430 65),Z4016,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1174 71),Z2152,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z628,Z4130,Z628,Z628⟩,(R u124 (R u92 Z1430 92) 124),Z2353,Z3564⟩,⟨Z794,Z1583,Z2613,Z3763⟩⟩,⟨⟨⟨Z247,Z3954,Z247,Z247⟩,(R u92 Z1016 92),(R u37 Z1908 37),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨(R u26 Z460 26),Z4052,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u56 Z1201 56),(R Z2217 u123 123),Z3328⟩,⟨⟨Z678,Z4152,Z678,Z678⟩,(R Z1496 u125 125),Z2427,Z3608⟩,⟨Z833,(R u64 Z1616 64),(R u56 Z2648 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z879 26),(R u36 Z1728 36),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z328 71),Z3980,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1103,Z2011,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z509,Z4078,Z509,Z509⟩,(R u121 Z1277 121),(R u124 Z2259 124),Z3434⟩,⟨(R u71 Z733 71),Z1529,(R u121 Z2516 121),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R u36 Z1822 36),Z2784⟩,⟨⟨(R u71 Z367 71),Z4001,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),(R u121 Z2100 121),(R Z3183 u58 58)⟩,⟨⟨(R u92 Z584 92),Z4114,(R u92 Z584 92),(R u92 Z584 92)⟩,(R Z1365 u28 28),Z2333,Z3508⟩,⟨Z770,Z1558,Z2573,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,(R u101 Z1890 101),Z2832⟩,⟨⟨(R u26 Z443 26),Z4037,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1183,(R Z2167 u122 122),(R u64 Z3274 64)⟩,⟨⟨Z635,Z4134,Z635,Z635⟩,(R u92 (R Z1441 u90 90) 92),Z2394,Z3570⟩,⟨Z798,Z1590,Z2618,Z3778⟩⟩,⟨⟨⟨Z265,Z3960,Z265,Z265⟩,Z1028,(R u37 Z1914 37),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z477,Z4057,Z477,Z477⟩,Z1220,(R Z2222 u123 123),Z3337⟩,⟨⟨Z690,Z4160,Z690,Z690⟩,Z1500,Z2435,Z3614⟩,⟨(R u65 Z847 65),(R u92 Z1638 92),(R u56 Z2654 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z884 26),Z1756,Z2753⟩,⟨⟨Z334,Z3985,Z334,Z334⟩,Z1109,(R u56 (R u36 Z2030 36) 56),(R u57 Z3013 57)⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),(R u124 Z2268 124),Z3443⟩,⟨(R u71 Z742 71),Z1536,(R u121 Z2529 121),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,(R u36 Z1833 36),Z2797⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,(R u7 Z1145 7),Z2112,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,(R u92 Z1369 92),Z2340,Z3514⟩,⟨Z776,Z1566,Z2583,Z3746⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,(R Z992 u28 28),(R u101 Z1896 101),(R Z2853 u120 120)⟩,⟨⟨Z451,Z4042,Z451,Z451⟩,(R u56 Z1191 56),Z2191,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z652,Z4140,Z652,Z652⟩,Z1470,Z2408,Z3577⟩,⟨Z802,Z1595,Z2630,Z3784⟩⟩,⟨⟨⟨Z285,Z3965,Z285,Z285⟩,Z1050,(R u101 Z1935 101),(R u57 Z2921 57)⟩,⟨⟨(R Z487 u90 90),Z4063,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1234 u120 120),Z2227,Z3382⟩,⟨(R Z702 u110 110),(R u26 Z1506 26),(R (R Z2482 u110 110) u128 128),Z3619⟩,⟨(R u65 Z854 65),(R u37 (R u1 Z1672 1) 37),(R u36 Z2663 36),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3906,(R u1 Z36 1),(R u1 Z36 1)⟩,Z902,(R Z1761 u100 100),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z341 7),Z3990,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1123,Z2064,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z548,Z4091,Z548,Z548⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u37 Z2285 37),Z3456⟩,⟨(R u71 Z749 71),Z1546,Z2560,Z3707⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z940,(R u36 Z1841 36),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z418 65),Z4010,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),(R Z2141 u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,(R Z1393 u123 123),Z2346,Z3528⟩,⟨Z787,Z1579,(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨Z179,Z3950,Z179,Z179⟩,(R u92 Z998 92),(R u101 (R Z1904 u69 69) 101),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,(R u56 Z1197 56),Z2196,Z3322⟩,⟨⟨Z668,Z4146,Z668,Z668⟩,Z1479,Z2415,Z3591⟩,⟨Z809,Z1604,(R Z2644 u123 123),Z3792⟩⟩,⟨⟨⟨Z292,Z3970,Z292,Z292⟩,Z1058,(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z493,Z4068,Z493,Z493⟩,(R u57 (R u26 Z1244 26) 57),(R u36 Z2234 36),Z3388⟩,⟨(R u7 Z710 7),(R u26 Z1512 26),(R Z2486 u128 128),Z3644⟩,⟨(R u26 Z866 26),(R u101 (R u65 Z1698 65) 101),(R u124 Z2682 124),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,(R u36 Z1724 36),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z320 71),Z3975,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1098,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z500,Z4073,Z500,Z500⟩,(R u57 Z1254 57),(R u124 Z2252 124),Z3410⟩,⟨(R u7 Z722 7),(R u26 Z1519 26),(R u57 Z2497 57),Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z912 u90 90),(R Z1813 u100 100),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z362 71),Z3997,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1128,(R u57 Z2080 57),Z3158⟩,⟨⟨Z573,Z4100,Z573,Z573⟩,(R Z1362 u28 28),(R u101 Z2320 101),Z3500⟩,⟨Z764,Z1554,(R Z2567 u58 58),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R u37 Z1875 37),(R u56 Z2810 56)⟩,⟨⟨(R u65 Z431 65),Z4034,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1175 71),Z2158,(R u64 Z3268 64)⟩,⟨⟨Z629,Z4131,Z629,Z629⟩,(R u124 (R u92 Z1438 92) 124),Z2382,Z3566⟩,⟨Z795,Z1586,Z2614,Z3764⟩⟩,⟨⟨⟨Z261,Z3955,Z261,Z261⟩,Z1019,(R u37 Z1910 37),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨Z467,Z4054,Z467,Z467⟩,(R u56 Z1202 56),(R Z2219 u123 123),Z3333⟩,⟨⟨Z679,Z4153,Z679,Z679⟩,(R Z1497 u125 125),Z2430,Z3609⟩,⟨(R u65 Z840 65),(R Z1627 u28 28),(R u36 Z2650 36),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z880,Z1731,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z331 71),Z3982,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1105,(R u56 (R u36 Z2023 36) 56),(R u57 Z3010 57)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R u121 Z1279 121),(R u124 Z2261 124),Z3436⟩,⟨(R u71 Z736 71),Z1530,(R u121 Z2519 121),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,(R u36 Z1827 36),Z2786⟩,⟨⟨(R u71 Z368 71),Z4002,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u92 Z586 92),Z4115,(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1366 u28 28),Z2335,Z3509⟩,⟨Z771,Z1559,Z2577,Z3722⟩⟩,⟨⟨⟨Z155,Z3941,Z155,Z155⟩,Z971,(R u101 Z1891 101),Z2843⟩,⟨⟨Z444,Z4039,Z444,Z444⟩,Z1184,(R (R Z2168 u110 110) u122 122),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z637,Z4135,Z637,Z637⟩,Z1447,Z2395,Z3572⟩,⟨Z799,Z1591,Z2619,Z3780⟩⟩,⟨⟨⟨Z267,Z3961,Z267,Z267⟩,Z1032,Z1931,(R u56 Z2882 56)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,Z1222,Z2223,Z3339⟩,⟨⟨Z699,Z4161,Z699,Z699⟩,(R u26 Z1501 26),Z2439,Z3615⟩,⟨(R u65 Z849 65),(R u92 Z1644 92),(R u36 Z2657 36),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1757,(R u56 Z2754 56)⟩,⟨⟨(R u7 Z335 7),Z3986,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1115,Z2052,(R u57 Z3014 57)⟩,⟨⟨Z544,Z4088,Z544,Z544⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z2271 u100 100),Z3445⟩,⟨(R u71 Z745 71),Z1540,(R u121 Z2532 121),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R u36 Z1834 36),Z2798⟩,⟨⟨Z387,Z4007,Z387,Z387⟩,(R u7 Z1146 7),Z2117,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z602,Z4119,Z602,Z602⟩,(R u92 Z1370 92),Z2341,Z3515⟩,⟨Z777,Z1571,(R Z2588 u122 122),Z3752⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3946,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z994 u28 28),(R u101 Z1898 101),(R Z2855 u120 120)⟩,⟨⟨(R u26 Z452 26),Z4043,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1193,Z2193,Z3318⟩,⟨⟨Z654,Z4141,Z654,Z654⟩,Z1471,Z2409,Z3578⟩,⟨Z803,Z1597,Z2633,Z3786⟩⟩,⟨⟨⟨Z287,Z3966,Z287,Z287⟩,Z1051,(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨(R Z489 u90 90),Z4064,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1235,(R u36 Z2228 36),Z3384⟩,⟨(R Z703 u110 110),(R u26 Z1507 26),(R Z2483 u110 110),Z3620⟩,⟨Z859,(R u37 (R u1 Z1677 1) 37),(R u56 (R u36 Z2666 36) 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R Z1762 u100 100),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z342 7),Z3991,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1124,(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨(R Z569 u28 28),Z4092,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1341,(R u37 Z2291 37),Z3458⟩,⟨(R u71 Z751 71),(R Z1547 u90 90),(R Z2562 u58 58),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z943,(R u36 Z1842 36),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z421 65),Z4011,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1169 71),(R Z2143 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z615,Z4123,Z615,Z615⟩,(R u124 (R u92 Z1427 92) 124),Z2348,Z3530⟩,⟨Z788,Z1580,(R Z2593 u122 122),Z3757⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3951,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u92 Z1005 92),Z1905,(R u56 Z2862 56)⟩,⟨⟨(R u26 Z456 26),Z4049,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u56 Z1198 56),Z2198,Z3324⟩,⟨⟨Z673,Z4147,Z673,Z673⟩,Z1485,Z2418,Z3593⟩,⟨Z811,Z1606,(R Z2645 u123 123),Z3820⟩⟩,⟨⟨⟨Z293,Z3971,Z293,Z293⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z494,Z4069,Z494,Z494⟩,(R u57 (R u26 Z1245 26) 57),Z2236,Z3390⟩,⟨(R u7 Z713 7),(R u26 Z1513 26),(R (R Z2487 u110 110) u128 128),Z3651⟩,⟨Z868,(R u101 (R u65 Z1703 65) 101),(R u124 Z2688 124),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,Z877,(R u36 Z1726 36),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z321 71),Z3978,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1100,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R u121 Z1274 121),(R u124 Z2255 124),Z3432⟩,⟨(R u7 Z723 7),Z1524,(R u57 Z2499 57),Z3658⟩⟩,⟨⟨⟨Z61,Z3914,Z61,Z61⟩,(R Z914 u90 90),(R Z1814 u100 100),Z2771⟩,⟨⟨(R u71 Z364 71),Z3998,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1129,(R u121 Z2093 121),Z3168⟩,⟨⟨(R u92 Z575 92),Z4101,(R u92 Z575 92),(R u92 Z575 92)⟩,(R Z1363 u28 28),(R (R Z2325 u110 110) u125 125),Z3501⟩,⟨Z765,Z1555,Z2568,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,(R u37 (R Z1888 u5 5) 37),(R u56 Z2811 56)⟩,⟨⟨Z440,Z4035,Z440,Z440⟩,Z1177,(R (R Z2164 u110 110) u122 122),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z631,Z4132,Z631,Z631⟩,(R u124 (R u92 Z1439 92) 124),Z2383,Z3568⟩,⟨Z796,Z1588,Z2615,Z3775⟩⟩,⟨⟨⟨Z263,Z3958,Z263,Z263⟩,Z1023,(R u37 Z1912 37),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z470,Z4055,Z470,Z470⟩,Z1209,(R Z2220 u123 123),Z3334⟩,⟨⟨Z680,Z4156,Z680,Z680⟩,(R Z1498 u125 125),Z2432,Z3610⟩,⟨(R u65 Z843 65),(R u92 Z1633 92),Z2651,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z881 26),Z1737,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z332 71),Z3983,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1106,(R u56 (R u36 Z2028 36) 56),(R u57 Z3011 57)⟩,⟨⟨Z526,Z4085,Z526,Z526⟩,(R u121 Z1280 121),Z2262,Z3437⟩,⟨(R u71 Z739 71),Z1534,(R u121 Z2523 121),Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3921,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,(R u36 Z1828 36),Z2788⟩,⟨⟨(R u71 Z369 71),Z4003,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),(R u121 Z2106 121),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u92 Z588 92),Z4116,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1367,Z2336,Z3510⟩,⟨Z772,Z1564,Z2579,Z3724⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3943,(R u36 Z156 36),(R u36 Z156 36)⟩,Z973,(R u101 Z1892 101),Z2847⟩,⟨⟨(R u26 Z446 26),Z4040,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u56 Z1186 56),(R (R Z2169 u110 110) u122 122),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R Z647 u69 69),Z4138,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1468,Z2401,Z3574⟩,⟨Z800,Z1592,Z2620,Z3782⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3963,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R u57 Z2919 57)⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,(R Z1230 u120 120),Z2224,Z3372⟩,⟨⟨(R Z700 u110 110),Z4167,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1503,(R u64 Z2451 64),Z3616⟩,⟨(R u65 Z851 65),(R Z1656 u128 128),(R u56 (R u36 Z2659 36) 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1758,(R u56 Z2755 56)⟩,⟨⟨(R u7 Z338 7),Z3988,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1120,(R (R Z2058 u100 100) u120 120),(R u57 Z3015 57)⟩,⟨⟨Z545,Z4089,Z545,Z545⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2276,Z3446⟩,⟨(R u71 Z746 71),Z1541,Z2537,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u36 Z1839 36),Z2799⟩,⟨⟨Z410,Z4008,Z410,Z410⟩,(R u71 Z1163 71),(R Z2138 u58 58),Z3211⟩,⟨⟨Z605,Z4120,Z605,Z605⟩,(R u92 Z1372 92),Z2342,Z3519⟩,⟨Z780,Z1572,(R Z2589 u122 122),Z3753⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3947,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z995 u28 28),(R u101 Z1899 101),(R Z2856 u120 120)⟩,⟨⟨Z453,Z4044,Z453,Z453⟩,Z1194,Z2194,Z3319⟩,⟨⟨Z659,Z4142,Z659,Z659⟩,Z1472,Z2411,Z3579⟩,⟨Z804,Z1598,(R Z2641 u123 123),Z3789⟩⟩,⟨⟨⟨Z290,Z3967,Z290,Z290⟩,Z1054,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨(R Z490 u90 90),Z4065,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),Z2230,Z3385⟩,⟨(R Z704 u110 110),Z1508,(R (R Z2484 u110 110) u128 128),Z3635⟩,⟨Z864,(R u37 (R u1 Z1678 1) 37),(R u124 Z2675 124),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1765,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z343 7),Z3992,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨(R Z570 u28 28),Z4093,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1358,Z2299,Z3469⟩,⟨Z758,(R Z1549 u90 90),(R Z2563 u58 58),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z944,(R u36 Z1843 36),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4012,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),Z2145,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4128,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1428 92),Z2349,Z3531⟩,⟨Z790,Z1581,Z2594,Z3759⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3952,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u92 Z1011 92),(R u37 Z1906 37),(R u56 Z2863 56)⟩,⟨⟨(R u26 Z457 26),Z4050,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1199,Z2201,Z3325⟩,⟨⟨Z675,Z4148,Z675,Z675⟩,Z1487,Z2420,Z3601⟩,⟨(R u1 Z814 1),(R u64 Z1610 64),(R Z2646 u123 123),Z3823⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3972,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u57 Z1248 57),(R u36 Z2238 36),Z3394⟩,⟨(R u7 Z714 7),Z1514,Z2488,Z3652⟩,⟨(R u26 Z869 26),(R u101 (R u65 Z1704 65) 101),(R (R Z2696 u100 100) u120 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z878 26),(R u36 Z1727 36),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z3979,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1102,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z506,Z4077,Z506,Z506⟩,(R u121 Z1276 121),Z2256,Z3433⟩,⟨(R u7 Z725 7),Z1528,(R u57 Z2503 57),Z3660⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3917,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z916 u90 90),(R u36 Z1820 36),Z2772⟩,⟨⟨(R u71 Z366 71),Z4000,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u64 Z3174 64)⟩,⟨⟨(R u92 Z578 92),Z4102,(R u92 Z578 92),(R u92 Z578 92)⟩,(R Z1364 u28 28),Z2330,Z3505⟩,⟨Z769,Z1556,Z2570,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z968,(R u101 Z1889 101),(R u56 Z2813 56)⟩,⟨⟨Z441,Z4036,Z441,Z441⟩,Z1182,(R (R Z2166 u110 110) u122 122),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z632,Z4133,Z632,Z632⟩,(R u124 (R u92 Z1440 92) 124),Z2389,Z3569⟩,⟨Z797,Z1589,Z2616,Z3776⟩⟩,⟨⟨⟨Z264,Z3959,Z264,Z264⟩,Z1025,(R u37 Z1913 37),(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨Z473,Z4056,Z473,Z473⟩,Z1210,(R Z2221 u123 123),Z3335⟩,⟨⟨Z683,Z4157,Z683,Z683⟩,(R Z1499 u125 125),Z2434,Z3613⟩,⟨(R u65 Z845 65),(R u92 Z1637 92),(R u56 (R u36 Z2653 36) 56),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z882 26),Z1755,(R Z2748 u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3984,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1107,(R u36 Z2029 36),(R u57 Z3012 57)⟩,⟨⟨Z540,Z4086,Z540,Z540⟩,(R Z1282 u90 90),(R u124 Z2265 124),Z3439⟩,⟨(R u71 Z740 71),Z1535,(R u121 Z2525 121),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,(R u36 Z1831 36),Z2796⟩,⟨⟨(R u71 Z370 71),Z4004,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),(R u121 Z2109 121),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z594,Z4117,Z594,Z594⟩,(R u92 Z1368 92),Z2339,Z3512⟩,⟨Z775,Z1565,Z2580,Z3733⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3944,(R u36 Z157 36),(R u36 Z157 36)⟩,Z977,(R u101 Z1895 101),Z2850⟩,⟨⟨(R u26 Z450 26),Z4041,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u56 Z1189 56),Z2170,(R u64 Z3280 64)⟩,⟨⟨(R Z651 u69 69),Z4139,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1469,Z2406,Z3575⟩,⟨Z801,Z1594,Z2626,Z3783⟩⟩,⟨⟨⟨Z284,Z3964,Z284,Z284⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u57 Z2920 57)⟩,⟨⟨Z484,Z4060,Z484,Z484⟩,(R Z1233 u120 120),(R u36 Z2225 36),Z3375⟩,⟨(R Z701 u110 110),(R u26 Z1505 26),Z2457,Z3618⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1666 1) 37),(R u56 Z2660 56),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,Z897,(R Z1760 u100 100),Z2760⟩,⟨⟨(R u7 Z339 7),Z3989,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1121,(R (R Z2060 u100 100) u120 120),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z546,Z4090,Z546,Z546⟩,(R (R u26 Z1313 26) u58 58),(R u37 Z2278 37),Z3454⟩,⟨(R u71 Z748 71),Z1542,Z2541,Z3679⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z935,(R u36 Z1840 36),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z415 65),Z4009,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R Z2140 u58 58),Z3237⟩,⟨⟨Z606,Z4121,Z606,Z606⟩,(R u92 Z1373 92),Z2343,Z3524⟩,⟨Z782,Z1577,(R Z2591 u122 122),Z3754⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3949,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z996 u28 28),(R u101 Z1901 101),(R Z2857 u120 120)⟩,⟨⟨(R u26 Z454 26),Z4045,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u56 Z1195 56),Z2195,Z3321⟩,⟨⟨Z663,Z4145,Z663,Z663⟩,Z1474,Z2414,Z3589⟩,⟨Z806,Z1600,(R Z2642 u123 123),Z3791⟩⟩,⟨⟨⟨Z291,Z3969,Z291,Z291⟩,Z1056,(R Z1957 u110 110),(R u57 Z2924 57)⟩,⟨⟨(R Z492 u90 90),Z4066,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),(R u36 Z2232 36),Z3386⟩,⟨(R u7 Z707 7),(R u26 Z1511 26),(R (R Z2485 u110 110) u128 128),Z3641⟩,⟨Z865,(R u101 (R u65 Z1692 65) 101),Z2677,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3909,(R u1 Z40 1),(R u1 Z40 1)⟩,Z909,(R u36 Z1773 36),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z344 7),Z3993,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨⟨(R Z571 u28 28),Z4094,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1360,(R u101 Z2313 101),Z3471⟩,⟨Z759,(R Z1552 u90 90),(R Z2565 u58 58),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z947,(R u36 Z1844 36),Z2806⟩,⟨⟨(R u65 Z427 65),Z4015,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1172 71),Z2147,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4129,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u124 (R u92 Z1429 92) 124),Z2351,Z3563⟩,⟨Z791,Z1582,Z2606,Z3762⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3953,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u92 Z1014 92),(R u37 Z1907 37),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R u26 Z459 26),Z4051,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u56 Z1200 56),Z2207,Z3327⟩,⟨⟨Z677,Z4151,Z677,Z677⟩,(R Z1495 u125 125),Z2424,Z3603⟩,⟨(R u1 Z823 1),(R u64 Z1615 64),Z2647,Z3828⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3973,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,(R u57 Z1251 57),(R u36 Z2241 36),Z3401⟩,⟨(R u7 Z716 7),(R u26 Z1517 26),(R u57 Z2490 57),Z3653⟩,⟨(R u26 Z873 26),Z1712,(R u37 Z2716 37),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
