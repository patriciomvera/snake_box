import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1278038) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 15906513101) (lf 139104396091565)) (node (node (lf 385041) (lf 12885606464) (lf 385041) (lf 385041)) (lf 35737416572945) (lf 4353854988144777674774) (lf 2056439)) (node (lf 47832447049751) (lf 106115288703129) (lf 69825364451415) (lf 140203773386943)) (node (lf 35736342700049) (lf 55531042086981) (lf 4353927054535982596166) (lf 3162443))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 128105521160359) (lf 1712209) (lf 140203907735783)) (node (node (lf 5436219409) (lf 13422477384) (lf 5436219409) (lf 5436219409)) (lf 132504104607913) (lf 53332287234073) (lf 16443416757)) (node (lf 88520954929301) (lf 16980025517) (lf 123710025212065) (lf 141303419248833)) (node (lf 123708011454617) (lf 1468220762757857351) (lf 57731273498665) (lf 3309933))) (node (node (node (lf 1237127) (lf 16107536496) (lf 1237127) (lf 1237127)) (lf 128654538801323) (lf 8855378520966094717072) (lf 508967238281003056)) (node (node (lf 10403111059) (lf 14227783764) (lf 10403111059) (lf 10403111059)) (lf 12416622757) (lf 14967070931) (lf 8523849851)) (node (lf 87421711769747) (lf 4228309023) (lf 6778806307) (lf 3244303)) (node (lf 95119098552483) (lf 128107668971721) (lf 128108608659625) (lf 13422878792))) (node (node (node (lf 92919001391241) (lf 17047126142) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 119311307530437) (lf 1007735)) (node (node (lf 117108525703317) (lf 131956697071716) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 139103053766869) (lf 68727664902236)) (node (lf 6375612447) (lf 35738289045536) (lf 486445941139210276) (lf 3309861)) (node (lf 8412526040113757855906) (lf 1925325) (lf 16846282987) (lf 10201194520)))) (node (node (node (node (lf 1106053) (lf 16107405424) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 1216014783430770704) (lf 138551351017536) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11216124826914795094032) (lf 5973401685) (lf 2056419)) (node (lf 100615985504407) (lf 864792845361676440) (lf 105785658223678075989245982) (lf 9445881521099197104318)) (node (lf 10625756950164884619280) (lf 117111747322053) (lf 131407143526599) (lf 3293515))) (node (node (node (lf 4630814725) (lf 1474732) (lf 4630814725) (lf 4630814725)) (lf 128104447385737) (lf 101553310987325458780586000) (lf 131407411994799)) (node (node (lf 10805715081) (lf 138551887888456) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 123709622493337) (lf 974935)) (node (lf 119307817394327) (lf 138550546104476) (lf 141302345474209) (lf 3162371)) (node (lf 2617548835) (lf 1035941177349128326) (lf 7047274537) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 12886376512) (lf 22541666164741) (lf 22541666164741)) (lf 15906250925) (lf 6107603027) (lf 132507192107185)) (node (node (lf 46730922074131) (lf 138552693194836) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 9224371956933029675162) (lf 8523833451)) (node (lf 119857371898002) (lf 140200686117047) (lf 15772459235) (lf 3227925)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 132506789388489) (lf 1106006))) (node (node (node (lf 6198790635083801870468) (lf 13893025846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 119311307415701) (lf 1007715)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651925158) (lf 139103322218701) (lf 16980599021)) (node (lf 6375858207) (lf 141300197744817) (lf 134706081112293) (lf 3326247)) (node (lf 1368103) (lf 1925315) (lf 68727060930667) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 12080971816) (lf 1204359) (lf 1204359)) (lf 468400752277372936) (lf 663631) (lf 62129856897071)) (node (node (lf 1433759) (lf 14228676692) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 5973401673) (lf 1859763)) (node (lf 1253401) (lf 67073565081626) (lf 1008928926708908190) (lf 141304359002337)) (node (lf 106113677910169) (lf 125907571875973) (lf 8781695141208057757862) (lf 3342673))) (node (node (node (lf 10000375941) (lf 13423181896) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 15033172047) (lf 14027071633) (lf 14027071633)) (lf 417827) (lf 119311240331416) (lf 8523800631)) (node (lf 119309428072601) (lf 4362592287) (lf 8302034753247350751392) (lf 3252619)) (node (lf 12013838499) (lf 3837319124235667931144) (lf 7047258185) (lf 10201653272))) (node (node (node (lf 40134926016521) (lf 1695924) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 14295916691) (lf 141303419347177)) (node (node (lf 86321931657363) (lf 15435874390) (lf 86321931657363) (lf 86321931657363)) (lf 531458844581576742) (lf 68725987057749) (lf 1007707)) (node (lf 10537312397) (lf 140200551833759) (lf 15772442787) (lf 3326231)) (node (lf 125905692598437) (lf 647245) (lf 1080992019110461640) (lf 17046757502))) (node (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 9003002018649834406036) (lf 811059)) (node (lf 7822230220957683957892) (lf 9076653868811560468630) (lf 121510330736797) (lf 2089087)) (node (lf 10671579287) (lf 1630403) (lf 9003074085041039229124) (lf 3350935)) (node (lf 10846928735012546469922) (lf 5436448837) (lf 68726792429645) (lf 1474716)))) (node (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 1712335) (lf 110621361578709332567638062)) (node (node (lf 3288473609) (lf 16913031292) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 6510288981) (lf 16980549845)) (node (lf 396334361072549908) (lf 12953428125) (lf 436900847076180048) (lf 141304358772929)) (node (lf 123705863938201) (lf 8412634141899923931268) (lf 1908841) (lf 3211615))) (node (node (node (lf 13221666949) (lf 1409110) (lf 13221666949) (lf 13221666949)) (lf 96218878664867) (lf 132505178546321) (lf 1974385)) (node (node (lf 1543675923) (lf 16107823216) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 6241869907) (lf 17114783975)) (node (lf 7969822190145161576584) (lf 69823350956087) (lf 9445746396616225063072) (lf 3227913)) (node (lf 1351717) (lf 110514274869385) (lf 62129453998121) (lf 1474695))) (node (node (node (lf 92918464454789) (lf 15302295652) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 414379549934633028) (lf 8892402629997261095088)) (node (node (lf 117108525670547) (lf 125359358771296) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091751) (lf 12839492374438441861196) (lf 17114816747)) (node (lf 1302559) (lf 35738289045536) (lf 59930162274341) (lf 3326235)) (node (lf 99517413499013) (lf 1486246157188972620) (lf 7315742763) (lf 100065759117336))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 52232641372183) (lf 2056437)) (node (lf 30238650343447) (lf 106115288719529) (lf 1826911) (lf 572024230804963390)) (node (lf 14966841503) (lf 55530505183301) (lf 9003074083391570215076) (lf 3211591)) (node (lf 127004935774371) (lf 7315497029) (lf 130307900350637) (lf 13423050824))))) (node (node (node (node (node (lf 286725) (lf 15033663584) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 14832738501) (lf 132507057627309)) (node (node (lf 647185) (lf 123158187999296) (lf 647185) (lf 647185)) (lf 62126769446953) (lf 1777753) (lf 2023651)) (node (lf 10256777031044749778962) (lf 101716973658265) (lf 69825364418591) (lf 9445881521099734106334)) (node (lf 53328528744465) (lf 55531042021381) (lf 4353927054535982596134) (lf 3195211))) (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 128104447402121) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 9731940489) (lf 125357748158536) (lf 9731940489) (lf 9731940489)) (lf 132503030800529) (lf 6510288921) (lf 1135041811574325428)) (node (lf 84122774184073) (lf 16980025501) (lf 141302345490649) (lf 1157564759124345056)) (node (lf 7084274890716363292816) (lf 1468229558850879559) (lf 7584161895) (lf 3211631))) (node (node (node (lf 1368199) (lf 16912842876) (lf 1368199) (lf 1368199)) (lf 128654404575394) (lf 8855446076609906966672) (lf 508967238012370992)) (node (node (lf 14161207443) (lf 125358553464916) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 16846151899) (lf 8389615723)) (node (lf 120407060603027) (lf 8523341879) (lf 7181492323) (lf 3260687)) (node (lf 99517145063587) (lf 128107668906121) (lf 132506789404873) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 121510330785989) (lf 974947)) (node (node (lf 99516071190661) (lf 138553766936676) (lf 99516071190661) (lf 99516071190661)) (lf 135802505322647) (lf 121510733455517) (lf 8389607532)) (node (lf 2080595991) (lf 4362469408) (lf 130307766132963) (lf 3211559)) (node (lf 8412490009117514285188) (lf 1794255) (lf 16040943787) (lf 10201251864)))) (node (node (node (node (lf 1204357) (lf 16912711804) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 14832738445) (lf 1957999)) (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 11216124835161333678096) (lf 48934106603545) (lf 2056403)) (node (lf 100615985488019) (lf 67074370453546) (lf 140202833862875) (lf 9445881518900173848766)) (node (lf 10625756967207516225552) (lf 125907840344261) (lf 135805726941383) (lf 3342667))) (node (node (node (lf 10000343173) (lf 12215222326) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 140203773485231)) (node (node (lf 11879456905) (lf 139651399532616) (lf 11879456905) (lf 11879456905)) (lf 450611) (lf 119311307448473) (lf 974903)) (node (lf 119307280507017) (lf 1564735) (lf 141302345441489) (lf 3187075)) (node (lf 2886000675) (lf 1646665) (lf 57731273269289) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 1597620) (lf 40134925950981) (lf 40134925950981)) (lf 11611185293) (lf 5704933395) (lf 141303419363561)) (node (node (lf 46730922074117) (lf 139652204838996) (lf 46730922074117) (lf 46730922074117)) (lf 30239992635415) (lf 1810525) (lf 8523833435)) (node (lf 10805813403) (lf 140200686117039) (lf 15369789603) (lf 3277077)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 132506789388457) (lf 15301927012))) (node (node (node (lf 7379382255801213173892) (lf 12214517814) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 121510330671253) (lf 1007699)) (node (node (lf 117108525670533) (lf 138554572243056) (lf 117108525670533) (lf 117108525670533)) (lf 9076653869361651925142) (lf 123709890863261) (lf 17249050861)) (node (lf 10805829783) (lf 17248559281) (lf 130307766132933) (lf 3195179)) (node (lf 56628003282983) (lf 1925339) (lf 68726792478821) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 468400752277356552) (lf 647239) (lf 69826438324327)) (node (node (lf 927837191354318982) (lf 1597526) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 48934106505241) (lf 1728691)) (node (lf 18143619768341) (lf 12953493677) (lf 1144036915530023070) (lf 141304359002305)) (node (lf 123705863954585) (lf 125908377247941) (lf 9076843046387410583718) (lf 3178845))) (node (node (node (lf 11074117765) (lf 1409103) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 123709085556881) (lf 9372026984762365821102)) (node (node (lf 14027202705) (lf 15301640271) (lf 14027202705) (lf 14027202705)) (lf 417811) (lf 123159866572952) (lf 7986798679)) (node (lf 6789122479188201341064) (lf 8523358271) (lf 9445746397716005191840) (lf 3260675)) (node (lf 15235063971) (lf 3837319128084159971336) (lf 7047258153) (lf 1278087))) (node (node (node (lf 40134926082057) (lf 14228553812) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 981901281160872082) (lf 141303419314385)) (node (node (lf 99516071190675) (lf 16107044950) (lf 99516071190675) (lf 99516071190675)) (lf 531458844581576726) (lf 68725987057741) (lf 17114833147)) (node (lf 14832345237) (lf 1144019871287591070) (lf 8634112179769926238370) (lf 3195163)) (node (lf 99517145063557) (lf 876621) (lf 1080992019110232232) (lf 10470227992))) (node (node (node (lf 95117487743109) (lf 131953610063926) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 9002984002601856041108) (lf 679987)) (node (lf 1237015) (lf 106115288719541) (lf 139103053717661) (lf 69826438225983)) (node (lf 12819095707) (lf 1728707) (lf 9003074085041039229092) (lf 3178821)) (node (lf 10847144912193109418018) (lf 6241787981) (lf 13429734148749317144652) (lf 12215091254)))) (node (node (node (node (lf 873787397950718084) (lf 11274936360) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 1695943) (lf 110621361574202983892762670)) (node (node (lf 5435957257) (lf 17047249022) (lf 5435957257) (lf 5435957257)) (lf 132503030833321) (lf 5973385289) (lf 16980549813)) (node (lf 396330512580509704) (lf 16980123821) (lf 436900847076180000) (lf 141304224686305)) (node (lf 123705863938193) (lf 8412670172895966150788) (lf 62129454243941) (lf 3277151))) (node (node (node (lf 13221798021) (lf 15033794656) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 132506252353681) (lf 62129856946257)) (node (node (lf 3422724115) (lf 16912449615) (lf 3422724115) (lf 3422724115)) (lf 12282388643) (lf 6241869851) (lf 17114783927)) (node (lf 7969822190145161560200) (lf 69823350956079) (lf 1859683) (lf 3326217)) (node (lf 55528088969251) (lf 119311039013061) (lf 7047028777) (lf 12214919222))) (node (node (node (lf 92919001325701) (lf 15436513382) (lf 92919001325701) (lf 92919001325701)) (lf 3154468903) (lf 414379549934632980) (lf 9445818464107209818288)) (node (node (lf 117110136283283) (lf 126458870415456) (lf 117110136283283) (lf 117110136283283)) (lf 105015642841255) (lf 123709890978005) (lf 17114816731)) (node (lf 2214846491) (lf 4362584112) (lf 486445941139456068) (lf 3178785)) (node (lf 125906229502117) (lf 1695949) (lf 7449960547) (lf 105563317338136))) (node (node (node (lf 918820095555379332) (lf 12885549120) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416622121) (lf 4353854988144777773126) (lf 2007267)) (node (lf 47830836387863) (lf 106115288719513) (lf 53332690034775) (lf 572024230268092478)) (node (lf 1318945) (lf 55531042054213) (lf 9003074085041038983332) (lf 3227975)) (node (lf 100617059377319) (lf 7315628109) (lf 139104396091621) (lf 1278031))))) (node (node (node (node (node (lf 286739) (lf 15302099044) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 15906480325) (lf 139104127590573)) (node (node (lf 647199) (lf 125357211287616) (lf 647199) (lf 647199)) (lf 62125695639569) (lf 53332287348821) (lf 2023635)) (node (lf 10256777044239291965458) (lf 106115288604825) (lf 105784551419033653416149022) (lf 9445881521099734106302)) (node (lf 53330676293657) (lf 11953868503918762827780) (lf 4353900032388126785574) (lf 3244363))) (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 97318121808009) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 132504104607889) (lf 5973286937) (lf 1040503)) (node (lf 119307280507029) (lf 16979959965) (lf 123709890961617) (lf 1157564759124213952)) (node (lf 8265006124671624741008) (lf 1468229559387799623) (lf 62129454243913) (lf 3285391))) (node (node (node (lf 1630343) (lf 17047060606) (lf 1630343) (lf 1630343)) (lf 128654538793122) (lf 1728595) (lf 508966138500743216)) (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148056213) (lf 14698569883) (lf 8389615707)) (node (lf 120407194820755) (lf 106115691372719) (lf 6913024035) (lf 3293455)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 132506789404841) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 117112149942421) (lf 974931)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (lf 135801968320663) (lf 123709890928845) (lf 8389607516)) (node (lf 4228112407) (lf 12953575601) (lf 130307497681093) (lf 3227943)) (node (lf 8412526040113556504708) (lf 1925327) (lf 9224444023324234498218) (lf 125354526933016)))) (node (node (node (node (lf 1335429) (lf 17046929534) (lf 1335429) (lf 1335429)) (lf 468400752277372964) (lf 15906480269) (lf 62129856929895)) (node (node (lf 1433745) (lf 13423370312) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 53332287348809) (lf 2056371)) (node (lf 711652314142883974) (lf 67074370453530) (lf 123710025195679) (lf 9408965512754617893054)) (node (lf 88521357631641) (lf 125908377215173) (lf 9076870068535266394310) (lf 3178833))) (node (node (node (lf 11074084997) (lf 12886310976) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 101553901350691461298487312) (lf 140203773452463)) (node (node (lf 14026940553) (lf 14227767375) (lf 14026940553) (lf 14026940553)) (lf 3691405347) (lf 123709622395033) (lf 8523800679)) (node (lf 88520954912905) (lf 4362592311) (lf 123709622460577) (lf 3195139)) (node (lf 11208532131) (lf 44535120453641) (lf 7584161893) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 13423247432) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 6107619411) (lf 132507192074449)) (node (node (lf 1243006692703223812) (lf 15033172054) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 34638307581975) (lf 68725987057755) (lf 1040507)) (node (lf 10537361549) (lf 140200686117023) (lf 15772475619) (lf 3211543)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 128108474212521) (lf 16107233392))) (node (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 9003002018649834406084) (lf 1007667)) (node (node (lf 117110136348821) (lf 139654083887216) (lf 117110136348821) (lf 117110136348821)) (lf 9076626847213796245654) (lf 139103322218653) (lf 17249050845)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 130307766132901) (lf 3260715)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 68727060930661) (lf 11275567144)))) (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 778319) (lf 69826438291503)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 5973401625) (lf 9224480056518695862450)) (node (lf 13745439023113) (lf 12953493661) (lf 1843297) (lf 141304358904033)) (node (lf 88521223381137) (lf 125908377182341) (lf 9076870068535266164902) (lf 3277149))) (node (node (node (lf 13221601413) (lf 1695916) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 132506252353737) (lf 9372026984762097385646)) (node (node (lf 7674638256168252833928) (lf 15435874383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 1794139) (lf 7986798647)) (node (lf 7969822190145161576596) (lf 35738356211759) (lf 9445746397716005126304) (lf 3285391)) (node (lf 11476983971) (lf 3837319128084159954952) (lf 7584161865) (lf 11275395112))) (node (node (node (lf 9740205143287027277828) (lf 1474646) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3288719399) (lf 1744981) (lf 9445818464107210014928)) (node (node (lf 117108257235091) (lf 16912449622) (lf 117108257235091) (lf 117108257235091)) (lf 531454995955236886) (lf 68725718556749) (lf 16980599019)) (node (lf 14832345229) (lf 1581121) (lf 1876069) (lf 3244315)) (node (lf 125906229469349) (lf 745551) (lf 7449976939) (lf 11543969816))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 9003002017000365523092) (lf 549504032302579762)) (node (lf 30238247673875) (lf 101717107974313) (lf 9298167940976811278492) (lf 572024230805094494)) (node (lf 12819095703) (lf 1859779) (lf 8707908163813707907236) (lf 3195205)) (node (lf 96218610196643) (lf 7315529805) (lf 132507057873125) (lf 12886179904)))) (node (node (node (node (lf 1089541) (lf 13892911144) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 1827023) (lf 132507192090855)) (node (node (lf 3288604689) (lf 13422420040) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 5973385241) (lf 16443547861)) (node (lf 396334361072549896) (lf 16980123805) (lf 436900846807679008) (lf 141304224686273)) (node (lf 106113677861009) (lf 1630279) (lf 7047274597) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 15302230116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129204361715875) (lf 8855446076609906966728) (lf 62129856946225)) (node (node (lf 5570207763) (lf 16913129596) (lf 5570207763) (lf 5570207763)) (lf 12282388627) (lf 6376087579) (lf 16577781943)) (node (lf 1269787) (lf 69823350956063) (lf 6913040483) (lf 3162383)) (node (lf 55528088969221) (lf 128107668906181) (lf 132506789404901) (lf 12886007872))) (node (node (node (lf 110511187370117) (lf 16107602032) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 396363501956268052) (lf 9445818464106941382832)) (node (node (lf 86321931657349) (lf 138553498501216) (lf 86321931657349) (lf 86321931657349)) (lf 105015642841239) (lf 139103322218715) (lf 2072701)) (node (lf 2214846487) (lf 4362584096) (lf 486445941139456036) (lf 3178789)) (node (lf 125905692565637) (lf 1679555) (lf 16040960235) (lf 13087473688))) (node (node (node (lf 918828892453732493) (lf 13893107776) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695688745) (lf 4353854988144777773078) (lf 2007251)) (node (lf 47832447000599) (lf 101717107875993) (lf 69825498701911) (lf 572022031244836926)) (node (lf 35736342749209) (lf 46734143692805) (lf 1892455) (lf 3260743)) (node (lf 127005338443943) (lf 14027432133) (lf 132507057823949) (lf 1695900))))) (node (node (node (node (node (lf 141839281831940) (lf 15436316774) (lf 141839281831940) (lf 141839281831940)) (lf 8486322024707295297670) (lf 13758931085) (lf 130307497500845)) (node (node (lf 647215) (lf 131954281152576) (lf 647215) (lf 647215)) (lf 62126769446929) (lf 48934106603593) (lf 2023603)) (node (lf 100615582834835) (lf 864792845495992488) (lf 105785658228184424664121374) (lf 9445881521099733975230)) (node (lf 53330676293649) (lf 11953940561512800755716) (lf 4353927054535982366758) (lf 3260747))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (lf 128104984289445) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 11879456909) (lf 131954818023496) (lf 11879456909) (lf 11879456909)) (lf 7084346957107568115856) (lf 123709622493385) (lf 974951)) (node (lf 88520954929289) (lf 138551351410844) (lf 141302345474257) (lf 1157563658807279808)) (node (lf 1335331) (lf 927851487757353094) (lf 7047274569) (lf 3309935))) (node (node (node (lf 1122313) (lf 12215287862) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 5839167571) (lf 132507192107241)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 9002839869819446395028) (lf 16846119067) (lf 1024123)) (node (lf 119857371906203) (lf 106115691372703) (lf 15504023779) (lf 3326223)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 128108608430249) (lf 14228185172))) (node (node (node (lf 110512261243017) (lf 12214460470) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 121510599237829) (lf 974899)) (node (node (lf 117110136316053) (lf 131956831289446) (lf 117110136316053) (lf 117110136316053)) (lf 7010591510958326464662) (lf 123709890928797) (lf 8389492828)) (node (lf 6375596055) (lf 17248559295) (lf 125909316706469) (lf 3309863)) (node (lf 8412526040113757855876) (lf 1794243) (lf 1941613) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 11544100904) (lf 1597573) (lf 1597573)) (lf 468396903785332744) (lf 8707854109071898083468) (lf 69826572574823)) (node (node (lf 1302663) (lf 1597519) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 6510288983) (lf 1859795)) (node (lf 819742003734659206) (lf 67074370387994) (lf 140202833862815) (lf 141304359002353)) (node (lf 123705863954589) (lf 117111478853765) (lf 9076870068535266394278) (lf 3211601))) (node (node (node (lf 13221568645) (lf 1597612) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 123709085556937) (lf 9372026984762366017742)) (node (node (lf 11879587985) (lf 704591) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 123159866671304) (lf 8523800663)) (node (lf 119307280490633) (lf 4362592303) (lf 9445746397716005191888) (lf 3227907)) (node (lf 11476967587) (lf 3837319128084159971396) (lf 62129454227529) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 1474639) (lf 40133852274697) (lf 40133852274697)) (lf 8707655931444491223180) (lf 14698586323) (lf 132507192074417)) (node (node (lf 1243039678052057092) (lf 15301640278) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 279253416822489110) (lf 68725718605909) (lf 1007723)) (node (lf 14832378013) (lf 140200551833775) (lf 15504007331) (lf 3277079)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 132506789159081) (lf 16912539772))) (node (node (node (lf 7379454317793767399558) (lf 125356540198966) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16040452267) (lf 8117540287063797563540) (lf 811091)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 9076653869361651826838) (lf 139103053717709) (lf 9445872513900345131228)) (node (lf 14966595743) (lf 1614019) (lf 128108474179749) (lf 3178801)) (node (lf 56628540203047) (lf 1679437) (lf 68727060930637) (lf 1409180)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 16107724912) (lf 2214731785) (lf 2214731785)) (lf 106114751766697) (lf 53332287332425) (lf 16980549861)) (node (lf 48929945346057) (lf 16980123829) (lf 53332690051105) (lf 141304358904001)) (node (lf 106113677893785) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 3342685))) (node (node (node (lf 11074183301) (lf 14228488276) (lf 11074183301) (lf 11074183301)) (lf 1342130966160039970) (lf 123709085524113) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 16107044943) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 6376104027) (lf 7986667575)) (node (lf 7969822186296669536392) (lf 35738356211743) (lf 9445746397715736690848) (lf 3350935)) (node (lf 8338730055520019054755) (lf 119310502125765) (lf 7584161833) (lf 1409159))) (node (node (node (lf 84122371432581) (lf 15033860192) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 46734814781461) (lf 9445818464107210014896)) (node (node (lf 99516339626131) (lf 17046683734) (lf 99516339626131) (lf 99516339626131)) (lf 531458844581478422) (lf 12839366271999406669900) (lf 16980599003)) (node (lf 8117288054694580748428) (lf 35738356162593) (lf 59930162520101) (lf 3277083)) (node (lf 125905424130181) (lf 876623) (lf 7315742819) (lf 12080840728))) (node (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715651750) (lf 9003002018649834291348) (lf 2023669)) (node (lf 47830433718291) (lf 101717107974297) (lf 9298154428528259072156) (lf 572024230805094462)) (node (lf 14966579351) (lf 1613893) (lf 9003056068993060733092) (lf 3227973)) (node (lf 100616656707747) (lf 6241755205) (lf 132507057873069) (lf 1597596)))) (node (node (node (node (lf 1409359877) (lf 11274993704) (lf 1409359877) (lf 1409359877)) (lf 101716168335497) (lf 1958095) (lf 140203907735787)) (node (node (lf 5436088337) (lf 116561655005256) (lf 5436088337) (lf 5436088337)) (lf 106114751733905) (lf 6510288969) (lf 16443547829)) (node (lf 396334361072533512) (lf 12148121757) (lf 436899747296051232) (lf 141304224555201)) (node (lf 123705863905425) (lf 56630687899719) (lf 57731273498697) (lf 3342687))) (node (node (node (lf 1122439) (lf 15436447846) (lf 1122439) (lf 1122439)) (lf 95669055742114) (lf 8265082710607389065360) (lf 508967238281003088)) (node (node (lf 1812127763) (lf 17046683727) (lf 1812127763) (lf 1812127763)) (lf 101716973740181) (lf 14967087323) (lf 2056315)) (node (lf 1270064574955216914) (lf 4228309039) (lf 7181475939) (lf 3211535)) (node (lf 1315106069256880132) (lf 119310502109321) (lf 128108608659657) (lf 1597575))) (node (node (node (lf 110512261111941) (lf 16912908412) (lf 110512261111941) (lf 110512261111941)) (lf 7449468967) (lf 414379549934518292) (lf 9445818463007429755056)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 100617327796375) (lf 123709890977949) (lf 68727732019293)) (node (lf 4228128799) (lf 35738289045536) (lf 468429893160960036) (lf 3195173)) (node (lf 125906229436549) (lf 1794253) (lf 15906726059) (lf 109961363914776))) (node (node (node (lf 918828892453707908) (lf 116561118134336) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446959) (lf 4353827965996922093590) (lf 2007219)) (node (lf 47832446984211) (lf 106115288703145) (lf 53332690001951) (lf 140204578824415)) (node (lf 53330676293663) (lf 55530236715013) (lf 61029808136231) (lf 3342663)) (node (lf 127005875314855) (lf 14832771277) (lf 132507057823917) (lf 14228357204))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc0364069807e01a2035c03f00d501be01f806e88331064220443f883210fa21ec419088509ae20c843c821b0104086410f8082043a103c26b040d18c620f863088a70dcc229439986de0e62317c41f0c5d18ce20f86328c6b107c31a490786ea241a2a9c3750aa5144e20e85128a23107428843a986e20ea21d3c371074d18de20f8636825b00fc0964a4d86921c5c1b64a4b8c1e292629e8582948f27743724a45888e03f423e47438e860222521c44b0ce9290634186770af11cb63968006947f01641154a3d8c1e1bda51dc1ed041d28e627c870c946f13443704267815e099a51ac4d10dc928ce2a581b6853b0a7414780928f0704fc188475589a22572397c13f000e1cbc3aa461787b2185c3c187af0f4500c6030870b0276102c018807e94631a343834a2f8082010c3e886bb05e128b62f0870703f61a341744a2b8d1e1a2c2f24a298c3e1c12513c5ff0ae9115e22b8458944b1c5c31086569447022439e87ad0eb528862ff81d10ae9287e31387048ebf1ebc3af47438f4a1d0a50bc6a90d5621aa507ca0f142d0e6e1b7839a943b170c310865c9437111c24484589433132c4ae44578cde115c2af496d85d60ba4084896c942f197432f84090bba0fb250ac03701e1284e079847c924b182c4924a11868e0d1404949a186ee0f12452c6210d7216f42a3858f13e6010c1b8841b1341209645285bb0b4e2092507c36f06e20f12452c8a51031251e14f89468bc31aec3848707083e1a342f082e903fe18c2506c34f06a2024a385c06101691c2638586810e11282e20f84190cb92826372857b8cd611622bac57b0cf615d2503c44708fd19162128644940b17242b84a038d821b92500c54713e527fe1518065046513ee22684fb08f527f636086f88e531eb439480068eef1eac3bb49fb8bda27d24fcc067046527de079847e8e731eac39c49f589a21b9a4f9c6b90c4216324a5c2f9129504b6054802b025a01aa03dc40b00f527c6259846e8f171e2c1ec49ef8d0a11b210fc2eb043e0bc24f6c4e7094e11ba4f5c427076505b617682eb04e205b24f4c2e705d6085c33b82c693cf203418f884488ef1a84163869308e511be237867d08ed2796223848713c70dec22e49e18a86151448149df89a2116a4eec66b08b5276e07c80f5120927660f482ec93870dec4e149d7884a0ed24eac3770bce15e24e9c1f71251274607e86b705a5273e1cf85848e7f1cfc04449cd83da0aac19686ab05a1272e0ff82e89393111c22d49c7880e15e24e2c5bd0ae51e163c283d8938714f42ad49b1818226c222fc49706f6117a4dfc053023d26ee4df86d3137527062e08572937f1b4c40649bd863621124ddc3251089049e093822a9373173c32f49b783ee0ba24dac3930af11e1e3ca873587b21cd43c349b384d606d412249b182e20522488c6b5122126be2e0822c935b11941cb41e78cd21b8a0f0c1e1001a079a4d5c19d053e0c141b649a98bda1b8a4d3c1d7046126961c9846c9347151c1c685bf0aed268631086b9074e16321a6c6210d72197414a834d0a1e1c2a4cfc61d0a9a16324cec1090125266e1498092933317d42a48570932f039423942a580ba0e3c1e54295854a0a5404949958872024a3c0c0af04d2024a395c72b0f020f624c9c53d0ab926461d485c7074d263e36086e28bb717542ed855a931b111c23e46fd8762026c1d746fb8dfa198437d427384e609a4119498b8d620d0c1694989871a15c24c3c54b0ae526163c183d893070aac196830c93030754163497f90160c843f7497d8d760baa4bdc325105925e627e86f892ef1a3c2384975863e1f524b9c42f0a7125c61a5834d012525be11981ad046925b60fd809292d70a6c0e8823492d3071411849678a8e15c24b2c6bb06a20baa4b1c1ff046125863f583210fa9257e36986ee8efb1e943be495d8d8e1b924adc69d071a15da4acc1f705760bb24abc1f7045525561a486bb0e09254e29e859d0abd254600d836f06e20f2a4a5c1fb12960d144a7c68705dd25360fb82bb05cd099e133816d82da024a4a5c34505cd252614881fb0465251e1488092928b113c2384943871a15e249ac69d0d1e152c49a84729283122449fc44708b91d4e3d78752927b24f414b829b110d24f641682a1108124ee25580d5026d1dae3d7876a9273073441e48919122006a49bc68f08d924d606a801a9267114406248fb911a1f0447d476d8eae1e943b6493190b2172442e492f9032228c2e588a6925b0d0c37c492b81120f6439f87af0f0524a617482ed02ea0432493c68f08c215da492c4f90de9248e0f6858292431254450491f8bce1b8a48ec0d508a211c2452c5a91149193e13c864f0c9208340dc857292371ad42c1867105a924661898830922f179c26586e68e8f1dfc39bc0890e6e1d1a48ac83106321fe2103c1b5040d244e14d8830922307b4168490f8bfe076c2b948f78d6a23da486c2a300c208ca485c18506b9242621d8534920f06cc2a94905800e022439687af0e7d1cc6003872f8e621cba481c00707b21cbc3d58784920310ec151865c91ff1b1c371428981120a2439e87ad0edd23f60cd818f012523ee0e181d3003523e62e281ff04650fa61f4801a91ef07b42c1867105a123d60f786110b0523ce247849f114123c61c6846c91cf239c46f85a311c1239e2d6859d11cd) (ReplayFast.packedGroup 6 0xac44174361958e0d82521c2b314852b9e0df820e95cb076c2bc415b82b60c3230bc2590c2d2b8e29f855a953f0aac07c8a9e954319bc2c24361955a1b1c1b086e4916b187c36c87028f2b105c209853b0a8e2a8445a47578baa2b321b0caad15c60d8456245418f0a1504398436189aa133c26883610d8e2b4c53987730eae0c7c3fd811b823624aa3abc4d5099e134436388331572046e39987430bae17642f58757023603240658731027e0ac4188411b893a046c39987430eae1e0c22e867505620acc398813f00921e541878357023d1e0e339844b0f050d861b08ac495c723fc55642cd859a0842570c27b06760d6a3b5c76b0e7d2b7e35e854f0406163a56ec3150fa52b6e2688a0292eb25d43e94ad990520c643f847a186c221222f9c5f307b21e8256bc31f10592b5604e811e959f112422c4a818d8e29cc37186e509a20fec2678a810ee62b3c4958ad385022b460c08362959f105c45888b7159a1c5445f4a818d8e175456686650e8e1c544f3474790120c7c420466590060c7c41d411b893a2a0433386650d521aac353830b08ba0cc439e811b0e8e1e34029842d07652b3635283330ded2b2e02983b09593129444f47878f0e135a4bec34912f92b1e18a83130fdd2b16416831f0fe92b0e02983b2958313542f786e0957f104420a8518957b104420b863e95771ffc18f883686c30a0c363836106c6060453986e30dca17bc2f484cf14fe24aa55cc83312552ade459892a956b0ccc1ae476f850e0d8a145c76f05152ace0c087329563152c2bc4aaf8cd61b3c36887930f152ab65418aa895571a7c4714aa990be2a9e405831f10852a9610981a904212a8e0f9821080f301e42074aa18d4e160254fc34105a50bce35d82b505e60d2417548bd917a006400780170fa12a7618d883695370ddc2bc4a998d2e17ec3774a97886214d245cc8b90032003c00b801a952b1aa44c64a93886a14d2548c0f305d52a3e0c28362951b0a0c4164a81809a2a02545c7d5064a1f4a544c333150f0a0c1ad44d98f261362010c20d00420842542c053041d2a0e53e8a709503060408f4a7f8822105c3214361866205f41b04a7d86421dde19187ee82c7058c18643878eee0e1a53cc18514f129ee1b983750d2929e620884150a391e56024802904251e4e22d83f708b9136639a879509b11416536873d0e861e4c3cd8505088e250422d83f709b129de0c28a7585060d8a3b9c17d06620d7208dc73d0e861dcc3a7838700020124082811a94e709ec197835a8e1f29cc445870f110d29ce389871d11d929c63f88a6f864a20a2536c449096e116a535c15f02c21be20c5ca23031529a620b84150de9299622e83830e59207640e8a6494cf0ccc37c4a65801e006400b879c94c70ccc52c4a618c1e1ab437a4a058716281243ec1e901e60bc23dec87d0f792646007899094bf10ac395878c94bb1b3419989789417214450548698bba18c23e3c8690032003c00b87c694b71b344bc4a598d9a28f252bc2690c6129561bd855e94a70e741d749798d5e25e251ec6ad147929463ba83a2949f14f42c24a4583661a520c1c04d0306047a507c0530b72084a4d1c00f1345282e00c8017001e1f123dec019002e003c3de44bd897a04fa3b6c13f0eda08da4d1c01700321e221b0c28306c1264600c80170f591d1e2098747074926162bb8573080a0e5a4bbc6b105a125ae46c85b31041248633c868b08e123c621d87150a71226e13f85e91255226621d87150cbd225e36089fd06ba0d6c3728161096e141404e88958e6e1e7a449c67b12ed224644889210fbd224624884a50fc5223e34e888d8a921a5243bc69d11e1218e204840508e9212e02c80b4905f150433a48178d3a15e23fbc6790d1611ca2cac67f0d2611d22c8c5910d0616523eec36f08e91f3635b89a280371f3400d47d18f9e212a3d8c7b10fb91f1e3dd882e8f7b1ef440b47c58f721fda3dbc7c711211ebe3e487ae8f5b1ecc3d647ab8f961eaa3d2c7d10f491e763da879c8f131edc3c4477b8f821dea3e1c03913211efe20d896a87db1f141f647718f861dc21b8c04506e1081e02182068753106c1d443a788360e9a1d2c41307490e8e20983a28743104c1d043ed8f7e0fb200cc01907d9003e00783ec802f005c1f6401b912e006a425c89900351f763ee801a905f218c00d481790ee006a3fbc84b00351ebe449801a8f5b1fdc00d47ab912a006a3d2c89b00351e7640b801a8f1320bc00d477b911a006a3b8c88f00350f9e1f3801a86e30dc400d437386e6006a1eec3dd00350dbe1b7801a86eb0dd400d47698ee21da23acc7710eb11d463b887508e771dc439d43d98f3a0f62044c79d0111001e3d280068ecb1eac3b247498f561d223bac7ab0ef51d163d789848e5b1ebc39647418f5e1dd239ec7ad0e790f663c483d881131d14044473d8e7a0222399c7410111001e399800692db0bf44b649ff9416283a1a6c7190699185e20b8616935b12244e4493586ea24d24d1c48b148923d635a88f49327173c4ff499186de26b2152c4ab0549262e2ce899292d70dc44c849498556262a487c5cb12d51e0617c89488c33105c30c442b882210aa30dc4170c35142620a85088a0b10542824507882a141a214c411085110b6208842c88871a7c487441f883e1e02220c69d13450e5e1b7839680db)) (q (ReplayFast.packedGroup 6 0x2e2e34e87e70ae12e264c4838d09561f9a5c3c30500c204ca4cec013133928c635d8a3091370a1c44d4505882a141258ac71516292a063598a80968f1a845a3499d802a2672492c69d12492e163fd892a82db2d640b6494f8b82253a518c35114611076362841c947f0a6451f49c38b3e270a02fc5cd00bd2d362e68b4c86971c5c1a54b578d762d5a4e2c547138928162fe8a04952b122454a49a3958e2b62074c0ed01d11efe41a89a2808b01143df43a9808a0ea2136c6810d0609b413a85e494ab14f42cf8a54930b19dc34189849707038c5c0c1d3058d2dfe0b5810e96fb02a40364b7b815a01a25bcc38d08e52dde4268b2d10a92dd62d2839f15032a0423f4b738d0619dc2b94b7183fe1af44b54a3f839e28fa5b7c2bb057a1f125b6c0eb01b21f124b5c5c112d52dae1bb83ae92532d6449443a7808a0e9a5b4c99100d608c2596c5a50c1e2cb25b3c54f03f2163a527c59f149d273e2cf853d139d2d965948afe884f109c1da417585da05d41744b638d821bd24bdc97b0fe9114e229869496c3200418c883896bf11445ae8693058d2d760e181d306e52d6e239847108060e625acc04100860bb206bc2b901ae0b1a5abc1fb069e0ba25aac6b30cd216125a9c22d005a08ca02cc29900b22d460e78234936f0aec4db4aa18d1e11d20b8caa108fd017e02f8391079103060608170969f1ab419d86150ded2d3602f8b4b83ae08d2215c78d08552d2630786af167d2d1e238846d01b60dba1a5c34b0c4a1c125a2c5ed0a7a166c2ae4b438d5a292a5a0c5dd0c6d2cfe29e859b0b052cf603382349677019411a44a1830a12820b8c17102192ce607084ab08dd2cde28586db0e0d2cd615d820305d92cce0368138966304d40158138965f0aec1b84991845a02ac118494f8a8e075c0e283710b251ff63fe899085cf253c1734b2d873e1abc27e85810cd21bd2250c0530942047a4e3c9df0cd628d2206c40d138d2cae4ee86e096531b0c2f586e28a8314fc2a042ef860a0a7c1488a1101260424177493b820e24ea441c6bd11052c9e2f6898e92c70bf44b14b2585fa042409c417782ee14420b5c13b02d604da591c25904aa160a1b0c5bd06c12c8630e854d0b1d2c7e1ce8acc932b287458e8994940316f45004af995f21b8a4c4c69d13112c7631086b90e0605e43824b1b8136025c28e4b19895a129c08d4b17954211ea58ac65b0e1210ec287809296270e7c23d4b118536195a587c7990a0d2c36339847e961717ac0dd890296130e7c5034b078192032c39642cd859a0472582c0e108dd2c0e34284729603133436286e495ff1b9437183fb099a1e1257ec35b06c6241419a818712552bee140818706c52be6334855a946305ac0b78a3095ef0cec19e892a95eb0ddc23a4af38bd22bca44dc27f113624ac579c6c30dc52bc60158037046100be017803b04612bbe0f4858695db16941cf83b29497166c5254a3194620baa575c4250a392ba651e86690b012b7e1cf858693b30aa44ec4acd888e11ea540c66f0b01283e2a6869493a70e3c4cb49c9873e16022dcc4250b72190a4cec2b705ea274a4cdc283141d2496163847705720adc492496b8a8e164a49fc69308e124961ca836e920b0cdc462c17f06b9229639687790741222e151899a91070bec50882e905d608144ce480385760af41b740f781f603dc48247e98d3a0e342bb87e78cf61a3c23947e583da08423d9c6af09fa1bd23cfc1db144d110e2a584428f070c3405f85d986160c342ec813f0eb21e2a20ec4cf0dc9106e245893e869b122c4e443418686296a19fc2ab06862442153c341067e1cca08dc11b155a106c42987d70d8e16dc2d485bb0b66166442e875510b20a9c3d986a90fd21664466879f0e2e10d4549841d11a21f241a642a78b6616a42db85bb10ba1d5442c849d0d8e0a9c37186e5109e21241fd84cf15a629cc3b987830be51ece37187b910a2213442d88570bce10d439086550a6a0d3430584f90dea21823cfc8a510491e0e39b873f0baa17643bf879f0ea62b343c183a30a0e11ec42a42a78fd21aa42cc8ae9119a0a9c2ff88d10c42195421a88a08eaf19f42b8441b823616dc2d485b30b321f9c08d85b70b5216cc2cc87e5155a1b1c08d85b70b5216ec2cc875508360c5440188090f661ff43fc88070e4210d4549834d0dc613e43f4880d0bce1bd4305865488372ab408d85990b5216dc3aa86c70e8e1d5c20d888b0dc61b941fd84cf1105222e3a3841b15011fa635286a911ad106e18f84430a8e201a153c5990d52285c46688d10a8e188415389f315be17f42fa841b11422a4c2858017001e0dc23abc5b30b7616a42db87470eaa1b1c4428aeb0dc61b9440285e707f6133c18f896b0ead1f9e46188c7118a151c22188368fcb1f943f387e90a8e110c3ea48838bce1b1c2dd859915da1d5c43c888b110610d454986a5124a19523abc6c715a629cc3b98ab90eae2112576c5e70b5216ec2d9859912d620ec41f82a78d72151c310858f0caa195c21d8265054d2a06540882c95d72a044424ae98e2a23324b5c5991146237c4b584350c4219521b0c5470885046e1b0811b0fad1e8618c87fe82372ab41b08ad910a61b1c3d086e50dc6213c42484d1099e13545698a730ee6046a1b0c36112e9056e198815b06b90d861b08aba81d303a406b87b6905f) (q (ReplayFast.packedGroup 6 0x21724fbc6070bf2282a4ecc39f13ee2762627c17d189d288e0b08a22956705f45594aa3954a2a8a0aec15d14452da631e835a8283014c108410b821605040624b3b8b9e222c59d809295e32bc45b44c5b90560c7c3f94c5980c204ea4ecc53d149e276433a431181a20c4262bc807063e20fa62ac1c30fa1121e223848716251bce5d685a7073e1bcc2c34c3383aa30ca4e5c6bd13951e763ce81cd0386074c3c4479d901e07640e3879c98a71a7c46c4c51813a09641444c4f83021cfa4c3c1cb130d313601a8396958b1bc41aa8ac4989717fc32f46e18bd61b824eec5f10dc1136626c89dc9893074c0e1801a988f05d4445822a95230bd454849a193421162622c25d0b051e4630586588e771cec3c84c4383d2011c1174c418892112c09f45618a9215ca1fbc3f70ac12ec61c68441176211ca61fc35d013a09645358a2295d3183c57442b98572034c1634b5f8d422d7a618cc3110012c5e06f806302d6024a22bc4990b62115a050c0a10a3d1bee20b84150df5123624685ab073e2c5a530c60f14c129be1918a6e949307b45244c37837a30da61ec02100a915be0bf856e987700d41cc4c398cca215a2b0c3fb0ac1027e04f8a22986f0e0c2af4c35907a0dec4184c3383be072c3ce4baf96b600ec2394ac5958a279c562886096bb2954472457f8afe190a020c9e710c100fe15a82fd007e2ecc020403f80ce016c01f80e70d420b1c0e181d5175e2d6a020c0e70d4204dc1638b830082070c5ae836f08e529862c1866914c12ece0698107026d258e5d9847c929f07fc35e85c1129e258a1afc27906bd305e033838d0b9a0f2a5e2c5cf182d0e4603382fd0b9a25a41e683cb072225444018107027202c40b64bad8b4e0e7c5d64b2d965a1dea5d6cbad178930c64038809165a1fe260bc43907992b16562866510ae2b1660b8ac5182e2122617c7ed063e203a60cc38d0b920f125c4c5c91711305e60b8c1896f31a745bc4c2d838208ac146829901252dde5bb885c985707ec1154c298d9a1bda613c8010ed61ffa5e2c47b0cd619bc37c8bc50b09063602d80dd032a04cc0c6809298030e7c1d847dd86e61f720cac061032a04ca5edc18d1801010e0218bdb05cd309636686f898471b345334c2190020c7c41c4c1f86b60d741408a2298371dac41c4097812e288a60bcc17183530761cf87f8982f0c9460b4bf7807e2fda3b5c4fd152914fe51f87c4862303743e242378cea0c34188853f065e1dac11b4131825204c260dca5d10012cd659a8860983330645018333156a145c4fe4c1994ba235260bca5d10712cd652e88548f0703843c1445f8d7a2cd222bc37b08ae117a60ac0d101ba1f42609c0d101ba1eba3c1c0d101ba1eda098c131032a05b20b1c1630f052fe62a78bf897432e844304c1181ba1e22607c0390aed2fc636c86db0031265e34e8996965f17e440b496b85fa07fc5f8896b165e0bb2606c2fd03fe0b9a4cbc395132d302e0848964981307fc1774a1f8db2287a603c1ff05de08ca0eec39503ba205a602c19d0322024a601c0a702ad2c462e28b10980306540494bff801e005c00c87aa946b137c45e46618cc228d25fec88b11f118b63168bec97f71b6c5ea4bf98406164a5facb59141a25b24b4c1f712d1015e02b813a840b2d6450682e905d60814084809280c7018c5fa4bf780c6024a5fac19502752fce14185b897e3016c17e81ff05ce0bb45f28af104ce04ca5f7c05b166204dc13380370455185e2ea8616959312745644bed8b2e01142c74beb8b8a18842c84be98c4e15342cb4be78d4e1aa44684be58d2207fc2c98b53165d223e36c888e97c711c41db847497c30cac4854bdf87ee0eba5eec6d90c3e1c325edc1fb01252f665ea8576965f0af45974bd7801e005c00c87ae97ab0e541c983ed17a7005c00c836e97a30e4c303857493e7170c4f94bcf871e11ba5e6c62501252f2e47e85328087010402182e69793151c0e88576978f03cc5e2c1e9128f0cac17344638d1e118c2bc45098a3e12dc28443db87b6251a5cec3db17390bbe1ed82ee932b0f6c4ca4b1587b62c52441c3db1105222e1ed888a801f0f6c007401787b6005a00cc3db003128461ed8a1084cf0f6c1334a0d87b628324b8c3db12e125b61ed896c853b0f6c14e416d87b605b214ac3db0529024e1ed809291fb0f6c47e4bc38a8e17fc4c4455d8bda15725e0c46d007211c25dfc0ad016608ca5dec4c30d292eee1c6846e8a37146c1f9851c89c313cc27084ef0ff92ee604d86428edf061c3b74b918bde2e425dbc5ef0dcd2ed65838504976719ac5304bb18396077c5d7c45106e52eb6079848097570ad417b82c697530cb41ad4ba7820e0bb2428c6690b0520d60f5821087b70f6c428456f830e1cda1f2c47508e215bc01d83bd07310f8e268837b14110f6e1f183e507b61ff418f8834931706e44c54ba581720b524bbc2af01ea0b5216bc2ab12ed0b3e16b8667059d2e8e13c835a97431abc42a46638ce2198c168478f8e5a1e3c2144b9f90ba0a0c40849b58392181c4da4b9d8bf2181c00c4b9b8bda15824f5c05113d525de1a1897686971a341a54b99872a1652200c65d0802195a5cbc0890f4d28a636c8a28972b17d42b941058e861d3c0824b938be22e4626986e69447288c0c44b8f8c0e15e25c6c6030bee22f23abc68f0ead) (ReplayFast.packedGroup 6 0x1e4110875510ad0fbe20a840e844301e442783ef06560d5408887c7065e0cc43f8822115a22172110c6db0db2282c34687b90d761c545db885509f2143c37f8a9501e60bc417583090442222c20047c780f21f1c42e884f103a0d8c20e8af304b21d141978c4e903b01e442e8257066201e44278ad08f8f127403c87b907de1aec1958715179a2cdc3838705011610ec42a84f90c42187c5628a9510b6282c0b2839f109a1f1c1b1817b0fe213ac03b897316162c6440847c7812a09e412b80a5105217fc2e4889887df01e4196884684cb22bc49540a5909e141442c4079850e029403c86bf0d021a341958265065e0cc41f7845502221b9426587c7023605ec53a47c790362b421f7c2f505d603cc6108a95082a2b42132c0a5065e0cc4196886715a1029605287c70e8e01e4346832b019228bc36c86db0d7e19e4344832f0662068c132800f103a2fc400b836f0ee22b4c37185050bce2ffc57287be84cb068c38a868d019228bc35f86790d12115408883ef086209943f68ad3083a1b943718b850996179c59487ef100a247c50284b10a5d247e38a850f0dfe3132132c43103461c5434680c9145e1afc3408455022213ac5db84f90dfe099417880f3152a207c08d817b0dc6179c32d827906c509962758431063e203c08d88fd04ca107e48f865a83471c5434680c9145e1b6436d86bf08aa0d5408882f516ae1b9437184cb0bce2c540d18431086a1ff42588bca83471c543848a910a6a14bc51881a3083e12c42e78898962b143c37f888b16291f1e3e3832d10e51f1e03c86d90db61afc1958715065a1f1c3dd84310fe61b8c5db85e70a1e1bfc4158c4d853a196a5dbc43109d62a4638485350c4a23f2403c8fd09d6242203cc079050f03244f3407986562edc197833100f2029636386e509a2199203cc079050e06043a3841d15e60964052428786c601e4363841d0dca1b8c26a8747050e17a4052cb85063e2ae203cc6c70d760ad40648a2f093a11540888715179a1c1c3828b3709f2188430f8be70dca1b8c26585e7081e02941b1817b023623c4258807910021fb45488a9480f305ec21d82b5019228bc4038a9501e6044c175841b05ea0ddc40780791039201e0458bd7103e01dc585440f88262b3445740a58876025422a8c4d0336029440088070ffa1414243840f100a0e2c3fc4c4d812a18e408d8288979b1c5438387050a1e2f325dbc32d18b52b4612c841d15e6226c568892a9617222c5854ac58d522b32435c5070f321e6c3a284d50979208e38a87050d7621aa39ac2f51045141620e8b29125613542f886e6897b107437286e714121b0c1fc873484b313545db40c9989a1a9424e833306ba05f41ad809d15061b2456285150d9a1bdc37c82590a0a2acc62780c901961cc43a982b1097a0c32626c6a506660d740be835b013a2a0c36486c11406263c37b84cf09aa09642ea892a8df72ca441e46c994d21b0445d45058df61a9436485050df12c2e03280b48a832b3c2a0855f1616156a203c40718992b3e2678ace987f1a941998c7b0a2a1bec1ad86cd187e1bda63dc6a51589146e26a85f28857146c215851c80570e341e583c5015a01a4016802b0fd1185e4c78a0307f612dc30b416d833605b263cc73d0f1a10b263bc5fd0ae131d62ea8c738a861602480c90101252c3607e8b0c98e331c42384b0d961a27425a3cbc1168d31c62368bc101b20dba637c4b7089a11ea03cc4310c0601e25cac549172910163658399080a093a636c5cf111625ba5e7c0e5179d31ae1ca80e508dd225e2a385bd138a15c444b8c6980760dba633c44f17aa11bc0728373136a0062632c0e50035015e072805696b7019c02d8b5a98c703bc06d87b08bb30fec2ec4c6181c6077c1634c5f8b4e16744514c5583a63152628ca551151311e2f8855a98132a0c6044c3b85ea272a616c1d510793096007801914f5302631c81f38d4a07ca13fc6a5158a1454199827e97f31a5c34d885884ff0d6c13f86fb17f1301e0ff86bd0d122fb25fccc2514470d741ad809d14452fbe35e8bee92d71af44b545a18d6a16825f2c6bb17c926d634e89b48d931b0436449c78932271a5facb59188d1236359848c97df0be46034b1984122c6204fc411013d29863568a6095d31ab45744bb18d3a2ec25bac00917dd25ae2e0896a87c7125c1f14a498d662dd208dc20902350636004818c8b4316845244be9802630b25f2c2fd17e92f2635e8c08840b1af41024bc58d0e2f92085c2bd0215121e359848693a712ac4e94bc380ca2f124e7c6b3139d2ece17b8bb297070c0c5c149278d3a249a231c67d08c52e362e08bc8970f16f45e14b69833a2e1a4dac54b13690c4606f8310930f1a7c4c34a1f8d72287a552c6b917d1225e35e8bf88ec718045c646cb880e30ea281c061045510a62db821087eb190432183f5085107ce0f9885f154e07ce36588b703e6082419986c10dee2b1428a850306b6096444b45038d8227f437b835b06ba140c62846cb86661b0437b8b690dc51b2636486cb09b319ac26c41f383e6209c54488ea83e7317419e81f30222115453a8a0302f6132c08d41f383e60cf6617881083e71b0462f8ac5050616dc534835b0a2a0cf419d83390d822b04141836314062bcc267809704222a940f987450ec5317e5318c5c93bb13544ee4c5d8e8e)))) (q (q (ReplayFast.packedGroup 6 0x236c282862106b609ec41081ff17d9032e05281ab0d52111c128849d018619e433b867b00f21154088871501ea032c06b86210e061c1427c834f01f6046c3dc885f0fe213ac27688fd11e212c458f89f282371c5433b86790c421c0c28586a90d361f3c275843b0916044c1af851b0cb503ee33b86790e2a188438184f90d5219ec07d8acd13ca0e744f9884c81f719dc33c87150c421c0c27c86a90cf61a6c56689e5073a27cc45440d791d21a6c42d40cb8e2a029431c81ab0d52111c128849d018619e403c80c908aa04442ce853d0e8e0fbc1a780d70196046c34d87b90fe213ac27688fd012a116c27c80fb1319046e065825101861aa438a8447093a167429e8747069e0fbc07a86390cf219dc03c80c908aa04443e7880b09d6025408d848b01f7044c07d8b2306b1046e3e788fd0e2a22d422d8807146903ee29e859d0d52111c07d80f70e6e1cfc41787a90d9e1b443a286190702160c0d4895281af06ac3548715093a02941f780f50d5212742ce853d0f8e111c03c881d06b60acc591882f1486035c62740f58d521f1c223849d0192044440e817b02fa0fbc20e8b2902362a5456281130f26279435b8a510f0902963e380c3014a314c1be40a5893a06ac35480c3061e0fbc40e817d02f61f1c12886790cf6032422a81110e2a046c54a8ac502260e744d684cb014a03d450089f30f9612c447884ea81eb237c34f885a814b06ac35480c3061e207424e811101921f1c0bd817d07de1c5408d8a95022603d4052411b883a115427c850708b61e6c26584bc81eb094438a807901861274354835b04f20fbc40e817b0c7219e422a8111135a132c20d845b023613e438080f5090e2c8c2cc865d087610d43e084ea814b15f438a80c3061e12740d586a907de20740bd8639088e094433c86770cfe032422a8111145e1c1c5e684f908762a54079811305d626b4265841b0a721d1c25885a9014a1a7c39a41ab818622bc42a825b0d3e233c15681ab11a50ab606188af0d6e23443e388cd0f92094424e86790c721c5427583a5163a02344508995053a20e2128c0c304a21f1c03c8857119a22c4436869b0d3e03f446e88d9103a05f40c08505059e09541ad42518186094412d879f0d36213c15688468f3f22ec1568874861f2fe4555885e84b7215434d88d484a3285c3e3849d018619e403c80c9103a0c3c0be81810d3e0fbc1ad841d0f3e096c43787bb0a0a06ac35b825104f621cc43888130e2a188458e85c512011e7e03c835b04f2127406186790f92233c0d586b70a0a234c46883a504a21c544ca88a08e8f19e433b87070e0a13e430586770cfe11f443e85828e5f29c442f46ff80f2167440e817d06b6107437f85ed04b22af444d46ff916e1ada216c8e1116606aa1d2c7c700f20dec2d8841d141213541ae8b2903021e1439587750f1a0e9421683ae8d6f01e4353853d0b3a20740be818106b62c8c2824665887226e228dc763108513ae35d8a0d179913661a8851085671b3c36884d881870acc3f88a6f018511fe35b8b0c856729f4061c0c30566217a20fc06507910ace061837d01860d34159871500f2107c21a8ba31439107e03c835d109a1c5422a811102f612c41d38855140221641bd8a1b09962504299811309f22a52159c34d056610d438a80a58c7201e4427885b0d4e0d741ad817d030209e420d86c70dc6179c32f85990b922c8c05242b3869a1c5431c8079109e213442d849d0d4e169c1ae835b08362c8c07a80530566215220dc41d0cd214f42a186e50a361b8a187c30f06f90d3603c835d02fa0d321bec7c710ad0d3603c835b109e1bfc42e430f8a2a01e40648855142e0d741ad841d02fa060412d8846856705ec22386b3073e121c23f83b309f2044c210834d099614d20d1c1670a0d03d603c835d06b605f40c08288818703d40618aa681af2c1c53240c3856a01e422a8111093a030c3fd835d06b610740bd817d03021bfc40487ef0d8e1b94265811b0fda0a2417a81cd04a60b1c185830f018e19cc15982b108ba1cbc1bb837d07061fe440285cf0f3d030e03c811101860d740bd87b481870c7c24e86bb00f2044406186a906ba0d6c20e817d03021b1c1f78c2f05ea267406b81ab0512094c185830f05660ac439740d7803a032c3c4841b01ae0e0c61640c3863e030c3a388330355030e3e386c70cca1aec3b6871501860d442758a0d0e0210ec40f888b083d030e38a82b50d760b24088881f03460bd461d88230e0e0bac30f850f021a030c06b869503aa241a07acaa70f9a03d43f947cd863e03d441547b588aa286408d476d856a1db2275c2b50d7613ac3b6cb5905ea1ed2275c34f0d76283447e89090996137c27586bf0dc91d4e2a58a9a891713e423e42ad81fa122c03c8a9513a20b3c1ae835b055a09540be8181030a2ed4627445b952612c4299425b891603f458687cd059e104c2838255112906ae03c875281eb1b1c03c82ab0d560b4c1688a9f061a0c2c22d841d01ea096c0d583d70ed91d4e1ad87730dfd116e15586ab093a01e416982d1153e0d741ad80f5022609540c08c4f0e6e1d4c557830d027e310425d845a903b01e41ae47c780f2242a275c7030c3e08842758a968dff096420e889a8aa7182c51c440f8aa61a5203cca8300f108861f68017184901e603c885f154e01e6064807910c2) (ReplayFast.packedGroup 6 0x13441e1440f838a255a094cc050252252a206c4ab182d0ff6033830504690fbe21c808d0b9e19745a0866487db092c01981e486970be41508717149a1aec4d58c0506962f921f2c05b1695032e0fb80ca8793315c42d43c38bda2caa1dfc6cd1259030e227846501850ef617e82bb03ee140c5f240bf8d8e0cb415586ab05a60c340ad86e30dca02fc25d85d8877701e461f43a5973a2ac2061c69d0d1e11440618372812f0d6c106821302be097404b437f8bfe0ca21bec5ed0b5e156a025c5bb0d5207b41cf848d04a213ec2c384ff0ce215142a1866305aa098407f804a82971ae40a5435995ae21221a6c39f11010886110881686471224562430f897219d2185c54713810b662e28bc51395012e4f5892b0e7e108c396804b07650b3e5988b3282070b54168816502050b0633b89ee85670e3c1c48bd2855b1aa442a41e183c206b45f6428787da0064007801706de0dcc236425b8d5e258a11bc2850421088630385f90f7905062d5814083fb1b0c37041e3866606920dac241036d069636086a513fa1bdc1ad898f0c7a185a0bbc9750fad05b60af8096829b1b8c37283fb18ea17ca0a1c3c90842190a098c60d18e504665508816821b0ad417a898081ef181c2fc8016818307dc5f440bd8b96312a054c119023a007c06780bd017619d203bcb7f026d01be0fe862c802b03b435082b50d760d6403782c716b20c8c18f801508ea11bc222868b08a2113c24180630152096c0d68a0d05da24a40958b3901820e9c03b8221154a2f9c41f8843107a20e441886c713b102a607682b50d4201bc16386bb16b20d6400a847508a2018c2378b5f089e0c7c191831503c600b401980c1015227b41a640a981da0ad435d835900de1a8400a846f08ea113c1638b5908a2018c5af831f03c600b401980a9018304c41de81328153114435d84b301520a1c086816d02ad02a60c789650182055a031c1df046d005635d82b500de2d6407686a1058e0d6400a81cb0ace31a422882d8802b03b415a86a100de0b1c01d831f06461aec5ac8359062a03dc1c4801503c631a45ab80a916be042c23883e5012612ac1df84a70776018c0ff8215059e02d40a68933061e0b8400b8bdd0615018e17682330182300a00ac3890d760ad40378b5901da1a84163801504b606b40d28351141a0bb42308063021903de07682b50d4201bc163803b063e0c8c35d8b5906b20c54365839907be0ff416080a903c6096c1a788fd17b60d32037c32305ee0bd41ac86bb062a0ad407686a101ee0c7c037854b0396050c16c868b089e0dfc1d2837d11222094159837702ee15cc2f388ff055a23a20bbc68b0d7615ac2e9861f14561c3438281b50e2a05dc17842b3902e0acc2bb437d871a27b41be43a58d4203b415a86bb06b20b64227868b05ee0bd418a8bd50442205c2bb85fd056627b439387050e0e21a4048851086ff152c35d844104060e9c0db8aa50b2e09bc12042d988ea223c5fd8694856727c42e987150c8e1c120a1c0f700de072c2a5831f05ee0bd415a86a1069e0b640db82410bbe261c558859906ee0e341d38aa5112220fc41c87d5101e050c41842ad904e1fac46a88a90287014c600406f81ee0c7c037801100121e22037c3590d760ad407686a100de11d4238888f071a0e541b78bd50566050c187850b055901be17b82f506b21aec18a82b501da1a84347868b08a2113c53d839503be11bc1e189ed074a0dfc506807100dd0f0e1ca85770d7612cc1be83c30442103401e43a58d1e0e5435081df0aee0d64076846f089e1a2c17b82f50d7627b41bf806f00e21034275800f074a174a037c157007a066c03743a58c4e287c291870c86ff0a1c0a6808b00de00f211bc1cb06e503de18f83a50a2a0bdc17a831501da115441c87d5105a210c419883d101e1aa424a85b30d8e257437185eb0be21e1c539877315a6113425b84bb105e11f411b80f70ce206f42af837706fe27b441843bd9362055a1d2c2f705ea0c5418f834d905a203c1a683a50df6210a1d2c7d51076210c3b98ad309a613345398ab886fb1aec40b85f50bba1c9c38284d90e050d7e15a82f517010d6627984cb063e0d364ae8842834b2fc4522414f8882072c0ef8370811f023c085836e82971b6450740a981da0c5435d82b50d42082417a8b570eda0b1c191814b029e2f6c47e8b5f03a6070c23884750fba24cc08581a5096602bc05483bd071208cc17081ff059e0c2c1878bdd002d0c3e36d84c886171c9c2f042cf8a22130c1f5840e85831aec15a815713620c7c16082eb05da2d6450681ad03c6085410b80b485670f7c36d83990ace1a52156c2b5058e0bdc259428788a2113c0a442538d8e0c2c0ad835b04a60a2212dc1ad03620ba2128c6a9073e169c2c241ab882e2e5c30c41a9905620e4155832d13a106062fc856082fb1a34386411b8b9e07441c68a2681f72f5463b40f583fe2faa06bc6910a920882065c1c5045903263c286c515fd030e5ce8578814b222c14d80110012004c3c4407980f20324430828700f3030c0d58079014a032c397869b154d032e35487c7093a032437f881d02fa0fbc20e8b290196044c4358a948197111c3c989e50f0a1d143ba87990746141c56240a5861e0d3434f842c80f31f1c12880c30cee19ec03c80a50196215c458869b11ba207435b817d0302)) (q (ReplayFast.packedGroup 6 0x22dc4948935115e18dc42784170822253c43d87950c7e29fc2f382831066206c0ed88e90ae623642e684911139052e1bb814a829f151c0a7494f909e251e1898832926b22cc19288bb116e17b455e863783be16b445941df8b461664427814f0b6a22720a7c4a7029e0e34220863707960f140ea81df01ce2dea496c54709162622494c3251176105c208869d1166249e2f685ad0c7d0ade36488be8023105c2088010829711cc23680ef01b6139426d877111f20adc0a54925864a1bd645d8415082e1b0437a491f8b4e2366359841508262362468c4350cbd21b645785a709221acc20a88d110d91bd635286f492131054209832291e312ac47884a6920f12b40d085388de71ab437949018d5a2eb23eec6ad0fb90c36363830c8b571b1c4d4442d8d66225a182c5ab085903ee1ef80fa824f0c14093481d860a2072436c6b3162520fe2e7883e8d630c144364129833a04a21dfc6b1077d23f62e58a208e4712ac5e745158a2a1c8a392c5150e4912be28a84ae89eb145427a44b38a2a12ca393c5150e4d10fe28a843e887b145421e426b8a2a09aa288c5150a2114de29b8c388a6314c461c45358a6a30e2299c533187114be2978c388a7314e461c419f833e30e20c7c18f1871064e0c98c3889bf137c61c44dd89ba30e2294c5291871136e26d8c388343068461c44ad895a30e2293c527187114962928c388a5b14b461c4433886630e221dc43b187114ae2958c38886f10dc61c4435886a30e2290c5211871143e2878c388a1b143461c450b8a1630e2218c431187113962728c3889d313a461c442f885e30e238ac7151871139e2738c388333066461c419b833630e2276c4ed18711c863908c38895312a461c471b8e3630e2388c71118711c6638c8c388e3f1c7c61c44a7894e30e247cc019002e003c3b848f191621f82474c69d03a20c2a192c833064a1fea473c6cd14d1237e2658abe91bb11ec45748db892222ba44cc5bb1131236623d88d18cde222a466c4150826123c23d48b1894629e244dc29b106520fe150883e91331294561489789222c4a44ac5a9082e104414186429117104c20b8580910719dc58144f3873a13ca0aec35b06ba09ec0ae487d85320a3404941278e8e07ec093894a903b207423248758b9e2cf2439c9b3049d21c615e8ba690df0ad417a82c690db067462c486b856a0bdc4a58b690e8e1b844f4813290d3158403385f48c4f0bf407a862700ce0e9a2d2c5a5073e2d5216cc1ff05f20a844c986e105b11866130861890b70c140cb836c90af0ea4206483f860a27e23f4c69d071a1fa449384749077163425e8704829f053c06d8636905f0bdc15a8c60904b162c28348238dda0db2056c6e109c1028e18281f7136e0bbc1a286e112de1d1c05180ad0e1520863a38138903b0b6403086e0900f1b841b6434b86920d2a17dc2fb14990da6182836907b6200e08482e68fbb183c2d1839f15de15f2323c2fd0c8d1f3e084809282530a7c3854009801204a21a5c0090695030e00480c280c7002403142b380120aca3e6c00917b51f2e0048c688f93002461247c7801231c23e0c00918cd1eee0048c6c8f73002459d46b980121ae23dac009168d18de00486368f53002458b479f80122d7a1c8c00907211db600487dc8c5f0024317474780123012313c0090c4d17d600485f48bbb00242ee43db80120f6a177c00905dd1cd600488028b8700242e14701801224921b7c00906dd0dd6004837487cf00241f346ff801225421f4c00907d10dce004837287bb00241ee46e180122842133c00904cd1b460048a0c8d3300244b844e1801225b214ec00905390a5600482948873002449a40938012024a009c01308721f42009c7c500f2004c00480790f6e1f143508a190fb910e600483e900f21edc3e284e1001201e43db869900261f7220fc5cf0872107a2bec39f0b4e183c52480f3128e2ba21f7c57d07dd0f262be8a5680df01bc1e441e183c20f22185c30b0791052e0a583c885b30b641e4414f829e0f22367c57d10d103d607a83c88d7b267c1e446b9912e0f2235bcb6707911abe60383c88ccb30ec1e4464793960f2231ecb71079118de5d883c88c6b15f46184631929e0f2222fc45f079118be5e483c8840b08141e4462d978a0f22314cb110791189e5fe83c88c4730341e44621943e0f2230ec9670791185e55283c88c1b27cc1e445fd971a0f222facbef079117764b583c88bb32fb41e445d3970e0f221b0c3610791174659083c88b8f27141e445c594020f222e1c8830791170651283c88b7f15f441245bd943a0f22220c441079116be4d783c883f307e41e4420384060f222cbc6230791164e31383c88b2318741e445898b120f222c7c6290791153e2a783c883ff07fc1e4458d8d720f222c5c5c50791159e2e083c88ac3171c1e4454d8d7a0f222a3c5bf0791150e2e183c8840f15f410345238afa18c228dc5970791141e2c883c88a07163c1e444f38b260f22275c58d079113662be862e899b15f447344bd8c420f2225dc58b079112c62be8634891b15341e4448b8a8e0f221d4c57d075111f62be863688cf15f42e8446591f20f2222dc5bd079111362be85d2885b014c51d40e983b61524597401381d21eb2008c5ed0c7d0026009801100121ee43d6831f0f11025e04b83628847119c235813a8787) (q (ReplayFast.packedGroup 6 0xd7404e82528adf173c468454787f617541eb45418d3a2e545ec452f889e136c43b450d8efa1e6a159c6d9111905864fe835b06ba12dc0b0828107b1077e30584ea81930acc0ef4011802203220aec01102b902fe00880be812f004404b404b8022012a0a6c011029905b6008816c8a0b004452f42538022094a20dc011083513be0088540898f004448144c580221412261c01118f113060088af689770044627447b80222aca221c01114450a260088288820b00440824417802215ba20ac011183d104e0088b648823004457e41638022058a153c011054d062e008818a87b3004449543d7802217ca1eac0110f0d0f4600883d8879f004439543b980221d121dbc0110f150ece0088736871300443a1432580221cfa044c01101110bfe008873c85e700443c242cb80221cca161c01113c10afe00889da856f10c429c42b3862e0c6c4144293874e18f20fcc6810d1a02b20efc97b03be07e44dd82658776214a0fcc9bb03be0c8441b8317077620b20efc6d70daa1a2434b8bd503be1a5c36a86d717aa1a2c0fc84ef08ea0b1453841f98daa1b5c50581db0f7d077e3748578839719c4165858483531924041416f89822ef20a5c4c5098e1a52096c5cb088503d63ea80791059021e06f831f15ae01e43ea408583aa24e2041c50f0e1101960ea82b880230f5c041808707a20f540428011115a2424132401187ae0f541e88087010a020c00886a50d56213c45f8867002a2e12008c0110826104407a88b300ca19ec0a5889d093e16c44278b6b0259052e032867b01ea22cc00888af091e05bc1c7884f0396153c3b8814b0fc222c4161887a8297004425588df1239019607a88b30296019445b414b87ae020c043808507a20f54008814b109e06a407a88b30022077c2cc85b30b62167440d889d03f22afc35084cb0ff603b418a847111e221ea0fcc38f0d0a114422783730566164435b41df8d4206a41bb80f511660c9445d8011082a105c209841103962d8c1d78519117e2274265860d0ff60edc07688af08e2111446641a9802205bc44e849f03f105be00883d707aa0f4404380850106052c0ef87e1035205ba0fcc84f0d4204b20efc0110946239c45f8415082622bc24087fb01fa219c00a884e8397167417941a989962ce43fd40f581ea213a0b7cabf002103d634e80f5025a00441eb83d507a2021c04280830297123c132412d8022105420984110a32132c3fd80ed08ea111446e40f58022104c2088377071a227424f88e7117e0ebc1c6889d0b6a169c45b83a70b890046192801101ea1c6437a40f58022249445f8715116e213c350887b07ae0f541e88087010a020c20b841100ca2adc0ef8a7f0c7e1e5414185e710360bfc0ea89431139019619288bb082e10444934011909e06a445980110b3218dc2d985b10b3a22dc40d889d086a01942c8889b0cb9019607a8435094e1a84096814b0cba0294149850d00ca0acc1e7414b81ea10d425386a1025a12ec2cb858900ca0f3c15984c3097e130428689450d2a1ed415f87ba80cb129c09680650772024c15b816f11f2139429c40f5886a129c0968bc3078a0f341c480f50b2e1644049850d11f103d632e821b0a0d004600888b7039606a44598325082a104c457814b090612a425383a70fc2227449481f91036120436480fd117e03d4433414b915e072c0d488b30766227423d814a8767004445b812d039606a4459843511ce22fc28782f30b7a0a7441942f38a7a222a161c495064a105420984810d9203cc07e88bf05e6219a008c325117606a400888b2835306a445b8637109e0b0c44e814f115e0ea44a3887b11b2225424a881b081a1f82161c84f0586076c41942c38d3a0f5c1ea83d1010e021404182c285ff1a741eb83d507a2021c042808303aa0b0e45a8417082610443ca83af13aa18fa0d4c12d058606a444e42c38d3a129c1c685c913320adc47c84e5126e281215bc4bf098211b20d4c1a9103616ec1d581cb11ce22fc45783a7092223642e241f98826104444c41cb87ae0f541e88087010a020c4a741a983f2172c0d481ca83f30eac24183a7123e22ba0d4c69d0b96213c0ea8b95064a04b417a82ff0606219c43d87e10d561b2445f850b03522f5447e41cb909e07541d5841708261c0407780e701b62bc43b881e903f21a9c2d38586825b104c2088547076624d415b869d0a5e227442782c311b621b447c844f09b614cc3da846d08e20ddc09683af109e072c2cc89510b4e206c0fc823090db151c297889d064a21b437ac6f5117d236e46d889c916b124413242c38a5e22742a383b3056e1a7449a8925117e0b0c47c886d916a21b42c642c3889e136c16184708a5f0adc34e8547076624d421a838d0b9214bc4cc84db11f125462d485bb029e227215bc8b3056e11ee2ce853d0d4e222a15bc3250a8e0ecc49a847b0a8610d4297853709b623e44ff859104ce22bc38486a9056d11ee1eb83d507a2021c042808308f6253e354826488f7227445983d707aa0f440438085010611ec132493588621394297447b876616c40a5c491109e1a8419284150826104423d86c9075e11140a588be8767151c19284150826104424184a9094e22bc3f0889d074e1aa448f88b30b6224a424086c9076603f445f805310ce03d440d49298b62236248fc91f0d520c942e282b68a8f) (ReplayFast.packedGroup 6 0x1ee04780f105fa0d9c1b580ad025e01ec25787370e3e064203dc0f105fa25f41b3894d015a12a403d819d81ca046606a812480f712a41b382fd05ce07a407882eb0d0a19dc4be894d12960dac0568009090621ac0998b69008e016c092807b10461c7423a84cd06ee04640a1c8a711462d0c4554119876a0ec4212878680f70bf436b832900f611d41cc840507c2091203dc2fd0dae024c08c807b07c221ca097c36701e20bf417586850cee25f44a6894b011e0dac05686eb03221cdc32884af046a016c030812f0126218c1cc8475023204963d7877b0c6e1e9208cc2fd0dae03140a284f4811f0d9c1b580f1015a0bf408c822d019608d41f281fb00c204ac097809309c221ac34186770d0a2dcc2bb86eb011e0dfc0c8411981e20bf41b38009015a172c0ce811905d60b9c0c88a4104461c7c0998469095d04660ce85cb05fa0d9c1b58009090602b4083810902560494115840f03d207ec1728119113e231c25788c10e3216940a188ca823312a434e8119084615e413588230d12152428a85230e1909ae25f851082331a7408c876c833b172c07882fd06ce0dac05685e70dd615a42b18191021204ac092822b03d207ec17286cf033a12a428a826b0d161afc36c86db10c61b8c45e426b8d2a1c342278510833b232444f88c7118216943714191890625f4173851503d212a446588c9113e231c46086c102871bcc51e40f1815a0bf4348867f057a0aec0ce80f1045608d409381e905be0b6c1b681390266050c0c885cd0b9615e42f386eb04d623fc177426b8dd6179c241826b0e320a5c4c783ed8dd2203214bc8eb11de22a43ee88d484d71bac0f04191815a0bf416e82bb04d6031c14b89c707da1c740c843ed8a2a0c6c18e8845015a20145a18840852f0aec15e829685df232407287d085bb1cdc2568466852f1e0c3d680e50ffd09ae05687170e321c4c23384ab03c21e0c3ff41e1818e271c0c8cc15101503c60ce82bb057a0ad434686870cfe1a4405682fd07b60bbc0c8834702120874592813303c2050c2bb80f0828700e439a40f1852e304407880e50f1103c6078803907b60a5c13c8355127a20f42cd883704d61c1c38283a90a1e182c0a184ae84d71c6438989fb108507861ed8191033a0bf408481330d0e0bbc10e82970cfe1a4405681e1007215dc42286ad0d0e0bbc0f4829706aa24f441e8a4b0159078614b82bb057a1e220cec05b056a2dba056c2fd10d215340ff862f103a067411585af024e016c03085c30dc21a4433f8693057a0aec31187ab07d21dec1f383dd01e60424091812b17ae10640498b5b092201bc3db80ad0a260dec22384590ed61dc20cec62f05fa067403082290c5a170a0cec62f103a07fc2a6858f011a067415a86650dea070c0e9834907d906762ee854d05ba191c1958349033a07042a7843303c106760ff82fd05ba191c1a4854d05da041c195858f033a02340dc862f103a1f2c1f680370066073c425826b0867182c5d08c29108909ae0ce82fd02761774317881d03fe153443486af0bb214ec33d848d08661824135852b0a4a1bbc2fa85990bba1e2c41e855d8aba217a219c68f0cf60ffc2198475095d0fb61f483750c66176216ec2bb057a1a442c7819d011a18bc40e81ff0a9a0bf42ec83ed06920b743198133006e0fa21f6c54d0d2207fc2ec82bd05761f2c2c7819d011a1774317881d10d20bf431189ab07da1c2c395813b006e0fa41ee863304d61c62395c1250a5612bc13583ff0b29163e2fa85990bba18bc40e81ff0a9a21a417e85c30dc21a4433f8693056a0af415d86230f96042404985d900de163c3df87bb0f161f2c0dc87e102761f940e787fb0a2a0ca441e883110361cac5cd88ee90372c9c42147fb8e3e208c2ca84ae8fcb1eac1f383dd03ca1e94593831b11791f8601b87c48f1718bc40e878a8f7703cc0d081970f751efe31180f30c5e0bf41b6885b03421eee090800908e6309c406479585fa08ac0938061100d1e2e17e854d03fe18bc3c585c305da0184083822b189221723c5c62f03fe0bf415e82bb0036016c11581cf10811e1e1cf88d282331a740eb839502311e160cf819301251036033840d075217723bec45106e51dc626585308e8b10dc29c474381aa31921dfc4a7086a14e20bcc3df086214d40bc851282c71fc453e81628687172c404416390161b04501898f07f60d0c1558949077e14040b1473f886a19521acc3590fe90a4614887468e7b122c2b9428b85fe0a2a39bc72103420db2399c2810fc91cae1bb837b119612a42738b04846f10c41cb404d809a08da37ec435033212b429c463b80ce22aa2edc5cd12b5175e2eb85d50d9114b6390852c84bf0e7c29e837b090e281c4e7858113861bf41d7816704be176c31d81aa852b037c14a45d18b1607fc2e8470184be06aa37ac0d3020e21aa36bc10701a206540858092815b1b5c05640658d3e0c0c03246e981ba03443d246d785760af43d246318c1e2a045748bc70b0d17762ee81070c611b5655d88528d93169c4e44295833204ea041c29506ca020a324c2b5181518de24884fd120113de1ce851a89d70e9c2754403880613da306c1cd05ea07fc2c5829b045917ce19888c48b8b10ec25e865a8b7b03f448d4597853a196a2c8c0c91531162621a83cc8b0b10ec29b452d887614b440342539752))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c42240318446054448a807100621ebc0e0883880631bc40a880ad00e2086411382fd09220a440d084a903222c94070803107ce144c14b857d00350a5e0d087370e4216143704031834201c411380ad05fa07040e284670e6e1c84370843b006214e2148c0ad05fa18da111c91500e20bf401b8191015a01c40eb84670696073c111884482e305c43808a80844702b403881cf05fa18dc41c4191834212a409d4151820e03540784143838220c2097ca5b095104a60e78830824f252c41040f185fa252c3a3813281bb1b8414f807112961d1c17e807b026600dc390852d0e16092c0a882e480f701c417e821700c21b84173407185fa049c14b81f70522088c09982df0252064417e8127052201ec09780710632229a038c12905fa049c0568297052201ec09781e900e2273c3fc407184460bf40388127015a03c406e8297052204cc09c848300f604bc254814306ca08d42e5880502530644038812705fa02b407880dd052e0a4411181330272120c03d812f0952050c1b286e103ee07ec0c6815101a204a4296801a86330a5c0f480ad024e0a4417e82230266273c0c8807101e2037409c848300f604bc254814306ca08d41a1880485cb01fc0bcc40b02f1087642e85cb10b1064617e8127052201ec097822300e202b407880dd052e04cc09c84830952050c1b282350b320cac35981f703d20fb430788511479050e0f4836d05d60a8410e819105ca050c45187dd11c9050e4e7814285cb229c4e788e0832319dc341819084470a5c093807105fa018410d8806825f019c256813880f702b4148829703ee01c409380dd05fa04bc03d8067027204cc25582e506da0a8447688c715b6088c40442e586561b841b283ef14b623b203dc291024e0bf403d82e50dc20184257813885cb0a4414b812700e20bf44d5836d0086086c2578b2480f701ec14b4291852e07ec0388290852f01c417e8795033b0f6c1b2880280f701c409380dd015a0bf40fd81f7033a01ec02d81330523042417089ab012501ee097807b024e037403880ad05fa18dc09288a7020e0a845b4880680f7049c06e8071015a0bf447682a10f2a0db40fb86e105c201845b4807b0271088e18e8c1483c32cb43d2412f824e037403880ad05fa07843ca836d03d207dc37082e1025e2da20f0c12701ba02b417e83db06ca04244a682e703d2086c099812f8b460fb427e8a60824f0a44093408f85fa023c1b640dd80e203c45f283491355023e59283da80e303c4038829703f60b6c0fb808f01ba235c06382fd12fa1c64389810711aa1ebc4e380e5118103760478071052e07ec16d80c70e8e07dc07882230632041c06e877b1156039438c8713113e271c45440dd80e20a5c0fd82db01e21d1c04782230632048c17e810907b608d42cc809305ca041c05683a903ee07a41c88875025e1c64389848f01ba015c07087ac81bb031c06e87ab00361f441e187b681bb03740f087fe825f0ea409787a486330bf44be863b0271088e04780ad0d4e01c414b81fb05b61d1c0fb81e901e20bf41d585a709220bbc079897d02722cc403082230f4a1b8427080d51196261412f88e485df12441cf85a7048b1a9c0b8408f815a1a9c038829703f60b6c0f482fd05de023c079810902460f6c11a8599048a0e7c2488170848b0a5c0fd808f0212024c03882db05ca041c17781f703d202b418c80e504890c661d4836f07d20f9c1ee877b083e22e41c88b490f550916038829703f60b6c047812305fa04241ed82350b321d1c04982e5020e02b417783a90de207dc0f48245113e1edc1c88875025f00e40974245820e03cc35380c7091205c44c6876b135a13e42658531086e1dec06e8c1c811f01c414b81fb05b61d1c0fb82fd02722cc4033808f0ef603443fc408f852e07ec3a382fd00e204e403086e100ce0bbc37880ad05b607dc0788491048a18dc390808f0fba1d0c463412f878e04bc21b42fb80ce2282177c071052e07ec16d81f705bf304c40042db8e8e0bf435887cf02690a5e07882fd06d208ac02d80610dc213841738683020e042404982970f5e06dc11c8838852f02b407882fd06d208ac033805b00c22f9437084e10d060b9c08381230cee04240498071008e0a5c16d868505be1dec0db823910610b7e36086dd015a0bf424886370dca1c84265808f0fba11c446342db8f4a06dc11c8844852f0d5414b88d7115623bc248871f0e1e1094576429781e60a5c46a831d0e3a18d438f4297852e22a438e871f114e096e24784fd04b50a5e24882450c6e1c8414b42458c6e1c7a0d1c8d314b2235a0c8cc0f130901ee0ce84ae80e302b400480f105fa0dac03d8067095612b41fe83c110ea1734115859903d207dc0978be512fa1c4c385810703220c64038883d0f6e006c4fd87d083231ffc405880913f62012097c515063a203409788d31686233a097c4fd14c2202203dc0f105fa0d9c1b580ad0d4e120c03d8455095e1c6439b871f011e229c45588a10b4618c460e83191061023e17e80ad0d4e0a5c0478b61015a1a9c17e839f0fba281c40480f312960bac4a6818d0d0a1b5c00d408f883a235c4768487073e096457983b9140e1e640d1407b85fa0d9c1b580ad0012023c03d8107021204ac115823503d207ec0fb82dd08ce024c17d86530e1604940388073100220c44e7863711c9) (ReplayFast.packedGroup 6 0x22aa038c1f7038608c2019c1290ef500b617e8913106200b43bd81f7038208b2016c05b16a1006e17e85990b46169c2ce88a71146006c48788308037006c0e888308037018402d800d0ef60af45f288ab001221e40168107057a018417e80d51266006c10f80430d0605142a0401b80c20bf400d8173045a00c60fd8092805b0eec44f401b820e0af402d82fd014a086c0ba81730d0a261406a80c4801b0bf415d81f7038a28cc0658263014a0a6c0ba8677172a0902004c0ad00e20024033800d038a317c17e80ad0012019c03d80f3024601c411280610dc200340e081c5042e0544049822901461a140958677175e20dc0d782770c1606e400d82fb14aa233a00dc48915020e7c418400d80e2002411282fd00f60184370810701e6085c0a88093005a019c05687af07d21dec2d3839f09222a043058277048e090a004c11905fa05441ed803100e2002409380f3020e006c24c800d0066031c01b83e70f5e111c3b589df0f4a1f4438982de806700340048127020e0bf4038813b032e00cc0eb87ac8067002417e800d0062006c093810701e604640568071037200cc41f834b024a073c03f88388067002435882fd0276065c0bd82db00e2049c083800d0f9600c400d8499015a0ea408c815107b608cc23383c7084210f41ef83e107ba073c01982df0e26147c268880a80670d1426c824304ed003600d8009015a0ea408c82fd02a20f6c119803108aa01c400681af0362071401985cf011e0b6c358834516ae09dc26c83e1073610f41e3408f82320bf40a883db046600cc2e78071038200c400d8009024e03cc0568121035a0cac1a4884514b21dac469403382320bf40a883db046601c40e280ad08ce0d2c018801b0012049c08380f3037200cc09d8197100201fe03f863716b901fe3b588aa8067070c0e284550372031c50a89c7063a3144471401b8012046417e815107b608cc03880ad0342006c0e2803308ce0d2c14b87370e42144c25f86e1087614e2019c2fd00e200240d0813b024e041c01884550036070c50a803305fa068409d808f0dc2054c3a2403382320bf40a883db0466173c03881c3038a07042cc80ad03721c7c41e853d0aba217200dc07100120bf40d0813b006e049c08380ad075204640a883db046600c40dc87cb07d200cc3d58a550ef6173c1e3801b086e1b841b68719058a1f92019c071006e041c172400982320bf40a883db046602b4038807f03221bd415e810710e2252c078897d0d0619dc34080d101ba12c400484ad08ce07442b6823f0bca0ca438f80328013046417e807f0322041c0a8894b01261bd4005800907b608cc018845500e212bc2e683c103ca092c38540dd80fe064415e82fd020e25f408c82e70062115441f84af01b901fe004811905fa05441ed82330062115403880ad001a06c40e081c5038606cc0d1883f069612bc16e852d01ba1c8437082e30e1605e403f831d02aa1a8c29a816f0a25068e03881c50382002408c82fd02a20f6c1198031015a119c25681ad06560d240d18a5b108906b617389b706da03cc35d851518361c4c4de419d8876119a0c8c071041206443ce87c48323074c03841198062115403880ad05fa07ec0fb82150232041c08482e10f96024c1d4819d032206b40e9c1d303c3073c41441ad8372082400d87c518660c5c3d58b4518a9067603881fb023202b41d481f7020e1f2c079821903d20f2c16d80370f5e0bbc3bd41918e6e107c257411980e203c40fb82c506221fc2019c6ef09d2137400b40318062067408c80330f6e041c07880d10ffd00ce01881190f021d1c03880ad05fa00ec01b803301e20b6c08483db01260ea4119884b05c226ac29584af083e064208cc19d00e202b417e8223023200dc0e780f101e604241ed823303d220e41778830833b01c417e81ad033a25ba0a8c3471005046611384a904460544056807107d21ebc08c82a1053e08541e4801b03f20da44aa81e08233088c0a8822709521e0403882fd046607a408c810901e20b143e2411982a202b43d783e707d21dec17e851105de03cc078811906960d2435d897d0a4605f2113c22302a202b43c0874705fa049c59280f307b625bc119877b0f5e07a41774223815a0ea40a887810e8e0bf425582a5164a1bfc1ed896e806302b403882fd044e086401885cf0752064411184ab12760a441e3812701e60a1c18c834305821ebc00d825b0f490b0601f8071015a0704160832b10ba296442242c185fa26ac4db85150dda0b021a1c6e1087a0f741ff82c1136d0a1e05683a909560f1c17e893b034210dc21786e1011e149c16089b705d20fa41f3867f050d049e17e812686330bf41a486bb05ce26dc174810907d20f9c1ee83730cfe0b7c14384730e26038427a42918b9a0ddc255803f015a01c40dc895310b1088e01885cf0b9a231c4618071037202b45a28a9d119106461d4803b006e073c41b84ab0e46064435883c707fe10f2018c0710432089c05682fd122a00c4111829103ae00dc01984670696232c460863703421cdc09d86e10a5a1c2a148c0710f6e070441b4223815a0bf415e810712960b9c4be88c10e8e0cac46581390c6e1b3406e8a3d118d00c6056807102a2088c01882910f4a0d2c23382e583a21e2216fc6bb06920d2c17e8a2d06da14440d04291815a01c40e081c508ce)) (q (ReplayFast.packedGroup 6 0xf603082fd0116030443e819f020e017c3e281ff00b201cc01e80b4807700ec0888c3f10c21aec01782fd17ca1b4434682bd05761c1438387c50a1e016c04981fb01c500ee0068111187e218442c802f0e2a1c4442e80398b56217a018c2fd0062039406a87c5007200ec08480f0807b10dc0ce403b807200c407280d50f8a00bc25482fd0272064c07840398062039406a87c50576069c006885900660bf41648209008e019c0308123109a2f9422f8ba110c214f42cf839f092224042808a4f0b020ec430a861306f207c43b483b6806300bc25482fd0062018401c80930212064c09a40398062016c033802f0952003417e81fb105200e43e2845110e219dc5ad4039812221f40fd82bb038208e40db84050fcd00c601784a905fa04dc0b58107024e078417e802f095205ac09d819f012601ec414400d805e0bf4006805b03ae00c442984a901ca265c635813b007a113c23184e509ce067c00785f900f900c601c8033091200c201cc03b0066003402d85dd0d6600bc17e80390b321734426839f092202944298043088e30240ac81930266031c243813100ad029625480e5026d010e01d80390b9a21340198491001a016c2ee839f0b321acc01782fd10a6111c604811910c2121c098816700ae031c099819f0da2010a02bc79314da01161dc8b0e8073003400580a5008a003402d81d705fa08c40fd803b0c721774017808b032604cc072803910a615d460486cf10c2143c090403b801a075c02d800b0aaa00bc17e885d043a029402b810903262cc409984a9007203442ba871506a206a2006c555001a041c084803b10ba087402b403b8076044413f400d8076044413f803b0aaa00bc17e885d043a00343e282bd04ca12a434e80d508a224cc09a84710332064c26d8146814f019c256858880770bf4430803b03ee1f1415e810701662f9201dc02f05fa218435d803310e21f1415d8959038a152c0658b5717ca28cc2e68061033e017c12085df109a0f84248803110a612a444780b1102d00be01982fd01a603cc0838109007600bc206869d074e213431e82ef03d203742e58b7710c21aec05387c5057607142a58b5717ca0ef4519806100be02bc12085df07c20acc056857881631f0c09d40a785fa016c072839503ae00f411580a701262f9413480b10b2903761d3863d05fa015c5bb886101961f1402d89a681970bf415d81c513222f92052c2fd07ca032c3e2405785fa029400683e50f8900be019802f01b9011643e8828805f00ec0698109020e0bf435d804500ae024c3688be503f626dc33f86930f8a016c072802f04e611d4058c26b0241015e02280d300ae07fc058405790b200cc01d80d3020e0ea402b884d139e07a4058c05f1051015e03082fd09560a941e687c503ee2efa022c8590076034c084810705fa011408580670956158409280b100ae049e07887c4824b1aec17e86d117ca26dc33f869313a61f12058c4ab00ce02bc05883c706ee0e3c4a987c503720ef2085c033091e1aa42cc86f110b2034c08480f305fa2134085885d0c4e02944e7839f03d22a04240860b09f213fc090809500c205c411585d51315048635d86d102fa2f92085c6bb01a6042431c8467105207fc02f809317ca1a44037405f8212041c17e8061147e03043e2403b81a6041c17e805f00760b8441481210a7d00ee02f808d0222034c4298033090a00c461f886110b21aa4079810b020e002417e89b70f8a00ec42e898d09f2178439386d30e1a182c4148a3f03d22cfc0ff403b80be023408880d310a600cc2428031187e218442c86a902120bf431383a90b3a097c426841f00761ee2090c05f00c2034c08482fd01e30304414405f8222034c0198c3f10c203cc0858109020e0bf404986d103f626dc07887c48063042408380f300660bf408c80670b9a17744b483a90f8a075c02f80310461046635483a7109a2c2431e410b90a61aec3b5886081e300cc354805b10a6121406980f305fa044461f88610d762d5c346898d09f21c34071c26903c208aa069c2fd01a6253417381fb0fe203c43e6831105fa038a01ec39503ae00f2078c2fd0fe202cc0c68b6d01261f14228810a81c704d40998067095d034e06981f705fa2cd405986d081a700cc069834f01b9034e069800905fa038c3e282bd10e21aec06880d5126605cc1a940e385fa256435d8b3481bb297443040d385fa034c17e8b75065600cc068812f10c1034e3688a3f1051034642983bb10c10316030819f027102ce3f883110329028e34d8b8280ff1a84437405f969a02cc02f403398422152016c02d1062213408382bd05fa034c0e682b90cee19f443882eb018a07ec0b9807f012500b605188ab006600b43bd82bb077a2f9414c8830805b00b442680e30d3e0d7a03dc28d185500b60168033014622ac06882fd08ce08c411a81fb106221f4084807a81a3016c030877b05762f92056c7c308c204ea051c00910f200b453188a6805b00b4426408f85760ef41518be480f70bf40c687f88067050c019402d91f600b403d82b50c720824497853d001221e417e8111011e038c61f877b13ce07dc35d8bf4811f0ad4004887900361a9c17e8111058e19dc33c86a117ea227c61f81e913ce2f9403f80f305c2228454a85530b0501fe17e81950ff101ee15a800910f204440308be5187e) (q (ReplayFast.packedGroup 6 0xb2a000c5a911ee027403785450ce207b448d81650d56161c2d0802b02220cd419c81ed00020d5c06e820d00421d7c0df400183da035c1c4808907661e6c3a787610efe029408183a100020eb457340d78e66026c02880a50a1a0e82052c5090a3902764d1835880d33074400404d8dc62c043728afb07f60f62015c1ed0b52246c0be86ab009a00ac251858712ee03e4037854511ee045412b818307420c1402981870aaa029404e89d70052042a026c1ed0b5216f2015c17d009a061c2aa81ed0b5208243558977123601bc2c388f701f214ec2a2839d022a095c0528483094a045c1d0820f0ef21dfc0dc872d0766007404a8119002a01a434f80d711220e345c7838d014e00ac07488b881af12742418ac9118e10d42e483cc814b16a40f6811504ae03e405283a10ef21dfc39683b30092007c56a40a584ae03e40f685a9060a0274089828b06ae26fa04ec09d137e007c394875d037d01360f685a9014a246c03788f7009a035c07c8545094a014c0a08113023e09f40c540d78b5207b402686ab12ee01bc2c3891b0a8a04541d080f904fa03c2064c0c90d2e1c6c2fd85910b9210d432a84e909ba197c327868301ad061e0be81ed0b52246c2d080fd119d060e3bc877f0e5a0ecc00f8182814b0a0c0f680a5009a00840854115828200844524113822a044c00f82cd04ae0afa0bec17d0fad00ae2e4802a82fb2b744e687da82f305843ed417585560cb412941738c0600520b8c5e70d3e050c2bc416f863e00520b5c1d90029059e1c0857b13b905863eb89610d82058458086e5131e059c55a86a506ae145c37c416789a61a941ad8363030e145c26085d516c5058654587eb0d82058419986a508861be20b0c6c1169e0cec0d24159896e0f520aac2790cbe054e2ff8014824710d409141518c0200520a4c43b028f165c00a4145801a211a0a1c1db002904de2e98014826710d4483412f83920052095cb7917761a4c228844f08121f22094c019001e005c1b8412783a20052092c1a10e320db2084c4ad094e0422091c7850a6d048642c85b11099046624a8854821f289c00a410b83da1ad4491891b0a8a0afa084c853020301e43eb40f596da1fc2078c7750595038e00687d681bb05fc0c3832481a711642258449098d03461308c44819709740f840c5886a08da060c605002902ce09a8b7d026d028e15a868f0d0a114422780630ae615e45ea838d072a0fa41d3844d0406028c519405d838a0172058c8470682215200ac015105100ee228810e802b005401d40af8bda16b457c40ad8f0a14c2053c4a70a5d029647a81ef066a198a030cc3d0851005603080151085002e00581488147178c28d40918cfe24fa047c5e70ad615940ef863e810f156c571853d0c35021627c842c80fb1b0c36282f280f7311c277401f803e00941074073855e2e9200ac015017e20aa038c74d050a082c192810302020b52037c6ab0b52248a01dc03b1059019634f8085061500f62dd8a84802b0054414803b862a1fba018c6970e2213b44af4015905a00ec030884300621f5400a86a50d82280c4c783fb066627f437b890b096e17541ea4015807620dc00a8828806320b40308843007a20c4414803b106e00c400ac015108900c641b8829056a0bdc07386a1058e0194042803080cb1b0441b8829056a0bdc07388390d521a8416381b90aaa16c437283f70df60ccc52e89fd0a020f52030ca7d1051005600a87ee807b20a43bb803c80bb152c2ed403d905200ec41b805d105a1a8417a803d0faa0c9c00a80ed108a21bc3cf83330386242c27384a70f8d0176407882d108600ec41b88290fde005442286cd06661a940f186e30dee2d3c501861307f6058201fc435094e053c1d48c18807b20a4255803f006300c4407403b905200ec53e80f505ee20b41dd88450c9200f41a78bf710860c9c3d48755095900f641683bb108a1aec07a82f70c920ad417482eb020e29f401e805d17ee08043c4403d90861d5407a82f7095a0a543f7403b907220a401d87550d5220a441680f5007a203c03280610776211401d88310b76126c20e81b905ee01e415a809704f22a3436388410dc6179c037839f04be0532037c7150b8a0812032c3bb108a20c42dd849b10520bdc15a869b0d3e210c41e8c35083a28241f184d5165220e41dc86a904be1b1c539820513521b8c04a88410bce0c9438a843b097a0cc45d1865a80c303d417b82b500de0b1a01ec83101ea0bdc22a82b5105a08241d383bb108a01cc5ab8be50d36028c030807b05721e240fb8071011e00f42338a3300ca090203dc2f70f3a0b145d98107095e1e14099407381ea0bdc422864900661aa424d807306f601ec2d8825e80f7210c31388410bda079c1be4073907a021434f886f00df021c3f74065908a1aec01986a90936115415a83eb0db201bc2d3825f107a1524032869f08a501be0ff861680bf125c21285b90aa61462018c11110721aa401888450d9a0ccc1ae897914d62b8420a403186aa00c400a86dd064d01660a584c880af0a6c390824d0cbd010e2e780a6807b153c30b81b4807729f44214031802a25fa017c1ff0a9a0bf45f286d10d220b9c03787ce801b0bf4017800d007620a4018803d018900c601d8829005e067c030800d006200cc429844710b20bf424184ad109a00f409980c713c5) (ReplayFast.packedGroup 6 0x1b1c47f80bf1582107457989a90bce1fcc1db880500ca0bdc15a82050fda02545438a7306620eca004c7f100121fd41dd880d02ba1fb400487f500f21f4c181810f1016001c404801d0b1607fc486802e8013001c404815d0fda162c087880b0542002440684bd0e2e1704200865d0bce05c43638699146e10ea004c00902c61fca004c15d0fda202415080070b1600240ff82d905f22d4c3fc8465045a01ac5df80150372043c40584d108ae00943f841719076188436d87fc82bb1fc456387f5021e202c40487f102e2201400383bb101a01e402a817306560d6c13d82810886057454a880082e71c5425e883b0c421c2436d87fd0a1e05cc218814680ab16cc03c849900a905c6003813282c7058c4004007800e043c405416b80e615ba066c27b106900960ea8804800f23fc00384891001007605f87f2800f25744d187f50fe201e43e980070a7619bc29e88050d3e050c0b880bf06ee1fcc22e80c71755001e4d187f50d4e1b7c3f885e700f21f4c521816b055219cc15882ab0fe60bdc003801d08ba031c0128953100a1a7c0a182c6803b00741bb8383100a1a7c0a1857905722ac41ba40078fe21f4c17b84cf09aa179c26380070bd61d2c40280cd0d3e050c417845d05721d4c3d6416b8d4e19d42238800821f29f43f8404b825e012a03ec413172601f201bc153021e15c45c580370871032e30c80cb0b0503fe00c80fe82d31544078c0f10bc9059e2e58b9480eb05ac03a877c81ff005c00780130f61015e07f8572802b015c00a415593ee00520a8c1dd002905063068014825b04b400a413991d2005209ac5fd0029030e061801482670d8400a41258c52005205ec0bd0029046e0c08014822f23f400a411582360052089c7c10029042e5e8801482071d8c00a40ff973a005207ec9b5002903e611c801481ef0a3c00a40f18476005206fc2490029035e2fc80148193093c00a40ab8c0e0052052c5f70029026e12680148107070400a4075838e0052039c29b0029015626881fd02ce0f8c3738a0915f6107400885050ab20e0c1dc87390a3e037402a827b042501c613a852280df073400a406380ea005201fc44302d20112018c55103ea08f40db402b86de11ca014c1190fad008e3e980fd100100864e6801f158e27341ac401f95b22122000c0010042168401885a903da018c1088283010601cc00a827d04f2083c0dc80d7065600ac08886ab00de161c48d853b0ce2151423c80ff00e22984396801f00522504052803f0636008c454406380620004015811103da16a4355809b0b0e018c32183ad00c21cec1fa409b804200c414180150136029644483211091026e00a802106360c4c42f4083802a235418d888080e707b42d486ab15bd00864d1802080c70a145dc403f90b22394180812480471e84256838d014e205c07b806313ed00862d481ed0056044401880d70d56161c48d8165007e01bc2a2853b0b420004440888515be03fc43c8021041e08440dc8285151a0a9c398801f005201ca010c8790046190432180210bde026c3c74023850a2a3415387311092007c01181db00e7250443f838d014e088201fc3350506190c108809b075a02940304031806202ac01f85a1017e221201fc0ab006200fc05f8886807f02ac0418031000200ac03984ad007d01ce35585a903da2b7c05f8878807f032404180310752000421a85c9007e0f141bb8abb03da16a43558489088e01bc22e801f00e6116456784d50585032601883a9000200ac0f685a90d56032425684351832214c20d806e8157020c1d48001005607b42d486ab01e2155406f87210156032449884ad086a04cc1e28c1909960ddc50d88528157000404186ab0b5207b456f802b015612b448c40ab81e200ac18080010062020c06f86dd075203e40158001034207b410486ab00de19c416a891101e60cac09c82cf01561cda07cc1a10e4210d42e48133007e14dc1e284bf062a100a06fc02b0002068435585a903da2b7c453885d095a0c04037867105aa03cc09a80df101103c656385a110b1020e01888d310aa03c400085a911ee020c390871511020ce446b4083810602fc44040e9853a0052041c5a903da00ac00088f7065601bc29d869f03420c041b6833f11ae193c0414047886a172432f40318752000401581ed0b521aac01888d511d62b7c45484ad086a16844718c190b9223241e680f9008e222410880e902a903e63908489088e2b7c45484ad086a04cc2e484cb134103a6000871501ae0ce44774031806203a44e6888681d30c5c42e403183da0b5c01840c990aa2b7c42640318062235c00081ed0b521aac56f88ab0b420324472403181d2054400085a101f200c400081ed0b521aac0648c1d0b0d03e6000802b03da16a43558587073e228c38d80f90dfa201207cc4ed100903c62d088ce81d300040a885a1119e00c4400404b874a0052000c1ed0b520004247806f0ce21aac0158111093e161c1d0877f0ea2040c05b85a10096126424188cf11022304450838d10aa018e34e830101ce11dc031847281af16a447b404b8b5223dc0f685a90d56012c2c340a58e720b2a025c001093e123c1d0877f066e0cd41d98281082e0d8a000c1ed0b521aac48d806f0b0e23dc0b28545013a0cd4000804b01fe11e4052828305020d5c17f842a814b008410887311636)))) (q (q (ReplayFast.packedGroup 6 0x2162000c60b0002044a001c003000a033a027c32b029100e60118a8310be00e405f8b6f108d00e642f8103023201e436a832f0ee623fc36386e509960fec01c8b0101122e642ca885906ee0e3c594884d02420f640278426807301e442f810306660cac36a885f0d8e1b9426582ad0d1a1a1c15480891732165442c8377007202a442e8953016e044c0a1410380f21b54349867f05520d74485808902f601a45cc8bc10b2a04243658007027a0c32015c16100f21b5200cc165122e040a007c4db0952039c350800f0032005c1b9802a831702dc0c5418d81fe1ef20c5c0fd0081061e08988248307150c39f406b895201b4035418181121df20bec39f09260ec20b9c08f128902d6036806908dd018e03180b480e30104038814882af04a4049400782ae001a0b8c18f000d05be0cd800682cb137c003406380c6001a0b1c4f1000d0576378872482b31bc423e40418e0601020a4c7070081050e382804082831c24020413f8a1e0102096c593008104ae31580408253189402041238c3e0102089c4bd0081043e2c68040821b1b6c02041058db2010207ec6bb008101862db806081f7124448040f98d3a04aa045c68f011500de34e803681df1aa42eb40ed8d661b22075c4510225038e256812280af04bc02b40e18cce072a025c69d0095014609780508037006c2df40bd80e602f206fc54d0ba103761dd86d481b3036400340db8a160102068c0ab01ae03fa050c69d07c203ea02fc6a51845015639780278daa198436a849909a21b943618b0113ea28241fc83b701a2009c4238905066a104420b80a10765009e36a80790fae0eec02080d10656126426886e50d861afc52389f516021aec006881101b601542f6805f004d015636a849909a22c0437286c313ea28241fc805481b712642688a0907f20a0c02ac05507ad034626884990dca2c044fa8a090cda1b0c1fc835d06b60ee4068807901ba09ec40880e3108d0346168825501b9031e10380c88187008c15640c191fe17c42f5802f94e617cc01740b98a2e056205bc7150081020634e80a7094e0e3421a85c91832266409480fb0d1e0202054cb290dca1b8c2f88557061e0f52013c4d114122bcc5c88011004e0e1a051c44f0952136c2384095812a280c5808547131d025636087b2811f138c003408b871a19f4502844f13322f5a044c0eb000d021e088889081031a7427289a480eb03b4003404b871a029c025406d81c2001a035c47100d3139c00340658332001a028c20101f228ca026c95d073e020201dc06d011600ea011c16f000d00761bb8a53011d0026040895c800f268c0118805001214f42ce86a70fea001c3f8801d021e202c59488ff017e1b1c2f385ed0be21fcc3728809056a132c1ea84b7097212d4533880d0e2a1aec028817b06ba0d8c195827914521ff4218865b0c1618942c1878503d201343e940518e2a1a9c00387ff077e0194400404d90020bc424a8a12803b1fc44bf8b010fe2001c3ff86a100462014004895d099601343e980e7003a06e403a8af512a500763f880070ffe039c35087f517560072026c95d09a6008c40287f50fe22ca41db875911fe1b7c03e87490bda001c3ff80090a7a167435384a3030a242c54780a901a2059402682890fda0264037811f018e02e403f813f13061fca011c02301820142011c7f500d61fcc03480090d4e0aac19682d30fe2001c3ff80e7004501ae03480c70fea001c3ff869d00121a9c035880d010e1fc40a180e7004a205c2b987d306ee0e3423584690b321fe42528a630666202409686cd0df213e43f68053094226fc1da817b084214c2043c0690fea001c04387fe80d701a43fa80070ffe01ac043c54b004a1fc2035c0070ffe05443f886bb0d3a050c01282b5018603f45f8869480d3001c3ff869d001201ac3f685a90fe2050c01087f317561f4c4bf88ff0bce021c40b8377071a1fe402984a500d20ec2043c7f1000e1ffc34e8143001201ac3f687f500421fcc4bf88ff0d8e1b941fd84cb14e62eac3e9877315a60ecc3cb86a70d1e15242a5889308ea2f542418395071a12d41ba87f909ae2e1405b8053030a175c082811c80d71fc400387ff0d3a1fd4086806a810331bc1ea83f317bd019644b87f8801300243f840518bce23fc405404981020144551401582a6171a004ca7d009218e400487f5101601943f682f50029019602487f500ca202a024c7f5001201243f682f500d71fcc05f897e809320243fa8009050616dc00387ff14ea2ea41ad8a730fe60ccc19882f70fa62a3c56984bb08f6022417f87410eca1e9c3c68aa300a601243fc83f5029e186c40283d30baa0e140434009800e1ffc35087f500121fb44bf86c711fe02fc37285e70fe6132c2a682b500ca202454389a906562014174848b0286205c0518203058e11a43da406583c6203405f87f311fe179c5398133097a2014594806506b60a0403581730e2a0d440a486d080d71b1c37288ff07f617cc5808b8480cb078c40686c70dca23fc1fd8a7306560cc40b9802f96022bec1ec402581ce036c077801318c500263fa8009101208244bf8141002b05d43f94009801220142d5897e801325fc0ea80070ffe1a842b3873d0fea037c2d780bf03fe1fca003c10f001218e400381f313461fd2003c80d13461fd403c87d30fe2043c4058009000e) (ReplayFast.packedGroup 6 0x21342d3800d005202ac072807306ee016429d885502fa310c1284065934605e404e818500dd012e0028639003a003401480b50156039403980a700ca039c32b843f011a0562015c9a30056268c00281790162000c043884d10aa0e7c00f8847067211fa024c0050b4e1a9c1cf8491048a03841688251065619bc0428140805f00bc06f8058808b003400a84a700d2012c237818108d9009e044800d002a12ac036809901a21fdc44180da802f0394007807f002d0086002884700422042002ca83004602cc03e80bb1346001436a885f1092009c03b8c5d00ce00140138077173e204408882c9008a21342db835b14ea2bcc20e825902be0f3c1e8875b0ece01240c4404580ce00140138077173e0eac156885509120d8c1ad8af3083a09640af82f3008a1dd406740b393460014059406781ae019c06a40bb800a268c01ec03d0da901f6541807c80ef02ec060807680f701ec42f40c1822602dc0148182816703741ac4077821e030408984ea807b0404424402b8056212200bc017007900ee04d800d08e201dc01d80b28103043404040059506001204ac5bb1595007600e8c5c811f00342598172800b008c0024081812e063403f808e80eb01d404a40038102000a045c08b0005039e0b38002806f00dc001404b8096000a028c051000503960938002808f011c00140e38216000a02bc0570005037e097800281b703e400140d996f2000a06bc2930005017602e800281ab177400140d390ae000a068c9990005032e3f480028183122c00140bd9776000a05dc45b000502e603a814c816b02f400140af8236000a055c1170005029e08a800281432e54001409b98d6000a04ccb890005025e5ea800281271d5c001408f902e000a044c5c9000501fe055800280cb0e4c00140598ae6000a01ec575000500be2a580028053054c001401d8b96000a00bc38b000500561c68002801f1734001400d8d3a000a002c00300fa268c424885f000a0034408848b0d3a0054007884d002e2e7c00e84a911fe2864036806b0bce248448e8c6b01d61f1409680f0803b21742dd884910be19142f785e9005d00564248005001a204400b8a8910b90016001884900521f5c01c854d09161a7401e801510ba00140448059109a03442da813910222e7c0328053037208442bc81e906ee2f541d8812d09ed00164248029002a21743eb800514ee007200ac01500fd00f60f18848802f000c2a6848b0d3a116c050813702a615c41d381510d721cd435e80d5020e24cc0a58016800b000c34e838d125a11040aa812f089e023c0028474802b000c22d80290fae122c34e813702a60054426861d0372014c2dd8377007a0ec40f484f280f7268c03d400f8006043c49684410956035c0aa812f021a003c07c407d80fa2aa202cc0030d3a043406d84db089e016203ec9a3004601f2044c003014e24b40a78154803b000c34e8811109a04e409a85b5084a007203fc00302a604e4099881080eb1554001400580ea03d2001c0030046001402fc0dd003d00160028aad013a11545948003000a23fc199805f140617c405c835c80fb211c03dc0bf109101e6199884880df2ad4424406384de0562007c0d501ca1f12001c9a30005001e04b886480072a0c554835900c601e40038185001e082400280e318ba128c011807b108e01bc29e859d0d4e2a3c1ae8b29160201f43b98b230e921d945c983b907b21e8c04c80cb0006047a037c0fd00f21b54088858b0226037c0ff85030d6e141c33d868f002601fc426806f17c501fe1d583a680f708240ba406f82c6023c07f406395520d64007800700f6018c037407b80460152037c7d700de01d403f807a80c7008c026c0bf028901060b18025811e0632007ca83001d004e06c80890025003e0078c2f1022003e5548359000e0304002400b80aa0d62003c9a315062aa40038111000a018c22a800b004600a447f85e70bda17ac62e80b702d6024c42681210d4e013442a400780c60d640058007001e1f6407e87d700de01fc4ce8024801f0d6400387eb000a002c10486c7135205d2003c00700c612a400586a10606039c3cf8b5b08e204ec00787850a521484082812b02820104133827104da026c115400790be001c031ca8300c5025e1d3802d012d018e1ac800b015e018c36a40af815e008c00640af9552008c05f8846800f001c002409783fe061a049c113024901ee05f87d8801f1394007400b80160cf2032c85d13362132005c00b06b22a0c03280230612217c05b8639000a018c36a80690fae046401c8ad3165202fc36388ff14e61dcc42386e50bce17c41ea84c3096e12e4049884d077e10d40b8816f00f5024e07e85b300a60ed42ac803d03d221541568a1305d901ee0ab814680cb2a0c07b8aa880c701e40bb40199506209a005caad000a006436a8007895202d40118377000e02bc42e4007895202d4036806900ca02dc1df82b70a661b2c1cc813f01b6002c0034019867a0d6403280f7016e01ec25684350a7214dc00c813f01d2051c0948bf700c6024a03dc023000a16cc08888ff0bd617c404b85590aae06f40dd884d093601ec27780d313c602ec36f82ad0ce9025e2d9884d06f6157c04b86c714e619c4140815b098903de62e80e38b56001203dc66f089630dc03d40cf87462b32054c0f701d204fc07140058046)) (q (ReplayFast.packedGroup 5 0x14402b81690f0a192c3268538802b268c183802080232a0c0088639002a209c50c800f80120014003800d014612a40074015800a00442d1807b002a001c0344015800a00240698015000e003405184a9123a026c237847101221db40198377012e11140418491073e0ebc2168031084213e40564011800a001c42e80030022209c2df8819002e204c40f885d000e01a401240179346001c42e800305920c1c00b40118012001c42e800d01460074008400f801e026c2388893089a015c3be4025801200141cf8007001a028c35384a908de11c404b8445085a13e403286c10a0202e2010c009000e12a4006891d0075005e004800709520034035806908a200ea008c009000e12a4006803701ca039c04b40078046001a007c009095602f2003c72f0046001c007809d000a004c53a817f0ede2c045c88af3050600441ec87390c2207ac5f98060801f003c00f4015801200140168864801f00240268810800f002403680070906217424788f301b202240454007800a001c00a86a70b5221541cf89eb09f601d4002839f0b521a9c05c800f0cd613fc216401580122174013884c800f001c0048c5d004e23ca003c017002a31740068855000e2044002839f0b4e00a400e8073015603941bb8059075e14ec210879101d9001e0048c5d004e20640ba8006802f268c40a80c30012268c00280d310f2169c00489a3000a039400e800d015e038c3de84b501a621e4363834d017100564d186dd02ba3174025881080270444004400f800a0e7c2d386a7017219a436180ed04a207ac0d540098046268c01e84551506217c0078045112200243ef87e3000a0e7c35388ff12ba03bc1fd8c6f07a9002600286a71506217c00780451122115442688550b4e0e7c00981310011004e0028a8310be003c022884d10aa0e7c2d3809d11222174033881100a6226404a80cd07e22b4c3b984c2801f1f5c04e8015001e29dc408400f934602740c284a3002a2a0c31c872700560394007884d15d613e4009884701fa01bc082804f1215004e05f809c801f268c072800d013a005c02e800f002602bc01280ca802b1f5c4d1885d013a00ac01c84a3030a01c44088309002a2134029811d01e6008407e8be105d500564d18029001a02740448015005e024c0688013008211d2038c029001a027400e80e50156029c050802f012e004c047406f800a268c01580710d120202032c123020a062a015c023000a268c541885f0d8200ac42e8079147900ae01189a3007a1cbc4d1802b00ca01bc184800500061ab442685a70d8221541cf80fb0a02001431c80b880df268c0bc806500cf001431c801d0006) (q (ReplayFast.packedGroup 3 0x1cbc4268855073e003400286a7083a1b1c05c400780060372000c00f0016004400b884718ba02dc0148001002a001a00bc01f003205d44094015886a022432a40118006017a003cc5d016e21340038854801f0014004800318ba00a400e80e500e602ac005800f018a02d432c80b700220ea4021401180060014203839701920f84031400f80120014072805b006a031c117400b9346000c005400d8daa000e0118002800f00140f680010091000e004806d000e01a400880030c7208240074003800e01a4004800710ba000c0088209001a028c254891d01362484237809111261db404b80150012029400384a9001a) (ReplayFast.packedGroup 2 0x231506217c003801f000218e45cf881110aa000c0068013000a007c00085a31812015412c841d150e2bcc53a8a73007e0cc40b68323013e15fc10840078012217c026801e8003000c000801f00aa3174003800b001202dc01480a9008d002e00480050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479641 : (runProg 6 (evenMask 217) (s2479641,get4 s2479641 0) p2479641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h29 h33 h58 h60 h64 h94 h107 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3972 u14 14) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R u101 Z1934 101),Z2794⟩,⟨⟨(R u7 Z305 7),(R Z4071 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1199,(R Z2195 u171 171),(R u121 Z2935 121)⟩,⟨Z512,Z1432,Z2394,Z3257⟩,⟨Z775,Z1729,(R Z2615 u179 179),Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1005,Z2011,Z2837⟩,⟨⟨(R u7 Z344 7),(R Z4106 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1226,Z2241,(R u121 Z2982 121)⟩,⟨Z573,(R u94 Z1544 94),Z2465,Z3310⟩,⟨Z803,(R (R Z1787 u3 3) u33 33),Z2651,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4013 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1073 u69 69) u93 93),Z2060,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),(R Z4132 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1325 94),(R u101 Z2313 101),(R u57 Z3106 57)⟩,⟨Z626,(R u29 Z1565 29),(R u57 Z2497 57),Z3385⟩,⟨Z891,Z1861,Z2677,Z3916⟩⟩,⟨⟨⟨Z184,(R Z4033 u26 26),Z184,Z184⟩,(R u7 Z1149 7),Z2145,(R u57 Z2919 57)⟩,⟨⟨Z479,Z4154,Z479,Z479⟩,Z1384,Z2361,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3495⟩,⟨Z912,(R u101 Z1892 101),(R u101 Z2740 101),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u101 Z1939 101),Z2802⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4077,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1205 u22 22),(R u60 Z2226 60),(R u121 Z2939 121)⟩,⟨Z525,(R Z1446 u124 124),Z2408,Z3261⟩,⟨(R Z780 u14 14),Z1749,Z2632,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3999 u22 22) u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1012,Z2033,Z2845⟩,⟨⟨(R u71 Z365 71),Z4112,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,Z2262,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z579,(R u94 (R Z1551 u93 93) 94),Z2477,Z3317⟩,⟨(R u1 Z814 1),(R Z1817 u107 107),(R u60 Z2656 60),Z3825⟩⟩,⟨⟨⟨Z155,(R Z4019 u26 26),Z155,Z155⟩,(R u94 Z1117 94),(R u57 Z2070 57),Z2889⟩,⟨⟨Z444,Z4138,Z444,Z444⟩,Z1341,Z2325,(R u57 Z3116 57)⟩,⟨(R (R Z651 u69 69) u93 93),Z1586,(R u121 Z2519 121),Z3415⟩,⟨Z897,Z1867,Z2685,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,(R u71 Z1165 71),Z2158,(R u57 Z2923 57)⟩,⟨⟨Z483,Z4160,Z483,Z483⟩,Z1389,Z2369,(R u94 Z3193 94)⟩,⟨(R u7 Z725 7),Z1641,Z2578,Z3506⟩,⟨Z917,(R u101 Z1899 101),Z2755,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3981 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2813⟩,⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1213,(R u60 Z2231 60),(R u121 Z2943 121)⟩,⟨Z546,(R (R (R u29 Z1472 29) u30 30) u157 157),(R Z2430 u107 107),Z3293⟩,⟨Z790,Z1754,Z2643,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4005 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,Z2051,Z2855⟩,⟨⟨(R u71 Z369 71),Z4118,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u29 Z1253 29) 57),(R (R Z2273 u107 107) u124 124),(R u57 Z3012 57)⟩,⟨Z591,(R u29 Z1556 29),Z2483,Z3322⟩,⟨(R u65 Z845 65),(R Z1842 u164 164),(R u60 Z2661 60),Z3896⟩⟩,⟨⟨⟨Z160,(R Z4024 u26 26),Z160,Z160⟩,Z1129,(R u121 Z2100 121),Z2896⟩,⟨⟨Z467,(R Z4142 u107 107),Z467,Z467⟩,(R (R Z1363 u28 28) u155 155),Z2341,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u94 Z695 94),Z1598,(R u121 Z2532 121),Z3430⟩,⟨Z903,(R u37 Z1873 37),(R Z2694 u124 124),Z3938⟩⟩,⟨⟨⟨Z284,Z4045,Z284,Z284⟩,(R u71 Z1172 71),Z2166,(R u57 Z2927 57)⟩,⟨Z491,Z1393,Z2373,Z3211⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2588,Z3613⟩,⟨(R Z938 u3 3),(R u37 Z1906 37),Z2770,(R (R Z3962 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R u101 (R u71 Z1988 71) 101),Z2830⟩,⟨⟨(R u7 Z340 7),Z4100,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1220,(R u60 Z2235 60),(R u121 Z2978 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R u94 Z1540 94),(R (R Z2456 u64 64) u176 176),Z3300⟩,⟨Z797,Z1761,Z2647,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4009 u22 22) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1050,Z2056,Z2859⟩,⟨⟨(R u1 Z389 1),Z4125,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1271 121),(R u37 Z2281 37),(R u121 Z3036 121)⟩,⟨Z597,Z1560,Z2487,Z3353⟩,⟨Z864,Z1848,Z2666,(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z179,(R Z4028 u26 26),Z179,Z179⟩,(R u7 Z1139 7),(R (R Z2138 u58 58) u170 170),Z2908⟩,⟨⟨Z473,Z4147,Z473,Z473⟩,Z1372,(R Z2353 u14 14),(R u121 Z3142 121)⟩,⟨Z705,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2560,Z3449⟩,⟨Z907,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2710 37),Z3943⟩⟩,⟨⟨⟨Z293,Z4067,Z293,Z293⟩,Z1182,Z2188,(R u121 Z2931 121)⟩,⟨Z499,Z1425,Z2382,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1724,Z2592,Z3644⟩,⟨Z947,(R u37 Z1911 37),Z2786,(R Z3968 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3973 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,Z958,(R u101 Z1936 101),Z2795⟩,⟨⟨(R u7 Z306 7),Z4072,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1200,Z2223,(R u121 Z2936 121)⟩,⟨(R Z515 u3 3),Z1434,Z2401,Z3258⟩,⟨Z776,Z1732,(R Z2616 u179 179),Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3993,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1006,Z2022,Z2839⟩,⟨⟨(R u71 Z361 71),Z4108,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1227,(R u60 Z2242 60),(R Z2998 u124 124)⟩,⟨Z574,(R u94 Z1545 94),Z2467,(R Z3311 u124 124)⟩,⟨Z805,(R (R Z1788 u3 3) u33 33),(R u60 Z2652 60),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4015 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1074 u69 69) u93 93),Z2061,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),Z4134,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 Z1326 94),(R u101 Z2316 101),(R u57 Z3110 57)⟩,⟨Z632,(R u29 Z1566 29),(R u57 Z2499 57),Z3386⟩,⟨Z892,Z1864,Z2679,Z3919⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,(R u71 Z1158 71),Z2148,(R u57 Z2920 57)⟩,⟨⟨Z480,Z4156,Z480,Z480⟩,Z1386,Z2362,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z716 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2568,Z3500⟩,⟨Z913,(R u101 Z1895 101),(R u101 Z2742 101),(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3978 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u101 Z1940 101),Z2806⟩,⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1206 u22 22),Z2227,(R u121 Z2940 121)⟩,⟨Z531,(R (R (R u29 Z1469 29) u30 30) u157 157),Z2411,Z3262⟩,⟨(R Z782 u14 14),Z1750,Z2637,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4000 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1017,Z2034,Z2847⟩,⟨⟨(R u71 Z366 71),Z4113,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u29 Z1248 29) 57),Z2264,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z581,Z1553,Z2478,Z3318⟩,⟨(R u1 Z823 1),Z1818,Z2657,Z3854⟩⟩,⟨⟨⟨Z157,(R Z4021 u26 26),Z157,Z157⟩,(R u94 Z1119 94),(R u57 Z2074 57),Z2890⟩,⟨⟨Z455,Z4139,Z455,Z455⟩,Z1355,Z2329,(R u57 Z3117 57)⟩,⟨(R u94 Z681 94),Z1588,(R u121 Z2523 121),Z3417⟩,⟨Z899,Z1868,Z2686,Z3928⟩⟩,⟨⟨⟨Z189,(R Z4042 u107 107),Z189,Z189⟩,(R u71 Z1167 71),Z2161,(R u57 Z2924 57)⟩,⟨⟨Z484,Z4163,Z484,Z484⟩,Z1390,Z2370,(R u94 Z3199 94)⟩,⟨(R u71 Z736 71),(R u94 Z1647 94),Z2579,Z3519⟩,⟨Z924,(R u101 Z1901 101),Z2758,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2817⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4088 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1215,Z2232,(R u121 Z2944 121)⟩,⟨Z547,(R u94 Z1537 94),(R Z2434 u107 107),Z3294⟩,⟨Z791,Z1755,Z2644,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4006 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,Z2052,Z2856⟩,⟨⟨(R u71 Z370 71),Z4120,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u29 Z1254 29) 57),(R (R Z2274 u107 107) u124 124),(R u57 Z3013 57)⟩,⟨Z593,(R u29 Z1557 29),Z2484,Z3323⟩,⟨(R u65 Z847 65),(R Z1843 u164 164),(R u60 Z2662 60),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z161,(R Z4025 u26 26),Z161,Z161⟩,(R u7 Z1132 7),(R Z2112 u107 107),Z2902⟩,⟨⟨Z469,(R Z4143 u107 107),Z469,Z469⟩,(R (R Z1364 u28 28) u155 155),Z2343,(R u121 Z3132 121)⟩,⟨(R u94 Z697 94),(R Z1603 u93 93),Z2537,Z3443⟩,⟨Z904,(R u37 Z1876 37),(R Z2698 u124 124),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z285,Z4046,Z285,Z285⟩,(R u71 Z1174 71),Z2167,(R u57 Z2928 57)⟩,⟨Z493,Z1421,Z2374,Z3231⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2589,Z3632⟩,⟨(R Z943 u3 3),(R u37 Z1907 37),(R Z2776 u22 22),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,(R u101 (R u71 Z1997 71) 101),Z2832⟩,⟨⟨(R u7 Z341 7),Z4102,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1221,(R u60 Z2237 60),(R u121 Z2979 121)⟩,⟨(R (R Z570 u28 28) u140 140),(R u94 Z1541 94),(R (R Z2458 u64 64) u176 176),Z3304⟩,⟨Z799,Z1763,Z2648,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,Z2057,Z2862⟩,⟨⟨(R u1 Z395 1),Z4128,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1276 121),(R u37 Z2285 37),(R u121 Z3038 121)⟩,⟨Z598,Z1562,Z2488,Z3359⟩,⟨Z868,Z1855,(R u60 Z2667 60),Z3906⟩⟩,⟨⟨⟨Z181,(R Z4029 u26 26),Z181,Z181⟩,(R u7 Z1141 7),(R (R Z2140 u58 58) u170 170),Z2909⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,Z1378,Z2356,(R u121 Z3143 121)⟩,⟨(R u7 Z707 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3469⟩,⟨Z908,(R u101 Z1889 101),(R u37 Z2712 37),Z3945⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4068,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1187,(R Z2191 u171 171),(R u121 Z2932 121)⟩,⟨Z500,Z1426,Z2383,(R (R Z3235 u64 64) u191 191)⟩,⟨Z758,Z1726,Z2593,Z3645⟩,⟨Z948,(R u37 Z1913 37),Z2790,(R Z3969 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,(R u101 Z1937 101),Z2797⟩,⟨⟨(R u7 Z315 7),Z4073,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1201,Z2224,(R u121 Z2937 121)⟩,⟨(R Z519 u3 3),Z1437,Z2404,Z3259⟩,⟨Z777,(R Z1734 u33 33),(R Z2618 u179 179),Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3994,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1008,Z2028,Z2841⟩,⟨⟨(R u71 Z362 71),Z4109,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1228,(R u60 Z2243 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z576,(R u94 Z1546 94),Z2472,(R Z3313 u124 124)⟩,⟨Z809,(R (R Z1791 u3 3) u33 33),Z2653,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4016 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1075 u69 69) u93 93),Z2064,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z436,Z4135,Z436,Z436⟩,(R u94 Z1331 94),(R u101 Z2320 101),(R u57 Z3111 57)⟩,⟨Z638,Z1584,(R u57 Z2503 57),Z3388⟩,⟨Z894,Z1865,Z2680,Z3920⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R u71 Z1161 71),Z2152,(R u57 Z2921 57)⟩,⟨⟨Z481,Z4157,Z481,Z481⟩,Z1387,Z2366,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z722 7),(R u94 Z1634 94),Z2573,Z3501⟩,⟨Z915,(R u101 Z1896 101),Z2748,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3979 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1941 101),Z2807⟩,⟨⟨(R u71 Z321 71),Z4080,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1209,Z2228,(R u121 Z2941 121)⟩,⟨(R Z541 u107 107),(R (R (R u29 Z1470 29) u30 30) u157 157),Z2412,Z3263⟩,⟨Z785,Z1752,Z2641,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4002 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z2035,Z2850⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1250 57),Z2267,(R u57 Z3010 57)⟩,⟨Z583,(R u29 Z1554 29),Z2479,Z3319⟩,⟨(R u65 Z840 65),Z1825,(R u60 Z2658 60),Z3866⟩⟩,⟨⟨⟨Z158,(R Z4022 u26 26),Z158,Z158⟩,(R u94 Z1120 94),(R u57 Z2076 57),Z2891⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4140 u107 107),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,Z1358,Z2332,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u94 Z686 94),Z1589,(R u121 Z2525 121),Z3424⟩,⟨Z901,Z1869,Z2689,Z3932⟩⟩,⟨⟨⟨Z190,Z4043,Z190,Z190⟩,(R u71 Z1169 71),Z2164,(R u57 Z2925 57)⟩,⟨⟨Z485,Z4164,Z485,Z485⟩,Z1391,Z2371,(R u94 Z3200 94)⟩,⟨(R u71 Z739 71),Z1657,Z2580,Z3522⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),Z2764,(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z997,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,Z1217,(R u60 Z2233 60),(R u121 Z2945 121)⟩,⟨Z548,(R u94 Z1538 94),Z2435,Z3298⟩,⟨Z795,Z1758,Z2645,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4007 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,Z2054,Z2857⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,(R u121 Z1265 121),Z2276,(R u57 Z3014 57)⟩,⟨Z595,Z1558,Z2485,Z3324⟩,⟨(R u65 Z849 65),(R Z1844 u164 164),(R u60 Z2664 60),Z3900⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4026 u26 26) u107 107),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1135 7),Z2117,Z2906⟩,⟨⟨Z470,(R Z4145 u107 107),Z470,Z470⟩,(R (R Z1365 u28 28) u155 155),Z2346,(R u121 Z3136 121)⟩,⟨(R u94 Z698 94),Z1606,Z2541,Z3445⟩,⟨Z905,(R u37 Z1879 37),(R u37 Z2703 37),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,(R u71 Z1175 71),Z2168,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z496,Z1422,Z2379,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1704 65) 101),Z2590,Z3633⟩,⟨Z944,(R u37 Z1908 37),Z2780,(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3989,Z35,Z35⟩,Z1003,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨(R u7 Z342 7),Z4103,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,(R u60 Z2239 60),(R u121 Z2980 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1542 94),(R (R Z2460 u64 64) u176 176),Z3305⟩,⟨Z801,Z1765,(R u60 Z2649 60),Z3756⟩⟩,⟨⟨⟨Z87,(R Z4011 u22 22),Z87,Z87⟩,Z1062,Z2058,Z2863⟩,⟨⟨(R u1 Z396 1),Z4129,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1277 121),(R u37 Z2291 37),(R u121 Z3040 121)⟩,⟨Z599,Z1563,(R u57 Z2490 57),Z3382⟩,⟨Z880,Z1858,Z2674,Z3910⟩⟩,⟨⟨⟨Z182,(R Z4030 u26 26),Z182,Z182⟩,(R u7 Z1146 7),(R (R Z2141 u58 58) u170 170),Z2910⟩,⟨⟨Z477,Z4151,Z477,Z477⟩,Z1379,Z2358,Z3158⟩,⟨(R u7 Z710 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3488⟩,⟨Z909,(R u101 Z1890 101),(R u101 Z2729 101),Z3947⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4069,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1189,(R Z2193 u171 171),(R u121 Z2933 121)⟩,⟨Z503,Z1428,Z2388,(R (R Z3236 u64 64) u191 191)⟩,⟨Z764,Z1727,Z2594,Z3647⟩,⟨Z950,(R u101 Z1932 101),Z2791,(R Z3970 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z3975 u14 14),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z969,(R u101 Z1938 101),Z2798⟩,⟨⟨(R u7 Z316 7),Z4075,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1202,Z2225,(R u121 Z2938 121)⟩,⟨Z522,(R Z1442 u124 124),Z2406,Z3260⟩,⟨Z778,(R Z1735 u33 33),(R Z2619 u179 179),Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1009,Z2029,Z2843⟩,⟨⟨(R u71 Z363 71),Z4110,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1229,Z2260,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z577,(R u94 (R Z1550 u93 93) 94),Z2475,(R Z3316 u124 124)⟩,⟨Z811,(R Z1813 u107 107),(R u60 Z2655 60),Z3824⟩⟩,⟨⟨⟨Z141,(R Z4017 u26 26),Z141,Z141⟩,(R u94 Z1107 94),(R u57 Z2067 57),Z2886⟩,⟨⟨Z440,Z4136,Z440,Z440⟩,Z1338,(R u101 Z2322 101),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R (R Z649 u69 69) u93 93),Z1585,(R u121 Z2516 121),Z3390⟩,⟨Z895,Z1866,Z2683,Z3922⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R u71 Z1163 71),Z2154,(R u57 Z2922 57)⟩,⟨⟨Z482,Z4158,Z482,Z482⟩,Z1388,Z2368,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),(R u94 Z1636 94),Z2577,Z3505⟩,⟨Z916,(R u101 Z1898 101),Z2753,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z994 u28 28) u148 148),Z1957,Z2811⟩,⟨⟨(R u71 Z327 71),Z4083,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,(R u60 Z2229 60),(R u121 Z2942 121)⟩,⟨(R Z545 u107 107),(R (R (R u29 Z1471 29) u30 30) u157 157),Z2418,Z3292⟩,⟨Z788,Z1753,Z2642,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4004 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z2048,Z2853⟩,⟨⟨(R u71 Z368 71),(R Z4116 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),(R (R Z2270 u107 107) u124 124),(R u57 Z3011 57)⟩,⟨Z587,(R u29 Z1555 29),Z2482,Z3321⟩,⟨(R u65 Z843 65),(R Z1839 u164 164),Z2659,Z3868⟩⟩,⟨⟨⟨Z159,(R Z4023 u26 26),Z159,Z159⟩,Z1125,(R u121 Z2096 121),Z2892⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4141 u107 107),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R (R Z1362 u28 28) u155 155),Z2335,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u94 Z694 94),Z1597,(R u121 Z2529 121),Z3427⟩,⟨Z902,Z1870,Z2692,Z3936⟩⟩,⟨⟨⟨Z192,Z4044,Z192,Z192⟩,(R u71 Z1171 71),Z2165,(R u57 Z2926 57)⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,Z1392,Z2372,Z3205⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),Z2583,Z3545⟩,⟨Z935,Z1905,Z2767,(R (R Z3961 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨(R u7 Z339 7),Z4096,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1219,Z2234,(R u121 Z2977 121)⟩,⟨Z555,(R u94 Z1539 94),Z2439,Z3299⟩,⟨Z796,Z1760,Z2646,Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4008 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1046 u5 5) u22 22),Z2055,Z2858⟩,⟨⟨Z387,Z4124,Z387,Z387⟩,(R u121 Z1270 121),(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨Z596,Z1559,Z2486,Z3328⟩,⟨Z859,Z1846,(R u60 Z2665 60),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z178,(R Z4027 u26 26),Z178,Z178⟩,(R u7 Z1137 7),Z2126,Z2907⟩,⟨⟨Z472,(R Z4146 u107 107),Z472,Z472⟩,(R (R Z1366 u28 28) u155 155),(R Z2351 u14 14),(R u121 Z3137 121)⟩,⟨Z700,Z1614,Z2548,Z3446⟩,⟨Z906,(R u37 Z1880 37),(R u37 Z2706 37),(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z288,Z4066,Z288,Z288⟩,Z1177,Z2169,(R u121 Z2930 121)⟩,⟨Z497,Z1423,Z2380,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1712,Z2591,Z3635⟩,⟨Z945,(R u37 Z1910 37),Z2783,(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3991 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1004,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨(R u7 Z343 7),Z4105,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1225,(R u60 Z2240 60),(R u121 Z2981 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R u94 Z1543 94),(R (R Z2461 u64 64) u176 176),Z3306⟩,⟨Z802,Z1773,Z2650,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4012 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1070 u69 69) u93 93),Z2059,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4130,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1317,(R u101 Z2304 101),Z3105⟩,⟨(R (R Z621 u5 5) u14 14),(R u29 Z1564 29),(R u57 Z2493 57),Z3384⟩,⟨(R (R Z889 u22 22) u26 26),Z1859,Z2676,Z3914⟩⟩,⟨⟨⟨Z183,(R Z4032 u26 26),Z183,Z183⟩,(R u7 Z1148 7),(R (R Z2143 u58 58) u170 170),Z2911⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,Z1381,Z2359,Z3166⟩,⟨(R u7 Z713 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3489⟩,⟨Z910,(R u101 Z1891 101),(R u101 Z2736 101),Z3948⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4070,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1191,(R Z2194 u171 171),(R u121 Z2934 121)⟩,⟨Z509,Z1431,Z2389,Z3251⟩,⟨Z768,Z1728,Z2613,Z3651⟩,⟨Z952,(R u101 Z1933 101),Z2792,(R Z3971 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
