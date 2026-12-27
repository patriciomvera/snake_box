import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1565726 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16040468655) (lf 123709890977949) (lf 3506487)) (node (lf 1204243) (lf 104466155389082) (lf 7047274537) (lf 3359083)) (node (lf 102815008792731) (lf 13423386756) (lf 13577312605488510992464) (lf 117659958689846)) (node (lf 1368103) (lf 1008921229187940496) (lf 17249067249) (lf 1368103))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 140202699612375) (lf 3375433)) (node (lf 85771907383428) (lf 69823350956063) (lf 15638012073) (lf 3252619)) (node (lf 10805829783) (lf 99135754527527676485877828) (lf 974931) (lf 131956428636256)) (node (lf 819750800968704162) (lf 103367511405016791359471638) (lf 3293443) (lf 819750800968704162))) (node (node (lf 756688309946753156) (lf 8855301943827497287824) (lf 8302034753247350751392) (lf 3473749)) (node (lf 118208171532435) (lf 105015911309471) (lf 892973) (lf 3506559)) (node (lf 53328528744465) (lf 1679437) (lf 2105561) (lf 53328528744465)) (node (lf 89464347826477860678565896) (lf 48934106505241) (lf 3326223) (lf 89464347826477860678565896))) (node (node (lf 11678236816) (lf 12752183446) (lf 61029942616103) (lf 3473761)) (node (lf 84626873552489231146975240) (lf 35737953509409) (lf 140203907735783) (lf 139648446742556)) (node (lf 106113677861009) (lf 62128917192781) (lf 69827243663455) (lf 106113677861009)) (node (lf 130303739125925) (lf 6376104027) (lf 3309861) (lf 130303739125925)))) (node (node (node (lf 10872832132) (lf 12819226791) (lf 69825498701915) (lf 3350935)) (node (lf 10403094675) (lf 483373) (lf 7584161865) (lf 3375473)) (node (lf 1286173) (lf 179226167279687) (lf 13577312604388730732592) (lf 139650191573046)) (node (lf 56628540153895) (lf 5839151123) (lf 141304358904001) (lf 56628540153895))) (node (node (lf 9740205143287027277828) (lf 132503030849705) (lf 1843297) (lf 3490121)) (node (lf 30238247673875) (lf 96111964126363120197550110) (lf 16040960235) (lf 3375485)) (node (lf 12819095707) (lf 119311039013001) (lf 1007667) (lf 12819095707)) (node (lf 1384489) (lf 122609976533143) (lf 3449251) (lf 1384489))) (node (node (lf 9887797121271134789636) (lf 1499191) (lf 9445746396616225063072) (lf 3408215)) (node (lf 963857191877664914) (lf 140200551833775) (lf 130307833036972) (lf 105563317338136)) (node (lf 87046200935750735069642768) (lf 7315497029) (lf 1040507) (lf 87046200935750735069642768)) (node (lf 1044931881915957412) (lf 53332287234073) (lf 3211543) (lf 1044931881915957412))) (node (node (lf 5435957257) (lf 35737953558569) (lf 108203214782563297027211302) (lf 3375461)) (node (lf 84628054252200188107210760) (lf 106115624206496) (lf 140203773452463) (lf 1409068)) (node (lf 6644097059) (lf 62128917192721) (lf 14093884496544902529086) (lf 6644097059)) (node (lf 792728653582860428) (lf 14967070875) (lf 3375401) (lf 792728653582860428)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 69825364451415) (lf 3473729)) (node (lf 1677893651) (lf 368669) (lf 16175145191) (lf 3482023)) (node (lf 720662262378037388) (lf 14362935495) (lf 141303419117745) (lf 131954281152576)) (node (lf 100616656707747) (lf 1531274456747098180) (lf 17248821441) (lf 100616656707747))) (node (node (lf 110510650499205) (lf 132503030833321) (lf 12986944728738600517664) (lf 3293515)) (node (lf 10256777031044749778962) (lf 106115691405471) (lf 7584194667) (lf 3473789)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 13651140118577370775602) (lf 14966841503)) (node (lf 31339370061863) (lf 999917878962077846) (lf 3178761) (lf 31339370061863))) (node (node (lf 112711552868493) (lf 93696104730989123407855654) (lf 7315726373) (lf 3539287)) (node (lf 13745439023113) (lf 9371810785588483047582) (lf 69826572574767) (lf 131951596797976)) (node (lf 106113677910169) (lf 14832738501) (lf 8523833451) (lf 106113677910169)) (node (lf 10994520702001000833058) (lf 14564384969) (lf 3375385) (lf 10994520702001000833058))) (node (node (lf 14026940557) (lf 1405158271937331240) (lf 130857454854342) (lf 3506533)) (node (lf 119307280507017) (lf 140750441808032) (lf 1144046262788341934) (lf 1572928)) (node (lf 1351717) (lf 114912724066449) (lf 141304358887615) (lf 1351717)) (node (lf 1062946280693858444) (lf 6510321755) (lf 3522857) (lf 1062946280693858444)))) (node (node (node (lf 13221666949) (lf 35737416572945) (lf 140202833862875) (lf 3211591)) (node (lf 86321931657363) (lf 35738356211759) (lf 15638257833) (lf 3424627)) (node (lf 4228128799) (lf 44535120453701) (lf 9445818464106941382832) (lf 123159664394326)) (node (lf 127005875314855) (lf 1531274456746983444) (lf 3195139) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 123710025179297) (lf 3342673)) (node (lf 100615985504407) (lf 140200686117047) (lf 7584194605) (lf 3383707)) (node (lf 53330676293663) (lf 1794253) (lf 7986798679) (lf 53330676293663)) (node (lf 89464347826477860678582308) (lf 5973401673) (lf 3211535) (lf 89464347826477860678582308))) (node (node (lf 148437157003280) (lf 93696104730988573316399126) (lf 1603338648525766692) (lf 3342687)) (node (lf 31338296188949) (lf 4362592305) (lf 13503521126143666995246) (lf 109961632350236)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 1007709) (lf 123705863938201)) (node (lf 1417261) (lf 123709622395033) (lf 3522841) (lf 1417261))) (node (node (lf 11879587985) (lf 12752216234) (lf 130857387475110) (lf 3424615)) (node (lf 972865490711134344) (lf 630853) (lf 62129856946225) (lf 1884262)) (node (lf 10773096719422698307588) (lf 132506252353737) (lf 140754603065534) (lf 10773096719422698307588)) (node (lf 7449468967) (lf 6510321693) (lf 3359031) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 11745452199) (lf 123709890863261) (lf 3522871)) (node (lf 1543675923) (lf 4362559533) (lf 62129454243913) (lf 3211631)) (node (lf 102814874558611) (lf 13691822212) (lf 13577312605488510992432) (lf 123157516910646)) (node (lf 30239321546787) (lf 712787) (lf 17249067233) (lf 30239321546787))) (node (node (lf 40133852209157) (lf 106114751783085) (lf 140202699579551) (lf 3408201)) (node (lf 85772108734596) (lf 69823216705591) (lf 1080992019110232232) (lf 3449251)) (node (lf 12819112095) (lf 99135754527523827993837576) (lf 974899) (lf 131956831289446)) (node (lf 1035923583082487970) (lf 122610110881991) (lf 3326211) (lf 1035923583082487970))) (node (node (lf 900803498022609028) (lf 3959873587) (lf 9445746397716005191840) (lf 3490133)) (node (lf 118209782145171) (lf 140200551866551) (lf 132507057873069) (lf 3539327)) (node (lf 53330676293657) (lf 5436448837) (lf 1908953) (lf 53330676293657)) (node (lf 92919941079177) (lf 6510288969) (lf 3522833) (lf 92919941079177))) (node (node (lf 1187857) (lf 12282282134) (lf 108203214782563847118798918) (lf 3490145)) (node (lf 84628054144109948558278664) (lf 11806208975238511067168) (lf 132507192058031) (lf 1376296)) (node (lf 123705863905425) (lf 62128917192777) (lf 69826975227967) (lf 123705863905425)) (node (lf 130303739125901) (lf 104576584825608357357961242) (lf 3211559) (lf 130303739125901)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 69825498701911) (lf 3375425)) (node (lf 10403111059) (lf 483357) (lf 7584161833) (lf 3408241)) (node (lf 88521223397525) (lf 179227241021511) (lf 141303419363565) (lf 109964048269376)) (node (lf 56628540137507) (lf 5570600981) (lf 141304358772929) (lf 56628540137507))) (node (node (lf 9740205152083120300036) (lf 132504104607919) (lf 53332690018385) (lf 3162443)) (node (lf 30238650343447) (lf 96114251522628260181950494) (lf 16040943787) (lf 3391869)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 811091) (lf 14966579355)) (node (lf 26940786663461) (lf 122060287959238) (lf 3482023) (lf 26940786663461))) (node (node (lf 95117487743109) (lf 34638441930791) (lf 843875) (lf 3424599)) (node (lf 963870386419851410) (lf 140200551833759) (lf 1957999) (lf 117657945423896)) (node (lf 88521357631641) (lf 14027432133) (lf 1007723) (lf 88521357631641)) (node (lf 1044928033423917192) (lf 123709622509769) (lf 3227927) (lf 1044928033423917192))) (node (node (lf 5436088337) (lf 35737953558553) (lf 131407277777063) (lf 3391845)) (node (lf 84628054252200188107194376) (lf 140750441922736) (lf 1144046262788374758) (lf 117659287601196)) (node (lf 11208532131) (lf 12396644407632368042000) (lf 14093884496544902398014) (lf 11208532131)) (node (lf 1062946280693907620) (lf 122060556427418) (lf 3408169) (lf 1062946280693907620)))) (node (node (node (lf 11074084997) (lf 35737416622121) (lf 69825364418591) (lf 3506497)) (node (lf 1946361877) (lf 1564735) (lf 132506789404873) (lf 3539313)) (node (lf 990879889489084564) (lf 15436677319) (lf 9445818464107210014896) (lf 117661166649416)) (node (lf 127004935774371) (lf 1531274456747098132) (lf 141303419248833) (lf 127004935774371))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 12986944728738332016672) (lf 3342667)) (node (lf 10256777044239291965458) (lf 140200686117051) (lf 7584194667) (lf 3506557)) (node (lf 1318945) (lf 8560262142083443769480) (lf 8523800679) (lf 1318945)) (node (lf 57727112241161) (lf 122060220711062) (lf 3227913) (lf 57727112241161))) (node (node (lf 95118293049477) (lf 93696104730989123407855638) (lf 7315431461) (lf 3359067)) (node (lf 31337759301653) (lf 9371806279240076607646) (lf 69826438324327) (lf 139648178307096)) (node (lf 123705863954585) (lf 15906480325) (lf 8523833435) (lf 123705863954585)) (node (lf 102816082665643) (lf 119311441666201) (lf 3408153) (lf 102816082665643))) (node (node (lf 10805715081) (lf 1531963) (lf 130857454854310) (lf 3539301)) (node (lf 720660063086346376) (lf 1613893) (lf 1144045712696983726) (lf 1638472)) (node (lf 2751766563) (lf 132506252353741) (lf 141304358756543) (lf 2751766563)) (node (lf 3288719399) (lf 761947) (lf 3195179) (lf 3288719399)))) (node (node (node (lf 13221798021) (lf 62126769446953) (lf 140202833862871) (lf 3227975)) (node (lf 86321931657349) (lf 35738356211743) (lf 16175145161) (lf 3473779)) (node (lf 6375612447) (lf 44535120437257) (lf 9445818463007429755056) (lf 126458199326806)) (node (lf 127005338427555) (lf 1761367) (lf 3227907) (lf 127005338427555))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 141302345490641) (lf 3375445)) (node (lf 118208171548823) (lf 140200686117039) (lf 7584194637) (lf 3408255)) (node (lf 53328528777241) (lf 1925325) (lf 7986798647) (lf 53328528777241)) (node (lf 89464347790445215167578120) (lf 5973401625) (lf 3244303) (lf 89464347790445215167578120))) (node (node (lf 1302673) (lf 105015642742935) (lf 1603340847549022244) (lf 3375457)) (node (lf 31337759285257) (lf 4362592289) (lf 13503584176538450182190) (lf 117658213859356)) (node (lf 106113677893777) (lf 1712209) (lf 893021) (lf 106113677893777)) (node (lf 97318390292645) (lf 15101272217) (lf 3195163) (lf 97318390292645))) (node (node (lf 14027071633) (lf 12752216218) (lf 1908841) (lf 3457383)) (node (lf 972865490711117960) (lf 565253) (lf 62129856913457) (lf 1966192)) (node (lf 95119098552483) (lf 123709085524113) (lf 140754602934462) (lf 95119098552483)) (node (lf 7449600047) (lf 6510321693) (lf 3408183) (lf 7449600047))))) (node (node (node (node (lf 1335429) (lf 12819226795) (lf 123160135155916) (lf 3277113)) (node (lf 3422724115) (lf 4362559517) (lf 62129454243881) (lf 3285391)) (node (lf 120409073885339) (lf 1630279) (lf 13577312605488510795824) (lf 126456051843126)) (node (lf 30239724216359) (lf 745555) (lf 17249067201) (lf 30239724216359))) (node (node (lf 22541666230281) (lf 132503030849709) (lf 1008928926708973726) (lf 3424585)) (node (lf 1237015) (lf 69823216672815) (lf 7449976939) (lf 3187075)) (node (lf 14966595743) (lf 99135754527527676485861384) (lf 1007715) (lf 139653412798566)) (node (lf 1035927981531660455) (lf 122610110881943) (lf 3350935) (lf 1035927981531660455))) (node (node (lf 900812294115631236) (lf 3691405347) (lf 9445746397716005126304) (lf 3539285)) (node (lf 118209782210711) (lf 140200551866543) (lf 132507057627309) (lf 1245208)) (node (lf 53330676293649) (lf 6241787981) (lf 17248887001) (lf 53330676293649)) (node (lf 128104447402149) (lf 6510288921) (lf 3277077) (lf 128104447402149))) (node (node (lf 2214731785) (lf 104465886920854) (lf 108203214782563847118798886) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 141300197744817) (lf 140203907735727) (lf 126455112319016)) (node (lf 123708011454617) (lf 53331750363153) (lf 69826438225983) (lf 123708011454617)) (node (lf 130304007577765) (lf 14967087323) (lf 3309863) (lf 130304007577765)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 53332690001951) (lf 3408193)) (node (lf 84672462880915) (lf 532525) (lf 7047028777) (lf 3441009)) (node (lf 121506840682651) (lf 179227241136199) (lf 132507192107217) (lf 117660629778496)) (node (lf 56628540203047) (lf 6241853509) (lf 17248952545) (lf 56628540203047))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 53332287299617) (lf 3195211)) (node (lf 47832447000599) (lf 106115691405495) (lf 130857723322538) (lf 3416479)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 811059) (lf 12819095703)) (node (lf 31338833174565) (lf 122060287959190) (lf 3514795) (lf 31338833174565))) (node (node (lf 95118293082253) (lf 31339772698647) (lf 876643) (lf 3473751)) (node (lf 1253401) (lf 7084410014100092207262) (lf 69826572574827) (lf 123155503644696)) (node (lf 106113677910173) (lf 14832771277) (lf 1007707) (lf 106113677910173)) (node (lf 1044931881915957384) (lf 15101272279) (lf 3277079) (lf 1044931881915957384))) (node (node (lf 5436219409) (lf 31339772715033) (lf 128108608413863) (lf 3424613)) (node (lf 88520954929289) (lf 140750441922720) (lf 1080995317913796782) (lf 1490998)) (node (lf 11476983971) (lf 12396716465226405969936) (lf 14093884496544365527102) (lf 11476983971)) (node (lf 1062946280693907596) (lf 1810525) (lf 3424553) (lf 1062946280693907596)))) (node (node (node (lf 13221568645) (lf 62126769446959) (lf 12913288357382577635358) (lf 3522881)) (node (lf 1677893637) (lf 35738356244535) (lf 132506789404841) (lf 3359091)) (node (lf 990879889489084556) (lf 15436792007) (lf 8892402629997261095088) (lf 131954818023496)) (node (lf 100617059377319) (lf 1531272257321074708) (lf 1157564758318907584) (lf 100617059377319))) (node (node (lf 110511187370117) (lf 132504104607917) (lf 12986944727638820388896) (lf 3178833)) (node (lf 100615582834835) (lf 106115691372719) (lf 893035) (lf 3539325)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 8523800663) (lf 35736342749209)) (node (lf 31338833158153) (lf 1777753) (lf 3178765) (lf 31338833158153))) (node (node (lf 112711552966797) (lf 93696104703966975552176150) (lf 1603340847951921220) (lf 3391835)) (node (lf 31338296188951) (lf 1581121) (lf 69826438324271) (lf 1277980)) (node (lf 123708011454623) (lf 15906611405) (lf 8523833403) (lf 123708011454623)) (node (lf 102815948431523) (lf 14564384921) (lf 3424537) (lf 102815948431523))) (node (node (lf 11879456905) (lf 105015911211163) (lf 127558852591782) (lf 3359079)) (node (lf 972865490711134356) (lf 598085) (lf 1974385) (lf 1753174)) (node (lf 3020234789) (lf 123709085556881) (lf 140203773386943) (lf 3020234789)) (node (lf 7449485359) (lf 6510321741) (lf 3178801) (lf 7449485359)))) (node (node (node (lf 7231862348606289805445) (lf 62126769446929) (lf 123710025162911) (lf 3260743)) (node (lf 85772108734610) (lf 69823350956087) (lf 16175145129) (lf 3506547)) (node (lf 4228112407) (lf 57729259970569) (lf 1007735) (lf 131955757547606)) (node (lf 127005875298467) (lf 103367511432038939215151174) (lf 3252619) (lf 127005875298467))) (node (node (lf 110512261177481) (lf 132503030800529) (lf 123709622460577) (lf 3391829)) (node (lf 118209782161559) (lf 140200686117023) (lf 7584194605) (lf 3441023)) (node (lf 53330676293661) (lf 1925339) (lf 7986667575) (lf 53330676293661)) (node (lf 89464347826474012186542088) (lf 53332287348809) (lf 3260687) (lf 89464347826474012186542088))) (node (node (lf 1433745) (lf 104465886920854) (lf 1603340847951675428) (lf 3408225)) (node (lf 31338296188937) (lf 4362543153) (lf 132507192090855) (lf 126454307012636)) (node (lf 123705863938193) (lf 53331750395977) (lf 208915397443676) (lf 123705863938193)) (node (lf 130304007577771) (lf 14564270233) (lf 3277083) (lf 130304007577771))) (node (node (lf 14027202705) (lf 104466155389082) (lf 7584161895) (lf 3506535)) (node (lf 10404224882845128286226) (lf 112713432342661) (lf 62129856716849) (lf 2080894)) (node (lf 95119098552453) (lf 132505178546321) (lf 1153061708313116862) (lf 95119098552453)) (node (lf 11879702695) (lf 761933) (lf 3424567) (lf 11879702695))))) (node (node (node (node (lf 1335443) (lf 16040452267) (lf 1826911) (lf 3277119)) (node (lf 10134659219) (lf 532539) (lf 57731273269289) (lf 3309935)) (node (lf 981871590655615122) (lf 56630687899719) (lf 13577312605488242360368) (lf 131953610063926)) (node (lf 56628003282983) (lf 679955) (lf 141304358904033) (lf 56628003282983))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 1144037465621479582) (lf 3457353)) (node (lf 17044108140563) (lf 69823216672799) (lf 109412288176133265261609002) (lf 3219847)) (node (lf 10671579287) (lf 119310502125705) (lf 1007699) (lf 10671579287)) (node (lf 1035927981531652258) (lf 119311441649815) (lf 3416479) (lf 1035927981531652258))) (node (node (lf 900812294652502148) (lf 3691405331) (lf 9445746397715736690848) (lf 3359063)) (node (lf 819742003801809042) (lf 140200551866527) (lf 131957302051020) (lf 100065759117336)) (node (lf 87045020344130017658339344) (lf 7315529805) (lf 17181769944) (lf 87045020344130017658339344)) (node (lf 792726454291169416) (lf 5973286937) (lf 3326229) (lf 792726454291169416))) (node (node (lf 3288473609) (lf 104465886920854) (lf 108203214755541699262988326) (lf 3539297)) (node (lf 84628054252196339615170568) (lf 141300197744801) (lf 140203773485287) (lf 131952670539816)) (node (lf 123708011454609) (lf 62127843385361) (lf 14093884496544902529118) (lf 123708011454609)) (node (lf 130303739076749) (lf 14832853147) (lf 3326247) (lf 130303739076749)))) (node (node (node (lf 2483200005) (lf 8781505959783715651750) (lf 69825498701855) (lf 3440961)) (node (lf 1220629) (lf 532509) (lf 62129453998121) (lf 3457393)) (node (lf 121506572230805) (lf 127008023060679) (lf 141303419363505) (lf 123158187999296)) (node (lf 10847144912193109418018) (lf 6241689621) (lf 17248952513) (lf 10847144912193109418018))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 12986944728738600517712) (lf 3244363)) (node (lf 47832446984211) (lf 106115691405487) (lf 1941613) (lf 3441021)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 679987) (lf 14966579351)) (node (lf 22542605918217) (lf 118761685827734) (lf 3547567) (lf 22542605918217))) (node (node (lf 112710479126669) (lf 93694038668630720082395158) (lf 811043) (lf 3490135)) (node (lf 18143619768341) (lf 9371810785588751483038) (lf 69826572574823) (lf 126454038577176)) (node (lf 123705863954589) (lf 15906513101) (lf 1007675) (lf 123705863954589)) (node (lf 1044931881915941000) (lf 123709622509721) (lf 3326231) (lf 1044931881915941000))) (node (node (lf 82209907429036952849055752) (lf 35737953443865) (lf 131407143297191) (lf 3457381)) (node (lf 119307817394327) (lf 1153027620231053472) (lf 1144046262788374702) (lf 1523770)) (node (lf 93469629776035) (lf 123709085556937) (lf 14093884494345342271550) (lf 93469629776035)) (node (lf 1062944631225090188) (lf 6510321755) (lf 3457321) (lf 1062944631225090188)))) (node (node (node (lf 11074183301) (lf 62125695672361) (lf 123710025195735) (lf 3547567)) (node (lf 10182728842672787832836) (lf 69823350956091) (lf 15638257865) (lf 3391859)) (node (lf 990879889489035404) (lf 1646665) (lf 9445818464107209818288) (lf 139651399532616)) (node (lf 127005338443943) (lf 1531274456344330260) (lf 3187075) (lf 127005338443943))) (node (node (lf 110512261111941) (lf 132503030833297) (lf 123710025212121) (lf 3211601)) (node (lf 118207768879251) (lf 106115691372703) (lf 925805) (lf 3359103)) (node (lf 53328528793625) (lf 181426532859980) (lf 8523800631) (lf 53328528793625)) (node (lf 89462576903014139050622984) (lf 6510288983) (lf 3162383) (lf 89462576903014139050622984))) (node (node (lf 385041) (lf 93696104730989123407757334) (lf 1603340847951921188) (lf 3318163)) (node (lf 18143619751945) (lf 4362592313) (lf 69826438291503) (lf 100066027552796)) (node (lf 88521223381137) (lf 14832738445) (lf 1007725) (lf 88521223381137)) (node (lf 129205167038635) (lf 15101272265) (lf 3473689) (lf 129205167038635))) (node (node (lf 14026940553) (lf 104466155389082) (lf 1071984270166769830) (lf 3408231)) (node (lf 972861642219094152) (lf 4899512325) (lf 62129856946257) (lf 1835104)) (node (lf 2751766533) (lf 132505178579089) (lf 140754603065566) (lf 2751766533)) (node (lf 4228243495) (lf 794717) (lf 3309873) (lf 4228243495)))) (node (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 140202833862815) (lf 3342663)) (node (lf 83572884127876) (lf 69823350956079) (lf 132506789159081) (lf 3539315)) (node (lf 6375596055) (lf 48933703852041) (lf 974947) (lf 139652339056726)) (node (lf 127005875364007) (lf 103367511432038939215151126) (lf 3260675) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 132504104607889) (lf 9445746397716005191888) (lf 3424597)) (node (lf 100615985488019) (lf 105015911309487) (lf 893005) (lf 3473791)) (node (lf 35736342700049) (lf 15705260236) (lf 2105577) (lf 35736342700049)) (node (lf 89464347826477860678582280) (lf 53332287348761) (lf 3293455) (lf 89464347826477860678582280))) (node (node (lf 1433759) (lf 12752183462) (lf 1892455) (lf 3440993)) (node (lf 48930482233353) (lf 4362477601) (lf 140203907735787) (lf 131951865233436)) (node (lf 123708011454621) (lf 62127843418185) (lf 2089087) (lf 123708011454621)) (node (lf 95119232770189) (lf 1008925627905540248) (lf 3178785) (lf 95119232770189))) (node (node (lf 7674638256168252833928) (lf 12550750362) (lf 7047274569) (lf 3539303)) (node (lf 87421711769747) (lf 13691846853) (lf 62129722499121) (lf 105565330604086)) (node (lf 94569074278532) (lf 132506252353681) (lf 140203706269886) (lf 94569074278532)) (node (lf 12819243183) (lf 761885) (lf 3473719) (lf 12819243183))))))
set_option maxRecDepth 524288 in
private def p1565726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167e2cf80008b47168c000450b8ae212a428584ee86330ef418c474d80b61d323fbc3c30fed1d1624087448c0f0eec3034847893e211a3e3c2430f8d125624a88488e9f1634410410f84061d3a044c10f0111224e15c858905dd2246267888f88961192446c41b0885222e18784708c0f0e0c056839e8b7b16f402c42a98c0e0aa22ccc5990001222601781c6910f0bd41914885814a0eba3c5c0790f1516c635c85b0844b08dc11280609107075413c475180761d42316c33709b218b435386829103101c1d5487f818a098243ec25f032a1d2a1abc35506ae07b243dc1d704f121e603187748823104c208877490ef15a42ae84cb095e145a43ac38b0721177e2ef8058863310bc18c839c828f01640a385df8b6e1a942ef42d380ba016c16947318d721cc2439c30f0761181e30380588b7b1a142de475186fa1d42438c04d022121be18183348927124c270851890db0c3c1d5486b8a4e15721c5c52b07161162434c3830725219e130825f01721e92432c30510ad218e42c825e90c3065412f485f8a32146c1aa84a9067d217600b80a090b7132c3b04859856e0ad4030485785e60caa42ac41b0755214e11c878685970b24165806090a302f407c484f87060e82274c19709d211ca426c17b03aa07a2425c17b032607540b74849832e138c2394847847a00f40e648458d5e1572421c5490ad521060268157022d20fe0cc84730ae2097a41ec199039a0c9c23a463d8d5a0bcc31e8390907702941d045b38d4216ca41cc3dd094200fc19a464b89c211c22d4c4310b52192a41bc71f0a7a1c2241ac3cd075920ce3a086a8906316542a346338c660cda417c1b70302099a416c44b09021fac40684568f13098c13082090f1120ae2a6854b0e6d20a632f8434904f0e0c1dc82f5072a1e3c22a482587ba128401f833090470fdc1c9482189360f5c2a3481f8a4e0e4a40ec0ab01521672405c2f51015206e056853d04a50ac61588277820209da40cc30708cd1e5e119822300c117d62fa80588bb3176422a466f8aba17663cb866e8bab1a8c2ea45af8b5e17622dcc5b900b1205e18385ef8896118a2d5c5ab0bdd205602c86350d4a16da2f6c6a30bd91fde04987f68edf1dbc21a473d83820b8c39e85ec90270d8c21a481183020c1423a480f8186098a317c62f066d1d5e3ab863c901b19ac2f5480b88961152404c0bd075d201e17a848908b920161e2814301c9200e1fc87fc9003116429583948ffb0f0c3fe47ff85ea1e023fec2f507311fee149825e8fef04ec3fb47f9878e1fde01380ea81db03b40e347f58322097a3f9c05503e11fc639e85d48d2b054c34a47ef817a098a3f6c53b031209423a6c05d04660b4c17742bd85d60bc415e874c8fd712040c481b88fd3062424381bc8c8f1ae4323408981120f9c08347e782c208e417742ab80b20aac303c5bd0d0a181a3f2c12500f201823f1c41707551f8605c80608fbf1cfc35447dd845201823edc19908e91f6611f822b00c11f5e1be80608c5701e410080608b2f165c31583368fab133c205856c8fa712a4277820d040e09e2394c537053a133c24287288fa304ac1f484268adf0e0c1cf456d8ade14742b647cf8a4614a42b547cd809a1f0a3e5c20b040207323e4c6af0c7f1a8c31f47c78a6e0a8c12947c5895e07b23e1c7bb00c21f0608082c104f51eee0e987ba8f7f133c28047bd8c5a0cda3ddc2bf04f1169e2d3863d07291ee616282c700c11ede20d857a8f6b075413f45a58b9e0cdc2d286328f230abc3c847b3881615aa3d8c22100c11ebe16182608f5b0afc030425d832a0afc12e47ab89421e8a1b7c36f08911ea615d82bd00c11e9e0e6816b039d1dde1fb84348ceb1ddc33a47a5832a01823d1c3dd0a8d1e8625785148f3f08c40e7479d8596098230ec6850c391e6e18783ae8f331d0c23347978d221ac23cac19104c51e4e15c85788f230ac4030478f8cde1a44320478d832a0ad4132478b83fe1e2609180608f0f089c03047858d1619ae356866a8f07073c0e6816b02fd0d2e199833106960c0a2d4c5a90cbd1e061c183948bb71a9c2ed476d8eda18f22f9c6a70be51dfe1bc83328cdb1a8c336477d8ace1dee35b865a8ef31cfc2f447778d721a222fcc5f90d7217423bac059066e16e4353862c8ee704bc2bd477184be098c09680c88edf184c331c6650cc51aae355876d8d5a19723b5c7490d151da635b86888cf31a8c33c46038b5e180a35bc6b90d6d1d9e13782e28ecb19e435186bc8ec7049c04580c68ec3101c2b3475f8d7a17f635185fc8ebb0e7c3adc6bd0eb31a8c32547578d5a174a3aac171039d1a560b180608c870ae432145b18d2a14c2015c059005616dc35285b08ea701340f8461f8c3e170602c85a50b811d46026807e8e9f05b40d3474d82b601823a5c15502ce0182321c2bd0476018401c87348b5b16b432147498d5a1aaa3a3c37f08891d1629d844b02ea062422b84650e8719a43a0c6b90ce91cfe35c85f88e7b1a8c307459d800201642cc86a70b71166e000859d0b351cee348866e8c2b16bc30a47398d5a18f239bc001066e166c350862e8e6b07340e7816b034d1cce1bf823d0a311cc62fc82528beb16dc35285f48e5f05740a780608e5b12540cc81cc8e570bd41c84729831209a4232852d04a11c9e29e80ad077e0e82135c26b0d89) (ReplayFast.packedGroup 6 0x95a4b6c5830a8d25ae04880950b3122ae28488ab064925a614d829904da180c2f881bd037e05dc0b98219103a16e448c825492cf22bc2678768918f1154463832092cb19dc4b1c7390721258609883ac92bf0a4c09982e892bb195432049158e82101c48a4121824209824a5c15b029a21644a5495b89321f6a4acc2b90af60e941304957811e03ea4aac29f05421dd24a9c4d1099a1dd24a8c011002e072a4a7c571041a0b3a485c90b0649241625b82f5091223ec06d89048eef12dc1b1880b0eee198c33843198cc60c641c8494d8aba1aac21745ef88fa14cc26785ee912311f444848178a6a133c40b41eb8462253428a81eb032a066425584f2929b08c40e4494b8f2e0baa219c363086524ce27e88950aa215a2300c6010bfa193c35e89328ebb097c1318293014a1d742b64949862a0f441894947874e11d24a2c76d072124ee2a8893a92870e0c1ce49418642118c49fc7410c4124f605280f883a323640e8493b8aa61dd249cc01f0422071a44ac369112924de03e81ce926b02b41df881b0a5e0e7a22dc52b08b524ce1cf85270f6524c629785210d4906be23f844b035d24be2038576891f0d8c24785068eaf1d5c402476782861d9a0d7c6490c9a19ac313865508b20c8c0d784669207118c33e86790c9e1af41ce80a38a4e244a04ec09d0006028a3c3c92d120621640a6878705d524b60ad823905e10e4e1c18393073a24ae39c864891870e7c46180e4925304ec072489d84de086c44e4915922a15da493c2870ddd249607c80f702ae0282491c67b0c212486104820b0af121f62908383070e119c2cc861906111e3e17a848d0ffa1e3c22e4855820609ea3eec23d0fb9209e43e82ee8ff70f3442a44f785ea112c1e38539060e209c3c0863b0c821d04313846309ee0c8230fc1810ff5186e184861b0c5d061e2328463030e187c184491f8caa17fa48ec8591237097c130819f0fc1246612282470b31245e1e285a90c0d241e1b183c7004e12dc48382f50a4a1154463832491bb09b429d818908ca132c46e8250922b132c23149138a6a102c2b348c98a6a191c35b839d1192159a0d0c47508e2082c0d040e7872a1d5c073491185ea123422a852b0721243e2c6837907ae1122446c583079a22323bec77d085d033e1dd83f70aba1aa435786b30c8e18fc33180cf0df92436061879a8f030eec3c048fb878a0fdc47d855c9217189c3204869877621a2484c3c506d205043bb48c1861e11c423a88c104160cf42774907878a12dc245802705ea2412067c3f7070614d42058823073e033c218490587ee0d8c2ae83250c4a1aba481c85905d9240637988ff892e1be247ec3c5104523ee357863f073107e60688254837307e40fa81b88c5b07d431648f98c5e113c2cd48f7833a11ca400c66b0e720bec0bb880091eb0a1c37848f3854615a2478c385072104de26a8568815704dc05580e891df009c19148ed85720982475c3fd0976157246cc44f11b123a632383a08d4b0944352825291cf04fc2d048e5804205dc0e048e3804a063c0df48e181220e5240ac81506d5237e28184cb09592376149857891b70a9c15285b891b305cc22b48d7804a04fc07548d5837200340df43ef87de10c21a2c34506860e621a4c34907310f8e1c283ef08120f8a469c119023615aa45cc2971171234626785330acd233e1c283ef072512c626684b10a05017e02f805b04811da63b48502919b0bc417682b70f2d232e1d38262918323041d748c9860a132c23848c5853e0a842d047f781260fe446287f6918f19ac31148c58ba61ce43fe484984de086c0a1884905c5230e32385d08f0b1e1428148c1818a109c1d548bf878a024c1fc8392917b08240d148bb8aaa1eca45cc555115d212630986630c1e18942ea826f109122de2388475041613ba45ac5670eb60e72459c2f508b122c61b2835d11411ece29a87b2915f14cc2678568915b168430d830a9157189434648a98312229e2258466914b189435e48a3892e11ca450c409081e1dd244fc025028203aa44ec027091e070244dc387072522663af8568912f12e4403489586c21dd2443c48d110d21260a183c5004e123c1b187f9064a0e3c21a47bd8d6e15a23d8c30f06591a960c286a48d731804203864f0c0d1ab640d860705261a9e203857a8d4b060c40e46a385ee0e62350c2170a111a7e2f6868c8d3b187c18640cb824e022c065469b809a07a234cc21509661dd234bc37f0b0e146a348c4e7095915ce224857308811a3e11787b083c7078c0f0801c8d0b0404160827c8d030b0c13c4665805e01fa111c223046609de3c8827700c1195e1f3827e8c8707b4261833e8c130aec32146078a7a181a285c20d0a15168e30485a28bcf18242f345cf8c12173a2e3c6090b8d0cde32b833680b3195c02c40018cae00022cfc6850b3d172e35085ca8c371a8430d46178d4e1ef22ccc6a70b3116de35285b680df185c03745f18c2e17c22e1c6a30b85189635186248b7f1ab42df45bb8d5a16ea327c6650c9d18a633286288cf71a4434746558d2219ea313c6910c4d129e35c84a687c71ae41f145318d3614c2329c69d0a6118c634f85308b871a6429845bf8d2e14c2253c681094d0f8e32983e28b7719541f143378c620cda037c5c300dd01662df80588b6f16dc02c45a18b760162000c5a10001)) (q (ReplayFast.packedGroup 6 0xe0c13880d901aa13e44114271877e0fdc138471180d200aa138c4310cb6197432387390ade034c43440e386a60c0a051c3830a72102c05184cf03021d72060c0c101c609c436240a3899e14d436380a30cf2029435e826105261f5230ec1cd007a218a302c6550d8d13fe2c685910e2113e6495856e86131c342c7871c84e309c437d858f061109c613886fd0b0a0c2616e86f084e30b742a4855f09ea0924250831703521bc413885910c0a1bdc30e83c507ee13e437a830907a212dc460855d0df21aa43a085ee8183038c36280c1042212843ce85850b1e164437d86fd09fe006c01b81cd03021e1c37a83d10d960c3c19847878a920e6c3be44ff81c61e742c286fd0b1e1bec2c886f70f0e0ed41e884ff0de91e1e36280e30f3a163c37d85910dee1614060817109420f141fb86fd0a9213e437a84b70aba1abc33688330df20c3c23a81c30695083e174820f02990ca635d87490ab9038e25082110a8e0f5c1e880e30f0e26a43ce892d04220bac1da86f50dee1ea419483f70dfa13e437d49a98f3a24b43c882ea934f196c323856e8f0f0b743c349a3833225223c3c0e30f0e1bc2071c0e30daa08444d149a5880e25d24d1c28f05161bc44d0c6ef117f0ab417540e38dda12842a383d107ae0ed436282110f3a1bd437b86d5070602b429e8093027622fc31d86450e7e191c2d7860701c6101c205801f0dfa07340c0857b05260acc12c899f84861bba4a6c2b904be0bbc0ca814c91b70aec41ac4e50af120ce25b87188e4314dc46d85b9081e15aa38cc44b08fa115a194c2eb05e20b4c0918061041208340e683290a3113e62a4840b09f113fe2a4840b07ee13e627f891309fa13e44a644ff8d761b043a486630aba13fc217470f87ee1c0e25b854910691b46299889081831b142508211039e00dc0e4899501821b442a383d707a20ca438186fb0dea1bdc28d8519095e082c09286fd0a92033a381c7190f3a066436786fa8da300dc368858f0df51bfe387858f0e41030625080c1042226540e481cf006e1b463ce8191032a018400486ff058210ae47a86ee81831b44215855f09421524060854707ae0f443be40c18b22128410881cf0392265438180c08efb1bdc37a84b7019d1c0e0c0819103261b2e2a487030a6e1bdc37c83f70d951c0e2a487030e0a0fdc29986cb899e12dc36388330ab9030601b80090a9216442af87a50dee1bb41fb853701821bd420580cf09f213fc3be40c18dda14dc2a4818107a203040cb84b70df21b2c2ae48358aba14cc36540c1834e0184060879a8f4b0654369c8590da51b462508211039e00dc0e489950da21bf42508211039e00dc0e489950b0a1c6638c879d84d61bc238cc191032a0b2c00486d38dfe0182368c6fd1242018409286f104d606444cf879c824b01843d482ef024a15ea367c51b0a32082c366c4a909e51b2e26786a90e821b1a051c40b099e1b1c33e86790c9e1af4051839e8857084425081c9039e265416e842a8d93090c15182588d8f112c23e8464885712843d286c7076a151c36489a10de216144bd858f106a1b4c36686d10a6e15241fb84b70aba10ac367830f0f3604bc1d546c9876a1b2c4bd86c907761c32365c6cb078a0eec38c46cb8d9a0edc36549a189421e9436383b50a8e01840cb86f10b0a25ec2c788350da61b3c36686d10a6e152425b83f70856157241ac3c50ded1e9601b81910f4a268400486c9017e0f141dd82610e1e1c34098883493432164130899f817e002237fc0bf04c11b1e1da86c70dfe25ec1e2870284d709ac376499d894200fc0e74995894200f40e747bf828609bc4ca4127824e032220cc4190af510ae358867b0d521adc23e84cf0f7e10ac2b3499b833a098a022c04501f1266607a801101f123ee00a830288770c3c44583ab08ea22dc105841d08760cec0308333065600c4181485d86f60cd2193c3ff10d105fe24c81990fb611cc131825f041a04b403081cb02fe02d405e8039062207341ee878b10ba03ea0e5c1c900ea072a0bfc49903321f6c12f8473041a098c096806102fe151c41f89970dde0c9c117884b03920734009803d0012030c1884327864e13bc2c688470daa1bdc37e86e90d8a1bcc26082f50126152447d4327867a12ac13f808b020d05fe13183a7064e1dc40e581cd0006001c117817e932f0a2c36a4327864e0c42481c945085d22d61838535077a102c48185250a5622d24cac027079203aa4c9c205041205ba4c8c81f0ab9263e2c482b905d526361ca852b08a923e622688f8931708e4113885900c2262605c82648faf02e407c414d82b60532315c2310fe505360a680608927124c4c287d682430ae417682eb024218aa4c3c41b0b0e15da4c2c4e10aee04c42bc49838fda06242968464930308440e6497f82660bba3f2c239044e16143d482ed0fca15ea4bec47d12cd1a6600980428977087425d869892f716442a3459d85761d2a0c1c185030616724bcc12f018d14be29d80ad07820c1c4bc83a10a5e14ac12a891f08cd25e629d86510c9a180c32a82550a5a119a4bbc4910c9524c6136893092eb050c4b9c3c507ee10c24b6c3d712d9217e48c85b880830f5c2c6837906560ccc00a804100e601d4487844707ca217a3bdc56b0ef610c24b8c4b502e61cda4b7c53b015a0c1c42747698ed215a23bcc1bf0ef2) (ReplayFast.packedGroup 6 0xb2428c4071893a151c03883cd076a035401b80d90996144c25786f50de61be417a830708fe112c46340d98dea1bf437986f905ea14d4183847f08962502038c49d0a8e0ed401b80710a360d6c36280c18de61bdc37c82f507ee11fc06084350cba197c39c86250ffa036c19240c185ea037406c859c80e300dc24e854701aa049c1ef831300860b2428c823d069e0e0402e805b00ee01c40e782e10182005c264833d080a045c13842e18f4e07340e7878303c20b8413080c300110b86167825b04fe1f441d94127824e144c28c834f0702017417041278592146c1d1805d0416049a1d1c4f306760e04170c0770e690b26254850d09e61b3c02e81278f961a640e44043893a163c2a3823b01aa00dc0938043079a1b1437e86f70a921bb429b86f305e20bac11e8293041a132c0a685690daa1aec0498739100508f62898519069e01ec1c04043806e0354093849d0476163c2a383df008612543a5858f05e1010e11d823d03920734009804300ba1ccc1bf84f30952146a11ec23b0d9e10f41bf82ef0412069c00280430f4d049e24e823b0b1e151c09383cd104e0c4442c895b05920dfc3678262824f127411d858f0a8e0f7c093823d074e0b24062895b05de097c367819500f60182164c23b056a216412d81cd08ea01dc28d86cd0a3108f613189a30765049e24e823b0b1e151c1d283a304c2098c4ad88590d9e01ec17840d5824e1bec06a82e1059200dc24e85470f3a1bcc37b83b5086608e43ea823d0df20fdc17a847f0896192c25785130a36132c03b81cf039a05c40c084590cd219c43a085ad08ca14841c8464b81aa00dc24e854708661be422586f308fe0bd416486f707ee0ed422a86710cda16b4357886b07210b8606a82e1024e1bea164c64b01aa0b22325c12701aa00dc3ce86f30df612742a38433079a08e411e86f90dea1f5434b847f089614e41838733095e132c405874308c518f61d0864f0ca5187617882eb057605322cec90b0ff913de3278670824f00dc37980d5024e1f9417582f105760acc0a68281932e1bba093c2f50d8a0f1c25b80d5006e1e74378828f0daa049c48286f705020f343fd854709320c4a140c3c709121bd4188838312b61be440584f70a720c1c33480d311d1049e24484b70a4a153c22a86ef05020b0c13d88550dee1edc093826088d30a4c2bd44338c96138418883a30aed0b8624e87e5131e236c178812500f601cc28c81cd0f4e13840d342c98fca0bac2ce82f085030d8c338866d0cc61a34284850105c2132c497843281ab1b1429f80d484e31bc4125c28f0da908e60ca82c904bd03562c185810b0a00dc3ce86f7107e1be437986fb078a11f43bb81430de10306117802f02fa073a04ec2610117022c13d4037813a00dc36284a10dfa25b437b83c5018216043c385470de20f4411e86f50ee6092c37c857b0a720352060c6fb013a00dc37e86c5018212841fb82390dea0f442a38585096e20fc37886f9089611f4125887f04be09840c0819500c200f4138855d0ed61acc2658663134a15fa138c51d0a4e09c41d5857f060a132c23486750a0509c61e283f7080e0ea44ba83310c7a197211cc6fb0d8a02741e283f7006e1bf41cd82390de2092c14083e50a3a09c406ac40701a90f9625b855c84e3153c2bf82710ddd0a0604e86c504961acc3318975013a101c1cd857f124e09c612f82610332065404584ed09560a02125c2c3124d08e61e28585057215ec12f84070332035429c86f8813b00dc36284a10f3a1bf413885850a8e0ed41e886f5049600f411c8787039a1bec0c086ed013a0fdc25b853d015a101c2bd829305661bbc121854f04b21f7c2ae424b8d8a00dc37e84a10f3a16142a383d10dea0ed4138809d0f521a9a04ec6ed0a7a035201bc5490d8a1dc401b825d0de900de01b86ed0a6e1e743b88429018212841e885470b1e0fdc37d84b70aba1aa435b885b0df21b2c125875c806f1dc4214855f0d8a12844d4809d006e0f9437a83d110621f7443f80c512c10f96362877104bb0f1427c4037894210a42af83c511ea1bbc27c85950dea0f4412e8037039e073400d8195066a0df4173c061058221fa12ec25d0186031400487a7032200f43d6825e84bb09741d6826105820184213803d06fa0ce4437409d93521dc436284a112fa26bc4d889ad0f4a18740ca817b0b1e10a42af885d07a2002406186d304c20eb402d82e70fa2109c04683e5013a013408a47a5894207244ca81910f4a00224d8c4a1006e073c0be89ac935f08b44d6c2890dd125f637789a90b1e03044be82ad04be26ae0cc86f893531dc436284a10a8e25ee1da83d112f5022e045812692f713e437a485d8852157c3be86fa8ee309c42af84a113521bdc3a783d712f6151c37c843b0332253c239825f04c60afc277812d0ee20cec0308003060600f442e494f833211cc12f8263025a253a138c4a10dee09c43ce49a981821bdc3a7897d8df624ae29984cf096e11f43ae850305261a2412f874103021b1a3b5c4b707ee140c3b5855c90b70c3c445885b0755218e187895a907b14cc14f84d70ad11dce250883d0a8d08f611e87dd05961dca3eac2cb00c21dce3b982608f0f12842c0854707a2236c11d8125092600f41be8995062a0cbc28d801b01c51d762a484b712f913e629a840b01a909c61eb897a81ab))) (q (q (ReplayFast.packedGroup 6 0x1a140e08225033a05bc065884b0df6019437141c183aa1ed40f3864303aa07b40ce816f02e2212c37d84570dc505b603280cb819607540f3822303da05b417882e90a1614fc23940cb829a0abc44140658f6a0dbc0f284af00ca125c23984a9067e0d3c44181d50f6a0cfc1ab84cb03ce190c10684ef01961cbc1eb85728197122c378821b0dee140c345876b0cd61494444406583ce05c40bd80050f6a07541b781e50c86115c257800700ca09e413f8293058a1ee41f080cb013e045c39788a70de1032e46d848b02e2055c08b808f0196223437986f707ee1e3a065c17101960c4423c84750a86132c07c801f0de2086c0e0869f0a050f861ab8405067e160c254857708f2106c188406591b6122c378886b0dda1bf437985490a6e0a7440387690cd219cc33684d1099a1adc30a85f10d5e210c17181c10aba23ac08d83e100ca1dd222bc4af03aa1a04156845709161bc443586f3100e19cc33685f10d1a227428186c509961fbc3914457892e1f4c239436f8f6a07540f3817b02e207b4108822310ba0dbc34086fb096e122c37e854904be0a4c0ff824100fa115c24b847308ea132c18787690d0714d437a4457896e001437988f5100e0cfc336868d11bd0dbe42e836f0df509de0ea81e703da1ed419f88830d2209da1b7c48b096e07540f381ed0446236c108845f000a1ed40b886ed11d2157c3488279067e0a4c3c587b9068201f41b785290a3a14942a6854b08ae185c334866d0d061cfc34682510a06061426d436f91ea125c23984cb0ae21dac37b840307ae0dba47ac4b706021bcc1ac880707da19ba474c1d503ce07b4111817b10ba017c13b888291b71bc413486ec91970eec46548d786aa0452465c383015a0e82460c293110522d63a086b70bde234418288809163080427748a78d8a1bcc42486f68f630f443d841e783ce220a44dc68f109922260f681e9095e05c422b487d8dfa13262a488af09921aea437c549115d21ae37d821b0dc504a6094878b03fe018403a80fa90bb075413c827f0252079c3da82250c8520fe2a487b2904f0b8c0a186c48e470c4423c41e783aa1ed402a804d067e1e443dc827f02521f0c1688993041a079c256464383da131432146e78df622bc37c427783fe09da372c6e50902122c39146e58dce11f4372427784460b420cdc4b708b905b60b5816d03361a6c13b47b5820a1ed2400c09510012066048889a902f0acc13c4785899e1e12405c519069e144a401c05303e1159e2b581fb0acd1fee0a0802501d11fc639c874913211f7e11d82f08fab074c0f447d1820a09ea2efc04d03d9036606c85468293177c0a447ad901a201a3d2c44b0a6e062424084670cfe19e430186bd0f0f1f3c3f645f981d217e412b4781831214ec01389690f011e0e13d820504fd1e060c4853b004e180c2f887ed04ae1fa40df824502ee0864109881c89bb075c26184dd09591df61ed810c87d704141f540a3876e028a3bbc489120d10ee1e5843a8ee714ac43e46a584da1a92241c4830eed194e29c86528ee314f449a474b8a76260a069c3c101a51cd623e88168e5b0ee44b7462b898a18aa020c49b00811bfe13788d6820f09b4083450d845e1432369c47f10151b2629b86c88d9f162446d4553819a1e721f1c55307c513fe27f86fe8d9b05b40d146cb90361a663018630840b0814168467d83a609e233ac44b07060c1c1dc82f508ce25741ca465387720c1c1c1844b08fe0bd422c86690ce2191c31485ad07420c8c1ca80a5003e023c07b41eb830207aa325c9630c45186e24e85468b3b075c13f450f815a0efc49441db8fe20392086c49d0b1a151a083c189090e14ba025c6f304e21bd2009c60f05c5000e02580030036004c0ed81e104f601fc1ac810d020d0ab6156825e8a1b05f444444f98816102430d44c98cd620ca21ec85910fe01821b2c195057e097a0d8c36503610e9e485839083631bcc4bd843d074e1b8c264890112560fdc0d8870289930e9c21e86f30dc610a427a855f0a920fdc3be88c10df21c0c0d8892a887b033401b86f2879300bc0e743a7819a0e8c01b83650de50e9617582ed044e05321d1c6ed04da1b8a1b2c3c90a922412138c483099e22d2060c093100501c60c984728087010c3ce86c500e2163406a803701821bdc37a86fd0de60f2427c41eb88fe229a060c0d50dfa010c06082d70de1030601b86f300e2163437b86c5078e152402180d507ee030435d86c10e92198c2ae84af0de20fdc24e814312ea0a3421a84070dd20d6c11881eb0a2a05f40bd800901860e8c13183ad08de2522060c49d06ca132c13886c50a9201c401b86f90a66135c269856b0b1a0f1c45880c086cb15240388043093a15a4299836504e21be21d1c0c307650d96299850f0df212740cc872d0392004c378880f001205ec170c28d0dd10b2623f844b116509c60cc8472849b0d940a28434847b11fc2258818824f0d9419240db849a119a038c04300e21e72069c44b08fe0bd44b784f708b101c6038849d0a8e0ed406a803701b21f7406d80dd03021b1437c86f50dfa1bcc17a847f089614cc18380d308cd0376131812d04bd034e33b867d0e72193c3c080d3109d036e18987dd018a21fc09883b280e312742a38043006e01c43ce80d992b60664465831080e3127406a803701b20d6c03840d98a36) (ReplayFast.packedGroup 6 0x10ac170828f0f321b52101c69f0de61bd417a83f708160e0c18c83910eda20da0f3c7c9026202f4404830f10e209841d68293080e023c37983f710861ff42d686c082631b8c3e4813110fa20c40f3842b05c20a3c10187bb0daa0b04380488d86fa0cca43ec7c9026221f424d86f90df6028c37a4889843624aa43ec7c90262079e34f81e70df121d603187c290e302f407b80f500e61e22437c35b08690fbe20483ee90bb08f449f832281070e2404183a0909b05ec34781c68b4f0bd42d345318caa14c241bc40b106d04f60f5826281ff1bd437986d5081604f2046c0ff0119012e02586fa908f0a1436a414b8066052c110817d032a071a41ec7dd039d052e019809b0e1203cc0a580608e1300e40ab80f28b53052c38444d38ad220f426988a08ac314942b08464827b0c1c09e83f90b5220a20f3c6f503ce1bca41bc3f7106d1b3617a81ae8acf098c45e8260840709e412f82030d99051e2b38431085e234c0358146906f210c16d84308e031c04030482d820621c403048298816250a40bc1730b3516862d088c504260b8a141c6ef05061ba2406c2f50cd61ce443a87fc827304e42184803928a204a3e9c40b11761d6c2b747c987aa1bf437b83dd076a1bc437a86f308160fdc18c883f05260b6c1308431014a269a18cc3830d761b0439c864f06311ef604c87b58136002200ac52105e600541c883330c7e0d6c41446838d061bf23d9c10301191e163c2857a8f331c043e1478f833209923c2c42300c11d460cc898b03990d461a884048e4b05840a880608e4710842bb4719816e03da33fc4b70cfd02ee07a80fb017600e4030470982ae0182383c4970e0b0f542a34701846e055c3a846e58596219a236c3d508d91a7e1db83c30e251a46165891a8d0b00ec030448f8436123a33fc4890bb119be29082f507860e42300c8370a6e14d438045e18066266407b878b002e071a2e5c1990fdd15ce19d83031071148e24c84a10625141e0cc849912b620c424a831101ba211c03044f18a3e1234459446d8fde11b440444eb8b1a12442a34131817a0ebc18987ef04c20eb4104813103460184003800500762492216c42d0a6614d438d44c986b6145a256c69d0645083e1fb820e88df0b2c2bd85790846115e272806088770c4c1d5443792962332090c1210f2510b639285390e3d0fae212857a87c325e41d543a5826204b41d6433580620bf41b88334873b1cec22a420f841e23f21b7c07700fa07321abc40107d50d5624d8546865f251c13142e98a8e125c21d42d1901a1162157c5cb016509de2d7861504c6097c052829301d20b8c00f898083df102c300417983de0b8a000c0010bc205e212bc307073907560c081d4849f0624448422385ea12dc1c8820f8f9215720f7c9230a0d079e17a838308160c1c0d7839c83cb02d413141d5815a09020e0c189048106960be8802833b102c3d9895f086105b622583070f321b4a0b5c3f70cde1b4a094c92d0f220e92072c0dd06ca0182065c3d7079a0c4202ec05f10961b8c02f80cb02da070426286fb00ba1bc2071c8db0dc5027e08e80e480eb1e1438c405f83aa079c0b6805f0d0a022446080748113089426281ec80eb079c0ea805f0d0201d40b886fb03d20844127407583ca1bea02fc16d067607540f3805f0446205c0f681e9095e13140b884eb00ea0a4c04482570e0d022637d86f90dfa133c38c853b0a921ef4334407583aa079c11181e902d6083a02fc16d03aa079c02f888300ea1e2c044817b113607bc08088d68113017c3714075909a1b8a02fc05f10ba1bea02fc1d503ce06740d286f904361bb402f86fd053a1d7202fc0050f6a07540f3819d0df20694376853b0312112c0b6817103de0d3c1aa80e3095e06a427a81e900be086c46d86e5000e09e413f82930f161ee408b8075011e027c04486f707ee04a437983dd065a0c14233867f0cee1d0430a87f10d120b8c2168508833b236c378821b055d05b63da81d503ce0cfc441827f020205b40f781ed095a05c41088223044a07fc0ce827709e21a0446d86fb055f1be437684b7105909de0b681d504fe04040328276833b075413f810103ce226c371416d83ce07540b6819d034b05c40f482230de106760b686f1033a12bc0ea88830526205c06581a484af1c142648708834b069438c86f8834b19a435b86f910de1bf20cec7b5067e130c37d416d8f6a0cfc26186fb03ce075413f8101113605b4371416f8e7e09020b6c1e703aa09fc080889b11060a4c10d816d033a05bc4c981a50d02093e37c875d0df9079643e86f8833b07540b6821b05aa12bc441829302e21be443e868111b620b4376416d8f6a0cfc261805d91060a4c02e81d504f21ee40f387b503ca05b40f4816f04fe0b1c0c0807d00ea01e400280e308be095c09486f312021ec40ce832f066a109423785410aed04a625b821b091604a437b83c306c6142434587390cd62442094c2690b06022408b8355067e12a42bb843708361bd4094853d0d8a009c0568778811300140038089049d095e002800707da0fdc08b86f7049f027c1ed85728337122c0bb82fb0335090612b8523049d079603286ec80bb032c42581e703aa01740b681e902de07f4120405d80ca032c02e805b05a2220a0e0c1e703aa07bc0b5836e833b0f5c24b833482db05ac0b6406583aa)) (q (ReplayFast.packedGroup 6 0xa1c207828f09aa1b8c27a85490d8a0f141fb81430ef6102c2078409086a135c305860d0c1e1adc39c87490baa17b42b488190aba0d1c15780570372123409b44d78d8a0f140a183f70dc613d423244d58cce1854413821904260f8a269c5490c16183435b87490ad2157426587a089071b140a183f709ea0f14232c82700da084c1b642af878a0fdc15743698a92182c30686b70e9221da101c5490ef610241b484b70652080a157c3ef086a0db425f84b500d218bc15780e887c70fdc2a483c50b72176c1b6865b0cba1ce43a488190aba03f425f84b507c61dd21b6c5c10c720fdc2a483ef086a09a43ba836d096a01e617a80790ab909a625f8269108905161fb8549096e122c2ae876b0d6615943318974827304e40a2445b8bd217ac39f88010809076e0ed82e288771a9420285290e4110c60a1889f0432004e2ea801286d308741b4876f05c50c6e1e2843507de182c306860f0d6e1ce42ea83c501d60e6440f8345063506160c281b701a20902202c9190d490d864508775127610c41c285bb0cb90c6e18d8203026d0d0e246880c84d30d0c1a38268826f0db431b86350c2e16dc2a88136831b063437c41478df606a4435826f02860f143b388490c16183430986f30d6e1ce433183ef086a10c41ad836106d2102c0a382030dea1be4480852707a20c3c42b839083ef07dc23242038ad2080c2b543f58f8608dc3a943b189aa18ba010c02101d50e7624c80d8828f12140a3421f8bea087a1a8c3f506c210d2101c40f12a505160a2856883cf03ac49c82e280971bf402586f682d705ac2b440db860e11fc22585bf0c7a19dc06d40b7889614c204dc1e70db5012e02586f080f309a4357404b80960e7404d83b707860a3c03c86f50daa0b8405b86f281370a3c03c83f70a92012c1ce8523053a026c37a840b0706080c41f877b0d7604cc39c86f3104600fc4ab409b80f21b54025839d05c2026c05bc7ab007e12842ca823101ee1e9c0be83510011026e0258079073a1b541708927016e017437980090066026c0be80ff01ee04cc12886fb09061be21a8c0990e3109a6336863f08b60e42128c499106104e62078138828b0b8c21a81f509ad01b60a282e300da10d2110c2210fa901e603c86f6816309a414e80b10ad9081613f812d0409077e088811300aa077c32b840480f301e43784229814a0eb203cc0790dc5061e24482f50c960c8203cc28f00f105e61e18812828f133c10d840b081e0b8c0bc860b06c60da41b087410d6e061c29284d2816315841a885290fd901e636a852300f2102c37a81470762101c06686f9016221b437940b187ee1524134829d078608a42fd865d049a02c42ae86af0c7e19b448840b18816103c20484b5097e228431981850b9e0944120824701610ec6207840704d20a74066854907ee10ec18b8481076217ec2ff87490caa157445484b5097e13e221dc45f080e10ea1a8c4cf090a22bc2b087650e9501e6291829d028e1674288807907ee210c35d86c10e72193c33186f90df61bd424883b707060d44217839110520d6c432407984d20a7422f8079062a18ec32d86fb0dea0fdc1db838306a210bc1c8849b06b6215a288c5230b3a0a740a380cd0b3e15241fb88430d761d24146855d050e12bc37780b70df21bec374849100ba002402982290de60c3c383803500360ccc28881f084530f0c24682288b3f09a414e88430f4a1b0c1828603110a07021a8c3b706a1167614e854907ee210c35d874907c915862fe86bd0bfe19540c484850ac222ba2b6c29d099e15b436186bf0c061954394455b8206167419f452380961bb2283c189111d135e0368059126617dc10f4467853a120422587ed0e96135c3f581310432217a1d8c44b090206241cd87ed0382091c05280b107621724182891908ce1d0c098401b8696006c198413182ee04c223cc6b70e7e0c3c43980a50482094c0c085290ad2132c23c40b7813202da23bc1890479051e37b86f1028e012c1ea83dd051e0ed436b86db0db20a741014147828e1bda1f3c55b0721051e1ee83d502120ed402580cd073a1c343858383081615241fb8319028e197439c872a873b0f741ea83b50dda1bd41a8c29d04061bca05bc0b70f650bee2a488eb12a508a617a8739101a1ff41c8817302ee0e1c2cf85c5012d080e20583f7063220fa0e4c6410a4a0e720b5c4cb030211da098c2fb08b103fe0298117022200741f3835080f31cfc35b878680971bf437887c9026201e402586f681ef12743cf40798dba141a025c1310f921be4025801f006600e401f83130de620241e1816b01fd012e09887c900f20c5402587ab09422094418834b0666006c288899c80971bd41db86f90de6012c07f8653093a03dc0b880b9107901e605e880901f2148c1898789075a016c03c807b084e073c41c833900360c0a0b5c7c90262080c36f80a5016a02e403083650dde0a5c0b5883108f61f4c38d87130e3a0bd41b188b9114a0c920b5c3650dde0a5c2aa8195093a08a40e487d30e361c4c004817b02d6130437546df8f2a1ef43c480f48d3f127434f40f781ee1e543de46dd833202f4407878f0f2a1784004420390e20264101469f8fba0732215c49f1119080e05e88710f2a1ed2025c04b0df104c637b81310de1079e36e86df04e21b62098c1e70f9204c410184971062) (ReplayFast.packedGroup 6 0x25544a984b1089a1a2434584a70cd60742014c4b70aba1ad435786b10be218fc336867b11aa06fc2848029063e244205fc025004e205205dc4010806156a058c6e301761bec37c80b10dd901d6242807481771b8c37c88890df5023605f808c80cb0b5403280cd04de1b8c02186fb006e1bcc2a980bb09320664239825f09960a4c25b8489036902ee16a80650df2033413786e300861bec0a3855280cb015c16b8065035609ac2af83db09d6038c24c86fb096e152405d86f3007e064c0e684730422132c3e584ef0ad21a5419d86bf01f619ec4a8850506060d6c41c419387b6065c0c9869503b603ea05dc05707b6126427586fb096e0c5c24481b5099611c42398311032e064c34a81db017506d62a482dd0ed106ae0da80e300ae1df437d86f905ae06aa0dac06504d5038e03282d501c501f601c80fa80cb019436280570abe0b540da819907b61df42e5895b02fe126418881590f4600fc45180fb129e0734458895101ca01f42b9413d8e8204f20dac6f900ae1b14032877d05ae06ac37d40658d8a0b5c0da86e300ca015c1ed84eb08be152437986fb10d6240424584b70ed2132c45188f7033e076c0dc406580ae0f6c275828d0dd2019437a80bd03e7266c43881db8f7a092a032c3b90a920e0c14786d50df6088c1f6892700ca1ef442087c2836b1be402b82d7036a1bcc0d5874f0df506d636283170626015c1ed88090dc6121c37a82f507720c1c32981b5035a21720dcc3d90d2a03d407d80b90d0906de24f877e835711f425b854905ba259a0c2c3830772095a0a3c2dd125504de1f386d281fb11fc33a40d1896e1b4a03ac175097201d202bc0570ded029e1a9801c811704fc2dc40678122029c0ed405785aa157c02586c5078a050c1fb854900da022c147828d0ef61b5449382e10816103c20486f500ae1b8c0f986fb093a08c40c286ed00ce150409b886f0361015e2af82d507ee152402586c502860f14045877b08161bd4207840700da249c02b8147036e1bb406883d1075a1d8c102827a81a30fdc16a855f00961b141e2814300da03f421a85490ef6102402b86f3004e09341ae80d1104e084c0d585f902ee05cc40e41b78a920b84493828f0daa0f140a183f702e21f0c1fa8063095e05dc0b981b681170b542af804b00da1b141fb805702e20a4c14b829d0dde1bb412f8261030206e437183650fea066437c87030df61274045887f01861f7403083c9001106e614e86ed05260984052825f03020a8414f854905b20f141fb8173037225ac2dc87fb004a174c2eb87490b56157422881be83730f141fb81b880db01b436241f387ee152410188eb0d560d420dbc55d0d6a1abc30a863f036e16820dcc8050ba61ce43f88453073106de40c859a80af157c16a80568363152428c851b099612bc194856882731d6c3e740fd82860f1432d86670e7e1adc30a85af0ece008407e40d1878a182c30780d10baa008207ec219042610ea010c0950041034635b873f0d4a10ec2948247048a15a42cd83b080af012c362805700db06c413786fb00861b8a02bc3f700961b140a1805705260a7414b82a1053e1bb4377806d04c2097c1b280a50302066437c87030df606e433385af100a024c17086d510ea0f8a036c6c50dc601b414b829d0dda0a7c150829307ee15240a183c50cb6199c32e86470b5e17c439c87491032157414782d901a21bd409c81b70ff623ac25985bd06c2177407e40d1878a0342036c06d0df621ac0a241b989ea050c1e2897508161bd443f806100c60db2036c29d0dda0a5c377829f0542050c1e2806c81a3102c1c18869073e0344052882e836f1bb40a183c5073604e43fd83e28273029405982670b9a06042de8025036d01b627a82e1051e1b5443a836c80af0fdc2a4804b0d8a050c1e2877b051a102420786e900da015c0d48137086a0d6c13482030df61274118851b06d212bc1948138826f152432d86670cba1adc30a87490ad2209c2ae84cb042212bc25d86fb093a144a02bc6c5124e0fdc3718147037204dc02b86ec826f04dc0dcc6c507ee051c27a8549050e0f140a1877b081e0a3c32d86670d6e18542b4882703ea08641f141378d8a0fdc0a38549078a050c3bd828d0dd20a3c36a840f086a0d6c24183690f820892036c54900961b141e283f702861dec20586f5051e1b54493828d0dd2165409b849d030a1bb42a080678dd208c40d484f500ba152436281430ef6102c37a840f00da196c333865d0d6e18542d787490ad2209c2ae81f5095e087c03380eb01d2023c05287b3034a0022036c231035213d42a4877b081e1024203843506b6134c413806d0272087c36181f30c0608a41204185893a06a427a854902861dec2078365030a196c33386b70c2a15a441381f5043e018c173418586ca08c40d4854902861dec204843506b6134c09c86c30d7609dc3a481990aba12bc28a84f303ae177c3e141378a921b141e283f702861dec20784090dc604dc02b865b0cce197439f86b70c2a1ce43a48569104e157410c8213094a10ec3ba80950691015e27a85490d8a0f141fb81430ef6103c20484350372182c306860f0e7e1d0435b866b0e9217b42b4855d094a0d1c19b868708ce18b426c8057030a0c6a0dcc6c5078a050c1fb84f50a921dec2078464826f1b8c27a85490d8a0f141fb81430ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x19601e842a80bf14e411e40578b1e1f7a023c91904a500a61c187ff011618ea011c05f00ce00a402b858d0046011c37686f9051e1b5424a872f00ca0f3449382e109ba02a4223844306e601aa054c72f083a105c030833f06fe100c224406b88020cfa032c05700ca0a7414786d5005212543978549093a163437a806b06220de448782e107da08c40d8406b815a11c405884cb1132032a023c06b0df1008e02f80bf08be019c2a48029093a015c3be858d00ca157c376829d051e1b54146892705c208c40618023008e0de428d8519098a130c279833f041a1f42011c2310896117c0d486f5062a0e0c3658245048e008c3798379065606dc28d84c511f5008e1dd847f01a6008c05440c3876a0f5c1e686f30dea11fc06980a902e2007c07b40478dda0a7422f806500ae157c16a831307560ebc023841d0ec61e0c37740238046000205fc02900ae1d3c08686f3076a0f3417a86f50706022c31d8669026d022e1838647107604f2035c49d0b1a1d3c06c405f8df612dc2a4806b00be00a403280570abe1be424c80bf0dda0a7404586c30d761b0430187390cd61d2432788eb0aba0fcc06180cb0dea037417486f281bb0f1c17a8489131a1154048809511f1032e1c183bb015a090440883a08187032c1e6847503aa1bd205fc4990abe0b540bf81990fb6097c06e8473019608342a384ef059e018428584ab051a1ba43e6822f03d901ae05f805f80be00a402b86c50df20f6c14782e10daa249c0ac884b00d5017e014805700be249a045c6ed053a00a406186f909320a3c36a828d096e152403285691086132c26684d1080e0384475855d07da0fcc30b86190116037c10e84fb09fa0bec208811f0dea0c34089888b0de5044e1e382f5118e0c8429687310c41037e14e86f90052019402b82e30c161844323867b02261224379830b01bd044e24c8509027e0d6c220872f032e11ca045c1350115038620384d109961bb414e80290df212640d4806500ae1aa435a86af0c2a189431f866d02260b8c10e84fb09fa04fc0a386f301c211e420986f4828f0f1c17a8807064a11544c68023089e0244000413f819611c2089c6af0cda18fc35486ed053a1be40328057026a04fc07085b9078e0bd42448455131a113c4b540e18c8e1bb437988ad01bf0f5c23c88cb0de9030e25b85490052015c267847d08961bb414e88af0d761afc33586550cf61b4c22a85ef0a021bcc179830506b612841eb832a817f12dc2a4802900ca117c23e844b017e1d7437382df0d861aec35f86150b5e19ac3a48655106611542ae889102e20e3c1c6818103cd02fe14e82d912561bb2044c3b90ffd017e22f828f05c21b1436a83db00be0564035c7bd01f6045c01980bb0011016609a813f03061de4109806b102e0162035c1830b72116c0de402980521b8a023c3ab075e101c05288430ebe1f1a014c05700521d3c014806b0112124406680570b1a0a3c49382e10daa011c0658546808f017424881a10922163405f87bb0f861cbc1bf8237009a01fc0d8804700220fb408b40bf8b1a0a4c14b86ef10f61f4419f84c506e6100c02a851b06b208941808101029e006408940b18ca21d6430186bd02d60902044c05700521634410831300d6015c03280890df21bcc37684810f020a7408386c30dea210c1e6888081130c4c03580570052163414786f90de61b54240828d078e009c374892700ba02a437a83cd0fc60222054c2f507060c1c19186230e7219ac09b40898112159c15f82c101861cbc03082250f9a00241bf807f0022190c13a8110811321ec19f83730806015421f8449083a1cbc0e9808880d700a4033c0570d8a0a34374828f124e1b5402e81590f7a045c200840301760cfc00481d700a6190c08881010449016609a88e680531bec37180290162117c05f821b0a92019425b848b00ce1da417184d1026a04fc02c82fb07e61572033c21b0916184433d85090c1a19ac46c819b0c1e17b42a4876909a201642ae83f311d6133403280570852019c31986170c5e179c31b80a911c60daa02cc48b0436019402b84290d6a1abc35886150be218fc336867b05c623642848135027e01ac0df80590bca037c0c740a98916182c306873f0cd6066c46c859b0152091c12940df8d521ad439f86150be20b8c4728135027e10142dc40678a92086c245876909a2133403283c7004e0bd406f88ab02e60d7c1b380e10aba0fcc31787750b3604d403340e18d521ad435786b70c2a189442182e30646104409a869c81bf1eb444e40bf805202c414e86ed096e0a5c37782db051a0a8414f829d05261524147821b08be019402b842909160b8436a802511d615741f9887501c5009624586b50d5e02fc2d7866d03022364133818f014a178c2f2896b00b2009407040bf89161ad435786b10be218fc336867b11ca06fc46c8509004a02fc2dc83fd05f225ac2cc8387072d035e397811480d7037c06b8345017d00a6371806500ae10a401486c5051a0a1c14786ef096e1b540ac86e900ba1ef408b83ed091601aa08bc05d022e044c0298103001101ae2a4855d04361da426886a90d6a1ac435b86150cf60b8c28488d300d60522014c29d0162019414686ed0526086c2a486c504c2097c05c8181033e018403188c50b6612dc245802907fa0fcc071c29f054216e42f982970436) (ReplayFast.packedGroup 6 0x27419f410d80c21ee441a4105875a25241d940e58ba61ce4059c093064d029e3c580730399027e09182cc80d3106c1ab8069130d0276200874680df02ec08a406989be0cfa028c051021601a2032c4ed0af10126255820709d9004600a80110df90066066801880230a1c008839b00920a4c066809d0ddd0146028868f034a0d3c332403186ee08dc0894011819a006414380110dea019437d86f707ee0f140a1804905261bbc14782e10d0209ec43d87bb11061b54082810102060cfc030800900de25cc21a8179080e0d6c379857f05fa00c43d884ec80df0a3c36a86ef052609ec08082e10f760184031810510f60cfc1a0804d0206220c00483c50286092400a86670cba19842d7867b013e0aac0fd80a7011e01a4371848f0de60dc417e803100dd01a6026802f00d1029e1e283f70e72206440288cf0fe202cc25985a4813f0b84377829304f604043dd8061009a040c4418009020a21ec19f811d009e03a4047801f00d21b8c01386f306e20bf4037c003003901a6347817d014e1fca032c049052616042bd857908de108426f833f050e0ddc14980490dde0a3c170868104f61b5402e84c507ea040c0018008809f046404f401180920a4c008401981aa0392008c28f124e0b8434086d50f761f0c43d805d009a21543e8872f067e00242018375022e0064008835903ba01fa020c419019a047c2bd8579026e1bd420384e109be0eec37c8315067e14e402786d501260ffc1c983070de601041eb8064809f047c37a83bb026e0424201815d121e1bcc03386490c9a19ac313804f095e1b4a027c5830af2138437c811f0dea0c1c09b841909be0cfc36a804f08060dfc09e83590dc60bcc24388ee8093012414a86ec80930b54066879d0526005437780690dda0a6414d82d905b60a3c14682e111061b5437b8855078a0fdc004800b021a14a428e85270a9615342ab81350df6225421a865b0cce1974330873f0e721fc433d83910a0a142417c87750b2e0cdc2da86870092136c037846103f104d62c0857b0af2101c26f84e5122e1bd42108423067e01841a08878821b0b8414786d511062154004800b0dee0fdc37682d5019a1e7408686fb07ca0fdc1e280150d521abc359873f0c7e198c40c8973086a24240bc840706b617042dc857f0cb2166448c84cb028e0e0c056853d026a170a0a3c6f30dea10541e8802305e61dac23d847d004a0caa086c3f70b0215ec2bc84070996137c27284e112ea245c37c865b0cba1bd43a087490842108c2ae833f00c212bc1bb813f017e1b8a034c10d0dde0b54066879d052601a4294851d0a4e0b6416d828f05c2155c2ac86d50dda220c42a811f0b060a6414d80090dea15ec2bc800b077602b420384cb0c0e1944324864d0b5e180c39c867b01d209541c885030a0a06cc18e871080d3043437782d5019a1e7414982d905b60a3c17086d50dda220c08f858310aa0a6414d80090dea15ec2bc800b00a60e0c1dd80ad0a7a101c20f84cb0ade230c32886490c9a16bc301867b01d205142dc806300d20184282820704021f120a2c96b123204d42df410d821a1bba09fc7dd093a146a086c2d5019a1e7414982db051e0a3437d86d50dda047c2c1813702ba11a437a85790832101c1c183bb015a14f426f833f1186100c086413d8b0e15ec20f81370fba127434b41398e5e100c3a341378b0e15ec2bc841f08ad03de3ee80f6826b147c0b48254823f160c3db410d811e1b5408b86e881ef00f403f40d7804623e422c897108a9009637c830f0de9008e1f988f0804302b41df840b01ad005608f810d00420f4407b802500461bec299853709361bdc37c86ed02860fdc1e28927051e0b84187890d0daa01740048015066200c43e1411f8abe047a06bc1ef103604e43b8405580aa035a08fc6830045044e262851a8027004c074406d820e1bb2010c0f7019a043401086f30dee009401183c705ea0fdc0a1806d0df6148429985370722127437c86ed0c8a066413b4021821a03dc011851f0a42039437986e30dee009c1e382f5091a0fdc0a1866f074e1914320863f06ba16bc39d865f0f7e0084278845507de02444b8410d821a157c01185330d061be41e684ea821b009437d404b87aa0f6c341804a81ff112c34c87ec81fb12fc22a40e584de1b8a071c489028d009607b855f05aa008c28e85210a6614dc37686f90d060094371849901c6039418b894f0739039643186f281c706640bf849909ea0d9413180e506de0cbc23a8251061e0ea439786f308820f1c1f68222804b249c011828f0daa009414686e900ba157c34185330df214dc37684b701c6240437983d1061e243400487c300620ccc00d833106f601ec00c80fe81c7122c07b826f043614d4299851f078e009c07e4025853e0a840118563052603dc137821b0a6e1bb4299851f0a3a12dc0a2848b051a140c16d86930d1600942d7866b11d6157422a83f3071e0e3437f80e281fb0bd422a88ab0ce619c433683670c2a18a434682e30646140c09a84d10d3903de36280230a6e14cc2af86ed0df21a0c05e83d503e5000e19c800280eb085c03a40e187862032061c539018502fe29d80be8007016c00140db8a72036a06fc53d0d9503761de831881b309bc21840c388fe05b205fc4810a0d02c629e8476815314cc127406b8a7203f2033c5390309)) (q (ReplayFast.packedGroup 6 0x1bda0d5c5930ded069e1ed86f6834b164437b41a38b161bda0d0c3cd0ded057e0af86f6833f160c37b419987ae1bda0cbc11904bd04e609c800702dd064e2c282b905dd03b6392819501da1e320c7c6410a4a1cec032407d82c201f20a2c7d9028902de05c804481630e0c05b80b0831705d444b4151831605443ec40ef81de15da0c6c03901f1062e0c282eb056a1c920c2c2ed05e208fc42c417f85ca2624429417d922a18ea0a7c6b707a222d447f814e82f3208c27f4059817601640a8879682df0f841d740d989ca0aec2be402f87ee122417a84b701b2149c295802e8093117c024401d88be0072038c0710df1026e22f809a82db1a4437c416b88be10b20b4c46d0df105763a886f882b70e7437c414f90b61be20a4c4330df1051e0bf86f8828b124c37c4143916e1be20a0c9850df104fe4bb86f8827b232437c413983421be209bc91d0df104d624a86f8825713a437c411f8f361be208ec4e30df1046623586f8822b139c37c411388be128a088c45f0c11043e24c86f88217117c0d1410588be13b2081c4730df1040623a86f881ef11c437c40ef89c21be2072c45f0629038e22f831281c3124437c40d985ea0f0c1fb822303920e42069c2b30af102fe01f80bd017e1e3439240cb8816191c35b839f107e02941498260818f1c94077878c817f0f4c42840bb85e20bb4119879080e702ac0ad814d0f2201ca055c2ed05e208fc3c8409d8f521e12043c54d07e2157203cc4bd0d4101ce11582ea80df0bc417682b710a501a62c2857a80cb12dc244845480b30bc417581610f2101164cc804480ab126c3d140538aaa23ca01ec44b031200f2028c3ff0aba1acc04985ad0731011e22582f5091a0b443f44041812a1a8a01ec6310c060952018c7b9021a15ec095827a80270394009402187ee14dc2a4840b0706008405689170c0e0a9c15281410ca219242dc86030e7223f404a8144805f17642ae402b8a9612d42ae401d84f201242bc4019898201e2009c0930a1d00463a086b70da2187c457400383222132000c0150dfa00641478927019a1b54001800100220b0c3e0885501921eba008c6e30dea0a3c36a82e1124e004406686ed015a004c00e886b00560b143dc806300621bdc0a183f7122e044c017882680630c5c37680ad0b0625b41eb837b0e5e240422386b9038100ae3e8827b00a204042a083d707d5007605680110b021d3c37b814307ee245c20385770996138437c81c1123e02fa009c6f50dda02b429e83bb070600443798311004e0bd4083848d01ce1be4048809512ee0164435801280030a3c36a82e1124e007416182e1124e0a3c36a801d0f7208bc0268063058e0b140d480030dea0eec02e80110dda14f40568001062e128401e86fb00621bdc0a183f7122e044c206809500561cfc3238241008e032c0c685b8807b12842c0837d092603dc0d380a680030b84493828f0daa00743dc822f009a0b1400186f507760e0c37982f500021bec01886f702860fdc401403180ba160c39780bb0012040c037400180060c4437986f5015a06a414786d505c20764493804112ee1bdc37c83f7022611fc29780d3012202540c58000803b017442a82790fa209ec00481d303ae0cfc080805300c208bc0d2834f06a61994085801c80070a3c36a82e1124e00c4371803d0586000c37983d100a100f6371828f0daa0b844938011019a00f41e88051058a1ee404e86f702860f141fb80550df621ac25b848b104e183430987390cd61d244008663103223642ae8351105501562c0835480a309e402a81d303ae14fc24d849700c900f637983c7004e0bd42468003058a00f437d886b096e1ddc45586f706b6160c1e68086807b1ee403186f3091a0bd401383c70dda0e6c0088581007a1bdc0a183f701b2023c028817101c21cf42e985eb0c4602aa028c2c7044a1ee402686f3004e017434d81f103ae09d4262811105fe0cfc03981e30e46002427087b30df2029429d81890bf100f63dc82c5083604e4034400380ba004442a811f04f21f4413d80090dee074c0eb833f0202014c42480610df608942628377000607c2018c2e1124e0a3c36a805d00620b0c3e187c110f621543e8827b0012014419f403185c2249c14786d500ba00c425083d100aa0b143dc822f007a031c00d830f034e0732063c03d045e073a04ec3d10b060dec043c41b0e5e111a02ac05d10aa09e43e8827b0012074c0eb8101067e0cd4030403183520a3c36a82e1124e033437980310df6038c37b8583079a1edc20d8357075a0b1c02a80c68063017424e82310b02010404e87b90062043c0be80090206156c13f84210e460784270851b020a01ec04381de821f12742c0809d0f7200c4026823103e21a6c261833f0e46138408781ca813b017442a82790fa200240eb833f02fa18aa020c581013a0102015c143019a174430580e90056209a05dc17d00a6088439781e903e2075c263834f08061994222841f00c1015608180bb10aa156c162805481c70fdc0a182e103b20d8c0bc865d0cbe1ce43358625096e038a017c40d012200ba015c215005500be04a860b030605ba00ec02f02fa0072055c21301561fa425641138eae21a206cc3f70286004406c87f90ba2174c39f873911fa0e6417b8930813b1ee40ae837f058a0b1c2c3849d027e1ccc25485750272) (ReplayFast.packedGroup 6 0x1bec2c780730dde0104367814d03f10106013848d005e1bec2c783c307ee0bd437e80710dda14dc15189ad046a0bc409980c700820e4405086690ce21cfc3148127126101c602786e3005e1bec2c781510d8a015c36a8073086e07d202bc09d0fed013e37e802f0df6163c1e183f7062e0b5411d861b017e015c362804303be09240ad81f3089611fc299806300e210dc36a813b01260304145863b0c8a031c3a085af0172013c15440578dfa1bb429b80bf0d8a00bc37d849d0476163c1e183f7062e015c17581330526031c06086d500e60534377820d00f626b2063c5490c7618fc35b86af0cbe15a42ae8435099612bc26440bf8dfa152401786fb093a08ec2c783c307ee0bd400b87050dea18041c1840b0722037431f865f0339027601786fb0b1e06a414582910dde1ba402c82350d8a22fc1d1408d8b1e1b3c39281f8803f161436283b503420f44379802f0df61b3c04e823f011a035405f86d50276024c06086450c8216bc39d80eb0592007c3aa40bf8b0a1872046c2490dc60e8c3fb82bd0da9014e17682f105a604b40ff80608023265c08482890daa1ba4116808d096e153c00886a907ee1572008c6fd099e1adc0088052811b069404640538dfa014c37640bd8b0a1f9430e40b983f607da05ac15b0dd902a60c18254814f06f40d8818503ce1ea2015c02b0aba12fc31940a18a560e1c04dc0fd01ad02360af82f08067214c0194071935a2682037c15f00ad01ae0d282b911261f640d9857a80bf062425b848b0a9202a438187410cf20fb434486bd03a1012e15c8068807f0e0c1db840b027900ce0d18032807306ac019c1e905dd006e19e81d8800700fc00d803300de00e40b182e10096026c07d8003011e06044d581ef00d61bca025c01b034d00ce00a86fd0036067a001c0b9016a00e4001401b809602e400a86fd00e200cc00d825b05961a7c37d802f0de60f742508951014e03ea00dc0710066012c05c80a5003626ac0a3810f12a2017a00dc03f076e0e6c072853900361bcc183884f005e193437d865503d61a7a00dc3dd0942219c199801b126d01c602580b50012064405c80150dfa1b9401c869f0df600fc3fa839b005e1bcc1ee87ab09420d2c2b880e500e1017e02580b50fea002402f815710cd017e02580b9006603ec02f80330d3e0f7437d802f0de5017e01980fb009602940c089ab007e14e41db83dd0de60c1c427864d0caa017a025c04b04c101be372807c809702840c88195002e023436a806f0b521ef4165804b01e90236084808c814302843ca81e500110236423808d0ddd028600280a10f5e0b2c377828500dd02862f08017009500fe01f86f4813700e40b180f8807f00fc00b86f0807f02f43ca809b04e6211c141803f0296002204dc6ef017a02363d7807d802a1bf2037c6d50f7a1c22001c50d0006002201fc7ef032a023200bc03f002e1bca01fc06f026e00fc05f84a107ba039400d4017802e02f43c680cb0e4a01f200bc09b0172005c063813710a6064c0b583b5014a01bc0b886f5060e213c27b82c8802f073c00b8161037d005e03780fb002e026c05c8853016a03b40e282ad0dde02843de817b135902860378017013602d405040ed8f4e1ef4050409b8f1a1c9406580f9076a032c04d81a6819701bc0e1803910b2099204dc78d0e4a03cc04d858f02a1026e47682630302023c3ca8137013601ac38f409b826e0c5c3de809b07f205ac04786f5060e102c1c9409b81361b8203ec3d501f101be03e806f03fa03b203ec5850dfa069409b80f102fe06040c8819500fa1c940c681c70a7215240ae808f05aa0edc1c18179019618ea0aec0f102fe06040c8819500fa1c940c681c7081604dc27a827111a21afc32a815d007e26743eb8852838f04dc16a87bd0b0a0c240d286db0e3e0fec381418d817a06340f9407d8e4a01f43f080f482ff05fc0e381cf807206fe42c886681e303c442c82e5007206fa078c261017203c442981bf8a8a073a0aec7150da21c5a09bc15d007204da0aec10f02b9054e0b1815300c1027e0df81850aee078c0e982cb0f72083404f4099813221543dc82c5058e055c41640af871202bc1cf41fd844e1c9202dc859034a05940d382ef00b601840fe825e840306ac0b282ee83f30bc417687a9056608cc0fac9ad0ddd04c601588d90aba149422a813105f21cda0f9c85910c210f2046c0b501321c24046806083e306c40d083aa83a3133c4688501080e0d6c0e8415582aa06d40eb41ef894206642a341978226065a0f6c2250a2d07a60aa816700c107760dc81d6830b06c42bd40bb81760bac0b3879080f708b428c880b03ba01ec02b40b783320684188405b80b602da08ec1ab02ce055408e415182a206120dbc1b70659079e0db816703ad078e0e9807b03a1061e0c3852b118d047603087d9023a1462045c539011500a629c802880430974010403d8a7600f207fc53b01fd078629c825680a714dc02940d98b1203620efc42907bd0776214838083b710a421341d9885210920ebc4470ded075622286f683a7110c37b41d1887e1bda0e6c4490ded058e0b186f682cf059c37b415382a61bda0aac1550ded072e20086f682cb059437b41c988721bda0dfc3cf0ded06f61e586f683730dfc37b41b786f61bda0dac41d0ded06ce20f86f68363106c37b415982b2))) (q (q (ReplayFast.packedGroup 6 0x8d411f87d904761ba43d486e3098215ec2bc812f099609843a286ec801f160407086cf028205140a440098b02005c0078009062204fa004c581001e1bcc00b86f5076a14e4225830708fe0004362838305ea069c49383f7001205f41c8400f80aa003a00bc3d5001f0004362400d80021bc2005c1a700070014001801d006a1bec37e802f002a069437840038016001400686f1002a1bf4001892705861a9c00440038016003437880030dc6151c23d800505ea0c5c00b80e30896202437a853907060ee41838653011600a43668083001e18ec334809a802f005437e80030a8e11ec00280e102d205b437d886b0dea058c25b8383077200b41f681cd06b601dc28480fb0d16023c2d3400d8016151c0028317002e00640b2800d05721e4c0358196801b002c00283170032005c02d85470dfa0034089823f00820802006c549002e001400c854708f603840b4803b0df61bd4377802d05120ffc37484370da9002e00283170dda0bd400586f1003206940b2854708f6003437d84b70056043c371803100761bbc01f85fd0cda11740c586e9009a1bf43a68045014a1b240d687c6809b06940fc403f896e059401f81f90df900fe35e86af0a6e0a8c421855d080e0fb40e9403b8dc61bec25b816500b21ba40c5866d0d5e1a342ae807907da0d6c0e64031896e0bd429285490a9e019437e86ef0cda0acc346857905de132c108850280571bec25b8165034a0c5c07181130da619a401585490a9e1bf437782b30af60bbc0d98852805714ec22581a500561bbc12185b107061bd40f880108057016409486e905221b52006c6ed00161bc40028019034a059405586ed034a151c070861b0dc6001418b80e30dde153c121800d0dea07c402983ae801b14ec058400b924e002c00280150dfa00d417a802b0df600c437a802d001a0fb41ff840703a6056436a4031802a1bf416a8005062e06c40f88185013e15dc07182c5022a054c0eb834d051e0cfc0e586d4801b00b41ff86d502b200b41ff86d507fa0fcc1f683b905ea07341ad800d0112023c08b82e0801b14f425b84890c76190432386270e7602bc192806508ba003447c402d87720e0c17a8391031e088a015c005062e00ac20381b103661bd4188810d07060ee409f81b902c607840e6864907da258a015c57b058a1ee40a981dc8017001400a86fd006a0bd418b802f07ee0f0c37d89270012101c077857708fe038c225853b09960eac37a8307070625942314009802a1bf4005835b005e1bec01a828f05c200c436a8237009a055c02e809900fe00b4004400b87860fdc17a80cd085e240c493828f05c219742938387070a1b5439c87490056017404c87fd0b8e00240058096806b00740cf8025805e1bea00ec58f0b0201f43784005800a1bc400a86fd050e1bbc00e80050de2000436280150dfa1bcc170828f0daa16a404c805d0f7a002401a80fa803b0b14146867d0dd1001637980570009001e25b848b07060eec00385fb0c921c9c356830b0a52091430c896b041d001e1fb87390cd61d2440c80870261001600286ed0df61bcc0038585034a1bf42a48537003a24041fb84b70aba1aa40a7803f0de9007600385850dfa15240d286fb099e0fdc25b855d0d521adc45a89130de9001e00286ed0de6151c48080250dea151c25086e308f61bec00383830dfa00ec00e86ee8077112c0c4853b0a9e090c2df85fb0cee1b1c46e84cb0d8a15e414987a904b2058401d893c804b151c48086f30896001437684a10dc6062429d847b0df612dc00386fd014e0fdc00e86ef0a9e090c2ae86a90d5e1d042d8866d11b2066c3b9401d85660072003c1890e1e017a002c6fb0de6009448084a10dc612dc29f800502421bf42a48075116a1ba435484370aba0ffc36a40058df6009425086e30a7e1bd407280630dfa0ae43c988ed00d2097c105812f00c2042c0828007000a0cec19e80c90606076434281b680c701d449580a30dd2084421b80bb0501009637d85470b0a069437e83f7096e15242ae86a900c600fc37a8025023e0eac0a180c5067a076a031c0a3116a1bd202bc58f06a9011e00086f1062e006407181a50756151c0da81130fb20bac020c1a5056a07a4178401f85261b1401383c7091a0bd418b824904da14dc00f844b01c6041c02386f502ee013c0b783af010202940e085fb0e7219ac04d401f85261b140708041009e007c10682090205013e00c81a0808309b401383c7091a0bd418b86f506220e0c056810101ce060404a8091048217ec39c866b07220ff406b401f84920a4c01383c7091a06a417a8139060a221c00f8063074a018200fc6210c461cfc39c866b1002028435283950a5a021404d4019805e1bec2c7831700321b8c30d849d009e01ec0ef8149003e2564376401980320234362805700821b5200cc48d005e1bec2c783c307ee0bd437e80710a921bb429b80190dd208d417882eb02660a4c091877b018e10243fe83910a560e1c04e817702e6026c2d1866d0d5e00aa04ec0190dd2152424683c307ee0d0c1c5865d0d7619b421a85690d5e0d6c265855d095e07b200cc54907860fdc0ba8018811b00bc04686fa80f700bc37d858f062e08ec30d849d009e052436781110fce0492020c02f0df6163c18b80cd00821b8c11d861b093a013c4a681df0292007c3764041805e) (ReplayFast.packedGroup 5 0x12341e382f507da0ff41ff86d502be07341ad83250c461ce433588010142238406b400981420e42003c0010dfa005400c86f08007000437e80150de2002400c800a8003001c3628003000e1b140048001034d002637983dd000900060008024800f003400380050032002437a8007000a00342c280010df606c41e3857b0f52059c0f181d707da0d6c0f8830509120bd425b81868013001c0068585002e003c37680050782000437d85470032043c00986e3074617ec0044017801e1bb400380050782000437d872d00261922007c007000a00342c280010df60ae42a3825f0f2612dc0c080c30231001e006800f0dda0ae42c2857b001a001c2c281c903f1003e00381a10dea066437983b5019a000437d8249002617ec00780d50745004e17a83830e7219ac04483910046019404a809107fa23e2007c00703421bd40cc86f300021bec007872d0c9219ac068400f801a001c0d086f5015a14f400b81990de60ed42c280010df6003c00486e2801f1614087857b025606cc019400985ea122429e80ad0706009c07380950122024c36a815f001218ec32286410c8e16bc313873b073e03a4192806502360d9c29680a880130bd41c1839107da0ff406b86690ce2191c314839f064a101c1ad81d4800f003c37983d10dea002400d86ed000e033401b8012800f1bb4006858500021bec37183a3000d006e00685850241002600786f307a21bd40068585019a0004004803700261bb411c82b900961e4c1308105025e006a009c00d002602f436a40098dea14e4006858500021b8c00484cb0092007437683a3015a062400986d500521bbc15982b104fa15ec1f481d88053000437d824304aa18142ff401d8b0a0ae4025801d03b20cf4082892104bd007609788ec80131b8c37a8383001a161406986ef001209b405682430a9e00f200bc2930566267c12940098f261bb2000c5810012186c00480030d8a001418b85810dc6151c070800101c61bc400c86cf03e207a437a806b00d9003e00c800c8013005c37980090de200a4015801d002e0024378839b03be003c371823b0d9e00e2007c02b002e0e6c0ef86f300121bc400783070a720bd436283b5020e06bc376806700d6101c06c81e88057005c379800900561bc200ec0170de60024378801d0d8a00ae00c81a6803b002437882b90dda0acc37782430a9e0a4c00b86f3001e0ed400e8029809e1bd200ec44b0706036c06f40178b020024378800f08960f4402a849b0dea1b141c186cf002e04941be8519003a15ec14982b905661bb4377854f048600a406f80370dc500a60d483a301fd00762ba82ea802f160400486f1001e)) (q (ReplayFast.packedGroup 4 0x10dc45f8280800f000c36280010dfa00543788317000e069400486e300161bec30d849d0476010c02780b70dea003436a80b30c761cfc00780b5026a0404056803903020a4c120400f8c8e0e0c1e3872d01161bb2006c0010dfa005437880090dc6001c005806f0df5002e00486e300021bf400a86f1000e069400186c5078e0bd418b8549096e014436a81290dde004405a810f0a8e013c05b86f50202004c05681810bf61b22004c0010dfa00543788007034a000c36283c705ea152424680270016150c02780b70dea1a0c00483ed07fe1b540af800d0df6004c33b86230d761cd419280f706b6132c3b081d4801b001c00086fd002a1bc400483ff0daa057c0d280730dde0bc411a89ac8013000437e80150de2002c02786f5000e02dc2a180030d8a009c24681a5078e0034004801706b617ac31186fb110e0c1c08e810103020bc41088235037605d4374400b80061b1401381a900021bf400a86f1000e06941e3854700160034004835b0ba6188c4438305001e1bd40aa83af014a005c37d87d901c2011c37683a3003e25fc074401785ea152425b82230aba14ac33f400f80061b141e380010dfa15241c1830701c2088c37d4009891a0f1c17a87390cd62004004400d804e12341e382f5074e0c9431187390cd62004050400b804e) (ReplayFast.packedGroup 1 0x10dfa0054378854900061b1400386f3000a0f440cc85410dea008406786ed096e130437d86e9046a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1565726 : (runProg 6 (evenMask 217) (s1565726,get4 s1565726 0) p1565726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h30 h50 h58 h62 h64 h90 h92 h122 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have good : Claims4 f s1565726 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1165 71),Z2359,Z3578⟩,⟨Z387,(R (R Z1499 u89 89) u125 125),(R u50 Z2651 50),Z3801⟩,⟨Z628,(R (R (R Z1762 u97 97) u106 106) u114 114),(R Z2880 u64 64),Z4042⟩,⟨Z917,(R Z2059 u103 103),(R u124 Z3295 124),Z917⟩⟩,⟨⟨Z155,Z1209,Z2420,Z3652⟩,⟨(R (R Z491 u90 90) u106 106),Z1563,(R u124 Z2693 124),Z3854⟩,⟨(R u71 Z736 71),Z1839,(R u57 Z2921 57),Z4149⟩,⟨(R Z964 u67 67),Z2194,Z3325,(R Z964 u67 67)⟩⟩,⟨⟨(R Z188 u67 67),Z1233,Z2483,Z3712⟩,⟨Z532,Z1591,(R u62 (R u50 Z2771 50) 62),Z3885⟩,⟨Z776,Z1905,(R u124 (R u122 Z3090 122) 124),Z776⟩,⟨Z996,Z2232,Z3390,Z996⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2601,Z3761⟩,⟨Z567,Z1623,Z2837,Z3979⟩,⟨Z801,Z2025,Z3225,Z801⟩,⟨Z1109,(R u37 Z2278 37),Z3495,Z1109⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1172 71),Z2385,Z3613⟩,⟨(R u65 Z418 65),(R u62 (R u30 Z1509 30) 62),(R u50 Z2659 50),Z3826⟩,⟨Z652,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2885 u64 64),Z4049⟩,⟨Z926,(R u57 Z2080 57),Z3299,Z926⟩⟩,⟨⟨(R Z163 u3 3),Z1215,Z2435,Z3658⟩,⟨Z496,Z1574,(R u101 Z2729 101),Z3873⟩,⟨(R u71 Z745 71),Z1862,(R u57 Z2925 57),(R u71 Z745 71)⟩,⟨Z970,Z2214,Z3333,Z970⟩⟩,⟨⟨(R Z272 u5 5),Z1341,Z2487,Z3718⟩,⟨(R Z541 u67 67),Z1597,(R (R Z2804 u114 114) u126 126),Z3945⟩,⟨Z780,(R u37 Z1911 37),(R u62 (R u57 Z3106 57) 62),Z780⟩,⟨(R Z1018 u92 92),Z2241,Z3424,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),Z1399,Z2620,Z3775⟩,⟨Z571,(R (R Z1653 u92 92) u94 94),Z2850,(R (R Z3999 u26 26) u90 90)⟩,⟨(R u1 Z827 1),Z2031,(R Z3233 u64 64),(R u1 Z827 1)⟩,⟨(R Z1123 u94 94),(R u101 Z2317 101),Z3508,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,Z2394,Z3617⟩,⟨(R u42 Z444 42),(R u62 (R u30 Z1520 30) 62),(R u124 Z2678 124),Z3830⟩,⟨(R Z699 u94 94),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2905,Z4075⟩,⟨Z945,(R (R u42 Z2138 42) u58 58),(R u124 Z3309 124),Z945⟩⟩,⟨⟨Z180,Z1221,(R Z2458 u64 64),Z3668⟩,⟨(R Z515 u3 3),Z1582,(R u50 Z2754 50),Z3877⟩,⟨(R u71 Z751 71),Z1868,(R (R u57 Z2929 57) u58 58),(R u71 Z751 71)⟩,⟨Z975,(R Z2221 u123 123),Z3351,Z975⟩⟩,⟨⟨Z289,Z1363,(R u50 Z2554 50),Z3724⟩,⟨Z548,Z1604,Z2815,Z3956⟩,⟨Z790,(R u101 Z1936 101),(R u57 Z3116 57),Z790⟩,⟨(R Z1044 u5 5),(R u124 Z2257 124),Z3432,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1416 u26 26) u60 60),(R (R Z2641 u113 113) u123 123),Z3782⟩,⟨Z581,(R (R Z1658 u92 92) u94 94),(R Z2857 u103 103),(R (R Z4019 u26 26) u90 90)⟩,⟨Z864,Z2050,Z3246,Z864⟩,⟨(R Z1128 u94 94),(R u62 Z2332 62),Z3515,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1199,Z2411,Z3644⟩,⟨Z467,Z1558,(R u124 Z2682 124),Z3837⟩,⟨(R u7 Z713 7),Z1819,Z2910,Z4140⟩,⟨Z952,(R (R u42 Z2143 42) u58 58),Z3319,Z952⟩⟩,⟨⟨Z184,Z1225,Z2468,Z3696⟩,⟨Z525,Z1586,(R u50 Z2766 50),Z3881⟩,⟨Z768,(R u101 Z1891 101),(R u57 Z3013 57),Z768⟩,⟨Z992,(R u42 Z2225 42),Z3384,Z992⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1367,(R (R u50 Z2565 50) u58 58),Z3757⟩,⟨Z558,(R u30 Z1608 30),(R Z2829 u39 39),Z3968⟩,⟨Z797,Z1957,(R u62 (R u30 Z3168 30) 62),Z797⟩,⟨Z1076,Z2267,Z3439,Z1076⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2646 u113 113) u123 123),Z3787⟩,⟨(R Z597 u92 92),(R u50 (R u42 Z1729 42) 50),Z2863,(R (R Z4029 u26 26) u90 90)⟩,⟨(R Z885 u26 26),Z2054,(R (R Z3259 u123 123) u125 125),(R Z885 u26 26)⟩,⟨(R u7 Z1148 7),(R u42 Z2342 42),Z3572,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1167 71),Z2370,Z3579⟩,⟨(R u1 Z389 1),(R u30 Z1502 30),Z2653,Z3820⟩,⟨Z631,(R (R (R Z1763 u97 97) u106 106) u114 114),(R Z2881 u64 64),Z4043⟩,⟨Z919,(R u57 (R u42 Z2067 42) 57),(R u124 Z3296 124),Z919⟩⟩,⟨⟨Z156,Z1210,Z2427,Z3653⟩,⟨(R (R Z492 u90 90) u106 106),Z1566,(R Z2696 u114 114),Z3861⟩,⟨(R u71 Z739 71),Z1842,(R u57 Z2922 57),Z4158⟩,⟨(R Z966 u67 67),Z2201,Z3327,(R Z966 u67 67)⟩⟩,⟨⟨(R Z189 u67 67),(R u57 Z1248 57),Z2484,Z3713⟩,⟨Z535,Z1592,Z2783,Z3886⟩,⟨Z777,(R u37 Z1906 37),(R u124 (R u122 Z3092 122) 124),Z777⟩,⟨Z999,(R u42 Z2234 42),Z3399,Z999⟩⟩,⟨⟨Z334,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2615,Z3762⟩,⟨Z568,(R Z1631 u64 64),Z2839,(R (R Z3981 u26 26) u90 90)⟩,⟨Z802,Z2028,Z3229,Z802⟩,⟨Z1112,Z2299,Z3500,Z1112⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1174 71),Z2388,Z3614⟩,⟨(R u65 Z424 65),(R u62 (R u30 Z1510 30) 62),(R u50 Z2660 50),Z3827⟩,⟨Z679,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2887,Z4067⟩,⟨Z932,(R u42 Z2126 42),Z3300,Z932⟩⟩,⟨⟨(R Z164 u3 3),Z1217,Z2440,Z3661⟩,⟨Z499,Z1579,(R u101 Z2742 101),Z3874⟩,⟨(R u71 Z746 71),Z1865,(R u57 Z2926 57),(R u71 Z746 71)⟩,⟨Z971,(R (R Z2217 u105 105) u123 123),Z3335,Z971⟩⟩,⟨⟨Z285,Z1346,(R u57 (R u50 Z2490 50) 57),Z3719⟩,⟨(R Z545 u67 67),Z1598,Z2806,Z3952⟩,⟨Z785,(R u101 Z1932 101),(R u62 (R u57 Z3110 57) 62),Z785⟩,⟨(R Z1020 u92 92),Z2254,Z3425,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z343 7),Z1400,Z2627,Z3776⟩,⟨Z572,(R (R Z1654 u92 92) u94 94),(R Z2853 u103 103),Z4009⟩,⟨(R u65 Z840 65),(R Z2033 u39 39),(R Z3234 u64 64),(R u65 Z840 65)⟩,⟨(R Z1124 u94 94),(R (R Z2325 u105 105) u125 125),Z3509,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1187,Z2401,Z3618⟩,⟨(R u42 Z453 42),Z1553,Z2679,Z3832⟩,⟨(R Z701 u94 94),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2907,Z4106⟩,⟨Z947,(R (R u42 Z2140 42) u58 58),Z3310,Z947⟩⟩,⟨⟨Z181,Z1222,(R Z2460 u64 64),Z3670⟩,⟨(R Z519 u3 3),Z1583,(R u62 Z2755 62),Z3878⟩,⟨Z758,Z1869,(R u57 Z3010 57),Z758⟩,⟨Z980,(R (R Z2222 u105 105) u123 123),Z3353,Z980⟩⟩,⟨⟨Z290,Z1364,(R u50 Z2560 50),Z3733⟩,⟨Z549,Z1605,Z2817,Z3959⟩,⟨Z791,(R u101 Z1937 101),(R u57 Z3117 57),Z791⟩,⟨Z1051,Z2258,Z3433,Z1051⟩⟩,⟨⟨(R u71 Z365 71),Z1447,(R (R Z2642 u113 113) u123 123),Z3783⟩,⟨(R Z593 u92 92),Z1712,(R Z2858 u103 103),(R (R Z4022 u26 26) u90 90)⟩,⟨(R u50 Z868 50),Z2051,Z3247,(R u50 Z868 50)⟩,⟨(R u7 Z1135 7),(R u62 (R u42 Z2335 42) 62),Z3519,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1200,Z2414,Z3645⟩,⟨Z477,Z1559,(R u124 Z2690 124),Z3839⟩,⟨(R u7 Z714 7),Z1831,Z2911,Z4142⟩,⟨Z956,Z2170,Z3321,Z956⟩⟩,⟨⟨Z185,Z1226,Z2469,Z3707⟩,⟨Z526,Z1588,(R u62 Z2767 62),Z3882⟩,⟨Z771,(R u101 Z1892 101),(R u57 Z3014 57),Z771⟩,⟨Z993,(R u42 Z2227 42),Z3385,Z993⟩⟩,⟨⟨(R u71 Z320 71),Z1384,(R (R u50 Z2566 50) u58 58),Z3758⟩,⟨Z560,(R u30 Z1609 30),(R Z2832 u39 39),Z3972⟩,⟨Z798,Z2011,(R u62 (R u30 Z3178 30) 62),Z798⟩,⟨Z1103,(R u124 Z2268 124),Z3443,Z1103⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2647,Z3789⟩,⟨(R Z598 u92 92),(R u50 (R u42 Z1732 42) 50),Z2866,(R (R Z4030 u26 26) u90 90)⟩,⟨Z891,Z2055,(R (R Z3260 u123 123) u125 125),Z891⟩,⟨(R u7 Z1149 7),(R u62 Z2345 62),Z3574,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1169 71),(R (R Z2376 u106 106) u126 126),Z3585⟩,⟨(R u1 Z395 1),(R u30 Z1503 30),Z2654,Z3823⟩,⟨Z635,Z1765,(R Z2883 u64 64),Z4045⟩,⟨Z922,(R u57 (R u42 Z2070 42) 57),(R u124 Z3297 124),Z922⟩⟩,⟨⟨Z158,Z1212,(R Z2430 u103 103),Z3654⟩,⟨Z493,Z1571,(R u37 Z2703 37),Z3866⟩,⟨(R u71 Z740 71),Z1844,(R u57 Z2923 57),Z4161⟩,⟨(R Z968 u67 67),Z2203,Z3328,(R Z968 u67 67)⟩⟩,⟨⟨(R Z190 u67 67),(R u57 Z1250 57),Z2485,Z3715⟩,⟨Z538,Z1594,Z2795,(R (R Z3942 u26 26) u90 90)⟩,⟨Z778,(R u37 Z1907 37),(R u124 Z3095 124),Z778⟩,⟨Z1000,(R u42 Z2236 42),Z3417,Z1000⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1392 u92 92) u123 123),Z2616,Z3763⟩,⟨Z569,Z1641,Z2841,Z3994⟩,⟨Z803,Z2029,Z3231,Z803⟩,⟨Z1115,(R u101 Z2304 101),Z3505,Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1175 71),Z2389,Z3615⟩,⟨(R (R Z436 u89 89) u105 105),(R u62 (R u30 Z1515 30) 62),(R u50 Z2663 50),Z3828⟩,⟨Z682,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2888,Z4071⟩,⟨Z935,(R u42 Z2128 42),(R u124 Z3307 124),Z935⟩⟩,⟨⟨Z178,Z1219,Z2453,Z3663⟩,⟨Z503,Z1580,(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨(R u71 Z748 71),Z1866,(R u57 Z2927 57),(R u71 Z748 71)⟩,⟨Z972,(R (R Z2219 u105 105) u123 123),Z3337,Z972⟩⟩,⟨⟨Z287,Z1349,(R u57 (R u50 Z2493 50) 57),Z3721⟩,⟨Z546,Z1600,Z2808,Z3953⟩,⟨Z787,(R u101 Z1933 101),(R u62 (R u57 Z3111 57) 62),Z787⟩,⟨(R Z1021 u92 92),(R u124 Z2255 124),Z3427,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z344 7),Z1402,Z2630,Z3778⟩,⟨Z577,(R (R Z1655 u92 92) u94 94),(R Z2855 u103 103),(R (R Z4017 u26 26) u90 90)⟩,⟨(R u65 Z849 65),(R Z2034 u39 39),(R Z3235 u64 64),(R u65 Z849 65)⟩,⟨(R Z1126 u94 94),Z2329,Z3510,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1191,(R Z2408 u39 39),Z3619⟩,⟨(R u42 Z455 42),Z1554,Z2680,Z3833⟩,⟨(R Z702 u94 94),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2908,Z4110⟩,⟨Z948,(R (R u42 Z2141 42) u58 58),(R Z3314 u126 126),Z948⟩⟩,⟨⟨Z182,Z1223,(R Z2461 u64 64),Z3689⟩,⟨Z522,Z1584,(R u62 (R u50 Z2758 50) 62),Z3879⟩,⟨Z764,Z1870,(R u57 Z3011 57),Z764⟩,⟨Z984,Z2223,Z3372,Z984⟩⟩,⟨⟨Z293,Z1365,(R (R u50 Z2562 50) u58 58),Z3735⟩,⟨Z552,Z1606,Z2821,(R (R Z3962 u26 26) u90 90)⟩,⟨Z794,(R u101 Z1939 101),(R u57 Z3118 57),Z794⟩,⟨Z1054,(R u124 Z2259 124),Z3434,Z1054⟩⟩,⟨⟨(R u71 Z366 71),Z1487,(R (R Z2644 u113 113) u123 123),Z3784⟩,⟨(R Z595 u92 92),(R u50 (R u42 Z1726 42) 50),Z2859,(R (R Z4026 u26 26) u90 90)⟩,⟨(R u50 Z877 50),Z2052,Z3257,(R u50 Z877 50)⟩,⟨(R u7 Z1139 7),(R u42 Z2340 42),Z3545,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z87,Z1202,Z2415,Z3647⟩,⟨(R (R Z489 u90 90) u106 106),Z1560,(R u124 Z2691 124),Z3840⟩,⟨(R u7 Z722 7),Z1834,(R u57 Z2919 57),Z4143⟩,⟨Z958,Z2191,Z3322,Z958⟩⟩,⟨⟨Z186,Z1227,Z2479,Z3708⟩,⟨Z529,Z1589,(R u62 Z2768 62),Z3883⟩,⟨Z774,(R u101 Z1901 101),(R u57 Z3015 57),Z774⟩,⟨Z994,Z2228,Z3386,Z994⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1388 u89 89) u92 92),(R (R u50 Z2567 50) u58 58),Z3759⟩,⟨Z563,(R u30 Z1617 30),Z2833,Z3975⟩,⟨Z799,Z2022,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z799⟩,⟨Z1106,(R u124 Z2269 124),Z3446,Z1106⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1497 u94 94) u125 125),(R u50 Z2648 50),Z3791⟩,⟨(R Z620 u5 5),Z1751,Z2869,(R (R Z4033 u26 26) u90 90)⟩,⟨Z902,Z2056,(R Z3262 u123 123),Z902⟩,⟨(R u71 Z1161 71),(R u62 (R u42 Z2346 42) 62),Z3575,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1171 71),Z2382,Z3610⟩,⟨(R u65 Z415 65),(R u62 (R u30 Z1504 30) 62),Z2657,Z3824⟩,⟨(R Z647 u69 69),Z1773,(R Z2884 u64 64),Z4046⟩,⟨Z924,(R u57 (R u42 Z2074 42) 57),Z3298,Z924⟩⟩,⟨⟨Z161,Z1213,(R Z2432 u103 103),Z3656⟩,⟨Z494,Z1572,Z2722,Z3868⟩,⟨(R u71 Z742 71),Z1853,(R u57 Z2924 57),(R u71 Z742 71)⟩,⟨(R Z969 u67 67),Z2205,Z3331,(R Z969 u67 67)⟩⟩,⟨⟨(R Z191 u67 67),(R u57 Z1251 57),Z2486,Z3716⟩,⟨(R Z540 u67 67),Z1595,(R (R Z2800 u114 114) u126 126),Z3943⟩,⟨Z779,(R u37 Z1908 37),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z779⟩,⟨(R Z1017 u92 92),(R u42 Z2238 42),Z3420,(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1393 u89 89) u123 123),Z2618,Z3764⟩,⟨Z570,Z1642,Z2843,Z3995⟩,⟨Z804,Z2030,(R Z3232 u64 64),Z804⟩,⟨Z1121,(R u101 Z2311 101),Z3506,Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1177,Z2392,Z3616⟩,⟨Z440,(R u62 (R u30 Z1516 30) 62),Z2666,Z3829⟩,⟨Z685,Z1799,Z2894,Z4072⟩,⟨(R Z943 u3 3),(R u42 Z2135 42),(R u124 Z3308 124),(R Z943 u3 3)⟩⟩,⟨⟨Z179,Z1220,(R Z2456 u64 64),Z3665⟩,⟨Z509,Z1581,Z2753,Z3876⟩,⟨(R u71 Z749 71),Z1867,(R u57 Z2928 57),(R u71 Z749 71)⟩,⟨Z973,(R (R Z2220 u105 105) u123 123),Z3339,Z973⟩⟩,⟨⟨Z288,Z1362,(R u57 (R u50 Z2497 50) 57),Z3722⟩,⟨Z547,Z1603,Z2811,Z3955⟩,⟨Z788,(R u101 Z1934 101),(R u62 (R u57 Z3112 57) 62),Z788⟩,⟨(R Z1022 u92 92),Z2256,Z3430,(R Z1022 u92 92)⟩⟩,⟨⟨Z360,Z1411,Z2639,Z3780⟩,⟨Z579,(R Z1657 u92 92),(R Z2856 u103 103),(R (R Z4018 u26 26) u90 90)⟩,⟨(R (R Z859 u89 89) u113 113),Z2048,(R Z3236 u64 64),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1127 u94 94),(R u42 Z2330 42),Z3512,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1195,Z2409,Z3620⟩,⟨(R Z461 u26 26),Z1557,(R u124 Z2681 124),Z3835⟩,⟨(R Z704 u94 94),Z1818,Z2909,Z4113⟩,⟨Z950,(R (R u42 Z2142 42) u58 58),Z3318,Z950⟩⟩,⟨⟨Z183,Z1224,Z2462,Z3690⟩,⟨Z523,Z1585,(R u62 (R u50 Z2764 50) 62),Z3880⟩,⟨Z765,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3012 57),Z765⟩,⟨Z991,(R u42 Z2224 42),Z3382,Z991⟩⟩,⟨⟨(R u7 Z305 7),Z1366,(R (R u50 Z2563 50) u58 58),Z3756⟩,⟨Z557,(R u30 Z1607 30),Z2824,Z3963⟩,⟨Z795,(R u101 Z1940 101),(R u62 (R u30 Z3167 30) 62),Z795⟩,⟨Z1058,(R u124 Z2266 124),Z3436,Z1058⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1494 u89 89) u94 94),(R Z2645 u123 123),Z3786⟩,⟨(R Z596 u92 92),(R u42 Z1727 42),Z2862,(R (R Z4027 u26 26) u90 90)⟩,⟨(R u50 Z880 50),Z2053,(R (R Z3258 u123 123) u125 125),(R u50 Z880 50)⟩,⟨(R u7 Z1146 7),(R u62 (R u42 Z2341 42) 62),Z3550,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨Z141,Z1205,Z2418,Z3651⟩,⟨(R (R Z490 u90 90) u106 106),Z1562,Z2692,Z3841⟩,⟨(R u7 Z723 7),Z1836,(R u57 Z2920 57),Z4146⟩,⟨Z961,Z2193,Z3323,Z961⟩⟩,⟨⟨Z187,Z1228,Z2482,Z3710⟩,⟨Z531,Z1590,(R u62 (R u50 Z2770 50) 62),Z3884⟩,⟨Z775,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u124 (R u122 Z3089 122) 124),Z775⟩,⟨Z995,Z2230,Z3388,Z995⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2594,Z3760⟩,⟨Z564,(R u30 Z1620 30),Z2834,Z3976⟩,⟨Z800,Z2023,Z3211,Z800⟩,⟨Z1108,(R Z2271 u106 106),Z3469,Z1108⟩⟩,⟨⟨Z386,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u50 Z2650 50),Z3792⟩,⟨Z626,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2875,Z4035⟩,⟨(R (R Z915 u90 90) u114 114),Z2057,(R (R Z3263 u123 123) u125 125),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z1163 71),(R u62 (R u42 Z2348 42) 62),Z3577,(R u71 Z1163 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1565726 ok1565726)
