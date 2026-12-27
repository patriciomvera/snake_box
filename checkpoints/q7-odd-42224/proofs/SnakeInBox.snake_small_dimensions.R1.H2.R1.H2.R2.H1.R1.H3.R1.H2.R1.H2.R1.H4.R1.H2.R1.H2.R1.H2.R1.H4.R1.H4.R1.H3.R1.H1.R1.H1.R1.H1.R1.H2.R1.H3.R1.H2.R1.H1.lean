import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1044928033423917192) (lf 1008925627905540248) (lf 3490139)) (node (lf 11879587985) (lf 1482915) (lf 1612349146718330950) (lf 117661166649416)) (node (lf 84628054252200188107194376) (lf 4228309023) (lf 131407344877742) (lf 84628054252200188107194376)) (node (lf 106113677861009) (lf 100344827939109294114897932) (lf 3244315) (lf 106113677861009))) (node (node (lf 7231862348606289805445) (lf 33538393350157) (lf 53332555702301) (lf 3260783)) (node (lf 29138736029701) (lf 1396146674501730326) (lf 15638257865) (lf 29138736029701)) (node (lf 120409073885339) (lf 11806208974138999439392) (lf 1711436585126035516) (lf 120409073885339)) (node (lf 29140078370853) (lf 62127843385361) (lf 3391789) (lf 29140078370853))) (node (node (lf 110512261243017) (lf 12819226795) (lf 139103053717661) (lf 3391869)) (node (lf 117110136316053) (lf 1414164371881812010) (lf 62129722712109) (lf 117110136316053)) (node (lf 2080595991) (lf 13490495621) (lf 3195139) (lf 2080595991)) (node (lf 12148056197) (lf 990910679573102740) (lf 3391803) (lf 12148056197))) (node (node (lf 1302673) (lf 91882494582086001678942224) (lf 53332689952801) (lf 1277980)) (node (lf 118207768879251) (lf 68723839311917) (lf 16980484269) (lf 118207768879251)) (node (lf 53328528777241) (lf 99135754527527676485877768) (lf 3244303) (lf 53328528777241)) (node (lf 127005875364007) (lf 53332287348761) (lf 3539273) (lf 127005875364007)))) (node (node (node (lf 1089541) (lf 32438747504683) (lf 1558297154291458074) (lf 3375457)) (node (lf 10134659219) (lf 1499283) (lf 131407277777095) (lf 1753174)) (node (lf 972865490711134356) (lf 106115691372719) (lf 13577312605488510992432) (lf 972865490711134356)) (node (lf 8264866511433774596240) (lf 14832738501) (lf 3522845) (lf 8264866511433774596240))) (node (node (lf 22541666230281) (lf 90673421238059478307602444) (lf 139103322218715) (lf 3375473)) (node (lf 46731190509573) (lf 104465886920854) (lf 16175145161) (lf 46731190509573)) (node (lf 15944730714125) (lf 140750441922720) (lf 17181941980) (lf 15944730714125)) (node (lf 99517145063587) (lf 123709085524113) (lf 3375413) (lf 99517145063587))) (node (node (lf 24740152582149) (lf 26941189365801) (lf 6510338139) (lf 3408255)) (node (lf 117110136283269) (lf 35738222026797) (lf 16175177963) (lf 117110136283269)) (node (lf 10805829783) (lf 954875284611965060) (lf 3318163) (lf 10805829783)) (node (lf 56627600613411) (lf 1540282755513507862) (lf 3350935) (lf 56627600613411))) (node (node (lf 1187857) (lf 106114751766697) (lf 12986944727638820388896) (lf 1376296)) (node (lf 100615985488019) (lf 1564735) (lf 7584211051) (lf 100615985488019)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 3375377) (lf 35736342700049)) (node (lf 22542605918217) (lf 48933972287513) (lf 3391821) (lf 22542605918217)))) (node (node (node (lf 10000343173) (lf 129204361732267) (lf 1810525) (lf 3490145)) (node (lf 1220629) (lf 1482805) (lf 1071984270166769830) (lf 2064508)) (node (lf 1269787) (lf 864796144299262110) (lf 9445818464107210014896) (lf 1269787)) (node (lf 2886000675) (lf 1712209) (lf 3309863) (lf 2886000675))) (node (node (lf 9740205152083120300036) (lf 1062944631225090188) (lf 123709890928845) (lf 3482023)) (node (lf 99516339626131) (lf 35737953558569) (lf 1925227) (lf 99516339626131)) (node (lf 720662262378037388) (lf 1613893) (lf 25636487230) (lf 720662262378037388)) (node (lf 99517413531813) (lf 1744981) (lf 3522869) (lf 99517413531813))) (node (node (lf 42334217674757) (lf 62126769446959) (lf 6376087639) (lf 3539327)) (node (lf 30238650343447) (lf 33539064504349) (lf 15906726061) (lf 30238650343447)) (node (lf 14966579355) (lf 127008023060679) (lf 3424517) (lf 14966579355)) (node (lf 10847144907794660253730) (lf 122060287959190) (lf 3473729) (lf 10847144907794660253730))) (node (node (lf 5435957257) (lf 132504104607913) (lf 15906709701) (lf 100067638165556)) (node (lf 963857191877664914) (lf 4362592311) (lf 7449960551) (lf 963857191877664914)) (node (lf 106113677910169) (lf 1794253) (lf 3293463) (lf 106113677910169)) (node (lf 89464347826474012186542088) (lf 119311441764505) (lf 3211601) (lf 89464347826474012186542088)))) (node (node (node (lf 13221601413) (lf 1053944578930204834) (lf 51133398294557) (lf 3457383)) (node (lf 29139004465171) (lf 1499191) (lf 62129454243881) (lf 29139004465171)) (node (lf 10404368998033204142098) (lf 11806208975238779568176) (lf 1024085) (lf 10404368998033204142098)) (node (lf 11476983971) (lf 53331750395921) (lf 3506473) (lf 11476983971))) (node (node (lf 110512261111941) (lf 7449468971) (lf 123709890863261) (lf 3449251)) (node (lf 99516339658901) (lf 35737953542169) (lf 15906726059) (lf 99516339658901)) (node (lf 990879889489035404) (lf 1459212463857246212) (lf 141304224555201) (lf 990879889489035404)) (node (lf 12148088997) (lf 120960776315076) (lf 3473719) (lf 12148088997))) (node (node (lf 95118293049477) (lf 35737416605713) (lf 123710025162911) (lf 94568469331996)) (node (lf 10256632915856673923090) (lf 35738221977645) (lf 16175177901) (lf 10256632915856673923090)) (node (lf 35736342749213) (lf 1646665) (lf 3178761) (lf 35736342749213)) (node (lf 100617059377319) (lf 1777753) (lf 3227973) (lf 100617059377319))) (node (node (lf 10805715085) (lf 8855234388183685070992) (lf 15570862244) (lf 109963645616186)) (node (lf 13745439023113) (lf 4228341815) (lf 132507192090855) (lf 13745439023113)) (node (lf 106113677893785) (lf 6241787981) (lf 3473689) (lf 106113677893785)) (node (lf 128104984289447) (lf 119311307448473) (lf 3359063) (lf 128104984289447))))) (node (node (node (node (lf 1204357) (lf 1044931881915957384) (lf 1008925627771322520) (lf 3211615)) (node (lf 14027071633) (lf 1482899) (lf 1612349146718330918) (lf 1638472)) (node (lf 88520954929289) (lf 106115691405495) (lf 1974385) (lf 88520954929289)) (node (lf 123705863905425) (lf 14027432133) (lf 3277083) (lf 123705863905425))) (node (node (lf 1122313) (lf 59927477755949) (lf 68725987057693) (lf 3285391)) (node (lf 46730922074117) (lf 1396149973036613654) (lf 15638257833) (lf 46730922074117)) (node (lf 120409073868947) (lf 141300197630113) (lf 141304224653533) (lf 120409073868947)) (node (lf 24741763391493) (lf 62128917192721) (lf 3522861) (lf 24741763391493))) (node (node (lf 756688309946753156) (lf 16040452263) (lf 139103053652125) (lf 3416479)) (node (lf 99516339626117) (lf 1414164371881811994) (lf 68726792478765) (lf 99516339626117)) (node (lf 6375596059) (lf 14295867589) (lf 3227907) (lf 6375596059)) (node (lf 6641602578041397330052) (lf 1761367) (lf 3440955) (lf 6641602578041397330052))) (node (node (lf 1433745) (lf 106114751783081) (lf 12986944728738600517712) (lf 100066832859176)) (node (lf 100615985504407) (lf 68723839311901) (lf 15906480301) (lf 100615985504407)) (node (lf 35736342732817) (lf 99135754527527676485861384) (lf 3260687) (lf 35736342732817)) (node (lf 819750800968704162) (lf 48934106505241) (lf 3195211) (lf 819750800968704162)))) (node (node (node (lf 2483101701) (lf 32438613270563) (lf 14967087323) (lf 3408225)) (node (lf 1220755) (lf 1532067) (lf 130857454854342) (lf 1835104)) (node (lf 972861642219094152) (lf 106115691372703) (lf 13577312605488242360368) (lf 972861642219094152)) (node (lf 8265006124671624773776) (lf 15906480325) (lf 3391779) (lf 8265006124671624773776))) (node (node (lf 40133852274697) (lf 792728653582860428) (lf 139103053766869) (lf 3408241)) (node (lf 86321931657363) (lf 35737953558581) (lf 16175145129) (lf 86321931657363)) (node (lf 85837127537679366701088780) (lf 1153027620231053472) (lf 16980476124) (lf 85837127537679366701088780)) (node (lf 11342749859) (lf 1008921229187940496) (lf 3391797) (lf 11342749859))) (node (node (lf 24740957921293) (lf 35737416622125) (lf 6510338135) (lf 3441023)) (node (lf 6641530511650192507012) (lf 35738222026781) (lf 139104396091627) (lf 6641530511650192507012)) (node (lf 12819112095) (lf 1630279) (lf 3326211) (lf 12819112095)) (node (lf 30239724216359) (lf 1540279456911376406) (lf 3375425) (lf 30239724216359))) (node (node (lf 5435957261) (lf 132503030833321) (lf 9445746397716005126304) (lf 98967589650476)) (node (lf 118209782145171) (lf 35738356244535) (lf 7584211047) (lf 118209782145171)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 3457297) (lf 53328528744465)) (node (lf 57727112224777) (lf 53332287234073) (lf 3440973) (lf 57727112224777)))) (node (node (node (lf 11074084997) (lf 129204227498147) (lf 53332555817045) (lf 3514795)) (node (lf 15944596496403) (lf 11363464596172608667668) (lf 130857387475110) (lf 15944596496403)) (node (lf 32437673631771) (lf 860289795624386718) (lf 8892402629997261095088) (lf 32437673631771)) (node (lf 1306066984232058915) (lf 53331750395977) (lf 3375401) (lf 1306066984232058915))) (node (node (lf 92918464454789) (lf 1062946280693858444) (lf 139103322218709) (lf 3506545)) (node (lf 117108525670547) (lf 35737953558553) (lf 7449976939) (lf 117108525670547)) (node (lf 990879889489084564) (lf 46734412161093) (lf 25636356158) (lf 990879889489084564)) (node (lf 95119098552453) (lf 12544200349672429617172) (lf 3359031) (lf 95119098552453))) (node (node (lf 42334217805837) (lf 35737416605737) (lf 6376054815) (lf 92369177608216)) (node (lf 47832447000599) (lf 33539064438813) (lf 139104127639725) (lf 47832447000599)) (node (lf 14966579351) (lf 14362935495) (lf 3482023) (lf 14966579351)) (node (lf 10847144912193109418018) (lf 118761685827734) (lf 3506497) (lf 10847144912193109418018))) (node (node (lf 5436219409) (lf 132503030800529) (lf 15906414757) (lf 1474612)) (node (lf 963870386419851410) (lf 4362592303) (lf 7449960495) (lf 963870386419851410)) (node (lf 123705863954585) (lf 1925339) (lf 3375385) (lf 123705863954585)) (node (lf 89464347826477860678582280) (lf 123709622509769) (lf 3342673) (lf 89464347826477860678582280)))) (node (node (node (lf 11074183301) (lf 1417261) (lf 53332555767885) (lf 3506535)) (node (lf 15944596496389) (lf 34638307581975) (lf 57731273269289) (lf 15944596496389)) (node (lf 10404369013426501148690) (lf 11806208975238779568160) (lf 1024053) (lf 10404369013426501148690)) (node (lf 1351717) (lf 62127843418129) (lf 3522857) (lf 1351717))) (node (node (lf 92919001391241) (lf 12819243183) (lf 139103322218653) (lf 3187075)) (node (lf 117108525703317) (lf 31339638497305) (lf 16040943787) (lf 117108525703317)) (node (lf 2214846491) (lf 117111747322053) (lf 141303419248833) (lf 2214846491)) (node (lf 11342749829) (lf 120960776315028) (lf 3506487) (lf 11342749829))) (node (node (lf 918820095555379332) (lf 62126769446957) (lf 123160269373598) (lf 100066027552796)) (node (lf 10256777031044749778962) (lf 35738221977629) (lf 139104396091597) (lf 10256777031044749778962)) (node (lf 53328528793625) (lf 44535120437257) (lf 3326217) (lf 53328528793625)) (node (lf 127005338443943) (lf 53332287348821) (lf 3342663) (lf 127005338443943))) (node (node (lf 11879456909) (lf 8855301943827363070096) (lf 15839297700) (lf 1523770)) (node (lf 84628054252200188107210772) (lf 4228341807) (lf 131957436268774) (lf 84628054252200188107210772)) (node (lf 123705863938201) (lf 7315529805) (lf 3490073) (lf 123705863938201)) (node (lf 128104447385737) (lf 123709622395033) (lf 3424599) (lf 128104447385737))))) (node (node (node (node (lf 1335443) (lf 1044931881915941000) (lf 1794139) (lf 3293535)) (node (lf 14027202705) (lf 1532087) (lf 1612345848116068390) (lf 117661971955796)) (node (lf 720660063086346376) (lf 106115691405487) (lf 62129856716849) (lf 720660063086346376)) (node (lf 123708011454617) (lf 14832771277) (lf 3375389) (lf 123708011454617))) (node (node (lf 22541666164741) (lf 90671650296583557193433100) (lf 51132995575837) (lf 3309935)) (node (lf 46732801155093) (lf 12819292327) (lf 132506789404841) (lf 46732801155093)) (node (lf 1286173) (lf 106115624206496) (lf 140754468831452) (lf 1286173)) (node (lf 29140078338053) (lf 12396716465226405969936) (lf 3178801) (lf 29140078338053))) (node (node (lf 900803498022609028) (lf 8781505959783715651750) (lf 1826911) (lf 3359103)) (node (lf 117108525670533) (lf 1414164371814563866) (lf 68727060930605) (lf 117108525670533)) (node (lf 6375596055) (lf 117111747289221) (lf 3252619) (lf 6375596055)) (node (lf 1368103) (lf 52232775720983) (lf 3506491) (lf 1368103))) (node (node (lf 1433759) (lf 132503030849705) (lf 12986944728738600517664) (lf 105564391079976)) (node (lf 118208171548823) (lf 33538661785629) (lf 139104127393965) (lf 118208171548823)) (node (lf 53328528777233) (lf 119310502125765) (lf 3293455) (lf 53328528777233)) (node (lf 1035927981531652258) (lf 53332287332425) (lf 3244363) (lf 1035927981531652258)))) (node (node (node (lf 4630585349) (lf 58827831877675) (lf 14967070875) (lf 3440993)) (node (lf 10403111059) (lf 1532051) (lf 130857454854310) (lf 1884262)) (node (lf 972865490711134344) (lf 864796144299327662) (lf 13577312604388730732592) (lf 972865490711134344)) (node (lf 1335331) (lf 13758931085) (lf 3211559) (lf 1335331))) (node (node (lf 40134926016521) (lf 1062946280693907620) (lf 121510733455517) (lf 3441009)) (node (lf 99516071190675) (lf 31339772813353) (lf 15638012073) (lf 99516071190675)) (node (lf 85837127663781805736280084) (lf 1153027620231053472) (lf 140754468831452) (lf 85837127663781805736280084)) (node (lf 11611185315) (lf 1080978823225868432) (lf 3473717) (lf 11611185315))) (node (node (lf 42334217707533) (lf 62125695688749) (lf 53332690001951) (lf 3473791)) (node (lf 1237015) (lf 68723839311931) (lf 132507057873069) (lf 1237015)) (node (lf 14966595743) (lf 56630687899719) (lf 3350935) (lf 14966595743)) (node (lf 56628003282983) (lf 12617996333166656798742) (lf 3408193) (lf 56628003282983))) (node (node (lf 2214731785) (lf 132504104607917) (lf 9445746397715736690848) (lf 102266124582956)) (node (lf 118209782210711) (lf 35738356244511) (lf 62129856897071) (lf 118209782210711)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 3211543) (lf 53330676293657)) (node (lf 89462576903014139050622984) (lf 123709622509781) (lf 3457357) (lf 89462576903014139050622984)))) (node (node (node (lf 13221568645) (lf 129205167038635) (lf 68725987057755) (lf 3539297)) (node (lf 29138736029715) (lf 12148056213) (lf 1908841) (lf 29138736029715)) (node (lf 32437539397651) (lf 1581121) (lf 9445818464106941382832) (lf 32437539397651)) (node (lf 11208532131) (lf 62127843418185) (lf 3424553) (lf 11208532131))) (node (node (lf 92919001325701) (lf 7449485359) (lf 123709890928797) (lf 3539313)) (node (lf 117110136283283) (lf 31339772715033) (lf 7449960491) (lf 117110136283283)) (node (lf 990879889489084556) (lf 46734143692805) (lf 141304224686305) (lf 990879889489084556)) (node (lf 11611218085) (lf 121510599237829) (lf 3408183) (lf 11611218085))) (node (node (lf 86321394720901) (lf 26941055115281) (lf 12913153249393756520478) (lf 109961363914776)) (node (lf 47832446984211) (lf 68723570860077) (lf 16980517101) (lf 47832446984211)) (node (lf 8191210140627843104918) (lf 15436677319) (lf 3547567) (lf 8191210140627843104918)) (node (lf 100616656707747) (lf 999917878962077846) (lf 3522881) (lf 100616656707747))) (node (node (lf 82209907429036952849055752) (lf 132504104607889) (lf 15839592644) (lf 105565330604086)) (node (lf 1253401) (lf 4362592287) (lf 7449927727) (lf 1253401)) (node (lf 123708011454623) (lf 15705260236) (lf 3408153) (lf 123708011454623)) (node (lf 89464347826477860678565896) (lf 123709622493385) (lf 3391829) (lf 89464347826477860678565896)))) (node (node (node (lf 13221666949) (lf 26941055131685) (lf 53332555767837) (lf 3539303)) (node (lf 29139004497941) (lf 1396149973103861798) (lf 62129453998121) (lf 29139004497941)) (node (lf 120407194837147) (lf 11806208975238779502624) (lf 696373) (lf 120407194837147)) (node (lf 24741763391523) (lf 62128917192777) (lf 3309867) (lf 24741763391523))) (node (node (lf 110511187435657) (lf 16040468655) (lf 139103053717709) (lf 3219847)) (node (lf 99516071190661) (lf 35737953443865) (lf 130857723322538) (lf 99516071190661)) (node (lf 4228128799) (lf 14295834821) (lf 141304157569248) (lf 4228128799)) (node (lf 12148121765) (lf 118761551593620) (lf 3522871) (lf 12148121765))) (node (node (lf 918828891648401540) (lf 62125695672337) (lf 122610177982622) (lf 102265050841116)) (node (lf 10256777044239291965458) (lf 68723839311925) (lf 139104396091565) (lf 10256777044239291965458)) (node (lf 53330676293663) (lf 99135164195684672269221896) (lf 3162383) (lf 53330676293663)) (node (lf 127005875314855) (lf 48934106603545) (lf 3375433) (lf 127005875314855))) (node (node (lf 11879456905) (lf 1499317) (lf 129757942939812) (lf 1572928)) (node (lf 84628054252196339615170568) (lf 4228341791) (lf 131957436268718) (lf 84628054252196339615170568)) (node (lf 106113677893777) (lf 5436448781) (lf 3522841) (lf 106113677893777)) (node (lf 792726454291169416) (lf 1008925627905638600) (lf 3490135) (lf 792726454291169416))))) (node (node (node (node (lf 10872832132) (lf 1400875) (lf 6376087579) (lf 3318163)) (node (lf 1812127763) (lf 1499299) (lf 1612349146650951718) (lf 1736788)) (node (lf 7969714099905612644488) (lf 106115691405471) (lf 13577312605488510992464) (lf 7969714099905612644488)) (node (lf 123708011454609) (lf 15906513101) (lf 3391773) (lf 123708011454609))) (node (node (lf 40134925950981) (lf 90673421238057828838834188) (lf 123709890978005) (lf 3342703)) (node (lf 29139004465157) (lf 12282290327) (lf 128108608430249) (lf 29139004465157)) (node (lf 18143888236565) (lf 140750441922736) (lf 17181941996) (lf 18143888236565)) (node (lf 95119098552483) (lf 132506252353737) (lf 3309873) (lf 95119098552483))) (node (node (lf 1155085) (lf 1450033) (lf 53332690034775) (lf 3383707)) (node (lf 117110136348821) (lf 35738222026805) (lf 62129722466349) (lf 117110136348821)) (node (lf 6375858207) (lf 14295801989) (lf 3293443) (lf 6375858207)) (node (lf 30239321546787) (lf 1540282755513507910) (lf 3522875) (lf 30239321546787))) (node (node (lf 11678236816) (lf 132504104607919) (lf 12986944728738332016672) (lf 109962437656616)) (node (lf 118209782161559) (lf 68723570745373) (lf 1957999) (lf 118209782161559)) (node (lf 53330676293661) (lf 128107668906183) (lf 3326223) (lf 53330676293661)) (node (lf 1384489) (lf 53332287332377) (lf 3342667) (lf 1384489)))) (node (node (node (lf 78582687194285503361908741) (lf 10994736874783114616866) (lf 122060556427418) (lf 3473761)) (node (lf 1237139) (lf 837769598329962642) (lf 127558852591782) (lf 1966192)) (node (lf 972865490711117960) (lf 864796144299327646) (lf 9445818464107210014928) (lf 972865490711117960)) (node (lf 2617548835) (lf 15906611405) (lf 3227943) (lf 2617548835))) (node (node (lf 40134926082057) (lf 1062946280693907596) (lf 139103053766813) (lf 3457393)) (node (lf 117108257235091) (lf 31339772813337) (lf 132506789159081) (lf 117108257235091)) (node (lf 85837127663781805736230924) (lf 140750441808032) (lf 25636487262) (lf 85837127663781805736230924)) (node (lf 12148056227) (lf 1080987069898653840) (lf 3506485) (lf 12148056227))) (node (node (lf 24740957888517) (lf 35737416622121) (lf 6510338079) (lf 3506559)) (node (lf 30238247673875) (lf 33539064504365) (lf 16980484331) (lf 30238247673875)) (node (lf 10671579287) (lf 179226167279687) (lf 3391749) (lf 10671579287)) (node (lf 56628540153895) (lf 122060287959238) (lf 3440961) (lf 56628540153895))) (node (node (lf 3288473609) (lf 106114751733905) (lf 9445746396616225063072) (lf 1409068)) (node (lf 819742003801809042) (lf 4362592315) (lf 7584210991) (lf 819742003801809042)) (node (lf 53330676293649) (lf 181426532859980) (lf 3227927) (lf 53330676293649)) (node (lf 89464347826477860678582308) (lf 119311441764553) (lf 3178833) (lf 89464347826477860678582308)))) (node (node (node (lf 10000375941) (lf 837765199746654370) (lf 53332555816989) (lf 3359079)) (node (lf 46730922074131) (lf 12148048020) (lf 62129454243913) (lf 46730922074131)) (node (lf 50031738724379) (lf 96716463925156082222497824) (lf 9445818463007429755056) (lf 50031738724379)) (node (lf 1351843) (lf 62128917192781) (lf 3457321) (lf 1351843))) (node (node (lf 110511187370117) (lf 3154468903) (lf 139103322218701) (lf 3252619)) (node (lf 86321931657349) (lf 35737953542185) (lf 16040960235) (lf 86321931657349)) (node (lf 990878240020267148) (lf 46734412128261) (lf 141304224686273) (lf 990878240020267148)) (node (lf 99517145063557) (lf 121510330671253) (lf 3424567) (lf 99517145063557))) (node (node (lf 95118293082253) (lf 62125695672361) (lf 123710025195735) (lf 1245208)) (node (lf 47832447049751) (lf 68723570860061) (lf 16175177933) (lf 47832447049751)) (node (lf 1318945) (lf 15436792007) (lf 3383707) (lf 1318945)) (node (lf 127004935774371) (lf 122060220711062) (lf 3547567) (lf 127004935774371))) (node (node (lf 9731940489) (lf 8855301943827497320616) (lf 15839592612) (lf 1490998)) (node (lf 18143619768341) (lf 34638576148511) (lf 13503521126143666995246) (lf 18143619768341)) (node (lf 88521223381137) (lf 5436448837) (lf 3424537) (lf 88521223381137)) (node (lf 92919941079177) (lf 123709622493337) (lf 3539285) (lf 92919941079177)))) (node (node (node (lf 13221798021) (lf 59926672416805) (lf 68725987057741) (lf 3211631)) (node (lf 46731190542357) (lf 1396149973103861782) (lf 16175145191) (lf 46731190542357)) (node (lf 120407060603027) (lf 11806208975238511067168) (lf 2072701) (lf 120407060603027)) (node (lf 29140078338083) (lf 53331750363153) (lf 3375405) (lf 29140078338083))) (node (node (lf 110512261177481) (lf 11745452199) (lf 121510330736797) (lf 3375485)) (node (lf 117108257235077) (lf 1531963) (lf 1941613) (lf 117108257235077)) (node (lf 6375612447) (lf 117111478853765) (lf 141303352131776) (lf 6375612447)) (node (lf 11611185285) (lf 120960574849172) (lf 3359035) (lf 11611185285))) (node (node (lf 148437157003280) (lf 62126769446953) (lf 1843297) (lf 123155772080156)) (node (lf 100615582834835) (lf 35738221912093) (lf 16980484301) (lf 100615582834835)) (node (lf 35736342732825) (lf 99135754491495030974873608) (lf 3211535) (lf 35736342732825)) (node (lf 127005875298467) (lf 53332287348809) (lf 3424585) (lf 127005875298467))) (node (node (lf 14026940553) (lf 1532085) (lf 1892455) (lf 116561655005256)) (node (lf 84628054252200188107210760) (lf 4228309039) (lf 131957436235950) (lf 84628054252200188107210760)) (node (lf 123708011454621) (lf 5167947789) (lf 3195163) (lf 123708011454621)) (node (lf 1044931881915957412) (lf 977398781112287384) (lf 3391835) (lf 1044931881915957412))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x101c10681350232011c2c1857f0bd6158c30184f7005205a403a83a308a9188e12982c906320b0c2e085cc8c03094c3a545c782c210741f386230b8d17fe17c82b50bfe1cba2a3c2810506001a1b0c09f0c010cd601783eb06c1013e054804f066a009c0d185468c33034c07e4605856a0f6430c82530cf61984175809f02be181418c45e3820218bc07d45758ae615d42d98587053a03cc09781c70096178a31bc2090d4918c634685330d721d0a317c029004a16cc2ff4623873a15f43b240fd81fa15cc2d9872e87d3095c28643218a1a0c5e2ca862c83e3071c0ce81f0829f094c0af83210b961b3c2d983dd07d20bac18b86830d121a341a88621029e0f52310c4450a65187e15882b30ca5186630c86590592197230cc2cb05be19b2309c20b0581181e30382eb0cda19e4129802f06421d1c0804607863618162e585cf0b6615f4300c0fb0202009401485ff81e61c040e3829c829f033439740f383960a72046c14f011a03ca091c12308ae103a2fec28d0516001a1c5c38f07160efa2e4c01900b5152e2e4854a8ab717242ad405f8c0e017a000c607000117b630386048bd7188c310458f8c6e163a2b7c6370add175e31e87268a8318f42a045518c7615422cdc5d70b35168e2eb85a2801f18e400745df8c72177a2b4c6430ad1158632185608327190c0c945478c86151a2e0c6430b81102630984088bd3184c2fe45658c62159203ac63100e9162e318862e8ad718c430c44098c0210222b4c5ff08110e062f583808acb17b41c045618bd20e020c9c58b032501d62b580748abb15a403a405f8aca017a2a8c55d00bd153e2b0805e801f154400745478a9e003a000c5470001152e2a580008bc70b4c35345c787ca1d6a18bc2c9062d08fe1ee85c6833308fc0cc45c781a60f222b1c56300bd15b606d806f800201bc2b645418a820002019c03303f916fe0e781f08b03175c2e345438c8e16fa040c0810e090c3e08c80010a861602186c30f00ca0c321b7c36f09ee178c31e861e8efb136423e445188a6114436f477b80c6018418945638c46158a070c0e107a11de607383d08eef0834160477589ce14c23b9c40b079d1dc6185830900cd15c613785708edf0e74286473f80721cfa3b6c0cd07a11dae066844507a1111e22383c68bb318dc2ec45e78bce0dba3b4c4bf0a551d9e215840e897712ec28947658c1a11a2380c0d1019e1a922cbc7010b2d1d8e069829e8b4b169402f476182c211a22bbc5770c7218343a8c3eb0eb11a7e1f587508afb18e42bb45558aaa15f22afc55f00bd16ae14985ab0201155e2ab80d30d3d154e2a985968ebf082c35045958c7216523aec49f08ed1d6e04f87508d531aa42ef4759873a11a23abc2cb0ead17962f2836e8eaf057c18d475581ce0f4a3a8c1610ea11d4e1f48751805e04023a7c4a308ed040e08181fc8e9b068c0fa474b85920c622bdc6130af51d261a084788e8f1aa42bb473589461cd22edc7390376080423b8479071600541a4417382e6176a1b0c49d073a0d823a2c3510942123a3a1c1cf05391d0621583be8bf3191c2fc473f837608020a6c14d0102019a39ec34307711cee19e84a108f11ce60dd834708f11cde17883188e6b06ac23b426584ca019a399c4c908e91cc605f83bc84cf09d4133806680df18f42a0406d80de01b418f472f85f20a7a396c33d08e91cae27585068e530d441eb47278bc60dba392c6f706410c1e05d844107750c1618283068e47112c2994721867a0f0238fc70f0ce51c760d582008e3713ac2414719837a1c5e27084768b0f190c2c3471589aa11da389c38b07121492388c1dd04011c3e28e86868e1b0d441e9470b867a11e2384c1d503f90c1e18380668e0f076418482a88e0b08ec0a580668e07098c0ec82028e03154c2d646ff835608122c4c5550b1115c613180668a9315242b846fd86a2123a37dc56d0aff18f42bf45a18c86168237cc4e10a4d1bde149869d0b991bd61fc80af02151bce270852a87f70fec34546f187f21a1a377c1b9052d1bb61fc86988d6b1ad418c431785d60c5a375c52f0dd31b3c30446e788960f22372c5b30b251b8e36385728dc30be429946df80be0dbc2af863d0bc51b7621a83ba8db7110429446d988660eea308c6130c21190632086430c151b5e290862b8d5a18aa36ac5090a5e1b4e36786288d6b14c4322c6b50c891b0622585d58baa1b0429945bd8aaa16f2368c41d02ce1192367c6470c891b3615e831e8d97128c24646c9829e023407746c788961b162ab85f907911b0e22584648d83155432846bf888214aa35dc44b0d751af615982f10d77034c299829f0d73192c2dbc6390b6d1ade32585fb8c7217ea35ac6470b9516c62aa85b08b5716ac32185748d6702bc1dd45db8306019a2acc05f0062157431d85588acf176c2a6c05f0a9a159a358c42308c906660cc81e48d5f13640de84768d5b190c32046178c8e185a18bc2b104a6073c18b829d0d57172c2d9c6470b651aa631c85ce8d4f04bc096804f022a044c352c00100be150431e855e8a8b00042a1c5450a851a8e2aa85d48beb190c2fa46a180020dbc2a186370bc91a7e2d9829e8d3b190c2d545a58aba18ec2d2444d839e120a06bc0d7089a0f2234dc397084211a234cc33d07711a5e33d866f0d1e0b24175869584b60c62349c2ab0ce5) (q (ReplayFast.packedGroup 6 0x98c100801303fd080603180450e0501f603e804504011ffe208852a8ffb18443d247fb868e0ee23fcc673055e19da3fbc28d0cf5120624b84eb09011fd600e84788fe7075c24647f181d60f5a3f7c39f02de11a23f6c39f08cd1fae00f83be8fd300741a447e7802a07f2320c161084611a4320852086d707fc0098202807300e41a0836a8fcb0a1433d47e380ae04d23f0c2f309ea14c21d7c039037608121c3c387075d1ece3d986088fbf0be439147dd83721c2a3edc2ef0fb309fc33d471583721c5236ac2f901e519c628e86708abf1b542af844f0a651ae606982f905461ae439142a385f20a8a3ebc03f04091f3e0b682bd0f9d1b6605d83f9078119d61f686d88ccb0424008810c8cc719d433282ab0cc519d615b82ad0ce901f60ff807d04011f5615c831a8fa706ec0d580068fa3097c15b831889030d341ef844b0901011e267804689b7136c26583748f9f00bc1f581008f9b0b4c16147cb882e11242324463873a118a3e4c26f04c61dc403380e305511f1e06f86f48f8b039c1f883d28f87043c0a4810a8f83127c23a47bf893e1aba3dec44309b614aa3ddc27103fd1ee627c848c8f6f191439341cb8396071c35240ef82a603ba3dac5330dd21192317c62f0a610146286805106c51b7606386dc829f123c24581c509ce053a3d9c4eb0d9e1e1a3d8c2f50dbd13be27784e90dbd1ebe008801b04011eb600a801f04011eae1ce84970e551ac60b086b08f53030413947a78c9614ca35bc7870d6e0f32170c2e106311e961ce846681130f4c1e78153011203ba282c5050a611e8e1798251063d1e86066829e8f3f10ac1dd457f874615fa34fc09d0d3d1b161f087270d8a172a3cec39d093a142a366c39d07ca11a230dc16d0d991206240861b0bd20f1a2cbc5970c711e6e12f873688c310741ce83e502ce11823ccc1af0e151e5e0b080fa890b0d34242479589aa149a355c6ab063d0bb615882f105d9118623484610a191e4e0d681bf000d09ce1de8283050209ca3c8c4ab0e291e3e1fc83bc84e70d1c003426584e6099238dc2f1053d159e2758480869f185c38d41cd890612040e68567069d0096012809b02011e36143861d8512001a242c49b039e0ac4242861d0b7a1d0a3c5c52f0da6141a315c62b0a111e262be860c8f0f112c2974243856a1dfa0f1c24303c51df60de877c8f0b0af404f815f0ea51bae37584628f070a5c3c0c2830cb70a040e080068b1b163432d477f85f21aea3bac6b90ec50bde17c82ed8e861ae4079413b85da0c6c09d82c281a3034417b476f822204ca3b2c05902711d3617c853089e713cc298415b82b6034407f45458eb61514012874c8eb706740e381ee8e970164010418f83ea063c0f942f785ee0a7a393c16d06351c16177825f058e0c6236ac30105fe157a353c2cb0cb3059c18d458d8186001a209c41308c90dde1bc837707650d862a0858c81bb12841b0406f80de037209fc1450cb104f609e813f0a651a6e22786588cf30bec2778530801f003c334466d85de03ca32fc49d0edd003e00786530e3d16b62c585ac8cbb13ac297465985fa14ca329c27d0ced191e24c84eb0da9190e3ba848c8c7b0444222840e8c7713ac079862f8da61422316c4cf0a55181e17786008bff0bbc3ab45e385d203ca2efc1a10e4915e62e586cf0aeb0bbc391455d82da057c32f44618c2218ca1c0c24309f90d861a887450916090c27e81e3096e065423b41eb8a5e03f635b83c681f30bbc18c864501e503de1cf8393009903ce2758530801f003c34840518bbe18b2007c67b01e60be40078528808f137c1ba400f8d0e195c33e85390d1614dc3478623008e19843b4800e809b112422786de809300a40b58100808f0f9c15a82d3013e058420e83610aea178a007c257056a0bac1f380fd0b661b3c397829d0a6614c406781c7089213a40078091014603dc07c81390bfe152c02383a30bce01d420d860f08d1003e15a872f019e0f9c02485ff0346003a024c257005205ac1d181010af201d402680490d41003e15a872f01a217fc2a680250bce0e5c20d8051066e003c1c040fd84ae0ad417580fd0122025c05181390266011c08884610b6a1704162820b041a152c2a281ea88c30ad439785ff01ee03e41d1855c83d716e42db864b0a66112422785e70a9e0e5c014816b00e903f6314857304ae0ad417583e70c5e068c0ce860702d617fc38085b701fa192c0f5853308c21432317c593056a0bac1f3862f0ca216f43b18743053a1a2434681c50e8a1a0c31cc02f093a07d2317c6290b2615cc15a85330a62112c27384eb0d121a3431781ef03ea14340e3802508c2181a317c495093a122c1a886828c47187c2954361883a058415a82eb07ce15cc30483610d36119423485b70892192c29884e9089e0e8c36f461f89c219ba303c2b5020203ec01487008c0b0954025822886c30f9c15a816106c1178626a852c87ab166c2f042eb839613bc0a7c29d0d7214c2079c67b05d6195c343861f0c4619bc16486010b96173c2d986cf0afa1d8c3a186890d1a03cc302866102be027c0a7860701f60d44066862107a9188e37986908c07030c05880068bd71b241e8457f872e1b7a203c0010b3a083a079c2eb0c02172c36785430b66174417580f30e861d8c39785310a66033c068812504a60b2431182c10222) (ReplayFast.packedGroup 6 0x5de38e8378828300e41aa8755050a0c1c346868902ee050434143c7869a0f7c1e3466b87b61b42188c68b062219f22fdc44110761afa188c27d0cd200e433982b70e3e0c443308167050a19ec177881f0b961b3c2ba85330d1211143bc4311876219cc01c812501760c441b245df856e0b640d086f702c9118637c84610a7d0de607383d302160de41aa4567867a12a41b44447850202b2209c76f0d0d0f3613e867286f300dc3c643118d0e147c41083ba84cb0b7c294852b0bbe19aa0f5c4490825062e24b856681b303641e4414181fa19ea05ec14b03160c4201cc0bd0d1500861a08021007209941d740bd84fa02f208cc5190d0d02f633e8841017a19ca06cc5fb0c9615d43f240bd8d0e0fc4344844b017a1a343788683069a0f6406c866102ce0f1c0f585f90bf613c427a86090c961f2c0b183790f6214ca07ec44b069a03f206cc44b07b20a6407a8125050a19ec1778575058e194432785810bd20b0c1e68447010e050408c86fb01b121061d8871e907f14c43f084f1009903f607e8574907b14ac29484d50a7d20ee2ef85289073135425484768fdb138423d416585b2094c18c416382ca1fb20acc15902c6153a230c6f308c20c761c4831c8eb314a429585df89ba14fa230c4b90a7e1be20aec15d08c90c7625c84d50692007c3ae40bd84fa177a056c0ad017a001a171c68b083a19f40b3868f0a7e097c24e875908c2185425f86a3063a0b8c29386908edf146434845df8bbe077438f83f107f20d4c40345df8d1620e434486730cfa19a415b85df0cc20a1433d857985de15e435345df8bbe19cc33e8669056e1a2c41c86890a361a4438f8441050a19ec16382ef0aea19443518581103e0b0c0ab876e90730fc438f45df816e1e320dbc2530bbd06a60d481b7000d20de268847a810302043c6483583ba0aa2398c3470e6120ce0ee87c880a7131c029822890630d1c0df847a8ffb06040b880668f5f135c3a5c4c906e91c5e05b874a89c706d438b410f89c613441ba410987e20c1a072c109021e039401d80668e3b02dc05580068d4b0aa42d6878c8417082c3524511810a1442342c43106e91a0623d84e309a20dd421383b883bf077c247467f87f21ff202ac1d50e3900860dd80550041062e031818a82ef05dc1ed83e50d0105de34283df0cfd00f601e8177021d020601a81dd05520b143d78081020916b601a86650216020400d81fc861307741448287061216b2253c0b3094d110e217844306e90dae267847a858b07741b5878c84570b14103822a905f128c39c878c905b10cc1f6880290570d0c1ba47c18a521f04215837483a716440e94829867e0f02411c51f05b6208441147fd89421cb4023842b0d3103be07783ce8b5b128c2d645af8ffa16ba413c42b087a0dd22d6c7d30b5a01f2101c07f010a080a412c3ef0d31208e16c86228e8b1a3434487450d052086343866108821a421bcc46506f2119a40fc2ef058e0c6a2acc00d0ab11a5616c8694903b0fc43d4481b84861f6235ac2b705b21ad240cc2ef0fc9205e0d082928cb30b6c32c47bb895606e43dd4815819e0a82409c5c10b69204622184df0a551f5e15587d6901f0ab433b48058b661b3c38d876b8ed614ca11ec23d09f91fc634887dd8a3619ca190c639073a0c82369c0f30da61caa392c09d02be1c923ebc2f10d691f06293838f0a511eb6099813700f201723a3c2f9053916361418781052e0a042c6473f868e0efa382c16b005203fa37ec43f085a0dd2362c4cb0a4d1ade2ea87268cbb108c0b3844b07be1ed2266c215099a13e425e440f8242103a2edc03b020909ee15b870484ef09dc031827a8a8b0ad42a245c988961b1201cc1bb0071003e0f3800e8b5b1cfc2ed453d895a1f721d7c4ad075d13ee4028668897313543e044b7871a172222ec49904be07ba205c40b08b9121e06680230122042a1c3c33d07790e0e269852686cf034c1f08796857f1d1c07d42638b5a1432100c383075900fe1ec83eb07be195c3aa8688802b1fe43f286730ff2201433482b90cfa117c2818263002a080401f8357057e06ec0d5861c857f12b415f80390f190d9628d8690807312b41a08039070e11f2184c73f0c390806344868306a6120434680eb83ba201a00ac2630ce61fe44028669057219f422f850301ea0804346801509d619740e281d50c9a15ac07583090d06125c2414309895a0a243a48006857f09bc3eb40eb8376001c075871f0906121c24b834b0d060fbc1e942638ce61fe44028669057219f422f850301ea11142258689040200540ea82630376001c07587f107a20d541f7871e84c7201433487f908be19cc15c867d08961a2407a850304020054222878b054e0f441aa836506ce11e200ac2bf0a060a1c00a421989c208ca00ac289000e06ec0198771055203b403384b7002900ce1378032802b06ec1318309048a07f400a847b09720864270853d064d12de0dd84ff09f6098c25b81fd002a11ea100c1dd0dfa128c14382890402123400387d309fa1eb425b847c894f0314003403f83ba129c37e868907c21adc3b8803f04de080a35bc2a9019a123c246834b09ce1ada37ec1dd094e1bf239fc4ad0e7d203619e880b895a11d2404c34708f5201e251848e900b0aec3394803877220061a3878c8f170a9c1eb4703888a1e2a100c70303b2))) (q (q (ReplayFast.packedGroup 6 0x158a039c3e702da1074234839102de1b4418f866f09ba091c2fd406f86b613ca024c71f0ab6012429f868f00de19bc035825b02da0c7c03984110a5101ce1f3816d0ba618441cb81eb0b961b3c0ae846907460c42037c5290706110a024c71f0ab60124035c2b30ca5012602484110ba901262ad816d00921c7c03586510d461c9c18f824700e6175c337406b8ab605b4024871f00de01ac30a860b0d461c9c18f82470d0612bc039866f01fa0b241108223049619ec3de80970a66111421784db0a62139c28983910ac20cc4405409782da0f9c3da8445009a12c4217837480e706c426e80aa80d705b428183e703d605742348391017a17342e785a10bea15f434184af032a19bc035839906fa0dec1bb80a3012e09fc33d82c90a6208a41138235041501ae0b683e709e601c4039806b0202028c04b827f0cf60b242988229044a12cc3af4195836209ac26e822d0976110c29540bd87ce05b439385d702ba079c0df406f8ab605b402483e70e3e02f430a860f0d461c9c18f84850cde088411180fd0f6a01bc1c983330ac902f62ad816d00920f9c38f846508d21fbc1c9806f907e065434640498cd2156c0b682bd00921854351831f017a1c7a024c65d0ab61c7c31885cb0d9e173c2be83d10092094c33140498ab60af431885cf07ce05b4232844b08d2057438f85cb0b661b3c2be859507a217342d081eb0a06198c2f884f3009200a438280a3012e07b40e287450e86072403745f186fa0dec11485d785921f62279c3a50be217bc2eb84f30aa1198e34184a90d5e19ba1e8c16d07ce0af40108359005e100c07f80cd0a66111422583d10d1118c62ad86310e3d1976208883c8c6305b415e80bd063d17ee29884e70a26127c41f868c8be7113c3da44bb899612ea217c42f081d175626a852a8b4b0a04301455b8042195a018c3e7076611a4080807106ee0d6c1d280310ab617ca272c53109ca14ca18ec5e1063a12e220dc4d3042a08b2130c5a504c10e5e20d839708d1139622784ee894b139429541bf837e14c222ec1cf08b90c1e01681ca804300843454141894611e2010c67d0bf60084183814088fb128c346430781821bba0a0c67306ca05042ea4195894a1c520a0c631032a0aac17885fb02821a2423e851f0762198441080bb0775050615582f1060e05043304631832a147c2fd83b107e21a243188643904220f2318c2ab05e211f2300c091052d0576227815c837f0c7c2348235037d05be0b7831f00e611a22fdc70f0bab00842d6c57f0ce5169e10680f68aff0a0405686ee8a0b02e43774485836a1be43c8853e82cf059c16f831a8043008434543c78c9e17a41e3446388960f7c2314021804219f223ec6c10cb1050632c81410b9511863b5872e82830bc440240378afe13dc1b7862707321532010c037004205043d48672888f1e8438643e58fc2119407b846880ab16cc367862100a90596215882a80430d9433483e50042198c01b83b1004219dc17888230d121c8c32886a302ca0c6c33781670bf619821f2c3650042198c01b8141060e19dc17883b10cc2208c0b3831b100a172a1a0c34108f90f6e0e28642862313bc29842e3890a1d1a01bc0370cf909660e78746806f00dc33441bf80e6017c28285a704c100de01b8021037e0654178871f0d0e111c2e585d30b661b3c30880d70a620a743a184e7038a1a343a283e505c6127c24640d7889619aa01bc6610cd2104c3438021006e1c7c0ca868907b6112c0df82f10e46194432785bd0bd2184406b83c901aa151c14e883d001210440e5816f08c900de01b866881fb05bc12c831e806f1a1c3b781950e3e00840df82f102820c44222827f0cf600dc07e84610cde1804247c5cb0b66015201bc27f0cf60bc434687430b66172c300866f05020a0c00383cf006e0d52188c021037e0bc41888630890b16dc3d34311804206fc07e827f08c219ec33785d50c0101563b6829e806f00dc02a426580e211a207ec3510942037407e883882831a2c33e86690042050418883f107f2198433b82f104ca1a24341865d0d210996010831107e205043308677037e0f64132868905e21b04223c6a70fb1099617881670d12112c39187b50ca21044351831b05b609921bcc4a10e310c4638f82e1888e1e0a0cac0210ced0506345867d032a00841888669037e0fe43f8867705e20b843418691090a1c8c34686510d460504337827f0f7e19ec34782cd0f350c460ca844110790b861f8868883c719a40dfc67d056219da0cac71f01721e0a0bbc68d029b126c341414184a60b8207ec48f091606540f140d9838a124205ec24704a619bc26c81bd015708cc02c854680ab0d040df8716804309f434580210fe100e637a803e804319f405580390622008402a86890cc2059c38f80bd07be19fc34140bd8d12112c0ee86a5019a1b1c30484650822200a05bc4a30fa61c42055c0390622008402a81dd0d4a1a2406680ab060e1a1a055c44b07b6036202ac1dd01ce0a2441a82870b5a001a01fc0bf000d00861888039004200fc02a8357008212b41b683410f19015601c804101ce043402a82850179015602080e7021a0aa43c681d907a205341d7403f80720d543aa868906aa0a1434686830cf600fc07e4021862200e40a08041015612b402a800702ee02dc1ab87c3004102ae06f80ab0215) (ReplayFast.packedGroup 6 0x1cbc1618159022a15bc04b80da80eb013c06b83b10ce604fc41181730cae0c5401083f7086603ec0bd82870cee1a4c33d82ef031a140c051866f0d2e069412d85cb01f216cc2a186cf010e1cbc33c807482f7195c06b831500420fdc09f8433051603ea0b9c65701ae013c3398315004204fc21980a30342188a07dc0fb0d66001a03ac07501aa0d82051c65701ae0c54010813f0866188c051813f009e19cc18a86570042035c21983f70d6603ec00381ab0f221a3c1d8882302e619dc34982f10d2a096c2e687d70d3a13ac149868d01221cd43cf80468147035c18a8657004204fc21983f70d3205cc18a804f0cd219dc34980d70ce6195c010813f07ee0ec4341882301460bc412f849d0fa2172c2e685cf0b661a742ca818b0526121c0fa41738cae035c18a8021027e10cc1fb80fb0f190576023852a82ab02fc41440fb868e03ea09fc04f0fe103ee05f83c081e7127c3ae847503be007e00f800681af013c38f40ab804e0c1a027c657009e1a1c060831500420fdc13940a9801e028e08d868e809f003c34780710a32046c348400f801e2102025c6730cd206c4337400f801e0164051847f013e0f0c13e867700e2117c178804f0566003c13f867b0eae0b2c2e585b30a861b3c06882c30cf214cc08b804b00e9028e00780a300b3016433040a384fa1a3433b82f1009e0acc13f867b0cda19143ab409f84fa19dc02782b3001e19a43b785030d12034c04f827f0cf61cbc2d985cb03d61a5a04fc68904fa19dc02782b305e2027c346405985020a0c3018073052d0126079868c801f01c413e804f057a097c3b7851f01ea0ec433b82f105da1a3402486890146198421d827f0cf6003c0ab831f0b96173c2d986cf0afa16543a38531038a0162051c2ed0d1a0bc402782bd04be057c18f85cb0b9e16cc2be87850d060fcc223404984fa19dc178804f057a097c3b7851f01ea0ec41ee80d30092198421d827f0cf6003c39781570d55016627380590d061d4c055863880b30d44249404f80b2013c32b86610cd2141442040598152088402780a30ede01c407d867b0cae19840bd843b01ae172c2a18841017204cc08882c30592016433740d78cf6140c34b827b0ce6016614082830e3a0162054c0d70ced021e397867900ea04fc2c885490586021c06d407582ba1d1a027c04f0a3a082a027c2210cf60b2c06b8677014603ec12f81bf0632172c2e685d10b66150c36785a10e8e1cbc16082c30a62071c09f8087096a045c02780a90252049c0e5854b0002179c2ce839b041e01d426381e90c09013e06b8677044219ec05182cb01f6097c18c85cb0d9e14c442085430586045c08882c1096a081c2d9872f010e1d1c0df82ed0cae0c54186876f00e20494027866f037a138423d8231045a01ec25b404f8b961b3c29884e70a66111409f80cd038e07142e685f503ce140c10d804f04ee1d1412283c502e6055403380690396114411183370765088e20c84250621088628e827f0ce5082e33485ad0cad07ae25184e283630adc0d841a9857206a20f1c5370f2907260d687ec837f0bfc17541b785f20b8a0d8c2d9036d02062518080835f094c35a41a985b61c920cac1bb0fe9046e29a811a83230ac422e418b85561c6a0c0c1810bb505be17882850ced016609c8059000d03f63ec8672813f1dd4079404982be027c024404f8b961b3c29884e90b9a127407e804f098e1a820aec2c1032207420a1c02f03e504be28a85170996140207dc0fb02570ae40358672802300440fe411b8a5210a426d852681fb18bc2e585d10a861b3c2c587cd0a66143408b814307420e5427740fb81ae03ec32b857f0d2619da07dc0d7062a078a06bc27d108102f624d86688157066c30040a385e21f6c40c8670812f0d340c54073835219a2038c00d0d1501b62d986cf07b61d1a018c1af08ed00361d8870f0ce600340cd829700621694330403180da01ac01887d880df00641a4406d862a156a006c315076200343b7404b88aa17b42c84049857e0c7a006c00d0d1500c620e809f05de05b41f387570092174c308816d07ce17cc01840498b9e174c2be861104ca0402018c3e708d207ac2e585cd0b9e1b3c2fa857d07ce04041d983770061003600682ef0fb21c7a006c55b0e3e01ac0248661083a156c04f816d07ce003416f81670b9617342e785d30d9e161c2fa857d0c2204bc1d9810103d60574234837f009600c61ad84e509e500360248661083a156c04f816d07ce003434780310ca2192432786a30aaa17d4308831f0f4604041d9815d02de1b3412f85588063003434780490cc210742ad809f02da0f9c38f80310b9e174c2be8611020207ac0ae8469072e14c403884ee806319842ff87d8801b0124330841d0ab6027c0b683e70a0601b432886490c9e1a8c2aa85f50c220c7c08083b302ba11a40b7800d06ee0d6c1d280310bde093c2a8406d8a060124330841d0ab6027c0b683e700da17342e785d30bea15f430883b3020207ac0ae846900e20ddc037406d8a0619bc0248661083a156c04f816d07ce1c7c18f80730c2a182c2aa85f502020ecc03683310f6a14c4227823504c200bc34184a90ef901ce33085ff02da107404f83e703d61b4406b815d08d205bc222868900e60e4c1be83770d0617dc2aa858901f604ac066808702361ca42c1868d0fc2)) (q (ReplayFast.packedGroup 6 0x5160d58708824304843d6414386520cbc13a8304827f0fc41dd413789aa14dc296412b87d600bc0ab4123898a0fa201bc4f70c4e1124227803706de107c234816b0a99046e06986e6821f0cbc194830b0ae1042e31683470e820dd207ec0bb027103ee21f833b0db100e602083f101ce0a1c01c810a81f30b0c1608113022a18da06dc2f901b503de0d081ee81e30c5c05e40eb813a0d9a06cc5b3054102f624d814281531314173852081470bec16082390a61028632d873a813f05240784095828a0a7a03ac2890e72001a038c1b506d501be415813e80d71b143e0405f826e01e4099404b8e26137c23a4043821e19ba010c445047d004e1c6806e801f0694149400180420004009851f00860ec4025867705e20cf402f866f00e219cc411806b104e2084007836a80bf010c000833d009619dc178802105660ec4009851f00d610ac413843308822084023836b101a157416f872d033619a418d84a90942173c347868d0b2a0642025c0430026000418a805f009619bc27086f90e5a12a429f407189c206f423d404b80420004009804300be1a2c0b683b10a3e086c13e867300d610ac4108047013a2034025406b862a00040098043107a017e21983f50d3101261f086c280871a1c038801301521a1a009c00100421a4420980430d1603f40b986770566028c34483ef0025010e209800107ea0cf41b28673008619bc0de8680808700841b2867304fa19dc159800108260124347869101fa0fd412d87370b9a1ab4021404987ea12a43968699099201d2021c4c50a42104434c40318062196c1a0800680270bc435b8727088a123a007c19b01f5003619e836d06d201fc02180130e150006010831500be1a0c02486730572000433d82ef058e0034345816d07d61c9c2e585d30a861b3c30882c10a6214cc25a823901ee1974234400180be003c1d880490ce60004341851f004203d418a806b0d1605b41f580950cde1d642088827104212c4269809d0a4e14fc266868d013e1f3c2b9857d0d9e18341f2409f862a008407a805f00020124007806b012a19bc3ac882709a6149c29f85030ce6147c1d8882105b60854220843d0cd209ac116822f033606cc02d80fb035201a417a82f304c1025601080f500be0004024800f00d61a2c0b683b10ce6147c18a821b05b220f42158821008e0274293804b0a7e1e440cd81bb035603ec00382f1051219da035c43307da19d429587fb008e115c091842f01950126341805f00420c54006868b02da0fac024800f04fa19dc178806b04fe19ec16585ff0b96174c2d985430d9e18443a382c1058614cc29882370222111425a80f70ece11a402387fe80d70ec428f8642809301ac010400f801a01c4343400d80be000401080f502361a3c007868708660fb41dc862d105620b422b85eb0ecd000602f80210d12012433d812b001a19cc16380950d16046c347800f00021a1c33784330de50256177816880030004024867b001a19cc163812b05de0d4c34480210d2a096c07c85cb0d1a155c07586768003012433d800d0ce60b1c09582ef06a61a2434180210cd200bc30382530342177c0d785cb0b9e025405084e70b66150c2ca80d90ec60b040fa81ed0002082405e81d2801b04ac024867b0d12017c28f8315013e1a2c00685790c85027e02f811b0d1e027c34384330c46017c08d868f0256012433d82ef0d120084164825b0632172c2ab865280931a0c010868907c6017c28f831502560124345800d02da112c343883d0822209c41084650c2a1a8c0b78659063e059c33982470cde06f420d40498256017c13f867302361a3c0078687104610cc379852b0cde011c0b780490d2a19842e5840f0d9e1882024c673004202740af83530d12017c02587d501f6172c0cd86cf0aae1e4433b868f01d60122095c12b004105a63db857482af02742d540d7851a001a02fc6910fba05cc33b805f01ae1dbc34382f100420acc34880fd02ae172c2d986cf0a6614c422284e7053e0a7406681c50d960d541eb415780421c9c18d868b02be055a06bc6910fba05cc33b86690ede1a1c02f802105e20acc34880fd04fe19ec06b85cb0e4e1d5c34581578cc20fb436e40d782e619dc17886cf0a62139c2d9805f00420acc3418743053a015434681c507da124c246868b0696127c06b868e80bf05cc33b82f100420acc34880fd0d061a2406985c90d16146c339876f0d0e017c33785570b960c6c0ab815f0cc210d406387650a8d017e01082f101fa0acc069851b0ce60f8c35e876308a616d42dd85b30b6e17042f485cb0c960f2c18d83190a620d340b4825b0496017c13f86250cf61ddc27b4177819202d400340fd859a0b7407e41738d22056628d83cc81b306740c781ed092a03640bb413f89ae11d209dc4970932199a07dc2b902be027437b831a81b71b3c2d9846081af097c19a86a90c35028e17880d30b91013e2d2829680430c5432b8021009e1a3c08d813e80eb109c342403f815e00fa027c0a30336195c02783150042035c1fb8075027e10cc3598155000e036c043866881b719cc0d0833d012f07243374087895a1c2a03ac657009e19cc18a802101ae0fdc1d88683027e10cc41180fb02e619a40bd867b050e0bbc33b869300ea07ac270868d0d7e19b407c86610ca2193412886a30b7a16042b5831b0276) (ReplayFast.packedGroup 6 0x11f4114806d09ce18a4283407d892a0d64179868f093a125c33481bd035601f2074c0110ced038e073867c81bf0be4161863d0dc103262118760815b07cc3cf8056813f0cfc06483bc810b0afc1dd408384be0c5a03bc151063101d62c7854e80d309dc1948069064d01ce0c283fb04720ca4197830b0ee202140c1840b059101a60ba826680af0fbc02b406782161e3202fc2b704be02840b9856680af06cc0eb83cf0077054c16d403388560ee200fc283050201cc0bb8296802309f433480e301be096400888410d0e19cc0ec800f095600cc152801f00760d941768529025e10f416e403b89560d94176832d010604ba019c1d5075e187200fc27700ce0cb2007c669015a038c06f825900221f74348800f0f1a210401d8686801f076442087dd0d2205ec34786870cae007c007828510821a1c27581d503b2085c1938033097e148c03a8495095a11c4341816f07720e7416f87030f1500ce29584bd104d007e0ec82a504c2015c178832c802309f4008871e802b06d41888218802309f4334825901be038c056865702b21a4400a82a900660a24143878d00be03b400f8011064a11040c4826a80bf0a24154809f064900ce144878d0fa600ca02bc18704c20cb200ac6910ee2039c00782ed095613541018516801f19cc181867b0ee20ba434883b10d1e00542f186510b621604007866f00d20b44330882102fa015c09c805f094e04440d3822a80d30b0416182070222017c330809d0526066c270822c80bf11040be87e2801f0c0c33d877100d20ba41d882cf058604440078661104205f409a805f00ee0514253400f859e027400780f881cf098415740df8cd2039c06f868281cf038c056866904b209c42b8826f061609f433980e701d20aa4076815302921a24347835906ca120413087d3021a08041d684df08f5043616582cd04d60ffa073c2710ae207e43c682a706ca0d640b780e70d120f4c1eb82b30e720b8a073c68f0902043a008c78d077e006c00840e38cd202b410740df82961e32056c66900720962040c4e70319010608b81130dbd00ee27088308073038c3e980390d06010413e87c70e3d00e604080df0072039c383803b050e1ff4056810481bf038c08680df0fa5043638387fd007604340fb827301c606e438f41f781c61c1c3fe803b020a0d6417581ab007d00ee07181f700761dc4154410384ee1a3a056c0ad0e3d038e0fd80e303fa040c1528324835f00fc34340e38ae205c40fd80e3020a1f240fc87f50f1902060d78215010207f40fdc0350f19020610a808103f6082a0c1c18305720b3206ac0d5079106ee064810a829706ec128410f84c2043c0a581750ae20c9a077c28301dd02de13585248103020406f80b681d30c2c07482a882971dc40c3810e822b045408b86a080f308cc116807902960902033c175030e019a124c1cf005e05a405e81f10346092412a8700853b073c15a81690dca0a72120c24100cd0c6e1f080eb01a61b8a11cc18504710c6620682da862f0b1434c412d822a024c096431583420aec12b831485eb027417a43158c720f5419a416b836205aa13ac18704ea0caa188c07703f90c362ec85e486130ad417b41c38e8e1cbc3ef81c70ad90016001800503850c1e12b859705250bd615d82570342165c11b42f385da01aa126c4ed049a142a178c17500cd028612f80a085df069439642af84d614a207cc2d301f104ae15d812a82d3126c0b4412186e20482037c37100dd093e1fc824e81d70abc07540fd82f203f20aac3f902a90bb629b825885d7117c1fe42e388be100a0c4c45f03110b7e22f840085bb117c1d542db88be116a166c46d0d150b2e235868a859311bc345418383061a2a0c3c1870d1505d60ba868a858f10a434542c5884e1a2a0c2c1850d150afe1f6868a857b0fcc34542b987521a2a15bc3a70d150ace22c868a856310c434542ab88721a2a14fc4370d1509ee21a868a84ef14ec345427387ee1a2a135c4330d15099629a868a82ff05fc34542618a721a2a12fc3f50d15096e267872c84b3000433e42538726107c234406d85f201b2081c7fd03b2040c38341f383660222014c54503e600a42a74251895a1d22127c33d010e06ac0dd8007015e0ef2125c499098a095c31d40b5856a0962050c0a1016a0e1a123c4d503c1007e00f87e6848b133c40640f98c2603e211fc7470e5e07440678360807300e40b787c481ef095c07b40cb8036032a07cc2d301f108e63c680e70cc908de1728816846b113c09e8464846302743cb40ef81de0f4a117c74f0d190286050868c84531b2c346406d80da1a32097c47f025d03ce079868c844f1fcc34641eb83d61a320a0c1410d19088e18e868c816f02dc346422186f21a3210ac8330d19083e184868c84170b1434641ef905e1a32040c0810d1907b6403868c83d31efc346414f829e1a320f2c7b90d1907863ae868c83bf12e434640dd81ba1a320eec7350d19076e39d868c83af1c3434641d383c21a320e4c1db0d1906f60eb868c83670d4434641b189f21a320d7c1dd0d1906a6244868c834b1284346419988fe06620cec47f03c90646249868c831f1244346418d891a1a320c5c48b0d1905ee23f84fe82e711fc1ab416f88fe0d520b6c49f0d1905ae264850e82d300bc2df4167837a20da0afc16b08d1055e3a887890d3d)))) (q (q (ReplayFast.packedGroup 6 0x82400485b70c961d3401b86e0801305b43a3872f038a033c0768283080a001c004830e835b19cc334817988fa1ce42a3405780ae06b4412415782c2055a0b2c1ad06e9049e34880fb84c2059407d852881ff0be415a802f07c6034c0bc87630b6a16ec2e0857b0586049c07f41d781ce1a42059c0b303ad06163b9803b80760f3a03ac7470cf201d209ac7230dd2118a033c27f04c2061409a806680430084344406b8d1e01ac34341af818e06bc1a283be83af031400341d58cae1a0c15a83208187030c00341d3866210441df41d18cd21a3c33982f50d0507361708656815702ac0fa40b981720a5a0e0c2bf0d1106c61db87e880c70be40204061833a0184162841280c30e3c3a5405f80c60184189805e825f19ec34486b90cad04160d88690815b0fbc056406b8a6e01aa025c1d3025d00f60ce810509aa05b4025803c837702ec09f41b78bf2034c22583e1079104963cf82da807700ec1e9405b824a016a098c1310cc104ce0998660836b0aac33040c5818a1982061c0c30cc106ce2208660816702cc33040b18162198205cc0b90cc106be21f866080830b4c0204029856a00a20c4c2ad031105c624d8248802b04e400a405385ca014a0b4c2b502d1026e15d809a82d7133c25e414d887a05c208fc0a701321a82072c2610a5102963fe83f1007e0392049c197076206bc049407580ea0742037c083067a12a4399806f06e9003e04e80a5001e198204dc09d046d017e13b82748033017c00c868702d6000408f867c80bf006402f86870a3a026c339411f83c61dba02fc4990d1e000433e81e30d22046400cc001092a053433e801909321a3c19e873300be1a4441385d480bf1f7419e8733023e078c3cc86570d2205dc09e868900be0efc089817b8dfa1982089c07b0ca5032e08f87dc8033053400c86910fba026e08985468127065c2538092803305341d88001092a0cf40ed82ef04b6187c023882700321d04376809381160a54065407b8846112c1f082b501a605ec35d86b10136024c18086090c2a16cc2aa807a828b05140b341b185aa19ea0a6c14d092a06c423c87810fb906c60a683470a8e1f720a6c14d02d71a3c24e8682829b000424a867d029a1a4429b819d03be13540828343007b06c401e816a835b10b433041a785621cf20d2c27704b106760ce8265058e17820cec2650d8a0dd4132829f0a51010616087cd04120102063c0c70cc104f61f78386812b025409e87a4831f08f40ff4189839e03dc2c98617089902ee05d8660830f0b6417280190cc1060e13d866082ff095c262865e80a7095c0d08052828705fc3304081838a020205bc261016d01a613b814300d1047e19e83f9023d0606184867a82030fac2bb810080f30cbc03c832682870c140c38142825706840b082e50255051e0a384bc82fb1e0430f847a82f70584024878906cd05e615a8618826b0cbc3bd823b0269005600a866e801f086c0074019843600620bac2190cdd05c6252866e82cf20c4337407980f219ba002c21b000905961c1866e82b307a43374155844219ba038c0710cdd054e0f5866e82a3106c337414b8f2619ba0a4c2110cdd051e109866e828b1344337413984d219ba02ec21b00b904d610d8278825f086c10b4123845a19ba090c2330cdd01ee382807a80cb01940b880e4812b051c04a411f81820ef208ec4bf0f0211ea089c1c1034a1d22087c25f0d3104360b3866e82171364337410989d6185c367852f093213ac1ce83a30896113c0e6410583be14a40b2822281fb0be416a872f10260b0a07dc2c7053e0dd207cc261058e14a2076c7af08ea079441540e3835a19ba046c1b50cdd01fe16e820300c601fc37f819c810f131436b812280fb0be4160407b83960a8203bc26d0cdd00a62758499039e131412b824b0a120bfc18086290c6a16cc2cd88150051019e0c282610651013e1868338807b144416e40358356021a00cc687001e19bc01a803d0cfa1a0c00c8657009e0cf40ed807d032e129a027c2f30d1e13ac34180e70882013c33d82cf067a209403e868901221e1c3bf86510cee16c440b8010809f1a0c19e807d0516129a01ec0670d0d00d63438441006a19cc0278547018e1faa01ac01900f6079c04640198d0e02ec220800f0cfa1a0c07e86f101f6055401e805c801f1a1c007867d00ee00d4046844101fa19a440780bb0f1a00641df408d852213ec32b403583ce00d403dc011052200e63fc8656806b110408480fd02f202ec01c8133011a0604082803500ba0e341df407780ee19ca007c00f00cd01de220862d1022031c0dd807d0f5a20ac08f8281000d019e40884410ce606ec2a3404587d6195a007c67d01c6003c35f83590db614dc220838b0c5a042c3d6807d105611c4090811f000e011408480fd06a6017403184fd050e1a3c33d8067038a1a24240818e80cf19dc344844b036d0116220838b02161eb4316807d1056047c003811d024219bc022813900ba018c03d828706260c92022c4410c5a0d6436d838b00fa20ac3cf82df021611cc23880770a6e05f41918045040a019c1a5868f0cd20c5432b406780ce1b241eb407d88820efa007c0b3018a001c071866f001e0a2c33d400f818a02ec0488291059e0bcc03e868f073a1afc25f80f90cd2003c33b82f90da606f407640f98342095c131829281db) (q (ReplayFast.packedGroup 6 0x1a433d84a900b200ec343814300be02d417c85b50b7617042f482c3022200840da80610062000c058802e80430adc0d282c905960af4010400b80b209f42c682b504fe002c33d868f05ee000201dc25f0306031c39040358daa0002005c4a90015008e011800f0fe100be02e813080471dbc011402d80020ad40e780d90c7d008e34380010fe209f40638387027a0f6432b80590cee1a2415a81cf01a60a842dd85e90235004e01a80b302f60cf41df4001800209f4011400180020964009802784c203e40238526801f1e0405c400b84ee0adc03b810b0a2d0006009867700021a1c12c81e30d1e008c170800b001e195c33483e7056a095c013868305c60e7424e802f04fe19ec3bf86890506196c01684bf0a1a036c314402d88f60cc41b180db0bb9009e12c80130046002c334867705c2195c0f180dd10361a22011c0010e3d004e0008412801f187c0aa852b02fa0e240d88782801711f4004c2810dde0a0c0ca8006800b004c0904001801200040508047000a02dc12c400580120004028868303de09f401180a506a6028402380050d1e0e7434483df0896002c00784111002209c375847b09ce065c025400f80120004050815c80170a14000c0090002002c13580e504b1000617080008017023c34180090ce600ec347839d00460ec40c38677001e011c03a80550cd200640d082ad04ae002c344844b010e1e7428684e709d2131c2958411104e118c25e86150c16081c2d885a30b36089411b875b025215a408f400b80460024047867300761a3c12b82ad03420064341800107e2002c33d80db037e164c2cf85a90c521d6c0fa8053046e1e740168027013213a403186a1022a01342e28417081101560048259008e01d4047803b0d1e1a0c011847d045e11d43e9882b00ca12c4344808508960f7c33d82f90fbe04d4328864f0842160430881630081003e004808f0ce600ec3478683073a19dc011842b00aa1a2400786690032095c04387690a19021e12b82ad03420f7c22586290c6a18cc2d985f90d9e166c30880d5012a02ac07b400f811e0d4c1b98259001200ec0f68381001d0156004842b06e6096433b802300020fc40058093027e021c33d80910cd20be4156823700aa16a2025c4bd00960642052c00107e21cc43c640a1800210ac1438289000e02fc39f4093836606ea047c0510011021e23e817903c6019414781ab010d019600080af07e20192043c227037a063a032c0e100ca0492042c47d0e72077406b400b80020fc400540238012187c0b3878d004500f60d986228047008c12c403b85da00f2011c0090c3e059c1778153000203d40f18623016e01d4208842b010a19dc34786690d06209c00c880f073a021c33d82f9037e04d434483f10076036c1a585a90bba024c0cd847708f606a419883b702d6051c1af8149000e008c3fe808f020d024e16884b10526024404c80a7077a0cc41af802d0126194434d874d0abe070c0e584e70a8216d40c9820702d5024e2de85810e8e01f40e38406810f002430f81670bf902160278672801f11f4000824f03160634113835303920292005c28d05161cc4003400583c20014079400180160a641d880090cae07bc074800104b2014413e81e30d0619cc27d868f0102003c0c381a1060d020628f861f0c46075c03a841102ad01d60d9852a80db0d1c06283be80a30cf417781db008e024c3a0404f8c3e010e0b385468017002412c80e70012002c3c082810a8e05dc1a388090e82011a005c00904b2078c32b80010cee013c02183b1007219cc0c380510d06003c02b847d0016066c3e982930b5201b43fb40578ce61a3c32b83b10cd2074400c81a104ae20843b481d48017000400783eb04b2078c347839d0762061c0f3847d028208bc39c8331008e10ac005402b8bfa19ea005c5fd0cf60be4036814f0b5217741a5829306ba002c0cf802b00ae01f406f82090ca216f411f40578b8617042db864901a201d2028c04f076219cc0c380390cae19dc19e82ef03b602b4023819b0d121d040db80910b520a4a027c0430762187c0a982ef00a21e0401c82590cae075c33486830ce6188c017804f00d5014630f816705de054c02182470a8e00e433982590cae075c33486830d1e188c017804f882206cc0b0809d0201010e28f8008804b12ac347400986ca0f3433980090cae03043c140098d2209640d686730012009402780a10d0619dc02182e704fe151c33d834701fe07041de404385020a0c00381670e7e0b140214025804a013e1408176804b19dc03d86890846058415a801901ea04f4341802f008a0144173804f0d1e05b413f867b05f201b43da85730b0a164c304863f0892009409681f104a6148426186a080a303d4022828102b20a0c13f868f000e19ec1ce834705ae0474320404f8d06095c2628019008a0e7404381d300a1002601b80c70cee0ad400481830286021409986890222034c07e87d8801319dc01b801901ea0ec400484c504ae09fc082867b04860be4344862f00ae13a434181d5005e0e7402281a3010e014420a841f009d00de06382810506001c0a2873f035e0592004c2810cee0ad400c80f50d1e05b40ac827f020a19ec121868900ae01b434185730b261824017804502b607c400485c30b8216dc324874701021d32004c2f90d1e056403e82c3041a) (ReplayFast.packedGroup 5 0x194432684c7098216042c5806304ba142a007c00f051600fa007c00107e2000c0b78185027d003600080030d1e009429b84d5026e09c428b838500fd002e000861f007a053409c808d02ea2024091805b03320052004c7f1000600e400486730cae1a0c34386770cd2002c095808100d5002e343851f000600f417980568013000401c87f10006002433986570d061a1c33b83eb013a058400d84eb073a125c0058187001a1cac285824d098e130412e821f009a16bc149400d800218a431a86170d9e15542418531053608c2005c00100061a0c24086890c4604e40468411104e1d440a880710c1219ec1da80da801300043f8851f0006006c34186870cee208424b839d00ea01b425f872b0c521b3c01a802a8007000c004800b033a03ec130800d0afe01cc033400d801e002e00482e10e3e0004006868f09d6006400884990ce60024001833d07f2004c01482850d1219ec22587870ca2193c32685810b46162c005825700a6142428584c10746010417e82fb0dbe105c08b840880170cf404b800a801b19cc006870e803319cc33b870f00020024001833d049e0fe4006866900661a3c00c804709d611ec0c480e3001500a605d81b3078100260018009004d003e38f80e700050026007865704fa19dc000800303c61a3c004827f030219a2011c00103c61a3c02c802186121f6200dc1e30d1d003e38f80010006003400780130d1e1a2432b86730022112c1f0801b02c2008402484670822042431185a9013500863d9800080370004008803d00ea095c25f864680270cf4412813d085610f41ba836b00361e32007c001001a003c00180130d1e13ac34486570ce619dc33481cf093206241a7803d0ae603aa009c001001a003c19e8003104a04f434784eb0026125441386730cee19a41b581890116052a009c825087a10ac12d8374801b0cf400184a90019003e0018245001e079c34486570ce603a418d8012801f09144138824801b135423a40038d22003c001400b807e1e3a001c00302310026256800880070004014802102e6002c12f87dd0a7a003424a806f01060cf4001802f08220ac434784eb004500be005810e80531f7429e866880430004005825f01060cf40018825034e10443ee853d0cd2008427584990047047401180a904ae18aa011c10d06e90086037868e80171a44005800f81960462005c691001e1fc400580030d12195c0898668801f1fc429e811880171a4408c87dd07de027c2a340038006003c01180030e3e0fec05d81830e41000e01187f104fa1a4432b80590b1a002c001868f00520002001c0230fe2195c0058069020a000413e858d0016))) (q (q (ReplayFast.packedGroup 4 0x5e000800500220024001816f039a19dc347807b02161a2400b82e301dd005e02180088017000427884f50846058400582530f961b7a002c001001e004424d8009000a13ac00b817f0c52185c226858c802f002428c80370d0d0016004800f0022147c33b80050cae09fc00ac001056a073c33d8105016a0be42da85b9053a17042a9807d043a02f2002c00900061e043478037021601dc00240118022004e170800880230004007801109020024001816f0f06004c17180890d11004e00f800880230044007868f002619a433b86570002058402284230012000c0b7827f0f76071433d812f05f21ed42228015054603341eb401582c2108c17c87b505ce16d42dd85b70b821844325807d0146169c064401380121e04085807705021e0c0908283002e001a008c00905060a0432d80c3052d003e0018682800b001423d400980121f74006c0270d210026420800880170e7c0af40098d0e00043f88009000605bc00587c50d061a24240806a80171fc400482990006195c339868301d20aec0f3806b05e602040e881b300da1e32004c68700021fc400486730016000c0b7800d027613ac34186770cd212040c486890c460fc40c2400d80d61fc2005c0010006003427586830d0e19dc24b8481073a002c3448093001e19ec17c80350da6) (ReplayFast.packedGroup 3 0x13c12b80f10f39000e00080090006008432a4007800a003400080090cd2003c13f867b0372002c01a864d0b161eac25f8281052e0a0c23d801d000d002e002801b0d21001633b80010016001400480210399001600482e10016001428f80030d0619dc32b80110d1e01a400a401182061a3c004810b0f0201dc03c400b8012146400f8686800b003c0028677001209fc33d800b02321a2440e80088017000422583c70fbd00160008005002200240e680210ced0016000800508460044007801705ce19dc32b81cf056a002c0b480bd02e2087c0168520801700041f584230936164c2cc86170d9e184411a800b0899)) (q (ReplayFast.packedGroup 1 0x9f400986770002002c0028009000e073c0018657024e0ad412b800f017a164c2d980b50fb1000e0018691000200240e784eb0cae008c15a85c70d0e) (ReplayFast.packedGroup 0 0x2590012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h89 h92 h94 h114 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1020 u92 92),(R Z2274 u124 124),Z3739⟩,⟨(R u71 Z368 71),(R u121 (R u89 Z1270 89) 121),(R (R Z2615 u49 49) u59 59),Z4106⟩,⟨Z572,(R u63 Z1572 63),(R (R Z2858 u103 103) u127 127),Z572⟩,⟨Z801,Z1931,Z3445,Z801⟩⟩,⟨⟨Z87,Z1090,Z2344,Z3822⟩,⟨Z454,(R (R Z1365 u25 25) u59 59),(R u114 Z2676 114),Z454⟩,⟨Z635,(R Z1632 u64 64),(R (R Z3182 u61 61) u64 64),Z635⟩,⟨Z875,Z2030,Z3528,Z875⟩⟩,⟨⟨Z187,(R u71 Z1169 71),Z2374,Z3874⟩,⟨Z482,(R (R Z1469 u25 25) u61 61),Z2757,Z482⟩,⟨(R u7 Z716 7),(R u114 Z1754 114),Z3319,(R u7 Z716 7)⟩,⟨(R u114 Z910 114),(R Z2169 u122 122),Z3591,(R u114 Z910 114)⟩⟩,⟨⟨(R u71 Z320 71),Z1205,Z2444,(R (R Z3977 u60 60) u124 124)⟩,⟨Z523,Z1515,(R u114 Z2797 114),Z523⟩,⟨Z771,Z1843,Z3385,Z771⟩,⟨Z961,Z2230,Z3660,Z961⟩⟩⟩,⟨⟨⟨Z35,Z1025,(R (R Z2299 u41 41) u61 61),Z3758⟩,⟨(R u65 Z415 65),(R u121 (R u89 Z1277 89) 121),Z2626,(R (R Z4144 u60 60) u124 124)⟩,⟨(R Z595 u92 92),Z1584,(R Z2881 u64 64),(R Z595 u92 92)⟩,⟨Z806,(R u101 Z1936 101),Z3458,Z806⟩⟩,⟨⟨Z158,Z1102,Z2358,Z3826⟩,⟨Z458,(R (R Z1392 u92 92) u123 123),(R u114 Z2685 114),Z458⟩,⟨Z657,(R (R Z1655 u92 92) u94 94),(R (R (R Z3207 u94 94) u122 122) u125 125),Z657⟩,⟨Z892,Z2055,Z3563,Z892⟩⟩,⟨⟨Z259,Z1183,(R u63 Z2385 63),Z3882⟩,⟨Z486,Z1502,(R u114 Z2780 114),Z486⟩,⟨(R u71 Z736 71),(R Z1760 u97 97),Z3326,(R u71 Z736 71)⟩,⟨Z921,(R (R Z2193 u41 41) u59 59),Z3613,Z921⟩⟩,⟨⟨Z334,Z1219,(R Z2461 u64 64),(R (R Z3996 u60 60) u124 124)⟩,⟨Z531,Z1553,(R u63 Z2808 63),Z531⟩,⟨Z775,Z1865,Z3392,Z775⟩,⟨Z973,Z2238,Z3672,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1053,Z2329,Z3762⟩,⟨Z440,Z1288,(R Z2645 u123 123),(R (R Z4165 u60 60) u124 124)⟩,⟨Z599,(R Z1603 u127 127),Z2907,Z599⟩,⟨(R u1 Z823 1),Z2011,Z3505,(R u1 Z823 1)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1127 u94 94),Z2366,Z3830⟩,⟨Z472,Z1399,Z2700,Z472⟩,⟨(R Z699 u94 94),Z1712,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z699 u94 94)⟩,⟨Z901,Z2117,Z3570,Z901⟩⟩,⟨⟨Z266,Z1191,(R u63 Z2394 63),Z3886⟩,⟨Z499,Z1506,(R u114 Z2786 114),Z499⟩,⟨(R u71 Z746 71),Z1799,Z3332,(R u71 Z746 71)⟩,⟨(R Z940 u3 3),(R (R Z2219 u105 105) u123 123),Z3617,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z341 7),Z1226,(R u114 Z2579 114),Z4017⟩,⟨(R Z541 u67 67),(R u63 Z1560 63),(R u63 Z2817 63),(R Z541 u67 67)⟩,⟨Z790,(R u101 Z1891 101),Z3428,Z790⟩,⟨Z994,Z2253,Z3690,Z994⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1074 u69 69),Z2336,Z3789⟩,⟨Z446,Z1341,Z2654,Z446⟩,⟨(R Z621 u5 5),(R Z1628 u64 64),(R u58 (R u57 Z2952 57) 58),(R Z621 u5 5)⟩,⟨(R u65 Z849 65),Z2026,Z3514,(R u65 Z849 65)⟩⟩,⟨⟨Z183,(R u7 Z1145 7),Z2370,Z3861⟩,⟨Z478,Z1406,(R u101 Z2736 101),Z478⟩,⟨(R Z704 u94 94),(R (R Z1737 u33 33) u50 50),Z3306,(R Z704 u94 94)⟩,⟨(R u114 Z905 114),(R (R Z2164 u105 105) u122 122),Z3577,(R u114 Z905 114)⟩⟩,⟨⟨Z290,Z1196,Z2415,Z3961⟩,⟨(R Z514 u3 3),Z1511,(R u114 Z2792 114),(R Z514 u3 3)⟩,⟨Z761,Z1818,Z3351,Z761⟩,⟨Z948,Z2223,Z3635,Z948⟩⟩,⟨⟨(R u71 Z362 71),Z1231,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z4053⟩,⟨Z548,(R u63 Z1566 63),Z2833,Z548⟩,⟨Z796,(R u37 Z1907 37),Z3436,Z796⟩,⟨Z1003,Z2264,Z3716,Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1021 u92 92),(R Z2275 u124 124),Z3752⟩,⟨(R u71 Z369 71),(R u121 (R u89 Z1271 89) 121),(R (R Z2616 u49 49) u59 59),(R (R Z4111 u60 60) u124 124)⟩,⟨Z577,Z1580,Z2859,Z577⟩,⟨Z802,(R u101 Z1932 101),Z3446,Z802⟩⟩,⟨⟨Z141,Z1091,Z2345,Z3823⟩,⟨Z455,(R (R Z1367 u25 25) u59 59),(R u114 Z2677 114),Z455⟩,⟨Z644,Z1652,Z3198,Z644⟩,⟨Z876,Z2031,Z3534,Z876⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1174 71),Z2375,Z3875⟩,⟨Z483,(R (R Z1470 u25 25) u61 61),Z2762,Z483⟩,⟨(R u7 Z720 7),(R u114 Z1755 114),Z3321,(R u7 Z720 7)⟩,⟨Z911,Z2170,Z3593,Z911⟩⟩,⟨⟨(R u71 Z321 71),Z1213,(R Z2456 u64 64),Z3982⟩,⟨Z525,Z1516,(R u114 Z2798 114),Z525⟩,⟨Z772,Z1844,Z3386,Z772⟩,⟨(R Z964 u67 67),Z2232,Z3663,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1028,(R u101 Z2304 101),Z3759⟩,⟨(R u89 (R u65 Z421 65) 89),(R u121 (R u89 Z1279 89) 121),(R (R Z2641 u113 113) u123 123),(R (R Z4150 u60 60) u124 124)⟩,⟨(R Z596 u92 92),Z1585,(R Z2884 u64 64),(R Z596 u92 92)⟩,⟨Z808,(R u101 Z1937 101),Z3479,Z808⟩⟩,⟨⟨Z159,(R Z1123 u94 94),Z2361,Z3827⟩,⟨Z467,Z1395,(R u114 Z2686 114),Z467⟩,⟨Z674,(R Z1656 u94 94),(R (R (R Z3209 u94 94) u122 122) u125 125),Z674⟩,⟨(R u114 Z894 114),(R Z2059 u103 103),Z3564,(R u114 Z894 114)⟩⟩,⟨⟨Z261,Z1184,(R u63 Z2388 63),Z3883⟩,⟨Z487,Z1503,Z2781,Z487⟩,⟨(R u71 Z739 71),Z1765,Z3327,(R u71 Z739 71)⟩,⟨Z922,(R (R Z2194 u41 41) u59 59),Z3614,Z922⟩⟩,⟨⟨(R u7 Z338 7),Z1221,Z2485,Z3999⟩,⟨Z535,Z1554,(R u63 Z2811 63),Z535⟩,⟨Z776,Z1867,Z3395,Z776⟩,⟨Z986,Z2241,Z3674,Z986⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1056,Z2330,Z3763⟩,⟨Z441,(R Z1309 u25 25),(R (R Z2646 u113 113) u123 123),Z441⟩,⟨Z602,(R Z1605 u127 127),Z2908,Z602⟩,⟨(R (R Z833 u25 25) u49 49),Z2022,Z3508,(R (R Z833 u25 25) u49 49)⟩⟩,⟨⟨Z179,(R Z1128 u94 94),Z2367,Z3831⟩,⟨Z473,Z1400,(R u37 Z2703 37),Z473⟩,⟨(R Z701 u94 94),Z1723,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z701 u94 94)⟩,⟨Z902,(R Z2139 u41 41),Z3572,Z902⟩⟩,⟨⟨Z267,Z1193,(R u63 Z2401 63),Z3940⟩,⟨Z503,Z1508,Z2788,Z503⟩,⟨(R u71 Z749 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3335,(R u71 Z749 71)⟩,⟨(R Z943 u3 3),(R (R Z2220 u105 105) u123 123),Z3618,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z344 7),Z1227,(R u114 Z2586 114),(R (R Z4031 u60 60) u124 124)⟩,⟨(R Z545 u67 67),(R u63 Z1562 63),(R u63 Z2821 63),(R Z545 u67 67)⟩,⟨Z791,(R u101 Z1901 101),Z3432,Z791⟩,⟨Z995,Z2254,Z3696,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1076,Z2340,Z3791⟩,⟨Z451,Z1358,Z2657,Z451⟩,⟨(R Z625 u5 5),(R Z1629 u64 64),(R u58 (R u57 Z2953 57) 58),(R Z625 u5 5)⟩,⟨Z864,Z2027,Z3515,Z864⟩⟩,⟨⟨Z184,(R u71 Z1163 71),Z2371,Z3866⟩,⟨Z479,Z1408,(R u101 Z2742 101),Z479⟩,⟨(R u7 Z707 7),Z1749,Z3310,(R u7 Z707 7)⟩,⟨(R u114 Z906 114),(R (R Z2166 u105 105) u122 122),Z3578,(R u114 Z906 114)⟩⟩,⟨⟨(R Z295 u69 69),Z1197,(R (R Z2432 u103 103) u127 127),Z3963⟩,⟨(R Z515 u3 3),Z1512,Z2793,(R Z515 u3 3)⟩,⟨Z765,Z1831,Z3359,Z765⟩,⟨Z950,Z2224,Z3651,Z950⟩⟩,⟨⟨(R u71 Z363 71),Z1234,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R (R Z4062 u60 60) u124 124)⟩,⟨Z569,(R u63 Z1568 63),(R (R Z2853 u103 103) u127 127),Z569⟩,⟨Z797,(R u37 Z1908 37),Z3437,Z797⟩,⟨Z1012,Z2267,Z3719,Z1012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1022 u92 92),Z2276,Z3755⟩,⟨(R u71 Z370 71),(R u121 (R u89 Z1274 89) 121),(R (R Z2618 u49 49) u59 59),Z4132⟩,⟨(R Z593 u92 92),Z1581,Z2869,(R Z593 u92 92)⟩,⟨Z803,(R u101 Z1933 101),Z3451,Z803⟩⟩,⟨⟨Z155,Z1097,Z2347,Z3824⟩,⟨Z456,(R u89 Z1378 89),Z2680,Z456⟩,⟨Z652,(R (R Z1653 u92 92) u94 94),(R (R Z3205 u122 122) u125 125),Z652⟩,⟨Z881,(R Z2034 u39 39),Z3545,Z881⟩⟩,⟨⟨(R Z189 u67 67),Z1177,Z2382,Z3880⟩,⟨Z484,(R (R Z1473 u25 25) u61 61),Z2768,Z484⟩,⟨(R u7 Z723 7),Z1756,Z3322,(R u7 Z723 7)⟩,⟨Z917,Z2177,Z3595,Z917⟩⟩,⟨⟨(R u71 Z330 71),Z1215,(R Z2458 u64 64),Z3984⟩,⟨Z526,Z1517,Z2799,Z526⟩,⟨Z773,Z1846,Z3388,Z773⟩,⟨(R Z969 u67 67),Z2234,Z3665,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1032,(R u101 Z2317 101),Z3760⟩,⟨(R u65 Z424 65),(R u121 (R u89 Z1280 89) 121),(R (R Z2642 u113 113) u123 123),(R (R Z4159 u60 60) u124 124)⟩,⟨(R Z597 u92 92),(R Z1601 u127 127),(R Z2885 u64 64),(R Z597 u92 92)⟩,⟨Z811,(R u101 Z1938 101),Z3500,Z811⟩⟩,⟨⟨Z160,(R Z1124 u94 94),Z2362,Z3828⟩,⟨Z469,Z1396,(R u114 Z2689 114),Z469⟩,⟨Z675,(R Z1657 u92 92),(R (R Z3210 u94 94) u122 122),Z675⟩,⟨(R u114 Z897 114),(R Z2060 u103 103),Z3568,(R u114 Z897 114)⟩⟩,⟨⟨Z263,Z1186,Z2389,Z3884⟩,⟨Z493,Z1504,Z2783,Z493⟩,⟨(R u71 Z740 71),Z1773,Z3328,(R u71 Z740 71)⟩,⟨Z924,(R Z2195 u59 59),Z3615,Z924⟩⟩,⟨⟨(R u7 Z339 7),Z1223,Z2486,Z4001⟩,⟨Z538,Z1556,Z2813,Z538⟩,⟨Z777,Z1868,Z3424,Z777⟩,⟨Z991,Z2250,Z3675,Z991⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1058,Z2332,Z3764⟩,⟨Z443,(R u89 Z1322 89),Z2647,Z443⟩,⟨Z605,Z1606,Z2910,Z605⟩,⟨(R u65 Z840 65),Z2023,Z3510,(R u65 Z840 65)⟩⟩,⟨⟨Z181,(R u7 Z1139 7),Z2368,Z3832⟩,⟨Z476,Z1402,(R u37 Z2716 37),Z476⟩,⟨(R Z702 u94 94),Z1727,Z3304,(R Z702 u94 94)⟩,⟨(R u114 Z903 114),Z2154,Z3574,(R u114 Z903 114)⟩⟩,⟨⟨Z284,Z1194,(R Z2404 u39 39),Z3948⟩,⟨Z509,Z1509,(R u114 Z2790 114),Z509⟩,⟨Z754,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3339,Z754⟩,⟨Z945,(R Z2221 u123 123),Z3619,Z945⟩⟩,⟨⟨Z360,Z1228,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4035⟩,⟨Z546,(R u63 Z1563 63),(R u63 Z2824 63),Z546⟩,⟨Z794,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3433,Z794⟩,⟨Z996,Z2260,Z3708,Z996⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1077,Z2342,Z3792⟩,⟨Z452,(R (R Z1363 u25 25) u59 59),Z2666,Z452⟩,⟨Z629,(R Z1630 u64 64),(R u58 (R u57 Z2956 57) 58),Z629⟩,⟨Z865,Z2028,Z3524,Z865⟩⟩,⟨⟨Z185,(R u71 Z1165 71),Z2372,Z3868⟩,⟨Z480,Z1411,(R (R Z2748 u113 113) u125 125),Z480⟩,⟨(R u7 Z713 7),(R u114 Z1752 114),(R (R Z3311 u124 124) u127 127),(R u7 Z713 7)⟩,⟨(R u114 Z908 114),(R (R Z2167 u105 105) u122 122),Z3579,(R u114 Z908 114)⟩⟩,⟨⟨(R Z296 u69 69),Z1198,(R (R Z2434 u103 103) u127 127),Z3964⟩,⟨(R Z519 u3 3),Z1513,Z2794,(R Z519 u3 3)⟩,⟨Z768,Z1840,Z3382,Z768⟩,⟨Z952,Z2227,Z3652,Z952⟩⟩,⟨⟨(R u71 Z366 71),(R u121 (R u89 Z1265 89) 121),(R (R u114 Z2593 114) u122 122),(R (R Z4076 u60 60) u124 124)⟩,⟨Z570,(R u63 Z1569 63),(R (R Z2856 u103 103) u127 127),Z570⟩,⟨Z798,(R u37 Z1909 37),Z3439,Z798⟩,⟨(R Z1017 u92 92),(R Z2270 u124 124),Z3722,(R Z1017 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1023,(R u37 Z2291 37),Z3756⟩,⟨(R u1 Z398 1),(R u121 (R u89 Z1276 89) 121),(R (R Z2620 u49 49) u59 59),(R (R Z4137 u60 60) u124 124)⟩,⟨Z594,Z1582,(R Z2880 u64 64),Z594⟩,⟨Z804,(R u101 Z1934 101),Z3452,Z804⟩⟩,⟨⟨Z157,Z1101,Z2356,Z3825⟩,⟨Z457,(R u89 Z1381 89),Z2683,Z457⟩,⟨Z653,(R (R Z1654 u92 92) u94 94),(R (R (R Z3206 u94 94) u122 122) u125 125),Z653⟩,⟨Z891,Z2054,Z3550,Z891⟩⟩,⟨⟨Z247,Z1182,Z2383,Z3881⟩,⟨Z485,Z1501,Z2769,Z485⟩,⟨(R u7 Z725 7),(R u114 Z1758 114),Z3325,(R u7 Z725 7)⟩,⟨Z919,(R (R Z2191 u41 41) u59 59),Z3596,Z919⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1217,(R Z2460 u64 64),Z3987⟩,⟨Z529,Z1520,Z2806,Z529⟩,⟨Z774,Z1852,Z3390,Z774⟩,⟨Z970,Z2236,Z3670,Z970⟩⟩⟩,⟨⟨⟨Z61,(R Z1046 u5 5),(R (R Z2325 u105 105) u125 125),Z3761⟩,⟨(R u89 (R u65 Z427 65) 89),(R u89 Z1282 89),(R (R Z2644 u113 113) u123 123),(R (R Z4162 u60 60) u124 124)⟩,⟨(R Z598 u92 92),(R Z1602 u127 127),Z2906,(R Z598 u92 92)⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z3501,(R u1 Z814 1)⟩⟩,⟨⟨Z161,(R Z1126 u94 94),Z2365,Z3829⟩,⟨Z470,Z1397,Z2692,Z470⟩,⟨Z678,(R (R Z1658 u92 92) u94 94),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z678⟩,⟨(R u114 Z899 114),(R Z2061 u103 103),Z3569,(R u114 Z899 114)⟩⟩,⟨⟨Z264,Z1187,(R u63 Z2392 63),Z3885⟩,⟨Z496,Z1505,(R u114 Z2784 114),Z496⟩,⟨(R u71 Z742 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3330,(R u71 Z742 71)⟩,⟨Z926,(R (R Z2217 u105 105) u123 123),Z3616,Z926⟩⟩,⟨⟨(R u7 Z340 7),Z1225,Z2487,(R (R Z4014 u60 60) u124 124)⟩,⟨(R Z540 u67 67),(R u63 Z1557 63),(R u63 Z2815 63),(R Z540 u67 67)⟩,⟨Z778,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3425,Z778⟩,⟨Z992,Z2251,Z3689,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1070 u69 69),Z2333,Z3784⟩,⟨Z444,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2653,Z444⟩,⟨Z609,Z1627,Z2911,Z609⟩,⟨(R u89 (R u65 Z845 65) 89),Z2025,Z3512,(R u89 (R u65 Z845 65) 89)⟩⟩,⟨⟨Z182,(R u7 Z1141 7),Z2369,Z3854⟩,⟨Z477,Z1405,(R u101 Z2729 101),Z477⟩,⟨(R Z703 u94 94),Z1730,Z3305,(R Z703 u94 94)⟩,⟨Z904,Z2161,Z3575,Z904⟩⟩,⟨⟨Z287,Z1195,Z2409,(R (R Z3957 u60 60) u124 124)⟩,⟨Z512,Z1510,(R u114 Z2791 114),Z512⟩,⟨Z758,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3341,Z758⟩,⟨Z947,(R (R Z2222 u105 105) u123 123),Z3620,Z947⟩⟩,⟨⟨(R u71 Z361 71),Z1230,(R (R u114 (R Z2589 u113 113) 114) u122 122),(R (R Z4047 u60 60) u124 124)⟩,⟨Z547,Z1565,(R Z2829 u39 39),Z547⟩,⟨Z795,(R u37 Z1906 37),Z3434,Z795⟩,⟨Z999,Z2262,Z3715,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1089,Z2343,Z3820⟩,⟨Z453,(R (R Z1364 u25 25) u59 59),(R u114 Z2674 114),Z453⟩,⟨Z632,(R Z1631 u64 64),Z3158,Z632⟩,⟨Z869,Z2029,Z3527,Z869⟩⟩,⟨⟨Z186,(R u71 Z1167 71),Z2373,Z3873⟩,⟨Z481,Z1447,Z2753,Z481⟩,⟨(R u7 Z714 7),Z1753,(R (R Z3315 u124 124) u127 127),(R u7 Z714 7)⟩,⟨(R u114 Z909 114),(R (R Z2168 u105 105) u122 122),Z3589,(R u114 Z909 114)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1200,Z2435,Z3973⟩,⟨Z522,Z1514,(R u114 Z2796 114),Z522⟩,⟨Z770,Z1841,Z3384,Z770⟩,⟨Z958,Z2228,Z3654,Z958⟩⟩,⟨⟨(R u71 Z367 71),(R u121 (R u89 Z1268 89) 121),Z2594,Z4105⟩,⟨Z571,(R u63 Z1571 63),(R (R Z2857 u103 103) u127 127),Z571⟩,⟨Z800,(R u37 Z1912 37),Z3443,Z800⟩,⟨(R Z1018 u92 92),(R Z2273 u124 124),Z3735,(R Z1018 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
