import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2479482 : Store4 := (node (node (node (node (node (lf 1204357) (lf 132503030833297) (lf 1843297) (lf 1157564758318907584)) (node (lf 1237015) (lf 1144019320927797406) (lf 57731273269289) (lf 100067101294636)) (node (lf 14966579351) (lf 14832738445) (lf 140203907735727) (lf 126458870415456)) (node (lf 828759099802173576) (lf 5973286937) (lf 17114783959) (lf 828759099802173576))) (node (node (lf 110511187435657) (lf 105015777091735) (lf 8302034753247350751392) (lf 3277151)) (node (lf 963870386419859607) (lf 141300197630113) (lf 128108608430249) (lf 117659958689846)) (node (lf 106113677910169) (lf 1080978823225868432) (lf 132507192107241) (lf 106113677910169)) (node (lf 103915728511147) (lf 14832853203) (lf 68727664902236) (lf 103915728511147))) (node (node (lf 918828891648401540) (lf 105565532897432) (lf 134706081112293) (lf 125354526933016)) (node (lf 87421711769747) (lf 954875284611965060) (lf 1941613) (lf 139650862661696)) (node (lf 12013854883) (lf 1098997070630109380) (lf 999542) (lf 12013854883)) (node (lf 12819243183) (lf 123709890977949) (lf 9335178535360133824700) (lf 12819243183))) (node (node (lf 11879456905) (lf 4362592287) (lf 127008828350631) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 7969930299079227113608) (lf 132507057627309) (lf 138551887888456)) (node (lf 100617059377319) (lf 9076798001593970114710) (lf 9224480056518695862450) (lf 100617059377319)) (node (lf 35737416572945) (lf 1826911) (lf 9445881521099734106302) (lf 35737416572945)))) (node (node (node (lf 9463472261) (lf 132504104607889) (lf 436900846807679008) (lf 3162383)) (node (lf 1252030385236410391) (lf 4362584096) (lf 7047258185) (lf 116559775957036)) (node (lf 35736342749213) (lf 62128917192777) (lf 1080995317913796782) (lf 126459138850916)) (node (lf 8560118009301034123400) (lf 123709622509769) (lf 16577650871) (lf 8560118009301034123400))) (node (node (lf 900803498022609028) (lf 135801968320663) (lf 9445746396616225063072) (lf 3252619)) (node (lf 88520954929289) (lf 9445602264933595480224) (lf 132506789159081) (lf 131953610063926)) (node (lf 106113677893785) (lf 14698602707) (lf 141303419363505) (lf 106113677893785)) (node (lf 1062946280693907596) (lf 16846151899) (lf 141304224768237) (lf 1062946280693907596))) (node (node (lf 1433745) (lf 8187789354) (lf 1062977070778040516) (lf 139648178307096)) (node (lf 86871888846994) (lf 14362935495) (lf 68726792429613) (lf 1835104)) (node (lf 368681) (lf 64877494992983) (lf 2007251) (lf 368681)) (node (lf 16040452267) (lf 123709890928845) (lf 572024230805094494) (lf 16040452267))) (node (node (lf 14027202705) (lf 4228309023) (lf 8781695141208057757862) (lf 100066832859176)) (node (lf 4228128799) (lf 1794253) (lf 139104127393965) (lf 125358553464916)) (node (lf 127005875364007) (lf 5973401685) (lf 2023543) (lf 127005875364007)) (node (lf 91882494582086001678942224) (lf 123710025195735) (lf 9408965512754617893054) (lf 91882494582086001678942224)))) (node (node (node (lf 40134926082057) (lf 12282388627) (lf 123710025212065) (lf 3293455)) (node (lf 100615985504407) (lf 106115691421857) (lf 7584161833) (lf 126455380754476)) (node (lf 53330676293661) (lf 123709085556881) (lf 1974385) (lf 131956831289446)) (node (lf 129204361732267) (lf 123709622493337) (lf 1040507) (lf 129204361732267))) (node (node (lf 95117487743109) (lf 9076626847213796245654) (lf 15772475619) (lf 92369177608216)) (node (lf 119309428072601) (lf 125907840344261) (lf 16040960235) (lf 109964048269376)) (node (lf 123708011454621) (lf 1744981) (lf 141303419314385) (lf 123708011454621)) (node (lf 3288719403) (lf 1810525) (lf 141304224653501) (lf 3288719403))) (node (node (lf 3288604689) (lf 139101174472877) (lf 1892455) (lf 105563585773596)) (node (lf 1286173) (lf 57180510879817) (lf 139104127639781) (lf 2064508)) (node (lf 160535408902184) (lf 122610110881991) (lf 2023635) (lf 160535408902184)) (node (lf 8781505959783715651750) (lf 123709890863261) (lf 572022031244836926) (lf 8781505959783715651750))) (node (node (lf 14161207443) (lf 106115691372703) (lf 1908841) (lf 116559507521576)) (node (lf 10805829787) (lf 14027432133) (lf 62129856897071) (lf 139652204838996)) (node (lf 3288670247) (lf 48934106505241) (lf 974903) (lf 3288670247)) (node (lf 106114751783081) (lf 123710025162911) (lf 141304358904033) (lf 106114751783081)))) (node (node (node (lf 92919001325701) (lf 64875347238934) (lf 123709890961617) (lf 3227943)) (node (lf 118209782145171) (lf 106115557171361) (lf 128108608659657) (lf 105565330604086)) (node (lf 87046200935750735069642768) (lf 132505178546321) (lf 508967238281003056) (lf 139654083887216)) (node (lf 128654538801323) (lf 977398781112287384) (lf 17114816747) (lf 128654538801323))) (node (node (lf 95118293049477) (lf 106115288719513) (lf 7315726437) (lf 109961363914776)) (node (lf 972878684850667656) (lf 125907571875973) (lf 16040943787) (lf 125357211287616)) (node (lf 123708011454609) (lf 121510599237829) (lf 9445818464107209818288) (lf 123708011454609)) (node (lf 4228243495) (lf 68725718556701) (lf 9445872513900345131228) (lf 4228243495))) (node (node (lf 10805715085) (lf 138551150084252) (lf 531485236149411878) (lf 117658213859356)) (node (lf 121506840682637) (lf 119310502125765) (lf 132507057823949) (lf 123158724870216)) (node (lf 1324114369164197927) (lf 8191327264458147414166) (lf 2056371) (lf 1324114369164197927)) (node (lf 35737416605737) (lf 139103053717661) (lf 140204578693311) (lf 35737416605737))) (node (node (lf 237593) (lf 140200551833775) (lf 7584161895) (lf 126455112319016)) (node (lf 10671579287) (lf 14832738501) (lf 132507192090855) (lf 131955757547606)) (node (lf 101716168335497) (lf 5973385289) (lf 7986798679) (lf 101716168335497)) (node (lf 97318390276241) (lf 140202699579551) (lf 141304224686273) (lf 97318390276241))))) (node (node (node (node (lf 1335429) (lf 106114751733905) (lf 53332690051105) (lf 1157563658807279808)) (node (lf 30238650343447) (lf 1581121) (lf 7584161893) (lf 105564659515436)) (node (lf 14966841503) (lf 15906480269) (lf 140203773485287) (lf 131956428636256)) (node (lf 1044936280432255142) (lf 123709622509781) (lf 17114783927) (lf 1044936280432255142))) (node (node (lf 110512261177481) (lf 100617327796375) (lf 9445746397716005191840) (lf 3318163)) (node (lf 963870386419851410) (lf 7121298999747529801888) (lf 132506789388489) (lf 123157516910646)) (node (lf 123705863954585) (lf 14430150867) (lf 132507192107217) (lf 123705863954585)) (node (lf 130304812884109) (lf 16846135515) (lf 8389607532) (lf 130304812884109))) (node (node (lf 918828892453707908) (lf 101717040758936) (lf 130307766132933) (lf 126454038577176)) (node (lf 120407194837147) (lf 1026932878649892996) (lf 68727060930661) (lf 1638472)) (node (lf 15235080355) (lf 1098999269653364932) (lf 2023669) (lf 15235080355)) (node (lf 16040468655) (lf 139103053766869) (lf 9445872510601273245884) (lf 16040468655))) (node (node (lf 14026940553) (lf 8523358271) (lf 131407143297191) (lf 138548935098396)) (node (lf 990895282651873420) (lf 8560262138234951729288) (lf 139104127590605) (lf 139651399532616)) (node (lf 127005338443943) (lf 1777753) (lf 16980549861) (lf 127005338443943)) (node (lf 62126769446953) (lf 69825498701911) (lf 9445881521099733975230) (lf 62126769446953)))) (node (node (node (lf 13221568645) (lf 7084346957107568115856) (lf 436899747296051232) (lf 3211535)) (node (lf 1252047977422454807) (lf 4362469408) (lf 7047258153) (lf 117659287601196)) (node (lf 53330676293663) (lf 132505178579145) (lf 1144046262788374702) (lf 131956697071716)) (node (lf 1044936280432255112) (lf 123709622509721) (lf 2056315) (lf 1044936280432255112))) (node (node (lf 900812294115631236) (lf 7010591510958326464662) (lf 15504023779) (lf 3187075)) (node (lf 119307817394327) (lf 9445602264933327044768) (lf 1080992019110461640) (lf 138550679928886)) (node (lf 123705863938201) (lf 14430134419) (lf 141303419347177) (lf 123705863938201)) (node (lf 1062952877763674252) (lf 14967070875) (lf 141304224768221) (lf 1062952877763674252))) (node (node (lf 1433759) (lf 8187789338) (lf 1099005867797004484) (lf 92369446043676)) (node (lf 119857371906203) (lf 15436677319) (lf 132507057873125) (lf 1867876)) (node (lf 6778363945) (lf 531476438982516758) (lf 2007219) (lf 6778363945)) (node (lf 12819226791) (lf 139103322218709) (lf 572024230805094462) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 8523341879) (lf 9076843046387410583718) (lf 105564391079976)) (node (lf 6375612447) (lf 1925325) (lf 8855504637150434525356) (lf 126458065109076)) (node (lf 819750800968704162) (lf 53332287348809) (lf 1040503) (lf 819750800968704162)) (node (lf 97318524526761) (lf 140202833862875) (lf 141304359002353) (lf 97318524526761)))) (node (node (node (lf 1188972293469110281) (lf 1499191) (lf 123710025179345) (lf 3227927)) (node (lf 118208171548823) (lf 141300197744829) (lf 62129453998121) (lf 131952938975276)) (node (lf 35736342700049) (lf 132505178579089) (lf 62129856946257) (lf 138553901154406)) (node (lf 129204227498147) (lf 119311307448473) (lf 17114833147) (lf 129204227498147))) (node (node (lf 95118293082253) (lf 9076653869361651826838) (lf 15504007331) (lf 94568200896536)) (node (lf 828750302635278472) (lf 112713432342661) (lf 15906726115) (lf 116561118134336)) (node (lf 106113677861009) (lf 6174736469) (lf 9445818464107210014928) (lf 106113677861009)) (node (lf 3288719399) (lf 68725987057749) (lf 141304224522429) (lf 3288719399))) (node (node (lf 5436088337) (lf 139101174472861) (lf 64878568865895) (lf 1277980)) (node (lf 2214830107) (lf 57180510822408) (lf 130307900350637) (lf 2080894)) (node (lf 1368103) (lf 119311441649815) (lf 2023603) (lf 1368103)) (node (lf 1450033) (lf 139103322218653) (lf 141304358985951) (lf 1450033))) (node (node (lf 12013756563) (lf 140200686117047) (lf 62129454243941) (lf 117659019165736)) (node (lf 10805829783) (lf 14832771277) (lf 69826572574767) (lf 123159664394326)) (node (lf 468400752277372936) (lf 5973401625) (lf 8523800679) (lf 468400752277372936)) (node (lf 132503030849705) (lf 140202833862815) (lf 141304358904001) (lf 132503030849705)))) (node (node (node (lf 110511187370117) (lf 64874877337622) (lf 123709890961569) (lf 3309863)) (node (lf 118209782210711) (lf 141300197728433) (lf 128108608659625) (lf 1490998)) (node (lf 88521357631641) (lf 132506252353681) (lf 508967238280806448) (lf 139654889193596)) (node (lf 128654538793122) (lf 1008925627905540248) (lf 17114816731) (lf 128654538793122))) (node (node (lf 112710479093893) (lf 101717107875993) (lf 7248609381) (lf 116558433779736)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 15772442795) (lf 126456722931776)) (node (lf 7084274890716363292816) (lf 9003002018649834406084) (lf 9445818464106941382832) (lf 7084274890716363292816)) (node (lf 7449468967) (lf 1567320846287667228) (lf 9445872513900345131196) (lf 7449468967))) (node (node (lf 11879456909) (lf 1564735) (lf 131407277777095) (lf 123155772080156)) (node (lf 846764701413228684) (lf 128107668906181) (lf 132507057823917) (lf 125357748158536)) (node (lf 96218610196643) (lf 9076798002144061571222) (lf 1859795) (lf 96218610196643)) (node (lf 62125695672361) (lf 139103053652125) (lf 140204310388927) (lf 62125695672361))) (node (node (lf 5704491033) (lf 140200551833759) (lf 62129454243913) (lf 131952670539816)) (node (lf 12819095707) (lf 15906480325) (lf 140203907735787) (lf 138552827412566)) (node (lf 128104447402121) (lf 5973385241) (lf 7986798647) (lf 128104447402121)) (node (lf 132503030833321) (lf 1008928926708973726) (lf 141304224555201) (lf 132503030833321))))) (node (node (node (node (lf 1335443) (lf 132504104607913) (lf 436900847076180048) (lf 3227913)) (node (lf 47832447000599) (lf 35738289045536) (lf 62129454227529) (lf 1409068)) (node (lf 8191210140627843104918) (lf 8707854109071898083468) (lf 140203773485231) (lf 138553498501216)) (node (lf 1044931881915957384) (lf 119311441764553) (lf 16577781975) (lf 1044931881915957384))) (node (node (lf 110512261243017) (lf 105015642742935) (lf 9445746397716005126304) (lf 3285391)) (node (lf 1253401) (lf 9445602264933595545776) (lf 132506789388457) (lf 125356540198966)) (node (lf 123708011454623) (lf 14698586323) (lf 132507192074449) (lf 123708011454623)) (node (lf 846773498580123788) (lf 14832853147) (lf 8389607516) (lf 846773498580123788))) (node (node (lf 148437157003280) (lf 105565532782744) (lf 9003074085041039229124) (lf 131951596797976)) (node (lf 120407060603027) (lf 1026937276964839556) (lf 62129722662957) (lf 1736788)) (node (lf 12013887651) (lf 1098999269854716100) (lf 2056437) (lf 12013887651)) (node (lf 11745452199) (lf 121510733455517) (lf 2089087) (lf 11745452199))) (node (node (lf 11879587985) (lf 35738356211743) (lf 9076870068535266394310) (lf 139648446742556)) (node (lf 990895282853224588) (lf 8560262142083443769480) (lf 139104127590573) (lf 117661971955796)) (node (lf 127005875314855) (lf 53332287348821) (lf 16980549845) (lf 127005875314855)) (node (lf 62126769446929) (lf 1576329145255452702) (lf 9445881521099197104318) (lf 62126769446929)))) (node (node (node (lf 13221601413) (lf 8855234388183685070992) (lf 123710025212121) (lf 3244303)) (node (lf 100615582834835) (lf 106115691421881) (lf 57731139051561) (lf 123156845821996)) (node (lf 35736342732825) (lf 114912724066449) (lf 1144046262788341934) (lf 138553766936676)) (node (lf 1400875) (lf 119311441666201) (lf 8523849851) (lf 1400875))) (node (node (lf 1155085) (lf 9076653869361651925158) (lf 15772459235) (lf 3219847)) (node (lf 119307280507017) (lf 9445602263833815416992) (lf 1049465172316979368) (lf 139650191573046)) (node (lf 106113677893777) (lf 14698569875) (lf 132507057856721) (lf 106113677893777)) (node (lf 1062952877965025420) (lf 16846119067) (lf 141304224768189) (lf 1062952877965025420))) (node (node (lf 11678236816) (lf 8187625498) (lf 1099008066820260036) (lf 94568469331996)) (node (lf 119857237680274) (lf 15436792007) (lf 139104396091627) (lf 1884262)) (node (lf 827433) (lf 64877092331542) (lf 2056439) (lf 827433)) (node (lf 16040452263) (lf 123709890928797) (lf 572024230804963390) (lf 16040452263))) (node (node (lf 10403111059) (lf 8523341871) (lf 9076870068535266164902) (lf 1376296)) (node (lf 6375596055) (lf 1925339) (lf 1957999) (lf 131955623329876)) (node (lf 1035923583082487970) (lf 6510288983) (lf 974951) (lf 1035923583082487970)) (node (lf 106114751783085) (lf 123710025195679) (lf 141304359002337) (lf 106114751783085)))) (node (node (node (lf 92918464454789) (lf 34638307581975) (lf 123710025179297) (lf 3178785)) (node (lf 118209782161559) (lf 106115691389089) (lf 7047028777) (lf 138550008840236)) (node (lf 53330676293657) (lf 132506252353737) (lf 62129722499121) (lf 139653412798566)) (node (lf 129204361715875) (lf 123709622395033) (lf 16980599019) (lf 129204361715875))) (node (node (lf 112710479126669) (lf 9076653868811560468630) (lf 15772442787) (lf 100065759117336)) (node (lf 972865490711134344) (lf 125908377215173) (lf 16846266603) (lf 117660629778496)) (node (lf 123705863905425) (lf 119311307530437) (lf 9445818464107210014896) (lf 123705863905425)) (node (lf 4228259887) (lf 53332555767837) (lf 139104664527069) (lf 4228259887))) (node (node (lf 5436219409) (lf 139100905906333) (lf 531485236149411878) (lf 109961632350236)) (node (lf 414348759850500108) (lf 468422745127460872) (lf 139104127639725) (lf 116561655005256)) (node (lf 56628540153895) (lf 122609976533143) (lf 2056419) (lf 56628540153895)) (node (lf 62125695688749) (lf 139103053717709) (lf 141304358887647) (lf 62125695688749))) (node (node (lf 14161240211) (lf 140200686117039) (lf 7047274597) (lf 123156577386536)) (node (lf 12819112095) (lf 15906513101) (lf 1648386740367253550) (lf 125358687682646)) (node (lf 101716705222823) (lf 53332287332425) (lf 8523800663) (lf 101716705222823)) (node (lf 132504104607919) (lf 140202699612375) (lf 141304358772929) (lf 132504104607919)))) (node (node (node (lf 110512261111941) (lf 531458844581478422) (lf 141302345441441) (lf 3178801)) (node (lf 819742003801809042) (lf 141300197695665) (lf 132506789404873) (lf 109963377180726)) (node (lf 106113677910173) (lf 1080987069898653896) (lf 508967238012370992) (lf 106113677910173)) (node (lf 1417261) (lf 1008925627771322520) (lf 2072701) (lf 1417261))) (node (node (lf 112711552966797) (lf 106115288604825) (lf 130307766132963) (lf 117657945423896)) (node (lf 972878685320454280) (lf 117111747289221) (lf 16846250155) (lf 131954281152576)) (node (lf 8264866511433774596240) (lf 990910679573217476) (lf 9445818463007429755056) (lf 8264866511433774596240)) (node (lf 7449600047) (lf 123709890978005) (lf 9445872513900345000124) (lf 7449600047))) (node (node (lf 14026940557) (lf 4362592311) (lf 131407277777063) (lf 125354795368476)) (node (lf 990879889489084556) (lf 128107668971721) (lf 139104396091597) (lf 126457259802696)) (node (lf 100616656707747) (lf 9076770979996205891734) (lf 1859763) (lf 100616656707747)) (node (lf 35737416605713) (lf 8265136760400524181660) (lf 140203773386943) (lf 35737416605713))) (node (node (lf 696345) (lf 864796144030826654) (lf 7047274569) (lf 138549740404776)) (node (lf 14966579355) (lf 13758931085) (lf 140203907735783) (lf 139652339056726)) (node (lf 128104984289417) (lf 6510288969) (lf 7986667575) (lf 128104984289417)) (node (lf 106114751766673) (lf 1144037465621479582) (lf 141303419248833) (lf 106114751766673))))) (node (node (node (node (lf 10872832132) (lf 132503030800529) (lf 436900847076180000) (lf 3293449)) (node (lf 47832447049751) (lf 4362584112) (lf 62129454227497) (lf 109962706092076)) (node (lf 1318945) (lf 1712209) (lf 140203773452463) (lf 139653010145376)) (node (lf 1044936279962468488) (lf 119311441764505) (lf 16577781943) (lf 1044936279962468488))) (node (node (lf 756688309946753156) (lf 135802505322663) (lf 9445746397715736690848) (lf 3309935)) (node (lf 2214797321) (lf 9445602264933595545760) (lf 128108474212521) (lf 126456051843126)) (node (lf 88521223381137) (lf 14295916691) (lf 132507192074417) (lf 88521223381137)) (node (lf 1062952877965025450) (lf 14967070931) (lf 8389492828) (lf 1062952877965025450))) (node (node (lf 1302673) (lf 8254906395) (lf 1099008067021611234) (lf 138548666662936)) (node (lf 120407194820755) (lf 127008023060679) (lf 68727060930605) (lf 1753174)) (node (lf 1017911383730471075) (lf 1761367) (lf 2007267) (lf 1017911383730471075)) (node (lf 12819226795) (lf 139103053766813) (lf 69826438225983) (lf 12819226795))) (node (node (lf 14027071633) (lf 69823350956087) (lf 9076870068535266394278) (lf 94569274638376)) (node (lf 2214846491) (lf 8560262142083443753096) (lf 130307497500845) (lf 123159530176596)) (node (lf 127005875298467) (lf 48934106603593) (lf 16443547861) (lf 127005875298467)) (node (lf 91880723694654925561987088) (lf 1576329145188270110) (lf 9445881518900173848766) (lf 91880723694654925561987088)))) (node (node (node (lf 1122313) (lf 12282388643) (lf 123710025212113) (lf 3260687)) (node (lf 118207768879251) (lf 106115691421873) (lf 7584161865) (lf 125355869110316)) (node (lf 53328528777241) (lf 132506252353741) (lf 1144045712696983726) (lf 139653278580836)) (node (lf 96218878664867) (lf 123709622493385) (lf 1024123) (lf 96218878664867))) (node (node (lf 86321394720901) (lf 9076653869361651925142) (lf 15369789603) (lf 85772107743256)) (node (lf 119309428007063) (lf 117111747322053) (lf 1080992019110232232) (lf 1572928)) (node (lf 123705863938193) (lf 981902380739747986) (lf 132507057660081) (lf 123705863938193)) (node (lf 1433647) (lf 9224371956933029675162) (lf 139105067180221) (lf 1433647))) (node (node (lf 5435957257) (lf 106115557073053) (lf 1099008067021611204) (lf 100066027552796)) (node (lf 119857371898002) (lf 1646665) (lf 132507057873069) (lf 1966192)) (node (lf 827437) (lf 531476438982516758) (lf 2023651) (lf 827437)) (node (lf 16040583343) (lf 139103322218701) (lf 572024230268092478) (lf 16040583343))) (node (node (lf 12013723795) (lf 106115691372719) (lf 9076870067985174806694) (lf 109962437656616)) (node (lf 6375858207) (lf 15705260236) (lf 69826572574823) (lf 138552693194836)) (node (lf 1384489) (lf 5973401673) (lf 974935) (lf 1384489)) (node (lf 132503030849709) (lf 140202833862871) (lf 141304359002305) (lf 132503030849709)))) (node (node (node (lf 110510650499205) (lf 64875347238950) (lf 123710025113761) (lf 3227941)) (node (lf 100615985488019) (lf 141300197744817) (lf 132506789404901) (lf 139649520484396)) (node (lf 53330676293649) (lf 123709085524113) (lf 508967238281003088) (lf 138554572243056)) (node (lf 95669055742114) (lf 1008925627905638600) (lf 16980599003) (lf 95669055742114))) (node (node (lf 112711552868493) (lf 106115288719529) (lf 1876069) (lf 1245208)) (node (lf 972878685320454294) (lf 117111478853765) (lf 16040943843) (lf 123158187999296)) (node (lf 123708011454617) (lf 121510330785989) (lf 8892402629997261095088) (lf 123708011454617)) (node (lf 7449485359) (lf 68725987057693) (lf 139104664527037) (lf 7449485359))) (node (node (lf 9731940489) (lf 105565801250972) (lf 64878166204454) (lf 116558702215196)) (node (lf 103914654638235) (lf 468422745127460872) (lf 139104396091621) (lf 117661166649416)) (node (lf 1324087980348211239) (lf 9076798002144061571270) (lf 2056403) (lf 1324087980348211239)) (node (lf 62126769446959) (lf 121510330736797) (lf 140204578824383) (lf 62126769446959))) (node (node (lf 945853788618670227) (lf 140200686117023) (lf 57731273498697) (lf 125355600674856)) (node (lf 14966595743) (lf 14027432077) (lf 1648386740300070958) (lf 126458199326806)) (node (lf 97318121824393) (lf 6510288981) (lf 8523800631) (lf 97318121824393)) (node (lf 106114751766697) (lf 140202699612319) (lf 141304224686305) (lf 106114751766697)))) (node (node (node (lf 92919001391241) (lf 105015777091751) (lf 9445746397716005191888) (lf 3195229)) (node (lf 963857191877664914) (lf 141300197695649) (lf 132506789404841) (lf 116560447045686)) (node (lf 123705863954589) (lf 1008921229187940496) (lf 508966138500743216) (lf 123705863954589)) (node (lf 59926672416811) (lf 14967087323) (lf 68727732019293) (lf 59926672416811))) (node (node (lf 918820095555379332) (lf 105565532897448) (lf 130307497681093) (lf 123155503644696)) (node (lf 1269787) (lf 125908377182341) (lf 9224444023324234498218) (lf 138551351017536)) (node (lf 11476983971) (lf 1098999269854716114) (lf 1007735) (lf 11476983971)) (node (lf 11879702699) (lf 139103322218715) (lf 9445872513899808129212) (lf 11879702699))) (node (node (lf 10805715081) (lf 4362592303) (lf 128108608413863) (lf 126454307012636)) (node (lf 990895282853224602) (lf 8560262142083443769540) (lf 139104396091565) (lf 131954818023496)) (node (lf 127004935774371) (lf 9076798002144061472918) (lf 1728691) (lf 127004935774371)) (node (lf 62126769446957) (lf 9298167940976811278492) (lf 9445881521099734106334) (lf 62126769446957))) (node (node (lf 696349) (lf 1144019871287591070) (lf 7047274537) (lf 139649252048936)) (node (lf 12819095703) (lf 15906611405) (lf 132507192058031) (lf 125359358771296)) (node (lf 128105521160329) (lf 6510288921) (lf 17114783975) (lf 128105521160329)) (node (lf 132504104607917) (lf 1144036915530088606) (lf 1157564759124345056) (lf 132504104607917))))))
set_option maxRecDepth 524288 in
private def p2479482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217626085c090b30c8c1c2833e8f2b0f0c1d74345846208bc0e58794867b0cf42a4834490af15341164855804a0b8a356c00f0d591f06260844c8d5b054c0b9461d810a15f410c460b83fa07b402641e783ce187402245c383be0a2a2d7c60b008906ae2c988350e1e16bc3248595049a1bc43a287cd0b16215c17d81aa8b5f164c2ca824d0de21d143e685af0d5a1c3a2d7c5930a8a1f3412686f10b861b042d784e90f81213609b884c8b87164c41a85c30e1d20d62c98595049a1bc438ac7450f9a1ab62ab854505760d0a2e1c5930b86053433f45c38b2616543e685c3049a1bc43a285590aae15342a28343057a0a2412d825d0d5a08ec116822f0e2a20d23c6c1d90515170e2c9824d0de2170c32485450b2a1f343a28107109a1c1c42a866502221b042ab834305f60aec3c6870f04a216ba42ac5930f9a093437885950e8a155c2a2834305f60aec3c688590e1d170e2c9824d0de21f342ca8745020e15142e1870710960e3c371885506c6029c16948558b26093437887cd0912215415d870e90b7040c1ff45c3820e043c08a86650d82170c1298836835701e40a781aa90b309542d748578b26165412686f10e8a213a42ac5930f9a15542a28471091e122438c870f09ba1112429c7cd049a1bc42ca874510a5212e2ab85451095214e42782bb10a30534387484f8aae15141a1484d8aae15141c8884b88520bc419d484981fa033a38ac15302be057438a86ad0af6097410b484782ca08b2422c1110515210e24b844690830c24205483f813208c241ec5710d5906ae34b81ab0cc920b6036882c8b871cac12985c29077025411748398ada1c522d7c14f0d2d16b618482d0835709540d5424d8b2609342d5c07f0cc909362d785ab0b5a16a42c987cd0b1620e441d8697035700f407181ab017e06341264839907a1b042aa854500fa19240948838907b15542a282830c0201f4324812b1073039417e803d089a1a5c0a7870e8b5f164c3e685970b2a15642aa854d0a8a01fc03e86650c921cac41c86c10b5e170c12a8697107a20ec38c81df02920a1c33f814f04b6097438786ad089a08ec17e822f01ba0234416483b8aaa15140a4883b0cfd20f62aa8545020e0a2c0ec81df0cfe1c6441dc14f0e1e129422345af8b26165439587cd09ba16bc18184e90e32039434b81df020e0a2a41cc253025216fc41bc30301c902a60548180906b023400347f38f9a16542ab85450fe520ce0ae822c9063054c22b482f838a04fc0cd482d81f2033a415c2b9089520a6215849b088d209e4078187088e112c17d800b05811d660918758904b124c18482d490470254118482188561614163849908d51d462bd8750903f131c399481d8936060a3e5c7cb0b760be43e648138786204a40dc133040608f415548198986168a40bc0f700ca013240ac2bb0675204e1928342902310ac15a84990895203e2b382bf08952036049835a901713ec2668532901313e42188464900f0fa4402c32906ad200e048804c9003041c14447ff864a0cea3fec2670b991fee1d885a48ff307cc02645a18b1a16823fbc4cb0feb10b422247f38e8a1fca3d8c5930f611fce157833a8fe308240fa804c8fdf0c6402647ed80ca070c02647eb812a0b1c1ae47e9859a128416447e78b1a168a3e5c5bf0b7a133426e87ca8fcb03f41d583fc809f0b4c02782d08ba3060c0c2823b0012015c01445cf8ba214fc2e747e38a0207cc29d47e18aee09ac10c45bf8b7e15142e147df87620d0a3eec2b508891f6e2c1822e8fb30fbc2c085e28faf09ac3604765841e1d923eac3d90aca0c8c19f47d387c617323e8c5430b791f3e2ad833e8f9b16543e5c59705dd1f262b287c787b2094c2de47c584ea09dc02647c382c201323e0c2510f191efe21584448f7b139422347bb8ada15bc33c82c70ce51ee60fd84df0a791ede17d82f90b711ed60b281868f67164c2dc47b189fa17823d7c2c70b0a0d723d6c58d0992168a3d5c58f0b491ea623185e88f4f159c15a844a8f4b057410782308f4705740c047a184e6160c2f0479f8ae2085a3cec1610f271e4c137879b8aa608ca3ccc15d041e08aa3cbc1c10f2b03d4026479384de08aa3c8c1f100991e3e192833e8f1b16ec2e185950e891e2e2ad83408f1316041ad4787858e11aa3c2c56309ca16ea3c1c5ed0d6d1e0633786db094a1b7a3bfc2050a751df613585cc866b156c19a844a8ef70f3419f477987b216f23bbc3cb067d1dd6191835c8ee70ed408884068ee302fc125476f864e15823b6c42b0936119a3b5c0f900da02723b4c10d05151d9e1f085c88ecb0844003476386460d6a3b0c3d90b811d7e1b986d68ebb0c8c1ab475b864e0cfa3acc13500991d5e03181848eab0484099804c8ea7049409c804c8ea3055410b474f89b6111a3a6c3bd0e970f241774749822a0a223a3c11105111d161e1874387aa0bba3a0c27304ad1cfe26b84468e7b011c024827c8e770f2c2dc4739847a04cc00f80b28e6f13042d147358636081c29d47338b1e168a0f4c04503d21876304862b0c391cc62cc859b05dd1cbe097811f00991cb624f816503111cae1e383db05dd1ca6394836d06fa1b5a394c6f306de1b62393c36d06fe18f2392c6e506da1b9a391c2b506751c86390870908f21c2a390c48308ea1c4238fc6a509061aa238ec1df050d) (ReplayFast.packedGroup 6 0xfbc2f885de8fbb159c3ee49c989fa15fc2ef81030bc1271e0fd8534938b27142d2491d858e24720b8c28702e2085a438c40310e127161d8833e91b703cc07b88da85ab0c2416a49c386461c8a16ac47b05a926fe2b989be88e711cc22a49c18aea26fe277845291b7236c11749bd841e161c0b38234937710bc225844709c60b024dcc30908110b1617c82c490d30d641ae88690abe040c46e49b786460cea4dac00f05a926ce1a0800b017126c61e1833e856f0adc1a041c38a7a14cc0e1850e935f0c24249851c935b080c15647cb89ae16ec3e58555088926ae215846a935302041f08904934f157c19f49a58356258a4d1c4a50e7d26861c98340861709940858288860b0c2c18247f9840e1fe24cfc3910abe152c3bd499d87920c3c214499b80de028a4ccc14102d5265e1de83eb0845265642082f9121d264e11c889f045a08bc0b488029177162404a8774843b021410e420184020c4c45d49918ace0ad43c5844a931f0fbc3ae478b8a8e1e2a282c5050bc126362768452931715d41f185c8931307340b54987898e168a4c2c68d049e196a4c1c09906561eba134c4ed0b91039e130828901ce092a041c08304d1260627d85990bbd25fe2c3843302ce119a4bec07d0d8907860f0811382260a2a4bdc3810da91f6e13987da92f310ac24c844692ef09cc3ec4975865215824b9c42f089925c603e864692df191c4b6c07d0ddd09a6134821892d723d43624969829a1ba24b3c2630e9125960a4863292c7158c26b85b892bf257c4b0c4e305dd257e490870a929b137c4a6495d8d26135c347495b822a0a2a4acc1db03c61a0a4abc11512ab078c145477184aa1dc24a9c1e3050d25462f785fb0e0d1e0e3c186c0929f17b42f5870289ef189c27b494d89ca1c2a4a5c261051125264a486c10bd61af24a4c5ef0bf21c62279c4e50ac61702075c0e901d61732136c59104da13cc2e5494789da119a4a2c2630b99250e15884990889250605f83e1075d24fe2ca84d10b8124f612d84ed0bc124ee06780dc92730ab415382710c1522de0a488b6926f164413187d2926b12c4284407180e21582499c6f502961a2a498c59111e524be12980e4925b070c28447d38aea1f4a479c57311e524ae183851e92530944493c4df0b7d249626085be876b0ed420349238d26248626e82ee923f13a426a82ee923b0d641ae85d50ab6119248dc35b06520bba48cc55b06ad245e0088824922b011c10649138aee085a07cc57f0a061192036c0f900da028a488c5690ec622fa487c5450aae0cfa0bcc0b502f202da486c503086212fa3e7c5470f9d1926324837f0e0d242e32483810dc51d7e485875f0c71242e1b783810c792426483863f07021b62483c37f06fa18e2482c35906b6161416549038ace10b42b047238ace1c8a480c2ff05f60d0a460c567089921062a2855706811e562a5855f068518b63258629829a1972234c4690a9e11b2311c37d1081187e2cb8794808b188c02246078c46181a30cc6290c31185e31486168c2718a430946118c5a187a022c611008918363068044915308ec454484d87922132425c3c9109522062bf88808f2b0c943ca480b8bd6202a43ac49f10e920462b3881090271594409472591821c92437c86f06bd23fe13985f305551156277845491fb14fc2d248fb8bea0fbc21148f98b0a0b1c2324855858e2152307c60f008923de1d985a490df21bc47ac07d0c6d23c600a818090df1abc127887f11e208e4151886f113d23ce27785ca91e31abc12788f3055223c42fa883d0c2a1b4a479c6af049e21fc12d858f0ee31dc406f48f191be1b223cbc0650f2d23be0bb80b291db10bc0a348eb8aaa119a474c099045d1ea63d4823491cf0ecc43d48e5840207bc02648e38102054c10d48e18326051a46fc3b30f5523762c4809b045d236e2ac85e287470e8c1cf85e291b3156411648d78a0214e246ac09506b1234e2ad8557097d2346318814d0c81233e0a6870a919b05042b0462b87c21012304c609008918562c685408c13182431586149197136c224435f80fe194a1acc3590aa20d7a464c153042d231e2c282c706bd189603e86348c1f189430748c5842a0d3241ec56b1079230e1bb837b0c7d23061bb83690de522fe2b785710d4122f611e818a9177138429c48b9893a13f429d46678cce22de0a6868e916b08f415648b386d20cca458c4c30b4d22be047835a915b13041d885a691570ec443d48a9845e08b404887c2914f14ec29e88a585fe12c417748a388f2123c36e48a187420e7c1ab48398ad620e244fc27104de013244ec14f029219da44dc1490cd122660a4866a912f0524318479184061e4244ac0b3044a0602449c27904f60132448c0950175223e01280bc911b007c05e488b8a060bba2f3c01f00d517962f3854d0bc9222603f862e910f01fc32848858a86177a227c1490cd9112622785470891132626484c70e15220e184851e9103058c283846690ff0ec43d5487d803a061a43dc58d0b4921e6215886c90ef081415548758a86151c0b184ff08cd21ce011818890e316342e6486f8066049c07246058c521812436c57f09fa1192435c54d0a8613742dc479d846e1e72434c35d06be0ca41fe430183ee0a9201fc301007d219e2b283d910cb0d0c19e83230735218e2c78861876e169242fc4b10a75)) (q (ReplayFast.packedGroup 6 0x166455dc34315730aec1774ab7892a00441694aaf8ace1a741078211000e0afc1a1478d886e1aac107821105161e3400381e3057e25344604a8f8ace15bc2b682b5151e1bdc191838506812a3e21b849908561f7439b828b03c607644a647378a7e126421587370fb91cfe336873f151e15b45294a8f8e7e2a942c9856d0d761c044ab87110bd6258c539c3d91529219e12a84f28e7f29cc552873f15622a94539873f10ce2aba42ec25510b9219e08a8a8f15361ec239fc0a50ae215bc2b285930ad210ac39f86a30de60c8c2b0820f0422001c15f807910ce196a39fc42b014a15c42b785650b2615a439f86b50d320c8c2b0820f0422001c15f807910ce194239fc42b0ade15942c98569155a0c8c2b08ab7092e1cfa55bc0a50ae2255c354820f042201e40038661057e219a55ac5c109e6130444186869567125424886de955b0454164887912aa1be2555c5eb12c529ce539856f155619ca539ca7315570e145558aac9563053437f4aaf829a1ae2556c0790faa18b2555c385064615945164a738ada15bc37b86b50de604545398aa9829a1bd2539c437093210ac3ee878d14e52a9e03e86f0954b15ac3694aa39126178c2f083f90a02013246dc8db0f412a8603e86b2835706ac3bc4a9f8dce0f4c32b4a9d80fa1b5254dc25b05112a6603983ae952f13f423349c58a7e271254ac0790cbd199e44e86669527156c19b844c952301f43384a8f92ae233a546c5551517111c2608a4e8e9f10ac3a744bd897a051a430c53f10c12a261918a7e8edf1d943b749f987660cca159c01d056627e21d2c0db01ca0e940674a878cd20c360a686a4802f005c159830d05cd2a1600582c29437126c50d4a838f220a5c04d822a943710ac4138a1a9503217421d43a98752158253fc3850e4529f603e86e494f70ae40034a7980fa1bb24a6c94d0d2a136c38b4a778a7e206253ac2b5067929ce37a84e50d1529c63778a090cc529be131828894db077c535c25d050d29a608a85c2822707940894a67822e07941454a658b1e2062531c1f710dd298606d80090055275611c8129054505664ea815894bf04fc0b5483b8b1220ea52ec25d0e8d296e133874694b3096c3a44a5784fa17a252ac6e900fa1902529c14d0e1105c62b88170919f233c33d44938aca1de2243c3cd084112162888487090a19da246c4d309ce0bba243c48d090e124c36d448d8e16123436f4a518b760bfc2de4a4f8a7e168a240c48102aa15f422b405981be038c02c8040922709ac4894a4d84aa13942cb85c094970bc419e4a49857e1e52523c53b05ea14d2522c14f0d49290e26685be8c4f01143134a418aaa178a265c4cb088d28fe26682ee915f0fbc19588ae947b136451dc4cb05dd28e611c822e8c130fbc1c584228233182408c494782a6251a51bc4e1099e0bba510c2b507261e2a50ec1ab0aca0f0c2dc491d8ac624723f5c5890fd527be19189ee942b15d4508434b8afa0d2a10ec57d043926ee2bc834c831308dc0c4491d800626ea43ec57f1239209e43e88268fd70e343f54a038ace280a503c237143923c60fc88f08feb159c3fa45538aa6288223bc477087527be2b289ee93ef17cc4fb49d18b06281a4e5c5811395210e21588429347158c4d149438856250a491c91f12451e6e2c4879a92c3162450a495d89ae274249fc563127d254626889608f0725443c1494d929a2572486c599121924a62fc892881f310c407c4a358a9a153c0e381cf097d097e143828b04be045c3064a33827e05b2518c3b10665275e4eb80a2945f017c015402780c6009a516c2b5068128ae26a85ba945309741444a27861211ec1684a258a9e150c2234a1f82ca161c4d5478789ca06b20c4c4a10b0e0594163818908d6080c0f88a1e8313059425081890f0d21f6253887c831315742a78165094206223fac2b5094e1fd24d5c49b1355288e26885ba9443157c1118360943f157446e4a1d82c207c40c148dd913e23740264a1b93ce00a40c34a1984a6285e1ed85be860309441804015840600524e0c47b13812856195809906c1284e23b845694230f8c1a44a0f846203fc116468384aa1a0a506c211013d282e32c824f0d15280e40782bf140610b4504c3d7078a0bba503c16104f208b2502c57908ad12de25b8560802b00540c54833841e20ca501c80f1403156c1a14189845a0624011889e8a3713b428d49ff8d6a077c34549fd8d76077c34849fb8d72077c34749f9858e0b8a498c26b126127de13a85010bc111ce2b9847293eb084444f804d012e08ba4f9c025031527c601d80dc93df0e0c3bb49ed87d6166c2f149eb886213e423749e9841e059c11849e7830601840c349e580fe278e03c863a907f1634430479b842220fa115c79b04551ff62b587fc88db161425082c708d927860e381cb028d25d62cd858112e9277e44d868093bb0c2420249db8aae0d0a119c23d040607c444f804d012208ca3bac0950b120e1c3ba49d98afe27624c9c5871325276628382750bc11ed611d87b4931f0b1c4c749d7817a03cc05c49d58c32183239dc5650e75274e118855f0f111ec62f5857f0f61274624b84458856158c22248b9825a22e24e7c4f90862119a45cc11d00991f2e2b187ca8fdf22e44e487ee939b158c2de48db84e6160c15382a511b61fb243cc49710f122ee16388ba9397) (q (ReplayFast.packedGroup 6 0x166c2cc85450ab215c42b6856900fa21442fa83ef0bca1bac34f82ef0a0e11743a9842490a30e0c55c89b68e97009c43f856f0cca19242cd85990aae151455d8a7c8c93009c43f81b90022199403e8571014a15a43248273117e1a7c191874a8c9315bc2b685f50ad21f644f685e30bc21bdc32486e507e6141c15d85671116105403c834310a21962445c7530f7d1d2e1c183ef0f1217d43ec827304ee09d404e875300de23ec4cb89030e952146193804d006a24ea3dfc3c908520c440264665802215ac3df8aa70ad601e4332856b0ade1bf41c185450aae1dea3dfc0110ad62a9c2b5856f0dfa20e4215883d0ad2159c19183830ac2084410780070f1b0afc1a04027802206e42b480270f1a17d42b6856f0ae21efc35587130df609cc1f787d913da17942cc850705de1d4c4b6884b8706212a3dfc5710bea164c54a89ef0fb209cc3d0c07d0d3d1e360dc8011004e0b5e2b58850804f009c03e82d688bb0c4417a82f1009a1efc04d845d046919262fa856f0ada15a445f86f704e61e844f6888a8c5b158c1e7898e85af15bc16b85450aae164c2cc859b0dde1bec1778ab907060f2419d42d78bea15c42b782d70d5625dc37d42d78bea15c416b89ef0fb209cc34f42d78bea15bc2b486e5117e2a3c39d827309a227b417740278ade15ac37e871b0ac62a9c1e5832307060cfa008c07d014a25ac008802700f218b2013c649004e00442c989c3152100462b6899914a62664324802714fe2ac42ab854503720dfc3c6814d122e122c29f870b0db605242f984fd0022168c34784c105ae07fc18385388917125424586da952b15bc554478d8ade05343c686f494ff266432480270b261cfa4ccc649004e16642cd8ab90b26155c2a287df1331270e2cc859b15721f7e2ab85450fbe1eaa48bc37f122e1b0a4cccab901a229c41a14027804e25f233cc49908560cac41580068c53206437f42b78ade22fc32686f8804f23f4013864903720adc31480790cb518a62b8856d00f2197c327842b0c9a18a433042b78ace009c2b8856f0ada02942b482b70e021bcc351842b0646270a15bc567004e19242b8856f0ada06e40528569152a19e435386f70e2209cc2f987a10bc613ec1fa82b7157221941eb82ee856f09cc2f985e307ea0c8c53f84a3056e2a8a33cc5670ae215bc2b681b9014a14fc2b4842b0e6e21e419186790ac21aa4108820f000e0afc4cc85a4952b009c1bf85670ade15b454a86f70646245c3c686dc952b009c21586298e6e0dfc2b385710ade15a43148323122e158443f8aae8c53245c36b40278c92009c314873e8c9b17cc27e87a08c5306e42b287c700f218a2013c6490372009c3268a9180f2198a326c64d03712a3e2b383d5131f138c3d9464d8bde159c2b8856d0c9a0f541e18a9500f20bbc32788538a061e82326c7b309ca052403c864c8c570ad4215849912ba1f7437c895106460f0c53f40278ace15c42b7856d014a15a406887c70e0a1aac38986fb04e610ac01383230ac21b8433c8211041e1c5c0038309057e0d0c1d88a710a0617a41bf862a8f8f17bc3e346498ad6029438386490de2263c2a2885310a215ac38d86f10ade1bf441c80a50a7e009c37189170e32168c2608842931f15ac0dc898f0e3615bc37e8323014a20e441e8569029a1c3c2b3842b1387009c2b08211041e001c3d582bf13330ec4432498f8ad621442b5814900f21a5c332825107b213ca35dc42f0ac119e64fb85f3085613f424b856108ce1e844cc44498576139c22442b784120c6445341e189fa272a0dcc1b915220adc552856f037219cc1f785710cd215b433c83830d7619ec2f884fd139617942cc859b11260bbc18d81e08d7706e415b856f0ce60e0c4f7867d064614fc40c8abd0ced06e62b7856d056e2a942b489c306c60dec1c081b90d761ad4359898f0d61270e15b8aa503722a842b786b507de15b435d856907061d741638ab70d6107861e4841e837301f415b8aa5037207844e18a8f155a2b044b483ef0ad20c8c1c1875d059613f4561c9cb0a8a2712560c3ef0be215c42b68ac10dd61a7c27e89cb0bca05242cc859b11261a2410082ee95830c8c1c18abd8ace2712556c56f0ada21e45544a8f8ade1be43768323070627142b388ce938715bc2b6853f0ad2270c2f88315151e0fbc1c487fb083d2a3e2b78abd1551270e37c86ed155a1c420f0c1b90ae215bc2b682b7154a15a40f089c30e7e15b42b48593151e15bc53e86f90e76137c55fc1490d152ab61c7898e951f0fbc54749c383c2270c43c83ef155a1bbc35587130e2e0c8c1c1842b092e13f43c485e5044a119a556c3ef0b262a3e2ef89ef0dd613f4376487985921bdc43c86f893872af41c48a8f155a270c38b4a8f951e1baa4e1c3890796270a55ec6e50df20e3c55641e18bda17c438b41b98ae215b40f1849112a60a2c0f080e9014e05660b981b902b12ab62b382b5062a128c16f8811059a0c8c1a042b7856e25f2547c6e50dda0b1c43c42b78cda0adc47ec14d0d951e361c289c48e7f053438642b78e7e1b24552878d0d5d009e1918567056a12641c282c705c60b7c15b80268f1b0dfc2b68115151e1e3455b86dc8f1b045454785670ae215bc198856908562ab41918abd076223f43c6856100f216645384abd86460dfc2b385710ad22adc557856112ea) (ReplayFast.packedGroup 6 0x15144e587570e1608860a7869300f2088433047578dd6009c1a98545002205942a385670e9604f44e5856907de17a412d87570a7e20641a98545027a009c00881650dd6151c2b3874b07de15a42f4825b00f21974143822113f51d5e2b48011027a1c5c03c86630e3a088434a474b8ade004429f85690df61bd438284fd10321be2382c46f0fd2119a1a9c0270dd60d4a1f3c56f0d6a059429f85690eda1c1435c849f07cd0d4e0088165027a0d4c1c18323138a04f4191838300f21dec33147058706119c218874d0f9d0d4e2b7853f0df61c1437a835305921cbe40c86f9093e13f423443538ade1c1437a835309fa29dc37c4353894215bc38286f50ad2119c2aa8a770df217c41a946f791d6272a1a9c31513921cd43f1804c804f1bac2b5871b154e15ac2b786fd0022059409e80a50ad21bdc371890b004e059429f870f091220640a787190d2e127c1a946f787061284163846b100e10c417783c90f9d1bae09e85690566164c2f686eb04b609ec13c86f70dfe0fbc2ef84fd00fa04f4200853f009a1acc3768079153e195c125871d025e02fc344825501bd1c061c484a1058e246423546ff8ade29f237bc6eb04b615bc09e85ed0b26167400889ef0796159435a87010b7a1be403c86590e3a095434546eb8ade04f42f685930ad21ec43ec85e113da1be4276850305de18b437a84830dba1cec53e46dd898213a44ff8518890f140c218846e856715ac553856b0ade1bf44f7813c84430fbc1c1875d06460acc0b289050136116c2f482791126088439781f9090e018c0c0445b8a0e116c026872f03f21d5c24346d98bde164c46d469180fa1baa09ec07d0d8a04f4346c56d0d991026268844c837315b42b786f6827b15c420481b9154a04f434d80110a7e15a40b28273046e08ac116809b0f2216941d8862983021e540058764827b15c40dc8aa5027a1aac2c985650f8e175e03c864e827b15a40088aa50372102405286d1046e0594139822b01361e4411685590a9617bc3e382ab027a017c0c0440983722a9400880a50a7e15a42b788bf02ca09cc11b822d0456152c2ac855f04221b7415b809f0dea04042f185ef10321bea0dcc1b90d5d0f9e40c86bc837315b40dc86cc85b3159c1918385145906e62b8869b154a0f9c27e8011093e0b6434880a50ad20594159846708d224242a3855d085606e436c86ff0912053c346835383f6061400782d283730c8c2b48115138a0d4c0dc43e78ae21a6c348859d0c060b645528011014a14fc2b482b312120f9c2a285670b4610243148702881304544ad828904b6178c1f084090a2a1b3a1f3c56900222a9416c816506461a4429f83e70e06206437f849b085626ac36e84670ab2175c4e2835304690f9e2b48011056615ac08a874b10a60a2c14483e70d9d1d2e0088165064615a424d842b13561b7423385590b32166c2eb8ab9046a0d4c42042b382ca0c8c1c28983058e12841ab846b01f20fd4219800705660bba16cc6910ade2a94008853f0ad222fc0b280790cb21c1437a88190df2127c27e89cf08d2119c16485470ab6282419f82d906851c162b48737059226aa348c6910d5d1b7624d842b101e24ea348c56d154a15ac36e87050e2615942f5874b134a1ecc38484df0d211d2e2b68a728d23053c3484705954a15c438286a30d5629643d8470580222a943808323093e13f42b48165139e119c23485470aaa1d2c382811500f22144144833f04b60d442f4474b8bd62a8c10387570a751c0624f84fd0ade22fc37d81650b2617ac3d88469139209e416487f90fdd1b762b68aa50ad61d2c42e87130e021c442c9811510ca1b744518623051601e41d889fd122e197a432c56d070a01e43ea865e90bb0c8c2b88aa5002215a443286a30e0a1c0c0b285930aca222c36c848f00f2196c1ec89770dfe053c21d885d0d1925de24d842b140624ee3b2856091170c8c1c282c709420d5c23580f907ea1d0c3e748658ae22a94008856b022a219435586a90b26222c34e848f0c460a2c2e183b100f21a04327891784aa13cc1f38288911715941918385058e128419f80f90e89219608a8aa510ca222c145807905121b442b2837f022a245c1d883d9081619841848654922f2a942c988530ad60f9c3858661029e10ec42e869287cf06d408a837f0ade079448b80ef0c1e18841f349179372102436d85150875214e429870b09121b7a445c01102ca15a41c282c7094211ac07c87cf00f22142432c01102ca2a940528569093610ac4108567101e119c3b2850312ea01e455c885110c9214e24784830db52146198874514e11d2e2b7856d154a00442b488bf0de61bdc37d86f902ca04542c985650e960b2436b89ab091e188c37a828b076201e44ff88510cb11d2e2b281150ade15b437b8011094201e432c83d90e961bd424185c30d16214612a8a808e9710ac15a87dd10262542332cab908950c462b38a1a85af130421d41b9953608d2013c56b0ade1bf41918569107210ac2b3883d0022126c40787650ac220d4546871a802319b4013887f03720b5c188801104e615c454340118372004416b80a512d617d432487d90706243a324c56f0d8d11762cc885285af0b5c188c027002206e433285f50c9216642cd845d0bb209dc13a82ef009a1d4c188887f08491176013887f03720044332874b0c92)))) (q (q (ReplayFast.packedGroup 6 0x15a40f18387071a11840a48495129a210c3768693066601fc1d888670cc11256364839d8b5a1b0a0f1c56308562a942c98159002218fc0a4863309ca25e42268843073a0ce432284f303c60954422862e82b32a942b8856f0ad21dec0ac876f0d6a1a641f788af012a1e241ac855f0aae0c8c19486e70f521acc3ac827b1126033c24a86bf10fe01fc210865100ba037224ac3ef0442140c24a476f8ae21dec0ac876f0d351e361918abc8e9b15842f4899f0a060324177874d075d1dbe2b48aa50c920fbc04a878906b2157c2ab81e10f52096c4a986ce8dcf141c13c85e88d072ae417784e7118117662b3842b090e134c0b388c1057e1dbc003449587de17b43ac8609079e246a0acc8fd0a7e17640ac86b7092a23dc35f44958bb219240ac86b7154a1dec2b88699002e1ac42c9849500fe19440a48682892b15c434c80950ad6125435e8949092e1f2a24ac3770ac6125418486e70b820ec43c986228dcf130427289590a3d05662ec857102b21a8c33c868f0d5519e61bb816f154a15c42c9807f0c9e19e44ef41598bb219243bd86c902b21a2634786d0802f025416387eb1306126441088c701f20ca40b4816707f2001c026801705dd05663648563154a164c2ce8095086e15c42b6837702b201fc0a4894d10861984349867984aa28c42794461956617ac230415983c612444aa81070216045c05a800f02b2254a315c127016917663bd8aa50ae215bc2b485d90d6a1a641a086b28bb31dec55285710a7e15a4315878d0d3e1b9c04a85d90dde19e42a487eb06b61b541fc849506fa1e5437684fd092e05242d186890982239429b87a1860e0b4233cc5710d3e025421586790daa1e5454584970dd9176604a86e70b26158c33c86d50f2a1764376479586fa078c1458793820e02d400788248cf31fac41081670cf11e363bd85710ad22a941a0856706461e344e286aa8f1b15c42b48aa506821a8c2b385930faa193c2e986a90bb313f42f5806989ae01a22e9c1e310890d0619187830ace10ac04a835b0eca15842cc85d30bb20d023c1c5670f1918ae552856f0ada1b943c188790c561cdc37d47838ad215bc55286f30ace14440f187830df6180c39b86d7138a254c2ab893d135d1e0e24881e30ade1bcc2b38aa50b261e0c422865902920f64345825515691e0e2b782b50992211432c477b802218da3abc007003206023a5c2390eaa05a43c9473f89ae158c421472d847602da34bc1490d2d0e8e11d8165045508ce0b282328563126416382b105c5009e2cd80268683159c1a0833f07462ae238cc2ab0bc60184389c3f900991c4615f88c08e13127c4e347018b360fd42ef40698856125c4ae88f90a6614d43db8069063d118e231831f07ae292a231c047003e049c231835502f1118e0fc818508c6295a37fc5630f791bde24d838d058e0094410887d05c6057c0478a7a8dd70e1c3ea46a7816e02f4049801f00991a46093804c8d1f14fc47b46438ab2155c11785d906b5175e3fc872c8a2b05941ba804d0aba141c38244c987b20cf2230c59309fa125c26b8aa308b714cc1f3c0690a690dd644988a886cb240c55c43538c7a15e4321431186ea27e2159c2b306ca0dd436b42b38dca0dac36a4021804201320c4c73f0cf904f635286ab14ee1aa204dc49b104d01be00c80b8804f0fd42f140118ad2004409e80270ada15c404d85f500de06e435383ef04e608dc2f185e50ab216641f3406f804e04f404d85f50ae20044052856903120fbc03787a10ae215a40088027013604f42fa80a503120fbc03783110bad06262fa856906a622fa04dc56f004e04f4008856b014a14fc2b4883d10721bf40b2845b08be1c3c03e86f107060c8c159871b10321c6424f89cf140e1d4c04d899d07d20bba04dc189093e08dc0b2890501361e440c1445f846e05940c4849b1436281c4f3854b11b9116e41e8237107205942b786fd0506100429f85fd0f062a0c38c871b103a206438743e793a223742848753040623fa1a9c16504e608dc037822b045a0fcc5064311870604c41e688fa80df0594139823711b2178a013c0270ada1a44013856d0ae21a9c09e883903720fbc008856907060c8c3ae835b0596026c03785f109520c543fc841f077a229a037c027027a06e42b689ef0e2601bc3848a770e2101be013856d027a20e40dc83ef0ad21a441c183230ace1d7451682ca804f009c03785710f4108862c985ed0bbd01be013883d014a090409e80110a7e15a42b888bf07de27bc1c186ab0eba0b1c03783110d4a206435480a789fa0f9a037c571117e0fbc2b483830eba2444191853f02be118c22f846100de1a9440c8ac30d5101be1918567101e001c037856112ea26542cc82ee804f1bac0138221154200440b2813d0ad21bfc1f7870106a613f44b68a7909922a742478a4f05a60b44053851505150d4e2b48011027a1bfc3b683e712da116c1a944c986f625ea22dc53f103229e21f3c49f0ded0d4e0528a548443009c375813d002214fc1a9856704421afc35c83e7103213f435e422186a6159c2a485450a8e009c375801102ca04f42b4874b07de0e0c3c4875d01361d5c27e877b08b629dc110445b89fa04f400880790cba293c22d84c90d1d1dee09e80110e1a01e4331845b029e1a523abc5690022009c0b286eb06a6151c2b3874b027a) (ReplayFast.packedGroup 6 0x1d32034c3ef0bda088431686090a060ada013c017154a15a41a08165004e0fbc3bd809504760e2c4e940278682005c552856f002215a431e80690df2009c13985f50746206c048851480d3059427e849f0be21c1439a855d06e9009e2b780110c7a0d040b28569057a0b244d586f5004e29dc37d40278ade15a41a08165002218f4013825b002e0af416489ab0dea14fc03486e500fe053c32c868b02560f4c3b84069954a005c2f685930ade15a41a08165002218f415e82c90dae123c24383910aca0f2c39d833f0ab60c9438282ef09da1b7200bc035154a15c4008856900d222fc31a866901f2078c11e80170d5217cc27e8205093e291c29d831f02e7018c0c540178ae201a40b986a5002e081e53b86aa83c715c403481e302e61a920f1c57100d2005c3518569154a22fc0088635006a19a407c869d0d5614fc1888819029e1a7c3548681070e0c8c27e849f03f6271443085a30a8e151443a864f098221b423384630a6d05ce2b88069002e1a8c01a86690d5610ac24d85711516159c230406980d2005c55280110a7e15a41a0816502e609cc11b822b045a025422f85590c8e190432688190c8905ce1a0816500d2005c2b48173012a08ec1d1879b0462152c2af820f0fd611742ec86b70d7e1ac418886b282e70d040b28069002e2a94008853f0ad2191c0b986411032191427e849f139e11b4234897f08ce15542ae814f03c6224c3198279040e168c0cd84c10ba206a20f1c5e906aa08d20b9c0170022191c31f867903c61a3c31d401385a6013c00940698ade00d43398165002e1bec008863d154a14fc2b482bd059226ac39786f4804f00442b781730c79005e2b880170ad22a9445f80110c6a00d43348593004e1a642f789d9047a1d5403482770f8a1e4400f82ad04a21a045228571006a19a40088635047a126c0c5406990361c4c2f14027802e15c42b48aa5117e00d433483f90d52004431a80f90d3a1a8c01382f104b601a435243f98b2613f424f85eb13921fe45238701147e14d2178c48907f101a62c9842b09361bfc340871d0d5213f42f58068804f15c42b48aa5117e004431a80350cd203e434e837d0f62009c354871f0b5903e61c682c7004a128442a80f905ca0bc417783f51009009e3d886a9004e1a74158c37d0619009e24d838d058e009437b82b101f2009c1774017954a164c01a856f0ad21dec00b85ef04e6193411c849513b209443aa82ab046608340308673012a02ca00bc77b154a15a43248095002e09ec1a0823b02ca1e6c118855d0a96157c10787eb0136117431585d90d661adc00386b106ee00642eb85ad0d7917660b2823b04b61762315c471152e214a2ecc28703a61d5a22ec095070e26cc003409b8a9615740b2809b0ec90d0601a866c802f1dec3248095006a2a941d187b10cd619ec33a80170cee120c1a0866f07f30df42d64341812a26f41d18035154a15a43dd838d0fd61dd44c188c70abe19c400383e107f208d41bb801b02d2013431587730c95005e01a8aa50f6202541d1867b0ad20d043388377002e19bc186c48f0b59005e1c68016857b009425087b482e715bc01a867302ca08ec5528569074608b4419808d012215742a580070a2a026c47881598dea053c3454035857a00d40ac8aa502e615c400888bf0c6a1aac1c5813710fe23ea15ec159154a05cc2fa856f002215a413989ed057a08e418680950fb20e2c321430d82b22a9413980110ade05cc2fa856913da0af411c8137054e1174177830d0dca01fc0a48a0a861b04dc2fa8273072221344ec85e307e61efa15ec5f508ba09cc31e82ef07de1f642f285070ea6212c4b542b7877e0bba0b9c0350ae21b9c0b986a30d561a3c34f830d117e0e1c3c641738dce00d40ac8aa50a7e15a41398239056e025451c89bd04561d2c2ae854b0ab2157c10881530e3219343f58ab302e61bbc37682bd10321ba20b9c53f00fe02cc0a4800f02e6074c151898511ee1a541278662857b14fc37780070166168c00587c0856f2a940ac82730dce08e401a856f0ad21bec15b85590b32166c51c8993045a0bbc046882d0266059c00385d90dca0af43ef45d98ade21fc03f89f10cb10ade2b780350df61bcc29f82b711ee1b9215bc56f006a1bec29f8159154a0adc40c86f508561bcc13986e70ad21cdc16489870d1616941d883b70bb2196450586830252275406f80c30c151c6604a8387016d0d061c383408dcf00d40b780110c8e1b9c4688679802218fc29f867913862a92373c011154a05642b88635006a191c31f853f0c9a191440c864103c619e647b863a83c710ac00885710c6a15bc31e853f0ad20c8c2b385610422083c00382bf0ff60d0a034c56300d100d62b881e3006a19e41868aa50b2605642f7816f0ae2277c344c2510f0919e655281590bde164c4ec856904e6025411c87550e3202ca01ac159002200d41288964892b08e436c403583c62a940ac85ef0b2627642b880110ad218d4139845d0bc6009c1fc82ef14a2159402689e50c5e22e41ed803501c9078e55281590bde164c2b78011117e18f411c88db04a22afa0acc01102b219240f1838b0c6d078e0f186ae88c31a3c34f41e38d9205640f1877b0c920e1c34486c483c723f432481590ae200440f186350d460e1c33c869e83c7158c21b8aa50b261674324815906c6)) (q (ReplayFast.packedGroup 6 0x11d422945ad802e15a41338289080616443fe456986ee0cca29fc3e306d6277229bc9a90b9914a630a86d0892b0954493431181260d6215ec15508fe116200bc0170d3502fe00682c280a7014c08c4017802e1b4a00dc10b1295005e36480bf0476005c24a801b0a520af200dc0bf00360c4435a401b802e006a24ac017017e125429b852982ca161c11d80950f361e9403780068a2b1ba403f865c85c70ad425382e2892b02fc00b801b0a6d11b603f86e8803708ec00d44618dea0c461f1836d06910ade32f866113821952110c6ad017502fe36480bf0d5d04f60c681468073159412a83d903c2243c01c40f98e8e194a05fc66d056e194c05f8311017e005c07c872507f102fe00b80bf027a0884362445f86fa1b0a110c589012a0c8c110835a817f005c3ea86c506ee02fa00dc589012a21a40fc80b900360b2a16fc2b509460b7a225c83f0cb1006e00d876483f3162404a80b9016e017c1a241e18aca0f6412a890f0b8103e60a485650faa0f6407c890f04aa07820f5c567145902c6183840a8077158c2254035829219f200bc0170da5009e0f581f90099005e36480350076005c05883e107c61ad42c48095070e0e3435982cb06c2157c01388868163005c1b180b1010202541a786b48163005c1b1845f070e02c4359445f86921ad2058c035047616243d280b104b608ac11781610422001c44383a580320bc4059811b0099005e00b8095043e0f8c3634017802e0e941c68393126e1b921d2c017043e117c1f183a50d8d117e10f83e307c200ec16580350d8e16241b0855f004d0e961c382b70cad0bc600f812701650aee08d8690802f0d8c22f801684f307040c042318f8608aa00bc03b06620e5c04a8589059609e401a823b06620e5c04a8589045e08c40ae825b00760b2c00b848684ff200405942798abe0d84110c3e1043f16444a24027812a162411d8231004e005c0ae846c8397071451940358d921b4c01a836307f100d61c386c50da604f435786c9006a1b4a09fc3e3069d00d601a8095027d00d636480350da5050e03f86e4806b00d409fc363068100e613c85bc806b00ec2c48387071a0b2c01a80390a9615642af820f06c20aec2308255027e08ac0b6804b07fa0f1c0f0413f87c2096c058c5910b9900e61c384610b1200d4118803b045e072c519825b06c60e1c01c867104420aec103828709ca074c0d340398b1200d4118803b045e072c0b6814314660e3416582bb04fe0bc408183610a92155c28a403580760e3416583870b1202c401a855f0422083c1b082bb08c21f9412a803901b500d6336838708c20e94058803b071a0b2c2c482f10576125409f85470a920d841f087e501be00d42da8193097e13b413185ce827f162424a821f046a04fc0a18514892b155c2ca84948a2b1584194891f0b8216ec0d3872b0c0214a425f421f8b12087c28a827f020603ec1b080350ab6238228ac1c7038227840d3855b096612561b087e500690e961c383a508c30adc1af8656874b00ec1c682cb002e02c42c482f1074a0aec01cc039000d0aee1b180bf05750e9623083a5046a012c0b642f186c6088412a82f088c30e9407d80da81a70e1c053c07f0d6500ee05386b70d8200ec11d80d3057b1ad42c8851481a708ec0b280950f360e8c0f18007003202cc3cb8180814f14fc38380a70cb616441318a6f01a6092a053c53f0e0e00ec05280d1057a125416480a70e0609b62c8826314de09b4230453f80761b4c24a8537926e1b1a28ac3e302ca161c3e985c904b613b4116855d0e09125611d8165012a1e6c1d181e304b6121e144810708db02cc231c019000d00ee357803b0d911186073828700a2046201dc03b0da60d8c22fc38d07f328443634341942a1b1a01dc03b06be1b4c3628387056e24dc32c42b784c61d1a0f0c2b70b7900ee0f0803b0da61b141c38311862221ec131887114dd0c4649b86fa8077078401d825505770c4415d867e86231a5c178c6c5070e052407cc9370d1500ee0f080f90cfe00ec37840f983c203e415dc671070e24dc33940f983c21b1401dc3d900760aec2c385590b2e009c07c882d01bd00ee05882bb07b203942ca85970076213c55c82fd05850aee1ec85650ef2170430084df09ae22da15bc5c104f3137c300422184aa02fc34b867e83c31b4c1b180bf8b22098c0f04069817e01a2103c8fd0cd9078e2c389e883c317341448403066500ee2cb859505de0f6c01d80e4827b239c36840f98b0e009c118822f016605a413f804701f62982053c23b02ca161c24f846b0aba08c450780ad0bad009e055802680d31644131824a806b1cac06f4027824e0d1200bc32b013201dc3f2896080231a342b880110ad22a9401a8017004e22fc31a866907de0e2c07c80a70d5201a411e85f5026e23ec21382f30642012435340a787160fbc27e849f0be2078405387350bca155c0e5880d009901a62b880270ad22a9445f80110c6a005c1f7851100d2078c34f813d0bda0884283807f0eb2193c1e9860883c7009c2b880690d4a22fc0088635002e0e2c19182070aca1dda034c571004e15a455288bf002218d401a866901f21a74247801707160fbc29f842b093622043ac80690d56078c34f83790b4a0ec43d0842083c710ac24d8881117e15a41c588af07de0c8c2b389110126112c13e82bb0e62) (q (ReplayFast.packedGroup 6 0x159c15a8991066a0d0a425c42b0ac1212604880b684df09bc09087f086bb0b1c1ae484789fa177a422c49f08d11ebe1c287ae908714a417748418b2a10c427c84be907f13443fa483d893e17e410284cd09f214d241cc2a30b660aaa41bc4330b0e083c2b047358e6a0b2c3ba48338a22253c2c9857f106504261308109051120ce27e849f08b520a621689a288b717842ef853508b6040c0e0889304f909be41182a504de1d52413c89f0555209611c88fe904708e415382ad0412227a410c56309a21eca40ec56314450a5e11e82970f222046048822a901b08ec2e746cd8476059436647e1810a1f82404c2030bcd201e19185850ac120161c2835683b7076c28c480188fa26fa3fdc49f0b0e059423547a18a0209d42f2445188a21e8239bc4511259072622881c88d9b1cdc366467b8cf61b323f7c45112691bde22886f68dcf1b9c36646a78d4e1b322e6c5cd0d991fae40486cc8b9f173c36647e9943e1b322bdc57b0d9900ee01d86cc8073114401c473f8e7e1b32324c6490d99078e0f186cc846708cc36641b988a206e23b6c76d0d99026e04d86cc86a711441a947098e121b3231fc63f0d990e8e1d186cc8c9b193436647058e0a1b320e5c45103951f9650d86cc8fc726ac36647df93d61b320e1c45103851f6647c86cc888b111436647d5937a1b323e9c8430d991f2e4e486cc8f8f264c36647c392861b323e0c9790d991efe43a86cc8f7b20a436647bb90221b323dbc8210d991ebe3d786cc82d305a4366416382c61b320afc15f0d99059e0b386cc858f0b1c36644ff89fe1b32283c5070d99140e28186cc89f313e4366443388661b320b2c1650d9915fe2bf86cc8b0b1614366449f893e1b3224dc49b0d99128625086cc895b114425645878b0e1b3224cc4990d99127624e86cc82db11440b6450988a21422237c46f0d9911a623486cc88cf119c366446b88d61b32232c4650d991c86228872089fb13f4366450d88a21432218c4310d9910ae21586cc859b1144166450f88a2143a255c45109550b2e22882ca892f125c36644af88a212ba1bdc37b0e151ed610284a50a791ec615482a703ee090a17bc2f706411ea628c851f01d206f402947a1839e143a356c2390546074c305809101661ab41154339867202f23cac2511455130e12a876087670ecc45843b789860edc2d340ab8eaa02ac3ce479384a213ca316c93f0ace18b42798ab913b51e3601288bc8f130e34448468387261a0a3bec01903151dee0ae81828ef30c8c1c3833e8eef0e4c4c847618aca1d823b8c5eb0f651dbe25187dc8eb316443be45a1898216823abc54f14811d4e15682a704e21e423a7c3310e9b01f4075474b927e0afc3a3c81305dd1cee246897289b7136c12c4737804a12840c34735804a0e1c11d809501711cc61d588488cb3004432c435d8656023c1ae44b78b3212dc2f045058b321412397c0f905dd1ca62ab85970b2a1c9648082ee8e3f17840e384be8e330d44164471389461f2a385c08513750c6618c853a827b085c124815302791c1e50088c08e07071c0cb41ab929206aa33dc57f152d13ae17482ed09d5189e042834c83b3275c05c41b183b219ea0cfc097000d039e2c785a30492039c14381b1033e07a22b7c56f08fa115a27ac62709e9102626984088e03084447446ff810218aa37bc6c3144e1b32379c59315551a4e48f8923099a1a4a373c4cd12191b764a8895f099a1c2a310c0f504f90f9631083e48183030437a46c18b1e15c42a046b78f2e14e2353c7b709c61112351c5eb09290916122822e897320dc2e041c98972072428442fd8ade0d22006c2fd00191a5e0a786e881d703ac3624695829e1a120dbc4a90a7503ae03f856b04c606dc20082870b2203ac2e541b78ad617141418017036e18ea348c2af05dd19ee0ef867a8b9b15dc2e645378b2214dc3f0468f8aa20cfa265c42d09951a3605f82c305f606a2341c4a713211a0615f833c8cf3137451f4675817e037232fc47d08ea1b6a32dc6fb012a191a136c26d014a23d232cc5910a8109b62b5826c8cab162c2a0460984c60a1a2bdc49b0c1109b603f81b7080209b215ec57b05790dd62c183748c9b128432646338b2618ca316c5630c59193e2b2833e88ab15cc22a445d86461172119c587046519361c688548437004410d40978422025a01dc42b0075171e2bc85c68c9715e45094649870a22ea19ac5670669190e2a48a928c7f125c3a741ab8aca06aa319c5650f8d18b61e38a4c8c57004410c40998b12026208cc401023105662b181588c2b10dc4a64485859e121205fc2fd017d07160e28a5e8c1310ac37f45298ac614a22ecc3b11165175e2c488228183130423b4097812e030403b45d18a9e12fa2e3c367069111661a4847d0b8e11622e7c587108d173648989470b9506de2e28283066206da006c00d05810266195809906b516b605885388a530f6c27185c0881310b422342b789d217020dbc01712d504661bf88c30c75005e00b86d281d70a2402881b701d6046200bc0170d910566216840881f3159419289b08077126c01d40178d5e005c2944039856e196200bc0f90b9e173400b85ad06da1ca452d8653099200e415a815881f316b42e687d501f2005a2e7c5cd002e16b41a087d501f3099c07c45cd8b5a0d8c1c383408b5b1b142d686ae8b93) (ReplayFast.packedGroup 6 0xfc19883970bea171c2fd80ad0dbe1b8c063c479137d02b611d883b0466245c36987e710f60ee405686f9098e282a056c2330ada08ec400834d0cc202043ce822f0f320e942a88097000d00fe111823b052620ec14d8233015602940bd803f011a024405681810316054c0b0815d122a12ac02688250bf214c42f38007005e00c422080c703361b6c37187ad0d0d066e32583490e1d031e22586fc807f05ec111823b052620ec14d8233033e00fc1cb85c70bf6116201fc391052608ec1158153044608bc2a885430fb61e643ce829b046602ac1b180b30e72003c00c8007007e17e439082d30dbe1b6c23986e2807f08ec04b8259007e0d0c161868d05d6066a01fc23b012e0134063803f05d606a20cfc293044608ec11785510a861e643ce817b10760a6c11985b108b2171c29583970316006400f804d12020b0c1a18007018f08ec04b8077018e0f7a0bdc2930536088c119823b02f6060c3bd818b0efa058400f80ad009a22a42a88a250b62067c26d845882f708ec14980ab045208ac0bd80b2845310f4252822304760a4c41d829b015608cc0468091015a06043d1815302c208a423183910ace11ec19c844d0e4a20e42aa842d080214242f44725873e0fea23dc90b000d110632d856f0dc110f6252822304760a4c41d829b046616c4220843d08b20244056818102a6058411487ef08c60e44200847b0aae16642cd872488f715842f4832507f5118e36a86ed08f61b9222cc83b06c61f6c115840102a60e4437886ef0daa1bb4372858d08b223ca111c23b08c61f1c0c080a9044602ca48bc7170e36200437049158b8e0e5425547c788c608ec3c88121012202ca231c211041e118a119c23b02ca08cc0c08019003e1d943e3491184760604054801f104d24361e585650ef10cd625383349217159c15f8706921304d4091804c89730c9c003424d85de0f6c25c40eb80fa0cc4075824c9207067412b45778aca15da47fc543039f177c2f18893039e188247dc135062e109a47cc1b303d123de219815f10b923d62128423062a0e62478c3ff084923ae1c783150851216e174830f10b61092474c5650b791d6e1c883cb0eb5223e1ca888e8b4307c43aa434f8762168210ac215069d239e2fc88c68f4f0db41a3857107f1171e2fe81370555144e00b860089eb129c3d340ed8b8e0d34325845308ee013c16880ed0376144c27a42f189520c541734097811a0bc404b804c910f15941e585b8825f04bc02645d187d6211a282c7f1051e221a0dfc1c1037e174428248a188460bcc21343e3879e16e21a4c36f07c60d22163c585058e228246ec36d0dc9236e472853891b3049409c804c918f19544b142e5862a0b92461c31b084d22fe18d853881cf04c41e0842480a329ac144805101cd21a62548868917b1fe429d4881877e1ede1e782ee86b30e5404a87b7058e0d640b4888091770eac1fe46658ace132c33248b7864a0ef439148b3856a2a243fb88b0908f15fc4234843927e210a432c2b510ca1d1a402c585064620120d3c19309aa069a442c8850b7522c61e488af877a0bba453c30f0851228e247866e906b01fc34f4655906a15ac32a489180962452049c0930165208e3a686c48e2b165438a426f84de208a1d4c3a707510eb61d680ce83ab13c40ea851c91170c5c09c8426910f0fcc2f24881871a0fc40268021062e0b9243ec137016d0cee1cf83a7067521e618783c9083d21d618d87c48fbb126421587dc900b0b1c40248718846019c20f486d8b020fbc4c04869862a14f2427c3ef0bbd1c2e3648577879616f22b9c395026e10a222cc57308b114de2bb8536869315cc1a4437186e21c2a404c28314c517362bc85cc815308f4054426f847209ba316c3d90c5915d6094892e827f15d409f47f3847a213a1aec38d06b91e8609988088eb315dc3ac4753846e1d4a364c38f0fe517fe2f987a0802f17e400b4401880217fa1cbc401072d0f7e20083de87bb10041ee439b88020e6a300c4010c01180e2008602863f100418f431d88020c721fec40107f90fee20083fa884f109c364442188421b22212c4250d91108e21186c8883f107c364442988521b2209ac1350d9104e609c86c8823f047c364412382461b22092c1250d910fa61f486c887830f0436443bf877e1b221dec3bd0d91106e20d86c8826f04dc3644415882a1b221c1c3830d91107620e86c887170e2c364438987121b221cac3950d91104e20986c888331064364431b86361b2220bc4170d910c5e18b86c8862b0c54364441188221b22207c40f0d910fc61f886c887e70fcc36443ed87da1b221f5c3eb0d910fbe1f786c8861f0c3c36443c987921b221e8c3d10d910f3e1e786c88be317c436443cd879a1b22095c12b0d9104be09786c887a70f4c364440d881a1b222fec5fd0d910e461c886c887970f2c36445f78bee1b222f6c5ed0d9117d62fa86c8826304c436445fb8bf61b221c7c38f0d91005e2f585f7002d219626887dc90c3158c27187c290bb1614163846a8b9b0dbc1a44249829a19f200bc0170d5d085e03c8652802f1b4c36489670022005c31b413d84d604f20e8c26b0b9902a63aa816101521e720c6c2170492054c0c681d0905f12a44f941a9905e06a242ac4a30f4d214e276846e9057129c415484f8266223223dc47b140921364fb804c866b))))) (q (q (q (ReplayFast.packedGroup 6 0x47e3e5857f09fa14d43f8845a81fb19541e9886681c7047c09740bf87ce0c7a05cc0b7145e02e2036c25700b31a1400486c500b2094c358825307b20524335814f066a1ae202cc0090d861b143428059074a100436483d904ca210a02cc6af00b21b14342806d0aca0f6442c80110c66053c230870e80db0ad417d40598d8a1a140368059017e0abc1ec838f067902fe28985930a52100202cc56507b20164249403989de00e2036c2af0aca0bac17483d90686155c193824d0ec2047418180cf01c501662df85571201002600486c480af052433840418b2a2072014c56507b206a409583910eb61cc433a84c88013002412986ae80131abc31983f10aca0f6416784210bf200243b085570a9a19542cb890f06860d8c05f80e501c615d408e88b9025a0a7c15080fd105a0e6c1d6836100020b2c01480570082233a02bc1630301010618482d080130b3c210863307b216a414b8009127e1d2c02c82fb15720c94062800700ae1bac2ba80410092066409e806d0e721a140a489df0ce61e9c33f413d8aca0aec10782d3044e23b202bc56507b20b3c210829700121d2c02c893f05f62ae4062800701f20d8c0618325087e110c2d485f90d0a0e6c1ef80e50082012402d8057027a05062c482d2827b004431982810546090c0c2814102be289c0d586a90b2204f21efc3d9059e108414b82fb0e96110c096829f054200a40c5844e85f70f6449f8746852f15941ec82fb0606240419e857507bd002616784210bf213ac2b283d9052e0d0c19e8323064e0e6c2ba812901be00240208047019d002609480df09d6002441680b3047a199a14bc2cf07b202fc16180e501c6000414b42d1890a0b42210c56507b216fc39487c883a316440e843f187e21aba200c14f0d710fc62fd829b0aae16542cb82ef07b216fc2b2890087bf0c8c1cd43a58aca0e92125c26b0b22092c4a08758876f0e5409b80bc821f043c31143b3864e0c8c05143a58bf61c2a1d1c48308750e361918383067d0dd62f8886c84cb0e3c45b421984ca08621a4c6ff016503f607e88ba868b17b454743398ed62412195c54b134d0b9600b88c683cf14640f385168157129c01280ab11c6061a042c08504350b7632a89cc844b195411242d58eaa00843c4417782ca12840bb41e780aa079a169c20f0d750aee1ec82530aea275402d874b00810a6e2fd8576852f047406742798b1e159c2d184c104f109fe2f985ff11b2109213cc7ab07621c1a119c5630bda0f4c3d94231870626da0abc45308ae06ec0ab422f894223da114c42f09e908962b1884a84470f0c3ff41f9872221f20d4c12b07220f34211419f8bfa2364155419b84a21e1a0c7c2ab054a04c412c4183886a12f42b0417b87da10920bbc23704e2227c3c88872812f12a404b415d87d60efc21241438cf613f424e80d3859211ba04bc025072a0b9200cc23b0d8e02542c487a501a6050c12d815d071a006416581650f36121a00cc6c70032050c108823b0f36058404b40198d8e162411d80950f4a001c00c814304b609fc069415d82ba050c083825b0512034a0aec6c7012a1cb2037c1430d8e162404a823b071601bc3b285d702c205940ae8345009a02ac08182cb11a9057600f8135017501be363838b012a08ec03741438d8e162404a823b1076157c0a1838b06b602dc1f881350461050e0a186c7012a0e8c23a856d047620c4115414382ba1b0c1be814282bb1b1c04a83a30e6a08ec11581611076152c2ae80250f120aec3b2882b0a29050e06986c7012a0e8c39a823b0456058441d855d0b121c043d286c30596154c1f08143000e0e9405686568287050c1d2800682871dcc003865d11be006433189a301661b3c08389b881a71b1c11d8589012a1e94069800704221e6c38081f902c205941c682cb012d034e04a823b0032034c024804b02c209e411840d3801e08ec04a83a50ca2003c04a823b0032034c05c409784760254195809700ee258407d83ab019502b603f86c4815309c440840398b22262a017c3ff0841003e0178039047602cc054802f001e08ec00f8177104d02ae0128395017500e60548161001e00e2054c00f005e1d4c11d89110f220a3c40840398122089440d804c805f1684054400f805e003c0b0875504761fcc40180b6801f00bc11182330476029414b81830bae02a40c0800f004a006400f8375113e22a4115854f011a024402680390da602ac0038147031e1a2c3d686f5094a207c37c40ab8466088c11d85d7052e060c0c080250032007c1ba889f1152153c115808d01520a8c2a18091009a0294017800f00721b4c2a8816f0156001c0a3818f0d0e1eb440f8780815716342ce823306de0d242d285fd076202b4400833f0dd900e614180390dfa1b8c38d836f0bf60b544a440398a8602042a882a30156196c12985f9107200e419f8142815702ac37085fb027f0db409f40ab81560d242fe891681570d242fd402f815608ec0178791052e0244477402f805e02ac11d82a3113e007c44a403f840a20ba017c2330156088c11d829b007e00941c983950f1a0b7441784a7030211c40a9815d02f60dd43ed85ef0bce02340cd802f000d066e0cd86ed0dd2195c1db86ee833701fc3318661076619720bdc40104a605ec2d586f082f71154376807f0cc100fe111823b052620ec14d823306c6) (ReplayFast.packedGroup 6 0x10342fb84fb099a0c0c29c83f30b2606fc0268061102e1fe43f880030b0608fc05e81430006160c26685930aea016c2bf837507a6194c08f852900f61b941b886d48287000c2c183f30bee13ec26683030a721fc43fc8593037e15d4405804d00c2016c206823f07a6194c40b84a3090d000e25d83f30bee13ec26683030a721fe43f88593037e15342ba837505da17840a181cb0006145413e8005041e060a0a1c143038a059c0cb40038ac6016c20685f709f61334181853907e6164c0df804d00c21fe4405854d0aea0dd416684ad05c20b140018196890f02f406ec11f14aa01ec0a6867080b717dc27d84cd060614e41f98593037e013402d88170fe2153452187710a8e150c25f85e10a2a240c002873101b90c0e1f984cd0b2617dc207831b0ee201342a385430e3d06862c985f7099a14e42ef88850a9e150c28284bf0f6606841e98902818317dc2c9848706061b5c2e780c0860717dc2c9848706620c542e484cd101614e425184a90ce60c0c1f984e90a990c0e2c984870bca1e5c18184268b9317dc2c984871102172418182ae8b930c542fb8593090e0fac17785c906070e5418145cf87d60fcc2fb8593090e173c44082ef12c6137418785d08b9f17dc2c9848707e613342e789630ee2151c2a184bf0bc2071c026831b0ba314e43fc8420818317dc2c98487108e177c2a180c10b9f0f4c1af40c18b26258c06087708b9317dc26e83cf0a72229c4358257102d16c604680b88b5b0ad413284588b57174436945a98f4e19ca095c12b0ca516960fb824d0559093e12786528b47195421f4223877e088a2d0c2b90c9908be2c2822e8b1b094c10b4527879a194a1d9c2550a4d0dae1b58a2681fb03f4329402b8056011c1d941bb8262194a0d9c1bb0a3206cc0da879e8af704e4461447b828a14520d3c5fb110d05d60d3817508f515d62f6888689ef220c3d443ad86461eba1aec1f7075908be117835d000d011602284f68ae707ec434420b89820fac10544d98bfa0e9222bc4ab05dd0e66214842507d20e621f8c56507e10b7e16587be84330e3c18a856709460ad416f826504321fdc17782cd09b21f0a10cc5671165021e0438218886b10d422b455f80321a8221ac66d02aa1a6a1efc5c5143a0f7c1774193886a064c25f44cb894a132a294c6250d3d06762ca852882b7056c342406d833a01b202cc19d00b1063e0ce818e80130674004419b83361a1207ec0fd0d0906ae0d586848aa7247c342454d91b61a1215bc2b70d09069e0d386848a63067444844c389861a12013c0270d0914ae49c86848a531e5434245278c5a1a12292c7090d09146e3d886848a2f1ab43424515833a1c0a23dc47b0d09102620486848a271a8c3424495892a1a12279c57b0d0907860f086848893112434244ef8c7e1a12275ca370d091236246868486030c0434244e9833a24ca273c60b0d091396494868489c321bc34244df91ca1a1226dc7b90d0900ce0198684806300c4342419183221a120d0c1a10d0907be0f7868483db07b43424043833a010a0c9c1930d09068e0d1868489ab135434244d389a61a1212ac2550d0907de0fb8684841b06741064197833a065a01ec03d0d0900de01b8684899f139c34244c989d21a120d6c1ad0d0913160ce874084b3067412c44bd899e1a12255c4e10d09128626f86848927139434241fb83f61a120fec1fd0d09093e1278684890f1604427437986f20cca242c38b0845060e197818288f710d4470447390121a1217dc42708460bcc190419585f61a120adc6550d11051e21a815b032a051a0ddc1bb037a1e7a0d2c1a50d0911c60aa847f0ae2115a231c0790c6d118612e87d688b7242445344598e761a12229c6fb0dc22a24377435380fe1bba182c9130b96054c42942db8f261a1212fca670036097c0eb860c851f227c152422387d2108a0bbc3170731026e0bb809a8417077c2e1871d020e096c21285e5060e146a0e0c5650445047e2fb85c50b26070410583cb110218ec26683751016047c31e8353062a103c31c898106ce153c2a1844708fa03b4320420b8b2617dc4b18641089617dc2c989630c82221c31d814f0d0a1a8c44441c18b2617dc22c89630382133427d87b30a8e150c25f89810bc2071c1f988d1009a1fe445f41c188b214440e0854308a61dc20e0c5f70b2611640e085df0a0214842928887084a18ec0718888838317dc2c9845912c60f841f783eb07e618f417784dd07be16fc0e084fd0a4e234443485cd0c71070618785e10a72236c147879703821fe4214820b07320b6c02d830488b30f4c31783cb08ab01fc31d443d8516074c21e44538c8a135c320844b89be1a52028c25d00a1110627683e684030804342443f89e61a1221ec3b10b6616b2058c1d3016214f2210c6f5029a19ca1f8c3cb0b810f9e2b685c885470c5415143df8aca0f543b843ad894e1e321d2c3150ae50c7e17f82ee860729f431e42fb8caa1e120b9c173063d0b4626385188137026c2e742bb86de15c4462856e855f0c542f8841e85472424213429f91961a1214bc1650fc907fe0ff868484af07042f04251898213142dd824d84a21a12113c2510d2906ae2b285bd0f2a1d120d4c2370db21b4a0ccc7cd110d06161c1875c80df19b434d806f0c6d055e00c87750ce504f630c8156825f055c00986070c35)) (q (ReplayFast.packedGroup 6 0x16c024800307320c6c297805905520eac06180c5113e23d4140809d04860b7c1b0405b8052165c2fb83bf006e13944638137074a016c1c582c900be094c2df85bd04de1a6c03484c10a8e150c11e80df0756030c07387f10a5a148c154846504b601ec3a8867680f7052c23b866e80bf017c3294069806e00a41df85f70b7e0ab43f8852f02f5017e01483bf006e13940a78029077e17dc02488c708d9016e2fb8029077e231c01b84e5026e0e94111842307da10a418d804d07c20b240a786db0dea05242e6867709fe058c422405984a6037a024c029009217dc0148597006e18dc3e4821680930e4407c403780061b4c024882300921acc0608037009317dc01483bf118e0ba40cc84a10802000c36980290b2e0c941df856b043e0f8403483ae806f17dc01483bf118e03ea014c5f70cf2017c19883cb00f6074c0248107005218dc10b849505160162014c04900f600dc33c85f700be0f2c2df80d7014e00a4484890303dd012600180370cf217dc02f88870b1615541e5819910d60c3c02d80d7009210a4212839107060f8438c83ff0c6e216c08080dd0ff6091206ec6d301e211bc0a980e301b903c6369856b04d1038e3fe869a81bb1ad434c8461043901ee2fb80030da619e402f83cb110e162c0cc830f009215ac29c84ed09fe01ec31b80dd0ece109206ec4ff01c6085a05ec0f3071a028203dc39108b5017e3628037014e000c369874d0bee02f4177830f00be012406e866b093e01ea06ec037014e000c369814d00bd02f600186d3006e17dc05380490d8a1d3402f84f901e2149405e40a78e7e012600186d3006e17dc02488c70796208c2fb88c707a6194c1e580a68093012401b85f701ea0bac26681990bee03ec2b980dc81f7000c07840f580920c5400180370bee0bbc26e81c30952035c06e40f18da6053c02f40dd80061b4c02f86c50e9a02f206bc6c9110d012600186d3006e17dc06e82ef1102137418781c3095a035c36288870b16012424a805901e2143c29c81d30c1103c600186d30bee1374187856b03e614e427682630b9501262fb803700060374177888109ba16fc06b86c50aca221c2ab838d061e070c256890303f614e428780490096159401b80030bee0cfc1c8813b11e1035e01b80030da60cc406b805e81bb000c36985f705d613340cc805f0d8a035e0a780c186be17dc1e98494817b0534335407b829e136a02fc6b90e9a1ba201bc05f006d018603f867080bf017c3298061049a052403f84cd0b2a069c33888290d2d01962668841038a1f7a030c05f0ca601fc2fb84cd0b2a069c0208969099a16540d380610ce2017c1af40618bee017c329820508c604dc45a405f8bee0f4c1298a4280b7152c2ac85b8806f17dc17783cf118e19e450c865309ca0c3c44e85f70006081429e8539093e1144231823d0b8d000e288800300b6128401b83eb029e257a01bc061006e17dc13f887500bd0186001888080b7000c0308003110217dc01b805b00ca164c4b1827f074a0fcc3f8804d0a7214f427e85dd103612b2032c0370bee047c032858d0b7d019603285f7006e016c46c815d00061eda032c00300c3220401b831b0f8a164c2fb877100be150c1f9884c80b707d446b40378b2617dc01b805b0aea01841e7830f10d6229c03d890900c901ee28082570a71018600182ef00b600dc2c985f707d60efc211887111fe1dc202dc44b09ba135c01b80030b2617dc17783eb077e0abc21188710db601840e740378006016c1f589210b2615d401b806592fa047a01bc05b0bee164c2068963006e20cc1f9841309fa22742a640378bee016c20685930aea258c209841507d60fcc1f780030d8a019437a82ef01821404026814d029e00dc33984df0bcd01962fb8593072a016c206896307c201942e686da80cb17dc2c985750d8a016c20685bf029e09541af405b8006164c2fb805b061e0c6c18a84190d86017c03085df0a4614043b8804d0a9203ec03240618bee164c4b188470a861ecc26084770d95017e2c985e30bca150c29187b280b7000c2c985f700b6178c2f285510a02017c0268061083603c44358065875e0bba030c5f70006018202fc5f70006017c030c42502ba1eda02fc59300b617dc2f185e50a02160c2a1841b1212019402f89630f66128429082410316227202dc05b0bee000c030807d0c6e04d4440842480c3000c2fb806107be1b12030c05b009217dc00184dd09420bbc0ae80e30b261b14481857680b7000c2c985f700b61b142bb83cb0aea0e4421284dd01ea04ec06b861f05dd016e00188810b2617dc42386af00fa18dc1c581b9072a1b0c449825b0b8a258c2128107039e1e5c31085db0a7206bc06084a1029e1a942e68087050a077430783e48007164c2fb84fb099a000c2ef85430f66016c20c81a080b713ec2fb80030bca016c2bd87c480b7164c2fb8003108e13ec26685750bca177c36280c1146a160c3108427062a016c3618367060e09f407f847d136a02d202dc4fb0bee164c26685750006177c36280c10b06211c08f837b0a51000e2c984cd09f617dc1f983030a9a016c1e98003097e234c2a3854f0aba12dc2dd84c500b613342c984fb000612fc216857506ea1b9c16685f7060614e41f981bf009a0184206880b0ff212b417082c500020f4c3298817014602d406e400380b6) (q (ReplayFast.packedGroup 6 0x1fc4137804d0632097412d8297000a0e7c13184e50b7a0b242a3846508de127c0a9879f113500162fc86590482082c0e7828104e61fc4137804d000a0bbc0018659041617e40e78241050209cc14b83fb04ba1fc4137804d000220f426680650a720d441aa806300ce0ab405a8242800317e432c82410416073c14082730fe209bc026825d052e000c1268253051a0a440c5849f00020fec00282ef099a019429c835106aa018c05d8079112d001626e83130a7100060c5849f0cb2082c2fc81cf04820a04148828d049a09cc3f8826f009a0c6439f829707c2097412d800305d20e7c1d583a704c60b240518001000a0b0c0b5846f0aba204c159842111360d2c040807681470ba400180a3016e193c1cd8813150a02ca05bc3970842226c30e80b7112d062e32c820b0bf2073c1208281051a09cc3f8826f009a0c6412e82970a6a291c29d84cd0b6e018c17783a704c60b242348345031605aa07cc38501f10dce3658371829a01821b3c37711b90d1621988cc832f0eb41a2880482d305a40cb4361847a04a41564319893a0c620edc3230706078408f81db1209038601980e086bf0ef43c7435981ae1e3a1a6c5270679043e1d8810f05d503e61d68805020203e416a434582020b5219cc2df06610cce18b806a8663037c17741b78ff206da193c4bd0a990c3e27683e70481071e2a285430a8e091425f8281038e013418d86b708510c2e18a88eb0952107c07b813b0ff2217c34840d181a2240a182c0d107b9096606882588087034402140cb81a2032a064c0d10191033606880cc81b7036c32940e181c2194a12ac2550ca50c0e1e9865285fb0f4432942f78782194a08dc11b0ca5047608e8652806700cc32940d981b2194a096c12d0ca5049e0938652825304a432942eb87b2194a129c2530ca500f601e865285c30f5c32942df87b6194a16dc5c50c010b562e283fc858b171428642b78b8a142a157c5c507fd0a8e2f486d2852f177c36942858bc61b4a140c5e10da509fe2f286d284fb0fcc369427b8bea1b4a13bc5030da509d61fb86d284e709dc369426f84ea1b4a134c27b0da5098e1fa86d284bf141c369425d84e61b4a12bc5010da5091627d86d2848313f436942338bba1b4a111c5d50da5087e2f986d2843b17ac36942178bde1b4a105c57f0da507ce2cd86d283df166436941e18b021b4a0eec5830da5076e1c28762839f164c36941cb887a000a076c57901d900be0178428838b00042d841c38922076a0dfc0e5052d01b6198806c818b195406240878afa021a0dcc395054506ae12681aa835f08e416a41a189320d620ccc5630d4d026e11b809a83070e5447d40f1885a03c2071c43701c5054632a82da815308e405441438aca1d6a08ac5890e01044e1c086c2821b017417b40718146266c03840ef8b7a16ec26a888081cb00643f48347059101a612f861702a100de02d86d1006e1b3c072807d0d8a0b941ec8216806f00dc02d80e50e3a03ba01bc113021a194c034817b006e098c3694037806e01f436283cd01ca17b41a282331042082c17740ef81de1b42089c5c300d103be03e86c5014a1c540ae4037806e1d2412d895b03ae04544ab8a690226144402d80e500fa1b1414180790ca6060c1d986030cfa050c1d883350dc226e407785af0c220eea0a1c4070c460f84370875709e904ee1f586d2806f039403e86c506c60e041bf86c30276016c01b413b879629d201bc37f00fa1b1407283810d860864367836306e600dc0ef8453079a050a072c0690117053c3654069811601a40bd408b80f2194c03e86c5014a060c1e6817b04aa0574045859705de132401e813b01ca10740f0418392ce1b4a034c07d0d8a02942c9815c806f09942468069006d05ee02d86d082bb18dc0ae84a10d9e13041d1863702ba124c365415d8986085a075c56507aa0ada045c59509aa1d84362801b07a61d342df80318bda1b4a00dc6c506ee022401880eb0036053c199869b0d960ec43798a6d0d9d006e075808900361b14018807f0ca60ddc03e83330d360bf41d8830b0a261b3c12f825d0c26022c31540eb81121b1403f86530036057412a80eb02f6060c21f820683071b141d8856882f71b1403e863706ee0bf400c415d8d8a01f431b837705fa0064227408982ba1b4200dc15d003500c63a786d280370f84362803100360ddc199869b080628a200dc3770022006c03e82130c6e05ec00c825f0c2602241a6417b86ee0ccc336840312a900c6362874d0da61b3c368837700fe194c07580170062053c3658a310de500c612a84a10a26221427d872a804f011c01380310359057646f86c482871da4329413b8992285a098c5f10da5047e1f786d281ff156442b400980f201f40048652805f17b401740bf817e14ca07dc32507220ef419f40f581ca194a079c3c305c903c6269871081cf071425f40e38dba28f438b408f811e02e206fc3c70ca5037600186e081af0f1432940c592a2221a061c5510ab6164418240c187d20ce41d740a78ace0f2440a409d82d2119a03dc26b0a6d01a61e6821680bf2994365405b8b1e0166008854080930ae422640378ace1c8c2d6855b064e1c44003402987d21212001c05b0c6e085c01485f7077e00dc0988003062a10941d58058800717dc01483bf0b2e00dc12985bd0a92150c09880690b7e) (ReplayFast.packedGroup 6 0x115a035c6cb012e017c36780bd029e0014102827b00d6236414c825704fe0a3c09d84ea80d7001413d86cb0b1e048c086806b023e110413f406b800a09ec035813104fd01ae00281230ada1b2c102823d04f6146c08183e100d6095c05180790c7a18d431c818d042a192a035c27d000a081413d804d063601ac098c30f0d9501ae2a6853b034605fc035410d847a09ec43f810c823b09ec24181d30f2209f413f84ed05a102f604580bd000a02d409c809704e61e4413d811d06360acc2128245116204d208ec1610d9502f600280b5012e09ec05e82030262096408e412f827204ba08ec2330276047209ac1390269047600286cb023a0582097c391025d047613980b504f6047209ac4730d8904c600280b504f6025c05e82030d96053c12740bd800a1b2c1468233016a04e42c788190d9e053c05e4125854e0a9409287ec8147095c051412f847a223204bc1890d96053c04b800504f623f402f86cf03fe04bc098800504f6096c12e80b50cd204e418d8425084e0acc0a582410a7a12b430e83890ce504be002805f0d9e07fc13d812f026301e4081412f827609f413d80b50466047618d8201064e0bba086c3630852108c18a811f0ebd041604880a902da083c51c41038376093c154409781161b2c04b824881db082c0f78277050102f60ff827b055209cc07680b4812f001413d86cb017a23f43188a65026e0e4436781ff012e040c082827f084609144574105800a09ec081827d02760bbc0f782f1097a09140e3868f0501040e1e488a6812f04dc13d8273012e02d205ec3730179025e18d8135023e025a076c31b04020c9c15980c982760bba05ec0050d96093c0dd827b10fe02f415481ff02c102f612781bb00fa02d2043c27b026e08e412e8259054d01be10580b50419019e13e810480a30e0c08f81db017a108a027c2390239001636586af00a200140e780310006221c36784c1009e019c0ef806f0ed218da037c0030d9e0f2c1c881df0906170c083892b0851019e0e7815d00cb073c018888709921354064404f839e00c42bb814f04a9001635780370c6e1b2c0a7800500221b44028820702de1b2c53286cf0262013c032834700dd019609881fb02de157c03382fd01da0bd425e806480cf11d4361836f025d0016365814f0da21b2c03386af00a20e4410386cb14ca1b3c0278005023e040c17b887905960192027c39105c1001636781fb05921b1c02782fd01da0bd4002810c809f11d404386c306de0aec027817081930bbc09d80c90c3d04362d5820b0482127c3f58a4705dd0146365814f00a101f601980f480a31b14028807d0c6e04341ca807f0062095409583030b7e108c09d8552821b000c018807f04aa04ac18180f50b7e04342a9813b084903fe492843a80a3022c02840ed8482127c29d405192d61b2c10386af0da203b4028806782620582028c34700320e2c08f86c502de299436781fb00ce03fc1dc837900a103fe08f838b025603fc21183b106f104d609a88c280cf0c54033886881ff1b3c1a3801902de03fc028c0510d3903b607681310d9e299436840ed8d8a03b436840ff82560e5407f40ed94ca1b3c076847505fa12f4255806481db2994367843b098215cc17e86c706d203b436140c987960e440a180c885fb0904292418383ba0a5c142818304be09a402642f783de09140b542f1848a09f4207832685d3155c0b5416194ca1b3a07fc131062a109c214827d02760bf40a582ef048a153204fc25d04f608dc00781dd024a23640b0879d045a03fc1088063023e027a033c067083d0b862b9802500ce0c2c17841b984be2422091c205093e09ec0dc40c98846048c06442d7896612c43ec40e184ea0eac27380e1016a0aa2163c13b00c5025e04b8428858708cc21242b3884a019c29c428f8552105c29c403d85c200f407a41b9848214ec523831b03710476295811d025a139c1474203827226b20f8c203016905f62588297050209cc392417182e21e7c47c8286803f09ec09b801f016a0aac102879103e205f413e827f0fde142451282af83de0a12148c25d03ba0a02137c337057e1d941b241b9841602d400281b884c70e2c13e8310845f047c142421b806e1ad2073c20b04ee07bc073846e8413082410f82aa841b06e414082ab04be08320dcc241043e0a020dbc25d04f60aaa0cbc33509ea10b4428418b8b4208ba0c2c025047a0eda071c21b010202ca05bc2c7032d025e0a584270a720e7c157823280cf0d3c098806704ae02ec04b839f03720bdc1de800313c621fc4b84097914a019e09882ff00ce00140b5406780ce0ef405682f680cf038c18f8185096a019c25e8003115a02da033c13109820ec4001809700ce062a04bc0bb062a04c429d84c107620b340db80970cd906de00183150262062c0db827d04fe1e5c213838f0b4e25ba0c2c31f097a000c07180bb09820ec425481850317169c33e41858b4e02da071c2ff147502ee0c280030a2222b405d80e2830b1b2c09882ff05ae197c244848b04820014033866e82d7047c0f082968297000c45686d08207047c0f0818481770ef41a982f6816f052c38640b584e609bc02640a389520c542fe877e80cf127c10582970502103c08188bc80cb00142d582ee80c7077412e8284800b07cc0f782ee800300042fc86590482082c0e7828104e6)))) (q (q (ReplayFast.packedGroup 6 0x572144c1510d5d0a06360869a820b0414367427f903e1b3a13cc72704a2241a137c13d026a0bba05bc0b702e1007e3678ab31145001600f800484cb09bc0024197832e00120c5c18b00090986473800481fb03f400240a7814e0012062c0c5000903c6078800481e703cc0024219843200120a0c141000901260248004819729240024069819601a2072c0e5000909663da800484af132c002425185b20012124c83f0009091e1ae800484872884002423b8926001211bc4f3000906560ca800482b7056c00242338e220012117c449000908a6229800482a3054400242278b4600120f5c1eb0009089616e8004843b0b94002421585a60012106c229000902ae05580048337066c0024209844a0012103c7dd000901060208004840709e400242018caa00120ffc265000906860d0800483f713d400241f98cca00120fbc335000907d6432800483e320ac00241e98d0600120f3c76f0009079642a800483c71c4c00241db90c200120ebc73f0009073e24d800483931db400241c7885600120e2c445000906fe3de80048333066400241b58f8200120d9c7e3000906b624c800483571eec00241a98eee00120d2ca750009068e24b8004833f1164002403b807600120cec7d30009063e2468004831b102400241898d0200120bfc2e3000905660ac800482f31e0c00241778c8600120bacab9000905c6544800482db185400241658fea00120b0c91d0009053e49f8004829b2544002414b853e001209ec8c1000904e64078004826b134c002413389a20012098c443000904b62518004824f0ae40024125899e0012091c4e30009047615f80048237111c0024119889a0012086c42f000904262168004820b129400240ff89ae0012077c563000903ae15a800481c3129c00240dd8ace001206cc27b03e60b1a04dc005013608dc0df408f870e023a069c0050ace13ba065c4370009028e0078239070e192404a81c503c61172050c033113d023606e86de811702340fc4083806e1aba002c6590009018629882aa804f1f6416b885d039a0ada002c05b000a1b440458027042e073c0d540058da200144f280050d960534013808b00c208f410b85a5060204cc05a4005800a1b42027c24f009d0016365814d004e022c00286cb0196034c00080a30cda0004367820b0232073c10b824f03ee06a4050801101b218ec34f80eb010616d406f82df05de03fc0764083842e073c12782830b7e130426484d503660bbc04181e709da0a0414b829501c10366518821701b1034e00280cb004e022c36580d30cd903ae127819d01ab294419885bc81a7093c0d480d30a2211d408c821703ee073c06a854301d60ec42da80ef07c2101c083851b01ff02d401981ac81df073c10b824f052e0a140e480b500660692075c21708ea036612780fe81ab094421d40d383ee085c12786cf094213940d6803301b202d428d40cb804e01543364059842e073c02c40bd8ce2003c34f406b84ba01aa050c2a5055a04b405a4097839e085c04b409f83ea0aaa04bc29104ae01de11c825d03ba1d541048105009901ae10b8253054d016617588e8807f08f401f4055825208f410b8253054e07c41b0402d806e18d2013c08b040e05bc0028059039e1abc01386cf094208740168111003615942dc83b105120a2c52e8109036a07a402a840b06da00640ae402d8d9e08740e7805d0aca006a013c6af00b2081c00286cb00d6009c01681cf02ba006a016c11102de006c145828903a6075c0f2825b005a098403b80970e8a1a6c11d880d02ca18a204bc20b0aca073c176843104ee03b415185b30ef20f841fd855f0e0a03dc080836d02ca05e44dc83930d3901de0088483027a1832016c483003615940e780eb005a0bbc1e18a80805b006c0e7801102220a2414581d30aca13542e083b1035a00b406a82470a8101ae357800514ba009e02c86cb004e120c2b28255039e0bac2e084c108761b2a02fc1270236013202cc6d10d96016421c87328033006434d405988761eac2cf805880bb09542dd85bd01be1a4a025c55b0646034a013c6af00360016002804b004e0174365822704f6080c05a805e80bb0014025805d0116093202ec0270096001402e805f839e09ec153812504fe0a0420887d080bb001413d80b50272009c1568005113a07f2013c08b0096001404f823d0c6e073c13d824d004e047c03580b5052a017c212805d00f203d202fc23d0c6e01e4181402784f608f431b802700f2017a013c1cf04f609342bb823d046e09cc05a82950142025c05e810d047a073c13d824d016a0a5404b823704e602841df80cb110203bc26a854b0a92009c03b8175000d02f605a827304f6093409d8233019602f42a985be817b073c13d824d079e02f42a585490b6a01dc01388810326001a086c87102ee109204fc005013e08e431b808b000a097408680790375027e12186cb000a027c09b814f021b012c0e7800504f6093415484e704fa0a142a180ee813f022c002804b04f60a3414a80b50d96027c04b40bd833a0bba04fc1cf013d028e36584830d9d027e2bb8370812f0c0c03e406b83c208ba02fc1f70205012e3688097000a1b2c05e804b046e027c0db81f7040a0474367404b817a025c002827b00be1b3c102806b033e0aac025825704fe105c0c7827b040a14e413f813b064e) (q (ReplayFast.packedGroup 6 0x3bc00483030b7204cc177896b027604ac2124037801a05ec00880090062008c10080ef00aa0c0c2dc813305de25ac09d83950256108a00ac00d02f60044037807f04360054004805680470804077812307c50056037821b0062082c10080ef0012071c0e78037033223640148273016a1e440118161023604cc17783bf027616f41468015000e0cb454c8208804707c40218023066500a6018820b04020a1407680c8802300340bd80110012000c0324011801a05ec03680090022011c0374011801a05ec03785fb0012004410080ef038e073c0cc8071026e08f4447811b106a04cc09b85fb04022204177802904d60b24061824a80e300340bd846300df17ec10080ef0606094c2de406d8006002402c80658d8a1b3c13686ae80b317ec0ad4055801202b2028c1bb04f6108c12781bb04f609f403e84e7016a040a017c3a106090036006802e808b1764113402f8012009a006c00d005e086c00480450096011e03f8056808b000400486cf008e012c03f8044808f002402589e5047a011a025c21700830804077825300820352023c0370eaa082c0e3818b004a02cc10b820101de01c41398101050900de105825f01f10036004800d004f006c357400d805e003434d856b006e0ddc00081c7008e1b3c02581ad004e0fe2025c3770002007c1ce40478ad60ddc1fc81c7039e16140e8400d805e00dc1bb820101de01fc1298a310b81002e10080ef0b76170400481c70232003417c82c10336002c14e82a10126139a022c2b10da900de00486c4805f0024044402b92d60026032817b0402002406e802b0b0e014402a8047035600dc1e583910286000c0628189003e17ec367814d07e201b40d88007041e059c41b804b09da0a2c08382870a3a096c1838235012200ba01bc17b040200ac02380550b0e01940e381ab006e011416483d500b2083c177813304ee12fc0b4846e80b305ec02a858700e5011e00480dd038e0e1c191880702f21d92022c02b00ca00dc02c8047035601440bd86af03620a1c12d80450b0e015406e81c70412053403784b9023a0462037c5870012059c3ea804b045a09dc05781750679011e0bd805500a20194100800901ba08e4051821700c60fec07b804700dd00de015817b040201542c3803704ca023e1ea815905dd01ce104814d02ed00de0158037008b083c022403782f600ac02a80dd00ca06ac1008073011e00dc0a685b90526002416485871472020409f814902ad023e100814d0b72067416d4073801203740e383870656201a02ac5870402037419283c3106e0824022c2110196001a015c17b001203740158045072200c405b4045805605ec0d581d700ca01cc02a86af0362007c3678a6705160a1c08586c3061214740de8044806f08042e0814f006d01ce015817b0356023c164820b038e073c232827700e605d401b81c480e700ac105817b038e073c09c808f03560b240d9815f0972082423284ed00aa075c3678065000e01cc30f822302ba130435781df0a32123c361408f801205ec03d81c70056034c0d58387064605e406e8201100e015403280d101720f54177813304ee12fc0df8145047e023c00340b981ba26dc0a7817480f703741758778805705ec03d80c100aa039c087800902860e441e5823f0312037419f81d9005602e2087c0dd021e05340df410f80120e4406e835e81cf0024486817a81a703740b1405582f60024087821700aa0e4409b809b81a6031202ac17b021e082c0d18055042e080406e81c703560b24073812302660bbc19283c3068604c423583450135039e0bd820101ba071c2dc8a1d01ce1d0a02ac17b042e082c0008065040200240e381e9039e04e402a82c9033211ac0218465063a07343d08277016a013417782750509068e0bd810f042e080400480dd038e201c0ae812302660bbc0b1c3c30ef10576032817b040203740e385b9143a0f54177827701da11ec25f410f82f6002406e807b072217ec05bc35f018901ee032815d00f60524087407b80120e1c05b815d00ca00241c38323029201ec334415d82f60574091813302c61a6c3d386c682c700241c3872e82bb03740df410f8b5219a2032c17b02260024087865903ae019411b81130d9e19b42e986ae82270bac12a8226821f05ec32c821a80b3082c0e382410346119402c81ab05910166004838700b103e60b181c881a704ec1de84228137071c235898908c901660d181c70b0e002406e809506460d6c0bc8765075207e2028c00903d2039201bc12305dd002631b800901ba00dc357809b0cda06ac3618113156d00b610882088013037414086d10c6e1a6c2b8802d00120f2c01880c100a2044c31386c6805b0a04368802d0c6e1a6c14086d104f21e9c36380f90d8600dc3578001061a1b3a004c27900120164318814902b9016602c81d70c720c343224059838e073c0ed81f48013034c0d5803700f20024358858d00b1034e11d820701a61b3c01b821b0d62043c144421b842e056a016c02d02b9030610381ff03b600ee09982ee805b18dc0d5802d0076226c1478037001100ee31b83cb0402037411880c1006e05d4099814f034e01b2016c63703560f2c10080dd007606fc09981750182086c01680090d39086e147821b0c3a099c004421b8402086c2c6829a851f1f8436b40c1864a0e0c060415d8402) (ReplayFast.packedGroup 6 0x9ec0058015043601bc0138046802b0004370867d09021bea002c0110cb2007c02d8001047a00ac05a82730f22096c002816f005a00dc0978014806f000411e856d11920602016c001047a001409b806f06921aaa015c001047a001400e8511026e09ec00582cb10360aac3c8827d04c60bec1b1839101660204015806f00fe00044dd86e4805700044dd86fa804f0e4404d401d800209ec00582cb011a007401580270d56000c35440278002055415e84ed004e00b408f81e107160ba41ab402d8df6000c37c402b8d9e000c33e401d826e09ec082823d0d9e007443b40278ade0002012c4af0235007e31b80790022016c03786d0803b081413d800b016a0c6c12c853b01760b0a00ac07f017900460088001002a0df400586f6802305ec00e80110cb2113c10d401d82f6080432c821701de086c36780ff0b7600740a4858d0c610076100821701de03fc2dd8261008204141028535048a16343a28454802308f4008401580161b0a008c00b0d9e04142fc80ff04c2081429e82f302e5002e0088027001601bc02c8047003e0614008c001003e002c10080ef003a003c11c80250a22004410b821b04ba0a4403184ed07c200ac00a802d06ce0fec39282ed044a16e439b825309820aac0e18107076a19c2016c239012a06bc0e6822a802b002c07780eb07260cec00a83fa805704840304015847208040778323002a050422e401180220096000801f003a003c0058659012e1b3a00ec01f001600ac00e821b0096011c005801d009601fc012823d01c21a7c3c681870f22054c09080e2803b0044016801d0d9e00fc023402d8016056c2fc86ce8057007c00580eb07260704047833c804f002c2fd8023040207fc01d81a6803f009c00586590096007c22a40278016196410d801f112e09243a281f6803f002c32c80790095007600582530d9e002c2fc81e28023031c000400b801600441a9802b0017007400f800a801304dc11c825d010e077406c81b703da07f427389f50011002e00580ad0021002e016801103fe009c09b823904ba022c043800b036d009e000802d03d2086436784790ada10d200fc01d002202b44558032803b009c016838f03fe03ac00e801f079205243c5826e803f00b401b401d8002007c1668011003a01e4318401d805a0e3c106817f003a12e40f54037871e069200fc02d003e0e3c19180a703fe09ec08f81e111160bbc05a82ae805b00b40088353005a00ae01581e90cfa052412180eb01ba268409e8325031d00ce1c981a4805f03ac096814a805b218c008402b88c60042013c9e50021005606e8115013209c412e833b05a9004600a802b006a000400a856d0022009c0dd800f047a02ac355402b8022009c123867d0cb2000413d804f08e21aaa00ac011004e00ac0a480010022009c015847f072a06ec1418015005a08e436284e103a6139c0548091044100b634d8011004e00ac2388000805700b4015827e805b000401586cf072a06ec1418247002a19c4270887f09ce0144498866904722122015c87f09b1009e008896b01d60e3c1a640218002097411c800f00ee087c04f401180221b4446f80210dde07a433e8149002b04a41278014804300840a4827f025a00fc0d48670804300040948247049e0054338847f004221fc07a80a10a2d008600082470252093c00a867108e21a7a00ac0dd01d60e4c121803d06b209ba008c01111be25c2008c6c5002200ac010867d0292000407580dd059e0054086819f03ca0c9406b8717045200e40164015800203ac06e8251004e1bec428810901e204d425c81e7002a1c5c01c81dd03de1582016c1dd03e60852015c0010022008432386ab0cfa055404282510df500a608482ee804f03741a1855b064a12e411980f1024a0bba008c0110a9e07ea008c0110042191c1bf825103ee0d044288165096a05f2010c0eb040500460cb801104a21c9a008c01104a20d0410f86cf098e169c1d881f6803f22ac0b8401181c20374117818d05de035c0fb400d8962046a005c4e700130334048806680030024362807f0022002c000800d0056010c052817b040203bc0eb86cf003e009c181802d006216e426086af03620a2c0a4871d09ee19ba008c001001a00ac0bd820101de00240d680570d5e006c4118395034200c4014801103060cbc13e8837004201340038317024e0b9a013c0090002009a005c0090d8a01fc005402d83ae0024032400b82f608ec00480010d8a0034015820101de161c0e380fd04aa006c1bb85bb0b82005c16d894907620ce406f8277097e064402f800b0d620c2420283e1054609a4026803301b6033c03a802c8017002436281c7035a1f6402286b480030034015800902f6084c0058037005e01fc0a883b1049a016410d823b000100be0178213001200de03f8036801700340158043089e0034015817b009208e4094806b00de05441d8856902a20ec411d825300de000600080090daa1bb429f800b0dc9012602a8149008619b2017c1db01de161c00481c7047601640a88049005e1d94104405781de161c1088209036a0cb40a6405581de08ec0da40438d9a039201bc149017900a62c381c704be027200ac54b02310046018820b04020efc09d842303720a5a006c00d02f6000c00480110062008c00a86c500521cf401b832100fe003401880230402))) (q (ReplayFast.packedGroup 4 0x172006c6c5000f0034000800f01ba03ec1c8817b00060f2c00f87cf029a0094000800d001e0f2c06e80fb07220cf40ba80030d9e0314018832b029a050c0c480070402002c0a382c50326077c304400f8022004c00785d30015004600781490021004e00781490002002c367800f08fe15b402d802f02da0044088845f02f6087400b8195131a072a008c05b02261b42007c66d001a003c0f4845f001a004c000400f801e1b3c005817b01fe087400b80f307620f54336800d022207a408280bf00220db4177824514b60062008c0b10515003e0088015003a05ec175801f000211e40ef828b022e042c361837d06120754007860c803f00cc006401d802a01a400840158d9e05ec175821c80230034002800100b6004435f807b05d61ad410e836b0d79004e0f486f680230014006866b03d21ac2007c6050012004a006c0090c6d002e00286ae8013020c002c0010022002c32c801f026e00140078021095e00240008137047206dc01080d904f603bc1008023052200a400687368013005413d800f001200d4027401584f604dc010859d001209fc02740058002004400f81370cb209ec00582cb00b600742888005095e009c00a811f03c20e2c1ab88a10ab615242ab832905de046c258816a804f196402d80050d56226c10d4015826e) (q (ReplayFast.packedGroup 2 0x8040778011060616e426082870516146428f80e900020022002c17b00160014003c007003500260048052801b09b4006400189e20002008c4790001003e03f800c800b003403f80fc8007001c00286cf02f6000c00d800f113205ec367800d01de087403f82570671003e00686cf02f603bc100801700fe) (ReplayFast.packedGroup 0 0x1e002c001800503be001c006817b0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479482 : (runProg 6 (evenMask 217) (s2479482,get4 s2479482 0) p2479482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h58 h60 h64 h90 h93 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u33 Z3913 33)
  have u29 := (R (R u33 Z4051 33) u93 93)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479482 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1224,Z2435,(R Z3315 u124 124)⟩,⟨Z493,(R Z1605 u93 93),Z2657,Z4000⟩,⟨(R u71 Z749 71),(R u101 Z1940 101),Z2841,Z4148⟩,⟨(R Z1017 u82 82),(R u60 Z2243 60),(R u121 Z3037 121),(R Z1017 u82 82)⟩⟩,⟨⟨Z185,Z1373,Z2483,Z3754⟩,⟨(R Z544 u67 67),Z1652,Z2683,Z4042⟩,⟨Z790,(R Z2060 u103 103),Z2886,Z790⟩,⟨Z1104,(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1104⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1443 u90 90) u124 124),Z2578,Z3954⟩,⟨Z626,(R Z1760 u97 97),Z2753,Z4078⟩,⟨(R u65 Z851 65),(R Z2167 u74 74),(R (R (R u57 (R (R (R Z2929 u25 25) u41 41) u49 49) 57) u58 58) u185 185),(R u65 Z851 65)⟩,⟨(R u71 Z1163 71),Z2359,Z3209,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u29 Z1556 29),Z2636,Z3976⟩,⟨Z702,Z1866,Z2795,Z4112⟩,⟨Z948,Z2222,(R u121 Z2945 121),Z948⟩,⟨Z1199,Z2382,Z3259,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1228,(R (R Z2460 u64 64) u176 176),Z3382⟩,⟨(R (R Z514 u3 3) u9 9),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2661 60),Z4008⟩,⟨Z761,Z2028,(R Z2855 u103 103),Z4153⟩,⟨Z1021,Z2254,(R u121 Z3041 121),Z1021⟩⟩,⟨⟨(R Z189 u67 67),Z1387,Z2487,Z3854⟩,⟨Z577,Z1656,Z2692,Z4046⟩,⟨Z796,(R u121 Z2102 121),Z2894,Z796⟩,⟨(R Z1125 u82 82),(R u101 Z2316 101),Z3186,(R Z1125 u82 82)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),(R Z2590 u82 82),Z3959⟩,⟨(R (R Z646 u69 69) u93 93),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2771,(R u33 Z4089 33)⟩,⟨(R u26 (R u18 Z875 18) 26),(R (R (R Z2191 u35 35) u41 41) u171 171),(R u121 Z2933 121),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u71 Z1171 71),Z2366,(R (R Z3232 u64 64) u191 191),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u29 Z1565 29),Z2643,Z3982⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),Z2799,Z4134⟩,⟨Z961,(R u60 Z2226 60),Z2999,Z961⟩,⟨Z1205,Z2409,Z3263,Z1205⟩⟩⟩,⟨⟨⟨Z161,(R u121 Z1277 121),Z2465,Z3388⟩,⟨Z525,Z1635,(R u60 Z2665 60),Z4012⟩,⟨Z774,Z2052,Z2859,Z4158⟩,⟨Z1053,Z2262,(R u57 (R u29 Z3118 29) 57),Z1053⟩⟩,⟨⟨Z285,Z1391,(R u121 Z2525 121),Z3940⟩,⟨Z591,Z1750,(R u101 Z2729 101),Z4067⟩,⟨Z800,Z2117,Z2902,Z800⟩,⟨(R u7 Z1132 7),Z2329,Z3199,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1541,Z2594,Z3965⟩,⟨Z652,(R (R (R Z1839 u34 34) u35 35) u164 164),Z2784,(R u33 Z4099 33)⟩,⟨(R u18 (R (R Z887 u2 2) u17 17) 18),Z2201,(R u121 Z2937 121),(R u18 (R (R Z887 u2 2) u17 17) 18)⟩,⟨Z1177,Z2370,(R (R Z3236 u64 64) u191 191),Z1177⟩⟩,⟨⟨(R u65 Z428 65),Z1585,Z2647,Z3990⟩,⟨(R u71 Z733 71),(R u101 Z1932 101),Z2813,Z4139⟩,⟨(R u18 Z971 18),Z2232,(R u60 (R u57 Z3003 57) 60),(R u18 Z971 18)⟩,⟨Z1213,Z2415,Z3298,Z1213⟩⟩⟩,⟨⟨⟨Z181,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2472,Z3501⟩,⟨Z535,Z1644,Z2676,Z4035⟩,⟨Z780,Z2056,(R (R Z2881 u64 64) u184 184),Z4164⟩,⟨(R (R Z1073 u69 69) u93 93),(R Z2273 u124 124),(R u121 Z3142 121),(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨Z290,Z1426,(R u18 Z2554 18),Z3948⟩,⟨(R Z596 u74 74),Z1754,(R u101 Z2742 101),Z4073⟩,⟨Z804,Z2154,Z2909,Z804⟩,⟨(R u7 Z1146 7),Z2348,Z3205,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1551 u90 90) u93 93),(R (R Z2619 u35 35) u179 179),Z3972⟩,⟨Z693,Z1846,Z2791,Z4107⟩,⟨(R (R Z943 u3 3) u17 17),Z2218,(R u121 Z2941 121),(R (R Z943 u3 3) u17 17)⟩,⟨Z1193,Z2374,Z3253,Z1193⟩⟩,⟨⟨(R u26 (R u10 Z452 10) 26),Z1597,(R u60 Z2652 60),Z3994⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),Z2833,Z4143⟩,⟨Z1004,(R u60 Z2237 60),(R u57 Z3013 57),Z1004⟩,⟨Z1220,Z2427,Z3305,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1225,Z2439,(R Z3316 u124 124)⟩,⟨Z499,Z1606,(R u60 Z2658 60),Z4002⟩,⟨(R u71 Z751 71),(R u101 Z1941 101),Z2843,Z4149⟩,⟨(R Z1018 u82 82),Z2250,(R u121 Z3038 121),(R Z1018 u82 82)⟩⟩,⟨⟨Z186,Z1381,Z2484,Z3756⟩,⟨(R Z545 u67 67),Z1653,Z2685,Z4043⟩,⟨Z791,(R u121 Z2093 121),Z2888,Z791⟩,⟨Z1122,(R u101 Z2310 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1122⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1444 u90 90) u124 124),Z2579,Z3955⟩,⟨Z629,(R Z1761 u97 97),Z2764,(R u33 Z4079 33)⟩,⟨(R u65 Z853 65),(R Z2168 u74 74),(R u121 Z2930 121),(R u65 Z853 65)⟩,⟨(R u71 Z1165 71),Z2361,Z3210,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u29 Z1557 29),Z2639,Z3978⟩,⟨(R Z703 u74 74),Z1868,Z2796,Z4113⟩,⟨Z950,Z2223,(R u121 Z2977 121),Z950⟩,⟨Z1200,Z2388,Z3260,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1229,(R (R Z2461 u64 64) u176 176),Z3384⟩,⟨(R (R Z515 u3 3) u9 9),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2662 60),Z4009⟩,⟨Z768,Z2049,(R Z2856 u103 103),Z4154⟩,⟨(R Z1022 u82 82),Z2256,Z3105,(R Z1022 u82 82)⟩⟩,⟨⟨(R Z190 u67 67),Z1388,(R u121 Z2516 121),Z3866⟩,⟨Z579,Z1657,(R Z2694 u124 124),Z4048⟩,⟨Z797,(R u121 Z2106 121),Z2896,Z797⟩,⟨(R Z1127 u82 82),(R u101 Z2317 101),Z3187,(R Z1127 u82 82)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),(R Z2591 u82 82),Z3960⟩,⟨(R (R Z649 u69 69) u93 93),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2780,(R u33 Z4091 33)⟩,⟨(R u18 Z877 18),(R (R Z2193 u41 41) u171 171),(R u121 Z2934 121),(R u18 Z877 18)⟩,⟨(R u71 Z1172 71),Z2367,(R (R Z3233 u64 64) u191 191),(R u71 Z1172 71)⟩⟩,⟨⟨Z386,(R u29 Z1566 29),Z2644,Z3984⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),Z2802,Z4135⟩,⟨(R Z964 u67 67),Z2228,(R u60 (R u57 Z3000 57) 60),(R Z964 u67 67)⟩,⟨Z1209,Z2411,Z3292,Z1209⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z1341,Z2466,Z3425⟩,⟨Z526,Z1636,Z2666,Z4013⟩,⟨Z775,Z2053,Z2862,Z4160⟩,⟨Z1056,Z2264,(R u121 Z3132 121),Z1056⟩⟩,⟨⟨Z287,Z1392,(R u121 Z2529 121),Z3941⟩,⟨(R Z593 u74 74),Z1751,(R u101 Z2732 101),Z4070⟩,⟨Z801,(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),Z2906,Z801⟩,⟨(R u7 Z1135 7),Z2341,Z3200,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1542,(R (R (R Z2615 u35 35) u49 49) u179 179),(R u33 Z3966 33)⟩,⟨(R u10 Z653 10),(R (R (R Z1842 u34 34) u35 35) u164 164),Z2786,(R u33 Z4101 33)⟩,⟨Z917,Z2205,(R u121 Z2938 121),Z917⟩,⟨Z1182,Z2371,Z3240,Z1182⟩⟩,⟨⟨(R u65 Z430 65),Z1586,Z2648,Z3991⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),Z2815,Z4140⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 Z2233 60),(R u57 Z3010 57),(R (R Z995 u28 28) u148 148)⟩,⟨Z1215,Z2418,Z3299,Z1215⟩⟩⟩,⟨⟨⟨Z182,(R (R (R Z1365 u25 25) u28 28) u155 155),Z2474,Z3505⟩,⟨Z538,Z1647,Z2677,(R u33 Z4036 33)⟩,⟨Z785,Z2057,(R (R Z2883 u64 64) u184 184),Z4167⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z2274 u124 124),(R u121 Z3143 121),(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨Z291,Z1428,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3951⟩,⟨Z597,Z1755,(R u101 Z2745 101),Z4074⟩,⟨Z805,Z2164,Z2910,Z805⟩,⟨(R u7 Z1148 7),(R (R Z2354 u38 38) u45 45),Z3206,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z363 71),Z1553,Z2626,Z3973⟩,⟨(R Z699 u74 74),Z1858,Z2792,Z4108⟩,⟨Z944,Z2219,(R u121 Z2942 121),Z944⟩,⟨Z1195,Z2375,Z3255,Z1195⟩⟩,⟨⟨(R u10 Z453 10),Z1598,Z2653,Z3995⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),Z2834,Z4145⟩,⟨Z1006,(R u60 Z2239 60),(R u57 Z3014 57),Z1006⟩,⟨Z1221,(R Z2430 u103 103),Z3306,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1226,(R (R Z2456 u64 64) u176 176),Z3353⟩,⟨Z503,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2659,(R u33 Z4003 33)⟩,⟨Z754,Z1957,Z2847,Z4151⟩,⟨(R Z1019 u82 82),Z2251,(R u121 Z3039 121),(R Z1019 u82 82)⟩⟩,⟨⟨Z187,Z1384,Z2485,Z3823⟩,⟨Z546,Z1654,Z2686,Z4044⟩,⟨Z794,(R u121 Z2096 121),Z2891,Z794⟩,⟨(R Z1123 u82 82),(R u101 Z2311 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z1123 u82 82)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1446 u90 90) u124 124),Z2588,Z3956⟩,⟨Z632,(R Z1763 u97 97),Z2766,(R u33 Z4085 33)⟩,⟨(R u65 Z854 65),(R Z2169 u74 74),(R u121 Z2931 121),(R u65 Z854 65)⟩,⟨(R u71 Z1167 71),Z2362,Z3211,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1559,Z2641,Z3979⟩,⟨(R Z704 u74 74),Z1869,Z2797,Z4132⟩,⟨Z952,Z2224,(R u121 Z2978 121),Z952⟩,⟨Z1202,(R (R Z2406 u39 39) u45 45),Z3261,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1231,Z2462,Z3385⟩,⟨Z522,Z1633,Z2663,Z4010⟩,⟨Z770,Z2050,(R Z2857 u103 103),Z4156⟩,⟨Z1023,Z2258,(R u57 Z3106 57),Z1023⟩⟩,⟨⟨Z247,Z1389,(R u121 Z2519 121),Z3868⟩,⟨Z581,Z1658,(R Z2697 u124 124),Z4049⟩,⟨Z798,(R u121 Z2109 121),Z2897,Z798⟩,⟨(R Z1128 u82 82),(R u101 Z2322 101),Z3188,(R Z1128 u82 82)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),(R Z2592 u82 82),Z3961⟩,⟨(R (R Z650 u69 69) u93 93),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2781,(R u33 Z4093 33)⟩,⟨(R u26 (R u18 Z879 18) 26),(R (R (R Z2194 u35 35) u41 41) u171 171),(R u121 Z2935 121),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u71 Z1174 71),Z2368,(R (R Z3234 u64 64) u191 191),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u29 Z1568 29),Z2645,(R u33 Z3985 33)⟩,⟨(R u7 Z723 7),(R u101 Z1901 101),Z2806,Z4136⟩,⟨(R Z966 u67 67),(R u60 Z2229 60),(R u60 (R u57 Z3001 57) 60),(R Z966 u67 67)⟩,⟨Z1210,Z2412,Z3293,Z1210⟩⟩⟩,⟨⟨⟨Z179,Z1358,Z2468,Z3469⟩,⟨Z529,Z1638,(R u60 Z2667 60),Z4015⟩,⟨Z777,Z2054,Z2875,Z4161⟩,⟨Z1062,Z2267,(R u121 Z3136 121),Z1062⟩⟩,⟨⟨Z288,Z1393,(R u121 Z2532 121),Z3943⟩,⟨(R Z594 u74 74),Z1752,(R u101 Z2734 101),Z4071⟩,⟨Z802,Z2145,Z2907,Z802⟩,⟨(R u7 Z1137 7),Z2342,Z3201,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1546,(R (R Z2616 u49 49) u179 179),Z3968⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1843 u35 35) u164 164),Z2788,Z4105⟩,⟨Z926,Z2214,(R u121 Z2939 121),Z926⟩,⟨Z1186,Z2372,Z3245,Z1186⟩⟩,⟨⟨(R u65 Z431 65),Z1588,(R u60 Z2649 60),Z3992⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),(R (R Z2830 u39 39) u53 53),Z4141⟩,⟨Z1001,Z2234,(R u57 Z3011 57),Z1001⟩,⟨Z1217,Z2420,Z3300,Z1217⟩⟩⟩,⟨⟨⟨Z183,(R (R Z1366 u28 28) u155 155),Z2480,Z3545⟩,⟨(R Z540 u67 67),Z1650,Z2679,Z4038⟩,⟨Z787,(R Z2058 u103 103),(R (R Z2884 u64 64) u184 184),Z787⟩,⟨Z1076,(R Z2275 u124 124),Z3158,Z1076⟩⟩,⟨⟨Z293,Z1437,Z2568,Z3952⟩,⟨(R Z598 u74 74),Z1756,(R u101 Z2746 101),Z4075⟩,⟨Z806,(R Z2165 u74 74),Z2911,Z806⟩,⟨(R u7 Z1149 7),Z2356,Z3207,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z364 71),(R u29 Z1554 29),Z2627,Z3974⟩,⟨(R Z700 u74 74),Z1861,Z2793,Z4109⟩,⟨Z945,Z2220,(R u121 Z2943 121),Z945⟩,⟨Z1196,Z2377,Z3257,Z1196⟩⟩,⟨⟨(R u26 (R u10 Z456 10) 26),(R Z1600 u93 93),(R u60 Z2655 60),Z3997⟩,⟨(R u71 Z746 71),(R u101 Z1938 101),Z2837,Z4146⟩,⟨Z1015,(R u60 Z2240 60),(R u57 Z3015 57),Z1015⟩,⟨Z1222,(R Z2432 u103 103),Z3310,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1227,(R (R Z2458 u64 64) u176 176),Z3357⟩,⟨Z512,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2660,Z4005⟩,⟨Z758,Z2011,Z2850,Z4152⟩,⟨(R Z1020 u82 82),Z2253,(R u121 Z3040 121),(R Z1020 u82 82)⟩⟩,⟨⟨(R Z188 u67 67),Z1385,Z2486,Z3824⟩,⟨(R u10 Z557 10),Z1655,Z2689,Z4045⟩,⟨Z795,(R u121 Z2100 121),Z2892,Z795⟩,⟨(R Z1124 u82 82),(R u101 Z2313 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z1124 u82 82)⟩⟩,⟨⟨(R u71 Z320 71),(R u29 Z1463 29),(R Z2589 u82 82),Z3958⟩,⟨Z638,Z1799,Z2768,(R u33 Z4087 33)⟩,⟨(R Z859 u82 82),Z2170,(R u121 Z2932 121),(R Z859 u82 82)⟩,⟨(R u71 Z1169 71),Z2365,Z3231,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1560,Z2642,Z3980⟩,⟨(R u7 Z707 7),Z1870,Z2798,Z4133⟩,⟨Z958,Z2225,(R u121 Z2980 121),Z958⟩,⟨Z1203,(R (R Z2408 u39 39) u45 45),Z3262,Z1203⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1276 121),Z2463,Z3386⟩,⟨Z523,Z1634,(R u60 Z2664 60),Z4011⟩,⟨Z771,Z2051,(R Z2858 u103 103),Z4157⟩,⟨Z1050,Z2260,(R u57 (R u29 Z3112 29) 57),Z1050⟩⟩,⟨⟨Z284,Z1390,(R u121 Z2523 121),Z3939⟩,⟨Z582,Z1749,(R Z2698 u124 124),(R u33 Z4065 33)⟩,⟨Z799,(R Z2112 u97 97),Z2901,Z799⟩,⟨Z1129,Z2325,Z3193,Z1129⟩⟩,⟨⟨(R u7 Z341 7),Z1540,(R Z2593 u82 82),Z3963⟩,⟨(R (R Z651 u69 69) u93 93),Z1818,Z2783,(R u33 Z4095 33)⟩,⟨(R u26 (R u18 Z882 18) 26),(R (R Z2195 u35 35) u171 171),(R u121 Z2936 121),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u71 Z1175 71),Z2369,(R (R Z3235 u64 64) u191 191),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z427 65),Z1584,Z2646,Z3987⟩,⟨(R u7 Z725 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2811,Z4138⟩,⟨Z970,(R u60 Z2231 60),(R u60 (R u57 Z3002 57) 60),Z970⟩,⟨Z1212,Z2414,Z3294,Z1212⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2470,Z3491⟩,⟨Z531,Z1641,Z2674,Z4016⟩,⟨Z778,Z2055,(R (R Z2880 u64 64) u184 184),Z4163⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z2270 u124 124),(R u121 Z3137 121),(R (R Z1070 u69 69) u93 93)⟩⟩,⟨⟨Z289,Z1425,Z2541,(R u33 Z3946 33)⟩,⟨(R Z595 u74 74),Z1753,(R u101 Z2738 101),Z4072⟩,⟨Z803,Z2148,Z2908,Z803⟩,⟨(R u7 Z1139 7),Z2345,Z3202,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1547 u90 90) u93 93),(R (R (R Z2618 u35 35) u49 49) u179 179),Z3971⟩,⟨Z681,(R (R Z1844 u34 34) u164 164),Z2790,Z4106⟩,⟨(R (R Z938 u3 3) u17 17),Z2217,(R u121 Z2940 121),(R (R Z938 u3 3) u17 17)⟩,⟨Z1191,Z2373,Z3252,Z1191⟩⟩,⟨⟨(R Z436 u74 74),Z1589,Z2650,Z3993⟩,⟨(R u71 Z740 71),(R u101 Z1935 101),(R (R Z2832 u39 39) u53 53),Z4142⟩,⟨Z1002,(R u60 Z2235 60),(R u57 Z3012 57),Z1002⟩,⟨Z1219,Z2424,Z3304,Z1219⟩⟩⟩,⟨⟨⟨Z184,Z1372,Z2482,Z3743⟩,⟨(R Z541 u67 67),Z1651,Z2680,Z4041⟩,⟨Z788,(R Z2059 u103 103),(R (R Z2885 u64 64) u184 184),Z788⟩,⟨Z1080,(R u101 Z2304 101),Z3166,Z1080⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1442 u90 90) u124 124),Z2573,Z3953⟩,⟨Z599,Z1758,Z2748,Z4077⟩,⟨(R u65 Z849 65),(R Z2166 u74 74),(R u57 Z2919 57),(R u65 Z849 65)⟩,⟨(R u71 Z1158 71),Z2358,Z3208,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u29 Z1555 29),Z2630,Z3975⟩,⟨(R Z701 u74 74),Z1865,Z2794,Z4110⟩,⟨Z947,Z2221,(R u121 Z2944 121),Z947⟩,⟨Z1197,Z2379,Z3258,Z1197⟩⟩,⟨⟨(R u26 (R u10 Z459 10) 26),(R Z1603 u93 93),(R u60 Z2656 60),Z3998⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),Z2839,Z4147⟩,⟨Z1016,(R u60 Z2242 60),(R u121 Z3036 121),Z1016⟩,⟨Z1223,(R Z2434 u103 103),(R Z3311 u124 124),Z1223⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479482 ok2479482)
