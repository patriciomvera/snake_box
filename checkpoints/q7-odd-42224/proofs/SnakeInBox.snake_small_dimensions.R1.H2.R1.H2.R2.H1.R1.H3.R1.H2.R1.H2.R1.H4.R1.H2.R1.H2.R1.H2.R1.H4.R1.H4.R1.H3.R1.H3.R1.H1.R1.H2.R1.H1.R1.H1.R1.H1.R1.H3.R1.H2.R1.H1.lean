import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2448948 : Store4 := (node (node (node (node (node (lf 155653) (lf 8560081976655523119240) (lf 794697) (lf 140754468831452)) (node (lf 14027202705) (lf 434227) (lf 15772459235) (lf 3309867)) (node (lf 1286173) (lf 35738221977629) (lf 7449976939) (lf 117659824472116)) (node (lf 11208532131) (lf 44535120453641) (lf 9445818464107210014928) (lf 11208532131))) (node (node (lf 13221601413) (lf 129753781928076) (lf 68725718605853) (lf 141304359002353)) (node (lf 29138736029715) (lf 32988906012692) (lf 1044961022799544484) (lf 3227987)) (node (lf 6375596059) (lf 8523341879) (lf 68726792429645) (lf 123158187999296)) (node (lf 12148056227) (lf 1679437) (lf 2023603) (lf 12148056227))) (node (node (lf 92919001391241) (lf 16040452267) (lf 69825498701911) (lf 3227907)) (node (lf 30238247673875) (lf 105015642841239) (lf 9076870067985174806694) (lf 3187075)) (node (lf 35736342732825) (lf 35738356162593) (lf 15906676941) (lf 125358687682646)) (node (lf 56627600613411) (lf 62127843418185) (lf 7986798647) (lf 56627600613411))) (node (node (lf 11678236816) (lf 106114751783081) (lf 123710025113761) (lf 3178773)) (node (lf 18143619751945) (lf 106115288703129) (lf 62129453998121) (lf 123155772080156)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 140203907735783) (lf 106113677893777)) (node (lf 1384489) (lf 14430134419) (lf 17114833147) (lf 1384489)))) (node (node (node (lf 1335429) (lf 1400875) (lf 1794139) (lf 572024230804963390)) (node (lf 5570207763) (lf 3691405347) (lf 1876069) (lf 3211591)) (node (lf 88521223348365) (lf 1564735) (lf 7449960491) (lf 138550545711156)) (node (lf 1351717) (lf 128106595131529) (lf 9445818464106941382832) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 12839366271999406604316) (lf 141304358904001)) (node (lf 29139004465157) (lf 101716973625493) (lf 61029808365607) (lf 3244383)) (node (lf 10805829783) (lf 106115691372703) (lf 16175177963) (lf 1638472)) (node (lf 11342749829) (lf 14027432133) (lf 1859795) (lf 11342749829))) (node (node (lf 756688309946753156) (lf 35737416622121) (lf 140202833862875) (lf 3293443)) (node (lf 10256777031044749778962) (lf 9076653869361651925158) (lf 57731273498665) (lf 105563317338136)) (node (lf 53330676293657) (lf 35738154827808) (lf 62129856929895) (lf 138553498501216)) (node (lf 10847144907794660253730) (lf 123709085556937) (lf 17114783927) (lf 10847144907794660253730))) (node (node (lf 5435957257) (lf 11879653521) (lf 1153045214564941984) (lf 3244315)) (node (lf 720660063086346376) (lf 4228358187) (lf 128108608659625) (lf 100066832859176)) (node (lf 123705863905425) (lf 125907840344261) (lf 1080995317913796782) (lf 123705863905425)) (node (lf 468396903785332744) (lf 52232641372183) (lf 17114816731) (lf 468396903785332744)))) (node (node (node (lf 1409359877) (lf 15771984035) (lf 6376087635) (lf 141304358985919)) (node (lf 10134659219) (lf 12282405043) (lf 468429893160960036) (lf 3244363)) (node (lf 990879889489084556) (lf 8523358271) (lf 16846282987) (lf 1490998)) (node (lf 55528894308389) (lf 1044949476249747592) (lf 974899) (lf 55528894308389))) (node (node (lf 40134926016521) (lf 4228243495) (lf 139103322218701) (lf 141304224555201)) (node (lf 99516339626131) (lf 99517749035156) (lf 4353927054535982366758) (lf 3309923)) (node (lf 14966579355) (lf 140200551833775) (lf 139104396091621) (lf 1753174)) (node (lf 125905424130181) (lf 14832738501) (lf 2023543) (lf 125905424130181))) (node (node (lf 10537279629) (lf 62126769446953) (lf 140202699612375) (lf 3227913)) (node (lf 118208171548823) (lf 9076653868811560468630) (lf 7047274537) (lf 131951596797976)) (node (lf 106113677910173) (lf 141300197744801) (lf 69826572574767) (lf 138554572243056)) (node (lf 100617059377319) (lf 132506252353737) (lf 2056315) (lf 100617059377319))) (node (node (lf 9731940489) (lf 16174686353) (lf 1859683) (lf 3178789)) (node (lf 828750302635262088) (lf 549472143243821082) (lf 132506789388489) (lf 123156577386536)) (node (lf 8265006124671624773776) (lf 1630279) (lf 62129856946225) (lf 8265006124671624773776)) (node (lf 92919941079177) (lf 1108007568553951382) (lf 68727664771132) (lf 92919941079177)))) (node (node (node (lf 10000343173) (lf 15906250917) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 14161207443) (lf 12282388627) (lf 128108474179749) (lf 3178833)) (node (lf 2214846487) (lf 69823350956079) (lf 68727060930667) (lf 131953610063926)) (node (lf 10773348927598900822020) (lf 1794253) (lf 549504032302579762) (lf 10773348927598900822020))) (node (node (lf 92918464454789) (lf 12819243183) (lf 1135030266232520908) (lf 1157564758318907584)) (node (lf 99516339626117) (lf 531458844581576742) (lf 9076870068535266394278) (lf 3211631)) (node (lf 1318945) (lf 1144019871287656606) (lf 16980517101) (lf 1966192)) (node (lf 125906229436549) (lf 14832738445) (lf 974903) (lf 125906229436549))) (node (node (lf 148437157003280) (lf 11216124826914795094032) (lf 1144037465621479582) (lf 3244303)) (node (lf 118209782210711) (lf 106115288719529) (lf 7047258185) (lf 98966515908636)) (node (lf 123708011454623) (lf 141300197630113) (lf 13503584176538450182190) (lf 123708011454623)) (node (lf 127005875364007) (lf 1080987069898653840) (lf 1024123) (lf 127005875364007))) (node (node (lf 11879456905) (lf 132504104607889) (lf 7181492323) (lf 3309863)) (node (lf 6107127827) (lf 8389140541) (lf 1080992019110461640) (lf 100067638165556)) (node (lf 2617548835) (lf 14362935495) (lf 508966138500743216) (lf 2617548835)) (node (lf 128104447385737) (lf 6510272585) (lf 1153060609606910172) (lf 128104447385737))))) (node (node (node (node (lf 286739) (lf 8560118005452542083208) (lf 6510157849) (lf 2089087)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 15369789603) (lf 3178801)) (node (lf 18143888236565) (lf 68723839311925) (lf 7315742819) (lf 123157382692916)) (node (lf 11476967587) (lf 4899528713) (lf 9445818464107210014896) (lf 11476967587))) (node (node (lf 11074183301) (lf 129754184581260) (lf 68725987057741) (lf 141304359002337)) (node (lf 29139004465171) (lf 29140413874196) (lf 1062975421309026468) (lf 3342675)) (node (lf 4228112407) (lf 8523341871) (lf 13429734148749317144652) (lf 131954281152576)) (node (lf 15369281699) (lf 7315529805) (lf 2056419) (lf 15369281699))) (node (node (lf 110511187435657) (lf 12819226791) (lf 69825498701855) (lf 3252619)) (node (lf 30238650343447) (lf 100617327796375) (lf 1908841) (lf 3219847)) (node (lf 35736342732817) (lf 35738289143856) (lf 16980484301) (lf 126458199326806)) (node (lf 30239724216359) (lf 62128917192781) (lf 7986667575) (lf 30239724216359))) (node (node (lf 1187857) (lf 132503030849705) (lf 141302345490593) (lf 3211543)) (node (lf 88520954929289) (lf 101716973658265) (lf 7047028777) (lf 138548935098396)) (node (lf 123705863938193) (lf 9445602264933327044768) (lf 140203907735727) (lf 123705863938193)) (node (lf 26940786663461) (lf 14698569875) (lf 16980599019) (lf 26940786663461)))) (node (node (node (lf 1335443) (lf 1342130966160039970) (lf 6376104027) (lf 572024230268092478)) (node (lf 1812127763) (lf 3691405331) (lf 59930162520101) (lf 3227975)) (node (lf 121506572181645) (lf 4362592311) (lf 4501501009324950700074) (lf 139650057355316)) (node (lf 29139809902627) (lf 1044949476249747652) (lf 9445818463007429755056) (lf 29139809902627))) (node (node (lf 1122313) (lf 7449485359) (lf 139103322218715) (lf 141304358772929)) (node (lf 10182728842672787832836) (lf 101167217918116) (lf 4353927054535982596166) (lf 3277151)) (node (lf 12819112095) (lf 140200686117047) (lf 139104127639781) (lf 117661166649416)) (node (lf 15369314469) (lf 14832771277) (lf 1859763) (lf 15369314469))) (node (node (lf 900803498022609028) (lf 62125695688745) (lf 140202833862871) (lf 3326211)) (node (lf 100615582834835) (lf 9076653869361651925142) (lf 7584161895) (lf 109961363914776)) (node (lf 53330676293649) (lf 106115691389089) (lf 69826572574827) (lf 139653010145376)) (node (lf 10847144912193109418018) (lf 132505178579145) (lf 16577781975) (lf 10847144912193109418018))) (node (node (lf 3288604689) (lf 16174686377) (lf 9445746397716005126304) (lf 3326235)) (node (lf 828750302635278484) (lf 279256165601591322) (lf 132506789404873) (lf 109962437656616)) (node (lf 123708011454617) (lf 125907571875973) (lf 1144046262788374702) (lf 123708011454617)) (node (lf 468400752277372936) (lf 118211661586583) (lf 2072701) (lf 468400752277372936)))) (node (node (node (lf 2483101701) (lf 128654538793122) (lf 14967087323) (lf 140203773386943)) (node (lf 10403094675) (lf 12148170915) (lf 486445941139210276) (lf 3260747)) (node (lf 990878240020267148) (lf 35738356211759) (lf 9224444023324234498218) (lf 117659958689846)) (node (lf 55528088969221) (lf 745549) (lf 1007715) (lf 55528088969221))) (node (node (lf 40134926082057) (lf 7449468967) (lf 123709890863261) (lf 141303419248833)) (node (lf 86321931657349) (lf 101167217803412) (lf 131407277777063) (lf 3342691)) (node (lf 12819095703) (lf 140200551833759) (lf 132507057823949) (lf 1835104)) (node (lf 12148056197) (lf 15906480325) (lf 1040503) (lf 12148056197))) (node (node (lf 10537246853) (lf 62125695639569) (lf 140202699612319) (lf 3326217)) (node (lf 118209782161559) (lf 106115288719541) (lf 57731273269289) (lf 138548666662936)) (node (lf 123705863954589) (lf 106115288670369) (lf 69826438291503) (lf 139654889193596)) (node (lf 127005338443943) (lf 123709085524113) (lf 8523849851) (lf 127005338443943))) (node (node (lf 10805715085) (lf 106114751733905) (lf 6913040483) (lf 3227941)) (node (lf 1269787) (lf 549473242755448858) (lf 132506789388457) (lf 125355600674856)) (node (lf 8265006124671624741008) (lf 56630687899719) (lf 508967238281003088) (lf 8265006124671624741008)) (node (lf 128104447402149) (lf 1108003719927611542) (lf 563017030879117372) (lf 128104447402149)))) (node (node (node (lf 11074084997) (lf 96768433094796) (lf 16846119067) (lf 9445881521099197104318)) (node (lf 14161240211) (lf 1482805) (lf 1062977070778040516) (lf 3244369)) (node (lf 4228128799) (lf 69823350956063) (lf 68726792478821) (lf 138550679928886)) (node (lf 11342749859) (lf 1925325) (lf 2056439) (lf 11342749859))) (node (node (lf 92919001325701) (lf 16040468655) (lf 1008927827197264028) (lf 1157563658807279808)) (node (lf 702645114753925252) (lf 531458844581576726) (lf 8781695141208057757862) (lf 3285391)) (node (lf 35736342749213) (lf 1144019871287591070) (lf 16175177933) (lf 2064508)) (node (lf 1368103) (lf 15906480269) (lf 8523800679) (lf 1368103))) (node (node (lf 1302673) (lf 11879702697) (lf 1843297) (lf 3260687)) (node (lf 819742003801809042) (lf 106115288719513) (lf 7047258153) (lf 105563585773596)) (node (lf 88521223381137) (lf 869299194036617376) (lf 132507192090855) (lf 88521223381137)) (node (lf 819750800968704162) (lf 1080987069898621072) (lf 8523833451) (lf 819750800968704162))) (node (node (lf 14026940553) (lf 8855301943827497287824) (lf 6913024035) (lf 3326247)) (node (lf 10404368998033204142098) (lf 4094074909) (lf 1080992019110232232) (lf 105565196386356)) (node (lf 2885984291) (lf 15436677319) (lf 141303419363565) (lf 2885984291)) (node (lf 128104984289417) (lf 794711) (lf 140754468946156) (lf 128104984289417))))) (node (node (node (node (lf 141839281831940) (lf 8560118009301034123400) (lf 794649) (lf 572024230805094494)) (node (lf 1543675923) (lf 3557187603) (lf 15772475619) (lf 3260721)) (node (lf 51129505521691) (lf 68723839311901) (lf 7315742763) (lf 125356405981236)) (node (lf 11476983971) (lf 114912455614661) (lf 8892402629997261095088) (lf 11476983971))) (node (node (lf 13221666949) (lf 3288719403) (lf 68725987057693) (lf 141304359002305)) (node (lf 29139004497941) (lf 270245118056103956) (lf 1062977070777794724) (lf 3277149)) (node (lf 6375596055) (lf 8523341855) (lf 132507057873125) (lf 138551351017536)) (node (lf 125906229436579) (lf 6241755205) (lf 2056403) (lf 125906229436579))) (node (node (lf 110512261177481) (lf 16040452263) (lf 12913153249393756520478) (lf 3260675)) (node (lf 47832447000599) (lf 105015642742935) (lf 62129454243941) (lf 85772107743256)) (node (lf 53330676293661) (lf 35738289143840) (lf 9298240007368016167116) (lf 131955757547606)) (node (lf 56628540153895) (lf 62128917192721) (lf 17114783975) (lf 56628540153895))) (node (node (lf 2214731785) (lf 132504104607919) (lf 1153045214564942032) (lf 3277079)) (node (lf 88520954912905) (lf 106115288604825) (lf 132506789404901) (lf 139648446742556)) (node (lf 123708011454621) (lf 1153027619828400288) (lf 140203773485287) (lf 123708011454621)) (node (lf 26940786647049) (lf 1761367) (lf 16980599003) (lf 26940786647049)))) (node (node (node (lf 10872832132) (lf 11745452195) (lf 6241869907) (lf 572022031244836926)) (node (lf 5570224147) (lf 417827) (lf 486445941139456068) (lf 3342663)) (node (lf 720662262378037388) (lf 4362592303) (lf 16040960235) (lf 105565330604086)) (node (lf 55528894275619) (lf 8560226109437932765320) (lf 1007735) (lf 55528894275619))) (node (node (lf 22541666164741) (lf 4228243499) (lf 123709890977949) (lf 141304224686305)) (node (lf 86321931657363) (lf 101167217918100) (lf 4353927054535982596134) (lf 3318163)) (node (lf 14966595743) (lf 140200686117039) (lf 15906726117) (lf 131954818023496)) (node (lf 99517145063557) (lf 15906513101) (lf 1728691) (lf 99517145063557))) (node (node (lf 900812294115631236) (lf 62126769446959) (lf 123710025162911) (lf 3350935)) (node (lf 118207768879251) (lf 9076626847213796245654) (lf 62129454243881) (lf 1245208)) (node (lf 87046200935750735069642768) (lf 141300197744825) (lf 69826572574823) (lf 138553766936676)) (node (lf 100616656707747) (lf 132506252353741) (lf 16577781943) (lf 100616656707747))) (node (node (lf 5436088337) (lf 12953460881) (lf 1153045214564843680) (lf 3178785)) (node (lf 828746454143238280) (lf 549473243426603050) (lf 132506789404841) (lf 1376296)) (node (lf 123708011454609) (lf 125907840311429) (lf 1144045712696983726) (lf 123708011454609)) (node (lf 468400752277356552) (lf 1108007568553951430) (lf 68727664902236) (lf 468400752277356552)))) (node (node (node (lf 2483200005) (lf 11476967565) (lf 14832853203) (lf 9445881521099734106334)) (node (lf 14161191059) (lf 12148170899) (lf 130307497681093) (lf 3293515)) (node (lf 990879889489035404) (lf 35738356211743) (lf 1941613) (lf 123157516910646)) (node (lf 55528894275589) (lf 876635) (lf 1007667) (lf 55528894275589))) (node (node (lf 9740205143287027277828) (lf 7449600047) (lf 139103322218653) (lf 1157564759124345056)) (node (lf 99516339658901) (lf 1499191) (lf 131407143297191) (lf 3178861)) (node (lf 14966841503) (lf 864796144030826654) (lf 16175177957) (lf 1867876)) (node (lf 15369412773) (lf 13758931085) (lf 974951) (lf 15369412773))) (node (node (lf 13758603405) (lf 62126769446929) (lf 140202699579551) (lf 3162383)) (node (lf 100615985488019) (lf 101717107974313) (lf 7584161893) (lf 139648178307096)) (node (lf 106113677910169) (lf 141300197695665) (lf 13503521126143666995246) (lf 106113677910169)) (node (lf 127005875314855) (lf 132505178546321) (lf 8389615723) (lf 127005875314855))) (node (node (lf 14026940557) (lf 132504104607913) (lf 7181475939) (lf 3326245)) (node (lf 1946378259) (lf 4362575925) (lf 128108474212521) (lf 126455112319016)) (node (lf 8265006124671490523280) (lf 179226167279687) (lf 508967238281003056) (lf 8265006124671490523280)) (node (lf 97318121824393) (lf 1108007568553853078) (lf 68726725247036) (lf 97318121824393)))) (node (node (node (lf 13221568645) (lf 129754184630436) (lf 1810525) (lf 9445881518900173848766)) (node (lf 7748434236364146507923) (lf 33538661720085) (lf 1062977070778040484) (lf 3342673)) (node (lf 6375612447) (lf 4228309039) (lf 68727060930661) (lf 1572928)) (node (lf 99517145063587) (lf 1925339) (lf 2023651) (lf 99517145063587))) (node (node (lf 110511187370117) (lf 11745452199) (lf 1135028616763637916) (lf 3162371)) (node (lf 810731505810817156) (lf 531454995955236886) (lf 9076843046387410583718) (lf 3309935)) (node (lf 35736342749209) (lf 1144019320927797406) (lf 139104127590605) (lf 2080894)) (node (lf 25841275035683) (lf 8707854109071898083468) (lf 8523800663) (lf 25841275035683))) (node (node (lf 1433745) (lf 12953460911) (lf 6510223393) (lf 3293455)) (node (lf 1253401) (lf 101717107875993) (lf 7584161865) (lf 1277980)) (node (lf 106113677893785) (lf 1153027620231119024) (lf 140203907735787) (lf 106113677893785)) (node (lf 1035923583082487970) (lf 1522266157846519826) (lf 1040507) (lf 1035923583082487970))) (node (node (lf 11879587985) (lf 1466419) (lf 13060772241828668530722) (lf 3162411)) (node (lf 87421711769747) (lf 8389107765) (lf 1080992018976014504) (lf 109963242962996)) (node (lf 6644080675) (lf 15436792007) (lf 132507192107217) (lf 6644080675)) (node (lf 6789194545579406164104) (lf 712777) (lf 140754468946140) (lf 6789194545579406164104))))) (node (node (node (node (lf 1204357) (lf 8560118009301034107016) (lf 598041) (lf 572024230805094462)) (node (lf 1812111379) (lf 450611) (lf 15504007331) (lf 3350935)) (node (lf 86322065875085) (lf 68723570810909) (lf 7449960547) (lf 131953475846196)) (node (lf 8338730055520019054755) (lf 128107132035269) (lf 9445818464107209818288) (lf 8338730055520019054755))) (node (node (lf 13221798021) (lf 3288719399) (lf 68725718491165) (lf 141304358904033)) (node (lf 29138736029701) (lf 32988905898004) (lf 1892455) (lf 3211615)) (node (lf 6375858207) (lf 106115691372719) (lf 139104396091627) (lf 139650862661696)) (node (lf 12148088997) (lf 7315628109) (lf 2056371) (lf 12148088997))) (node (node (lf 110512261243017) (lf 1450033) (lf 123710025195735) (lf 3285391)) (node (lf 47832446984211) (lf 7010591510958326464662) (lf 7047274597) (lf 100065759117336)) (node (lf 35736342700049) (lf 35738289045536) (lf 1957999) (lf 138552827412566)) (node (lf 56628540137507) (lf 12396644407632368042000) (lf 17114783959) (lf 56628540137507))) (node (node (lf 3288473609) (lf 12953460905) (lf 1013431976714698912) (lf 3326231)) (node (lf 6789122479188201341064) (lf 833265998702641304) (lf 128108608659657) (lf 98967321215016)) (node (lf 106113677861009) (lf 55530236715013) (lf 140203773452463) (lf 106113677861009)) (node (lf 468400752277372964) (lf 47834326425623) (lf 17114816747) (lf 468400752277372964)))) (node (node (node (lf 1089541) (lf 15772016811) (lf 6241869851) (lf 141304358985967)) (node (lf 3025491222364862709779) (lf 417811) (lf 486445941139456036) (lf 3195211)) (node (lf 8117288054694580748428) (lf 4362592287) (lf 15906726115) (lf 109963377180726)) (node (lf 29139809902597) (lf 1044945627757707400) (lf 974947) (lf 29139809902597))) (node (node (lf 22541666230281) (lf 7449468971) (lf 139103053766813) (lf 141304224686273)) (node (lf 99516071190675) (lf 828761849185206420) (lf 4353900032388126785574) (lf 3342687)) (node (lf 10671579287) (lf 140200686117023) (lf 16980484331) (lf 138551887888456)) (node (lf 125906229469349) (lf 14027432077) (lf 1126035161941164210) (lf 125906229469349))) (node (node (lf 86321394720901) (lf 35737416572945) (lf 140202833862815) (lf 3178761)) (node (lf 100615985504407) (lf 9076653869361651826838) (lf 7047274569) (lf 117657945423896)) (node (lf 88521357631641) (lf 141300197744817) (lf 62129856897071) (lf 139653278580836)) (node (lf 127004935774371) (lf 132505178579089) (lf 16577650871) (lf 127004935774371))) (node (node (lf 5436219409) (lf 16174817457) (lf 1153045214430625952) (lf 3277089)) (node (lf 828750302635278472) (lf 549473243426603034) (lf 128108608430249) (lf 117659019165736)) (node (lf 8265006124671624773784) (lf 112163609419908) (lf 1974385) (lf 8265006124671624773784)) (node (lf 97318121824421) (lf 999917328870719638) (lf 68727664902204) (lf 97318121824421)))) (node (node (node (lf 4630814725) (lf 11879620749) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 10403111059) (lf 12282388643) (lf 130307766132933) (lf 3342667)) (node (lf 2214846491) (lf 69823350956087) (lf 62129722712165) (lf 125356540198966)) (node (lf 10773348921001831055364) (lf 181426532859980) (lf 811059) (lf 10773348921001831055364))) (node (node (lf 84122371432581) (lf 11879702695) (lf 139103053652125) (lf 1157564759124345024)) (node (lf 99516071190661) (lf 279253416822489110) (lf 9076870068535266394310) (lf 3309933)) (node (lf 8191210140627843104918) (lf 1144019871287656622) (lf 139104396091597) (lf 1884262)) (node (lf 15369281669) (lf 15906611405) (lf 974935) (lf 15369281669))) (node (node (lf 918820095555379332) (lf 11215908654132681310224) (lf 1008928926708973726) (lf 3211535)) (node (lf 118209782145171) (lf 101717107974297) (lf 62129454227497) (lf 92369446043676)) (node (lf 123705863954585) (lf 141300197695649) (lf 13503584177088541573166) (lf 123705863954585)) (node (lf 127005875298467) (lf 132506252353681) (lf 8389615707) (lf 127005875298467))) (node (node (lf 10805715081) (lf 132503030800529) (lf 6778806307) (lf 3227943)) (node (lf 6107144219) (lf 4362575901) (lf 132506789159081) (lf 138549740404776)) (node (lf 1335331) (lf 127008023060679) (lf 508967238012370992) (lf 1335331)) (node (lf 97318121808009) (lf 9076798001593970114710) (lf 141304224768221) (lf 97318121808009)))) (node (node (node (lf 11074117765) (lf 129754184630412) (lf 68725987057755) (lf 9408965512754617893054)) (node (lf 1220629) (lf 32988906012708) (lf 8707908163813707907236) (lf 3195219)) (node (lf 4228112411) (lf 4228309023) (lf 68727060930637) (lf 117660629778496)) (node (lf 125905424130211) (lf 15705260236) (lf 2023635) (lf 125905424130211))) (node (node (lf 110512261111941) (lf 12819226795) (lf 1826911) (lf 3195139)) (node (lf 1237015) (lf 531458844581478422) (lf 9076870068535266164902) (lf 3252619)) (node (lf 53330676293663) (lf 1581121) (lf 16980484325) (lf 123159664394326)) (node (lf 30239321546787) (lf 1712209) (lf 8523800631) (lf 30239321546787))) (node (node (lf 1433759) (lf 16174686383) (lf 123710025212065) (lf 3326223)) (node (lf 18143619768329) (lf 106115288703145) (lf 7584161833) (lf 117658213859356)) (node (lf 123705863938201) (lf 1153027620231119008) (lf 132507192090799) (lf 123705863938201)) (node (lf 1035927981531652258) (lf 14698602707) (lf 1007707) (lf 1035927981531652258))) (node (node (lf 14027071633) (lf 3691421747) (lf 15504023779) (lf 3244331)) (node (lf 119857371898002) (lf 8389107741) (lf 1925227) (lf 1474612)) (node (lf 2886000675) (lf 40136939708425) (lf 141303419314353) (lf 2886000675)) (node (lf 8560118009301034123428) (lf 712729) (lf 139105000063196) (lf 8560118009301034123428))))))
set_option maxRecDepth 524288 in
private def p2448948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195632a80588c93196402c40058c920012322c6450009192e325800491370b7444d48918b8a224224fc4e9093d1836263860c8fbf0a4c3ef4805850e20123d9c4f10f651f6614987d88f0b08f43c248e387a60182470c54d11bf11cc25648dd8c56236e225846891b3172c1bb84b690db0ddc436465b8cb6016246bc5770a8e187a46ac2850506063c32148d3818a0af231fc63f0009234617e829e919f00e40fe48cd8a9a181a465c2110439232628a88c78bb20bf42f748c5813e21923e0c07d0f8118f600281970c7a1b0433844b5896a0b42347c27104be0182342c321110919061088186867303ec00286410cd10cde19c805f066d15561cb85550d1e1b0c35c466f8d0a1aec33740d98b9e036416548c38b4e1862460c3b70772087a45fc3070be11446288861903a2169c16448bd81a60fba45dc5d30bd922e61d583b70b0d22de29a84a4916b0b9c1b248b38c5215842c1466d80b21954360866c9163159430b43f5838a153425843ef87de167c1fa48af8b960ddc1fa465b8d76196a456c27f0efd22ae2db85b90e2522a613f82b8914f14ec2c348a586120d82451c4eb0ac2162221ec101087922862ae85290b0d227e3f4806104ba0d823fbc7f70c31227620e87cc893f06ac23f849e91370b2c16480cf0fc9226618485470c0d225e20a841307d90e2e1d883ab07152256194832700c1224e184877e8f7709cc3dd45118b92186c30c85a70a220b240ea856886670cc419980608c3b034c0774137817e04da30dc61d0b36186a448c1d30ace12e2447c4f10935208601f8820911b174c2f8488388fe220a445c27506c51c5e2ce85c9093a1c5a444c0450409221e40082a0910b174c30446518d7e1942441c5c50ac212da3e2c2d90f8911661f983f507be1162440c26706b9039603b801901ca012a43fc5d910fb10942f8487b85be0aca34bc697072d21e60c884d703d921de14082f5054121d613f82bc90e7029443047bf859a0b2c12187be90e3176417c85f090df0b1c0f882ae8f9b0bf43e6486d808e0e3a435c47908f61d9a431c02b10c521a606180c10edd219e0c8876890cb0bf43bc4863837607aa2e1c0c50b860aea341c26d04ba018212bc2570d060162430c2fb0541195e32b805890bf178439e485d8322203a098c13101fd216e02a822090af071442b485985ee1e4a42bc287061616e415c485583aa0b22429c145069121460d782df0555213e0da82b0909b0ed4251484b89ca127206bc0d70599211e17b88469093169c15546918d220e5a423c141068904be06983f2812f025c097484581a60b2a421c15d02292106274849c907f091c1ad483d81c607f241dc5430c011a960e682c88d271a94323c3970c8e1a4a41cc05504450c760e1831d057120de11e8185042504be09780fe906b0dac25048338b26123a418c1b10406127425083b3003a0dba3c4c1570f1120be06982cc905b11fc2e5837709ce12f23bfc5c10efd20ae27481fe905313240e281e6904f071426981e8904b05d42fd83b10fdd208e28e85ee904306c41014661825a01f403040ab800a02ac31e86c10cc1207e2938580903b0f7c1f6481b819e018240cc1390689098e1318060902f15840ea84b88f9f17843e7426584f20994030481587aa0182409c07d04760182408c0d306ee0fca407c28105ea0a7a306c473091d14de1be84ef06f1141e2e985ee82eb18042fe85270a6e1fb20b7c16f00b605d2246c5010a0e1232305c60d0b1a182a406c5dd05d9202e2c885950c11202639c88078c5a1cca3fcc2670ff120162df83210575200e31687b4900316542f847978c4a1e5a1fbc37707ed1ffe34783968ffb112c2e386188ff70c8439347f9833607f23fbc5a507e10a9614082fb05491fd622086088fe7173c38047f1879211ba3f7c5e30fdb17941cf47eb85020a8a3f4c32d065e01823f3c2050302081a3f2c1d100c11f8e0cf82028fc311fc24d47df83420ac23eec1b50fb714fc24e47d983420aaa3ebc53109391f561d983b10bf11f4e0ea82028fa317842fc47cf8ac2185a3e6c5d90be112d625a861e8f97073414b82cc8f930cac2e486168f8f11cc26384908f8b07443dec7bd064e1f0e2d082ce8f8308e43dfc12b00c11ef619382c68f77098403047b9833a0aaa3dbc29305551ed629c85fa8f6714d413783d10c66162a3d8c3050be91ebe2e383f08f5b0a543d5c0af05591ea613381a705be07f23d3c26704d61c8a3d2c53f0bf51e8e2d385fe8f430f44237479f8c461c823cec2750b111e6e19086088a9f153c2a4879980b20e5c32b86c30d1d1e5e2f085fa8f2b11fc27484b88f2705041a44791838a12b23c7c53504e2088c03a858a8f1b0ffc395478b8a2a17ba3c4c16900c11e1e2e084ad0b2e0af232fc41d0bd9193602c864d0cbd1e160c281de8f0709bc1b0478182b205b4030477f838a0ae23bec535036a12723acc5c10eb11dee0c8829e8ef30a0415041838446087c0c182128eef05241a2477580a2088a3b9c14506891dc616f835c8edf001402c863f0d86195a321c0050c83190c320476d85020a7a3b5c27f05411da613f82a28ecf00141cb86410d7e1a423b2c2e506c91d8e2ec876185f217ba3afc05904b21a0e32a86c10d051d760d382aa8eb7058c0a980608eb30714256859705711d5e1fd84010e551d5639883fb0e65) (ReplayFast.packedGroup 6 0x15742f747f185fa176447c800488ef0d7c1b2826d0fd10ffe47986fe805b00b43664117861e045c1a2402d83260fdc01683ff08ed0aa615482228abb176428282ed06121e0a1ffc5d9080e10141ff87290e661cc43f8846f08d223741e9843f089a111c39e8061073e16cc30288850a8e153419087370e221734242837703b21302016c19307ee1c7401684778e72101c3ff428d851a11da016c25105f224e43fa802c822f045c177450b8456155218ec2870639023e14380c3011d09262ae85e70c2908b612483190685064e36683f703261bfc285800585fa0a042ec8865053e1f342f780a1014e062c1d380050c861a04348840f05e20bbc116820a91e71c7432ec2fd0502248449285df10ca0a7c32b80a1014e20e2285c2fd050217641ca850b0e3a23e439c86330c521ccc39e85b30a0e219414f85010a060284053818b0c9718142cc864b08821972285c2fd0bb223cc39989110e72189c39e850b0a02141a488c2fd120f176447cc5190bdd23ce140814905420d2405080a7049e0924492829f10b3195c41cc18b0c7d064e1fb81930e7220e4319893a9073176438e82f9124224942ef85ef0be219341d388390d2e107c20587330c4e1cf42d98311110920e638e82f90bb217bc280850b0fdb1cf4313893a8d6f0c8430342f386420bca342c523072e1ada2efc24f028e0d22285c5b30622181a0c9c3f70bbe1c740c985d90bde147439a81b50a2a17c434284250e6618ac39e840707fe1ca439884a90a1623fc39b46858bb217bc28e87350a32147c2f886990e2216e42028733085218ac20586850e791a4e12385748327064c39a871d0d321c442dc8287080a1ccc315873d100a0c8406288ff05721cc439b81bb105a119e203872885d3152c303419385fe1c742ec851d080a1ccc315873d0b6622ec17483ff0e62142c304843f0816119c21483bf074a15e424982530325142e18483210e220b4c148835b01b21a0a214c69308510ba623a854b0a160ba4303469b816202e4006469985a60a4447e45df8ade17ac19f863b0c6e116c301802c895311fc273849c805b0a6c17c8251067e15bc2ec8823125221641a487350dba051c1a189210bde17c418586490cae145428f85190e2219cc34f82910812103401681b50562250405880b9090200340bb82110332061c0dd801287ef0704376439386120d12147c5cb07ed08ce1b2891106bd07b60a3864883831fb439d41bd83da05e40f540f9839607aa06fc18903d9023e18f82ba805b177c1ca839304a223e40f381ed005a00bc0e08577078e1a6c34c8655061a06f41a3892f0c86037c14780f9011d070611980590c921af42ac85b5095207042cc828f0c851fb636687ed11c91ffe20287290f431e8439947ed8ffe136c27184d109be1cd439487370e7214c423f890b120e1fb42ff47ff927a1cf441c86ff0ffe1ce4404862f0e3a0c4417a87768fff1bfc39e87ff0622239e12882f5068520e649e873d053624fc2ff85e30bca0e7c4738739101218bc38e83110292211c1a386dd048e015441c811503660aa447948e78e7a17fc2f185e50ffe15bc19f831112821b740a088e692830e7c02a8115022202c405c80ff001a017c02d827b126124fe49e873d0a2a14e439c893f0fff1c74318893a832706240c987ff126a1c4249fc5b30bba0cfc18882510c7218242bc843f077e119a49ec6231277101439945f98a6217e249cc251126f05241a4493585220b4c155493385ee1dca498c1a110720e7a009c1e7002607aa497c1ed01c20d1a496c22b0c0d24ae14882d305591e7e31286310e951c9e3cf872692530c3c09e88e6924f091c0f34925827a248e1878344924309241868342923f14fc2ff490d895207aa092c5dd024a243248ec11b023a182248dc5dd0646154430349198a8e12e248bc1b305652456188860892270c4447f491186520992487c54d0b76181205ec0930179145e28b8475091d0d36166834d05a124361928608911f0da4447490b86d2139c24d490980be016c13d49078bc614ac2ff48478622211a482c36506be0ca43414879806621e218dc319063619222dec5dd062216f2481c50d0ad124062ee85bc91ff177446648fd836a0aaa3fac311068516f62de87f4919b16ec46648fb8b8207142648473095d23e601984e103d923de2a188f58a5e0e7a479c6ff0fb20034478c29501620ab2477c43f06e20fba476c50911d70014340820a91d316a41f648e784a20d1a3ffc3210b7e0a1c40287ff057123962fe86010bc617942a1839e8fff070c3ff48698d561112334c66901f51ffe0df88688767128424e83b306dd1e362df82b88d9717142b284b68d87093428c87988d83099c172835a8d7f1afc3c686ca8d7f0ff420386ce8d770fbc1f885cb06f51ace02183d501051ac614182850c851ab601c808288ef11dc2cc44bf84fe0aea25dc4bb0b3a12fa351c02100ad1a86294839e8d0f00941b7464b8d0e192a33dc6870cf519d634386748cd71a1c33546678d0e199a329c6870ca50e5e356839680b31ab402c40058d5a0012322c6bb0c890f7635f83dc8cef1afc33b46738d7e19ca345c6bf0d15196636186588d3f1b0c3ff463f8d8618fa32ac6c10ca919f6360867c88fb1ac423e46958d6611f21eec6a107b9197635183dc8cb31a7c1ee43978d2a0e5a02cc65d00b1)) (q (ReplayFast.packedGroup 6 0x67e128834880f313a423f819f104201e203dc07b010208121abc09f05450d461ab8351059527f6010884d06dd135e26b848e93f70c041e249f9923e1cd24fbc53f0e8127d618882f5068927ce12a834693e301a42bb49ef84aa0d224f6c5dd05dd076e0d681da93d70bbc1a181170be2103c41849e98b3211ec0cb476f82f21dba4f3c30b0685279605c80530225278e28f84270be925e60ae835a8d631ac415341cb92f2072a4f0c0b513a5277e09c800583c200120edc0b7056506160c281da93bb06bc3eb49db81960b324e9c29113a521162e7884493b310d43004933861624ca3b9c3010ee5275e01a86518ca219224eac3090eed274e16b82ac856f071415b49bb835226ea43dc1a710f50f9e2cc83e7095d036e2e380da93a306440f449cf810a0af2060c28b01820af23c6c2870f19273621b89cb885e0e7a4e4c139068d0afe05a82b2856f0afc2c882b6847708ec2b549c78a5a15041cf49c58bf60edc2fe47a38f460ac23c6c3210f191ac605486b0938714fc2f285fe93830d5c00249bf83121db24dec20d04350aa62c483ad0b05041e08382a89377014c11149b986ca0d7c13c87e8936f149424e41a1834200324dac5270bf5253e181894e9367165414f49b18a42108c2fa418782660b240c3823f067526be0c7818b0c8526b616d82ca8cdb19b40a649ab84fe17040e282bc933f158c2c1491983762462350c53b0d412516172804101cd20462e78810906309544a243d983620f620e0c1e103812086410883090ff0bfc43f4873850221ca465c52d1195233e13488ce807f13d401f499789ea265a4c7c629131d25ae2e4899e92cf171c4b3412f8b9e04ba425c47f1095140e14a8502921711fc485488f8a66223a06bc5cf01ad1e7e298896a8e4f1e7c39349a98c5e05d2365c4850d951a8e1da86a29197068c46549a7835a0aba41cc52f0bf51246150829f015220e21b3c367032a12422cec59d09390f6627a836b007e0f64252498983aa1734453427384e626224d2c53f0445233e0d488ce904313d441048a789d2229a4a1c309120101e603c804b0405077e21b86008033002400c8943004a081c250823708fe077a4d1c97d12a904ce1668133059126861b2835d065a228a4cfc1d106620b224cec1ff0036081201cc2690072266e0d482068d4b0a5c35245f38bb217ca01fc03f06d60e324ccc5bb0632154c3034997807e26560d8820687b30eb41ec49938ba623323dcc2930f71264628e850691ff0c8447f498f865a158c30b44c58a3a11cc262848e91c316ec470498d8532225403080d50595262e023820693130114103434182960d04176817b044a1dba412c531104a17ec2d184a2917f174c21288be930f0a5c0eb82cc809b0134077498581d60064077407983fe01e41014983814a1b3206bc29901ad067e0d8819f0019260618187c384a20d0a163c7c3058d090e11f8243030d25fe29f8796909b0eec42647b7834a1eda3d5c29505c21eaa4bec5d50a3617ba167c2e504e6098444a8061019e0b3a4bdc425060e029444349578b8a25ea4a4c42112ad200618382a7053e028c05485950506200432185ef0842109c4a447f18b9a1fc24bdc567065a185a3e9c2dd0fa504a6078812901d925e633b864892ef08ac11384ac92eb0b342d687ae8f9f18842e287ce92db06340ca86b112d925ce05182a092e30a7c2cb849092df0634321496d8542028c31f496b89ca1f821ffc4e507fd228e0b088a292d309d416f81fe9147054403048159146259440a48c3865617241af835d1186204a441c4e51105259e22586270c2925962b085c50c2a04d430b496384fe0a7a4b0c26b0b05257e13f85c28d87095428f86c292bb09bc29a849b093a162c0db83a906dd036e22583ed07de16941f080db026618624adc5bf097a06ec4544959883e255e2eb85f092ab17c42f783a7083e1a424a9c24f02960d224a8c13901cd253e153829f014e1ac24a6c6570c9218fc35880a10541230e094812d1185252e0b08151127f225449f49498a361a424a3c4d70322079a4a2c24d0d861e642ea85ee91ab0a9c46a82a092870064011820291c313144704941883a17c2461c8c3059524fe341835c88b323342c984aa81b30fbc1f984590b5a04d406c493986e612c2488c911093524be1b386b0925302fc1f7456d8b16160411d856c9223009c1b748f982c223ce139836491c717942fe48dd834606dc00648a788fe12f23ebc4f30fad191615e82b90c8a048c33280c884ef18fc344837484c709dc1314859831e21623ffc46908de113c47147f58b2a181a3f8c2db112a1ece16482cb03b2206a3c9c29105ae0b323bac297079f0a64006428985120a2c31f427184e20f3c453466b862e16fc304465d84de0d92325c24503b515760da88b68a9f120c3be40fb85da0bbc28280fb0cd61a5a281c0b105610f161288792878715e42ba83c50786153a261c32112010f8e14383210efd00b61f182950b5d001601684df09c6136c1fb84c30d9a1bfc39a87290e72001439987b311e5001617e82810bb2157439e85b3111a0a8420f80050142029c14f85ef03161404281864a8abb197438e85d905fa0a04314855c898700b426f84d109b6130c39a87390e6e0ffe23f877c832709b43ba402d8d9a00b41fb85d903260ffc37f828105fa1fc439c855d800a) (ReplayFast.packedGroup 6 0x131c25745578d72155a3edc19b0fa707f419dc25b04d2018202ec12b00ba0cea36cc2f705ea1b623e4c03b029e096c0d483d983a207f2027c36b009e0f641318996835b0acc0cec19d035a00323dec0b7055d053e01d80b302b6039c0a7806081c30a0417a82a1053e005417a82810622177417789f501c20d0a0adc04102b6039a3d7c14f14351cfe04f89508e571f94163470f85ae274c378c0af016e1f6400646e186860d14127866c8d8f1bc438786e1060216f4358822d0d8d1c3e37880dd02021c3a38ac0650cd91c3e2ee828105ea27d449081170cda0c4403583428e03177430446e9815e1b3e05b800c8d970c1443e46c78d8e0d241a2824f06351b1e09d81430c911ac64d785b08b7b0a144b945b18d620a7a228c3b108a112ee25d86ec8b23014c006458d8b7a1c0225dc2810bba0c444fa880f10ee0bbc1a1818f01c112862e6898688a31e7c298836f004e212a1b3c0ad068302cc006418785aa07541488487033a061a06dc4871275006e2da87370b721c4400d8a0d0b6212840ea88790896289c06982dd12e9006e2dc83670942075400d85b1144e034c16e8a2501ae0b3414b872a80370d0400d8a0d0b6e036c2c685b10d9e1d1c37782dd03aa114419582c9133a169c2c788e710461d02228c5b700361bbc0ea83410e8e036c3678a0d0b1a16c438f83030f5e0de445384bb0e810d061a085b906cf16c450688ab00361ba406d86c706ce1c3c200871486cf0ddc02384ef10da1b2c1c883a9073e114440e4341941a289c1d68a27141a16c41a080d306ce128416e81d501ae0b3414b85908e570b740ea8a0d0b23003446783328b1f16ac0ea88210ee9128600d86ec86cf289c1a0801b01a628943764341944e17ac00d8a0d0b6e163c2c685910e3e1cfc37784a10e8a0d9c18482f50eb61d0426a87af06821caa3d7c04709de1f4c3c4c189101d1d6e23f84e90fb50d9e2db801b0dde075416e8a0d0b62289435280cb019e00344678a1886830a841778343068a0a7c1b380e1810e0d0200dc5b90e22289c00d8a0d0b620cac16d80e110f2034c4d682c70f7a169c2d681bb0f92204450785910542027c073802b107e07aa070c967141a006c2dc80e10e220eb616d89fa81c30384506801b0c4a17842dc80db0b621b1c19583ad0eb627141cf40e1941a006c31285e10b6e036c45586cf05b61ffa00dc71d0b72289c3c4801b01c21c421f7c3090f8503862d88a0d10f2112c06987af07de16b42d280e1096a0c2439d89810e711e2600d8a27141a16c42f0862313fe112c30a85650ace1e2446d842b08620e7a4ffc01b05ea16dc4ff8a150e8127fe506862313fd006e00d871c942b064450a401b80360bd42c8877a870b18841c2401b944e21e439985b90e22283400d8a2988021ca200dc3771022139c41686cb03ae006a513c0db0d991ef616d8a1f03b21ef2512c2dd03aa0b1a167c1d5059d1d6e2f4875a9163179c4584a2383aa0b3c1024a21836e128a50fc16702aa01824b0c4ed12c1156628085588fb706ac3ed4a1d862609341a14a1b82b6018250cc1d50fc601842d585378ace14da50bc5810102160a1c2c8830a621e7c1bc8385142528562c8829e9277075c25e47e38666226a0b8c1cd0fc5013e0d8804f0051017602e8170806f02cc01b80f08f670ccc3d94341827e0d02474c04300c1208627488208f8300ec4c280ed0f82008c0fe450b8a02142a3adc4510c31036e06d85b50e6d036e3ad8a0d01b6075449d85b110f2112c47484668a6f130429b84b88977208c3a284ed0ac212ea474c4ef06ee23a425e49fb8c4a17843ff499d85fa1d1a4b3c2fd0e75250638e83030e751b6e17a82fb0db523be17a871c902b02fc47747fd8a56128a3c0c1d5133a1dd2250c4ed0ac216dc455874703aa178431087cf09762594198837904c620521c6c3e10b5d036e1c6889d01b62834250832b0eb716e438844a18b6a1cdc49d80db141a18ac43c844b0c36159c3c088da875b179c3ad438d9276036c506838d0bc21cea1c6c62b0b7221e43fe832b0e21006e1bb84e708fe0f7c1f0800d073e0dac48583ad0942006c1c648e78b6e22ac3a287c98c5215843e4475b8aca1f223a1c4830b5d03862b0896681b71bb438e893b141a036c070830311ce1ce43ad87428ef71dec39a475b8896189c2dc85b50e6e1c442b089670c36179c2f4833304e20e7a3a1c5b70b6a16443a1875a91cf0c0c2c687390c4e0f4443c844b128211923adc77b0e81038606d893b141a038439d85b50b62178443c844b0eb521e62db87308eb7185439b85610e711d0e1bc874311061d12070c6230c4e1d4206dc5b90b6a164412884df01b60c0c4c083490542177c14f811b01c2062c0f582310395036e12885b71276283406d875b10f2178431187310ffa0c2447348798e9a21e4397475b8e76188c50040db93f616dc2da893b141a037450a8a170e621cdc31185e10ffa116c1bb80db06621b74504875a942f16443a682f50ef5285639d87370c461784398844b0ffa0ddc457882d058a036a509c56109d61602508c85d0e69283e27184df0e5928362d9873c94170ccc30c861708aa230e2b180608fff230c3e4475b8eb61ffa504c733086a1b723a5c74b086a1b924e5c5fd0a5e272a503c3090c31281623f81ab0941280e2b084b894031cec4ffc5e10f49))) (q (q (ReplayFast.packedGroup 6 0x1c8614882d5134d16de17c85d913d512be2db8373099e12ba37ac0890b31170e143830b0b851bce3c989cb0bf51b8e06287468daf14b43dc46c78a3a1cd2353c6910bae2552337c19512dd060e0c1805100c1135e2c984d680f71584276826300f616222fbc5c900c20ccc2b3861688a7114c30c44ab8c9212ac3af45518f7e1b5a249c819000908b63ea853d0fc1057e3108174829b132c26f84dd09aa1bd437584430de5047637184330e91037e05c81b90561036629085f480430ed401040d592221272027c33f0d9a035437681db0dfe23bc11686dd009e036421a845b01be1ce4404817481bf08b4027831108b616cc1a1824d0239036606a86ed045a1b74366833f01b2250436340d98e76174c06a822d0622013c22d85510b66053206ac33f0bee035447786fe81ab08b436e804f01aa10d439a85b309b61b340af831108b6278405a87110fbe045424980d900a609442ee800d068e2474281871501bd17de06a822d0dba0c44027845b0686094439c880911bd03562d9804f045a0c4422d873b0ba60352116c6cd062208b417b86ed0e6a076c37f85c10b660d0c1a28143027617da330c0cb001915462d987e4845b1cd4188804f045a1cec2a8849388b61ce440488030fea1fba116c4930ba60c142f7897d068a08b44a4852102761e6212cc2d70e4105363038343068a08ac035891d04b219bc0a6404f8b66180c19f804f0d9905060a086608a17141c44683a70816142a255c30311a911e628084790955196622286590d4d248e0528876877316fc1dc43a580360e9246ac94f135e028446a4919849a07b248bc2b305560a4c34d48f7890226da127c24f1075036e23f84e51096126c06d88e7804e003246fc53913b1236e1d380fa855f02dc0dc82ae81ab0be406a47dd93920fda0bfc2870bba05fc3c6455184a20bdc1a140d98aa2070c06c4701830e15da08ec11d0e011c863ee82aa823b0d141a1806b0239089e14e82268b830c04390458d8b821632460c5cd118113262e084c88fc717243f144b58b9212d2460c2d9144516ee0f089c0868316ec1a044598b7611622a9c5c9141500660d88018899313242a942cf8b9a0b3a3d9c5cd0f6521d600d8874917318a44dc409d85320272458c4e9140922ae21789c29153059c4a244bf803612fa453c01b115121f62e288b081b7173406d487985c20afa0c2c23d030921b602081fc90b30a14150485589be07aa1d1c5750aee0e8c1e3483f84aa20ee0a18348905f11ec2cc4821828e27ca3f2c5d30c0e1f942f740d581aa1822405c5cf105d1ff64e3849c8e430d0c1a28255049a1c823fac4311075047608e866c83db04f40f640f9837a03e23f2c571068505fe176817f03911b86029810e81fb00cc0f540d5845a0d1408e86e0813b035407e809c8fbb1eb40d047c18ba6181a0d9c5cd10a906860d981a087731e3448c86068217042c21789cd11ee0844110402180420dba120c8c1077222e412081828d3b10dc34e42ad85220b5415647bf85220b543ae45f78bba24b43af41c18bee0702256c23109591a7629e85fe8ca7194c34e44518bf211443cf47b9890212723c9c4370edf150c2ff43a58e66013c3aa42b7874a0ada3aac4050d99089e00a84bf010a089a027c04f0e79089e1a18345115201ac113876e8e4304ec2d844598a9a1162027c04f0e651c0e14a80af055d1bc624087fc8b63195c324896d0b611b1e0d686fe809f013c38e81db01c21bfa0edc2e30f721eb40ed800c835b0b8c05a88f10359013e02787328cc30c141a244a586d612921a0c54d0681192e05b89168b1b071426884b10f0e0dc4494404f809e1c722a9c1c511bd03663fa82b8809f1d54376804f01ba0f9406c83170bba201430480bf087e22bc51440d981b21cda25dc0130069013e02787108927093c0a183468887139c23f87dc871f0be412889e6856f0e9c2494289897a12dc0c0864a830f01b433640eb83761e3206cc4d1062e07143bf82b70eb20a2c40585530886032433186650512196c1278012809f013c39e40779242216202ec13f1245013e02784bb00ba00ec03b85cd03aa1e4c0658187001901de07584bb05ba0174023837b01b10176027805d00ee1d5202ec05d01d7173c3aa405d89760b74027805d01d61d521a0c4ad0b26243a075c2dd01a603ac3e586ce81b303643aa405d815e032c076404f8e661c7425d804f0b1a07542e682dd01a6035c51287cb0f820032027c04f0b9e1632027c58d09760b741a080d30d8e011c077805d0376013c06c83710fca1cda02ec05d058d0d0625d86c7008e0b7438183410b19013e25d804f0d8e19841be838f07f61d021c7c04705ba13d40b88391071e0dac0068775019603bc03f87be8cc31cd416e804701a603bc02e82dd008e034c07782cb058e16b43ba81d107e219844cb404f89761b1c02780e10e090d0616e80d301d61f2c1a0404f85ba011c38184f502e2003437880b306fa04a40274703819602b407646f186ce03aa363c4bb05ba0dec06c858d81c21632358c4810a25036606980d889771c3c25d87030d8e1c8203bc2d70522034c03b84a10dd112ee38e86f10d6212ea378c9d309751ac616b86f08b7b16f4358481d83221a12075c5cf01a6036403b80ed06f600f43ba40778b9e034c07680eb00ee1efa25dc6ff11de12ea3f2c4730d73) (ReplayFast.packedGroup 6 0x10e231cc45b0c7118ee22d863a87b7116c1ed416f88b605ba22bc45b08ad11b6236873288d711ac399446988d21cca232c4650e6511be237873282d305a4399416d82da1cca0a9c1530e65055e0ab873282b305643994447888e1cca216c42d0e6510ae215873282d705ac39943d787ae1cca230c4610e650f4e1e9873287a30f44399445f88be1cca226c44d0e65118e2318732889f113c399444988921cca225c44b0e650f361e68732886710cc399443188621cca1e4c3c90e65189e313873282c7058c3994435886a1cca319c6330e65188e31187328c5718ac399416582ca1cca318c6310e6518b62ad881e874b188431683a48f8f14f448544bd8b960ddc25e43b986420ee21e5c3cb13650dfe3e3882706fe23ea26bc51d09ae17b2505c2f9054d2816170864a94070c0c08c48b984de0b8431488b893ff0bfc2f8483d943e074441e87c48ee3099c3b844538bd2114a4dec8a3021226f208cc27f0036258c15081190575262e27b898a93b70a644ed49fb9062203a141c0a5060a0a842ca82830bdd27d62a384c08407073c10149f389ea20d23d3c2870f4d22e645c835d02ce1fa2454c7af01cd21be14882d70f8a22a450f889510de039a460c4ef008e23024f5c5a713591f96272847f0fc927662e285610c2d275e23f85ae93a7033c02649c39386055413240cd86ee03324e8c2f713cd14c6298884a855f0b5c14882ae939b158430a49cb89062772229c7e908a601824e4c19112ef0a0417d829e866b11cc00d813b0b620c344bb834282770c3c09d83448473185c30a8583142e04d411c83330669270e119835d064e287a119c2db0465252e4a58904897f02fc25f434f85ca0d3c3dd89c1819e0b1a4dcc54d00361ada49dc2dd0365089e40d814e8233046411348998a7e1e940ef88ab127520a644c82c880cf071413f801b057a22b4091882913a208a403389d68f571eac00642d18b9a0b42481c77501a60b6c4c246c78d8e1ce2438c41d10e11cde2b1832d0c3514de29b8736894b129439b420384061cda3a4c7490e6d1f963f28736894f129c481407b80f61cda2fbc5f70e6d08b6116873687730ee439b40db81b61cda0d9c1b30e6d26264c487368eb71d6c39b445188a21cda144c2890e6d110e22187368943128439b42cf859e1cda3d9c7b30e6d1e563ca87368b1f163c39b47818f021cda4b0c9610e6d26de5128736896b12d439b487d90fa1cda4d9ca130e6d0e161c28736916322c439b48c191821cda457c8af0e6d01e603c8736851f0a3c39b481190221cda4abc9570e6d0ffe1ff87368adb129c2b6495b92b61cda46cc8d90e6d1f863f087369097212c39b47cf8f9e1cda3cfc79f0e6d25964b287369107220c39b47f18fe21cda485c90b0e6d12a62548736916722cc39b489191221cda24fc49f0e6d20ae4158736905b20b439b41d983b21cda0e9c1d30e6d073e0e7873683af075c39b437786ee1cda259c4b30e6d159e2b387368acb159439b455b8ab61cda243c4870e6d07560ea87368b8b171439b45cb8b961cda276c4ed0e6d13a6274873689df13bc39b45cd8b9a1cda273c4e70e6d13ae27587368f0b129c3c241dd894e07722b4c4a70ad113062608736897312e439b44bd897a1cda25bc4b70e6d15862b08736890b121439b447f88fe1cda1bec4a706f913e625384f886f7129c1bd44e589ca1cda27dc4a709f514962928580933f09d4279858a85cf0d841af826705cd046608c8344910f0314402486184fe218239fc3450e7e21da049c09302610a9e4a48907054d108612f899e854f278c2de86908507029428d852110820a841538283032a1d9c2108886934f21dc4078995862208ba4c3c04701a618743e28a1e82f317740bc486385b60d6c1238683019e039c43182c6845f177411749738bc225ca4c0c01b05021f3417e85d91222108c20f89070b320e5c0be847c92eb011c172820692e718942fe496f807626524b6c28105e101de4a9807692a30c14412494f85c216ea4a2c5d7083e17b23cdc5b90bba1e6a49dc5e3073d24b63d581a18fb204160d081049253171c30b41c18bd6070246dc36506be0ca43dd486d85ba0a5c0e6886d0fc51b3e16e80cb0532056c3f141058d9e0aca045c5d905f20c2c14385b905760bbc08b83450bde17c4045840f020a236a48cc3070ed5244614088d091db1494299839e91bf19bc4a7431b86360d1448c834291ab18bc2fd484181422162101c04709de080a418c2fd0bb20a0400d87cd12fa17bc1d38429091620362068598894b11fc42043f389ea1292098c41902610ae612582530cb503361f080cd07e501364c2804c81930af415c8123019108be1178015101a0bbc303850902f6021c4754179845e005419088050f1a2034303808502f223b2412ca1d13c6206418a86f49033241c4a489e30f3220c441d40318062205e12981ea8d6f177435b47a78bb21662269c1890f4e081a07ec4d301f9200e129824b0f310f561ea85888e2b0c4417c850b8ba616cc44286070686141c2b8850a88f3046c38a43258bde17c41d384790d09048619282ef024218223fac62f10491bd64a48343068a04ec418432380360a042ec880f10ca21fc2f78195031a02ac24586f4845f0c8c176822f0c0d1f962e28a028fab26cc2f747b9839a1f6a3a4c5c909da205a29bc1d30a6d)) (q (ReplayFast.packedGroup 6 0x1cd426a85eb024a0b7c3768005114605941a981510696251421183c310fa11d42a2823d0776086a1e1c4c90786152440144758b8a255c2b385a30c3612e4260845706ee13f2115c735002e1ce43b1871d0e7a08ac17f86dd01ca1c4419c86cd1176107423a891705be1bb4002840502c911d626a86b70a961e6c2058189056e1014214433985c221e40ae821906c908ae4c8873c824b0e641ce8544802f005c38886a108121764092873d0bd21ffc0e1c7610e3905062f4887f028211245034125824a0bfc28341258dba039438e82f9062208aa072c2d31295005e35084090ade1cd42ec80e50dda16e426d808b0e3a12ac39e83e30a0e1e3417f81c3037e1b7440286b70bda049420e80170aaa108c15b8165031221e40024017850e11d4284848d0b32123c1798017011a0ce2255c08b0e3a16e414386a10bb217a445c86cd095621fc36e85ed083a0014451898f12ae171c0e288d30e6112ae35084490c5a05b41eb85f281cb039439e85f904d6176443f85ef0dba12ac16f89a08bf31a8422485f901161c7431a862c8abf172c1bb889681cb09ac0d3878d0a0e06ec25589690f520b7c43d84f701ca0d92191c1c509a203143c3415f8b6622120a4c68f0b0d03ee0ac816d00c1028617a8409067e1ce40508311124608ac36e873b085e157a050c4090e721cf42f4815f0e6a01dc22487390e6a14d417a8281124a21cc4208877101e28040c485d90be2231c1d3811f01f61bb4184830b09e61c5c30c407785ea0a040a482a1014228044928345101e01dc1858322850717a41ab89d913aa11220afc0dd0e721d540af842b085a1cec14186dc82bf0bd4140829f10e6057c418873a8abf1cec29c86010e7508ae2e9871d0a0e17c41d385d30b660d141a1806b0c0e2474280822b0f31149e1e683d700c20e7c2af85270b051e8e1eb846c8f130b841ae46bf82d6057443f86dc8d0b05941b0463582da17ce31a86dd0c6611ac215873b083a145417f85f28c6b0594216846a8c5b1fa4319826f06c214ee137863302b201842b186350892118445085870a760e7a124c61b0b920ccc30a824904e217a41cf423f847e01822fcc6270afa0f5c30d87e90b5f1d8c38e459b89ee20f22c4c5c708961862191c7110dda09ac0c483230eaa14162e4886d05ba081c01d8041001a0ccc14c889a86471bb418184f30e6a1014191411f802a062c40e850512da0bb408f8087067115fe227861304c61622142c01b0cde122c142859901120a822adc5cd0afd12ae17c871c88a3006c18184ab009e0c4422844ab8606223424485d30036245418185d3081617bc24cc3a70b3511462e98343068a01ac115891d095508b638e845101ba013c272831104591146366871d08a21c5439d44518e3a201c0ba8847141108b622883d1093208b2228c4510e76126624c850a88a300944038450845b1cec0128807045a156a2cdc5010d09156e01288070bf218b4292c42b073d126618183ff0dfd118e02d89d287b70a442e685ae877b156c292427982da09e41b043578b8a2732151c2110a5e08720efc8770dfd05be438873b0dfe10d40b7840108861ca20b7c6ff10ae1c44085c291109e06d4085869a809b151c25b4025809a1c7401283bc822706d437f40258f120092026c5e50bc60e7c1ab804d0a7e00940c4885f077a0a8c08987eb13061b72089c1890bca166c2d387eb03be0e9404f811302dd0a8e42f835708c60a8c1f1871085470d5c23181e1004a166c2d383db01a60ef429f823b004a06242f2859b0b4e0fec140897705461b7c04f811287b70b6c16689ad064e1afa1dec04d0dfd0d5e02686ff0a7e1fbc1de8025031217942cd85a705020a7c17d86dd06ae044e21b81df00aa044a1dec5e50bc60e7c02686ff0a7e242c11d80250312217c2e8859b0b461c444b1876905f6027c36e83b900aa10dc24c84e5022a0ef40b083da8d7f06040ee46bb9312075406b83788aff07543ca44638dda06ac012436989ba1baa13dc895135908ee31888da809b06d4012c0250bc2178c2d185eb0fea1fbc29e884d094612741b483b10c02166c2d182230442099c341826d06b20d5411d883709f60fdc260837901a20132089c113022a025c1a840258e3a009442f81c18b661bfc14088ef134d05be37f871113721ce2012c0250fde168c29e84a307621e8a012c7ef0a7a168c012885f0b4e1bb43eb8851094a1ce4489871c804b168c3f7853d09460ec41b485a7004a02c4057809105561694300894f038205bc23186bb0d7d00963f785a30a7a128c1d8885f093a009400688490c02253c0f0884d0bca169c38e83110446091c2bf827b06860bdc36e44e190e61b32119c4e104651906451825d1379120e1cf893100aa242407f811080fb0424111807d0441106e465893084f7120c484841b046e0e7c426885b00fa044211bc641042208dc110805104f5106e20d80fe80fb242403e820d00c1261e0d78702884b10944ff48fb8bc626d246dc4310c0120f61e8858a8fff0b4c3ff4827889622f237ac44b0c2911be0b5846e8b7f16fc0bc4305860a1bd20bfc32102fd04862ee812080f7016c03d481f85ca20f2270c2db138504ee17b813a8063138401846b78b7e1ada39bc2db130d1cce16c88da8c6b18a439b43a58c5e0e9222dc45b0c6905ce22d81728877116c21d443988b6) (ReplayFast.packedGroup 6 0x1ce417a82a10036203c00a85d90f9a231c4118117074e16dc186806d04a209543618655081a19c44f4406d8e72132c03886ff0502006c46387cd074e16dc1858711061a0c24039841d05ea176408b89070542203c00a89130e7a0d240368937028e10a44a6840d105d01b609c86dd002a027c39c80710dfe0a0400d86cd02621bb40c580ab0112021c2cc896d04161a0402c806d00ca05be48685768263172416e86cf0a221a9409886e10019058e0b18060825b0c343cc40f389360ea42c040e589da17843e7835712ca11242bf82630a4d037e0ac844d08d902ee23483ab08d901fe44a816d0e6501d648b88f1033901c60e1851500e203cc39d4071838601c4148807501ca0b4c36e88fd120a1b1c137835d112a21fc0b6407580e20a440e1851505361c7405d822100ea06d41ff847f076a037c11f884f094a140c25182230d361bb41b7823700fa05bc1cc848280eb1c7411080bb00e217ac0e185150d8e064c2b0812d12ca276434785f702920cc403a827107ae01fc0c1821f073a084421c869b022904b60e185150e3a02ec03886c702ee064c2b082490dda1cd428d852104420be42ec85e90bce27841cf82710be2107415f8005079a04b40b942398ac2108411c8a1700c2168c22a8379096d097e2b084eb079608e42f485e7073d08fe0da84a884431b7405d81c30a2a088439c86c7036a129437682f9033e1f0c08d830d1031088605d80710bb2070c28a81930ac209243658449089e05241eb83cd073e0ccc43e41938e2a1cf20bbc1a705aa0754276826b03fd02ee05d81770dd902ee0c9807101761b744f0814188ce1b3205dc1c305f217640c98729099e16d42f883a7124201c411f856f052221fc09d824f043202ec1e6865b0f321aac27f897d0a020e7c39a8325036a0dcc1558731088a0b5c2e786050d9a050439e419385f201c414885d9038614540bb86ed124217c41d3823f0442064c36e887f0276093c10c879909fe25f439a81b509e2127412f878f0b3a15b42d1839f0666112430c419380e20a440bb86ed03860be42ec85f1074e08fc110851503261cd428d89e1057f107417c89210d9a001449285df02721e641a28349083e0c44123816302a61cf4461858684f30b5c15f423f85f217642f883a7083a1ce40cf807302721b744f0800484430be42ec85f112420f4443f8953083e1b7402e879912fa1cd40c9c84f09e2153c34d41778f7e01c205dc2f90bb217c41d3841d043204ec490824f0cb61e64355897d0a020c941b98731088a181439e844b08c901ce17c813b10320c3418240718e2209e405d85b9050e070c28a80730e721b1c19c851d0a32147c03886ed07c607141c7873d0e3a1dfc18e82bd06120c7c05f81770812086436e8917032621e428186cd018a1cc411083530446106c2c842218b8e227c22a87f684330bfc4a441778536200c34b879903ce07ac0098675005e06643668177043101c6388823f0dba254438e82670e221b744a8871d043a088c3c2822100e21ea211fc23f0786245a110c6dd0d462544251871d0b562142039c07301161c72039c221061201ca110c26f01761dc43c486ed04420bce1f1873c80e709bc13c80bb050e070c28a80730cba0b7c3bf86ec84f302ec14381c3036a069c36386ed01160f8c38e873d1172224c11040bb8386022c38e82f306120c8439e80bb036a1b1c45c82218eaa09e205dc87d0b8a1dc437681c30a2a0ebc12e826f04da114c363839f08fe0ed4251822106da0ec4109834b00161f643ef82e101750ebe43e81c30a2a088c1da86c713b215842f48587075e0e7a1dac47f095227f425142f381161c742dc81c30a2a0bcc36381b50952119c366822b85c208aa179c5d90386145413782f309d6119c36682e10d7e1972179c5831166151c303873c83870bcc39d85d9076a070a1ddc56112c109e6137836104f214ea039c223043a01cc09543b585e61cec2ec80170bde0bfc36e83b50dda069c16f877104ce23e410e812b06c90ed6179873b0bb217bc17f86dd0bda10741a583b502ca05743aa43b586ca0b84002434b84ba228c0028879042e02d4421423f850e0c2c2db412b825608fa19cc4df09aa132c3768735034e129212fc39b036a15742a783b50446088412f821285e7005c079c5fb0c02178c2f2839f086210dc36e87550e1e0bcc3884017802e1cec2a1852f073e179437986dd0bfa1054215853f0e6a14e439c80f30e221d54179c9330e3a0826170892c81e713543df86ed0e1e1b340798189126a1c7417b83c481e7123c306847107b5005e00b81b501e61c4449a85ae81e7005c2a0852d073e06d42ec828708ea1bb42f782f905fe1c7436e85ed0672245c281841d000a0d4c1a583bb109e1f7c2d085a7001a279402980f30832086c30c820905e61cf223ac5d90bde0be417f871d0dba0b7c48b43c385be1c721ddc6410d3508ae3db8219940a1eaa00bc7630e3a08ac00b86cd05c211dc50f832d04ba0d7200bc22b0e6a005c39c84d50ec61c742f581250bb203741dd8189034e086437684d70c1a1074411800505fe1b7407289a1114605940a887110696251421185b908ea06ec0f3808f0a2e200a1ddc5d907761b7417f85ee8777037411587630e3a039438885b9011e0eec23b89a102a21a0a1ddc0170e7217642f6841d0ec61c7407287110456)))) (q (q (q (ReplayFast.packedGroup 6 0xdec45e412f8e62173c06982dd108a16b4097877507e2261422681690e5504be39880d3136e0b7416381bb108a16b40bb84730b6a04ba0bbca290e620b7442285ab0eea05dc39a413380461c72097c12f06e21ae2036c2dd0b9e034c3e58133039a008c37d82dd0b9e034c3e5802300da1b6a0e6c2dd0b9e034c3e582f7039a1b64036c06d0f9200320e6c1e1035a15420b9c17304aa20ec0b94181919e1ee400641338dd20ab2005c00b052e07340c081330fb5020616e8226807f265c040803e80db0a6416e880b07c2074403640b7816e1c820c9c25b07b1060601d8041001a0a5c3f140e3839a066c0ff40778076266a011c193004607dc16e81f101c60882011c023030207cc006807701961bfc116809f015a1b740c98189054907ce0d481928303064c16e81810fce1eec06bc3291381008e0c980230e6e13dc27a81a903e61cc439c873501ae064c0c481f905ba131439d819b001a0eb4065873d12860b1a06bc2dd0326008c0d4816b03ea032c1174023832607cc39480d7046e008c11680d3026108de0c9822f8336003206bc2dd01ae04c2116c2dd0f8a287c07341f183260b740f88041112a0b1a0fac04701dd064e0fa87330326207a110c041045d07d611081d1143e0b7411680ef008207d4117c89506b508b611081d1143e0b7406782c50f760d6a110c2dd069e07f402088950441089620984568443207c1ad41f985ba075416781f903fa00ec02082118eea1fc20fcc2cf05ba084402081f90f021fc2108c19b03aa0b7411085cd059a032c108800d0046059c16e80f084430a5c14c821102ce0b7411082c101ce008c00642218422059c16782dd06b5084616782dd112a26dc1ad80d311821d5c0b541038be2136421185ef0a36040c142895482af05a40ab8060840b05a41e9846c83db121c0e784bc83bf12f445781bb017e21d20e1c911045e21920e0c1c110ca09fc14e85be838309fc468419d85c225e20c9c261143d05de0d889f282e311fc24e41598c6605ac1b1407f85b218c4399807f02b21eec1ae41198c8e21a2081c7d50a360a7c4b8892f0d4d03e614a838c81c30c1c4b1402f805e205a057c3a50c710276319865c81131a7c2ab4077815e032c437406d819602b40ad809d00c101ae171898680cb01c437f82f500d601b439c80770e7a03843768251069224841a1880f061e063c0c58065028e2532032c0710dfe0384376801b00da1ce426f885d0e6a203c0c5818f04a20bd41a1830f0502279c49081df0692040c41f8065140202ac07c85d9120e022433d86950b31040e39a80710dfe19244d785bd011228044c0866c81c3171403886ff01c21b34081830906161c440ea82dd127626dc35285a70532033c00688cf0bed040e17a8343101e091c0c481030e22075416e886d03fa010401d83cf0fc5040e17a811881c301b439c80710dfe0bd4492880f10820624070830d02061cd450088c70a2a1292081c66f03da27bc32440e180e21bfc17a8841101e01ec2ec8343068a280412681ed0cde1cd203dc2f505020bb41a18345101e21dc420822502f607b400a864280ef1bfc17a828100360c440ef822f101d01b603886ff00da038403886ff05ea040c388807b0d9a0a0c03b86a107761bb2081c07101431bfc043c2f5020501ee03d86ed00ef158403886ff05ea0cfc140824900ee14d450840778b8a01c437f825f047213943bd406d80e21bfc03b873b010e1cf42b080a10e220924224817100da179c1e6839e80db1a84036824882e315844b285f702870f5c072c68f0d42161a050c30b140501ee3a481d505ba16ac03d87b2810f01dc39d85d90ade01c437f801b06221144303407780e21bfc17a833f050201dc116873c80ef01c437f85c50ac2178407286150dda112c1c2877a80db113c0a4406b80da15bc03886ff05ea0cfc140806b00ee0a840e08921101e217439e818b0e6a28042ec87cd118e0e9c08f8395081e148c4b686b50cfa082a03bc06b00da01c437f82f505021bb403b873508e60a844078015031a021c23386dd00e21bfc140801b015602242cc85d10bb21bcc39d408780e21bfc13584f7010e1b3402781430e79021e03886ff04d615bc06e80a10d421d542cd407780e21bfc135808702e214d42cd807701c3038439e4171810e1b7413584f300e21bfc17a86cd008e05dc39e831102e20464388417185ba05c44b78205001a0d9c0e880cb115105de366804709e61b740bb830b0e22141416e8171036200341b386ce82ef01c437f880f0d9a011c27980710dfe062410085050376229c388414385ea203c0c48142810f09ac27980710dfe0bd414082a1101e062423386cd010e1cf40a1c5050e22040e1858118810f0bd4140801b132901ae03680710dfe04ec17a828110ee050c1a1834500d6040c04389ed0e79021e03886ff10ee028c4c1880f05ea0a0408c8711010e0894175417385ea131c19a414380e21bfc43b80a31306203c0c4813b05ea0a04188830b061a1cf4388808700c6050c12783490dda091c16e87e31316169c394855302630ff43984087831216c432b873509221bb4279826b0a0901b639c89130e7a01b40438a010e69021e39c89130e7a01b439d80870bc201c437f82f5107e01ca043c0710dfe1ce4489873d00da1cec2f084cb05ea0cd4039c6f30db901b603886ff0502) (ReplayFast.packedGroup 6 0x17e2e386f4809307140338866805f1534000402b8bb60ba2001c003005e0bcc01580690b721344143877f061200042a383fb00921b7406e81c5050e1dfc184805f0e7602ac37f40498bc21894494873080570bcc0178003050e1dfc184802b00c601a402486fe80d3215c38e406390fe1cea015c5b9000600bc06e81c505f60fec015402f8eaa000a009c41d0009000e143877f061216e40e282bd0f1a215c000854703c2000c017806900c6004c36a875310e618c4038870a802716e414382bd0f1a004c30d844b011211242f08797138a23d2034c3090d9201a439280c5002617842c4871e80c7018c009861b0896024404280898dc61b4a042c165086a0fda031c7530dca1d2c0b283f6805f000c0e282870efe1e3442b80010a8e1c74184816b0e7a0214009c7270c561c92001c2870b72071415e878d063a215c00084d10bb200bc06e806301820bfc10c8089104617bc48389e30ae207cc34f869703ce004c33186750332000c0be83e70191030606e80ab0e3a18ac0aa40ab90ca24440c7818b015500be2dc81c50f1a0004268873d038a0a1c15e877f063e0c243c6831d10ae151c017808901821c72044c5d905fe08642f785f10a02109c044402f8a8e07142a486cd005e1c7406082ff0432278c3cc40c18c56186c225844f0d061a14048c6c5018a1b7a042c61b089e1a0c1b04001838a0004031c78d0e7900060608063000101a618587fa80c7112c2c6403584fe22943bf402b84fe08dc0c5829e801f03bc04880f0800300ac26881c5001e00040f5400f8056030400780dd038a13442dc80350962018c2bb8381049e194c1d1403580560006128871d001e03040b58001099200ac1288011048e030c18481c509a20d841ad86310c560b843a98709039a26ac1f4834080231d1c3a0871f13ee009431885fa800300ac0e284d10b7212c403480010706030c0e284d10b721e1c09180630962003c06e80c1010a092c32a864f0c9a1a340f2824702d60c2401a837500220fa43b4834106c20d6c31582e10e15021603185750aee147c1c083c70ca6093a031c25313e1000600784d1038a037401580c30b721e1c091822d08f6165c26485eb03d207ac12982b904961924332867300c603240008085033226743b540638b7213440e2802b096207ac12580c30f0e048c1298649048e07a4034822d0b260c2426480c1001e031c1f489af0c0a018c382874f05c20a72034c4d1038a003c06e802b018616e4258878702461c7418982510aee07ac03483810ca2093a015c277033a00ac0458722805700ac13b80c100e21c7431380c3062e1cf2015c27700560674145c08b0df509de01586ff01821ce4114800e805706741be802b0e8a030400780dd038a16e4456822d061211ec11b83030e3e05ac3198782846f09fc14f876b031e0b4a117c3d109e2162a015c739045a11cc117802b0e6908be06081c509a216e431389ab045a12c42c983e90c0a1cf2015c5b909a2071449c80c10a6a1ca41e884f1072200ac2c5419d833a1cea114c16b05c202720cec739038a1e34060880710be1ed20aac0710dfd019e0c8801100cd0306264873501821c74007822b045a164c2dc80fd0b1a10fc30281c509a21e1c1fd8597001e037420084b106ea1a3433380c9010a1bfc39e82a112fe259a07ec3fb0e61030e2688758818313441858758805700ac117406384561bfa02fc879033a062449340498bc218944b982e106be0d7450f81551026017a007c6cd064610143668277046e071426881e10b7203043c3822d09621d64061847b06e203f4114840706ea1a24346863f0c9a003c031804908ce1ce41e884f1072109de20384d1038a00bc2dc80c1045a12c43c3847b01fa0dd4061824b051508de264873481fb03f40098276815708dc05542d3846e1912167c5430c5e09bc12089a8859b1e3430381bb13e90b1e22085dd121d06ce223846882d305a40d9411f8846047a079c53301e50b16313844b06ad0b062f8819f083a277a0dcc1b909ce20d215fc5d313320c6428542578502095a15dc4f5035625d208ec42d02390ab61e8846e8557121c00642a7804a1e9208ec39f086204720d9c58f03650a962ad85cd03aa163c414429d82d618ac1b140798d76075403c428b8d161922141c63104e3099c1b24235846a12b20b1c025086a247a0a9c15302c5098e39884c30e21097e2ee83b884b7132c2a685b9119a165422c82bb102a182a112c321132507362dc81cc80bf017c1968929044a186a12bc5d30a0e146c290829f111a0a14245880d0d2104fe09f8315068d093e25d8854849b0c042e0883f143a0c542d8414d829a15e42ac8576849312fc07341038bb20bf4081404d8a2a125c24a804d0ae508e62ea85d70d210046008801503d108de14589ce80df15d40378572845f091c0f5422d8b7213443c84227804a275a110c8e90c39012e02d804a82d30754277816880df01bc12b41f9908223aa0fac307054d07ce18389490b7a241c34841f18bbe25320f6c87313f5078e27781ec839b13341fa417783c615d2046c08d018a0f720b4c2d9065222543dd8888826b09ac4c5413383aa173403683e505ba1f8c19985ab058e14dc40d412f8ee61bfa036c12f026a1cc409c813300da0e4a09ac12f0e62034c16e80ef130a011c0208775101607440ea8061026a)) (q (ReplayFast.packedGroup 6 0xc402a8739009a1bb402784dd05f2067c3e1811b04a200cc2ef8855037a08c404581ca809f1ca451480270e7a00e401880550e72137402686ed05f2067c3e1811b0612094409886cd05f200c4013873d0b8a209c22587110c3e287441285470e01013639480270e7a00e40188a2900aa1ce426e805b06f2013c38884e908fe17140d5875b116212943fe873b0a2a013420482f912a2241c2fa83c10851016e013873d007213a423f88911452119c3668157009e1c440578623010a06cc02f839e80ab220c1628378809f00e4394847f004e1cf43a4855b03aa1ce42a384dd09d211fc0d588b1094a0ecc00e85150d260802018c03908fe009c39e833f004a179c2f48237073e183c018863b0fca13944478533037605c43f0872903120ea42c2824703de1bb427181e68063009c39e80390bce17a41cf80310e5215044854031867e009c39e82370c4e1ce430786110072009439d82f90bce17a41cf85d10b4e171404587110ab61bb401886ff05820b5c15782c90596075c330403184a20e84140887714160d242db809f0dba04e408d830d00aa10cc0c7810f0cda025c13b803080731cd4027803900b61ce403a86dd00ba1bb412886cd004e1cf419f82370c46217437f89e10e2216e4001830b027e0d1c0a5831d00b21af422e814c80eb00e4376833f00b61ce412880270e7a01d411b82f710a6188a03ac05b00bb01d439d405b80721bb439a80270e7a21740aa86210c4e1cec3b182f90a42146c490805d024500e639a804f0d9a016c01c8739004e1cf403d80810e22022436e80270e7a0cfc11b89330c4d02260d680a0810309ac23982dd00da002c006803b035207f409a81bb095e1ca201cc735009e1b3402d807b004e1cf42b780890e22002c01c808101871c3c37f40818dba0c040b9400b8b920b74005403985ba00341b3803b0352014c0c9802901021ebc13480390d5a0e1c27c408981120b8c050408980f60684050407b811201ec3884089867e009c39e82dd0b920a6406587e305960104184870f0dfe23bc39f407b810e1bfc17180c280b7013c366873500f60b8c37f80270e7a016c043871080f7009c39e805b0e2201ec01d80f9011102be045873a80f701ec0e780af001a03e6013873d00b61c4404386ff0187069c38140af80f6074c0dd80270e7a016c388864b0dfe02bc39c824d10ea1b7405f814e815f09ac27680768113003404387d90dfd01ee013873d00b61c4403d8247010e1bfc0d689d10db901ee0fe81a70141016e2e282dd03aa04cc4ed805b00820602027c04f0e76009c39e833f127a08da027c04f00eb1b1c3b1404f8e6a030c0aa87ed004f04f439d8603067e01ec47782f70dfe1b7403a86cd009e076c3878025123e058c3768711004e08d203ac07b05ee1b7419f88ef0dfe08dc18885dd0e7616cc301815f0dda1efc0d380750e22140c0448735015e1ce431c88cd011e170c3c689151236208432680590d5e19e422281c908220a32057c603067e1efc19b81a70bba09ac29c821d044626ec335800d087e1f7c151820d100a041c084813703050226301802502c622ac34e863901120e7a03dc31100f61ddc19f82370c061cec03d80af0dfe18e4366804f01f21bb408989dd00d60b8c4e585ab0f7a003207cc04f0d9a0cfc11b86030e7601ec05786ff0c72009c3878710804f009400183fb0f3e14c423f8731004e06942e580f9001901ee19f823706221cec404807b0f861bb40fc804e80f71cec19f823710120c442ee85b302be1bb44668345028e01ec37f891b06361efc33b817f0e2107e619f82371012244c3ad415f8e760c4419f823702be078406e83110c060cfc11b82f70dba07e42b782510c7208ec3ee41f9867e1cec11b84051011057e1a1877704a2202209ec3110bba0be42f8841d02be0374249815f067e08dc30185eb0c6e15bc17c8311068a0afc0a3813d0ebe0d0a0afc33f046e177417c85f10c0617ac31b856f062216cc027848902bd07b6313873c818707b418180c282fb112c39e40a7853a203c186839505021764181801b0be2103c20680a70b320bc40be81f8814f0a0418180a705410a762ec807a850b09d43198238822b045436e427783760b420c2c1850a25095e21786dc823b047436e425382ea1cba06dc5cd06ee033440883df11da036a127c59f0b52177416641d983b212e202fc5e70aca017a125c36b144108ee21a873a841f083c28940a5814a1bfa0bac807047610ac0ba423b8476201c11b423b8476201c47d423b873e10c44d4423982d61d9211bc0650e390476080811c846b1cf419f84350c722264027422d8df6227439241f3867606a410d41f185f21dda0f4c06703d214942fe406f846a049c03741eb804a247a0d9c42b0365067649087c3023606720b2c1650db907a6218876e83cb16cc17e825681570bf448885d90bde0a1405541cd8612264a0e2c2930e85057e28385d30c0e057c2058498833b067c1fd866c831f203c0c7818b124224940f841998a6a212a091c95912a61e6208fc267057504162a1823a81df18cc15640c985be1d72063c281118e17643e6811f122103164ac82810bb2203c43b87cd023e231a061c84111be02aa060c27f0e2102ae4d189b1047102460368712811313cc47b40858a7a10c43e840698fbe1eb408240678bc620e2031c2090da1) (ReplayFast.packedGroup 6 0x15c0a740af84ce04fa049c0510222024c08a40a78e76013c076817f0e7209bc05380e5020e02bc09240e5809e03b40a7816d0f45029e027817f0e7209bc07680a706c200cc07c80ed01f6118405780e4814f00cc07c80ed029e029c0a1417f8e6a013c28e80ed0bb217bc17e8154827b0bfc41140cf819e01740ee8297135901ee03d80b705b605ac09e413f82ca0d82084c089010203a4084413d827a1a0c07c80cf13d604fa092c0fb06c103fe07f8125044504b616d812c82e7069c171815a81b3217c0f44031860e0364400818d032a25244be87670062216206cc42701b105c62d2810e8107022404080828297197c08a4135814613ac09a82a90295056616d8158818f062c06389070ecd05be1bb855f071610e209bc26705b20d6a08bc50f0a1a2362004c009042607ca082c267026d019e019813e804f18c40138067020a0e7a04bc129022a039c0868257012d01a617080b500d1012e08b84ef009505a60a7835a825b2414097812d127d058e096806080af05b4479401f843e087400f805682bb05ac319846c821703b40b58041029e0d8c13a87bb04c207ec0fb80f9020e129c2b4859d0102042a0a5c089029e04ec0a5415b816a0aca0a6c4b7021e0de20a5c0a9014604220a3c0230dee27243a689770312066209ec0b701da0d8a066c0cd0a2a10740ba88bb0e7503360ba814b026203340ad873a819b07b409e81610296104c0ba815d07a208b4066846c827b013c0b0814b082e07b42098107028e0534066813d01ae053c13282051169052e2948162819b03ec066814a82c70edc1cf41618e5207b423383fd0d9a1cc4027816b02fa11b42be83d7029e041a087c17d00fa043a0a5c63308be052c07d415f8da6101c397415d8af601c20adc515083a1ec20abc6f700021c6a0a9c041029d05460b28364829f035c0668060829b13dc1e886330f39051e0f68146829702bc083414780f6043a0a2c633046504fe03d80b7021504f6319807082770214040839e827309bc2c1406d8a7201b42f288d4826f0b94094836480db01b431788fa80db01b41cf413589d60f52088c051022102fe21f80bf051d014e28a81ab093900a6029802881e300f405980f081071214074810f098205f41bc4045808a0f4c02880828203040421d40578202015a086c10d0db9044608886dc826710cc36e4131885a1b72097c1510db9014602886dc80a7014c36e40b381661b7205cc0b90db904b60b086dc8253057436e40ad815a1b72058c0b10db902d605a86dc824710dc36e411b8c06116a08bc6030679044e301856a821f185439e410b8c321cf2084c6170e79041e30d873c81f3113c39e40ed8c561cf2074c5650e79035e197873c819b0cb439e40cb88aa1cf2062c5670e7902de195873c815f158c39e40a98ac21cf2053c6130e79028e314873c8143189439e40898b8a1cf2042c5e90e7902062f3873c80fb171c39e407b8b921cf203cc39b048100e601c807880eb0b640b4406d87360b3a035c47f03710196115804e80bf13941de40178a2a005a01fc5e3007d009e215802680bb0b6c06b40598b96033202ac1b107e5013e005871c807f14ac358403b82ea1ce201cc06d13120f941bc403782a61b72019c4490e7900c605480a30ecd009e31888e280370a0417e801b0385002e00587110142002c38880330062000c376830b03b61b3401381f10e75009e019803900161c4401880030dda076c36681af004e1cf449984030dba1ca427a80368017002c376803300720cfc11b803b0e7618ec17c85d910fe15bc29a86dd018a17c437f841d052206d413c800505621b340848937048e088a01dc33f046e00e424480270e7a1784310803b11de0bdc4fc86ff02161b7201dc00b0dda1ce41288039004e1cf42f08031006624dc366870f0dfe21dc1a4809f027205140a586dd033a203c45587930e6206241cf80d3006e1bc427d838901d100de2f088ab0f261b5c1cf400b80661d5401c833f05ba002c13e829105320a5c37f800d11de06c401d82a1013e03b409482c30fa5002e01982dd004e1cf42e4803100721f8c01f8309006e002c006806b019604bc36e836702b500de01c80310066009c39e85c90fc600fc18482dd12d602dc09786dd0f5e00da01fc06d07ca0df416e86a50596032c00683fd007e1ca2026c6cd12f61bfa019c03100721224013873d067e08dc31386230e721cec17c80330dfe176417c87390bde146428f804d0dba0864182883f027604b2026c03905f20cfc2ec85f1083a17bc28a81b501161c4414889e10f7e213c376869b00fa0012019c5d9099616d414088770bde146428f85b7022e203c3e6830d002a206421480a7081a103c2cc82f108f6082c33f86810ce601640cb8255033e061c23c816e806300cc37f803100720134221873a809b00cc01c80310dfe0be42ec85ef0a2a08fa019c0310072203c0c484a90a2a14fc463873a806300c4013873d0b8a00e43948a2900aa1ce426e804d0dda094401983790896013c39d82f90bb2017437f828114160d242f7851f0b6e045c490818f0612061c46b405d804e1cf401c80311452015439c804d0dda013c39d808b0e220be40198379089611fc14883db07d60fbc25a405b89420032027c027009e1cf2019c0270e7a28a4019873b009f188c03240338e5228a4013873d0072))) (q (q (ReplayFast.packedGroup 6 0x53a007c04f005a003c37f806b0e21003e0b282e5008e003c078800d0336080a035c17702da1b34190895f0e62172c1bb895a807f10540804025804a17fc0b6816907620352016c04f019201fc01f8a290dda019414d815500d6058c044816d033e05fc09e80b1073e0214016800d0fb2069c20a85ba819301fc0bb801985be032443d87d9052a0064006407f807e0284388873b145201fc376803f0dfe028c39c81f502da058c1fd87550e6204a446c81df02de0314065809300c1028e0548151014601e409c409d811203140a1407f8e761bfc01f80fd1192047c133817702da065c10e81e311b2056c11e80e9042500fe073807e8043085401f401d804a17ec2ff816d013a00841d8836f0d0e062c00e835506b2034434140e78342098c0ce81731451034606880e680ff06c414d816d02aa046c0a8807e832f047c13381ad032d06c637f873b035f070438840d982da058c06c40c3818606b6010822282e7172c0b6816306ee0a240b3414383a605ca041c08302c6050a050c0a1033101ce039873882171ce45078368802f042c00b405380a6005a0d5c24b002d00fe01f801681b7036c00b41a9933e005a0d3c1c5002d06960db8016823f06ac00b407580ea005a00fc11f002d004600f80108347237400b41a18a7e005a0cfc1b5002d06763ad801683330a9c00b4197893e005a0cac22f002d064e0d18016832307ac00b406b80d6005a0c7c2a5002d06364e380168317269400b4187844e005a012c025002d03ce079801680cb019400b4183803e126202fc05f002d060600f863c82ff08fc00b41798f8e005a0bbc4e9002d05ce3ca801682db11fc00b41698fc2005a0b3c4a9002d058e273801682b720b400b41539056005a0a8c4e5002d015602a80168297007c192413d8dae005a06ac0d5002d04ae1d9801682431bc400b41178b3a005a00cc019002d03fe4ae801681ef1a6400b40dd803e11f2061c8b7002d02fe2968016817313c400b40b586d6005a058c541002d029e24e8016813b128c00b408d8902005a03fc77d002d01e629a801680e713cc00b406f89ea005a033c0ed010a019a01cc01700ea0b6401c406387fe005a02ec01709d206ac13382e5040e054c1b140318b96097a00fc489002f007c39a8031009e005c38880e51392030a00bc031002e013c10486fe802f005c2d9827f003e0bec06e897680631d54018404b8ba6109200fc01f009d01260468668803f007c2028030803f01bc00f80490d9a0ad400b812905b6017403186ff0e7203942ee88cd0612012c1ad40498d9a007c094812d05b6005c03c8030803f1b3403787350062005c38880730dfe01244dc801e80df00c400b806f00fe01b4366812905b6017401186ff0dda1ce4025835b06120c9c19489010e620884514407f80de00c400b86cd025a04a416d8079823609bc1ad889500a21acc51440738d9a029c50287df0f5501be3888031002e130c39885b3145201cc00b405d816a24aa025c735048e1a0c02e8946806301bc39a804b09b600c40278165002e045c39d81e50dfe0b84114809d02b61b1c0c488bb01ee145c20e82b701fe10a4388840b0f3501be39a804b0062013c0b2801700de1cec00281e5083a055445d86330d8d01be027816514120012025c6ed0062013c0b28735002e012c1728173050a0a0c37f87390e7614744b385068097005c08b873b0e6a012c0f286fe80971bb409081170e76013c133803102ca005c00580bf10f60b7c0d38739016202e41ad806f11760aac00681cf083a0a4c03c824303fe01fc0254121802e045c39d804f0e6a1b1c31981e502a9045e018804f022318c450488e4813b0b8404e873881ff02d4148811500a21fc203fc26710f6069c09b80b1112a0ca402880ff022100c639a803100fe272437f407f802e013c03886310e76174c3198739027a1cd2018c07f0e761cd408b80310dfd045e00b807f0e76174c027873500e218cc09e873880ff013c37682670c6201fc0aa82390e22260c43041138a8e052201dc03b0e11040e0b5802305b61bdc318890481ef1cd426d80170a9a18340bb88e081eb014444a40e184a61cb206ec179054101be39a80170b66135428e85d308e615344c9806f121d02ae2d985d305fe0c84143859902420bbc30480f501ee196200fc739009e1bb400b801f0ba6037407280e10dfe109405540e18e6a0384081872881c3013c172826f001613dc023807709a61f9c00680e10252003a00fc7390e76013c376875504de0b9429c801e80f3073c3fc401f935218bc03c8105110209c40b3812b003d036646c8117097a091408940bf8c660b7c13a815080e70ddc03940a7816a1b32039c3210f36201412780be80bb06ec02e40638c5e08ca00bc0d9002e029c43f801700e6013c39a816309b6018c28e86cd05c202d40ad8129031220cc0a58051042e05a2031c073009e018c051807082c701cc055c6cd02e61bb2039c6ff014e005c05587348093064426d8048802f01cc39d804f0142217c00b85fa8287022424280e9097101261bf804880e71cec05380730ea904d627086fe80e701cc37f87351392013c37682e5014209c44408167029d01ce039873a825f02a4137813480e7013c42f80a100e50496097816281cb1bb4011871081b3101405340bd822202f408a40a7809e029c07680d880af) (ReplayFast.packedGroup 6 0x40c37b871b0d820c2412d402982d61bb4012c005004707343604021826a003c00e86ff0dda009c001815f000a05942e988cd061204dc0d7401f824e046200ec00d0dd9006e00181408033001409482db0031004e0028267023e0b9409486c1029e010402881fd0f0a086a006c0030019003e0018a28801b1ce413a811f0e7201cc040400b93721c6a001c003004e000c050800b001a003c00980030332068400e80d30b9e0d442d581ab0ee9004e00282c70e61003e009800d80061d54013400b8e7201b40014009801e0012001c73b001608240058003001215bc00f800c801f1b9c01786f880130014007837d0e72002400180ef07a202e41c5815d082610f2007c0090e7203bc1e88633001d002e00d800b001200aa005c01b00161ce40cf893500421c42007c0df019a003a00dc0030d9a1bfc05283070ef1002e004800a801f09940ca400980121cea006c0770dfd002643f8003801a01a439d80050012003400784d102ca000c09680ed00361bfa001c711001a000c007c01f0dd90036004800f01ee00340058739004600aa001c0030009008e002802f0e21003600686ec804323fc002400f8e76002400780310dfd00560f08006801f002400a8021001e1bb2005c0b9001500863768165035e011200ac009000a1b9c03781650016003c0228739044a1be2004c0090412005200ec2db0b9e034c30e8043120609ea00ac015001100661ad825d019e1a0a00ac73b000a04a400f86ff0dda1344009896705020a8444e809f022a03d44314013800a007c37680030e21003607b800c801f01bc133811f05b207fc13981d1112a049409b40098012001407b871100061bb4006c06f0031002639d86cd0dfe00244b3891110ca1f3446389591082062400a84230a2a003406386ec801b01bc13382d900aa045c071821d04e607fc006823d1319002600285b50e761b3437f871104fe259c3b685d910ca1f34001808f12b2210400a8423030221ac0e3817b0f4e21d402482f0800f001437c80030dcd00160048005052209640074005809e00240078005000e004c37f802703421ca41fc828105f61cc414f81890039001e004800f000a008400381a102221ca41fc81a3003a1cc2010c16305b605b40d0816902ce06ac108819311ce014402180ad012d003e0278141001e0014004801382f217340b681a1004e06440d5803f0eea061a003c1910246095c0d08025033217340038299073e0dbc0c381210132026c04a834d06a204342598020801f00143aa8110800b001400480f7009d001602780050012003c009873b0dfe008c05180768027003c002800900261cec37f8023028a01da009c01300961c22009c0130e76008c03b4013917e051a007c005001e00a400480b702520b6c011801306b500a6007800500121bfc014873b0252008c09686330216006e15a80e512ce0a0400d40298dfe003c0028009025a046c0418967137d004e2318682801f0014004801302c6003c05b812905b617341ad826d0fe2263414b800d016a00f405981a50051004e39d800500121bfc009802d02520ad4072896705021ce426f801b80360a84184809f10c500b609486330f420f4402f806a8027001400482db02da03f406d80d300b203640d5805a800b013c002873a801f17340b680c503b10016004802d000a1bfc0098039001d0016004802d016e00dc0028a2901da04240294005807202dc37e840100ce03b40848004806f002401680b700ea1d5403380ed0212001444e816501da011c23583c9073d00160b286e7073e04cc002403182ca00c2016c135009e1d540048165006e1bfc0af85d30b66259c446841d000a00b437640378eaa059400480750e761bfc3768031913a0012016c2d9031d004e026873a801300b40048027009d0026004802d0026013c015c0ed00e1004e39d8711005a0024018801300c61ce42d986ed00ca1b3419082ff110e08643c680ab0056278c1cb81bf01b9004e0048031005a1bb403286cd0026058c2334013809e01940b2816d033e029c28a8013117500c600481770032013a004c02d00121bfc01b80310e76003e027800f00ed00c601b86ff00121cec0168711009e027407d80ed00ba00c201bc6ff001200b401b807e81070544137808180f2030a03fc73b02da013c03b863300fe054407f407f80ee058c005804e80ef1bb40fa8738806f1cec02786ff0012099c08f871100620b9407581528063260c48c4009809e00dc0d88009005a03b4018805380a601ae44e811c806305b40748081017e00c2029c16501da014a01bc1b100121be438480370515003e0a8812f001d00de016816501da00dc029c469008f059407680f901261a0c0a7813e806f05b40988133031a04ec1cf80e900630614041400b8c660f4413780790b150026004800a801f003c0b680a903da03cc09d400f811205b405481ed0299002e023800b0e36021c392400b808e05dc0b689410bb2014c2f74009805a002c07681050016003c01680ed013a00dc173819701ae053c05880bf00a200241cf81310179002e018800b0e1a1c940e086fa8063003c01882e502ee05b4133811f00ee04aa018c00f02ee1bfc03586cd0e360c840b6895f00621d1a035c5d3032e259c3c5400f801e013a023c6fb0df2022c384400f805a003c04e8037008b03b413380af008a)) (q (ReplayFast.packedGroup 4 0xd8c18480e50ed6027c124400b8dfe1c44002800d061222b4005400d800603b40058711000a00042a38107006605f407c818d001a1cb41fe8744801b05241eb83cd00c204ec1cf808d041d002e376800982d603b41728739111603b4001814f07ae05840d44007801e002c00d8007000a00242a681e10b6a000c1bd833f004e1cbc0ab85dd07fa1814008843f1179002601d80270ea200141378633004e05ac2da80090e3605642ee800c801300d400240078036002c0078005000e00bc0048993061200140b584d10e2223144314009800e174c00186fd00120bfc1fe801e801300140f0800900061bf4466830907fa1fcc00c4007800a174c26885b50006001c00a83070a0e2524446801d0e5a16f40c1814b0d521f043028373024e111200ec0050ba616d4137801d035d005600285d30b6a1c1c1378015003b00340ac4007800a174c2da80070e720014319826f003a04fc06088930e21001e0f087070c6604b4003401d8c6609bc09f800d80f218cc1848329112a181c1eb81128017003c00e8021000a05ac013800d0046002c00180250051008e00286e700461c22006c003001a00a61fe86ea803b001400786ff003a008401486ef13720242005c1030015007e00285d30a9a16d43e0890f1292241c4f1801e80530014013816b0052) (ReplayFast.packedGroup 3 0x13c00d8209001e001c00d800101da01ea000c005001e006c0b5800701da000c1bd800b000215bc00484fb001a05f403e83ed017616a42d283df073e0354286810e801b000c050872f07fa1d1a004c00f000e006c07682e500ae0b940b580ed04ce0d8a000c00501da000c1bd80e100120034000871b02ea1c62000c0050002151c1fe801102fa01f40b883ec80231d1c0ba8744801b1ce40ba86f68017003c00d80070dfe002c002800d00220c2437688ad0e210046006856f00ee0014265816b01da04fc123868301f2041c2a38577077e2274235400d800a0b9400b81e102d603b40098267060e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448948 : (runProg 6 (evenMask 217) (s2448948,get4 s2448948 0) p2448948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h29 h33 h42 h44 h58 h60 h64 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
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
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u86 := (R (R (R Z4008 u22 22) u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448948 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1019,(R u60 (R u44 Z2240 44) 60),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z370 71),(R u57 (R u29 Z1242 29) 57),(R u121 Z2519 121),Z3524⟩,⟨Z652,Z1512,(R u37 Z2703 37),Z4026⟩,⟨(R u65 Z840 65),Z1825,Z2906,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u86 Z1127 86) u94 94),Z2339,Z3292⟩,⟨Z443,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2591 u122 122),Z3701⟩,⟨(R u7 Z720 7),(R u29 Z1566 29),Z2770,Z4072⟩,⟨(R u86 Z895 86),Z1905,(R u121 Z2938 121),(R u86 Z895 86)⟩⟩,⟨⟨Z184,(R u71 Z1171 71),Z2388,Z3321⟩,⟨Z496,Z1379,Z2646,Z3866⟩,⟨Z770,Z1614,(R u86 Z2798 86),Z4141⟩,⟨Z921,Z2023,(R u57 Z3014 57),Z921⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1213,Z2470,Z3412⟩,⟨Z557,Z1432,Z2666,Z3973⟩,⟨Z798,(R Z1656 u94 94),Z2837,Z798⟩,⟨Z970,(R u121 Z2106 121),(R u121 Z3132 121),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1023,Z2276,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R u57 Z1250 57),Z2541,Z3644⟩,⟨Z689,Z1553,(R u37 Z2716 37),Z4032⟩,⟨Z864,Z1860,Z2910,Z864⟩⟩,⟨⟨Z87,(R u7 Z1137 7),(R Z2351 u42 42),Z3299⟩,⟨Z457,Z1328,Z2607,Z3753⟩,⟨(R u71 Z736 71),Z1585,(R u86 Z2783 86),(R (R Z4105 u42 42) u106 106)⟩,⟨(R u86 Z902 86),(R u101 Z1932 101),(R u121 Z2942 121),(R u86 Z902 86)⟩⟩,⟨⟨(R Z188 u67 67),Z1187,Z2411,Z3325⟩,⟨(R Z515 u3 3),Z1389,Z2651,Z3945⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2807,Z4151⟩,⟨(R Z940 u3 3),Z2048,(R u121 Z3038 121),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z341 7),(R u86 Z1220 86),(R Z2484 u108 108),Z3445⟩,⟨(R Z594 u108 108),(R u29 Z1449 29),Z2677,Z3982⟩,⟨Z802,Z1750,(R Z2855 u103 103),Z802⟩,⟨(R (R Z994 u28 28) u148 148),Z2188,(R u121 Z3143 121),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u86 Z1056 86),(R u37 Z2287 37),Z3241⟩,⟨(R u65 Z415 65),(R u121 Z1265 121),(R (R Z2565 u58 58) u178 178),Z3665⟩,⟨(R Z702 u94 94),(R u29 Z1557 29),(R u101 Z2740 101),(R (R Z4041 u42 42) u106 106)⟩,⟨Z879,(R Z1869 u108 108),(R u57 Z2922 57),Z879⟩⟩,⟨⟨Z160,(R u7 Z1146 7),Z2369,Z3306⟩,⟨Z472,(R (R Z1339 u94 94) u122 122),(R Z2619 u179 179),Z3773⟩,⟨(R u71 Z746 71),Z1597,Z2790,(R (R Z4132 u42 42) u106 106)⟩,⟨Z906,(R u101 Z1936 101),Z2999,Z906⟩⟩,⟨⟨(R u86 Z287 86),Z1200,Z2420,Z3353⟩,⟨Z526,Z1393,(R u60 Z2656 60),Z3956⟩,⟨Z787,Z1642,Z2815,Z4163⟩,⟨Z948,Z2054,Z3105,Z948⟩⟩,⟨⟨(R u71 Z361 71),(R u86 Z1224 86),Z2488,Z3488⟩,⟨(R Z598 u108 108),(R (R u29 Z1472 29) u157 157),Z2685,Z3992⟩,⟨Z808,Z1765,Z2863,Z808⟩,⟨Z999,(R Z2219 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190),Z999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u86 Z1115 86),(R u101 Z2317 101),Z3260⟩,⟨(R u65 Z428 65),(R u121 Z1277 121),Z2583,Z3689⟩,⟨(R u7 Z710 7),Z1562,Z2755,Z4046⟩,⟨(R Z889 u22 22),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z889 u22 22)⟩⟩,⟨⟨Z179,(R u71 Z1163 71),(R Z2376 u106 106),(R Z3315 u124 124)⟩,⟨Z483,(R (R Z1363 u28 28) u155 155),Z2642,Z3820⟩,⟨Z758,(R Z1602 u93 93),(R u86 Z2794 86),(R (R Z4136 u42 42) u106 106)⟩,⟨Z910,(R u101 Z1940 101),(R u60 (R u57 Z3003 57) 60),Z910⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1205 u22 22),(R Z2432 u103 103),Z3385⟩,⟨Z538,Z1425,(R u60 Z2661 60),Z3962⟩,⟨Z794,Z1652,(R Z2832 u39 39),Z794⟩,⟨Z961,(R Z2061 u103 103),(R u57 (R u29 Z3112 29) 57),Z961⟩⟩,⟨⟨(R u71 Z366 71),Z1228,(R u57 Z2499 57),Z3505⟩,⟨(R u29 Z618 29),(R u29 Z1504 29),(R Z2694 u124 124),Z4017⟩,⟨(R u1 Z814 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2885 u64 64) u184 184),(R u1 Z814 1)⟩,⟨Z1012,(R u44 Z2228 44),(R Z3205 u122 122),Z1012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1020,(R u44 Z2241 44),Z3211⟩,⟨Z386,(R u57 Z1244 57),(R u121 Z2523 121),Z3545⟩,⟨Z653,Z1513,(R u37 Z2706 37),Z4027⟩,⟨(R u65 Z843 65),(R u44 Z1827 44),Z2907,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u86 Z1128 86) u94 94),Z2343,Z3293⟩,⟨Z446,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2592 u122 122),Z3706⟩,⟨(R u7 Z722 7),(R u29 Z1568 29),(R Z2776 u22 22),Z4075⟩,⟨(R u86 Z897 86),(R u37 Z1908 37),(R u121 Z2939 121),(R u86 Z897 86)⟩⟩,⟨⟨Z185,(R u71 Z1172 71),Z2392,Z3322⟩,⟨Z499,Z1381,Z2647,Z3868⟩,⟨Z772,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u86 Z2799 86),Z4142⟩,⟨Z922,Z2025,(R u57 Z3015 57),Z922⟩⟩,⟨⟨Z334,Z1215,Z2471,Z3424⟩,⟨Z577,Z1434,(R u60 Z2667 60),Z3978⟩,⟨Z799,Z1657,Z2841,Z799⟩,⟨Z971,(R u121 Z2109 121),(R u121 Z3136 121),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1046 u5 5) u22 22),(R u37 Z2278 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z398 1),(R u57 Z1251 57),Z2548,Z3645⟩,⟨Z696,(R u29 Z1554 29),(R Z2722 u181 181),Z4033⟩,⟨Z866,(R Z1865 u108 108),Z2911,Z866⟩⟩,⟨⟨Z141,(R u7 Z1139 7),Z2358,Z3300⟩,⟨(R Z462 u42 42),(R (R Z1336 u94 94) u122 122),(R Z2615 u179 179),Z3754⟩,⟨(R u71 Z739 71),Z1586,Z2784,Z4106⟩,⟨(R u86 Z903 86),(R u101 Z1933 101),(R u121 Z2943 121),(R u86 Z903 86)⟩⟩,⟨⟨(R Z189 u67 67),Z1189,Z2414,Z3327⟩,⟨Z522,Z1390,(R u60 Z2652 60),Z3948⟩,⟨Z778,Z1638,Z2808,Z4152⟩,⟨(R Z943 u3 3),Z2049,(R u121 Z3039 121),(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z342 7),(R u86 Z1221 86),Z2485,Z3449⟩,⟨(R Z595 u108 108),(R (R u29 Z1468 29) u157 157),Z2679,Z3987⟩,⟨Z803,Z1754,(R Z2856 u103 103),Z803⟩,⟨(R (R Z995 u28 28) u148 148),Z2211,Z3158,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1075 u69 69) u93 93),(R u101 Z2304 101),Z3257⟩,⟨(R u65 Z418 65),(R u121 Z1270 121),(R (R Z2567 u58 58) u178 178),Z3666⟩,⟨(R Z703 u94 94),Z1558,Z2748,Z4042⟩,⟨Z880,(R u37 Z1875 37),(R u57 Z2923 57),Z880⟩⟩,⟨⟨Z161,(R u7 Z1148 7),Z2370,Z3310⟩,⟨Z477,(R (R Z1340 u94 94) u122 122),Z2627,Z3774⟩,⟨(R u71 Z748 71),Z1598,Z2791,(R (R Z4133 u42 42) u106 106)⟩,⟨(R u86 Z907 86),(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60),(R u86 Z907 86)⟩⟩,⟨⟨(R u86 Z290 86),Z1201,Z2424,Z3359⟩,⟨Z529,Z1421,Z2657,Z3958⟩,⟨Z788,Z1649,Z2824,Z4167⟩,⟨Z950,Z2055,(R u57 Z3106 57),Z950⟩⟩,⟨⟨(R u71 Z362 71),Z1225,(R u57 Z2490 57),Z3491⟩,⟨Z599,(R (R u29 Z1473 29) u157 157),Z2686,Z3993⟩,⟨Z809,Z1773,(R (R Z2880 u64 64) u184 184),Z809⟩,⟨Z1000,(R Z2220 u108 108),(R (R Z3183 u58 58) u190 190),Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u86 Z1123 86) u94 94),(R u101 Z2322 101),Z3261⟩,⟨(R u65 Z431 65),Z1288,(R Z2588 u122 122),Z3691⟩,⟨(R u7 Z713 7),Z1563,Z2758,Z4048⟩,⟨(R u86 Z891 86),(R u101 Z1892 101),(R u121 Z2935 121),(R u86 Z891 86)⟩⟩,⟨⟨Z181,(R u71 Z1165 71),(R Z2377 u106 106),(R Z3316 u124 124)⟩,⟨(R Z488 u106 106),(R (R Z1364 u28 28) u155 155),Z2643,Z3823⟩,⟨Z761,(R Z1603 u93 93),(R u86 Z2795 86),(R (R Z4138 u42 42) u106 106)⟩,⟨Z917,(R u101 Z1941 101),(R u57 Z3010 57),Z917⟩⟩,⟨⟨(R u71 Z320 71),(R u86 Z1209 86),Z2435,Z3386⟩,⟨(R Z540 u67 67),Z1426,(R u60 Z2662 60),Z3965⟩,⟨Z795,(R Z1653 u94 94),Z2833,Z795⟩,⟨(R Z964 u67 67),(R Z2062 u103 103),(R u57 Z3116 57),(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z367 71),Z1233,(R u57 Z2503 57),Z3506⟩,⟨(R Z621 u5 5),(R u29 Z1506 29),(R Z2698 u124 124),Z4019⟩,⟨(R u1 Z817 1),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2887,(R u1 Z817 1)⟩,⟨Z1015,(R u60 (R u44 Z2229 44) 60),(R (R Z3206 u94 94) u122 122),Z1015⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1021,(R u60 (R u44 Z2242 44) 60),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),(R u121 Z2525 121),Z3548⟩,⟨Z656,Z1516,(R u37 Z2710 37),Z4028⟩,⟨(R u65 Z849 65),Z1845,Z2908,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1132 7),Z2345,Z3294⟩,⟨Z452,(R (R Z1313 u58 58) u154 154),(R Z2593 u122 122),Z3746⟩,⟨(R u7 Z723 7),(R u29 Z1569 29),Z2780,Z4077⟩,⟨Z899,(R u37 Z1910 37),(R u121 Z2940 121),Z899⟩⟩,⟨⟨Z186,(R u71 Z1174 71),(R Z2404 u39 39),Z3323⟩,⟨Z503,Z1384,Z2648,Z3939⟩,⟨Z774,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2800,Z4143⟩,⟨Z926,Z2031,(R u121 Z3036 121),Z926⟩⟩,⟨⟨(R u7 Z339 7),Z1217,(R Z2482 u108 108),Z3427⟩,⟨Z583,Z1437,Z2674,Z3979⟩,⟨Z800,(R Z1658 u94 94),Z2843,Z800⟩,⟨Z982,Z2170,(R u121 Z3137 121),Z982⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u86 Z1050 86),(R u37 Z2281 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z402 1),(R u57 (R u29 Z1253 29) 57),(R (R Z2562 u58 58) u178 178),Z3651⟩,⟨(R Z699 u94 94),(R u29 Z1555 29),(R u101 Z2729 101),Z4035⟩,⟨Z873,Z1867,(R u57 Z2919 57),Z873⟩⟩,⟨⟨Z155,(R u7 Z1143 7),Z2359,Z3304⟩,⟨Z467,(R (R Z1337 u94 94) u122 122),(R Z2616 u179 179),Z3756⟩,⟨(R u71 Z740 71),Z1588,(R u86 Z2786 86),Z4110⟩,⟨Z904,(R u101 Z1934 101),(R u121 Z2944 121),Z904⟩⟩,⟨⟨(R Z190 u67 67),Z1191,Z2415,Z3328⟩,⟨Z523,Z1391,Z2654,(R (R Z3951 u42 42) u106 106)⟩,⟨Z780,Z1639,Z2811,Z4156⟩,⟨Z945,Z2051,(R u121 Z3040 121),Z945⟩⟩,⟨⟨(R u7 Z343 7),(R u86 Z1222 86),(R Z2486 u108 108),Z3469⟩,⟨(R Z596 u108 108),(R (R u29 Z1469 29) u157 157),Z2680,(R (R Z3990 u42 42) u106 106)⟩,⟨Z804,Z1757,(R Z2858 u103 103),Z804⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2217 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u86 Z1108 86),(R u101 Z2307 101),Z3258⟩,⟨(R u65 Z422 65),(R u121 Z1271 121),Z2573,Z3668⟩,⟨(R Z704 u94 94),Z1559,Z2753,Z4043⟩,⟨Z884,(R u37 Z1885 37),(R u57 Z2925 57),Z884⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1149 7),Z2371,(R Z3311 u124 124)⟩,⟨Z478,Z1341,Z2639,Z3810⟩,⟨(R u71 Z751 71),(R Z1600 u93 93),(R u86 Z2792 86),(R (R Z4134 u42 42) u106 106)⟩,⟨(R u86 Z908 86),(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60),(R u86 Z908 86)⟩⟩,⟨⟨(R u86 Z293 86),Z1202,Z2427,Z3382⟩,⟨Z531,Z1422,(R u60 Z2658 60),Z3959⟩,⟨Z790,Z1650,(R Z2829 u39 39),Z790⟩,⟨Z952,Z2056,(R u57 Z3110 57),Z952⟩⟩,⟨⟨(R u71 Z364 71),Z1226,(R u57 Z2493 57),Z3496⟩,⟨(R u29 Z605 29),(R u29 Z1501 29),Z2689,Z3994⟩,⟨Z810,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2881 u64 64) u184 184),Z810⟩,⟨Z1002,(R Z2221 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u86 Z1124 86) u94 94),Z2329,Z3262⟩,⟨Z436,Z1305,(R Z2589 u122 122),Z3696⟩,⟨(R u7 Z714 7),(R u29 Z1564 29),Z2764,(R (R Z4070 u42 42) u106 106)⟩,⟨Z892,(R u101 Z1901 101),(R u121 Z2936 121),Z892⟩⟩,⟨⟨Z182,(R u71 Z1167 71),(R Z2380 u106 106),Z3317⟩,⟨(R Z490 u106 106),(R (R Z1365 u28 28) u155 155),Z2644,Z3824⟩,⟨Z764,(R Z1605 u93 93),Z2796,(R (R Z4139 u42 42) u106 106)⟩,⟨Z918,Z1957,(R u57 Z3011 57),Z918⟩⟩,⟨⟨(R u71 Z321 71),(R u86 Z1210 86),(R u44 Z2453 44),Z3388⟩,⟨Z546,Z1428,(R u60 Z2664 60),(R (R Z3971 u42 42) u106 106)⟩,⟨Z796,(R Z1654 u94 94),Z2834,Z796⟩,⟨(R Z966 u67 67),(R (R Z2086 u33 33) u42 42),(R u57 (R u29 Z3118 29) 57),(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z368 71),Z1235,(R Z2511 u33 33),Z3517⟩,⟨Z626,(R u29 Z1507 29),(R Z2699 u124 124),Z4022⟩,⟨(R u1 Z821 1),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2888,(R u1 Z821 1)⟩,⟨Z1017,(R u60 (R u44 Z2231 44) 60),(R (R Z3207 u94 94) u122 122),Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1022,(R u60 (R u44 Z2243 44) 60),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z392 1),(R u57 (R u29 Z1248 29) 57),(R u121 Z2529 121),Z3613⟩,⟨Z683,Z1519,(R u37 Z2712 37),Z4030⟩,⟨Z859,Z1856,Z2909,Z859⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1135 7),Z2349,Z3298⟩,⟨Z454,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2594,Z3752⟩,⟨(R u7 Z725 7),Z1584,Z2781,Z4078⟩,⟨(R u86 Z901 86),(R u37 Z1913 37),(R u121 Z2941 121),(R u86 Z901 86)⟩⟩,⟨⟨Z187,Z1182,Z2409,Z3324⟩,⟨Z509,Z1388,(R u60 Z2649 60),Z3943⟩,⟨Z775,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,Z4145⟩,⟨Z932,(R Z2033 u39 39),(R u121 Z3037 121),Z932⟩⟩,⟨⟨(R u7 Z340 7),(R u86 Z1219 86),(R Z2483 u108 108),Z3430⟩,⟨Z593,(R Z1444 u124 124),Z2676,Z3981⟩,⟨Z801,Z1728,Z2850,Z801⟩,⟨(R (R Z992 u28 28) u148 148),Z2185,(R u121 Z3142 121),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u86 Z1053 86),(R u37 Z2285 37),Z3239⟩,⟨(R Z410 u137 137),(R u57 (R u29 Z1254 29) 57),(R (R Z2563 u58 58) u178 178),Z3663⟩,⟨Z700,(R u29 Z1556 29),(R u101 Z2732 101),Z4038⟩,⟨Z878,(R Z1868 u108 108),(R u57 Z2920 57),Z878⟩⟩,⟨⟨Z158,(R u7 Z1145 7),Z2365,Z3305⟩,⟨Z469,(R Z1338 u122 122),(R Z2618 u179 179),Z3757⟩,⟨(R u71 Z742 71),Z1589,(R u86 Z2788 86),Z4112⟩,⟨Z905,(R u101 Z1935 101),(R (R u121 Z2945 121) u122 122),Z905⟩⟩,⟨⟨Z284,Z1199,Z2418,Z3351⟩,⟨Z525,Z1392,(R u60 Z2655 60),Z3952⟩,⟨Z785,Z1641,Z2813,Z4157⟩,⟨Z947,Z2053,(R u121 Z3041 121),Z947⟩⟩,⟨⟨(R u7 Z344 7),(R u86 Z1223 86),(R Z2487 u108 108),Z3472⟩,⟨(R Z597 u108 108),(R (R u29 Z1470 29) u157 157),Z2683,Z3991⟩,⟨Z807,(R (R Z1760 u97 97) u106 106),Z2859,Z807⟩,⟨Z997,(R Z2218 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190),Z997⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u86 Z1114 86),(R u101 Z2310 101),Z3259⟩,⟨(R u65 Z424 65),(R u121 Z1276 121),Z2579,Z3670⟩,⟨(R u7 Z707 7),Z1560,Z2754,Z4044⟩,⟨(R Z887 u22 22),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2927 57),(R Z887 u22 22)⟩⟩,⟨⟨Z178,(R u71 Z1161 71),Z2375,(R Z3312 u124 124)⟩,⟨Z480,(R (R Z1362 u28 28) u155 155),Z2641,Z3816⟩,⟨Z754,(R Z1601 u93 93),Z2793,(R (R Z4135 u42 42) u106 106)⟩,⟨(R u86 Z909 86),(R u101 Z1939 101),(R u60 (R u57 Z3002 57) 60),(R u86 Z909 86)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1203 u22 22),(R Z2430 u103 103),Z3384⟩,⟨Z535,Z1423,Z2660,Z3960⟩,⟨Z791,Z1651,(R Z2830 u39 39),Z791⟩,⟨Z958,Z2057,(R u57 Z3111 57),Z958⟩⟩,⟨⟨(R u71 Z365 71),Z1227,(R u57 Z2497 57),Z3501⟩,⟨(R u29 Z609 29),(R u29 Z1503 29),Z2692,Z3997⟩,⟨Z811,Z1799,(R (R Z2884 u64 64) u184 184),Z811⟩,⟨Z1008,Z2222,Z3187,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u86 Z1126 86) u94 94),Z2332,Z3263⟩,⟨Z440,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2590,Z3699⟩,⟨(R u7 Z719 7),(R u29 Z1565 29),Z2767,Z4071⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2937 121),Z894⟩⟩,⟨⟨Z183,(R u71 Z1169 71),Z2382,Z3319⟩,⟨Z493,(R (R Z1366 u28 28) u155 155),Z2645,Z3854⟩,⟨Z768,Z1606,(R u86 Z2797 86),Z4140⟩,⟨Z919,Z2011,(R u57 Z3012 57),Z919⟩⟩,⟨⟨(R u71 Z330 71),(R u86 Z1212 86),Z2465,Z3390⟩,⟨Z551,Z1431,(R u60 Z2665 60),Z3972⟩,⟨Z797,(R Z1655 u94 94),Z2836,Z797⟩,⟨(R Z969 u67 67),(R u121 Z2102 121),(R u57 (R u29 Z3124 29) 57),(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z369 71),(R u57 Z1239 57),(R u121 Z2516 121),Z3521⟩,⟨(R (R Z651 u69 69) u93 93),(R u29 Z1510 29),Z2700,(R (R Z4025 u42 42) u106 106)⟩,⟨(R u1 Z823 1),Z1822,Z2903,(R u1 Z823 1)⟩,⟨Z1018,(R u60 (R u44 Z2233 44) 60),(R (R Z3209 u94 94) u122 122),Z1018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448948 ok2448948)
