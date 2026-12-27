import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s1717802 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12482723847) (lf 286725) (lf 286725)) (lf 1368103) (lf 1794255) (lf 139104127590573)) (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 7449468971) (lf 121510330671253) (lf 208915598770268)) (node (node (lf 30238650343447) (lf 123158724870216) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 123709890928845) (lf 3522857)) (node (lf 53330676293663) (lf 175926222913568) (lf 57731273252903) (lf 3539287))) (node (node (node (lf 2483200005) (lf 15301927012) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 15906611405) (lf 130857454665904)) (node (node (lf 14026940557) (lf 105565330604086) (lf 14026940557) (lf 14026940557)) (lf 35737416622121) (lf 5973385289) (lf 3227907)) (node (node (lf 18143619751945) (lf 126458065109076) (lf 18143619751945) (lf 18143619751945)) (lf 11585104749883086422042) (lf 6376087583) (lf 3522869)) (node (lf 123708011454609) (lf 55530236715013) (lf 57731273498665) (lf 3539301))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1237127) (lf 1237127)) (lf 1044931881915957412) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 1677893651) (lf 13893058618) (lf 1677893651) (lf 1677893651)) (lf 12953460881) (lf 123709622395033) (lf 3244303)) (node (lf 1269787) (lf 138550948823212) (lf 1013431976714764448) (lf 3473729)) (node (lf 55528088969251) (lf 1630279) (lf 1908905) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 123156577386536) (lf 92919001391241) (lf 92919001391241)) (lf 59926672416811) (lf 981901281160872082) (lf 8389615707)) (node (node (lf 99516071190675) (lf 13422362691) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 68725718605909) (lf 3391773)) (node (lf 2214846487) (lf 96111964126363120197550110) (lf 1876069) (lf 3244363)) (node (lf 125906229436579) (lf 128107132035269) (lf 68726792429613) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 1105987) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 1679437) (lf 7449960495)) (node (node (lf 1302663) (lf 105565196386356) (lf 1302663) (lf 1302663)) (lf 91277957943850287122169894) (lf 990909030104334484) (lf 139105000063196)) (node (node (lf 3691175955) (lf 14227767375) (lf 3691175955) (lf 3691175955)) (lf 1396146124410372118) (lf 1008927827197329612) (lf 3391789)) (node (lf 4362346513) (lf 581699) (lf 13208364209916567371814) (lf 3375457))) (node (node (node (lf 13221568645) (lf 16912539772) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 778319) (lf 1007667)) (node (node (lf 14027071633) (lf 12214460470) (lf 14027071633) (lf 14027071633)) (lf 35737416572945) (lf 5973286937) (lf 3350935)) (node (node (lf 10330573015638421454856) (lf 138553498501216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12953542837) (lf 1843297) (lf 3473719)) (node (lf 2886000675) (lf 97926681079912863791333380) (lf 15638257893) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 138548666662936) (lf 22541666164741) (lf 22541666164741)) (lf 1400875) (lf 15101206729) (lf 2023655)) (node (node (lf 5704425491) (lf 126456320278586) (lf 5704425491) (lf 5704425491)) (lf 3959857203) (lf 1794139) (lf 3490067)) (node (lf 10404369013426501148690) (lf 4362592315) (lf 1859683) (lf 3178821)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 7449976939) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 98967589650476) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11068532859376786292772) (lf 12544200349672429731860) (lf 1007675)) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 68725987057749) (lf 3359011)) (node (lf 6375596055) (lf 106115691372719) (lf 13134568226422340206628) (lf 3211601)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 13429788191944845393964) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 1695751) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 6241755205) (lf 16040911023)) (node (node (lf 1695919) (lf 12080242740) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 5570617367) (lf 210014909087838)) (node (node (lf 100615985504407) (lf 15301640271) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 1135030266232471756) (lf 3359023)) (node (lf 53328528744465) (lf 1630403) (lf 9076870068535266394310) (lf 3490145))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 1827023) (lf 1666398938913718322)) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 12953460911) (lf 53332287234073) (lf 3522821)) (node (lf 119307280490633) (lf 16980074677) (lf 12986944728738600517712) (lf 3391803)) (node (lf 87650737709102135901454371) (lf 117111478853765) (lf 15638257833) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 102265856147496) (lf 40133852274697) (lf 40133852274697)) (lf 58827831861283) (lf 1728595) (lf 16510681304)) (node (node (lf 5704458261) (lf 109964048269376) (lf 5704458261) (lf 5704458261)) (lf 3691405347) (lf 14967087323) (lf 3375385)) (node (lf 6241345557) (lf 4362592287) (lf 7181492323) (lf 3375433)) (node (lf 55528088969221) (lf 40136939708425) (lf 7449960491) (lf 3375485))) (node (node (node (lf 5167751181) (lf 11543273516) (lf 5167751181) (lf 5167751181)) (lf 15906250925) (lf 121510599237843) (lf 16980598971)) (node (node (lf 954862087250813074) (lf 15302418532) (lf 954862087250813074) (lf 954862087250813074)) (lf 169328347856916) (lf 8389402717) (lf 3178789)) (node (lf 14966595743) (lf 864796144299262110) (lf 130307766132933) (lf 3473749)) (node (lf 125905692565637) (lf 8560262142083443753096) (lf 139104127639781) (lf 11274616839)))) (node (node (node (node (lf 1089541) (lf 14228185172) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 14832771277) (lf 130857723298000)) (node (node (lf 5435957257) (lf 125356405981236) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 1540279456575832086) (lf 1720442135247568958)) (node (node (lf 1253401) (lf 16912449615) (lf 1253401) (lf 1253401)) (lf 1107989974220062870) (lf 794719) (lf 3391797)) (node (lf 123708011454623) (lf 46734412161093) (lf 9076870068535266164902) (lf 3391845))) (node (node (node (lf 188423) (lf 13087473688) (lf 188423) (lf 188423)) (lf 10920940888539839889416) (lf 44535388905489) (lf 2023603)) (node (node (lf 12013707411) (lf 12482797626) (lf 12013707411) (lf 12013707411)) (lf 12953460909) (lf 14564368585) (lf 3211529)) (node (lf 972865490711134356) (lf 16980123821) (lf 12986944727638820388896) (lf 3350935)) (node (lf 15235080355) (lf 8412670172896167502018) (lf 15638241481) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 109962437656616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167022243) (lf 745555) (lf 1900760)) (node (node (lf 3556941829) (lf 123158187999296) (lf 3556941829) (lf 3556941829)) (lf 12282405043) (lf 1810525) (lf 3490073)) (node (lf 1279072873855795220) (lf 4228341807) (lf 15369789603) (lf 3490121)) (node (lf 55528894275589) (lf 99135754527523827993837576) (lf 68726792478821) (lf 3473789))) (node (node (node (lf 385031) (lf 13892943916) (lf 385031) (lf 385031)) (lf 3288719399) (lf 117112149942421) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 8389369933) (lf 3408169)) (node (lf 2214846489) (lf 175926223028272) (lf 1044961022799544484) (lf 3408215)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 16980484301) (lf 12080021511))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483354682) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546787) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 1302673) (lf 138550008840236) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 990910679573217476) (lf 16980599021)) (node (node (lf 2080579607) (lf 125357748158536) (lf 2080579607) (lf 2080579607)) (lf 34638307581975) (lf 139103322218709) (lf 3195179)) (node (lf 2214797329) (lf 12953460897) (lf 61029808365607) (lf 3359067))) (node (node (node (lf 78582687194285503361908741) (lf 15435874311) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486285992611741450374) (lf 1695823) (lf 129757943038128)) (node (node (lf 10805715081) (lf 12214362166) (lf 10805715081) (lf 10805715081)) (lf 35737416605737) (lf 5973385241) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 138552693194836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 94905178124557991190806554) (lf 778271) (lf 3359031)) (node (lf 1008894837821472912) (lf 55531042086981) (lf 57731273269289) (lf 3359079))) (node (node (node (lf 1368199) (lf 123155503644696) (lf 1368199) (lf 1368199)) (lf 1044928033423917192) (lf 123709085556937) (lf 1859763)) (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 15101272217) (lf 3260687)) (node (lf 3959676955) (lf 138551351476396) (lf 1013431976714698912) (lf 3506497)) (node (lf 29140078338083) (lf 6912811079) (lf 15638012073) (lf 3473779))) (node (node (node (lf 110512261243017) (lf 125355600674856) (lf 110512261243017) (lf 110512261243017)) (lf 59926403964965) (lf 1744981) (lf 8389615675)) (node (node (lf 117108257235091) (lf 13423370312) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 6241869909) (lf 3440925)) (node (lf 4228128799) (lf 106115691405495) (lf 59930430971973) (lf 3293515)) (node (lf 99517413531813) (lf 128106595131529) (lf 59930162339885) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 1597575) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 5436448837) (lf 7449927727)) (node (node (lf 1433735) (lf 12080144436) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 990910679573102740) (lf 8255299679)) (node (node (lf 3691241495) (lf 14228774996) (lf 3691241495) (lf 3691241495)) (lf 1396149973036613654) (lf 1135030266232520916) (lf 3440941)) (node (lf 6509830161) (lf 680003) (lf 13208337187768711561254) (lf 3408225))) (node (node (node (lf 10000375941) (lf 92369177608216) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 909391) (lf 811091)) (node (node (lf 14027202705) (lf 13893025846) (lf 14027202705) (lf 14027202705)) (lf 11215841098488869093392) (lf 53332287332425) (lf 3449251)) (node (node (lf 10330573015638421438472) (lf 126459138850916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12953542829) (lf 53332690051153) (lf 3506487)) (node (lf 3422871587) (lf 97926681115943859833552900) (lf 128108608659625) (lf 3506535))) (node (node (node (lf 40133852209157) (lf 94569274638376) (lf 40133852209157) (lf 40133852209157)) (lf 32438747504683) (lf 14027399313) (lf 2023607)) (node (node (lf 46732801122323) (lf 138550948364346) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 6376104027) (lf 3211543)) (node (lf 119857371898002) (lf 35738356211743) (lf 6913040483) (lf 3227973)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 7315742763) (lf 3449251))) (node (node (node (lf 3020038157) (lf 100067101294636) (lf 3020038157) (lf 3020038157)) (lf 11068532859376786243596) (lf 12544182333624451366932) (lf 8255135803)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 6510321749) (lf 3391779)) (node (lf 10805829787) (lf 106115691372703) (lf 13134550210374361710628) (lf 3375445)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 15906726117) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 1105999) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 7315497029) (lf 1076488969238724782)) (node (node (lf 927837191354318982) (lf 13893009460) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 6375923735) (lf 210014909087806)) (node (node (lf 100615985488019) (lf 15302516836) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161190) (lf 1826911) (lf 3309873)) (node (lf 53330676293657) (lf 1728707) (lf 9076870068535266394278) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 102264782405656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128457) (lf 1958095) (lf 2056439)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 106114751766697) (lf 123709622493385) (lf 3547567)) (node (lf 119307817394313) (lf 16980074669) (lf 12986944728738600517664) (lf 3473723)) (node (lf 11208532131) (lf 125907571875973) (lf 1908965) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 10994736874783114616866) (lf 696403) (lf 2015464)) (node (node (lf 29138736029701) (lf 12885549120) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 14832853147) (lf 3408153)) (node (lf 2214764557) (lf 34638576148527) (lf 6913024035) (lf 3408201)) (node (lf 29140078338053) (lf 44535120437257) (lf 16040960235) (lf 3391869))) (node (node (node (lf 139271) (lf 13087637548) (lf 139271) (lf 139271)) (lf 15906218149) (lf 119311307530437) (lf 16846250171)) (node (node (lf 7822230218758660702340) (lf 15435874371) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387137825643986964) (lf 68725718556749) (lf 3211559)) (node (lf 12819095703) (lf 860289795624386718) (lf 128108474179749) (lf 3490133)) (node (lf 125906229436549) (lf 647245) (lf 16980484325) (lf 11275395112)))) (node (node (node (node (lf 1409359877) (lf 15033171975) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 15906513101) (lf 130857723297968)) (node (node (lf 3288604689) (lf 126455917625396) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 1540282755513368598) (lf 3162371)) (node (node (lf 18143619768341) (lf 16913129596) (lf 18143619768341) (lf 18143619768341)) (lf 9076653868811560468630) (lf 6510338079) (lf 3424565)) (node (lf 106113677861009) (lf 55530505183301) (lf 9076870067985174806694) (lf 3424613))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 10920940892388331929608) (lf 53331750395921) (lf 2056419)) (node (node (lf 10403111059) (lf 13087752250) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 119311307448473) (lf 3293449)) (node (lf 972861642219094152) (lf 16980025517) (lf 123709890961617) (lf 3375425)) (node (lf 8338730055520019054755) (lf 7822338331541218279556) (lf 15638241449) (lf 3482023))) (node (node (node (lf 92918464454789) (lf 11274936360) (lf 92918464454789) (lf 92918464454789)) (lf 1053937981860438178) (lf 679955) (lf 2056315)) (node (node (lf 5704425477) (lf 125357211287616) (lf 5704425477) (lf 5704425477)) (lf 12550840499) (lf 53332555817045) (lf 3522841)) (node (lf 1279072873855795212) (lf 4228341791) (lf 15772475619) (lf 3539273)) (node (lf 88255274378863047984037892) (lf 99135754527527676485877768) (lf 59930565189677) (lf 3506557))) (node (node (node (lf 647199) (lf 116559775957036) (lf 647199) (lf 647199)) (lf 4228259887) (lf 121510599237829) (lf 208915598884972)) (node (node (lf 17044108140563) (lf 13422420040) (lf 17044108140563) (lf 17044108140563)) (lf 12148056213) (lf 123709890978005) (lf 3424553)) (node (lf 4362346527) (lf 175926223028256) (lf 1062975421309026468) (lf 3424599)) (node (lf 8412526037914533249156) (lf 1695949) (lf 16980484269) (lf 12080701492))))) (node (node (node (node (node (lf 1106053) (lf 12885426183) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 1925339) (lf 1957999)) (node (node (lf 1433745) (lf 100067638165556) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 990910679573217428) (lf 16980599005)) (node (node (lf 3691192343) (lf 126457259802696) (lf 3691192343) (lf 3691192343)) (lf 1396149973036711974) (lf 139103322218701) (lf 3244331)) (node (lf 4362346521) (lf 106115624206496) (lf 61029808136231) (lf 3440987))) (node (node (node (lf 10000343173) (lf 15436144742) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 663631) (lf 1007715)) (node (node (lf 11879456905) (lf 13087719478) (lf 11879456905) (lf 11879456905)) (lf 26941055115281) (lf 6510288969) (lf 3293443)) (node (node (lf 10330573015638421454868) (lf 125359358771296) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12819325083) (lf 123160269275294) (lf 3408183)) (node (lf 1335331) (lf 55531042021381) (lf 57731139051561) (lf 3408231))) (node (node (node (lf 1630343) (lf 125354526933016) (lf 1630343) (lf 1630343)) (lf 1044931881915957384) (lf 14027432137) (lf 1728691)) (node (node (lf 46730922074131) (lf 123157785346106) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 14564270233) (lf 3293455)) (node (lf 3959644179) (lf 1564735) (lf 1013431976446263456) (lf 3522881)) (node (lf 55528357404707) (lf 98531217785703672605851654) (lf 15638012073) (lf 3506547))) (node (node (node (lf 6198790635083801870468) (lf 126455112319016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 59926672416805) (lf 46734814781461) (lf 1007723)) (node (node (lf 117110136283283) (lf 1695811) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 8389369947) (lf 3490077)) (node (lf 2080595991) (lf 106115691405487) (lf 59930162274341) (lf 3342667)) (node (lf 125905692598437) (lf 128107132035209) (lf 68726792233005) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 13422362631) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 6241787981) (lf 13503516619794991923246)) (node (node (lf 1433759) (lf 13087703092) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 5973368855) (lf 8255299647)) (node (node (lf 84022336846697872777953286) (lf 15033172047) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579116744491030) (lf 1135030266232520908) (lf 3457325)) (node (lf 6510092321) (lf 811075) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 11074183301) (lf 94568200896536) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 1712335) (lf 811059)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 53332287332377) (lf 3482023)) (node (node (lf 119307280507029) (lf 138553766936676) (lf 119307280507029) (lf 119307280507029)) (lf 16980123835) (lf 53332690051105) (lf 3522871)) (node (lf 6644097059) (lf 125907840344261) (lf 1908967) (lf 3539303))) (node (node (node (lf 40134925950981) (lf 98967321215016) (lf 40134925950981) (lf 40134925950981)) (lf 32438613270563) (lf 15101206673) (lf 16577781943)) (node (node (lf 1677893637) (lf 12885450816) (lf 1677893637) (lf 1677893637)) (lf 3557187603) (lf 6241869907) (lf 3227927)) (node (lf 2214813717) (lf 4362592311) (lf 7181475939) (lf 3211591)) (node (lf 29139809902597) (lf 1646665) (lf 7449960547) (lf 3187075))) (node (node (node (lf 5167521805) (lf 102266124582956) (lf 5167521805) (lf 5167521805)) (lf 15906218155) (lf 12544200348022960848916) (lf 16980599019)) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (lf 1387137825643986964) (lf 68725987057741) (lf 3457315)) (node (lf 10805829783) (lf 105015911309487) (lf 13134568224772871192612) (lf 3391829)) (node (lf 99517413499013) (lf 8560262138234951729288) (lf 16980484331) (lf 10200743943)))) (node (node (node (node (lf 1597603) (lf 1695879) (lf 1597603) (lf 1597603)) (lf 100616656707747) (lf 7315628109) (lf 15906709713)) (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 1540282755513466950) (lf 210014908956734)) (node (node (lf 711652314142883974) (lf 15435874383) (lf 711652314142883974) (lf 711652314142883974)) (lf 1107989974220161174) (lf 6510338139) (lf 3326257)) (node (lf 53330676293649) (lf 1859779) (lf 8781695141208057757862) (lf 3539297))) (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 1712209) (lf 2023651)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 15101272277) (lf 3383707)) (node (lf 720660063086346376) (lf 12953493677) (lf 12986944728738600452128) (lf 3522875)) (node (lf 11476967587) (lf 125908377247941) (lf 15638241481) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 11274838056) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318601250) (lf 6107603027) (lf 2015448)) (node (node (lf 46730922074117) (lf 13893107776) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 14967070931) (lf 3424537)) (node (lf 6241394709) (lf 34638576148511) (lf 15504023779) (lf 3424585)) (node (lf 55528894341157) (lf 57729796874249) (lf 9224444023324234498218) (lf 3416479))) (node (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (lf 8707655931444491223180) (lf 119311307530389) (lf 16846119099)) (node (node (lf 954862087049461892) (lf 15436636262) (lf 954862087049461892) (lf 954862087049461892)) (lf 1387137825643986964) (lf 6241820749) (lf 3309863)) (node (lf 14966579351) (lf 1581121) (lf 1062977070778040516) (lf 3539285)) (node (lf 6641602578041397330052) (lf 745551) (lf 15906676941) (lf 11543085063)))) (node (node (node (node (lf 2483101701) (lf 15033491552) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 14832738501) (lf 1071986469257216176)) (node (node (lf 5436088337) (lf 138550545711156) (lf 5436088337) (lf 5436088337)) (lf 26941189365801) (lf 1777753) (lf 3187075)) (node (node (lf 13745439023113) (lf 123159530176596) (lf 13745439023113) (lf 13745439023113)) (lf 11585104751532957909034) (lf 6510338079) (lf 3473717)) (node (lf 123705863905425) (lf 55531042054213) (lf 1908841) (lf 3457381))) (node (node (node (lf 581639) (lf 10201194520) (lf 581639) (lf 581639)) (lf 10920940892388331913224) (lf 53331750363153) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460905) (lf 14564368537) (lf 3162383)) (node (lf 972865490711134344) (lf 105565599989932) (lf 123709622460577) (lf 3408193)) (node (lf 1351717) (lf 8412634141899923931268) (lf 128108474212521) (lf 3359091))) (node (node (node (lf 92919001325701) (lf 13892911144) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430763) (lf 14698586323) (lf 1024123)) (node (node (lf 5704687637) (lf 126456722931776) (lf 5704687637) (lf 5704687637)) (lf 12148170915) (lf 68725987057755) (lf 3195163)) (node (lf 1279072873855746060) (lf 4228309039) (lf 15504007331) (lf 3162443)) (node (lf 99517145063587) (lf 99135754527527676485861384) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 7449485359) (lf 121510599237781) (lf 208915598884956)) (node (node (lf 30238247673875) (lf 13893173320) (lf 30238247673875) (lf 30238247673875)) (lf 99517749035156) (lf 139103322218715) (lf 3457321)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 1062977070777794724) (lf 3473751)) (node (lf 8412526040113556504708) (lf 1794253) (lf 15906480301) (lf 12214255623))))) (node (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 1053962173398220994) (lf 7449960551)) (node (node (lf 1695889) (lf 102266661453876) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 972894631594852500) (lf 16980484317)) (node (node (lf 2080563219) (lf 138551887888456) (lf 2080563219) (lf 2080563219)) (lf 1396149973036711958) (lf 139103053717709) (lf 3309867)) (node (lf 6509830169) (lf 565315) (lf 13208364209916567371846) (lf 3318163))) (node (node (node (lf 11074084997) (lf 16912449543) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 647239) (lf 1007699)) (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 35737416605713) (lf 6510288921) (lf 3326211)) (node (node (lf 10330573011789929414664) (lf 126458870415456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9224227823600260169882) (lf 122610177917086) (lf 3424567)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 15638257893) (lf 3424615))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 3556941843) (lf 125356808634426) (lf 3556941843) (lf 3556941843)) (lf 3691421747) (lf 1008925627771322520) (lf 3326223)) (node (lf 6107389979) (lf 35738356244535) (lf 1013430876934635680) (lf 3547567)) (node (lf 55528894275619) (lf 927851487757353094) (lf 1925227) (lf 3539315))) (node (node (node (lf 7379382255801213173892) (lf 138549740404776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11068262641749675245580) (lf 12544200349672429731908) (lf 1007707)) (node (node (lf 99516071190661) (lf 14227767363) (lf 99516071190661) (lf 99516071190661)) (lf 12550824099) (lf 53332555767885) (lf 3522845)) (node (lf 4228112407) (lf 106115691405471) (lf 13134568226422340206660) (lf 3178833)) (node (lf 99517145063557) (lf 8560262142083443769540) (lf 13429720636300764741676) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 7315529805) (lf 16040943847)) (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 6376022039) (lf 7449862207)) (node (node (lf 100615582834835) (lf 15034081376) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841239) (lf 1135028616763703500) (lf 3522861)) (node (lf 35736342700049) (lf 1614019) (lf 13208364209366475784230) (lf 3473761))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 57727649128487) (lf 1695943) (lf 679987)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 48933972287513) (lf 3514795)) (node (node (lf 119307817394327) (lf 138553901154406) (lf 119307817394327) (lf 119307817394327)) (lf 12550840493) (lf 53332689952801) (lf 3359035)) (node (lf 6644129827) (lf 125908377215173) (lf 15638257865) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 8265082710607389065360) (lf 16577798361)) (node (node (lf 3556974613) (lf 13087801408) (lf 3556974613) (lf 3556974613)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3277079)) (node (lf 6241394715) (lf 4362592303) (lf 6778806307) (lf 3227975)) (node (lf 55528894308389) (lf 44535120453701) (lf 8255299691) (lf 3219847))) (node (node (node (lf 3020005381) (lf 105564659515436) (lf 3020005381) (lf 3020005381)) (lf 11879686309) (lf 12544200349672429617172) (lf 16980599003)) (node (node (lf 810731505810817156) (lf 15301640259) (lf 810731505810817156) (lf 810731505810817156)) (lf 169328347856932) (lf 6510321741) (lf 3522851)) (node (lf 12819112095) (lf 105015911309471) (lf 13134568226422339960868) (lf 3424597)) (node (lf 125906229502117) (lf 8560262142083443769480) (lf 15906726061) (lf 10201653272)))) (node (node (node (node (lf 873787397950718084) (lf 14227767303) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774371) (lf 14027432133) (lf 15638077617)) (node (node (lf 2214731785) (lf 123157382692916) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 1540282755513466902) (lf 210014103650366)) (node (node (lf 819742003734659206) (lf 15436734566) (lf 819742003734659206) (lf 819742003734659206)) (lf 1107986125593821334) (lf 6510338139) (lf 3375413)) (node (lf 106113677910169) (lf 1613893) (lf 9076843046387410583718) (lf 3375461))) (node (node (node (lf 73735) (lf 10201096216) (lf 73735) (lf 73735)) (lf 10920940892388331929636) (lf 53331750395977) (lf 2023635)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 123709622493337) (lf 3178761)) (node (lf 7969714099905612644488) (lf 16980123829) (lf 12986944728738332016672) (lf 3277119)) (node (lf 11476983971) (lf 125908377182341) (lf 15638241449) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 13087604776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204227498147) (lf 5704933395) (lf 16510681304)) (node (node (lf 46732801155093) (lf 116561118134336) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 9224371956933029675162) (lf 3473689)) (node (lf 6241394701) (lf 4228341815) (lf 15772459235) (lf 3457353)) (node (lf 55528357404677) (lf 99135754527527676485877828) (lf 1941613) (lf 3441021))) (node (node (node (lf 647185) (lf 11543371820) (lf 647185) (lf 647185)) (lf 3288719403) (lf 121510330785989) (lf 2072701)) (node (node (lf 954862087250813060) (lf 16912449603) (lf 954862087250813060) (lf 954862087250813060)) (lf 169328347742228) (lf 8389369941) (lf 3375401)) (node (lf 1318945) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3359063)) (node (lf 8412526040113757855906) (lf 876623) (lf 15906676909) (lf 11543830572)))) (node (node (node (node (lf 4630585349) (lf 15301640199) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 15906480325) (lf 130857723101360)) (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 6510288981) (lf 3195139)) (node (node (lf 18143619768329) (lf 125358553464916) (lf 18143619768329) (lf 18143619768329)) (lf 11585104751532957909018) (lf 778331) (lf 3506485)) (node (lf 123708011454617) (lf 46734143692805) (lf 57731273498697) (lf 3506533))) (node (node (node (lf 1122439) (lf 13892780056) (lf 1122439) (lf 1122439)) (lf 128104984289417) (lf 12396576851988690042896) (lf 2056371)) (node (node (lf 1220629) (lf 12482895930) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 15101272265) (lf 3211535)) (node (lf 972865490711117960) (lf 138551351525556) (lf 1013431976714764496) (lf 3440961)) (node (lf 29139809902627) (lf 8412670172895966150788) (lf 1908937) (lf 3391859))) (node (node (node (lf 110512261111941) (lf 116559507521576) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 14295916691) (lf 8389615723)) (node (node (lf 46732801122309) (lf 138551351017536) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 6510321755) (lf 3277083)) (node (lf 1302559) (lf 4228309023) (lf 15772442787) (lf 3195211)) (node (lf 125905692565667) (lf 119311039013061) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 119311307415701) (lf 1711436586065690716)) (node (node (lf 1677910035) (lf 116561655005256) (lf 1677910035) (lf 1677910035)) (lf 1499191) (lf 139103053766869) (lf 3506473)) (node (lf 53328528793625) (lf 1441187619047604256) (lf 1892455) (lf 3490135)) (node (lf 8412526040113757855876) (lf 1925325) (lf 139104127590605) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p1717802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26f2579c105060d2bc61e1858a942719e43ceca130f392b163198a05896a195236dc4b115891b6650286d88dab1f2c36a46b38d661b6a35fc6bf00fd2bbe16481cf05da2bb638c812a95d7105c3114ae9868a0e1249dc63d0a8e105c24146b58d6a041449d4ae78b5e1942356c6ad0df92b9621f807f0ece1f3435e4ae3843a0c4a570c95504791bee3e586fa95bf169c2bb4add81a22b1256dc2cf068e082c55889c9047525564aa86fa95b325543aa47618ec20fe24c5c18506f51db64c5876c8df31e6437c49eb8a96159a3dec54b08a611ac4f587bd0ed52b5e31986528f7b1f843de4ad5898a195a296c52d02492b4e256819302492b4606e84eb15952b3e2b5862b08d52b2e2558aca959b0e744fe4acb873a11ba562c18715892b2625f85b90ca12b1e2578ac580aa04aa561c4c30ca92b0606b846a89831304528457b876a15ea55fc7930db1251e31d8557128e1a2255ec317062603e41a28abb824a2ae61bb8ab792aa1b52559c2c912fd2a5654a81eb15652ad616c83169567090c2bb8579083e00a41dd4ab184160c12557c59d0ace15bc2a581d5039e22042d8884a856f021415b837307092ab601c803b06112aae526867c955315a4312867a954f16841058236954b082c2d18238954716cc3294aa1832626bc33d4a9f8a0612d4245477781ae0bda0ffc7e10eed07de0fb800903fd2a76269814a8577066c15d8384953716ec54cc1eb04852a5e22e8488952b07ac1db85789527183c30c4a918c1e156c2c84a8f833e151a546c1bd05dd2a2e1a683789513117424147df8fbe1f8438b4a8792b21f42157c2af01252a162ab8574950703a4243475d85820ac4049469d8d3a1d741fc4a818a321a5a53fc2c905dd29f618383050212083c10686a294f7197433d4a798f961f5a53bc453092d29d61ec809907ad29ce06b84af05e218bc2354a718a961622537c669063929b6314869494d71894314856b14d3253c1774a67852e0a341224a658fae1dbe3e5876e94c70d5c1834a618c5219f252fc3af0ae91b963af83f88d5f1abc3724a5d8972195a1b3c5f311b50d961b2836694b7146434a4a598e76295e3348a558a321ad43ef869484cf17144f8425584ce09ac2e5825494a716fc3284a518886151a527c4490982151a526c9a10fa1292e15e8a49848a06cc1234a4786c60c52522c5c5147d290e2a58a0a9483261c2354a3f8c96195a51ec2af048928ee4f98380947315542ba46e18faa1b8251bc381146b27cc17b4a338be615da518c5d7145f13643444a2d856a17ec3114a2b83c628a615a8246944f107c20e8688944b130c32c4a23868e0dda510c65d0bc219ea50fc95f0b152876331867c943712744fe4a198c920f2a50bc6350aed28563c5853694271eec3ec4a118566078c1234a0f875e15e2506c19f098604f2505c94f0ad50d9e1b3809294131e743dd8770940f18e418c4a058f261f6a501c6ad0e392806216842f07dd1b9e35986e68e1b1eec38647998faa1e62355c6ab0f1927fe32e869293fb114c23549fb89ee19fa4fcc56b0a96237236ec7cf0db91c263ea87088e171c6c3e5870a935326a43b6496792ce1e624fbc2b5057a21ba4fac37705da27ce49c873c8e071f3c38149f1898a19624f7c4b913db171432c48e991d2005a4f5c4530c6127a622483ee93cf12fc32c49e59032242c04949e38892151a05ec45f01792786385879b8f961e6a45dc8bb1006005a4efc5b90cb1277615e861a93b70af412249d9857a18822c1c5830d25275e325865493ab19242d4865093a716ec32c49d1868e25724e7c691139b26843c449cb8c6619524e4c9590ded271e2ac8578938b0a8c43a49c386ae1a524e0c1250e471c8c3f086d0937f01fc1fc86bf0f9e1d7a4dec313062e05cc08a49bb8c720bf24dbc9b70e4526e632084730af126de35a873b06f526d62d98650936712d42818484936319242d48652935f25941c047918f261e424d6c4bd0cad26ae29987d38fa626a63ea878a934f0d341bd49a58d26263e4c787de8f4f1f2c3d3472d8d661cb24d1c4eb031a14ca4d0c7e10fbd267e3d387cb0fc9267616c8314933719c432349998a3214ca4cbc7e50e4f1f2c39349958fca264e3e5877a93231174323498f8fc21cea390c6b30e41160618485810931263609387198e32262e3ea86d2931318c433e87bd0fc21f424c3c7730e3d261627b867c93071ef431846c7837a15da35bc2bd032e0e1202cc07f00b21af43e686b68d5301fc35486c6930313c4299497f83920bba4bec1d505dd25ee0cc81a1012525e62eb867e92ef17dc0f7857692eb073c1774973859219fc1788971927e1f5a3b9c6af0ee525be16482f092db12744b5c45308d125a64b2837a92cf1f5439e49658e7a258e3ea87d292c312f432a495f8f2e1e8e3f087a292bb0a8c1058377060a256e39d89598fc21c8a0fcc007002207e24abc5c10ca525563e5873e92a705740ac806f028a050c351c00300fe1a7c3e786be8d43000c35186a092a315a44a7c71d129b1eec3ce494b858e0bc23a2c6b30e8925263ea876c928f13f42828406928b000c1fc86a10f921d824a1c5030d112506202850e927f1aac38d493d889a0afc310493b8e460c1a49cc7d50e3124de45e88c711860e7423349358216146c1a584970c5e0c1a499c4df0a2a14ca498c3af0905) (ReplayFast.packedGroup 6 0x2e5645b88cb066e221a5c9cb91120e19541678649125e0d5c55883c308a60414395876309312e460688b8d820a2e34368812700aa234419b888e971b04145c64b8f824e1b445c6c95914c523b645288ed10d6213c418889f054623c60c283810e7626841a488f0971722bc275899891e319a434a85130a32150445748ed91e223b4251882a91db23b4251882c91db0a8c25188ed10652e2624f8842960f0b3c1a38b0706f123c64788851170f2e1441548f1970e20b44788832970f2e0c4368b85859e0d1c583898a9707061406882a307021cfc36a8b81820a04925bfc5a90aaa2c262bc857713a3107c1dd48f9849a29ba47ac0d1030a23d41a3886d117a0a8c02a8381156e04aa47ac37b0e761cfc4ac86d5024a04ac0248055009e238447d88bd10720b3c0808203060923c615188ed859e0d1c1bc873b12b22ac4474c84711c71924467c5ad0ca1229646188951082217c49188ad10f6215c446c33711ad21ce0e5823c90af06141518b0890730b3c10383049033216c42a86a2902b18f4242480b91d6243440d86a28fc30b1c3e582f10fab24e439247cf8aae191a3e6c2cb059a1a8205ec2e901791f2e16383068f930b1c18245958b2a18d42cc47c780261f023e2c51916791bc61c7848883b71a6c35086f10ec2177c0ed47c3859e274200bc81d002d1efe41487be8f771fbc3dd47a98ffe1ea23c9c8070f251e1e3fd87868f8320644744785904a1e123c1c8210f051dfe3f9877e8e9f1fdc3a74739901e1ce2203c815080d0e462178390879710bc1e543c7885e0f1a1e4c42f07910f1621383890789101e4058406802b0054203400b8016101a009c013080d005e47680168f7f23e400b47bb9072005a3d4c8a5002d1e4e46780168f0f223400b478591ea005a3c1c8f1002d1dfe42b80168e9f21cc00b473991c6005a1c9c393002d0e3e1c78016872b0e5400b46a78e721a9a38ac7390e290fe63c383f880ff1e1c03f40038f0e000a35dc7870d751b363e486cc8e8f1f243a746e58f9e1b9234fc7cf0d3d1ac63e686b083631d1c0d840238e8e008a380c7470e011c3e3a3870e8dd71f2c37547558f961d52374c7d50dd11af63ea86bc8e631f5439840b58f2602d23b1c7930efd1d663c987588d831eec36047578f761ea2388c7bb0ead1b263f086c885131f8414446c58fc21b12318c7c30c611bbe3e286308ddb1f1c31846eb8f8218c2374c7bf0c61133e3c284ce8d931e0c26743f98ec60fe2144c711051106c637781b08d8b1ba40d846c18dda06c235ec6eb036102d636480b480ff1b1403f46b18d7a01fa352c6c100fd008e358802280071a9400146a78d4e000a5b5c4a516d52d265a38b48820300e40804a9580162a5215bc083056d1d7e215875e961b0e345864add89562b7202cc03700b12d162518b7e9277140449d4947872a251a531c2cf14c5084601d8210821b00e408642138076084a21fc425087d0ea61c383a88c1b10ac30643ab870e0eaa1d3c387074d015e01b8056878b00f41e24441884a110250cc43316892676325899c87230e4450c43bb871e0eea034c03f00d1019601f806480cf00fc033444f885a113a08ac0410229045e02081168447010c111422180860882112c043044911861c9846087730e3c1dc43bd871e0ef2293c4310a4d1496218852487970e441e543c787220f1a309c4330c250f261c883c896ff114c08284968d871b0c03f4a7989ee29e25bec2cd059607343504b7b820a0c2234fc69f00052de61ce83d88e6b1d1c39a472f8fc21cba4c1c7e113051ed6100830884af095c0dd475f87f218343af87cf0f692be657c82f092e325c417b4b77801a0104002803f01ea04d2532ca650cf92dd6401809305c201040218310900723044014b739056073c4224b718832108430f4b6f8a46147c4df4b6d88ca119a5b5c531079e12525b4c08501060dca53cc0dd14f12d9e218842d0a892d9632e867c8f6f0fec200850e8d871edc3614b63839e21fa5b0c2c715612d7e28c88c496bb19745adc2c714f12d4e04181a106560ada5a4cb4916a50efe1c783be96b30bcc37ec6fd046d2d5e1cb857c88cb18ac232856a96ab1814310471b8cba1c6a5a9c6210c4610842e9840696a3067c2854b4f86d60da40494b4d83aa07244314b4b858e25fa5a4c38f07220f9a4a0c3ff12812d1e219842d0c412a6622984988a2315542c8450b8a220ff4285405f80be2a6253cc71b05e1200e40180928e371c6c53c867c968b15542ab8612968707ac2bb4b4185920bd259fc4590a2a125259ec65d0d291a6e3e6869b00051d2e3e4874a967704140934b3981f2126259bc3d7092a2cd60ff8750966704140c384970ef714cc355c6ab0ef52cc63198b2f8bf21a22596c7a30fa12cae3d186f696530bc4593c98708d12c962e086589647033c58e47658eca0fe2590c129156e0e0258fc54b0b422a9c37c8568963b04ac58dc71905e12c661638308962f18dc2414b15887a0f6a589c2fd0c8a121a588c79d0ad12c3e22984a1073a11ac5048566961b15442a98944961713a42344b09868e0b3c1bb8b0792b62bca582c5bf13cd2c0e313846896030b1c1774101820203f43514aff839e2bf616382f295f7080418b49eb873a27aa57cc62f08d1280e0ff86f68dfb280c37e4af78cfe2996532846895eb18cc4ab4215842a)) (q (ReplayFast.packedGroup 6 0xf0c1ec4bab8946114c5d5859d0b7e16cc2d6888f1132226c02a839d0a960f0c1ec87510eb61d4c0ff87a30e8a25243cc84990b1611ac2b5811b180b08a41c04bab8c962eac3284c0397ee0e025fdc54b0b4215a25d5c18501a20d241bd873b0e7e268436a8bf5158e225c25f888e972f2b845cb4add81a213ac5fd8adc91e30d544788bab0676192c32a8653093a167419b886f0b6616b446d88dd0a96072c2df88d107860154600c39d17ff0f642b58be18f321d4a5bcc771129a15aa478c35511e2192c32a8653093a167419d8acf097e16cc2d68be1054621fc43a8881073a01540c280d107862de25f0c18517c12ff63d0856a979317ec5e44bfb8da625245654be18b3a0b6432583810e7e1b5437d8bed00aa16cc5f048f1913e0cec43582a311e12fe638086b317d92eae5d5888497ef1cec4d08bf58cd20d2452d4bf3839615a25f6c2d9047a08ec0de820105fa0c5c05f80f9024d2f863258be1030a03445f64bf186260c5c0b98b8b816e0452478cb8b11e12fbe45580150016004c3d44bed846e2af61008abc97d7125c5f4c1ff0da12f9e14a81b304452f9625680d109d611a25f1c29504452b7e2aa8ade97c3223c48181cb17bf0cec43a4355906620c432583550592114c5ed884516e6194c2ce85bf0b5a20ec423839d0a9615ac3cb8a6b13052f7606580df12892f6e3258aa297b31a445ebc99509292f561ce856a97a3136c2738764977b24e439e8b9786920de21aac831105e114c32586530b3a195424e8b97108612fc41d85ad0b66211c42283c3073a152c1aa856b0f2e1e7c0ff8759092a0f5c28984350a852e5e32986550a522b3e2df84c686ab072c07ec33b105901d603a892301fa21221a9c105059e1c5c38f895903fe2afc57983090932049c1aa83530416015402787478d4a1d1c1e248bb84161684296422d820a114c25687170e3e07fc55f877304591abe105852d8a96162a116cb450a5a11a20aec5a5073a2b3a07ec0d111960d5c33482cf01fa2ef449440fd86ae19a407e85410a261a544ca8b4481fb127425f8b9680eb01d40ae88b7118620cc19c8b9510da0b1c06b81c905e61c5c38f871d12b207fc55f86af0ee61e443868bd1067221b445f880111820d7c1ae80fd118a08b4344866d0cde1b7c22385430a262d1236fc00b117508b62eb822c81fb12b4452818709d61b0c092853302b21b7c07e851702912f4e24e84af0ca216bc45e4bd1867221b40e482c701ae1ad41794bcf8faa0bca5e6c5170a3a26fa452c04f032204aa176c72d15e5057603a88a502ba0d5c176422d894604140ab8309024e08b41354bc5849a154c36241578946114c082846902ae0492176c2ed17892f2e152806b04d50bb61678bcb067221ec0e482ed0e4a2bca176c93905d92f2e16786b517712f2643c85f9174f002c5d34bc780261e0a5e2c8d71787035c5dbc1050fc12e4622b846882bb0d5c5db8bc3066e21a444a8bbf112e05742a38449111e12bc5c84bc3976e2efc46c88d7059e19a4579886f0e4e1f9434a851302ba15025e0c0150026002c3c94bbf859e19a45decaf317771c9c3f28a5a976f0cec5c6c3391111295e4cb8692914b20d419b8357105e210419c882d059e25fc38b89591562211c32487ef114a210c47184bf078e114c5c687c8914b295c38b4075914a01d44618833134f0b1c5dc8939030a1cf44d34075858e0d1c03a8bbb176e2ee443d81c905db033c1764bbb905a2ed6476873d127225fa03ac2c704be2ed45db8bb9019e0bb40e680749773035c1784bb7868e1ad635a8716976b0d1c163884101ba0bc438b895915622ece4238bb18c922ea25c9c07f0f7218325bcc12b0dae1c1e38883d88ba316945bc4075868e0b3c40b88e71212262c334873b12b21cbc4d08a630dc20c14537869301fa01d410185d10007000c3838252914b2e4c4524baf8c922b9a5d4c5ad0ca52e9e00980150e9d2e8e3348a5a97070b3c57948ed85460de2452c2ff114a23b43fb87ef09462e0a370c357059e1b845314b939726212419d882e9743005400987ba97272e14465833b110d2cce5af85329177005400988ba8dc31b8418247c7802a1f1a476c8ed109a21444278867170e23d619b885291db23b44528b33110621a4416886b174e0344436849d068e23d44c584bf0e7e21f436a810515a52cce47688a51666221445a883117562e2e068849d054606141c0873f0e861b543c8812b00aa229c25f8b8a966723b44528b33109220cc4178ba3068e0a8c1bc87430f2212745c984bf10862e76275818d13312e4e1a382cf05460de439d89591562211c32483c708a60c145c6c201134219a434986050b3615244c14b33914a2e4c0ae46e1840e2e720aecb33172a0b3c24e882711ee24640688b8d097e24a42758187020a049436886d317422564370835302ba0c22599cb95093a2e3425f8453175213ac28c8b32971b034424e8b8d172f2e5c4834b8d81a212745c6483986a620e25d4c8d9174b0cdc44b4b93893a2e0a476c8a511da2e945d48b93110a2eb645a8bab866e22825c9c4a317252ea64268853066e219a5d3c33710dd2e96424882f17470cdc41a4b9397362e4a5d0c2cf0da21b4c4ac86e1060a20e40aec15d040601ac4a94b9f84961a8a5cec20302012e6e2df86589733072c58f4b9780aa04145c74b939726) (ReplayFast.packedGroup 6 0x18142ea4c3b9236005400580130f7d30e60c9837a8d8f242c3634ba18cde19b441f800b174130de2f98688978f17cc5e34c358bf22f025e3c9130bf200540058bc6986717cc44c4c318be621fa617c35f06ba1afa616c3390eee07244364c2b8f9a1d825d0c83f0cda19bc5d04c29831a0dea0f7c87d03de2492613c4db0a65308601c80370251307e206840b08dd304e1c983950c8d302621284290a6d1046234841108d52e5e22a814709c62e5c3644bf987160e1c2354b9788aa132c23443a98d621afc3a4869f08ae11a4235841107512e1e21584290d2123d61c5838d130501d60e0854f08ca260a038c07110a2219c03a88f5170e213a130c85d04c123d64288075109e214c19b835710be20ac5e1884c84cb1f9c3ab858680eb217c41588510c9601d442680d10ca6195447a859d0b7e16cc2d6885910c621941ce854b030a286c1a487750ee21d144a6837d0ace15ac132833b1095290e29484c680eb217c03a882a84c3002c00a80130efd01d603a88530c96035c4b7871f0ee61c5c0ff82c90fe2216c32a849d04c22164229846908d60e641ce839f10c626c443283c3092a126426580ff161a278e334898284c3035c4b78717134212fc5fa886080eb0b2406b864b1836167419c884b154616fc2d68863169a2164432839d14860bd2038c07500e222d449188491196192c130889d13c6237c5cb890700aa12bc329859d0b6616b4496892f073a152c1e183d90ea21d6c3a987a317f21e642c582290ad52e5e582892915df064c4c7c34917ea263c1bd49e38c96306c55186550b3a16fc2d6892d093a241c49788a5181123c606b81cf183d098616480d70c96246447b88270cb62a8c38b871f0e3a1c8449689a1157e1dcc4a681cf183e241c2df8b050cb224a424e8260914b072c19a8882911b12fc5d7465b85922ee22e6c5190d210d6e22986e884c32294130866908a62e8c28c84690dda1a441ad835909ce17344df435581f20c5a130c45509b611a207dc76502061aa2038c07500e2230c42088ad0c9603ec44a82c906aa235c60d83390b3a21ec0e48aa30b7e16b448f88ff12420bbc02a854b0e2e1c7439786ad129a08f42b4829b0bae09841c28689068a196c18e435591862254164884106aa247c60a81cf13e60bba3e3c34911d91b1e00587c686ab0dd42d985f30d1218ec336866f0aee15d419e8031121609bc0ef86230f82105c00940fb8c96210446186530b3a0cec43d85bf0b6623fc48f80550396223419d887b05462e5a038c07506aa23c43638c1300e203ec119c2330b662baa119c59d01ae08cc44f864b0b7e16cc2d68655117a231c464849d073a152c18cc56b0f421e7c390877305e618bc56042338b7e0b245dc87170e5e1c7c55f871d0d5a16cc4a687730b3a035c4f18aef00aa12bc5638c1f0472049c04d88b1103e2444477820104f203e40b0864b0b5a0c5c18c86bf12560b941718345040a08cc3c14aef85360b242ce8875120616b448283850a960d142b4826114dd278e1648bb90e3a253435687170e5e1c8438f859d01ae08f45ac803700920154027820110ea240c45388fb11c216b432589050a9615ac2b483a30bae1a2431f865b06260d14376831d08aa02d2119c66900320c7c0a2869e81f7035c45b886f156607242df85b30e3e1c744688c2711b501c660980d7184607243bb87170e3e1c7439787730e1a25346148c1b11461ff4454889f1162307c61089e301f6175c5e58071046615a42b786250a9a153c1d18761074a0b2435080b5028a0c82119c5a1046622cc471849d097e2bbc0c388ae80e307243bb871d0e1a1c7c5e5826b04d201c403780b493c711542718be508d222bc24e89e2985317cc07d4c1381ae304c2d98339116e236c16481cf0b7e0bcc468871f0e3a309e2578773129a05725b1cb63124d309610080f9063503ee56b8688816b035c164824d0496093c3b087650d421aa422b814501f602d2611cc1b10d530864538c1b8c96194a5e0c8d51781304e06b8c130672228445b88db0c960b240e786511772127438f871d0ee625340ae88d1097e2d8c46c4c138c021a2419c863b0c6622dc2ba865105920e5c24e8c1317711b1e60d86c6983f12bc0ae4c1d8b7e22f260dc0d70b66061460b88c70b7e073c45e8a3b8eee1c6456346c781ae1b1c51d829b0546306c4368aeb10d621fc4b7864b0e2e1c7c38e865113421dcc4a6849d02ba21d425f8bf510f9306e36380d7030a306446088c70bf6073c34486230eee19b4337871f0dbe2afc2228ac71179306606b8c1792de24e439e8b8d86920dea5b1c45317c928ee36380d71476064c5c6889f118e231432581cf0ca212fc3bb88bd0e3a01542d286ad04792bae0e48b628d8f1b1c14d82a3182e1804344863b0cda19bc2bb8575037a1ddc49c873d182a230457586de982f21e42f986230d1218ec336866f0aea105c5d34c158692262a363c0d7030a1b1a609c4530e3e1dcc5604c11807200dc0934a3b9476231c0e78a36971b035c5c64c0b81fe1a82363ca3b181618043448a370c761b1a51dca3b12dd303e1e086050b2130363ab871c981721b45dec1c9146d2eae1a783510d492e365de896e91e301d41aa88f1110e22143258bab171a2a8c43486550ca622640e5849d0b3a16fc2d6888f1136302602a839d0a96301e2b5879f0eb2))) (q (q (ReplayFast.packedGroup 6 0x15ec40088b9117e22f4250811d073a175c344833909b221b449b85e319992b5e2d989cb1186318c45e84a1136223241e1857b066e221c2298c1b0cb2227c26182c7106604145dc84990dbf1d8c38f4233918219bc33686df0a0a18cc4e588c30af60cdc44380dd15ae195424e84c3097e20cc45e85c110a230b4119871f02ee2afc56342339396230c2bd8337110e037419c8055185a1c7c55f8127020a08ca4e5c57b096a275c44f867706ea140c5ca82c70672196432a8ac50c6e1a2424189b30bae0e5c2b880bf05e2231c38e894d155d15ee4e5857b118612d432c457b939615ec65fc8c9197b19243294a2f8ee61caa2bdc57b0bae32f425f88bd145e04762cf811c997b272c32c4bd381ae1f8208ec54b08a6128408e839d09b2159c504ca0908cd272e4e588c30b3a22dc65f88c90c9216bc2d485b10caa22f44638851093a130c1ce883317a6221c19d886d039632f265fc57b0d0e272c461859d0bae16fc45e811d145f17cc463411d89420f0c229854b073a2c3c2b387970f3e07fc3ac8499092a0f5c1ec8513086a047429f84c31065272e2bd84b50a06195431b8483136615c420f802f0b7e0ef22bdc57b118612d428189cb0d1115ee2bd88b7198628ba5e9cbd30633035c18c4c438a7e2b060b88526945f28bc46388c108a6310c32a849d098612fc41988bd073a332c344863f0cde19b436f8409197e11ac56080bf05fa221a65fc39d08a6167440088b9117e1dd43598ccd197e2322666c771129a1c443b587a303fe152c1e18567092a161c53a85c90c162dba665c8bd09b233043ba86b318d233262e088509887114c517859d118e230440088b9117e18cc32486891192136428284fd0a9616fc66086df117a1dac3b885c7073a12841e181ff0f461c444a68567092a161c1eb8a750a3e148c305840f137d28be23184530ca6310c3198a2e998f1db40924cc593061c5a661c57b116e330c34486330ca606f44638655093a130c25f8833117a0e7465ec453197a03442354cc3837a118c2bd88c7116e13642298c43197a16fc660c45308c622f42508936997b1dd43598cbf197a232265fc6490b5e16c432a88bd10a2130c6348832997b1dc44a6859d0a9615ac1ce8c1c9887194c32c864b0c92127426184bf113e232441988bd126e04141e18c430ed515ee2bd8cbd118515ee4608947096a140c344863d0c6615ec24185730ca132f6460894708c616cc2bb85750062194c5828633197901c60bb8070997b289c1dd4cbb942e194a65cc49717d20492658c4bf0ca115ee460866f0cda32c42bd86de996f061c0924c818786320265ac7630f552f8e55a8be3133932ce0f485bb05fa18e432946ff847a1bfc37d8abf0e7e04a41bb80f9020a0d144ce889e8f1f1c443c74cb1918217c42ff86de9953255411d4b1385fa2c4c16f82dd195132be3d1858a995b15542cb4ae195c20e02655cb5f094a0f0c1a68c809667231424e8b32946716dc5194ca9876e0e3a653c14b064d0d2e1a58ca583020dea651c5c50cad32864c382f0993f0e742d28acb051f28242b741b7851e06da64dc1d905e5007e00e801f193531865798c6116890afe06e8c9e836f06dc12d42af857e0aba1e4c6510b5a16fc1e44c9f869a1f8264ec2c7069a0c1a539c939129229ca3a0c37f0eae1d02523c2e1148d0c660e783190c5a18ac64dca4105e522962ce85ad0b8216fc2d9892f10ce241c496854b073a12bc0688319114a237c634876d13f90c660e78318914b2274452856b141227f264cc4eb01a2325664a8c5a992f0b6462f899d062e06cc1b48222992b12b43ba86b3030e2e021f8c44907e1324e3ab8728992300bc1de4c8f8a02111c2a34c8d809203340954c8b8c521a4a644c45908b62512191c24d0645148624c849b08b61a842904c8784b206ea290c7610a421a92642c10301fe1a8a083c9bf0ec2146c350810714ed320e16882d30d3d32062d18c810c5a18ac5588c6109293206105858b0f5a1eac3968763156218bc24a4c7f875e15e463ec641090d31ee256877b168931e62d183c307b20f6c1cb84350aea18642a486050b0d1f665f985e1129a1f6433d4c0f83fe268424a8c0f0d2131be16c8129025603e405f831718be08040de823480eb12ac274867d0fae1e6c3b787d1073a16945658c6f18ce119c2ef85d90c5e115c232876500ea07443534c77898e19625f9c5e117e531d632485970b2231ce14b822098e311ac3b6812698df0e742d28c6d8ace18ac2334c6b889212fc2a34c6981a206145634c6788aa1384632cc570cf9318e2dc89e698c31d8c39549cf939e14c24fec4a313f9317e16c82fc98bb1c443b84c5b894625aa0bcc14302f205625dfc357177d2c2e2568b0a935f26bc33e4c5992c619f262bc7d70ede119a625c90d189531561518aa092ef15544bb4c5388ae11aa16bc2d708ae1ba213ec28504fa08da628c6631309313e13e875e8f6318ac2c547158ec2153c350470385420d3c1bc43f98e061afa156c5e700f30fe43d840738eca1c543538037007601cc03c82ad0475313622a84668c1318243494c4b903623ac4df4c498552063c1c04c4785be1ea2191c16702ca0c8a556caad0ff930466088bf9137d311648888ef103e26fa621c1ff093131060c786a4984b30940944c3f8ab20e521d1c3a30bd13096612823a987b) (ReplayFast.packedGroup 6 0x232c3258c1b0b7e22f432a849d1a5e20cc2618d069a5f192c08388871546231c60d85bf117a0e742d688c90a96167469787750f4227f42b580bf037a317a697c64b12ae214460d85bf117a1acc6344d2d866a21b2695c7d70ede316a599c4f1166534a6067818515db2bb417b4d278c962582692c0bf09b212125d4c2f705de294e06987cc926f12e452948f18d7e1a9434f87cd01860bc2083c1071186192c07b88cb13ae258425a8833118a13c40c384b5166522e632588018b76194a083c9d7093a118c32580f71196200445c88bf11e220cc26284c3117a231422984e91546231c49b876b0ee207fc3d18711129a041c5d488c8820f0e742cf854b078627ac2b58b3f14ea161c2c585df0bb207640e38285020d2c9e06b8b270fba1f5c390876f15f12c9e06b8a610cfa2ee43138b269a4717643b048f191e2306a18cc39d063123c62e085b310a223c44634c1d89b211a2478c1cf0eee1c7c38e8773129a23c460e4d218f361f5c53d4d1f94820bda68ec34f06a226fa5bec2f716fa0bc268dc5bf097228fa4d5c9ab0cf934664d08b3c9a2f1c841774d1586f62adc0944b3381ee232c32e8b330fa71f4c33e4d13804a00b41214d11830e26022ccc5b10b31343e05f8c5e9a1b176453d4b95972a1e2a685c691149b293453d4d09933e1632683c453118a13a45af865d0cfa1f443eb87db03fe1dbc67fc79116d6119a355c6ab092933e607c80471a111b36366810c8e6f317c0de85690f3a1a02297caa3118e258467c43619a0e2cf2039c0550b460f0c252852900e60f6c3a881ff16be126a039c0f71196082c1048d0b00aa0f0c2528801117e10f4039812902fe14bc361849b0e6e264c1b087e5167901ce105889f0c96082468588b71546231c2a5843701ee232c02a82050b460f0c25288b9117e1b4436986d703fe1e8c3cc86ad0e222cfc24c858717e633fc1ec845b0b920e840394d0b80aa168c1e184a5100222e445f819302521b4436986d703fe1e8c4b18711167e126424d83db0c4e18ac28d852b086e10f42c389bf01ee172433c88ca9a1305dc09e4d07932a126a682c4f116c9340e3258a04996316fc65849c78b66271a680ca7b069a25a267fc0f711962fcc2b4886d039e0cd44434cb5996a126a67ec54b0fb133ee2ac85790aee17fc1dd49c193821f2a667cccf1871333639587270ec61f946664cdb99b615d24d4c9a908cd2bee1628afa99df19946774cf9873a230a67bc453092933d61eb858719e71e8c3a84cf181f204f2677c667137d2b7624a862b0b0d1bfe2ad864689cf03a4243802902750ec627f848484630ec4541411d820a129c579862f092d03de07b88b7023a139c4198ced023a231427388330462230c32989570b6621442df88c715ba22f2118c0f7116e139c419811d0462221c19d86ff10d933ae32589568dff2314253819319da19544ab8653097221442ce85b3117a015415188c703961bfa118c4e7106603dc45b811d19da195425c88bd19d608c2676c8c50c962d7c44f8105069a337a118c65312ae16b44288231119133ae2738833023a2314319865312ae16cc42888c719d3073c673c0cf0af53396315856c9477035c51d4ce38b6615d420b828d8c461864146861299c3033c36d4a198c4618641468a18846303dc45b811d118a139c419819316be129c11883810e7a1d0c3cc87910a66136461b8689118e175c5fdc1cf17f508c607b88b7023a2314273883303260a8c43685fb0d12136429980cf0f2a1c8435982f7046204aa66fc4a718721cec0ff89a1199b125c3138a5a89cf139c45e8bdd8b7e27c2273cccd1762232226dc4db09ce2f72666c0f7116e047466688c3097a2584592864b10a2227c655ccab118933361e68463199a231c2d985f30ca618d466ec6330aea15dc5138cdb80620eea666cccd073a047446284ab12ae214466cc3c308a6334c66bcb5f0929334e2cf854b19a533361ce859f0ac2047446284ab08c60f3440088b9117e18cc5af83c308a62cdc24a84370ef233343cc8937146227aa116c2c7045933561e1858699a319242d88652999f27cc1784975858e25d2573c64909722b9a5cac94908d103de07b8833172a047446283370672221c43680cf0b8216cc2df8851169a22f42bdc2f70e321b6a07bcb9519962e542bd80f7097a230c26288bd073a333c4288453093a2e542ce83c30a96334424a8cd38ef21df43cc87110eae15ac1ec822b0b15334608e8b5e999f17045ca40f7972a04744eb8655113e19245af88c901ee3322661ccc30b0d03de5ca80f7199716cc4634cc38f561e9c3b187e5092a189c2e640f784162e542ce811d118a152c2df88bd078612942c587ad0f561c843b184950c5e0cdc4ba888681e303c400380f6972b32fc60d889f066e221c163811d118a2e544f888330cb212e4461822d81ae08b45dc4c6386121c8c0934b95917a306c44f8337110e0474462865916be0f0c5ca80dd019e230c25e8832972b12745ca8833097a230c616c4eb15ad2e56163810505e21b7c24d4ad788a611a424a89cb92921de2119c0d7045a2bfa08ecad7118e08cc32c8653097e192445e811d0b3e23222bdc5ad119108ce4e588c315ae231c11984bf117a0e742618833093a16742bd83370b82221c18c88508467167432a8b05023b19244648ad7118e272c46184530466)) (q (ReplayFast.packedGroup 6 0x2eee0828357177635ba6bbc6230c420a5c6bac5d30c2535ce2788187135535c64b18a209adf0b3c1ab830c97132e2425184a712392e265c488409adb0fec216842f077e0f9a6b5c0d3009604aa543c2cf15622a1c33e4d6980d204f26b3c139004a04f21dfc029077d359642f849f10c10c6625785a5063107ee003801103f5358e12080a50485358606e80cf1081357e28c8d5d831a356e32e8d5589e226aa503c6490b62195a188ca070621354e3d387e50f561d8c24a86270d21330e1e184a50a32330c312862b17b1353e33886751875348e5588af3108d33b66a7830899932c0c33c4cbf839e0b3406182f2995f11ac31585668e2b153438a4bd396222882508c4e5195d25de17b82ef018e036431482cb14c21a8433d84e509f2348a0b6c13f02da04ea463c485090602fc1cb8a0b05ed214606382f08b4f169c51c460f839e15ba2adc5a712ed0f0615e8240867f183c2ad85928243026404b8536823f1ec424a40f78c522bca039c073113e03dc465865d0782011c65f8851067e284445b834d024225642e088c71a0219ec08f87dd06161d141008a8b05360912463ccbf10a203dc465865d00e6227c50888b7069a04844d086930b8218142eb8bd3118e178443682b50c352f4e65f8851142222dc2e08659067e26c4329863519da15d42bb84b5097e00c445ec3bb07fe338a090c073113e284445b834d0782011c65f8851067e1cec3b58a8b18720dec664829b118a354c08f81210cb2091c25f89fd17a622f4443839d03d2231a508c3c1008e32fc42880f7119635544438d5b1aba1f446648a11048e21b40f48a21118d357665f88510b8207fc4ac8d5b197e214466888c900e6227c1e08047067e046432c8245149212741008225010a023414a8105070a0c2431781a3093212fc1e188bc9ab732fc15e88509aab32fc42882bd0782011c65f8851199209141008073113e0b1c1e08047197e214419f8247037a2c045bdc71712b22dea5afc65f0bba19ea2c2c19307010f0665f88510b8235544628d5b01ee232c32e833f00e6227c5af810507821e2468843c192b207fc4d084970936173431783c10c0a0c2410085850b2a23226aaccbf10a20cfc039889f0cb2127425a84bf118622f40828d5519a2049c46486d103fe34d26adc4a7067d356627484ad164d355e27b8c5a9aab034419f498d8946041416380d7131a2ee2664ccbf1991354e46188c5096a32fc592885097d7041406787e08a37181c4df417f82fe146c5f581289a970f0c24d4cbf9a9623242d68d4b197d354610382030d45353e11581269a4b0bc4692867c83e30ae42fb85750aee188c0f88417077535361cb84829a970cfc039889f1a96353424e84bf097223144618453020a2f943b581ff16be125a6a6cb9b1a9701cc44f820b067e22f46a4c5a31a8f041425483c31a861264317862b06123516649858a9a871e043be872d0eae0c24316858a9a83064c25684e90a6534fe64186be9a7b12fc22483e707de00a403280a3014a31ac2a284d1169134ee0c98a5b02521acc3f54d398c5e12624e6c695139a14ca69bc5d90382251269ac10507862a62699c1271a63031406a869e9a5f320c1844d2d84160d3432e82c70f9208a439287dd0fd624e433d867d0d262cf44ba897f082a181c26582ac84530b1c3a287210e5a08a41bc4a578b2e1644100860514ae1f2219fc33f117a16fc419833f13e222f2683c17306e5317625e8658867f20cc19f8c5d10a12f862b38be107ad2cce3308b3f166619f262ecc5d164933661008cd7837a0902665c5bb0cad32be330867c995719f433d841509ba1d82114c30504520bba467c7a51292119a1e8c20b154a0f442c5433f90660cfc4648649119e317626184bd1186127407b8d0711953166154819507012d6e1cf839916190d563e8862b195d0cfe19f8355116e0f0c2d18073113e082c07b88cb0cba32ac261852f118e152c2c58c590f4914be2d98658867f03dc465833f09ee230a19fc4d901ee0d5425e89610c6e1214075833e86ab0f3407b88cb0a5e0d544618c5d118a13c45ad4cc18c6e25825adc35511862d6c1e685a30a5e0d544618c5d118a0f0c07b88cb16be19744b084a50c6e121c1cb8cc102ee26aa660c13f0272011c07c83d9166a126a62ec227033e19644b0863718ba136427d8b5b027e121c01480690106029c293854496b703dc465865d00e6227c05f80eb16b6221a62ec547090a120c07484170b660ef21aac52f0b4601cc44f820b01ee232c27b865907860f341aa8cca8a5f127426188c5097a230c22980f71196168c1e68073113e082c1e184e906aa231c2978467072e31743be8cd698bb0f0c2d18073113e082c07b88cb0eae162c2a486250b6615d45af85d7092a19e4599c9630ef11aae35585308a5f114c1e1876b03fe335a1aac5610a9633042c581078eae1dc2039c64b1836195424e89570b7e2a8c2d68851117a231c464807310662584261852f19b2230a039cc1b0b5a23243258aa3118e16fc45e895710a2195424e859d00aa01cc46284b511860f0c1ce80d107b231744fe407386aa22dc3258107110e2a8c4638c1b0b5a23242df895710a2167407b88cb0a9622f416c83c300e6162c3d2879917e634b21aac64b0caa03dc4658d2f1186349c25a8833118a064c599407384020d540394d2f81ee) (ReplayFast.packedGroup 6 0x33ac13388ab107e0b1c580834d0d69055e2a585d7085e10b4198889303aa33ac4558b010e3e1c7455f87730e1a25342b6856919660e5c2ce88fd168e099c1f384b9053620fc485815704d506de20080910806092413685fb17922f1c12e81b70bae1c2c42e8e2b16d62782715c85d0bae16b44f0c917065a0cc446a889317f62784719470b8b82175c5a38ceb053622ac198889303aa2c04385826884db100c1fd891b1c5609b43018879080606dc71785b30bae38c2719c2a3039209a2718c8d50122021c5a3829b058633ac545c8ab12cb2a2c4b28a7a9c5f175c716885d0b7a22ac53d87dd0e420ca45a588929c5b16dc15e8b469c570244201826d04b9253e0e78bfb129e29fa534c1cf14d22fea714ca5d06d9389e25f836c9c4b0de44b28a209c47059c0924e2182ee0dfa70fc9f3129538766a488d0939327245534d219a422fea70dc9590615386649581cf11352aa638e893f129a1f5c5544e178e3204922dec64b0b793856235898715fd384e4d087c49c23041425381931381383e1638af29c1b146468c436190c22164433884f10ca20ac28c83c3020a0d82705c899122223bc458892b1a5a236a704c0cf030a28da703c4c506d938161bc8e0393e625d2700c053162937fe1ab83049bfb24e44b18a6105e137ee27f850717dd37e606c87cc826f01a409b4df7897224c2062c0c5172137d628c89cc9be7188420d861a9b0724fc6c14da585923692623c2dd188d37c634a82870d2137be0c8804f025131b62f0839d18d937b638f8deb8ee6316a6f4c5e10cba19fa6f3c4810ae937961a688b09a3330e468c873a9bc7177c4df4de18cba343453d867d0bbe13744df4a539272258c17b82ef14a632aa4d2c9a506f5377e278818d0a3212944e64ddd89ee114c2508a649bb7192c5614db5839a06fc3504db38bea17ac61d4da7869a22d26b6c54b041616842c587ad0f4e1cb43f28d5194da2ac2439c5a510e51c8e094872306150f460e7854b058e082c18487250e521e64356875707a215aa606c5a10a96082c57f8c0d0b15353e2fe85ef187534fe27580dd08a6127c5944ce389862c9263ec6410ae912ee52f83af097631f264bc5f519c530c63258c9687930e441e44bf98abe30c25b5c42f08661652205c4e90cba19f43e889a10b9a127c0ff84530a321f5c3b784670fb61e445b58a5b050e29dc0b3842b007214cc298809d08162b921d4cbf9075131be3258c6e87a3168c1e84cdf8a32337a0abc0d102ad00de01b8d3e9a7b0e1c6da4d358952369a642c03b1aa12e5e01c8c84803f037c00f4b6f88522dba335c66b172d2f362148bcc99f712a46d94bbb8cd22eea644c00919f52a561c58c8890331fc440c405f80be2a5210ac00f0429274645c89d0990f128469a4c678b7e34f21e4c04507910c8e16a83228cc319846334bc585aa2f124f5c59f13d528066b68a008b3319242cc4c3185ce321a2d3c5f30b4d2e9e2fd8c308ce721e45d345d58ce6353a1c8c04507210f2e02283ca852318cc31a82910532175269fc04f009234fa5e7c2c701ae2f3c1844dd995e6375e39686ec9bab15146e9c4d10a4d374649c8a8c99e3011c67841078a96114c1e184a1073a162c083846a9b9f12841e184530a96167c1ce856b0f2e1e7c0ff87590ee612641ec846b1b9b03e402380bf02752a6e31a8b08917b07cc45e85748517017454d8247051608926e5c0e703ce0bf2273c05d09ce05b408b4dc98f4614b2507c6350b72283a6e3c105094e32da3d8c3091a861ca424c87570f6126de4db87c8950f198c1a38a869a93082c6a44dc58bae1a02351c053009a1a8a6e1c4fb0a0200526e0c3a103b215aa58dc4a9163604926b1c4e9164d32ce2a5859f0ad1318628c8c608b57087432685aa937b035c1ce846a8b7b0d8c170831280bf16f402f45ab8b5632b21e3cd9d13790db602283c68487358c033824284330b8410c836d062527462dd89d3100207a465986351b7e15e42bb847f13a136fe00480251a2600bc1238579051615541124dbd8a9208042cb46578b62192425a86568a5b167c2964215802208526c0c1931b0136ee0ff849497ab167c2a58bd49b7310f429b4af18b3e152c5784cab9a1a32aa6dbc43d07b936d61cd83a1128936ce2a5859f073a34d46a2856a9b63146452d8627092936be32e86909aef186c310841b0152113a49ec2bd1aee0904122802700ce021449e844d0c26174c3114d77857a35dc29e844d070a0a54112800900ce29226bac6231aea188235ec95f0b0d0716167854b041a09340e2858b0d7a1e926d6c4991b571d8c3774da988a613dc0688af6880b0ffc2024d458ec61e7a186cd450619369e1e18105196a161a636c67f0fae1dbc3cd8c6c9b4b075417a4da388be368432282fc9b4307740f383929b3f121c242841d077936760208043062d366e2cf854b073a1dbc3cd8acb0ad6366605f81bd05f9365e12080270489085617182149b2b1ec424c4d93897219626c8caa31249363e1a7860b0d252e560c684eb172936362298d8893cf17144f34d8b86ae2e8a202c4050a11362606884f714c9300e1988c0300e535c66b887e29b0f1f8c6c2c9630cf1360e3eb8a209b0314644d54d7f8ed607fc28c8b449afb114c06884f70bc22bda6b9c65d0a3235ca5cacb950a6535ee52482249af314646b7c4eb1399)))) (q (q (q (ReplayFast.packedGroup 6 0x2c46588867a986b066c0cb80928027004c3dd4c018b5232b210fc21f0b2d2f2624f84a511fd2dd64b18b6496d7315c5b24a0194021f725b3cabf02492d3e2838b22968f335c1774b238026002c00a8016880f0edc1da8407002600541c74b1f80260054005878495532aa41774ab3843e0f1a545c5ed1869297602080430621059e0b38128943f08041a2831094031c844bf49e18a0e2f024ecc503115526b6254890492f7259442c859f10c925962d285a11209254622e8260928f2d34575884a923715c43444917875e31f46fb407580ea370a157c075055d002e03a800a802701d4009401580ea0052489c075169d243e03a8b748ebb01d43ae490b80ea251a47ec07512f50d9603a8364812701d404948e592a20bba46ac0d715a52306241802f090922ae2418485144e3242449c721177121e625684af120102ae05380ab04891c6e38d82ee90bb2afc093483f8d5a08e2408c98717711ede2d68c1a8df31be42b54741974e17dc441440d8a66103429b468385c20c5a30cc5b10c9226b2288c519199911d61e1849488c3146453b44339bf20bda216c45f0725108e22985191729055e2518d8c81770e744fe407189b201c458e409196de1a4203ac07511aa024448780bb107e130c0ab40bb886610b405d807511aa18642df88fd0b5a245c048890f0786170442e84611226187c15c88790396152c2ce80551a9212a44558d031802242a048c07511aa10b405d84330c3e0ae443c86190b5a245c2e0885d0b3a118448981b90122246a0dcc54b010d02460488433085a02ec03a88d50c3216fc2e0885d11fa20fc02a84b1065a230419b88930592061c5914091886610b405d807511aa18642df88fd0b5a245c2e0885d08c2244c048891b08460f0c23a820b0372372438b4423886610b405d86190b5a245c2df88fd0b822174230891312c21954485849d086102462308913086610b405d807511aa18642d689170a96187c15c88790b8221742ce80878cba1f6203ac0bb085a10cc03a85c10c3101d61ba8461122602ec216843310ba01d448d86190b5a16fc48b88fd010e22ac32586830caa224c24e8091121e108c41f8d27121610c61ce84530a320f0c66984948847118448981cf086610b405d86190b7e23f430f829b0b3a1442048c433085a02ec30c85bf11fa11844898a050986242c18c883e810f10cc21680bb0c3216b448b85bf11fa187c14d885d08c2244c218834d0416021c4878d49078620fc29684c30f5a15143a28e20810f2174219842d017618642d68917069a16fc47e8461122614641e18d6c80eb01d4455885d017610b421986190b5a16fc48b88fd0416021c487834d01222b0c6a4883e812310cc21680bb0c3216fc47e85ad122e187c14d8461122610c43278545078605dc3a0852c810f10cc21680bb0c3216fc47e85ad122e22ac1a68519094a320203ac67710ba118448980bb11ca2044211842d0866192c32e80871126073c30c861f0b3a16fc14d88fd0122243c03a890b1a4e20fc288c05503262b82048c433085a02ec30c85bf11fa11844898431140a242c18c883f09861edc29f408f81f2126a043c0bb085a10cc04788fd010e16b430c408f8cba192c23085bf160a29745008ad5121e242c24e883f09d23602043c461122610b405d84330c3e192c043809106ea0b0c14d885d122e168416c8511107e015419783750122023c460837106920c4c1bc820119511a0e05d8091010e10b4219861f06760b0a288c85d0cba192c230891311ca20442118d271586242c03a890e88eb192c4554461817610b421985b30c3110be1a68d18880700a4032440183920bda1fdc20b061509b628c8d4a8443083434f41b9866e25d444941b7859e37fa0abc19f16cd02ee0ab8401080602ec4898bc71b662f6c45585b30a22245c32c81b91216102c4878b05144a06da0dcc4bd097206de41f8d4911f9052e15189648177055c11381b70bae1004048808f08060fec2b0826d10f2180c11085ad085e192c05d82d90caa0cc419b868306e20c4c1118011037206cc32382fd08ea118205dc64b122e089c4498bfb0f421d143908ab300e602ec1a2836311da235205dc2e10ce21004048808f064e052c05d801104460c6a217c5ad1156245c43c89d9085e0cdc15188d493b3224c1638a68885f22ac5cc8878844321e40e582270bae10b421986210536306c4558221163e245a110c42f012210cc324859116d61574110426d82ae17ec13646b5839e08e2138c54b0786287c4f5426d8802353c2eb827111ca204421684330cba09b448786210b3a16b42df891711fa152c6908893065e0cd446088d5069229ec3e887dd0fae26843a2879b1b1e2cf434989eb0ace181c485839b096a2d9c5b7817705520df2136ca7b0fa21f5c4d0879b168e16b448b8bfb11260cbc19a88c117ea23520abc85d02ae0ad42e08b4682af055c42e425d854e26fa0abc8790bae1004201842d0866170435a891b178e276446a8cd1122e055c460825d04da224a35ac40307f619dc3018e2d0d6a2352288c42f0866192428846b588060fec33b860306ea175c35a470b858e0d3418246b591aa16dc5a388b905362a2a136c5c119d62d1c455829b160e20fc671890f031a300a12ec54b03aa09742b487a10e422c0467588aa84bb075421684330b3a167c4ec88fd11aa) (ReplayFast.packedGroup 6 0x7746d0838f090d395e070810f027528a62e08a289cab170451f4d5d9aba227252ec0e90f251a0e01f813a86e3010402180890116297434183709ca713dc38487dd16c939161648e4491cb18a431288e49ca30b64325899d0626393e07c8e4d840232d26cdcd9b0f19268e24f89a2821b07fc047810c9c971f644374e35925a244440f88ef19e532d657884a5078632d2719c33310d137de1bd873b0e7a268449c8a6d05dd3646205892c9adf073c6e749e19b3a304a37fc6ff090a13fc4f04cf39a0a32263ee87098e8a1c8442842558e0a24e438482a3039236044bf834f17560b2c0358254984f24bc6138c88985b248c6168c898fba3412616c7210e8a242440b88e710a1309e3908745104623cc48a885197c610ce21982cd10a12f8e3818e3306f638d41c04bcd881a24cc4df4b958a9616845f94ab58fc6287e4b18d0480db129403644bb8b6a12ea04fc09f0a6d280e28b8c2692cf37dc5c646f399e60f62378c45b015e1262318c7570c6104b6675812c8dbb170415782448d9f037461646cd911e225428c8e4a83cf07740f380168d971a7c3798210821b268408646c3925a2e540f480bf05f9056e4d081ff167a1bc4483414981ce0bf2086c1ff0f461254313862b0d2a287c2c5406d831a14641e1806d0fd61fa43a287630f220dec652849b092a062c366406d831a14641e1896709362cfc24a8db10c4e116c1a8834f0b9a043430386cb0d9e1b7437286c3029213bc036840d02b61b9c3ca4967831a14643c081ff0e8a1e241bd8ca51266062c206834f137e33bc30385cc8de30f0c6d8439387261bc2355c6931b1e181c5e6416f8c4a1a2c2c4412d8f6e1274096885311b2237432584c5097a234446b851908a60f0c24a8a37140504b63558d6f098a12f4480891d025a24a432e816f18be02fc6ee416f9ade04b4494865d0d561edc2628901097a247424e84f7037a114c49383c310c2168c325867d14121f4449281ff03c22a6407c8be2825b35bc43086ab067621f4151864b066201cc3db8927098a24042d184bd123a12740b784e309ea259c62f80bf01c2039c0968017156a080408389250b6632224b3c927078621842d1864b037a259c3f48763153203e45f3c99d17ce2ad24b3c3490cd2206c475890d1b1e1a5434985230c0e2a8c4df89250312152c1ce837d12ce15aa0b7c6ab0c9635bc25e891d08a621843db8927098a24042d1849d02de02fc0968ab50402041c6c8416f90c224042d1864b18be06f4504892503e6078400b810f133a2ad414a816e9413152c1ce8a090ad535be35587b7093a35bc43284c5097a216442f851908a60f0c24a89930fca2fd403983311b7135be35587b7093a12f46b785191c9a35744914e4d867621ec0c682a3180535be262849d1ade1464205892f120e392e1e1818d09d61dec5b64d6f893a0cc40398669069214640c68d6e8d571edc24e86ab1112234c466880510a6236446e864b098a12f446888d70a32114c1e185a3092a1de40ae8a039546236a355c7b7093a1aac44b84bd123a280c4948a6589ee2992501c4bd123a114c430864b124e280c039866905922a8c49281cf0a9639166628a7e9407218449384c51202168c1e184bd123a1274430864b14060ccc43e46ab8f6e1274355889b109a192c26284bd111e225428c8453078612545518e449c8f102c44e4e45912a226451bc39d19a51aae51b8e468cbf2ccc24a86ab0ef210dc4b1867d0d02197c1564a0385c20a8c0e48e4511da0d1418a831301f208045018a989c8f391c24e84bd032b357c49141818cba14645b289ab16661f6c0c081950f2226fc21b85309407280c11b4e49881624ba723c49d08c637fe2058dfe9c8b1cec39f81ff0df62a6411b80f904021a0a51bc7b7093a28dc432864b098a12f442c885f0a32114c1e184951546194c3bc899310c616743cc87e50a960e745fa856b1be301cc1998946946f12746f884c5031a12f4484881711ce23fc51b887b0666263e4c780729be312746f84af99272252457c4d8185463602366c45b0d9a2eaa721c3890716390628c84949c7f00e401e849a9c7b0a8c43e4e3b8a3235560c68d549c7311844914e3785460e020b7c2d9062a0cc41b8816f05f936e63af886692d713ac06e896a87f30fe4129418b831636e271ac2a9175538ce0bd81890d4910ce6da8432994b0d446524b6d8a3233da3a3c4270e8d2b2e4d081ff071236c2465c039007a2a62219c43305dd136e5fa88ca82bb0e743cc8949039e15ac565815d0a9a153c26d4acb873a1e644a48b6d159538c60c085329c5f169c2f983bb00622b7a0b7c08302de04d4013806893531464229840b120e24b40c684eb073a26a42994e2d9246377e32e8dde9c57102c4834e218cba377268fc1cf073a347a6ffcdf1124528de28c8a369bf3217c6f8c51919991d7e205885e8d2337c43af86909bef27cc53f4dc38816237a67fc4530fc61fa44a4876319fd36061bc873b0e7a268449c8a6d12fd353e0398d4b86922fde5fb8c28946f063415181c9070228dc39d873d0e8603644d089390f2225fc29b8a6d0f9a10f45d54ccd88a6315a5dec2a31779299606e865d14f218bc5324ca985fa079c6cf46ff8cda1bfa10fc55d043d2ace0088ab280af0f6453a80569923075443e4c5781ba2e52009c00b002a004a541c3b71505)) (q (ReplayFast.packedGroup 6 0xb1c29a8357116e04dc324855d036a038c52e41b58ce219242ae81b511b6121424386ff09fe141c1188bc0836b2a0c2aa879305d2191a09bc255025a22841e789a30a6a0d5c45b82c710a623741058137017e038c0748793036a2bfc606871712b2157c2488308836b19c446d855906ce16cc6f38c36826f0954429812d1142237410583cf1346199c29a8357116e0d1416382eb090e0e5c09b88db02d7073c2d0854b0ad61e5c4ac87a30abe0c2424886ae826f121427f85071782121c42988dd041619c45418557075e17c446884a50b460f0c2d989b50f620ccc2bb863901f207d40da8011064e2a74041816b026d14d6450885311c61a02118c53505d208c43c946818a3223741058b610e521cac3ab8763023e2e6c468411f894a168c1e1811e8ccf18dc1e786548abf16842a587a313061a343894231839e0e5c11888d106661694437897f0e3a253447189f88a6b157c4cd44ef8c6e195212ac12d09de213c1a68255143e219a277c25513460f3c09684ef0a6a0d34333873b13421f1473c85191aa1199e1a68c288a6b04643fe88a3115222d444280eb031a13c450f83491cae0cbc43582a307021cf44b186811442175c45889d5097622cc03688a689df095409684ef069a04b412a84ef079e30a439d873d12b224e44ba8b611c6a275461344ef8ffa228c4548cf3116910ee47b865d11e909560968255109e0d3421d884d066239aa21dc519109e0d343f8885510b6063461489b70e761cf43a18959134224e43c88c9d14b61a5c084810b0cca199c1428b011296069c01086a110321d84277843b0a6909561e7812d04aa2b540398e5717ed2b5619888850a320d34614873b1aa239c212ac3cf04aa3604039834d04522b526c0c333058e0d345da8c290e7614646a888e3110109560968d810a32395c0c68e370e7a24e41a488a911461ff421982551cf538de71b8e7a9b0314646c0886b066639ae5fb80728abb15744cd4db98b72297a4cdc2e7133536c61a68a1f831a287a03cc40f00f1268e4d1812d114236e41ab88b711ae36c44d188d71cd6237c32e812d114229e61638a789403237c4378a010cf936c66d888889cd7268c09688a11b720d5c45b88d706622224731c2c71a7d38b62eb8a689b73268c09688a1079e36e444488d70cb216fc4688bc91c5936e628c89a311ae0374096885311420f3c47188dd1aa21c5c4a54d658a221f2a4d1c12d1346213c42f834d031a396c4268db90a32217c1a68d65173b13ac0c68b9d1399366e3aa8a749723032c5c849a3879e366c4d14a1f86f6287c39e4d9b8a320d346cd8c290e7635442324d9b869a39aa4d1c12d115a04b41e78e631cfa22144d188e31165268e27586550cb218e42d985bf1162229c6cd89a29cfb063406e8c17177a01cc73dc33310d539e6471892e9cef19a40db89970d2939d6392893912e9385606f83a51c2939ce1a682290fd62cf20aec4ab02b92b563f58bf488cb238c490416f839e0b1c1058b610b42152c392872912721e643ab8aff02de119437445af8b5e2b52738c8e3113539b61b68b7e94e32cf45ba87e28e27082c53842ab80fe1c4c1554e6b98521d0c3c889a38a32268a72dc0dd1c3f387c1bd45e983a2396a04cc0990a7101e603c85e8879f12f41e74b4f89fe2d3a72ec20b15e10f3e09683cf11b213144808861115e0d3448e881b11d6243472e892909ee25a45b28e21031205ec3e887dd01b603244ac8745060a2f8c16886a09cbb1274457834d098a381c48e84531cba225c430895b1ccd05460a8846692b7082c1a683310676231443e88ed12b606da72ec90110c222bc48e80dd1296347c38b892512b22dfc5b0892698af0aa40c4837e879f127409683cf1142235c2628e0711a2146462b88891c5b37e428c84eb1cba33fc46f8ba3066222da6fcc357116e36c61988dc298af234446b8853114225ac06e86cf0eea0f0c39088dd15fe2dfc46d43cf893a04b41e7884f10be0d34275818d098a37e442c884d0a3239744e68867173b19a449ac33100e50f3e24e812d098a0f3c5ce834d12692e766af88b4926b39b449a8e2d11fd24d60c684eb12d223dc483851908a6268c64089cd0f121e543c586650cce26843a289490d2e0dfc7358466879f381c262849d079e0d3472b88ad0a32114c62b833111090f3e736818d173a239c48488ff0a3232044908b7f123e1694614873b0e7a1d0c4ac81ff13421e643c8893514b636c4536818b0a6e0c1431283cf03a215aa5cecc290e861e445ce4e6f81ba252a736c18d114622b445384eb0a32114c29989cd0f121e543c586650cce07fc4d0874512922db434b837f08ce0f0c735c399189d25a64b48b649cd30a8c7124a578c9216b452b4e679762249a265c41509961c525bfc6490b522dfa732cbb11135398e20588b49cc329bc0394a57858e0d3432e8a57045215243764dbd859e19a40db8dbd0dd131ce2cb8591036631ca72fc1bd0ad5397628c84e919fe1f125bfc55518ea165c00481b316fd027e04d809e860b0c1418381091909165630282010b29396e1d2856a9cb321fc1ce88749aa325644d08d509caf0d341a4889e885b367c0188486871f075417b41dd8a560f5a096c12d13ad018e16c80631cae0e3a031c06300ba00fc07582fd03ba07a42168d9e9b4302fc566438f81d604ec17e8dcb0082) (ReplayFast.packedGroup 6 0xb2438b893f0e5e1cfc537831f06ee050c0a2847904ee210c32d871f157e035c40d88eb121a0aa43528db5171204946468453172e06bc72245839086035c43e81850b060d344578ceb177a21822c1c0d708f215ce15181c9146a0dda23cc86119d62f0c45742418326035c1bd8ccf0e7618a452a421d8b62087412043b78e76268453643b381ae316a16fc5b90afa15dc1d98c3e8197032c65083b684f3282c580416d80a63212096c9c91561038609680bd02da20740708279112e03ac6d184bd05be11e22aec5e11a0109e6070816d04f224a432e88d9025a22bc05e82c7097a186449384bb0e2e1f446608d24897719741a68959134212ec3e5848f167903860b682791252236409680bd0aba225c59288af01c22472145c64305f9085e004828a81c313144808e07093a19741a6858312b226842b98693124e18142d886490b32164410082170c8615540db8dcb124a231400b839d065e038443e82fd1442178427b81bd0749160e3e882588ae7131448083c3093a19741a6881b11d624344ac81ff13422a646c7810b021213dc6ee896901b6062453e82d1101515760b6812d115e09e4494891d09cf197453c44bb858e0d344ac89a11306160c38542df903a03ac6d182df05ba139c00b4279897602f4592816d11b204b445780bd093a131413c889706621574462455f85be038417e455d859e19a448e845312020d3440d88eb121a2744492839d1762249c1e1859f0a961ef437485359b5a036c3928753021629d453e450d92b236f2277cb4307750afe2a58630851716ec1454279825a05b445788d9058e247422984c5120212741a6881b11d6243406e82bf1cb62ca417881090216062427a87170e3e24fc4ac87730e7e1c2c235837904f20e7c4058cef035a260a269cd8312f905b60b684bb879e02f21d8c45d076111e61338478892312940c5448b8e2e1f44692447985fa07a465443cf897a2c920c5c34d1aca042c28c818a82db0f3c46b812d115a0d340b68a1f12450f3e0b68dc3017a099c0b683cf1792102c05e889d0a32241c23c84db09d633fa23cc4530a320b6c4d485610d850f3e0b68bc91bfd0e963eb879b0ede3394233416d817a05b424e8b2482db05b41d288d7017a2c941a6890911ce205c26288ff0a320f3c44a8331067601cc43d818d0cd20b3c5fa8c030fd61fa4153829f0e6a1e44537831f049e050c5e643cf8a320d3448488e7102e3594085818b831a30a44db873b0e8626843c88a5b0d2e062c332828517990e961e783a5017a05b424e84c511a2146423c8889066222dc2758df919fe2e8a23cc51911a21b3c1e1847799a223721e7cb2501790e9624f816d017a2c941a6818d1cb6095426286cd1cc9084e2ab85f10aed069e0d3821281bf037c1d28a41079d117e28e8e30883b037c1d283cf130e11ba1e7c0df19350ede0658c52872729fc3ef8bf486ab10ac214869682db02f409688a1115a05b444283311cae2c9424e82558a322e720b6c12d114222b40a5c519093e333209bc16d022e04ea05ec12d079e02f4457886111b204dc1aa889701d6095449488e3124e052c1c9887c8297082c075834d103a0a8c4768e2502961cfc49285d70df62c4c25d81bd1202168c11b43939252236432a8637090a0cbc26c8a871189095605e8355112e2364430812d115e0f3c19888c5067621f4167834d0f8e1cec4ac8ab104a90d5605e88d910c204b445783cf04aa0d3440d88eb121a05ae5b0872512b224e439d8850826f02f446c8861025a22bc1e7891d026e05ac44b825512520d5427b8a87065e23121aac929069a21f4476873d12c6096627b8b6482d72474494865d11b22184457834d11d624341148d2d058e1f743f58bb514f62d9434985c9082a138434e87af0bce313c7024137817a247446c8861025a22bc1e78137112e05ac492825905d30cec43e425984aa072c6e78b9b120105ae4ea895b124d04de05e891d11b2218409688af069a0f3c1638bb510fa05ac492813704a905ae05e88d910c204b4457834d058e2ed443e83cf0c0205ac12ac8e3124d05ae1638b61136a1c942d98dd1142d04de105816f1cee0ccc46240bd879e238c12a813711be268c429812d11420f3c46e816b111203ac2778487072e02f446d85a10a9609643e287e30f3215ac32a81bd1375096646f865d06ae22dc1978e4a817b03ac46e84ef090e121420e812d1142201c54183af162607844688793094a168c1e180bc823f1fa43f387630eae047a05ec51909b203ac10588df036a0d5c45b850d09a602f407c8d43093506d628c87c51aa21fac3e8872d14c22ac20b5c25510a604b445088dd041604dc46f89a3079e0b1c12c81b505d2121c1cb816b06a90ba646f84f105d10d5646d851911be197446688d3090a121c26c83af1402234412f84a50b460f0c5b283550cbd0ba605f8b5c84b3237c09688a1058e237432e81b506ae22dc1c988db04b216cc23c8c7d09e20ba21c9c45111be0b1c40288cd11a6073c2af87170fa225da12cc45f08ba18f432088dd11be197440385b3091611dc1db83af080e0e4c46885eb04b2168c61e8cc28917122c63e84d905d317dc50041b58f8a265c5b04137934609541e78667026e22240758487036a195432c86390b7e08c621682fc836b201c58985730cb104de333825510a604b445089a3079e))) (q (q (ReplayFast.packedGroup 6 0x26540398977132e24ac27b8a86932f19744cb497792ee22c24cbc4f7150e1a2c48249958cba26143ee874511da0cbc72c868110e9256e422868b1075180604c864b12b6192c04c8ac305b2211c30c80f90c020c5a4b4c099069a25a45ed898f8d1a20c24b4c34d0cba02644c787b712d1263e6f28b0512ef1a2c4534969868a0264487c64b121e256e561882e921f192c561899d108e03e430c48d582fa3102428c6d50df62fb240cce73115108ee02a823a8b1318ac2c4480b869a1cec4ac87a31aa20fec24986ae8fbf037471047c78c42188c2f6861283af01bc0eb804b00462ff23d7cd130485098e1ce854b0e621e64131831c8ed31a242a1866f0a4d1cd60de833105fa1cd403941518ace32bc316862b02a20c7a131c9eb04c615aa2d8c1e90b76332c2d88dbf13751cd605f86690dff0b3c3de46e5944217843eb879b13d516c60f485bb0b61199e2618a0689df18cc31a85b70be61b6451384ee8c4b18943d1866702191b662db85f3121615d2366c7a30a9614b457d89828d8713cc5b7469d8942114c32e86788d2f0554233468d898614ba345c39d0d03114c250867989ee3192333c68b0b0d19962e189e88cbf177c5b7464188a6128423a46318be6242c51941b3862e0a541008223020e06cc6874619960a1954551883b093a21141e18609946e2a62300c65d0c96080430087d1130918063d18b05154620ec5788844820f167c08345b19536332a26dcb05111d11863268ae285d320cc197882c813302641ba84630226225c26d892906622314070884305d22184230898b0e7625645c1859999d622ba26dc09906ea118c089889701c2210c2f3846186922314198892902af19740ab42e981320dd4070884308c6044c44b82e908c221f415184db12520cc4039818506ee1cfc36a8c691202117c58388ae89b70dd404c80e110860ba42f344618676179c49442e986ea038404c884308c6044c44b8349118a0cc4197892910fa061432e82a309ee26ba062c29f054e1afc4a9869f0dc61dbc06242779362211a12ac791181102661ba846304aa09dc070884902260ba404c82db05b2395c23088b486ab0d241aa8c3881330dd4231825504ee0384424809904ee0dd4231825501c221242568345069a22d4325831501f203442d88ad286ab1cec4d084da84ef0dd4231827706aa13a45ba878a8a73197431086230c0a175c6c3869288c314646308b45074b2654536427784aa038413b42e985d20384417834900e60d3444282e10c960d14256831501f20e943c481ff08c10e9644e83558a323502174c89d09d21974070882f032612b46fa42df873a0e9433c425581c2095416f835504260ba228ec64b08f3255c43042e981a20ba40c28ceb115e0dec39f86d5164a12745c042e990c20ba4457833b10fa0a8c0c280d11712041455d42e990c203440c282e905460ddc39f86d5158e240422fc5bf1835108e54c8be9024d0d5616f8255095a064c19880730cd20d246bc409989d603440c984ad185202643a18791032612b42118354887f296461c40998e7e1d0c36a8791013204aa211c51d08be27343c5894916050d56256853914061cec39e873f1342252436a84ad18420d54095846f183e0e1c1e9843f0ed21d9c37286b10cca18221b8cceb1109006e00d805885270a4c30942df84aa044c44b84ad01a2108a12ac0e1022620bc421821317120952120c2a31059084e1a4893482430d24198883282270384089883511b2235c25681211ac6237a0e9c2830b11052e6f682f28243038408988d9106a235c0a584eb095a035c57c86d3024206f40e788db06ce16cc50b857d0aee194450c86db07be23420e1c5bb0425052e08980e1106a236446b81238eee048c38f412190a633ac090412389d6035c6f54121845a2282089c0e102960904420891d102e239c48489230326197423c8345069a0d241a8834f115a01cc32582e1024206f4616885f04320dc418a80f9024621ec0ea81c303a6247c665849d02262eac47886a10e3e030c5b341138c9601cc1708315012a0a9c4878aa10226175c16f84c68247192c170831501f228a402380cf1a0a1b640914121908224744918479069a22b41a4807305c2192c1a2831501f2048428bc93f0fae341212ecb5f04b90486420891d03262424473881717520bbc5d5862f1712146424b878103fe1acc3c48121025111e632e890911ce205c61c8d190e761cf428b89a11272258c3498a7b16ca172420a87650ec22ea42cc81c303a611e4353459984b21d8415681c703b2076c23cc7cd0186333a12cc1cf03920ab2120c14b08f2035c120890d11d6206c49485e7068a0d341a48351069e22bc039864b05c218040de861910c20c5407c863110fa07540e181d3124a332c24e8b2709e616643698125031e0964478459992c62d7c2cc46318c960b8418a80f901ae28a4023818509ee048c6fe86d28c33206c475890d1ca518063bb8259927e1f5c12c45e7830a13dc4b44241829611e46ac84ad032630640398241068a0d3445a864b05c20c5407c88d50b631b440ff8e3888f3038423c4599927237f417884e11855160e3ab86d688f3210c13bc40b1091052e070814b108224740c9898f123a064c067833310f62ef442f8ceb115a0d3470841af820a35920a5c0e10296210c2c18333030a231432d86690692) (ReplayFast.packedGroup 6 0x8de10081068197014c04c80c91056376c42784c310c6238c4328b050a9621644bd839d0196213413c8947066601cc33480530132376c42782c701ba25bc38b84531305032e1ce8ddb109e130c32a863909421cd46e740798a960b3c558835b0e49014e04c8b0501320324231807905d600c4064807900a6032c48181cf0eee1c5c397828100e619a41a482c9063a0c7c38e894d0e3e1dcc55f880d11c223ec06b8677030a05140a38143046e27d415082a90d521afc3d982c311c612744b68c8d09ea1a7c1288c108587073c482897b0a96253c2b585cb07450a0606580c900a6061411b8253866621d211bc05300f2035c5de40cb80a60264064807901ae0154257846305d600c406580730592061458e40cb8666251c69440798132032423180790062118c0d9407980a6032403c888f066201cc1a4833100e6240c19d8875030a034415181cb06ee1cfc37d80cb02a32c1c45340cb8c96306c16c859d0caa08dc24e8abc80f30324065889904a601cc1a486691122222c33b839d0b4a0154257837501a231a419e86d10da61b5c12f872f12921e64388846b0cd605441ee862f00f2172c18e4253873a1694257867101a231a436989490f3211bc5188cae81970cc4039834901960cec43f818518d20a8c55c40cb895e032a10fc10514c5062655b8c1481970344634876d1599014e04c80c908c6062417580310196130c6ed88e300a6229c4818905069a058673a8b6080a70bac10f8823122a23cc4958e19116616941ce897514d60d3416382790e2e1c7c38e893f0c56153c2a689590e5e1dcc356894d0e7e3274385860f040e014c129888080a70e7415188730bc60ddc0298161137e0374236421f843e0d345b08725127239ba10fc5a31162073c1ce854b0ad61e8439081f581ba0bda065c463013203240c482eb0062032c41d40318b6617cc485836d0aee15d401883bb07fe14142238c971662188c736826f043e07d2065c83d106e1fb4231884516e616941ce8a6b05021c5c38f871d0ee62534307856b0a9218b4315854b108e192447185ad093a032c23380df0996303a140cd6105ed062604c80c908c6062426182810b6617cc328890b19b90a0606480990986238c6ed82811136241449588b315860d3431982c306762202161c4a108a60e742d282a303960b0c2eb856f0f421e7c3a2877306ee1a5c56642c38d121364198846700e61dac3ba82cf12b21d14380830706ee33e411e428181320b0c1a68281111e240c5ef812d8546072c09682cf12690a0604c82810b46130c44c84a107860cc419d807310fe0a8c10587c3059e2b6c0bb8cf10f610a062d1820b069a02641ce854b0c3213f419980730cd20b3c0db87250e521cc43cc86e905ae1d5c18e89eb0ad617a41c586af0e260a042e581c1007a000a27ec4c310d22b0c31c86c28587376c2618885114e22c46e781cb067621aa0c4c0990192118c4178189036716cc2f98c1b121639b445e857683130264064882f066220cc19d882d0546048441d883d106e0dd442285a5073a06cc41881cb0c32211c32488e30b5a389c22982cf0a1a0ddc0bb818902f60b0c2eb856f0f2e1e844ac870f060b0c14037826a85870b0c28284fd0a762a4c00942c38d1218ec5d08591088e18443b4862301060b0a286c73b0a1a1cf230cc54b0546072c37c8aa68367211441d882f0c961edc48782d9108e186407c81b284a70ccc039831d063e094c05887050d42128470a446d89c611b20b4c9750e2e25643858207069a381434a8693055205a45c9416f8c922b0a0b5c7170e3e1e8c3ac8c7881930264064845302d62124433846310a2241c257805502de22d46a48105125e39b44968819873a0344638416f914a306a0b5c099160a026406488671032130c48c88f7104e241c4b488b5069a05bc49689d502d624ba0b7c0c90132219c40c890712d222d42618e79069a12840b78c8092d3130c3258a25154616b44968d6f125d2066261889d0caa1a346ed86390c922c1449688b5125e241c10586c39b9e366408340c9813203243618969131e192c6588818931f269c4274819903221624c2c3ff192d25de3ba876f0e421f5c5dc877714f6288468682cb059a07640ed49698d8603244b484e7109d25a604c8ddb10551b0e3618b0501311b0e06486c31032238440688fb1ca5256e229868a903312bc53246c38d8603223efc42910311b0e04c836d0fbe20ec47d88e11bb6114c4538d2d14ae2412345c427085610a45ec40c98cba0264064895b10a21a2a04dc34d0cba321c3c0877913261d144b187e506f20dec53d8b65167a1a4c6c7809b0b921b0a345c0990cba256c41588590d16213c1a685e68d17197460d85b30d16218a4adc68d160a218c345885889271d6c3f583d909262cf2428c4bf0792319a379c449097e16fc1bc837b053605dc5a48c6a8193055c064469d9a922212340c6f30d5d18066a488b08a73214439f40c98132118c29c80c90c921edc5648e6c819314e42d98099079625a460d898f0d1a319c32e88470fda20f441d820b0b461284640851f078626143408ddd0fa20e7c1cc80c90f462c342c545398a72192432e8099158632c44ad453992d2026430089771136221444c85a110160de41bd869d053605dc4478c6b0b7e112426c85388d3b0e7434e497781322c1430089690cba)) (q (ReplayFast.packedGroup 6 0x247c0968241867621ea07ec37501c2130c232865d115a0dd4070834d11ce205c3468b05123e23fc2d0880b1cba0f0c3d28d6d18ae258c3818d0d0cfa13e45b740bd80c6014c42080fd017a2c9441540fd90620d3425a884301fa21241988d4b106503f625a88430972377c41d40bd976602f44248831069a06d432c85b3108a04b407e41b5896a090442140bd90620d3441e88370fda02f442181b5108e1f143f587e30e8a258c4768703069631644168de10ab621120dac0bd108620c41a684f1036909061a6849d097220ec28c8c80817b12d447484b50cba20c41a6820b160a14bc32c883b108a16741e18af11ada202c3d2851306f6258c0bb867d09b21502031c05305d209041ba8535097a018c05e453586ea217c286cce301c10ba61208ceb10550906120822706ea02f2120c05305d221044248d031086063419d824118050ba6113837505d202f66ed80bc85d32ecc1ba82e90a0b376c07044fd8b42152c2b5879d0cf913d62d08cfc85d3014c420864b106e1fb432e89371076168c5028843031a13c427a84fd0b6621142a5873719fa19f42ef82e90fa21f741a489a10e8a2cf462b86aa89fb28fc24e83c30a3214cc086878889eb197407680e50f7613d44228cfd0cfa0ba43e8834914a913d62d98a3f08fe07844e3403d807a00ec2c544e78bbe159a265c9591342322c579446d8662395a0c0c4a50301097614f825c83af03340eb42178b3e28220bfc4a702fd07ae0f5821688d7127c4b5440f893e2db215ac64d05690f766048bcc82bb16940ae43d1894e34ea0ebc3a103ad0f262528cfe877f1374599417f820605fa1ddc3571ced0e461c6871486b7127c36742718b3e09c215ac2e315650a2e2d183d0850300f43a342778b72245a121c503169d06ae2b0874082f30e4471441578be636ca062ce270791026e16c8c4681330cc47194053818a26c404c815700a633ac04d835a8133026402980c50242026c4d8889a82af026402980c519c609dc04dc0c500a60264231857f013618c42f986d903d6242c0bc409b813602640298ce319d606ac4d38053013602646718ceb0356055c45a41b388a619746c441ab8502212204dc57f00a603142dd85610132118c090809b18661b644858b4302f3261458283ba8137014c04c80c50242136c04c8053018a048444e8ce3105e33ac44287f91116026a090c9e713a1017e2dd81e904861ebc145805e818b014c04c846303660314090892b19c633ac42288b11bca0f2c08281ab1206321c3c0872d0f96298c49a88988243334402940c58366014c0628ceb056a05e409080d705ae035c2578acd0eea1c8432d877700e6075473d41218132014c67581790242037416bc4a11296261c56642b5813206cc02985c119d6338c06284630afe0f2c15a81ab08d620ea0d5c5c103550ad61ce82b5095e035c53987a50ef21d4c64388cb073a167c2a588a307862c3c320858714ea0f5c303860b081e2dba15ac39d0b3e152c4188279078612840ea882d0bf60ad4516861b086a181467a41798132014c16b817908d612fc5d7835b934e22ca16bc4c304ce281c4824179908e223441d41219062199c45940c58132014c062812119d6338c5928cd1093a211c4598105030a03446638acc824333444f38904818b02640d9805308c615fc09085c1079603140bc888f035712fc224866519620f9c3198a27077d05e62518ceb164a12fc4538105030a034409286d112b2298c49a40c580a633ac25780c5110a321c3bc894901a22b32062c39d0b3e12bc0298ceb0a96255c319833b08a60cc40398e570cd20b5c45487fd114621ac0c280d103ae2c3c0838acd0f7a175c3ba81ab0d121d1437384d906ee05e406242d7859e3762131c453073a192c2a583a3058602fc3cb8e5f18bd04862a580990366014c67589e719c62c943f68837107a20bc418883b093a0cc419d812108a6167c1ce83c300e620b433482cf04c614d43de41b38132014c67181b3108a23bc40f892d0b82334460d8b05125622c404d89028367014c0d982d719a224ba16bc09900a60b5c671884906b6269c45a435b99c6212416b80d70946114c3258b05120e167c1e189bd074618943b542d799c6212425185c1113a194c6688c1b160a18e449788b5120e321c67d8779037a25246d082fc83670d6c16b809900a606cc06b822719a22c145928915104623cc482849d073a19844bb89fc85af0b5c0d980530132089c58284a30cba256c1ee846b934e229a1eecb2709c2035c32e839d020e2b343de803b12ee0b1c45143a388a62b34161876a86b70d6c0d9865d00a602646688b05135a36321adc1b305ae0e8c442805306b62c921d1c1b301322c142f3834d1cae229c19786e510d50d6e3fc888b013212fc04d888e85af33ac02942c3878607fc59c86cc836702640d980528503139c41841b38cba338c5828b2510761274229839d0cf1032e39082f681930b1c5dc40bb89422b32029c09908c60324029868d10a200c60d9803080a7014c04c80c910c6032c08c8281109a035c161871f0ee6214405d88588587196c6f887768503032c08c805310c6026406488510662216403984af073a19a4068828113ae238c42786ff10c90a06029809901960464428885910c60e74257818501a2286c3ba86b3024a03e4082884f0c960b643db831710ca) (ReplayFast.packedGroup 6 0x1e8c4d085870c0e2dbc68e8b3c882b061425480550cba13f45b283a10fa21f743d187450d662bc45f18129040a302a0cac195082a014c42f805300c633ac4568433869a2faa20ac06300a623fc254805311fe247c0e783f980aa34a21e8cdb1115908f60238188832b08f4029819512390de61a6810507a10dde6a488fe860b178462a419580c623fc2588194847b018c11e80530b82046444a88ff1246247c668895718362484456854b0b3e351c1008305037a078c135887a860b1ebc4dd426b8bc22f4a11ec06300a6225447f8923123e217c11e88ad04d6238c156cd49124109ae1a68055018a12740828d49124216b413586d1030a04a2135c10512b2132c2ca830a847b018c029885f0b4a197402a864b0f6e1954490849d09ea0f0c43d8185065e01cc1a48c151a2a1cec161848f02190626031818518be0cbc05f8073031204aa117c20112b21f220dbc65d0e121f743f58a7b0cfa284434984150b921d84219893f0e7e23b4156414d859201ca096c68f0b0d01b6281814c80c701b4096806282f7192c4da416f880e120a0b4c62d05dd05361a589b4825b0dd40c5852e816334243494063825a0dd4036818b01c205a4058892d00c605b44314063816201b41ba80e100c605bc495406380c601b4096817b01620dd40708169125a349c45882c71bca062c5b0872512721cc40db80730cd20c7c0a685fb128618cc561414d96c21c9449c82c710fe2bac4ae814d05ed06de3388943066617b45758bc705ee02fc1d840b180da02c41ba850c82db140c4f382290ca902c6031806d025a05ec0b4837501c206dc69380b102de21920b2c9f3160102c61ba818b039e0dd4070826b00e6395c33482c914fe1c5c49f89590e5e1cfc556831f063a238c49788b30a061f243e580b102ca05b44b2822f149e05dc511416d8406073c53f871712b220e44718915127e1cfc38e86ad059223d413c854d060a288c11e817702da31ac482430585460aa41fc416d809a05b2135c1cf06ea0384471892f122a23cc4598671069a0b1c4ba89430e2e1c742eb85fb12b21c3444087cb17960a8c0858304836f05a4031806d025a05ec1ba80e10316152c69381b710ce213c1358ac5128617ec19e42799c8a1144463426b8a060ccc338894712862c042eb85f90bda1c74130894d08ba35342b641b786ea152c070818b039e168413585a1039e152c0b088b5036e140c03988c70cd21144722426b869a395c0dbc8b50ce2140c4a188c70bf217b422e8bee82d301b41ba80e119c6018c036812d06ea062c0b481b711c624aa0dbc86306ea15fc6938e0a82d3018c036812d02f60dd40c581b711c6349c43288b3104624540b441b780c601b4096817b1a4e06dc427834d09761c5c39d87d112960dec0aa8b64836f01b40968d270a96073c3ef85a1036e34b41c38278836f073c036812d06ea349c0c5826b118e06dc31b8937114d09ae3fe88a30fbe197426c8c890cf906de3fe88a30fbe073c228846c82f70dd40c5889901c205ec44e8503036e279c4b082298c6e18cc45541b786ea03840bd889d031639c41ba80e11a4e2134442820b0452221c0db87290eae397426d42298ce238cc4a182a30bae2e620bdcce306ea062c738884d1bb622141a6889111161fe42d0880b06f21c0c1bd82a902ee05ec114888f149e13ec37942298cba39741e187a51ada258c28f867b1a1a378a096c37500da09ac070868d00a60dd40c58377115a038448f812d069a014c4ba871712b22d8423241698cba0d344ba82290e2e1f743f589591a1a05a43e5437786ea1412135c063036b014c44a418b89860382036c063105e01b4415818b036a212413585bb00a6210472a8831107a20dc3f68377108617cc4da863514be124441d43778b76014c42085030ca20d2e3198c3684d7018c417806d1056062c0da8849108a23a472a8831069a09ac4218519031a352c6fb883303aa0ccc416426b8a96014c4208e551062140c2e086510c6e18cc4d984830d1202fc1cb85d712961c744a6856d03aa17ec41641b5905e062c036882b036a20c4163865d00a621042e088e30ca2211c31b84bb091506d672a882a831701b4415882f00a6210441e88370fda127425a84b9108620ec675818b1061054e31782ee80db20bc0da834b109214bc0368831069a014c420884502a6140c4218e031851054e0a988e880db192c4da88e3044e2dcc13588430c960bfc0298841107a20dc3f68847031a259c49b806d1075054e42285a100a6054c420426b8c9619442ce89b500a6210428188e902a721141138b73107a20dc3f6854b118e18f434485d717f6253c3d088330e8a1c84387833305ee20b421982a3179609ac5d5815306ed0606252818088db169432e87090f421f7437685691b82284468685df18550d2e41781b5107a20dc1a588311a5a23a21a5c1b513ad06061a785a30786330c1a5860709da06021a5c3c319860efc3038d1d1c022b6462c41b5905e014c42081b515460d2a0dac64b0c9220c40da88468697014c42084b9107612d44218227107a20dc3f68b7307262ec442381b500d902f62a58dd71561018e05e806306ea03f607e80e085d311b46d340fd897a03ac3468a05160a18e431b823080c7014c05e806306ea038407e812d99c6217a07ec375115a03841a680fd12462b0c32489210d1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c248803910b223ec470880d1202064c25385191c1a26ac1a2834906a20d3c276807305c2118418a890501f2152c00d896314a632ac68681d9038e1f3454a86e88037064c39e86d30f1616140948125013e006a01cc063007206f40ea81d9038e147403184a904aa192c1a2834900e60b8432f863084ab19745c3890d0fd2064c12a463185c20d3c1a883450cba193431881930a3215944d584ed09ba19863308d0d0bb21f743ed8aa10e421e4404f88f08c9b19742a583c30b3e19340c98519077e330c4d5860709da1594330c7611a3a1f34350805101862c72326c86110fa28a40238185019e04b201cc06300721476706851c8073018c32e84a90c9a192c1a2834900e60b8401c865f90aa23ac721877d062611843ab820115e223ca326cb870d161fac3178d1680730b841a284a9007218c40c985190aca1894048463190c211844934625831e19745298519087a285201cc6251036146401c4625895217ee2fd8d288c33167c1e1865d0326294c28c8cc3077e1e2c20685370c0e10f468e41db838e07640ea8185019e0dec39e893912c60bc453d8d0d14220b340ed412d82562c74368862f03fe1e8c09684948c1f0d3c5cb8bab0f9a2c6a306c4bb19d62192048c34f06a219745d5807f17521ee438b893f13421f5c53d8d0d0bbe183404845fb8b3e152c135834f06a201441558e088bcf22c46f28bea8b9b38345f588ae887312ec459437981ee0de421c45238b9a1a442e48a7a8873240c03184a90bcd096632e83c30b4606fc0e684a900aa0dec68a873b0e7a1cfc08189a11272258c3aa86930d2a363c4788a7b07b6181c28f843904b10aa632e837b1bee2694570873d0a46182c154893917521a922f3c06300aa2444477881f07f207340c280cf02562c742cac6d50f9a1cfc5f1437981ee0de411e88fb11c2203467989008acb30845f48e3e86f303dc0e78063032a0de425d82e9120a34842ec85df101a238447d81cf00c6156e704870905521f745088d1c86f308f407b4355839e0ba60c280cf146a0dea11ec06300aa073c086c4a91a5103de11e889d032a018c07b8867021a22d4174810509fa337c494410d847a227407b8867120e24b4248810d125106261aa8072821b018c28c84a919a224bc1e1859f1ca204341a2873b185103de11e890700c612a40ca8055031222d41a681050a7624a41bc851101ed14ee4838d49097624ba0c4c23d125a22740ca84911252062448344db85462b820c4c51900c6064c2d280550952136c1a2837b19be1cec07c815b031211b226dc51900c6064c16c864b0b4a0154254899d1ca20c4c07c81890402136c09444918c9628140ca423d847a226403181950922218c27e8925120612a46af45359a722bca248c90300c60154254865d092224940c9851906f234644588345133a03e409486d50f1a2602248c90300c6340c4588d49097624aa245c05506f1119659f84dd0ef50a8629b878f07b508f611e82a1032a018c232848b0a0a13d4248849d11c626b2282c861109e10be28c842e8917122c27ec4b51649122e25d886488cb018c245846510b2223c48084f9894e1242232c0630952119424884f5910a225c272c34d020a337a248c063030a17046af88af069a15740828d1510fa011c515446590c2064c232448b896a122c5928858891712d40c28b2508cb152c2cf848b0fe2215442784a9020a0f0c1a68d011a8e34541bd85df0bb20834107804b00a21cec20ac1ff0a4108f60ca823d0cba018c6818490847b0a840ca8063047a340c254841519a2357c43044159abe249a11ecd0300c612a411e8d5f112d08f603184a91abe018c254859f10c20f0c2e0841510fa078c11e8a2a882b152c51087d10fba1e8c08687450b0e1a3c4c542a1882a0a84482819500c612ec48082b5894e357a150c41500c606541508055056a12ec25484650997357c47544659abe206c4578105121a119215ac8f3135a208c48a88b3020a1192150c415032a192c32e8063054228142548e3b11d50a8603181850c96169402a865d0952132c0c48ae109ca0a84154842900f60fcc1fa83f71aaa2814625418980c604640de81cb0312317c44080ed01ca0ad43a744e5830a169402a846d01f21194094803b09b720fc36b44cb913612ec44b85191ab912ee25a88e288db192c16c899d062e0d14100837b12aa08e220ac0630cba11b420a88e1101a229c1a6810507f61c944ac872712c61cec3f2867b1a1a3124381865f1679105603185a10a96122c20a80550b420e241c388a309521a02245c42b085234d44544415882a19746a487fd099510560c28055091622a445187fd0829122e1a68aa512aa0dea236c65d09ea0654325846d111e21d4502832f1a9e2402232c1850cba3454590812905521b4c4b184650cf511b6031819508da340c2d0848b00c619740c284bb1a0a206c47584cb878612a40e081d1030a12ec33d8d0d142215942ef8761152a334c35080ff093112ee3e887dd0f461d146028af088db1974681846d0923240428c84a71aa900e601c803b196906060c08e0c88db168424584a90cba11b41c388eb09e213f2245c42b19862432236c1850b42152c20a803d0b063082232cd0d1422177c68e4415878612a402a85a10a96061457082a10552105427284f908ca1b4437b8c8d025208e41028b9688cb) (ReplayFast.packedGroup 6 0x64c28c856502f62d341fc886310b621540678e091a520bdc153804b0e3e1c7455f8791129a0494206853712660f7407f839107a6176c2b6417b909a22642d280550121017e198818f00be24940c4886080bf0cc4254817b05c2192c25a86510b3a2d34254864b030a033c5de82f710c61c5c02f860c831f213444c81898b4a01540c2809082f7014c42f8895102e242447382ac82b717942ee8764825b06142ae40e583aa09aa048c1cb09b5023e35887670881017e1a283c30a9607fc3d18af10b0e0804347808f0635006e031801b012205ec494812d0312241c49484b10232039445a834d035e041444e851100be080418540e580a6248c494851906da241c258882711ee246441481190c9616ac1708215125e039444e815b078614642588193068a0c4c18a820101f2126c3c0877d03fe1acc3ab8789025204946b5853700a2030c1ea8bab0b16154c350412d8122219c031809102f624a400d818900a6248c494836d120e01542588193031e24bc32485a90aaa165c100812d116a0d340828722825b15542d4864913aa0b840db8a39025a055a0dbc3b508e61754323418f8a32241c02a84b10326209c47b89190786168c6a482a1198622d421a8437087a181430385b30c960b840c7815b82b61cec61c418f83260d1468e84c9167e055c3c0861d0d661c0414d8c2482f7024400d817b00a6248c0318657125e241c25483c300a6248c25a85bb147e22d41a68181843a1cec4c5417b8122014c491806302f622d429d886682f7024402981b71245024600d806304ba05ec048417d92b21cec60a417b917202c46af8119115e0d340828433112e017c4c582011c361cea072c5bb147e07a462f847f01da03941ca85788123097400d8063012205ec4ea80b1023205f4157836082fb02c412a834d06a20d3c42788a711461ff445788b300aa064c0c7412d8cea2642058c4a9094e2402048c25d0122197400d8063093a0db40be8073069202c4282812d0c9216a42aa859118e6181456f86930bae2932096c349055d02c61a4812d0c960d241b680b10b5215542c88605055502c61a48e0d069202c44808897124e168c16c80550c960d240c2898b1a2a1d1407c8493133a11b418b8397052a06f44e3822282fb0db424e817d04aa096413c850501620aa41a68181114d09e61b6817d04b2127408c827905da0d8212cc6490b5215542c88c7318ea15dc2bc89b905ce0962176c17d04f20abe70682a9920222bc6a4892684f3127412a836d069a0d441a7884f110a229c45187fd115e0b6c02a8193031e22cc32485a90aaa16446398adf137215e412cc5d30c8e19d4203418f8a320f0c2d184650542330c21b843d0a3505f61578278825b383443040b19c1a095432e881b11d6240449383c30b460964096860b041202c2096c18f02fa015446a86b10ece04b438f893f0eb21f5c1ec83db14f6104c22042598b46015412c82a8855f127415741818cba064c28c89ab09ba13b42b2805503020e241c38e4311e61df42d187068303146432e819503021f743f58522855f09542658d5f1036240443082ad80aa03da155c65d030a269213cc279093a06141bd873b0e7e1b5437d8e1310c2240444b8055065e38f46374279893a0d146af889710c2267419780f910fa0a8c0c2838116421cf402a89631a0a24020e3c185038d0876082821c84bb024400d823d896a14ba10ec95903fe14d20edcd4910e906de00d84b502f502461ba80910226024400d8063036e014c44a81190b76076c26385b083b704642638a3e836f024403181b700e60d240298e0d123906de0db805311fe225448e885f00aa064c25881db115a197424541db865e21ec15188ed0e7e1b5437d8c6e836f0d141a6805311fe225448e885f115a01544ce819309620cbc07c887b05462c82048c01b00c6024402981b703b622e45f588ac83b7014c1a681d9917222b20dbc05310be06dc1a681d9115906de02988e71212205c2b081b683b3192c02988ff10be01544738909102e26d424e80f6832b1d143908c49175604b65d48db501862df207bc185019e34a458e812b039a1652048c091024206d2048cbdb0122014c42f40919cda014c47f82ad1159006e03180f7003604b443381951252064c0488073038f033c60b4091920e24a4258892d038e02420b2c34d02ca30e20e3c907125212c40c988290c960b8428c81c7068a0dbc1578c391bee1cec0de815b043a24ba0e3c461062a0c4c727892e832b006c07b819500c6071c68188b5030a033c70f41c7869a340c45a412d81ee006c496823d120d024645a834d035d00e62a58278803703dc0ca806306f2006c2f3890300c612a4431891111de207c32e864b1a0624940c985191c1a26ac1a2834906a20d3c27684dd00e60b842308315125603e41e1849b0f021de40ff874512c61e242c2825d013e0aaa00dc37901ee0654031801b00720244453842f120102462e684a904aa19741a68351069e228c3fe88af032614644d584ed09ba02440ec81c70cc102463128619012100e601c8433114d00e632e803903b2071c096838b03b62e1c45487eb058e0bb21c5c38b071a228c1638dd883b72fac3fe81da825b0d3445488a30ffa061406784390952152c1e1859f0c1e0144096403985d20d3445487fd095212ec2fd88b280370de407b865d00c6)) (q (ReplayFast.packedGroup 6 0x244005805f00c627bc096406380c6027c198807315de0244029800b00be27bc48e405f8016047425c89df0016047425c809f0122018c0a880f709ea059402f84e5109d017e03181d903260ccc272805f10d505960488861124a22bc0b2834d02c2192449340f7813e02440318331067601cc57780f710c1059632885bf001505460058d1b023b024408e812d86ea044c0da411d8122070c031809f0662076204fc0910016018c0a885c5013e24a40c284b90439027e00581510b8a059425c8a3f0cba018c04883cd025a047427a816f02f61f443ee87db032626843a28791170e0dec1c08ca5069a0d3c3fe84a70a3214dc206809f15c904b600581510b8a059425c8a3f00c6024409684f5056a05ee21988ae825b002c0a885c502ca12e451f8063012204b427c81c6825b018c0488925115e04140be832f025a21f20a8c09102a206044948185001612e403184e502f622d20c0c00b02ca054425c89de82f716e451f41658122018c08c8b8902f50546048800b00c606040d78151125224b443381cf02ca346c45a4151835e02440a841959a0a033c4b84151836e018c4308925039e0ba40e7890d11d6206c03181950fba05420d7c063001602440c084b9035e24a44eb8214835f024410981810016024425c89d7035d087651f821589ca22d2109c897036f0ad403141af80c614140d781c7036e07665778072836f0cbc0db41c79bca38320dbc65d060a36c443541af80c624944578105069a39a443e832f02fb01cc0be8a62830302440c089d7035d060624e8181030906be0c2805307a224720c2c05312450606048817b80a6357c48e416f94f62d942eb84d904ed054653d8d0d0bbe156a08ecca303d2283a048cb050015012e2888af3074a047200dcb970a41002e0b780910016012c00d806302f606bc058818100e633ac0a8418186da19c4675812b186e13640c280b103020dec39d87430f22266449388af078608720d7c17b012201b400d417b82de002c025806302f606ba0a8c151112e2efc44241af816233ac27a8151835e04140a841af910a07644574181914e02c444781af120105ee048800b036e006a0b7c0630036002c048816f0162012c6758bb1066201cc0c0817b120106066a588af124e0f0c0c0417b977e229a0b7c121036d05460c280cf13810246005804b00c633440bd8053124212a41e18181031100e6492891d0632225a005c04b0036018c005803900e619a404888590952014c42f806d10c2064c28c89cd09b203fe61b80998c662a8a048c36d06ea02640298091038e04ac21f80fe825716cc32488e30b4e2a4423d84070cde30da07fc5f30b660aa432589b501fe1a24121847b150903fe31d866d0cde261459140fb8c7a19b4337816e8133024405885b318360cec07b8c3901321cec02a804f0092256456588fb0dc2229a07bc87d10ae22ba04cc18504810246018806d896a01b201cc67100722164254805310be0cc4426809110c206bc427864b05c230dc4da850709fe11c43e782608123014c129885e80730cc407f8091111e0ccc01c409184a602c43388055186e13640c2837b0e7e1d0c36a87910256033c4cc8896807303dc43a400b8096006c031809900e619a4048805300162164447890311fe073c1c98901096a140c25d890512f600e2005c0530016217c07d843f10c103ee29484b50a060434336866f01f60982005c091001606141098b8d0e761cf44d0893902a22fd449242139a96225a0e3c113112903ee2238c431275002e02a809100a6002c07d4151839e29fa07dc1c71129024604880fb10b205446a5890082a3054419d89c482a3340c0a840fb842602c410a886310b61fc442a8861032614645fa87eb0fd21d143b18791067614dc206884b087a0df414f8bb110ca25ec1e18cc3167e126c30380fa842b01540588185042a09066a58d15020a22ba10ac1850c96306c2ce821505460cec6a5887c842b14e41bf42138122340c109805500170614254866906f6140c25a873b0e7e268436a86950256144c05f853f153e0ec440a8447077a250c2f6800a84272e144274091812205ea0e1c053123905ee02988fe8123014c42f891f00aa169442f891f030a02441204099866202640bd40cb819e2bb204cc0cb066206143388099038604340ecc519019e30a41db8cce83870ccc57582e882f721644478355120502660bd809881ef0614067857281970cc4029885f112a03dc47f404b8036018c1a4834d00e6012c10a82130ce2014c1b881d91172229c2548253115e064c28c8c3709b237ec067853303861e540de80ca84a719c42818c36842b018c00d834900e6012c338821301fe16cc2f98c370ca6063e32c847b0c6a15d207fc05310be2254199887b030a017e0678bbc8097017c1a6804b19d6229a025c34d00be084c0c78371036e02c40c28ceb1cf622c445487fd115e075428c80cf15da0bdc025871f0e3a2afc3c8894d024a1034499853701fe0e441ea83d30ad506de25a816c831f014c1a6818999d622b207bc91f039e03da086c861096a140c4a188ab0bf217b44a840f7821a217a02fc05f04a6026425480f70666212a07bc0551a52073c40f88ef122203da02fc331069a017c458884f114e22140ea810d80aa043202fc25f0662017c42c888f05462bac704405f866212a41a7835100be) (ReplayFast.packedGroup 6 0x252c38f8abf1b8d02765d888dc805b02fc06288db005a03f467184c31112214c04e88a10546238c46e409d81fa22242618d2706ce235a016c09d11ae031446d80bf005a0be41a8864b0f6e03b2016c09d11ae20d406288db11120c64429802d01e602e405f82d71142192c66880ed97e208dc46e409d896a0bea047c3c3095201540e7859f0a962bb417b87170e3e1c743d18abf0eb21ab42c3812707b20f6c081839b013a09f404740c5818a08f446b40c588c603140908374818b118c06285b3079a214c07680fd183620d44508b7f066503b642984a108a6118c06285b3079a00b405f880511a6233444480ed11422dfc16388dd0786168c6a4820b0f6220d408584c3136a00c431a8a9b11be05bc0de865d01ee2bf45ac85f70bd61c5c38f886f1782260c3b9829d054a13242a8815081db118c6ed80f0805f168c02a84a105ee046c51d402d805a00bc076834911b505960908ceb1112228406486df190d03b6012802f02ca23641bc88d1017e0ad444480ed11ae0d84675835086c30ad444480ed11ae03f4012802f02ca23641bc88d1001202fc1b08350856b0094017816511b20de446882b511ae12d407482fa86f312fc1bd42b5856a237c0b288d9004a00b405f8367098620d418c80bb10a61dc46688a29129a237443785e113d50d9e5928853039e0c6441a8a250b5a373c46e435585ea1c7c3b980ba856b059446c802f004a00b405f834f06aa22241b388a1058e0ad446b836f11c623742a5837906f623441ce859f06e10dee2df83f086f322240e7885306eb338c078437194160bd21b7c4bf05ae234215ac4b5056a140c545845d11810d9e3258ddb19d632c441a885311a2073c18c82f711ae1c7415a84bb129a175c5fd88dc86ab00b4017834f02ca236400480fd01da235c1aa8ceb06c31edc02f4355960a234405f835181fa20d445084af073a114c08280bb18e21dac02a81ff10a6321c23b4165817e14a40b280fd01da20d446b84eb05123254450428981fa0a220b2c52901c2059446f802d005e0d3c44480bf106a03c40c3834d11420d4438c894a86a3228441a80bf1b8d0d3e46d83670b6615f20b2c02f005a02fc0b288d701da03a44448835030e0d2446d834d1142145c4a5434d8c9633ac49b885311a2073c02a84b115d90d262d985790c6a194a0b2c16508c614a4089888882cb118c29480fd051203f441a88a1100a234c46680d589d2197428c84530096041463d8b4506be0d740c887810ef21afc3968949161603540b24347830e356a1a1c55916110cf6682851901fa20d425887db0f223442199cd4911b90c4e6a488a085f72c9417440fd85f603f446b4307805204da17dc0e10d1a038426186550c72236c17d81bd05fa02fc32588a10c9223746718b0510a62344182c20b020d0bee32488dd0986373c58288d084f319242d741718a7e05c413c42df8a32126a137c1c9058e082c37e82ee84d3178416f41fd859225f2095c7ad0eb615841b385b318f204ac46e41fb8e42077e06782f680bf0b64325805f17e103be0688dc680db07f403680ef11b6009c13488d080db03bc46d82fb005a038c3c981df01c201b41a140ef83fa214c17d8889005a02fc2b081f703f609bc139830501de038425d8ddb0c4623744508449181a0f0c468430583fa0bec016856103f6214c44480ef01c202fc25d85bf1bb6237446888a105470f0c60641fd8b8207f462e8011060907f617d81fd11be0d0c0f2826f04e6236c17d8889017e06f417b893f0fae1c5c3d185c11a0a236430d8623089212ec30288d1054623720fec0bf05f622240de82f70e2e2564016879301c620d40fe8333116e0b2467588a106ae2bca0fec2fb005a07f419e85bb0ce217cc344848108fa15d431a89b4860b0bec01680ee85db12f4297426990a620d413482e911b109a605f82fb111206f42bd424b8bc2198c33f87dd0dce1c3c5e5895304960a7413442e990a620d425d8a050c96214446e8e1d11410b9e31b850309050ad625a8503128618f424142af8b4a2fca156c0410d050aae16c89e0833b067461a80e082cf058c0b3427f8f021eb456e41a99b921d42001c5cb035209fc00142a79c2e252a151c54b0b3e3352150c1d5196502ce2f08663059e167c2a583070e4a1cc43cc89630dd20c7418f85670cfe02cc266824f049a34f214fc54b1a6905f60be894a8513306c56789d684f313542934277840a1b12135c0d11aad097616781d884ab175c57b4253924a240418c886084830b1c164889e843b092c14442158bda2f1a08dc7170e3e07fc3ac87730235027e331809e8427226c5e188b2823705dc22983c30c8212641ed8513023610d462d84d90a85017e02f822283b32ac464988ba838f0b2459441c383aa072449288b910c106de51385ff147106d64628347115d06be22a846882b313ac0ac41ad82c6388a0c9c0bb139619020c2c31105c6088a0b2cd3119060594374418181ae0324251817d820a385a0bdc453197105e62138cf682df39b44c24165835a0c220a8c411137d04b65c3865d1231047616a88f8812302441c8856b1a6e159a07bccdb0aed027e1648cc512dd02462708c4c80cb003400287ba8097041425385190095018e25c8b9a804f12e42dc8179075e0fb41f380a700ca009c0128c7e80bf192c16c8bf1011a0a545c5899c8017))) (q (q (ReplayFast.packedGroup 6 0x258431b84bd11c618cc32c85b30b7e349c11e826d0906038c07480bf0b3a18e431a81a70a9604343c3888f109a0f0c72e87a50f561e643b181dd04ca22740cf807517e621a412bcb53057217bc0348385141a0cac1488d0683bb069444887f90a060ce428384ff112e21a400a84a50396171c16f8b3f021234f42b5410d8a960b1c0ee82650672141c27f81610fe2216c08682610efe216442583c3094a14642e381a502e1077626c89d90a0213ec0ee89070546219a0eec65d058e152c0b087f110b62154130877f10b2171c0d281dd0402095c1b8839b07422a541394257837a095c4a342738cba26220d3c863034e2262136c0e9017e0ef42408a27082e2a3c1238265125a07ec492426584ca241c43382a3113909961328897111e213472e899f0f8909960b081fb10c1091e49381fb125d08f66cf8487000e0c1a11dcb95046f178450941fb956a1f120d3cb610faa252a0c8c191079e069a0eec2c70a960f0c578830d0f4a1eac3d381090f321ba43ac87e51b82123422c848f0d3e1a6435c86071a7a015a0d3c267057a170467188ff0cb2381c0d38df30c42186c22785d7010a02ac03082011492091c0de827303ba247c30181df1242192454841df95e2257c65941dd936222e411241a784ce338c48e860512462a043f189630b8223fc6688957124218d4661859f123e29ec4c285d701ed06461338cd1079e062447f892105fe2c9415e85c119c6127448e851907860cb4461866903160cdc1678605112a1a643f587e90fce1c843b18757092a18ac2c78201168d062e6f98d770c420e145b4844e82ff099434c417183aa0dc417a839b07421c5c54a8dba82df2cb433f416582c221120aec5030966289c528844302e2120a0a9c22b034d054655488e50c5a2c42095c64508a22ce418b41158ee611ba017c2c709a500b602881910251006e00d802f106a33ac016402f8a1a006a016c02d11122284163802f11a2006c2e08659093a0464082811511ae131c06b812b02a22a8c1b788da82a3237c22986490cba23741e18dad0a96059446d412b91ae00b4444802f11a2006c4ab84ef05ae236a08ac105005a222401788d10036170432c849d096a334446c88dd0a320f0c24d87810d6603f60678dc6805b00bc468801b0b82196424e802d01fa255c4e88c1b19a220d44dd88db114223740de8105078633ec46b84b511b2146416f878103fe1cb43c48a63116e0cc468888de805f006c2e08659160a27c425c88d9106a235c60d8519114203145a2401b82a22ec446e885311a2006c32c85b311b600bc4eb88531112073c2d188a11a92082c72e883502561eb2017c0fd13ae0c4c41a401b91a2006c07e8835005e16cc46d864f093a2ec446e8853005a0f0c6a488a118be2f9c07c8115096a182446b411597622344017864f0036214c46e80fd106a3524450802d18be2f9c2d988db11b2045428c8e50822b236407e88d10b6605cc08a81f906760cf446f401b805e16cc46d864f093a2ec446e8853100a234c4668889039e057441a83191a92235c45082e911b2006c0a981cf00aa05ac1028209003632fc1e1854b0b4605fc0b7858703161e5c3cf81ff05861d6459f85cf1a7a0f620c5c3c3039e152c2d18bfb1b8215ac2e486a11a7a1a9459f8b351c0105be3d287ab0f321d643b18dc11c022e5c24c416b8b462bc4595823882bb0f0c0e7849d0b46201446988cd097a130c46b88d908a60e7451b815d042e12543a981dc805f2ec446e802f10a505465d888dd10a616fc017412b858e1c84396870115fa0c246e68238813b16fc0178cbd11b900be01788891836228407e88351c3a00bc4448c1b114203f441a809d0cb10486222828c8227168c11d40d3897212fc202402f805e06f40e481cf10de236c2fb8cba805f196408988d101a6130c25a883511ae035c01740d38cb2062c46c811311a2196424e880511a6233441a84c701a6236c0ef801b8a9601541e185a30e2e1c7c38e81ff0f461d644a6852d0b0e38041ed8cb31b82081410485c9086e006a069c57f0226234432c846300aa0f2c24e802d100a23342b0812111be04ac069893f02d61f5c6e240d380aa0f0c2d182ef05ee18bc16582cd01a61a6c3a4815107b60f6421b83aa825701542b084630786168c40288cd09b213b409582ef05ee18bc16582cd01a61a6c3a483ab07b205463a881ff1c8104ae1e185a30e3e05ac3ac85eb0bea0f645e08397152d048602a81fb0255044e32c84b9097e044a08dc3c30b46082c16382ef0e2e1c744ac87a30d5a2ac4184858b154a0d7c1ae81090aa61a8a079c54b0b421af45fd40c58f021acc077402d805a23442df80c50cb103c60528085089635d2076c3570fc1031601688d1098a20d42df8c1b1142027625c88d7097e326446c406d96f202ea016c02d11b2027446d85b3018a038441a84b10cb201b423f834f0a320d1c46f40c5805a0384016809d11b60f342d98c76813b00b404e80c501c20a2444488d7079a20d42638319164a214a062c09d1a4e20d401688d9017e031444481870699031604e8ceb10a6349c41a864b005a236405f8c1b05b216b45f888dd04021b6c2c18af0813b00b446c80bf1142031444480fd106a12c40828dc70da207fc04e885319a209b446e409d81fa20d44508d490139031605f802d1142236407088350173) (ReplayFast.packedGroup 6 0x252c38f8abf0169053e423814f120902d605a8846829f030444d831900aa24ac2d98c1b131a22ca05ac9ad1675028e42380c1019e226a02ec05d004a249c42380c11136028c4908d0311660cb446480b50c6e26cc0828357017e1f8205ac025124e028c50289208147009449380a3097e275c45989e710ca211c060889b01ae245441184a308a60cb446483531295028e4238905095e030444d80d7122a23cc41180a310ca015419688c908a60b2433481c70cb62c7438b871f0e5e1dcc19c89fd082222042718183029e0e7c05a819a8147211c06080a311660cb4464815186ae084a051c8470182226c06b88b9065a24ac46480bb0592204202dc4e914390096060889b0322009443281cf00b6232416482ef0e3e2afc05189050b7e2f7460d884701fa22ca051c0c1113606440128865039e016c46482c905de1c7c3b98abf001623746708ad1108e24840198d2706ae22ca033c51705dd016e060889b0322009443281cf00162374196832b125e22042f0805b02a206542ce89f1108d016e0c885e10182226c0128865039e25ec0a840258b82196402d82670049016e00588dd057a14a40608ceb0b82016c1c283450cb2211c03384b904262482033c5c10cb20096012895680b7196424e88b3057a20940bb80a303ba07dc423820700b635dc03382971b2d081e060889b0972060449041f78cb2099c099805a83bb05dc060889b104a30d442381d9819e05f2051c0850106028c6bd86dc83370b2419041919256064448285b50182226c60d88b3058e34fc6c9892083230f340c888650b6e2a8c01286588323030444d8191124216cc60d8e6311650646060889b0b66306c45982c718ba211c02a8187019e030444d84b11639032e258805501950306060805c82ff19a44e14153878a0a043a682071a5d03060bf892702a6211c19488c9066e24bc331833511020304459868d17ba289449589050b3a0d5c01984f7094231b20bfc153108e0ca44648337125e0cd444080c1116605fc32c85b306ae043449541538652232419b892f0cc60cd444080c11166054c4328191124e2c140828905135a01540cd892b0bc236a44908a05096a18e431b8b8f017e08c20cdc52f096a2e3c068892083232efc45941538b82255c32c802513ce12e4493815312410616337866d163d054e2948d7f16c50306060892702a6340c49041538c96195424e800b11ba0ca419b8335119224bc440866309ee054a060c0c11242017419b8e4882a7192c5518c1b125616742df8c6d12090306060833700b903063258957125e192c432800b11ba0ca419a88c9110203044b088468183061c27886630c9624544798823126e2a8c60d8905125616742f081cb037619fc315854f0a9a1f443eb824b0f3603042b78d3d0a2a051c364405d80162372012c637104a192c00588b300360af40c2892700b6009402e84bd00c204cc490838506ca102c0c5892f05321f1c30983ff089d017600581530035016e15e8a49048a089453382951aee0e12012c009004a00a402d805d1b2e131c1128489052e07743104185944a24f20bfc4bd081624820a9c2bd108e019c02580a315d1050e0c380ca80ff114c2508d1e803b041406b82c70ed61dd44ac81ff0e421acc707830915320bcc0938125035a0a0c676801d012e016403f83c30dea054a09ac2c913c5031e0bf86990c562f5a03ac669063e29bc0a18145173d00ce0c8801510be2f7447f8033123e26c42d98aa3183624845128635115a24744c2820b0a3203dc08f85f30f8a248a019c85f006622545d88921018e2b0c48e833712461f1403a87e2818f2ec44908bdd11fe192c4568e5d0f4a01d63cc80748143359c6b44075866a0cdc43d8b95124500ce42f8bdd11fe00cc45682c7014216b403a892081430b1c5ee88ff00ea32f4490407587860762019c64b10be23fc2d2807517622b0c4eb8921123a12741e1851901420ce44908607123a14642a588ff10be073c40b88e7121221ec019832d118619a4164823701b2031c71686890cde19b43638409026a047412682050d821cca09ac945152a137c0a386eb099d02862a5817f0cd20cb446140338ac20bac0fb887b123a146447f89210786217c40b89090c0a181c0c2808103360b041c28b71065a1a1c34283b91186187c28480a70142132411b80bf018e04d401980f9061e043c60982df034a34f4669423785920f0c2a585a5039e0bd40b88717049a09da0c2c1dd030a0ac4343861e830b2794088836b030a0c520eec419089d01d6491807510f604346ed891c821b35c43e2407592460ae403a82eb03f62474261819f151e0e145bb844d122501d615c8b51070a0da41b5850b13ca130c2268dd4802b12f44b08d2711c6196431b86330b3a16cc2df823d017e03a407180eb002a213c45988a7110a1ea445881a50a96043445a865d03f622bc0cf8c8f077a120c26c80750376095c43541bb846e0aba086c8e3116622c42a588a7078622a43fe89d9067222ac457886b1bf6129428c85c7065a09040b84015897a349c4b086370cb216cc2df823d01c603a405f86330c7218d4471826d09061364086892b10ca1e1444d8aff058e1c5c49f89590e5e1f5c3e487cb040203e40ee83390a0e13fc0fb801503762fe41248e6083bb24ac49782470cba283433f80690bc2069e5a98880821b)) (q (ReplayFast.packedGroup 6 0x88e5d7802483d715fc0f5421b9cda009210cce2f0049084e5d88024840f15fc4bd41fb8afe348a0fbc57f0519077651c8024835f0cfc01241a795ce00920cdc5a7004906566688024832315fc4c241858afe30c20bfc8e30049057610d802482a31844012414f8b52009209cc649004904de2bf8222824315fc11240f58b26009206ac597004902962aa8024813b15fc1e540658afe184a02ec5ad004901164d88024806b00ac3f98035001e01742618065001a001425a87c108a600a4082849d008a203c04dc05501362064410403581120ff402e803508361084293853e808b017401a841b083e011401f84bf07d1017601a841b083e011401f805d101e16fc1f54043808a010c3248c0080bb00a4040808b011200d402e8119001e0014006801707fe0ff40228043005617f43f980f504b6209432485ad0b2e012c5df863b0c860d14653880281370f3401482ff008a089c6a48b7f104901760078005001a005c3f7802b0fe601743e0809b101e114c25580ed006a175c2fc85f50bfa20a441087f709d20e740e5828f08cd026e01a841b083e011401f84c507d1017601a841f084212f458b8960806b00a4022803f1012204c01a800f000a0034052859d00561fcc076880f088a017426283eb097212fc03283ad0f82005c410800b013a08cc3fd80d5066e20a2015c00f000a003404d802a81db167402280430b46169441288210c9232b2052c02905fe022c0448081007e0034005880701361fcc05289e517620094090880f01da1fec6a487ef097a03ac09b40ed804a002c403809b0fe6003401482ff007e03b462e84bd0b6604dc41080bf054503b6005880701361fcc07a8024814b0294005857f0242203c40380ed027220845518635130904e604d87f3060a00a2090c3ff0b7e0482076c0bf0016201c04d87f3001e00a4076800b100e026c3f98029041615fc006800f000a00fc0208a0d055a005c24e83c3081e1df451b87571042162c2a4898481eb00a400780ed9a92019204dc5c1008600fc4ed405d808a00fc2df83ee806313840d740298ffe192c04d8031005219a4060805d0ff60b243ff8043001e0014020800d1a06005c188834514b61fac3908aa3067220844be87f68063030402e87fb00520b24007800d000a1f0401887ef008200fc0078005001a283469f801680631ffc020804300ba1fec014800f001a00143e08311068a0c5c31f86690136196c38b89a10d2a1464018881c8183003c0068005005500c6007800d000a1f046ed8cb119d60aac032880f00621fcc3fd83191041026e01488290016201c02e87fb0cc61ffc0228043007e003c0028041001a026c3218311068a03043e0840b103a28344eb8065093a12fc06b880f01da1a4c302859b004a0e8c551882081db1fac390865a81831ffc020804306220d140078005001a340c0fd8016814b2ec4412409b9b3a1ffa02ec7ff000a026c6ce40298ffe022c04480810086003c0028041001a200c170802906360d8c015c00b0f2500a632587fe804b0574012852f12550096060889b00ba00944938ddb116600ac01480bf12420b5c5ee89048053030444d802b124200a4012892701ba002c46e815d00ba067c6ed8139116603e419680ed119100ae01289270052057402e850300563304242402b804a249c0ae800b11ba00a402e819f0a06150428983391102030444d80bf005613040c2814f12560cb40ea88c905920bd438b89a102fe340c459402b80ba03a4012892702ba002c46e8029033e140c2a380a500562892052c029004a249c0ae805d05ce2582015c417030a246c1de402980ba00944938a250b82030444d8025124e002c46e802b1242340c45982c700ba258431b8a25125e05740cf8865014a04fc2428487005213641f1871b00d207240d340a5804a249c02e802b1242002c46e8961125e340c4598a250182226c0ae819f017e03a44a5893f0fae2d9426c8547162e0f8420b82ed077900ae497805d004a249c51280a503222324628861700162374012892700ba067c1c283450322232433180c111360b24512846302ba1f443ee89590e5e1c8418e824902a2220406e8b41037a0654506813f016e03d4015861504e90656060889b0322232433180dd00ba00944938a2507ca37744824151868a030444d805d001623740128927033e20940a880bf027204fc07c80a712261f2c45941518182226c6d28b41125607240a888648323017401289270016237451280c11136067c30b83850cba0d8c53c88b2814b24bc02e8025124e002c46e8a2502ba067c2a3854509b2144c0ca819b070a064411f80a502ea2f74050419b868a29c20cac025124e017400588dd033e05742a28a0d02ea064600588dd004a249c02e819f02ba37542a3415d80ba0094261892682a3017401289270986274a0a7c025124e250c2f8850300ba12dc0ae893108ba2c7a05ac2990c25028e27b8af880bb211c01289270182226c412805d125e028c432800b11ba0544490814f09ee232405a87750e4203243bb88b30c960d8c45c8219125623f40ea89f70709054601284fd124d053e0518865108e009449389e7120a030444d80d70cb61c7c3b9814f017624aa0a7c0c11172054445940b581820ecc44d40a38146009458289268147028c060889b108e0094493890500aa053c4908d031166) (ReplayFast.packedGroup 6 0x25fc49281bd10c216ec00583c111b1005e07d872512720b1c1788e6f019e00cc4214011873a1ef2004ce67002e0b7400880b31086002443081e705fa170432c813114960382004c0170166210c0458bdd1202168c004891d094201d4457864b1546249432e826280130b74004896101d612f431b82fd03c2367a03ac0b310862f7448080090116206c475890d08c601d449285b303c20d0a03ac4a104160f0c2d1854b1cba28dc1388107073a1e942ef86f112921e642f48090802f02cc421808b00ea157c00b80e70292317c162863905b622bc039866317ba084c551895712c224044928861123a114c15f8e5c80eb01d449280b31086022c5ee821312020f0c06d85e110fa078c19a832f03da218446c8073002e03fc45781b504b9036e059884304262f7448083c30b3e152c0de856903be1e5c0ff87a30b0e181406d88af0c9633ac11f8d2713ae03e448e849d1531036e059884304262f7417f820b10c217040708329057a062a03ac1bd0166210c045881b11d624342b081e903e607bc4308017008a03fc457820b154618d4070865d065201cc1678357006616cc5ee80150322114c27b865901ee12742eb867f15ee1f443ee80db0e5e2f143878bcb00e903fe325810f047d02ce73380ff124a04ac059891d0016236408c808b065201cc2d98c1b115e09ac1678357145e07ea095c86101fe249405981e9025618d44ab412b811624742dd865d023215dc2eb8b891b5103fe045865d0166247400588d901a2022c27b833510fa1784695867e818f13dc63640b381fe249473380c709722404095886100162364194833500e621f42cc808b103624340828357016504ae0638e670972240407f8925093a0464119805501f6192c16c83c30b3e152c0458329066a01cc43e86630bc2072c5ca823b03be2ffc3cb84d904020e5c0ff812b17e212220a5c1390ca503fe022852f0972274429784b910c22f6c119408b811603ee00588d8818f275c32a8139018e2c9443040c7973608ca045c92901162e9204dc11d00e9024e01f83848117022c48e8053011624a446c891d0136031c42180fb12020cb4039845f012503ee06b892511b20f3412981950b3e152c1ce832d00e60b2419c8c9106e1031e492832d00e60b245ee8901067221f40ea80dd06a9026e46c809b123a03fc26c88d90592031c42180d706721a1c43e814b037a072443080ed954616ec50b40c7923a037402282c909b2206c48680c7120203ec17a80ed067221f207dc4a108a619a416487170e3e07fc4c187730c82119c5c8851f16b503b602281bd0392070c43088010b7607ac54d40c78b7227c460d8843012722bc1ab8bc2811724a40498243018e03b442180fb1002009c4808c370c7619bc59184070bfe15d4045814e81f7024c121834b018d03b625e896118ba03ec48d8b16818f024c1218925018e218407684bd12c2099c11440ed801623640638861067221f41968073108607f438b895919d6087c45740c7801623640498243065a01cc1648e6714d2175c3448633126e2584480808b1085024e33680c7012617b434440c78972069c4eb88af01da249406389ed10c103b62f885571b71031e00588d902c203061ab809b865a01ca049c00b11b20ce443e881b11d6243448080930c6a192c09c88af0136210c62e85c110c2072408d409b92020f0c45782c70b8e206c475890d019e08cc058810510c22c6c0c1809b124a07542cf854b12fa1f846a381d706e21c5c1ae820d0736105204dc5f10b7615d423d86588127002c46c833910fa258442180cf011606544308055012624942f8852f029e11ec0ee409383aa0bdc38e86ad0b4a08e4100805d035d022e0678aa3124a11e440d890d011d02261e18a991a8a27aa040c66906b2182c063405180a22c52032c1ff0f463652021c20b020a2f3a002c005033901060028c34807f0014489402b800a1d72014c00506c900960028092801f033c65b400d89ee037400682f50e3e24fc3b987d719910036314862f15ed00160158005001e0034012802900c61ce2014c00f001a001402187bf004a1dfc014803f0082002c3c980650f76258425e8c5d027216cc09d833707861e0c05f8c0d0f0d0196007800d000a1dfc0408028808700340078005004a01943bf802900861eec040cd490425010e007800d000a010c00b8519007e010425e813d02ee356a032c00f000a003402184a5002d0096060800f000a003404d87bb17ba1ce4032800f001a001404d87bb004a1dfa032c029001e001400682c7059e1e1c01ac32900e50096040808b011227940078005001a010c00b8247070613ac0128d3f0f0d00960218081006a0f34227800f000a003400b84ab01da0ca419b833500e61efc3a7866318da0094002800f001a1e0c04585b30c4618842f58064848f003c002800d0086005c040808b011227941238787066e102c3df424785d62dda04dc00f000a00340148081011602244f280431932005a021c02901160224040800f000a0034021849d096a12fc26189e50e721eec08284530056026c3bf40438056003c002800d01822c1439c8041007e28343dd877f005235240bf40259042010c01240b58afe02d2120c57f052503c62bf80f0847f15fc5f3423784f2009202fc57f00bd06de0db8024846715fc154423184b20092112c57f0f8d)))) (q (q (q (ReplayFast.packedGroup 6 0x17201cc99300e9007e214842b003e00e4045885b00fe24442dd8daf17ba317402987ea80ff00e4045885b19c6000c2e08bdd18ba23ec5e4807f1211022e00f842b084e022c47d800b11a6028c488801701e6073c3d685e10e4221dc53f80a5865601ca051c01f011623ec2d1842b084e028c3f387570b1a082c5ed88a8814719dc096408f944a000a045c5bf13e200e601c8003107a007c214842b084e1094047885b011623ec25885a300aa0f6c3a889a11b5d022e00f883d0072000c2df8d9301162422047c003085210ac213808f11f6022c48484b9148a22a46d784a7020a1fa43b182de811710a42158425095a022a047c003096210a421584271b5e1fa467587631152041424d408b89d219744e74039907a00e400f8429084e127425a890901ae13dc56b403993ae00e445440758fca04b201cc83d085210ac01c89e70cb216ec47d859d053e244201cc83d013a216c6a48c6711f5007e00f803911f601d4254883c80eb01d45128075007223ec00f849d1232022c25089088117140c4b086370c660b9c48d88aa80eb00e447d801f094a000a01cc01f093a2e6a00fc919003e242401c885b00ea1714133883d1836279c454822d000501d648c801f121200e442d842911f601fc48885bb00ea20f460d88a902f20b1c449878080ff10ac21384250a96167c1ce8cf480eb246400f89090072216c21481790f02014e3908052802f152c2cf801680a716ec40088b903d618d44548b09058e2a3201cc4290856109c21281790f021df439087110eae00e447d85a307b6163400b822b02d100e621481790efa1d5c3c0872100a6234c01c883d065a196c45f40398856109c4f884c50b3a275c2c6820b115100be2148427084a01542d183db0ea207fc3d184950c56005a00fc919003e000c25a84290016234c1968d03117e22a41dd820b10b619642dd816c803f246401787891342007a017c919181200e401782c900e60cb40c688d280731c5c4d08919003f00245c3832d003d00be21484250a6230240aa82f0803f19a445f4017884e10ac2c340098016006a001c2130012005c001801f17ba009a00fc0090b66005c0018861003e12f44218c1b0465007e00485b3002e000c43089b50c9608cc62e88428013005c0018861124a00e4480801f0012225c0e7802f115e082c14580f91a9205ac4218047097a04ea017c0170072349c42189010006218402a864b124a002444b81cf0a961684045890d1036197400580b111b20f0c0b58bff005e08141cd83a1118a0b2453f8a690e2e176454a82c2803f007c05f8039120224940018861002e243440d82a3115e349c04788428073018c00b402f80062184100820b0b7a22ba00bc01f123a00e4421802f1712005a017c0030b7e16cc129401780ea00bc48e80dd0116028c3d280391086005c00588d90572000c430807f183617dc457861b058e082c3028589006101fe48e80dd0116000c03f886080eb247406e808b0072210c00588d90006218400b805d00ea01fe49281cf05ee1c7c3b9826a805f247406e808b01461de439284f70072210c00588d90006218400b859d005e01d449281cf05ee003438f8563022901d615c85f7014a14bc0ee862307be07c2017c59d183622bc163802e8073022c01c88af1cde1c7c3b980dd09ee000c430896d17ba1964480805d0b660a8c492403981ba000c430864b17ba2a8c480807f1249000e0018925002e07942fb80ec8007002444b808b00722314331801704be23ac40d8ceb115e0b3c1ab85c10cb201d424e891d006213dc7378457083a1c5c49f89590e5e1f5c3e4831d000627ea03acc5d17d6210a01cc00b11b20cac00bc017003f002444b4017803e005c457887d0386349c48e808b0c962a8c49285e117ba2404250800c803f005c43e88af1086007c60d81c30c96022c2ce85b30b8201742df892510c22e5448085e10f2e2394534862f0585007e24e86590b7e02c200bc87d003e005a017c453020a160200fc08b005e21845a5871d129a007c2d9805d172a249200fc08b003e0b1c62e8659123a1274229803181ba00c2017c01f0b82196425e891d08a61274163808b005e00c627b8b28805f007c2e08659097a037448e401f868a210c01785b3003e002c46c82bd0cb20e1424e817703b1007e2b08843058e243440d886103922d2c38b871f0e3a256455f87730d5a00e448e80d700620f345c4810508a626340d68bcf003e013c1418203075100c606b808b16961c74356871f0ee62afc0e4890d11d6206c480887900aa059c0188127060608d4152829d0d52056c006403990c2210c013890100aa2a9409c80a506da04143da80d4805f210c1a282c7011624942f081d512fa1c74356894d005e21845ca813900ba00e40d389010b4a0abc02a836d0a921ad410080d4807324941638843011625f438e894d068a17840ea802f10c22e5438f8abf0e2e07fc4ac82eb123a00e40bf80d7058e23ac40d849d035a04142298a9902fa263406f809702a500be00585c111b20af432c838502ee00bc0c0891c805f12e47338cb31201005e00588d9011621f400b8075005e249203ac2c70f9201d438b89a1016621841638ab1029e1f241008139014a03d430289ff011502ce16387c900ea24fc3eb8717134216ec045865d0d2629ec30285d713b901d6100897d05de) (ReplayFast.packedGroup 6 0x23c42584bd1a4e21ac62e817f0b7e16cc43a887f12c218dc11e80eb078602fc606886880d70cb4035886c831317c42b8867309fe2a22047c5c1011d028e05188aa811f065404781890016099c32c8c2310de21d425e832d078621ec229806f10da103c43f82cf0cd21d8c2a586ee8313220c0478c5d081621ea077c0ef109620b4005886f02fb0cb44368101819e255c325886b06ae2eda077c5d715d606640c4871d129a007c196886d02fa20b4067805d0e3a253438f8abf027221fc3fa86511846127407785690c560402077c5a510ea24dc03a80ef10f505f609c887f02fa2abc329419990fe175c5fd87a10e42062643f897510d62bac0fa82f710f6033c693882c830701d4111417d827208dc4b08e5910f501ae5ee82cf0232089c005866906ae21bc019801508a601ac441806f017a21fa037c5f3154616cc31a819101ed01ae5ee887506ae002c437803308a619a416780bd10fe16cc32c808b09d2362c28c83c8802f01bc03582cf002d031e2cf80c681cb167c072416b894e35ca0aec6210c46174c05a414f894635f20a3caf10f561d8c3d287990f5a1c842cf83c30a96075416482a11b820bd42f185db0de20554353824d036105161cd85e317c104d65a081350e2d04de076838481ff057451e40fb81461a22033c06705d600a2078c5c500ea1962073c145028e0602033c00b11ad012e1ef81f6804b0f9c1f780f1080500161098029009600cc1a2802510be001445682c706ae230c195887b0392039c1c2832d01da019c49140e7809600cc00288ad06ae230c195887b17ba23fc012885f0b4600a414d826e800b012c0128033068a192c002802b0562044418a831105c604da002c0290096009442f8bdb123e073c3258bdd11fe00cc1a2838502ee03b40028041179214646ad892313ae04bc18a83110c7e080414b81df0bae187c3448b7102590096019834517ba0af42e082bb0d6e0e1432c808f004a04cc5338df3025a1882025c04b108200a4073885f01f622b41ab88c31ac203fc195887a81ff082c1638b7b080103ee02580e710be192c32985bf01f5039e1a28029057a17041c2865902ee062424e88411ac205f2025c04b10be21040148d61176e0622049c0e101ce024a025c84101f616fc60d8659115a012c03a40fb91fe21040148d6100aa168c01488e70786352425488ad17b6247c0e7854b17fe0bdc0b58aed07421c7c1048205030605a442e4029912a084c014859d0b8216cc42f891f0a9603ec4618669066a0cdc43d87d9124503ee1948894805322540148329118500a644a8c1b115a03fc1a2803310820414014865904260b3c07d885f057a186c3108a630bae10d439287270e621f94334849d102e0cd419b831f063a21ec4918145028e093412787c500ea23fc4e883c3123e152c2cf817917c103fe01488950cb2127460d88ad0652230c1ab80331082041407d885f057a0e143108a630a22039a07dcc1b115a0d5c01988410cb2084c1058bbb01fd00a644a8c1b115a19641098605005203ec42f832911860d5c0198199108103fe047807506ee210207dc659093a306c45682bd070a0cdc19481771246230c1ab803310820414531872b0e4e2afc3f281290f8a011c07d80ff14ce0092014c605112a306c456865904260d1405a80330ba62104082819910be0af4311814f11fe274452183c3123e03842a5859f0052161c46187ad0e5a298a0a7c033057a210460d88ad0096053a0ccc105093a35241fd88ff0e561c9c03a87630fca146424b86270d3106363318972829f170c0a7418b8b72306c4568841030e3584253817c81530acc3108df3025a02a419582b6829303fc07d814880a70374029409b90761fb441b811b1061005e00b809a8237005c08d401d802e0072048c0170121060600b8944806f005c01b4179802e34f20b8c01717a105b600b8a9482d3005c5cb4167802e30ba0adc017137d055600b876482a7005c3544151802e1afa080c01706a501f600b86a480f7005c5864077802e040202cc01700b1014e17a80398e3e1dcc235402f8cda19bc2b08bc7080e18ec2d98574803f002c4374017805e23ec00b89090942005c484801f123219744ad402f8b7e005c4848453003e2464214842b084e196424e865d17b1005e029889102a60fdc1fa83f300fa01ec03b84290856109c01c88fb005e04e42528d531986005c2d18150805f194c4b0883d02a600e447d84a50b82216c017805c81d703ac25e823d085a317a01cc937003e24640298891007220f407584b9085210ac31b84850cba36bc26c8aaa8073054c253801f0852109c68d88a9020a00e424d415382aa01fc32c80531122275c0bf8b2510b616fc0ad896101d6054a0adc8fb1152352441e415580fe14ba0a9c6370479045605980b10229054642d89d11889007e109801f1122002c19b88d2829f036c3114149804a00ac0a886208277014c0b8403b80761b2a028c4b100a100ce08c8032805b12c40164005810a0012098c529034504b6294844e825714a429241278a52142a001c5450005045629f8002821f151c00140ff8342000a07dc199000503d627d800281db067c00140e78a7a000a070c44d0005036e22480028167111c00140b18a02000a051c5030005022e261800280ff12d40014053803e04e4029865280eb12fc0014053803e)) (q (ReplayFast.packedGroup 6 0x2542e0884d00aa023c44c87810e02033414d82b910e60072066c00b111202e4022882f012a17044268d49110a023c44c877d0eae2bc410085bd110e19a4325801900aa12c44c987e50f021acc094809d82ee0e141a28a5a808b02542e0884d011e226405c80e7008a12f424e84311129025604788990a9602e42cf800b1112025441780e7008a317424e88950a320f0c1ce8453081e2cdc3be8a37086a1d5c4268587057a2d5204ac00b1112306c44280b9011e22642cf80951a92213459282bd00fe351c44a820119ae33ea04ac00b1112306c442808f1132152c05c859f079a14646a481051a6a213465a8605057a08043108df3015604b2047c0b90016222444587f90b662f6c44280950a5e127404e8195057a0f0c08e882f020a0b7c3c086b30e5a00b40c38dc70252033402382450402023a08ec095013a14640ca89570c6a06442d980b9079a317444a81a101ee190444e85d70ef219742748d84813b02542d980b9079a02744178c5d042601bc7238894813b2f6c08c884d0a5e025444280b9079a35241b68a4304622efc44340958b6619645ed88850172022c03f882f112a0274082884d032a321c3c0811d0e5a298c443401981f2222c100820504120c5c18882e505c600fc3c38095003205a2047c30b011e0c2208ec77912920474135889c823b002c19688888213034405d40b98172223c25c889508a601d428c8109105e04744428b450ef225245f2411d88be223a089c7d30a61042644784c5017104061d0816881f70ae400e40ef8a0e2cba073c08b0089032e195801c808b275c02240bd8106065c0ba80a0808b22140bf800b11122c944268045113a030405e40459132002c44480b91cba1e943cc8b95008a029600e8357014902f644c80b90016222432a8139164a0ce4019884d003a072c6e740458caa04e432e854b0cb2167405c888b0ff22c94019884d073a12842298dcf1cba02f40e887a505a6011205ccb9b111d00de3c086b30e5a37bc01b408f9906059a01bc20b06120fec168835d06be059c01b8d32808b25243cc80448113197425584e9039609a203bc3390039007e3888757003d015e14381d2803f007c02b86bb0de901ae334831f023a039a022c4e7012100966e9810e803f161c2c5828504210076012806b003a05ac441401d803e007407740278b7e194a00ec06b008a212c00e8947004e308c01281870b7e032c43a404582fa01aa013c06b019e02e4012401d804a01ac0c3801d0b761964611849d066e21a408280cf0182270200ec0ef00d62f6c435802502321fd40678045004e062c25684eb003a316a022c84b10d616cc03580cf01320094438887519c21b4436b89590d5a1c44022852f036e026461b821908f6066a022c4b100aa0b1c2b085a304162d845528c63022609ec0de81bf039a01dc6db8ba716ad00960448045011e01fc43d80251106007c0448195109601ac0c1887510fe0c64077c33710d1036e03f865481130094441801f00d6023c24e807f10f6114c044832d10da036c344833709b221a406b81c681b70094441801f065a21b4047807f10f601d443a806b013221fc72c854b0b3e0cdc43480cf0202251c16483708113175c047807f10f601d443a806b0112308c2ce80db10fe152c0688b0e81b700940d540898bae023c03f887b00ea21d424e806b020a3524643808910961e0443f89d10e420324434408f93ae21ac32a863301b6023c0128883003e01ac08c833701de21a2047c01f004a220c4eb886b0caa18cc06d806b065a0cdc436886906ae2f0c43d808f0cb1036e0128883003e01ac07d832d10f621b419b8357178621a2047c5ff03110096012884b0b8203c443a808f032a196403f887b00d6321c611408f8b82196403f887b00d61de44a4826a804b01ac08c8227011e21fc2d98bdb1846027443a807501b60094111409d844e0f346a4852f00fe086a047c01f00d6023c4348213013a16fc084887510d612a432589d7065201fc436887b0cc603441d1409d80d6308c32c8d4900ea21d2047c06b011e21ac084809d0632352443d813900fe194204ec08f10d6042400f806b0fea21d403a80db013a069c0a4887b021e035c22984a3003a307204ec875044e01ac08c8025813a0092084c06b00ba16fc0ed408f80d6306c2df8875063221ec03f89d680d706740358109033220b4047819f034301145ee806e833f21ec275849f10d6212c1098bdd03410676035819910f620b4047884b0c96194c02e864b0caa131424e88750786103c5518a3710fd01ae416808b033e20b4045810902fe023c425800b00d621ba084c19910f6220c416808f1096067424e808b098a13a443a8453021221ac3258aa310fe3964233876b0ee21e8c3888c1b00ba0f0c578821704561742084c82d033a131443a8883033221ec04584e9093a023c42588710fea084c10583c30b4606840c08397073e0e6408487d10b66194c31a865d12f215d2084c1ff0f46019459f858b021201ea0c0c5a30786082c22984670ed61dc40ff87a300ca1c4459f858b02120f5c1ec85530aa210dc02681808343114c43a887f1cb2233c72e419d833a067e4eb886a833b220c0cc887b105a023c425817f041621c43fa8bdd0cb221d42d984a1078621fc51b810704e2373c3208a99004202bc2ef85d90382147c0c04199905a) (ReplayFast.packedGroup 6 0x641948073081619a443388b5120e082c1ab8519023e1a62006c2eb01ba0324193814102b21b8c3b7846a800f0af404a81310c4201040998a668007007c17f80030b82002c00d8bdd164a0af400381950116008c02082bd011e04c4030812d07fe02d46f9400780062c9404582bd17ba170400f82ff000e0e1409980ff14ce029a003c003164a022c15e8bdd0b82007c17f8299014e052a001cbdd001a01cc00380090006007c00a892d06ae102c0194015801a01cc00380090006007c00a8019004e084c103810d120e219c09f8357006500560068073000e0024001801f002a0d5c019805b0fba1f5c390876f12ea2b4442c4015920e219c09d8212801b001c0048003003e032c00a8005065200641638b4d001a039c496400d804a216443384ab0bc20032012c2c712ea1c7c3b984d315a2241a00ac0090196001c00f82ff12c212f462e82130c6e1674075823d003202fc1638b4d05ea1c5c38e843b129a00542a585690bc2241c09d8866802b240c40f811b10c5001e004801f0232001c060801480430cdc00c400780120014001801f066e398c00c40038012022c00f82ff023203b432c805d004204dc1a28015000e03845b48003021e0cb426889410a1e02d45b8400781161964010813701da00d400f82ff0142045c003806900d5007e00f808b17ba002459286590b3a01740108137068a00cc012803f00a622c4453884f003204fc0134025803e022c5ee800901da2c9432c8021026e00d407080250005014e01f88b1114e05244274035810605cc050402181da00ac30b80bd0005007e1098119006a014c039800917ba019c45888a7109e19a42a5859f164a127425e8005073a114c28c83c3027a19040c9812100421df416a801e80cf2f743258ceb1a4e059443188590ebe081c433813d066e01dc5a6801880a700245ee80cb06520cb400c80531162229c45a854b01c9014e3258088806b014c039800b00360cb4005801b006a0594029807301962f74033808986c60222033c06711610226523811100560e1409789d680cf229c04488b4806b00d400c800b0036014c03980cb17ba192c45888a70a960cb407288b4806b002c00d803500a7089c5ee80530c6e192c33488b1114e1ff42a582070786129428c8067115a12f4075823d003202fc07480e30592073c1b882f50f5204841cd83a10e4206940b681698c0e09fa033c4a50861014e033801900a600240b2c9610009014e02983c30a320d6a029c2c917ba240c0e7805280cf19544b0800b098a194c033801b0b3a059419b8e2a82cb002c00d8027027e0cdc6c8415d841a08144274155828a240a01ec54b0b4200f41e18af10b0e08142e4816c82a316cc2e088628293073c09e41458c02211209fc1cb027b2f543cf87590f2e07fc1ce83c31b9e1284229864101160f5c2958216827739743d6872112e9023e04782448087073c021413997d620aa098c15d070904a62788848819b22d40668848820f0f0c229839d0a96119c3b581ff0f460b0c4c18a9915e20c0441840cd9a92241a026c5a5073a082c72e83c304e2041c3d280cd146e177c37889490f32013404840278016009c00d406d873a01b206ac25f03f100760f8801c8193097c1a040578f4609f414e820900ae087205bc721019101ae09e80b7027d009e19a801c804701041c240178c660ce400e8671106603cc41883570132211431d801710820cdc41781d512ae24dc415809b16960db402e8717045e035200bc01109d60ce400e8671106603cc41882cf06ae2e842048099108a1fb441b89571056072c013883b09560e7408e8c9f08de176c3b587750e5e005c035804d0045047606e811c81e72ecc00588350672007400889570caa306c5ed88450a9616fc41d859d093a20ac3f68837065a0f0c28c8833066e19a441782c9024211640a3820501b200042ed860701e50006000816c81b310dc0a240018002036409d41219b56125208ec337105d0236042808d02610046005883500ea20ec19b882f065a20cc16486690426047424e807f108235840378011108904761098b2513ae196441588310b660d5c0b2407580ea2e6a086c3570219039e274871a818b0af405589070b8214641e186410ef21df43cc8757018a24b44e8835b003103165788cd917a902e623180ab0232290c59240ab99d622d42e282670cb2212424e84b9020a248c28c80c514ed011620588410b820af41098c1b164a12e441d8045105e2744422859f198602a630280a78c4237cc04a40458816210428c8b25097220ec2e08c1b1062255c31a8213057a19741638045108a064404a86230c42175c3028d0a812b04b40558085014e023e5248120808b17042cf84d31986007430280a88033084c05c80950b822134022882f0032023c44a807f13ae1a72047c0950b8221340478899023a072c073411d8172023c44c839d008a20bc25780950b82213402a854b0b3e301a073c00b11120074022882f017212bc04a85c1109a023c44c80d10656221c6a48669110a192c1d140cd8352174200cc045105e02e425880950b82213402a808f1132152c2cf800b1112222c3fc85191a920f0c442864b019a11d459f82df0c5e116c07c81030032291c57888870f5a1eac040875900a20f640a9815107420e6c0aa869f04a207040d840cd808a02e40058889105e))) (q (q (ReplayFast.packedGroup 6 0xc41d800b0036084c003849d00fe001422980d109ee003448185b3154618d40c8825501ed0036000826b0ed6114c2a58983029e0026005801b004e032c0a68018800f002c00d821300022c9432c89d710b216742d988a7120606e401380a502c20062000c00f000201d400488a7120e084c00180070ac2002c00d8011164a195431b8633014600340024011801e000403a8009114e000c41d8105120e084c003800b0036127403f800508a60344006822700ee007419b8019058e0a9c5e780df178626340b18097041e0162006c83b10b2010c00c8331001a01ca004c007000201d400789070426152c001883b0016006c3258ceb01b62164002832d08a601cc00880090032073c09a40118016006c000864b01b6001400780750006034441d400f800201d4001800f164a196402e801110ce275c06640118016006c007865900ba001c2b0800100ea000c00886550c6e18cc0518077000a00745ea879f0ee60422007c0070002002c00d800300fe001400a800f002e004406882130016006c03b801d17aa1e84390838f004100760ea8020802f212443388b501a202ec3b581ff190e0652007c015001e192c005801b000201fc002849d000e000c0088213065a0344039866907450056005801b000201fc002800700060054325801701e6212200bc3190012006200ac0070b4a002c00d800100fe001400180150022084c18c80d10a96006401381cb00d90056000807500060334109400f99d6219a003c00100ea002c00d80030426001c2d98bdb0cb201fc002806f1092241c06688b510ce321c4e88781016e0062003c213000201d40018903000e003c4eb8144801f000403a89030016006c109892d000e000c4228055044e127403f8005028a03442298009065a006403982c900e2071a003c00b0036084c001884510c6054459282bd19d603c424e807f1162240c0028105190e0f0c068878108461acc0238125048a023c0bb829507090006005801b000600040038005001e005442284ad030e034400b886319d622c4082851902f5005e0008007001e0054005801b000a005c48180030046211200bc003108a12b4477881f042616fc60d88b10a32041401b8b44802b084c2d98aa300de026461b85f30cb218d42ba80d30095003e005801b000e0014000821300062124496882711ee12b45ed88b5020a14640628a77006e219a003c00b003600041098003000e2124496882711ee16cc5518bdb094e196431a88b5097206440828907019a0f0c43382df13a20af404a8781003204c4359872d0f9605dc01681251632059c6b580c30441001e000821300060074003800f0cb22e6c4eb85b302a9003e000801d000e002c00d80030972003c03b80150be6211400f8902802b006c34483370132005c00c80151205003e25c8001003a001c005801b0426000c27f847b042a003c55188451206008e03b801f866e006400ac1c919cd003e31a864b0c9e15d40aa400790c60544551802f186e17cc0c740018016006c0038001001e001400a80630016006c002801d0426216410383c3003e0cb403984a70786146404086690fe221542a58077066e006406781d50592036409081d71682116c22c87170e3e1c840a3872f03fe1d6413f803b05be0144303832302b5007e253810505be1e0435980fd00410076005801b0426000c2e08b25057a2bd467584b901de0254098808d04490056005801b0426152c000800710ce170415e8ceb0156146445a89070b3e02a469a400f8002001c00780b910cd003e000800b00360084005801b00ee035c01c838e8003001c005801b000621244158213164a33ac03b849d10620004275811d08a611a43ba8337065a1c8400c81fd00e5000628c849d0a96000c03b87ed10820cb425c833700e620ec00c8669059e167c1e181fd0242071406c872102d20002003c00b0036000c0038849042601dc0e5800f066e006404d864b01e5003e001800b003616fc5cd8c1b093a12e4418884108a6047427584690eea1c8457f8020801b19a41ab8078800f003400c81cf0016006c0038b9b0972048c00240078016006c109800d0032001c4838077019e129c40685a10a96073c1c787170e3e1c740a18abf0ee61ab44a68049009e0cb4007846b17f615ac03981030bc60e9c02b874b00f90036003800b0036003400e85bf0029007632c84b9002b0cdc483400d8016006c1758029001232640058bac8013306c19b88a4800f002c00d8ce90426006401385a50962089c2b08003065201cc003864b066e0b6447b8519078602040048c5f030a035407c8e4d078d00261e182d90c96169402a84b1044e017c5f881a504022bc465a87ab0eb20f647008100800f002c00d8ce9042600641e68003066e0332001c009000616cc5ee8c5d000a084c5ed86590ca601bc24e808b0c6a064407b85eb000e0034015815f002a219c45a8907104e23dc61d85a3041614641e184c90c821df438887571c021634305860702a6056c0b883990301005600185b30cb2022c62e840b0009003600185b30ca618d462e8bdd0426064407b86330c6e1964045806f17b60014006812d010a020c011812b06e60c9409384d70816055a006c0030b662f741098bdb0cb2022c32986350322001c62e80f70bd60074319863900de0014098862102ee181405a8241001a) (ReplayFast.packedGroup 4 0x118c10983c30b46003442285b315462f6c31a88310322082c07b85d70bd6004c264800f072e0e641cf8579037a046c00c81f303c21eec056807b0b1613dc0b7400f8416168c22984a1106e1fb400783c308a612843d180650b1616345b58a7b0216154430584f30fae366c0ad400f8ed613dc233400d8b460f0c22984a1106e1fb41ce854b009a28dc4188a990c960e8c1618107015e1dac3cb84f30bd20242002c00b003600240018001008a2c9403f800508a6002c00d80090002000c0228b2500fe001424e82bd0b82197400383cd001a0064013819513a2031c422400d89ee127406e803115ee0b1c2eb800d10610026000816b000e002c00d8003001e001406d807f0426192c32c85b3001205140a840098016006c0078005000e0f3406d807f0cb216cc00880b101ea13642ce8b250c96084c00080030a96005401380090032032c03980170bbe00740e780cf16820dc404f871707421e8c01e401d909e029409c4017819e063200ac54b0cba178411d8de9109e09843f887d10fae171c25483c3020a07fc3d1879b0a5a126c24c856702ba147c22d8178802318dc58b88c1077a0ff405981151582043a007c007095e06cc00040078016006c0038b9b0972001403a840b0001001e0008007000605ac41d400d8126188a003c0010cba)) (q (ReplayFast.packedGroup 2 0x24000800d000e001441585a31986181c30583c3094a146441b87ed0cba19dc105811f0f8a0d7c0948113086e10f41df815a801b002400180051056000432e8007079a003442080db00fe084c3258659106216cc42280110a9604ec26c80190376009a006c0090006001441588370fda000432e8007079a) (ReplayFast.packedGroup 1 0x1c0018009001a129428c8001000a20ac32e800b0036084c2d1800f10622f6c422854b010e03ec6828d5b0fa2268404e400f8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717802 : (runProg 6 (evenMask 217) (s1717802,get4 s1717802 0) p1717802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h14 h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h120 h122 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717802 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3907,(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,(R u101 Z1895 101),Z2797⟩,⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1145 7),Z2161,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,Z1355,Z2366,Z3515⟩,⟨Z768,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2604,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3928,(R u1 Z43 1),(R u1 Z43 1)⟩,Z964,(R u101 Z1939 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4035,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1187,(R u43 Z2225 43),Z3321⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,(R Z1472 u30 30),(R u43 Z2395 43),Z3570⟩,⟨Z804,Z1728,Z2651,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1018 u92 92),(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨⟨(R u14 Z441 14),Z4055,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u120 Z1228 120),Z2267,Z3385⟩,⟨Z599,(R u94 (R Z1551 u78 78) 94),(R Z2484 u128 128),Z3617⟩,⟨Z868,Z1765,(R u124 (R u120 Z2691 120) 124),Z3837⟩⟩,⟨⟨⟨Z184,Z3992,Z184,Z184⟩,Z1080,(R Z2112 u107 107),(R u57 Z3111 57)⟩,⟨⟨Z469,Z4079,Z469,Z469⟩,(R u121 Z1274 121),Z2335,Z3452⟩,⟨(R u7 Z710 7),Z1574,Z2541,Z3665⟩,⟨Z899,Z1856,Z2771,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,Z1905,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z327 71),Z4019,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1151,(R Z2168 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u43 Z509 43),Z4114,(R u43 Z509 43),(R u43 Z509 43)⟩,(R (R Z1365 u28 28) u59 59),(R Z2377 u78 78),Z3528⟩,⟨(R u14 Z772 14),(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z369 71),Z4039,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1199,(R u43 Z2232 43),Z3328⟩,⟨⟨(R Z571 u28 28),Z4151,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u94 Z1527 94),Z2435,Z3577⟩,⟨(R u1 Z823 1),Z1735,(R u124 Z2675 124),Z3789⟩⟩,⟨⟨⟨Z155,Z3958,Z155,Z155⟩,Z1023,(R u120 Z2054 120),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u14 Z447 14),Z4060,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u57 Z1242 57),Z2276,Z3408⟩,⟨(R Z625 u5 5),(R u63 Z1557 63),Z2488,Z3632⟩,⟨Z875,Z1814,(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨Z190,Z3999,Z190,Z190⟩,(R Z1098 u30 30),(R Z2140 u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z481,Z4086,Z481,Z481⟩,(R u121 Z1280 121),Z2341,Z3477⟩,⟨(R u7 Z723 7),Z1584,(R Z2563 u58 58),Z3690⟩,⟨Z905,Z1866,(R Z2777 u56 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z938,(R u37 Z1910 37),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z332 71),Z4023,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),(R u43 Z2185 43),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,(R Z1388 u92 92),(R Z2381 u78 78),Z3536⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z2641,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u101 (R u71 Z1999 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z398 1),Z4044,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1217 120),Z2241,Z3338⟩,⟨Z587,(R u94 Z1533 94),(R Z2456 u64 64),Z3591⟩,⟨Z833,Z1753,(R u124 Z2682 124),Z3816⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,Z1041,Z2064,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u14 Z453 14),Z4067,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1250 57),(R u101 Z2304 101),Z3432⟩,⟨(R u14 Z659 14),(R u63 Z1563 63),(R u57 Z2499 57),Z3652⟩,⟨Z880,Z1822,(R u37 Z2716 37),Z3873⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4003,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u94 Z1117 94),Z2144,(R u121 Z3138 121)⟩,⟨⟨(R Z489 u78 78),Z4092,(R Z489 u78 78),(R Z489 u78 78)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u14 Z2345 14),Z3488⟩,⟨(R u71 Z740 71),(R Z1603 u127 127),Z2579,Z3712⟩,⟨Z909,Z1870,Z2784,Z3899⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z948,(R u101 Z1933 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4028,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),(R (R u43 Z2194 43) u59 59),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R Z1392 u92 92),(R u63 (R u43 Z2388 43) 63),Z3564⟩,⟨Z794,Z1723,Z2645,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z994 u28 28),Z2024,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z421 65),Z4051,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1223 120),(R u124 Z2263 124),Z3352⟩,⟨(R Z595 u92 92),(R u94 Z1541 94),(R Z2461 u64 64),Z3613⟩,⟨(R u65 Z853 65),Z1759,(R u124 Z2687 124),Z3824⟩⟩,⟨⟨⟨Z164,Z3987,Z164,Z164⟩,Z1067,(R u57 (R u43 Z2076 43) 57),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u14 Z457 14),Z4072,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u121 Z1265 121),Z2329,Z3437⟩,⟨(R (R u14 Z675 14) u30 30),(R u63 Z1568 63),(R u121 Z2523 121),Z3658⟩,⟨Z884,Z1842,Z2758,Z3877⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4007,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1135 7),Z2152,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z493,Z4100,Z493,Z493⟩,(R u94 Z1320 94),(R u14 Z2349 14),Z3509⟩,⟨(R u14 Z759 14),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2591 u122 122),Z3718⟩,⟨Z913,(R u37 (R Z1888 u5 5) 37),(R u120 Z2793 120),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,(R u101 Z1896 101),Z2804⟩,⟨⟨(R u71 Z320 71),Z4015,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R Z2164 u122 122),(R u94 Z3193 94)⟩,⟨⟨(R u43 Z500 43),Z4108,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1358,Z2367,Z3519⟩,⟨(R u14 Z769 14),(R u94 Z1646 94),Z2607,Z3733⟩⟩,⟨⟨⟨Z61,Z3929,Z61,Z61⟩,Z966,Z1958,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4036,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1193,(R u43 Z2227 43),Z3322⟩,⟨⟨(R Z567 u28 28),Z4138,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1473,(R u63 (R u43 Z2401 43) 63),Z3572⟩,⟨(R Z806 u78 78),Z1729,Z2657,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3953,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1020 u92 92),Z2048,(R u121 Z2943 121)⟩,⟨⟨Z443,Z4056,Z443,Z443⟩,Z1229,(R u124 Z2268 124),Z3386⟩,⟨(R u14 Z602 14),(R u94 (R Z1552 u78 78) 94),(R Z2485 u128 128),Z3618⟩,⟨Z869,(R u43 Z1773 43),(R u120 Z2692 120),Z3839⟩⟩,⟨⟨⟨Z187,Z3993,Z187,Z187⟩,Z1083,Z2117,(R u57 Z3112 57)⟩,⟨⟨Z470,Z4080,Z470,Z470⟩,(R u121 Z1276 121),(R u14 Z2336 14),Z3454⟩,⟨(R u7 Z713 7),Z1580,Z2553,Z3668⟩,⟨Z901,Z1860,Z2772,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u37 Z1906 37),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z328 71),Z4020,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),(R Z2169 u122 122),(R u63 Z3225 63)⟩,⟨⟨(R u43 Z512 43),Z4115,(R u43 Z512 43),(R u43 Z512 43)⟩,(R (R Z1366 u28 28) u59 59),(R Z2378 u78 78),Z3530⟩,⟨(R u14 Z773 14),(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3940,(R u65 Z66 65),(R u65 Z66 65)⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z370 71),Z4040,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1205 u56 56),Z2234,Z3333⟩,⟨⟨(R Z572 u28 28),Z4153,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u94 Z1528 94),Z2437,Z3578⟩,⟨(R u1 Z825 1),Z1737,Z2677,Z3791⟩⟩,⟨⟨⟨Z156,Z3980,Z156,Z156⟩,Z1025,(R u120 Z2056 120),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z450,Z4063,Z450,Z450⟩,(R u57 Z1244 57),(R u37 Z2278 37),Z3424⟩,⟨(R (R Z647 u69 69) u78 78),Z1559,(R u57 Z2490 57),Z3635⟩,⟨Z877,(R Z1817 u107 107),(R u37 Z2710 37),Z3861⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4000,(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1102 u30 30),(R Z2141 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z482,Z4089,Z482,Z482⟩,Z1288,(R u14 Z2342 14),Z3479⟩,⟨(R u71 Z733 71),Z1585,(R Z2565 u58 58),Z3707⟩,⟨Z906,Z1867,(R u120 Z2780 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3919,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R u37 Z1911 37),(R Z2858 u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4024,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),(R u43 Z2188 43),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,(R Z1389 u92 92),Z2382,Z3550⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),Z2642,Z3763⟩⟩,⟨⟨⟨Z87,Z3944,Z87,Z87⟩,Z989,(R u101 (R u71 Z2000 71) 101),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z405 1),Z4045,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1219,Z2260,Z3339⟩,⟨Z590,(R u94 Z1535 94),(R Z2458 u64 64),Z3594⟩,⟨(R u65 Z840 65),Z1754,(R u124 (R u120 Z2684 120) 124),Z3817⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R Z1046 u5 5),(R u57 (R u43 Z2067 43) 57),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z454,Z4068,Z454,Z454⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3433⟩,⟨(R u14 Z663 14),Z1564,(R u57 Z2503 57),Z3653⟩,⟨Z881,Z1831,(R u101 Z2729 101),Z3874⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4004,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u94 Z1120 94),Z2145,(R u121 Z3149 121)⟩,⟨⟨Z490,Z4093,Z490,Z490⟩,(R (R Z1312 u28 28) u58 58),Z2346,Z3500⟩,⟨(R u71 Z748 71),(R Z1605 u127 127),Z2583,Z3713⟩,⟨Z910,(R u37 Z1873 37),(R u120 Z2790 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,Z950,(R u101 Z1934 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4029,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R u43 Z2195 43) u59 59),Z3317⟩,⟨⟨Z547,Z4129,Z547,Z547⟩,Z1393,(R u43 Z2389 43),Z3566⟩,⟨Z801,Z1724,Z2646,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z995 u28 28),Z2026,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z424 65),Z4052,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1225,Z2264,Z3357⟩,⟨(R Z596 u92 92),(R u94 Z1544 94),Z2472,Z3614⟩,⟨Z859,Z1760,(R u124 Z2688 124),Z3830⟩⟩,⟨⟨⟨Z179,Z3988,Z179,Z179⟩,(R Z1072 u69 69),(R u57 (R u43 Z2080 43) 57),Z3105⟩,⟨⟨(R u14 Z458 14),Z4073,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1268 121),Z2330,Z3439⟩,⟨(R (R u14 Z676 14) u30 30),(R u63 Z1569 63),(R u121 Z2525 121),Z3660⟩,⟨Z887,Z1843,Z2760,Z3878⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4008,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1137 7),Z2154,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z494,Z4103,Z494,Z494⟩,(R u94 Z1331 94),Z2356,Z3510⟩,⟨(R u14 Z761 14),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2592 u122 122),Z3719⟩,⟨Z914,(R u101 Z1889 101),(R u120 Z2794 120),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u101 Z1901 101),Z2806⟩,⟨⟨(R u71 Z321 71),Z4017,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R Z2166 u122 122),(R u94 Z3194 94)⟩,⟨⟨(R u43 Z503 43),Z4109,(R u43 Z503 43),(R u43 Z503 43)⟩,(R (R Z1363 u28 28) u59 59),Z2369,Z3521⟩,⟨(R u14 Z770 14),(R (R Z1657 u92 92) u128 128),Z2613,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z366 71),Z4037,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1194,(R u43 Z2228 43),Z3325⟩,⟨⟨(R Z569 u28 28),Z4147,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u94 Z1476 94),(R (R Z2433 u107 107) u127 127),Z3574⟩,⟨Z811,Z1732,Z2663,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3954,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1021 u92 92),(R u120 Z2049 120),(R u121 Z2944 121)⟩,⟨⟨Z444,Z4058,Z444,Z444⟩,Z1235,(R u124 Z2269 124),Z3388⟩,⟨(R u14 Z605 14),Z1553,(R Z2486 u128 128),Z3619⟩,⟨Z871,Z1788,(R u124 Z2693 124),Z3840⟩⟩,⟨⟨⟨Z188,Z3994,Z188,Z188⟩,Z1089,Z2126,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z476,Z4082,Z476,Z476⟩,(R u121 Z1277 121),(R u14 Z2339 14),Z3456⟩,⟨(R u7 Z716 7),Z1581,Z2560,Z3670⟩,⟨Z903,Z1863,Z2773,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,(R u37 Z1907 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z330 71),Z4021,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R u43 Z2174 43),(R u63 Z3226 63)⟩,⟨⟨Z514,Z4118,Z514,Z514⟩,(R Z1367 u59 59),(R Z2379 u78 78),Z3531⟩,⟨(R u14 Z774 14),(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,Z976,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z387,Z4041,Z387,Z387⟩,(R Z1206 u56 56),Z2236,Z3335⟩,⟨⟨Z576,Z4156,Z576,Z576⟩,(R u94 Z1530 94),Z2439,Z3579⟩,⟨(R u1 Z827 1),Z1750,(R u124 (R u120 Z2678 120) 124),Z3792⟩⟩,⟨⟨⟨Z157,Z3981,Z157,Z157⟩,Z1028,(R u120 Z2057 120),(R u121 Z3040 121)⟩,⟨⟨(R u14 Z451 14),Z4065,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3425⟩,⟨(R u14 Z653 14),(R u63 Z1560 63),(R u57 Z2493 57),Z3644⟩,⟨Z878,Z1818,(R u37 Z2712 37),Z3866⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4001,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u94 Z1111 94),(R Z2142 u58 58),(R u121 Z3136 121)⟩,⟨⟨Z486,Z4090,Z486,Z486⟩,(R (R Z1309 u28 28) u30 30),Z2343,Z3483⟩,⟨(R u71 Z736 71),Z1590,(R Z2566 u58 58),Z3708⟩,⟨Z907,Z1868,(R u120 Z2781 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3920,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,(R u37 Z1913 37),(R u120 Z2897 120)⟩,⟨⟨Z334,Z4025,Z334,Z334⟩,(R u71 Z1172 71),(R (R u43 Z2191 43) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z541 u107 107),Z4122,(R Z541 u107 107),(R Z541 u107 107)⟩,(R Z1390 u92 92),(R u43 Z2383 43),Z3551⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),Z2643,Z3764⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R Z991 u28 28),Z2011,(R u121 Z2936 121)⟩,⟨⟨Z410,Z4048,Z410,Z410⟩,(R u120 Z1221 120),(R u124 Z2261 124),Z3341⟩,⟨(R Z593 u92 92),(R u94 Z1537 94),(R Z2459 u64 64),Z3596⟩,⟨(R u65 Z843 65),Z1755,(R u120 Z2685 120),Z3820⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,(R Z1049 u5 5),(R u57 Z2070 57),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,(R u57 Z1253 57),(R u101 Z2313 101),Z3434⟩,⟨(R u14 Z665 14),Z1565,(R u121 Z2516 121),Z3654⟩,⟨Z882,Z1837,Z2748,Z3875⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4005,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1125,Z2147,(R u121 Z3150 121)⟩,⟨⟨(R Z491 u78 78),Z4094,(R Z491 u78 78),(R Z491 u78 78)⟩,(R (R Z1313 u30 30) u58 58),(R u14 Z2347 14),Z3505⟩,⟨(R u71 Z749 71),Z1606,(R Z2588 u122 122),Z3715⟩,⟨Z911,(R u37 Z1879 37),(R u120 Z2791 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,Z952,(R u101 Z1936 101),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z343 7),Z4032,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1183,Z2223,Z3318⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,(R Z1469 u30 30),(R u63 Z2392 63),Z3568⟩,⟨Z802,Z1726,Z2647,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z996 u28 28),Z2029,(R u121 Z2940 121)⟩,⟨⟨Z436,Z4053,Z436,Z436⟩,(R u120 Z1226 120),(R u124 Z2265 124),Z3382⟩,⟨(R Z597 u92 92),(R u94 (R Z1547 u78 78) 94),Z2479,Z3615⟩,⟨Z864,Z1761,Z2689,Z3833⟩⟩,⟨⟨⟨Z181,Z3989,Z181,Z181⟩,(R Z1073 u69 69),(R u121 Z2096 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u14 Z459 14),Z4074,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u121 Z1270 121),Z2332,Z3443⟩,⟨(R (R u14 Z678 14) u30 30),(R u63 Z1571 63),(R u121 Z2529 121),Z3661⟩,⟨Z892,Z1844,Z2762,Z3879⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),Z2156,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,(R (R Z1338 u92 92) u122 122),Z2358,Z3512⟩,⟨Z764,(R (R Z1630 u30 30) u64 64),(R Z2593 u122 122),Z3721⟩,⟨Z915,(R u101 Z1891 101),(R u120 Z2795 120),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z322 71),Z4018,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1149 7),(R Z2167 u122 122),(R u94 Z3204 94)⟩,⟨⟨(R u43 Z506 43),Z4112,(R u43 Z506 43),(R u43 Z506 43)⟩,(R (R Z1364 u28 28) u59 59),Z2372,Z3524⟩,⟨(R u14 Z771 14),(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1196,(R u43 Z2230 43),Z3327⟩,⟨⟨(R Z570 u28 28),Z4148,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1499,(R (R Z2434 u107 107) u127 127),Z3575⟩,⟨(R u1 Z814 1),Z1734,(R u120 Z2674 120),Z3787⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R Z1022 u92 92),(R u120 Z2051 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u14 Z446 14),Z4059,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u57 Z1239 57),(R Z2271 u107 107),Z3390⟩,⟨(R u14 Z609 14),Z1554,(R Z2487 u128 128),Z3620⟩,⟨Z873,(R Z1813 u107 107),Z2700,Z3841⟩⟩,⟨⟨⟨Z189,Z3997,Z189,Z189⟩,(R Z1097 u30 30),(R Z2138 u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z480,Z4085,Z480,Z480⟩,(R u121 Z1279 121),Z2340,Z3458⟩,⟨(R u7 Z722 7),Z1582,(R Z2562 u58 58),Z3689⟩,⟨Z904,Z1865,(R Z2776 u56 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z331 71),Z4022,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),(R u43 Z2183 43),(R u63 Z3231 63)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,Z1379,(R Z2380 u78 78),Z3534⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59),Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3942,(R u65 Z70 65),(R u65 Z70 65)⟩,Z977,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z389 1),Z4043,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1215 120),Z2238,Z3337⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,(R u94 Z1531 94),Z2444,Z3589⟩,⟨(R u1 Z830 1),Z1752,(R u124 Z2681 124),Z3810⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,Z1032,Z2059,(R u124 Z3086 124)⟩,⟨⟨(R u14 Z452 14),Z4066,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u57 Z1248 57),Z2299,Z3427⟩,⟨(R u14 Z656 14),(R u63 Z1562 63),(R u57 Z2497 57),Z3645⟩,⟨Z879,Z1819,(R u37 Z2714 37),Z3868⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4002,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u94 Z1113 94),(R Z2143 u58 58),(R u121 Z3137 121)⟩,⟨⟨(R Z487 u78 78),Z4091,(R Z487 u78 78),(R Z487 u78 78)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u14 Z2344 14),Z3486⟩,⟨(R u71 Z739 71),Z1591,(R Z2567 u58 58),Z3710⟩,⟨Z908,Z1869,(R u120 Z2783 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,(R u101 Z1932 101),(R u120 Z2904 120)⟩,⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R (R u43 Z2193 43) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z545 u107 107),Z4123,(R Z545 u107 107),(R Z545 u107 107)⟩,(R Z1391 u92 92),(R u63 Z2385 63),Z3563⟩,⟨Z790,Z1712,Z2644,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z992 u28 28),Z2022,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z415 65),Z4050,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1222,Z2262,Z3351⟩,⟨Z594,(R u94 Z1539 94),(R Z2460 u64 64),Z3610⟩,⟨(R u65 Z849 65),Z1758,(R u120 Z2686 120),Z3823⟩⟩,⟨⟨⟨Z162,Z3986,Z162,Z162⟩,Z1056,(R u57 Z2074 57),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z456,Z4070,Z456,Z456⟩,(R u57 Z1254 57),Z2325,Z3436⟩,⟨(R u14 Z667 14),(R u63 Z1566 63),(R u121 Z2519 121),Z3656⟩,⟨Z883,Z1839,Z2753,Z3876⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4006,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1132 7),Z2148,Z3158⟩,⟨⟨(R Z492 u78 78),Z4099,(R Z492 u78 78),(R Z492 u78 78)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u14 Z2348 14),Z3508⟩,⟨Z758,(R (R Z1627 u28 28) u30 30),(R Z2589 u122 122),Z3716⟩,⟨Z912,(R u37 Z1880 37),(R u120 Z2792 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R u101 Z1937 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4034,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,(R u43 Z2224 43),Z3319⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,(R Z1470 u30 30),(R u63 (R u43 Z2394 43) 63),Z3569⟩,⟨Z803,Z1727,Z2650,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1015,(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨⟨Z440,Z4054,Z440,Z440⟩,(R u120 Z1227 120),(R u124 Z2266 124),Z3384⟩,⟨(R Z598 u92 92),(R u94 (R Z1549 u78 78) 94),(R Z2482 u128 128),Z3616⟩,⟨Z866,Z1763,(R u124 (R u120 Z2690 120) 124),Z3835⟩⟩,⟨⟨⟨Z183,Z3990,Z183,Z183⟩,Z1076,(R u121 Z2100 121),(R u57 Z3110 57)⟩,⟨⟨Z460,Z4077,Z460,Z460⟩,(R u121 Z1271 121),(R u14 Z2333 14),Z3446⟩,⟨Z705,(R u63 Z1572 63),(R u121 Z2532 121),Z3663⟩,⟨Z897,Z1855,Z2770,Z3880⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1141 7),Z2158,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u43 Z497 43),Z4105,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1341,Z2361,Z3514⟩,⟨Z765,(R (R Z1631 u28 28) u64 64),Z2594,Z3722⟩,⟨Z916,(R u101 Z1892 101),Z2796,Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717802 ok1717802)
