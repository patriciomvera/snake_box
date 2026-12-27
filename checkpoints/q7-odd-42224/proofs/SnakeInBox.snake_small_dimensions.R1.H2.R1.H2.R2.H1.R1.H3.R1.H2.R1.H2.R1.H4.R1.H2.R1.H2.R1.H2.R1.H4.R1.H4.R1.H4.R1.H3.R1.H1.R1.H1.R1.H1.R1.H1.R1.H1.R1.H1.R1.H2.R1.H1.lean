import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2295635 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (lf 123708011454623) (lf 140200686117023) (lf 15772442795)) (node (lf 5436088337) (lf 32438613270563) (lf 100344827939109294114897932) (lf 16980598971)) (node (lf 47830836387863) (lf 12953460909) (lf 123709622493337) (lf 3326223)) (node (lf 51129505521685) (lf 11585104751532957909018) (lf 53332690001951) (lf 3375433))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 8265006124671490523280) (lf 175926223028256) (lf 15906480301)) (node (lf 10403094675) (lf 26941055131685) (lf 123159329734800) (lf 139105000063164)) (node (lf 819742003801809042) (lf 3691405347) (lf 14832853147) (lf 3277083)) (node (lf 6936696433977169445004) (lf 103916399665325) (lf 1008928926708973726) (lf 3227987))) (node (node (node (lf 10268844169) (lf 1474612) (lf 10268844169) (lf 10268844169)) (lf 3020202019) (lf 565253) (lf 15906513073)) (node (lf 46730922074117) (lf 8707709976289488486564) (lf 46734814781461) (lf 1148555360443678942)) (node (lf 119307280507029) (lf 1387137825643986964) (lf 68725987057693) (lf 3309863)) (node (lf 86441664369572614550798358) (lf 7084401006900703232156) (lf 123710025179297) (lf 3277149))) (node (node (lf 918828892453707908) (lf 3691372583) (lf 876621) (lf 17114783959)) (node (lf 117108525703317) (lf 11745452199) (lf 1540282755446358086) (lf 3416479)) (node (lf 50031738707987) (lf 1396149973036613654) (lf 139103322218701) (lf 3473719)) (node (lf 18143888220177) (lf 34638576148511) (lf 195720318058532) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 140200551866543) (lf 8389501035)) (node (lf 14026940553) (lf 96218878664867) (lf 15906480325) (lf 16846250171)) (node (lf 10256632915856673923090) (lf 12953460909) (lf 123159866671256) (lf 3211543)) (node (lf 10478164980977407000588) (lf 105016045559963) (lf 12913153249393756520478) (lf 3490121))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 2886000675) (lf 106115691421873) (lf 8523735147)) (node (lf 12013756563) (lf 59926403964965) (lf 5704933395) (lf 2089087)) (node (lf 1253401) (lf 12550840499) (lf 1810525) (lf 3440925)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 1843297) (lf 3391829))) (node (node (node (lf 24740957888517) (lf 1523770) (lf 24740957888517) (lf 24740957888517)) (lf 3020201989) (lf 117111747289221) (lf 679987)) (node (lf 46732801187861) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 1148553160883421374)) (node (lf 119307817394313) (lf 103915996881045) (lf 68725718491165) (lf 3211569)) (node (lf 14966595743) (lf 9298010295745849426076) (lf 123709622460577) (lf 3342687))) (node (node (lf 1302673) (lf 100067236438178) (lf 1925339) (lf 8523849851)) (node (lf 99516339626117) (lf 16040452263) (lf 12617996332616565440534) (lf 3514795)) (node (lf 102815008792731) (lf 100617327796375) (lf 121510330736797) (lf 3391803)) (node (lf 53328528777233) (lf 69823216672815) (lf 24025546790) (lf 3457383)))) (node (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 7084410014100092207262) (lf 8389500973)) (node (lf 1204243) (lf 129205167038635) (lf 8707854109071898083468) (lf 1711436586065690716)) (node (lf 100615582834835) (lf 1450129) (lf 6241869851) (lf 3375385)) (node (lf 121506572230805) (lf 9224227824150620029082) (lf 140202833862875) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 1277980) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15235063971) (lf 106115624304800) (lf 17114718383)) (node (lf 29138736029715) (lf 59926672416781) (lf 14430150867) (lf 1720444884832075838)) (node (lf 10330320810210796666888) (lf 12282388643) (lf 68725718605909) (lf 3178785)) (node (lf 4228128799) (lf 139101174472885) (lf 1585320401457348640) (lf 3539285))) (node (node (node (lf 112709673787525) (lf 1753174) (lf 112709673787525) (lf 112709673787525)) (lf 99517413499043) (lf 712775) (lf 2023635)) (node (lf 86321931657363) (lf 4228259887) (lf 121510330671253) (lf 3195139)) (node (lf 972861642219094152) (lf 846776247694688404) (lf 139103322218715) (lf 3391797)) (node (lf 12819095703) (lf 35738356244511) (lf 1013431976446263456) (lf 3490145))) (node (node (lf 1187857) (lf 11879637129) (lf 6241787981) (lf 8523833451)) (node (lf 6641530511650192507012) (lf 35737416622125) (lf 999917878962176150) (lf 3178761)) (node (lf 120407194820755) (lf 855784546461073558) (lf 8265136760400524181660) (lf 3277119)) (node (lf 53330676293657) (lf 106115691405495) (lf 7449976939) (lf 3506539)))) (node (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 8264866511433774596240) (lf 1581121) (lf 15906726061)) (node (lf 1812127763) (lf 1053937981860438178) (lf 1513262256791060496) (lf 208915598770268)) (node (lf 118209782161559) (lf 3959857203) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 103914386137229) (lf 106115557187765) (lf 140202833862815) (lf 3457357))) (node (node (node (lf 1188963496839159812) (lf 123156845821996) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15235113123) (lf 1613893) (lf 16040960209)) (node (lf 15944596496389) (lf 130304812884139) (lf 14430134419) (lf 140204578824415)) (node (lf 1261025489527685128) (lf 1482805) (lf 68725987057749) (lf 3522851)) (node (lf 6375596059) (lf 103915996946589) (lf 123710025212121) (lf 3473751))) (node (node (node (lf 95118293049477) (lf 2080894) (lf 95118293049477) (lf 95118293049477)) (lf 99517413499013) (lf 5436383241) (lf 2056371)) (node (lf 117108525670547) (lf 4228243495) (lf 990909030104334484) (lf 3285391)) (node (lf 17044376608787) (lf 34638307581975) (lf 139103053766813) (lf 3522869)) (node (lf 18144022470681) (lf 69823350956087) (lf 7315431461) (lf 3391845))) (node (node (lf 2214731785) (lf 1351817) (lf 7315497029) (lf 8255135803)) (node (lf 1237015) (lf 106114751783085) (lf 1108007568553951382) (lf 3211535)) (node (lf 981886983952629915) (lf 1107989974220062870) (lf 1826911) (lf 3440961)) (node (lf 106113677910173) (lf 106115691372719) (lf 15906726115) (lf 3309935))))) (node (node (node (node (node (lf 141839281831940) (lf 3506547) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 105015911309487) (lf 16846250155)) (node (lf 5436219409) (lf 58827831877675) (lf 14027432133) (lf 17114816747)) (node (lf 47832447000599) (lf 11879686289) (lf 123159866687700) (lf 3391763)) (node (lf 10477894764999764770828) (lf 11585104751532957843482) (lf 69825498701855) (lf 3408201))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (lf 1335331) (lf 1441187619047604256) (lf 139104127393965)) (node (lf 12013707411) (lf 26941055131661) (lf 1728595) (lf 139104999932092)) (node (lf 963857191877664914) (lf 3691405331) (lf 16846151899) (lf 3326235)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1144037465621479582) (lf 3277139))) (node (node (node (lf 83572548509828) (lf 1490998) (lf 83572548509828) (lf 83572548509828)) (lf 3557072931) (lf 5704884293) (lf 130857723101360)) (node (lf 46732801155093) (lf 8707655931444491223180) (lf 1531274456545771588) (lf 1148555360443678910)) (node (lf 88520954929289) (lf 169328347742228) (lf 68725718556749) (lf 3244331)) (node (lf 10805829787) (lf 9298023808194401697964) (lf 123709890961617) (lf 3211615))) (node (node (lf 253969) (lf 1324087980348203042) (lf 181426532859980) (lf 17114783927)) (node (lf 99516071190661) (lf 12819226795) (lf 1540282755446358038) (lf 3449251)) (node (lf 10404368998033204142098) (lf 11437260579116744491030) (lf 123709890863261) (lf 3506487)) (node (lf 35736342732825) (lf 69823216705591) (lf 7449665575) (lf 3359079)))) (node (node (node (node (lf 10872832132) (lf 3187075) (lf 10872832132) (lf 10872832132)) (lf 123705863938193) (lf 140200551866527) (lf 7315742765)) (node (lf 11879587985) (lf 102816082665643) (lf 13758931085) (lf 16846119099)) (node (lf 10256777031044749778962) (lf 11879686289) (lf 1794139) (lf 3227927)) (node (lf 10478164982626875768844) (lf 102816351084699) (lf 12913288357932669026334) (lf 3162443))) (node (node (node (lf 11074183301) (lf 1245208) (lf 11074183301) (lf 11074183301)) (lf 10699336765825203077155) (lf 106115691421857) (lf 8523735087)) (node (lf 7748434236364146507923) (lf 59926403964941) (lf 6107619411) (lf 69827243663455)) (node (lf 18143619768341) (lf 12148170915) (lf 53332555817045) (lf 3490077)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 53332690051105) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 138550948364346) (lf 42334217805837) (lf 42334217805837)) (lf 3557072901) (lf 14228750533) (lf 203417839091762)) (node (lf 46732801122309) (lf 1433647) (lf 1531274456545656852) (lf 9408965512754617893054)) (node (lf 720660063086346376) (lf 103366241173668) (lf 105180088500219139439820828) (lf 3244337)) (node (lf 10671579287) (lf 1564735) (lf 1013431976714764496) (lf 3375457))) (node (node (lf 1433745) (lf 11879637157) (lf 15705260236) (lf 8389615723)) (node (lf 117108525670533) (lf 16040583343) (lf 122610110882003) (lf 3522821)) (node (lf 120407194837147) (lf 105015642742935) (lf 139103053717661) (lf 3440955)) (node (lf 53330676293661) (lf 69823216672799) (lf 196819963920422) (lf 3506535)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 9371810785588751483038) (lf 7315497005)) (node (lf 1543675923) (lf 102816082649251) (lf 1712209) (lf 208915598884972)) (node (lf 118207768879251) (lf 12953460881) (lf 8255168603) (lf 3408153)) (node (lf 121506572230797) (lf 9224227824150619963546) (lf 123710025195679) (lf 3293515))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 11476983971) (lf 869299194305052832) (lf 140203773485231)) (node (lf 46730922074131) (lf 59926403915789) (lf 14698586323) (lf 1720444884831944766)) (node (lf 10330320810210796666888) (lf 12282388627) (lf 51133398294557) (lf 3244321)) (node (lf 6375612447) (lf 106115557073053) (lf 12986944728738600452128) (lf 3359063))) (node (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 12148121765) (lf 5436399685) (lf 2023603)) (node (lf 99516071190675) (lf 7449485359) (lf 990910679573217476) (lf 3227907)) (node (lf 972865490711134344) (lf 103366241058964) (lf 123709890977949) (lf 3424565)) (node (lf 14966579351) (lf 69823350956091) (lf 1013430876934635680) (lf 3514795))) (node (node (lf 1140957193) (lf 1450151) (lf 7315529805) (lf 8523833435)) (node (lf 7822122132367603810436) (lf 35737416605713) (lf 9076798002144061571222) (lf 3195149)) (node (lf 120409073868947) (lf 1107989974220161190) (lf 9298167940976811344028) (lf 3350935)) (node (lf 53330676293649) (lf 106115691405487) (lf 7315742763) (lf 3539307)))) (node (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624773784) (lf 35738356162593) (lf 139104127639725)) (node (lf 5570224147) (lf 1053944579064430763) (lf 15101206733) (lf 139105067180221)) (node (lf 100615985488019) (lf 3557187619) (lf 14967087323) (lf 3522841)) (node (lf 121506572181645) (lf 106115557187757) (lf 140202699612375) (lf 3490125))) (node (node (node (lf 84122371432581) (lf 1409068) (lf 84122371432581) (lf 84122371432581)) (lf 8338730055520019054755) (lf 5704884293) (lf 1958065)) (node (lf 29139004497941) (lf 103915460010125) (lf 1744981) (lf 140204578824383)) (node (lf 1261025489527668744) (lf 169328347856932) (lf 53332555767837) (lf 3211559)) (node (lf 4228112407) (lf 139100905971885) (lf 123710025212113) (lf 3490135))) (node (node (lf 112711552966797) (lf 810742502000967812) (lf 180325276237892) (lf 1859795)) (node (lf 117110136283283) (lf 7449468967) (lf 990910679573102740) (lf 3293443)) (node (lf 32437673631771) (lf 1396149973036711974) (lf 123709890928845) (lf 3359031)) (node (lf 35736342749213) (lf 69823350956079) (lf 23891640388) (lf 3424613))) (node (node (lf 3288473609) (lf 96768164659336) (lf 5167947789) (lf 17114833147)) (node (lf 30238247673875) (lf 12953460911) (lf 123709622509781) (lf 3244303)) (node (lf 981886983952621714) (lf 9076653868811560468630) (lf 53332690034775) (lf 3506497)) (node (lf 123705863954589) (lf 106115691372703) (lf 15906726059) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 105015911309471) (lf 9224444023324234498218)) (node (lf 10805715085) (lf 58827831894059) (lf 14832771277) (lf 17114816731)) (node (lf 47832446984211) (lf 1450157) (lf 119311374647448) (lf 3178773)) (node (lf 10478164982626875818004) (lf 11585104749883086422042) (lf 69825364451415) (lf 3424585))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (lf 2617548835) (lf 1441187619047604256) (lf 1135037413930401964)) (node (lf 14161191059) (lf 59926672416811) (lf 5839167571) (lf 1139548160517701820)) (node (lf 963870386419859607) (lf 3959840803) (lf 14967070875) (lf 3375389)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 1144037465621446814) (lf 3342675))) (node (node (node (lf 1155085) (lf 117660227125306) (lf 1155085) (lf 1155085)) (lf 29140078338053) (lf 5167947781) (lf 1007699)) (node (lf 29139004465157) (lf 8707709976289488486540) (lf 1531274456545771540) (lf 1148555360443547838)) (node (lf 119307817394327) (lf 103915996995749) (lf 51132995575837) (lf 3309867)) (node (lf 10805829783) (lf 9298023808194401697948) (lf 123709890961569) (lf 3277151))) (node (node (lf 385055) (lf 12282290339) (lf 1794253) (lf 16577650871)) (node (lf 117108257235077) (lf 16040452267) (lf 1540278906820018198) (lf 3457285)) (node (lf 10404369013426501148690) (lf 105015642841255) (lf 139103322218653) (lf 3522871)) (node (lf 53328528777241) (lf 69823216705583) (lf 24025874502) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 140200551833775) (lf 68726792478765)) (node (lf 14027071633) (lf 102815948431523) (lf 15906611405) (lf 2072701)) (node (lf 10256777044239291965458) (lf 12953460881) (lf 6376104027) (lf 3277079)) (node (lf 88521223397517) (lf 7010609527555859234970) (lf 12913288357382577635358) (lf 3195211))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (lf 11476967587) (lf 869299194305052832) (lf 1648386740300103726)) (node (lf 1220629) (lf 26941055082509) (lf 5839151123) (lf 69826438225983)) (node (lf 13745439023113) (lf 12148170899) (lf 68725987057755) (lf 3522845)) (node (lf 1302559) (lf 106115557138605) (lf 1585320401457348688) (lf 3473749))) (node (node (node (lf 9887797121270329483268) (lf 1572928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185315) (lf 13691822212) (lf 2056439)) (node (lf 83417800140907063963435012) (lf 3288719403) (lf 121510599237829) (lf 3162371)) (node (lf 7969714099905612644488) (lf 103366241173652) (lf 105181121531399715726917660) (lf 3309873)) (node (lf 12819095707) (lf 35738356244535) (lf 1013431976714764448) (lf 3408225))) (node (node (lf 1433759) (lf 11208532105) (lf 1679437) (lf 8389615707)) (node (lf 117110136348821) (lf 8781505959783715651750) (lf 122610110881943) (lf 3547567)) (node (lf 102814874558611) (lf 135802505322663) (lf 139103053652125) (lf 3522875)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 196819963920422) (lf 3539303)))) (node (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 123708011454609) (lf 9371810785588483047582) (lf 68726792233005)) (node (lf 1812111379) (lf 129205167022243) (lf 6510223437) (lf 208915598884956)) (node (lf 100615985504407) (lf 1466419) (lf 6376087579) (lf 3424537)) (node (lf 121508719730843) (lf 9224218816401005428890) (lf 140202833862871) (lf 3342667))) (node (node (node (lf 1677795333) (lf 102266124582956) (lf 1677795333) (lf 1677795333)) (lf 12013854883) (lf 106115624206496) (lf 139654017663150)) (node (lf 29139004465171) (lf 97318390292645) (lf 14295916691) (lf 1720444884026638398)) (node (lf 1261025489527685140) (lf 12550824099) (lf 68725718605853) (lf 3359011)) (node (lf 2080595991) (lf 139101174472877) (lf 1585320401457250336) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 1835104) (lf 112710479126669) (lf 112710479126669)) (lf 11611185285) (lf 4765294601) (lf 2056419)) (node (lf 117108257235091) (lf 3154468903) (lf 990910679573217428) (lf 3252619)) (node (lf 972865490711117960) (lf 1499191) (lf 139103053766869) (lf 3473717)) (node (lf 14966841503) (lf 35738356211759) (lf 15772442787) (lf 3539297))) (node (node (lf 3288473613) (lf 1368201) (lf 5436448781) (lf 8523833403)) (node (lf 7822230220957885309074) (lf 1369121227842879504) (lf 1108004270019068054) (lf 3244301)) (node (lf 837756402579759250) (lf 1107989974220161174) (lf 9298167940976811278492) (lf 3375425)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 7449960491) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624773776) (lf 1441187619047604256) (lf 16980484301)) (node (lf 82814444134824463330082835) (lf 1053944579064422562) (lf 14027432081) (lf 139104127525053)) (node (lf 118209782145171) (lf 3557187603) (lf 14832853203) (lf 3195163)) (node (lf 121508719730837) (lf 106115557187741) (lf 140202699612319) (lf 3178833))) (node (node (node (lf 9731907717) (lf 139649520484396) (lf 9731907717) (lf 9731907717)) (lf 1351717) (lf 630853) (lf 1941713)) (node (lf 46731190542357) (lf 130303739076749) (lf 51132995625029) (lf 140204310388927)) (node (lf 88520954929301) (lf 169328347856916) (lf 68725987057741) (lf 3227943)) (node (lf 6375596055) (lf 139100905971869) (lf 123710025212065) (lf 3539287))) (node (node (lf 918820095555379332) (lf 1368103) (lf 180324605132808) (lf 1728691)) (node (lf 86321931657349) (lf 11879702699) (lf 1761367) (lf 3326211)) (node (lf 32437539397651) (lf 1396149973036711958) (lf 139103322218709) (lf 3408183)) (node (lf 35736342749209) (lf 69823350956063) (lf 23891640356) (lf 3457381))) (node (node (lf 5435957257) (lf 1400875) (lf 7315628109) (lf 16980599019)) (node (lf 47830433718291) (lf 1450159) (lf 119311441764505) (lf 3260687)) (node (lf 1286173) (lf 1531963) (lf 69825498701915) (lf 3522881)) (node (lf 106113677910169) (lf 140200686117047) (lf 16040943843) (lf 3359091))))) (node (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 140200551866551) (lf 1941613)) (node (lf 10805715081) (lf 10994736874783114616866) (lf 14832738501) (lf 17114816699)) (node (lf 47832447049751) (lf 106114751766673) (lf 123159866687640) (lf 3195157)) (node (lf 10478164982626875817996) (lf 105016045559979) (lf 69825364418591) (lf 3457353))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (lf 2885984291) (lf 175926222913568) (lf 1957999)) (node (lf 10403111059) (lf 24741897609229) (lf 6107603027) (lf 139104060407996)) (node (lf 963870386419851410) (lf 12282405043) (lf 9224371956933029675162) (lf 3391773)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 1144036915530088606) (lf 3375445))) (node (node (node (lf 24740957921293) (lf 123157785346106) (lf 24740957921293) (lf 24740957921293)) (lf 3557138469) (lf 5704818693) (lf 1007667)) (node (lf 46731190509573) (lf 8707709974640019669132) (lf 1531270608053633044) (lf 1148555359906676926)) (node (lf 88520954912905) (lf 99517816152213) (lf 68725718556701) (lf 3178801)) (node (lf 12819112095) (lf 9298023808194401632412) (lf 123709890896033) (lf 3318163))) (node (node (lf 148437157003280) (lf 12282355879) (lf 1925325) (lf 2056315)) (node (lf 117110136316053) (lf 12819226791) (lf 1540282755446259734) (lf 3482023)) (node (lf 87421711769747) (lf 105015642841239) (lf 139103053717709) (lf 3359035)) (node (lf 35736342732817) (lf 69823216705567) (lf 24025874470) (lf 3424615)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 140200551833759) (lf 8389501005)) (node (lf 7674638256168252833928) (lf 129204227498147) (lf 14832738445) (lf 68727732019293)) (node (lf 87421443301523) (lf 1581233) (lf 6241869907) (lf 3326231)) (node (lf 103914654638235) (lf 9224227824150620029098) (lf 123710025195735) (lf 3244363))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 12013838499) (lf 106115624304816) (lf 17114718443)) (node (lf 15944596496403) (lf 59926672416805) (lf 12470404365078758055954) (lf 1720444884832075870)) (node (lf 18143619768329) (lf 12550856883) (lf 53332555816989) (lf 3522847)) (node (lf 2214846487) (lf 106115557138589) (lf 12986944728738600452128) (lf 3490133))) (node (node (node (lf 95117487743109) (lf 1736788) (lf 95117487743109) (lf 95117487743109)) (lf 12148056227) (lf 14228693124) (lf 2023651)) (node (lf 83418980732527781374738436) (lf 3288719399) (lf 121510599237781) (lf 3187075)) (node (lf 972865490711134356) (lf 99517749035156) (lf 123709890978005) (lf 3375413)) (node (lf 14966579355) (lf 35738356244527) (lf 1013431976714698912) (lf 3440993))) (node (node (lf 11678236816) (lf 1368229) (lf 5436448837) (lf 8389615675)) (node (lf 117110136283269) (lf 1450033) (lf 1108007568621101266) (lf 3383707)) (node (lf 120409073885339) (lf 135801968320663) (lf 9298167940976811344076) (lf 3244351)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 1925227) (lf 3359083)))) (node (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 7084274890716363292816) (lf 9371806279240076607646) (lf 16980484331)) (node (lf 5570207763) (lf 837765199746654370) (lf 6510223377) (lf 1711436586065690716)) (node (lf 118208171548823) (lf 3691421747) (lf 6107586587) (lf 3473689)) (node (lf 121508719763613) (lf 9224227823600260169882) (lf 123710025162911) (lf 3440973))) (node (node (node (lf 1677860873) (lf 117659287601196) (lf 1677860873) (lf 1677860873)) (lf 15235080355) (lf 106115489988768) (lf 1958125)) (node (lf 46732801122323) (lf 103915728511147) (lf 14698602707) (lf 14093884496544365527102)) (node (lf 1261021641035644936) (lf 12550824083) (lf 53332555767885) (lf 3391779)) (node (lf 4228112411) (lf 139101174472861) (lf 1585320401323032608) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 2064508) (lf 112711552868493) (lf 112711552868493)) (lf 12148056197) (lf 5436399625) (lf 2056403)) (node (lf 99516339626131) (lf 7449468971) (lf 972894631594852500) (lf 3260675)) (node (lf 1269787) (lf 34638307680295) (lf 121510733455517) (lf 3506485)) (node (lf 1318945) (lf 35738356211743) (lf 15705333922) (lf 3375461))) (node (node (lf 5435957261) (lf 11879620745) (lf 6241755205) (lf 8255266875)) (node (lf 7822230220957885309060) (lf 11879702701) (lf 1108007568621101206) (lf 3162383)) (node (lf 981871590655615122) (lf 1107986125593821334) (lf 9298167940976408625308) (lf 3408193)) (node (lf 88521357631641) (lf 140200686117051) (lf 13355992209000642732074) (lf 3285391)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8265006124671624741008) (lf 175926223028272) (lf 16980484269)) (node (lf 10134659219) (lf 1417261) (lf 15101206673) (lf 139105000063196)) (node (lf 118209782210711) (lf 3959873587) (lf 16846135515) (lf 3244315)) (node (lf 121508719730829) (lf 139101174472891) (lf 140202699579551) (lf 3211601))) (node (node (node (lf 10268778629) (lf 117659824472116) (lf 10268778629) (lf 10268778629)) (lf 29140078338083) (lf 696389) (lf 1941681)) (node (lf 29138736029701) (lf 6936768500368374268044) (lf 51132995624981) (lf 140203773386943)) (node (lf 84122774184073) (lf 1387137825643986964) (lf 53332555702301) (lf 3260711)) (node (lf 6375858207) (lf 139100905906333) (lf 123710025179345) (lf 3359067))) (node (node (lf 918828891648401540) (lf 3691307043) (lf 180325276237832) (lf 1126035161941164210)) (node (lf 99516339658901) (lf 12819243183) (lf 52232641470487) (lf 3350935)) (node (lf 50031738724379) (lf 1396146124410372118) (lf 123709890928797) (lf 3424567)) (node (lf 53330676293663) (lf 34638576148527) (lf 23891312676) (lf 3506533))) (node (node (lf 3288604689) (lf 32438747504683) (lf 7315496973) (lf 16980599003)) (node (lf 30238650343447) (lf 12953460911) (lf 123709622509721) (lf 3293455)) (node (lf 51129237069845) (lf 11585104751532957909034) (lf 69825498701911) (lf 3547567)) (node (lf 123705863954585) (lf 140200686117039) (lf 16040943787) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2295635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19442694a358ad61352519c5550a4d24be1bb837505ce24ba50bca17144528c6193834e945f0d3c32e84d6945b0ebc1a94a2b8c9a0dca514c647144f1a5c512c7dd0bb9288e29c84c494430f3418f841d111e283250fc6450989287607f80fb110d286e21f85da9433131450bc7af0fa6206434a4a158c921312509c697142326942624a0f8fb6176a506c10306b9282e22885e89413099447d42f9860e0be40374a0783ca16da4a2c6910fbb25143ee471b92661c6238ac8090e291bb6376871a8df31be4033475b919604ea377c75b0dde1dd42104a0588a21792501c0ed0699280626c843908b927fe32b85d30906134a480c1e3017a24024fec76706fd27ee31189de90c30eec43048c98cf621623c7c78f08c522a60f184208f5323243d447fd894a131c45487a7103e1ff24fcc11909e927de06189f583e204d24edc0a713b527ce06489ee93e310fc48f49ef8a7627b621f84ca93d707c421049e9823a0dda4f3c0c3098d279608c83748287050c13d49e38c461a9a4f0c26506e51e463e086d988c61b643c849df80b60b224eec2e104660a724edc1cb02f527663e987189113222438a48bd83fe22f24ebc11906ed27560f888f30d25271e2aa89c693a7030c1a147b3903e1eca4e8c32f07e20e424e7c0a10a4205da4e6c20f061a10d2486c3991219272e03383ef0ee31bf43fb877093930724382c08b00dd033e00180cf0d9a202c38249c7896613624e2c3b10d45270e0eb842093830f6420f48c5918a1d9a40ec81d103e1d3a4dfc2fd00dd1e2e189892a8d9f1b3c3c58462937b203436849bb8cd21a4a4dcc809102908860e681748437086c0348220936f17c42ed49b5839e14942d149b3894a138a4d8c45d00fa116a4d7c0c3067a192426349ad8cea0dfa4d5c6470d6526a6441833a934f19bc1e686951132108a4d2c8150f5720243d549a387c60d724d0c6470d291cae395806f133f05a420283908e570a2c395499d8cca0dd24cdc16d12151e363c6846293330c7c1e68380932f0e841c8472b88060e3a374c6e90e552656193834c8dc31b843d484c69327198c1ba499186320d024c7c409081601ba4c6c5950cc21b124c5c24d04f526261468394930f03842b584b109a924ee1f9893a930b15fc359498383860e441ca8965838e25924c0c2f700dd25fe1d586a292fb101c1ba497b84ce100c1b849798cb613524bbc0d7069925d62b583b70d4516ce28a85110b6525ce35988e1101d25c61ff840100dd25be1f8837492db099c037496b9186131a4b4c28d0581259e461834092cb0b8c037495b84a2256a393c8130e4d258e487834292c3172c2e981c9042d257e331840f06e9257624484870d3d256e1dd834a92b319ec34f48eb86861d46475875092af034c1a74955879a10721cbc687072d23ae37088ea92a719a44a8c6110d25253e44985e8929b151c4a5c66f0d2925263228694928f19341c849458ff6205a4a1c26506620dda4a0c317067d24fe1fe86630d8524f6193834a92770fd403749398fba1fec3d6492d84ce24b41fc89378ca60de249ac26506620dc2499c7d3103124c616f892f838e01ba496c3f906e11cb6376872c92570bec03747d990261f62494c24f0695249e195834a924b1b843e685b69247187c350492189661352371c6e30f9d247e25284c6923b165433084f29237151c34b49198e121c76406871c922f036c4854915865a034c1a648ed91da1ea2489c33f0dcf1d5437387dd0bbd2446180825304f5243e43287768fc71bbc3f185e4921b0ca41a5490b896a02aa3edc8090fb5242637187ab09951cfe3fb873e920f23843e54905839e05da481c3e30d6524061ae88ff826a1d6c40f871091fb019c23186f9101a1e3247dc37306ee074409148f98842223c1ae48f78abe135247ac56b0d4523ce44c842691e316c43bd87d18fa61f42477c5b1102223b640987cc91d71ddc21348e9896213d2473c32d01b60d32472c6b111a7234c40e47e790121f9a3b2c6ed0ec9238e29d81eb0b61238640f881c91bf1f9c404882291bb1a0432f48db8396029c09048d990461d7e404875e91af208c46ac8090f6d234e40f877491a31bb43ac48cf896213ba466c6390b9d232e3a888c990261c4a463c64b0d2a1ff4462c81f101d230e45187569183035425a84d4917f151c34a48bd842201ba45dc6ef094622e63fe864a916f12942a384c4916b0c3c0fe8434916703b41a8470180a60b2236fc0670dbe1c02458c5410b6122be12e827a915b091c19d48ab86fe1a4c152841e9153129432548a786321a5c19e88a590d22052451c6e90f5d228618c833c913f0b24162822d0539226e0f8889a913b2264210489b88421a5444cc777112f204c4084895893e173a449c7d71123207c3f1488f8eea223640f875a911708c42eb488990121de2443c00300ce1b4440686f88deb062c0c2804d02ba1bd436ac0030da71b5436948858bba220e3aa88818ff61f7243fc319067521f618b833a90f70c5c19e477d8dda1df243cc0f906b921de1fe8407078121d640987a890e701a4035841090e3000c23186d3100e1e3a437c55d0d3d21b61d886a090d71de418b833b10d31b8c3a946dd80061b7c36e48678cde1a4a432c8130ea1218e03382f50dee202c3a3486184a60d2a42fc33106e9217610581fb00dd216e297857b0b61) (q (ReplayFast.packedGroup 6 0x2d1618483b308652d0e44088170d252d062bf86ae921302f42a3890912992cfe18483ad086d2cf61d7834c96770e0404c872386fe0e042f981630e461e5259cc4a70a622ca434a4b378f421d8a59ac539166724243484b31865a2cbe195800a965b056c0ec81849657299c218489b815a131a1f0c53911350f7e1f083df0dc924264848814965320543d584c2964f12a42634b25835e06f42d84b23864a1e4a590c6290bc92c2e18f80ff16152c7e31786830d812c761f186b08f230e141bf81b702c5152e3c8854a96370ff44c94b19836a0e0258bc4b70cbd2c5601b813a962707b43724b118c8a19dc33c84770f292c3e0ee8420961b17d41434b0b87c20d72584c663064e0ff41b94b078af21aca582c49b0b9d2c0e1f583e90df12c060f5842095ff0b4c358452b8a5616c257ec47108de132a3e0c77f08ef131423b84c68a9b1b643e0854c95f707741e8842095f307740de813495ef030c45049bd937a04320d9c1b103661aca574c6750b062ba257ac18b0996011421c803095e720943cd85e495e3030c56f4aef876a2b82576c0f3069d2bae253852b09892ba61f386b295cf0f4c4544ae5877a1a8a571c2a513592b8621b843107f60be256fc8a107a62b723a8c75111412b76487842095b71e6c3aa4ad987b60f743724ad788ba177c56ac7d90f052b4e3f085de95a322042ee4acf8cea0f4c4c24acd813e048a417c1f103c620ba565c7b30e212b2633a8984958f10fc2ef4ac58a5614dc3ca4ac3892e125455f42318462197a560c3b5155d2afe2be858311f91bee14086fa957b18742354abb8952131255cc6a70d46185c30e8ab78cfe11aa06bc0e901ae002a38bc7870e2d25de1968976956b17d4559c0030e8a0a1a558c1631232042a557c6a30d4e19f433f862308d52ab62bc86c4955709fc4434a5f911204ea519c65709a9251e24f85d28e030e9c38047c98dbe1f2240fc4b30b222012409c32f051a0934132823b0c9e0ddc1b98115080601bc020830304f52036180842c90170a3454d846a90130c5c3e3833d100f21943ae48058d16149a1cbc32f080e0e5a3d2c3370f49200e18d831d0da9200613a83728fff123424484d88f771a2c3dd83908ff700f404747f78ca6251a3f9c57d0afe1b6439788b88fe30cd41ca47ef8cae135a3f4c155029613f409347d38cba13623e3c31706b91efe18b835a8f7705cc00547a5866a002a3d1c6d50f1b183c3c7472b874e1caa3b9c67f14651c8e3b987228e1f1dcc38744638f8e118a033c7c700cd000e3e380028daf1fdc36b44af900e12ba39ec8070e791c2e403870a8eff20343c646d1901a1b42383c80d0e0d1bce40686f28dd7202c375422b8efe08aa0e0c77f0381007e3bf801e8f2f20243cb478590121e123c9c8130f251bde40986f6813b204c04e476990261da237fc7d30dfd1e863e987ba8f131f4c3c447038ff61c0a36dc7fb0db51e6e3fd87e88f0f1fec3c34739903e1ce228cc81f0a311bee40f86fa8c97200c3254799900a192a3cbc8010c951e4e3ff864a8bef1fc42fb47398fde17da39bc7f30bed14663df8518895f1e8425747358f4a12ba397c7a3095d12063cb84808e071e6424046ff8f361202231c79308c508ae39c822a8df71cd411546f78e6e08aa0e0c72f03810276381809c80cf1bfc03346eb8dee019a372c6fb00cd007e375801e8db71b9400f40038db6000a36bc6d700051cae197872a93ff156c4ff4a33896628ca4bdc32f12f5268e18f89a292b70cac4ad49cf85ca297a0c8c191139d2aa61fe8434954f287c34a4aa5894a040c27143938726019a4dec003137a1c222cbc5470b2d1b463688002954700f413d4aa187021db63bf876c8ecf207c3b34931811624c254fc11d06e922e640f88b893030c2c4c04a9d851a0e3a54dc689071d1b4e0b180030da61c7a54cc03f02a52a5e02086c902aa123c0128060952b199408f8374952719643624a918a3e146c3624a8f942a0cf2546c48d091e0b12545c65906e92a263188642950f04642784a83865e0e9c5414a85865e2a0e3448291071d2a0631786c293fb12142468642846b08dc11a865e937301040a54771903e09f44fe47318b0e161447e46fd8dfa019a229c5ad08a6138237ec6f710161cc22cbc0c9137113de08b859709e313c432884f687db0fb43b8806687271fdc37e438d872619641c64a7f8afe295a53ec51f0a420e4253dc6210c8529e60eb843294ef03245274a758c5e29ce30c864294e319a434a47598efe1d6443d44c18982177a279c11309e529be141837e94db12942624a6b86ea0dcc08a896c94d3099c1b947538cd21d4a533c3fb07f201ba499c40d081e01ba364c041011d1b1e364864d0d8d1ebe3d789330d31299632284c294c712942724577804609ea2b9c57708ca15ca4dcc33d0ea71d4c4dc869494c303e42bc84f294bf17fc14c4a5d849a0a3415f4a5b895615ec2704a59902a1a4252bc6690d651b3640586cd00051ede08181368dc716c437187b694ab1934529c61d0d3d249627a84f7096e168a408c92510212946180842e828f021c01081470085293e19e8a4d91861312525c66f1493150434a47958f2a118a523c8cb0261291619483a106a1290e0618a418e3204ea51dc1330e3328ec38c4a3f862e28f6061833c94771f4c3ab833c94730c641e68a0c946f) (ReplayFast.packedGroup 6 0x116a5c4cb891431072e05381ca98f708a41314c7987b618ac3584b2b83d614ec5954929865624a2638c0e918e131de1d1834c8f5f02f42a387af098931d605e8547143131ce3408329074a0e42638c25706a531be29486a298db2054627c7db0bc1310e4e78396986b313c4104bc19146205461a4b898c92310c1a049b38afe2f045c489b298d71b7c304860f0f2931a6171829898cf0fc42174c65894a02f42a38c638c22284a628c6690afe3142630c3fd06e610d41338c0e98bf0ffc62ec6310d85316e29c8bb496072c0c37c85830d652cae59585b098b321d45364c578a76236262ac3b906a5314e38d813298a315040f288ee989f225c4a94c4d83e6106c1bf8227059a221a625c3930e4223f40b18677070131261d283b110920f4c4264c478cc6199442c857f10a1072e0e58122988b02fc01a813a850b1e3c14286e48a33164434286c489d323843d986690b0a14642748a57036e0422621c75710d2228c40a8aa6988315fc61fc1eb149319a42a088ee93d319a45244997866627a249bc329132d0dc649b83708fcf11442bf87e6987b12c427d855d16b51c160e187049877187430b846a98731a2c2354c3785c60b9c11d4b178d0a198458b4c35943e1a42619c3b9116530c633586090d2530be297857d0b610de618682fb14ce01bc08a8378985b04643328c2b89fa23a2614ca2512a52f8e29a8be2978f0d0c19d80b5018a191c18d89a10daa1a4c29a8549178d309e12386110676191c3494c25822a054a611c155038a0542610c4d509a602b421c8c1f8dce0d0a60ec2d10b6e16c404181bf0dc9306e2ca866109dd306616982cf0bcd305e21f84c68e931b443a44c1584861b52609c24705e930462b6861d0d49303e1048c0e93bf0c144ef4c0f83f201ba56ec205086d20462ca86c0825f204434c412d825a04bc56e833c98171d7444688970eea10843a3c3d507ae1b7c3758747181614b429e879505ea3036335860d0d25302e37587470d2a1a64335866d11fa185417a4c0983e2109a603c1d70869301629c8a4c906b184441a4949912e21d429c89491445300e18b866902062834404875d0ebe02ec44b882313761a5452b86b10a1a11f42f8854a980301ac0214bff94ae2ff646989ea97f7090c19d4bf98f86162a5fbc7b309cd04860e9812097a30cf45e8869497eb040c2288bf109ca19241af8bf396ba17a25f8c7b90f3617a25f7c1f117db14e42d849078c92139246cc6b3120e16c21b0c6b111b20d825f5c0ed11ed2fa605980c10da12f9e07084da95ab176c56a845a97ab19b452d8bd50d292f962968be38cda1a525f0c6950d2611f45efc52d0f1d2f76334875d0ebe225c41186950b56295a5edc3cb14f12f6620f842716ee0f540f988fc97af074c0934bd5912e1ed22bdc5810af623f25e9c79b0f592d1e2bc8b46948f291c1a1475b8eb60d0a5e8c0ad0a5213525e7c34306762f3605f88029797157c2e64bc98df21b94368880301620cf2549c1c503922a4a5d6c20903f2299c5d64a4d8186293440d881511a21eac5474a4d8186268434a8a3d0c8a29325e3c6090f1d2cf61938b3c978b0f6c1ee88fc978710e426c4a17894a14e450b4bc1894a030c51148ef91de1a525dfc25500b22ef616482bf0bf60a72458c1e511612eee3bb88970d312cae59587cc8bd7237c2f54bb9812604225dbc70b02112ed63ee8698976726ec1ec889c945f039c5174bb18872176a5d7c3ad12792a4e549837496f72dec27345d98f3222e446887a7101e0d0426485d90d2d2eb617c842e91ff23fc3e34bab89ea13bc0e9809f02412e4e5c989ea972f1d8c3af87a110462e5a492c4f109ea249432e81d5152923b647684c2974719c45d14ba9894a13825d3c44110052e9625884d2974719cc47e4ba181ca135c0118150973f155426a4b9d8206283432484e29733040c1ec8b9897371f8c3eb4b9993d61dd43d988e1172f138c3228984972b02ec38cc7190269223e44787c69727243c19e4b2b90ea13123f3c5e50fd61f9c3d0882309c219145a040f7918627b207ac0f5000a03da495cb931656299c0fc892b085d2e4e1048b91861a10da5c7c67d0d412e3629d8b8b894a13142708b8990ea1ed25c3c0c310112e162ed89399272130a5c1c24706851ea60f184c50f5204d25c0c8b90e9d2b2e2718acb02692dfe1958a0896fb079409a4b7b8f421faa5a3cb470d812de607c857909e12dde1eb8b7583be108252fc8c30679290e0f88a42942302f42a38a1112990ba6210890f15ed0b8617382e90d85004605f88eb084e004452f423385c208ca009c0bf002604ec389886510ea0cfc00e89e696cf092c19f40138022004c5b34a9d866a2a725b9c33702da0e4259bca0d166e2a925b7c0c916dd08ce1198298937f0c444df4b71806a221a5b7c3d910112db618b83d906b92dae129832907420d2a4d7c86510ea26ba5b4c32706e525be197896e96cf25ac19f4b65830a062c0db804d0de61be25b1c1c502412d86280865d16bf157c07084d496bb1e6c3b04b5b89a62d6626a8b57805a11325aac55b0936174a3f7c7ef090e28ca5a9c4ab095a21c25a8c29504752d3e198833300152d3608080fd110d0c8619083230da129ee32484e086170c2c24e8a7a96971a24203866315011b8e3718aa491e723cc34c4b498c661b0a5a3c6270bc9))) (q (ReplayFast.packedGroup 6 0x34a44184db1829e055408b804100dd36be101806e8ff30ea4350400380061fe26d6c203029636ae06e80d1001536a621c8c6d0d25367e1bb83711b3e2d3a4c5ccc50606262c0054be78ad62f9a6d3c06f12662a526d2c93314d5368e31385790d8d368601d8154989b077c6264d9f807e2a640a88931005609ea6cec5290a8213546cdc0e1106136665a78a9f0015365e28c846a9b2b19ec3604cc981b233226c9c3cb0d95364629687a29107220c2f04d8f834a06a40e28085043d36361d583909b17159c2aa8d898c5e11aa6c3c00b1aeb15a46ba4d858d46347c2aa846a92fb0cbc4be4d838aa211aa6c0c3ab109135fe343832f0cbd35f649986c50d86167c5d6c63100dd2b865d68ae09af7232447a4ad18eaa181c5684d7984ba0f2c1b84121824213ba301c603047535de442833a9aeb03ac22484da9ae710e426d4d7184861e8a6b7c60f0a9535b64618c169ad70eac3f8402d89a600b426a4d698aaa159c2354b5789a613544ae8b569acf22042ed47538ea60cea55bc67d156d35962a984b71009358e33e8cd69ac3213c418856b10ad11c62d884710b69357e385810c9abb215c41d86810c3e1a926adc3d308412e5e2bf8b969ab30e7c3504d4b877a352a4f2c665065e27926abc0bb10f5355625280c90989354e05880bf0db9354644b8a709a9f040c5c34d4d88a213825efc6d517bd0fce1f9839099870dcc66183709a37346c1a14d4b81be26526a4c6810d49351e25a800a934b130c4d286909a8b03e42734d438cae13e26a0c11106ed34fe33289e49a7b08b41a84d3b874a0d3269cc4d9005e1132683c2551a0d34de12983529a3b0c7c68e4d3589fa233a59ec0ed1679253e228894f143525164a28a1a9a670bcc47e4d31862e0f641ad4d2f8efe0bc417986f89a5b078c5104d2b874a0d2a694c56d1a4f156423549a9848e26a2692cc99197601ba61cc41f1132254a530c1bb0269243e487887a9197208435842c7919604d215ec3a7057a29741d3828d057a0b1c19a8d2502d20e341ca8931187212340d34989911a23845b68a610d651b3636686f09017030c41542c7874e0a3415e824d058d0af60038989074e016c15e880a9a4b260452e4d23858a0afc3038d21847a17723f8c68111e91cae18b8a0c857b0a340038989074e0cd402d805308d624ec4c785d50fe21a240e6872b082a30dc17582bd0c0923ae05d81e311d5347e350848d0d4534761f1835a9343219444b89a10679346e062880293130e9c0b7868b0f4a262268cc0c30989345e0598aba9a2b159446486a298bf196462f4d1385c60afa688c2451005343e18c8c909a1b0bac3214d0b861e10ca684c6170d4d341e02c82c89a0b019c3fc4a818d062a02681c611048e340a3f8c6890fe1340e3378991114a1a5a680c68b02de0e4254dc5fb153533fe30b86a089e712e42794cfd84961e8a67dc3930e1a043267cc60f0a7a1a625e6c865112e0d0c19d8bcd193d2396472842099ef32641b9823b05c6104a37ec6fd03e933d61e583cd0d8a33ce3438848900b05bc4024cf1919233be2aa869e8f5302f43d44cdd806e3372549c66315252d462ea8b5088a714e43348695101e1ecc252857f102a1eac26188190fa2114a274c4ab09d131863318c60999f19946674bad87662eb25dfc007177d2dfe0048b7e90170cd44054a93881e2a4a4efc62113bd2ce63368b388df70c9437d41738d1605ca662c303198933063298cc09903198c64048118cc220424fcc66513f12d4619a8b50903f153c40f498380d2260a5afc50116bd265e3328996994f19946534c398d1230e2676c64d0c9e33ae17182eb0c0933a620f8427079e07cc37247a98a8e1ea25e9c4a508a210fc2f48bd3098d339e22884a5087e177c3eb87df0f661e2445184e508ba131c07c8033015a0542672c8b90fad338e0718257069d33863eb85de99bf02c44434cdd892e07bc22f87178e2e04e266dc291072933661e6880899af186c3504b7d82062df266ac5410d311bbe37787be99a7229434c412780d20104093815299a3153c2ad846a98e3110412585de96bf19445af4c6992ee24a4638800a8f77213c258885087e70fcc1ca822d053105ce0b983370012001423487bb18d20e52667c03d194e002a666c82919971db44d64aa3861a2a8a664c0eb0015305e0618c16998f0fc41978372998b09545514cc38cca072a660c65d06d213e265fc8d10fa932f65338a9500dd32ee197826708060dca65cc3b70ada1a9a65bc65d09dd32d61db892a94a30ed45284cb385920b0c1cd829c996302f44f74caf85e2312a504c00914111ce61418738995b1ecc2704cab839a104a583cb0709f132a621f8611141d329e25c811d09f1329624b81f30b6d328e24b85b499430e9c0b681a8993f30c45f04c9d887a11044384c9b8afe261432284e099330ddc0e88372992f10fc2288ad48d5f19a435746f7863e097c14082410bd21bdc3f24c9589ca192e3d0864a97e71e843ef436397e60d8a649c45102062dec2f24a0f8d2e283c40a4c91848e0d025a1c66f1685323e2a98526991b12d4645865d069d322e1278c8984ae002a097c54103d604ba643c4490061321626b84d5087214a45dacbb50bb5320e26b84d5090e1132640c267081a0dca62dcc5b143528261988a0893c30cc44f04c7f896a027c26c4c7d88a2) (q (ReplayFast.packedGroup 6 0x1994428884f188e1144412843f094a1bc41d587a7098614a46f74a3581c228d2670c0e50015267e297835502522494420899f1b9a376c428499f8a5e2494420899f0a5e2f9c21c8ba310a220ec228857f048e1bc4670499f90822144427882519ce0cbc65d8681075608f4123899f137e20ec037861f0e01376e6ed8849021220c26edc83102b2000607c80009b9b21442bf8a7a904b213c41288489af30c646f84d458c8e35da651c25d16f51bc63d98d450de12fc62598b5a96f7282c2288b7a976f10843ba877711c221944d5833a924b04644924ba381c20efc2b58a330d451f9e19380df0fce2cec4284b8d8c4e1ad242dc47110b623f25a0c223050d2cee332811902a2053c043892e94f7376c418452b8afa14aa500c7970ed526d632e89f88a5f14bc42c499b895a024c272497b849a260413d4919860601ba46ac0c9171920965678451104e1e846a447f184ce09ea297c52f10a907de6fb81f68e771b4439d82628de3238437845ad8032033a297c84d0a5e0c9c6f185ad0a5d1f9e6a5874d88a6215a2d6c3270e9a2144281857f08a2039c1a6834f1916242c0ab87e70c5218ac3f888310b5a215c1d28c4910922b2433a8829104e1db43d08a7b070116b62a085ac8fe3039c193834f04a620ec6a58857186a17b23a6c3270cca250c6ef89b51bc114be297884c8de31ecc44884e10c8a1acc6bc85e88d5f00fc06e8dcc83ef07dc037452f9676210442784fd10a211442bf852f01f2139c3da87b311aa225c3e58823159e21240ac88310fe2215c33489bb14e2295c3578c7908fa14b41ee8ca282b311442bf84e711aa208c0ac452f909e13f4428857f08a214bc42b8669187e20c42f688291042209c3b688970f4226ec53884e714b6138423e86490d9e21241e98b188d9f03846fb897b133637d4202806e8bdb03842bf8acf14ae37e4424452f909e13f4428845106aa04a448c883102120004424410983d615fc228867507a62b3c18c88d91052209c412853f0a5e1df43b687a10fa21e6c211838109ce07a40ad8099021100060f5857f08a20d54094832f0d9e20a441388250efa23443c487a10fa21e6c2738a5b09c207a42d884710c9212b4294800108460f745db400188a20d54094810900ca1f9c314800082130424384870d0efe0e4c31482cf0bd91b3e197857f08a20d5409481590d9e0f2c1ee83db06e20974378870d072607a43e58741912217a2378c451021212b45f884e08d9f07ac2bf845106aa1acc4d586b5193619c4339862b0f7a1ee43d9877d11a21e1c3cd87cb084607a42d884710a52000623186cf0e9a1d0437882f50bd2000413180ad047e0d02000c3550bd2097413183770002194401c8a0082b307ac2bf845109ce1ef43d987cb185e07a42d8847102b20f745a0415991a21df435989ab0d6a108c338862b08c623f43c7874d0382056417a817f068208fc12286d496830f6c47e8ba30c522d0248cc57f06aa04a40be8d6b109219d41e98acf063220a4413876d0f420e042738a5b013206d40b189190211328e31488fd03e6328a6fcc3cb133637d66fb893512da07dc6fa4df78082080c0a54dcd829636be0fb8dae936b0ccc4da496d92da0dc259dc4bb0a0604643328b3b1bee197419784f90af22104418884907a637326fbc4bb167637dc0568503023219941ba837707960974420883103d614ec6e6857909f2128c26287a70f621eac44888e10e5a1f3c0c585b7194a37e2583c4a30c8a2c1a6fbcb3b0976140c08c86651bfa19741998331065e13e42bc8df70a7620c26fecb3b0976140c08c866506ea0ddc4da83cb04ba0994420800b106200fc0f5853b0192052c49780711b9a15e427c84a3098a1e9c3d887ab1122238439687cf031616dc6fcc4751bf237ee3588c79157f18a455f4df98d56179a6e6c53b03d623643228dcc967712ec28181191676034406e8b4f0cca0ddc132800a967712ec28181190cca2cec18a865d06660cc419784f90af2002c424803f0cea0f4c0a58dad0d66075c0fb8829104201bc3be876d0fb2099c211837f05de09ec11e825510760a9615285dc9bef002c424803f0cea0f4c0a581d711b12cee08c866506ee2cec4da82651beb052c6f9c03f001524e621f89390bbd232e3148793119537662a38dd89be32e0443f45ad8cd215fc53888ef17aa20640ef81f30fa223f424a85ac8ff31a043fc48d390922b3c4698d5a951f219443a8a8e8fe30eac3f88502976f2edc56c4def8c9a1a8a6f6c5590349355629d8d549af70efc6bd41e983d2328a6f5c1db03ce1b925bac3dd16e935262bf8ba88c47188c6a44de9863a042268dcd1b0675379e2d184f8989b313420f4de583be16c26f1c11102823786645834e9bbf034c071800a9677051459d4ddd9602234c5674a85950a35a46ae4ddb9082213c2528dcc93370cbc088899a9bb3032433485970c9228626ebc1ab006215b42254b3b840624ba4dac4b9023a02ac4da8ca696332c6459d4dd5869e095c6414dc392520d346e1834a9ba7036c077800a9ba305b40554dcf88ba26c401c4dcd81922caa6e5c05503553726341868508d5371e249845a9b8b04544af4dc38056002a6e0c03f190536fe51286928adf121c2b74dbd841e07f40374dbb89ae36e60118c8292df04644b74db79076188430c846a9b6b1a142cd86c09b67) (ReplayFast.packedGroup 6 0x7a60f58b010dde1dd43bd88e10fa2261435a81e90ce20b6c42d41a1959e16ac414824b0efa23443b6856e8197213c4268df501960f640948706819721040658df502520f640d083bf03ef0cfc41841a187b2068429d883b10620eac4248675084a23844c2881c83430c5c1ec8b6f034237440838887107506861ec833f107620c412383ab10fa212440e874e8197032c42040cd86b603341ae40cb9bea0f640ac8317067e20c40fb8851094a37440828107110e20ec06588d90e9e1dd43d388ed0a520684311884891db10fc26148d98afe37d41ec88d8910f15fc1ec888711b322343d988e11a62352445dc5e30d69207633a831707b222343b388e116da0e0457486b30132145455844258e9e1dd443d8b77016e221a0fbcdf507b20cfc418831703ee05640948d3b10761094294881d0e9e1dd459281a11092228425f80b70c4719d4500856e83430af40d0800b007e095406e80590062188c225481d9bde207433386a28197032c223896b1649207618b88bb1311109626e83171bf220743ba87a70f9623b42c1842516da367469845838b0637922b7c6751ab6313443f44258ebe208c3ae876911da0c5c6fc883b07b20cfc418843f13da329426180ad0c8a1acc358857909e2044c21281d70ade002c11182bd0da21b544248b0306fe0b34674456f807e09542b74425884a16dc1698d46903b0c5c6fc84dd07b222345b68d31103a1f3443a88ed1b3a160c0ef843f11b13676094810b0e12097c368481d911a34c45b688e1062e37e40948d9d103937e60658447164a230c2654d9d862e2dba40ec4dd04be207269dc4dd07b237f25b7c0b71b392c9e0f98425010616da592c0cb16cd07de42781f710992996598834e946b24a46ef8353069a0cb464541f79bea0f640fb812910821c1e51a88310a762c043ba87770ef6223447088750fa2238c6528583087e130c324864506b61c1c1ae4a35877a037c4bb8c8b06a5033606684c50c8a1c1e55d86b10e1a0b6c1c940cd8126042c384870d0e0e0e4c06682db003628d20fbc1f7109d20960eb882483ef07dc42649fb816e2c9a40ec6dd0dae1b44386810b00ca018c5928b030ce22b120fbc1f70a0516ae43f881d159d07de6fa84dd03ee090c12589fb087e0f640948a6510f61d3c3ab886911c2228c3bc89ed098e10842d586450d6529961ec8317016e1b7436b870d0216160c5bb81df11b21de425f8ac50ce21e5a4fdc24b048610fc1ec87c70eba22343af88750eea208c4048b77083e108405b81f30daa1b9416986b514ca1ac219fc1eb1a7507de26e8df507b237fc0ac81f7067e3804698433f887e04a443e875710d2228c3bc8b77083e108416781f31bf107de1ec831716de1f1c418875d077e219419f887f015a212415e81a1001600fc12a80590ade00c40a281f708960bdc4fd4e018eba219443e4dff909e37d441d884d1bfe140a443c74f0eea21ec43e841f019608fc17982f1110d37fe26e83d9025237f6123843f10fa1d3c3ab8869111a228c3bc8b6d1a622ddc20f82f3059e37e61c9870d02162aec05b84c694cb16ac5324825875620926fac159108537c608984f09bdb200c11f833a96f32de435945ad844a04142d64de38916017a693c38f1a4e0e524c4c3d91311378644688e106ba2de452b4ddb83d6150444e4dd7874a21226e8cb970f8d2aee25284a9021523b605b8aba91b323642d8864511d9349e0e68176882b045c27841a18d020eac068833702da2dcc1ca8291051610540d081a500b6349a66dc33702da336c2354c7781be0ca463b4d9d8952293a6a3c08310c525a612889689a77213c4208cb78192243e487842099470bcc2124c3f8ca632da2f6c0d10bd929ee064887a913b22745384a3594ca1ac24cfc6810d4500a6014844c8bdb0cdc2f64925865234ea2f6c1130bd9209e19b85ec882b071c20a482582de37b22b7c0591bad148602c81ab034200c4290856e8bdb12e46e8452f990600bc26b41598002216209fc3270d9e17b43f34001909a0004193852f02b204fc367c03f01ce0d3c1278d47190504fe0ac804100020c9c297813f0ca21b3c06981110156053c1a681c3031e0872367c66510aa1b3c428413f82b2010400083270a5e04fc0698111125e053a09fc159000200fc193800b128604fc6f0415980020c9c29785ed02b21f9e073834f19c6093c00546cf8afe0c9c645884f0fce20c41a784a5015a2caa0acc52f0002056442a88250afe114436786f1015a1e9c4f8884e904b1994428415990aa14bc4928159000117b6069811102a10566428857f02b21b3c069882501f204545bd89bf0bd920964a1800a8d9f308c0a889bf01f204445bd85ed84ba322c13d415981c6095c6118151137e03e4651827a8003215442680010a5e215c0ac88510afe17b461f88308bdb215c2f680f908a6213c2bf88250ca23674538880f0f661b3a412c8570bda03e4229884f01c215fc4128155007e01045a78a6b08a20f2c27388d714fd209642b85ed022a03e42bf820300de32ec4248acf104e1e84367c45109cd17b6229884f021217b43678651104221246ce8897129505663328924821303840a8814f1bee00fc5a7892e800321344cf8665104a21044288831188e29ec1aa8129021205640008848904b267c328852f146a20926e6c3ab0d461a8454d8d28904b)))) (q (q (ReplayFast.packedGroup 6 0x1a04116838e91eb29ac020821102a922ee28b84a902c920ce17888ba8fbf020c42a47d583da1be2053c775111a1d9c58c89a281071aa420c84bb0ce62104041898911ea215c4d580a7047a0d4c041898911ea215c3ef8833077a21243ea88308fbf1f7c52cc8311252035a4fac31f10911f7e47a89890fbd26ae1de87df106120ce1d283a30fbe20ca4c4c083014e0f4c11e884910ae261e1948d2a8107106435484bb0ce6020c420495781ae20c2041c0a7010623d2295c83b0a5620c2041c23d0cd2020a47ac4190d5223d2041c3e103e214e433483d307b20f6c1ee88490652255c1a78bef0b6e02b42bf894914321ddc38984a9181227d40418cfa814f1aa420c84bb014d255e29c8d510f990d8616782d306c1188e46b89aa8a570af406b40a7803619cc053884112ae0f2c1ec83d307ba0f6c41581f110ae19a429c8a7111de210c31188491032311c1938a950fa232ec03780710a5525ae393871292af20ac4ab88568a5714e4334852b0b6e25ac47e8609087e2616636869092d7183c4b58a5892af19a41f0489b951a123c4fe82e5113d029e05388548fab14ec05e83d30fa9029e4ab80a7113623d2476cc99137e09ea46cc327069e095c1278c8b1b32047425c899701560b9c655489b877a20c462487df8a761f7a053c0a707a60f641e58957108621246398327124a02846e14861864e2182053c0a7106214ec47a87df817a1f560f88b010eee1de43bd88750e2a1f4446c44bf90c220ea0b9caaf1ac634a2053c8f517fa255c3ea852911da23d400d852903e210fc28481730d6626142bc885109e2029c3bc89ea814f03e42948715026a02b425f8d8f0f2e029c18a8dc282e7199c32286750d4a21243038c3b065217840b987df1916228c44d835091db094c35189df156d1f5647a8bfd11ea1f5447a81f10b6216dc652849513d61ddc43a8dfb0c8a23b24bfcaff10c525ae2378473189d1f563ea877d13d5255e339884091eb006c41546738ce6213246cc4cb0b6e116409d48cb98a627a245dcc0d1a65227640184af1171216e121824b0f46200c0588b929053151c44e4825895222e23f3cd1f0e991d9651e8d1113a51d6630d829105811d3653e85708887110c2654673909e19cc00d88551056301442b46e7894a22e2339c01b1056215442786730a5214ec42a81f115e2212441886cf8d0225fa339c01b1056215442780c303e22a3c3bb87130f9a2dd44f5842713ea16c41ec8c1d0afe1c2c08685ed863a2dba2d6c5f10f1d16ae339857d0d6515be5bb856e8b07037c62a456f9a5e2f62290c8ad0c22334a26fcb77020e16045fb8774890f02dc52f89fa884b1b9c43e401b8036216219fc611176507de33483d9111a23840ac87c709be295a0d0c669062e0f6446581590e9e203c43e887b137629c400c80b70a621e8c11287990eca34c20acc3171171053619689568037006c42a40cd89662e7a00dc01b1099032e36e87348037006c0ac80cd019605340d0884283d3323426a41a190ae0f646ed8851146a20c453f8c77077220a4410884910761df43b68897063e107c57189ba829b039c27e84b109ae13540f48487029a065c2ba851b067d05361a988e712523222065c0cd003605640a680cb10810536420801b09620564066814d10860f6418b88571bc219a418b874f101e2f420a6c84109fa032e25d812910860f6418b885710a2376c06540cd8342006c0738925019a07dc0ac884307b2053441888511bba21220fbc0e7096213542aa81e903ee0cfe6f88c3f0fcd07de0e485a283d3039c0aa814f007e1b3c0898b2e819b033400d815909fa210c42881e910820f646ee8dd7146907a6418801b034205361de814c83430334420414d8ad6038447a86a70cae19fc33e87ff08d503765ac8ba4819b03346fa831707b2006c06e88510afe374407c814d03d62c0437787750f66238445d8c9a829b1a3425d88311ac203845f38ba314661a8c1d588490cea2b3c414877d0eda10841c081d702ae05340d1803f0082378a06ec3d9025213742588987106207ac37783d916021dd44468b6d0ef61f443bb886510fa21ec1128019015a02d436884d50e1214a42c1810a819b04a400d84bb1bea13f41ec885101ba20c46e88105019a0eac1df884910762b3c2d58245047e20a4067875881bb0f646e881070afe07a2066cdf507b2006c25d84fd10a23744082857f062e1a344188d6101c203340d08848819b1a343408d5d0d4a091c61d8825176d006e00d884e819729fc41488d10eca21ec19d835b0b5a2db200dc0dd0196056442680cd10ae210c1ec8ddb08a6006a066c1290e9a0ce442183d9084a07dc19f83a70add006e094853914e220643e88583102a1eac1ec8669101e2384358881b0efa22344e08b2705a6033437c86490642288c00d84c2867f07ac65b40dd81960564426884310b6188c42183d90252137442b88310a7217b438383170ade29c43a9833f103608f401f80dd0a421df44e145ed884a17b2443c1131915216e1ec81eb196e207651a88408e0f210412983530ce3037c41845ed9062210406f8353108213741ec812910ae20ec64585390bda18444a98c3910922ecc407881505e60c7c0ef8bdd11c21eac06646238e9a21422b7c8570cd214e434a8849103a203a212c31710ae14e43a9824710750cfe2f682bd0015) (q (ReplayFast.packedGroup 6 0x1c2427441f5805e002a0d7c7770eba20844e084210f7e01fc16781ae83431ab42f240659b061a9a01cc1a110ae00e442186a900022104415884f0b8e106400d843f0a66109442884f7137e000442082471076090c12586a9083220ac00d884f07b216a42f5874f0eea21ec05b841f0842032436a807f0e661d2c609806503e917ae30f83d90002210435484191056006c44688e116da03e427885790d661ad433a86271092190c1d485bb0d4d171e20c801b109e13fc4288533887e10944618247019220ec418861f189d00e601c882b0002213c42086a90832006c21f8a9910a2339c22885330496090c3c087a71b9e27ec36640399056000442788410d52106400d84ff10a210fc22885330f021e9c3eb845d136227ec63885df0072090c366453388a21aac39f41a1909e14cc421800110821aa420c882b00360684252885109fe12a4253831707b219a46f0843f151a1d3c2128609164a35c2299c84f0a6620ac334800110821aa420c801b087e2a3454c860910a2339c1258243090e2ce43d14533905619a40008841109e1aa420c801b0b5213fc428843f151a1cfc2288b390c1e18243c0845b13621dfc3cf447d8bd61ac2131c2630f1d07a633481e914e214a44dd860f18620c645f1878f0e7a11f43eb8c710a66090c3d18b5302ba2a843cc45338fae1d3c4c885df015a35ca23ec767112223841bf8a0b18f231ea0f4c319101e20543b3889111c222e43ed837f141631e42568c7104521cea0d9c0e51b4104fe066855d187628cc4374001867206cc35484191056213c073801b0a02000442b855d03d1000641583390366213c000884307b21aa420c801b0a02039c64684d50a5219a46e081550d2a075c2e3880f103623843be86b10846189c17786430c0e3212000c33903661aa420c882b109e04fc2808000855f30ec34f41db88fa1c8a0d9c841122a14cc42181db10ae1f7c5c783a510920c7c1dd883b077a20c458182a9087e1ddc3ae88210842107c4d18c79036637ac3858abb11721f5c50d82af0bbd076e2998843105624540ed87068dc32fbc59441db8cd220a445f81db03ce203c40d88e10efa31e44e08b6f10c514ce41588410fbe2454193897310922c9c6998acf15c619d4193835510a214cc35988d714bd14ce21f8451094a19d441585870a661dd43bb87b311c221d43ec85db14c631e4261847d0c161b82299c41f08422c841788deb0df21cf42994b27905621043ef8b2715c62142593c85712e6212433a882b164e1c1e5b787069563183c2ed497390821f7c4b9885713130e945c7497390562454420897318ee20c24b9c82b12e621443348b2692e719a419387df09fe2cec06f8831156222fc2bc8972922b0f4c42483d9108220ac421898910620e8c48a498987a621241ec88431056262442b866907960ca469f8851164f129421f8b269a7721ec4214d37836a026467d48278472175a37ec11d104d06be37e81af0366191c1ae481d903a20aa699c8311a962102383c7071075007e05c801e9a4b0cbc6924d318cc636924b7c66512dd300e6a78c02803f110400f4cf7866233da5eac52d17a934be3408dcc9a57198c6be4bef874e2fba0b9c3bf02e5121e18e84869a230f4c6ee41678666059a3acc3a90eb125a61d0896899fb19ec3514ce98d02363266dc6631afd26e610789b889ef13fc27b4cd38cc236d24bec66312f932de1d68d3689171a046ac4029891600a2567c83b159e210205bc0b719570c7419e4ca3823e01ba00ac8d10e5a346c19e8183002a200a4c4c32f07961a34624899513120d2a64dc1e3017a04d2644c831074620ec2958d368e0f20c43838840922b24f448a8c8a98db016400549d78a86183c34847898cca275a25ec31707b2030c3348a4d10f62e1c3a78757025a223447081590f1234c435884bd0bc6117262ac57914bd230e43d88c313e1314e01b8a408bf317e42eb47d583ba1f52131c73d04c51e7e3cf849893c715844f14c4f8aca0efc3534c4d8aca1b3a61fc7b10f56234440a8a3d13a626ec618831b063a33f201dc03b011d2c363348695102a1f6c2ef47438daa1b4c3a1838305ae2c325fec54311f92fde0f180bd0e3622fa589c1dd16252fbe0b68bef0349007600e880297df154c2b18cdb0d1211aa38dc71b02692f9e0f1882895a7226445f401f8092092401a801f15a52f76010827a82cf046c0b380aa97a32dcc6454bb98cca27846cc42a9887e1da43ec82a906fd2e8e61d846b173f158434f4b8f957215842a8846b18762e3a5bac8bd02aa053c020810f00dd0aa650d82a90bbd2dbe4a9861114f92d6602081548e7f114425283551122238445c8b590bd231e418d870d0e7e098a355c8910d561bc254cc665023227e46cf89430972002c13388bd15310f0e1e181aa8dc3161c2c284a50efe1cc438489b117721b843c14b59894a0d543d986f11172298c2c38de896530964128800a964f151c59488be9643079c6514b038cce19d442483a515721a842a88c3a95ff193c3024ae3864e13fc33281191676250c6ef46ab8d561792299c43f094a1144571834f047a177c49c87d70a8a14cc4488b210efd2b8e0568ddf13e22f4c11187a704c6238463c4acf8776256c6ef834c8e0f0ee43834ab189fe2a1a546c69314fb20543ed8a1a94bf12946a649ab8a621a524c4c8571bbe) (ReplayFast.packedGroup 6 0x210c1ec807f1082152c18b8851097a213c27d8de10e9e1dd443e887b0842107c1258243025607740f68361179101fe000884310ae0ca403f883b04a60e840c0884f0a560d4407780db1766002c303830512d1060642183d900021bac42b407f8652000419f81e310620e8c4a988150fb618445b785dd109e08f4459403990ae098c420807f007206021eec953048e30e440d82f10b8e1df45874181800214d441884dd003620ec15e83dd109e1eec27d818087bb10fc52689af0a521ddc4e184048073000442b826310821c1c41d83cb00fe199426e85a90806213c3dd84fb09ea03e408e803910620af46c3872280731c1c1ed83dd03c602ec27b80bb03c600e4523440380021c1c41d8669087e29340618dd9151a26bc59c85290a8620c43048713080a2f140eb8b1480ff098c420885700022144370884f00fe14d4418855f003620ec1d3840503ae21742c28403047a277c3914405857a0e9c182871b0e461014201806f093e014c3fd870b034d1c8e1d3832f15063404235471b857a0e9c02d89df034e0954385c16d001516163348421176e23943bb85850c5221943ec8bcf0f1a177229ac5350785006e123801a80ff2144000870710760f2c370884f065e16a403f8831074e157c54182bd1a0211ac4ef805b04aa13a600580d9194101fe22886e103c602ec27480350072090c03f470787b60f744a982471036171c3be88d1084e2f3c58946e1887e12944f38b39187d098e19788570dc2098c26e86f1109e1eec27d8dd516d603bc06d883b0016322c308895304ca2d4440a8cd10fb62ec45d246f180022dbc375cbe71911098e1aa88570cd221445b5883b0c22254c4078815112223843ed8a570d62161463c8a0b0bba18a42ed8241087a098a370c32f10ae0f2c0d088511772267407c86cd109e1eec27d80ef1ba91b36334800116de2fdc64441a188a22dac41d8953101e22440d086f08d6b0e8c459452b9076075c0f188310a561b8461944998dd61e7424c46ad81761c6c4f441db8d56076a0acc32f02b11aae0f180bb15bd076e18c83d30cd21dd43bb876711c2219444b838114ae22844dd894b0372145405881da835f040c44687b3035d1a6e1ec886b13d5195605d88088bd7078c05d890e8b8f254c179881b0dca23445e744f789ee1ddc3898427026216b601b886289ef090c12584f68a970f64601407f88a201fc01b84e88a6b090c12581e3017610843bb84f790ca225c19e89bb18622f8c18e87a289d304ec52087110c921ecc44881a109c101fe1ed8b4d15b2200c38c403980360f6c1ee8669006a00dc4318ad911d62f3c03f803911090f0e0f180bb12c610821b7c8e1111a19d45bc89a283ef00a426d41af920e28320c0c55f11ee00b406c800a82b30e8c501413f864e280a084c57f17fd00e6307803880ff2f3c4018b80807319246bb87530c12143c2a5401b8c2230a2000c6a908320004415801b007201fc0848501027e079c072855d047a21040de82470cae19f433f883b09a611ac18289ff09ee0a2445e410990ae0004420807f10561aa420c801b0072140425d85a902b221241e981091086060444688e11346295c0fb80f90af213c4428418186320f4c121824b0cd21d3c3ba880f1142108434a8181035e033c0f4c0970f2504260ac884907a6215c415800110821aa420c801b007214041aa8c2d021221440f4883082b3000441588410d52106400d803900fe08f4123883b060a0f0c421836f10ae16a40ac84a309d2001c14684f70a6a14a46688a7116a2203c12e888d0f7d14d641586a90832006c01c850109a513de014844d09120b0a274c00110821aa420c882b003616a442b836f007201fc11e824710760c141e1884302b2128c28081e709aa135c642854f0ab600a4303846b05220b0a0acc3170cd2056446387930e9e1dd40d7887b030210821e1c5011026079c1e18267197609ec3288dc0878722f45ba8df302a90dbe000884100fe091c41d8305047a20ac3548419003600e428083cb07b2210c409832f03ce23d43288c831b822e841b7827a83cf0354670407f800221040f38843062e0f6441580390d52106400d807f0aba1404460813f171e06f407080e510fa195c340869b00161d3c2698849078209343b38029060a26b413e82c283cf01fc01c882b00021aa420c801b0aba1404460813f171e06f407080e50caa1934340800b078209941268cf6837b15745ab886f096630ea03fc001108200e435484191056006c2d485ad00fe20c4084884310fa21940d741098036157c28080e109b625e45b0820716be042447a815502220dac01f80410016349467b824d00520f0a03fc5ad10ae19a4000884100fe210c18b887d0ea61d3c43485350a9222344708779102a1efc5b68a570d62108461882db037a079c47e407f8b5a215c0008841105600e41aa8c2d10a219a422884e90a6a152427b8c31178e1d3c43488e10ef2295c63c841f084201fc39845ad90561aa420c801b007214041e583d307b22124421832f0b5a20c45af80e111e916b61e583d3109220ac1ec884313ca214419784510002210442b86a90832006c01c850109d214a429a854909ee30c45e2807114d614ce3288c2089ef203c40d8815112223443ed85e51a3616b42ee44e994e22c343a9880f087a110418d831d1452200c36886090f1e))) (q (q (ReplayFast.packedGroup 6 0x213c346829f05060f040be80c3048e10fc60b84cb094e1784309854c811700e40418841109e00041d4883b0186091c21f8c1e810706044248675010608cc23e884307b20194258808b10aa00040d087750ef223843c286b30afa087a0c0c08304660ca40c042d399f6043413f870906fe0c94368423381161f7c427408380720ef441883a510923124000808b10aa07c403286a90832020c58087750ef21dec38a87850fa230bc119821f108508ce33288d9015a03bc06d8135001603e44a1421f8cea238435886b3111a34744d18c790bc618a412f80fb06dd020e01c83bd10620eec41d83a510923124041408b80722e3c01c83bd10620eec41d83a510923124032800102521064454877511c2020c2ae84b109f630f4269848309122d544b085cb011615e45c6864281070004454877710ea19d4427843f017a131c32482a880cb2144000806510aa07c4469885100ca21542bf800103e21aa4041841905a6210433980390d1a100c10f8413107635741828d691ac21d6411e82328827091c5db421f800200e442882d31082019442a81f108061aa420c86730d1a0f2c1ec8843043e2a1441d421f87b2210c1e58001025200e442882d31082019442a81f10d52106433980830a0e1a3414f8247046620c46b08533043d100e1d483ab107620c4123823280cb00e45c7803900022144169884100ca2124201884f0cea0f4c20983050c3e0efc43788310cfa19fc05d846b1142126c3a786431122189c502441390a2210442483191076091c43f874f0ece0dfc1418281048e21fc3aa88810bba35e4638861316a50a9618c867507a6000401c86ab10620efc41d824710fe1d3c3aa88690ece22043bc837f054a107a201c4a51ada2bda032c2d31082214401c8065109e100c5c74405999202ca201c0390d0200041d483ab107620c412380bb06861d54440886f0c0e1772032c0010072129460b87b111a2274c11e824710760c1430f83a913c61d6403242d390a200e416988550106213c20183a5077a21246888830880715fc000847d1732210a1a4cb97141a188c5ce42d38072000442881290d521064201884907a619d4202855d171e0b4c1de883b1062078c1a48843063e040c5108a0d05e20bcc3af87630ed627644d68381027204d4140815b012a2dc21a4c55d064e0d24646834f09b2095c226861d14aa126c1378373193226fc686841286930c9c2ae82d3171e03bc06d834900162dfc132864f0c9a08ec43785fb0c7e0a6c600827a88fb0c9c0c04405880621241e98039000221444278b8f077a20c405e89f10f621df44544403931200e21eec0ed021206940b68c8a86df2b0c64e845a86c3078c05d88fe867f17ec1ca42d387762aba144c0bb0eb508ce2bf80bb0eb60d0c3ab87550fa222042da84590bbd087e19786810ad60eac67486a5071e072c54d823306f5076e27c88db0a4d068600089eb084221540f1883109f62faa084c3290d6902ce15e83a703562fbc63640a78c2a18343ca407f8a62129c50c403990ae000401c885503e201fc42183d9067e376c3ef80b31082322442480a70afa2ffa059c3d903e219a418b842117662ffc5c987750c1e182405887f280ff00e442a885700021aa420c807f10920f4c05986650212213c0ed8ddb108220c407688d8821319a41f080008167215c03f884907a6000401c80b310a901fe000803910aa07c442b866900fe376c4188109109e0564420842117fe1ddc2be8897179a327c618885b137504260008c050de22102059c10910a101fe000803910aa07c442b81290d5210641e5807f016621043398707096220ec0d08831057a0e9c391805b0ad2332437e81a90356002c0b4821f010e095464341a18cca29243568579025703e427c40b3865e26745dc80f904ae1b3442780ef069d01fe1e580010072215442b812910a2141c62081a10fbe20c4420884f0e0e20ec39182bd0ad2016c6ba84e88073215c00085a9007221241e980b3109e076c420812b10860c7c1448a0d10a21eec27d836f00fd0a261e986690eba22343af8769112e1dd44118381186226ec5388ae714ae14546b7412b8002215c01c884903b621042d480b3109e04a43548419051204aa0edc3d30cd2076a095c857007221241e98669000204ac42081db83b60c641ee8d5b15f6107c0f6886305a60b3466686b0825716a401c88490166213c42b800102521064193812b030220ec1e3861112a6157c0768815191a0d3c3ed84d9047a098a144c3270302199425884fb11b22fac07780db078e2ee400582651932104c600897a84c710e42f0412b8d520c14095418191ce370a095c32704a60d3c07780db00162824132864f04f608ec021828900d2104c5668934814f0c7c1e986691766108430780a6816710fc42b83d30cd20004059884103b60f7457889af15f6107c0f6882112fd02ce05984dd10ae000421f890910622ce41e9812b15f6108420f81ed0cd22dbc4318c7911be3062095c66900021dd43bb877911c2225c38a8a5712a6275c618883b0db2094c1dc87c506a616240568af88167215c000843f12122ce41e9885101662bec210841f03da19a45b7845110c618ac167847c8167129433487750eee1d9c4708875112e2c8c52b86b1123e254c2c380b301821d0a03fcbeb0eea2b9c41840398b52215c33480010072) (ReplayFast.packedGroup 6 0x2b1433b88b880230044213877710ca02dc18d8a3c82cb1a6c2cb8055079a0f541eb80c3147e1d5c4ec813501f6228c57588690ef21ba418b8a4100022324213884900f61be438e8165037a20c41d5861a8d370f2c0008597119219ce4c6885486370c6c4de4623971e215230dc61b1571178e2eb865e80ab01542cb85e3108115b630e856d12b118360f880bd193625ac0de45e38796183430a80f90002198c46484a50bc61b1441885790c45185619389928c1b000446483cb0976183430a865310860f3442483a51a5e2e3c3f38cfc8c2b000430a863f105e000446484a507961b142bc8acb017a20c231fc8c9077a33f430dc6a10ab230ea30ac3cb0002232425286c50c2a15e430d862383c602f4565461b905a0f344c488488c2b0ef468a460d8206210a02ac05510a1178e1de85e28b1b18dc34f40558b2e01542c688408c03129c262458d87960f342c645e3982233f43618a911b11163600088c9131a198420c8129108634ac36286c30b3618bc028c327133a04740284589809e0b0a0dec53b030901561e58055037a1624424884100aa0f2c25d83290b1a215c1d28ab91a5e1d322c6c58d10ad165e02a88568b1b0e9468f41bd8b122634429883f108a0e9468f86a1037a33f22c4c67b0d0e212a02ac00100aa21621ecc07b1481015602a85c70b120f2c1ec86670d0e212418c85970186153425282328a9b1a0c34288511062153423541bf837e163229ac9a10eed06c60d88a6087b3162429a83cb149a14a42a386630d8618bc318898d0a3212ec094846b1062217424d83d88b13015442045358a6a01542c485c79082301442a432186421e4a2c6c1b103762b2a2c4c8490d0e1624335866d00aa0f2c42088430b1a0f541eb81ed17fa29322dac46b08da23f22c6c841108613dc163c0c3147e040c163458990921a1c02a83cb1082210c27b80c3062e12945c0887a80ab000402a88588b0f166435c85859302190a2a6c5950a97126c2b181b78d8e173c318885c81d321742b1889480ef16543268d4280ab01dc32c83cb0a96199c326837300aa03a44288855142e02b42a640e98cb219341ba8c810d061a14651811d083204a4028ca9508d62ee464589bf093a014401e834f011e03a410d40558796152c03b81b708321964326837313c22124346805510a2129450889570a9b09bc1a740558d0a1a0c235864d13c21964640829d06ea165454a8ca3023a01545dc86c7137e322c6e1817d00a20f1c31b82c280ab196432683751902278434186850b2a2a54651846b199e20c44df849f04160154047454b836e212429ac3cd108514ce36286c30b322eb203bc0770a57000442c44c780aa068a03bc1b710920f341e883cf079601da1edc5fd0bad0dbe12b8a3080ef212400083db1062078c05e894d0a8e206c40a88190e5a1eac3e8818b030a29b40af84f710aa0dbc2db858d00ee1f221edc8430cc6212433783db10aa07c429c8aad11dd0f6e4218663097604a44c686c30a3218c4317885d08d6126c2b183d98a0a174a03fc66f05060a045f4807e87a704744ce42958a4a2412149c32907460e440b4838f1a0205f442a83db05260a54235885d00de158c6e543c38daa01c437241b7836e078c2634349939e1b0a0dbc4c70a8e02f41ec83d305e6131c2a3837d036e0d240dd83c2836f0b442a380bd10361cb40c2818b036e0ac437c871d11761eba27bc98d10a113a60b48830898f0f2c000841314b20ca42098403071e34f41edc3290826100c1ed84bd97a220c21a4c3491066185434c4413874620c2201c68710b10f6e4ab835087a70f2c64483db0eee0f4c168842687b7151c05e800110ea252453683da87a70f4c64443db8a8e1c9c44b8185117e055c3338937107a20e44c6883687a7151c05e83d307b3109c3bb8875112e287c45f43d38a8e02f41e9881b102a1bb439687ab0276062c265807b001e11ec5b243d38a8e02f445f8699143e1ec4376872d0276062c03d800f08fe2d921e1cbf70c8a1ea21b7c9490f9a2fb203fc07f08ee23f21a4c66d1355007600e89d2867f0c9414089ac854b1a2419f423386322e04450421f9bda1b520dec6171b0506861938d3e83030d6c1ae826104be2872045c3bd08f9020e210841f03ba07b417888330dca206c468876480cb2864463832517d100e6081857f0691000600080831082019442483d30cea0c6401c885503e227ac3ba87770ef21dec3b388e110ca1c543e88381135a2ba435886b3188a06042fa82d70afa2b0c2db808b044e21fa045c6d30daa14fc3c740398072022c5c740658072022c0d0806510761a043518d690c361fe2032c0831082000401c8065011606840de8855048e1a6c421821f07960f0c6b58830843f12c4197866511ba1a041c786011b0906f634084b10aba13ec35284d3091230f20d0c08b0106210401c86a908322e3c33941818162026409a408b8106210404582a51091022e0418841000200e41d588310176078c1d4883b0d02022c03284dd048e0d0c3ab875510d2276437488810ef2060442a869b13d623ac09a83db05e634dc0c182b10bb9060627d81bc81170004041884100721aa420c884f0ce6030c045884907a619d418c8af70e9e1d5c3aa88690ece228c440877907020dfc0c0883b077e20c40f1815b1482107401b82cd10c5060642485a91082)) (q (ReplayFast.packedGroup 6 0xb0c3248325098a1ec43be86ed0e5a007420e813b03160bc400786f4858711b442b8173131a101c424866f1a5601c420686630b2a2c7c26e80650a8e0d5405e81e302fa004420c82e9091a123c29b841d05de14ac1e383c5053a128c25c847709890a76193865f09f2047459482c304720a72295c2ef109214ac44f88411a0620ea29bc66f0a8e02f400887750eee1de43b387270e2a0dfc5968c9b10ea131468b84a71abe0a12295c327194e370a174c857131a101c424866f1a56127c20686630b2a2c7c26e854706aa02f40be8011083222544988085194e0e0c24882e908720f1c1e284cb08ef2ca43d3877105850e0e303894485d302f40f180110922227c21c883b09961ec43be801d05e21072163c001119202f40088843058e2144081890119360c7c389884910ea0e946378a6c85a318745cf41738b52019400880010252210c0b988c90c460b441638851074a040c424831f12010b463308595163e2e8c2a881da8027210c1d2898f10820e0c038831700261d3c446818082e7215c03281e300220b44424866f02e50b46421806505a2214425281030f510b463438547017a078c008898d1022263c313807105a21ea426280ff0f4e1ec4448877d0e5a10740c582e910c609842f342e98a8e02f426287a7111a01c43088a130c8e01240c042d18b2a19840cfc0110946192427c80f9120105ce569842080cb01944184083881e1682032c01100ca0004464808301860b4429582e90a522a3c3bb87130f9a067c0b9861b08ee36020cfc5290cc6215430d8d291a5607c40cb819f163e04ec20e857900660bbc2d78493011d0ba629580830002019446486a30d9e0efc174853708ef2bdc3a787571146030c4ec88690ef21d9c18c80111076215442881f1148627dc57584a5083a01ec07e810108ee32ba29bc52b0106019436782e915ee1d5c4ec895905a2198c42a8c3b13ee12dc2cd812a85d3211c0f882e88a5720c403282d10aca25643318c3b0b2218dc6ca44478a6e110a168c0830672000403288c90022106441882d10ada111c2ac852b07561a7416384190cc211ac3178b1f0d86167c119c87308220b7c119452b8002232430d444786720004464801108320b1c0b5c6610d9e25642b6861708d6334c25b859b0a4e18c4362816b08210b4646484bb025234542b28c4d12b214ac2b68617088e194423585910a4e063c16844478aca2564626856d0c2e111c23581fb0b22150c28c452b8cc226342ca852b038e150e6ca82eb0821111e2b289590ada185c2358591088d14ae3308595088f23346ca42e980220ba4424408381062102119c4a10c85076e25b859b03b5020e0418830837f071c208408380ca000431f406590ae019404185c682cb19bc119408382ca019422388410106198c3ba87b318aa06fa223c841097604a404184dd0a0a004452684210a52075c2e685d3128e164424d83e18cc611ac49986830a65020e4288663002216540df842103ba020a0dfc77710ca20c457b81bf1091020e008842103da075c20f85950cc6293429485310a8622542e780830936218c1658ca309f2195c25b83e082cb01940b241bf8d0e06fa0b2c1650b8d0e0e4208a3f108505961c1816510610e0e00882c790a221046a7884282cb004420c84dd0cc216541c181d702ca111c420884310922e1c2a680f91a860b1a223c5950d0e35941f0cd8910210e0e008831b9082210c0618a3f062e1d3c520888d006e00d40c041bf8d821b14318898f10ba06fa154c71708b903a6203837280cb14ac154806510ad01fe2f084470da5019600888310746212433783e110aa0ee441d83270cc604a464080e909ba12945bf8957069e322c04886110cde0044349880f103620543b3877d0f56108420f8afb03da0bc43ea871d00fe0e0c0b1853100c903a6418866310a216540748da68553215c00880011062210c1d183b9109220ec337831f07c20aa42528b37141a1d743b4887506fe0e0414182810a2a06e418d42a98022212433783e110aa210c18f88310832214433085950a9a0b1c32b82a909f21d7443c42c78b2a0b1a2a6c0110cde0f8442a854d09ed06fe0df8553112914ae634883087df126c310858681d3217444a80e90aa611ac34181be8637162c3e18be90f810b4628285cc858f204431782eb082221740e6816508d612dc64741bf8d8218bc23581658ac62c1205bc85712922152039c7151935015618c8a4e803b02f4376813b017a078c376872d193606140c580731a6d004629581650cc600740f881ed03c601540618011094a06fc000859711920f2c41888550d8a16641638849079e2bdc18c86df0e9e1d5c45180b6858f137409483ab16e6048c4be4165803a07c40f185971062215442183cd189a2122031c4a501860c5452785290b19007602a8011058e030c25281bf0002018c389871510ca21d43bc8a3d15ee247c213801d05a21dbc1f7406380aa030c00884a5037e04ec0318849079e2bdc18c87510e9e1d5c03d88a30dbe02de58888b880c7004402a80c3026a03e4163897d10850046000859711920f2c27b801103e22152008c8510d36059402a800100221c4c38a886510ea1de44e98a3d15ee109c32482d113ce00743a5876f07de018c609401180aa030c00081b1026a04ec00882d100f61b7c67d89cb016e0c7425485ed0e9e) (ReplayFast.packedGroup 6 0x2b92039c07303e220ec42188570212210418b823f05e60bc4605829d06ba108407f877710ca074a11fc1f118121ddc432889710fa21ec606823f048a02c436a86dd17c219b405388710a7a23ca14ec3d707aa0bcc3a388a503a50426007884f03e216a4094810910920f3433784210eee225c4a8410981da05f420c868707460ca40848c8b097a05b448583cb1b1e1844210852917750a4e3088221848e17720e9c87d047e0882039c84310aa215c41d807310920c7c1e6800f02d20d74337875d111a1da444b8775115501ce421807310ae074c41d422190fa09145e441d390aa003c427855f03ae074c10fc841033f0c5c0cf41d387460f720dac66f063e0f34308835d0eba22343b487d90eea0dfc2ee82a10839067e3088247110a22b2039c0731092003c427884310aa0f3418f81690abe10840b98775108222340768a0d10a21eec27d84d482e30f2c67a86c3027715e43138c9280e7210c09d800f10aa05a441d8857109e01cc42080b1017e05cc1ea83d702e2109c3bb8865112e309a0b8c2f302e21b920b9c88f084105c618b821f0daa1d3c446825f06bd05a642780f9020621443dd84fb123904ee42a800f109e1a1c039884110f61d5c43489d90ef204d42108103079613da039c6a910aa157c34383a301da04241498c8b131e05b4039410d8496305204cc66304ce10341bd4077813201dc361409980b2344c5df407780b22efc17282be80e706a404281a480cb0af45b9838f0722002c14581691232341a031c03d04aa00c2007c001001e216202ac851025203e40e58acd1596075c0f184c710610146037898f18b901364448420802f14d42104013817a22da008c3271902198c54883750d8a1b0c0e9862f00de01442d0400f80ca003c42a853b017a078c008801710a201dc00b8851001e019442a853b017a013400b885101320bbc25280130cc60004032800f00e6232442a853b083205f4094821b017a1a840318b1f0d8a1b0420389330c4e212402a813b108211ac193851d0cbe2dfc2eb406390a2198c25d851b0b4215c420781d313fa1854420806306e90266032800f00e6215429d80bd12b201363038a6d0f5a220450d401780260d540008065001e01cc46488550a7602f40f1801109ba34ac0388171083a1dd43bb87790ece1c9c43a8a8f0e2a06f40c58a1f0996210464d8157036a026423d8017021a1c24379804d05a621242038c7282e30004032817d001e01cc4648013016e198c0b886c10c6e004c331800100ca003c03988c90d8a101c42486c10c4e2c7c0be80b71a5601c442a853b083204a410d80bd03c61a8409d846b0a1612dc27c80f91936183438989d902b61c9c43a8a8f0316287c265884108f605ca09dc2ef00e214ec05e81e308da1214247808f006604ec38989d90e4e21d454781bd03162cb450f884102be05ce1dd883b05e20ac415185f711f905c6177800100ca003c03988c9002634ac42a853b083205f4094821b017a078c25d859b0ae2119c242848f13fa023c35f803302761c4c5478051108102de33186a312b2185c61d84b70b36149c36283890442002419985d7162d004e032800f00e60b1c33080b7163e004c23584b70002232436086310d8a10640b8841103a213e20b8c065001e01cc1638661016e000446486c10c6e01940078073000223240f180110d420e9418d4013816e01940078073000223241638d1f0cc2000403988c90d8218c43628419025212ec009841103a214242784013908619840f18011033e004a05bc065001e15e442a853b03c623c40f18011084101ee33086a312b230ec66984b70b3618c429386c5071208840b8841080e7215405e8011016e1ddc580401d8cc624cc299400f82e6000400788c900e601940be81730002232400e885105a202f40f1801118762e8c1f0869f0c5e127c294864305de01de20e8c590eed01ce33185510b22256431b86c0803b0b4409586630b2a263458f840f17461544174400f80ca078c42b8547017a00744288a6d0f621cb40c586ed0276003c008877d083a01ec25287a702e601cc09588490cde284c158847f00ed04ae3318b4b080e365a039c01d00ca078c42b8547017a214453687b10e5a062c376813b001e00443be841d00f612943d3846d00e621243378a13056201de45c83250de901ce00e806510ae214425287a901f225f40b9401d803a05cc3318595163e1a1423586871092137403288570a8e0d5405e81e302fa004420c807712661aec038830b078e01cc20e87770a5621d450a407380ca05cc03b840d0cc6165458f86870cce195c2a3838300e501de34388490d0a199c3318595163e13742a38355017a078c00880770d8e03e408f86310f52326c0378649094e1c4438980710a561d9c3938897083a0dfc5968697059a17cc2da401d82e634ac4c68407081a198c2ca8b1f10ae0194161846b096e0074324812b0f51007642b88490cde01c426e854706aa078c008852b083a0a743038697101e206c3b3801d059a0dfa14ec2ef10ae05f425d8419025201cc1e383c509f20c9c14e811d0576013c576452b8cde151c05e81e30eee14dc393889708ef062c23f869680e7151c05e81e30a56011427c818b01f201cc39442e9896e16542938ca702e90b0e0b9898d080e2124695807109ba019442b854706aa02f40f1801108da))))) (q (q (q (ReplayFast.packedGroup 6 0x213c23e832704a60ee41a78831015a03bc06d81e3001609944a189e1193203e41e5897b006601340984073802201cc421800f109e19ec03b83a910920f343548d7b10620eec2f5884080ef335c6c24073908601ec428885700e6210404586510c9a0c5c00883050206114403b8bf51062098412f80b310aa07c426f8cdd0e32020c66f40b397ea097c130825d08a20c5c081800f109e157c05b8719016602b401984d904f610e411e8424816f040c007884f03ae07740f680b710920f3466c81af017e1d3c5e440b78abe0af420240b394760aa40568bc28117004418b830510a2040c007884f01161cac404875d0ec602b405f80b110ca1da44ec87a1067608f412186d50e3e02dc019813903ae07740f8885506c220c42af80b3109219bc1c081630a2e145427140b784f609745fa408b87960f344248687027501ce008884300f6214442b800f109e094c03986530c9a30cc418807783c6040c008829f08a22fd4130825f0106022c1eb810917aa337463580768117078c08181af0e221dd409a8139083a02bc01b874905e9020e2208035055101ce03d885110860044007884f060a01cc0f1825302060a7c5fa845104c2097c0458711026a04e405680b9015e00dc52286d510921d2c17a8d2c80f7215c421801100f6210418b8011010621a443d833b017608f405b88308107020c42a81f10cc21de440a8c0908421d1c1e68cf500e221242cf868700a102de0418855001e213c25883050cc204b41e68cf3016d04b60f8831702e61bbc21080f901f604b412f87770ef613e452088970fa215e405f8c310b6211c45ef40b78cc20f2c1e68cf50d8621242cf86370e020142041c661001e213c0b484fb0b2a33d40b985eb03ae2f2c418407b90ae003c0948253109e12c43308843060a08cc42a807302fa01ec424868707420ca4522865f01b6374c11c839511b60a5427c407b879a292c44c8b0080ef1504097869911e6125c407881b11221df460c8b7710c501ce129829f106232241dc8c330cb201dc59840158b421b02008c07b00e6005405b800f109e1064008867b0cc6033443b83c10d8a1b0c3178d6912b230ec259852519b6209c1cb4011801e213c20c8129064e19ec3318b7f1ba60d3c12b8c8d0cbe08fc04185550021020e2fc8958802335a40088083163d08fe2ae82d10397113426c40b790ae0054039883b001e213c03d8419025202dc4208831017618441238885068502de331847d16fe0f1c343840712fa1b0c0e58c42802b01cc03d8015001e213c33d8663019a08fc43b86c31b1602da11fc67b0962198c193865f016e35a42ea8dd3069e322c13789968363252c45288a0802b215c26e883103c620ec007884f06aa1aa420c823310aa150411f88410176268400b87770e261f340d88427026a32941788c1d1a6e272c00a881b129508fe258866308fa0f1c343840719b61b0c4f083da8467137411f408b82061ecc0d784e70af233d203dc08b00e601ec41d41b5862e1c6203dc831108601ec42080bb062e078c0e982470e9e1d5c00f8a41084a223444889d9006e11540c0813502e30d642f4407b906201ec0da40cd99fe361203dc5a91062078c007884f108619ec20c812900f62144283810317ea11441308cdd019a194415185290aaa35a461d85ef0c5e1a841d288491a5a0f3417781af0c861e043e584930b5e116c21e857a819b2144081845119ba2fd412f82610b52003c427867b02e206bc3888b7d015a02e405780cd0daa30ec3728959035a35a42d08b1e80f719ec330807b0ace15546b48c3b0c5e2c7c35086c30b3e0e9411941b583c6003c42188550c4605a41568849074a06d442042ad83c60f3418f88f8853b040c0dac3171729022e039800f1076210c418885703c606d442080bb03a6022c3ab885513b205a409a41b5908601cc41d8857036a20c430885410d3220543ed881b0dda078c47982f105e6177400f812f0bb609161208459143a04e20dac831036a210a0e0c27714c906d6007885502d2078c0da8849047e2fd412f826108a21a1c00f81090652003c42a81690d52213c30881e3035e1c4439287750fae203c09a8139083a17742ed80ad015e00dc11e82ad08720d4436887f50df206b40e085790372061c12285290ca21362122c68700a2127c09d8389103e2c7c3608cd108d618dc44a80850921070622884e719261ef431681c10cd605fc34b413b8d8604ec362423f909e21443dd84fb18350426007885502d21aa40f183cb07aa0f5c27b845117ea0d5c12f8109006e04e438887b30fc6368c273410987261b943e286d5015e12b464a8acb0cda162a045c0bb10f621a43bc823f053a2c02039c073001e213c41d81090ad6022c30389588117003c427808b1082091c1228849110a21fa151c50716ad0916007884f0ad60eac67e410980e620ec42b810902d721041238611110a091c3088a25184d05663c7866d17c10426007884f08fa056419380ed10920d3c646866f191618440b586850d0611ac2b4810882d7059c007884f0cc6197c08485290abe15a42ab81950d2e2154235890b103607c42fe811d0efa10842d08d92821308f46d484d880e701cc41d8843021221040b581d3848e21f20b5c841001e213c0be868d1ac2210c33d84190e9e22346b5816b109228e44284109801e05f43468d610cf6) (q (ReplayFast.packedGroup 6 0x1c121b0c1f50aed089619f822486af194432e8dbd041e0fe4535435192760e421a6ca6708690ad61fe82b4869304541b84343805603c2192c45114c62fcc50d41cf8cea0f9431581ce86430b1c11381fd05f10af6004828d057a349a18dc3a5133d0c4e33289f9023213fc6f34121824213d2183c3b1086d0bd631883ff0d8d0bce2a380c905e60d043ab886917810bce323864914250bc618b8a7685df14c430041db8cc2076a174c0bf16cd0b96175863485c7198c33d83fd0d89025633a809485c31334268815485a70ed466b42d18a72252a0a2cdbd028a24b2166c10d0f1d0b1e21b8431060e24ea151c39d05860824607893b05450b0e2188437062624ea15ac30f1552198c4e68dbd18be34c2158c39f18cd0ab61968916855319d4481413581fe076409a42a58a8e32a20c8c329124a261c1fa8191054a0fca151c2ff085d0a6629d8a0685130ad416e829884af10dc21883fb0f1508fe1c088c50d2508e60f28288846702c46554231863219d445c40cd9572033433e8d68844f10dc217820f1275089633a8381135a056c0ae8aaa8437083c21b41f1986a29fa0f7c7d90f2631c40f141ed94fe208444b89e883c712b42558b53193a2ac20eeca0b112617720e7caf30d6d06ee1238913068210f4220874f16a632b2085c35f06b606ec0854095816e00644d683810d6217d41138095156506e605b801907c6268c68e89ad0d62024c1128ab4836f04f404f8b6283471a0c5a4419782061952008c01110b106566a28dbe82f719d458e41738cde22e20b4c0bb16f903062bc8ba8807314e4334857f094a00e43718aa507d60fa40f787b50df221d451180c1064104fe45288ac827721d444b8aa6826315fc27340e98cc603a2096c3e7070206e4359412b863222b208ec1eb084d0426195834e81df0e1c171829681db113451b40b787ca0dfc16b86b081171194234862481070014004810f04b6034c0a5407b84ca25ea03bc32707a500a617e82e104f5005607680150052323426c402981da0c9c1a7802f069a0e8c00a8029089a1194241808300ed005600a80ed1919005609f81950ad2155c2af8663064e03b405b800902ce11ac4858683023a0d3c32f807b0bfa1b2c00a84cd011502de331832708d61a0c32f85d506de002a059c6950d3219bc41a408b81da135c09f81950ad2155c2af8663064e02cc017808b001611ac4858683023a197c03d85fd0d8102ce6e48230802b0c9c07684b509b2005408e890b032a265200ac5690aae11ac33184b5064e1a0c32f85fd0abe103c00a40a9838a048a045c1670015020e0768327132a32041a7818f032e36bc42e8c8d04ae093c26a800b12160474283407b8b42148c23485e280ef198c19381a313b60dd41bb893304d609b404740739a0a18b2032c3d505e2107a02ac6630d0e0d241cb402d86662a7a00ec8971495005e0168b4e802300440398663002e218400e8840809b09542c4401d801e213c33d8077075221243548d7b106202ec0f1861f060a256443785291ad2215453a8b1f092615e42d78cbf1141005e42b80550252003c0088073009a210403281e3017601ec05b8017109215043438407003a215202ac857002201cc026884100ca078c05d829f00aa1a1c041884880ab0f2c094800f002201cc026884100ca078c05d807b0cc61b1404585791092007442a854113421f34458401d865e198c36186c50af218bc0268841001e213c668801d0b3204ac1ba80f900aa192438c407b82fa0c1433184190466215410d85410362005c42483cb0d0e0cbc36186c51a5618bc2cd846b00ae1274400808e80cb0044039804d1082003c427812910620194424807b015221540f880b3016d02a618280a90d0a1a0c235862107de126c32186bb0a9502a62af830501520074105849f112a29d435f8591061611aa05bc3190cde10843ba87770ece219444b837f0702228443f894b0d26089c2f980950a2202fc3d140a98cc6019436280a90b323324566885e81670f2c418807b002201cc0328849009a2104007884f053e04a405986570d0a1a0c23585690c42020c0568a3309b2120c2838587036d020e1e883cf0632020a059c01100e620c4032884907a20f3c1e5804d10820c643378663001e213c14f86c30d8a18bc3188579011602b405880a910aa23bc294852d0a7a02cc037807110c60e4c47e8c0913aa1c842f9877502c61d9c1c240b38b3a073c0e4846b00b6068a054c6630d8618c4362801d0abe217428c859900a6068c4ed817b01520dd2045c3d1079e0c64008829f01071d441ec886280f70044039804d1082019442483190cde003c119885503e201ec21087750eee1d9c432889706fe0e04450887f12961a4c11385f3012a02fc6c84065880e019203dc00f046621540f8884f096200441828073009a2104331829f0796019442483cf00f60f4404186590d0a1a0c23585690c42022c05680bf01621364224848306ea190c08e86310016328c11183c281170c643a885ad1475020e00880730796019442483d1079e01344208319001e08cc42a81f1053e34ac038886318121d443bb80bf10ca2fec5e4407b802201cc1e5806510920f3c007823310aa07c426e804d1082198c1aa829f01f206ec03d8071151634aa03dccfb10c602c43a840658d0e0cbc1d387230c420192026c663001e) (ReplayFast.packedGroup 6 0x36ac5a7800b177221044188b1b0b62029465383cb07f60c6429d885900e20c4c2bc83410cea142c3a787570ece238445183810d6e132c0ad86290c5610ec47e4061828608f41aa806101f2044408a878b01c205144288c8b08a2210409e884f07d205d40058223049a20ec55488590afe04c45bd87b50f721f643c3879b0bba0a4c63884730bca182c42b862b16a632d41ee873b1062212418e80b502ba02720bac175056a21620bac14304aa20ec00680e1047a018407c8851022204f442783e9191621042288145022a1e2c09887bd0f6a1db43ec829310ae32d41ee8435106221241e58a67063201c4112413d88a2298c5f98ac681c30664070820f14ce018409e8357040a084c0888143047a21446458831108206744f081f509ae05d20cec451188e2354297884e833309e40a1417599ce213a070c0e114ce170a070c0e102aa018408a878b1552050c01580ad00c2044407c823d06aa2144645800b10b211444208223049a15fc098883b0f6a1ee45bd87d90f36177463885e50be218ac0dd831d0e7503860aa8061022a1e2c08885c306d616d424d898b0a22067454b4061925a36f412b815302860384030837104d604da030c0e1028624b46de8257029600ac5a78b1b14ce0c340a1892d1b7a095c0a5802b0b6a124436482bb03320182070c143125a36f412b814b00562d3c58d885910a2140c26781e701c203541268943126a20ec32683cb07f60fc40f8853102ea215c3b982ae84af050c136804114ce0dc20a1c2d9028610a41a6814b02a60d24132825704e60c3c21a8a6707e202b442c83791bbe36b4424883110a2210425e843f063227bc48987ab048e205441d89e9076a215a16cc14308520d340a580ad069209745e985be80c3018424782d88b7f0d340a1842902a616fc1f4884e869b0d240a1804104e20d322dfc4dd0852050c2df85c514ce010428181528b8b10a41a48143139a10d44b682710a0630922dfc5c5069110a61a482670b8d0d260a182570b7e1e2c21483488b8b050c133826503ce171401f814b0b8f04541b589cd00dd17160a1800b02220c3c4dc834c82870bec0a145c38b8610d2139c2731a620ff44e645c3984a1e2a2e0c821160d0d9628d853284e71704139827b02860d9421a437983ce213a139c65304e60de22e0c03f169d16fe13d814300820d322decb01016a043460e4593898e12c4330859288e711e4239845a8b7708440ff806e86a3198425e86730d82154c1a885168b730a7c1e043ed8d821b141a8c933131e0bac0df432d8a0a145a16cc465081e14640ea85a682cf12b408284e2804b069401281a682b300640b34137842610d209ac1950c1221943ec88970676177c5d3815880f30d6416c80bb10f61d5c4ec8135026e06d403c83ec83971e941a841218cba0cb409040db800a036c0e545b58b3a16522d8c66514ce29a465e44c18c86189c2288b9b0bb9059e309860b02cd031e43a87d90986132c25384a9018e13040b3c24110e1034608880d11bee059c03745ad87c21a7a2d4c9bf0c8516963178b1f08b21612105c20b00dd046e1fd811b06e115763c584290ab9168e27d82df87ea11aa16ec3271b89068e16f82dd15fe068a2d0c07103010a26194842f08621e2c4c181c30d120e34486892905111676533821504ad16663b382248b2f05740af88708b2b10bc21882010f15164e20e84ee8b230b24160808512c9163e100821500dd163624d85228923126c24e834c889f0ecc570405780ae1244227802f000e32ca2c5c66f114d162644085e08b0f15043a942c787360b1c2178215127515ee086831d1172025c19e45358a4a14d2057c15d015e06122bac3af12ed15ce405884e8ae3103c288456d876224f22b2c661083a12f4277456387621586187842e8abf0804037455d88b21b1a06ec4b101b9156e24d89708aa7145c04685148aa3198420e8b1e8a9f0fd4353454d87c2145431c8b570ca21b022a5c41d0d81150e1f086a2847f19bc11f40b78cea02da096c6750259015620380548a0716a428145098b52142210cc5a9043108762d4821c8a6f16a42ba45078b52141a250c5a9094114d62d485a28a6716a42d045318b521692295c5a90ae5148e2e888548a33173c42a45178b9a215228ac5cb10a914462e988548423084442a4215842a21520fdc1fb10a907fe0ff88548403080442a45018b1e215227fc55310a913ee2a8885489ef153c42a44df8b8a2152109c21310a913462e08854898f13ec42a44bd89fe215225bc5bf10a9127e2e18854893b172442a449b893e215223dc5bd10a911c62dd885488b3166442a44278b26215220fc59110a910762ca8854881f126c42a440d8ab62152202c56310a90fd62b0885487e7157c42a4207840e2152105c20b10a90fbe2b2885487d716e442a43e98a0221521f0c55d10a90836106885487bb0e7c11343db8f1610d2078c009000e03c20a1cdbd04ce050c496432184a62eba180c301075a10ba0dcc39b064106c618c866f129606c43a9880f111a1d9c47081b88007000c31643d9822225f21e9c0411a610f461998d40879f01140c143c38cde0a921dcc32b049e0d3a0b9c31f02e50eae1078b58874700fc4574227861e089a1cbcce50bb90e4e19780e8870710fc3fe437b82be061217dc1fd0f150ac6340839f05620fc44e8843105f6))) (q (q (ReplayFast.packedGroup 6 0x27c428892d06e21294009806f07961e9c04380890f6623842828d4d14fe15e4291411181660c9c071801500120444327866504762ebc4868115053601b4091892c822b001c00480e3016609ec2fd85ff022a24d453380890c85045633280e304f60054091806900850446003827b006615b4584832710562da41bb8b7f008603e40448321124e0ebc418883b09ba215c42c8669064e0a9442787bb146202b408882e50c861894246848909a603a426341118baa180c32f40e983ca232a039c0731055038e18780b281c3109c28c40d59ba628c2059c84d002a0276008882a80e700444264063805e15da00ecb4f0fa600ac5ee40199ace1d52008c0010021005600e801900c6003426e883b00c22134424800110b21144039825d04ce099450587e50fd61f643d08a5b013a210416e89bf00de0054020884f0a06066c4a78ac71336056200ac32700c22134000885905ba198c0f3801506de11f46468a3100160f1c088890b0cf605e432f84691115027650587eb0f421f943ec87ed11a211441238319044231c41a086130c16266c3ca86dd050208aa039c01d0032018c00684dd10760184426800110b2198c1e88073064e0cc45a78841007e091c0cc81f5005602741b88d9f029624cc28182030fa60f0429480cd10ae0a4c3ee80b2813b196426e866301f204541b3813d109e1f4c1b286c480e70184426800110b2198c1e8800d003a0064031883b109234c41bb837300e2010407c83cb11da08f4645813d1082213c03986070c22215c4ac856b10ee0332039c31908a2077411087d70ece1ecc3f184e509ce0b6c322858114de01ca04cc9c7011500660068061109a000442c866300320264698837700820c4424d80f911da038411e83e9027a213a04cc061109a000442c86630cb22d3c01f8199028624cc1b886c3022a2eb200cc25d001a20ec030884d000221642288a0b0fca1fac43a87d90f4202646988311093603841f4884f094a253c21f89f1158e297c309860b0986266c00c82410a1a21c204cc25d001a282c3f287d9064e2d3c1b48841007e038c03dc247158e213a031c061109a000442c800d065e25f434380e9080e03e412e800110b2198c04c401d813a00740058255007e0184426800110b2198c006806300f60cbc4be868701d2101c07c825d01332ab45bd406380c605146d78831001a213c252843f060a09ec12e8a0b17a61f9406488751082130c430854710ad01ee031809d00c22134000885903ce0c141b7803f04aa05146d7807b152601ba03dc08d009e00c45de8449078a187c53a8cf108d50076031809d00c2213400088590cc60034002833302220f641e880991a62257c424825d1b5e0844418807b03ce242c0bc8465089a282c4e387e5003a215a03dc00d09ba0184426800110b2018c1998d31042204441818041109e140c0a880ad0335018e04e8061109a000442c800d09ba018c19981111a6201040a5815301aa140c03d409d80c22134000885906620f4c0a04063801600fc030884d02ea262c12e80631bbe0dba031c00d08a21374030884d02ea00fc420807b00c6213c28181551b561d0404e883080c70034228803f0366079c0a580630e821e020bac03f04aa051400684dd00de0454612807b02960394281414180120cc4132898b1a61023e20f84fb0a3101ee047821103fe000403d896d12662162047c08f000201ec42c86631a6224cc32c896d08b21b1203dc111022a01bc03d814504aa002a047c19d0002216433183e9109e01a403d800d02ea002c08883d1029609740568bd280c701a403d830302220504005804f00c6023c21c8dc6833b0684088806900f6002c0bac30302e9066e6738bd3047a22ba0bac04f0936023a070c2110082023c0aa80e103361442071c3e901ca0542069c77f17f103460af815b11f900361268851037613f40e6800d033a199408c84f90af2038c199899702ea099c06880d3109e20c447187cd10ea095a071c851023219944a1800b10a20464332824d09f200fc006857910a206ec27e81cd033a199408c89430002213c42c89331b5a20c447187cd10ea038c12bc84f13e62102126c851039a067433281191286197425184b90f12002c12e826719c61abc00087bb10822164418897d019207ac29d8849098a1e9c3d887ad1122234439688811322062c0de815f02ba10fc50d85e7136e11fc16641bb90a22a1c0dd8851049a2cec3328119125e080c05681cd033a15e44fc84a30f762cac418424d936a21420ddc00d10a204640a98041136a1e2413381ba839b00344288119097a26d43c48267034206ee03781d5150d0686020821102a500364288d3f001a12f44da400d90a2279442481a1023230b40ce837104ce34fc332802d12862104005884f001a1abc41881eb0a76032412e8315087e27cc66089130f4e1ec43d687ab0af2090c448872d11021f3c2f381bd031616bc4db84750b2d0676030884c81a32cec25e8119097203440558ca7039a149429a897d02f1066613d8663062223b431d89330cb21b0a0bac3330f1212e413380d0828b0bdc3f8409590fe025445040e381c60dba0a1c3110422126c01387fa826319a45c440e1952e1442052c43d0c262b5204ec7a71aa901860a1823d00c230b408c866512de24b412b8943109236f40a9814b097a02b4015884f1bbe) (ReplayFast.packedGroup 6 0x182c23c8597070a0e0415583cb180e060a017c859109e099c12e802f0102006c021402f84ba163c21a83cb06da0dac53383f100e2126c4248089106202ec045802f10a1022e18c866914161fb43f288d10eda1e4c4c88381135a12ac2568243021a056c142846103dd02261d983f3107614443088247098e077442840679082213c066806710ad020605d8c510a82079452489e910a21eec2bc8c47101e206c40c84f911221bb43e880f90bd204cc22b85b680cf21642da8669085e319c49583cb06da0dac424883103da0c644f4854110a2203c46388e1160d015e32e8651096a12c40548374805f131c474401d803a20ac42080c309760994133825d005e198c1fe8aa9181e03d41378bd310a200b45dc8aa9152601bc0438085011a163c607852b07fa1584018844b08ca119c244817700ae01541e4402f90b2007442b882b1082030c25d8267005e14e4033843503ae303c2298a71026220c407a88511036205411e8bb90e5a1eac13a8af480cf216429c866907960db41b58453143204ec2e08850805f030c2da858f086a0fc44248319087e00bc01985470087010c41d402f863200ba00ec8411056030c1588849003a20ec18c8023887e00ca00ec3b514a2187c577826f0b21004e033855f0869001607180b300262104002884f002a15cc00e802301020fc44248319087e00cc41d891315de0ed430f823d0b21020642083f110920c6442b80810a5200ba011c84110560dc41b980f90cca198c4288859094a022405888490cea008c42b89b3017e0ecc508883080470ed421a81d7004502261b9866510a21294415866310b20dc407c8cc31082022c21a808903ae14a40118d19073e1e9c1188848817f10b410680a198ea20c2045c3730cc6216442b866906e203e4420882b0cca21444d984351076215c4158851041a319441840898cca198c326865106e210d40e2869f014230ec29885268047199442885b5188e2b2a00ec013000a210400a8573109e02cc0718315065e21240118a67003a020621f803310762b0442b802f0a72151c2da8043876620c2019c2471225008e5a7831500450076294884f0ae60cbc4248315003a215c017c66f087e17645078913094e12a4015c6090c1e0b3200ec3710ae62d3c199865d0ca60c544278435038a02a400e8cb50432008e551823d004310fc489401d89be11ec2774005802602cc07180151056008442b803306e2008c002833306622d3c015811f06c2007421a856b04320f82015c33301ae0dc2002c37106e616c4328864d086a07140548acd000a010c13d802b07c216b463f84891a7100ae0e28080804720ac019884110ae019c034807106e212ec4158081198e0dcc42483150cba0ccc5a78123198a2a8c015802f107608f4297801d09da14a421a8d691ac20b8c0eb85ef017621641a0891300461d5c21e83e507ce1ba41bd88fc810319443328507159a048c0028c8280cf085421a403390ae21041e58a6707fa0fc40388859109232d40668831076a20ec011c0bb0632091c1a0801f0b321d3a010c013108202cc07180151056022441d802107960fec53383fd07f20fc40388859109200cc01182150b3a0ecc418849b0a3202ec2888579098e21442d3846908a2020431a80fd0202073c372810d0c862b444c840239076008c2a080da804720ec6628071004500ce1f883fd1076299c6628071079614a4011852907fa216433483f11092299c1e5840d09ee11ac4a5880f11c21ac4313849b14e5008e424831910b219a44a5880f0ece2384096837f159202dc35885f510a2019c4cb87451682002a010c08910762104415837101f2022c1b9865d169e0954662827b00660084011801d09ae03cc2838ca309da02fc17a8858817f02fc06dc44f106102fe05d80e881172104044883b0162212418c837110561944332866310a2216421783b3106202ec62880bf011603cc26b843901e2036a079c4df086903c62668db881170dc405f8841105620c405d80b110920c6426c843901ae001404580db84f608f448940d7815210d205fc0f1013e002c12a8bdc8103314405d831908a2139c3de87b911a21bb43c38341047a09ec01981cf08be1174099808108de076424c40b1865e0e6c6638cc30fed022e02180870869022642084bb1056184404488510cca331c42483190cde022c3eb87e10fb61d9c45c88d1102a343c34b80bb017e02c4287889d0e6a1c7c6a982810f21022e110884081130a7c26e808901160f2c1fe81f110b1022e1b8843501520014004825b04f6021c0214089853e1a3404583fd07260222045c841048e1374308829f0d1a16d405083fb14ce0fc4215849b07920fcc28c84c10116169a050c371086a02a410a80050012096c021827a811310d4217820d0791004e05980e316122164009823d04a6322c127883b132e2144044884f08fa374c1cc83b11092215c33a8611144e11f41d88857167a20c425a85290a82135426c80db0922122426040898166004c645899710a2094c41d8b0910b2005441584a5011219342ba8831017a035c4ca809f01420dc44e883cb109219d42da8c4703ca315a06bc3990762212442b85470cea318a044c0131916265c428823d064e0ddc07c813c802702cc19380e3002a09ec088834f01aa213c2b688571612216441580d712ae008407989970236)) (q (ReplayFast.packedGroup 6 0x104411685b9035a0d3c056884310920c7c2628b8b087e1e9c5c280db0c26034a18ec9590c2e116423885a883b319ec0ec8850862b0c4442c431382aa052c2768bd686230004426430b92760e32053c66f0ed620541bf83810d2e09fc0af815b014d037e05680df13de20c2179c611048e0bca184c0c917050c162318744824f081c418409f8082027c09343038202038c21b43019aae20c20c1c4fb03050be653d883085ef0fcc41842f5841a20c2172c2150b190b0e161859485c7043404442dd89360afa15ec1010579066611d81990d42196425f42db898e13dc06e413f87ae0f5418b8863027e1d1a026c0c30a8e013426542d987c62122053c6df014d0b4e308843f0186091c1698c170c92220c64842d3848e18442c487ac858724ec10a82c2859304ac4244089993e33e404442278732089a163c43f058d050e1a780df04a904163548cf1028611aa001c451062e1aa412381d3084a1d3c220888d11221d041ae85e504be09840828002858f03240584097812e1cba139c5d504e61812162c101086d0a7e0e788488283050441d412d825a20ea04cc29f01310b0644d883a857f161441d40f181e220ea15ec2c710750aee2c8883a837306e441d42b9857a20ea15bc98110750ad6180883a83230a7c0c842b185a620ea077c29f01dd020e14f8082855f160c41d42ab924620ea152ccb710750a6e691883a85332a7441d429794a220ea14acb4510750a46406883a851f0be441d428d958220ea145ca5d10750a26488883a80a7014c41d404f809e20ea142c2b7107509d6148883a84e70a3c41d426f857220ea02cc059107509b6146883a84d70efc41d405f853e017a132c29f052d096e162883a80b7016c41d4259858220ea12bc2c91075095614f83c684a70a7c1e442518c3220ea126c621107508ee30f883a846f0ea441d422b874220ea112c2551075082e128883a83ff096441d41fb860a20ea0fac253107507c61d9883a83db0e9c41d41dd875a20ea0ecc6610a95073e4b4883a839b0f2c2d0893a839712f428b40b18a8e132c3d888d113221eac40a87a70486092c3378319123622e4304860f01610716145883a8377090c1258ab283670afc41d4153894e2aec3878794813f054c04f81548343084c59f883a833b16ec2b8419b8c9613820ccc3bb1075060e280851682eb1074363415992b620ea0a2c41d06a1050e2b3895882830c241cd8432826304c443f81b10a5a047a09dc3e303e104ce33486110d2d04c618b8586825b0e6c345820d09fe05bc0d3802500a6072a08fc869102a1d3c3b3888d062e19a41f1894b10ce268c29e8b1882370c7c1f189ac822b14e4348411188a21ecc4488b4714bd0406184883a81fb24cc36240f58ace294a079c39b107503c630c85a481d315040f588f281c70ed441d40db8f6612ac45c85131a99035e26388ce81ab195c33940bf83be07cc37c40b18952129c43840a98cea0e0419f8596814307ec105409b909e026c1db884c813715ac55c408d800a210a045c39905110226335866d0f1d01de191882480cf0bd42c7851880af131c5d24055864e198c32f85ad0bf20c9c004823711f501363d888d1147d011e2aa867f09662d5a01ec09b020612ba017c049008e0c7c112402d91ce24a46458dd306a50076314828319961cda002c00504de02cc002801d0026005c1328015105600bc428802d109216d42b6885701aa213c1d683af10760f0c41840338c22286a017c8590ada215c33480d5109e12942da83af014100760098859002e001413280b3003a2144017885704de0354229884e803b005c00280b3003a215c017c26f0ad900760098859005a212433a8017064e02cc2d88071000a099412e80151056007411e8253191620ec048807712a618441e5880f102a238437d87db15d2295c35885e10afa18ac31486e511fa111436a401d864e16c406a884f0a7229c440788e1003a002c5dc83cb14ae15e4653401d8a7229c440c87d1102a1eac40788e111221d9c33a8071007a00740568957143222c414c864915fa02dc55f85e6805b005c19380b307e20e6403b8dc28027005c00282650166038c1fe801300ee322c1fe856310ae03544278327060210bc630883b073220c41e188488027004c2bc80b3002e0c9c58d80f9000a09745bd8850802702cc00b83fd0ac6215c071800504ce004c331825d15521b1460783010cce20c441d85410c221a5c4078891005a282c428402d8cc602cc1fe86c50cae038c00282670026005c132801500ee322c06a850909dd007640a87ab10361cb45168831017a079457a4017800a02cc0718015005e210400e884f07fa15841338aa9181e015c549806f105620c405d80130cc6099412e8017177200b4026859b052a019c49f86270c5e179c23587ed11a200cc41d8055048e02064c8884880670e6c01940678cf61a0c34386b908d60c2c1e4404d84ce2aa4549806f181e0ff42b0866305c61b1458f86850d0e11ac1e4803393ba1884026401787fa198c28380330c5e005c36286590d0a2c6c2358acd0fdd005e428857906ca2dec07c8017163500ce1fe893f0d8e1a14299402f802a038c0598005003a20ac42c884104ba019c0178857076e0ed41cf88311076212405d82470cea26443a786fb0176091c4c8875511021d5c374874f0ece0c64110801f0066) (ReplayFast.packedGroup 6 0x156441840358aae20c2012c3990585008e144810113ba06ca010c1c50b1e0a42009c37f07020a1c0af830480070c4442c802300e6000c2a884bd083a11ac20785230a2a16ec24686310c8624c40ba40038622216400180131085000e011800308d6103c42880730622216400b885708a2067c12680250fda2344010806d0c620afa012c4510bca189c0fd8642804316ec126840f03f6190c31385e50fd61e8401280210a3203044274025881a101417c884e80070c4442c802515020f2c58f84590af2005c42b807310a202cc42183170d0618bc2f7800301e20944139849b08e212dc028806f109233ac337865b006a097c0f787b514be213c1bc84d4806b282c5ae87be804b005c42b8311109a2144059884310b21a0c317864f004a090c12f887d15b6282a012c3170bde00943a7875511020a4c63881e304a222e4302866f04ea2122012c3170bde0cec0e9824b04a2181413e8275109219bc1e6837f0ed61f6c0f1879680470c4442c841f0d0a1194011884f09ee01cc1f485170aa600941f680e501d9009627b8920804710fc25d80230e9e1e0401280ad0ae60324418820709fe00d442880470a32124c63e404789fe107c2928859034a0c440f8839d059100d628081ca804b1e9c3a7843f002e215c45089f110922144012882b05a6003c42684cb025a151c41840258a0212f427881191a75008e21f801710ae008c415802509fe20c40648035008e216418881b901622122023c02509fe20c406480231056147428f856510a204444618663108500d6308824711060c22012c02310561ecc0128849006a084c02382a31061011e00b8857008e15e42808a5f10a1011e28c849b12760bcc0a040358d16005c42b831110b2107c0a28851094a04443288663100a210c418854705e10096011882b002e215c3378319004a0c4442c8685028a1b9c42840258632008c415802502560cf408080c9106207c456e4025804620ac00b88570cde1d9c446843f10d2205402f80051086275c123830f10d220543ab88a304260c6433780a5086a07c41e5883107021f1c2a380c91236056c264860902a5008e3b3888d087e142c00b885705a6003c061884d000a210c18b804d10620834096829509fe07c442483cb0cde228458583810f7e0dfc243875502ae058c11481a70e3e1b54022810d006a1b6a00bc0170cfe13ec011828d138a011c012882b1082213c123805510922bdc02fc75511022b1a012c023042600941db805e8103325c4284025804a12f400b84fb004619fc4e28047051a20c44208851109e091c06489f10f620154468808080bf008c00b84fb0d4e10dc3c5864101c10156011839f0585009600b84fb00460a3433f89c5008e084c0c18517084e1e2c2328511093614940128831108221444278247019227c43d8843711a20e7c0404025876e069c012805e808f005c02a83e9008d015601180170cfe150c1cf8975106216b430384fb138a0a344158841109202ec12389910eaa2204110402380aa0c5200bc05510b2005c188402187d2067200bc0170046008441840a5842610da011c3ef076e3422010c0170042212430b848a8043005c30b867d10da210418c85ad109e032401182b0802f30ec23583f50a9e32e4146839f076220c44248841048e0c6400b82130ae20fa442780c90041005e2a7839f109232e441883b107ea0a342368841105602ec18c801703c2314a00bc841048e0c6405d83410eaa2204050874f0ece015442c8675011e0f8c00b88428143182c2ee408f86fe0e0413f80d080fb0a0c0544067876e0c0202ac07d00aa107c61d4055811e0154033855b01a5023e03e84fb187501f605280c700aa028410980a5011e0b7c02a807d0142019c22c878b00de190c35f89cc8143015433d85ad01b601f42c780a101b6015403e858f011e029416f40db814a031e207895909f611aa050c0670a221074282407d85fe2a2202ac05500fa0fd44ac407d814a11ac02a84fb12b1015602a867b1876107c27d854d0a2a145c2a980d3109e124c06d83ec80ab029402a841f157a01541f5895880ab19ec02a84930936127c050807d07d2034c42780db018e1b0206dc6bd12b207643038c9681a71b1c063c63912b1028633180fc80fb19ec02a849f081e029423581db00aa19ec24f849d065a18f42d64055814a028402a86c709be18dc4ac4055909a01f40528055001e20ac1088519011e0b7a02ac07d014a015410880a18b46146202ac0a500aa0414427405580fa01ac33d80a50c3a08ec235808f01420154427854307121dca02ac67b10e6213c2a18593096601542dc407d814a19ec03e884f0a860f842d683e90a3218740e38217031e1dcc235407d814a168c33d884d001e20ac499898f0a320fb449881bf040e052435e864305960b9c41881d90c0e09ec11e8451094a10fc192893915ae2b542a2807d1086041c24c40a58cf618bc30b85ad01b62564052849f01a6213a052c62f01b61b1c05282e512e10296317867b01b61b0433188430cf6036c31786170b5a1b1c35086c10c9e18141c3884f03b233b433181bf0a461144252849312b20fbc41885290bde0bc44208199087e029422d80c70f05036e30b862f0639034e33d86170c86068c2f781d9094a1aa436086c70d42114432786530cc615743028959070e0a14132852907de)))) (q (q (ReplayFast.packedGroup 6 0x6ac3c582f5086607840b5407990a2023408184191092022c4208317115a1d3c4468a0d06be01e417a81f10865058e0608003026e00ac428808d03561e2c06d8579056a049c42080bb032e355c3a787570eaa1ecc4ec888102c6212408187b702ce139c01b845507be04342ef4163880603cc010838f071a0cdc0bb402b800605d4424802b0c2219bc1438071079604dc0d5878b02c60234039831f0eba21943b4889702560dfc34b884105060a242a4808e82c70304428402b80060a1c10a817510920f2c09b80c10af22144046807302060c7c3ae8763166e1e84427816709c612ac0158841028b0774016402b90ca0144015887e826f06ac001813707b6084c4154137800603040d58145050e05d4424866f026e20ac10a86110f16029404f83e9109e023442884a5087e26942a381e1043d05160b180b107b504de09b80028287027c1f482c7109d04de0d5878b01b636dc4158137050e051416e40518cde21943b4889711420e0434b80ad02ae05fc2948050824f0bd4021843282470a0c0474081881a15c2039c3cb02ea27d4506400f81f2040c1268850801b00544154003802e01cc00683e9034e000c42080e7146a323426a84d7045e370414282e1043a068c2dd400d802e2134427800f109e0a440408121097a030427980031082322c09384dd001a12f4060812104220a540df812302b209f420841278cb2100c0a18a348103001442b884300062104040854704ce2142040c851094a1844093867105860a8c13385290a32124c04042a38af20fac1518849063e19bc228819a8587053c07c83248547104c1a981a502da322a148c29110990846108858c8523069c427800f801e20aa12cc0c304b20a8c03741a7802a000c42041a388f6068c0d381ac824703040908403052a048c0df4285881a0a42133c4a50c2210fc5c2422b83de1a8a100c4030459017612c82a300ba028a091c2eb033a01ba08cc403034608aa058c16300c20464100858f04ce24b41b980b106660a140608122845b0cd411642c18cfe33ba088c68106360444245421b8f16086a15dc30f05110ae60f0820508620ac421b41db83b6016c05142b7842a2e42158c30d050d0abe32f81bb02a6175a12cc403033a0962151c40303460a8a12cc0c309d20e4202ec05300dd009e12d8259004e017213ec4bd03561052112c49504f906ce43885970cf20e020d4c05901d6197411281fb04ae06cc3ff8251071611ac01a81a8854b058c21a42a3838a0e3a14fc32b04d107de17b84c705ea07dc0514295818204840e540d78182048406b429189ee11aa144c2f503c210da143c191031e01ba142c11902c606fa13ec6130a7e012c21e870284e721041d880cc84db0f8c33a874f0eaa1d9c4408381067e02840ae815f193a177a00cc317061e005c427843f047609ac0f6801904aa15ca00cc23b048e181c00c894084d7091c064896713dd099642083b110390956102843684a714a429d81ed0d4d093626380c109e108be1f48d9b05ee1352116c0c304da03f40b78394845705640dd422182a6190a0bec17d0b7108760be8254843305f410c421782fa0872106c17d0a6d082e0be825280bb05f402e417782fa05da0bcc17d02f106a60d48830834b0694418420984d620c20fcc1f91061014e029883080b3016441840eb81d620c2103c2091061080e1018830840b081441841ff8ad620c20f8c39d106107be1de883083db0edc41841e1875e20c206cc0d91061016e02d883083b715a4418416f82de20c20c9c193106106360c6883082db05b441841d98d52105a0e7c6a90b4d072e3608858837f1b1442c41bb8d8621620d6c6c710b106ae22c8858834f18cc42c41a3881221620cec40b10b106462008858831f0ffc42c41898b3621620c1c59f10b105d61fb885882c70ff442c41598c6221620a9c62f10b1051635f8858825b1a0c42c41218cc2216208cc66310b1007633b801c82230e7c0c84109848e06ea083c4670581034629d80d0818f0c7c063405f8cee017a082c653024100a60fa802881fb0cd415c40f192620aea076c65108e212dc5ad40e585ae2ad2070c54908ed036e20f885881ab031405a8870809306140c580490b2d01f618f83e3102a1dac0ee83af0266046c418854900f9034e6de84fd03ce36c204ac8e10ece0c6404a40d1817a07940c5404d845e12ec1bc804c818f0f341ad404f80d20adc027822504ad02fe1ad82cf017d030e0f688308183107442c40b3861e0292058c6591455026e05d80c3013620c2022cd3b108100a60ee81010365005601481590416215c1578831016602b4073884f002a21340d081010a8e27b43d687ab1102205450d8a4b0c0e0a7a00ac02902b2215c10582af106202cc073884f0a8e02b4195801510861064000885903f60114424831f0cde02c41c18851097a10742b284f10cb6045c06a8c3708210116195822b04da1a1c0e7828b072a181c02281571436062439687e0816700a410581088053377c01482a5109900a60148ddf03ea0d3a058c66f087e151c0f582d118b62ce44d3880f10321824307876711221f443ca8999183232940ad86de8053000442c80150ca6196459881ff03f600fc13d802904d1028e0d5883080db14a4099405f8c161ce202acd1d100e29ea028c83103e20692026c22f1992028c1a38342808f) (q (ReplayFast.packedGroup 6 0x9ec026865e80970c5c4d4403f807e095442b81f10c220a4c5a188488093064410d8286808f0184107809e807f08140f6843105620952003c007109900c60dd83cb036500ae658843f0f621eb43968881158e176c15980d08023012c24a8480800f0044023802b0006001c0f5808d10ae184466a85411036205440c877d0dda1f6c3e88031105604bc65280650bba176c00f82448063215c3088cd5102a1f6c018884f01ce28d410e83291a420d3a018c61114fa3352003c09d002200c442780e7191a001c17e89bf00ba012401f81c0809328d400288c9005601240a6834f0ca606fc4e483128093322c1a28083021e070c0554031800600444648005146a0e944248047005607ac29d804900c601c40a6834f0ca62cc40dd81bf007e056418989c9006101c611e8939094612940388090806312ec00188c9146a011c03d80890a0604840dd81bf02b2054c0c484eb09da01bc235814b010a2574048814d069e00c459740919192093c1a282ae811300140aa8151042e01ac044834f053e09ea044c0f9047a322c09e811310a101ee61185030242060c0df406380f601764df81d100c609c413b805c809314ec0568ddf01be088c3d887ad0e5a22041128a1b0c16012203dc047000612ec51a83a500f600fc5988279069d01ee002887300c6085c208814b02aa0b9c281888704f5018e0e881c70295001e07380031192001451a83a500f6187461d89c7089a001c67180630ca618dc13482e7037501ee464808880eb232434f85671ad21284110405d91920d3c3298b31007e052c13d89310c7606ea008c0111056011c015800300ea215c02e808c80eb210403a884f019a05f40668247011a21f43aa88810e9e22443d9888d1192177463882250142181c34f8d6902a601ec32781210c0a21441c38a0b035a097c2bc8b531a9901ee0dd81cb079606743e3836501f230aa03ac08d10820c5c135404780ea011c4268011105600ac420824700ea232404681d30eaa220403d81ff1b361a7c3038c3b04c6026203dc08d03a61d54440807a80eb213404e885700562134046800300ba28d42098849079a0c7c337861110ce203c3b3837f102a1f6c03a82a10bb901d6046805d146a104c42483cd063e19bc3088867101e1d9c1bf8281050609fc40a87db10361df411f8819084607cc0ef86e50bba092415386d502c223f429e8495087a1bfa02ec84103a60c5c43485210ef2205429e852d186215ba015c0030056213402e823b03f60664464808d000a21041558237109201d442780898d3e159c6b481530c8612840348873037606b4090836480eb07ac29d8a7b01921d3c3ab8869111a1ba43bc80c7037a062c4aa826102b601d443140718242214202ec8c9014900ee2838b5a805721340088857109a000c060884f0076183c304800d1082023418b802b0a8214b4347878f00e20174407881b11a215ec43e40718c1e182418b8865026a21ec0f482cc80bb1dfc3bb875d17b202fc2108747079a01c44248259018606a43d2402b8076183c304800d108202340fd805d101e206c40c888d0efa234439687d110fa21ec11e824b048600ac0f5811d1602035409f849700ea02c202ec60f0c1202345f2808900ba268409a824301a901765f287770f9a2f6402e8b008113252c4248be50c1e1824303808d0402030c044823d059a095c0488059001502265f2877f062e04d43bb875d0f9a2f6405f842100bb32943a3403b801a21040468195047a092c121803b0d32203c40d8819111a1df446887d110f600ac0f585bd01d100ee00688410486092c11e808d1056150401d880f10362234468802b10f500ee2a08d9b0a52219c0448849021a08040618091001606a402e402b801a2104046882b03f6033c04880930f8e0f3442482010186002c02c81a904ae00ac12c863d0075030600680bd908202f404640bf883602fa05ec539087e17b459c8bb50c12183c1668424816316cc0c340a7919235a41b281530395011e0f788c90456011c35040a5841201e635086a3008f011c61d405d80ba00ae10182588007005c0018856801f040409340038056003c00181ad00f205642c7408f817a151c21f8b3280f30c3c21a400f800600ac04683cb02ea064414388490f1601c418f8079011e214415b80a5001e0774506866f0eba1d7c3b480a706fe152409140a580860a24420872b100e04aa047c0711092023415b80a5001e077404780d7109d023e308831f0cde02f42a380a70d2e1eac407876706fe0a0c221808e801f212418f866f1082082c32a8d57001e1d3c434884f111a1d9c40a835b06fe246c4eb80b0814b0a240528840816308a416a86090025029603880a5098e0bdc2a940a582520c7c337884f0ae610fc57b8b87135e121c3a7875710d203fc3ae8767114620541ad837f05de275c16a8c4a80f3000c0ba88490cde0a1c10a81910f16001441580a500f2214404f83e9109e129421f80b10286151c42089a50c220772058c4a5011a000c0ba8849063e19bc0c8878b00860a243088841048e0e5a03cc00300560a1c25e82108057000c0d5878b005602c4152402b800604dc0158579018206ac3c5816300f219bc428816718ca213c06d837d02f2023418f8129024a05ac1568435191613445fa845104ba066c13d84a3028e36ea0b5c841041629e414e41678006) (ReplayFast.packedGroup 6 0x1e6c17485e50c52078a00fc29d17b6065a00ec0070006010c07982d9032d006625884c70031006e6ab804280330bdc17a81f70102145c28880ed17550056001884f002a20ac00c808d007221440028001109a001c284801b108207740fa81050695006e427843f0006023400c8539002a19a419c8573062e27b459a87a70f62182430780771172234425382cd0095006642b80070006000442680e3002a0014080823b051a0664026823d04ae123c55b86a0802b00644278007002a02f200cc08d10ae001c0018001109a038c08080151082006414683dd020e00dc14b8303041e259401340118a9210f44c240078056006c011801f0006001c017884f005219a43088011011a00b40128849063e0f8c03e801d0fb61e5c2ee85db048210e421e81e3015221443b38057101e01b2017c0230006006c3348611011e00ae00880290576001a011c0291056001c00882130056008c427402b8022001c05981e10036000c308854714fa04ca014c3110005008e1f480e702aa039c6468dc08037004400bc01710ad0046001801b0046254c40d872d101e23843b38011105631442a081e500022134003808d0052213c016839910920f8c05785ab005e0cfc0c580b90dae025c0b940298006006c0118011105619a4308808e8047001c0018001109a078400d86690c2200b44278115102a1f6c0f0802d0066213a00dc0110006001c42b8001109a0ec400d8005061e0c1c2178111038e0764035821880372ae403c867d1b650046046801110ae000c000884d000e000c3088c5b109e00b40738c8d0732212409d885109fa3212008c12900060004426800706720992003c003000e006c42040079082215c0018001109a008c004839f10920c6433a884f002e001c04683e3002220ac05d806703ca20243a787570ece08c4374811b005e0e04141818b02be14fc01e878e8023000c04683e310820c6433a8017000e091c1368941015a031400886130c1602a43b587db0f2e177c251843909ae13f442884510dee2d4a008c0030cea00742ee87d70fb61d9c1c080a902fe10f4008402390ae005c4208047000d0026066884e800f210402e8841011a000c000884d061e091c00b81ed04aa0334415884f0ae6012c3a787570eaa228c440844715d6001c0f6868100f1001e3b3888d10820c5c1238003109219d41f189a307022c6403b833f161601fa001c02b0006008c00340039082002401d802b000e000c0148005017607942a08843008a1d3c3ab886913b21ba440a8169030a21440ab812100822124201817501e60a640a08119072206fc0e48337031201bc0058db7009d010605d81e50a82061433780af0b16057c07086090db205cc163872e807f06341c6403181d6002a004c029108220ac0188007007600ac001808d000a213c080804903722124004820f1b7a07f42158159035a00fc30386430942121423284830a66048425884fd09ea06dc26d403f8cde150434b88150fb631c42ee823d048615043378697101e224444683170b1602b405a803f0dae09743868a0b021500260dc8849109e040421a82870082063c0c883cb0cde150402886090c1e017c43d887f015a08f43f4803f001209a202fc3170e9e1d54446876711021efc1c08c7104be165a028c3170b160144056875d10f226e2018c82b0056001c01881b9109100c6163803a805300ac0188006804707d408081dd056a10dc0ba828701e2021404380290bf6008a01fc049020209ec0208287086a36f40a4815905da09bc32184a1090627f426d403b90ae00ac00380e311920aaa01bc04302020952018c0430202018a015c007006e00ac4248175011500ae015812d00bd00ae01b8003007e20ac0158857011a001c18780650a8218443378697101e05cc034884f03ca206c39680af094620543ed8767102e0c7c02f846708d217bc0a9820d0076007c2ee822502420904018405f806e000c01f882b0056215c0468007061e01942a086110cde1a5c4078173111a01a442781e510361cb405788150fb61bb440b801f0bba08942ed824108721b5c038805f0c4e27f4235850b0a361cbc03981ac80bf22443b3831f00be179c2f281b308aa0d6409c40718946134c26c8507015a13740c2815f0e5d01a6308866f011d01960f08063885e10dc10382868057001c01b88c900c600fc4158339000609cc015884e80c70ec403c4037806e210402ec08d033e215a01bc03f000e1064001805d1082091c415808d003e026c0f28317115a08e448981b50e9e00dc22a888d112205c40c0405d8006001c01f8841048e07b4002804d908203344218019009615cc427825301ed012e420808d0ae6250201fc003000e00fc02582b9044e215c2a08849061e18443378697101e205444887db0bba286c2ed823d109e10e451780e709fa05341dc885100160e8c505404b807e001c1d88049809210bc17d8430808f091c29d826b0c9224e201fc841000e000c046830f007e011c42b8611052615043eb87db0f66205434b86450cde21240ba88b5139a01bc0ac8119035a04842bc8d4d10a1011e4208003062e001c187803f04d6213c03082471192033407a804b0bba181c03a82c10d3e01a410789cd008211ac0a9804d09ba011c05384cf0c9e1fa4302800901dd0136020806b109e1eec428812101a613f411a85d50756))) (q (q (ReplayFast.packedGroup 4 0x22842c5874f0c12183c3b38013011900360018675000e00340478003000221340038607003d004e18c80030cea001c1f1805502360b54009401f83ea04040ee82b501e210da009c229002500463078010803b1a2407e401b81b200c200cc22d05161a2c344805b08d5003e0018311002e003c0468007006e06840dc8849063e21040fd8213086a0f2c00183e9010219a400c885108a2006c3eb880f18e2007429486970c12183c00f8a0b06c61f9407c8793029e078c11181e6803f0c7c130825f00262d4c500401d87d2000c28b81d517e2073a00dc451063e000c33480070ece224445c89ad1416179425684ab0bea098412f80e502123274062891280330fa41098081000e07ec21a81b900c2000c16d8db708d6006400d8d3509e233b408b81d88037001c00181d508e2076417582be8033020406e400f800e005c0468005028a210418b882b0006001c0fd86690976003c428801b0032355c05d874f0eae1d54446876711721ba44408c71003a21240e68d0b0042075c1c6829b02ae0f3a00ec3e31346347400e838080370c5c0018669000e010c079801b017621243a7875502ca0f8c4468767110219543df838118e2007607d825f02be032a007c317000619a4003810308a22fd464a825f003a007c00783cb0e5606bc3b0874f0fae) (ReplayFast.packedGroup 3 0x22009c0030622001c0dc400d80060c4400381448017000c188800b0002001c00a81ff0519002e0028857108600040018007002600340a28841003e040402180190036002c0fc8207002e01bc49d8db7038a05bc1c6400b8202010c005801d04a209d412d805303260c2a00fc84907c604c40d8852d023e0254119880f05c5007600581db006a11aa00bc04303f2081c147893b00de071401f825a802720ac0038036801f12ec006c01500030004007884e8017028c0d2805b00b205b40b7846b003a002a000c0030002213400682f5000e010c162400d801a000c000884d000e0af2006c849002e151c00688410192)) (q (ReplayFast.packedGroup 1 0x3442083170006002c007800110ae19a44f4880f10361d9c47088d11aae20ac009884907c602dc08d817b05520e04314815d021200443f9400981c6) (ReplayFast.packedGroup 0 0xa000400a884300060c4400780070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295635 : (runProg 6 (evenMask 217) (s2295635,get4 s2295635 0) p2295635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2295635 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,Z794,Z1589,(R u101 Z2745 101)⟩,⟨(R u7 Z343 7),Z1028,Z1931,(R u121 Z3138 121)⟩,⟨Z500,(R u84 Z1219 84),Z2262,Z3390⟩,⟨Z665,(R Z1470 u30 30),Z2389,Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z810,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2795 120)⟩,⟨(R u65 Z418 65),Z1077,(R (R Z2059 u100 100) u103 103),(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z540 u67 67),(R u57 Z1250 57),(R u101 Z2311 101),Z3446⟩,⟨Z699,Z1531,(R Z2430 u103 103),Z3701⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4031 u60 60) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u50 Z871 50),(R u50 (R u36 Z1728 36) 50),(R u120 Z2901 120)⟩,⟨Z455,Z1124,Z2126,(R Z3258 u128 128)⟩,⟨Z576,(R (R Z1313 u30 30) u58 58),Z2345,Z3505⟩,⟨Z728,Z1547,Z2468,Z3746⟩⟩,⟨⟨(R Z298 u69 69),(R u51 Z935 51),(R u37 Z1876 37),(R u121 Z3037 121)⟩,⟨Z479,(R u71 Z1167 71),(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨Z618,(R (R Z1366 u28 28) u59 59),Z2369,Z3577⟩,⟨Z769,Z1565,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1594,(R u50 Z2758 50)⟩,⟨(R u71 Z367 71),Z1050,(R u101 Z1937 101),(R u121 Z3149 121)⟩,⟨(R Z514 u3 3),(R u120 Z1223 120),(R (R Z2275 u100 100) u124 124),Z3424⟩,⟨(R Z677 u30 30),Z1476,(R Z2404 u39 39),Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z823 1),Z1634,(R u51 Z2817 51)⟩,⟨(R u65 Z430 65),Z1083,(R u57 Z2074 57),Z3211⟩,⟨Z546,(R u121 Z1268 121),Z2329,Z3454⟩,⟨Z703,Z1535,Z2435,Z3708⟩⟩,⟨⟨⟨Z264,(R (R Z4062 u60 60) u124 124),Z264,Z264⟩,(R u50 Z883 50),Z1756,(R u57 Z2928 57)⟩,⟨Z459,Z1128,(R Z2142 u58 58),(R Z3262 u128 128)⟩,⟨Z590,Z1331,Z2349,Z3546⟩,⟨(R u71 Z740 71),Z1551,Z2479,Z3757⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z969 u67 67) u115 115),(R u101 Z1901 101),(R u57 Z3106 57)⟩,⟨Z483,(R u71 Z1174 71),(R Z2196 u59 59),Z3337⟩,⟨Z628,Z1381,Z2373,Z3591⟩,⟨Z773,Z1571,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z802,Z1600,(R u50 Z2771 50)⟩,⟨Z387,Z1058,Z1957,(R (R Z3179 u58 58) u64 64)⟩,⟨Z522,(R u120 (R u84 Z1227 84) 120),(R u37 Z2285 37),Z3432⟩,⟨Z685,Z1496,Z2411,Z3666⟩⟩,⟨⟨⟨Z87,(R (R Z3977 u60 60) u124 124),Z87,Z87⟩,(R u65 Z847 65),(R (R Z1655 u92 92) u128 128),(R u120 Z2841 120)⟩,⟨Z443,Z1092,(R u121 Z2093 121),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z567 u28 28),(R u121 Z1276 121),Z2335,Z3469⟩,⟨(R u7 Z713 7),Z1539,(R (R Z2458 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨Z286,(R (R Z4144 u60 60) u124 124),Z286,Z286⟩,Z895,(R u51 (R u36 Z1773 36) 51),(R u121 Z2937 121)⟩,⟨Z467,(R u7 Z1137 7),Z2161,Z3319⟩,⟨(R Z596 u92 92),(R Z1339 u122 122),Z2358,Z3564⟩,⟨(R u71 Z748 71),Z1556,(R Z2486 u128 128),Z3762⟩⟩,⟨⟨Z334,(R u84 Z1002 84),(R u37 Z1907 37),(R u57 Z3116 57)⟩,⟨Z487,Z1184,(R Z2218 u99 99),Z3351⟩,⟨Z638,(R Z1388 u92 92),Z2377,Z3610⟩,⟨Z777,Z1580,(R u37 Z2703 37),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,Z1606,(R u120 Z2783 120)⟩,⟨(R u1 Z398 1),(R Z1072 u69 69),(R (R Z2035 u39 39) u56 56),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z529,(R u57 Z1242 57),Z2299,Z3437⟩,⟨Z695,Z1527,Z2418,Z3675⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4010,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u65 Z856 65),Z1712,(R u120 Z2888 120)⟩,⟨Z451,Z1111,(R u121 Z2106 121),Z3251⟩,⟨(R (R Z571 u28 28) u44 44),Z1288,Z2341,Z3486⟩,⟨(R u7 Z720 7),Z1543,Z2462,Z3721⟩⟩,⟨⟨⟨Z290,(R (R Z4166 u60 60) u124 124),Z290,Z290⟩,Z907,(R u36 Z1831 36),(R u121 Z2941 121)⟩,⟨Z473,(R u7 Z1146 7),(R Z2168 u122 122),Z3324⟩,⟨Z600,Z1358,Z2365,Z3570⟩,⟨Z759,Z1560,(R u50 Z2560 50),Z3776⟩⟩,⟨⟨(R u7 Z339 7),(R u116 (R u84 Z1012 84) 116),(R u37 Z1911 37),(R u57 Z3124 57)⟩,⟨Z493,Z1210,(R Z2222 u99 99),Z3384⟩,⟨(R Z649 u69 69),(R Z1392 u92 92),Z2382,Z3616⟩,⟨Z787,Z1584,(R u101 Z2732 101),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3840,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1590,(R u101 Z2746 101)⟩,⟨(R u7 Z344 7),Z1032,(R u101 Z1932 101),(R u121 Z3142 121)⟩,⟨Z503,(R u84 Z1220 84),(R (R Z2270 u100 100) u124 124),Z3403⟩,⟨(R Z673 u30 30),(R Z1471 u30 30),Z2392,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,Z811,(R (R Z1630 u30 30) u64 64),Z2799⟩,⟨(R u65 Z421 65),Z1079,Z2064,(R (R Z3207 u122 122) u128 128)⟩,⟨(R Z541 u67 67),(R u57 Z1251 57),(R u101 Z2316 101),Z3449⟩,⟨Z700,Z1532,(R Z2432 u103 103),Z3703⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4047 u60 60) u124 124),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u50 Z873 50),(R u50 Z1729 50),(R (R u120 Z2909 120) u128 128)⟩,⟨Z456,Z1125,(R (R Z2138 u44 44) u58 58),(R Z3259 u128 128)⟩,⟨Z577,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2346,Z3521⟩,⟨(R u71 Z733 71),Z1548,Z2472,Z3752⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z938 u3 3) u20 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3038 121)⟩,⟨Z480,(R u71 Z1169 71),(R (R Z2193 u44 44) u59 59),Z3333⟩,⟨(R Z621 u5 5),(R Z1367 u59 59),Z2370,Z3578⟩,⟨Z770,Z1566,(R u51 Z2613 51),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3866,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z799,Z1595,(R u50 Z2760 50)⟩,⟨(R u71 Z368 71),Z1051,(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨(R Z515 u3 3),(R u120 Z1224 120),Z2276,Z3425⟩,⟨(R Z678 u30 30),Z1490,(R Z2406 u39 39),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3957 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z833 u49 49),Z1635,(R u51 Z2824 51)⟩,⟨Z436,Z1086,(R u57 Z2076 57),Z3225⟩,⟨Z547,(R u121 Z1270 121),Z2330,Z3456⟩,⟨Z704,Z1536,Z2439,Z3710⟩⟩,⟨⟨⟨Z267,Z4063,Z267,Z267⟩,(R u50 Z884 50),(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨Z460,Z1129,(R (R Z2143 u44 44) u58 58),Z3263⟩,⟨(R Z593 u92 92),(R (R Z1336 u92 92) u122 122),Z2351,Z3547⟩,⟨(R u71 Z742 71),Z1553,(R Z2482 u128 128),Z3758⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z997 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3110 57)⟩,⟨Z484,(R u71 Z1175 71),Z2197,Z3338⟩,⟨Z629,Z1384,Z2374,Z3593⟩,⟨Z774,Z1572,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,Z1603,(R u50 Z2772 50)⟩,⟨(R u1 Z389 1),Z1060,Z2011,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z523,(R u120 Z1228 120),(R u37 Z2290 37),Z3433⟩,⟨Z687,Z1497,Z2412,Z3668⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R u65 Z849 65),(R Z1656 u128 128),Z2847⟩,⟨Z444,Z1095,(R u121 Z2096 121),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z568 u44 44),(R u121 Z1277 121),Z2336,Z3471⟩,⟨(R u7 Z714 7),Z1540,(R Z2459 u64 64),Z3716⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,(R u84 Z901 84),(R u36 Z1819 36),(R u121 Z2938 121)⟩,⟨Z469,(R u7 Z1139 7),(R Z2164 u122 122),Z3321⟩,⟨(R Z597 u92 92),(R (R Z1340 u92 92) u122 122),Z2359,Z3566⟩,⟨(R u71 Z749 71),Z1557,(R Z2487 u128 128),Z3763⟩⟩,⟨⟨(R u7 Z335 7),(R u116 (R u84 Z1003 84) 116),(R u37 Z1908 37),(R u57 Z3117 57)⟩,⟨Z488,Z1196,Z2219,Z3373⟩,⟨Z644,(R Z1389 u92 92),Z2378,Z3613⟩,⟨Z778,Z1581,(R u37 Z2710 37),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z807,Z1614,Z2788⟩,⟨(R u1 Z402 1),(R Z1073 u69 69),(R u120 Z2051 120),Z3193⟩,⟨Z531,(R u57 Z1244 57),(R u101 Z2304 101),Z3439⟩,⟨Z696,Z1528,Z2420,Z3677⟩⟩,⟨⟨⟨Z178,(R (R Z4014 u60 60) u124 124),Z178,Z178⟩,Z859,(R u36 Z1723 36),(R u120 (R u116 Z2892 116) 120)⟩,⟨Z452,Z1119,Z2117,Z3252⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2342,Z3500⟩,⟨(R u7 Z722 7),Z1544,Z2463,Z3722⟩⟩,⟨⟨Z293,(R Z915 u114 114),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2942 121)⟩,⟨Z476,(R u7 Z1148 7),(R Z2169 u122 122),Z3325⟩,⟨Z602,(R (R Z1363 u28 28) u59 59),Z2366,Z3572⟩,⟨Z761,Z1562,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3778⟩⟩,⟨⟨(R u7 Z340 7),(R (R u84 Z1017 84) u92 92),(R u37 Z1912 37),(R u121 Z3132 121)⟩,⟨Z496,(R u84 Z1213 84),Z2250,Z3385⟩,⟨(R Z651 u69 69),Z1393,Z2383,Z3618⟩,⟨Z788,Z1585,(R u101 Z2736 101),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1591,Z2748⟩,⟨(R u71 Z362 71),Z1038,(R u101 Z1933 101),(R u121 Z3143 121)⟩,⟨Z509,(R u120 (R u84 Z1221 84) 120),(R (R Z2273 u100 100) u124 124),Z3412⟩,⟨(R Z675 u30 30),(R Z1472 u30 30),Z2394,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),(R Z2804 u114 114)⟩,⟨(R u65 Z422 65),Z1080,(R u57 Z2067 57),(R Z3209 u122 122)⟩,⟨(R Z544 u67 67),(R u57 Z1253 57),(R u101 Z2317 101),Z3451⟩,⟨Z701,Z1533,(R Z2433 u103 103),Z3706⟩⟩,⟨⟨⟨Z247,Z4057,Z247,Z247⟩,Z881,(R u50 Z1731 50),(R u57 Z2924 57)⟩,⟨Z457,Z1126,(R (R Z2140 u44 44) u58 58),(R Z3260 u128 128)⟩,⟨Z579,Z1319,Z2347,Z3524⟩,⟨(R u71 Z736 71),Z1549,Z2474,Z3754⟩⟩,⟨⟨(R u7 Z314 7),(R u84 Z945 84),(R u101 Z1891 101),(R u121 Z3041 121)⟩,⟨Z481,(R u71 Z1171 71),(R (R Z2194 u44 44) u59 59),Z3334⟩,⟨(R Z625 u5 5),Z1378,Z2371,Z3579⟩,⟨Z771,Z1568,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z800,Z1597,Z2762⟩,⟨(R u71 Z369 71),Z1054,(R u101 Z1939 101),Z3158⟩,⟨(R Z519 u3 3),(R u84 Z1225 84),(R u37 Z2278 37),Z3427⟩,⟨Z680,Z1494,(R Z2408 u39 39),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3963,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z843 65),(R Z1653 u92 92),(R (R Z2830 u39 39) u56 56)⟩,⟨Z440,Z1088,(R u57 Z2080 57),Z3231⟩,⟨Z548,(R u121 Z1271 121),Z2332,Z3458⟩,⟨Z705,Z1537,(R (R Z2456 u44 44) u64 64),Z3712⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4076 u60 60) u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z891 84),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u121 Z2935 121)⟩,⟨Z461,(R u7 Z1132 7),Z2154,Z3317⟩,⟨Z594,(R (R Z1337 u92 92) u122 122),Z2353,Z3550⟩,⟨(R u71 Z745 71),Z1554,(R Z2484 u128 128),Z3759⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z999 84),Z1905,(R u57 Z3111 57)⟩,⟨Z485,Z1177,Z2203,Z3339⟩,⟨Z631,Z1385,Z2375,Z3596⟩,⟨Z775,Z1577,(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,Z804,Z1604,Z2773⟩,⟨(R u1 Z392 1),Z1067,(R u36 Z2022 36),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z525,Z1235,(R u37 Z2291 37),Z3434⟩,⟨Z688,Z1498,Z2414,Z3670⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4001,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u65 Z851 65),(R (R Z1657 u92 92) u128 128),(R (R Z2858 u103 103) u115 115)⟩,⟨Z446,Z1103,(R u121 Z2100 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z569 u28 28) u44 44),(R u121 Z1279 121),Z2339,Z3477⟩,⟨(R u7 Z716 7),Z1541,(R (R Z2460 u44 44) u64 64),Z3718⟩⟩,⟨⟨⟨Z288,(R (R Z4150 u60 60) u124 124),Z288,Z288⟩,(R u84 Z902 84),(R u36 Z1822 36),(R u121 Z2939 121)⟩,⟨Z470,(R u7 Z1141 7),(R Z2166 u122 122),Z3322⟩,⟨(R Z598 u92 92),Z1341,Z2361,Z3568⟩,⟨(R u71 Z751 71),Z1558,(R u121 Z2532 121),Z3764⟩⟩,⟨⟨(R u7 Z337 7),(R u116 (R u84 Z1006 84) 116),(R u37 Z1909 37),(R u57 Z3118 57)⟩,⟨Z489,(R (R Z1205 u20 20) u56 56),(R Z2220 u99 99),Z3375⟩,⟨(R Z646 u69 69),(R Z1390 u92 92),Z2379,Z3614⟩,⟨Z780,Z1582,(R u37 Z2716 37),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,Z808,(R (R Z1627 u28 28) u30 30),(R u120 Z2793 120)⟩,⟨Z410,(R Z1075 u69 69),(R u120 Z2053 120),Z3204⟩,⟨Z535,(R u57 Z1245 57),(R u101 Z2307 101),Z3443⟩,⟨Z697,Z1529,Z2424,Z3689⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4016,(R u84 Z179 84),(R u84 Z179 84)⟩,Z864,(R u50 (R u36 Z1724 36) 50),(R u120 (R u116 Z2897 116) 120)⟩,⟨Z453,Z1121,Z2122,Z3255⟩,⟨Z573,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2343,Z3501⟩,⟨(R u7 Z723 7),Z1545,Z2465,Z3724⟩⟩,⟨⟨(R Z295 u69 69),Z917,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2944 121)⟩,⟨Z477,(R u71 Z1158 71),Z2170,Z3327⟩,⟨Z605,(R (R Z1364 u28 28) u59 59),Z2367,Z3574⟩,⟨Z764,Z1563,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3780⟩⟩,⟨⟨(R u7 Z341 7),Z1023,(R u37 Z1913 37),(R u121 Z3136 121)⟩,⟨Z497,(R u120 (R u84 Z1215 84) 120),Z2253,Z3386⟩,⟨Z652,Z1447,Z2385,Z3619⟩,⟨Z790,Z1586,(R u101 Z2738 101),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1592,Z2753⟩,⟨(R u71 Z365 71),(R Z1046 u5 5),(R u101 Z1936 101),(R u121 Z3144 121)⟩,⟨Z512,Z1222,(R (R Z2274 u100 100) u124 124),Z3413⟩,⟨(R Z676 u30 30),Z1475,Z2401,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z817 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2806⟩,⟨(R u65 Z424 65),Z1082,(R u57 Z2070 57),(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z545 u67 67),(R u121 Z1265 121),Z2325,Z3452⟩,⟨Z702,Z1534,(R Z2434 u103 103),Z3707⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,(R u50 Z882 50),(R u50 Z1732 50),(R u57 Z2925 57)⟩,⟨Z458,Z1127,(R (R Z2141 u44 44) u58 58),(R Z3261 u128 128)⟩,⟨Z583,Z1322,Z2348,Z3545⟩,⟨(R u71 Z739 71),Z1550,Z2476,Z3756⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u84 Z948 84),(R u101 Z1892 101),Z3105⟩,⟨Z482,(R u71 Z1172 71),(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨Z626,Z1379,Z2372,Z3589⟩,⟨Z772,Z1569,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,Z1598,(R u50 Z2770 50)⟩,⟨Z386,Z1056,(R u101 Z1940 101),Z3166⟩,⟨Z520,(R u120 (R u84 Z1226 84) 120),(R u37 Z2281 37),Z3430⟩,⟨Z681,Z1495,Z2409,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z845 65),(R (R Z1654 u92 92) u128 128),(R u120 Z2834 120)⟩,⟨Z441,Z1089,(R Z2086 u33 33),(R (R Z3232 u59 59) u64 64)⟩,⟨Z551,(R u121 Z1274 121),Z2333,Z3467⟩,⟨(R u7 Z710 7),Z1538,(R Z2457 u44 44),Z3713⟩⟩,⟨⟨⟨Z285,(R (R Z4137 u60 60) u124 124),Z285,Z285⟩,(R u84 Z892 84),(R (R (R Z1762 u97 97) u100 100) u114 114),(R u121 Z2936 121)⟩,⟨Z462,(R u7 Z1135 7),Z2156,Z3318⟩,⟨(R Z595 u92 92),(R (R Z1338 u92 92) u122 122),Z2356,Z3563⟩,⟨(R u71 Z746 71),Z1555,(R Z2485 u128 128),Z3760⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u116 (R u84 Z1000 84) 116),(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨Z486,Z1182,(R Z2217 u99 99),Z3341⟩,⟨Z635,Z1387,Z2376,Z3609⟩,⟨Z776,Z1579,Z2700,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,Z805,Z1605,(R u120 Z2781 120)⟩,⟨(R u1 Z396 1),(R Z1070 u69 69),(R u36 Z2029 36),(R (R Z3183 u30 30) u58 58)⟩,⟨Z526,(R u57 Z1239 57),(R u37 Z2294 37),Z3436⟩,⟨Z694,Z1499,Z2415,Z3674⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4009,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u65 Z853 65),(R (R Z1658 u92 92) u128 128),(R u120 (R u116 Z2886 116) 120)⟩,⟨Z450,Z1104,(R u121 Z2102 121),(R Z3237 u59 59)⟩,⟨(R (R Z570 u28 28) u44 44),(R u121 Z1280 121),Z2340,Z3479⟩,⟨(R u7 Z719 7),Z1542,(R (R Z2461 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨Z289,(R (R Z4165 u60 60) u124 124),Z289,Z289⟩,(R u84 Z904 84),(R u36 Z1825 36),(R u121 Z2940 121)⟩,⟨Z472,(R u7 Z1145 7),(R Z2167 u122 122),Z3323⟩,⟨Z599,Z1352,Z2362,Z3569⟩,⟨Z758,Z1559,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3775⟩⟩,⟨⟨(R u7 Z338 7),(R u84 Z1008 84),(R u37 Z1910 37),(R u57 Z3123 57)⟩,⟨Z492,(R u84 Z1209 84),(R Z2221 u99 99),Z3382⟩,⟨(R Z647 u69 69),(R Z1391 u92 92),Z2381,Z3615⟩,⟨Z785,Z1583,(R Z2722 u49 49),Z3823⟩⟩⟩,⟨⟨⟨⟨Z61,Z3881,Z61,Z61⟩,Z809,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2794 120)⟩,⟨(R u65 Z415 65),Z1076,(R u120 Z2057 120),(R (R Z3205 u122 122) u128 128)⟩,⟨Z538,(R u57 Z1248 57),(R u101 Z2310 101),Z3445⟩,⟨Z698,Z1530,Z2427,Z3690⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4026,(R u84 Z181 84),(R u84 Z181 84)⟩,Z869,(R u50 (R u36 Z1726 36) 50),(R u120 (R u116 Z2898 116) 120)⟩,⟨Z454,Z1123,Z2124,Z3257⟩,⟨Z574,(R (R Z1312 u28 28) u58 58),Z2344,Z3503⟩,⟨(R u7 Z725 7),Z1546,Z2466,Z3733⟩⟩,⟨⟨(R Z296 u69 69),(R u51 Z932 51),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R u121 Z2945 121) u122 122)⟩,⟨Z478,(R u71 Z1163 71),Z2183,Z3328⟩,⟨Z609,(R (R Z1365 u28 28) u59 59),Z2368,Z3575⟩,⟨Z768,Z1564,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3782⟩⟩,⟨⟨(R u7 Z342 7),Z1025,(R u37 Z1915 37),(R u121 Z3137 121)⟩,⟨Z499,(R u120 Z1217 120),Z2256,Z3388⟩,⟨Z659,(R Z1469 u30 30),Z2388,Z3620⟩,⟨Z791,Z1588,(R u101 Z2742 101),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295635 ok2295635)
