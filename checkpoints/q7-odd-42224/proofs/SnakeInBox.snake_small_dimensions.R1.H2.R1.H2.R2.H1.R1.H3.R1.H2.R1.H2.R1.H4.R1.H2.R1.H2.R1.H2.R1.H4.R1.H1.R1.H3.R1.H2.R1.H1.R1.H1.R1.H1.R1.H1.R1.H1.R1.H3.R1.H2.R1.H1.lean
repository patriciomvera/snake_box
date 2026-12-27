import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105565599039546) (lf 286739) (lf 286739)) (lf 8707709976289488437388) (lf 990910679573102740) (lf 3326221)) (node (node (lf 11879587985) (lf 2031844) (lf 11879587985) (lf 11879587985)) (lf 169328347742228) (lf 1843297) (lf 3547567)) (node (lf 2214846487) (lf 140200551866527) (lf 1958123) (lf 3424627)) (node (lf 99517413499043) (lf 1925339) (lf 1085497268139327664) (lf 15302066200))) (node (node (node (lf 1122439) (lf 138551351017536) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 1117012018828214424) (lf 3522841)) (node (lf 10182981044251920580612) (lf 104465886920854) (lf 1876131) (lf 3342667)) (node (lf 53328528793625) (lf 106115624304800) (lf 139104127639725) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 8523833435) (lf 126455112319016))) (node (node (node (lf 110512261177481) (lf 131954818023496) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526761) (lf 12839492374438441861196) (lf 3522857)) (node (lf 100066162565254) (lf 106115557187757) (lf 1612345848116068390) (lf 3211615)) (node (lf 12953329817) (lf 125358017413317) (lf 62129856897071) (lf 13422362631)) (node (lf 10920940892388331929636) (lf 62128917192721) (lf 139104060407996) (lf 16644407340))) (node (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 8855234388183685070992) (lf 16980353237) (lf 3408183)) (node (lf 972861642219094152) (lf 139100905971885) (lf 136905372803301) (lf 3506535)) (node (lf 1351843) (lf 12101532526851584983048) (lf 1974385) (lf 16912449543)) (node (lf 10994520702001000833058) (lf 745555) (lf 3227907) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 123157785346106) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 188022797156374) (lf 3260687)) (node (node (lf 1543675923) (lf 16644882534) (lf 1543675923) (lf 1543675923)) (lf 12148048020) (lf 1585320401457348640) (lf 3227975)) (node (lf 6375596055) (lf 9371810785588751483038) (lf 62129722712109) (lf 3187075)) (node (lf 125905692598437) (lf 7315529805) (lf 203417839091762) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 6376087579) (lf 3326235)) (node (lf 14295670933) (lf 1414197357163462698) (lf 15906709733) (lf 3391829)) (node (lf 53330676293657) (lf 565315) (lf 139104396091597) (lf 10200743943)) (node (lf 127005338443943) (lf 778319) (lf 2072701) (lf 139649252048936))) (node (node (node (lf 900812294115631238) (lf 14227767375) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849705) (lf 15101305051) (lf 3391789)) (node (lf 18143619751945) (lf 12685107381) (lf 1071984270166769830) (lf 3342687)) (node (lf 15101075617) (lf 98531217785703672605851654) (lf 69826438291503) (lf 14227767303)) (node (lf 128104447402149) (lf 132505178579145) (lf 210015244730478) (lf 102266661453876))) (node (node (node (lf 1140957193) (lf 131955623329876) (lf 1140957193) (lf 1140957193)) (lf 3557187619) (lf 69825498701915) (lf 3522871)) (node (lf 1270064574955216914) (lf 106115691405487) (lf 128108474212521) (lf 3285391)) (node (lf 1351717) (lf 119311039013061) (lf 111225344864161882050265136) (lf 92369177608216)) (node (lf 102815948431523) (lf 51132995624981) (lf 3326211) (lf 12214362166)))) (node (node (node (node (lf 2483134469) (lf 138550948364346) (lf 2483134469) (lf 2483134469)) (lf 11142328842871013457958) (lf 136903762026697) (lf 3178773)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 170427993702422) (lf 1013431976714764496) (lf 3457353)) (node (lf 10671579287) (lf 21475369008) (lf 62129722466349) (lf 3416479)) (node (lf 1368103) (lf 6241755149) (lf 16712007896) (lf 102265856147496))) (node (node (node (lf 40133852274697) (lf 2031683) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672361) (lf 53332555817045) (lf 3211559)) (node (lf 30238650343447) (lf 11585104749883086422042) (lf 130307766132933) (lf 3359063)) (node (lf 10625756967207516225552) (lf 46734412161093) (lf 139104127590573) (lf 11543085063)) (node (lf 6715398561535624495238) (lf 1827023) (lf 1711436586065690716) (lf 105564659515436))) (node (node (node (lf 13758505101) (lf 1867983) (lf 13758505101) (lf 13758505101)) (lf 132503030833321) (lf 123709890928845) (lf 3178801)) (node (lf 1261025489527668744) (lf 16980091067) (lf 57731273269289) (lf 3473761)) (node (lf 123708011454609) (lf 1646665) (lf 140203907735783) (lf 1867783)) (node (lf 1044931881915957412) (lf 132505178546321) (lf 17114710238) (lf 12080242740))) (node (node (node (lf 3288604689) (lf 15302656096) (lf 3288604689) (lf 3288604689)) (lf 3691405331) (lf 8523604059) (lf 3522875)) (node (lf 119859250970779) (lf 106115691372703) (lf 136904835670185) (lf 3408241)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 132507192107241) (lf 102264782405656)) (node (lf 1417261) (lf 1531270608053633044) (lf 3482023) (lf 116560447045686)))) (node (node (node (node (lf 73735) (lf 15302393920) (lf 73735) (lf 73735)) (lf 11745452199) (lf 136904298930329) (lf 3408153)) (node (node (lf 29138736029701) (lf 139654889193596) (lf 29138736029701) (lf 29138736029701)) (lf 104465886920854) (lf 1013431976446263456) (lf 3195211)) (node (lf 14966579351) (lf 175926222913568) (lf 139104396091627) (lf 3539325)) (node (lf 56628003282983) (lf 14832738501) (lf 8389615723) (lf 13892911144))) (node (node (node (lf 79791760533807327459983364) (lf 116561655005256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446953) (lf 68725987057749) (lf 3408169)) (node (lf 3691241495) (lf 855787295844155546) (lf 57731273252903) (lf 3490135)) (node (lf 106113677910169) (lf 125907840344261) (lf 62129856929895) (lf 12214255623)) (node (lf 26940786663461) (lf 44535388905489) (lf 16980476092) (lf 123156845821996))) (node (node (node (lf 1187975) (lf 2031695) (lf 1187975) (lf 1187975)) (lf 106114751733905) (lf 15101305037) (lf 3473717)) (node (lf 119307280507017) (lf 12953559213) (lf 136905372803303) (lf 3359079)) (node (lf 2885984291) (lf 44535120437257) (lf 9372026984762366017742) (lf 16107044871)) (node (lf 1044931881915941000) (lf 8855446076609906966672) (lf 140203706269886) (lf 15302295604))) (node (node (node (lf 14026940557) (lf 138553498501216) (lf 14026940557) (lf 14026940557)) (lf 169328347856932) (lf 140202833862815) (lf 3440961)) (node (lf 990895282853200012) (lf 105015911309487) (lf 7315742763) (lf 3506545)) (node (lf 10773096719422698307588) (lf 876611) (lf 1085498367919587536) (lf 10201194520)) (node (lf 6936768500368374268044) (lf 990910679573102740) (lf 3178761) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109963645616186) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 188022797254726) (lf 3162383)) (node (node (lf 14027071633) (lf 16913301628) (lf 14027071633) (lf 14027071633)) (lf 103366241058964) (lf 53332690051105) (lf 3195205)) (node (lf 6375612447) (lf 140200551833775) (lf 16040943787) (lf 3539315)) (node (lf 125905692565667) (lf 128657491869900) (lf 1007699) (lf 126454038577176))) (node (node (node (lf 1237127) (lf 139650862661696) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 1794139) (lf 3195163)) (node (lf 12147957909) (lf 104465886920854) (lf 1925351) (lf 3178833)) (node (lf 53330676293663) (lf 869299194305052832) (lf 139104396091621) (lf 3473791)) (node (lf 88859811120685952352403462) (lf 8707854109071898083468) (lf 8523833403) (lf 131952670539816))) (node (node (node (lf 110512261243017) (lf 16644636744) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 12839492372788973043788) (lf 3195179)) (node (lf 1253401) (lf 12953559227) (lf 13208364209916567142438) (lf 3244383)) (node (lf 15100813465) (lf 125358554316997) (lf 69826572574767) (lf 13422878792)) (node (lf 10920940888539839889416) (lf 101553901283135817486237712) (lf 2089087) (lf 138550008840236))) (node (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 16980353229) (lf 3424567)) (node (lf 972865490711134344) (lf 16980091061) (lf 132506789388457) (lf 3539303)) (node (lf 11476983971) (lf 12101532530700077023240) (lf 62129856946281) (lf 16912539772)) (node (lf 10994736874783114616866) (lf 679955) (lf 3252619) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 15302344762) (lf 2483101701) (lf 2483101701)) (lf 3154468903) (lf 1540282755110715414) (lf 3293455)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 103366241058964) (lf 1585320401457250336) (lf 3375433)) (node (lf 10805829787) (lf 9371806279240076607646) (lf 68726792478765) (lf 3219847)) (node (lf 125906229469349) (lf 6241755205) (lf 16712007896) (lf 94569274638376))) (node (node (node (lf 22541666164741) (lf 1867843) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446959) (lf 14967087323) (lf 3178785)) (node (lf 1237015) (lf 1414197357163462682) (lf 15638241477) (lf 3424597)) (node (lf 53330676293649) (lf 581699) (lf 139104396091565) (lf 10201653272)) (node (lf 127005875314855) (lf 909391) (lf 1711436586065690716) (lf 98967589650476))) (node (node (node (lf 1207006482650996740) (lf 14228774996) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 132504104607919) (lf 139103053766869) (lf 3440941)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 1908841) (lf 3375457)) (node (lf 106113677861009) (lf 113263121064070) (lf 110620845065368920025317422) (lf 14228185172)) (node (lf 97318121824393) (lf 132506252353741) (lf 210015244730462) (lf 105565196386356))) (node (node (node (lf 2214731785) (lf 16644735060) (lf 2214731785) (lf 2214731785)) (lf 3557187603) (lf 8523620447) (lf 3359035)) (node (lf 12550660251) (lf 106115691405471) (lf 136905372803273) (lf 3309935)) (node (lf 24741763391523) (lf 128107668906181) (lf 13577312605488510795824) (lf 94568200896536)) (node (lf 129205167038635) (lf 51132995510293) (lf 3350935) (lf 109963377180726)))) (node (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (lf 11879702699) (lf 119311307448473) (lf 3227925)) (node (node (lf 29138736029715) (lf 139654083887216) (lf 29138736029715) (lf 29138736029715)) (lf 1396146124410372118) (lf 8302034753247350751392) (lf 3490121)) (node (lf 12819095707) (lf 21475368992) (lf 68726792233005) (lf 3441021)) (node (lf 30239321546787) (lf 14027432133) (lf 16712007896) (lf 11274838056))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605713) (lf 68725987057755) (lf 3260711)) (node (lf 2080579607) (lf 855787295844155546) (lf 1062977070777794724) (lf 3408215)) (node (lf 10805829785) (lf 46734143692805) (lf 130307497500845) (lf 11543830572)) (node (lf 8486285992611741450374) (lf 1958095) (lf 1711436586065690716) (lf 109962706092076))) (node (node (node (lf 13758734477) (lf 15435874383) (lf 13758734477) (lf 13758734477)) (lf 106114751766673) (lf 139103322218709) (lf 3375413)) (node (lf 119307280507029) (lf 106115557138605) (lf 62129453998121) (lf 3490145)) (node (lf 8265006124671624741008) (lf 44535120453701) (lf 140203907735727) (lf 1867911)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 17114710206) (lf 13893009460))) (node (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 3959840803) (lf 8523603999) (lf 3350935)) (node (lf 846764701211852940) (lf 140200686117047) (lf 8855486620552901755048) (lf 3441009)) (node (lf 24741763391493) (lf 8560226109437932765320) (lf 132507192107217) (lf 105563317338136)) (node (lf 59926672416811) (lf 1531274456545656852) (lf 3514795) (lf 123157516910646)))) (node (node (node (node (lf 188423) (lf 126456722931776) (lf 188423) (lf 188423)) (lf 16040452267) (lf 136903761928345) (lf 3424537)) (node (lf 46730922074117) (lf 12752183462) (lf 1013430876934635680) (lf 3244363)) (node (lf 14966841503) (lf 106115691421873) (lf 132507057873069) (lf 3359103)) (node (lf 56628540153895) (lf 15906480325) (lf 8389615707) (lf 116559507521576))) (node (node (node (lf 79791760605864921497911300) (lf 123158724870216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695639569) (lf 68725987057741) (lf 3424553)) (node (lf 84022336846697872777953286) (lf 103366643761306) (lf 61029808136231) (lf 3539287)) (node (lf 123705863954585) (lf 125908377215173) (lf 69826572574827) (lf 12214919222)) (node (lf 26940786663433) (lf 62128917192781) (lf 16980345020) (lf 15302230060))) (node (node (node (lf 1302673) (lf 2031823) (lf 1302673) (lf 1302673)) (lf 132504104607913) (lf 16980386013) (lf 3506485)) (node (lf 119307817394325) (lf 139101174472877) (lf 132506789404873) (lf 3408231)) (node (lf 3422855203) (lf 57729259970569) (lf 8855513644349823500462) (lf 16107233392)) (node (lf 32438747504683) (lf 696403) (lf 3162371) (lf 126455917625396))) (node (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 169328347856916) (lf 140202699612319) (lf 3473729)) (node (lf 990895282853150860) (lf 105015911309471) (lf 7449960491) (lf 3539313)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 1085498367919587504) (lf 13892780056)) (node (lf 8707655931444491223180) (lf 120960776315028) (lf 3211529) (lf 16644489270))))) (node (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 3288719403) (lf 188022797254678) (lf 3211535)) (node (node (lf 14027202705) (lf 17047519358) (lf 14027202705) (lf 14027202705)) (lf 12617949348) (lf 1585320401457348688) (lf 3227973)) (node (lf 2080595991) (lf 140200551833759) (lf 1941613) (lf 3252619)) (node (lf 125906229436579) (lf 5436448837) (lf 1007667) (lf 131951596797976))) (node (node (node (lf 1368199) (lf 13422362691) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 6376104027) (lf 3244315)) (node (lf 14295441557) (lf 1531963) (lf 1892515) (lf 3211601)) (node (lf 35736342700049) (lf 106115624206496) (lf 132507057823949) (lf 3506559)) (node (lf 100616656707747) (lf 663631) (lf 8255266875) (lf 16644374568))) (node (node (node (lf 756688309946753158) (lf 138551887888456) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849709) (lf 123709890978005) (lf 3244331)) (node (lf 18143619768341) (lf 139101174472891) (lf 1612349146650951718) (lf 3277151)) (node (lf 12953329809) (lf 1630279) (lf 69826438324327) (lf 1105999)) (node (lf 10920940892388331929608) (lf 101553901350691461298487312) (lf 69827243663455) (lf 139649520484396))) (node (node (node (lf 927837191354318982) (lf 15302557780) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 1826911) (lf 3473719)) (node (lf 972865490711117960) (lf 16980091053) (lf 136904835899593) (lf 3359083)) (node (lf 1368227) (lf 12101532530700077006856) (lf 13577312605488510992464) (lf 17046683655)) (node (lf 10994736881380318601250) (lf 1744981) (lf 3285391) (lf 102266795671606)))) (node (node (node (node (lf 4630585349) (lf 131953878499386) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 136904298930389) (lf 3326223)) (node (node (lf 3422724115) (lf 139653412798566) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 1585320401323032608) (lf 3408201)) (node (lf 10805829783) (lf 1581121) (lf 68727060930637) (lf 3375485)) (node (lf 125906229502117) (lf 7315497029) (lf 2040040) (lf 98967321215016))) (node (node (node (lf 40133852209157) (lf 15435874371) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605737) (lf 122060556427418) (lf 3178789)) (node (lf 30238247673875) (lf 1414197357163397146) (lf 15906676933) (lf 3490133)) (node (lf 10625612834976808763408) (lf 680003) (lf 132507057627309) (lf 11274616839)) (node (lf 127005875298467) (lf 1712335) (lf 208915598884972) (lf 100067101294636))) (node (node (node (lf 1207006484530044932) (lf 15033172047) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 106114751766697) (lf 14832853205) (lf 3457325)) (node (lf 1261021641035644936) (lf 12685107373) (lf 62129454243913) (lf 3408225)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 110621361578709332567638062) (lf 15033171975)) (node (lf 128104984289417) (lf 123709085556881) (lf 210015244632158) (lf 12080144436))) (node (node (node (lf 3288473609) (lf 138552693194836) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 6510338079) (lf 3391803)) (node (lf 14698143899) (lf 140200686117051) (lf 136905372803241) (lf 3342703)) (node (lf 29139809902627) (lf 128106595131529) (lf 13577312605488242360368) (lf 98966247473176)) (node (lf 1053937981860438178) (lf 1531274456545771588) (lf 3416479) (lf 12214460470)))) (node (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 136903762026649) (lf 3211543)) (node (node (lf 46730922074131) (lf 16913465468) (lf 46730922074131) (lf 46730922074131)) (lf 170427993604118) (lf 1013431976714764448) (lf 3539273)) (node (lf 14966579355) (lf 175926222913568) (lf 13429734148749316948012) (lf 3473789)) (node (lf 56627600613411) (lf 14832771277) (lf 16712007896) (lf 109962437656616))) (node (node (node (lf 40134926082057) (lf 17046683715) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446957) (lf 68725718605909) (lf 3326247)) (node (lf 3691192343) (lf 104466222637226) (lf 1892455) (lf 3424599)) (node (lf 12953329823) (lf 11953868503918561476612) (lf 139104127393965) (lf 12080021511)) (node (lf 8486322024707295297670) (lf 1712209) (lf 208915598770268) (lf 11543371820))) (node (node (node (lf 385055) (lf 16107044943) (lf 385055) (lf 385055)) (lf 132504104607917) (lf 15101305045) (lf 3391797)) (node (lf 88520954929289) (lf 12953559221) (lf 136904835916005) (lf 3514795)) (node (lf 1335331) (lf 44535120453641) (lf 140203773485287) (lf 15435874311)) (node (lf 1044928033423917192) (lf 8265082710607389065360) (lf 17114579134) (lf 116560312827956))) (node (node (node (lf 82209907429036952849055752) (lf 131956428636256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 105785658228184424664121374) (lf 3375425)) (node (lf 990879889287708812) (lf 140200686117039) (lf 1925227) (lf 3457393)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 132507192074417) (lf 10201096216)) (node (lf 11068532859376786292772) (lf 121510599237829) (lf 3547567) (lf 15302311990)))) (node (node (node (node (lf 319495) (lf 131954281152576) (lf 319495) (lf 319495)) (lf 12819226791) (lf 1117015867454554312) (lf 3473689)) (node (lf 46732801155093) (lf 12752183446) (lf 1892581) (lf 3260747)) (node (lf 1318945) (lf 869299194305052832) (lf 139104127639781) (lf 3383707)) (node (lf 56628540137507) (lf 13758931085) (lf 8389615675) (lf 123156577386536))) (node (node (node (lf 92919001391241) (lf 15302459464) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 68725718556749) (lf 3457321)) (node (lf 100615985504407) (lf 104466155389082) (lf 1612349146718330950) (lf 3277149)) (node (lf 123708011454623) (lf 125908377247941) (lf 62129856929839) (lf 12483354682)) (node (lf 57727649128485) (lf 62128917192777) (lf 139104060407996) (lf 126455380754476))) (node (node (node (lf 1433745) (lf 16912449615) (lf 1433745) (lf 1433745)) (lf 132503030800529) (lf 139103053717709) (lf 3522869)) (node (lf 720660063086346376) (lf 16980123837) (lf 136904835915977) (lf 3424615)) (node (lf 2886000675) (lf 12101532530700077023300) (lf 9372026984762365821102) (lf 2031623)) (node (lf 32438613270563) (lf 6107603027) (lf 3187075) (lf 131953475846196))) (node (node (node (lf 11879456905) (lf 15436906598) (lf 11879456905) (lf 11879456905)) (lf 1387137825643986964) (lf 1008928926708908190) (lf 3506497)) (node (lf 1302559) (lf 140200551866551) (lf 13355992209000642732074) (lf 3359091)) (node (lf 99517145063587) (lf 1794253) (lf 1085498367919390896) (lf 116558433779736)) (node (lf 8707709976289488486540) (lf 118761551593620) (lf 3227913) (lf 138550679928886))))) (node (node (node (node (node (lf 1327238) (lf 116560715481146) (lf 1327238) (lf 1327238)) (lf 3288719399) (lf 188021991850006) (lf 3244303)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12617949332) (lf 12986944728738600452128) (lf 3211591)) (node (lf 6375596059) (lf 7084410014100092207262) (lf 68727060930667) (lf 3449251)) (node (lf 99517413531813) (lf 6241787981) (lf 679987) (lf 16644243480))) (node (node (node (lf 1630343) (lf 14227767363) (lf 1630343) (lf 1630343)) (lf 35737416622125) (lf 6241869851) (lf 3277083)) (node (lf 117110136316053) (lf 1414162721943142426) (lf 1925283) (lf 3375445)) (node (lf 53328528744465) (lf 106115489988768) (lf 132507057823917) (lf 3539327)) (node (lf 100617059377319) (lf 647239) (lf 8255135803) (lf 138549740404776))) (node (node (node (lf 900803498022609030) (lf 139651399532616) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751783081) (lf 139103322218715) (lf 3309867)) (node (lf 18143619768329) (lf 103916399665325) (lf 15638257831) (lf 3318163)) (node (lf 15100813457) (lf 6912811079) (lf 69826438324271) (lf 1695879)) (node (lf 10920940892388331913224) (lf 123709085556937) (lf 1720444884832075870) (lf 100067638165556))) (node (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 6510338139) (lf 3506487)) (node (lf 1269787) (lf 106115691405495) (lf 136904835899561) (lf 3309933)) (node (lf 1400995) (lf 119311039013063) (lf 13577312605488510992432) (lf 17046757502)) (node (lf 102816082665643) (lf 51132995625029) (lf 3293443) (lf 105565330604086)))) (node (node (node (node (lf 1409392645) (lf 16644522042) (lf 1409392645) (lf 1409392645)) (lf 7449468967) (lf 123709622493337) (lf 3490065)) (node (node (lf 1812127763) (lf 16644964464) (lf 1812127763) (lf 1812127763)) (lf 170427993702438) (lf 123710025179345) (lf 3424585)) (node (lf 12819112095) (lf 175926222913568) (lf 68727060930605) (lf 3391869)) (node (lf 1026915284316102818) (lf 7315628109) (lf 2040024) (lf 100066832859176))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (lf 26941055115281) (lf 1810525) (lf 3227941)) (node (lf 1677910035) (lf 11585104749883086422042) (lf 15369543845) (lf 3539285)) (node (lf 10625756950164884619280) (lf 1613893) (lf 139104127590605) (lf 11275395112)) (node (lf 127005875364007) (lf 1695943) (lf 208915598884956) (lf 102266124582956))) (node (node (node (lf 11611021453) (lf 1867855) (lf 11611021453) (lf 11611021453)) (lf 97318390276241) (lf 16980353243) (lf 3359023)) (node (lf 1261025489527685128) (lf 139100906021037) (lf 62129454243881) (lf 3440993)) (node (lf 123708011454617) (lf 126457663250566) (lf 140203907735787) (lf 15033491552)) (node (lf 792726454291169416) (lf 132506252353737) (lf 140203773386943) (lf 109963242962996))) (node (node (node (lf 5435957257) (lf 139652204838996) (lf 5435957257) (lf 5435957257)) (lf 3691405347) (lf 69825498701855) (lf 3440955)) (node (lf 14698373275) (lf 106115691372719) (lf 132506789159081) (lf 3375473)) (node (lf 29140078338083) (lf 8560262142083443769540) (lf 13577312604388730732592) (lf 100065759117336)) (node (lf 1053944579064422562) (lf 1531274456545771540) (lf 3449251) (lf 13893025846)))) (node (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 136904298930377) (lf 3375385)) (node (node (lf 46732801122323) (lf 17047683198) (lf 46732801122323) (lf 46732801122323)) (lf 105015642742935) (lf 1013431976714698912) (lf 3162443)) (node (lf 12819095703) (lf 175926222913568) (lf 132507057873125) (lf 3506557)) (node (lf 30239724216359) (lf 15906513101) (lf 8523849851) (lf 11274936360))) (node (node (node (lf 79790579942186610048679940) (lf 13422420040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416572945) (lf 53332555767885) (lf 3375401)) (node (lf 3691175955) (lf 104466222637210) (lf 61029942616135) (lf 3473751)) (node (lf 15100813471) (lf 117111747322053) (lf 1957999) (lf 12080701492)) (node (lf 1384489) (lf 53331750395977) (lf 16980476124) (lf 116559775957036))) (node (node (node (lf 9961593105864873607174) (lf 16107823216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833297) (lf 139103322218701) (lf 3424565)) (node (lf 119307817394327) (lf 139101174472885) (lf 128108608659625) (lf 3539297)) (node (lf 2617548835) (lf 57729259986953) (lf 140203773452463) (lf 15436144742)) (node (lf 1044931881915957384) (lf 8855378520966094717072) (lf 140203706269886) (lf 123157382692916))) (node (node (node (lf 11879456909) (lf 16644833376) (lf 11879456909) (lf 11879456909)) (lf 29140480991253) (lf 140202833862875) (lf 3408193)) (node (lf 990895282853200020) (lf 140200686117023) (lf 7449976939) (lf 3482023)) (node (lf 29140078338053) (lf 8560262142083443769480) (lf 132506789224625) (lf 109961363914776)) (node (lf 11068532859376786243596) (lf 120960776315076) (lf 3383707) (lf 126456051843126)))) (node (node (node (node (lf 581639) (lf 16644571200) (lf 581639) (lf 581639)) (lf 16040452263) (lf 1008925627771322520) (lf 3490073)) (node (lf 46732801122309) (lf 12282282134) (lf 1925349) (lf 3293515)) (node (lf 35736342749209) (lf 106115624304816) (lf 130307900350637) (lf 3408255)) (node (lf 56628540203047) (lf 15906611405) (lf 8523833451) (lf 15302197288))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 91882494582086001678942224) (lf 12839366271999406669900) (lf 3506473)) (node (lf 86871620378758) (lf 106115557187765) (lf 1612349146718330918) (lf 3342685)) (node (lf 10805780625) (lf 116561924391109) (lf 69826572574823) (lf 12886007872)) (node (lf 10920688686960707141640) (lf 53331750363153) (lf 139104060407996) (lf 131952938975276))) (node (node (node (lf 1302663) (lf 16913129596) (lf 1302663) (lf 1302663)) (lf 132504104607889) (lf 14832804045) (lf 3359031)) (node (lf 972865490711134356) (lf 12685058221) (lf 136904835915945) (lf 3457383)) (node (lf 11208532131) (lf 12101424440460528091144) (lf 9372022478413690945710) (lf 2031751)) (node (lf 58827831877675) (lf 5704933395) (lf 3195139) (lf 16644472884))) (node (node (node (lf 14026940553) (lf 16107995248) (lf 14026940553) (lf 14026940553)) (lf 1387137825643986964) (lf 1144036915530023070) (lf 3522881)) (node (lf 2214846491) (lf 140200551866543) (lf 16040960235) (lf 3391859)) (node (lf 125905424130211) (lf 1925325) (lf 1085498367650955440) (lf 123155503644696)) (node (lf 8707709974640019669132) (lf 120960574849172) (lf 3178765) (lf 139650191573046))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f6495848c94f7071c53cc31711a3234431d4a77877a04a41b2831711a21a3a53ac3bd09191a6e34d837a8907120c0654a738252032a538c239063129be01a80d094db10642c74a6b813a0fc206ac0d5039d29a6277858094cf069414d4a6582e6071a34ec6bd0bcb0dec2f2869c94c706442604a61832e0a3a52fc21902c607ba52ec11101e1296e36a861e94b30a7c0558a57819629561878a5391a2186a528c2cf03d607fa527c26711e929360cd828e949308d42878a4893c316744f085ac9497135c0e84a498b3a16b44728310948f006c00e829292a716144a94a45825224b42d64a4388960ffa200c453081a1002520c09d05011ac638e86b0947f0b9c15b4a3d829609641924a3b81020192308c0030142176c38486109473060c0034a378a9e14642bc48ff91fe19aa38dc71b0e3a194a51ac8d90e1909261248064946712940034a318aa21742517c25f04960192516c519145128ae1e88064945314a41c146978102085c03245dd8bba1a5c1bd4a278a7e289623585cc94471c2c2ef4a21847a0f042b74a1f8b2e16b250ec7070e25286e29f84cf114528661ed8404942f027413d858707e128562d182a8942716142e54a118e261aae38386aa941f07a415a4a0d8b0a16ba505c9c300ca282607582fb056d270e0f38a08931f270c4c748a18a7e15923bdc77b11421e0234cc69906f5282617c82b4940f14142db4a0585c60a1a180c2ff06020192450c531093e22842df4a038bee19ac15549d583d20aea175c0a513a90ba617482ea940311ac2e549ff848201924fec0a3050d27ee23089f985a216ea4fbc2ff056927d60d382f9053127ce274888093e313ac2c549ef88b616ea4f6c33b080127ae22d89e985c616ea4f3c4f112bd27961e3849a93c70b742dd49e18b96246438649df85ea0bdc03249dd83ae057c0ec49db887212324a2c9450db1276647e83f093af0bf414e49d588c20fea253c4a7070505fe0bf81d493a70b6c2dd49d183020a2a4b2c18112c9170629585c0939f148c460c5b7093e23021cdc39b073216da4e6c18712c9272e3df89c98a4616da4e3c5310b6d27162a885d28cab0a042f6c5ed0ca9270e4d0837506ee0ce41ec49c1914a0a224dfc59d0b5d26de2c185ae931f26dc4c749bd85e60a724ddc1d7128e07624cfc1f7133e16b24dcc4110b211cfe39f88d7103126de1bb8375066e0f624dac14f0832038a4d9c2f30ba526c60d2800685d70bac03249af804a001a4d6c1a7134926ae10a810f00c926a600389a7834a0a7a4d2c2ef0531268e2f8865893430eb41d78376933f1c54326c6f70c991cce39988d70f752676123806493371f6439b88d6933305f4142499784da0a3a4cac2ed0ba9264e20d899189e216424c7c37706ea0e4c1a145ef8bde1b3a4c1c531130526361ed83f09317106c4ae49898a5616e24c3c49d0f05261624e87da93070b6c2dc49818312074a4bfc61512fb1c2c31146498e221922325c64b0cad25ee3ad800692f31d7c003464b8e0e192a492c9250d5125de21783fa92eb1cdc00349738f3e1cbc46b49718a6216e24b7c8ad0ced25b60c4817f12d71ccc00349698e16190a4b3c7810e56235a169c2d305092596170828492c714c42df4961883616524afc4170b212576272859492b7106c209886a92b31d2c425806492af1cfc003473d8e7a001a4aac2d70b7518ce374863292a7246c188490b8a3a242a4a8c4d50b15253e2738594929b2464365494b87320d024a4c1610509251e0af8006928b1c7437749438196197c38e86169283150429c893f80ae0dec302870b0d3124f614d829f022e02fa49dc45507f524e6270858a926f11842dd49358a4616e2499c4650ba924c6270858c925f13542c6492d91ca0c62495c67d0da71b543694929882a1642493c4890e1f1c3c492c7110d99248e47186f09243159c2e3891f92321bba48ec18d0509246e2e48907920e1c6a36ec7070db919a62fa866892331c7438d49178dba1c1c390491581de10b2489c7210cc71c1c3314911880a243e390890d8e0e1ad2485c52f0705242624e883e920f1c7433a49058bea1972481c573092d240632a87110c311bf62c485af0dfa23fe38e870c91fb17cc32d48b785e622da47dc6fd0b1123e6054828a91ef0b24145460d83d2001a100c04f040117ae02b85eb0c1923d60b8827891e700f43bb48f1855216b40f98310916f0bdc12d8065007a22da477c32f07e123b609483128d5b22d438945f38be61ab2475c26704f523a6472831291cf04a418985af11cb19dc471c7110e1d2336466858c91c310542c748df87a6125a46ec71d0db1236e33a88d98e3a197a46bc4a1000d23560c2800691a713b42c648d18e0e19e2467c00300ae177c38586048bdb17b433b830e919b138441e48cb84ce099440182fd0fd5178e00185e18bc61782464c26704f1231e1328278918b099413d467f8bea19fa461c7110d5123062238457070522fe02d805d060d22f6048828a9177000c1bd85e10e0a1a6a45cc4530b6d22de0eb81d902be06d245ac5ef0cad22ce2ce85ac91630f4c12e857e8bd3000c2f585e8915f197c14848ad8e221952455c057047e180c38486509153051c09b8064914f154c2e948a582fa001a451c19b097d228622784630705227e05c846d080a161c148489d86760fda44dc2350621) (q (ReplayFast.packedGroup 6 0xd1c0488497023e049444580f701f6039c0278053075a15841068a31113108362d185c90562083427d80570dd6140a0aac8d90cea199c34f8a5b0f122174419876110da04a418b8237045202d45118a7308da025404d85e702aa178a5a4c26d16922934445895111052d263c4866711b21a7c33a858b169221e424a846514452d260948317047222445a3c4e111052d1637f8b4383020a125a0c60f0c3905560aa86fe966f2cdc323c2e50b75000e001864703c52cfe07880f8966f2cdc59ec9e90f912cde59b826d0b760b8c3d58b3b95322cca59cc4d90b192cde4f4876c94e304a45384b358cda19da45ec16911792cce1168310966309b4555496592ca25e2594c19716512cbe0948a9a965b10a42f04b2b92aa1f9a594c1930d2d2c9e400881112aa1f22367c61b0d9d2c962b78b238c761bca590c5a30b952c7e01a8319163b294c0684b1b89b2162a58cc05b04c129861368a6095d71e5c3c988ce95af20a4426874d119d2a561e9849a916f08ac283893e8e970f4c2c04201859a08023a2c5eb0d911c760bd81a5053e0a6c05e82f900ca00f412781ce8e230994383827b0e1722b433042bd85fa0af2384c26904d6178a15cc0eb05f60ae2159c2fd0569090e160824304a60ba415980648e0f0994148470584ca0a3a28dc1fd0a360e0a381c2f5116d1c063a780068dff1d8c00346f78e56001a37ac73b000d1b963a580068dbf1d4c00346d58ece001a363c72f000d1ae63a180068d331d1c1c146738e8a001a1d7c027000d0d3e1d7834e86970ebc1a5434d875e0d321a4c3a706560d2231ac6730c6918a633986288c0319cc300437b8d8e0dea02bc6c700ad000e36380028c5f1c1431746138e0a184a344c7050d111a0e38586988bbf1c2c2ef46818e161a0a301c7090c05190634086408c171c1c305468f8e0e1a3a303c7110c0d19b6388866c80eb1b5403a469f8daa1ae2349c6d50d251a4637b86f48c9f1bdc36f460f8dee1a4227ec71d09f9084638e82108b131c0c2c4460b8e021622303c6ff0b1113f637284fc86f71a7c1bd42118c9e084203ac60f00e9015e30580568c07180c02b45e78c0e015a001c5e70005294656b8aea8d2f006c54a455d8a4229422a6c26d0521068e00e81a28177006c05d41a1803a06822a5c3ab0a990f0e1d283c28a070eac2a54475875211d219ac329066900ee00c803a8073006401c4037803200da1a4c01f06910f161d283c487670ecc28143d787661a5a024c021009101160108044808f008402343ad875a0f5a1eac3ad07a90f661d683d8817f008c05f40c1804603020d9c0250365156e1d9855a836300940d841b5804a06d22acc3b30ab111fe1d9855c87630ec423f447d876211f22afc3b30abd07b610d81ec962f0bcc1924a2387b602d420246098c12015a30ac0031446185258ac4390b5d2c4e135826902ea178a588c09d11d5177e2ef8002935719b4388871e8ce31a04338466b8e3a19aa040c08113552c3e23b85d48bb7000c0bc85db0e1218b2586c257048a0192585c65311f71c7447d4643812e233a28fc5330a3e0e0a2f0c0e90006178431246238e16188c32180e90002078a548c42b0ba92a3e548827a87430e7c1d081fc943b2a3c2d746d98e3a1b6425e4657943a195a584c023004a0a62505c2cd14152c1e17682b4960b11cc238893e9607119429b85d88c5718ac02b4353890a0d4c2014b01893a1d5a096c057025a18ae30187090c552bfe0c484b295fb14dc2bd430b80ba016c1854afb8aaa174a374c5970b5d1826374860895f314dc2644af784ca293250eca1d137d136e26d85510afd15f62a7851b0af907ae16681eb05692bd613e863d03811976340865d11892bce24e879e95e31fd424e87f695df1d5c0034aed896e100a55dc59715752bae2bf8581073e13fc1c14ae9893a21fa573c49d0f012b96055840495c7127440c4ae185e20bbc0324adf82e21e7a56ec025004e132256dc26511e9267612c899c860b0c0c1828064957b2af440c4ad987b60fba561c30515852b5e1d983ad0afd2b562d7858307d92b4e1ed840695a3143c43f4acf8046001a566c29d0536008c4a34acb893a1fd2564c3bd0add26ee01e89ba958f1274439465f8e3a197c5268ac0958b0a6c0d38065158702f414e4ac190e62afe24e8870957b127440d4abb8cae28742d74503893a127c2af41ed8a0607b255cc17b03d207e255bc3e108ce100a55ac5970b952ace027813f01f52ac638485db00051a1638286848bfb1c142fe46b58d621a2a2f7c5ef0d692abe26088dd0c6d2ab613d88fd91fa0fba2cac4ed0b291a86350837a95572a24554c8db06252a9e04e861e94ab2954067461f8c3e0342552c2650525187e30f86d50cb609ea551c76711ae2212550c3bf06c5284654e8a110b5d1b3e367848c953f106c278804306e92a7621c83ee953709b41878a9991b62a224afc4eb12bd2a5e2c183ee952b02c405688ce8d531aa41b087110d192a4e16f82849523161c1f749a3948218f64d1863c951f28441f74a8d89ce2212545c5ad124615ba49ec1a512792a2605a8290856703ac1594a87868e1302310c2530486019230dc7070c3517d62fa86208c0b181402b4a8592020342457c0a9050d17de2fb80b5115d2a0e33c866314992a0626e858a8be317c431e463b8e0e18ea53fc18d0515) (ReplayFast.packedGroup 6 0x19fc5be4bd18a6221fa5e7c3a50752122a5e6c20f0ad92f2e1dd843709090e2e1f7838b07e12f262f286bd08812f1e196832907e12f1608f8312978708a41884bc1846e2efe0928316977b047c08480ca97770f7421283ee80eb049c03a4bb98206172a098c62b02612ede1d583a90b8d08ee19688fa80eb00bc11d83c100e92ed62d1846f0b9512a62d185430b9105560aa87a709521e923ccc79907052ece04e8bb1816a1c425d7c7230c9e12f25d6c60b0e410dbe1ba836f00fe0112319c5a304da0c4c33a88d90cd624642a6828f142a0aac5b785cb0b9202b4058820f02ba10a407481a10c66189a5d5c09d139512a62c685b709521e7a5d4c58b174f13843cf4ba58cee23b25d1c7a3174324c43cf415582aa2e525cfcb73173b241c1894b9b85e228ba5ccc93111052e5e01a8b7a972b220c25086fe9727105c5404b89882e257253ec23914f92b262698ac882ab05544064b5f8d221962595c53f0b8d278e1ee843107dd248619783a2923f133c29f8920901b191c4404803923e159a3d7c51d0b7d191e250897882ab05544f4864713c620523b9c93110c9191e403877d0c8e21a44e488648de725bc13c46478faa219411c86470f6e05c4379895d10722d2c2f8867b06211bce11c86470f6e05c43798b4b1072105c431812906321dcc33b46f38ee618e22f6c867093a21920aac15516be1bcc2f687af171216344018171100a13843df480390062034270880a9007099c53b865b0cb2296c2f888031656099c53b865b14b619642f888030996027441e8035038603342ff87f483e707cc50a4b8f806a20f2401c4cb013a138427287f9108200d40e180cd0bff0644055829e809707dc0fa804b03be17742ff47b1864e0c8417886208f5f2d7c2f687af13c620623d7cb890b1a1354401822504621ec43d787ad0f7a099c53b83250ca60bcc48c8b8e9007163426a84e50996027440181710f621ebc3d687b30f7a099c01a8a770ca6196c32c891914b617c406681c50156064415082f3171f2dbc3e248038b1a139404e8b8f10062d2c5c8c639115a0a025c7c26714ee19642f88b4b13c6204a5c4c9c70b760b6c40c45ed971217b2595c4eb10fd272e5c188ea8bdb17b44e5822d139f191c3dd49cb8bda2cac405480582e21eea2f6c5ed045a271c4e545ed813a17b40948b2b100a20344e7880897132e3c5c48b90971b006c00c80cc9713132c11c84e51712200c01a8b8c971f2e3c5c8cb8910152e3e11c809d0bda04a45c488090b16105c401803509a62e3632387af02e229045c5c63d038d2e2611c8b2b813a29f22f6c5ed138e2caa2f6c5ed11d52e0e4b7831297030b942df4b4f8cea24642e64b2b8f5e2c9e0b8865494fb2d3c47546f38de627a4407c80f0fb928861e185dd0d45281e27087d8901f27243ec46f382aa2d7c5108b2b14fa1f2c40787ab0b1e163411884cb164e105c3e780350de62e043ed46f387b61bcc5c18a070acd2e0e29b853f13661f8a593c41f09ca1f6253eca210b760b5c40c8b270b191bce1a386ef0de61ac4347840314fa0d8a5bfc53f068e1b8c25e4b3d8c8217d45bd4b2b96561f1a510cb3d16be08e44f4873716fa19d433c867b123218ec3488a210fae2dfc20b87cf069600d426981c517061f8c2db85050ace14dc2e88477170f1f645c2c52f0a3a1f4a5c1c1910b462d8c3ed85c90a6e13245c0c4d50fb12dfe2c5849b09960ed4503856e94432df433d86910cea24643588b730fc616dc3ec85050fa21f3439a82390a5e14743e98423093a1f6c26785670ade288429b85410a720eec2e886a108ca17ac0598a1896fb08e418847d38fa60e0a5bdc1c7038a05a40c88289053e024405580cc96f30a6c14f8117017d1fbe3f7838296ef1ac430b46f98da61be25bac21d03652dce2d18a0096e3168c500887096df168c2fb4b6d813e22ea5b5c9c90f092da62328b678b8e243c2014b65886210dc3504b638b462d8618889070bed190e095816d02ea190a5afc58d16a71e04593c4a90b6d29f623289d3876a125a4aac5430bcd200653e83148bef14fc2e4415582aa17dc4368789102209b45a98800929312744454483816a0f6c329865b0d62296c2f98a2309060fba400c8210fc20b543f089490dfd1dce4568a4e8bef05543b98801100e1dc459389d30f5e05c4132809d0bee09f23b9c1550ee6207c13689d30f8225543ef8a4f0ca623645268b5d91122d6e24e888096b300bc09380d0969700d426981c692cb1274444477382aa1dcc4b289e316952d5e1368a8896ab09b42fb8a76969709b440a8a770ca62364526881b125e206259dc3df07dd25964f189e90f95203e4e987ca8ee7278c3b945c18b4a0aa20aac155112a21ac3c3880f12ca027447588ad0cee2ccc18887c104720b942e0888e92cb0554407826d0f0e259459d87c092cb055444a89650fbd05560aa8265169621b43c4881116a702742fb88ea96a308b45a7c8ad169b19dc1884b4b84ca191c5a585f714ee23d43db4b4b8ed62d265998b378cee22b447a4a77813a09ea2fbc5f70ca5055659b88110fc205543e1878904da2cea0aac86d04da2d240aa8a4d1463083444542b1806a08e42698a76841b1274441415585be09b43c4885d0ec221b433086670cc619b452d869f0e42055443c8417108a0f6c05a8a23006a101c0668465019e))) (q (ReplayFast.packedGroup 6 0xbcc190831f199a0f5a006c00d066934262a885d10236174a076c0ed0859341e33a88ec9a0b166428585ac936f238c4618439136e2a72681c2650b2e2a24330866311c61c8450f85af156a1724212838f09ee10fa45bcab5120e23b20cbc23d0a1a22da0c9c1970326233a680c6b1081125de13d89770b5d33fe30386da98bb0ccc1f84293816a0d1c67084070b0e0a4c62e84c099c3338435b41b189b206c250dc5f7122f245c50d4a51825210e42444045882e0f3c1bb804500f601f462384990856294267ec1291402033c2fa8726836315444e284c9094a08740d84cfb8b0e101a4a6c5cb129a122267cc0b5068e2b4a67bc0950136177a67ac435127d24ee054893a99e716142d648038bee14fc4014c878336165c1328705190e339c33087190e4e22b42d685af0b922ad447a838f0a8a10941bd4ce784ca19fc482866919ce0c42678c59b156e337c2d74a93830e2a4a677c4df0b212c5633b88e3162933b621d8ceb8a1a16d2674c5af0b5a0e3c219869a99cf0a3c0dc827899cb04ac49f4caf846e32ba671cc870a7e08e44a94ce18c9e130266fc8e30d6533762368467127d336e048893a950b2a141404cd9915a33542f34977812225da66bc8ad19ab0a0413c80990e1127c620889f099a718142f385df0e12024c13d4cd18aea26ca667c0bf05393336086829c8733051409a8ae107311b3e36780d09997139c2c64cc9887223f604e88fd0e321c4c48286ab151d23f604e8a0d0b5e29dc2c188fc998f0f84238853f068e2d9a202c0b30809330e27889b88a0f141c6614cc5845622dc49f8cc38b3216b2660c5430a7624fa65fc281162609ea508c3db08722842493c9270b5d294e1898a53019d22861de84cd114131ee26f84c89347268c63d4cbd922e130a65dc08901751c3e266834706c50d4e369835307d916ae2d5870f090932e629f8c548733188418f433f867e14bc1cc85be996f0ef4245494392861c1a64ecc9d11d932d629f84bc994f199c331869f0e42329a495c92b0915244614f80ab12221732659c675062d2f2e11e8318924b10dc1988bcb124a0fb2656c59f195932c61ed8402995f04ac18c4cad8b4224fa5f1cbe30e4d32ae22583fa995302d4544858708090ece116830e842f16042bc82170765329e20285831401120e1328482994b137c2c64ca38ba211942458ca192560c5a64fc3bd09a615b264ec96f04f5326e2088a8099330e7c2dd4945928a12f264bc42f0b75325625e86e10dba1a7c39084030b063132241c09d0905324e64984028907120c53b4c9391861aca57ac19b15e93246206858a991f25bc53b4c8d813a1c42645c63d169532262908382990f08e45418310990b10342c74c83830a0a1258fc12904722c7a62bc34718ad320634f86e098ff244c2fb4c7d88a616ea368c60f0da131ee11c8b4a9297252c1fd492387360d022d8c5b1124615aa63cc7e50b3a1ff263bc12306252a9e0948aa698eb0c54639c56f18e31a4433d4c6f91ca16b258ec21d043e174a005c0990caa0c640058b1c98db005c53549d9801600344ec4c6b941e1bfa634ca89187e288a124c25d0491319e2c584d909d60d32632c4e71105318e0c382c70509285e45688c3142d1b9e0ba86e693b3276413e46898d121a6a630c0a507f5317e0cd8a4d09863176327866498b702cc05788ce98b309bc13885de98af13440cd84c10dc61b84334869f149a161c201492d925a16d262aca1f1246159a35ac6b506c5314e268834706c60ed42bc85370979314616f8285189f06043724c4d88d6171a625c5ad0d5a09e2624c0cf01a202ac048829f051206440b481be831b06345494bdd98321ee45ee8284988f0f3c20b849a988b0aac047862985520aac27c80e90c521a82621c465080531062878231151530fe34f86668d530cac19683290f9a1aa453549418ade159c1e083bb128130ce21c8c32987b09b45b98913151130ee3e784dd0fb530e6142818112f530de21c88e6986b09b4526891316dd30ce2ce8129047224b42d74c318d62288a60ec84d183930be24e8c2d89422bba07fc0ff062530ae27c82a898531fd425086f48ce719cc42740ff81fe0aaa613c54f0ba1309633f8b328ce712843394c23845a2ff239ec80b09421cf2169c18d05a51b9e302816d0bbd145627b85c886f714541bd86e6982b30544384c2192fa03a260fc5470b9130763a68829127d306e16f87be98330b7c3dc4c1789421b5260ac4a10e011a7601a8360887f1a7421f4c13820a0aaa608c43d0a1a16aa607c18d181b06144b54c0b865a0ca41f64c09948e1ce2603c84f10561d4449f4c05846a1e2a601c53909792e6e1938b9b064129960158a6496530a3c5948290980304942f34bff838e055c0e24bfd82520c5a0d1c1a303892fee02983a290bf217c1c14bf9893a219a425c84b07052fde4c287d894532fd4514422f845e071a42bc3cb092d14ae295853510ad2fd6291852f10af215c1c14a2990fe21445144bd18a562f425f9c7dd0a461f625f8c3cf092d2fbe3df85230f752fb62448beb88ca17425f4c7090d352f9e017812501a12f960af829a97c719fc1884be197760fbc5e4c38b17912f7e0e0800b038914f62ef85e30c0a14f434d4bdd831a21c2218c43109112f6e33f88ec97b3006c00c80ce97af0e941d5856c97ab0e1c1c283f297a7) (q (ReplayFast.packedGroup 6 0x2c1e2878c5495730ef440049d597fa19d446c86b119510986130832691ef0b8c4fe451192a62cdc18841f58a2207d2428cc710ad9208e2a2837a8e8f1d1c46b8850903b2c4c52047ff815223da31ec19b0529156616285b8894f02a469443a185ce0c821cfc4a103650aee0b281b2857308cc49f427d8d06089c119860483eb08b40b881f4849f0c444728a1e844719b433041ff83fe088c6658850848721f46b3887084470b442a585bb089e129a0ffc4a1110507e620b834a83d312940bd418390ca02743c0417b859a00140f4881d1b6e05ec15c81f9030507f643487dd0f0a332443a41f9961a14b40fe4183859a20740f4817b0572093c1598db706fe27fc4ea81830ab207e43cf8819197621fa0fcc2e703fd05ee6db837f13fe0b3400289d503d220740c1817b04862c1c55c81fd03f20e842968169030215640ff82e9028a03ec04887f50f3e1f6443f887d04ca09f43ff865283ff07a4166881d000a090c0fc815f044505ee6db82cd000a07a440e8c990c7a020415d817b049e07fc075839e85770b3440e89d503d2060c15d879e8c7b07a441142bb8c7a0b344ea81e9103a060c15d887e968735ac420463d859a2d0c166800513aa07a440e81830c7a36bc43e87d90fea36e65be88db15ed18f616689d503d220740c188190fb21fd443e819b04ca18f46bc4db793aa129a6d7c2cd02d207e412188188fff246446c8af71b5e1ffa6d8c0a3050532ee6d8887c9237165c48d8b7c99131c7c2e449019202032a591cb230acd0e7e1cf80f893ff05844ff4615813e025c30a8cba93ff0b344ea81e9103a060c0ff8c891105093e0028ab9049e27fa6dac455092536ce48c8daa8a3f1f744178887190e1fe20c1c1830a3e07fa6d8cb7d0cea24644428daf8b2e17da28dc7dd04721e3215dc1e9059a0ad415d8113103a00144ea8b0d0a3536b63ce823910e936ae2cb8a009b5315845ef879e9b4f0994544482382c207e240ec9d51b4d206e40b881d1026208c6aa881a991314d46444da780a6129a28dc1fd0a5a146a47cc18111f136863ce87951b421e826d2ca010fe5368e3cf887d099e21fa64cc2cd141d2f7e43f84d310791bae20d834a8a9732642dc40578756181402b85df0dd62f7c11c854a806700cc5504da18f4635543d44a0d915a238c506827a93ab0b3407789d4913b104444e4d9f812a2cea1b4c4e1096616042c5839306d20f526cec1770e11366e07780f89b330a0445a8713143d365e01a87ea9b2b0c9c190825f13bd280e0738a029b2719040e34d9181de0ada6c7c44f0b75363648d83129b17350c5194d89814634c2315c17502da178a097c62b025d361e29d8bc69b0b21146b58a309b072e244414d819426293253cca7903892d1e5a3858a9aff154c2bd4be1889616da5bfc4cd16fd2f1e5e38be0824f00c4093471d800a1c7266ec4390b2e16bc3868cc5923228025ebc23d198925065eb894097c30ea45f0453d875614f21ccc2d9073133061d58cc098b70ea466e4193803a064a582c01b18b5276604f89d893430ea4582498f9342263a663c5a1198d31ae1668c6a95d71cb4575493d800a24f2022c4eb0089319e0138c6698730b7c61c4d7d81521b925fac0a30ded14ae290852a97df14745fa4bd197a22fba42dc85b07050d3e013834e869b009c1a64d7b82c606ca6bcc4cf047207026bbca890cd216221d8c42b07612d060e0863d8c7a09e2093c3bf024e0d8c5a080ce801300243084d758a4216e26b9c3bd099a0d726b8caa90e0932562ce8c949ad7066c6b54d6f8d5a16d26b6c05b007a03040714d6b89a20a4a430c861070535a66aa87ce9acf355441e4d65868e1b6268dc2591a35358e0d289789ac312ac1fb4d3985ce34e21a5c0270695357e173829a9abb069c17c829a867f0cfc2594d5b8da632da69cc2c51a71356623185bc9aaf12743ec4d55899a14fc51d4d53844e34622d9c8e30b6535466a18006808f01f402345ef8bde10220eac46b1402160c2014047808e07526a7c29f022e0a6a6a6c5970b8d337e66f85ac9a970bf42e9494b8592252a6a4c341148526c64d8829e98eb04a41de8c7497d7266437f49458d62237425e84090a6e2faa216c449085915964a285649a8f174c2e88d45823611f269acc8109792b5646188e315a9252e69a85ac87fb252c1fe4d438046009414f42bd81520a22088c1110579098e0e8807d04c535060d38303053534fe2c184c11902101a531c8dd14c526c601289b09a7b05bc2f14d3b8a1e287a69cc29d022228fa086c10d017d34de2a485c89a6b167439e4d3382fa25aa698c2c9050d34be2d18b7304da2eb2696c763127a1bfa695c815046a1eda694c2d5050d349e40d82350f790c7640c82350f75088e18e822314553496173831e914f0bd44534ae588ca2b92691c9dd036934860d286fe9a3f0b7c141455f89fe157a68ec4f10086076268dc04103b1081609582a902b208144674d198c12189c49f80e90b4a0aaa68bc12914dd044608880be9a2b026401680d0992b09b45268a350b5d012602480e280fb074403e81d494770d1c2358c949217216c485410b821628ea516c85b1459344e34c800691f30b7c47c4d11877a1212150c0bd0541343e282842f0b7934361048207097d342e23185290b7d28ae0a2813500c9136e26d8d091455333628c85b887af) (ReplayFast.packedGroup 6 0x24464ad885910621d7444487a5112a210c2cb84d1147611ac1a3854512221cf45b987270e3e1c9448288e30d3e23244758ce91cb61022488c7a508d62eb441ac17b12f115761f28e390a7a106c3b288350aba38f241ac3e50e7a3374717476599ba222a2aec4d114760eac66e8e2b10661d843e18e37122114f666e8894803f385c00f88970f52223420d8415108e21bc2ae873d1c4220d43b287c505ca262444982390622099c268834707b619d433b86790cf61ac4456868f0d22100c55b827911d600cc6b98e0f08da05b40ba8097066214f22aec7a9111a13441a3855d0f8a21861168171166619d433c86b10c762b4c2ff81c08abb1d9c168821905f22824032817b009e06cc14f80d31566113c2318861110a28e42ae401f9c2e007c3d2841b1742368269fcb9f0e792a3e45688c3151d007e70b801f1a7e1cf42d1826716e61c9c33f89050ce20c4c155811d01ce35ec20a8e489af7256c2d4841d1b86382c05280f69a7f11ac4ad89c31c5239c24e1c2d1126e107200fce1707ca007c20d8e2308d6106c4e18bad9c521f024e1c9711101007e00f873d04ce168c5b983db1759007e4e1801b003e00743aa8e4b0e82243426887211a7e28024e1c9c31c5639ba4e1ce2b1385086615a829b043235ea4e1c2d11b7e209441b89c29b7f0b442688d55068e28ec72783ab0d66270c4618c0b085e36fa738c4150f6e05ec3724e6f8f7a05ec6a849c387ca1074737891187b611ac6a1817b1386282c0d98067053e244405580d30a92286455986b30d62243421788c30d961c84242848907da28041c28123195939be3d98d550f7e24c43dd4e6d80ce282a735c311062608dc0974e6986560cb4235840299cb33941d94e659cca1ee2733c17b0da901ae035812e9cb3168c1338313178603fc72c4e6582f61c02731c01b003e1022730c2f90532086415a4a21862e0e1c2458237144100fe010803e9cbf113c07b4e399c721e9a72ec0890c21396e044862a9cb30c44038812e9caf0b3c4b14b6d84d209ac5b64e558f72394e0f487009ca338244754e4f88d632c2726c9190d620cac0ea4e4b8036007c5694e49900e1e6a723c1e90dc9387648c8b72900f21244138749100e099c2d18313119223ac155831102ea3872321c64311d5391609184889c8706144bc4e4188d62dcc4878a189c7f11ac5b987250d3e28644324e3d99ba211271dccdd110538e666e879a9c6f0b441668e2b0f8538d66ea87b89c672df44b7c96f11910d4e1ed871f0e4a230c34f83529c6314ec5b24e2f84ce168c419876110ba21b45b987270cfe24143388313062223ac4648097013e0812716cdd10f8538ae2358e299c522cca711c7df10d633747114907920e2dca714c6750cee24644568a1311e9389e1168e258cea0c42593c22d164d388e44a82e505a21f0439e8e2182e23882046c597087216bc38c89050e1a246413c8281011a09a404f85df0c0a11bc55a4e2196a22322622c17d12f1304e6098c449c3f26644bc4e1d811608126fdc9ff0dbd26960c88dfa835f38040d789a493bb27744bc4e1b9b921f022d8c537044a16c2700c14b02720192251c4a31c01386605283fc8a57113c2954e119c221ee270bc49d094938566b1829e9c270b942df849f1c010d361a685929c2314841c1417f834a05fa102c123040900fe01f80649c1f08e464f434d89be13c41a64e0d885e318257cc191068a2be2705c2e516661f02704c0970c55356629a8d589c0f13d449f4e05823e334a701c9ff12f13806227846310b537fe292885a9bfb30b443e4dfb85fa0a8a6fcc1a700c937d66e183fa88af115c6fa44a5894a1b7a19ec33d070537de22e8df58a5e16da299c33d0a6612ca6f9c3b506c506b60d68b789be3148c4604def85a21cf26f6cd4311ad245648a87989367154c032439987321ec21ebc3d7136537ae22d88629bd316ec290844f1095379e42289710f65379629087989bc719dc5be4de1889e0e0a6efc23517f913e627c837a9bbb04a44384d1387ea12cc0b0849f1a25376e2298922925704a449583129bb312c41fb4dd785ca24da402cadf100a1e2a3a3c6c703d31d1c0f4417b8e8e05ea4cec747133936563a38d9493ff1d1c4ff410b8e8e042a1ccc7470731136e3a384da94571d1c51547b18e8e1ec2124c74704912e6e3a38b9a8c431d1c310471d8e8e1c721c1c74707052b863a38ae081031d1c04043058e8e0c12180c7470601277e3a389de958b1d1c5624b0d8e8e2c32517c747145d23063a388c094171d1c50542e98e8e0ba2381c7470e0501963a3806491531d1c4544dd58e8e07a40034dd384560c426e8c74703d21bfa6e7c09d14e5248e49183f69b9b01fc04281d69b97137c26a879e95772aec13c4977920a238c4bb4dc98e8e07a44bc4b47968e22425e8cbd10f86149c4484dc797a216e26e2c7fd08c21fc24f6c41113d9370e435846111290e1e244838709153706436845f089a217a6dfcbd10b7d34d669a8cf89b7b137c4944ca788d6329a5cec129173a289a428c851062d36ee132809d193935962668d649b6f08f45df4bcb82562f2a583c235160d36be1a38402855f055c46741e383c60aba694c2df13f9000e0ac80029977143c2d64ca18c561c2404b827a99330b8c49b4c7f98fe2bda638c239194232da59bc62b0d352c4e29f84cf0462)))) (q (q (ReplayFast.packedGroup 6 0x16ec2a585b9089e14643cc47b590da1cc667387271b55190e16882e50e7a1eac39887b50c85269e235843906a636aa4bfc3db1a5d229616482e305be1cf444a87c10b462c54599486f83021b7a373c8d9123236020ebc1850d8d05fe5e186e68013002455140e181c2010c053828903160ff2070c0a701c20a2401188a4803f138c4404009803e00240bf8cef129e075c4384309929e1f620ebc17f0012007c0eb803d00860c24021894f1c310c2600f800902fe350c18480ab017a01946ae873d129e38fa184c9a710de2bba0ebc17f11c2007c004817f1322007c004817f1a8626a405e80ab129e25fc0eb8aef10ce299c66e81ff0611075e43781a503ae090a4bfcd5d0e7a11ac5b98e410e4a219c34f84e883af13b40eb44e9943213a20bfc87702fe007c44a859719ba28044bf886a82ff362c0bf41d78492075a3d4c02101c113a62048347107105fe0048d430f52220402184e902fe001a3d4c881003e00243d48a8c937716ec2dc844f12151ea64dd82eb1112210c43587a90e7926ee16889ba908f211c3ed4a8d9112223c6aa88428817102c3de49bb89c635746a18a0900ca09244dd4a639192194c45a866b0cf2396251cc4e110e127d6607828493bb0c4c33a8677123222b450982788df72f4c37d4009803e163c00448d584722d8a205c7b31aaa1efa004c00916b901ee3de817b15dd002643b881f00f60024052840a896f390c440440b8e7a007c5b983e5096e25fc44a400980f6029403d801f11aa22546c487df0f4a030c205811d027e11ac3af883107ca282c3e08171076619d433b86790d622464456863b1a9a09e4004858715d9102e1f280c301be02ac20548d593f601ee46a807b01221cf45b98727120a028c47587de91ab270403d84b511ee1e9446a87de93870b2c142407b80f6270629e886a80f701ec488c8f70fbd01ee03d885910621d743d2891110d501ee435801f0f4a1d7c1688a0908d601ec0558a190d62389c70d407b81c2037c730807b00c926c62308b80906b0d1c1e144b790d616a46fa440b92fe11ac6a687df0f4a20c425a84b70cea19dc33c88350d6222b431d840b0f8125fe38f88e31c1a1ba225bc7df0b2e11ac3d2875d1062216425a8d4d1656151441a87c112fe1c3438c86b1120a1904205c8f50012161c25b840a92ff31dc5e185970dd216b421d843319ca0dea4b7c531059e11842df4009845a05c447a81c7050209a413580190011256e1128afc9223190c39e48d5812225e40bd87c1111b05c45a882808c872dcc393867f120a0c4c5e18c770c86232236cc469086103664b78312811f14fc36c401f803e023c46a888d01b22a34442817f0da92356047889691330f8c0448406911b269c36a487b899a32d2437c6b91aaa234c4bd408f811e007c70b841b0b1a139c2768242908f35a43ee47a996e60d1c392869f1c9d090e121887e811f023c43b42fb86260c440388227025d034e0098610811f023c00f82fb0046034c4e045c585120c560be86e485f7385400f410592321ac455a87a91089023e70b83150fbe22244ad8843068e11ac04780ab081224343908b730e7a270c55a8894811f21ac2358e171112256c42183470ebe20c442c801f011e22542cb8dab0e4e1c7c392867111c61a7c50f86e908122adc201838f0b0e0414609873c820b02942e289f5053a0bec032408f90d6385c444895b10860d1c04740bb840e1312047c46b051a030c4fd873d0b462dcc13387270e4a19c434f82ab08122adc047810501d225fc05d47a9868e07522e2c03d027e037218ac01f1c2e0c542e280ab004602f4444846b1432243439087a9144e223a3d4c04309de09244ee45c59362007a14ccb091bf20a622aec5c5097d0c561f2841c803f385c00f831510f61ea4446855d08361054423886f07b613441a388f71132235404880d3153a0a7c53186a691ab1d9c14488d51109157644b83159c2e157418a8c148c0f21c40c28700862b007c70b83150f421e9420d84150f2a1e6c23583db068e100c486872116e61cf43038e388f230b243c84315803e385c488841b082a28e441c886709a228ec1a385450a9223dc43688270e9221246c48c510e7a0c543db4a39883623dc6c4873d16e63374392888b108a1a7c1a38e4e9223007c70b891111ee222444a895b10d6210c05384d114760d1c14385450a921d74418885905920b7c39e87c1062b2dcc11687270e3e1c9433f88e30d261a7c18a8033156e048c49f843b0dd1244629e88f7003d181e1658287050a034c14f815f1aa1007e70b801f0abb207c20d881b1262206200fce170186007c3eb887710f621cc42688290e9a1e7420d84151076218c1ed834709a2157443c859714721cf41338e21122215845598a1f0dd20e3c21a837b0a8a181c6444ab38e1a1c64335867f1cb128e63ce88611cc9157643b88730aba1cf4488893110e1244643a8dad16c51f8e17289888abb1e74439841b107613441a384150aba218a3e2c5191bc11576168879d10e621843dc898910ea14fc5be86d90ce9007e70b801f0fbe1f8c3ed841b1ad21f7449887d8803f385c00f855d112e1ea444c888d08361054423886f07b60d1c26884390f8a1cf42ce82670df91f163d488611cce1f12403c29f16ea0a722aec55d122210543cd8e2b0f6e391c39e8b730e4e19fc4828671100d) (q (ReplayFast.packedGroup 6 0x362416f87270e3e1cf43e0867f0ce2238c136831103e6287a069c30911c2038418480090fbe0f9406187fb10621d74069889481c30c2400e800905d612ec20a8dbd0b2a0d3404280e1108d12ee18484bb014a281225dc7df05d70c2425d841505d50dde3fb87f91aaa1faa042c415008613c454f8377066e021225dc0c306120f944dd8265162a20c44d380b709760b44172873d0f822dcc55b817702de1c9c308865c89770c241f285a91b8616ea1a5c17702de177a184c34b003a0c243ea80a30b890c261a580090fe20c2443688270e92030c069c2651b561c9c482866901a50d2e18486e7003a14f44c983090696337437587e107b6362455e434b86121a9c29e86eb003a25fc66e834b0e7a0b3425d46eb80122bc2353c3090d4e1b9e66e88208d4f3374184853d00120074353894f11051a9e5788cdd0dd6106c353897f109612ea353cbeb0fc112ee3e1846b10ba1d844198b510976041427386e70ec914f6184853c867f1f7c0c38db086130c2400e8a8d067e0c2400e8a8d129e219219fc41b10720cfc6aa85ec867f234c4344309867e0c22042c3d900ba02146918dcc86130c2400e8a8d129e206219fc309003a2a3420d88d315c6206a184c309137625fc6f7430993fa26ec00e8a8d067e0c244dd88cf003a2a342ca8cef069e26ec00486a7008613c454f8377072627041ec46a7924a0d2c3534925929e16a46fd8b4e867f106c19f87b51aae211a19fc33f119f25fc39e433f8dd6106c19f86a7934e02e405b846b0d4e099458a8925097620ac46744bb88d6236435889190e0a393c2e681910a6e12ec63d887c924b269c05c80b708d61a9c1328b15126a12744928675119e226c4174925934e02e423586a704ca2c5446c86b1123239343828e4f0b9a12ec48488871136249433e812b1ab50cfe20d85a9169e27fc36f84e70a62062419f4b4f8f7624d424e840a951b21ac40f88f70fbe26ec00e89a7016e02e45a7846b0eba20c442c88cf11b21ac448c8a8d0e0a393c2e684bb1112135c4404b518ca619d44628c77012e233a5a7cab30f812cee2378e4495fb04ac18b807309192be61718aed93321b9255ecd2f0e792ade464871b16e52ace44085311c252a761d583a90b99233e3298675118a231c188809f02de08cc11388ce951b11ac46c86b112321b9c3828e4f0b9a12ec4444a1b85a22ada4e0c13f1ad926ee0048c2893531c240b782788e6314641c1428391f619d200ec01d10e226a400e879d00121fcc14189bb12a221cc2aec55d0e6126ee49c88749353007443b47238e46193c2688a86803b007439f40d384f21c1c38288c502ae02dc069401d8506163c00e48f9893a20aa321c6751232369200ec01d0c8626a43d288950fbe36ac393867f16661f0447c89789353007414182ea8c8700244d487a50c861fea4d4c7a5003a00243fd82651692375c3e049a7994e1c1a373c8d90d62246437349258b9a172c2a18583124a32b248bc0971675229611c853f169e0c5a2aec55d14361614526484b9ba21cf240bc5bb0a9616e422785191095198e3f387ab13121f722aec6630e421994327819b099e15742fb48158f7e07a44bd481389ba25823f3c2e305ca1eaa3e5c1e912e91ed668585bb0b72113c28c87d28e6314fc48b85cc8dcf1c147278af90b991a9e1d383ab1c9e243c2e6464583d21b7a00ec01d0506163a251c597087216bc38c867f178624142f38ca1011907d611c8b33111a2d242888677013e09a438485430a7619240f2c6450d3607940fa401d903e270400e888105c626ea00ec7a5003a00244358e2319ba2254251846b1112315c353465f893e1e6200ec0090ff5006e00d801d05290a0e141841510ee0a0c20a80090f4a1054209865f08d6210c62b8b5c8cbf10543fd46438e622252141c00905061fcc3ce881710c6190c1ed86e710f22bb43eb80a3050e0b2455988090cea09b432f46e788362af447b87d68c8721dc141c6e7083626a4373841b00120a0c40a88130c86269c41046438dce106c00482830fce190c47b87ca8c87204c54e88148507106c45286430f6a028c546886d1b560a0c3934a8d9c7a11ac4d38c571461258e61287188f6b258c3da87d492c7258c3e789a70fc1258e66e8845151a222c24e8e3a8c87229420d88f70c8620e42358c570bd9190e4b182d10e7a2dcc39387250cfe1a7c5998e690c85258e23589630f9e315c5fb496392c62bf441e4b158036329c5234afd88d6315c252c4a510f9258e1328b490b5212746f38265169211ac62b87bd1312258c443842f1a22339c36b48a58fe22294578ccdd0ff9229620d88f708d61fac3f887e90f8e38a43d6864313121fe46aa8af08e8f1d1c3c546e78f4a207c37380a310d6229414342838cfe2ccc3db82df189e0a0a373c6e7103d128e25185ba9443165c6088cc08dcf1b9c252849d0dcf002420e83510d4f21ac23587fb07b62164418875d0fbe222457b86e70cc6329c33a86a70d961c8405c8a01144e17342cf85a10a92288409585eb195a2d94242838507d92af641d87f30f3a2af45604aed84ca165c6738588957b0994414884d068e134457b8c8718be236443c853f0cea21d459987e30f712ade0778e5e95672ccc60c4a9d957a2a361a38af7187e393a4d4c79b19ba1e9c57987951b421e841a38e4f121a1c845b9873d05a2) (ReplayFast.packedGroup 6 0x1bc1a68607050902365e48a9680df0d34171832d069a325c0374073847a0f04400406f825201bc1ac8443011a01cc03686ce888711bc59d894d0d9a230c54b43c39332318c4b5408d88860d6409488ed091a1b6433a86770cf22464461861b011901be09483170cea19dc33c867d1232230c30d86d3167612341e1806f06b203421e1c48d0db20d64046cbd9153a03441f98a9717aa0ca4046435981220a1a104cc59165102361ac808d078502ee10480ba87870f0c35286a30d06180c2cf8c1e88d3139c2988afe88872f6c36b434d803a266a196c009003a1db4196878505c6110a1a5c55d0f050cb600e80090eda0cb41a5876905c626645fa434b865a00243c08009003a1db41a5828505960d3439e434b830a2fd2196c0090f020074004876d05c60a2c0c286f6803b007439f41d18a5e16fa046c5c90976172a00ec009003a02343be886303a221b215ccd05057107462cb8849104e1d2447688b70cea19dc2348919115a238c2e48a1f0dd213dc1c786a10d3633540e8837b02de05dc2f4870901263272100c17106f507462cb85f70bd9023600e832d0a2202341a588790b2e21d43a7874d1052213404e84a30f3a18445888a41118a1cf40b487f30c921ee412881d110e619441898311024a047c4558d370e3e238c50f8505040119462cb86750cee24644718a0d0b92287c21a843d1045192604e861114ee09a452085970e9a20a4426854702ee23f421a843d0d3634143868719123219fc2fa8ab50b920c4c1888bbd0412049466946118b2e194c45a89190cf21c4c2e483130622287c3748209024a047c1c784f7086a3072251c74f0e9a20a4426809d111a10dc3dc8b111482231439e81690fe621c412bc5270403282c12b8200886f165c32988b5123219e438985c906262f0c5e08a1f0dd2047c302838f09ee10d4341434b803a144421b808c847f00ac068408d80121dfc3c484390dd21c5c36987130d561c6433f870d1232165c39487750ef22ad42e4846f094606dc188891715fa082404686050c0619441a5823e894710e4374870d12322ad423787170da61c6433f87290eea1de43b48bc315fa128a2e2c8ad141a09ec21a8be88a7b332c44144a3811a05d42514511803a0cb40048511086e21e429e85798f3a332c438453d923621c429f8ac68a231dfc1f7ccdd0f1107964628089118d00761968009003a1df4431812903ca21a40ff873d0b460c4c33a867d12321b4c2e4853710ca13842918579076a12341c2c42f139107fe168881683cb007400481e505a21cf43be82e503fe1eda0f2c01d10c600243be812903ca34fa175c0b5134d07960f2801d1c8d09de33e86d30cea24641c382eb09110796004801d0efa1edc0f2873d03ff218c4838dde83cb002400e87b710c607943f8877d1bbe19d446c8da683cb0a94004801d0efa218c1968a0903ca1e6c6ae895900ce1edc6ef8675123234ac094800b03fe296464e81ab0b0a17dc43341ff8f6e377c33b88ad0cea246442488270e9207fc13b8a1308de0e120ffc9190ac209e40b4853d144e219a0f2c7b710c6377c33b88ad0c9234ac42488270e9205c4288853b0a862d247148cd504d211a40f2401d865a00240ff877f003a171443a87e30efe17143dc877f013a0b444048b110b46099c329865b116a19ac52d85f30cf2285415581db07dd17365d987f287df16a443a874d109a234c3ce822d17ce0c3c08f85eb0c121afc31383df084e0fba1efc3dd07be03a22e2c2e50f7237bc26fcb11088322d433c889a803b07fc26f801c884f0e2c21384408a8f29dc6ce8a4089bf00240ff877f09be2024588865312322dbc56044df8b52395404e8235113619d433b8919115a230c53b85871426361c4a941ff83fe10de094809d0626327433a858519890eee21b83bb0919074626f81ab03a114f626f81ab04c512ee2378cc083ff07fc17281ff00121dea1a6c8d5130d07fe19680090ed607fc16887711c421da41a688d30f0907fe004876b03fe1dc41a68785088724d43c0434d920e226a0ffc009065a1dac1a68785113619dc45682350e521dd43bc81ff151e09ec140826904d6254c0bb85e91c610d3668585bb0f8a16e20ffc76b0b520d340b8876903fe1bda1a6c09f01221ca43ba8779069a0474091812b14360e143c285b91a161cc21c2c235113619dc45682790e1225544a9434d8e521dd418989dd0cee19f423488ad11861b4c13c85870e1216ec3ba8779085e118c227848d07da0e0c1c284f50d350cb6435832d001221dc3c38cc911290cb6004878710ee21ac0948bab0e7a0c24004878710ee21ac04e8a8f17490c2621789f885f717342c1859f178d0bae17584430d7a17942cf85cb0b9211bc2a3860885d7168423485ca855f0cb4194882714d61dd20abcc7702ad09f60518d1e82af09f4188408980261c1c04481568013002455141f398ee02e42368d010ce9055e18883130e0a01c410382ae81c31a1c1a440d38b2e099407086530cea231c46280d30026025c2ed81570b1219a438240e184ca23ea069c31305f604045dc89130e0d00260048c14810b168c5b78b630e4e08f4115867f0ce20c4c07f812e803b16ec00e854b1bc1007666688748013034c184801d0012038420a8dbd0b2a0d34042881a81c3207c069c309003a002407080d311c21fec44a8e1f1b56))) (q (ReplayFast.packedGroup 6 0x2d9a141c06f14da2b9c3bc87290eea165c2b0806f09021e0c26883470506287c374843d086a205c1bd8545175e172240bc88d169234145b6480181122e840448b391002030c0378089102e011620b8c670089205e0448931102d207634a86e30e32314c2828a1e902f200440b887d107a206e6b587f4902f20043ec858d099620f43b280350f76202611688079666083433c4801811224c43e2c6cd00dd1dee081812e8ce3047c60041a397fe068a106c61b0c762dea044c671041a0222338c0890ce22ba2141c70d0e32246433f8283156919c6044867115e50576154815d034119c60448671093a213a338c6710b2e02243bd809d12362df429d8677115a238c5068a771482304421a826b093a20ac3a88b368ef7022411c83110cee238c69d849d0fb21dc63dd876585be21bc1424671811201bc3b287790ce2213a3b2c0890eca2bca3b5c5970e1a1c6448c867f0b922ad418883130a86040c11e812e8ecb022457382390b2e01bc18886750cee246445688e30b922ad469d8c110b5e141c2a18435093a1d4441587bb0d361d943b8873d0ed61fd44628e09118d1dae6a1876a8ee33944719476b9cda20ac3a889a08ecb19c43ec8d290f751cc66c487d88dd722b447182790a0e2fa232ac0350389194629f82390622254c64744fd903a29da0f0cc11086a08ac08f8197047a18144b4823517ae1a0c386871909fa24140f0826914ed171618c8677001614522aec0170e11147e393871f0cfe238c27cc59718220c446e983130b5e141c11e811f19e90d6621b888d14ee290413481750ca20c4c5e18bc11c09063618c86550cee05d42e2417b8b2e0d645e183131782047c27c818d0e1a287c2d7843d127e13dc2e487270cd205ea27cc43507ba16bc38688d90c7a031450e43598cea063646c817b816a18f2044c17b01121e9c448888b0aba1ff2044c17b0b2e06343c7872d0f261e5c3d187a10bee1c9c38f867f120a19a44718d3b049e1e344638707062623140808088849f1e2c16f8359050906360bd818d049e215428f424f8b2e08e436e87f70eaa214c41687db04ca339c5be891b049e1c6433b853b0a1a16bc4568435118e09ec704869a831b063442a882f110e1fe40cd887f0cba1cf44cb8c9504da198446c843d086a19b447186751666165c15484f9143d0a0e5e18313020639aa0c6c239031a21f414187bd0dcf143c127428385be320c577418d8aba133c29f8b070f5a1b3c3fa417b80de0a0c0bd872d0f261e5c3d387a30f42165c0c6878d0f3e2e243ca82fb0e3e17da17dc8fd087a027450b83330a2906363d1853f0b2e01bc0c685ad0e1a24645b7873d0f3e2e2416387950f161334583417b850601bc0bd875510a620b4445888705f61f6c04e887d171220fc4d188fd02ea10f46f1851591c6141c2e242fb830a0b7c3de8b3311ca34ea0c2c28515de061443e417b850601bc17d88910eb2215441786e70fba21fc5c4884102f61cf421b8b1082f723f421a843d006a2154417809d0b2e22343df817b100e02ac06686170c3224644718a1f0a2a0dea373cc390f7e08b4599887f0cf22e2430d863b108213445cb465d8592320c4bd42fb850601bc24082390a7e2d8c39e86dd0cba1f8404e88831712211401a888d0f8627fc40380ab019a185c30c891911860bec2fb465d899e220c5c48845006a2cf45bf449389260b244fa44938f7605ec36f428380de120432e82830ed21e3439687970f4e1e8c3d084190a7e16442658b070f16021439e817b0d8d0216133808485071b9c32e8d4300de0a0c3c487e11122222c20c8239099e16445b184e50e7a21141a388611baa1f0a141c65d1a8601bc2cb84930f061f6c44384190b22132c0a186eb01ca00a41ed87310f7a375439e826705062df2398c2391a7605c46c987188dd70244577888d0f7a07a453e873c8927165c373865d00de1b743c28855105e1f7420c8591099613940a188410dd6037c07280ab00520f6c1a38ad30d661adc471860f143e16bc1b1842f087a10d41da886106f6124c27b8b688dd71d64417885500de1204048897b111a1efc0f4873d11d6194c328866b1cb11b9e3cf888310fa368c43f82390a7e2d8c39e8c550a1e110a36ec5970db308e45b0465d80de1b3432e86d7867e1da232ec33f0cb91b3e46a82c70e7919763c487850f0608e426788d50a7e1dc432e8c548d9b163c35fc4190f011a9e1718e1e831b1e8c3cf850f031a1e2a352c03d01c91a1e29f8baf0bed19c620c8950867f29b4037417d82fa1b7a13ec2df067d061e3dd818704f919261ed8dae8c2306ac5bc44c7886a16ba261c4c30f062de4263858c89871924037858f082e1ddc1a384b50b1a132c2b084f309860a7c0558ad30d6e193c30844c38a7e0d1c25a81910bda130c05586dd053a1c8410e8b6f03661dc41658c828cbb0b1c287876a8c931e14322c9310f0118461a3887a8c0f143c65c45ed868e2b4c64084c283af062c0eb435986b2061c699435986b21e2a15cc22705711446092860480df01bc60a44bb815a1782196c6d3179d01be2e1830d07ca0cb403744a385922faa237c2df16890b1e163891c86b30604363432d8b860c341f2832d06b1110e32287ba87df243c509406f80de2e5211fc09b047d0d66037800907dd0d362938580865b165c61b41d188c60742037c34d05c6) (q (ReplayFast.packedGroup 6 0x64165808900de220400c845b1b22021200cc5610031068e265896117bd057613685a302ba265a069c7fb19c62d72038c24101a601c433a86770cd6246445681a30356022439e875d1062168c13388eb1192172c15482ab013e056415241a38ac20064044891080e3068c069806f09020224188823d04560c4c39e875d10b201c20d1c1f504820224188823503461f02069c2410ac2006404480d300dd04be0488a1a81a716a447b814308b60b443ef8e030f8207840488a1b01a501c609780710b46099c2e589ab01fd07d60fa824100de12042b0801901121cf43d2875d106221642d188f70fbe2df453182670cea19dc0b681750cd6246445682ab0b9606ac152c107165907d612085610032022403782a50b521e943ae883110b223dc22d82d111021f7c3d78e0303a21f0442d842303e901c6189831100e21dea039c12b00e5130e5d98d02831b165c0c64447886633c20ffc9fb03fd0fa61728d5887570d446d441f983f2319a1cec39d06810906044878683c3226c33a8677123222b413d8585098506ae04b815584d609ea069c881010b242c2df40198112006444a407d98b20a4200cc089111e02243ae8859075620c400c81e116b9006604488590eba0eac00c81b700de120403e87fb0ed61ba44408965011221643ae883100de120406983e902a901f6044878704fa1f0442c875d0ebe0eac00c806f090222040c484470e7a021444481ab09ae353c525807d04820192261c5f716b9111e38e8978875709f400c80890fbe2a4c3e0427d846a1b9a0d1c27d0fbd02365848ac480330064046418d8b3e1684035408d81122252035c583011900660358089111e02243d28597011201bc2408b7d123608e436c86750cee19e433f83ab0a76150c48c88ad11c618ec50f86e91822158c21a88310eba1a8434d818d0c6a13f45dc801903460f6c1328588831b08e42cb83190cee238c28386e91822063421a809f012e1a6c31586ea80d7111c261808912c9006600c806a898702244404447811222542238089111e02243d2853f0112133c58387df0d9e1f02223c88310fe165c36c879e886f09941bdca89187e33e218ec4650c9105562cb85f70e362312044c089199605520e4c4e70316011a0aac089039221f40aa88d310fd0726652808882ab01bc0aa87d90112279c536858d107a1e042658347011e194c53b85850d0d055629f806f02aa02244f3883d068e13345368781039234d43fa41c9861a16344e681c9063a0d665b1873c8393270c0e48b78867f2ecc3fa41558112234c0aa41e18b2e07842fb871b162105560aa887e842f2ecc3fc415582aa0224037833f0e7a168c441875110561f64133821717562c4408f81250ca622d433589190e260aac2e48ab50852288210bc84f0ea212043c08085042d0cfe0aa8089054a220c3a8882b109e1f6419f80c3013a078443e86110fea231445a86790e2613e20f0c09d0b2e14fc2fb87270e3e19fc4718a0d06220784189433f8b2e213c3a8808900de12041f28781083233bc43e85f70e4e1c9433f869f06220c4c11e822b025e040c08089e709d10b8608f8510830f099453b415590fe055404481870e7a220c252884f10561d4428f8b6e830f0c3463188830f760c743734155811201bc0aa873d10fe022403781870f02085e43e841919dd061e0448b6f0e3e238c44187811a76061a0aac9e718c61afc677887f10fa20f429f84cd11062c1c3dd408980de022419f8df1067e085c04485a900de0f94170878d06b2030c1bd873d02aa2eaa1bdc06f050602221acc2e10f1a1e8c3cb872d09021da420c895106f61e82170c3590e7a1e8c24e82e10f410d6616585bb0b72152c223851d0f310b865b182350f160b844b8433f8f3e085e037833f17120224037833f042e030c02282830e7a01bc20b8a8110fa235443f434b8fba235461d858a867f01bc0448217067e0d2c1ac8df1093a2104328883e86b320f41a5c21700de022419f8035013a030c2d483e505061cf4133861f02ab047422d8154867f01bc044833f13d637c424e87dd0a361f6c5b18358867f1f6404489eb00dd085e19f821700de02246f88780842f01bc04482170d9a29b41a5437b810a0d66141873c869701bc24e87850f061de43948481010a1cf4460852f0a3a0e0c22389f8842f085c3e2849d067e1e141a5876e8507116c4fc421780de022453684c30ed905ee3e18bd102f62c4440b8a4082f7194c32d88dd0d26314a044c089173201bc044880102f60a0c4af879f093a01bc3cf84e10b161e5447e843d085e1e4c39685970b861e841ac8a1f0a0a085c32988b5123219e42e4895b0621085e2708b11042e1cf21acc70d0e321ac448c867f0c9234dc2e483130a8a04944d04217893e085c1e5848f12290a0e36b817b811205ec4af806e82f72004044828302f6165c1bd88f902f6127447e8435087a165c3a8843714ee13f434d8359143e13dc2e489530e4e08a433f867106250d663868719123219fc55a8bc1178611cc2f3417b86b220fc3a188250e8220dc0bd87eb013a20f421b888d162229043d988178e7a05a412b435984ea205c2cb837b06b1205e01a882d09a21aa21bdc3db06f50d662b08817185a138404e856106b200d45c685f51039205e04e887d0ea20d62141c801011201bc1418a6d0eed0dee1d383ab0752) (ReplayFast.packedGroup 6 0xc4a18bc5c3003a1f5217cc035010602242d18865081a114c17c811d092a11942e587270cfe2ccc4e742f98b460c5c1894083810621fc17c879d077a11ac49542f996fa036633a891916e1020e20080890b46020c3c6879b0f46103422980d9023a125423285cb0e4e19fc482889b11d61e2c04882f881b310344e580d901220be44024083806a078443f8453081a168c11c8083023a12542328be30b95100664c851087271e741a0c129173d0c5e229840d0cea19e448c861b0b9603442328091092210041e583408107114c20683170cea19e448c861b0b9603442328091092a1244200839301060eb2288c0c309f627ac20f85108a5f022443145118b4611cc58d80890f36218c433803516e630f467e87230bfe1fc2239c4f901121e6c239886289f7022441c44f9811221a2274c1e109d20f940ff44e983c20e3c41e887f05a21e7c1d584610b7e141411c8c7510e1130e23987d68927170c6d0827d08e704a42358c7088e30a146a1894716f1102e20684531ac2162a1eec0890b860c343ea828300390f1620587b887731e741c7c40d1bb50cb629f8d64857b29bc11f80950bd108de289850b0d41057621a83dd1439023e0478647011e2202082c6030d460f12047c4a902ba023c2398879129211ac0828d06811f11cc665815d0f4e05742398845011221b42068939112225242698239068e023c712415d88e612a42b1815d046e0e3c19684e910521fcc26187d703160af21c7c0c306b3350c49e8006814f099c2cb86750476029a11bc15d0ac611cc254823709f612741ac423789f61274274823710761f5c439803509a2202427c435989d209f641d87f31ad621ca11bc4e9065a165c3a68829107621cc36c834709a208dc13e854903320d6213ec125023e00d433886030d46184432d88b50d261c4c1b08363143e0e341e2423789a200d41dc823682bb11cc2b1849302ba158c23984a904fa1cf424e840d12720e3c3d18887108221544178759014e13441a38470814f099c2cb86750cee19ac48c88ad11c60aac55a88eb143e26fc08384290126029a238c03517860c4c5e2811d05c225f42388ab50e4e1c94482869f11d60314204447184ce165c23284711b6a0ed41b1868b0d2a19ac48282ab11d6024c074438f84ce165c1c787a1105a1d545be8e330cea19dc0b681750cd6246445682ab156a23ac0838429012617821c7c2670b2e2dbc39389770e3d09f62b1847302ba12742068939095209f43d18887108221544178759006a13441a3881502e208b41c781990a5d09f6254827d00f6165c36c85f70f2e1cb43c987950e4e1c7c33f88e3198e0c4c1888a1f023e065a25bc4cd099e1e520aec56308e6124c0ae42c7816a0b1a249c40d129d05762b1840d08e612a40ae873d092612dc3c6893912a21f6c46a85108a87103449c451196861fe2249cded08e50b1e46c86b10a2106160cd829282bb158c239840d127205743c687dd093a165c36c87da82bb103449c859112a20b1c265815d0c0e1e8a0aec5430926057416481848c0f1e843c582350c0d158e2398ccb126202242b1879a8c2333543158093197d1726044879a8ac7165c43486d917f1150e32e87dc8a7702243ea4473910607842548c850a050cb62cb8bb7109a1c94094832c8773165c36c834709a205b40ba80350626294c33a86770cf202cc48c88ad11c61a3c2e485cb1a6e334c50f83630a8a11c41dc8200846f165c18989dd1b1a29ec33b84730a9208dc66c452f94f6071c3388cd70c71147e5ec8b771cc506b60d686fe8a2333ec544450389d221c225bc40d127506ee25b8ca713aa06ec14a44fd89161b441b144fb89d21e7227cc7d7183222ba274c46b116d137e1e5852d17f5135e66a8709161512de05a8cfc8033006443244a98952002432344a980122202120c19b15ee1344120439b893e217a1c7c22d02e22abc0e04359997a172217cccab08020e6c6f288b8854b1c2c57b41e592362df429d86750cee24644718ab5143e01be37484710a1a10fa004c00900dd0786044886480df01bc152876903c2253c3c041e181121df40f2878908c21e045b5808903c21df20f2c0890efa10343bf82a50ed2079449e86f683cb1db43bc87750e521dbc4d38dab01721c9c33f89050cd20792152c2a505f21e24044877d08c21e0449c8785071e1dfc4c380890efa08e429f86fb193e0d621c7c0890efa114c5a9858a85f30a943c0849d0f0224e417c878486b322743bb42f98dba1e0a152c0890efa1e040f089310f090786206877f03c2261a120c6650c9e2a1a0fac5b50ade10bc1da84908013170c1868a6d001107862088d550eed029e1c7862880df01bc2e1830d12ce0024536886b014e12dc144418d8dca1284432415d845a133c30340d384da23643358919132e28542e4820f09f6057428186350dd902161368a83166501c6224885a80df022440640198032022403780710e7a1d7442c8b111756168c26f82670ca6047c3358919142a0aac25485c90b9610a4170853b0c45006600c80890fbd01be00c807101121f7c04e8dc903c21f0200cc089003201bc35387a480df01bc04480d280df01bc0448b5a80df022411c888906b2006416580891112133c29f885910621d7c03784810472021417c845b115216fc28288030ace2204378890b1186286c048818c810b))))) (q (q (q (ReplayFast.packedGroup 6 0xe3e47e843d013a049411e85c485f319e438982f8849302740c380b5120101062e9854f0baa11e45878317049201043a584ed10b501061e585d30aa6175423c8317049222a43a58051152a01042768420870f30c438643858d6e183c32787f50a4a0dbe2708c5286971fe4469878e849f1e543cf83db125e1e841a3824f080e143c66f43499152116446f4341874e32c218bc5d50ba611e44d942f98376141c0ea893f17ae2efa167c60f06c509ce06180be8083092402041dd8b3a077c0ee8cf704e5059e0b385d8857310f415c41ed8ba60ad40b3c16703d90ae628985b4850320c44698792843b08743a3427382ba0e2c49f421d85920f0a0f2ca7f0ec9078647181bb118616bc2da8ad5181616641c685e483ab10f467541bb8b36131a0afc22d1c59021e2ae8a4080830104043412f8106023e04f81770501020e4d485e2808b0a3c148819f033a1a5a00cc019008901be1898311023e049411382b90bce1c6448285468033006432340458032220200eca1d0dfa09cc67b40198106011466180190112279c576801c808b023c579808f093a020c02289f110fe12a40378129011e12d4041835104722ff433a867d0d6224643698a9d105611ac0ea8a01070e0d242cf812e80df023c0378abe811f01bc041804513e212a4061834f011e057c3ce87a1173a1e8a0afc87110fe12a411c8bfd0cea2464513887c825f168434440d988d604ba047c41103c1011625480450b9201bc00c852f003a057c04487f108d6275411c822d01b213e2037c045003231f40474045808a07940dd84a90186020c00e806f1105079625480c3010606ec022801d03ca01be208806e83cb1e7c0dd85970106011400e841109521f64438875302520d04235873d124e10bc1fd8007012207a459387ba808b011404184a90186087420b888300df139419d831706dd0116037849d010612a4061804501121e7c43f84811056213c0f2406f843a020c20b84a901860d3c0f080830952030c02284810112368c3cf887f0b2e20ac427823910fa2f4c29f87190e4e31542e3850700dd087616780890952212441384810b2e1e6c04180c3008a13e45e988650e321c9c50f85070dd2143421f842516562fe20ddc083037610442c741e189ca0cec1b741bb89520b3c2cb821d01121e6c3f880b503c214bc23581ba83c302243f8879b0106257c27c8ce310ce12740f0421d803212a40afc0c3050a2de40af80890dc907fe5bc8063043a333a00cc08305f210444ae81ff003212a4168834a803b170c186801d0a750d2e1a0873c83ff07fc438401985f20064041832d8822257218bc49d069d0be60ff84a9061a0224431831706820b2439e42eb8c362f6200cc08303c2104400c8b4703fe140c25442cf811221b200cc0830032029e272858c8033020c05384f113720062053c0a703fe0c342b080830952006464d841106a20bac39e832d05be0be416788731a4e2ff2196c34b0f190bae16487d883ff020c5c48083082e26440ff80830952030c022887e83ff020c5c48083082e2644041841703fe2a04168873d05ca0cb20ffc08313ce020c0ff82eb011d07fe04184a90186011443f81ff014f220c25483850e7a1e7c5be884f014d0e163cf8bd30e3234ec16687ba86ef2e243ec432d90fa0be646a8c0516c507fe041808f03fe1f64175c45511390b3e33a891916de21f213bc2df0f75090e16f878a83ff020c20b893a811f020c5c481e08107023c0418646825f02d46538a8907de32a2069cc450ffd023e4408083825e020c04784a901a607fc121873d05f20b3c273849d0b2209dc1e2846907ea271a165c347058d090e273849d0b22234c12183c504ee210443a888711da0d1c33a86b11232075213bc89b0cea19f448c86d304ee04a42358a27196e20fa13bc83b065a21ca121c46907ea395a0ffc08301a6139c648812e81a709dc0978083036e023c25482cb03fe1cf412183770ac2168c175838504ce21c409488ed0cea19e446c866b1232393430d8c09055636945da85cb1a2a10a46b880d30a9a067425d43858fae30f43e343778b4606dc1678871025223b431986428487030c49e83410e0107fe1f281ff194a090a175c7eb0f9e0bac41d42cb825e0e3c0474277811e326409741d1877a24aa097c0831996078206cc9890f6d020e04784a90106036439e85a303a202243cd812f0a861e74094846b070a2532097c1d101121e6c3d1812f081a25443d088b916c614c460241d1861a09dc04481d1062e0b2c17cc52308c216da165c2cb059f0d0443a42cb8b462df446a86751232280456341d19be2102c04481d084ef09dc171893484ef27ac64c847309f5074627c849d11aa219a06cc0d901121e6c141812f13921174225865e825f170c24e8da081b303641ee83e5050604bc41d846b03a207fc42041d182522294484412f87ca07fc141812f10ea11ac42a8759105e0f942d481d10f7e0b3c6e341d182520ecc49583bf04ed04be14184c305960474094846105a2074472b87af0f720e0c097888c859708e4269803514f605c424e896f0789036606182cb126a27ac06c8841107611ac238823913aa1faa06cc93513d6030c238849d04fa0ddc2498d6b110d020e04784a909d21cf441e808901061e6c1c984810771020e041840105f2036409487d70fc638843dc40d981b2) (q (ReplayFast.packedGroup 6 0x66c2678a4d0c7a228c53c827104de02c429c8541005e015a040c07b003a2034015887902521ff4040881104da02d454d8a89045a199c3e18a5b05be29cc0488a7f11050206406807b036e0074015887902521ff43b182c9010203ac17f80c90362136c1a28225058e32ca064c0b50252222c554863c81030074406807b005621e409483e501862114040841f1635020601a87fd1116066c268815f14f101ee00e880d005621e409487fd0f4e128c598881080571ff40158d830ffa36143d3402b8946279c6528811108a0a04445401d901a00740158081019201ec39e859d186e2f740ee887480f7350c03d40c987ca030c2c6858f09d6107a040cd430b1e163420b84cb00f61cf42ce80c9010224bc43f823901c22df2040c58d0996163c20b81b7018613cc04081090cee19e44718113041a00d44208cbb0f65044e1168239183627d2084cb7d1082221c3df8035045a2cf418786950d5e1aec04d40c98b1a132c2c78417036e030c59c893101021eec11680c9061e038633c8b8f04190326116883d006a2cf434a86af0d7621f404dc11d07b60d1c324840706c6119406283b515b210bc24b408185be0a145bc818103fe06ca03dc2fd05920aca015c01d101a00ac03d81e5040e08743a788750e7a140c71a407b8ac201ec3f487390fda1cec3f98129087230dc18985990b3631e433a86770cfa237446188e3136e2b543698d9f0b6a026c1c68a51091a22ec2ee84650d4617442ea85370aa20c043fb8067032a20d4262407b836e0f940618207043a1d3c39e82c900f62c6c26c85510362342420f83670ba2174c2bf847d0602020403b842b1b3501ee164874f016a09f41a7887309d6066c31e86610cca199c46c88c30be2296c34f8675144611942ea830107a23954116830f00f6033445e81be80f70f6c01480c911de0dca015c01d00322034089802b0ff22df433a86770d62238c56581d503761fb43f485070bca1b1424083db0fee1fd45c487eb068e1924203810908e900ae089821d0e7a01ec5c984b5043a1cf40f68841104a20dc3a08b7d032619d4015802f11b20b1c10480e083db00d40c9c0b514a6047c09281ed0cea19e446c86b1058e186c544829506820cac0668271032507b65be8b33102901ee05a807b1ad618f446c867516fa0f2a03dc07b0a06221a089c1b7061a07e44af81b103da1cec3f58035048612ec39d85d10baa153c2a98112848706dc0fc81b10fee0d1c232847719621adc1c2860f0c9e1fbc3fa851706dd07b612180b503da1d0c41f863d0cce1a7c27441ed859202d46b5803500f61d5c416885303e208b40f682ff060222a4033844908ca31a451182710d7619fc2fa8669061e033414a811f0327026c0c941e58ff21fcc6198239025210e439e8311125a0b2433b850f136e1eb404881e486f709c413788ba853714941c1424f85fa0a6a121c73d043b16741bd401d901a030c10e847105921cf42ce8c370a1a00742638c18803b030c23882c90e7a167428683db0b1e105c261872d0f261e5c3d182430a1e093c057801c89870b7c665887f0f762b4411a84c28a1b15844698ba2898f21d411a850f09870c44472894a843b203410e82c90e7a1674261837b0f1d130e2ce8ccb0fea0dee1ed84c6843b0874286873d06f61e3c39687930f2e1e8c13684c28a1b08741bd878f0f461d1c281c2350a1e0c4433a867711b2238c6798a8886f716344cc834b89ce1b7a10ec56111a60d2c103879d03f2257c10e81b10f2a1e443d0828184da0dea10ec561069602d446981f912be06c43ca87a119f21aec359867f0cd2230c544829504e209b4137819f0e7a0a040f681f104390a06469895f0f2a1cbc3cb872d05020f6c17f83011152019c1e984490b9e140c08f82e115d633dc62e4503861e08945d3857e89f7292443a44f98f4e030c6964459927a25aa0eec50f18de2cca00ec59d0b5a1c3438c87130cd619fc355831306222f14092822705c225f40ee82ad01d210d400e442d91d216b2089c3071152044c22c842d0fdd0ace159860d03d913a651184650977175417f83011152112646f84490975131e1368d7689872a2433088d911c619d4261415d840e1c640ae867f1b6d081e0948c370626161454c415d816a0064386871911b219fc544829506260c44137811f040e0b842f58cf70d92057423a44c386222f1425444bb8ba2153c1c1845988b2215a254c1d503762f5a249c267155912460b8857888e71d2c18b44698ab6174a22ec3c109190ade2dd85b9089e28b20b3c56d1606122a075c2b5056e364463580eb08fa059a21fc52908c616da212c58d0b1e13c420f42bb8a9616e427f87d285470aec151440b994a35042ad44018ba616ec54883f18a9616e427f838285772c7415d43a991fa10bc04e88ad1186238c53b85850b0e16b41f8850512410d061d4834087eb0cac64982ae87df392c5bb8b8c87bb0bec3598648879721045c4887e84e7175423c82730539010658785d50ba611942a8854f0fb61f4c3ef8737062e0f9422c814700810f16269837786ee1f3a1d1c51b00a3332c3ec4041988e1f3c32486b70c1e010429287d88083174c2a887db068e1cdc18b8b0f0a9e1f4c028845907a6030c02083a30f1a0cbc268869c87871f1c66487f287731f7c66488768727027438c8713120a1aac53b80871319) (ReplayFast.packedGroup 6 0x2c4439e82fd0ba61404205855b0546086c088406f803a00ac00b807d010e038404e83e501860c4c188811d023e049403783db07de23f42178435087a031c20b8b8913ca1254232847707ea21fc5be822b0f2e381c3cc40c790822df43ca406f86220c4c04380e1013a0d4406888fd085e10d421e810907de01bc5be84b70f2e0bec06340e193ce1634265809d06260c4447e811f086a10f408480e107de209441b80eb1081042608f882d10a61d5444380eb8456025604a8bd681c323f421e842f199602741f280c307de031c4618a17055e0ccc427851510fd031e1a383db023a1acc3468649080e11940638df3092d021e5fb87dd0f9a1cd43e880870cee19e4471861b0c7606ec0ea85070d061a84028878d0a360f141bb803517fe071415e819905c1021e1d1831080f7049401a84d1068e01ec1d286b5068101ee1a384d1006a120400c811f010e230c03d8199038a18dc31f86b10d26026a03dc34707b601ec2f5868b0d921ac4324840708ea03145dd408789a218e434681c5033201ea03ec0171672234c4af807d07b6021c33a86770d6222b4588873d05fa175457282a2810f23f421e8435013a0fbc1ed856106260c4408f8125044a01bc3a18825106e1e541148671127e32fc1c98599120a16242d6883d11961414270847280df034403783a5074e214c1a0879709a21adc01a82ce80df0c4c092811f062223f421e8435013a0fbc0378087115a285c0d58a4114ee0ccc0ad8ab119a618b4114817881a320b43c984d1006a1aa2043c6190626049408f831111fa10f421a809d07de0f6c0378087006a08a40668671127e02bc65f85990c56196c2f98a6b01770ccc26b40878db602741f787a111560d1c05d407d8f1a1f6c1ed895f0f9e00d43e884810032134403e83470cea19dc33c86b11186238c30d868f0c92101c0dd809b06c202cc537847507d60784362407d92be1f3c26880350e6a1f442b0848100320c4c1888bc1023e08a42f586c9068e01ec345868d0d62238c32481bb08e901ee1b083630662041200bc01700f6355c06883e501861d7c47e842f010e051c03e40878842021a03dc01700f61f7c068c0d10cee22b4588873d05fa09ca068c831013a0fbc47e842f086a10f4189811d17e211dc1e7849b0622089442c806f0f8215f442d84df0a5a0dac2c0407b80f6005e3ef883101a2027433b8a0d087a22b452086790c36285c5c6801710b2145444740d190620c4c188809d07de047c42c888f015b08ac2548095872619c203dc0950fbe19d4358807b11120c7442140958fbe0f94061842111fa0c4c217811d010f2a543af807d860a0c5a03dc677115a1d7c58884bb0e7900ae00e8045005601ec020830d010e01f43e387e90e721fb43f587f905f60e3c33b83130622047c11584a90726179a03ecbb309021f4439a87cd0f9e1f7405a807d023e0c4c52986750cee00b446c88e31512141c0ea81bb06f501f600c807d024a025433a86770d62238c511850703aa06ec2f286c508e9025600c8dd3062217ac25486c9070e11d42cd815c80fb02d41898a530cea19dc33d8031005a236416388e30d2201f414a835706aa12a45e68604810f07e40d884ed0aa22b744e28c7b116206a41808d09060d00ae015804100f70f0c1038bb30fad010620b858e80570f94061802b008207f41e1820710761f5c414884d0e9a32340c382fb016222d433b807a8083006424080410f8e1fa439c87ed0fd61fdc3fc809d05f60f7447e86770c322ef421a843d062211d45eb83930d8501065d9804080f7374c17c404180f61f4439a87cd0f9e1f6c3ee8cf906260c44359811f11c612a2015c56100820f0c103883b0fae21cc414884d0e9a02741328c8d030e02c405686530cb6236434985f300561c1430f819d033e049456b83330129010600c8481010e047c02087c70fd21ce43f687eb0fee02741ed834701a2194c32d86b10be619244c6838b177611d419986c30d821c24341859911f5034639d8a41162205a439e84bb08ca11dc65886b3142e0cbc3fa84e1093e0a6c25940419766010204ac3f3087a04141b284b906bd021e2408019012a1f1c3f487390fd61fdc04e80d1061e19d433b86790d6222b44618a170c36192453b8bbb010e2ef4361847481a302743f687390902006411280e10ca6196c06886b114b62ef432440e18e762c44070873d09da12ec3c780350485034604e86530cb61ac446e8a5b0be61924068898d177600c41ad84751a1a1d12070c58b068e0274588873d097611942478cb10afe1aec35986b70a6e17d450b864f097a0d6c06840958492010639b87cf0fb635ac10e878d0e7a13b402082ff060222a422480818b9e22c203dc677115a19d435881870f9e33e43ed40458fbe2ecc3fd402b806200b4022401d8186203400e802b08de1f0c03d822d010221e4094830f0cf2186c31d8c49006a21140648891035a08b4094830f0cfa1b4c1dd86790c76186c11f867b0d2219d435881b7106621743b0888b110603842678129045a295c50c8091012a119c2368289128205a42848d79032a22ea070c0ab053a0a7c181839e819313ac2c64081845a163c2c684170996211401a880680f7007427c802a80af220c69081c8805700744198761101a1ff40158879025201ec0408891062619d433c88d911ba18ec51882390032))) (q (ReplayFast.packedGroup 6 0x1cf4063811316621e3a089c73d002e234c0708113190a21e452487b88227005c18687f11a562a6a070c869190a21d2063cb310ff502ee00b80bb018e0384087c79b190a1e72070c01701a20384082c7f10fe6324427387f481c3038408288790a061ee2082cc9109ce0414084c0af0f55041611a83190cea2364076cda70fb1038600b87b70a0621b2068c2c9050a22bc18a40c78176005c063879b0f461e742068ba8818f005c06380e10fe21fcc06887f881c3005c07080af816a02ba075c4ed09ce21fa070c7d50fae1f74068c40d0b29031e16488d3115e21a205dc7a50ff6005c05a886b01a61f7c057c313015b236c383409588f603b2043c0b5128501c6273898080db0a2c53f8c0c802f006400b8885002e006460b406b97fe07140cc8b04808b1d7c61385d10baa154c180875f11520d2403888de803b0f445344017810e011400e80170b5202ec035873d162222d433c88ed00da1ee417283e90b7216ec2278e1080db2c4445a867911da1d3442688290cb617cc329866b013a08d404a406b802e011405d8087003a16a41f280c3015a1cf4212806b05ca16e429585ba80d7030c1f28b110cb617cc15786530d620d0472588b50cf2296c3358267013a01ac0948dcf154e278c187806d07b602bc059838b1a32089c114878a80d7030c1f28b110cb617cc1578a5b0ca619ac04e87b90f3a2f9c593811f00d502ee16882fd080102b600b801d010e2acc44782b71bde2c4432986b10682030c1f2865b0be60abc04e8a5b171a22d433c866b04ce1f0443b8129154e373c4f183db061e01b405780b30716354a043c481003a027400b85a907ca030c141873d1622099c329865b0d6217cc1ed82af010d0256187811f024a01ae133806b05520aac0ed86090c4e1af41ef84271559021e1a088fb00d716942d3806a808b007400b8087013a0114056842f151e19dc04a40ad808a27e40398a77116a19e404ac8ed0b9901162b08275061a116c14185b7008a010419f845700de11dc58785d1117e08841d68307021e125a037c45700dd021e00e8017061a021c0568463089e025410b40ad802e007410b89c9067d021e10b805188b616dc141843f0a3201441c1813708ee2c3c18385530ba101ce13282670fc9014622d85b7087e14641c184771206174200ec01d0f9a1cd400b83e5018601443eb8129010e02b418986750cfa1b4c1dd87df017610bc231844f00e612243e9846509ea17442ea85370576155417e87e70fb61f2411a842518b61e340ed8199042102ee1f2801d00a21f5c05687df002e030c2dd85b70fce10941ed878d0fb208d42828129062619ec34886750d621f3439a8b8508462614267894108da1012056c01d00a21f5c09480170fba10fc3ef88d30cc61e34116830f0cfa1b4c407842f089e1f4c6138465090e0ed45038a36810f007402887d702521f3439a80170f8e021c18986750cfa236436983bb015a10bc231844f00e612243e9846509ea17442aa80b518b61f6c0cf8294815b1f1c09485bb13f21f9c3e482351535026e2b585371945021e00b801d0fba01443eb87b505a2021c3e440958706153c6138d450ba5021e3e3807d84da04a45554051803a005c04387df13de1f9c03e87dd046a0c444f787e700fa1f7411a845b0b6e141439b867b0d2201443c683c5170e116c23b8b0f0ba20c0c29b88a913a615a203ec45b0b6e1cdc03e4087803a005c141845b0b6e27bc3f380870ac208d43ef87c90f8e09b4186804118d22a6c232811d0baa125c45f83970759021e22d85b70e6e1f7403ec43f0a321f4c23b85d10aa615cc454849680572fbc514851910fd007600e802b002d01ee23281d0805727a4227842f05c6152c2dc807b10e20e0c09484ff005501ee4f4844f05c6152c2dc806f8a3a0e0a015c3130cfa1b4c5f6401d93d6005e00e80170fc200ac43c812900de1ff41898bab0cf21cf430d8dcf0156275a037cdbb10f100ae3f0802b112a01bc6c1884480df220c24e806f1122225429e87a70472134c01a807b061e049408f89a302e21f0c0ba816d106621743b0888b00fa194c32d86b10d2617cc04d407d9622334c39e820305fa07ac234407b813a19dc33c88ad0c3618ec58880cd038a1cf405589a480df225404e87610ac2257c4698b39108a1e9c445806f045a01ec593406f91a61e9c44184e1006a15843b1817a80571f845d987fc802f00741f280c30056005c0378cc9013a20a4426874d00fa07f40438677115a230c4718a4114ee07542c38c6d0a29021e664874d109a20a41898311023e02b203ec06f19921d3c1dc807d0cee22b45208b1102d2124439e887104ae1ee203ec3b900de3324469879d14721584664874f0e9a2134414809d11fa2f041898311086a10f408f8225045219c449f8105197e13d42cc86530cb622d446e86930e2616b428284f70b0215ec2a8855310e601f441d83d107920c14032838308f6175203ec03509a212fc1b281b907ce02ea037c7d7025230dc189859d0cfa1cf436982fd1266294200bc02b003a005c03e808700de329404a8677115a2c4439e82fd0baa2c3c5848afb0ba611e41c1855700ca0f344568a41093a201402983a8812b005c03e80870626047c1888ca5013a23f421a843d07de2ba45be822b0f2e1e4c04a406f803a00ac00b807d010e030c0378677115a) (q (ReplayFast.packedGroup 6 0x19e2023ccc30312139c4d7804680df20346428700803f007c001c07d001607c4043873d00e6026c03880030fd21ce43fe80830fe5000e037859d015e2ec408f81290132024c0628829109a1d3443a870700f6198446c82a9115a238c33a82790a0e374c001406f80de21e2038c09b101a002c03887f500fa002c406809b00e23774057409b80fa2034040840d0b16139c3fa8cdb176101c612884ed0312149c24e84a10b020da403f805d036a01c2043c07d01022034005830d018607a404d840d010e1b7c16681e90312139c299849f000e016402f869902a6113407780f6810f021c380409b8102002c4068595190a026c05681e9075e001c0108059131d02b6040807d001607a4406894f190a394c04383fc8137002c406808100fa07a44a78c851ca6021c27883fc810f04a404880870de901f60618359101a0204005809b0e7a321454987c700fa1f5a04dc00b18c61f2a041c12900ad0206406801701021e6a03dc2670b3a19bc33586750e1a0c442d6819707c2182a02bc2670b3a0c4c33a86770cd622b415482ab11d623240ac808b0132176a028c685066901160b28b78808326fc35688ea803f275c17e8a67159d006e6fb852313922f84689400b802e2034005801b0f361e2c230879f0b6e141400b879b13921e8c11a889d0f2a007c3ce812900a2377a00fc40d1bb2324200dc0171996234c652858d099613c400d87b70f7e1ef43d98461190a16dc3dc8505077a0d1c2b2853700f6174200dc58d09e2132c00b886508c232142db850510fe08d44388ddf0cf61a4402b400b8036030c00584590f15002e406800b0f4e1e7c00f850f12621e8a00fc0170f361cb43c9879712621e8c020879d1bbe19dc47185b5085e007c3c680a9051212bc1ff404192621e8c11a80170f3610346488b8912a2132c3ca87a1068e226c33a86770cf61ac447186910b5a07d42c18c42801720340058ccb11a62b44441400b901a020c4698cc300820114652800a80af15bc1de883c808b203400d8083008204a466180c3115e0c4c33b88e31296015a020c01b101a020c0208c8510e101064698c851986005c18680c3008a127449e8701001704a404d800b046a377c33c867b0cfa186c34786910da62f645e780ad003e2114020888a815b0cac19488251ae620b2005c8910eb220bc42a800a81371f3c3ee87db077a08d46ef84cd18e5020e40680819996005c432404591a6139c0c58d410512098c0d28d7c80830ef4266856e80771a6c2cd8ce8801704a401d800b17f900ee0948233044e01045c1803a808304a42c2842c807709ec13c8099012605bc5828cd3156211b42fc803b010216b201dc70d0e321c5c35885f50da61024067848b06aa00ea00fc50f046a377c52286770b0a166c45688e304f6026400f401b802e006c022808300821eb43c587ab0f76005c3db84e7192201bc3dc4041802e006c02285a900821e3c6e287f50b6e141400b87f11392139c3fc858b192208d420887f317fa1fac09480518cf60ef4348809a8083005c00d80450106014423089fb0e7a02b40588041025202ec54d823510fd02ee020812908c216dc4f8843f0a320e0c04380911a910106230804110e102c600b808308c202b413685b700821f5c09480b515122a6c333823514b61f7406589f1087e14640488d49070501062068041124502b62db8df70a3a0e0c05680b1025237dc2db851d0706021c04884ad148502c64e485b70162139c258879d081a0fda058c423192221d411a80b51b4e2a6c330811f024a22b4336874d105209b438888c70132024c0b78ad70bc2076c15340ad8f1a2fcc273823519222cbc3eb4051802e006c02280830faa0144037c129015d014600b830d1bd6218c2db89f900a2010439e88691a562a6c08e886508ae01bc23b8b0f092e22fc1d6408393d2118457c879a808b006c3e080170b52370c3fd80830fbe22044e4888f016a0112041c01710d616a46e180a905c616fc1ff84ad1101006e00d8c288103166c00fcd050b5a16d42c2843b003d002e33b892d148a002c456843b086616142cc801f8d3609ec04980828037007c09480bb0212007c40680bb172a04a4189867511b2006c0768129062619d446c80811b4e140c3ee408182520c4c33a88d913e212746d387cf05961f6a00dc129062619d446c801b0cee22b400b8849104e1f5438388c7010202c40b78233044e02b205dc01702520c4c33a88d901a602ec068879f03ae1ffa069c79b01a202ee5ab873c810304a45fe8677115a238c46388c51a0a05bc0bb80930bc617a4674859b046e22ec21d892c803f005c05d801f021e020439e80d310f21ee446984fa81a7005c07080d30f6d038600b80e1022621b2070c01711a629240704081802e0204436811310f1020600b8105002e02043db87b901a710342c584e70f75020600b80d101a620a4426874d01021f5a069c0d31922140c07540d3802e21243a488270faa020605a8da70e22198446c8093013222b4040401f8ff622543e0801f0e7a09b454480c78b3a198446c866d11c619d4478401f8ff61e943e08017016a21ac06987df003e011444740ad918e05dc6694045815a226a00fc88110ee007c02240818cea020c18882270ce101163af8045018e0204180411398ca3242063c75f0ba62c3c18b854f04ba37fc3a540bb8176) (ReplayFast.packedGroup 6 0x53c192413d800a054409e811f063d09160e48592825f06ac097407391a201ca121c4f10382164a0a8c0a702a200120cbc2d9032d0906615820081d70b04075831f02a2009a06ec2d502920372016c347077a1a4c34f870f080e102401683e308da08fe2f18212807719cc01d40d38ce6034a057c673015d01ae339806a82af19cc0ab42018ce60802096c673025908163398204846f19cc5b242338ce63462113c673182508863398628843b19cc58241318ce604c210dc673127d012e339804a843319cc35042178ce61812109c6730bcd084602d8145167d083604e8c8b04fd018e0318b18835b06b406e42098e7e028c00b8966840f096468d88f303b1080e0a780de83ff07242c741d183a216ea05dc59d0175011620a804483fb120420e41f98902107a0fbc48107a907d6240847c83db126460a41eb892a30520f4c49b182905360a68c1482a3054460a413b8276305209ec13d182907962228c14829f053c60a41e187a630520eec4791829075e2288c1483ab115460a4143828630520e9c40f182907462298c148393106460a41c5881a30520a4c1491829070620b8c148377006455141b9876e10ec246409b8582026a06ac153034e03544d6407f80f201fc0fd8a5f03a5052e0a586a4821f043c18f814b00bd06d61798a3d011906ce591807c8363133461741af836e000a0d6c1ad0272011a085c2c505ce0ad451f80051a4a084c08541ad81ba0c7c17781528353029c192407d846201f2062c0bd004100c60188aa0813703ac04d813901b5001600280c481d700140754197800a0e6202ec00500b9026e002809a830f00146ea417f800a061a0acc00507ad054e0028e00824b00140bf411f800a2672087c0051b29042e002810a821300143d840dd800a2e6a06dc0050c41029e0028ae080cb00141824061800a0c0202fc00513bd01660028b0c808f00145174027800a0ba2012c00511ad008e0028158804300140324007800e001600280210ebe0d2c0874021800a1d7c01080230d7210440d44023804200143af88e1008d008600280a70dee009435c80270ebe00144ab86c700b225d4010897b12621b7a010c00512ae04943808153077a08e4002895700321b54084828d00c2017c01080230146362406e8307023a174c29b885080b30014363811f02121d7c00286df126236e44bd4027800a029c37b80250d721b1c0cb86df023e009c4ba82410211009e3af810f0b1e1d7c270806100b20a1c16980db04c100963af80250836258401384e50685065e0d68005014e065c37b41ad82120014132826d12ea0afc39e419782820014092870100b2018402f89590042008c06e8091032e25d415f82d70e7a1bfc2ce8a10832f0164030805f12b20014010802307b6037404881250e022ab421c811385ba1bfa053c00502261ae43af80a70359009e092875f004a016401380210b260dc427583d8824b1d7c0028197082e106435c80478dee011c36381250dbd06b600286de8353257436f41978b1e1d7a00ec4b5003901ee03d8dfc8327204c6fe418b950237f20c4c4b50431061e5198dfc83032ce46fe417f835e37f20bdcdcb1bf905d625a8da282cb326c6fe415f994a37f20aec5551bf9056e25a84f282b312d43814155896a06ca09bc4d91bf9044e09b872e808f011c3af410f8b1a1d7a012c75f004a1cbc023cccb0ea50096087875f004a011c0898b890ea5044e3af800512ae044c395841b06fe018402c80270042263c26e855b06fa0552089c75f00c2017c02c80270042005c4ac833708220dc41ca83f6808f1d7c002802512ae043c3ad823900c2017c02c8743008e005c01a8959022632143a74113821202d40948a54808f0014012810f0e5605640898bf5008d044e089810f0eb6001401289570e6e37f46dc810882b30dfc1be875f00c210643a9849d0ab6055600289570032351c36a4025821e00940ac872b0ea61d7c0118021136a0dfc1be8061125e05520acc75f004a043c1bf837d00c204dc3a18753093a2e240aac55b1a8d04de3a98125821235ac5804025821e1d6c3af8025024a1d5c26a8752824b1d7c092872b02aa1d0c2728752824b1d7c084875309ca35ac3a14025821e1d6c030837f08fe04240138025000a13246fe81250e8604dc0aac7670ebe00840028023136a355438041258ea6009c3b3875f0042001419c837306ea0f1c20d8701024a1bda0a9c4d1023d051e1a38ce11c9d04de6b586f6824b0364084411f8eae044e24e8752821f1d7c49887528213350c39d4105848a35fa077c2db1ae903b621c89be81d70c9c190825305d1032e16285ba80bb0b0c02e814514560ba4065405d86420c9c12f82e8803b0f4402e84ef0afe157c00e40e185ba16e2069ccaf02fd03461188a648197092c18f40c5864e0c84178899c81770aac47f85ac8163024c0aa40af9a0a0ae40dd869a815b05c4118827f0c9607da04dc327063e052c1744087946a26fa041c4eb12c102064bd84a110fd01f60b881c080f715446a5401b89c2006c49c407389a21952038c3bd188101be0b8826503362d0202bc4e30699011e01187a8803f350c00380a902c20a22005c5af0b3a202a001c0030016375c00b82e507d237a42dc400392e60204061807d0006007c49e86ff001607c439e880d018624f40378129008e20ac476805705d6)))) (q (q (ReplayFast.packedGroup 6 0x9444b682a10502015c03f81f6808b008c39f800d0192011200fc00d02221cf406481f900461cfc469806d0302095411680850fd61dbc3f481b909a204a4611806b068e295453d867902d605cc34780330439003600f896711a6008c39f899b04aa044439e826703f200340b886f31845003646980230e7e266c12a818102221cf400d80c903f201442708281001a211401a80591a2e185c30e88dd0c1e314a02cc1f9034e1384140810507ca02446e083ff067a02542508059004212bc0f7858100f207ea006c26707ca15842ce800d0cd608ec476867711c626fc459843b00e5003609486170ca619d4345870d17b223240588c7717822ff45e189bf042e034c14181bd08761a041958825076a0032028c1f900461cfc09488d313360954088873d04ce03240c0801b00a2220c41e80350c3e024c03286170ca619d45ec88c918ee20ac0694065825220f413380350c3e024c268859d0cd608ec03240738866099c33b88ad04822322032c59d025223b421682ab0cf210a4083868f039e0882028c01b133607e4011873f11a6095408881810192014444181f90ac2008c39f81110e7a234c12a81290b3a249c21d84330b3a04a413388ed085a19d433b84f7047622b410088c880a31cf4441883d0252266c133803500d601cc30f843b08660264268803502520d1c28f8065019e02cc0288379180d04460d788d3022201ea0d7c96703020466011873f019206bc022c2551262087a00dc01b11a603240fc81810b1e0464181804480370324011873f0412006c0c0821f00061e0210fc153107908260118208812f10e407680410e32025c33f890501a62322104c93104ad07e601181ff126206a412b4185802e06a40c6415390361e02011c9310046097c02f85d30aea1632086c8c90e79008e011878111a61e7c0c0858d0192132c41e810d030a1fd2087c8d30f3d008e04188e1030220f43b9810f02a60bb439e802305e61e7c3fa819b09a20824136899b05ae220c2ce81f880470604276802284130a941044153914e054a104cadb118a092c1048295021d08260c18781030235ac4f8883c83eb120c3c041a7870207d2086c9bd021a069a036c771043e0acc0c6820900da09dc15686de84ef01b413b425784ae2192036c22f00d90ad614e8382856708bc0548007855a001a12bc25710310abe0dd873e83e3260c39940eb81d61cca0cbc1970e65018e0f880628137026c399407f80fe1cca077c0ef0e650416082873280af015c39942ad93a21cca153c3e90e650a8e4d88732854314cc399429f941e1cca084c1090e65036e06d873280b30164399404f809e1cca14ec5210e650a6e1728732849b0934399418f83e2063a0fdc1fb0e65014e0298732852f14d4399425184a21cca14ac2d90e650a2e1668732845f0b7c399421f85a61cca0fcc3db068e33fc26041e7805e08ba0c4c2e70311058e5688a1e80570b7401580e082ab079c399414d8a0a14c40a6856682a7054c192414d84621cca022c1f9008a05545bc41198b1a174c2ea829d0ae204640a685b68223093c6a58111043e058c0aa422b979631dc188822b04250a0e112822d0b020a06293873281ab236433587050416035213fc53f12322892006c363001a0d7213ec0c3030509ce3b98868830f061c3994271910a09be00c88188447165c136854d04460aaa131c50f189509862878d6f118d097632b88c884b3066c0bf4257802e1e020d9c19b108a14fc61a873d058a15646f38505046206ca114c129045109560018768845308e455c41b99b2e1e3a0cec4390b6500c62f78cb6805b0d1c3498031052602d40ce819f005906d661783bd006a1c3c0da869480e71674473406b845206640398bc280cb00d4094806480a300d41a384d10252005c25e86e30dc2190434986d300d60d840dc8050819f033c4a2861680cb019c1df8065126613f2035c0b3042608a4035424b84aa1cca09cc05b0272046402442478496054c17a8247063d094e16d873284970c8419382f7023d05660ac8aa2847b0d1c6d7840907c202cc10d4123824604ac10b41f58a9e07d46134207831a081c49b41df84ce077c2e0420785ba1cfa101cb251695059e033823d02560f04030816683fb04ac22e41f58ba6046c0fa41e982920c9a0ecc3b103d1073e1c6838906c9072e0cd8aa4836b19fc53841a9838a163a0d3cb1719a216320c5c1c1031506960e98202822304444eb413b82920c92089cac30375038e29b85ec81ab0a9c2c282ac803b001c0b0801c817b22146aa887e803b044c06a813b017a038c00e81c91ac5044e09d80d5007a072c0d4401d82fe02f409d81a501aa00140da8207034e010c4c980e308260074192825b112621a466e8112803b029c18d801d111d069e10380bd01aa00140d381cf0496029c18d803d01c607640fe84ed10fd092e05e829c839f02f406a8ccb03fa073a0d3c24b027502f609d81a7017904ee06a80050276047c18d82a0849723846b140bd817a0a5c51e8020840f06d40bf82071996264c6b38884840f03541258325040e029a125c0d5000a096418d808c81ab092c06a420782fe06d444b8d551086030c4f98206839f038c01e80a70119053621581f48277073c06a803d035104be0a6813b004102be471812f015d00ae2dd844f0055092e12381528493010c20980e482a3) (q (ReplayFast.packedGroup 6 0x2f2c11585fd0112196c349870f13b200da00bc34704ce000c33a86770d6222b43248ad311d609e4236816f0c29004e21c80ed0e2e1b4c53a87130d56245c38c867f0e1a017c335859d04ce010412e809f040a0c42000c267000619fc482822b04f609e4309862f00260002001c025110206140948019154600d40198003076619dc4568171002e063423089f9021900d6012803500aa0064551800311021d44415800b007621fa02ac185101900d644188950016224400c8017031a2a8c0018035065e0cec42282b1038a12ac2c54035806a225400b818d00aa0cb44224055802e063421788950016224400c8aa3000608a40eb81e5073500d644a800b1122005c0c680191546000c01a809107ee22740e28b1f108900d600b818d001622444f683f9108a06d40e24033802e0634019844b053616ea019c2a3054e0ad200dc18d133601fc132800b00f219d433b867d0cd61ac445686d3011e2b6c0d58279011202040b786250bbe17a431887050036077c01a8237033e048c0fe889f077600cc119401b933601e433d86910cfa1b4c0c68677115a2b6c132807f01120144382805500c2067c00d821280c305ec2c6405580322a8c39e800b0102266c0c6801700ce04ac1e0806100f61234184805480f7002c0408019154601ec441898b108a06c40b34079801601e2044c08f035634f413c407f9062002c417807f010719dc44d407f915a2b6c3c98ccb105501ee168840080f3226c040406d954605544fb405f8b3a099c11d400d90fe00743fa87d904ca030c3a8830d15a2220400688e11326219441e8439077a16d438687170cd61b4c4ed8485020611944ca880b0b3a01b402f82a900ce076c096407780e6170c006888080e7091c551406d890a1234232811d0bae16c4192406b813a081a032c50f1b31012e11882670926293c05683910cb21934025405d8b2e05c4131405b97be0166005888080af202c5ab87f480ab01543c2800b0f0d01563c482350e521dd45a68051915a02ba015c50f0872258c2da400d80a2002c551858f08360724006806d010200ac02b8c2f0a7e016c02a8c4d0a1e067438f4057907a220c1de846b0b2e10e428785aa8057163c0e48aa300160abc006808100da106c16b802b107a0ef405e846b02be1e7c1d5823100ca1cf470e86cb0dde3444687856e8057163c157800d05ae0724551800b0102106c6178ccb0a7e12dc2dc8057029a09fc377400d8b1e0abc0e4841b00a22a8c005800d108221fc617834708d6393c486872100562ad4448400d80b206dc028899b0b1e0abc0e4841b00162a8c006805d107a2f7c1de846b00ca1cf4031825301de2c841a9842f1b1e16f414b838280c7168c235814105ba363c193832100c608542e5802106a601dc217821080cb1564065809b0a0a10bc118856f0df2121202ec2af03922a8c20d8c2f03e208c426785a9036e355423581b30fd60b740c485b90e7a14142d1891e801b01442c781c908362a8c0068c2f19ba015202dcaa30b2e0152006c58f0392003402840598b1e072420d800b004a20f43cf80bd02bd015e6aa879480ab355442240519546002c2c7841b082a072441c88691aaa05fa024c00b010100f609780e501be00f4062404784ce1674131403b84722ff433b88ad11c618442838ced00750116118850f159100060bc8001014100d633588d904ce0a3c0d0805501aa082c07485a7055100ce23384308047099c1064015849a03aa005c00b002a1912005c18100a2011c286856100461cfc498882b0ea2002c022803500ba065c39e8033094e3374139403389a228ec2a28549068e11ac4cd817104ce23d455d86530cb610ec35886930065011e2868051002a24c40a94033806608f201ac0490b1a0144011873f002a132c27084ed026e1e7c3a88035008e015c4cd80dd02a5015e04e8adf150a290432d865914b617c406681c303ce04040cc813080a30324466404983521dca023c0230e7e092c14a81e8808b2e642b0802300561cfa005c00b12622212011c00b0375005601288d30106005200fc2590e09006e05c8290802b238400a81810036002c2b08273110a20f43cf84d10336051a00dc00b04e2072400a828d0016164c00f815100360174185401b8392164c00f8151029e008c00a828d0182012200ac0150392020c00d85950b26007c0a88045002a0724041801b029e16542c9801f02a2008c00581e103b207b2022c0a70fe9008e02d81170091007e0a780470aee04e40f6401b801609c200ac01511c21dca00ac00b110a0034044873f0fea0b740d6400d9c762212005c1f90192003400d801f1336234c49881810b1a132c41e879f11ee0d1c1ed882b0ea2220c21c800b0e1a1c4c35888dd0d1e1aac201803315b20fb42368899002a12f4260820f032a08fa005c4390e62002a00fc025021e007c064883d0036008c13287f500f6275c1278d4b09a202ac0c880e28047007c011873f1692061a00fc1f900461cfc39e8267034e007c44188d30f3e10fc1c18d8f16920a6a00fc01b07b61cf413381f90b3a10e437e401b831a2384006c2090302044439e801f1336099c011800d0e7e006c0fc81a70192046439487770eea1e243b7859d068e111c0f9804509da1e0402880c70e0e0a3c05b819f00ae142c2898157166a089a02bc59d085a02ec610812280a3) (ReplayFast.packedGroup 6 0x1f6443280031032007c5aa880a803f052402a801585860c82006c057001a1fd444080070fb2005c441800110561d44005887f006605dc01a400d90ca001c3ec87f5002e220c000800d0122231445a8713009610e444085b500162b42009c05910fd003643287f51102206400387d9002e220c000800b10fe004c21c800d15be0982009c00b10fe20640a080010392091407284cb0052004c0a581cd00c204ea009c0070fb21e7c56f8adb04622e2a004c41519860ff2000c0090032220400387d90012000c3c0800b10fe00840098865014a10540498001000e1f64004800318c21e02009c01711060084405859d000e1f64133801f023a002c43f800900061e0400a882b0ea210e400980ed04ba20f4386871902d219ac33f80ff0632025c1128d1d0f3d008600387d90012000c3c0801f027e04cc010828b00d9007e005887f000e1f6400480030f02007c05284150126110c49480df01ca297400083f901ea0db41ce4001802e220c405859d000e1f6413383e5001200544158751085e117c4df804104ba0e0c386871909ea19ac33f800101fe2f2c0698bc302da085c045896903c5007e005887f000e1f6400480030f02005400b888310561d440c684390886202c133859d002603b4020883d0e1a1c64048841b0cd619fc07280ff0086025c3cf4009804e202c40c802f02821e040048015032e007a013c819005e051409a80db052a009c18f402f8886202c03187810012206414a80150212007e61e87f4802301dc3c04009903200240a28135052a018406d831e801322040318781002e220c00387d9003e202c40c8295002a20ac3a8800b021221fc3fa804f0646089412680db0f3e016c07e800901220104475843b0866194c32d8659116a23642f8871314c2141c10d8219005e01d430081c700220132004c819052a0c8c126879f01b6007c4058053002e220c00387d9001202040448079022a0e0c07b807b016a10bc04381ca809f206414a80171106001c3ec801f10161674133806700c2013c0358091008223ac217865314060252035c05310320a5407d80f3089a03c2031c05300af2384440401f803e2062029c017110600540298cdd10c9014e0298818803f015400f4053802e220c00a8865000e1f640298cc90f01014e14a8141064e0c8403380da80471a94046401f852a026a00ac881002a007c00d8818803f202c14a81490212007c47081c503aa1e040f5846500460c8c06d807f1642244c02b40239016007c0e2814903aa07ac14a811b0045007e4328295029204243fa80070fb207fc00f402381b60c9a00fcb550f01005644080150037001c3ec800303fe1e0200ac819002e220c005887f0516052400d859702121fd400a879f000e1f6463f84a480370154044832300fe036a00bc01f1032014c440800b10fe008c00387d900061e04415875100361fd42c788e1083616340c6883d00c6202c1338b49002e05ea031c01f10320064168808f0b76113c1f8401b803e20640298881001621fc0118235000e1f640018781062219d446c88e10035014e00387d9003e20640018781009707fc44040238536027a00fc2dd01420b7402580230f02007c440815f0092038428280070fb2014c3fa810b0b1a056440584f104ce20f453b8b5f1141014e02580230109012e0118781003e22040af80070fb2090c41e81a910ca10dc3fa82dd0279008e00f888102be01240ff8993107a355416e8072803f1e7c00387d900c61e040298adf01c214141868881001621fc1188023003e1fd42c7804b10ca104441e8b4b00d62e42025c58d0996002c43f80070fb220ac04e8a410cb6196452d85f30be22d644f180d100fa06446af880b07b6012a02dc00b0f3e001c3ec817500b605940fa8864814324dc43240238f3e014c440800b10fe08c40318781000e1f6456f80a10fea163c0e281c11a72219441e8023101502863cf80531102002c43f823100c6001c3ec8adf01420b740e840a1800e1f64132800b10fe1e7c3c088650306083441e818b02ea2bd2031c8810016007c3fa858f0b1a106c0ad80a105ba018a050c0d70249018e440801f0fea163c20d883d11c221940ff800b00a60e84190880b00c600ea00fc79f00a6001c3ec8adb0ca6236400f4085800e07d43ec405384a6027a004c45f00a603ea003c00710320b54004828480e3132c208883d007f0ef4101400982c21b7a003c30d0012095c0038c991105001e18680a1000e34c439e400791020c34004825703521674440800b000e2b4401f879f045a00245228780807f0c34050803e80130c340508009007f05f4144400991021e7c00581a304ea1cc439e830d01420a1c17188830b3a07fc005887f000e0a2406180090f3e01c441e8193083602143fa8113007e04fc010805f159900fe072818f007e017c5f24007861a08bc00380a1814602a412b409f8b7216ec2a5829d1bc1026e14f86de813301fc044406180ce01840104095809e03e2049c44d07f5023e01b8080806302cc090846d006102262ea8aa28103174c551407f83ba2a8a03dc15d154501e623d8aa280cf0bdc551406185ea2a8a02fc303154501561768aa280770bcc551403785fa2a8a01ac265000605bc44d86750cee236445680510522397446240338882231a00dc26504ea291c00d401787b60ef41338003002e))) (q (q (ReplayFast.packedGroup 4 0x1e044058881006e002c43f802b0e7e050400a4011801a001c3ec80110036206400980030f02050c05281d3007a017c011401b829200ec1928099023d004e43288191102001c3ec80171106000441587510092014404140119102004400080070fb22b7c3cf800b10fe007c118880b149e19642f881ff0f022d2c41e81c10b1d004640c801b11010036010800d0fea004406c87808023015c00087f5001a0084009826f000e1f6400b888310ca009c66480108027001c00987d8804300a400387d9005a1e0400188190292000400687f500420994432802714ee22d4389802f04b60c9a017c01702c6220a016c143001a1fd400b88830002008413780770586202c01380a503a607540d2824907f202ac1ce822301ce03d2013c00d04de0b0c405886500b21fd400680070fb2099400b8883000220ac3a8887f15a2011c50f89e1017605dc0b787190852041c48281ab0bc1008600387d90fea004e132801711061e7c02e8012801b1fd400387d9002e220c000882b0ea200343c0802119922204432800b10fe009c661815f107a133405a802d05260d1c3708717033e111c0188c03024e33b410d4027802e220c00387d90f0222040058ad110fe3324432879f15be016c118803f004d0086010802983522202013c06f02ca20f2010c781000e) (ReplayFast.packedGroup 3 0x9f403480388023000400387d915be00244408149001a000400387d9002e220c005887f008e202c16183a0801309bc001c0110026005443280031102003400e803b0002005c441800b0092330c568858d107a132c1de8009028a04d405f82988013003400b8883000a0c9416182251016167454540039102005443280070fb220640018781014a002400940158026004400680070fb2005c441800110561d440288cc90cee1e04440801d0092226c40c40139102004c4328001000e1f6456f879f0022005c441800b11c221fc56887810b1a163c11880708027000400387d915be1e7c008800d002e220c21c8cc904ba)) (q (ReplayFast.packedGroup 2 0x24001800d000e1f6400088810032002c40c802f0292007438c878103520014482886505862c444054009910200240088001000e1f6456f879f002e220c0018597001a20ac3a8800b10fe2b44017805d162608c40328047133e1c6438a826904d6202c00786410d22357c2ef8045032217ec41e81bf02ca) (ReplayFast.packedGroup 0 0x940028003002e220c0008881001600bc6d9870c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h43 h44 h50 h58 h59 h64 h66 h73 h78 h92 h113 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1128,(R Z2169 u122 122),Z3380⟩,⟨⟨(R u71 Z368 71),(R (R Z4155 u50 50) u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2435,Z3620⟩,⟨(R u7 Z710 7),Z1595,(R u113 (R u101 Z2738 101) 113),Z3837⟩,⟨Z895,(R u101 Z1901 101),(R Z2911 u128 128),(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4077,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),(R Z2273 u107 107),Z3439⟩,⟨(R Z462 u14 14),(R (R Z1392 u92 92) u123 123),(R u121 (R u113 Z2523 113) 121),Z3670⟩,⟨Z765,(R (R Z1655 u92 92) u128 128),Z2788,Z3883⟩,⟨Z940,(R u101 Z1940 101),(R u57 Z3117 57),Z3994⟩⟩,⟨⟨⟨Z186,Z4110,Z186,Z186⟩,Z1209,(R Z2353 u14 14),Z3515⟩,⟨(R (R Z545 u73 73) u107 107),Z1528,(R (R Z2618 u49 49) u59 59),Z3752⟩,⟨(R u78 Z796 78),(R (R Z1761 u66 66) u97 97),Z2813,Z3915⟩,⟨(R Z992 u28 28),Z2031,(R (R Z3210 u122 122) u128 128),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1231,(R u78 Z2374 78),Z3574⟩,⟨(R Z596 u92 92),Z1544,Z2684,Z3791⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1842 u44 44),Z2859,Z3935⟩,⟨(R Z1044 u5 5),(R u57 (R u43 Z2076 43) 57),Z3321,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1139 7),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3386⟩,⟨⟨(R u1 Z389 1),(R Z4159 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨(R u7 Z723 7),Z1603,Z2757,Z3866⟩,⟨Z903,(R u37 Z1908 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3958⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,Z1187,(R u37 Z2291 37),Z3449⟩,⟨(R u78 Z485 78),(R (R Z1469 u30 30) u31 31),(R u113 Z2568 113),Z3708⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),Z2793,Z3895⟩,⟨Z950,(R u37 (R u7 Z1973 7) 37),Z3158,Z3998⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4114,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1215,(R u78 Z2359 78),Z3528⟩,⟨Z557,(R u78 Z1532 78),(R Z2645 u123 123),Z3757⟩,⟨(R u78 Z800 78),Z1788,Z2824,Z3921⟩,⟨Z1000,Z2049,(R (R (R Z3233 u31 31) u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4136,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1244 57),Z2385,Z3579⟩,⟨(R (R Z621 u5 5) u14 14),Z1581,Z2689,Z3823⟩,⟨Z864,Z1855,Z2882,Z3940⟩,⟨Z1054,Z2124,Z3327,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4063,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1151 u31 31),Z2263,Z3412⟩,⟨⟨Z440,Z4163,Z440,Z440⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2482 u128 128),Z3656⟩,⟨(R u71 Z742 71),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2769,Z3875⟩,⟨Z917,(R u37 Z1914 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z159,(R Z4097 u60 60),Z159,Z159⟩,Z1195,Z2330,Z3500⟩,⟨Z499,(R Z1473 u31 31),Z2579,Z3716⟩,⟨(R Z782 u14 14),Z1723,Z2797,Z3901⟩,⟨Z964,(R u101 (R u71 Z1999 71) 101),(R (R Z3182 u30 30) u64 64),Z4002⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4121 u50 50),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1221,Z2366,Z3545⟩,⟨(R (R Z572 u28 28) u44 44),(R u78 Z1536 78),Z2657,Z3761⟩,⟨Z804,Z1818,Z2837,(R Z3927 u50 50)⟩,⟨(R Z1018 u92 92),Z2056,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4023⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4147 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1251 57),(R u43 Z2394 43),Z3596⟩,⟨(R (R Z651 u69 69) u73 73),Z1585,Z2693,Z3827⟩,⟨Z875,Z1866,Z2886,Z3944⟩,⟨Z1076,(R (R Z2141 u44 44) u58 58),Z3335,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4073 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),Z2268,Z3433⟩,⟨⟨Z454,Z4167,Z454,Z454⟩,(R (R Z1388 u89 89) u92 92),(R Z2486 u128 128),Z3663⟩,⟨(R u71 Z749 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2781,Z3879⟩,⟨Z924,(R u101 Z1936 101),(R u57 Z3110 57),Z3989⟩⟩,⟨⟨⟨Z163,Z4105,Z163,Z163⟩,Z1200,Z2341,Z3509⟩,⟨(R u43 Z512 43),(R Z1497 u125 125),Z2604,Z3722⟩,⟨Z790,Z1750,Z2807,Z3905⟩,⟨Z971,Z2024,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4126 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1225,(R u78 Z2370 78),Z3568⟩,⟨Z581,(R u78 Z1540 78),Z2678,Z3784⟩,⟨(R u1 Z817 1),Z1831,Z2853,Z3931⟩,⟨(R Z1022 u92 92),Z2061,(R (R Z3263 u123 123) u125 125),(R Z4028 u50 50)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4151,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2418,Z3616⟩,⟨(R u78 Z702 78),Z1590,(R u37 Z2710 37),Z3831⟩,⟨(R Z887 u50 50),(R u37 Z1883 37),(R Z2906 u128 128),Z3949⟩,⟨Z1123,(R Z2165 u105 105),Z3351,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3382⟩,⟨⟨(R u71 Z369 71),(R Z4156 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1335 u89 89) u92 92),Z2439,Z3633⟩,⟨(R u7 Z714 7),Z1597,(R u101 Z2742 101),Z3841⟩,⟨Z897,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2924 57),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2276,Z3443⟩,⟨(R u78 Z478 78),(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨Z768,(R Z1656 u128 128),Z2790,Z3884⟩,⟨Z943,Z1957,(R u57 Z3118 57),Z3995⟩⟩,⟨⟨⟨Z187,(R Z4111 u60 60),Z187,Z187⟩,Z1210,(R Z2354 u14 14),Z3519⟩,⟨Z546,(R u78 Z1529 78),(R Z2619 u59 59),Z3753⟩,⟨(R u78 Z797 78),(R (R Z1763 u66 66) u97 97),Z2815,Z3916⟩,⟨(R Z994 u28 28),Z2034,Z3211,Z4015⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4133,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1232,(R u78 Z2375 78),Z3575⟩,⟨(R Z597 u92 92),(R u78 Z1545 78),Z2686,Z3792⟩,⟨(R u65 Z849 65),(R Z1843 u44 44),Z2860,Z3936⟩,⟨(R Z1046 u5 5),(R u57 (R u43 Z2080 43) 57),Z3322,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4059 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1141 7),(R (R u43 Z2196 43) u59 59),Z3388⟩,⟨⟨(R u1 Z392 1),Z4160,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨(R u71 Z733 71),Z1605,Z2762,Z3868⟩,⟨Z905,(R u37 Z1910 37),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3980⟩⟩,⟨⟨⟨Z155,(R Z4091 u50 50),Z155,Z155⟩,Z1191,(R u101 Z2304 101),Z3469⟩,⟨Z493,(R (R Z1470 u30 30) u31 31),(R u113 Z2570 113),Z3710⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),Z2794,Z3896⟩,⟨Z952,(R u37 (R u7 Z1974 7) 37),(R (R Z3179 u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4115,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1217,Z2361,Z3530⟩,⟨(R (R Z569 u28 28) u44 44),Z1533,Z2647,Z3758⟩,⟨Z801,(R (R Z1813 u97 97) u107 107),Z2829,Z3922⟩,⟨Z1002,Z2051,(R (R (R Z3234 u31 31) u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4137 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1245 57),(R u43 Z2388 43),Z3589⟩,⟨(R u78 Z628 78),Z1582,Z2690,Z3824⟩,⟨Z865,Z1858,(R Z2883 u64 64),Z3941⟩,⟨Z1058,Z2135,Z3328,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4067,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1158 71),Z2264,Z3415⟩,⟨⟨Z443,Z4164,Z443,Z443⟩,(R (R Z1365 u28 28) u59 59),Z2483,Z3658⟩,⟨(R u71 Z745 71),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2773,Z3876⟩,⟨Z919,(R u101 Z1932 101),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨Z160,Z4099,Z160,Z160⟩,Z1196,Z2332,Z3503⟩,⟨(R u43 Z500 43),(R Z1494 u89 89),(R Z2593 u122 122),Z3718⟩,⟨(R u78 Z785 78),Z1727,Z2798,Z3902⟩,⟨Z966,(R u101 (R u71 Z2000 71) 101),(R (R Z3183 u30 30) u58 58),Z4005⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4122,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1222,Z2367,Z3563⟩,⟨Z576,Z1537,Z2666,Z3762⟩,⟨Z809,Z1819,Z2841,(R Z3928 u50 50)⟩,⟨Z1019,Z2057,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4024⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1253 57),(R u43 Z2401 43),Z3613⟩,⟨(R u78 Z699 78),Z1586,Z2696,Z3828⟩,⟨Z876,Z1867,Z2888,Z3945⟩,⟨Z1080,(R (R Z2143 u44 44) u58 58),Z3337,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),Z2269,Z3434⟩,⟨Z455,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2487 u128 128),Z3665⟩,⟨(R u71 Z751 71),Z1634,Z2783,Z3880⟩,⟨Z926,(R u101 Z1937 101),(R u57 Z3111 57),Z3990⟩⟩,⟨⟨⟨Z164,Z4107,Z164,Z164⟩,Z1201,Z2343,Z3510⟩,⟨Z514,(R (R Z1498 u89 89) u125 125),Z2613,Z3724⟩,⟨Z791,Z1752,Z2808,Z3906⟩,⟨Z976,Z2025,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4127 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1226,(R u78 Z2371 78),Z3569⟩,⟨Z585,Z1541,Z2679,Z3786⟩,⟨(R u1 Z819 1),Z1834,Z2855,Z3932⟩,⟨Z1025,(R u57 (R u43 Z2067 43) 57),Z3317,Z4029⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2424,Z3617⟩,⟨(R u78 Z704 78),Z1591,(R u37 Z2716 37),Z3832⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),(R Z2907 u128 128),Z3950⟩,⟨Z1125,(R (R Z2166 u105 105) u122 122),Z3352,(R Z4047 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1132 7),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3384⟩,⟨⟨(R u71 Z370 71),(R Z4157 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨(R u7 Z716 7),Z1598,Z2753,Z3854⟩,⟨Z899,(R u37 Z1906 37),(R u57 Z2925 57),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,(R u37 Z2278 37),Z3445⟩,⟨(R u78 Z479 78),Z1447,(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨Z775,(R (R Z1657 u92 92) u128 128),Z2791,Z3885⟩,⟨Z945,(R u37 (R u7 Z1962 7) 37),(R u57 Z3123 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4112,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1212,Z2356,Z3521⟩,⟨Z547,Z1530,(R (R Z2620 u49 49) u59 59),Z3754⟩,⟨(R u78 Z798 78),Z1765,Z2817,Z3919⟩,⟨(R Z995 u28 28),Z2035,Z3225,Z4016⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4134 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1239 57),Z2382,Z3577⟩,⟨(R Z598 u92 92),(R u78 Z1546 78),Z2687,Z3801⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z1844 u44 44),(R Z2880 u64 64),Z3937⟩,⟨(R Z1049 u5 5),Z2117,Z3324,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4061,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),Z2261,Z3390⟩,⟨⟨(R u1 Z395 1),Z4161,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1341,(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨(R u71 Z736 71),Z1606,Z2767,Z3873⟩,⟨Z908,(R u37 Z1911 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3981⟩⟩,⟨⟨⟨Z156,Z4093,Z156,Z156⟩,Z1193,(R (R Z2325 u105 105) u125 125),Z3488⟩,⟨Z496,(R (R Z1471 u30 30) u31 31),(R u113 Z2573 113),Z3713⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1677 1) 37),Z2795,Z3899⟩,⟨Z958,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4118,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1219,(R u78 Z2362 78),Z3531⟩,⟨(R (R Z570 u28 28) u44 44),(R u78 Z1534 78),Z2653,Z3759⟩,⟨Z802,(R Z1814 u97 97),Z2830,Z3925⟩,⟨Z1015,Z2052,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4138,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),(R u43 Z2389 43),Z3591⟩,⟨(R u78 Z629 78),Z1583,Z2691,Z3825⟩,⟨Z866,Z1860,(R Z2884 u64 64),Z3942⟩,⟨(R Z1072 u69 69),(R (R Z2138 u44 44) u58 58),Z3331,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1163 71),Z2265,Z3424⟩,⟨⟨Z444,(R Z4165 u60 60),Z444,Z444⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2484 u128 128),Z3660⟩,⟨(R u71 Z746 71),(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2776 u50 50),Z3877⟩,⟨Z921,(R u101 Z1933 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3987⟩⟩,⟨⟨⟨Z161,Z4101,Z161,Z161⟩,Z1197,Z2335,Z3506⟩,⟨(R u43 Z503 43),(R (R Z1495 u89 89) u125 125),Z2594,Z3719⟩,⟨(R u78 Z787 78),(R Z1737 u50 50),Z2799,Z3903⟩,⟨Z969,Z2011,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4124,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1223,(R u78 Z2368 78),Z3564⟩,⟨Z577,(R u78 Z1538 78),Z2675,Z3763⟩,⟨Z811,Z1825,Z2843,Z3929⟩,⟨(R Z1020 u92 92),Z2059,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4025⟩⟩,⟨⟨⟨Z360,Z4149,Z360,Z360⟩,Z1288,Z2406,Z3614⟩,⟨(R u78 Z700 78),Z1588,Z2700,Z3829⟩,⟨Z878,Z1868,Z2892,Z3946⟩,⟨(R Z1098 u30 30),Z2154,Z3339,(R Z4044 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4075,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),(R Z2270 u107 107),Z3436⟩,⟨Z456,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u121 (R u113 Z2516 113) 121),Z3666⟩,⟨Z758,(R Z1653 u92 92),Z2784,Z3881⟩,⟨Z932,(R u101 Z1938 101),(R u57 Z3112 57),Z3992⟩⟩,⟨⟨⟨Z184,(R Z4108 u50 50),Z184,Z184⟩,Z1202,Z2346,Z3512⟩,⟨Z525,(R (R Z1499 u89 89) u125 125),(R (R Z2615 u49 49) u59 59),Z3746⟩,⟨Z794,Z1755,Z2810,Z3908⟩,⟨Z983,Z2028,(R (R Z3208 u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4128,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1227,Z2372,Z3570⟩,⟨(R Z593 u92 92),(R u78 Z1542 78),Z2681,Z3787⟩,⟨(R u1 Z823 1),(R Z1839 u44 44),Z2856,(R Z3933 u60 60)⟩,⟨Z1028,(R u57 Z2070 57),Z3318,Z4030⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4153 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1312 u28 28) u58 58),(R Z2430 u107 107),Z3618⟩,⟨Z705,Z1592,(R Z2722 u49 49),Z3833⟩,⟨Z892,(R u101 Z1891 101),(R Z2909 u128 128),Z3951⟩,⟨Z1126,(R (R Z2167 u105 105) u122 122),Z3353,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4056,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1135 7),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3385⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2457 u44 44),Z3644⟩,⟨(R u7 Z720 7),Z1600,Z2755,Z3861⟩,⟨Z901,(R u37 Z1907 37),(R u57 Z2928 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4085,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,(R u37 Z2285 37),Z3446⟩,⟨Z482,(R (R Z1468 u30 30) u31 31),(R u121 (R u113 Z2532 113) 121),Z3707⟩,⟨Z776,(R (R Z1658 u92 92) u128 128),Z2792,Z3886⟩,⟨Z948,(R u37 (R u7 Z1971 7) 37),(R u57 Z3124 57),Z3997⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4113,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1213,Z2358,Z3524⟩,⟨Z551,Z1531,(R u113 Z2624 113),Z3756⟩,⟨(R u78 Z799 78),(R u43 Z1773 43),Z2821,Z3920⟩,⟨(R Z996 u28 28),Z2048,(R (R Z3232 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨Z334,Z4135,Z334,Z334⟩,(R u57 Z1242 57),(R u43 Z2383 43),Z3578⟩,⟨Z599,Z1580,Z2688,Z3816⟩,⟨(R u113 (R u65 Z856 65) 113),Z1849,(R Z2881 u64 64),Z3938⟩,⟨Z1051,Z2122,Z3325,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4062 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1148 7),Z2262,Z3397⟩,⟨⟨(R u1 Z398 1),(R Z4162 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2466,Z3654⟩,⟨(R u71 Z739 71),(R (R (R Z1627 u28 28) u30 30) u31 31),Z2768,Z3874⟩,⟨(R Z913 u66 66),(R u37 Z1913 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3982⟩⟩,⟨⟨⟨Z158,Z4095,Z158,Z158⟩,Z1194,Z2329,Z3491⟩,⟨(R u43 Z497 43),(R Z1472 u30 30),(R u113 Z2577 113),Z3715⟩,⟨(R Z780 u14 14),Z1712,Z2796,Z3900⟩,⟨Z961,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4120 u50 50),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1220,(R u78 Z2365 78),Z3536⟩,⟨(R (R Z571 u28 28) u44 44),Z1535,Z2654,Z3760⟩,⟨Z803,(R (R Z1817 u97 97) u107 107),Z2834,Z3926⟩,⟨(R Z1017 u92 92),Z2054,Z3257,Z4022⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4139,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1250 57),Z2392,Z3593⟩,⟨(R u78 Z635 78),Z1584,Z2692,Z3826⟩,⟨Z869,Z1865,(R Z2885 u64 64),Z3943⟩,⟨(R Z1075 u69 69),(R (R Z2140 u44 44) u58 58),Z3333,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),Z2266,Z3432⟩,⟨⟨Z450,(R Z4166 u60 60),Z450,Z450⟩,Z1384,(R Z2485 u128 128),Z3661⟩,⟨(R u71 Z748 71),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2780,Z3878⟩,⟨Z922,(R u101 Z1934 101),(R u57 Z3106 57),Z3988⟩⟩,⟨⟨⟨Z162,Z4103,Z162,Z162⟩,Z1199,Z2340,Z3508⟩,⟨(R u43 Z509 43),(R (R Z1496 u89 89) u125 125),Z2600,Z3721⟩,⟨(R u78 Z788 78),Z1749,Z2806,Z3904⟩,⟨Z970,Z2022,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4125,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1224,Z2369,Z3566⟩,⟨Z579,Z1539,Z2677,Z3764⟩,⟨(R u1 Z814 1),Z1828,Z2850,Z3930⟩,⟨(R Z1021 u92 92),Z2060,(R (R Z3262 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4150 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1296,Z2411,Z3615⟩,⟨(R u78 Z701 78),Z1589,(R u37 Z2703 37),Z3830⟩,⟨Z881,Z1869,Z2904,Z3948⟩,⟨(R Z1102 u30 30),(R (R Z2164 u105 105) u122 122),Z3341,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4076 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),(R Z2271 u107 107),Z3437⟩,⟨Z460,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u121 (R u113 Z2519 113) 121),Z3668⟩,⟨Z764,(R (R Z1654 u92 92) u128 128),Z2786,Z3882⟩,⟨Z935,(R u101 Z1939 101),(R u57 Z3116 57),(R Z3993 u50 50)⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,Z1205,(R Z2351 u14 14),Z3514⟩,⟨(R (R Z541 u73 73) u107 107),Z1527,(R (R Z2616 u49 49) u59 59),Z3749⟩,⟨(R u78 Z795 78),(R (R Z1760 u66 66) u97 97),Z2811,Z3910⟩,⟨(R Z991 u28 28),Z2029,(R (R Z3209 u122 122) u125 125),Z4013⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4129,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1228,(R u78 Z2373 78),Z3572⟩,⟨(R Z595 u92 92),(R u78 Z1543 78),Z2682,Z3789⟩,⟨(R u65 Z840 65),(R Z1840 u44 44),Z2858,(R Z3934 u60 60)⟩,⟨Z1032,(R u57 Z2074 57),Z3319,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4154 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1313 u30 30) u58 58),(R Z2434 u107 107),Z3619⟩,⟨(R u7 Z707 7),Z1594,(R u101 Z2729 101),Z3835⟩,⟨Z894,(R u101 Z1892 101),(R Z2910 u128 128),Z3953⟩,⟨Z1127,(R (R Z2168 u105 105) u122 122),Z3372,Z4049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
