import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087801408) (lf 286725) (lf 286725)) (lf 15369281669) (lf 1925315) (lf 17114718443)) (node (lf 253969) (lf 11745452199) (lf 51682885648406) (lf 17114587327)) (node (lf 47832446984211) (lf 104465887019158) (lf 105785658228184424664121374) (lf 3178833)) (node (lf 3468267126628559306774) (lf 1597507) (lf 1071984270166999238) (lf 109961363914776))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 13758931085) (lf 679987)) (node (lf 5436088337) (lf 1450157) (lf 119311441666201) (lf 3252619)) (node (lf 7896026205551422750854) (lf 16980074677) (lf 15101321437) (lf 3211631)) (node (lf 2214797329) (lf 125907840344261) (lf 15638241481) (lf 11543371820))) (node (node (node (lf 73735) (lf 126457259802696) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 12396576851988690042896) (lf 8523833403)) (node (lf 3422740499) (lf 12282405043) (lf 14832853147) (lf 3293455)) (node (lf 119307817394313) (lf 35738356211743) (lf 15772475619) (lf 12482723847)) (node (lf 1335331) (lf 8486466157489704943750) (lf 16040943787) (lf 117659824472116))) (node (node (node (lf 10268778629) (lf 125358687682646) (lf 10268778629) (lf 10268778629)) (lf 59926672416805) (lf 14698569875) (lf 68727664902236)) (node (lf 3556941829) (lf 12148170917) (lf 16980353243) (lf 3178801)) (node (lf 6241394709) (lf 105015911309487) (lf 1062977070778040484) (lf 15033491552)) (node (lf 55528894275619) (lf 8560262138234951729288) (lf 130307900350637) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 5436448837) (lf 17114718383)) (node (lf 1433745) (lf 16040583343) (lf 122610110881943) (lf 2089185)) (node (lf 84023517546408279781031942) (lf 1531963) (lf 140202833862871) (lf 3195219)) (node (lf 14966595743) (lf 811075) (lf 1071983720075411622) (lf 123155503644696))) (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 11879637129) (lf 663631) (lf 2056371)) (node (lf 10805715081) (lf 1450129) (lf 123709622395033) (lf 3326211)) (node (lf 144128933447761928) (lf 16980123821) (lf 15101321377) (lf 3342703)) (node (lf 6509830161) (lf 15369609413) (lf 1925227) (lf 125355869110316))) (node (node (node (lf 1122439) (lf 14362992726) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 15101206729) (lf 16980599003)) (node (lf 10403094675) (lf 12550856883) (lf 14698569883) (lf 3227927)) (node (lf 972861642219094152) (lf 34638576148511) (lf 1876069) (lf 548871)) (node (lf 2886000675) (lf 44535120437257) (lf 68726792478821) (lf 138550545711156))) (node (node (node (lf 13490069641) (lf 125359358771296) (lf 13490069641) (lf 13490069641)) (lf 1433647) (lf 14832836805) (lf 2072797)) (node (lf 12147925139) (lf 1499191) (lf 1135030266232520908) (lf 3277119)) (node (lf 50579682525196) (lf 140200551833759) (lf 1892455) (lf 15436144742)) (node (lf 55528894275589) (lf 876621) (lf 16980484301) (lf 12482797626)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 6241755205) (lf 1908945)) (node (lf 1433759) (lf 35737416605713) (lf 999917878962176150) (lf 2072769)) (node (lf 100615985504407) (lf 549473243359428634) (lf 8265145767599913156766) (lf 3211615)) (node (lf 12819095703) (lf 1859779) (lf 7047274569) (lf 139648178307096))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 127555161342116) (lf 1712335) (lf 137454121795762)) (node (lf 14027071633) (lf 3959857203) (lf 6241869907) (lf 3227913)) (node (lf 17593863929864) (lf 138550948823212) (lf 6913040483) (lf 10200743943)) (node (lf 53330676293657) (lf 1630279) (lf 7449960547) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 15302516836) (lf 1122313) (lf 1122313)) (lf 1053944578930204834) (lf 6107619411) (lf 17114816699)) (node (lf 7748434236364146507923) (lf 12550824083) (lf 68725987057755) (lf 3277083)) (node (lf 3959644179) (lf 69823216672815) (lf 55531981545509) (lf 13422362631)) (node (lf 11476983971) (lf 468418346611146760) (lf 68726792429613) (lf 12214362166))) (node (node (node (lf 3020005381) (lf 126459138850916) (lf 3020005381) (lf 3020005381)) (lf 7449485359) (lf 120960776290452) (lf 69826438225983)) (node (lf 12147925125) (lf 34088551858198) (lf 53332690034719) (lf 3211591)) (node (lf 4228128799) (lf 4362584112) (lf 495453140528414790) (lf 17046757502)) (node (lf 15369281699) (lf 12175328519692063703106) (lf 130307497500845) (lf 13893058618)))) (node (node (node (node (lf 1597603) (lf 1695811) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 14027432133) (lf 1007699)) (node (lf 2214731785) (lf 12953460911) (lf 15101272279) (lf 3162371)) (node (lf 118209782145171) (lf 12953542837) (lf 53332622934096) (lf 3342687)) (node (lf 4362346527) (lf 55530236715013) (lf 15638257893) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 13893173320) (lf 13221666949) (lf 13221666949)) (lf 127555161325704) (lf 1712209) (lf 8389615707)) (node (lf 1543675923) (lf 3691405347) (lf 6376087579) (lf 3162383)) (node (lf 88520954929289) (lf 35738356244527) (lf 6913024035) (lf 12080021511)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 15906726115) (lf 13087703092))) (node (node (node (lf 9740205138888510980100) (lf 16913129596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941055131661) (lf 1794259) (lf 68727732019293)) (node (lf 3556941843) (lf 3557179428) (lf 6510321741) (lf 3309863)) (node (lf 120409073868947) (lf 106115691405495) (lf 468429893160960036) (lf 1695879)) (node (lf 8338730055520019054755) (lf 119310502109321) (lf 15906726117) (lf 13893025846))) (node (node (node (lf 112711552868493) (lf 139653412798566) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 1761367) (lf 69826371108926)) (node (lf 47830433718291) (lf 100617327796375) (lf 69825364451415) (lf 3195211)) (node (lf 6375596059) (lf 4362469408) (lf 495452590436827174) (lf 102264782405656)) (node (lf 11611185285) (lf 1925325) (lf 69826438291503) (lf 126456320278586))))) (node (node (node (node (node (lf 548869) (lf 109964048269376) (lf 548869) (lf 548869)) (lf 125906229502117) (lf 1925339) (lf 16040943791)) (node (lf 9961593105864873607174) (lf 16040452267) (lf 47834259308566) (lf 1148555359906676926)) (node (lf 47832447049751) (lf 100617260679318) (lf 105785658223678075989245982) (lf 3211601)) (node (lf 10805829787) (lf 565315) (lf 1071984270166999206) (lf 10201194520))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 11879637157) (lf 15906611405) (lf 67076786634802)) (node (lf 5436219409) (lf 11879686289) (lf 15101272265) (lf 3260675)) (node (lf 1253401) (lf 16980074669) (lf 123710025212065) (lf 3244399)) (node (lf 4362346521) (lf 15369576645) (lf 1908965) (lf 13892943916))) (node (node (node (lf 188423) (lf 138551887888456) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 12396644407632502292496) (lf 8255266875)) (node (lf 5570224147) (lf 12550840499) (lf 14967070931) (lf 3326223)) (node (lf 720660063086346376) (lf 69823350956087) (lf 15504007331) (lf 12483354682)) (node (lf 2617548835) (lf 1646665) (lf 15772442795) (lf 123157382692916))) (node (node (node (lf 110511187370117) (lf 126458199326806) (lf 110511187370117) (lf 110511187370117)) (lf 59926672416781) (lf 14564352197) (lf 8389492828)) (node (lf 10182836929063844724740) (lf 12148170901) (lf 15101305037) (lf 3244337)) (node (lf 17593931038732) (lf 105015911309471) (lf 1044961022799544484) (lf 15301640199)) (node (lf 29140078338053) (lf 8560262142083443769480) (lf 16980484325) (lf 138550679928886)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 6241787981) (lf 140203773485287)) (node (lf 1695889) (lf 8781505959783715651750) (lf 122609976631495) (lf 2089153)) (node (lf 87421443301523) (lf 279255615845777434) (lf 123710025162911) (lf 3227987)) (node (lf 10671579287) (lf 1614019) (lf 1908841) (lf 125354526933016))) (node (node (node (lf 2508919334607006007301) (lf 15435874371) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879620745) (lf 647239) (lf 1859795)) (node (lf 11879456905) (lf 12953460881) (lf 1008925627905540248) (lf 3350935)) (node (lf 17593863946260) (lf 16980025517) (lf 15101305041) (lf 3252619)) (node (lf 6510092321) (lf 13758931077) (lf 7449976939) (lf 126455380754476))) (node (node (node (lf 1237127) (lf 15033172047) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 14027399313) (lf 16980598971)) (node (lf 12013707411) (lf 12282388643) (lf 16846119067) (lf 3277079)) (node (lf 972865490711134344) (lf 69823216705591) (lf 59930430972003) (lf 1597447)) (node (lf 3422871587) (lf 468418346611163204) (lf 59930565189677) (lf 139650057355316))) (node (node (node (lf 13490135177) (lf 126458870415456) (lf 13490135177) (lf 13490135177)) (lf 3288719403) (lf 14564237461) (lf 16980484317)) (node (lf 99516071190661) (lf 30239992635415) (lf 1826911) (lf 3350935)) (node (lf 1302559) (lf 9371810785588751483038) (lf 61029942616103) (lf 16912449543)) (node (lf 10773348923200854310916) (lf 745539) (lf 16980484269) (lf 13087752250)))) (node (node (node (node (lf 1335431) (lf 139650862661696) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 7315497029) (lf 1908913)) (node (lf 927837191354318982) (lf 1369121227842879504) (lf 972895731106496662) (lf 16980385985)) (node (lf 118208171548823) (lf 549471593488007194) (lf 9371954918371161129118) (lf 3244383)) (node (lf 14966579351) (lf 1613893) (lf 7047258185) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (lf 1044931881714614408) (lf 1695943) (lf 2056315)) (node (lf 14027202705) (lf 3557187619) (lf 8255152219) (lf 3293449)) (node (lf 88520954929301) (lf 138551351476396) (lf 7181475939) (lf 10201653272)) (node (lf 53330676293649) (lf 56630687899719) (lf 8255299691) (lf 102266661453876))) (node (node (node (lf 40133852209157) (lf 15435874383) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064422562) (lf 5839151123) (lf 16846250171)) (node (lf 1220629) (lf 6863008549520194945170) (lf 6510321755) (lf 3178789)) (node (lf 6107389979) (lf 69823216672799) (lf 59930162274341) (lf 13422878792)) (node (lf 12013854883) (lf 114912455614601) (lf 59930162339885) (lf 13087719478))) (node (node (node (lf 5167751181) (lf 138553766936676) (lf 5167751181) (lf 5167751181)) (lf 7449468971) (lf 118761350267028) (lf 69827176546398)) (node (lf 810731505810817156) (lf 30239925518358) (lf 69825498701911) (lf 3227975)) (node (lf 6375612447) (lf 4362584096) (lf 495453140528414758) (lf 94568200896536)) (node (lf 125905692565667) (lf 1695949) (lf 9298226494919463764140) (lf 117660227125306)))) (node (node (node (node (lf 873787397950718084) (lf 1597519) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503581351) (lf 14832771277) (lf 1007667)) (node (lf 3288473609) (lf 1450159) (lf 14564384969) (lf 3187075)) (node (lf 118209782210711) (lf 12953542829) (lf 53332622934048) (lf 3178861)) (node (lf 35736342749209) (lf 11953832472922519257092) (lf 15638257865) (lf 11543273516))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 53331750395977) (lf 8389615675)) (node (lf 1812111379) (lf 3691405331) (lf 14967087323) (lf 3211535)) (node (lf 119307817394327) (lf 35738356244511) (lf 15504023779) (lf 12080701492)) (node (lf 123705863905425) (lf 127008023060679) (lf 16846266603) (lf 109963242962996))) (node (node (node (lf 84122371432581) (lf 17046683727) (lf 84122371432581) (lf 84122371432581)) (lf 59926672416811) (lf 1728659) (lf 68727664902236)) (node (lf 1677893637) (lf 3557179412) (lf 8389402717) (lf 3326247)) (node (lf 119857371898002) (lf 106115691372719) (lf 486445941139210276) (lf 14362001415)) (node (lf 1351717) (lf 8560262142083443769540) (lf 16980484331) (lf 117659958689846))) (node (node (node (lf 112159850864772) (lf 139654889193596) (lf 112159850864772) (lf 112159850864772)) (lf 11879702699) (lf 52232641470487) (lf 17114816751)) (node (lf 30238650343447) (lf 105015642742935) (lf 52232909938719) (lf 3244363)) (node (lf 4228112407) (lf 1581247) (lf 128108608413863) (lf 105563317338136)) (node (lf 15369347237) (lf 1794255) (lf 13503516619794991923246) (lf 138550948364346))))) (node (node (node (node (node (lf 548899) (lf 12885549120) (lf 548899) (lf 548899)) (lf 125905692565637) (lf 1053962173398220994) (lf 17114718439)) (node (lf 1187975) (lf 12819226791) (lf 51682885550102) (lf 2089213)) (node (lf 84022336846697872777953286) (lf 104465886920854) (lf 123710025195735) (lf 3293521)) (node (lf 10805829783) (lf 581699) (lf 1044962122311188646) (lf 13892780056))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 11208532105) (lf 14832738445) (lf 2056419)) (node (lf 9731940489) (lf 12953460881) (lf 15101272217) (lf 3285391)) (node (lf 18143619768341) (lf 12953493677) (lf 15101321433) (lf 3285391)) (node (lf 6509830169) (lf 13490495621) (lf 15638241481) (lf 117659287601196))) (node (node (node (lf 319495) (lf 139651399532616) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 15101206733) (lf 17114833147)) (node (lf 5570256915) (lf 12148170915) (lf 16846151899) (lf 3326229)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 15772442787) (lf 12885426183)) (node (lf 2885984291) (lf 44535120453701) (lf 9224444023324234498218) (lf 125356405981236))) (node (node (node (lf 13490004101) (lf 138552827412566) (lf 13490004101) (lf 13490004101)) (lf 11611234469) (lf 14832787653) (lf 2072827)) (node (lf 99516071190675) (lf 12148056213) (lf 16980386013) (lf 3309873)) (node (lf 50579682574356) (lf 140200551866551) (lf 1062975421309026468) (lf 15301927012)) (node (lf 55528894341157) (lf 8560262142083443753096) (lf 15906676941) (lf 139650191573046)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (lf 56628540137507) (lf 7315529805) (lf 1958125)) (node (lf 1302663) (lf 1450033) (lf 122609976533143) (lf 17114603713)) (node (lf 100615582834835) (lf 549473243359494186) (lf 140202699612375) (lf 3277139)) (node (lf 12819095707) (lf 1630403) (lf 7047274597) (lf 126454038577176))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 15637717129) (lf 778319) (lf 1859763)) (node (lf 14026940553) (lf 1466419) (lf 1794139) (lf 3178761)) (node (lf 13745371906056) (lf 105565599989932) (lf 8302034753247350751392) (lf 3187075)) (node (lf 35736342700049) (lf 15369543813) (lf 7315742819) (lf 138550008840236))) (node (node (node (lf 1368199) (lf 15034081376) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 15101206673) (lf 17114816747)) (node (lf 10403111059) (lf 12282388627) (lf 9224371956933029675162) (lf 3326231)) (node (lf 972865490711117960) (lf 69823216705583) (lf 59930162520133) (lf 1105987)) (node (lf 11208532131) (lf 468414498119122952) (lf 68726792478765) (lf 102266795671606))) (node (node (node (lf 7379382255801213173892) (lf 138553498501216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 14832672917) (lf 2089087)) (node (lf 10268876933) (lf 34638307581975) (lf 53332690034775) (lf 3178821)) (node (lf 2214846491) (lf 1581121) (lf 61029808365607) (lf 16912539772)) (node (lf 11611185315) (lf 876611) (lf 15906480301) (lf 109963645616186)))) (node (node (node (node (lf 1335443) (lf 13422362691) (lf 1335443) (lf 1335443)) (lf 12282290339) (lf 7315628109) (lf 1071986469257216176)) (node (lf 1187857) (lf 11879702701) (lf 999917878962077846) (lf 1843393)) (node (lf 118209782161559) (lf 4501284809600976371738) (lf 9371950412022486253726) (lf 3277151)) (node (lf 14966841503) (lf 55530505183301) (lf 15638257893) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 127554490237064) (lf 1827023) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 6241869851) (lf 3326217)) (node (lf 84122774184073) (lf 1564735) (lf 6778806307) (lf 11543085063)) (node (lf 106113677910169) (lf 98530627489893313900199942) (lf 7449960491) (lf 105565196386356))) (node (node (node (lf 40133852274697) (lf 15436734566) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 12470404365078690807826) (lf 16846119099)) (node (lf 1677893651) (lf 1482805) (lf 8389369947) (lf 3211559)) (node (lf 10404369013426501148690) (lf 96111964126363120197550110) (lf 486445941139456068) (lf 1695751)) (node (lf 15235080355) (lf 128107668906183) (lf 68726792233005) (lf 109963377180726))) (node (node (node (lf 9887797121270329483268) (lf 139653278580836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 120960373522580) (lf 69827176546366)) (node (lf 1237015) (lf 34088551759894) (lf 53332690001951) (lf 3342663)) (node (lf 2080595991) (lf 35738289045536) (lf 468430992672604198) (lf 98966247473176)) (node (lf 125906229436579) (lf 1679555) (lf 1957999) (lf 123157785346106)))) (node (node (node (node (lf 1089541) (lf 1695939) (lf 1089541) (lf 1089541)) (lf 15503646887) (lf 14832738501) (lf 811091)) (node (lf 5435957257) (lf 12953460911) (lf 14564384921) (lf 3195139)) (node (lf 6715326495144419672198) (lf 16980123835) (lf 53332622835744) (lf 3244397)) (node (lf 53328528793625) (lf 11953940561512599404548) (lf 1908967) (lf 13087637548))) (node (node (node (lf 7231862348606289805445) (lf 123158724870216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 53331750395921) (lf 8523833451)) (node (lf 3422724115) (lf 3959840803) (lf 14832853203) (lf 3244303)) (node (lf 119307280507017) (lf 69823350956091) (lf 15772459235) (lf 12214255623)) (node (lf 123708011454617) (lf 7896134315035445444742) (lf 15906726059) (lf 12080242740))) (node (node (node (lf 9731907717) (lf 17047347326) (lf 9731907717) (lf 9731907717)) (lf 59926403964965) (lf 14698602707) (lf 8389607532)) (node (lf 3556974613) (lf 29140413874196) (lf 8389369933) (lf 3195179)) (node (lf 119859250970779) (lf 106115691372703) (lf 130307497435301) (lf 14362402902)) (node (lf 29140078338083) (lf 7969930299079227113608) (lf 15906726061) (lf 123157516910646))) (node (node (lf 112161729912964) (lf 12819243183) (lf 47834326425623) (lf 17114718431)) (node (lf 47830836387863) (lf 855784546461073558) (lf 69825364418591) (lf 3260747)) (node (lf 6375596055) (lf 1581233) (lf 127008828350631) (lf 10201096216)) (node (lf 12148056197) (lf 1925327) (lf 13503584176538449985582) (lf 139650460008506))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893107776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 1679437) (lf 16040911023)) (node (lf 1302673) (lf 16040452263) (lf 122610110881991) (lf 17114833121)) (node (lf 84023517438318590189256710) (lf 855784546461073558) (lf 140202833862875) (lf 3342673)) (node (lf 12819112095) (lf 680003) (lf 1071984270166769830) (lf 117657945423896))) (node (node (node (lf 4630683653) (lf 15301640259) (lf 4630683653) (lf 4630683653)) (lf 15637733541) (lf 1695823) (lf 2056403)) (node (lf 10805715085) (lf 1581233) (lf 14564270233) (lf 3293443)) (node (lf 18143619751945) (lf 16980123829) (lf 15101321425) (lf 3309935)) (node (lf 4362346513) (lf 125907571875973) (lf 1908937) (lf 123156845821996))) (node (node (node (lf 581639) (lf 14362001487) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 14027432081) (lf 16980599019)) (node (lf 10134659219) (lf 12148170899) (lf 14967070875) (lf 3211543)) (node (lf 972865490711134356) (lf 69823350956063) (lf 8634112179769926238370) (lf 12886007872)) (node (lf 6644080675) (lf 40136939708425) (lf 1941613) (lf 126455917625396))) (node (node (node (lf 10268844169) (lf 139652339056726) (lf 10268844169) (lf 10268844169)) (lf 8707655931444491223180) (lf 14161584277) (lf 2072813)) (node (lf 10268876947) (lf 99517749035156) (lf 16980353229) (lf 3326257)) (node (lf 50579682574348) (lf 140200551833775) (lf 1062977070777794724) (lf 15435874311)) (node (lf 55528357404677) (lf 630851) (lf 15906676909) (lf 105565599039546)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 5436448781) (lf 1941681)) (node (lf 1433735) (lf 35737416622125) (lf 999917878962176198) (lf 2072801)) (node (lf 118207768879251) (lf 549473243359494170) (lf 140202699579551) (lf 3342675)) (node (lf 14966579355) (lf 1728707) (lf 57731273498697) (lf 138548666662936))) (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 96768164659336) (lf 909391) (lf 1728691)) (node (lf 11879587985) (lf 3691421747) (lf 6376104027) (lf 3211529)) (node (lf 17593863946248) (lf 138551351525548) (lf 1859683) (lf 3219847)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 8255283307) (lf 139649520484396))) (node (node (node (lf 1630343) (lf 15301640271) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 1728595) (lf 17114816731)) (node (lf 12013756563) (lf 12550824099) (lf 1810525) (lf 3244315)) (node (lf 1269787) (lf 69823216705567) (lf 59930162520101) (lf 1597575)) (node (lf 15235063971) (lf 468418346611163144) (lf 68726792429645) (lf 105565330604086))) (node (node (node (lf 3020038157) (lf 139653010145376) (lf 3020038157) (lf 3020038157)) (lf 4228259887) (lf 120960776290500) (lf 69827243663423)) (node (lf 12147957909) (lf 34088551858214) (lf 69825498701915) (lf 3227973)) (node (lf 2214846487) (lf 35738356162593) (lf 61029808136231) (lf 17046683655)) (node (lf 12148056227) (lf 876635) (lf 139104127590573) (lf 12482895930)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 3984911095072614285324) (lf 1007715)) (node (lf 3288473613) (lf 11879702701) (lf 999917328870719638) (lf 139654889996480)) (node (lf 100615985488019) (lf 9224227823600260169882) (lf 1843297) (lf 3318163)) (node (lf 1318945) (lf 42336097181701) (lf 128108608659657) (lf 102266124582956))) (node (node (node (lf 11074183301) (lf 13422420040) (lf 11074183301) (lf 11074183301)) (lf 127555161342088) (lf 1958095) (lf 8389615723)) (node (lf 1204243) (lf 3959873587) (lf 6376087635) (lf 3178765)) (node (lf 119307280507029) (lf 35738356244535) (lf 7181492323) (lf 11543830572)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 4501501009324950700074) (lf 12080144436))) (node (node (node (lf 9739988966106397196292) (lf 16912449615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26941055131685) (lf 1761491) (lf 2072701)) (node (lf 29138736029715) (lf 29140480991253) (lf 68725987057741) (lf 3227943)) (node (lf 102815008776339) (lf 96114251522628260181950494) (lf 486445941139456036) (lf 1105999)) (node (lf 15235113123) (lf 119311039013061) (lf 13429720636300764741676) (lf 12214460470))) (node (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 120960776175764) (lf 69827176415294)) (node (lf 30238247673875) (lf 105015642841255) (lf 69825498701855) (lf 3162443)) (node (lf 4228112411) (lf 35738289045536) (lf 495453140528185382) (lf 100065759117336)) (node (lf 12148121765) (lf 1794253) (lf 69826438324327) (lf 125356808634426)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 127005875298467) (lf 15906480325) (lf 811059)) (node (lf 3288604689) (lf 11879686289) (lf 123709622509721) (lf 3227907)) (node (lf 7895918115861830975622) (lf 12550840493) (lf 53332488618016) (lf 3162479)) (node (lf 53330676293663) (lf 13758963909) (lf 15638257865) (lf 109962706092076))) (node (node (node (lf 1105927) (lf 125357748158536) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 53331750363153) (lf 8523833435)) (node (lf 5570207763) (lf 3959840787) (lf 16846135515) (lf 3260687)) (node (lf 119307280490633) (lf 35738356211759) (lf 15369789603) (lf 12214919222)) (node (lf 1008911880453079184) (lf 8486430125394151096454) (lf 16846282987) (lf 13893009460))) (node (node (node (lf 110510650499205) (lf 123159664394326) (lf 110510650499205) (lf 110510650499205)) (lf 26941055082509) (lf 14430134419) (lf 8389607516)) (node (lf 29138736029701) (lf 3557064724) (lf 15101305051) (lf 3309867)) (node (lf 2214813717) (lf 140200686117047) (lf 1062977070778040516) (lf 15033171975)) (node (lf 55528357404707) (lf 8560226109437932765320) (lf 139104127639781) (lf 125356540198966))) (node (node (lf 139271) (lf 16040468655) (lf 51682885648454) (lf 17114718399)) (node (lf 47832447000599) (lf 104465887019174) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 6375858207) (lf 1581217) (lf 131407143297191) (lf 13087473688)) (node (lf 15369412773) (lf 1794243) (lf 16040943847) (lf 12885450816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x146a43ec3a308dd 0xbc243fc4d309da 0xd04440c4810c42 0x120a441c10309ea) (w 0x100400d488581fe 0x167410e82368803 0x7bc0fe801a910f 0x193432784049113)) (q (w 0x223626d85189117 0xa4c35c872d0dc1 0x18ec32e488f8106 0x1c35586a89123) (w 0x224e14683708d53 0xb9a44ac5c70cb9 0x1cac37d489781a6 0x226600383f10d3e))) (q (q (w 0xcd444dc1ab06e5 0x227e15782da913b 0x1a7a450c2b105b1 0x1aea34fc0070d42) (w 0x1c041869d0e5e 0x228e23086308d43 0xdca452c3371135 0x7fc17348a78346)) (q (w 0x22ae0d883729153 0x8da456c2b105b5 0x1582457c2a900ce 0xa9c11848b18bce) (w 0x22d615082309167 0xb6245bc1d10441 0x76c16c48b983ca 0x22f626d851a9177)))) (q (q (q (w 0x1aae04186ab0d85 0x133c33146c38dea 0x1ae439686ac8deb 0xde245fc08300b2) (w 0x6ec04948c18346 0x231610582309187 0x231e073845b08e1 0x146a464c457091d)) (q (w 0x33408e48cb89e6 0x16642c148cd8316 0x116c31848cf8a76 0x234e2d1856091a3) (w 0x146a46ac64b0c61 0x115c24948d78356 0x236e1a1837091b3 0x237631584630ac5))) (q (q (w 0xbfc1818191023d 0x238639786f891bf 0x238e04183f10d76 0x56a472c34b0ced) (w 0x129c0a4418f831e 0x168c41f48e781de 0x1fac3a1801a91d3 0x205c3a9888891d7)) (q (w 0x23b622d80d09113 0x1562477c0e70035 0xf8a478c5310b1a 0x7dc3d448f38892) (w 0x1b7639786dc91eb 0x23de25380e70291 0x161247cc0e911d9 0x23bc23948fb8776))))) (q (q (q (q (w 0x512477c62b0a7e 0x116423848fd837a 0x8dc0e6820891ff 0xa6404949018472) (w 0xa6410c82369207 0x241e0c38092920b 0xb2c17e427d84fa 0xd6c1824909842a)) (q (w 0xabc177490b8432 0xe2c1c683e0921b 0x854117490f8036 0x85416583029223) (w 0x24561d185629227 0x197a48bc8f11019 0x174432e49198c76 0x124a48ec6351237))) (q (q (w 0x194418b491f8776 0x248e2d387ba9243 0xc02492c21d0469 0xa8411c492786d2) (w 0x178c2b0492983ee 0x24b62f785609257 0x8d2497c53b0abd 0x7ec11c493183e2)) (q (w 0xa6c11b49338542 0x24de10c8092926b 0xc0249cc2150605 0x73411c493b86b2) (w 0x18ac238493d846e 0x8641b082fc927f 0x250e1b283009283 0xde24a2c4f30ced)))) (q (q (q (w 0xac416e49478136 0x252e37c83f09293 0x157a4a6c53f0ac1 0x186c32f494f8746) (w 0x254e2fb867292a3 0x8da4aac34b05e1 0x19da143c28704fe 0x190418649578c36)) (q (w 0xf3404e83ca92b3 0x16ac2d8855492b7 0x257e0e1821092bb 0xef24b0c6350cb9) (w 0x1a724b1c3c10b3e 0x14c42ab49658e5e 0x1a6c37b83f092cf 0x2bc13f80928d37))) (q (q (w 0xaae155890284ff 0x240e302821d0b05 0x25a603183a507c1 0x157a4b5c0ed08e5) (w 0x25be2ec896d8a7a 0xdca4b8c29b0125 0x11742474973832e 0x15042c049758a0a)) (q (w 0xeb42b149778bfe 0x165c2b149798402 0x11d24bdc53b0746 0xea4237497d88b2) (w 0x624057809292ff 0x1afc39286e89303 0x261604183571307 0x25f24c3c4c102b5)))))) (q (q (q (q (q (w 0x185c32e497d89c2 0x11417949898aae 0x1664118498b8086 0x263e08a8302931b) (w 0x158a461c1b71185 0x7441294991874e 0x82c2ba42538502 0xfc435286fc9327)) (q (w 0x1bf6347886e8d4b 0x8ba4cac21505fd 0x65c1bc49978272 0x266e08a83009333) (w 0xbfa4cec5990ac1 0x454249499f866a 0x268e29885549343 0xfc24d2c59d10f1))) (q (q (w 0x6340ae46fb8df6 0x26a608c8302934f 0xbfa4d5c1ab06f1 0xcdc17749ad843a) (w 0x26c608780d0935f 0xac44d9c0dd05b5 0x26de06982da936b 0x14c42b849b988ea)) (q (w 0x1aee35d80829377 0x15d24dec337114d 0x3fc17849bf8766 0x237e10a88de9383) (w 0x3de07d80f70d41 0x22624e1c2af05b1 0x4c24e2c5370a72 0x18bc23949c781ba)))) (q (q (q (w 0xcd418349c985ce 0x273619b83729397 0xc0c1808285120d 0x241e27084cc850b) (w 0x273e22b849b08e1 0xf6623883d908e9 0xfc24e8c2af05e5 0x136c32f46ff8dfe)) (q (w 0x12aa4eac63b13a7 0x275e23a847708ae 0x124c24a845d0a25 0x276e2a1863093b3) (w 0x1ac24eec6050b01 0x3d424146b18e56 0x2786035823693bf 0x1a377c72b0ddd))) (q (q (w 0x19da4f1c72d0d32 0x13b423f49e58c6a 0x1a411b49e788a2 0x7624f5c2a913d3) (w 0x170412649ed848a 0x3d427584908b83 0x27c64a882da93df 0x1fae32887eb1115)) (q (w 0x2772445c7430125 0x18d432f49f38a76 0x27de4a882d893eb 0x120a4fcc0670169) (w 0x4540a549fb8766 0xd9c1b4809293fb 0xd741ad809293ff 0x280e07a84809403))))) (q (q (q (q (w 0x12f625e84bb091d 0x159a502c21905fd 0x44449b4a078b46 0x27d249bc30105fe) (w 0x43c2484a09899e 0x283602883e29417 0x1fd43fe84f30fe5 0x1afe39286be941f)) (q (w 0x51a4c1c9830105 0x7ec2b34a1181ea 0x34c0a24a138bce 0x13f427c88e2942b) (w 0x28660e98630942f 0x1f9a50dc5e70acd 0x1fc44454a1d9232 0x12c02682fc9117))) (q (q (w 0xbf644580930592 0x1a7a50fc1150929 0x133c48c4a21803a 0x289608d83009447) (w 0x534212803300f9 0x1c82212c06713f2 0xfc42fd86f90e5e 0xa8c14b80928df3)) (q (w 0x1cb438d85d6852f 0x1b4a151c3f10dee 0x1c0f586990e5a 0x1bde08c83008d33) (w 0x155a38dc6350cb5 0x14fc0ec4a278c3e 0x9f6057827c9453 0x15ca515c4eb0d05)))) (q (q (q (w 0x1741174a2d8bea 0x1a7634e8006945f 0xfc61f888e10e21 0x1a0a1aac98306a9) (w 0x259436348e18ca2 0x259608386c7800e 0x160235fc6bf0105 0x16443f649838776)) (q (w 0x12c4664a318ff2 0xa0e14185c0919b 0xef21dfc38d077d 0xe341e043bd871a) (w 0x144621a85108783 0x151a28ac4350a29 0xe2c1d745478722 0x144e21a8512875f))) (q (q (w 0x22da110c04d0441 0x12c08e45c18502 0x4860258120823b 0x1b208fc04b023d) (w 0x10d44c0406d8092 0x9fe21b827e916f 0x41a470c36511c1 0x10c08441078086)) (q (w 0x110e21484428213 0xeda1dac0470769 0x11c1dc43b7808e 0x15e02080568773) (w 0xe6a02cc04100b1 0xe0c1ce439b8706 0x14062168500873b 0x140a27fc42d09fd))))))) (q (q (q (q (q (q (w 0x10bc2fd4503885a 0x110621484408bf7 0x11522fec42f0bf9 0x1141094455870e) (w 0x41602181048427 0x24ca108c0450421 0xadc4aa49338b46 0x2506164894092ab)) (q (w 0x259a4b1c38d12c5 0x1044af49678b1a 0x25a6253896892bf 0x27aa483c459120d) (w 0x10445f49818b4e 0x23be1c888ee917f 0x1be24e2c3891389 0x10c07b46f9885e))) (q (q (w 0x1a8e351800681ef 0x20a003c6a7000d 0x1ae404146a78d7a 0x20e36080828d73) (w 0x115235ec70908a9 0x1c3c22a46c18e1a 0x115638584548e13 0x1ae2385c72d0e3d)) (q (w 0x1cbc34e46b98e5a 0x1c36397894a8d3b 0x1bca35ec72f0d79 0x1cac36446f38e56) (w 0x1b5e39586d68d93 0x1a8a22ac72b08a9 0x1c5c35946a38e4a 0x1c1638b87048d67)))) (q (q (q (w 0x20a003c717000d 0x1bac35a40838e2e 0x1b1637586c48d6b 0x1b6a366c6eb0d99) (w 0x1bac37346db8dd6 0xe461c8801a8dcf 0x6a1c5c38b0035 0xe3c00d43f587ea)) (q (w 0xe061c0801a871f 0x6a1c6c38d0035 0x1d2c00d43ff87fe 0x1c3e40d801a8dd7) (w 0x6a38bc81d0035 0x1e7400d471f902e 0x1cae41a801a8e4b 0x6a396c8290035))) (q (q (w 0x208400d472f905a 0x1e763dc801a8e97 0x6a3dcc8010035 0x1dfc00d47d38fa6) (w 0x2006418801a8eff 0x101200dc8250035 0x3c2024017802e 0x6600c8404801f)) (q (w 0xed2202c74f0809 0xe141db43b5870a 0xee61c283b8876f 0xeda1dac42b0769) (w 0x10ac1dc43b78856 0x1c5e3ac87168773 0xef21dfc433077d 0x10cc1e043bd8866))))) (q (q (q (q (w 0x170602685c08783 0xe321c0c74d0701 0xfc375438d809e 0x1c3e3ab870e8dd7) (w 0x258a202c7590809 0x1924483474f8866 0x1c7e3a9871e8eb3 0x1caa392c7370e49)) (q (w 0x1d94396472b8ee2 0x1cbe3b4872e8e5b 0x1e723a5c75d0e95 0x1d1c3dc47538e76) (w 0x1ee639f87d28f3b 0x20023bfc7330efd 0x1d8400d47d38eda 0x1bec2e781ea8037))) (q (q (w 0x7ae4f1869f0da6 0x11d2369c03500f5 0x18bc16788018716 0x5660ac83fe902f) (w 0x11d240dc2af05e1 0x189c239481d8c5e 0x137431b86fa9043 0x2096331865d09aa)) (q (w 0x116c085815701a1 0xb44476482985a2 0x1aa429a8622905b 0x13cc37f86a50d82) (w 0x17405a483189de 0x108c20f8474906b 0xacc15a869e920f 0x258e07389b09297)))) (q (q (q (w 0x26c616882cf07fd 0x248616483651241 0x13324f5c53d0c61 0x19c0494a338caa) (w 0x43441481431282 0xa7c1174a3581ce 0x4441b0809300ce 0x7b410a830305fe)) (q (w 0xa5417e4a378592 0x141c51942fd853e 0x3d450a4a3988b2 0x2856157881b05b6) (w 0x28ee1c0870f0d41 0x28461058a1105e5 0x208c425875f0d41 0x28fe3138470947b))) (q (q (w 0xee2305c60b0b01 0x23aa1dcc42b0d86 0x1c92361c019002e 0x902520c0170032) (w 0x16d436fc0070dbe 0x291616287d29487 0x6400b800f0f39 0x5c0078752948f)) (q (w 0x3c5204a498032 0x13bc27b88e29483 0x1b0e00786c29497 0xeda526c5310ae9) (w 0x292a527c6a70de6 0x1562525c43f0876 0x1f6a528c52f0726 0x19044a24a53928a)))))) (q (q (q (q (q (w 0x46c289848e94ab 0x3c00b87b894af 0x292252cc7d90032 0xcf44a24a498f7e) (w 0x1a6c3804a5b8c82 0xd1c3534a5d8882 0x295c2494a5f868a 0x10c020812c94af)) (q (w 0x291e4038a4694c3 0x4c2531c33d114d 0x13ac2664a6580a2 0x165c2af4a67829e) (w 0xd3c33b43a18742 0x1c1638286d894d3 0x160a535c33d0ced 0x13dc5344a6d8bea))) (q (q (w 0xe243114a698c82 0x10b43394a6f870e 0x5cc33b4a71885e 0x1b1c0844a7382e2) (w 0x1a44342881294eb 0x66c19d837294ef 0x10a4216851c94f3 0xe3c1c8863094f7)) (q (w 0x1bf634286fc94fb 0x29fe0218041025d 0x2a0653782b70fa1 0x4aa541c2b1061d) (w 0x2a1e0ce8a8582f6 0xc02544c1b106f1 0x1ea2545c48101ea 0x178c3e24a8d8bc6)))) (q (q (q (w 0x2a462758676951f 0x6400780170fa5 0xd241784a9390b2 0x2a560cd83728693) (w 0x18c254bc1ad0d4d 0x262c39e4a9988ba 0x2a6e16387b89317 0x188a54ec35f0601)) (q (w 0x1a2443a41c7838e 0x6b41bc4a9f90d2 0x1d7c41188e29543 0x1dbc41988e29547) (w 0xc561a58314954b 0x160a553c34b0ce9 0x2aa62cd8543043e 0x15d2555c3b1092d))) (q (q (w 0x3ec1a44aad8c3a 0x14cc2aa4349856e 0x2ac613886f8955f 0xcec1b9816d061d) (w 0x5bc0be851a82db 0x2a8e4258aa29567 0x2ad623082c70c61 0x1c922d8c5b10c45)) (q (w 0x13cc3394ab7840e 0x2aee1a186769573 0x232255ec62b08e5 0x2af42b14abf8a12) (w 0xaec34e4ac18746 0x13ec35342b98572 0xb341c54ac38df6 0x9240ec4ac58596))))) (q (q (q (q (w 0x2b2608a88d8958f 0x2b2e22884531131 0x19d2566c2c10605 0x107451f4acf8c36) (w 0xe41d748219042 0x2b4e2378ad188e2 0xbc249dc2c91275 0x25c256ac2af0686)) (q (w 0x65c0a649718552 0x67c1b94ad781a6 0x1f8a56dc34115b3 0xe2a56ec7cd0c76) (w 0x129c2394adf875a 0x24ae2d1892a95c3 0x2b7a571c53b0b09 0xb9c4e482c7058a))) (q (q (w 0x2b9620e856695bf 0x18c2573c1a50255 0x39c4754ae988ae 0xecc2b84aeb81da) (w 0x2704310848095db 0xe944b54aef81fe 0x11cc018814895e3 0x15043184af381da)) (q (w 0x2bde30e857095eb 0x14457cc28d045d 0x2bf631f88e295f7 0x252a57fc45708dd) (w 0x18f457e4b018732 0x18bc0ca8a2495fb 0x276624a849313b2 0x123c0c980c70239)))) (q (q (q (w 0xe4c2aa4b038926 0x272607789c8960b 0x2c1e27984f51309 0x412584c4eb1191) (w 0x82c2bb4b0b8172 0x2c3e0d288bc961b 0x2c46018803b0469 0x2c4e01680370469)) (q (w 0x238a58ac39308e9 0x2c661a28b17868e 0x2c6e0ed80d305bd 0x1bea58ec0b107b9) (w 0x289c16c4b1f8b92 0x252c06b82da9643 0x2c8e35d86a70d3a 0xb7c16c80df1295))) (q (q (w 0x34c2678470964b 0x2ca630b8554964f 0x2cae27a84ed11c5 0x238a596c1b306f1) (w 0xde456d833f0366 0x20843f54b2f86e2 0x208626886fa8fd7 0x2cc632f865d082a)) (q (w 0x1344599c6390cbd 0x2cde5998b2e966b 0x2ce62c2820b1219 0x120a59dc0ff025d) (w 0x2c9c32f4b3d8c42 0x64c08e4b2785b6 0x2c562678b14823b 0x2cfe26884d70e19)))))))) (q (q (q (q (q (q (q (w 0x238a5a0c3b30909 0x17dc4714b4389ae 0x1bec0e1869e968b 0x238c2ea8292968f) (w 0x197c33186370c72 0x19725a4c6b90dc2 0xa4c5a5c6370b9a 0x2d2426884d70dfe)) (q (w 0xd0435586b90dc2 0x70c16c46e1867e 0xf7e03483de9693 0x14725a6caad08fd) (w 0x2cba5a7c09d0132 0x2cda5a8c4d109ae 0x197c33186370baa 0x197259bcb4b16a2))) (q (q (w 0x16544f94b299652 0x17fc2a0858293e7 0x17fc2a0898296a3 0x24be2ca892e96a7) (w 0xa4a5aac6850ff9 0x78434f4b5783ca 0xb6430f855896b3 0x2d7606c82da96b7)) (q (w 0x7840f4894b0d3a 0xb642a78b2896bf 0x1a3c3fa4b618c3e 0x1b8c1378b5696c7) (w 0x28c34f837305b2 0xb6c1bc80d901c2 0x1d043f48b630356 0x2d825b1c5350c3e)))) (q (q (q (w 0x185c32e854b0a9a 0x152c5b187fa8a97 0x152c34787fa8a9b 0x2d8603582388a97) (w 0xa3406e81db0ef2 0x6ac1bc82db05b2 0x167c30f854b0fea 0x27722a5c5310ff2)) (q (w 0x69c4a349dd8b3a 0x1a7435783d100ae 0x36406e80e10aa2 0x1fb42c982db05b2) (w 0x187c29a854d0a96 0x1f3229ac7410fd2 0x152e15682af135a 0x1a7c52f86870ff9))) (q (q (w 0xcd42a582db01b2 0x1fbc1bc81a706e2 0x7a40f087410fd2 0x7aa2a6c9ab0fea) (w 0x20940b085c91666 0x1fbc06c869f06f2 0x7a40f087410fd2 0xcd42a5455183ca)) (q (w 0x1fec2a8837105b6 0x9a4353454d8a9a 0x19c0cc81a71116 0xc0c11783730222) (w 0x1d043f7854b066a 0xabc3e6821d055a 0xdcc07a89ca8a97 0x152c3bc81a30256))))) (q (q (q (q (w 0xabc4a587cd043a 0x1d043f482db055a 0xb2c03088ea8a97 0xc1417f822f021a) (w 0x1a143fd4551843a 0x26c1e88553104a 0xd043fe86a70146 0x1fbc2a887cd0686)) (q (w 0xa340ed87410fd2 0xcd43bc87ed0b26 0x8c22a8c7f904de 0x24342ce87cd043a) (w 0x6640d386bb04da 0x1a7c34e855106e6 0xa342a580d901ba 0x1fa43f787f90a9a))) (q (q (w 0x7a40f081db0e82 0x9c413685728a97 0x1a7c4a58b5c8a9b 0x6640d3854d0d4e) (w 0x1424247455186e6 0x5a425a81548aa7 0x2040d3809702c6 0x1b3c3718b570103)) (q (w 0x7a416d82b51296 0x15345ab40978a9a 0x11ca4e5c5350b26 0xecc3f98457093a) (w 0x26c1e883cf0726 0x1de437289cb0146 0x34c06c80dd000e 0x14d43a087e9012e)))) (q (q (q (w 0x1e0f481e10b26 0x6640d3833f0d4d 0x1a7a04bc37906e2 0x25c16d89cb81b2) (w 0x1b5c3534097855e 0x15d413c821116af 0x2b243f983b30ae2 0x1de425280970f9a)) (q (w 0xdc40cc81a3034e 0x1d043f487ef06f2 0xefc00389ab0fea 0x7840f4854b0ad2) (w 0x1fb42c985350e86 0x13944a887fa800f 0x25e2528477099e 0x34c06e83930ef2))) (q (q (w 0x1fd416c82df0ab2 0x1fb42c985351356 0x5fc353454b800e 0x9bc28f851b0146) (w 0x1fcc55c8b549593 0x1fec37d849d0b56 0x133c26d84d308ee 0x1fd40d583731592)) (q (w 0x1d043f487ef012e 0xe5434f87790c36 0x34c06e80e10726 0x15642ab82b3056a) (w 0x1d043f482d905be 0x1c3f685930a6a 0x104c1cd40078a96 0x25c204bc5590aae)))))) (q (q (q (q (q (w 0x1ac18182370222 0x162c2c687f9043a 0x278c3bc86ed012e 0xad406e80e10f9a) (w 0xb7c15682af0566 0x1d0c3a087e905b2 0x1c1e185350fe2 0x5240c28970812f)) (q (w 0x152e10e8237029a 0x6160a681850291 0x2c8a5aac1110295 0x37454381310136) (w 0x8e2543c26f0356 0x6ac1bc828d0b4e 0xde4543877900d6 0x1fa43f781ab06e6))) (q (q (w 0x7840ed80070e82 0x1ff2543c09703d2 0x5325b1c3430d12 0x86410a88c315d6) (w 0x2d52575c7f10e86 0x8bc14a82fd1186 0xcd45b187cd15d6 0x1ac25187f10e86)) (q (w 0x15462a8837085fb 0x164591817b0251 0x1a7436786af0102 0xde415a894b0a9a) (w 0x1de406e81a305b6 0x2a1c3fa855105fa 0x1d043f487ef0b1a 0x76c00383c30a6a)))) (q (q (q (w 0x7943cb81e903c2 0x1440944081812e 0x874183823301ea 0x76c15682af0f9a) (w 0xcd406e80070b3e 0x68c1b98379051a 0xb6c04b80810ff2 0x25cc50a453581ba)) (q (w 0x7943cb84a705fa 0x1de403589250f9a 0x1fe4003859f0a6a 0xbf604b81db0102) (w 0x62430287eb0d05 0x25410d8a111116 0xa343fe86a70466 0xde419a8343067e))) (q (q (w 0x1d043f78adb06e6 0x6ac49287cd0fe2 0x36434f82fd0fea 0x1f3415782db01a6) (w 0x1de4253806b124a 0x2043fc859f0a6a 0x25c0ed81e103d2 0x1e00387410fd2)) (q (w 0x2064f186ed0735 0x25e00386930fcd 0xb6417ec61b0cb9 0x2c7a29ac1e50ba2) (w 0x154632e84d509ba 0x186c15989510d3e 0xb7c16c80d901c2 0x25444a585508d27))))) (q (q (q (q (w 0x135459945518c36 0x17243a1c6fb0d9f 0x36434f88250b9e 0x7840f4855105b6) (w 0x1fbc04b87fb0d26 0x27c204bc7410fd2 0x1fae26d855181ba 0x7840f480d903d5)) (q (w 0x174416c88c393e2 0x197c4a886390b92 0x1d043f487ef0cc6 0x25e04b87f509b6) (w 0x1fec00386910fcd 0x127446c4007812e 0x43447b4097822a 0x2a1e0888304942b))) (q (q (w 0xa9414c8a010126 0x134c277851a95d7 0x2cce15788b8963f 0x2d8e31b85c90cb9) (w 0x3c20282d314f9 0x3c0794b65802e 0x3242664b67802e 0x645b240c988c2)) (q (w 0x2a663278a9888c3 0x13cc2b886170ce5 0xe342c24b658766 0x2da629d820103e2) (w 0x274a4d4c2cd1351 0x2ac11a4b6b8c6a 0xb2c1c640ab8462 0x2dbe2bd83be96db)))) (q (q (q (w 0x2dc60a3802d0295 0x2dce165821f0605 0x2dd606f80530261 0x1a8208fc18b023d) (w 0xdbc18681c504d6 0x1a411c418b8366 0x2de627b867696ef 0xe2a501c4eb1405)) (q (w 0x2dee238846f01d2 0x1e725bec6e70dfd 0x1caa5bfc2cb059a 0x8e25c0c1ef03fa) (w 0x2e160328b838402 0x2e1e1a285f90ce9 0x1a7a08fc0cd023d 0x8741814b8983ba))) (q (q (w 0x2ab655684829717 0x2e3622d80c708e9 0x26525c7c62b08e9 0x7e411c49958596) (w 0x2e4e14f805d1723 0x8da46fc2cb11bd 0xb9a5cac231005e 0xd9c17f4b9783b6)) (q (w 0x136c28f4b998432 0x12c02683029737 0x11c420e83ae973b 0x7f41c74b9f88e6) (w 0x18bc1734ba183de 0x2be25d1c45b1742 0x64417f4af983b6 0x186423f41918606))))))) (q (q (q (q (q (q (w 0x22625d2c4f3128a 0x2cc25d3c3950732 0x14c44df4ba996c6 0x10fc28e49bf8b1e) (w 0x10fc0d9851e9757 0x117c08c8496975b 0x16de11f85b6975f 0x293246fc01511bd)) (q (w 0x85c2c14a4d8b1e 0x17411c4bb18a86 0x18bc247405d854a 0xe40638390854b) (w 0xbfa063c46f08e2 0x2ece164821906c2 0x2ed6055806d0469 0x28965008a250125))) (q (q (w 0x2b8a1dec04f0779 0x16944b64ae38b32 0x125c1ea849092db 0x28be0fc8a2e87ab) (w 0xd645dbc2c905fd 0x2eee10e8ae29773 0x155a57bcaf70905 0x1caa5dec5310b1e)) (q (w 0x2efe42e8019002e 0x2f061cc81e90ab1 0x2b9a5e1c2a10c29 0xe8c2394bc581fe) (w 0x4860c28120978f 0x7f41734bc995e6 0x2efa5e6c0eb1797 0x1a9a5dfc85d001e)))) (q (q (q (w 0xdc41bc83390366 0xefe02783be979f 0x1d3a1e0c04f0781 0x1084369474f809e) (w 0x2dbe0268b6e8da7 0x1b0a414c0e71051 0x1e8c52046c38fe2 0x182e2a0860a9483)) (q (w 0x24ba546c5eb1519 0x166c5a9492f8bc6 0x258e22f896296a7 0x28e21dcc0470771) (w 0x14ec1d04a3989be 0x2b1e1678ac68743 0x2e124cec53b1339 0xa7c5174b858b4a))) (q (q (w 0x205e1688816945f 0x2da246fc01311bd 0x2e741424b698b32 0x2a9642d8aa4850b) (w 0x202565c3871595 0x18ac06340818706 0x28ee3758a3a818f 0x2b0a50bc42d142d)) (q (w 0x10b45954ac3885a 0x2c1e2168b069657 0x2e9a525c42d1495 0x16742a54ba78706) (w 0x2b2653d8ac88a97 0x161a418c42d1061 0x1b0a5e8c433086e 0x2f4e328864d0c9e))))) (q (q (q (q (w 0x28da2a2c545158d 0x4451a4a378026 0x20c65378830946b 0x157a563cabd0abd) (w 0x17fc2e24bd58c56 0x2a4a5ebc2470bba 0x29b22eec5ed0bba 0x7b44f645ed8416)) (q (w 0x2a4a4f6c2cf0a86 0x198a536c5e50bb2 0x4225ecc5cf09ae 0x282a084c6bf0d96) (w 0x17642b04a0b88be 0x2f760fe87b897b7 0x19ca393c0830e4d 0x2a6a5efc67704f2))) (q (q (w 0x175437d4a9b858a 0x79416f4be18d3e 0x13ac19a89e497c7 0xb6412e865c97cb) (w 0x207212ec2b10626 0x3844a54313875a 0x2fa61a582ee97cf 0x1f725f5c0dd05bd)) (q (w 0xabc4e04a5394a6 0x2fbe31a894497db 0x2c2a4f6c21713d9 0x278c35646c78d8e) (w 0x27be4f7867697e3 0x24a5f9c61f05dd 0x21725fac1911766 0xadc5f44bf792c2)))) (q (q (q (w 0x2f462ce8bd097d3 0x2fe62e3868b17ed 0x109c3448b371099 0xdc25fdc8190eaa) (w 0x2fec42e4bfd866a 0x2b6c5a14bfb91b6 0x217431c8689109a 0x2584331865d1696)) (q (w 0x109c5fd828f0522 0x259a5a1c8190eaa 0xa4435d4bfb83b6 0x22ca5ffc70d051e) (w 0x1f62600c5a303fe 0x18ec36188e11686 0x10dc4b0865d10ba 0xfec1fe843507e6))) (q (q (w 0x21645fc88070b8e 0xbba333c6670f46 0xdc25a1c2af0686 0x171c4b04bf9866e) (w 0x30160778ade9807 0xbca603c29111c5 0x1aa43ec8c098172 0x1bfc0f081e911c2)) (q (w 0x135c16c82db0d86 0x2d8c30d863b0c72 0x1a24426865d0cc6 0xff421a83f3086e) (w 0x20643aa842707f6 0x17ac2ee85c717ee 0x199c2f3885107f6 0x22443f84bf78416)))))) (q (q (q (q (q (w 0x1efc2e38c0b863e 0xfec2f585dd17ee 0x238442e4bf78cce 0x10dc31d86350d86) (w 0xfec1fe843507e6 0x303e2e3865d181b 0x198c20889cb0df5 0x18e431b889f0aaa)) (q (w 0x259c32e81e103d2 0x1d542138c0b0f7e 0x1f642c685311032 0x2fdc5e88855181e) (w 0xfec2f585dd0b8e 0x199e33385e710a2 0x21624e5c49d1191 0x1a4442e884d16d6))) (q (q (w 0x2f46403868b0d2a 0x1a5a5fbc5a310a1 0x2f4432b836d0cda 0x27543f84c0b8a2e) (w 0x1fc621a843711c2 0x18e4471854d165d 0x198c32f8bad0b9e 0x14c440c8755084e)) (q (w 0x140a607cadb16c6 0x28c2b8851d0766 0x1c8435585fd0366 0x1bfc386854d0e22) (w 0x303c26884d7165e 0x1d542138b6315b6 0x1fc43ec85311032 0x169c42888551072)))) (q (q (q (w 0x21742c585a30b3a 0x303e0d986aa8fe3 0x1fc65e88c0b0fe1 0x21525fec28d17f9) (w 0x16842ca883915da 0x16b42d585c910a2 0x246c3d148398b16 0x21562d188510542)) (q (w 0x1c5c11781d104cd 0x3c4074806d00f6 0x1e8c0fb82e701de 0x169c42888551236) (w 0x199c04583f30b46 0x238a045cc0d0582 0x10542578a73013e 0x27d41b985ab04e2))) (q (q (w 0x236c33b867512c2 0x1a2442e86350686 0x74640c8755084e 0x1fc4426808b0fb2) (w 0x2e40f5408b97a2 0x109c486881b0386 0x1c5e01288190eaa 0x1f6438b83350d05)) (q (w 0x18dc606885d05b2 0x27d44a886330c72 0x10dc4f886630cbe 0x136c4264717886a) (w 0x22c3df82550e2e 0x21560f088988fe3 0x212441c82a301b2 0x109c06e8785012e))))) (q (q (q (q (w 0x105440c87550866 0x19cc1a384fe8867 0x1bec2d588390cea 0xb644a587131073) (w 0x20643aa84270866 0x95436784150c6a 0x25840e887d90a2e 0x20e20e8c68910ba)) (q (w 0x1c4c31a8819084e 0x74416d894b0d9e 0x105428b88190eaa 0x746344885d12c2) (w 0xb7a219c1e917ed 0x1fc40e8843301c2 0x22c3df82550e2e 0x14d45fb41d197a2))) (q (q (w 0x22c3df81d10f46 0x270c0f28bf68117 0x10ce1488b2c83a3 0x1bec277867714be) (w 0x2384013885d1296 0x1b0c2ac85d30b96 0x228430d861f144e 0x21440f282d905be)) (q (w 0x10dc0e887d90b46 0xfec1fe843507e6 0x162c40c8755084e 0xc8436141d1909a) (w 0x1a1442e833d0e27 0xfec1fe83f306e6 0x1e8c0e887bf0356 0x21345e8808b10b2)))) (q (q (q (w 0x1c5e195885883a3 0xdc41b980bb0315 0xcf4320830f004a 0xac453488a1115a) (w 0x20643aa84270317 0x20e605188e28fe3 0x1efc3f883230d85 0xfcc342885d0e2e)) (q (w 0x216442683fb07fa 0xfee1a1889a87e7 0x22c5e883f303a1 0x22e04588590d1e) (w 0x201c0e8c28d1355 0x1854348868f109a 0x22c3338431086e 0xff6086830287e7))) (q (q (w 0x23841be82a1065d 0x10d421b837d0d2e 0x10c421b8bc28e2f 0x2cda3dfc08b0cce) (w 0xa3440c8755084e 0x201a213c7a3109a 0x1efc2138755854e 0x22c30a87170fb2)) (q (w 0x216421b84310cce 0xb04173442787e6 0x133c0cb852c8e2f 0x10c421a89f506f2) (w 0x216442e8807051a 0x109c34a8689094a 0x10c4333808b0c2a 0x201a1f9c3f3086e))))))))) (q (q (q (q (q (q (q (q (w 0x185414686951182 0x10dc21886670116 0x2a22213c3f30f0a 0x109c4268755051a) (w 0x10c4333808b0c2a 0x22e1f98785086e 0x12121f9c1ff1255 0x116c1c7442781ea)) (q (w 0x10d65f382de8863 0x1a8221bc4dd0cc5 0xecc23f46678386 0x1d565cb85568d43) (w 0x1aa23c2c49d1809 0x266a3d1c0d701be 0x12ec06347bf8592 0x247c4648a570096))) (q (q (w 0x150c31583bb0936 0x1fc616483028fb3 0xcf41b9480781ea 0x146c205851c9033) (w 0x21261d184768817 0x213654685e70f59 0x21f2428c0f51275 0x194c5eb48598936)) (q (w 0x1314318485d8a82 0x2b40598236898b 0x2da44bc8bb48167 0xe4238491b8a76) (w 0x166448d4a2788de 0xc401684769237 0x7aa52bc1f90466 0x2da44c64a8d83c2)))) (q (q (q (w 0x194416789da931b 0x24e0458092965b 0xa12155c08b0555 0x22c14b42858116) (w 0x24de0458936852f 0x9f24ffc08b13fd 0x22c500427d8116 0x6604580189403)) (q (w 0x28d251bc08b146d 0x22c00b4a358116 0x3e045800e802f 0x152a4b8c08b12e1) (w 0x22c4ec454b8116 0x28960458a2493b3 0x2d9a230c08b08c1 0x22c5754b378116))) (q (q (w 0x22e0458bf495d7 0x22c242cc45710b1 0x140a458c1fb0a76 0x4742474b67910a) (w 0x2f0e168801a823b 0x119631584650ac9 0xc125e8c6050b05 0x2f9e1058bd7866a)) (q (w 0x158a5fac26f1645 0x4aa5fbc53b03f6 0x1341824c0581a6 0x13c2494c0b8096) (w 0xb243184c0d8096 0x304e00c871e9823 0x11da608c6511821 0xb244a14c15874a))))) (q (q (q (q (w 0x305e1d2838a9287 0x30661d485f10acd 0x1cba60dc53f0c61 0x307600b8019001e) (w 0x307e00b80190715 0x30861d683a9080a 0x5c00780190035 0x2cde59b84729847)) (q (w 0x23ea5b6c2cd16d9 0x30842b147d98fb2 0x24a612c64f11f7 0x2db45714c278432) (w 0xb241834c29843a 0x139c6114c2b86ca 0x25e461486309847 0x27aa616c5990a76))) (q (q (w 0x2e545b64c2f8c9a 0x30c6316821d0b0a 0x161a2efc5df0ac9 0x160a619c59d0c0a) (w 0x2ac23a7c5890e9e 0xdc1174ab18b56 0x1845b8814904fa 0x30de2cc8978986b)) (q (w 0x30c4589827d0285 0x18410e83050606 0x16e02d814c9873 0x6fa61dc9eb1841) (w 0x8544984c3d8112 0x2e744ff89369263 0x310610f8584987f 0x221a621c64f1841)))) (q (q (q (w 0x19c0494c4592e2 0x311e0a3814d0226 0x24b2624c0170efd 0xcd41b9492d83f6) (w 0x313608781489897 0x24a49dc1151275 0x3052627c1b9036a 0x8142b24c51899e)) (q (w 0x14343414205875a 0x2bac11b4c538c9e 0x8745754c55843a 0x25ae1d6896a98af) (w 0xc0a62cc21d0609 0x87461c8ae316da 0x185421c83ca98b7 0x646244c5d8726))) (q (q (w 0x30a2624c4e7001e 0xe32614c62d186e 0x45424e809715e6 0x30de0f287a695e7) (w 0x317e004859d1871 0x256c02b4c618f3a 0x24e43974c63879a 0x23dc0a480ed16da)) (q (w 0x127404b83bf00d6 0x3c453e4939822a 0x150c6204c6581d2 0xb9c0fe8b9e9883) (w 0x64409e8c4498cf 0x1614316830318d3 0x23aa635c21d0b3a 0x164c2ab4c6d915a)))))) (q (q (q (q (q (w 0x31c619e889a98df 0x293a21ac43505b1 0x30416d4a4f8856 0x2b62060cb0b020a) (w 0xad45ae4b0b868e 0x6640d386a696bb 0x6a60d48baa98e7 0xdc4146859d1861)) (q (w 0x45462c8303066a 0xab44cf4bab843a 0x76c14682d906e2 0x1ac2cf8925046e) (w 0x18b43a74c75843a 0x19cc19a85f505fe 0x31de279821d128a 0x26a45b98c5f0ea5))) (q (q (w 0x1fda62fc21d022a 0xbfc1648c79800e 0x6ac40c8373066a 0x2eac63a83bd15c6) (w 0x1dc46354c7b843a 0x2eac63a83bd18f6 0x1fc45ce8c689757 0x1f0263dc21d0592)) (q (w 0x31ec3d98c5f14b6 0x31aa5d5cbab0f96 0x1d8463a849d077a 0x31825d5cbab0f86) (w 0x87408a89a916e6 0x1f9c3208c7698bf 0x204c62f880918f6 0x1f9a5d5cbab1016)))) (q (q (q (w 0x18643208481100e 0x2024279821d18ee 0x317e52d87f6900f 0x2b323a7c2890e9d) (w 0xb045ce821d18d2 0xa441bc4bab9756 0x10c023848498c3 0x31ae365810498d3)) (q (w 0xe1c40f84f308fd 0x19045354c7b870a 0x50a63ec7f914d7 0x309c1824c7f92e6) (w 0xe3c4004c279816 0x32061d983cc9003 0x1fcc641c3b31749 0x321633b86410fda))) (q (q (w 0x242438f8c830e95 0x184033809306c6 0x321e63f89410092 0x235e40084cf11ad) (w 0x321c644c3350601 0x102c58b4c878592 0x17e45d289e70352 0x16440d58b650bee)) (q (w 0x1ef43dd87c10766 0x1bfa58bc7390f6e 0x1aac58f86730bee 0x102c53d875b15fa) (w 0x11040828b409917 0x1aac52f87070d92 0xd1c1a28c8b18d2 0x25428e840b06e6))))) (q (q (q (q (w 0x20a40cb809314f6 0x48c00880b7146a 0xb6a646cc7b05d2 0x16445a64c8f92ae) (w 0x1c7c3a5820b0766 0x323c19a8909060a 0x323464380d301da 0x2d9258bcb171282)) (q (w 0x1d04518843f168a 0x147420587ed0fe6 0x2c7c19e834514f6 0x2c5c44d8b0b0356) (w 0x28c65d5849d18f6 0x6ac58bcc8906e5 0x28c463e82c9168b 0x13644e24a319756))) (q (q (w 0xb6c52580e10a3e 0x82c2b9861f0a6e 0xcd41a28671060a 0x16440d58b5d06e6) (w 0x1f043ad881f1076 0x13bc216849d10c6 0x28c65d58a3109e6 0x28c57e895311c5)) (q (w 0x14742058b0b068a 0x6ac58f837906e6 0x129c518495389e6 0x190424087f2969b) (w 0x2d043f94c878c32 0x321c33b833d0fda 0x207c0c54c7d98fa 0x10b427987c10eb6)))) (q (q (q (w 0x322a507cc7d141e 0x6a45858373068a 0x20e263ec83b0356 0x17dc1bc851d0816) (w 0x19cc5c381ab068e 0x1864228842b0cee 0x31f46348481090a 0x2e24149483998f6)) (q (w 0xb6c16c86e501c2 0x18841a28a5f0106 0x120458583730352 0x218c0d58b5d06f2) (w 0x1d9c41588531082 0x2882372c8390f8e 0x8542b9874b0a72 0x10d40ed822f0416))) (q (q (w 0x1e9241cc81f0eb6 0x297c510c2910646 0xa341b986711072 0x16440d58b5d1356) (w 0x218c3e0875b1076 0x283c372842d09e6 0x454086813d094e 0x283e5d58b4d01ea)) (q (w 0x13cc5a6cb6b10c9 0x28c407a81150dca 0x283e5d58a0f094e 0x187433b8be70ae9) (w 0xecc518c47f0c32 0x202425388030b22 0x283c5d5880f093a 0x129c5a0880297cf))))))) (q (q (q (q (q (q (w 0x2f9c07a81151012 0x2f9e5078bab101e 0x2f9c279849d1011 0xc843fc4a0f941e) (w 0x2192643c87717cf 0x32244f288431906 0x283c24e82c10642 0x1fdc10589be9907)) (q (w 0xcf418287f30fda 0x7fc6418c85066a 0x127416080ef05ce 0xc8443b4c83941e) (w 0x296c48e8c86990b 0x321e43187ab10e2 0x133c36280e302c9 0xe642e584750dfe))) (q (q (w 0x23c45de8393072a 0x116c47681ab029e 0x1e943a58861016e 0x13bc279881f1076) (w 0x7fc6438c83085a 0x76c0f781f703fa 0x2eac09180ef05ce 0x283c24e82c105aa)) (q (w 0x13cc46b40e3894e 0xb9c0f781fd0e96 0x7f43a546c58582 0x4dc36248d783de) (w 0x38c0258115021a 0x2f5c33b40e3941e 0x11fc52686190416 0x3bc17381ff101a)))) (q (q (q (w 0x202416088030766 0x127440484f3094e 0x38c5d5880f141e 0x7bc0fe879c8d8b) (w 0x43409b82e717af 0x283c16080e30d8a 0x1a7436a821081c7 0xacc5c385750d8b)) (q (w 0xb64070861b0c3e 0xc12507cb5d05be 0x2c3619a8671161a 0x15d42a681c31479) (w 0xf342048029138a 0x69c0a18051079e 0x2c341b98371032e 0x28c427c84fd141e))) (q (q (w 0x20f42c883b316ba 0x1d7c411884b05d2 0xdc2641c4a710be 0x2c34507821515f2) (w 0x3b40738a310036 0xba441e85910766 0x4fc42f875f1046 0x2604049413f9906)) (q (w 0x1d8410a890906c6 0x129c09f4af99282 0x8ba09fc86b093a 0x82c4b88c839176) (w 0x120c310861d0aea 0x1d8441e85910766 0x4f4253885f0f86 0x4fc07a81150222))))) (q (q (q (q (w 0x202c5d5886b0f86 0x25f44d3413f81c6 0xe4c43683050642 0x2934478891d0416) (w 0x1e9c00d886911da 0x7bc0fb81fd03fe 0xecc07782e703b6 0x21ac41e849d10be)) (q (w 0x7f400d497d8582 0x129c4be4c8783de 0x25f60718bab027e 0x43409b8c8705cd) (w 0x38c09f82c112fa 0x4fe10c822e81c7 0x25f60c38c3d06d5 0x30f60f68297045d))) (q (q (w 0x321e22980b90905 0x120c07084f50d8d 0x187429c82db08fe 0xc1410585750c3e) (w 0x6ac5ae8373066a 0x20cc3b782e90246 0x8ba363c3b30b22 0x22ec3b88c8992e2)) (q (w 0x188430e85750416 0x3d4088813d0906 0x129c42283b30b22 0x129c42286c710f2) (w 0x2eac24e886710f2 0x1dc6071881310de 0x1c34646c7210bf9 0x259c13b83950b96)))) (q (q (q (w 0x279c4df85710ab2 0x7fc3d788750a62 0x3bc17381db03ee 0x20cc42285910766) (w 0x129c433886f10b6 0x21e43b887cb0582 0x38e0718bab093a 0x1dc63178b6d1341)) (q (w 0x2024d0c0a30a39 0x13cc2404bab8826 0x51c0548284991f 0x2db2648c1150292) (w 0x16841ed406380c6 0x75446a4c938746 0x115c3f88b9d14fa 0x325632582c9022a))) (q (q (w 0x32440a48063077d 0x238a031c11513b2 0x1eb264bc40b10fe 0x1b2c0604c99863e) (w 0x32760bd84809937 0x276211dc23b03b1 0x112c1f149d9822a 0x32861918792993f)) (q (w 0x1fb2213c4271461 0xecc2134a3194b6 0x32962798ca38b22 0x23c60587f106d5) (w 0x329e025804d011a 0x13cc37280f51689 0x43441c8a5e8dcb 0x24dc180809500ce)))))) (q (q (q (q (q (w 0x31f416483350ce2 0xa340c587f306e6 0x16444d581ab16ba 0x218c423875b103e) (w 0x1b9241cc7c11076 0xcf44754b458592 0xb34165889b12d6 0x317c5a286e50c5e)) (q (w 0xefc4ec8839168a 0x2e12372cca701c6 0x1dc410c8491116e 0x52c18083050c5e) (w 0x325245bc06b022a 0x25f413e8b8511ee 0x4540a58ca7116e 0x23dc57948b780d6))) (q (q (w 0x2bce489811508ae 0xa1262fc06b022a 0x2b14086814b0162 0xf8c1f083a7121e) (w 0x31f603585a51262 0x1d8c413895310c1 0xf0463e8871109e 0x329c07186e518be)) (q (w 0xecc27984268dcb 0x1f1c3dd87c10b1a 0x226c19e8006992b 0x276464a8839168a) (w 0x1b9465380e3077e 0x1fc44be83049073 0x14c42c685748fe3 0x20e40358af292fb)))) (q (q (q (w 0x10ac4a94af3822a 0x15cc3388c8a92a7 0xbfc49b820b012a 0xdcc2a682c9066a) (w 0x62c0d589ab0fe6 0x31ec423875b1616 0x322e49e890e968b 0x13cc2138c6912a5)) (q (w 0x16342988c7b168a 0xf740868c16884f 0xcd421c89950602 0x1c16483730a3a) (w 0x218c0c584f30356 0x109c3b3882b10a6 0x327a1eec3c100d6 0x329c1ee44278b4e))) (q (q (w 0x38c372883915e6 0x1b962d383e287bb 0x13cc0d5851d0872 0x2bcc1e083dd0f82) (w 0xf76071883900d6 0x1d2a41cc0490291 0x16941f0495381ce 0x2d160358af38746)) (q (w 0x169c4b889691915 0x30d41c64c1780d6 0x27644d48c591226 0x51a645c21d022a) (w 0x120406980f50fe2 0x31dc30d861905b6 0x38c6538c8b043a 0xb244cf4c7789e6))))) (q (q (q (q (w 0x62c3f98373133f 0x6ac40f875b108e 0x311264ac21d0f82 0x1d3a64fc21d0322) (w 0x1d4c049874f8a86 0x43464f806100ce 0x874181819105fe 0xb2453587b2993f)) (q (w 0x32542798c77193e 0x31de0718ca71916 0x8742cc8b691249 0xf7663b83dc924b) (w 0xec445b897d1019 0x52c3f8820b13b2 0xefc08a80e300d6 0x22de40780e313b2))) (q (q (w 0x23dc4bec0ed0f39 0x276603589130292 0x27640868111182d 0x13cc65188030e8e) (w 0x203c45b83c11012 0x322c40348b781c6 0x38c1ee8747116e 0x22de5b587c8900f)) (q (w 0x276647b80ed0719 0xf7463bcb6b1021 0x2be43fa43dd900e 0x30f461b4807915a) (w 0x30de4b9814a95f3 0x2b5c1b94b0d961a 0x2bdc310867105b6 0x164458680f50906)))) (q (q (q (w 0x2d1a56bcca30766 0x27142b885750bee 0xf341e784090052 0x283c27c8ad700a2) (w 0xba42c883b31946 0x201c00d440996ba 0x52447b80d301da 0x25c42f480780d6)) (q (w 0x212c41e83bf0812 0x1026435875f1046 0x43408883c1182d 0x38c2048807022a) (w 0xf743e1880b0ec2 0xc0c166801a8813 0x1d3c4ca480796e6 0x434088801b0126))) (q (q (w 0x1d840308067100e 0x1fc40a5474f843a 0xdcc4cf87f48fe3 0x2be400d48079032) (w 0x53406980ed05be 0x4340888807032e 0xef457188690fe2 0x1d3c10e880b18ea)) (q (w 0x1f0c20487611916 0x5221eec0e307ba 0x11ca204c0e5021a 0x12c0f78ba10716) (w 0x3bc0a482e7179a 0x7fc2188b9e8e9f 0x12407782e703de 0x1d3a218c06b00c2)))))))) (q (q (q (q (q (q (q (w 0x102616084310812 0xde21eec0e307ba 0x2cfc35d47f1851a 0x2d6a403cb4b0cbe) (w 0x1a7c564499f83ca 0x15d426780e10386 0x187423882db05b2 0x3d4241844f0c42)) (q (w 0x26ac419876f0d8e 0x16441b983b316ba 0x1b1e20487cb0356 0x1cac31089df1211) (w 0x34c07380ed05b6 0xecc1b983350d8e 0x21141df809710ce 0x21e420487cb0356))) (q (q (w 0x18c48989d88d8f 0x18e0358115012e 0x6140df80b10dc9 0x2442372c06b029a) (w 0x3b416f872b03b6 0xa3437280d301ce 0x1ac03183c106f2 0x1f2c43781ab0d8e)) (q (w 0xf7440980e30812 0xab40308c8280c7 0x265417f810d0e56 0xa341b9833518b2) (w 0x6ac031821d06f2 0x10243e5881310de 0x11ca031c3dd01c6 0x1f32071cb9f0076)))) (q (q (q (w 0x161a1eec343067a 0x2682363c5f50416 0xb0c46a46e5813e 0xd601a83ae9343) (w 0xbd24e2cc2108e9 0x303a4ecc043008a 0x13846114a0f833e 0x2b8e148837695af)) (q (w 0x9b41388acf05dd 0x228e16888a295f3 0x1be4394843d0d55 0xb3c46a443d8bf6) (w 0xb141c54b0d8a86 0x20bc31a8a6e967f 0x303e4f7881a968f 0x25f260bc97b0779))) (q (q (w 0x34c44f4c2381ce 0x1b26364810698eb 0x320e4a581dd05b1 0x1aea645c1f10f71) (w 0x2f72219c69d0866 0x169c5b74bdd83de 0x2f3411c822f054a 0x8046454b6f80c2)) (q (w 0x3256051851e9917 0x24aa4ddc58d1375 0x1840a44c9f8a7e 0x61405781be994f) (w 0x1afc64d40af829a 0x186413886e50902 0x1cf4529867906e2 0x2c2c3ed84f30fae))))) (q (q (q (q (w 0x78c0ee869c9937 0x6a435d86a7086a 0x1cf4191879516ba 0xd14654c7d70fa2) (w 0x13cc3e68b0b1936 0x129c3ed87d50316 0x1f4439e8123093a 0x1d2655c0630fae)) (q (w 0x59c070840f04be 0x1b4435b815502ca 0x28c21a86bf0d72 0x10d203ac51f1592) (w 0x55635d86a716be 0x39c3dc81db193d 0x11c451384350fbe 0xa4426786a702aa))) (q (q (w 0xc8c58f879500ea 0x62c1a3834507ba 0x1cf41b98b5d06f2 0x6ac22b87d70fa2) (w 0x24ac1d188ee881f 0x55421a87df03b6 0x1cf41bc82910d4e 0x1ade39f87d70fa2)) (q (w 0x1adc28d80ed18a1 0xc8c3ea87950356 0xd1c1a283dd1952 0x103c3ed8c9b09e6) (w 0xfec03181231956 0x1ade5688afe881f 0x1f6c1908a5b0f99 0xd0c1b946d18f62)))) (q (q (q (w 0x12741fd86d095a3 0x1ec2368c40f00c6 0x18c2078b5f87f6 0x1840578b6e881f) (w 0x282c5ee8785075e 0xf7439f867709d6 0x11cc19087cd0c82 0x3bc22b847109ce)) (q (w 0x43c54d874e8f0b 0x1e1403588e715e2 0x1f343208a5308ae 0x2cfa3c2c32107ba) (w 0x1240308431021e 0x294e077814d028e 0x2cfe17381ff18cd 0x1d3a5b7c1890a25))) (q (q (w 0x15ec11c4bdd8862 0x2bc4057822f077e 0x30341c5813903fa 0x2f7416282a50922) (w 0x13845298b6f1416 0x3bc22b847308e2 0x18c1fd8784815f 0x53209cc40f0da2)) (q (w 0x116c59f440f92e6 0x1b4607784310e9e 0xfec3a7cb6b0fc5 0x2e4a09cc0630272) (w 0x6fc1df8a2f0af6 0xcbc1c6811315e2 0xb0c16282a50922 0x13a425d8a0b17ba)))))) (q (q (q (q (q (w 0x11cc2388a53083a 0x44e077849d08ae 0x206c0e18ab312c9 0x7943cc457b921a) (w 0x25ac3c2c80d0646 0x1c224b2c457093a 0x19dc06184b70d52 0xabc29886231036)) (q (w 0xeec2a08b38896f 0x19042d384b7101e 0x7943cc83230fce 0x1ffc4e181e903c2) (w 0x24aa25bc4790e8a 0x1f9c4b28b9f0a7a 0xb642bd81db0696 0x48c16d8b5d01c2))) (q (q (w 0x11e415787450ffe 0x291c03184cf0f9e 0x11c4273813909c2 0xc5a2bdc457093a) (w 0xd2c3f38249059e 0x56c25b879d066a 0x5240c2880d021e 0x15ec0358af10746)) (q (w 0x13842738a470c8e 0x18c3e7847308e2 0x26dc09c849d08ae 0x18c09c87cf055e) (w 0x1a740d486ba896f 0x70c080810304ee 0x13cc486881b0cf2 0xc8c3cc457b804a)))) (q (q (q (w 0x2d7435d869d03ba 0xd4c1a887e70352 0xb64012857b0696 0x1d143ff880505b6) (w 0x12dc40484f3055e 0x15ee09c80630f9e 0x200a384c59312b9 0x129c09c895d8af6)) (q (w 0x25ce63a87ce92cb 0x167c4ae4a5380c6 0xec42b7880f0b0e 0x82c30c85f508fe) (w 0x13cc48689450cf2 0x12dc40480630f9e 0x2bcc3c2495d8272 0xb64035847f0762))) (q (q (w 0x1e1603187cf055e 0x146428d80a102a9 0x11c41d184cf101a 0x200c3c2844f08e6) (w 0xd4c1a887e70af6 0x294c4b2895d0696 0x1f3c3a287ff100a 0x12dc40484f300c6)) (q (w 0x4e43da8c770272 0x15ee52a8808896f 0x2bc2bd4785893a 0xc843f3834b0f0a) (w 0x12dc09c80630f9e 0x177a09cc13918ee 0x39417344b78a7a 0x38451e457b858e))))) (q (q (q (q (w 0x70c1368199013e 0xdc41b982db0172 0xd0c4e1881b1686 0x76c4e145df855e) (w 0x18c2ef87dc8f0b 0x8ca2efc1391016 0xaa4aec1ed042e 0x28f44718051072e)) (q (w 0x57c14881970286 0x16d412c825702a6 0xdcc10680f50202 0x5b45c3867506e2) (w 0x2fa44aa8959061e 0xd0c3af88231096 0x19d2080c2b70c82 0x19042ce8be90d8e))) (q (q (w 0xef441e810110d6 0xd0c24e84a710be 0x3bc19587a70fea 0x1845e441018642) (w 0x2e8c16382c50036 0x103a12cc76101de 0x40405782590862 0x1f0c40580ef0686)) (q (w 0x18c09c87dd0bbe 0x2d0c2b68674815f 0x40615783430c46 0x279212cc62d05cd) (w 0xd0c080881b08f6 0x16ac55141018c6a 0x258404f8271082a 0xd0c4fa88db06e6)))) (q (q (q (w 0x279433a84fd09f2 0x217c31a87dd0686 0x21b42ef87c30226 0x18c09c880b015e) (w 0x27c1368666815f 0x44e1b88373121a 0x21ba09cc1dd0865 0xc8c3d743979136)) (q (w 0x2d7407089c30272 0x216c419876f05b6 0xcfc1a0886f055e 0x1f941cb83370ffa) (w 0xe5e057881300c6 0x1ff2219c0ed11dd 0x21bc2b6c321114a 0x1f2c03187e51026))) (q (q (w 0x44a1cbc0af072e 0x44e012881b0172 0x6ac5ae807506f1 0x2d2c6038b2e8bbf) (w 0x194c4e2466795b6 0x177a40dc6270caa 0x197c0898639067e 0xb6c56d89c31232)) (q (w 0xabc42d88330ede 0xe5c43d84db10de 0x204c03187e510de 0xa3c33345df815e) (w 0xc7c3d785d5165e 0x18ec31b86390ffa 0x20cc3b7865f0cc6 0x18c3f2886f10b6))))))) (q (q (q (q (q (q (w 0xe5c43d85df0f96 0x21ec26d80af1026 0x18e057886f072e 0x2be56d8bff165d) (w 0x2c8a1cbc94b05b1 0xdda2efc09b0042 0x15824b2c13115f6 0x1bc0b149c58a7a)) (q (w 0x82c028823280df 0x111e223861494a7 0x2a8e4a584550c45 0x1852559cb4b180d) (w 0x9d42b94af38bea 0xcf4190877895f7 0x168c30a4b2f9136 0x6446444b398bc6))) (q (q (w 0x2f262e4865a96df 0x2ffe3b9831f0ef1 0x301e22f81190921 0x2532084c0430211) (w 0x17b433a4c5183ea 0xa3c55945ed97d2 0x7bc0fe87249567 0xc8464c4c6783ee)) (q (w 0x1fec195879698ef 0x6ec0a64c7798ee 0x3226605893700ce 0x32661c283890ae1) (w 0xf3a479c5a711e5 0x69c5714c9b8136 0x32a60f787d295c7 0x29f2655c3210fe5)))) (q (q (q (w 0x32b63128543179a 0x23ca657c0670299 0x2c4c5da4cb18782 0x32ce10a82309627) (w 0x169c4b88b770125 0x2ddc10c823096ef 0xaa65ac5a712e2 0xae03881e700a6)) (q (w 0x1552038c16f0225 0x84a65bc3830712 0x32ee1868cb98392 0x304a54bc19b152d) (w 0x151a609c017001e 0x2ffc3ba4cbd8b72 0x330614a8092997f 0xdcc44f80711385))) (q (q (w 0xae4178407195aa 0x12c08d809295ab 0x331615a82da9987 0x8ba650c3211941) (w 0xb0454d4cc780ce 0xd621080349537 0x1772210c5e314d9 0x152442645dd8bd6)) (q (w 0x29b62728ad6909b 0x2fda063c04b018d 0x16544584ad78b32 0x1a603484269163) (w 0x293a213c4a715e1 0x4c61e4a4f808e 0x22e5ce808a95e3 0x30e22ccc59918b5))))) (q (q (q (q (w 0x2461a4bf78012 0x2dbe5ce8b6e986b 0xaa21ec42f0879 0x29ec64b402b8732) (w 0x1d613780749873 0x972045c2c90115 0x36c015425d8c76 0x4e60f181388057)) (q (w 0xbc261ec3210f61 0x316e0bc817512ae 0xadc3208cbb17d1 0x29cc30d82f0992f) (w 0x6453e4cbb82de 0xc841ee4cc9801e 0x2b3e56789c09997 0x151a02cc6b100b1))) (q (q (w 0x2a02666c5c303ae 0xc1a540c7e90c82 0x4543c74ccf843a 0x173c2aa4cd190ca) (w 0x335636d872899a7 0x11e02380450ae9 0xb9a654c1fd1951 0x1dfa66bc0eb040e)) (q (w 0x2e7a66cc0f101d2 0x16a66dc06b00c2 0x3084237405b81da 0x337631386530caa) (w 0xe2a635c6a318d5 0x3b423b4cdf8076 0x3b460a4ce1875a 0x169c4b8893c982b)))) (q (q (q (w 0x24542198ac099c7 0x99a219c3a30b4a 0x339601a83af083e 0xbd25edc53d17b5) (w 0x1b1e07f8acf0d8e 0x2b3e257845108fd 0x27025bdca2716f5 0x27bc4aa4b3d967a)) (q (w 0x116c5cf49ef8c82 0x2cf607f8b3c99cf 0x1af627f86bd0e21 0x33a62d585370ae1) (w 0x18c2675c6551841 0x3a400d4ced8caa 0x17942af4cef81e2 0x33ce10582f499e3))) (q (q (w 0x33d635c87010885 0x27aa67bc0f105cd 0x173437f49eb8ca6 0x33e626885cd8baa) (w 0x2ac267dc4ad1841 0x25844fa8415095e 0x33f62f285669563 0x33fe24b88cd0999)) (q (w 0xe32680c1db05bd 0x235646a8d0385a2 0x2352682c055079d 0x150c5bd48d5961a) (w 0x17dc61c4b0d8c56 0x2bbe2798aee9873 0x2b04312853f18c9 0xe8c2d281ff0ac6)))))) (q (q (q (q (q (w 0x26c14788be9a0f 0x34260358928917f 0x1dfa685c0070f65 0x3422686c0110012) (w 0x96c5de4d098b4e 0x320c34f4d0f84ae 0x34460f182de9907 0x2562689c09b111d)) (q (w 0x215a11ec2bd047a 0x2df268aca710c6a 0x2df644782930e92 0x198a689cd130261) (w 0x17543314d178b9e 0x63e263818e9a33 0x2d2c5598aa111c5 0x2a160b88a849543))) (q (q (w 0x1a0a68dc2c9199d 0x19443fd4d1d8c0a 0x5c6644d1f8c8a 0xcdc3f14d21880a) (w 0x34962a386309a47 0x1f72693c1e70aad 0x1f8a694c7f5066e 0x3d46674d2b913e)) (q (w 0x34be1b282fe9a5b 0x33fe22e850d19fd 0xf5624b83d5077d 0x34c622e850d0921) (w 0x2d62223c4470125 0x78c5914b5983d2 0x126455f4d339386 0x270c0ee8d32957f)))) (q (q (q (w 0x2ef60f28bbc9a67 0x7744e14d358ba2 0xb6c06b8c829a6f 0x18e4598494b9296) (w 0x18946124d398df6 0xeb40ac8c20984b 0xa0c30683170ace 0x34ee0f882308c1b)) (q (w 0x33c2619c21d1865 0x13ac2424cf19842 0x33041184d3d81ea 0x37444f4cc18156) (w 0x7ec1d18a1a9a7f 0x24fc2b04d418b4e 0x351616686f69a87 0x27126a3c6290d05))) (q (q (w 0x18b42c249c58bc2 0x229a6a4c21d135a 0x1b844554d4b866a 0x35360d883790522) (w 0xdc2403ca79100d 0x354619f8d4f851e 0x186431c85010901 0x114425784809aa7)) (q (w 0x354c32f865d0b9a 0x354e35f86ab0e2a 0x26c19f8341111d 0x3556097837906e6) (w 0x355e15b83371381 0xa3c1b983411a65 0x120a6acc3790522 0x12126adc385070e))))) (q (q (q (q (w 0x354e6a9842b085a 0x252e4a581e31649 0x1fd43f487ef1a99 0x33f661d8cfc9abb) (w 0x540eb818f062d 0x20ac4298d4c831f 0x133c5864d5f90d6 0x17442c6866310d6)) (q (w 0xb0c3188d0710d2 0x358622b8c0d0ca2 0x1f0c411884b1ab1 0x1d7c6994d5994fe) (w 0x6c43e188231096 0x212c4a58a969a67 0x27641b987c31046 0x31826b1cd511156))) (q (q (w 0x3fc6a94c61835a 0x3596411875f10be 0xe141c38885103d 0x6c453d8a7f1a9a) (w 0x2a561a08a949acf 0x35446308d671ac9 0x6c46aa4d65952a 0x1e843d287a701fe)) (q (w 0x22f26b2cd650e6a 0xc244c28d6782fe 0x35a63eb873d0cda 0x35a43e68add100d) (w 0x6c43eb873d0fa2 0x22ac544828f0522 0x107455e48078fba 0x2d445868c651a42)))) (q (q (q (w 0x18c42ce8b2d0afa 0x115c60686510586 0x35322becd3111b2 0x35842c68a7b104e) (w 0x115c6068d0714fe 0x1c9c2fe4d318586 0x34c42b84727885e 0x15f41d88d5f077e)) (q (w 0xb0c318852f11b2 0x29fc393865108ae 0x31846a88a951696 0x314c690457d8cda) (w 0x11c455e8283083a 0xc5c06981d70b86 0x15f407a88cd0256 0x115c16186310246))) (q (q (w 0x213c6a6457d8ca2 0x357c29d8869104e 0x3532698c5910b26 0x358641e8815106e) (w 0x4ac00f80d51479 0x15cc176820d025e 0x86c4838446947b 0x182c2c38c651a42)) (q (w 0x28f46af859d165a 0xb0c318852f0ec2 0x29fc6ae865108ae 0x14342878b0f066e) (w 0x115c24b84eb0cfa 0x34741df44479aa2 0x18241264487890e 0xc5c34181d70b86)))))))))) (q (q (q (w 0x121c22388cd0912 0x15f424d8d611a62 0x194416186310e4e 0xde453f828d1aba) (w 0x1a2422b866d0246 0x2d2c54a8d5118c2 0x229c0d18337066a 0x35343f587b6849b)) (q (w 0x34cc6ac8a7f14f6 0x31846b1833f0682 0x1552126c689049a 0x126c24344478822) (w 0x19442758491092e 0x1b8407a87970dca 0x22ac6aa8335066e 0x1a243d381b106f2))) (w 0x93439a879b0f42 0x24d88ae 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,102261359853621),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(21,454903697558937605),(26,125357748953229),(35,57181517660167),(43,1188963496839159812),(44,1787968635558502404),(45,972865490711093381),(46,1044941227429077125),(49,139653010686105),(52,118760746303633),(54,900803498022609028),(55,202679577162711057),(56,314460346467232060887276101638),(58,8861379633112344753566131535298844298635716476934),(64,22972247214591635689095172),(65,14942214005766452543494),(69,102816619479184),(73,95668115996806),(75,118210789040281),(85,127554490237073),(87,17614238560734473457059873699915997190),(89,127557375934609),(96,10256632928501460303895),(99,1022438076188999831),(100,9224371956933029175443),(113,8412688190593211605140),(123,1582191373794443236556237485244420),(128,38388006922701498422321205),(130,10256632915856673923090),(131,10256777031044749778962),(132,212949262803023434589264822288),(137,12961311758887716257744121076692197382),(142,534855084482612888824553070738),(143,117658147291287),(144,534854781217937638013594124424),(156,132042519677083008819631920249563324235782),(159,824255500577439880),(170,250087464424338234599222149126),(172,8080516166485946712196),(182,549474892626935839),(194,972864940955304072),(197,314466089307601593394048442374),(199,75566239552130970614644899),(200,100617260679327),(212,53332622778385),(227,549484237871685667),(232,11879063617),(245,1393944955634238029669111417706056277599240196),(258,1062975421308838021),(264,1324087980348203042),(265,1324114368627269666),(272,1035927981531652258),(285,8338730053320861573163),(286,571991241496305699),(294,631414406513737757206717587481),(297,128655344099495),(300,124806717800596),(302,562982392571469850),(318,105015240040582),(319,1076457628526428294),(321,131403183644834),(322,824256599149428880),(323,131407210209416),(331,97318390186118),(337,269902968788186869195566759980),(338,999917878962077875),(341,106114751643782),(348,14499438109751106387972),(382,8389492787),(393,1031445272960598149),(394,38387896044061079367925786),(420,32439284260889),(426,1582186424452580546205703156662278),(448,89070240825411),(453,887298196832829572),(454,109412279795844),(455,950348591616016516),(456,1022406185653944452),(459,14647012061240264540164),(461,1459208065542299652),(462,1459221259950268420),(464,1062976521022054601),(471,1026932878649892996),(474,179226167279687),(475,179227241021511),(476,3763523139640452431888),(478,14362935495),(479,15436677319),(480,15436792007),(490,8597218688323167076502),(492,990907380232519817),(494,837769594772398143),(495,8560226109437932765329),(504,12950091770787864870978),(505,139103590695093),(506,923326993851793540),(509,69825498456119),(510,824256599484997779),(511,986377388634980484),(512,1058434982672908420),(514,128657491853447),(516,118759538204825),(517,53332622811168),(519,7969682571958501777470),(528,130307497607292),(530,547234787033035534247176380561),(531,115462211051653),(536,972877037260972169),(537,8449581673790412365958),(538,1787965339506868230),(539,8389492813),(542,18445188629502782599727253331441336326),(544,1513254010118275088),(545,1513262256791060496),(547,3984965149814424313933),(554,1787978535861379090),(560,75566497784037700925833396),(562,1062975420973605028),(579,77078245349868794726113470),(603,1139539913710534820),(606,995415928669397190),(610,1017936126030790834),(639,12913153249393756520478),(640,12913288357932669026334),(641,12913288357382577635358),(648,1008928926708973726),(649,1144037465621479582),(650,1144036915530088606),(666,68726255165485),(674,1058448727910678691),(675,1053968771944571042),(677,69823435900427531747131526),(678,468430992672432175),(680,68725651185689),(681,9408852906269715611846),(694,76776124413251057923661879),(701,99516809420947),(716,8523427186984063516806),(728,549500184615862322),(731,36876296268389996135145517),(736,126456052408487),(742,123315045777652445849600045),(750,130306759041148),(751,106179065685387067177924971431675125899270),(758,574474002032999537931796832311),(765,1648378493627318318),(766,1648386740300103726),(774,2787918498643729272633841109200341893804998790),(819,170157302175528129783450955514526300479494),(841,37782658456577109414674438),(844,247607956756579826726766428164),(845,14352044320389790793794),(846,14499438098204019703812),(847,14647012050793696116740),(848,463922444504809545),(849,14794586003383372529668),(850,14794766178158820032578),(851,14610172612439680614406),(852,15089733908562725355524),(853,15089787958356128956422),(856,3252489),(857,3318025),(858,3350793),(859,68916889258322026267508936),(860,14351918195407746891782),(861,14462598659850004201478),(862,29017724957496356041375762),(863,14794640053176776130566),(864,1801489334743490578),(865,1053962173263855674),(866,163424407381511107640194809860),(867,574474000999981850562608422937),(868,14647102120587623063570),(870,3350807),(871,1024091),(872,972887482822967449),(873,13221625997),(875,3252519),(877,3350823),(878,3219755),(879,2150098839976533167854894152990724),(880,20771155021009460529056559064525438982),(882,53332622581777),(883,3350833),(885,89070240825351),(887,3252549),(889,3252551),(890,14832083052),(891,968378385771675795),(892,33551602663466231138893870),(893,14610298737421724516418),(894,16979574880),(895,15053020595190753755202),(898,2760999),(900,499958389288804420),(901,3187055),(902,14499618272979467206722),(903,89070240825423),(905,9335106463470296932410),(907,100617461989524),(909,69827377856604),(911,900808995714924616),(914,774708206148550700),(915,38085258972452033805811718),(917,1144003375592931454),(918,1026909785281298532),(919,1035916984536039526),(929,14610384314610737578050),(933,963859390498111574),(935,1135007170179113014),(937,810737003167514676),(938,54710461045044336214712418),(940,139103120875674),(952,7969961814379738636420),(959,729666712316706840),(962,11073413173),(974,864780198695960640),(977,123615100264523036400721926),(988,819744202422255670),(991,968378386040152217),(1001,1134996176338190460),(1004,628943666177915514722222268582),(1013,68725986730009),(1016,11878801440),(1024,8117297056945496178820),(1027,5172638438417536866012853470339097),(1035,8117409663978744889476),(1036,69823350923296),(1037,1130529415316856980),(1038,120959433859220),(1040,980486293957030778804621639746),(1042,1783494179163848770),(1044,102815008759955),(1046,842257802781163667),(1048,172883715272957970601425144716768766377988),(1050,7674638256168252833925),(1052,972861642219094151),(1060,1031445275444060308),(1062,130307496837164),(1064,106115422937111),(1066,144296506903534699018170883200149044117508),(1068,125908847091913),(1070,129208119943341),(1086,1031445275444134089),(1087,53332421566496),(1088,423386197889835030),(1089,436896996973273119),(1090,391858252256043033),(1091,127005875372168),(1092,900819442350571592),(1093,837765198806908986),(1094,68725987065936),(1095,23575861470594266571079686),(1096,8389492795),(1097,11878801470),(1098,15905824890),(1099,99517749035029),(1100,2150158270771006118228631549427716),(1101,6510092350),(1102,12818587713),(1103,3691421716),(1104,3959857188),(1105,1126024166354935955),(1106,53330676506679),(1107,4362584089),(1108,125906229543060),(1109,53330676531225),(1110,3959857172),(1111,127554490146961),(1112,15504023725),(1113,127556302192804),(1114,127554960015524),(1115,1135006070667485236),(1116,55528894382125),(1117,11073396786),(1118,68725987065888),(1119,193140409191569816914415919108),(1120,4362469401),(1121,1393944955634461170844327495498267018135904262),(1122,127555161325607),(1123,120960775823507),(1124,122060287959238),(1125,572010485164728352),(1126,100065961246871),(1127,130857387729062),(1128,137454121533587),(1129,129757741858980),(1130,76473081504316326975856772),(1131,963869837133758550),(1132,118761685827734),(1133,69823350890544),(1134,1044961022195687588),(1135,117660026429592),(1136,1148548761762881719),(1137,2150158270771006118235229424582662),(1138,572024229194063927),(1139,905323041172668552),(1140,128106527227976),(1141,837758600931737658),(1142,801725406134829203),(1143,69219378967632266308665476),(1144,56631627382820),(1145,1013428676904665224),(1146,1026920231916568620),(1147,905307647808528520),(1148,815249399424925843),(1149,8634121187518869880996),(1150,68010047216041584393093256),(1151,120960977666196),(1152,70126110063690805182267524),(1153,1148545463832297655),(1154,1044941228704391304),(1156,104465886896278),(1157,106115154436246),(1158,34088551882790),(1159,574469467638996418572978274436),(1160,824255499839234184),(1161,12282257558),(1162,1044961022799585444),(1163,8412580045369423429668),(1164,8389361723),(1165,8523427196330784784530),(1166,69827377799213),(1167,8523368657784919367830),(1168,1148520721598988442),(1169,128105184821300),(1170,1040457420286083208),(1171,1148518522240098454),(1172,127555496943752),(1173,139103590695076),(1174,1139538264443338925),(1175,139103724937412),(1176,1044961019913592968),(1177,15369347208),(1178,127555094233224),(1179,7010587004608242122886),(1180,1035946124077375590),(1181,968380035307593881),(1182,127555161317512),(1183,124809335472276),(1184,102816619552918),(1185,140200283398294),(1186,572024229395619902),(1187,35736275525641),(1188,32439150084116),(1189,14647012061240868675590),(1190,1062977070777532579),(1191,1062977070778040521),(1192,8389361715),(1193,7895936130809961939030),(1194,69822948237334),(1195,69825297104947),(1196,571991241496346666),(1197,468414498119122961),(1198,8560329678483788947592),(1199,10846928735012479344649),(1200,8523849836),(1201,968371786755547283),(1202,50176472338831350270468116),(1203,59380540940324),(1204,1044945627757355141),(1205,1031443076017758341),(1206,1062978720045277380),(1207,129208187396292),(1208,11879563398),(1209,864791194013007925),(1210,1013430327178879174),(1211,129208187412678),(1212,127558718603397),(1213,127008962584740),(1214,7084279391566741782592),(1215,1031445275444134093),(1216,13490241681),(1217,8781695141208057897161),(1218,2555776747748960717202868393869318),(1219,121506639339666),(1220,563009334029361188),(1221,12214222855),(1222,1040457419816485010),(1223,968374537145335961),(1224,8560320698774203957381),(1225,752158319288533062),(1226,12752183459),(1227,6494001601654664929431),(1228,10805059632),(1229,968378385771675801),(1230,129757876101284),(1231,468429891147571245),(1232,1139534964633067701),(1233,486445941273698372),(1234,139653614125158),(1235,119859586744475),(1236,118209782268051),(1237,6510092336),(1238,127006345191602),(1239,292766415063498790),(1240,986391134744920196),(1241,3557179417),(1242,3959857177),(1243,9999654962),(1244,990907379896197170),(1245,60480052568134),(1246,35738087776281),(1247,463926292795432998),(1248,391847256133091353),(1249,3691421732),(1250,1058473471150235812),(1251,29139205824520),(1252,972885283799597209),(1253,122060220711065),(1254,35738087776288),(1255,120960709107860),(1256,30240126844950),(1257,8389607521),(1258,8389402683),(1259,8265132246904217993364),(1260,4161200135),(1261,1126026914529951907),(1262,140203236540614),(1263,83018967040070),(1264,1044945626281066649),(1265,14351864145614343290884),(1266,69827377741886),(1267,53332421566534),(1268,1044945626281066641),(1269,1058471820607840434),(1270,127006143783075),(1271,65289927304967415438729271),(1272,68725651185684),(1273,140203236565190),(1274,8523849820),(1275,68725651185700),(1276,7674638256168789745804),(1277,463918595878494230),(1278,7969961814378463568008),(1279,1148522920622030982),(1280,869299743725060230),(1281,122605680648274),(1282,104465887019183),(1283,129757741613220),(1284,14832099453),(1285,999917878961709203),(1286,8560262142083443769353),(1287,123616244075262640916799494),(1288,65288156192370657375739954),(1289,127558718357677),(1290,905324140684271752),(1291,2576128491667288936085706539925510),(1292,1126024165750792355),(1293,1044961020786090148),(1294,864793391425880128),(1295,8191327264457341984921),(1296,76472454139309256669011985),(1297,14832083003),(1298,64986884071755370049175686),(1299,120960776290437),(1300,8449410519962276364451),(1301,1148555359906414687),(1302,1076417492459208742),(1303,95118897062021),(1304,60453153741537363517571137),(1305,8191345281055680061594),(1306,842273746370896019),(1307,842273747243393177),(1308,1148541614735974554),(1309,3286111874179291240596150509764612),(1311,138003475005588),(1312,1053962173263740972),(1313,2251510887994791519974630409420804),(1314,9297974263098257735804),(1315,1053962173263904832),(1316,1053962173263806516),(1317,2576128492272047016320048250077190),(1318,463926291855884326),(1319,3763460089245669244944),(1320,1022425424288587812),(1321,1044931881579372553),(1322,572010484828979259),(1323,70125815077915212482134149),(1324,1053962173263822902),(1325,572010484829003835),(1326,262470492148165809933201719312),(1327,119688341966159519812812806),(1328,1677885447),(1329,69823350923289),(1330,75318694191124),(1331,9224362949183414198299),(1332,69825498406943),(1333,69825297129531),(1334,139103926198368),(1335,8187830322),(1336,8523825231),(1337,69827175915551),(1338,1744450650320982405170890815881220),(1339,16979574848),(1340,35738087579673),(1341,6510207008),(1342,9224173766658688598148),(1343,2147688455),(1344,102266796236867),(1345,549473243359518746),(1346,34636696854548),(1347,855784545655709849),(1348,53330676416537),(1349,7010587004604282232914),(1350,11419197076557505870962197447618498712027061600260),(1351,1139541009933041716),(1352,122604070322238),(1353,1135035763589218428),(1354,35737819144217),(1355,119686534126683053747281926),(1356,1148542164492017842),(1357,99517815881782),(1358,1148524020133937302),(1359,125352782102624),(1360,170156138857637947955733449976270035296262),(1361,65965413987461547400656257359443705860),(1362,628911625031406149845175746576),(1363,572024230267805751),(1364,1071983718397567139),(1365,999917328870326343),(1366,3837386685926659637270),(1367,486447590608248900),(1368,38388006958738543791849521),(1369,20771013044145257318815120054573842438),(1370,1126024166354886803),(1371,69217681669002059599462444),(1372,572024230268117079),(1373,572024229194113079),(1374,124809066872980),(1375,140202833797318),(1376,8560320693276645818516),(1377,8032096675049588280127517135863814),(1378,887309743919513732),(1379,8707908163813036818580),(1380,119687235224564391571881990),(1381,262469585527588075253608267780),(1382,100617462005910),(1383,51133398310982),(1384,69823350890528),(1385,8412706208290927378632),(1386,118779397026608461018873860),(1387,127008962543789),(1388,53330676531231),(1389,53330676473887),(1390,1135009372893569078),(1391,8449581662795296047238),(1392,945866435820986516),(1393,35738289020945),(1394,8707908163813372436644),(1395,53327991848980),(1396,137454121836722),(1397,7121267468501616107654),(1398,4058752127208774099017),(1399,4685909891718998056985),(1400,779214005940240520),(1401,1062977069368344687),(1402,1126029114962755762),(1403,4058752127208035762198),(1404,571991241227903023),(1405,4058752127208773902383),(1406,2576170576490284032236265043787782),(1407,120960776331460),(1408,982954919263072627079889969158),(1409,65289927305006456155340949),(1410,887268507200036962),(1411,1967628966458137380985054450286598),(1412,118761685827679),(1413,69825498456095),(1414,8523418200130002002054),(1415,68725987065881),(1416,127556570628229),(1417,8560190061397178253461),(1418,115458653790277),(1419,824256598410534944),(1420,21103644591356310488466182758950109190),(1421,11074183221),(1422,65289410742128095838478472),(1423,69825498669088),(1424,486445941139087396),(1425,12961311729172318836749695477174288388),(1426,14647012061240264695814),(1427,7969939264491938553906),(1428,563009334029361220),(1429,2150175607069896720337866078683142),(1430,1148544912666878115),(1431,76471236496596947016622104),(1432,119688268377364150849486914),(1433,55529028624429),(1434,8389402715),(1435,579421832812666273870426570904),(1436,1139541562978074800),(1437,391843406298685448),(1438,391851654649405465),(1439,7969939305727585042580),(1440,463922444504735766),(1441,571992890495377446),(1442,1031443075414147225),(1443,138546988474418),(1444,29140413898787),(1445,8389484589),(1446,1135024762365157462),(1447,53332622319625),(1448,129208187412646),(1449,129208120172745),(1450,7969817686545936883848),(1451,10883930309550351187974),(1452,119989614136321549866778630),(1453,468429891147571236),(1454,434195),(1455,6715425560588701933620),(1456,1044945626281050265),(1457,8389484645),(1458,38387453524891685003911241),(1459,7099155350883293563325179190558745),(1460,1040457419145388178),(1461,8523849825),(1462,109413689352324),(1463,824256599485087880),(1464,972865490711134341),(1465,127005875265686),(1466,328791912003870725),(1467,905319193620234374),(1468,572024229395415071),(1469,8117540285412583686278),(1470,2150158270771006041674036698923024),(1471,864791745782644800),(1472,1144013822228578430),(1473,1044961019443609733),(1474,125907571703941),(1475,572024229798092847),(1476,982944340424173133789904551940),(1477,127005875388566),(1478,120959433629843),(1479,124809335308436),(1480,1044931882184147077),(1481,127554959843461),(1482,127555161342085),(1483,99517748903973),(1484,140200014921903),(1485,68725986951200),(1486,12282380423),(1487,8412688190593211465860),(1488,950359038251647110),(1489,116010624647302),(1490,572010484829044798),(1491,2150185509078721673959301611405318),(1492,119688268377361402070417474),(1493,32945885226412326380421124),(1494,436899746289295377),(1495,999917328065290387),(1496,130857454854307),(1497,12550856879),(1498,8560190061397178253444),(1499,104466155495590),(1500,106115422937254),(1501,127008962560183),(1502,3984960646213118894125),(1503,1144042962843959422),(1504,3837377684774920298501),(1505,8264983616569360810080),(1506,436896996301938708),(1507,1031443076018151572),(1508,563017030812082268),(1509,99517748904069),(1510,99517748945029),(1511,980477830443131674390876635142),(1512,1148545463832297638),(1513,140204578537530),(1514,1062977070777917636),(1515,864790645331607616),(1516,68726255525965),(1517,129208187396260),(1518,972877037260972178),(1519,69827176415279),(1520,170159296342070071981092706858645609037828),(1521,55528894341140),(1522,122608365330557),(1523,1139537161709469754),(1524,69822948237350),(1525,3557064729),(1526,391847256133115929),(1527,572025878663061566),(1528,9777071615334374490116),(1529,54429986775078),(1530,106179065888221067641339624942728562917380),(1531,8560329682330737361029),(1532,35738087776304),(1533,90716957892709),(1534,12819243073),(1535,815235099330445336),(1536,125907034874022),(1537,15905841277),(1538,81915763957782),(1539,999917878961954963),(1540,247725469846380563),(1541,12752183431),(1542,118761685926023),(1543,534855084482293100259620347957),(1544,1148542163887808695),(1545,1053962173263970376),(1546,990910678767444101),(1547,1040457422366892196),(1548,1044961021390069924),(1549,1126025815018324131),(1550,1053968771273293926),(1551,8634058123378244501636),(1552,128658230165701),(1553,864780199165861952),(1554,9408970009756772901028),(1555,855784545118765200),(1556,127008962437299),(1557,1148520721598955670),(1558,1126026915805282487),(1559,1148547112965390514),(1560,1044962119425351856),(1561,140203236311223),(1562,7969853718641088053381),(1563,7969682573058013405246),(1564,1416248422593385538386665881712020217504333830),(1565,9224403481030305554610),(1566,1139513522276188212),(1567,1148518522240049296),(1568,1044962120432017571),(1569,1148555909394112709),(1570,1040432129840840838),(1571,65289927142855976902885510),(1572,9335106465120503660568),(1573,12818325536),(1574,7969961797884983795848),(1575,869290396399902854),(1576,1062977070777671843),(1577,1148548761561784510),(1578,70126220802705889611022470),(1579,8523265057399088816262),(1580,127006345191574),(1581,571991241227755547),(1582,589330793883374830065117896774),(1583,118210990366873),(1584,35737148006417),(1585,79792941346134117385961476),(1586,9224187286254737596550),(1587,99516876472364),(1588,6308945927),(1589,1338772741642229448518014897012740),(1590,6862918458832794853396),(1591,486444291670482980),(1592,69825498456123),(1593,14610172622886114959366),(1594,9999671349),(1595,99514124288044),(1596,125356808290357),(1597,117656267792451),(1598,69218973071709751813021830),(1599,5645379307872216162366),(1600,3837386685926861209608),(1601,119988322805685195720671236),(1602,1035930730780131430),(1603,47833453600787),(1604,68010047202547280064487572),(1605,1031424381300129846),(1606,1765480330611736622),(1607,572010484829143062),(1608,7969961814379671527572),(1609,1031443075883933894),(1610,436899744678412305),(1611,88860733674071217379139630),(1612,60480119693379),(1613,3837283095438648811537),(1614,423386199232077855),(1615,139103590187171),(1616,139100770697260),(1617,6752080344761529720905),(1618,6752080344761731047497),(1619,972861642219094149),(1620,1135006622973837436),(1621,1139528365616316474),(1622,69823841719803698333499526),(1623,972865490711117969),(1624,8486515702584170848392),(1625,1044935730676400291),(1626,905324141422559366),(1627,59380608049219),(1628,1324114368627302439),(1629,571991241227771935),(1630,1067479570826682530),(1631,684579032687542296),(1632,8560068464207239299206),(1633,968374536876777616),(1634,3556933651),(1635,792724804889419921),(1636,75566497784037700388667526),(1637,9334872255943540219967),(1638,126459139874987),(1639,1040435979809603734),(1640,9297983254902872915992),(1641,4612154448320548937796),(1642,3006759),(1643,1031423832416788613),(1644,815240603197677592),(1645,8412688190590057349257),(1646,1130529415317094587),(1647,887299847174111366),(1648,1031445275443667077),(1649,905313145903448198),(1650,564561111473924030507882152068),(1651,8412688185092163657860),(1652,490951190235635782),(1653,1130532164699988155),(1654,1017933926403367090),(1655,1008905833206161504),(1656,8634121187518869881037),(1657,91813382119446),(1658,237708971168674583382570696710),(1659,99517749035141),(1660,1010196855010560369844457848877),(1661,128658229993563),(1662,619040145789818471881916170404),(1663,631424986016823653483358371992),(1664,11073396756),(1665,896319142197739652),(1666,3837283095438648614929),(1667,8449581673791553421446),(1668,110513066713241),(1669,102266661806138),(1670,89070643503128),(1671,3800484182881995169835),(1672,29140078198789),(1673,1582149281112950643513230092304390),(1674,16912474191),(1675,68726255485005),(1676,68725651382317),(1677,1040435980078080150),(1679,140204577882170),(1680,1126028564334477490),(1681,9297978736455878959163),(1682,75566497838094092204392610),(1683,3984965149814423920645),(1684,8264979114614571147327),(1685,1135007169977425940),(1686,1040435979809603607),(1687,1148520721599053990),(1690,4612149944719243649069),(1691,30240126902307),(1692,119688268305301607734149186),(1693,1044961019443855523),(1694,122605680648262),(1695,3691421721),(1696,15369576621),(1697,71335183677958597983371412),(1698,118210252169363),(1699,1148548761762906291),(1700,1044962120432074935),(1701,12818325529),(1702,2535541384400568912233950777384966),(1703,35738289037357),(1704,35737819275309),(1705,171523084062913868362424267772336674045958),(1707,391848905669009433),(1709,5839020054),(1714,554661821477447229448628133913),(1715,563003283963379743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93433686891ac9 0x1e543448806849b 0x347c3414489849a 0x146c19a833709d6) (w 0xb1c54c450f86e6 0x26744bc84210fa6 0x18145d881ff0a76 0xe4c557457d8b3a)) (q (w 0x11041e1859313ae 0x13ac057851d0b96 0x1a0c26984d918ca 0x1c043fd8d1f0586) (w 0xdcc35c8335066e 0xa3c28784cf152a 0x215c091837918c2 0x6c43b5876d105e))) (q (q (w 0x15f4439850f90da 0x1a242ce86051762 0x180469245c38f5a 0x1826439850f0cf6) (w 0x17d44668aab0ae1 0x63c0eb8683062e 0x115c09186090c62 0x21dc439858d0a62)) (q (w 0xcdc68f87fb066a 0x1f8c43681b106e6 0xdcc19b87fb0586 0x21b40d885c30f5a) (w 0x33f4690418f8fc6 0x18c429f860d18a6 0xbca0ebcbdb08ae 0x36c15c869f041a)))) (q (q (q (w 0x219407f8bc501aa 0x21b416181d701ab 0x1a9c3fd8d1f0b46 0xcd419b86890d76) (w 0xde41b98291051e 0x1db44178857152a 0x75e0ff87ad0ed6 0xb04173899518c9)) (q (w 0xdcc0eb83350fc6 0x2f6c612876d10ee 0x21b40d885a303fe 0x15f460b41d78d12) (w 0x75e0ff81d713e6 0x87405589ff1359 0x2ec428787e30582 0x143e3b6859d0c0a))) (q (q (w 0xc0417380f51809 0x1a9a2bec7e30582 0x2a540c786bb01aa 0x1dac417885705d2) (w 0x1eb41bc828f0522 0xcd42be886d0362 0x6c4287887706e6 0x21cc3d6868910da)) (q (w 0x16442ba40d583ae 0x313c031418f8766 0x168c11c41d78376 0x5322bec1ff0a1f) (w 0x223a2e1c0ef094a 0x5b41b8826b04b6 0x182631d865d061a 0x198a305c64d15e9))))) (q (q (q (q (w 0x1e5c3fb860d8ba2 0x2f2a33dc65f0c76 0x2d2c3d4467d8582 0x7d41c747a196c6) (w 0x30bc6218630900f 0x14a4341490788ea 0x201e10388068a53 0x275e3d488f10f55)) (q (w 0x52241cc04b1071 0x18bc36841218242 0x17444c44a3d88e2 0x35624480d49557) (w 0x2d9a37bc2c10ded 0x1afc4c283850e2a 0x18dc0bf80a311c6 0x147c53d840d0c32))) (q (q (w 0x1b3c331865f161e 0x2a241378a7f13aa 0x2a260d884db13ea 0x238c1ab80ff1ab5) (w 0x197c20686370c76 0x140c35f86e90cc6 0x29fc35f87150a3e 0x6c428d817f14f6)) (q (w 0x1ba62ce890286af 0x2bf2481c21515e1 0x2bd6339867904de 0x120423f8103149d) (w 0x2d9e0748bd6949f 0x17ce1fb84030be5 0x19d25e5c49915fd 0x9ce1a6830d04e6)))) (q (q (q (w 0xd365b38b1b0f69 0x2c6e17f898113fd 0x15925ebc2c11151 0x7d464f4b8f971e) (w 0x30963478788982f 0x2f5c3bb83371136 0xc843bc83270ef6 0x198c26b86fa985f)) (q (w 0x13846244c439696 0x30bc60b8cd89893 0x226c0d48a5e985f 0x1dfc27580b70d3e) (w 0xeb43bc8159099a 0x1dec0c58c3b1892 0x1ccc3c1877d0e62 0x159c0f181dd0d22))) (q (q (w 0x18b429f853d0eea 0x30bc2d186250c56 0x1e3c0ed892b0bc6 0xc440a8869e9257) (w 0xdd414782570d4e 0xcf43208a6915c6 0x77c0d583210ef2 0x1cc4617878b03ce)) (q (w 0x95e3c787830efa 0x1dd40f2892b0f15 0x5e433b425784ae 0x8ea0bcc34f061e) (w 0xadc177830d0416 0x105467482a28477 0x297a1a7c65d0cbe 0x1dcc12b8291086a)))))) (q (q (q (q (q (w 0x226c1bc878f0646 0x1de43c081ab16d6 0x1df439887830316 0x26b43bb42578f12) (w 0x24ae44d83350686 0x30be4fa84db0f11 0x226a495c2c11255 0x1e244958c499996)) (q (w 0x30bc3c782570eea 0x30bc597878e84af 0x346c3bb492b8f12 0x2e9407a83350686) (w 0x13cc0c58779090a 0x1cc41d883bb0f0e 0x95c3c487830efa 0x1202597c92b0eea))) (q (q (w 0x19e430c83351a5a 0x18b42fa84f31572 0x1f642c285870f0e 0x1e24336859f043a) (w 0x1c212bcb2f04ae 0xd0c3c1877d0e62 0x24ac3ba82570eee 0x19d4558837084af)) (q (w 0x18c23ecc63513ca 0xcf43ec492b8ca6 0x2cbe31b8bc89563 0x33aa5d2c0310241) (w 0x3745e24bc98ca6 0x1540d7812e985f 0x327e31d862298a7 0x27ba553c641154d)))) (q (q (q (w 0x277c18149ef8696 0x2c8a4efc62f089e 0xe3c2374ce9804a 0x6400780170716) (w 0x26d43cb4ceb880a 0xe8c680856499fb 0x25e40f8838c9a03 0x346e21985a5168a)) (q (w 0x307e1d2839f183d 0x347616380e9167d 0x290a496c5a31259 0x256433a80b90386) (w 0x941a5895517d2 0x2ec36f4a4384e6 0xc3c33a85b5038a 0x716139802512b2))) (q (q (w 0xbcc177817b020d 0x2b2c5d38cd2820f 0x2e9236fc45308a2 0x2e965cf84730016) (w 0x334e3118bc10dbd 0xeb410382590ac9 0x117c087849284b3 0x167461889ac9a3f)) (q (w 0x176100805c9a4b 0x34b615886410c45 0x123c4ba850d00c5 0x1b3c461445d88ba) (w 0x198c2e8865f0c6e 0x25d625886229187 0x167e035859f0469 0x1c2698c0d71989))))) (q (q (q (q (w 0x251c09840718686 0x2c965ac8b24928f 0x344a59bc4df166d 0xde426e84d51542) (w 0x229c1a3834513ea 0x20ac3b380dd0346 0x177c0984d3390a6 0xd1c1a282b305be)) (q (w 0x37445382db06f2 0x33e432e45df8346 0x194c60e4cf98cbe 0x18cc44a4c1d8caa) (w 0x355445d85609aab 0x355615885a30c4a 0x30742d1862519e1 0x35543fc86550ca6))) (q (q (w 0x355618f87aa983b 0x32e26acc11305b5 0x5b4136809f16ae 0x2fe41b982ef061a) (w 0xc3631d8337056e 0x25325abc8530ece 0x3384463872f03e6 0x2b6c08941f38bce)) (q (w 0x331c61f494d866e 0x248265cc2cb042a 0x250c60880cd199a 0x7f4397845b065e) (w 0x3360ff81f703de 0x1e34490ca891135 0x21dc06682e701de 0x21e440782c10d0a)))) (q (q (q (w 0xc8463887f89513 0x21da663c80f1512 0x18c3c68cc71242 0x203c28b8a890cda) (w 0xd1c5508d549513 0x1b3c4b0841504de 0x68c4fa837906e6 0x20ac3b38ab10ff2)) (q (w 0x331e407887910a6 0x331c43b8a6317cd 0x10225f3c80f10f2 0x21ac5f3878d094a) (w 0xcd44b24be79512 0x1e3409580f5060a 0x2a24343886a92cb 0x68c4b2468797ce))) (q (q (w 0x3a4397878d042a 0xb9c06980f101de 0x203c1608687019a 0x174459440cd97ce) (w 0x259619388768d0f 0x21c2544c3190ff1 0x18ec32e85d103fe 0x2ca606683250f56)) (q (w 0x2f9e1608cf70e5d 0xb045f380e905cd 0x21c42d18c5097cf 0x1eac32e85d10b8e) (w 0x2ca45f380cd064a 0x25940664b298c76 0x3360668a891652 0x274c4b2c69510d5))))))) (q (q (q (q (q (q (w 0x1fe419388770c76 0x171c38d4a898632 0x11242518c928e37 0x239632088e49653) (w 0x1fe247cc2c711f1 0x203c06687e1114a 0x1a3c43b4be79512 0x203c06687e116ae)) (q (w 0x1fe45f3886b1512 0x21c2663c31f17cf 0xb9c0ff84db0c1a 0x1eac6a6878d01de) (w 0x214c4158767198e 0x3343f08be70586 0xf02663ca89101e 0x10c45ee88f3189a))) (q (q (w 0x10c625280ef0da2 0xd0c43c831f0499 0x10c43c681a306e6 0x3345f382c30fc2) (w 0x2a244078cc710d6 0x1d2066cbe7190a 0x226c26d8b5d0d9e 0x21dc5ab89ab0356)) (q (w 0x2b6c429882b0ece 0xb62126c0cd0f8e 0xc8c3d58b5d0272 0x226c19f83370ff2) (w 0xabc429882b0ece 0x93406687c715b6 0x26c0108bf4849b 0x4c41b9837902f6)))) (q (q (q (w 0xacc16f81b10256 0xd943df443185b6 0x23ce34288768f7f 0x2544318b07117a) (w 0xc243b38c3f1272 0x6ac12687e10592 0x9364d5889b04de 0x9343fc89d511e5)) (q (w 0x23ce06e8430849b 0x1d9c43c824d0f1a 0x3343e388531056 0x18c2ef878c849b) (w 0x20ac3b3824d0cda 0x1f1c1b6851710a6 0x2dac43c424d819a 0x203c348868b10ee))) (q (q (w 0x37c688424d849a 0x115c24e84709513 0x2f9e10a8d3a960f 0xb725c1c0611705) (w 0x129c2194bf581a6 0x27f625089fc989b 0x2652642cb590df5 0x184033872f13fe)) (q (w 0x129c5a247698ed2 0x313c09d890a968b 0x24460f889108277 0xe74013802905b9) (w 0x1da41668c3e873b 0x2641e7476980ce 0x11a4236814c8133 0x71632081c4998f))))) (q (q (q (q (w 0x313a521c6411485 0x1ac08a89fd1216 0x2596126896493fb 0x33de126868f10d5) (w 0x7a444c84d513e1 0x34c416d82df0566 0x344606e85c90b9e 0x1e34699868910f1)) (q (w 0x33dc43b8965101e 0x3343e3824d10d6 0x3341b6832c8f1b 0x1f6443c496584aa) (w 0x1a2467b88771056 0x34ce19a824d10d6 0x129467088c70e5d 0x1cbe3c6824d10d6))) (q (q (w 0x21ac4f880d31911 0x33dc43b878d049a 0x3212644c0cd0f8e 0x1cbc438869316c6) (w 0x322436784cf09ba 0xb2451b8b5d094a 0x21ac429882b0ece 0x1f1c43b878d049a)) (q (w 0xdb467b80cd0666 0x78426e88988e5f 0x270c07080d91186 0x230e5b186cf113e) (w 0x1f1c429882b0ece 0x322667b8877019a 0x158426f862d1875 0x307450d81f308ca)))) (q (q (q (w 0x21c40fd85a30bce 0x93443584a51912 0x1f1c67b88770f1a 0xccc39787e1019a) (w 0x34cc1b68cf7019a 0x32c2232c96503e7 0x1ac5ab87e118be 0x33dc43b81f30ff2)) (q (w 0x1e34126886b094a 0x7842a78cd28e5f 0x24e42e488631142 0x2d5c2c987e10cba) (w 0xac43c688530ece 0x1fe431d80cd0f8e 0x210467b887703e6 0x24cc3d540cd8e5e))) (q (q (w 0x336066887108ca 0x3343b48ab110f1 0x1e344158b570fc2 0x7cc3fc8cf710ee) (w 0x33434a880e819b 0x10c2066c24d10d6 0xc8439d41f381a6 0x1196605873e849b)) (q (w 0x12402584a5186d 0x1d9e4538d0c8e5f 0x1d9a397c0130e5e 0x243ce872f00c6) (w 0xcd41ac80130022 0x23c4458c2b08ca 0x12c026808d010a 0x2ff418243598e7e)))))) (q (q (q (q (q (w 0x12445081db045e 0x12c566873b06b2 0x2e72232c04d0e7e 0x1cbe39f80091536) (w 0x50c4a281bd0ec1 0x12402582db01a6 0x24232879c8ec3 0x1d72232c0130022)) (q (w 0x26cc39980970ec2 0xc1419a873b009e 0xac439f804b009a 0x1904232872f0e76) (w 0xd7c605435986b2 0x4423283590e56 0xd6639f80130012 0x20e21afc0ef1071))) (q (q (w 0x1cec15782db01a6 0xd62232c35f06b2 0x12c46c472f978a 0x1a2c395473f809e) (w 0xcdc4aa87470ec3 0x4c004801111d6 0x136c3b6476786b2 0x4c00480110036)) (q (w 0x93606e824c8ed3 0x1cbc07f87670ed2 0x34341ac873f0eba 0x24008801b08ca) (w 0xc843b6472f8026 0x1cec44584db0ecf 0x2144e08bed056e 0x1d741ac808f011a)))) (q (q (q (w 0x4c00480110036 0x1194686873f0e5e 0x261c47f472f8026 0x27543b6415b82b6) (w 0x4418c832711d6 0x6c39fc0130012 0x1da600980090022 0x1d1c3b48c2f0e75)) (q (w 0xd6400480110036 0x1e3600984651a1a 0x222c1ab824d0ed9 0x2340428337067e) (w 0x1aea126c359011e 0xbd456a837704da 0x7c276809d049a 0x4ac097851b0a3e))) (q (q (w 0x1e340d888831196 0x1d343ab803f01fe 0x343400480110036 0x1cbc1ac801308ca) (w 0x6c439f8746803f 0x13ac0d2851a813b 0x12c00f875d092a 0x24008801b009e)) (q (w 0x1cbc00984651a1a 0x13e4ea88ea803f 0x9364b380290aa9 0x6a1bbc3270ed9) (w 0x44009809d813a 0x2d2451d44658012 0x6bc09680df01ae 0x9d4232873b033a))))) (q (q (q (q (w 0x34341ac82f105e6 0x4c00480110036 0x6bc093889e835f 0x34341ac84650e76) (w 0x49444f41278026 0xd640098d0d024e 0x24008809c824b 0x49439d80131a1a)) (q (w 0x496153822e813b 0x222c19089210ed9 0x2340428373066e 0x343400d8359011e) (w 0x44004879d013a 0x1cea04ec7690026 0x4c686809d1366 0x186c4e98766813b))) (q (q (w 0xadc44582af0e76 0x4400d8359013a 0x23c04680130012 0x6fc0a1409d810a) (w 0x23404280490096 0x49e3b4809d01de 0x4e20d7cb5d00e9 0xcfc191873716ba)) (q (w 0xb644a6888b0226 0x1d5c1ac82af05b6 0x214047803f0e9a 0x136c0d74139811a) (w 0x44c0d589ab10fe 0xb6c16c894d1106 0x1d343ab8359055e 0x220c09c876d007e)))) (q (q (q (w 0x24008801b0f3a 0x27424e875d0026 0xd64093873b003e 0x1340248124803f) (w 0xabc16c81db003e 0x7e1ac81270e76 0x7c22b84991819 0x4960de85c2813b)) (q (w 0x1cdc2e88c010ec9 0x120430c83250cba 0x49468680ff009a 0xd640098049003e) (w 0xfc2026c09d0eba 0x1b3c32f850109ba 0x255431d83491696 0xc6419288eb0e6e))) (q (q (w 0x1d5c00980090022 0x4ba093c3590e9a 0x49c026413982c2 0x49468680ff0a2e) (w 0x4c024801f0e8e 0xddc04e875d06b2 0xd0c6a9404d8e8e 0x68c6a88c6106e6)) (q (w 0x1db418f8a950e6e 0x3fc6ab888b0642 0x7c28b874d007e 0x1d74042808f011a) (w 0x1361ac804d013a 0x216046801102b5 0x13439984a506bd 0x27343ce404d803e)))))))) (q (q (q (q (q (q (q (w 0x34c0a28197037a 0x26d439982db094a 0x4c004804b0022 0x1cec157801f0092) (w 0x4c4758359009a 0xdca046c0090022 0x129447e408f82de 0x12402580dd0e66)) (q (w 0xd6415782db01a6 0x1d1c00f804d0e76 0xa0c191876c813b 0x1d9418b85291186) (w 0x11dc2388c210c5e 0x28e4328840509c6 0x65c1b98335010a 0x1294024804b028a))) (q (q (w 0x1c439580dd0e66 0x34c3ab803f0e9a 0x24008801305b6 0x13439d82af013a) (w 0x21600f808d06b2 0x1d3403886010e55 0x440098757007e 0xd6404e804d0e76)) (q (w 0xcd42948009010a 0x12940a2819706e6 0x37439587330ca2 0x4416d807101a6) (w 0xfc00980090096 0x7c024874d0eae 0xd64026873b055e 0x332004c09d011a)))) (q (q (q (w 0x221c06640118b2a 0x7e2b483be8027 0x33201fc5690781 0x150406640498a76) (w 0x1362b485468097 0x332038c6050199 0x161406640858b02 0x2762c180cc811b)) (q (w 0x332092c5870199 0x15a411041278b12 0x56e2b485c0828b 0x3320d7c59b0199) (w 0x167406642218b2e 0x87610e80cc8693 0x3321acc5430199 0x181c066435f8bfe))) (q (q (w 0xeee1dd80cc86ef 0x33210fc21f0199 0x15fc0664217842e 0x86e10d80cc877f) (w 0x3321e0c91f0199 0x276c06643f192f6 0x119655480cc880b 0x3321d0c3a10199)) (q (w 0x24bc066449593e6 0x14064ce80cc89db 0x332294cb510199 0x152c066453b96a6) (w 0x150e4c180cc8a83 0x3322a3cb690199 0x2174066454b93da 0x160648d80cc8aff))))) (q (q (q (q (w 0x3322c1cb2d0199 0x16640664585931a 0x162662a80cc8b0f 0x3322cacbf70199) (w 0x2b5c06645979882 0x166e61680cc8b33 0x3322cecc590199 0x22c406645c1988a)) (q (w 0x17fe61880cc8b87 0x332300cc290199 0x315c0664605919e 0x1cbe5b980cc8c0f) (w 0x332399c9250199 0x2eec066473792ba 0x1cfe4d680cc8e77 0x3323a3cb8b0199))) (q (q (w 0x15a465e474d995a 0x1d765d880cc8eaf 0x3323b2cccf0199 0x25dc06646c78d8e) (w 0x1da658680cc8ecf 0x3322f6c5ed0199 0x30cc066476d91aa 0x1eae6a480cc8f1b)) (q (w 0x3321eac56907a9 0x15a44eb47c797a2 0x1ba637480cc8fc3 0x3323fccd250199) (w 0x182c066459f8b3e 0x95e12b80cc8c17 0x3332066c9dd0199 0x27d43e945698ad2)))) (q (q (q (w 0x10045bd84cf14da 0x12642a9872b0a2e 0x154e004838d071e 0x23208ec11d0925) (w 0xf7a407c349043a 0x1ee21efc5a70896 0x177c3958c11113e 0xe4438786eb0702)) (q (w 0x1d4c3ce80dd071e 0x1d4c06e8c6d0012 0x48c07988009057 0x26f454d48398012) (w 0x20e4193879d1992 0x19141fa83ff0802 0x33aa41cc00911d6 0x210628b84a514da))) (q (q (w 0x3ca429c2e301e5 0x1cac1fa8bd318ca 0x1caa42ec00910a6 0x2a6c53e864514c6) (w 0x20ac4d088eb1aae 0x241b6838f0722 0x26c550888e90c7 0x4c41b9826f01fa)) (q (w 0x68c46086cf0256 0x133c20a880101a6 0x1bac1c089f512c2 0x6a435c0090e1e) (w 0x21ac3a585531242 0x7cc00d45538fa6 0x27d42678bcb1002 0x21ac3a585530ea6)))))) (q (q (q (q (q (w 0x1c3c37583810716 0x1c4a0f9c0090fa6 0xfd41ff840114c6 0xdb40f9882b0012) (w 0x2004184885c83e7 0x2439581231072 0x12e443185028aa7 0x28c35f871502ca)) (q (w 0x1bac1bc826f0a3e 0x133c28d837302fe 0x7cc2a98a6d0362 0x596004870f0802) (w 0x191453e88a51535 0x1004536836d1056 0x100440087130012 0xdb441583f507fe))) (q (q (w 0x34c0b244b98012 0x12220b2c72b0972 0xe3c60887d3063e 0x10041fa83ff0d86) (w 0x2a3225cc0090722 0x171c2b2872d0ba2 0x37c0ed86370c72 0x270c698865f0cc6)) (q (w 0x1ee425c875313e2 0xe2c4008c11099e 0xe4438786eb0702 0x5943e9872b071e) (w 0x10041fa83ff0d86 0x7cc4008a230012 0xc043dc40df8012 0x3d4429885d066e)))) (q (q (q (w 0x68c1b9812b066a 0x7cc09180df01a6 0x1f4c0f9816481bf 0x210403140df81be) (w 0xfd41ff84010cda 0x2406f877f06da 0x7ce06e8ae682cb 0x146a1c0c49b091d)) (q (w 0x29d21fac4f714e6 0xce46a744b98086 0x77416d8a7919d2 0x17322a9c2b105b2) (w 0x197448c825d096a 0x31842a946c38c76 0x1bae1d98c628aa7 0xaaa387c4db0cc5))) (q (q (w 0x2404942ab8012 0x1c4e00488ee8127 0xa5a13fc00904fd 0x2449b42978012) (w 0x20ae00489fe8e2b 0x280213ec00904f9 0x241c748398012 0x10060048400871f)) (q (w 0xffa420c009121d 0x241c843ff8012 0xe2e004838a8723 0x26c240bc009102d) (w 0x240ac48538012 0x21760048ade82b3 0x2b12431c00912e1 0x242a0486b8012))))) (q (q (q (q (w 0x21c60048a248a83 0x2baa43bc0091741 0x2463248798012 0x161e0048586910f) (w 0x17022c4c0090b11 0x2462345c18012 0x22c60048c4e9117 0x2002303c0090c0d)) (q (w 0x2463e48018012 0x23560048ba2919f 0x32d23a6c0090e99 0x245bd48eb8012) (w 0x23f60048b7691df 0x10ca487c00919c5 0x243b444338012 0x246e0048d068ed3))) (q (q (w 0x346a48fc0091981 0x2466f49258012 0x24de0048b1a925f 0x201a49cc009183d) (w 0x240eb48078012 0x25360048c4c83af 0x27f209dc0090275 0x3bc58340098012)) (q (w 0x259607f895492bb 0x24a047c08f0225 0x8742cf41138222 0x25c61678bc28b3f) (w 0x25de3fc80671071 0xac43ee87bf0fe9 0x212c2ef47bf855e 0x1bf43c4875f1046)))) (q (q (q (w 0x260e4e187dc92f7 0x25ec4c3c68500c5 0x25a4bdc86d06da 0x3da4c6cc5f003e) (w 0x686098812d0342 0x27e24cec8b10295 0x24f445880a5015a 0x265443c835b1072)) (q (w 0x1a4440540a5842a 0xd6e2538924815b 0x19c492c8390e29 0x26b6033814a9343) (w 0x8742cd845b0b09 0x25ec056886c8b0b 0x2b419387c2815b 0x298c437459b90da))) (q (q (w 0xc843fa86850f12 0x1f0c436859b1016 0x126c1e040ad815a 0x26c61a4812492f7) (w 0x2b4436859b130d 0x166e07782e6815b 0x335a436c49d1921 0x178c28049878582)) (q (w 0x276e315856493af 0x6a4eec3bb1a3d 0xb9a4f6c2c5058e 0x237423a49f388d6) (w 0x1f1a46ec3a31582 0x21a24fec0110092 0x168c11849ff9172 0x2ccc434820b054e))))))) (q (q (q (q (q (q (w 0x5bc6ac4a01921a 0x76c500880b06e6 0x208c3af82f11386 0x280615787a71096) (w 0x27fa511c53f0721 0x30824ffc7a7055e 0x25c41de8a259532 0xfc43fa8bdb0ac6)) (q (w 0x77435486c312f2 0x270c05c81db03c6 0x27f410582db05e6 0x212c411875f092a) (w 0x1242d182af015a 0x76c2e385008173 0x21bc31a89c30cba 0x27fc3d380ad0172))) (q (q (w 0x115c07384728173 0x7c4100803f1082 0xe8c0358433168a 0x10ce4db8b0685e7) (w 0x106e20e841b07c9 0x34c23984bd1841 0x10cc0ed8bdb05b6 0x1274179801f1386)) (q (w 0x10ce2d182af08ae 0x15c44b8c2790bf9 0xfa426e852f13ea 0x318c1c9839d0ac6) (w 0x278c39186af0dda 0xb6c6438c830d3a 0x270c0ed81e303ba 0x2d1441e85910766)))) (q (q (q (w 0x48c219885f007e 0xabc05688230ebe 0x1e221f4c5a30a92 0x27fc05c83e91a7e) (w 0xb7a05cc7a71402 0x374412837904c2 0x208c4a5884b0346 0x24ba1f4c0ad0ebe)) (q (w 0x2f6c2af845b03e2 0x168c2ec853d13d6 0x1a2c1f4880a8867 0x1d0a1f4c7890f4e) (w 0x21bc4b08b4b0baa 0x208c3af894b07d2 0x1e2405687a71096 0x260441c87f887d3))) (q (q (w 0x34ba376c21d054e 0x1fd42ba820b0592 0x2b432e88910c2e 0x217c07a89fa8e87) (w 0x1fd431087bf1286 0x1efe41e88a105b2 0x318c25686b50b99 0x171c2b383931842)) (q (w 0x217c5ed83b30e86 0x1efc0ed81e3131a 0x48c42588230b46 0x20f42c88d3510d2) (w 0x2e43ee87a7015a 0x16344c446b587d2 0x21a23a1c5d103ca 0xfc2538743119e))))) (q (q (q (q (w 0x1f741f487a7015a 0x2f823dfc6b50172 0x2ec25a81e303ba 0x22b44508b4b1122) (w 0x250c3fa825d1232 0x2b442588230ebe 0x12842d082f284bb 0x12d43a18868896b)) (q (w 0x2b43d386b50f7e 0x45412e44b587d2 0xc0c31686e884bb 0x12d405c87dd043a) (w 0x170403583bc8d6b 0x44412e86e98f1a 0x1f743d384b50d6a 0x21a212ec3e90172))) (q (q (w 0x2b41de891d0e76 0x6bc0358588896b 0x6a25ac115096a 0x16261558be7170a) (w 0xe744ad46b58b4a 0x1bec50b86ef073b 0x17e44b086210baa 0x13e457b84830bee)) (q (w 0x20f42c883b31946 0x12d448e88690d6a 0x434088811510be 0x212c411875f01ea) (w 0xe7450b44b5815a 0x2bdc24185f90c42 0x1b3427e80c10766 0x175437d86ef0b9a)))) (q (q (q (w 0x13e42c88b4b12c2 0x1d7c42f8ca30183 0x2b4091884b1046 0x7c04b883d0fba) (w 0x12d42c387dd10de 0x15243ee886f00c6 0x12d403588f6873b 0xe743ee886f00c6)) (q (w 0x1e9c05c83e904ba 0x16943ee80630b12 0x2e41f4825d073a 0xfc5a245898f4e) (w 0xd74182821d0012 0x18c25a839d0b12 0x1f741f4825d10de 0x21a2004c7a70172))) (q (q (w 0x21bc00480b9923a 0x263d380ad04ba 0x1fd212ec2c10e8d 0x25721cec63b0632) (w 0xb0c36843e9899e 0x1e9c0ff80b8896b 0x2e605680090f86 0xe76056839d0cb9)) (q (w 0x2b446a86f508e1 0x20f40ed8c6e8b13 0xb0c30b84a705ce 0x1624056863b0fea) (w 0x243e180ad0cba 0x6e60dc8cae8b13 0x264235ac2b7193d 0x183c11c46f58b4a)))))) (q (q (q (q (q (w 0x27b403085a30ac2 0x1f0c0ff82e70c5a 0x17442c4460f8012 0x1e9c056860f10d2) (w 0x162600487c301de 0x1f0a307ccef05cd 0x27b21cec009073a 0x168c307862d12f2)) (q (w 0x1efe00487c303fe 0x23de16281ef05cd 0x7bc10b83491165 0x24662d089149167) (w 0x1f0c2d18c510f7d 0x174443485c70012 0xe761ce80ad0f4e 0x21bc3dfc3430fb1))) (q (q (w 0x208c10e87dd0912 0xe7440580ad0cae 0x12224c0c5890f12 0x1e2432b8cef042a) (w 0x202c00487c30b12 0x12224c8c0ad073a 0x202c056865717ae 0x1f0c2c48789073a)) (q (w 0x2e5c4b349b78012 0x122443482c10ba2 0x195c3d38991136e 0x1e241ce880b015a) (w 0x260400487c30b12 0x162445387889303 0x21bc1ce880b0686 0x2e438b87dd1302)))) (q (q (q (w 0x243e1898110de 0x33bc6018c508173 0x247443480b90b46 0x1e9c056898110de) (w 0x2c4a05cc0090f86 0x12244db82c1126e 0xe7440580ad0cae 0x7fc05c85890f12)) (q (w 0x1a5c2d180090f86 0x26061ce80ad0cae 0x12243fa82c11a5d 0x247432e886f0c76) (w 0x1e9c4c088690ba2 0xe7440585890f12 0x243e180ad0cae 0x300c28040098172))) (q (q (w 0x34a445340b983fe 0x162618f8008873b 0xb043078d4b1329 0x240fb8589073a) (w 0x9bc0bd8d12873b 0x2412a837906e6 0x3743af884b0256 0x5ee0d1839d0f86)) (q (w 0x1f0a1cec2cd07f9 0x240ed81f71142 0x3645ac43fd8fea 0x208c3af82db05b2) (w 0x741c986ea8b13 0x1f744f6881d061a 0x20f438b82e70b26 0xfa468480ef10be))))) (q (q (q (q (w 0x1bec35685890f86 0x208c3af8b630d36 0x10541fe80091096 0x18ec32f84cf0cba) (w 0x2b40bd87890d9e 0x94c13343e98fea 0x286c11886d30b13 0x24cc2d18bdb00ce)) (q (w 0x166c3e1460f8542 0x21a41f482ad0562 0x171c1fe80090c1e 0x18ec0bd87890cba) (w 0x2d821f4c0ad0fea 0x4344a143fd8b4e 0x7e400d89830d37 0xfa400481db03da))) (q (q (w 0xdb40bd878900c6 0x208c3af88c28dd7 0x217a3d3c0ad1096 0x266c39f820b137e) (w 0x1f7416483651a5e 0x1bac1fe883d0f4e 0x18c00482a107d2 0x21a41b6817b0f12)) (q (w 0xb6c04782f08dd7 0x22d2047c2af1386 0x2437581fb0b46 0x91436982668f4f) (w 0x2403080670036 0x1e2415083e91266 0x168c50d85e702f6 0x6e00486eb03f6)))) (q (q (q (w 0x51413380890da5 0x542e1869b02b6 0x18c15083e90036 0x286c1b6817b0f12) (w 0x1bac2f385a303f6 0x1f0a00dc7a70012 0xfa4004801b063e 0x5ee19280088037)) (q (w 0x2400d831b1015 0x22843678854848b 0x173c2e480e101b2 0xac431d865d05b6) (w 0x2b442588230ebe 0x2b63e182450fea 0x6e00d817b1015 0x183c3c440ad815a))) (q (q (w 0x7ec2f382db01ba 0x1f0c05682b110d2 0x9143fa80090036 0x6e4bb80128013) (w 0x22c410c89971215 0xe8c2538712815b 0x1fac5b5879082f7 0xa8a122c0630012)) (q (w 0x2c2c55943e9990a 0x183e4fa84d109ae 0x10d455c81e31545 0x1a9c57e85f70a6e) (w 0xc8c3b9829111c6 0x2c2c03a826f09b2 0x2c7c5ae889b1356 0x9143c782570356))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c3c8818b0ef2 0x18c004877d0e62 0x29fc53d85de80eb 0x62e00480750362) (w 0x11e4098809b0211 0x62c63d81f301ba 0xde4698826f0686 0x6c453d8b0b1156)) (q (w 0x23ca0c5c00900ea 0x29fc53d818b1066 0x1d600480750362 0xd520c5ca8516f1) (w 0x13cc4a28b4f17be 0xacc010818b0972 0x4c416f889f0c36 0x26d406e81a505b6))) (q (q (w 0x20140c5cd3103e6 0x1dec40987ff0e8a 0x18e031800900ea 0x147a03ac34b0bd9) (w 0x2caa122c43b09ae 0x95e28f851b0146 0x29ec56484d71041 0x10ac217857086ab)) (q (w 0x115c59b88588973 0x2ca4251896f007e 0x2bfc01f45378746 0xe8c59484a309c6) (w 0x12a417945378a6e 0xa9c4f045ed8b46 0x20140e889e08da7 0x1472369c5a30da6)))) (q (q (q (w 0x242168429034a 0x1b4e00486d30f06 0x1b4c29bc5ed0a6d 0x82c41b85a305aa) (w 0x10ac25c85790b22 0x163425c4579885e 0x29c225cc579109e 0x211a2bcc4b90c2e)) (q (w 0x7c41b86a1157e 0x15e442d861d085a 0x129c17945798972 0x15e42d0853685e7) (w 0x12e4298884f05aa 0x14bc45d89188a6f 0x12e4298884f0c3e 0x133c22b89b88af3))) (q (q (w 0xe4c21684290a32 0x164435088470796 0x14dc0048579106e 0x10a425c861f0c3a) (w 0xb6a25cc42d0856 0x10b4214851902c2 0x1234615416194f6 0x211c10e878d11c2)) (q (w 0xabc23f87ef0fae 0x10b421586210562 0x216c0b084b900e2 0x190418e87ee82c3) (w 0x19b40318d1514e2 0x34520b0c51702c2 0x10ae0b080090d1e 0x24215868910b5))))) (q (q (q (q (w 0x7ec280416182c2 0x2361dd808c8857 0x18e347868500c5 0x22246c42315c9) (w 0x1a3400444a38946 0x14de34780088973 0x22272c4e50011 0x1a5400444a5894a)) (q (w 0x149629280088af3 0x222f6c6890011 0x111400444e389c6 0x14862908008888b) (w 0x22284c5090011 0x149c00445078a0e 0x142e28580088a4f 0x22291c5230011))) (q (q (w 0x113400444498892 0x14ae2958008889b 0x22254c4a90011 0x1264004449f893e) (w 0x6f60de80088933 0x2226fc4df0011 0x6dc00445058a0a 0x6ee0dd8008836f)) (q (w 0x1442004c52d0011 0x145c28945118a2e 0x12ae28b84aa8a27 0x6fa274c51709d1) (w 0x145c34b41bf8a2e 0x18e34880628a2f 0x284a296c4a71829 0x2240eb46898b46)))) (q (q (q (w 0x1a3625089dc83af 0x1b12347c3f719e1 0x5c465d4695808a 0x5e6320817882e3) (w 0x325a139c64104e5 0x1a1442d46978696 0xf8420c800e8d8b 0x85c04643e187c6)) (q (w 0xcf433c408d86b2 0xc9c19088050fde 0x5843de842d085e 0xeec1c041618d8a) (w 0x884024894e8833 0x10be0ff83f08443 0x345235bc4570d6d 0x7fc5ed46c582c2))) (q (q (w 0x14ec49c83da8da7 0x112425185050776 0x182c0248a248dd7 0x17b442d475f88ae) (w 0x10a444646c58d8a 0x58442b86c5085a 0x14ec25e893882c3 0x10a624d87690776)) (q (w 0x1f8a216c1ff0af5 0x7fc47a46c5864e 0x132426586308ed3 0x130e26184c48993) (w 0xbae30f82eb031d 0x18942d185e30abd 0x131632386491842 0x5c00c800f02c9)))))) (q (q (q (q (q (w 0x5d46354165948e 0x2ebc3d841758086 0x87430244cb89d6 0x8744d483bc8c0b) (w 0x5844c246478e76 0x3de0b080f68c93 0x7aa3c1c1611049 0x58435341eb82c2)) (q (w 0x1bee0b086fa8d4f 0x20a35cc1610d71 0x58435d408382c2 0x1afe0b086be8d77) (w 0x1bfa355c1610d55 0x58438646ff82c2 0x1a960b086a48e1b 0x238a151c1610545))) (q (q (w 0x58452f478982c2 0x1e9e0b08aca8f1b 0x2c8a370c1610dc1 0x58459847bd82c2) (w 0x1a4e0b086928f87 0x2ea23ebc161174d 0x5845e747dd82c2 0x1fd60b08c728fdf)) (q (w 0x2bf2402c161141d 0x584084480b82c2 0x199e0b086668213 0x223a057c161015d) (w 0x584559482182c2 0x5560b081549047 0x2c62412c161152d 0x58467a483782c2)))) (q (q (q (w 0x211e0b08b7c907b 0x1732425c1611131 0x58445f45cd82c2 0x18260b08608909f) (w 0x2bd242ac16114b9 0x5841a7485782c2 0x216e0b08cd2869f 0x1b7a42fc1611885)) (q (w 0x58421846df82c2 0x154e0b085528863 0xc32361c1610d85 0x5842ef430d82c2) (w 0x21a60b08d108bbf 0x682437c16119f1 0x58406041a182c2 0x23e0b0808e8183))) (q (q (w 0x183a1f4c16107d1 0x5840c5460f82c2 0x5860b08d388317 0x482446c10d1599) (w 0x1bea447cb07118e 0x106244cc39b0dde 0xb04318441988ae 0xe040d786ea9177)) (q (w 0x2efa1c0c4570776 0x25bc375c4e309be 0x21f245fc3a310b2 0x23ea461c45909be) (w 0x131c28948e397b6 0x10542d582a291e7 0x23ee39185fa91eb 0xad431180bf05b5))))) (q (q (q (q (w 0x18524a7cb590a9e 0x27c304467f8cfe 0xadc19b8bf906e6 0x198631d866092ef) (w 0x259a4c0c44907c5 0x142424749838ba2 0x264619d8ad8930b 0x7dc10e83491169)) (q (w 0x1b7c59586a0916b 0xe642ac46df8a62 0x6c4568499783ce 0x27761a188a6936f) (w 0x134626b84d10ccd 0x2bb24f1c641061d 0x43439949eb8b22 0xb3439547338b0e))) (q (q (w 0x78c64149ed8596 0xa401382de93f7 0x24964f689248053 0x512330c5d10cc1) (w 0x2e0c4c382350536 0x261e0ff800d00c2 0x207433589d510f5 0x1ff43958259075a)) (q (w 0xb9c25282c3058a 0x7fc21680ef10ba 0x27b64e984a484b3 0x2e940a685230549) (w 0x274c4ffc4a508e2 0x109c0308717003e 0x23542bd82c50e56 0xb9c16187fd0c76)))) (q (q (q (w 0x28064d2825901de 0x269400f88a513fd 0x280443d83271026 0x1ff438b87e504b2) (w 0x1cac21380610586 0x23542bd82e7058a 0xa9c40949a581de 0x8e411a820b135e)) (q (w 0x1ff43958061134a 0xab416182c50fca 0x3bc2bd82e70e2e 0xf0c4f680e2934b) (w 0x5344e981bc935f 0x18ec4d78845094e 0xc9c43d83190ffa 0x3bc46a8259134a))) (q (q (w 0x18ec4d7884500d6 0xc9c18c887b0ffa 0x269407788d504b2 0x1394306887a93db) (w 0x53426781d7037e 0x239c253810b118e 0x1ebc5c080ef00d6 0x96443a89a503ee)) (q (w 0x15b443d410b93da 0x38c2c984a51556 0x27b4409810b108a 0x76c07788d50fca) (w 0x21d44d281f70f5e 0x1c34646410b84b2 0x259c13b85d30b56 0xecc4f389bf0ae2))))))) (q (q (q (q (q (q (w 0x1d1c422858d0a62 0x43425284a710ce 0x20cc085840910da 0x76c077825910ea) (w 0x7dc3d78b8105c2 0x9dc393410b934a 0xd2410e852884b3 0x8740c885c085c3)) (q (w 0x86c49a456d8582 0x21b60eb80928c1b 0x239e2d3844907c9 0x2a9249ac3271025) (w 0x2d2c36785cd086e 0xa443b786ab1066 0x68c1bc8a951aa2 0x26963f2810b0f22))) (q (q (w 0xcdc1b981ad0c11 0x27b63c8876f056e 0x269618f89a50f5d 0x1f9419089bd0ff9) (w 0x42c3c883271026 0x26943fe49bd90f6 0x26f43f2810b13da 0x27b64ea8578934b)) (q (w 0x204c18c89ff8ffa 0x21c24d2c9bd134a 0x204a438c839140a 0x24d443d831913fe) (w 0x299411749359026 0x8544dec8c1051a 0x3c407480df0346 0x24d44ffc71701a6)))) (q (q (q (w 0x28064d2810b0f22 0x259c502cd4b0e7d 0x1e4449a89a50582 0x1ebc2e881db0216) (w 0x28040ff887503ee 0x1e4445389349403 0xb0439f83350216 0x68c4de4a0f934a)) (q (w 0x37c10a82e501a6 0x1e44172c0f101d2 0x26f64d289350216 0x11d40a984cf02cd) (w 0x98c1c9833b154a 0xa3c14885cb0ba6 0xde44b388f1114e 0x26f446a871703b6))) (q (q (w 0x1ff419587af141e 0x280443d81a30642 0x24d40858791134a 0x3a460b80de84c7) (w 0x98c43a8bd701e2 0x269449a8a0110f6 0x1f2a085c10b0f22 0x27aa131c10b00c6)) (q (w 0x197419dc5ad0b56 0x64443145ad8c6e 0x161610e85850c02 0x1e44253806b0a81) (w 0xabc06980dd0fca 0x164c42282d905be 0x211249ac98912ce 0x1a4c43a49a580d6))))) (q (q (q (q (w 0x1ac11c893303b6 0xa842d388330ede 0x21a432e49bd8f5e 0xb6c6a0861b10ea) (w 0x1dbc4de879101ba 0x1852434c7af1066 0x174449a43bf877e 0x95443449bd83ca)) (q (w 0x3643eb486990f6 0x18dc31c82db0aaa 0x164c32e861b0c2e 0x280443488449403) (w 0x21ec3b7893503c2 0x1b3c5ae83e890d3 0x1a4c1f4c5cf0b92 0x26f43d78869126b))) (q (q (w 0x21a643d88330ede 0x36420887d70101 0x18e416d85550cc6 0x197430d86170c6e) (w 0x21a632b8868937b 0x472500c10b0f95 0x27208ec62f058e 0x2c040b04a0f8092)) (q (w 0x26242e482d916b6 0x26261a1808e82c3 0x23ea509c4f30dc9 0x18f423f83b70de6) (w 0x13cc4a286790c32 0x23ee0508518876f 0x2d3c1e884110df1 0xec4092858b076e)))) (q (q (q (w 0x10f428c820b0bea 0x9dc30c847f0ade 0x2204081895705de 0x11e463d86790c7a) (w 0x13cc4a2863f13b2 0x15c0008212876f 0x1ab436c841107a2 0x1ae40418a4f1016)) (q (w 0x10f42c58519076e 0x9dc1d8856f024a 0x17d4177847f0416 0x40c30c863f0c7a) (w 0x22044a2867912ae 0x13cc23c89d918f6 0x129c0a6400195de 0xc9c3f3421380d6))) (q (q (w 0xc743da43b78642 0xedc3d9443d876e 0x41a1834b087a 0x16ac2fd443d80c6) (w 0x17ee47d851a8a33 0x1c6a31ec2010de9 0x10f445b4679899e 0x204418c87fa8d5b)) (q (w 0x10f4000834b0686 0x1e3a356c6ad16d6 0x2dac356843d185e 0xd2410d82308d73) (w 0x6a4421429d853a 0x1a7c43986a7129a 0x3840ed88b903ba 0xb6c16c87ad01b2)))))) (q (q (q (q (q (w 0x13cc40887fb0636 0xd441a9834b0686 0x262c21e8b470002 0x1ae435682e9055e) (w 0x1394463400196d6 0x139423b443d894a 0x1bd61058be88d73 0x283a37cc69f0fe9)) (q (w 0x82c2c585f50ad6 0x9b613688208ad7 0x7840f483e91379 0x231c670838e87d3) (w 0x1a7c25281c108e2 0x198c3c184cf09b6 0xa4414786a68e37 0x1fd60dd80928f07))) (q (q (w 0x1fba405c2550659 0x26440ee869f0f06 0x116c1c747ef9142 0xfa61f48692871f) (w 0x317c5a2803f0e65 0xecc4ef48fb80d6 0x24a4a6c585042a 0x26f60dd8957836e)) (q (w 0x27665a581e31095 0x10341e54a0f85be 0xeb45c74a258826 0x115c4c24a398402) (w 0x1f0a51dc499130b 0x19742e48161129e 0x58632f859309ae 0x330a527ca850c91)))) (q (q (q (w 0x1cfc1de80670512 0x1ccc30285870c02 0x181c00d42898e76 0x32944c6874a8037) (w 0x6c3458579124a 0x184033806b0e3e 0x13a2c3c2cd0596 0x3b43e9404f81da)) (q (w 0xb3402786910c0f 0x50c2bc82c90596 0xa9c11780ad05f2 0x1874241404f8b0e) (w 0x210c056c3b3031e 0x20022c3c0f519a2 0x12ec288461d9472 0x8e40338714924b))) (q (q (w 0xdec1be804f0b46 0x1c7c652872a9473 0x13c1804a5d8e96 0x39c52e4a5f86f6) (w 0x29b65b5886694cb 0x29c64df8ca510e9 0x20fc422891d0f3d 0x1dc2c38a6d14e2)) (q (w 0x1a4430889f914ba 0x8542bc80930d16 0x8bc11c820b0432 0x297c0868111027a) (w 0x6c09d81231472 0x13c1bd899b06fa 0x25c532413b894e 0x32942bc437d803e))))) (q (q (q (q (w 0x266e34888428b0f 0x268411749f98b0e 0x51a4d0c04f10f2 0x28e645881b90226) (w 0x8e401986111069 0x4d415580930e96 0x8540868111022a 0x268410c8a391162)) (q (w 0x21c44a946118276 0x18440a58b7100ce 0x28e44588215009e 0x184609d89a10432) (w 0x6a4a9c0ed0e95 0x297630885878b0e 0x1ac52e80e70e3d 0x22c410a814b16e2))) (q (q (w 0x4ec4d082191472 0xe2c1ef871e94bb 0x6c0768479007e 0x28e40868611042a) (w 0x297408880930276 0x2ab252fc9a10432 0x162c52f8a658766 0x44409a82ab0472)) (q (w 0x82c3088a5d01ea 0x4ec4d082191472 0x39c39546118036 0x2b407a8a9d16e2) (w 0x22c410a820b009e 0x4ec4d082191472 0x52a395c6110036 0xff24d2ca9d134a)))) (q (q (q (w 0x1cac4d281110556 0x86402788b10c22 0x1c7a52ec13b1342 0x26940868a5d01da) (w 0x22c410a804f0e56 0x4ec4d082191472 0x26b4438472b8c22 0x1a2c43349a5822a)) (q (w 0x22c44d286110e56 0x13c09d89a10432 0x1ac254814a809f 0x18462d187c48277) (w 0xc12395c0e712a5 0x13c11280671072 0x242c458814292a7 0x242e485899c9343))) (q (q (w 0x266a4cec0370e3d 0x20fc0fc879f123a 0x266e027868b108a 0x6e24d2ca550949) (w 0xcd441c89a517ea 0xe744cd871f132a 0x76c5dc87ed0562 0x25c41d804f044e)) (q (w 0x6c3458845003e 0x43407389a08373 0x6e60dc87ba9337 0x26b602781f103de) (w 0x1c7c0fe82010371 0x6e6027899b135a 0x6f60de84a50299 0x1e9448e869119a1)))))))) (q (q (q (q (q (q (w 0x25c0918ca510c2 0x13c10081f9003e 0x96457b49ad8036 0x34d443d4259955a) (w 0x26b443a87af0d22 0x13c100868b03f2 0x32943e549ad8036 0x1a2c0de89ad0f82)) (q (w 0x13c0fe80371342 0x6c00f80970372 0x1a7c0d486a6837b 0x3641ca85cb1062) (w 0xb7447889671782 0x19042bc827314d2 0x219418e87f30562 0x1e94430891d0a62))) (q (q (w 0x1f040e081ed03e2 0x1d6c40f874b11ae 0x162c02781db0b0e 0x6c00f80970372) (w 0x2ee204bc1bd1336 0x1ff20dcc04f044e 0x1a2c3e581b91142 0x1d8402781db03de)) (q (w 0x169c4cd81bd012e 0x2104155893c812f 0x22c4253896916aa 0x263401f899b120a) (w 0x82c05641b98036 0x24f411b871f0e96 0x242c5aa80f50556 0x6c4c689051162)))) (q (q (q (w 0xdf20dec1b91336 0x2b407a89a10d16 0x6c4c6874b0e3e 0x129411b820b1336) (w 0x6f615381b9037a 0x24f216ec35d150d 0xdf602781cd10f2 0x20fc422891d13f1)) (q (w 0x21922c3c0ad0f3e 0x21843d2891d0d22 0x82c345858710ce 0x3d408882ab046e) (w 0x80401b81f91342 0x6c4c681b9037a 0x25e04b837d009e 0xa2c1328bb904a1))) (q (q (w 0x16441d98af70bea 0x6c3a584010e3e 0xb74049802f00d6 0x45408680f5044a) (w 0x8ac4a980671072 0x29200dc04f012e 0x25c027801b045a 0xd8c5ed824e8037)) (q (w 0x218c1508111060a 0x7c45148be704f6 0x642017c2cb042a 0x13e16688630452) (w 0x63411882190125 0x23b41808067009e 0x1c7c08682cd01ce 0x278a027c061005e))))) (q (q (q (q (w 0x24c1b087ed0562 0x39c476814f031a 0x13c1128305066a 0x4343dd8c3f108a) (w 0x19c38f842d059a 0x75a027c02f00c2 0x228404987ed0d36 0x8e411b81db0432)) (q (w 0x23b40a1818310c6 0xb342c5804f01ce 0x20fc21687bb021a 0x50a04bc5910b1a) (w 0x218c08880ed1332 0x25c38f8b83051a 0x200c41f802f009e 0x6c2c585910b1a))) (q (q (w 0x1c7c0e88b82812f 0x29600d8803005e 0x60e15980bd1755 0x267c16c89670052) (w 0x1d440dcc1e517c6 0x8960308b90837b 0x854114c1ed0461 0x6f43cf82250e3e)) (q (w 0x25c052883f03a2 0x1ae2052c01b1006 0x23c425288430726 0x30fc3cf8845123a) (w 0x1c7c41f82cb03da 0x8dc5ca81db009e 0x218c04982190462 0x12940a341d1814a)))) (q (q (q (w 0x2940e88111036e 0x8ae031884283a3 0x7e441f879f0e86 0x8e449e871f0402) (w 0x8a2116c0670552 0x8540de879f0542 0x184027871f107e 0x24f44ce4229812e)) (q (w 0x12940a5424f8472 0x93c4318111036e 0x8b40e880a50452 0x8540f78234814b) (w 0x3ae075867c83a3 0x166a114c1d10e3e 0x8a4030871f03de 0x29605287bb0582))) (q (q (w 0x8a644480ef0e2d 0x104c04082b505b1 0x2f8c4b388f1004e 0x1d440e081ed0f3e) (w 0x25c0de422d83b6 0x8b438f81f90f3e 0x8a43dd80a511d2 0x174c040899e845b)) (q (w 0xacc15a81e51642 0x743a880971172 0x238432682528103 0x14442f6424f8d06) (w 0x99c2b4824f0986 0xf41c985550b8e 0xbe417d809300ee 0x17d43cf85310222)))))) (q (q (q (q (q (w 0x2754115407781da 0x250c0a487ed094a 0x14c42b980ed00ee 0x86404b898d0416) (w 0x2043cf82a1045e 0x714456407780c2 0x206158833d1142 0x1d443cf83230fda)) (q (w 0x60c4b341c5902a 0x7945f188b9133e 0x7141f488428307 0x7403b88450306) (w 0x168c40a8751012e 0x8a43dd80a511d2 0x1de116801b1006 0x32e43f680811089))) (q (q (w 0x1d0c3cf82a1146e 0x6c40188150ea2 0x32e41548c3e8103 0x71442141838596) (w 0x60c42280810372 0x1eec11680770e3e 0x25c05288e90452 0x1de3a8801b1006)) (q (w 0x4fa040c2cb187d 0x65c58b40a5852a 0x200c073813f8286 0x1dc08682cd0036) (w 0x20fc474804e8373 0x13e0dc8097037a 0x5042528a351461 0x1eec4c684091076)))) (q (q (q (w 0x19c61f8845009e 0xb3400d88030372 0x7dc2bd404f80ee 0x55c4a080928283) (w 0x190419e8a8282af 0x28d40eb81568373 0x200c33681b90fda 0x434476814f0036)) (q (w 0x31fa0abc2cd01ce 0x30fc1808067066a 0xb340738157108a 0x200c0a087bb021a) (w 0x1dc027879f0036 0x434166813e809f 0x1a6203bc06701ce 0x98c43d413f8566))) (q (q (w 0x77435486c30283 0x2dc45688a1004a 0x1dc61f88330ede 0xd8c1804157859a) (w 0x1ff40dec9410126 0x1dc61f810d02ae 0xb340de4157859a 0x26fc29c8698837b)) (q (w 0x9a41b541c5831e 0x70c1828695031a 0x23b443381c50416 0x6c17480e1131a) (w 0x1dbc08682cd016e 0x1ff445688a11066 0x30fc0ab80e7037a 0x13c166810d00ee))))) (q (q (q (q (w 0x25041b1809280ef 0x1a543108b4882af 0x2ab457b848304ee 0x188422982db01c2) (w 0x7161d98d5b0906 0x8bc0a682190fe9 0x218c0c1874b00c2 0x19c040874a8453)) (q (w 0x1294114408180c2 0x8ae03188648453 0xcc41a422d93a6 0x6ec2928527029a) (w 0xce1bc828d045a 0x1a0c01981ab0bd9 0x15cc32883650bea 0x34bc4ca820b0e96))) (q (q (w 0xac461f87f306ca 0x204156861b0c3e 0x12940c282288067 0x22f411542298102) (w 0x15cc2fa868309d6 0x18cc30b822f0416 0x226c116828d066a 0x76c11489ab0356)) (q (w 0x25c16d80d305b2 0xcc33680770102 0x26343368077012e 0x1d2c3958ca68067) (w 0x22b40ab87f28453 0x52c0a3806701a6 0x242419a8373032e 0x57c45641578452)))) (q (q (q (w 0x24a0afc8190372 0x5345d981b980ce 0x78c5c386f88453 0xb6c16f861b056a) (w 0x7040cb822901a6 0x21842d18be68453 0xa44147834702aa 0x8a41bc8373051a)) (q (w 0x207c3ad8a370f4a 0x24a114c15f0fe6 0x1840a681d71766 0x444114874b0e56) (w 0x219c0af87f302ae 0x52405481bc82af 0x55c08680e7146a 0x2a6433815f0fe6))) (q (q (w 0x250c4338b6b0455 0x1f046558b4c82af 0x250c433830902ae 0x51c033895682af) (w 0x25040ab84a50292 0x52c0ab84a48453 0xd8c049806703ae 0x2504114872b1212)) (w 0x1579286 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(3,102261359853621),(4,8191345279406278180960),(7,128657491853445),(8,15638241382),(9,100617126215782),(11,128657491853459),(12,128657491853475),(13,12953510041),(15,13423403111),(20,4630945797),(21,454903697558937605),(23,1044961019913592985),(25,631409873078722110008592965685),(26,125357748953229),(31,14362927207),(35,57181517660167),(36,15369789542),(37,15772442726),(38,1053967672365301863),(39,900820541056540744),(43,1188963496839159812),(44,1787968635558502404),(45,972865490711093381),(46,1044961020584534149),(49,2072629),(52,118760746303633),(54,900803498022609028),(55,202679577162711057),(56,17114718310),(58,70126036037994038581223479),(59,495231329715765264220884049973),(64,77076917031139011822952534),(65,1823983139865886726),(66,1071984269831225446),(69,102816619479184),(70,1044953324540158054),(71,2435262985793991778310),(73,11678236816),(75,900820541056557159),(76,3837283095438648680465),(78,1071984269830963302),(82,824254950687408264),(84,5152266894108779118782370399395893),(85,127554490237073),(86,463918595274227734),(87,2150175605558333572413412574863366),(89,127557375934609),(92,1031423828994007142),(96,11602063183101902525606388716474940692308470988806),(99,1022438076188999831),(100,9224371956933029175443),(102,140202900766822),(106,631425589077609750768397066265),(111,729663412841750553),(113,8412688190593211605140),(117,100617461899397),(123,163424709612943488351884935172),(128,38388006922701498422321205),(130,10256632915856673923090),(131,84023517550922875531362322),(132,25993897577256564964868112),(133,17047134334),(137,824254399589310608),(142,65289927250954464466985112),(143,117658147291287),(144,65289890285392777876488328),(146,1071984267951915110),(147,1071980969417031782),(156,418848510717370376),(157,905311496300576864),(159,2028404384470501588559092529545220),(160,17046683772),(162,819750800901554279),(170,30527812154203187353616390),(171,7896048737293589200982),(172,986391133604241540),(173,100067035111527),(175,69823350923317),(176,309521885785522507104397991942),(178,9335106463470297022591),(182,549474892626935839),(184,69822679621663),(186,163424406938735201178414628868),(188,69822948196383),(189,1031449122727731332),(193,1148518521300607129),(194,972864940955304072),(197,38386973738387539285450758),(199,463924643527991334),(200,100617260679327),(208,163424709612943488351683543044),(212,53332622778385),(215,15638012006),(219,88521357598816),(220,95668116070537),(221,88520954880096),(222,842273745699758224),(223,864779649745551457),(226,31435871731112846089953302),(227,549484237871685667),(232,1044935731011936392),(235,139648782508177),(245,170159296342070068353503555246717845684228),(249,53329870921750),(258,1062975421308838021),(264,1324087980348203042),(265,110511657263252),(267,11208515686),(269,11745419366),(270,12282290278),(271,100616522457190),(272,129757741654118),(274,1044931882184286341),(285,559602701007230945243043422263),(286,571991241496305699),(290,563003284903239712),(294,3984965150914137309189),(299,17614238565688953697295518918458474502),(300,20937491126553073296562810781847126022),(302,100617461874790),(305,17047724158),(310,1807979099049630498822),(313,69822948196399),(318,12819243169),(319,131403519107230),(321,131403183644834),(322,824256599149428880),(323,131407210209416),(324,1031434278112796774),(331,11879686302),(334,106114617475174),(337,32947139744651717296799788),(338,999917878962077875),(341,12953460894),(348,14499438109751106387972),(368,15772082278),(370,824258247610867737),(373,3800421132487614685207),(377,1044961021121470567),(382,8389492787),(390,4612145421327467470854),(393,1031445272960598149),(394,38387896044061079367925786),(413,490951190168395849),(420,1908838),(422,105564190449728),(423,2535603289261916225449469965516844),(426,8032143720095996018362022384369670),(427,20937876475001057692959566288476381200),(428,15235047526),(429,1031448572971917458),(431,16040943718),(443,16040452198),(448,118210989703264),(453,108312768168068),(454,109412279795844),(455,14161297540),(456,124805442584708),(459,14647012061240264540164),(461,1459208065542299652),(462,100616455266451),(464,1062975419899781222),(471,1026932878649892996),(474,179226167279687),(475,139100368142394),(476,3763523139640452431888),(477,118210990497894),(478,14362935495),(479,71335183583371458252169318),(480,7969961829224621981798),(490,8597182655677521379431),(492,990907380232519817),(494,837769594772398143),(495,110514207752337),(496,579426064126848921316006887557),(504,125907571605606),(505,139103590695093),(506,572024229395660831),(509,69825498456119),(510,110512731095193),(511,120407396073604),(514,1126015367510253670),(516,118759538204825),(517,53332622811168),(519,7969682571958501777470),(524,122060220735590),(525,8560284664479895593096),(528,130307497607292),(530,547234787033035534247176380561),(531,115462211051653),(532,8375790193898161610854),(533,129757741424742),(534,125906229338259),(535,125907571744870),(536,29318886388635601662541830),(537,129207985725618),(538,1787965339506868230),(539,8389492813),(542,139098489774176),(544,1513254010118275088),(545,1513262256791060496),(546,14027432032),(547,3984965149814424313933),(548,14027399264),(550,14026940512),(554,1787978535861379090),(558,8080646800015084748953),(560,75566497784037700925833396),(562,1071967224515027046),(579,77078245349868794726113470),(580,77078318979195458072092697),(582,1044961022464073892),(586,140203102093414),(588,14564384864),(591,119311441272928),(593,14564270176),(594,14563876960),(596,119310501748832),(597,977398780306587745),(602,972887483225645209),(603,1139539913710534820),(604,17114341472),(606,995415928669397190),(609,124259781009586),(610,16980599013),(612,124259512238235),(613,64987068525668260530012212),(616,2535541388934040735788810249805830),(623,14832853088),(625,14832738400),(626,16980353120),(628,1135028616763637857),(630,139103590449254),(639,12913153249393756520478),(640,129757741351014),(641,12913288357382577635358),(642,122610245099616),(643,140202699612256),(644,140202699579488),(645,122609976205408),(647,125905893884040),(649,1144036915529629793),(650,1144036915530088606),(651,139654889734241),(652,1648378493828644910),(656,14967087200),(657,122610378874976),(659,14966988896),(660,129208186880102),(661,14832771168),(662,120959769190533),(666,68726255165485),(667,2072672),(669,129207046316134),(672,7969817682696907849830),(673,8781695138458540515430),(674,1058448727910678691),(675,1031415585207107686),(677,102815948365926),(678,468430992672432175),(680,68725651185689),(681,19949674366112481717460998),(693,125901531324455),(694,100617461760102),(700,1581152),(701,99516809420947),(702,125906229526664),(703,129205167038566),(704,8449509596954115588198),(705,1148533366251085926),(706,137454322901094),(708,584378427566128469632441680012),(714,8560113493055747694694),(715,1044943977483362406),(716,125907236135014),(718,104465886789734),(719,905324141422518374),(726,563008784206323785),(728,549500184615862322),(731,36876296268389996135145517),(736,100615918256230),(737,15369347174),(742,15053106174029839482925),(750,130306759041148),(751,4685770268035317440518),(758,2089056),(761,1135037413527871660),(765,53332622934033),(766,1648386740300103726),(767,1044935730877825126),(768,125906363768934),(770,130857253134438),(771,9297888680411887976572),(772,37781330218942359796842502),(773,1148547111690059878),(774,127555093987430),(775,314474552489315170598563192838),(776,128105185050676),(782,8707894648062728110226),(798,125909249630341),(803,1031434278112747622),(804,311979932621640291905047756806),(816,563005484933013549),(819,20771155050723043823357217581513940998),(828,130306959990909),(829,1026922981165604956),(830,100617461858437),(831,9408902454661239791792),(835,563007134804508717),(836,15369535661),(838,968384431072108646),(839,1053969871523299533),(841,4612140918277193105414),(842,19949268479188367631859716),(843,10847257528572945293358),(845,1148520721598849171),(846,14499438098204019703812),(847,14647012050793696116740),(848,463922444504809545),(849,14794586003383372529668),(850,1806001730732261442),(851,1783450743219552262),(853,1841997538375368710),(854,572010484828921908),(856,3252489),(857,3318025),(858,563003834994483255),(859,8412706208291262922952),(861,1765436344710070278),(862,29017724957496356041375762),(863,1805968741356404742),(864,1801489334743490578),(866,869294795788353590),(867,574464024742419781414476505113),(868,14647102120587623063570),(870,3350807),(871,1024091),(872,972887482822967449),(873,129208187396277),(875,3252519),(877,3350823),(878,3219755),(879,766327098550714920461138449639992085228683463467408080900),(880,2535541380773754550894716847783942),(882,53332622581777),(883,3350833),(884,9408803348528047005798),(885,1144042963044647008),(886,110513872101478),(887,3252549),(889,3252551),(890,91817744228407),(891,968378385771700371),(893,1783483732595408962),(894,16979574880),(895,1837526928123854914),(898,2760999),(900,499958389288804420),(901,3187055),(902,1769972933713297474),(903,8389492833),(905,8449631221634798133380),(906,855784546460967056),(907,100617461989524),(909,4645050653623121351632791376281604),(914,774708206148550700),(915,38085258972452033805811718),(917,963859390968012886),(918,1026909785281298532),(919,100616253915238),(921,1031424930250555494),(923,8560081978854344818790),(925,125907370434662),(927,104465887019110),(931,100617260548198),(933,963859390498111574),(934,8375637058863494217830),(935,1135007170179113014),(937,810737003167514676),(938,54710461045044336214712418),(939,1067478471247413351),(940,139103120875674),(942,130857454297190),(943,9408870920117261058150),(946,855784546460942438),(947,129208187142246),(948,99516876095532),(950,76472896964811947722702950),(952,7969961814379738636420),(959,729666712316706840),(961,14610114067294798987270),(962,11073413173),(964,262470491963644309505084358662),(966,14610393299268996825094),(974,864780198695960640),(976,125355869315179),(977,123615100264523036400721926),(979,32039744327097051387052036),(981,1044943977953288294),(988,819744202422255670),(990,1338770269389075937576639440928772),(991,4686036000755170156599),(993,14610384323408709820482),(995,1148545463496261734),(1001,1134996176338190460),(1003,262473817026188621641226010630),(1004,4686036000755170156606),(1006,14610384323408374276162),(1008,8412489973376875855908),(1013,68725986730009),(1015,1967557159286619224573112345477124),(1016,11878801440),(1020,104465887002726),(1024,990880988396667012),(1026,15089873537195483340806),(1027,1031440325292630162),(1029,105565599989805),(1031,124258102992998),(1035,990894734372405380),(1036,69823350923296),(1037,1130529415316856980),(1038,120959433859220),(1040,1807988108997664309254),(1041,2535524052635556007099489067450374),(1042,14610114065644726198278),(1044,102815008759955),(1045,140200551833744),(1046,842257802781163667),(1051,2576128490155725788161253572739078),(1052,106115691372688),(1054,29017208385589903601303558),(1056,70125667436400930001584260),(1059,262470491963567748312358699024),(1060,1031445275444060308),(1061,262470491963644302907209203716),(1062,130307496837164),(1063,21763063050494030152540164),(1064,106115422937111),(1065,120409074065540),(1066,32039854998554296940249104),(1067,2576138394884965890809283632824326),(1068,125908847091913),(1069,1393962650317601929158577436838118042936557574),(1070,1031443074071691412),(1071,119688268314308807794114605),(1073,1450142),(1076,1143983582974091317),(1077,108314177724548),(1078,1144009973669544089),(1079,15053106181177134825517),(1080,968380035039117456),(1083,116010624786578),(1086,1031445275444134089),(1087,53332421566496),(1088,423386197889835030),(1089,436896996973273119),(1090,391858252256043033),(1091,1125999424591642773),(1093,7969961809430661243028),(1094,824258248752439443),(1095,8117540270017541734536),(1096,8389492795),(1097,11878801470),(1098,15905824890),(1099,99517749035029),(1100,32039854976034099578814468),(1101,6510092350),(1102,12818587713),(1103,3691421716),(1104,3959857188),(1105,1126024166354935955),(1106,53330676506679),(1107,4362584089),(1108,125906229543060),(1109,53330676531225),(1110,3959857172),(1111,127554490146961),(1112,106114550341785),(1113,106115020120166),(1114,100617462063206),(1115,1135006070667485236),(1116,55528894382125),(1117,1126024165750923445),(1118,68725987065888),(1119,76775349866221679483535456),(1120,4362469401),(1121,1031444725688246368),(1122,127555161325607),(1123,120960775823507),(1124,122060287959238),(1125,572010485164728352),(1126,100065961246871),(1127,8449581673792694313113),(1128,137454121533587),(1129,129757741858980),(1130,14161453204),(1131,963869837133758550),(1132,118761685827734),(1133,69823350890544),(1134,8560320695475669074068),(1135,117660026429592),(1137,1044961022799724708),(1138,69825297080375),(1139,972888033585070176),(1141,110513200857246),(1142,801725406134829203),(1143,990910679371653282),(1144,56631627382820),(1145,1144036911503073377),(1146,33551713334925124348428332),(1147,12148039828),(1148,99516138307731),(1149,125907571761305),(1150,110512596877470),(1151,120960977666196),(1152,70126110063690805182267524),(1153,824253850504642696),(1155,77077470627152845021266068),(1156,104465886896278),(1158,34088551882790),(1159,110511858630792),(1160,1031424931794280584),(1161,12282257558),(1162,1044961022799585444),(1163,8412580045369423429668),(1164,125909249630372),(1165,1031443075414007986),(1166,69827377799213),(1167,1044930232447172766),(1168,68725986828313),(1169,128105184821300),(1170,1004424227301081185),(1171,1148518522240098454),(1172,127555496943752),(1173,1058470171340398770),(1174,139103590695085),(1175,108312969625746),(1176,1044961019913592968),(1177,15369347208),(1178,37782953708065080197087238),(1179,1148528418180448422),(1180,128657491828933),(1181,968380035307593881),(1182,127555161317512),(1183,124809335472276),(1184,102816619552918),(1185,140200283398294),(1186,572024229395619902),(1187,292751569643012113),(1188,32439150084116),(1189,14647012061240868675590),(1190,75566313285060220022349897),(1191,982961267451935292378220634118),(1192,8389361715),(1194,69822948237334),(1196,571991241496346666),(1197,468414498119122961),(1198,120960708944025),(1199,10846928735012479344649),(1200,8523849836),(1201,968371786755547283),(1202,572004985391734809),(1203,59380540940324),(1204,1044945627757355141),(1205,1031443076017758341),(1206,1062978720045277380),(1207,129208187396292),(1208,1648386740300103743),(1209,864791194013007925),(1210,549493036850831410),(1211,562985691509088262),(1212,127558718603397),(1213,968389382095683686),(1214,7084279391566741782592),(1215,1031445275444134093),(1216,8560262138234951237728),(1217,563006585048506404),(1218,1148536666665304160),(1219,8560320674031970852967),(1220,4685770268035451887622),(1221,12214222855),(1222,118209782161511),(1223,968374537145335961),(1224,53330676506655),(1225,752158319288533062),(1226,12752183459),(1227,3837377684774920232965),(1233,486445941273698372),(1234,8006576048557760430139),(1235,119859586744475),(1236,118209782268051),(1237,6510092336),(1239,564564132607777849825062502473),(1240,130855172620390),(1241,3557179417),(1242,3959857177),(1243,572010483352526873),(1244,990907379896197170),(1245,60480052568134),(1246,95668317397088),(1247,463926292795432998),(1248,391847256133091353),(1249,3691421732),(1250,1058473471150235812),(1251,29139205824520),(1252,972885283799597209),(1253,122060220711065),(1254,35738087776288),(1255,120960709107860),(1256,30240126844950),(1257,8389607521),(1258,8389402683),(1259,139103590187110),(1260,20771013039190474367419137875236765702),(1261,1062975420302393508),(1262,69823350890521),(1263,950360137829900358),(1264,1044945626281066649),(1266,69827377741886),(1267,53332421566534),(1268,1044945626281066641),(1269,495452590436966473),(1270,12953034811),(1271,7969961829219655180343),(1272,68725651185684),(1273,977389433182896292),(1274,8523849820),(1275,68725651185700),(1277,119988322805685196995837958),(1278,140203101831270),(1279,824258248617500697),(1280,17046683700),(1281,122605680648274),(1282,824256595189309465),(1283,129757741613220),(1284,14832099453),(1285,999917878961709203),(1286,8560262142083443769353),(1287,20771013039190474367419136225029799942),(1288,65288156192370657375739954),(1289,572010484828872721),(1290,905324140684271752),(1291,2576128491667288936085706539925510),(1292,1126024165750792355),(1293,1044961020786090148),(1294,864793391425880128),(1295,8191327264457341984921),(1296,76472454139309256669011985),(1297,125909316288644),(1298,490949539156009030),(1299,120960776290437),(1301,1148555359906414687),(1302,1076417492459208742),(1303,95118897062021),(1305,8191345281055680061594),(1306,842273746370896019),(1307,842273747243393177),(1309,140202162569312),(1310,8117540279915025473684),(1311,138003475005588),(1312,1053962173263740972),(1313,2576029445582633020405649082851334),(1314,9297974263098257735804),(1315,1053962173263904832),(1316,1053962173263806516),(1317,2576128492272047016320048250077190),(1318,463926291855884326),(1319,2555739608036477271283402713202694),(1320,1022425424288587812),(1321,1044931881579372553),(1322,572010484828979259),(1323,70125815077915212482134149),(1324,1053962173263822902),(1325,572010484829003835),(1328,1677885447),(1329,69823350923289),(1330,3837386685926860963862),(1331,9224362949183414198299),(1332,69825498406943),(1333,69825297129531),(1335,8187830322),(1337,69827175915551),(1339,16979574848),(1343,2147688455),(1344,102266796236867),(1346,34636696854548),(1348,29140078239749),(1349,7010587004604282232914),(1351,1139541009933041716),(1352,122604070322238),(1353,1135035763589218428),(1354,35737819144217),(1359,125352782102624),(1363,69826370822199),(1367,486447590608248900),(1368,4686036000755170156603),(1370,1126024166354886803),(1371,69217681669002059599462444),(1372,572024230268117079),(1373,572024229194113079),(1374,124809066872980),(1377,8032096675049588280127517135863814),(1379,8707908163813036818580),(1383,51133398310982),(1384,69823350890528),(1385,8412706208290927378632),(1386,118779397026608461018873860),(1389,53330676473887),(1390,1135009372893569078),(1392,945866435820986516),(1393,35738289020945),(1396,137454121836722),(1400,779214005940240520),(1401,1062977069368344687),(1403,4058752127208035762198),(1404,571991241227903023),(1405,4058752127208773902383),(1407,120960776331460),(1409,65289927305006456155340949),(1410,887268507200036962),(1411,120960708714644),(1412,118761685827679),(1413,69825498456095),(1415,68725987065881),(1416,127556570628229),(1417,8560190061397178253461),(1418,115458653790277),(1422,65289410742128095838478472),(1423,69825498669088),(1424,486445941139087396),(1426,119989614136321549061472262),(1427,7969939264491938553906),(1429,2150175607069896720337866078683142),(1431,68726658211932),(1433,55529028624429),(1434,8389402715),(1436,1139541562978074800),(1437,391843406298685448),(1438,391851654649405465),(1439,7969939305727585042580),(1440,463922444504735766),(1441,571992890495377446),(1443,138546988474418),(1445,8389484589),(1450,7969817686545936883848),(1452,119989614136321549866778630),(1453,468429891147571236),(1454,434195),(1455,6715425560588701933620),(1457,8389484645),(1458,38387453524891685003911241),(1459,864790645331632192),(1461,8523849825),(1462,109413689352324),(1463,824256599485087880),(1464,972865490711134341),(1466,328791912003870725),(1471,864791745782644800),(1473,1044961019443748997),(1475,572024229798092847),(1476,982944340424173133789904551940),(1478,120959433629843),(1481,127554959843461),(1484,140200014921903),(1485,68725986951200),(1487,8412688190593211465860),(1493,32945885226412326380421124),(1494,436899746289295377),(1495,999917328065290387),(1497,12550856879),(1498,8560190061397178253444),(1499,104466155495590),(1502,3984960646213118894125),(1503,1144042962843959422),(1506,436896996301938708),(1507,1031443076018151572),(1508,138004078829755),(1510,99517748945029),(1514,1062977070777917636),(1515,125906363785364),(1516,68726255525965),(1517,129208187396260),(1518,972877037260972178),(1519,69827176415279),(1521,55528894341140),(1522,122608365330557),(1523,1044961019913699491),(1524,69822948237350),(1525,3557064729),(1527,572025878663061566),(1528,9777071615334374490116),(1529,54429986775078),(1532,35738087776304),(1533,90716957892709),(1535,815235099330445336),(1536,125907034874022),(1537,15905841277),(1538,81915763957782),(1539,999917878961954963),(1540,247725469846380563),(1543,534855084482293100259620347957),(1545,1053962173263970376),(1547,139103590326435),(1548,1044961021390069924),(1549,1126025815018324131),(1552,128658230165701),(1553,864780199165861952),(1554,139098422247448),(1555,855784545118765200),(1562,7969853718641088053381),(1564,1416248422593385538386665881712020217504333830),(1565,9224403481030305554610),(1566,1139513522276188212),(1567,1148518522240049296),(1572,9334872255943540482113),(1573,12818325536),(1576,1062977070777671843),(1577,436889297707253777),(1581,571991241227755547),(1582,589330793883374830065117896774),(1583,118210990366873),(1585,79792941346134117385961476),(1587,99516876472364),(1588,6308945927),(1592,69825498456123),(1594,9999671349),(1595,99514124288044),(1596,125356808290357),(1597,117656267792451),(1600,3837386685926861209608),(1601,119988322805685195720671236),(1605,1031424381300129846),(1607,572010484829143062),(1608,7969961814379671527572),(1609,1031443075883933894),(1610,436899744678412305),(1612,60480119693379),(1613,3837283095438648811537),(1614,423386199232077855),(1616,139100770697260),(1617,6752080344761529720905),(1618,6752080344761731047497),(1620,1135006622973837436),(1625,1044935730676400291),(1627,59380608049219),(1631,684579032687542296),(1634,3556933651),(1635,995403830282887304),(1637,9334872255943540219967),(1642,3006759),(1644,815240603197677592),(1645,8412688190590057349257),(1646,1130529415317094587),(1650,564561111473924030507882152068),(1651,8412688185092163657860),(1654,1017933926403367090),(1657,91813382119446),(1661,128658229993563),(1662,837764092248031257),(1663,631424986016823653483358371992),(1664,8707894651363879460884),(1665,896319142197739652),(1666,3837283095438648614929),(1668,110513066713241),(1669,102266661806138),(1671,3800484182881995169835),(1675,68726255485005),(1676,68725651382317),(1678,972892981656199315),(1680,1126028564334477490),(1681,9297978736455878959163),(1683,3984965149814423920645),(1685,1135007169977425940),(1686,572011034249224245),(1687,1148520721599053990),(1688,3556974611),(1691,30240126902307),(1694,122605680648262),(1695,3691421721),(1696,15369576621),(1697,71335183677958597983371412),(1698,118210252169363),(1699,1148548761762906291),(1704,35737819275309),(1707,391848905669009433),(1715,563003283963379743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170400d80a91011 0x4d43e082151a5e 0xb24077872b026e 0xe4209bc1570222) (w 0xd24407839d0b2e 0x1841de80a9043a 0x8a600d880900d6 0x202411480a90a81)) (q (w 0x22b43f942298036 0x4de11480d3026e 0x2c2c1a28a2102a9 0x21941bc87f31136) (w 0x12945b581ab02be 0x219c40f875b026e 0x2e0a09bc01b1012 0x4f4488874b0b46))) (q (q (w 0x1fcc1468157021a 0x2a4252815f1356 0x218447d83bd0e76 0x6c4048867026e) (w 0x4de0778bd68153 0xc441ba825b12cd 0x53c3f98641067a 0x43447681570e8e)) (q (w 0x7dc46b81ab0f4a 0x102417384a503b6 0xb0409b886101de 0x202443380a90f82) (w 0xcc40440a98036 0x1f0409bc0a90036 0xef409b873a827b 0x1f02075c0eb0f82)))) (q (q (q (w 0x1d2c216813780ee 0x19b400d880901d6 0x3ae1de873b0152 0x8540f8808116dd) (w 0x2a407580150596 0x55e45087c081d7 0xc0447e855d0cfd 0x2e6408680870552)) (q (w 0x21ac1eb874b187e 0x233c2d28931074e 0x2a40358733007e 0xb3431e874a8453) (w 0x8a41ef8c3f0c5a 0x16943998931007e 0x3ae05480eb00d6 0xb3416584270e95))) (q (q (w 0xfc10e42298c5e 0x30fc49b83df0457 0x22e2114c0a90452 0x8b616087c1055a) (w 0x892127c0eb10c2 0x1d2c12787a50542 0x1ba2127c2cd0596 0x9460548c3f010e)) (q (w 0x218c11c88d70279 0x24f2129c067010e 0x2a461f80670552 0x1d5c264815c84b7) (w 0x50c058867f11da 0x43434d80e50602 0x218c033874b1202 0x2c60548c3f010e))))) (q (q (q (q (w 0x96c058800b04a5 0x9440548c3f01d6 0x1d2c0fb81368163 0x240c14f8b930472) (w 0x21c03382510162 0x2024114824f187e 0x2c6054866d0036 0xce38b80330f81)) (q (w 0x202410a82270e56 0x4f2072c0a90036 0xd242d381378cfa 0x55c3f9413d8162) (w 0x60c69781db11ae 0x60e054839d0596 0x60c3a5872b0279 0xd242d380e5073a))) (q (q (w 0xff401940b18162 0x6c40482a10026 0x20405880390152 0x24bc1c587a50152) (w 0x1e42c440338162 0xeba03cc3f9083e 0x55a072c00b142a 0x39403c81db03ee)) (q (w 0x30fc3f98067053e 0xcc166869b073a 0x2c407580a90f4a 0x1e607388ec8067) (w 0x19c07283f702ba 0x43434d8c3f124e 0x2c407580a9059a 0x39449788ea81cb)))) (q (q (q (w 0x2a461f80870162 0xe2c01c821d026e 0x218411680b101ca 0x8ba019c03301d6) (w 0x24bc11a80398c26 0x2a4019839d0102 0x235c0ab40338162 0x34bc3f98b6f03b6)) (q (w 0x5416582150102 0x572019c0a90066 0x63426388f31286 0x45422f80d1175e) (w 0x522040cc91093e 0x21e08a8061093a 0x874250801f0101 0xb344d48d451922))) (q (q (w 0x244c00d80870f3a 0xcc0738081822a 0x244c00d808112fa 0x1672040c033022a) (w 0x21e0198115131a 0x30d40dd82f70509 0x127c043811516e2 0x6ec0a540a98066)) (q (w 0x7c50f40b180ce 0xa14049813b032a 0x263c10c821d0162 0x45424f80a90ee2) (w 0x202019c0870066 0xcc04383351136 0xd844d287b28103 0x50c0c381d70126)))))) (q (q (q (q (q (w 0xcd404087cb01da 0x1f22043cc3500c2 0x133c33d80a98d0a 0x8bc100892f08ea) (w 0x2c076814304fa 0x18bc0068a2f00c2 0x21c4a1882b0606 0x1f2c52d87b2810f)) (q (w 0x75c51a40e58102 0x23b40c6809306d6 0xe743a940eb81ce 0x50a043c0871226) (w 0x184076836310da 0x85410c875301ca 0x86400d80eb010e 0x2a2072c08705ee))) (q (q (w 0x186c18840a9917a 0x1afc1ba826b0616 0x2a427a81050d96 0x28540a787bb015a) (w 0xba405b80e711da 0x82c19a87390246 0x1ecc040821d05ee 0x6ac03380951286)) (q (w 0x2a604380e51056 0x3ae30f8617061d 0x14e40c74115831e 0x2b408a815102ea) (w 0x3b40a484a70f76 0xba40548753003a 0xcd43db80810246 0x250c3d9821d0416)))) (q (q (q (w 0x854072882b00ce 0x5ac3c4401d810e 0x102c0d485f90bee 0x75c2798b65184e) (w 0x167439c87b70f96 0x15da043c08110fe 0xecc0c486830bea 0xf2054c5910102)) (q (w 0x1f1201ec3ad0402 0x309c053803d137e 0x21c18086290152 0x52425387bb0b22) (w 0x82c03080ed0286 0x20400e859d060a 0xb34180403d8356 0x74484803d0ea6))) (q (q (w 0x20ac6a38c3e803b 0x8bc2d58bfa807b 0xf404a806704b2 0x12142fa84eb09ea) (w 0x26fc1d9820b15ee 0x11e43dd86e910c6 0x7408880f50e72 0x2042c5866d0f8a)) (q (w 0x85405940878b4e 0x129c4b483e30ea6 0xaa411b409580ce 0x2543dd89bf0416) (w 0x740868479007e 0x25603387c50102 0x7408884790dd2 0xf2053c0870102))))) (q (q (q (q (w 0x2c441438475124a 0x18bc3a9806101da 0x20ac61f8219132a 0x11e404380a70126) (w 0x74088810d0102 0x8644318236810f 0x1d4c6528596814f 0x1ac03083bd0f76)) (q (w 0x29e0408479014e 0x2a639f8ca51245 0x296c3d982c906c2 0x74088810d014e) (w 0x29e04080870f96 0x19dc16483350151 0x120452d86190f66 0x1f2c279801d01ea))) (q (q (w 0x1702043c081010e 0x24c0338087012a 0x21e00e8111014e 0x218c0178b830ea5) (w 0x44404385a3012b 0x2c200ec01d021a 0x2602043c01d094a 0x572053c06b0952)) (q (w 0x11c40de81b709be 0x39c22d88ed028e 0xbc3a982cd094a 0x21c2a4801d0c22) (w 0x4443088094810f 0x21e2a48087021a 0x4440db84a516e1 0x152400e8611012a)))) (q (q (q (w 0x1c52043c0870016 0x24743e540958c5e 0x139429187c9007a 0x9f413f809508e2) (w 0x1f14052822f0f26 0x6ec0498219010e 0x742528185029a 0x1ecc33087c8807b)) (q (w 0x1e4c5d984cf09ca 0xf449781f908ee 0x43404387c5001a 0x5340dd80930292) (w 0xf600e84a5030a 0x240c04acbb30659 0x6ec049803d0ea6 0x5240c2814d021a))) (q (q (w 0xf600e84a50036 0x2af204ac01b0129 0x7b412181d919ca 0x24414b82190596) (w 0x1d4c22d8cda8153 0x129404380950152 0xf4030806b003a 0x4440db814680c3)) (q (w 0xf403380610126 0x1bfa01ec01d094a 0xe5410880618db6 0x15c41e685f90bee) (w 0xecc65184f9149a 0x1cbc3e585310b1e 0x19c09a87bb187e 0x204174805100d6))))))) (q (q (q (q (q (q (w 0x70404387c50f6e 0x3b407387530596 0x25041964087807a 0x52c0db80931206) (w 0x74252801b0162 0xf407680e70ea6 0x25404940a9810e 0x1d4c05481111206)) (q (w 0x21c01e80ed01ce 0xfdc3408514812b 0x2d4212807d0012 0x265422684a50552) (w 0x4440998903012a 0x39c3a980870152 0x20423c803d01da 0x24bc23b401d803a))) (q (q (w 0xf6252843d09ca 0xff203ec3bd024d 0x2c7402d40878542 0x29a02dc4a7074a) (w 0x12c2e240958b4e 0x20e415589e8814f 0x126446c40a986ba 0x6c3b940ad8232)) (q (w 0x12e025892a8163 0x1e4c059c4a70811 0x24e43f0804a816b 0x11c423984df0726) (w 0x246c38b88d503b6 0x248417282c10946 0x1dcc3c987ad065e 0xbfa025c799016a)))) (q (q (q (w 0x68c10a82c11896 0x14fc48c40e58ee6 0x3c407280de822b 0x232072c77301d2) (w 0x28c410408d835e 0x26ac4c8851f0672 0x11d425184cf1136 0x1cd4478839308e6)) (q (w 0x23540ed8769140a 0x1e5c0d180e50e2e 0x3963b982c10642 0x12a093c1f5156d) (w 0x1e643c980b501ca 0x2d60ed87168097 0xb043a6821d1119 0xc84531879681cb))) (q (q (w 0x1e4c3cc86850f5e 0x73c652803c826f 0x3bc07282e70102 0xb0431881370ee6) (w 0x12c34287af0f3e 0x237c443403d8f26 0xb0443b82e701de 0xf4072c45708b6)) (q (w 0x2694040403d8f26 0xcf445387730812 0x191432587af0f2e 0xf63c98799007a) (w 0x26bc09bc62701c9 0xb0407782e70c6a 0x129209dc7930a92 0x4ec3b4413d96d6))))) (q (q (q (q (w 0x1e4c16080ef05ce 0xcbc34d8c668277 0x3bc173813b0f5e 0x12c3cf87930582) (w 0x1eba09dc03d0f5a 0x1dcc49081438bda 0x1e6401e87ad0276 0xe4c46a84748297)) (q (w 0x28c09883d101a6 0xde42c8882100aa 0xd1c1a281a30e7e 0x133c39a88a7066a) (w 0x1dcc0a582c113ea 0x1e7c01e87ad0276 0xf63cc87930096 0xacc15a80291755))) (q (q (w 0xa616c8b5b1642 0xe7404585470155 0xcca025c011043a 0xf4031803d05aa) (w 0x2f542198c20807b 0x842055c5a308b2 0x4ee2b8857504ee 0x52e13c827106e1)) (q (w 0x17f20abc49915fd 0x1a3c520415d8296 0x14b44b7871308b2 0x16841d184a710fa) (w 0x5d64ea879682d7 0x1dca058c7eb0161 0x38406e80d90e36 0x197430d82db01a6)))) (q (q (q (w 0x306a0c1c79b0e6a 0x2c401e41878596 0x1dca058c03d0af2 0xf400d831d19fa) (w 0x2a2058c0b10f5a 0x1e5a054c21d035e 0xc9c3d6831913da 0xf601e80b10f26)) (q (w 0x2c63c98769140d 0x30220c4c89f0f25 0x18e437d418d8576 0x290c45041958c6e) (w 0x6ee2448772836f 0x2c1c06980ef0311 0x1a0a0c4c03d0f2a 0x31d43ca41bd80e2))) (q (q (w 0x289415141d7807a 0xecc0c186cf0b5a 0x6243d2879b0b22 0x1d9c52041838a92) (w 0x129423b88ff0752 0x4424a87af16d6 0xf0c1de81d70306 0x28f20c1c7ad0312)) (q (w 0x7e600081d7894a 0x89e077803d0f2a 0x1524161876905cd 0x279c1a7422981de) (w 0xecc2c885490f36 0x8a43cb863b0bda 0x1e4c11387af092a 0x6241de87a50306)))))) (q (q (q (q (q (w 0x75a0c1c7ad0786 0x3320ebc0ef0786 0x76c2bd42278c56 0x14bc1d585590e4a) (w 0x11d43188a410726 0x3bc113860b080a 0x1e5c16186510f52 0x1cd4345879912ee)) (q (w 0x89e3c9803d0f2a 0x116423a8bcd075d 0x1e5c161822707ee 0x1cd4345879912ee) (w 0x3bc1de803d0f2a 0x8436f42278f26 0xf344ad87090b9e 0x11d41c985590aaa))) (q (q (w 0x83c106857111aa 0x89c29889bf0766 0x1e543cd873503ae 0x6243d283c3007a) (w 0x60c3d485930f5a 0x1eba0ebc79301de 0x1e4c07781d703f2 0x1e941e1803d0f2a)) (q (w 0x153c42d41d78312 0x164c31a896116c6 0x2fc463141f983c2 0xe4c06683b301b2) (w 0x1e6c252893f08ee 0x34c1e183bd0246 0x1ebc0f0889f004a 0xabc2c982d903f2)))) (q (q (q (w 0x1eb40c187a903ae 0xf43ca81890f4a 0x3640f540cd8e6a 0x2d8c31c80250e1e) (w 0xb640f080cd02c2 0x1ea40eb82af113e 0x1e6c39a87ad0306 0x18c066c03d0f2a)) (q (w 0x1e64452879682c3 0x1e5429b83270642 0x5843c980cd007a 0x1c940e989fc819b) (w 0x33fc00f875f019e 0xf0c255850d099a 0x11641d6803d019a 0x12e43cc40cf8c9e))) (q (q (w 0xf43ca81619aae 0x241c40b81838f2e 0x62606687730a7e 0x13340c481590305) (w 0x1e9432784590a0e 0x3343b988ff0932 0x33e1d688ff019e 0x1e9427580ff1681)) (q (w 0x7c3928b030192 0x1dcc1e180490a7e 0x116401e8795019a 0xb1416d87928307) (w 0x18c415680cb0e4a 0x33c069846b0306 0x32e22c83ad0c9e 0x33e01e89c10f29))))) (q (q (q (q (w 0xf340e4805301ed 0x53c1d8831512b6 0x9dc27584cd092e 0x19d433b80f50ad6) (w 0x19043cd82f117d2 0x1e541a580cf0f4a 0x214c3cb8183807a 0x1d20c4c2ad0c52)) (q (w 0x125c00f80490022 0x33c07a84eb0f4a 0xadc1a5895511ca 0x3343b986350786) (w 0x19ca03ac03d0f2a 0x13ac32f865d11ea 0x18c429f81591466 0x18d403a87971792))) (q (q (w 0x62425685490f36 0xeb422c80cb0f5e 0x1d606687730726 0x60a0c4cd3f1941) (w 0x13140c48797056e 0xf43ca80750f5a 0x11641c980cd0ee6 0x1e4a03ac0cb0f5e)) (q (w 0x1e5418c80cb9a7e 0x1d46104183807a 0x60c4ee879880eb 0x3343b9803d0f2a) (w 0x62615789b88307 0x72629f82cf0c61 0x1e4c3f586850f59 0x74c161888683a7)))) (q (q (q (w 0x11d432881570392 0x12e406a879883a7 0x1dcc07481270d0a 0x1e5206ac03d019a) (w 0x3543c9803d0312 0x11bc23a81d30956 0x35606687730786 0x32e01e80cb0f29)) (q (w 0x32c40385e50ac9 0x18ac22d84591482 0x1dcc0c187af01aa 0x582065c075019a) (w 0x1e9401e879513aa 0x3343b989d302ae 0x1e5c3d6863b00ea 0x1eb206ac6850196))) (q (q (w 0xc9c3cc412793aa 0x1e4a0b0c12714c6 0x55c093816100c6 0x1ebc1a580cf0f4a) (w 0x32c3cb82b701aa 0x1e54066877300ea 0x15bc1dc4075807a 0x292c1e883cb00aa)) (q (w 0x32e13b85930e12 0x14e029805501ed 0x1eba067c5790f31 0x173c37f40d58912) (w 0x2a9a093cb2f0cb6 0x32e4728be90196 0xf43ca88a50a6d 0x60e077821282c3)))))))) (q (q (q (q (q (q (q (w 0xf43ca873512ed 0x20820b0c1610f5a 0x8c0984189975a 0x602011c39b004e) (w 0x9e07d8c5b09ee 0x1e5c07dc0631941 0x1e220b0c1610303 0xd0417841d38bee)) (q (w 0x7e62d985b083af 0x1e7c107c4a31185 0x89e20184df00ea 0x159c0ed89c30161) (w 0xf43ca85a10746 0x91415140b18a92 0x197c33186370356 0x2c43cf8075099e))) (q (q (w 0x15240b087ad0f36 0x1d611384ad0806 0x1d4058c5c70e1d 0x1d60b087ad044e) (w 0x43d7816b0375 0x5843d688590f4a 0xa8a0b5c03d0f2a 0x1b3c4e986630c6e)) (q (w 0x16844b78a41080e 0x1e6c1d1816b099e 0x5843d680750a92 0xa8c20384e882d7) (w 0x198c32f85af0c72 0x1eb403a85490f36 0x3520ddc4cf02c2 0x3343b988ab0686)))) (q (q (q (w 0x1e540b5879f0376 0x3560b087ad007a 0x35427185d91481 0x138c520896d00ea) (w 0x1d61d180d500ea 0x21f4463862b06b5 0x1d606a84a500ea 0x33426789f50285)) (q (w 0x5843d680750f3e 0x1264238407581aa 0xd0c0a1416b88ae 0x35403a8773114e) (w 0x215203ac03d0f2a 0x198c1bc840d0146 0x17b426d81ab0a3e 0x1e84367879b0786))) (q (q (w 0x3560b087ad00ea 0x17b426d81891355 0x17b20a1c341067e 0x3543cf81431136) (w 0x1e540b087ad0e6a 0x6643c440d5807a 0xdcc5c384dd013e 0x18d446d89f50fb2)) (q (w 0x1e8406a87af0686 0x1e543cd87350d9e 0x1d40b087ad007a 0x35622b8c0e80eb) (w 0x253c2a789750df5 0x17242e782d913ea 0x1cd40a1c63512c2 0xf43ca82af0f36))))) (q (q (q (q (w 0x6264ed89b882c3 0x1e7c06680dd0ee5 0x76c26781890746 0x227c2e382d913ea) (w 0xabc0b087a912c2 0x602066c03d0f2a 0xabc3cd87351486 0xb6444f80cd0f5a)) (q (w 0xf601e8795055e 0x1e6401e868b0f5d 0x5d43d6403d80ea 0x1d43cc83270632) (w 0x33a01ec03d0f26 0x239201ec03d00ea 0xd2c320830f14ce 0xd4c0134075856e))) (q (q (w 0x86c4f04027833a 0x33e22b84aa819b 0x8ba0b0c8cd092d 0x33c23b41758436) (w 0x1ab43e040cf88ea 0x18c3da41818f62 0x6760f881148313 0x14410a803903a1)) (q (w 0xe63bd81a50262 0x13ac02883d50469 0x4c41ac81d501ea 0x115c11d895511ca) (w 0x1f3c000834b1012 0x14dc32081a50072 0xb8c3bd879d14ee 0x3bc07480f116ce)))) (q (q (q (w 0x18c3da83b701a6 0xe4c01380ca8073 0x2c1c40184750ef6 0x440489cf08ae) (w 0x1c5a013c7ff0e8a 0xb1422b8631039e 0x87c232807c8197 0x39423a407d86b2)) (q (w 0x1f448b83930377 0x19042a48ab90bea 0x32c40480270f9e 0x32e01387cf016a) (w 0x11d4318859314a1 0x73e4e784571006 0x152448b85190ab5 0x11d42278a8a83a3))) (q (q (w 0x1aac39481d10726 0xb043a288030352 0x14bc46841d19012 0xe4c1d285590f3a) (w 0x2f7c19a81d10376 0x13cc53489451572 0xb0432081cf1012 0x15b20ddc0270f9e)) (q (w 0x163440180e507b2 0x2d406581bb0b26 0x29dc29b80270f9e 0x18c3da83b70072) (w 0x30ea013c6650cd2 0x200201cc45700ea 0xeb401c82c5058e 0x1ab4404845708ea)))))) (q (q (q (q (q (w 0x29dc29b8bd70f9e 0x305c3ce403985aa 0xedc01c80e901e2 0x20340c486650cd2) (w 0x78c16c4027804e 0x217c32e8c830c36 0x1d624c89ee8073 0x4ec63186b30db1)) (q (w 0x32e13a8210816b 0x1564072c26106f1 0x62629885930aaa 0x6220ddc27915f5) (w 0x5f435041898356 0x1b6422980830906 0x9dc023813b0d2a 0x7e2041c3b30ae2))) (q (q (w 0x1aec34e82b908a6 0x11c0418883015e 0xecc2b8827713ce 0x14741e2813a839f) (w 0x14720e8c17f0682 0x2eb421f81d5895e 0x1c8c3c685fc8437 0x188c0e58a4c844f)) (q (w 0x147425984b1078a 0x14c427881d10a36 0x72c09d41d18b26 0x12c41e28623149a) (w 0x19bc1a1851b0a3a 0x1b5c0e887270ce2 0xfbc2988047044e 0xdcc0e8c5930436)))) (q (q (q (w 0xae4108421b8312 0x75428f41cb8396 0x89e1e2857083ab 0x140a114cc3d0f99) (w 0xf1410d851d0ce2 0x62452689bf0ae6 0xa3c35587190356 0x164c02389ab0522)) (q (w 0x3140b1421b8a62 0xf142b881f9017e 0x73c1a185030a3a 0x77c12f82110d3e) (w 0xe543c485cb12ce 0x86c0e586ab0e32 0x1a9c36b86bb0356 0xe644d5828f0522))) (q (q (w 0x164c02381890706 0x74411340c58a62 0x72e2c9853103aa 0x2f405f81f90e19) (w 0x84434a81630daa 0x25c205ec1df04be 0x259c2e5870d0e42 0xf145268571017a)) (q (w 0x2b6c0bf81770a3a 0x14c40e580c51616 0x6241cc83950706 0x26ac14781ab0b26) (w 0x31611487e2817b 0x265a05ec0bd1135 0x174c38641638b26 0xcc3be41778b96))))) (q (q (q (q (w 0x12643c341898fa2 0x265466c8b3e8397 0x7941cb41cf8582 0x1e443ba878d03a3) (w 0x115c4648509039e 0x62401987870396 0x1e420e7c33505d2 0x86e3bb83430bda)) (q (w 0x89e59983431401 0x247419e81d10189 0x89c0c487e50f1a 0x74624f89848313) (w 0xcdc3e084b50fe5 0x7443ed84a51666 0x7c0e7821b0312 0x3d460284708313))) (q (q (w 0x115c46488d90a42 0x2f41e1801f0932 0x74624c88c8839f 0x1f0210dc0bd0bd9) (w 0x21943f983210bbe 0x86c433891d067a 0xa440c481cf103e 0x11c0b1837906e6)) (q (w 0x2f429885930786 0x1f8c3388ca28313 0x260c2f6853710f6 0x14c41d98571017a) (w 0x73e2c983730312 0x77c1308cb70105 0x164c1bc8291039e 0x14c40c48163137e)))) (q (q (q (w 0x18fc1a3867682c7 0x172c0bb85fd09f6 0x11c2b88967107a 0xa3c1d985310b26) (w 0x1c0438587030706 0x62605e83950886 0x5dc56184510d41 0xe541c186af0d62)) (q (w 0x3f43c441cf8b96 0xecc350848508a2 0x1c8427d817681fb 0x3f450b815d0e4e) (w 0xf3c2e581cf00ae 0x164c023857112ce 0xe0c14783b30a62 0x23c40c48399072a))) (q (q (w 0x15c07c848282bb 0x15e02086b10d3e 0x1e9c02b8ac30d41 0x1041ca83830766) (w 0x1a7c08186a680af 0xecc350848508a6 0xbc41a086a681f3 0x1884229847b0d3e)) (q (w 0x7e417584828313 0x10402b80f90312 0x26fc04183b30ae2 0x1062c985310706) (w 0x5fc0be8ad50e05 0xf3c41e80f90886 0xe0c1ca80830082 0x164c02389bf0766))))))) (q (q (q (q (q (q (w 0x77c13085550a62 0x164c147815d03ce 0x31e2020c0bd0a62 0x115c03a4057936a) (w 0x20e194803c80eb 0xa0c12582810139 0x57618d803c81f3 0x160c57482d10ea5)) (q (w 0x16020bec4570ca2 0xf20c4c647043a 0x17ec35d41cf9436 0xd2c4ac421b97be) (w 0x197c3e44227856e 0x199c26b8d188453 0x8d659a8d51045b 0x8ee3e285930f75))) (q (q (w 0x5bc15d86c90f05 0x1f1c10582f505de 0x1ce41b883730c22 0x5f2121c0490a92) (w 0x6f4243848b12d6 0xcd40248651092a 0x1efc3e587c10486 0x1ed439c830d0f66)) (q (w 0x55a0bec1230f6e 0x15541c98395015e 0x198c30b8639099e 0x1ce42e885930cba) (w 0x1ed45a587c10f6e 0x5f4244877482af 0x195c3db87bf0f96 0x1f143da82e904aa)))) (q (q (q (w 0x208a0abc7bb02ae 0xdcc53985d5095e 0x25844f288db13ea 0x28ea0bec3430c6a) (w 0x5f43e587c1003e 0x1ce43da87b702ae 0x55c59a822c82af 0x1ed46a887b70e72)) (q (w 0x18e433385ec82af 0x198c11487cb0baa 0x195c3db873913ea 0x21643e242299aa2) (w 0x17b43e5422d8ba2 0x133c11689610487 0x55c11484d10452 0x1edc39c87c11aa2))) (q (q (w 0x28404c41578f6a 0x8d41a182428133 0x28639c87b70f6a 0x1b3c2e684370dfd) (w 0xdc41488b4b0d56 0x5cc0b788808453 0x354405083730452 0x1edc39c87b502ae)) (q (w 0x55e27a8c9c8143 0x20220b7c6010e7d 0x24f40a241738766 0x7ee0fd803c828b) (w 0xe32116c3590721 0x90e00c800f002e 0x5ac22281330011 0x743d840098d6e))))) (q (q (q (q (w 0x92e2f3803c8267 0x1c5c3ac801f02c1 0x159c66c8c210746 0xfcc2d18c170a7a) (w 0x1e1c22b81ff0a02 0x14dc33b84eb128a 0xc843bc8641067a 0x18c3ba41618bc6)) (q (w 0xa440aa416182c2 0xc841918775007a 0xdcc1a2833d0ef2 0x1cc43be83791616) (w 0x1822127c7910356 0xcf45fc82b70522 0x314466c8bd684a3 0x22440af85c70eea))) (q (q (w 0x1cc412887770b46 0x30943c7891d0f16 0x8542d18bb484a3 0x2f5c0788cd9022a) (w 0x128c43e411583fe 0x2f6c67d884a84a7 0xacc16f81db03c6 0x11c459380d3056a)) (q (w 0x1b342e6425988de 0x2b3c1a380c3020a 0xecc4f286a1090a 0x72c1de873b0182) (w 0x94c3c082590932 0x2ac2d181150eea 0x197c26787310efa 0x24743c58b4b0c6a)))) (q (q (q (w 0x1e3c4b085d50b8e 0x1de416482e9184a 0x5f43bb40c184a2 0x1e3c398877d0182) (w 0x16b43c040c1984a 0x13fc082cd410856 0x17242d5878b0ce6 0x69c35587890e32)) (q (w 0xf4398877d0332 0x258420a85c70182 0x1e3c31a865f09aa 0x72c5844115984a) (w 0x414339801f0f0e 0xa8c47a8d410856 0xf431a877d0f16 0x4164b084150b8e))) (q (q (w 0xcf40828935197d 0x13544b0811506e6 0x1e3c06086350cbe 0x3063be8731184a) (w 0x18d45c383450fb1 0x1e3c3be80c1020b 0x20141bc40c1984a 0x41431a860f10de)) (q (w 0x18d44e980c0822b 0x176c2f4816482fb 0x93c0b0878a8333 0x5f43c780c10cda) (w 0x586101803c8183 0xa20bec1af0a85 0x69e2c680bd03ca 0x5ba0e5c26b1041)))))) (q (q (q (q (q (w 0xcac01e40a98152 0x80e060877a82df 0x1c1a127c20b0249 0x109c0bd42518d56) (w 0xc9401e417b8c56 0xe141c4857484a7 0x96e04087ce84b3 0x6bc04689691081)) (q (w 0x9ae34683bb00d6 0x222a13ac5a505e5 0xe2048c091036a 0x77406b87a30b9a) (w 0xabc16c8b3505b6 0x6d60ff885c81af 0x77622b849d181d 0x283a13bc31f0079))) (q (q (w 0x320c0ca42798566 0xec4363427b8baa 0x7dc01e427f967a 0xa06150803c83ef) (w 0xf2132c2650079 0x17bc01e41ed83da 0xa1e2f5803c850b 0xcba145c2550661)) (q (w 0x954104429584aa 0xa5e2f8803c8413 0xf2133c2670079 0x91c01e429f8bc2) (w 0xa8612a8900848f 0xf2154c9290079 0x95414142bb9266 0xb3e51b803c8507)))) (q (q (q (w 0xf2168c5dd0079 0x170c01e42dd94ae 0xb9660c803c85c7 0xf2175caf10079) (w 0x350401e42f19a12 0xbd6344803c85e7 0xf217bc9c50079 0x95433d42f9923e)) (q (w 0xc26496803c85f7 0xf2185c2550be5 0x152c01e430d8afe 0xc6e39b803c862b) (w 0xf218fc5990079 0x22d401e43238856 0x816102803c864b 0xf2043c0870079))) (q (q (w 0x95407c40a5814a 0xf6112803c81f3 0x3362112c38f173d 0x37c3bf425581de) (w 0x3e00b800f0653 0x159200bc07b04cd 0x2f6a03dc161050a 0x6400742858b46)) (q (w 0x6605f86c0801f 0x158a05fc145046d 0x40c0eb41458716 0x2b1c01b87128207) (w 0x73e12581cf0abe 0x6563ee8bd90329 0x93a0ebc9f30ac5 0x2c940ca424f8bea))))) (q (q (q (q (w 0x17941d041959a62 0x22fc4b78bbf007e 0x16841d18c93041e 0x8ca195c4a30892) (w 0x14414083e30456 0xb7c09881db03ca 0x112406e889f0fca 0x8ae19588750946)) (q (w 0x1bc41da88c50ae9 0x7a40f2869d0502 0x34c401481db03c2 0x11e41c0858d0a62) (w 0xcac43a85a70456 0x8ae419876f0786 0x9bc149809b138d 0x1b8c0f2837906e6))) (q (q (w 0x20cc3b78d3116b2 0x204c0ae80568657 0x2fac2a481e50656 0x2a1402a88208657) (w 0x374196c26f0262 0x22b40ae87fc865f 0xcbc1b9433181ba 0x1dbc198881306f2)) (q (w 0x2a12197c22b108a 0x34dc3de433181ba 0xcc4419876f0c92 0xa44147837316ea) (w 0x20cc3b783790aa6 0x8ae197822b108a 0x76c09880510a1d 0xcac43a82a705be)))) (q (q (q (w 0x8ae06e822b1026 0x2d2c641827b0f85 0xc743fe40398072 0x10c4409432b936a) (w 0x20cc3b780dd0656 0x320c1aa432b8456 0x1fac43d432f9696 0x8ae500822b0656)) (q (w 0x15e4409432b8346 0x8ae11581a50656 0x1ac046868d1081 0x115c4bd408d835e) (w 0x3c406f8cd88657 0x140206fc0ef01d2 0xef440743318496 0xce64a586a68667))) (q (q (w 0x251a1a7c19b1041 0x7dc38b4353904a 0x2a2401c435581de 0xb1460d435d9a62) (w 0xd8e158814286c3 0x6c1bac22b0f21 0x19c089437d8fca 0x44e4de814d028e)) (q (w 0x51e08588690f95 0x11c403b894d0c39 0x19742e384a5147e 0xef439d865f099e) (w 0x1f2c0198479108a 0x51c43a863b0216 0x21ec3f2801b1026 0x21ec0a3887511f6))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc08940778fca 0x1dc3fe87e50952 0x3d40e2438d81a6 0xcc25281131282) (w 0x1ff402580970096 0xe3442280d300ee 0x1de08587cb0fca 0x1dc0e2c86910e9)) (q (w 0x1de08587cb10f6 0x16b409d8acf00c1 0x21d402580970766 0x19743fe8415028e) (w 0x186c30f82b30562 0x20cc42282db13e2 0x1f2c3f2803310f6 0x1f92019c0770216))) (q (q (w 0x21ec0e2803311f6 0x1bf41ba810b0f96 0x11e404081888067 0x1fe2025c73b077a) (w 0x69c07d4077866a 0x21ec47d81c4812f 0x1e4408587cb04c6 0x95a09dc7e50456)) (q (w 0x136c31b824504de 0x274c0d589ab1136 0x1e44040813b108a 0x1f94419876f0456) (w 0x21ec019837d1026 0x56c00b403384c6 0xe4171824b05ca 0x8c4033820b031a)))) (q (q (q (w 0xba41538b830472 0x168c16d8025166a 0xcc15782d903b6 0x20cc3b7810b0f96) (w 0x21a432b851710ea 0x5e0a0810b0f96 0x116c570413b8dfa 0x5061d1835b01ce)) (q (w 0x51e09d814710f5 0xa142e386eb1a85 0x34c06c84a50e36 0xb6444f81db004a) (w 0xcc15788330ede 0x1f2c09d887b002e 0x51c43a85a30216 0x14c4407401786ea))) (q (q (w 0x11741f040258a5e 0x169c29d83bb011a 0x2f1a019c4a100d6 0x1f22046c4570936) (w 0x155a050c7b10142 0x1f5a085c5330b96 0xc4415f8555047e 0x1d640a7830f01d6)) (q (w 0x12b411e867709d6 0xac34f40eb8c82 0x1a015c2bf057a 0x25fa09dc31d1142) (w 0x854589414789c6 0x6360db88ac8313 0x1f8a0dbc2c919d9 0x14020e2c8650002))))) (q (q (q (q (w 0x464255422b912a 0x3442358c06847b 0x46422b84c90986 0x14fc0fa891481a3) (w 0x9162e585b683eb 0x11c2128c2510881 0x95e22c84a509be 0x9aa131c62905fd)) (q (w 0xd4c3c6426b894e 0x17b400b810513ca 0x298459281eb095e 0x14d469881e905ae) (w 0x19744a882b316c6 0x7ae4d98beb0c36 0x9bc15ec09b1041 0x229c1bc8131150a))) (q (q (w 0x1d2415fc0dd0346 0x6520f5c53503d6 0x6560f581b114fe 0x147409784391419) (w 0xeec1e084eb01ea 0x126c22b81af0832 0xf4c584851c8623 0x169c30a82330872)) (q (w 0x76c2fa820b0b8e 0x23c464c82590aaa 0xe0c24d83110b1a 0x335410843118712) (w 0x163464c825912e2 0x1d92108c3ed000a 0x1f4410881bd0c52 0x221400b80f509d6)))) (q (q (q (w 0x207c63d848308fe 0x6f619a8387070a 0x2d1c537865906ad 0x256c5ad855505ae) (w 0xc4440a8593065a 0xa341378535037a 0x7ac45581b106f2 0x1d241c1838907d6)) (q (w 0x65632b8195070a 0x90c347862b028d 0x11242d08c9312de 0x6f610784a30746) (w 0x52c4af87050885 0x326412c83cd0796 0x76c115859112b6 0xb6c16f889f0c36))) (q (q (w 0x20541f38383070a 0x6544138921037a 0xce4410414b81ba 0x7ae1648764832b) (w 0x197c34f84b1038d 0xa8c2eb86390e3a 0x83e2f68016838f 0xae2053c247014d)) (q (w 0x8461778bf31a4e 0x229c1a381951181 0x5c49085ec832b 0xa041a4803c848f) (w 0x9665c48782807b 0x1cf215cc685002d 0x116021804513a2 0x212a16bc3f90d1d)))))) (q (q (q (q (q (w 0x3a177c0e101b2 0xaf214bc297053e 0x2f8c0988a8514c2 0x68c06e88a704de) (w 0x177a14fc1a306f2 0xaf614f88270ec6 0xa4414782af149d 0xde445382db0aa6)) (q (w 0xaf4188c1a301ba 0xaf614f88270ec6 0xa7c15e8763057d 0x46c2858490853f) (w 0xaf626785508237 0x340416d85c705f9 0x21f4424862b01a6 0xafe15e829f0946))) (q (q (w 0xbf631584670ac9 0x3242ef8507002d 0x234c29f8c3b0716 0x52c17e8a2708de) (w 0xb7c0ed82ad0ea2 0xb6c30d865d0b8e 0xafc45687ed19ba 0x87a064c2bd053e)) (q (w 0x15142e2820b145a 0x304c2c5838f0492 0x23fc2b083a9075a 0x32449f847708e2) (w 0x187c15e829f19ba 0xb7c0ed88ad0fda 0x171c15f889f0faa 0x32616d861b0cba)))) (q (q (q (w 0x87e31584630ac9 0x5644168a031465 0xeb429f8c3b0716 0xaf440d847511a6) (w 0x22b43f68621055a 0x87c15f84991076 0x186c32e85c70192 0xa7c16f81db05b6)) (q (w 0x87c2358a06843f 0x186c32e85c70192 0xb7c0ed829f05b6 0xcb41b940c981ba) (w 0xb7c1308a610192 0x37416d861b0cba 0x87c0d6834e843f 0x187c53082610a9a))) (q (q (w 0x76c11585910cba 0x37416d861b05be 0x192210fc0c9053e 0x6b40cd81bb032a) (w 0x164410f837906e2 0x186c30f81db0456 0xb6c45682df113e 0xa7c06480dd14c2)) (q (w 0x5a064c7eb0296 0x177c188414b9456 0x324031876b105e 0x4c4010813e832b) (w 0x65469882df05b6 0xa7c2a480dd0346 0x324031882f0ed6 0x48c14b82048043))))) (q (q (q (q (w 0x4fe0bd81408193 0x1cfa0a0c5371021 0x3c433e417b8582 0x66e1a4860c832b) (w 0xba102c5a30da5 0x194c053402f8b46 0x87e32a88a2814f 0x19d2115c45b1a39)) (q (w 0x168c4c342498c6a 0x2ae31780aa853f 0x226202dc05f00b5 0x190c122405f8706) (w 0xaf646a8b3e848b 0x62a020c2910081 0xd4457c418b8042 0x34616680d0857f))) (q (q (w 0x22126c5310499 0xfd410d4009894a 0x3f663480fc8437 0x5a166c651002d) (w 0x193c00b42fd8c9a 0xcb634580168623 0x5a19cc365002d 0x143400b407180e2)) (q (w 0xd461b48016869f 0x5a1a9c367002d 0x19b428940178d06 0xd6e336836a86af) (w 0x20221b2c66d0a2d 0x64c1ab4367891e 0x23fa1abc4930327 0x1c44d8436989be)))) (q (q (q (w 0x2d5413e830486d7 0x1ac175822f0222 0x2dba13ec215094e 0x2dfc1a68913026a) (w 0xbae611821501da 0x644036808906b5 0x3413b822f05fe 0x3cc036c2cb042a)) (q (w 0x3400a82eb0502 0x25843e4400d869a 0x15242b085c7151e 0x132a00ac1f10a7e) (w 0x92433987c10686 0x3ce3e4863513d6 0xd9426f85271465 0x14bc07985f50c2a))) (q (q (w 0x1eec00f838b02b2 0xbcc1d685610392 0xdb417a824b0502 0xbdc52484590caa) (w 0x7ec19881fb05ca 0x74c42b40f381f6 0x6ac205828f0522 0x13ac29b89ab1616)) (q (w 0x74e25681590eb2 0x15241d68a8f0acd 0x184400a81d30402 0x562a487b70e72) (w 0x214c0db8ae90301 0x275c276803b08b2 0x54024864b0a6e 0xee44d8536802b))))))) (q (q (q (q (q (q (w 0x5dc58241d38686 0x314c06986bb08ea 0xd143b280f50256 0x6c44558335068e) (w 0x1ce424c849d0eea 0x74255435b8f6e 0x2f40db852f06b6 0x2b4c3d882c90a6e)) (q (w 0x543e281d30476 0x116425683f70f76 0x5dc557401589c2 0x1a0dbc6bb0f12) (w 0xe5420b41d3863a 0x1ce2e984d900e6 0x64e19581930831 0x2121acc3591431))) (q (q (w 0x189418882fd0486 0xdd602488ba85fb 0x2722007c00f148d 0xdf607788d501c6) (w 0x1ac0c1819b1379 0xe3633c820e8337 0x7621c8c3490a51 0x22ec07780df023a)) (q (w 0x47624c845708e6 0x1a844f5867106e1 0x76629880410f4e 0x2ef4432811d0f91) (w 0x77c1c9839503b2 0x259c126855503b6 0x1dac1c8801f0a62 0x14dc42185930b52)))) (q (q (q (w 0x1f8c0d08202823b 0x11cc45d80d301de 0x17e41c9849908ae 0x15cc2aa8865078e) (w 0x20bc29889bf149a 0x5c435d41a18b26 0xdc41b98ae3051e 0x6820ecc3430422)) (q (w 0x259c12687c903be 0x7643f182e1177a 0x1dac408811d0416 0x14dc4218593105e) (w 0xb4410785c70af2 0x16e42dd842110e6 0x137c1c68a930b7a 0x1f8a08ec5370846))) (q (q (w 0x66c17087c91666 0x16344d1419b8a6e 0x1ac1f283930336 0x128c22484231526) (w 0xb4421088730b4e 0xe3429b85c709be 0x2ec34f411d823a 0x97c353816702d2)) (q (w 0x79c1a283470522 0x259c1b9837903be 0xb8456887e28177 0x47410181a30176) (w 0xb4443985791022 0x1dac41784211526 0x108c10784df071a 0x47626785370b8e))))) (q (q (q (q (w 0x59e08e852b0c29 0xb843f183431126 0x137c549835f0692 0x20420b4c53709c6) (w 0x83c29b81690af2 0x3bc25281b482d3 0x2e0058ce68337 0xf743e98031081d)) (q (w 0xb0416182c508e6 0x3bc2528bdd0c5e 0x76c47881688343 0x15ec46384730726) (w 0x129407781a108b6 0x66c43941698a6e 0x1f8a0b4c53702d2 0x66e19a834302f6))) (q (q (w 0x65c0d181830f1d 0x6d60cd83730343 0x8a0ecc1ef1965 0x8e47889670ba6) (w 0x76406f871703b6 0x1bbc2d380b30f1e 0x1f8c3fd82770f06 0xd1c1a1833d051a)) (q (w 0x6d40d0837306f2 0x68643983c30ed6 0x4c409581c100a5 0x1e3a029c0d301be) (w 0x7061b981b58346 0x32a44d28a350ff5 0x3bc38b84090102 0x16d468782408423)))) (q (q (q (w 0x89c5538697041a 0x6ac252424197d2 0x9043fd82c3057a 0x1a9c35d86d70dba) (w 0x8443f182bf02e2 0x65c04f81c101de 0x210c439876b06e6 0x58c63b41718342)) (q (w 0xd0c19e819b06de 0x684421887302e2 0x2f40b481b482c7 0xcf40cd87fb04ee) (w 0x210c0b1837906e2 0x9420b1c8730342 0x226c509828f068e 0x227439f41699356))) (q (q (w 0x22aa0b8c5370582 0x19a4238419b9996 0x80c25380ef11aa 0x5c40cdc36d0336) (w 0x66c29b41718a6e 0x2fec38b419b82c6 0x1aec58f80df02ee 0xa3414885a703b2)) (q (w 0x1fdc3a087e906f2 0x226c1a28347067a 0x2cc06083210362 0x14dc0b8819b02de) (w 0x2f429b417182c6 0x1cfc19087ed0fee 0xcf419a816f0582 0x5c40b182d5018a)))))) (q (q (q (q (q (w 0x58a062c33d0686 0x226a062c0c50076 0x29ac003416387ba 0x58c040801d09e6) (w 0x1f140af87f682c7 0x1f7a0b1c0c502c6 0x1d8c04081719312 0x3143e28479104e)) (q (w 0x215c61c873e82ef 0x102c19a83451426 0x1d8c0d5889b1356 0x43ef84f3104e) (w 0xb243ef419b9616 0x5dc43080010336 0xd140aa417782c6 0x31a4585889b1426))) (q (q (w 0x11e4279837918f6 0x66e04081558356 0x5540cd83fb0fb5 0x66c04b826a8337) (w 0x55456880810e7a 0x2045af80978356 0x4099415588f2 0x5dc04b81550f82)) (q (w 0x3ea04bc0c502c6 0x13cc28e840b02d2 0x8439c81b10f82 0x23c4072855482ab) (w 0x3d4195858d0a62 0x2bfc06983930256 0x20da072c49b139e 0x2ec2d480a30ba6)))) (q (q (q (w 0x59458f89ab1136 0x139c270851f0326 0x6c41b680e5099e 0x1edc1e1815501f6) (w 0x1eca05dc0210e72 0x1f1405d80e59032 0x25c06080210362 0x1ec204bc537018a)) (q (w 0x2ee19a834303d6 0x8b4273835b144d 0x2ba40b281190a5e 0x5416482e10eca) (w 0xd0c3d987b10c96 0x2f444d8c71066a 0x6ac58f845706da 0x1eca060c7bb0a6e))) (q (q (w 0x14dc06080fb18e2 0x215c1a48af28183 0x2f44d58b0b051a 0x147420580fb0872) (w 0x1ce43db81ab0352 0x13cc52d87b30a6e 0x14dc3dd80c10f82 0x1ecc19e80ea8183)) (q (w 0x171c1438199002a 0x1f1439c87bb0182 0xdb404b80630476 0x27c0e54097818a) (w 0xdc40b688b912b2 0xac4320833d1032 0x3ae0af87c88183 0x40c15f8b331041))))) (q (q (q (q (w 0x27c00987e3055e 0x1dac1b98371051a 0x210c019886500d6 0xdb4010878f0b26) (w 0x1cfa019c7c90b1a 0xcd41a187e30592 0x1fec2c680330207 0x19c009403381d6)) (q (w 0xdc4146821d0116 0x328c27e882082ab 0x9f430340418082 0xa410981db03ca) (w 0x14c42a680411086 0x65c04f8a3502aa 0x3ac3fd837306e2 0xcc4c487e30102))) (q (q (w 0x843c7876b105e 0x16c04940418f92 0xb3c30387d3030a 0x76c0f28a15014a) (w 0x210c01484a700d6 0x19c44f5405b8ed6 0x14c401f805b1946 0x20423c80410206)) (q (w 0x1fec01989890fc6 0x1f24010878f01d6 0x25c3b5882f10e6 0x3344584033818a) (w 0x7cc42887fa8083 0x16e00d878f136a 0x25e40480210f81 0x1ecc453833d041d)))) (q (q (q (w 0x1f243d989d50042 0x2cec28140a58042 0x1e2438886e50136 0x3365b18bd90e1a) (w 0x83c01089210f91 0x229c16487b10686 0x25da052c021014a 0xed44dd40eb8e72)) (q (w 0x5561a182b88207 0xb243d880a5114e 0x298c15c415f8042 0x840af87b3014a) (w 0x57e4bb87de814b 0x126404d8c810fe5 0x248419f88210692 0xde41b98a950552))) (q (q (w 0x1d040d180310726 0xe943f685930f9a 0x37c18987f7103a 0xca43178a270582) (w 0xb0c09182c5058e 0x164c1c98687014a 0x1fdc40e83a50fda 0xca416180df0626)) (q (w 0x48c05282c5058e 0x31415c87fa8063 0xca418982c30062 0xb1406f8123058e) (w 0x31415c4031814a 0x37c18980c58cae 0x29416282c70652 0x57c43941638246)))))))) (q (q (q (q (q (q (w 0xcf412387e282bf 0x58c0d18373066e 0xc605282c10062 0xeb410385a30ac5) (w 0x348c3fd41638c5a 0x1fa4066820e82cb 0x2b7431d8a950fee 0x262c0b2865f0c72)) (q (w 0x229c1ee837904de 0x133c16082c3055a 0x5bc01881a3014a 0x22943f140cd814a) (w 0x1ec26f89210ff6 0x18b406683ad0192 0xca401882c10586 0x29409182c5058e))) (q (q (w 0xb1c0b1832880f7 0x3260528123058a 0x31606480c50149 0x31417d8165114d) (w 0xc4267807b0192 0xc605282c30582 0x2912039c43b00e5 0x1b94410407b858e)) (q (w 0x13ac0d580a586f2 0x2043f183411396 0x5a062c8650ed6 0x32613183051a7a) (w 0x1a9c4d5843f1935 0x1f2422989c316b2 0xd0417682770906 0x17d406487e302ca)))) (q (q (q (w 0x26fc1d9820b1376 0xcd4417876b018a 0x7c05e85490066 0x163429881bb0786) (w 0x1c5c4ca80de818b 0x3260fb827702ca 0x3143c780210f92 0xf7a062c335017a)) (q (w 0xfc04988f10726 0x46408b81db10e6 0x37c3e9871717ae 0xbfc18089950432) (w 0x13a423a40cd832a 0x1341c983f90806 0x3a4439863111e2 0x32a40f781ff08b6))) (q (q (w 0x213c097404d83b6 0x8c0ef81e701ee 0xde414887830dde 0xa0c00b40238362) (w 0x13a426084bb062e 0x169406f88dd091a 0x1340118873033a 0xd0419f82cd04ee)) (q (w 0x3343f181650686 0x1e3c01880210f92 0x210c19a882f0ed6 0xfc4a280948047) (w 0x111c093404d88f2 0x13e450b86ab0b9e 0x251429b40cd89fa 0xa041258c5c822f))))) (q (q (q (q (w 0x15e43da822905ea 0x49e39c87b70b46 0x2641b985790f69 0x49c3e28531019a) (w 0x17d42fb85f909fa 0xecc5f782490cee 0x1edc02687bb0b22 0x13608b87c90e72)) (q (w 0xd8c29a830d0fcd 0x204204cc7ff0e8a 0x203404c811780c6 0x262417087cc8133) (w 0x1d02060c0c10fd2 0x29c06087491562 0x25842e3835f123a 0x209c1708170814f))) (q (q (w 0x26401980a70ec6 0x243413683708133 0x30637089aa814f 0x6cc1bc80a31735) (w 0x3063b188270182 0xdc41b9809f014d 0x27e3b18adb0182 0xbe2053c16f10e5)) (q (w 0x1c5c06f82150322 0x4a2060c1f70582 0x8bc028830301ea 0x1e2c10a81a30fe2) (w 0x1c5c06980ef01be 0x9dc3fb815f0582 0x7dc05386570ec6 0x49e1a982fe814f)))) (q (q (q (w 0x4a60fe81ef0e59 0x8d20afc66910e5 0x58e05388270ec6 0x2dac0b4c3390601) (w 0x1c5c0948295021a 0x195c0b187df0582 0x29c1b680ef02be 0xc844e687f682c7)) (q (w 0x57a0b6c8730356 0x57e0b1878b1242 0x139443989f5153e 0x23aa0afc4cf02be) (w 0xd1c411411b8236 0x27d426e84d5114e 0x29c41387631182 0x4f423841638066))) (q (q (w 0x58c3c580ef11aa 0xc0209ec03302be 0x43403c8169134e 0x1c5c1d7812907ee) (w 0x1e607782c1032a 0x1e43ef823502d9 0x11d423884a7094a 0x29c413876311aa)) (q (w 0x1e60af80ef027a 0x2a7a053c13d0571 0x4f405388731242 0x203203cc0790f16) (w 0x1fda053c07913da 0x1e440680a70632 0x1e4193880c814f 0x96203cc0a710e6)))))) (q (w 0x270c1a080d901c2 0x1f12053c08f113e 0x2bda086c07900c6 0x3fc4e083b312e2) (w 0x1d8c4c4880c8253 0x4f603c87c5104e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(3,102261359853621),(4,564567761414657793586715877472),(5,1026939475719258259),(6,495234050905736111799132487724),(7,1053962173263904920),(8,15638241382),(9,100617126215782),(10,5131991907914270487551842776940589),(11,1126030763626053758),(12,1801489334743490581),(13,12953510041),(14,824257698123489332),(15,13423403111),(16,4362510361),(17,623967723556233468830531723327),(18,108863932899427),(19,16980115520),(20,3837377670479926820870),(21,8052366698602980249047719064313862),(23,125906363637913),(24,12013019161),(25,125352849408065),(26,125357748953229),(28,2535541388027346317029143402823684),(29,16979075134),(30,84121565839404),(31,14362927207),(32,70125113998057619284238438),(34,12214247431),(35,57181517660167),(36,15369789542),(37,125907504652390),(38,445704660241359649037070352436),(39,900820541056540744),(41,3671485066457990861005299957104665),(43,125356808249369),(44,1787968635558502404),(45,9298028308491332755509),(46,1044961020584534149),(47,3911115109379162546180),(48,1328620170230988866),(49,2072629),(52,118760746303633),(54,33234594570407562709095910867540631596),(55,202679577162711057),(56,16040050790),(57,454916893846347821),(58,968343745315954743),(59,100617125937215),(60,15302303844),(61,1135006623913246844),(62,1071974371340607590),(64,12282175574),(65,16980123692),(66,1071984269831225446),(67,110511925698604),(69,102816619479184),(70,125908511432852),(71,2435262985793991778310),(72,7969961819875954598036),(73,11678236816),(74,110514207400032),(75,963875885453852697),(76,8670996640920169660469),(78,1071984269830963302),(79,564538440535782062159294799916),(80,9298023804345707298861),(82,240188779776408636472539987974),(83,19949674348098083476578310),(84,1031434828539945062),(85,129757741736123),(86,968382783817932896),(87,2150175605558333572413412574863366),(88,15905824865),(89,110513200996505),(90,17282053276051395648796103996287942660),(92,1031423828994007142),(93,463043981889210116470131384372),(94,3800484196077745479725),(95,8560109002102114680935),(96,1044935731011133484),(98,623959260300723908131319980095),(99,1022438076188999831),(100,76169337213689354273677356),(101,1324092928687398946),(102,11602063208964359515170906937417545549282594127878),(103,8117468220120018092129),(104,8338914727845833400467),(106,65289926931165897587875893),(107,309514328707688668331512111110),(111,99516675170369),(113,8412688190593211605140),(114,6862999513176230756384),(117,6641390852226947670068),(121,574473396131482386397095428140),(123,163424709612943488351884935172),(124,70126036303733358657847341),(125,16980074540),(126,17614360265098335764491118244803059728),(128,38388006922701498422321205),(129,12027772588649265938504),(130,572025876582506543),(131,84023517550922875531362322),(132,25993897577256564964868112),(133,481942341511651364),(134,16980410468),(137,7969817694242115584096),(138,38388006895668355785924614),(139,105561438289973),(141,65289927305008105489989728),(142,15906611296),(143,117658147291287),(144,65289890285392777876488328),(146,1071984267951915110),(147,824256600089084030),(148,60814736653244685496054321486259175449),(153,810732049928732724),(155,14161469621),(156,418848510717370376),(157,1139516815375245348),(158,1026926276680384567),(159,15369576601),(160,105561438552128),(161,38388006913682753490141190),(162,70126147164337937719640196),(163,1031443076018184288),(165,1126030761478045791),(170,139092583505975),(171,436896998114189343),(172,986391133604241540),(173,100067035111527),(174,12953542700),(176,125906229436460),(178,9297996782744185086015),(179,1071984269495500896),(180,842273747578830974),(181,120960708673632),(183,16980025388),(185,7896071211305891586112),(186,792729752691605606),(188,69822948196383),(189,104465887043686),(190,1071980970558169190),(192,7896026217644439642164),(193,110513066606745),(194,972864940955304072),(195,1126025815018365091),(196,70125077059526878655873173),(197,4685909880173521739782),(198,314456719431473759023406612486),(199,463924643527991334),(200,100617260679327),(202,12282404997),(206,15369576611),(211,31133566534264492118089734),(215,15638012006),(219,141574247968162237132455074069538412822534),(220,95668116070537),(222,15369576544),(223,864779649745551457),(226,9298122883533953269857),(227,1393944955634440848813387998661230381689257988),(228,1126025815018397859),(231,8560320693276310183980),(232,122060220711008),(233,1139516815375286325),(234,53332421509152),(235,70126147164367076053106852),(236,1044935731012042915),(238,64985408079997100309798965),(246,11074297900),(250,1044961021121700003),(251,12148056108),(252,61030076661810),(253,15369281580),(257,105563317854232),(258,15772459189),(260,8412526036265064235053),(263,1032288),(265,110511657263252),(267,11208515686),(269,118479416344720868509450246),(270,12282290278),(271,124259512311955),(272,129757741654118),(274,8412688185093103190148),(275,69822948237354),(277,118760679055507),(282,37782510828580774588293126),(286,65591605235965421375610977),(289,128657491853511),(290,4058765636908144353325),(291,69277621690393),(292,69827377872958),(293,15906676780),(294,486445941273698309),(295,1044943972651024423),(297,12953493548),(298,99516675170328),(299,120406792110176),(301,864775246866546742),(302,100617461874790),(306,11476967468),(307,8707655929794820931628),(313,69822948196399),(314,125907571515495),(315,12550840364),(316,20771013039190474367446163870107975686),(317,2535605766651786799972926737137668),(319,70122383470058209267867673),(320,1450028),(322,15772459172),(324,1031434278112796774),(325,138550948823085),(330,138551351525421),(331,8744788135109963817004),(334,106114617475174),(335,1031423830738903143),(336,70126110063690802766315565),(337,32947139744651717296799788),(338,999917878962077875),(340,127555496640556),(341,12953460894),(348,2072702),(349,15369044012),(358,16845856894),(363,127558718603469),(366,70125815077915212012101676),(369,15368765484),(370,1044961021389996076),(373,864791744037953600),(375,262470491963644313353643532294),(376,110513066549292),(377,15369576492),(378,15369535532),(379,1058473471150161964),(382,9261337509270549151846),(388,139103590694956),(389,1135037413527871533),(390,129205166456876),(392,16846119038),(394,102815276777516),(397,8560081973354974461996),(399,125907235553324),(401,129757740843052),(402,100617461481516),(404,729666712316706881),(406,1581182),(407,170157301688713154142681561764282606075908),(408,125905088069676),(409,1017931176953176166),(412,105015911309438),(413,490951190168395849),(420,1908838),(422,105564190449728),(423,122610245099646),(424,105015642677374),(426,100617461899308),(427,552187151948410429119451357281),(428,1126015366772056166),(430,309514329593181923465471664134),(431,16040943718),(432,1126025815018348707),(434,138551351042145),(435,67103352927916548007051328),(436,120411019968608),(437,108862792253542),(442,9224403476630446973030),(443,16040452198),(446,8412688185095385161881),(448,118210989703264),(453,108312768168068),(455,14161297540),(462,100616455266451),(478,14362935495),(479,71335183583371458252169318),(494,837769594772398143),(504,125907571605606),(509,69825498456119),(510,110512731095193),(511,120407396073604),(517,53332622811168),(525,8560284664479895593096),(532,8375790193898161610854),(534,125906229338259),(535,125907571744870),(538,1787965339506868230),(548,14027399264),(554,1787978535861379090),(558,8080646800015084748953),(560,75566497784037700925833396),(588,14564384864),(593,14564270176),(594,14563876960),(603,1139539913710534820),(606,995415928669397190),(610,16980599013),(612,124259512238235),(628,1135028616763637857),(640,129757741351014),(642,122610245099616),(656,14967087200),(657,122610378874976),(660,129208186880102),(666,68726255165485),(667,2072672),(675,1031415585207107686),(694,100617461760102),(700,1581152),(701,99516809420947),(702,125906229526664),(706,137454322901094),(714,8560113493055747694694),(715,1044943977483362406),(719,905324141422518374),(736,100615918256230),(766,1648386740300103726),(767,1044935730877825126),(770,130857253134438),(771,9297888680411887976572),(776,128105185050676),(835,563007134804508717),(841,4612140918277193105414),(846,14499438098204019703812),(847,14647012050793696116740),(849,14794586003383372529668),(850,1806001730732261442),(858,563003834994483255),(862,29017724957496356041375762),(864,1801489334743490578),(866,869294795788353590),(867,574464024742419781414476505113),(871,1024091),(872,972887482822967449),(883,3350833),(886,110513872101478),(889,3252551),(890,91817744228407),(891,968378385771700371),(893,1783483732595408962),(895,1837526928123854914),(902,1769972933713297474),(903,8389492833),(907,100617461989524),(925,125907370434662),(927,104465887019110),(935,1135007170179113014),(937,810737003167514676),(938,54710461045044336214712418),(942,130857454297190),(950,76472896964811947722702950),(959,729666712316706840),(961,14610114067294798987270),(962,11073413173),(964,262470491963644309505084358662),(974,864780198695960640),(981,1044943977953288294),(988,819744202422255670),(991,4686036000755170156599),(1001,1134996176338190460),(1013,68725986730009),(1015,1967557159286619224573112345477124),(1029,105565599989805),(1031,124258102992998),(1040,1807988108997664309254),(1041,2535524052635556007099489067450374),(1044,102815008759955),(1051,2576128490155725788161253572739078),(1059,262470491963567748312358699024),(1061,262470491963644302907209203716),(1062,130307496837164),(1066,32039854998554296940249104),(1067,2576138394884965890809283632824326),(1068,125908847091913),(1069,1393962650317601929158577436838118042936557574),(1073,1450142),(1080,968380035039117456),(1090,391858252256043033),(1091,1125999424591642773),(1095,8117540270017541734536),(1099,99517749035029),(1101,6510092350),(1103,3691421716),(1104,3959857188),(1106,53330676506679),(1107,4362584089),(1108,125906229543060),(1111,127554490146961),(1112,106114550341785),(1113,106115020120166),(1115,1135006070667485236),(1116,55528894382125),(1118,68725987065888),(1120,4362469401),(1123,120960775823507),(1124,122060287959238),(1125,572010485164728352),(1130,14161453204),(1132,118761685827734),(1134,8560320695475669074068),(1137,1044961022799724708),(1139,972888033585070176),(1143,990910679371653282),(1144,56631627382820),(1146,33551713334925124348428332),(1147,12148039828),(1148,99516138307731),(1156,104465886896278),(1159,110511858630792),(1164,125909249630372),(1166,69827377799213),(1168,68725986828313),(1175,108312969625746),(1181,968380035307593881),(1182,127555161317512),(1188,32439150084116),(1192,8389361715),(1194,69822948237334),(1197,468414498119122961),(1198,120960708944025),(1200,8523849836),(1201,968371786755547283),(1202,572004985391734809),(1205,1031443076017758341),(1207,129208187396292),(1209,864791194013007925),(1211,562985691509088262),(1212,127558718603397),(1217,563006585048506404),(1220,4685770268035451887622),(1225,752158319288533062),(1237,6510092336),(1240,130855172620390),(1243,572010483352526873),(1247,463926292795432998),(1249,3691421732),(1256,30240126844950),(1257,8389607521),(1258,8389402683),(1259,139103590187110),(1260,20771013039190474367419137875236765702),(1262,69823350890521),(1263,950360137829900358),(1266,69827377741886),(1269,495452590436966473),(1272,68725651185684),(1274,8523849820),(1275,68725651185700),(1277,119988322805685196995837958),(1279,824258248617500697),(1284,14832099453),(1285,999917878961709203),(1288,65288156192370657375739954),(1290,905324140684271752),(1291,2576128491667288936085706539925510),(1294,864793391425880128),(1297,125909316288644),(1298,490949539156009030),(1299,120960776290437),(1315,1053962173263904832),(1316,1053962173263806516),(1321,1044931881579372553),(1322,572010484828979259),(1324,1053962173263822902),(1329,69823350923289),(1330,3837386685926860963862),(1332,69825498406943),(1333,69825297129531),(1339,16979574848),(1343,2147688455),(1344,102266796236867),(1352,122604070322238),(1359,125352782102624),(1368,4686036000755170156603),(1370,1126024166354886803),(1373,572024229194113079),(1374,124809066872980),(1383,51133398310982),(1389,53330676473887),(1396,137454121836722),(1409,65289927305006456155340949),(1411,120960708714644),(1413,69825498456095),(1415,68725987065881),(1418,115458653790277),(1423,69825498669088),(1424,486445941139087396),(1429,2150175607069896720337866078683142),(1433,55529028624429),(1434,8389402715),(1436,1139541562978074800),(1438,391851654649405465),(1441,571992890495377446),(1443,138546988474418),(1445,8389484589),(1453,468429891147571236),(1454,434195),(1457,8389484645),(1461,8523849825),(1462,109413689352324),(1471,864791745782644800),(1475,572024229798092847),(1478,120959433629843),(1494,436899746289295377),(1495,999917328065290387),(1498,8560190061397178253444),(1499,104466155495590),(1506,436896996301938708),(1515,125906363785364),(1518,972877037260972178),(1519,69827176415279),(1522,122608365330557),(1523,1044961019913699491),(1524,69822948237350),(1525,3557064729),(1535,815235099330445336),(1536,125907034874022),(1537,15905841277),(1539,999917878961954963),(1547,139103590326435),(1552,128658230165701),(1553,864780199165861952),(1565,9224403481030305554610),(1572,9334872255943540482113),(1576,1062977070777671843),(1583,118210990366873),(1600,3837386685926861209608),(1605,1031424381300129846),(1607,572010484829143062),(1610,436899744678412305),(1617,6752080344761529720905),(1618,6752080344761731047497),(1620,1135006622973837436),(1627,59380608049219),(1634,3556933651),(1635,995403830282887304),(1645,8412688190590057349257),(1646,1130529415317094587),(1657,91813382119446),(1665,896319142197739652),(1666,3837283095438648614929),(1669,102266661806138),(1675,68726255485005),(1680,1126028564334477490),(1685,1135007169977425940),(1686,572011034249224245),(1695,3691421721),(1698,118210252169363),(1715,563003283963379743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbfc07a820b14c9 0x57e164833902d2 0x4f20b1c339176d 0x4f63ef8a9f0af2) (w 0xa8c124833b00ed 0x10d203bc28111ea 0x1dc5a586fb13f6 0x2d7426e84d512c2)) (q (w 0x843c5808113ea 0x1e43e288270ec6 0x4f454f810d10e6 0x27640ae4077907e) (w 0xac415987f705be 0x2d7416d84dd09aa 0x6c3c580dd13ea 0x209c3b18077101a))) (q (q (w 0x43443980790f8a 0xc0a03bc13d153e 0x8742e08b6d0222 0x254473803f074a) (w 0x128c3c5806b18be 0x1e43e2880d0042 0x1de2bc8077027a 0x198a09ec40d10a9)) (q (w 0x10ec16c8039038e 0x147c30d863701c2 0x2cd45ae865f13e2 0x1f7a0b4c1ab09b6) (w 0x1dc0868873013e 0x8d403c87c5101a 0x209c08688730fbe 0x27e40680770ec6)))) (q (q (q (w 0xcbc1378157108d 0x18dc070840d0146 0x147c1bc889b0c32 0x2cd45ae865f13e2) (w 0x1e2c04f80810e1e 0x1d8c40680210356 0x136c03c87c5104e 0xcb4086887300ee)) (q (w 0x434439807716d6 0x1e6166816480ef 0x1e2204fc4dd1a2d 0x3312086c7e90e82) (w 0x1b3c5b1884b05de 0x27c34981e103d2 0x5b610e836a82af 0x1ed2093c219024d))) (q (q (w 0x1d140b8c7ff02ae 0x5b20c9c07702ef 0x1da027c3bd009e 0x2d440a416d9666) (w 0xe1400180050706 0x1634298804702ae 0x1639e81568007 0x59205ac15700ed)) (q (w 0x1e3a0cbc2e904ee 0x14bc31841999a7e 0x68649e892e8337 0x6a63ff874502ad) (w 0x28720bbc1771021 0x20440bb827709b6 0x6d613b87e682ef 0x5de107817700ed))))) (q (q (q (q (w 0x9bc0ddc17f108d 0x226c45e8bad166a 0x173c26d81ab1356 0xa4a0e0c70f0b92) (w 0x1bfc0ab86e700fe 0x1fc043881480ff 0x2cd44a882d903b6 0xde444d826f09b6)) (q (w 0x3254423407f8356 0x9bc26d8adb166a 0x71e0d583791136 0x3bc17887170fa9) (w 0x1fc0e3813303ee 0x70438785cf0b92 0x1ddc060877480ff 0x1e042d381c702ae))) (q (q (w 0x173c03f877d0e62 0x1dc0e0870f0b92 0x29203fc177041e 0x5941a082cd0296) (w 0x26ac047826f066a 0x6ac174882f0ed6 0x15ec01e87d2814b 0x1d7405287c903ee)) (q (w 0x17f2052c34900e2 0x15d42b9847d03f2 0x8cc10589d1020e 0x1c8c365806b0b4e) (w 0x31434f86a31086 0x7a40f080d9067e 0x270c44f808f03b6 0x1e3c417876b055e)))) (q (q (q (w 0x1f22047c58d0a62 0x22943fd808f04ee 0x23e140878f014a 0x87401e839d0fa5) (w 0x20423c807100fa 0x6cc0cf882080fb 0x27ac1b9837104e2 0x296298876b018a)) (q (w 0x210c01481db010d 0x1f2403e858d014a 0x23c3f1808106aa 0x1dc03f876b0f1e) (w 0x91c03ec177041e 0x65c1b9407f82ee 0x23e01087c90362 0x7dc04789ff0fc5))) (q (q (w 0x1f4010807f0f92 0x1e2203ec20f02ee 0xae403e407f80aa 0x23e00e80a080fb) (w 0x58c3fd40a59666 0x2943f1821d1142 0x79429a876b034e 0x11e404040a5811e)) (q (w 0x1dd2027c7d5009e 0x1ec2062c9210a6a 0x11ca06cc7770042 0x115c24d817d0852) (w 0x135c02f8686820f 0x198c0f386390c6e 0x16342e889830cba 0x58e01183728297)))))) (q (q (q (q (q (w 0x8541658191121d 0x1e3c01087c882ef 0x1dc15c80a5018a 0x4ba052c07d041e) (w 0x3160ef83c901ee 0x1a418580bf077d 0x13a411b80890896 0x223c20d8863037e)) (q (w 0x60c05984a7030a 0xae403585a701de 0x1a6107807d014a 0x52c044c3c302c5) (w 0x5a059c3c30356 0xcd4275817b00f2 0x1e60d5889b0a36 0x36c02c40bf8e1e))) (q (q (w 0x3fc5e28783025e 0xcd40bd87e30682 0x219446082911136 0x2fc26d876b0f1e) (w 0x1c43ae80df020e 0x169c1e181ab0166 0x2cac42a851c80b3 0x2304269828f0522)) (q (w 0x37c083886500f2 0x1e3c04480710eba 0x17442e5876b105e 0xae403480590ba6) (w 0x29403e81ab0b4e 0x1661e1820f00ee 0x210c034c5d10e1d 0x8d40274079817a)))) (q (q (q (w 0x13e4218751102a 0xb34161819b0ea9 0x164c44d870f02ca 0xae407788d5009e) (w 0x83c03e80a500b2 0xd440dc404f80ee 0xb042b6873f024e 0x2bc21c81d48113)) (q (w 0x1f8c1bc828d0c2a 0x17442e5876b105e 0x22402785c70ba6 0xae403c834900e2) (w 0x1dc052807d0356 0x1e02027c059041e 0x31203cc8431242 0x2bc0db810b0732))) (q (q (w 0x13ac28d851d09a6 0x1f8c1668341002e 0x1dac3c7817b02ca 0x226c65b870f066a) (w 0x26ac147829100e6 0x5e05e85930356 0x14740ea817f0f11 0xa4430a889b0872)) (q (w 0x20bc4d5828d051e 0x174c2e885cb0ed6 0xd2403880170b8e 0x13c15c8079017a) (w 0x29403e81ab00ee 0x204200bc059041e 0x83c03b82b900d2 0xe2a00bc01700fa))))) (q (q (q (q (w 0xae4408404f858a 0x5e196801680b3 0x194098807b112d 0x1962d3823900a2) (w 0x1a60c282ab0081 0x84c45882990081 0x1a40a64041835e 0x22c2034c06b035e)) (q (w 0x2440a682ab02ea 0x1e624e80e319b6 0x1f607380ed0ea5 0x8242e081110b29) (w 0xd242cf806b02ee 0x1eac19a8a548113 0x22c3f38089077a 0x96c10e8479115e))) (q (q (w 0xcc1a4816d0f9e 0x258400b4089802e 0x1634044408b8ba2 0x134c10d408980ee) (w 0x1bec048c69d09de 0x42c30d82b301c2 0x2d7416c82df086a 0x1d14044802900e6)) (q (w 0xcc03b81e50ffe 0xdc1fe4029802e 0x129c15380690542 0x164c348884300d6) (w 0x1a603b858b0b1a 0xbba044c1d30fc5 0x1d6a048c0e10122 0x24ec0488043191e)))) (q (q (q (w 0x342c1c185d30112 0x188415782b3056a 0x2d6c0858b210c36 0x1a445c82df1142) (w 0xa400b807703ca 0x1d140c582028053 0x62c3c740438ffe 0x4ec034c76b105e)) (q (w 0x1dc0f280290086 0x5a014c0170066 0xa6014808996d6 0xcc3da86910f91) (w 0x4aa014c029002e 0x188c36080190186 0x14c437d86a50056 0x2962fb82448123))) (q (q (w 0x643c4815100dd 0xac311827308aa 0x190403b86fb0d4a 0x329403980a5002e) (w 0x1dc48e80288033 0x15e40a04029802e 0xa4015c0170066 0xa603b8017123a)) (q (w 0xcc037c0271021 0x7c15240a5802e 0x12ec6548bdd07fa 0x10740a484e9021e) (w 0x257424e847319b6 0x1f8c46a800110ca 0x5c3c7801b01de 0x1e443240af854e))))))) (q (q (q (q (q (q (w 0x1f8c02088d50002 0x1e3c057801b01de 0xa400b80a5064e 0xd2403980908083) (w 0x32a403282311086 0x82c11f814f11f2 0x2fa4113830f01ea 0x190415b834b12aa)) (q (w 0xc9c41783190ff6 0x1dc0008a7f163e 0x19615381a5002e 0x21944788b151195) (w 0xdec1738d4503b6 0x169c0ec87d301d2 0xb0400b8077054e 0x210a039c137032a))) (q (q (w 0x1fec53480730032 0xc9c41787e30632 0x14c42c68047163e 0x1940d2801700ee) (w 0x3a411e800a8033 0x654376825d0fa6 0x6434888b30fc6 0x48c01480a500ca)) (q (w 0x336a005c0890082 0x15e200cc0ef11aa 0x5c01981410016 0x2e03b808b0016) (w 0xa64b280751011 0x1f8a020c08f0f69 0x2c08b801b0106 0x1ce0b787b480cb)))) (q (q (q (w 0x2c04140759022 0x22e12987c880f3 0x12f4048c357091d 0x35145f28bae814b) (w 0x2ce1578142815f 0x2f624286711679 0x19dc0a881530d79 0x2fe3118179061e)) (q (w 0x1ed2061c0df0f39 0x15c10140c581ca 0x28c6824057802e 0x27c3678379106e) (w 0x1634298804706e6 0x55a06dc01700ee 0x332071c0210ffe 0x6b45c38a6b16c6))) (q (q (w 0x1ecc06287b50f6e 0x14c400b8635012e 0x1e72062c0770b1a 0x3a40ca8017001a) (w 0x3600581f70e2e 0x43409880550fd9 0x68c53188a7068e 0x2d8c26e800d170e)) (q (w 0x1c5c069865f0d9e 0x2c02b80c503ee 0x14c410180470c6a 0x3603b858d002e) (w 0x27ac2fb81a301b5 0x1ed43db87bb0766 0x1dc00b8531012e 0x3413b80e300ab))))) (q (q (q (q (w 0x301c05d8a90801b 0x840d440c58232 0x1ecc19e87b481b7 0x7dc03688ee81cb) (w 0x392036c00b002e 0x1fa072c01700ae 0x68c04f812f0d9e 0xd1c2c68531008e)) (q (w 0x1dc3da87b70f76 0x1b407180170406 0x19cc4f28bdf0bee 0x232407a84eb0a42) (w 0x18d424c845711b2 0x14c41018047003e 0x3403b858d002e 0x2c298858d008e))) (q (q (w 0x3600b820300ee 0x282416e80c50ea5 0x1edc55887b3062a 0x5c31a800b0f6a) (w 0x1dc06d8499043a 0xd2400b82030502 0x4b2036c00b064a 0x27d411980510272)) (q (w 0x3d408f831704ca 0x92419a80e5060e 0x26c4312862d0bea 0x87403683bd101e) (w 0xa040068349064a 0x15e4101802b0016 0x3ac3da400d802e 0x15e02b87b30f62)))) (q (q (q (w 0xa63e780290fcd 0xa601483dd114d 0xecc4f580ff0179 0x1b640188090f9e) (w 0x1ed403fcd3f0f9d 0x1b1a05ec0170406 0x25c05e80d90686 0xd241de80170406)) (q (w 0x36e0b88076818b 0x11c06d89dd01b1 0x163400b82030a62 0x9dc01440db80ee) (w 0x80c00580db0053 0x33cc04e40db802e 0x12442fa80f5018e 0x2aec1a184eb0492))) (q (q (w 0xc5405e80d91412 0x126400b863500ae 0x2c06d834908ae 0x5c101800b0052) (w 0x84014805480af 0x1dc005853100da 0x31202ac0170406 0x3402b80550052)) (q (w 0x15e4101802b0016 0x17d4081400d802e 0x171c37d86150de6 0x25843678b63013e) (w 0x843db801700ee 0x80c00582810326 0x169c22483c3002e 0x46a02ac38108f2)))))) (q (q (q (q (q (w 0x2c22b805503ee 0x18406540558946 0x15cc33981c309f2 0x173c30a85f50492) (w 0x23c42aa85c70b92 0x163401f83db0726 0x5c31a80770a62 0xc9405a87b4807f)) (q (w 0x1ffc3a28809007e 0x128c224800b0502 0x3402a82e90b4e 0x4ba02bc02b0af2) (w 0xd1c41080f50136 0x229c46081050176 0x1ecc39c800b0346 0x843db80171562))) (q (q (w 0x3043e087b7007e 0xba402a80570042 0x80c00582810056 0x128c22480170af2) (w 0x2ca01fc00d0b4e 0x163400b8531008e 0x1563e787ff00ee 0x18d41a582b7017d)) (q (w 0x1f3c02a87b5036a 0xe0429884790016 0x17a02bc01700ee 0x155412684af0822) (w 0x17dc30a85c70cb6 0x2aec1a182490bea 0x1634298863501b2 0xf7202fc01700ee)))) (q (q (q (w 0x17c030c8a704ee 0xa041c0805700bf 0xf0c00b82030016 0x1ed202bc5a70892) (w 0x1ffc05a409b84ee 0x25943f3809b0e8a 0x2c00b88090f9e 0x5c005805e813f)) (q (w 0x3641a1827e80bf 0x17c0308203012e 0x169c01f8057013e 0x80c00683c30892) (w 0x5c2bc800b0502 0xe4c239400d8056 0x277c2fb80cd12b6 0x18d41d98ca30ae2))) (q (q (w 0x164c3a287ff094a 0x49201fc01700ee 0x86401f834906ee 0x200c175811304d2) (w 0x11e41de8025094a 0x1da012c0770102 0xe17481230006 0x17fc18181350449)) (q (w 0x4c10e803d0b2e 0x9409980030692 0x15e4140802b077a 0x2c1aa82e9094a) (w 0xe006808108f2 0x21c50a81a111cd 0xa0400185a700d6 0xe00684a50016))))) (q (q (q (q (w 0x1dc009c0b30f69 0x963a287ff002e 0x641528523198d 0x94368895d06fa) (w 0x1f3c00684a50056 0x216a012c5790006 0x64090403d855e 0xf43da822b01de)) (q (w 0x26fc2b8820d0bee 0x7c01288090766 0x129401586350a62 0xc3e78745001a) (w 0x5c2bc88030b26 0x4c00b402580ee 0x1dc3e787450ffe 0x7dc00c82388027))) (q (q (w 0xac01283490026 0x12942bc800b0502 0x1242009c003001a 0x2622b84a50012) (w 0xd0c3e881570f61 0x282400484eb13ca 0x1dc298858d008e 0x1edc3df4009802e)) (q (w 0x12012c0170266 0x352002c0770fa2 0x2401280050686 0x2600b84a50c6a) (w 0x4cc3e083430099 0x40440f8988807b 0x1634023803d000a 0x5c31a80770a62)))) (q (q (q (w 0x2d0c1278248807b 0xd2401280050686 0x5c00483bd007a 0x99c0ad8348800b) (w 0xd4154822f023a 0xdf400c88d508e2 0x4c00280ef03ee 0x129400582810056)) (q (w 0x291a002c003001a 0xc6c04c8c2306d2 0x5c14087b500aa 0xe7c2d3800b05e2) (w 0x26252806b11ce 0x23c40ed89930465 0x2922009c5310b1a 0x25dc3d9830d06d2))) (q (q (w 0x39c1cf81330e72 0xbc4009831b0716 0xec41c980030012 0x1dc0158579012a) (w 0xe9400582810b4e 0x14252806b11ce 0xda41214003801a 0xe2c07380030132)) (q (w 0xe7c1d280130636 0x25447383b10726 0x129400285a700d6 0x1dc1408579001a) (w 0x2042001c00b002e 0xa002c0170066 0x22c40840098112 0x20c004c00b0012)))))))) (q (q (q (q (q (q (q (w 0x2c039400d8016 0x22da004c00d0012 0x5c001800b04a6 0x4e5b58068801b) (w 0x10c03c80170006 0x260048003002e 0x3600580830019 0x5c00589f500e9)) (q (w 0x4404895d099e 0x5c00687b50f9e 0x5a006c0090006 0x2754432401983ba) (w 0x19041a580190006 0x2c03b815d000e 0x1d3c00b80030002 0x632003c003002e))) (q (q (w 0x6600b82af0016 0x240058083000d 0x1d1405a4007801a 0xae00580fa804b) (w 0x204401580190fcd 0x1c3a287cf004a 0x6c0044007801a 0x2c1aa400d800e)) (q (w 0x1dc0ab80048033 0x1432b8064800b 0x343a280190f6a 0x16004800705d2) (w 0xc00b8b6b0065 0x260058276800f 0x1edc15780fb168d 0x1f440058a810012)))) (q (q (q (w 0x260038005002e 0x20bc696831d0fd1 0xe1c00180170fd6 0x1ffc12987b70712) (w 0xe00380050016 0x24001801b0ef9 0xe00380050ffe 0xb8c00140058a92)) (q (w 0x265b58578800f 0x3374574400b865a 0x3600180490932 0x12416182cd15d1) (w 0x87c14b40178006 0x25e419183150ea6 0x1ecc00180490022 0x1ed43d880eb0142))) (q (q (w 0x2e400140198246 0xae0058019004b 0x12400880710109 0xd841c540338006) (w 0x3c1888459156a 0x25e418f82e505ee 0xc0b080490022 0x5c14a40358246)) (q (w 0xc2178033077a 0x2c00c802b006a 0x119c23688ee802f 0x2ed417381d7042e) (w 0x7fc2b1807b07e2 0xc024801112f2 0x5e00b87c90246 0x2e00580a1000d))))) (q (q (q (q (w 0x9543bf82c705cd 0x25e40ff8bb5042e 0x10bc00180490022 0x23dc0a240198006) (w 0x444bc81ff085a 0x4600180ef0092 0x2e00580170032 0x2c3e480110f1d)) (q (w 0x2a4025400b802e 0x6600580178006 0x282400681bd0665 0x12455881150f66) (w 0x1ed43ba80310e72 0x1812006c003000e 0x34015c00300e2 0x1f2400c87b5003a))) (q (q (w 0x1694001400d8016 0xd61d180028067 0xa01ec1ff0005 0x168c001403f8bc6) (w 0x1361258002808f 0xa02ac53d0005 0x159c00140578a7e 0x1862b0800280bf)) (q (w 0xa032c55f0005 0x15740014069875a 0x1ce1d4800280d7 0xa03ac2070005) (w 0x7c400140778402 0x1ee2b1800280f3 0xa041c2bb0005 0x14151408792f2)))) (q (q (q (w 0x22e2a380028113 0xa04acc010005 0x21640014099909a 0x2a66108002813f) (w 0xa059c96b0005 0x314400140b5896e 0x2ee64580028173 0xa05ecb390005)) (q (w 0xbd400140bf85e6 0x31e17b8002818b 0xa065cc3b0005 0x15f4001405d80ba) (w 0x3565eb8002819b 0xa06dc3090005 0x2f9c00140e38a02 0x126024800281cb))) (q (q (w 0xa075c73b0005 0x305c00140f793ae 0x3fe46e800281f7 0xa080c96f0005) (w 0x14308410384ea 0x41e2168002820b 0xa085c2050005 0x2464001410d91c6)) (q (w 0x4463028002821f 0xa08ac29f0005 0x2ac0014119898a 0x46e11080028157) (w 0xa08ec19d0005 0x724001402f805e 0x4860c38002823f 0xa025c04b0005)))))) (q (q (q (q (q (w 0x7ec001412385ca 0x2360468002824b 0xa096c1cf0005 0x1614001412f827e) (w 0x4d645480028263 0xa09bc3310005 0x7d40014139850a 0x4fe14480028277)) (q (w 0xa0a0c1bd0005 0xb5c0014143828e 0x3ce0798002828b 0xa002c00502d1) (w 0x288c001414786ea 0x1a403a807a8007 0x12fc5c688f880eb 0x3c0a384c907fe))) (q (q (w 0xd409d8101071e 0xd2403a81450582 0x3e008804b0092 0x12e07880e90185) (w 0x2c0068019001d 0x3632a811e8017 0x3e4b085c701c5 0x76c4e18beb0eed)) (q (w 0x1f8a00cc00b001e 0x6600580190332 0xa2a03ac785001d 0x19c1c580931052) (w 0x8c411c829d042e 0x1241a4808700f6 0x2c16a82a7000e 0x243f1800b0f0a)))) (q (q (q (w 0x59c46340678032 0x1a40e682230f72 0x2964080852906be 0x12940248349028a) (w 0x39c05d409384ae 0x2dac03a800f0126 0x204203ac0190016 0x1d43f1876b1312)) (q (w 0x1d72033c00b00ce 0x21c05b877f00e2 0x78c59a80390692 0x11409b89c301ae) (w 0x1e1400580670092 0x2cd41ae40398016 0x1cf43bb8007008b 0x19c107800b0072))) (q (q (w 0xcb43ff40398cae 0x2dac16686310062 0x22143f4881f08ae 0xe1c1c280490d6a) (w 0xe43e8877d0712 0xf44e187b680eb 0xe43e8800f03b6 0x6201cc075041e)) (q (w 0x1a443da407581ee 0x4643e08ae90062 0x44e1803d0092 0x2fac3d8409383b6) (w 0x24e01e81db0126 0x1d404986910405 0x6600c85370032 0x2c0108811065a))))) (q (q (q (q (w 0x6415c80390f1e 0xc434887fe8033 0x124000881f15d2 0x1f4401c882f0232) (w 0x20bc29b80190efa 0x20bc15c80190072 0x80a000c0390032 0x3440544019802e)) (q (w 0x1d600b88108073 0x46c03280390779 0x22c2df8c030092 0xd2400780eb0262) (w 0x8403a821d0222 0x400c800b0002 0x6608c8130801f 0x1eda007c001001e))) (q (q (w 0x96007882f004a 0x9401080170ffd 0x64007877d0002 0xac000400f8002) (w 0xabc5a34001801e 0x1f4400080110f6e 0x1edc005400f80ce 0x4fa005c0010022)) (q (w 0x3c00bc001025e 0x666818ae8801f 0x87c00680b307fd 0x641de400d88b2) (w 0x409780870eba 0x1c41a48049010a 0x1ac2e24019859a 0x11cc1a7810d08c2)))) (q (q (q (w 0x3e416980e71416 0x127422b8ae906b2 0x21404e82fd077a 0x1240388349028a) (w 0xb5400c812f0002 0x1c00780010016 0x1db4048400b802e 0x2cc0008049093a)) (q (w 0x12424e8457001a 0x1a44005400d8002 0x1c008880a801f 0x2c0068001001e) (w 0x1c0318180800f 0x14dc00080110016 0x5c00582b90016 0x18b402a8d208003))) (q (q (w 0x2dac19640078c4a 0x3601e810e8017 0x1f2469f805b0fc5 0xb9a005c00b0f1e) (w 0x34312862d110e 0x4bc005803d023a 0xd4019812c8017 0x2c0a0400d894e)) (q (w 0x2d7413c82da8017 0x2e348800a801f 0x18c405a803716d9 0x139c05280070486) (w 0x27c046849b09c2 0x4601a811908ae 0x284200bc013116d 0x34c0ed823106fe))))))) (q (q (q (q (q (q (w 0xabc44f849d1386 0xa9c5b587e3038a 0x1a4400b88b7008e 0x21c3168870802f) (w 0x1f04057875300ba 0x7c3e487bb194a 0x11c15380e50016 0x5c00d80130002)) (q (w 0x15c0f680608027 0xcb43488012802f 0x3840f189488027 0x6e03c810c8033) (w 0x3a009c0130af1 0x1bd43fd400f81ba 0x4c1938319012a 0x2c1938842804b))) (q (q (w 0x24012400b8026 0x943628012804b 0x1f4a004c32d0012 0x854016837b0dee) (w 0x25415380cd01aa 0x9600983270012 0x2c0128ca510c9 0x40098009064e)) (q (w 0x262bc832d16d6 0x243dd80211005 0x2c0c1b480068017 0x7c026812500c2) (w 0x12640a180470282 0x1fa009c00108ae 0x4c012c0a10042 0x241018b6b0cae)))) (q (q (q (w 0xe4c0288c808027 0xae00080c50106 0x195c0098097004a 0x2dac0a0800b0b22) (w 0x4e00080090406 0x243e480211021 0x9e0048026804b 0x9401383fb01b1)) (q (w 0x14dc00482030026 0x241018013004a 0x1d1402287b48027 0x63a016c0090ffe) (w 0x2b404b8c8114a6 0x1a4030838b0a5e 0x49414080170726 0x164400f804d018a))) (q (q (w 0x402381410016 0xc08640378012 0x2b45138505069a 0x115c0e8849902d6) (w 0x40048141003e 0xecc567800e8073 0x17542678039012e 0x1d143da896113ea)) (q (w 0x2c01b80470ffe 0x3e00480010282 0x141419480030035 0x74424c80ad144e) (w 0x11c0a0801f08ae 0x285c07e401b8002 0x6c04b88c10522 0x1ce45a5865d0baa))))) (q (q (q (q (w 0x845048b870f6e 0x18d40098037001e 0x80c5b581410016 0x1ed2005c0090002) (w 0x2c01285370086 0x1eca007c0090406 0x6e01080f314c6 0x34c05b81090255)) (q (w 0x139c03b80cf0ea6 0x54065800700be 0x1ecc1478291068e 0x18c453188c10076) (w 0x11e400884570242 0xc40d8811905d2 0x2410180210036 0x215c2fa80bc8023))) (q (q (w 0x2c2c1bc828d0522 0x13cc28e840b0872 0x11c00d8011012e 0x1edc0d8803f0026) (w 0x14dc00780210e72 0x24101800b004a 0x245b5806e8017 0x240b78364801f)) (q (w 0x3544db87e28023 0xcd448487e28027 0x3d4147889b00a6 0x4ec421812b1356) (w 0x20bc00980d30096 0x3122009c0090362 0x4c07d804b01aa 0x3c00480470022)))) (q (q (q (w 0x24005820316d6 0x3540b5806c801f 0x2e4030804b0a5e 0x27d44b084cf0b8e) (w 0x460008009007a 0x4e06a81890095 0x2c10180470021 0x3c29b88110282)) (q (w 0x30401440118012 0x80c008800f0016 0x208a00ac009008e 0x29fc1a183470fa2) (w 0x3540d188a706f2 0x2e4054804b095a 0x25842e385d500be 0xf40088203002a))) (q (q (w 0x24005810b008e 0x80c4ee87e2802b 0x11c00a80130012 0x50429b800b007a) (w 0x2e0048011001e 0x27543f5809b0fcd 0x29dc408820f0012 0x3e004877b0016)) (q (w 0x1334094846906cd 0x200c0ac87cf0b22 0x2a439080d5003e 0x1c34025803500d2) (w 0x13ac05c805f0156 0x198c58785c70baa 0x1f9c30d86330c6e 0x274c59a810b007a)))))) (q (q (q (q (q (w 0x1ffc01684db13aa 0x1640008009008e 0x2c007877b0012 0x3e005820f0012) (w 0xaa008c0250f1d 0x1e02009c0010b22 0x1df43ba8005017e 0x5600789210e62)) (q (w 0xae200dc03300bd 0xd400d40218016 0x4601080108037 0x2c1074015802a) (w 0x4f200ac015004b 0x147c38786370522 0x144e98b3506f2 0x24843be87310eea))) (q (q (w 0x3c00a81ab09b6 0x9ea002c0250022 0x197c4f8866301c2 0xcd4064401196ba) (w 0x5bc49081ab06e6 0x226a00ac00f000a 0x37c07f866b0046 0xf408e80330036)) (q (w 0xf0c0078921000a 0xc417340238002 0xa60078005007a 0x37c02981d90fc5) (w 0x26ac146828f0052 0x8c0d5882f1086 0x540028921008e 0x2e00582b9001e)))) (q (q (q (w 0x5bc3c789d517fd 0x6a00ac00b000a 0x16002803d0162 0xa4421d8d670f11) (w 0x147c44d8637051e 0x1e044e98b3506f2 0x1df40d584db000a 0x3c00a800b0e62)) (q (w 0x14010878e800b 0x2892002c0250016 0x564044896302e6 0x274c33187e70c6e) (w 0x18b425684db13aa 0x1a40308a470f3a 0x49409180c7002e 0x11c3ff804d018a))) (q (q (w 0x408188030b22 0x42005c0050012 0x1d143da800b09b6 0x6ea005c0090ffe) (w 0x9bc38788bd081a 0xde428f86370146 0x6ac59a89d31136 0x12007c00b09b6)) (q (w 0x1c3a008c009011e 0x26ac30d82d904c2 0x2c007801113a6 0x104002400b8cae) (w 0x13c03d400f8012 0xf40238003026a 0x40028107022a 0x14005801581de))))) (q (q (q (q (w 0x6e09980048017 0x2400581170f69 0x219424e845c8043 0x18403980070026) (w 0x210c02380c5024a 0x3400f800b0132 0x3600080050012 0x138458381810571)) (q (w 0x5c039800700fa 0x7402380c501b6 0x34010800b0132 0x1e0068063000a) (w 0x57c3fd80190fdd 0x29c3f18081194a 0x210c2c889ab16ba 0x1f243b5882f0206))) (q (q (w 0x400380210016 0x55444d4001800a 0x18c00080210036 0x600280150002) (w 0x4b409281390151 0x1e0028001094a 0x4e408680a91579 0x140008257094a)) (q (w 0x44c4fa81268017 0x133c3c287cf16fe 0x1e403b879d118e 0x1400084a51022) (w 0x11c005400d8012 0x243da800d0017 0x341758972801b 0x9c00280090f6a)))) (q (q (q (w 0xa6c30181668013 0x270c4fb87e30226 0x11c423984cf0152 0x1e403b800f071e) (w 0x11c005800703b6 0x140008257094a 0x5a003c0010a6e 0x440828753009a)) (q (w 0x171c0ed80608017 0xb6c30d865d05be 0x39c076800301a6 0xe0028047000e) (w 0xc303802f1a55 0x1400380e701a6 0x2407380ed0016 0x429b8005000e))) (w 0x5002a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106 h120 h122 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4066,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z906 84),(R u101 Z1899 101),(R u120 Z2834 120)⟩,⟨(R u7 Z304 7),(R u71 Z1167 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3247 128)⟩,⟨Z509,(R (R Z1390 u92 92) u123 123),Z2406,Z3689⟩,⟨(R Z728 u143 143),Z1659,(R Z2641 u123 123),Z3948⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨(R u7 Z343 7),(R u120 (R u84 Z1221 84) 120),Z2258,Z3322⟩,⟨Z545,(R u94 Z1533 94),(R u128 Z2464 128),Z3820⟩,⟨(R u14 Z769 14),Z1750,(R u120 Z2685 120),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4109,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),(R Z2034 u56 56),(R u57 Z3118 57)⟩,⟨(R u1 Z401 1),(R u121 Z1265 121),(R u101 Z2311 101),Z3388⟩,⟨Z590,Z1559,(R u121 Z2525 121),Z3907⟩,⟨Z811,Z1817,(R u101 Z2742 101),Z4026⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4141,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1089,(R u121 Z2109 121),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u14 Z457 14),(R u94 Z1319 94),(R u106 Z2361 106),Z3545⟩,⟨(R u14 Z665 14),Z1590,(R Z2589 u122 122),Z3926⟩,⟨Z873,Z1868,Z2786,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,Z915,(R u37 Z1906 37),(R u120 Z2841 120)⟩,⟨(R u71 Z321 71),(R u71 Z1175 71),Z2203,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z519,Z1447,Z2414,Z3699⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z3953⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z2941 121)⟩,⟨(R u71 Z365 71),(R u120 (R u84 Z1227 84) 120),Z2267,Z3327⟩,⟨(R (R Z567 u28 28) u140 140),(R u94 Z1541 94),(R u128 Z2471 128),Z3825⟩,⟨(R u14 Z773 14),(R u106 Z1755 106),Z2700,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4117,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,(R u120 Z2054 120),(R u121 Z3137 121)⟩,⟨(R u65 Z418 65),(R u121 Z1274 121),(R u101 Z2320 101),Z3425⟩,⟨(R Z596 u92 92),Z1565,Z2541,Z3911⟩,⟨(R u1 Z823 1),Z1831,Z2758,Z4032⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4147,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1129,(R u106 Z2154 106),(R u128 (R u94 Z3200 94) 128)⟩,⟨(R u106 Z476 106),Z1341,(R Z2379 u78 78),Z3610⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1598,Z2594,Z3930⟩,⟨Z884,(R u37 Z1876 37),(R u120 Z2793 120),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u20 20),(R u37 Z1910 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R u71 Z330 71),Z1196,(R Z2219 u123 123),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z525,(R (R Z1471 u30 30) u157 157),Z2430,Z3752⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1704 65) 101),(R u60 Z2655 60),Z3959⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u71 Z369 71),(R u57 Z1242 57),(R u37 Z2281 37),Z3353⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 (R Z1551 u78 78) 94),(R u57 Z2490 57),Z3895⟩,⟨Z777,Z1765,(R u37 Z2712 37),Z4017⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R Z1074 u69 69),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨Z436,(R u121 Z1280 121),Z2332,Z3446⟩,⟨(R u14 Z605 14),Z1571,Z2551,Z3915⟩,⟨(R u65 Z849 65),(R (R Z1844 u44 44) u164 164),Z2771,Z4036⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4153,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u7 Z1139 7),(R (R u106 Z2166 106) u122 122),Z3231⟩,⟨(R u106 Z486 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2386,Z3644⟩,⟨(R u7 Z713 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3938⟩,⟨(R u84 Z894 84),(R u37 (R Z1888 u5 5) 37),Z2798,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4082,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z948 84),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨(R u7 Z339 7),(R u84 Z1213 84),(R u106 Z2250 106),Z3317⟩,⟨Z535,(R u94 Z1527 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u14 Z761 14),Z1728,(R u84 Z2677 84),Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u84 Z1022 84) u92 92),Z2011,(R u57 Z3111 57)⟩,⟨(R u1 Z389 1),(R u57 Z1250 57),(R u37 Z2291 37),Z3382⟩,⟨Z577,Z1555,(R u57 Z2503 57),Z3903⟩,⟨Z801,Z1791,(R u101 Z2732 101),Z4021⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4129,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1079,(R u121 (R u106 Z2096 106) 121),Z3166⟩,⟨(R u14 Z446 14),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u14 Z2344 14),Z3505⟩,⟨Z644,Z1580,(R (R Z2565 u58 58) u178 178),Z3920⟩,⟨Z859,Z1859,(R u120 Z2780 120),Z4040⟩⟩,⟨⟨⟨Z289,Z4161,Z289,Z289⟩,(R u7 Z1149 7),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z497,Z1381,Z2394,Z3663⟩,⟨(R u7 Z720 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z3944⟩,⟨(R u84 Z902 84),(R u101 Z1892 101),Z2824,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R u1 Z7 1),(R u1 Z7 1)⟩,Z908,(R u101 Z1901 101),(R u120 Z2836 120)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1171 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨Z512,(R (R Z1391 u92 92) u123 123),Z2408,Z3690⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3949⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z997 84),(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u7 Z344 7),(R u120 Z1224 120),(R u106 Z2260 106),Z3323⟩,⟨Z546,(R u94 Z1535 94),Z2465,Z3821⟩,⟨(R u14 Z770 14),(R u106 Z1752 106),(R u120 (R u84 Z2686 84) 120),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4112,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1050,(R Z2035 u56 56),(R u57 Z3123 57)⟩,⟨(R u1 Z402 1),(R u121 Z1268 121),(R u101 Z2313 101),Z3390⟩,⟨(R Z593 u92 92),Z1560,(R u121 Z2529 121),Z3908⟩,⟨(R u1 Z814 1),Z1818,(R u101 Z2745 101),Z4027⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,Z1092,(R u106 Z2145 106),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z464 u42 42),(R u94 Z1320 94),(R u106 Z2366 106),Z3547⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1591,(R Z2591 u122 122),Z3927⟩,⟨Z881,Z1869,(R u120 Z2790 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u37 Z1907 37),Z2843⟩,⟨(R u71 Z322 71),Z1177,Z2207,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z520,(R (R Z1468 u30 30) u157 157),Z2415,Z3701⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),Z2647,Z3954⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4093,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z1008 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121)⟩,⟨(R u71 Z366 71),(R u120 Z1228 120),(R Z2274 u124 124),Z3328⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 Z1544 94),(R u128 Z2475 128),Z3854⟩,⟨(R u14 Z774 14),(R u106 Z1756 106),(R u37 Z2703 37),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1070 u69 69),(R u120 Z2056 120),(R u121 Z3138 121)⟩,⟨(R u65 Z421 65),(R u121 Z1276 121),(R u101 Z2322 101),Z3427⟩,⟨(R Z597 u92 92),Z1566,Z2542,Z3912⟩,⟨(R u1 Z825 1),(R (R Z1839 u44 44) u164 164),Z2760,Z4033⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4148,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1132 7),(R u106 Z2158 106),(R u94 Z3204 94)⟩,⟨Z480,Z1355,Z2382,Z3613⟩,⟨Z705,Z1603,Z2601,Z3935⟩,⟨(R Z887 u20 20),(R u37 Z1882 37),(R u120 Z2794 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u20 20),(R u37 Z1911 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1205 u20 20) u56 56),(R Z2220 u123 123),(R u128 Z3306 128)⟩,⟨Z526,(R (R Z1472 u30 30) u157 157),Z2432,Z3753⟩,⟨(R u71 Z749 71),Z1712,(R u60 Z2661 60),Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4101,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1019 84),(R u101 (R u71 Z1997 71) 101),Z3105⟩,⟨(R u71 Z370 71),(R u57 Z1244 57),(R u37 Z2284 37),Z3357⟩,⟨Z573,(R u94 (R Z1552 u78 78) 94),(R u57 Z2493 57),Z3896⟩,⟨Z778,Z1773,(R u37 Z2714 37),Z4018⟩⟩,⟨⟨⟨Z156,Z4122,Z156,Z156⟩,(R Z1075 u69 69),(R u57 Z2080 57),(R u121 Z3149 121)⟩,⟨Z440,Z1282,(R u14 Z2333 14),Z3488⟩,⟨(R u14 Z609 14),Z1572,Z2560,Z3916⟩,⟨(R u65 Z851 65),Z1851,Z2772,Z4037⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4156,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u7 Z1145 7),(R (R u106 Z2167 106) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z487 u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2388,Z3645⟩,⟨(R u7 Z714 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3941⟩,⟨Z897,(R u101 Z1889 101),Z2804,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z950 84),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨(R u7 Z340 7),(R u120 (R u84 Z1215 84) 120),(R u106 Z2251 106),Z3318⟩,⟨Z538,(R u94 Z1528 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩,⟨Z764,(R Z1734 u42 42),(R u120 Z2679 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,Z2022,(R u57 Z3112 57)⟩,⟨(R u1 Z392 1),(R u57 Z1251 57),(R u101 Z2304 101),Z3384⟩,⟨Z579,Z1556,(R u121 Z2516 121),Z3904⟩,⟨Z802,Z1799,(R u101 Z2734 101),Z4022⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,Z1080,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z451 14),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u14 Z2345 14),Z3506⟩,⟨(R (R Z647 u69 69) u78 78),Z1584,(R (R Z2567 u58 58) u178 178),Z3923⟩,⟨Z864,Z1865,(R u120 Z2781 120),Z4042⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4167,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u71 Z1158 71),Z2183,(R u128 Z3239 128)⟩,⟨Z499,Z1384,Z2395,Z3665⟩,⟨(R u7 Z722 7),(R u128 (R u94 Z1636 94) 128),Z2630,Z3945⟩,⟨(R u84 Z903 84),(R u101 Z1895 101),(R Z2829 u56 56),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,Z909,(R u101 (R Z1904 u69 69) 101),(R u120 Z2837 120)⟩,⟨(R u71 Z319 71),(R u71 Z1172 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 (R u120 Z3292 120) 128)⟩,⟨Z514,(R (R Z1392 u92 92) u123 123),Z2409,Z3694⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3950⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z999 84),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨(R u71 Z361 71),(R u84 Z1225 84),(R u106 Z2262 106),Z3324⟩,⟨Z547,(R u94 Z1537 94),(R u128 Z2467 128),Z3823⟩,⟨(R u14 Z771 14),(R u106 Z1753 106),(R u84 Z2689 84),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4113,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u120 Z2051 120),(R u121 Z3132 121)⟩,⟨(R u1 Z405 1),(R u121 Z1270 121),(R u101 Z2316 101),Z3420⟩,⟨Z594,Z1562,(R u121 Z2532 121),Z3909⟩,⟨(R u1 Z817 1),Z1819,Z2748,Z4028⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4145,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u94 Z1107 94),(R u106 Z2148 106),(R u128 (R u94 Z3188 94) 128)⟩,⟨Z469,(R u94 Z1331 94),(R u106 Z2367 106),Z3550⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1592,(R Z2592 u122 122),Z3928⟩,⟨Z882,Z1870,(R u120 Z2791 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,(R u37 Z1908 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨(R u71 Z327 71),Z1182,Z2214,(R u128 Z3300 128)⟩,⟨Z522,(R (R Z1469 u30 30) u157 157),Z2420,Z3703⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),Z3955⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1012 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2943 121)⟩,⟨(R u71 Z367 71),Z1235,Z2276,Z3351⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u94 (R Z1547 u78 78) 94),Z2483,Z3866⟩,⟨Z775,(R u106 Z1758 106),(R u37 Z2706 37),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u120 Z2057 120),(R u121 Z3142 121)⟩,⟨(R u65 Z424 65),(R u121 Z1277 121),Z2325,Z3430⟩,⟨(R Z598 u92 92),Z1568,Z2547,Z3913⟩,⟨(R u65 Z840 65),(R (R Z1842 u44 44) u164 164),Z2762,Z4034⟩⟩,⟨⟨⟨Z189,Z4151,Z189,Z189⟩,(R u7 Z1135 7),(R u106 Z2161 106),Z3211⟩,⟨(R u106 Z481 106),Z1358,Z2383,Z3632⟩,⟨(R u7 Z707 7),Z1606,Z2607,Z3936⟩,⟨(R u84 Z891 84),(R u37 Z1883 37),(R u120 Z2795 120),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z945 84),(R u37 Z1913 37),(R u120 Z2908 120)⟩,⟨Z334,(R u84 Z1209 84),(R Z2221 u123 123),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z529,(R Z1473 u157 157),Z2434,Z3754⟩,⟨(R u71 Z751 71),Z1724,(R u120 Z2674 120),Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z3106 57)⟩,⟨Z386,(R u57 Z1245 57),(R u37 Z2285 37),Z3359⟩,⟨Z574,Z1553,(R u57 Z2497 57),Z3901⟩,⟨Z790,Z1787,(R u37 Z2716 37),Z4019⟩⟩,⟨⟨⟨Z159,Z4123,Z159,Z159⟩,Z1076,(R Z2086 u42 42),(R u121 Z3150 121)⟩,⟨(R u14 Z441 14),Z1288,(R u14 Z2339 14),Z3500⟩,⟨(R Z625 u5 5),Z1574,(R (R Z2562 u58 58) u178 178),Z3918⟩,⟨(R u65 Z853 65),Z1852,Z2773,Z4038⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4157,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1146 7),(R (R u106 Z2168 106) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z493,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2389,Z3651⟩,⟨(R u7 Z716 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3942⟩,⟨Z899,(R u101 Z1890 101),Z2806,Z4058⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R u84 Z952 84),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨(R u7 Z341 7),(R u120 Z1217 120),(R u106 Z2253 106),Z3319⟩,⟨Z540,(R u94 Z1530 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩,⟨Z765,(R Z1737 u42 42),(R u120 (R u84 Z2680 84) 120),Z4004⟩⟩,⟨⟨⟨Z87,Z4107,Z87,Z87⟩,Z1028,Z2026,(R u57 Z3116 57)⟩,⟨(R u1 Z395 1),(R u57 Z1253 57),(R u101 Z2307 101),Z3385⟩,⟨Z581,Z1557,(R u121 Z2519 121),Z3905⟩,⟨Z803,Z1813,(R u101 Z2736 101),Z4023⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4131,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1083,(R u121 Z2102 121),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z452 14),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u14 Z2349 14),Z3519⟩,⟨(R (R Z649 u69 69) u78 78),Z1585,Z2586,Z3924⟩,⟨Z869,Z1866,(R u120 Z2783 120),Z4043⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u71 Z1163 71),Z2185,(R u128 Z3245 128)⟩,⟨Z500,(R Z1388 u92 92),Z2401,Z3666⟩,⟨(R u7 Z723 7),(R u128 (R u94 Z1647 94) 128),Z2636,Z3946⟩,⟨(R u84 Z904 84),(R u101 Z1896 101),(R Z2830 u56 56),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z910,Z1905,(R u120 Z2839 120)⟩,⟨(R u71 Z320 71),(R u71 Z1174 71),Z2201,(R u128 Z3293 128)⟩,⟨Z515,(R Z1393 u123 123),Z2411,Z3696⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3952⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4091,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1000 84),Z1958,(R u121 Z2940 121)⟩,⟨(R u71 Z362 71),(R u120 (R u84 Z1226 84) 120),(R u106 Z2264 106),Z3325⟩,⟨Z557,(R u94 Z1539 94),(R u128 Z2469 128),Z3824⟩,⟨(R u14 Z772 14),Z1754,(R u120 (R u84 Z2692 84) 120),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R u120 Z2053 120),(R u121 Z3136 121)⟩,⟨(R u65 Z415 65),(R u121 Z1271 121),(R u101 Z2317 101),Z3424⟩,⟨(R Z595 u92 92),Z1563,Z2537,Z3910⟩,⟨(R u1 Z821 1),Z1822,Z2753,Z4029⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4146,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1125,(R u106 Z2152 106),(R u128 (R u94 Z3199 94) 128)⟩,⟨(R u106 Z470 106),(R (R Z1338 u92 92) u122 122),(R u106 Z2372 106),Z3551⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1597,(R Z2593 u122 122),Z3929⟩,⟨Z883,(R u37 Z1874 37),(R u120 Z2792 120),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u37 Z1909 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R u71 Z328 71),Z1184,(R Z2217 u123 123),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z523,(R (R Z1470 u30 30) u157 157),Z2427,Z3706⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1703 65) 101),Z2650,Z3958⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1017 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121)⟩,⟨(R u71 Z368 71),(R u57 Z1239 57),(R u37 Z2278 37),Z3352⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 (R Z1550 u78 78) 94),Z2488,Z3868⟩,⟨Z776,Z1761,(R u37 Z2708 37),Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),Z2064,(R u121 Z3143 121)⟩,⟨(R u65 Z430 65),(R u121 Z1279 121),Z2329,Z3445⟩,⟨Z599,Z1569,Z2548,Z3914⟩,⟨(R u65 Z847 65),(R (R Z1843 u44 44) u164 164),Z2770,Z4035⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4152,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u7 Z1137 7),(R (R u106 Z2164 106) u122 122),Z3226⟩,⟨(R u106 Z482 106),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2385,Z3635⟩,⟨(R u7 Z710 7),Z1614,Z2613,Z3937⟩,⟨(R u84 Z892 84),(R u37 Z1885 37),Z2797,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z947 84),(R Z1931 u166 166),(R u57 Z2923 57)⟩,⟨(R u7 Z337 7),(R u120 Z1212 120),(R Z2222 u123 123),(R u128 (R Z3313 u124 124) 128)⟩,⟨Z531,Z1499,Z2435,Z3756⟩,⟨Z758,Z1725,Z2676,Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57)⟩,⟨Z387,(R u57 Z1248 57),(R u37 Z2287 37),Z3372⟩,⟨Z576,Z1554,(R u57 Z2499 57),Z3902⟩,⟨Z791,Z1788,(R Z2722 u181 181),Z4020⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4128,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1077,(R u121 (R u106 Z2093 106) 121),Z3158⟩,⟨Z443,Z1296,Z2343,Z3501⟩,⟨Z637,Z1579,(R (R Z2563 u58 58) u178 178),Z3919⟩,⟨(R u65 Z856 65),Z1855,(R Z2776 u56 56),Z4039⟩⟩,⟨⟨⟨Z285,Z4160,Z285,Z285⟩,(R u7 Z1148 7),(R (R u106 Z2169 106) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z496,Z1378,Z2392,Z3661⟩,⟨(R u7 Z719 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3943⟩,⟨(R u84 Z901 84),(R u101 Z1891 101),Z2817,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,Z958,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨(R u7 Z342 7),(R u84 Z1220 84),Z2256,Z3321⟩,⟨Z541,(R u94 Z1531 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3818⟩,⟨Z768,(R u106 Z1749 106),(R u84 Z2683 84),Z4005⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,Z1032,Z2029,(R u57 Z3117 57)⟩,⟨(R u1 Z396 1),(R u57 Z1254 57),(R u101 Z2310 101),Z3386⟩,⟨Z587,Z1558,(R u121 Z2523 121),Z3906⟩,⟨(R Z808 u78 78),Z1814,(R u101 Z2740 101),Z4024⟩⟩,⟨⟨⟨Z180,Z4140,Z180,Z180⟩,Z1088,(R u121 Z2106 121),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z454,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u106 Z2356 106),Z3524⟩,⟨(R u14 Z653 14),Z1586,(R Z2588 u122 122),Z3925⟩,⟨Z871,Z1867,Z2784,Z4044⟩⟩,⟨⟨(R u7 Z303 7),(R u71 Z1165 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3246 128)⟩,⟨Z503,(R (R Z1389 u92 92) u123 123),Z2404,Z3670⟩,⟨(R u7 Z725 7),(R u128 (R u94 Z1648 94) 128),Z2639,Z3947⟩,⟨(R u84 Z905 84),(R u101 Z1898 101),(R u120 Z2833 120),Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
