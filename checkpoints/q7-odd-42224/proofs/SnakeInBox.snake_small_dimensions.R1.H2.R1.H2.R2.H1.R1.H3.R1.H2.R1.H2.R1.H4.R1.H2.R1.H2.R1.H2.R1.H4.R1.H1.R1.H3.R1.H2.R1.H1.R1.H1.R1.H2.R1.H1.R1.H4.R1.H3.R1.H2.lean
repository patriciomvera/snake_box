import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2294913 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455112319016) (lf 286725) (lf 286725)) (lf 783718705347707014) (lf 647239) (lf 2072769)) (node (node (lf 3288473609) (lf 139651399532616) (lf 3288473609) (lf 3288473609)) (lf 35737416605737) (lf 68725987057755) (lf 3408169)) (node (lf 88520954929301) (lf 104466222637210) (lf 7315431461) (lf 3539285)) (node (lf 53330676293661) (lf 565315) (lf 7449960495) (lf 12080701492))) (node (node (node (lf 188423) (lf 102266661453876) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 1008921229322190992) (lf 3514795)) (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 864788446912512144) (lf 105181121517887267174711324) (lf 3178801)) (node (lf 10404369013426501156891) (lf 103915996946589) (lf 1908841) (lf 3457381)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 1657385143260282928) (lf 15435874311))) (node (node (node (lf 110511187435657) (lf 13893058618) (lf 110511187435657) (lf 110511187435657)) (lf 11068532859376786292772) (lf 14765695124) (lf 3358995)) (node (lf 46732801122309) (lf 103916265447573) (lf 69825498701911) (lf 3522875)) (node (lf 6936696433977169445004) (lf 69823350956079) (lf 7315742763) (lf 3482023)) (node (lf 1400995) (lf 1044949476249747592) (lf 1900728) (lf 116558433779736))) (node (node (node (lf 112161729937549) (lf 139650862661696) (lf 112161729937549) (lf 112161729937549)) (lf 4228243495) (lf 6510272537) (lf 3326235)) (node (lf 5838725143) (lf 106115288703129) (lf 6510338081) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 893005) (lf 3539325)) (node (lf 3557072901) (lf 6241755205) (lf 2089087) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 102266124582956) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 1695943) (lf 3187075)) (node (node (lf 82209907429036952849055752) (lf 14362992726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362477613) (lf 53332555767885) (lf 3522857)) (node (lf 101715094446217) (lf 106115557187757) (lf 195720049623076) (lf 3277149)) (node (lf 53330676293649) (lf 5167980613) (lf 69826438324327) (lf 12886007872))) (node (node (node (lf 1237127) (lf 12080242740) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 6107619411) (lf 3293449)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 121510733455517) (lf 3473717)) (node (lf 119859250970779) (lf 9298023808194401697964) (lf 7047274569) (lf 3408231)) (node (lf 8265006124671624741008) (lf 1035945575865442438) (lf 974931) (lf 17046683655))) (node (node (node (lf 1155085) (lf 126456320278586) (lf 1155085) (lf 1155085)) (lf 130304007577765) (lf 5839052823) (lf 3178773)) (node (lf 117110136316053) (lf 103366442524820) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 8117414157133615890572) (lf 8523341883) (lf 15906726059) (lf 3424627)) (node (lf 2751766563) (lf 876611) (lf 8389615675) (lf 138548666662936))) (node (node (node (lf 1433745) (lf 14362001475) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 5704851481) (lf 3440927)) (node (lf 117658348609670) (lf 12416622745) (lf 53332555735073) (lf 3293515)) (node (lf 10671579287) (lf 1144019871287591070) (lf 7315497005) (lf 3441023)) (node (lf 99517413499043) (lf 6241755149) (lf 14093884496544902529118) (lf 139648446742556)))) (node (node (node (node (lf 2483101701) (lf 11543371820) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 5436448841) (lf 3260675)) (node (node (lf 11879456905) (lf 15436734566) (lf 11879456905) (lf 11879456905)) (lf 3288670225) (lf 53332555702301) (lf 3260715)) (node (lf 828750302635278472) (lf 139100906021045) (lf 13208400242012188368966) (lf 3318163)) (node (lf 106113677910169) (lf 5167947781) (lf 1144045712696787118) (lf 1695751))) (node (node (node (lf 22541129293829) (lf 123157382692916) (lf 22541129293829) (lf 22541129293829)) (lf 102816082665643) (lf 51132995624981) (lf 3162383)) (node (node (lf 29139004465171) (lf 139653010145376) (lf 29139004465171) (lf 29139004465171)) (lf 3959840803) (lf 123709890863261) (lf 3408183)) (node (lf 10478164982626875768844) (lf 1564735) (lf 7047028777) (lf 3359083)) (node (lf 2885984291) (lf 44535120437257) (lf 679987) (lf 94568200896536))) (node (node (node (lf 42334217674757) (lf 109964048269376) (lf 42334217674757) (lf 42334217674757)) (lf 8707709976289488486540) (lf 14899929286) (lf 3326231)) (node (lf 116560313385109) (lf 7986470951) (lf 140202699579551) (lf 3522881)) (node (lf 4228128799) (lf 8523341855) (lf 1941613) (lf 3187075)) (node (lf 24741763391493) (lf 1925325) (lf 2072701) (lf 98966515908636))) (node (node (node (lf 1433759) (lf 17046683715) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 6376087579) (lf 3359011)) (node (lf 1677910037) (lf 12416524441) (lf 15101321377) (lf 3178833)) (node (lf 1318945) (lf 175926223028272) (lf 68726792233005) (lf 10201653272)) (node (lf 2751782947) (lf 14832738501) (lf 14093884494345342271550) (lf 105564391079976)))) (node (node (node (node (lf 2483200005) (lf 123156845821996) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 6510223433) (lf 3350935)) (node (node (lf 14027202705) (lf 17047347326) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 68725718556701) (lf 3391789)) (node (lf 32437539397651) (lf 106115557138605) (lf 131407277777095) (lf 3514795)) (node (lf 123705863938201) (lf 13691846853) (lf 7449747505) (lf 14362001415))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 26941055131685) (lf 51132995510293) (lf 3293455)) (node (lf 29138736029701) (lf 169328347856916) (lf 139103053652125) (lf 3522871)) (node (lf 88521223348365) (lf 69823350956091) (lf 128108608430249) (lf 3375473)) (node (lf 11476967587) (lf 110514274869385) (lf 1040503) (lf 10201096216))) (node (node (node (lf 9887797121270329483268) (lf 117660629778496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 122060220711062) (lf 3522841)) (node (lf 2080579607) (lf 1396180759026647062) (lf 1843297) (lf 3211591)) (node (lf 6375596059) (lf 140200686117051) (lf 8389501035) (lf 3416479)) (node (lf 2751766533) (lf 128657491869900) (lf 1711436586065690716) (lf 109961632350236))) (node (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (lf 3288719405) (lf 14967070875) (lf 3227943)) (node (lf 2214797333) (lf 11585104751532957909018) (lf 1925351) (lf 3375445)) (node (lf 53330676293663) (lf 175926222913568) (lf 130307833036972) (lf 11275395112)) (node (lf 6912548903) (lf 14832738445) (lf 2089213) (lf 13892911144))))) (node (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (lf 1035923583015338118) (lf 778319) (lf 1843393)) (node (node (lf 3288604689) (lf 14227767375) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 53332555816989) (lf 3424553)) (node (lf 84122774184073) (lf 103366643761306) (lf 195720318353476) (lf 3490139)) (node (lf 35736342700049) (lf 581699) (lf 8523735143) (lf 12482723847))) (node (node (node (lf 319495) (lf 105565196386356) (lf 319495) (lf 319495)) (lf 1400875) (lf 5839167571) (lf 3547567)) (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (lf 434227) (lf 123709890978005) (lf 3375413)) (node (lf 102815008792731) (lf 139100905971885) (lf 860263) (lf 3506533)) (node (lf 123708011454617) (lf 127008023060679) (lf 1657385142991847472) (lf 15436144742))) (node (node (node (lf 110512261243017) (lf 116560715481146) (lf 110512261243017) (lf 110512261243017)) (lf 11068532859376786292748) (lf 14295793812) (lf 3424531)) (node (lf 83418980732527781374738436) (lf 103915996881045) (lf 69825498701855) (lf 3277119)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 8255299691) (lf 3539313)) (node (lf 1351717) (lf 1044949476249731208) (lf 8523849851) (lf 117657945423896))) (node (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 5839069209) (lf 3391773)) (node (lf 84023517438318590189256710) (lf 12953526453) (lf 53332689952801) (lf 3195211)) (node (lf 10805829783) (lf 864796144299262110) (lf 892973) (lf 3359103)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 69827243663455) (lf 123155772080156)))) (node (node (node (node (lf 1327238) (lf 105564659515436) (lf 1327238) (lf 1327238)) (lf 10920688686960707141640) (lf 1827023) (lf 3195139)) (node (node (lf 10805715085) (lf 15033172047) (lf 10805715085) (lf 10805715085)) (lf 3288702993) (lf 68725987057749) (lf 3162411)) (node (lf 720660063086346376) (lf 106115557187741) (lf 195720318058532) (lf 3211615)) (node (lf 87046200935750735069642768) (lf 5704851525) (lf 110621361574202983892762670) (lf 1105987))) (node (node (node (lf 1368199) (lf 13893009460) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 5839151123) (lf 3326217)) (node (node (lf 15944596496403) (lf 139652339056726) (lf 15944596496403) (lf 15944596496403)) (lf 483379) (lf 139103053766813) (lf 3506485)) (node (lf 1286173) (lf 9298023808194401697948) (lf 7047274537) (lf 3424615)) (node (lf 8265006124671490523280) (lf 1646665) (lf 974899) (lf 17046757502))) (node (node (node (lf 15944059559941) (lf 138550948364346) (lf 15944059559941) (lf 15944059559941)) (lf 6936768500368374268044) (lf 52232641470487) (lf 3211543)) (node (lf 117110136348821) (lf 101167217803412) (lf 105785658228184424395685918) (lf 3440961)) (node (lf 1302559) (lf 69823216705583) (lf 1958123) (lf 3539315)) (node (lf 29140078338083) (lf 12175328519692063703106) (lf 8523833451) (lf 139648178307096))) (node (node (node (lf 1695889) (lf 15033172035) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 6510157849) (lf 3178785)) (node (lf 1253401) (lf 106115288604825) (lf 6510223393) (lf 3342667)) (node (lf 12819095707) (lf 1581121) (lf 8389501005) (lf 3473791)) (node (lf 99517413531813) (lf 100344827939109294114897932) (lf 14093884496544902529086) (lf 94569274638376)))) (node (node (node (node (lf 4630585349) (lf 13892943916) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331913224) (lf 6510223437) (lf 3285391)) (node (node (lf 14026940553) (lf 16912449615) (lf 14026940553) (lf 14026940553)) (lf 4362477585) (lf 68725987057693) (lf 3309867)) (node (lf 828750302635262088) (lf 103916399599773) (lf 13208400242012188368934) (lf 3342687)) (node (lf 123705863954585) (lf 5704818693) (lf 7449976881) (lf 1695879))) (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 46734814781461) (lf 3211535)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 139103053717709) (lf 3424567)) (node (lf 88521223397525) (lf 4362592315) (lf 7047028777) (lf 3457387)) (node (lf 2886000675) (lf 4899512329) (lf 1666398940255895602) (lf 98966247473176))) (node (node (node (lf 42334217805837) (lf 12885549120) (lf 42334217805837) (lf 42334217805837)) (lf 8707709974640019669132) (lf 122060220711062) (lf 3408153)) (node (lf 116560313417877) (lf 1396149972701069334) (lf 9371954918371161194702) (lf 3547567)) (node (lf 6375612447) (lf 96114251527134608856825886) (lf 893035) (lf 3219847)) (node (lf 3020234789) (lf 1794255) (lf 1711436586065690716) (lf 102265050841116))) (node (node (node (lf 1695903) (lf 13422420040) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 18143619768329) (lf 864792845361676440) (lf 15101304993) (lf 3211601)) (node (lf 18144022470681) (lf 175926223028256) (lf 139104127639725) (lf 10469212167)) (node (lf 56627600613411) (lf 15906480325) (lf 17114718431) (lf 11274838056)))) (node (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 5436416017) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 68725718491165) (lf 3440941)) (node (lf 50031738724379) (lf 106115557138589) (lf 128108608413863) (lf 3375461)) (node (lf 106113677893777) (lf 14228750533) (lf 7315529777) (lf 14362402902))) (node (node (node (lf 79791760533807327459983364) (lf 12482797626) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 24741897609229) (lf 12544200348022960848916) (lf 3326223)) (node (lf 46732801155093) (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3359035)) (node (lf 121506840682645) (lf 4362592303) (lf 15638012073) (lf 3408241)) (node (lf 1351843) (lf 1044949476249747652) (lf 974951) (lf 109961363914776))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 6510272597) (lf 3162395)) (node (lf 5838675991) (lf 1396180759831953430) (lf 6510338141) (lf 3227975)) (node (lf 4228112407) (lf 140200686117039) (lf 7315742765) (lf 3441021)) (node (lf 29140078338053) (lf 1679437) (lf 208915598770268) (lf 10469629980))) (node (node (node (lf 1140957193) (lf 123158724870216) (lf 1140957193) (lf 1140957193)) (lf 35737416622121) (lf 122060556427418) (lf 3260711)) (node (lf 1677893641) (lf 94905178124557991190806554) (lf 1892515) (lf 3391829)) (node (lf 35736342732825) (lf 12953575585) (lf 1957999) (lf 11543085063)) (node (lf 6912532515) (lf 15906480269) (lf 2089185) (lf 116559507521576))))) (node (node (node (node (node (lf 548899) (lf 139649252048936) (lf 548899) (lf 548899)) (lf 1384489) (lf 909391) (lf 139654889996480)) (node (node (lf 5436088337) (lf 14228774996) (lf 5436088337) (lf 5436088337)) (lf 3288703017) (lf 68725718605909) (lf 3457321)) (node (lf 101715094462613) (lf 104466155389082) (lf 195720318353444) (lf 3178845)) (node (lf 53328528744465) (lf 680003) (lf 7449927727) (lf 12483354682))) (node (node (node (lf 581639) (lf 12080144436) (lf 581639) (lf 581639)) (lf 32438747504683) (lf 6107603027) (lf 3178761)) (node (node (lf 5570256915) (lf 123159664394326) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 123709890977949) (lf 3391797)) (node (lf 120409073885339) (lf 139100905971869) (lf 7047274569) (lf 3539301)) (node (lf 8265006124671624773784) (lf 963883583378350214) (lf 1657384043480219696) (lf 16912449543))) (node (node (node (lf 756688309946753158) (lf 117660227125306) (lf 756688309946753158) (lf 756688309946753158)) (lf 11068532859376786243596) (lf 120960574849172) (lf 3473683)) (node (lf 99516339658901) (lf 846777897163456660) (lf 69825364451415) (lf 3350935)) (node (lf 8117414157133615939724) (lf 4228341807) (lf 7449960491) (lf 3359091)) (node (lf 24741763391523) (lf 630851) (lf 8389615723) (lf 123155503644696))) (node (node (node (lf 1187975) (lf 1695811) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 6510256201) (lf 3490077)) (node (lf 118208171548823) (lf 101716973658265) (lf 6510321745) (lf 3244363)) (node (lf 12819112095) (lf 1144019871287689390) (lf 8389501005) (lf 3383707)) (node (lf 95119098552483) (lf 5167947789) (lf 69827243663423) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 11543273516) (lf 872488965) (lf 872488965)) (lf 10920940892388331929636) (lf 1958095) (lf 3227907)) (node (node (lf 11879456909) (lf 15034081376) (lf 11879456909) (lf 11879456909)) (lf 35737416572945) (lf 53332555767837) (lf 3195179)) (node (lf 828750302635278484) (lf 103916399665325) (lf 1603340847951675428) (lf 3277151)) (node (lf 106113677910173) (lf 4899512325) (lf 1144045712696983758) (lf 13422362631))) (node (node (node (lf 1630343) (lf 116560312827956) (lf 1630343) (lf 1630343)) (lf 10994736881380318601250) (lf 1744981) (lf 3178765)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 417827) (lf 123709890928845) (lf 3522869)) (node (lf 10478164982626875818004) (lf 9298023808194401632412) (lf 860233) (lf 3457383)) (node (lf 1335331) (lf 44535120453641) (lf 1007699) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 139650460008506) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486564) (lf 47834326425623) (lf 3227927)) (node (lf 98966516727957) (lf 103366241058964) (lf 123710025195735) (lf 3473729)) (node (lf 2214846491) (lf 69823216705567) (lf 16040943787) (lf 3252619)) (node (lf 3557072931) (lf 1695949) (lf 8523833435) (lf 92369446043676))) (node (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 6376104027) (lf 3244321)) (node (lf 18143619768341) (lf 12953526441) (lf 12986944728738600452128) (lf 3440973)) (node (lf 14966579355) (lf 35738356162593) (lf 8389500973) (lf 3539327)) (node (lf 94569275629730) (lf 14027432133) (lf 14093884496544902398014) (lf 98967321215016)))) (node (node (node (node (lf 2483134469) (lf 116559775957036) (lf 2483134469) (lf 2483134469)) (lf 101716168335497) (lf 53331750395921) (lf 3293443)) (node (node (lf 11879587985) (lf 16913129596) (lf 11879587985) (lf 11879587985)) (lf 91880723694654925561987088) (lf 68725718556749) (lf 3326251)) (node (lf 1269787) (lf 139100906021037) (lf 13208400238713586106406) (lf 3408225)) (node (lf 88521223381137) (lf 97926090784102505085681668) (lf 7449944145) (lf 14227767303))) (node (node (node (lf 40133852209157) (lf 138550545711156) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 6241820693) (lf 3244303)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 121510330736797) (lf 3473719)) (node (lf 86322065875085) (lf 35738356244527) (lf 15638257865) (lf 3285391)) (node (lf 10699336765825203077155) (lf 99135754491495030974873608) (lf 8523800679) (lf 102264782405656))) (node (node (node (lf 9887652997286160605188) (lf 13893107776) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8707709976289488437388) (lf 14899929238) (lf 3424537)) (node (lf 1237015) (lf 1396180759832051750) (lf 8265145767599913156766) (lf 3178821)) (node (lf 2080595991) (lf 106115691405487) (lf 8389501035) (lf 3375485)) (node (lf 29139809902597) (lf 1925327) (lf 208915598884972) (lf 105563585773596))) (node (node (node (lf 1695919) (lf 13893173320) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14967087323) (lf 3309861)) (node (lf 2214797335) (lf 1531963) (lf 15101206689) (lf 3244369)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 139104127393965) (lf 10470088732)) (node (lf 3154452519) (lf 13758931085) (lf 17114587327) (lf 109962437656616)))) (node (node (node (node (lf 4630814725) (lf 138550008840236) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 6510223377) (lf 3449251)) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 105180088500219139439820828) (lf 3457325)) (node (lf 50029859659795) (lf 139101174472885) (lf 16040911047) (lf 3391845)) (node (lf 123705863938193) (lf 1630279) (lf 1657385143260479568) (lf 15033171975))) (node (node (node (lf 79791760605864921497911300) (lf 109963645616186) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26941055082509) (lf 14765695172) (lf 3457297)) (node (lf 29139004465157) (lf 1387137825643986964) (lf 1826911) (lf 3391803)) (node (lf 121506572181645) (lf 4362592287) (lf 128108541313192) (lf 3441009)) (node (lf 11476983971) (lf 936859236700815496) (lf 974935) (lf 10201194520))) (node (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (lf 3154468903) (lf 5839167513) (lf 3195163)) (node (lf 2080563219) (lf 11437512784544167936022) (lf 53332690051153) (lf 3342663)) (node (lf 6375596055) (lf 140200686117023) (lf 68726792478765) (lf 3473789)) (node (lf 3557138469) (lf 5436448837) (lf 16980353213) (lf 13892812828))) (node (node (node (lf 2214731789) (lf 126457259802696) (lf 2214731789) (lf 2214731789)) (lf 3288719401) (lf 1810525) (lf 3309863)) (node (lf 2214797321) (lf 855787295844155546) (lf 1925283) (lf 3424597)) (node (lf 53328528777241) (lf 12953559201) (lf 7449960551) (lf 11543830572)) (node (lf 6912598055) (lf 1695823) (lf 2089153) (lf 117659019165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967589650476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 1712335) (lf 3162371)) (node (node (lf 5436219409) (lf 14362001487) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 68725718605853) (lf 3506473)) (node (lf 101715094462601) (lf 106115557187765) (lf 1603340847951675428) (lf 3244381)) (node (lf 53330676293657) (lf 1613893) (lf 8523735087) (lf 12885426183))) (node (node (node (lf 1122439) (lf 109963242962996) (lf 1122439) (lf 1122439)) (lf 32438613270563) (lf 5704933395) (lf 3227913)) (node (node (lf 82814444134824463330082835) (lf 126458199326806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187619) (lf 139103053766869) (lf 3424565)) (node (lf 119857371906203) (lf 139100905906333) (lf 7047274537) (lf 3359079)) (node (lf 8265006124671624773776) (lf 1035941177416278150) (lf 1007735) (lf 16912539772))) (node (node (node (lf 900812294115631238) (lf 123157785346106) (lf 900812294115631238) (lf 900812294115631238)) (lf 103915728511147) (lf 1761367) (lf 3490067)) (node (lf 117108525703317) (lf 103366442524836) (lf 69825364418591) (lf 3375425)) (node (lf 8117414155484147122316) (lf 4228341791) (lf 13355992209000642732074) (lf 3391859)) (node (lf 29139809902627) (lf 876621) (lf 8389615707) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 14227767363) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 6510256153) (lf 3522845)) (node (lf 86871620378758) (lf 12416622761) (lf 6510321697) (lf 3260747)) (node (lf 14966595743) (lf 1144019871287689374) (lf 8389500973) (lf 3408255)) (node (lf 99517145063587) (lf 7315628109) (lf 69826438225983) (lf 138548935098396)))) (node (node (node (node (lf 1409359877) (lf 109962706092076) (lf 1409359877) (lf 1409359877)) (lf 10920940888539839889416) (lf 1712209) (lf 3252619)) (node (node (lf 10805715081) (lf 15435874383) (lf 10805715081) (lf 10805715081)) (lf 4362477609) (lf 68725987057741) (lf 3244331)) (node (lf 828746454143238280) (lf 103916399665309) (lf 1892455) (lf 3293535)) (node (lf 123705863954589) (lf 5704884293) (lf 1076488969238724782) (lf 13422878792))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 96218878664867) (lf 51132995625029) (lf 3195149)) (node (node (lf 46730922074131) (lf 138553498501216) (lf 46730922074131) (lf 46730922074131)) (lf 417811) (lf 123709890928797) (lf 3359031)) (node (lf 10478164982626875817996) (lf 9298023808193998979228) (lf 860201) (lf 3539303)) (node (lf 2617548835) (lf 5436416069) (lf 1007667) (lf 92369177608216))) (node (node (node (lf 24740957888517) (lf 12885450816) (lf 24740957888517) (lf 24740957888517)) (lf 8707655931444491223180) (lf 52232641372183) (lf 3277079)) (node (lf 116558702772373) (lf 4228177943) (lf 140202699612375) (lf 3506497)) (node (lf 2214846487) (lf 8523341871) (lf 1925291) (lf 3449251)) (node (lf 29140078370853) (lf 1794253) (lf 8523833403) (lf 94568469331996))) (node (node (node (lf 1433735) (lf 16912449603) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 6241869851) (lf 3326241)) (node (lf 13745439023113) (lf 12953526425) (lf 15101321425) (lf 3490125)) (node (lf 14966579351) (lf 1441187619047604256) (lf 7315497005) (lf 10200743943)) (node (lf 1368103) (lf 15906513101) (lf 14093884496544365527102) (lf 102265856147496)))) (node (node (node (node (lf 4630618117) (lf 117659287601196) (lf 4630618117) (lf 4630618117)) (lf 128104447402121) (lf 5436448785) (lf 3326211)) (node (node (lf 14027071633) (lf 17046683727) (lf 14027071633) (lf 14027071633)) (lf 97318524526761) (lf 51132995575837) (lf 3375405)) (node (lf 32437673631771) (lf 139100906021021) (lf 108203214782563847118569510) (lf 3490145)) (node (lf 106113677893785) (lf 117111747322053) (lf 7449944113) (lf 14228185172))) (node (node (node (lf 22541666230281) (lf 139650057355316) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 5704818709) (lf 3260687)) (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (lf 169328347856932) (lf 139103053717661) (lf 3506487)) (node (lf 121506572230805) (lf 35738356244511) (lf 15638257833) (lf 3342703)) (node (lf 11208532131) (lf 128106595147973) (lf 8523800663) (lf 105563317338136))) (node (node (node (lf 9887797112474236461060) (lf 116561118134336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719403) (lf 14430027926) (lf 3490073)) (node (lf 1677910035) (lf 1396180759832051734) (lf 9371954918371161129118) (lf 3227973)) (node (lf 4228112411) (lf 106115691405471) (lf 7315742765) (lf 3391869)) (node (lf 3557105701) (lf 1925339) (lf 208915598884956) (lf 10469531676))) (node (node (node (lf 927837191354318982) (lf 116561655005256) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 14832853147) (lf 3326245)) (node (lf 1677910025) (lf 11585104751532957909034) (lf 1013431976714698912) (lf 3342673)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 138554371817676) (lf 11274616839)) (node (lf 56628003282983) (lf 15906611405) (lf 140203706269886) (lf 11274936360)))) (node (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 101553310987325458780586000) (lf 3482023)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 105181121531399715726917660) (lf 3522861)) (node (lf 10404368998033204142098) (lf 106115557073053) (lf 1071984270166769830) (lf 3424613)) (node (lf 106113677861009) (lf 56630687899719) (lf 1657385143260479536) (lf 15033491552))) (node (node (node (lf 92919001391241) (lf 12482895930) (lf 92919001391241) (lf 92919001391241)) (lf 11068262641749675245580) (lf 120960574849172) (lf 3490065)) (node (lf 46732801187861) (lf 169328347742228) (lf 69825498701915) (lf 3440955)) (node (lf 121508719730837) (lf 8523358271) (lf 7449976939) (lf 3457393)) (node (lf 1368227) (lf 1044945627757707400) (lf 1908921) (lf 13892780056))) (node (node (node (lf 112160656195725) (lf 138551351017536) (lf 112160656195725) (lf 112160656195725)) (lf 7449468971) (lf 6510272585) (lf 3277083)) (node (lf 5838659603) (lf 106115288703145) (lf 6510338129) (lf 3424585)) (node (lf 6375858207) (lf 140200551866543) (lf 1024109) (lf 3506557)) (node (lf 3020201989) (lf 5436448781) (lf 139104060407996) (lf 116558702215196))) (node (node (node (lf 5435957261) (lf 138551887888456) (lf 5435957261) (lf 5435957261)) (lf 4362477615) (lf 53332555817045) (lf 3375401)) (node (lf 10330320810210796666888) (lf 104466222637226) (lf 15705358498) (lf 3490133)) (node (lf 35736342732817) (lf 7121298999747529801888) (lf 8523735147) (lf 12080021511)) (node (lf 88859811084653856798556166) (lf 663631) (lf 2072801) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2294913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2a329c2b90ca603fa52eca3914b7238c1b94a5988c222aa52bc30d059929560eb852f042528762938a0d143a1412529c2a305b1294618d82c4949f16bc2ec8a4d8e421412525c53b00860efa524c33305560dbc4718a38948f0a8c15b4a4581b2035c3074a4383ae2632520c38b0a0528fe19082c6931712f422c468593161a1251ec5d5147724cc2d24a3981b616f416b42fd82460bf2350c29f053201da14ac2950d42018a51bc5d5146b1c8428149918ba61c864c887208cb3157c2ea46558e9e1952311c6230cb118ce319806294670e7c2884a3181920b22517c0cb059104a60b68128945b1b2c3598a14945701741294a298ac6289e297861b8c361b2230fc61f0d091c7603186f10ea218c230dc61b0e39237e46f82128d071d3c3414a258bfe22c2511c21314430ddc46fc8df0d051b9637283ca943f05ec1b94a1d93061a0250dc38b0a5a1432384c52f005e084a373c28f06f107460e882128c271c241e586130dcd286606a899a868b07d41a282d4942f07e428a46578e32195a50ac5bb03f20b52509c2890ace28424dcc5c9069216e44dc85d49423172419985d511de0dc2507c02100460b6238ec71d0a09283629381f90419255e2d785ab12ad282e0c389390ba9282605d82be940f11dc09346c3860e0b1a304c085041a084c13080630c62182433586f1031600e420f46498c6e1cd436140c3800e030c30387510c912816266845094070cfc1b84917922e1aea500c6af0ea927fe3ba89fd89f6002a4fdc7d913f30e8c228426b812a09ac03b46e18c121b841e549f78b0613042f749f5852610742d249f3860211e42fb49f18b8617524f7c8f70ba927b63a7875a93d716e44f4c583035714ac45f41a5834a019c0d545f182da11e426b45ef8be2169c2f749e78b9e0bda4f2c5ab0b5e17b24f1c5af0a12236646c82b68333065c0cc885a8dfb1d3c37e44f582c613d24f0c5b906920b5a476c8ed0599277e11982fe93bb16bc2eb49db8b0616724ecc3a308b11b8e37183ca93af0aac19982f893ab032c4d74665861a0c02310c6210cc9274e19282c893a30d7c1b08076939f0d2443049cd82460c0a4e5c2330605272606389ae8ca3115c3cd46198ca20f2c1abc6190dd50d561aa8356938f13042f6490b92160bfa4e2c29700ed270e17280c5059127062b685da937f08fc1228541045924963b88924937b14ec46149bb88e211bc27649b98bda0d76494875486b70d6c1ae8076936f087c0db82209293252439349b588aa1f0a4d9c0c7021d26c6119824c935f12dc22049ad89fa0f624d5c601100526a628487210c3e1aa415f49a7864626960f482cc92cb07a44b246638eb2198a4d1c96b057d26860f58964933f0bc42e04935857e1a9649a86a4933b0ccc1b7499b8746115a49ac61b126926662e189978ada17524cac499132717242eb498f931e25da27ac4f5034d26463a0875c931f0f041df83970841263615182ba80bf092c12683fb00bd0d5e1ab807682cb09a40b280769317187c3544989880e10241e046678c46199a4c3c75d0d3b1d0434e49858e76260e3ac871c9303079c163497f8a1a25f638e861b0e7616924afc56d12bd25ee17289798a7617024bbc3c1077e0fb41cd497585de17024b9c64b0cbb1d4c32e46998eb21a624b8c47d088123c6478871c92df07ac16547818f02002a4b6c47d087925ae46386c892d31df4005468d8ea61a324b3c319058d259619182c692c71e5c442807692c31e24005495f848a141c34d871f8e9e1c7a4aec78500151a4632f87350d21256e41186011069256644e85fb114519ee39a867a92af24bc1b84955866623924a9c6af0cfd25460b68126929f0fc41cc494d8016252e0dd82c692931d9439c4947869217b24a2c5850afa250e03183cb0c661d4c371494187ae12ea49fc387088524f61b988e305ad24ee2578440927323bc1bc47178e321c5a49bc2e90b8124d6364837892671d5c39d493192521ce2497c7630bd524661bb876392321d8a496c9230a251cae3a7872a8d73188c35c492b8bba0b22494c7650ec5249e220844309660e62492c8c5058d248e395874f0ed12486393851282d305a4073491f82f60de248ec4bd0bd1246e3b486b38e9e1aca48cc7650d8d1ab631186ac8ca71a943ac86528e8b16cc2eb8745122f1d943aa49158932175a489c7450b652446031803d0c621d44312490f81960b32486c30f0599242e119800a921311f42e949078dba18ee03186190c7524160e782b69207077415b41bd837a080a480c6b50c3e1cb428948ff854a23f60eb82b691f715b428248f9830e0dca47bc61d0eb51bfe31086fe91eb0a9415c48f391de0dca478c7590d9123be36487578eb21d5a476c1e9001523ae2dd81d303f2141428988e98e36239e3b2872691cb16ec14081f906de0b54471c6c70d5f1d9435748e1837613fa46fc74f0d95183e00380630c161d4c319460d800e183c30648dd856e236e28288d98d52235e3a0872091ab0a9415b48d385460ae2368c6230da1234625384b307b1233e22c80d505ad1bee3ac86fa919b001c1e5860d0e9a1b9230ec61d0d4d232e2e485d48c2f001c30c861691931abc16b48c78eb21a92350c6310ea21a82462c1e70015230e17385c0918306e400548bf83f2144a45ec4ab09720f6245dc1fd0b0a144a45cc28906e1) (q (ReplayFast.packedGroup 6 0x28e43284aeb83860b1a572c12b0f621ed414082ab06660dc436386af125217fc3e285f90f9616e42e7858b0bda2b6c0ae84c1097e028c4b9c11f12e6038a32ec5ff0bf22b9432e882d15d3119c4184ae5959a210a55eca3905ae2864422465d864a0ccc57286c70d9a1abc4948abd0cba2b9e4518ae188ce22c232ec3330556285451c85b90b9e162c50782d50bd617b406a80d701b207d432e88171336206a32ec4050b9e04ac1408adb022a11c40a2811f0092197c32e86370e1600dc0c18089083a132255ec33315ca1b3433886c70d5e0c9455e8ae1103e22c444085df0502106429985510b492b9656c881915c7061c147837695c30ccc155858b14720354570846910f12b8622b8adf874e2b7627d86ec95b70a041b882f90d7a1b2255ecabd11392b66140837095af24a42f54ad592a60832569c9650e612b464b28710959f17fc566c467108d2b2e233887a9587266c55ec46b10ed27860fa8abc91cb23944f08ac308ce2b1c564c85f0c0622ba563c6010bfe216a562c60110152b0e3e48ac18c021eda55fc2250c1d2af60f8891091d7160c2b188ea9577074c2824ab983a6287255bc2850b49278647289e10f5a1f9c23385ff0fc527864f08ab38f5e200c23385ff0ffd28a614485a493c3278440e87b108ce17fc40c49e1850228a43e487b505560ccc1b886c70d5e28543e385ff0f8a119422d87bb0f8617e44f087ca9453119c3cb884b0bfe211a3cbc28102f60de436586550d8e1aec357846708d20ccc39f8ab308ce11743cb88a9115e22cc2fd89e1116d1e5e22e8a290556119c05b8ab705ae0b4c07f85a703e200cc01b82f90232045c2ff8796956f03542ff88a5156b266c4564ab390fe17fc43d48e5908620b447288a093c328642c548e5902a1fec3ef87c10556033c39689e110ae0ccc0bd88e509f6227a522c5b905a928a615581f5044a0b542d382f693c30c7417182c892ab124c0c0812c8f3f1fdc3f9860e8f3707343cbc86b11161e74307478f84fe15544a1478b8bea13da3bac29b05d60dfa3b8c2a30ea20ae43b2c8c70d610a7e15382a90c190a661848299053e0bf61aa82fd00ed1d662ed85d5090e126c2e286e48ea711dc181475185460b5a3a7c2a305a91d36119872c8e9708c411986c500ed1d26306856b0dc91d1e11989608e83074c514460982a2182239fc2ab12a91cd63cf800a8e671e9c00547318ee2002a396c79700151c663cd800a8e231dd4005470f8f56002a381c77900151bbe3c7800a8ddb00b400546e98f16002a0dec02b03790ea620483a8874b10241d243a788120e9a362c79300150e862008383074119de36286768cdf1b1433746618d8a1982315c6c50c550f2e38883ca80c71c4403140078e22001a314c7110c511b8e388870e8c231cd430846798e9a19e2326c74d0c991b6e3a686da8da71d4c371460b8ea6182a317c7530c5d18c63a886308d171d44345465b8ea2196a344c6d30d111a7e369869e8c8f1d3c323463d8e9e18f236fc74f0dbd19163ac86448d7b1d6435e44738e3211ca320c7190c8118e638c86388c6b1c6431a46438e82190a044c741011119c63a0873e8cd31d0439645478eca151a0dac765036918fe3b2863e8b671d2c2d946478e9216ca322c7470b65151e39885468c871ccc2a344738e0611ca1f5c6ed07d5190637783ea87971ba41e541b58ce206d20b0c66902c1029e32280a68c7f1904053463d8c86029a31cc647014d022631e80888c6b18fc04440638c72018a318c63100c5185631a8062800f185400346118c22001a304c3ff0c110d4e14783529223008452248eb8a4e23aa45dc01f122113d62dd88ba812f025c27a458b855627820ffc02303fd132e202858a8993100c264439587020e5201ec01f007900ee00f803a874300941d0441f87fe107a210c4030995038e01080e284d710341354047804e011a022c027008909b6203842081d300a407440e78052039a0dec26d0379163e206858e840300ac10042038056080a26bc40b09ad1636206858c8b2310342c844d588161352269c40b09a5281e09b8a068be3102c2f84169805205a2555c40b080e2aaa31bc63700c529ee24c8a7a95630aa415381d50c19182e3058006955f088c2a8824c955b02a40a14aab89ee2232554c59d0b4a15fc1488942954f15ec1394aa5932604543b082f90d831b4c36046bb8eca1aea0b2c09502c9244e3b289128d2b06ec005436788aa21621b2c36700e20d921abc22b07960d5c34a4aa3897a1142550c3f707f209424f6c8f7057d1c9e3b287270a211a9e4f686a6953f075c3d74a9d86b20bfa54dc39d08ad2a662bd85f6952f018c31887510cd523263b288c894f702fc53d4a958b06144a549c45311112a462e185d68c931b8436a435384fa0a441a9864900c518de39a8636951f0a8c50a49ed93da264a490c76512412a3646d82ba95170aec342820c95131034204851e950f1e8c0054a778b8629da542c47508a12a0e52788dc95030a8c4824a7f8052002a53ec4190b4929ee53b82b894f3035422a4a778d4e27b42eb4a7581aa29ce25e845494e30794119824a94df170c2f646078ea2181c00346d78e9a1b5a313c74d0c4d29b629d8043078529ae15180b50ca529a62dd88b494cf16f44554a6591ce1d52531c51511ce19fa530c5c914bf124c2eb46eb8dd6) (ReplayFast.packedGroup 6 0x2f5e2b68aba97ab0e2c298850297a707a439a4bd185f2028c5e7c2f705f2150408f86610dd52f362b3828514792f2e30188ac923f0a3c48f4bc9822e05cc09649458b4a167c20e841312892f1e1a482ab164a246c51c4bc583d225825e1c5830b6a167c10385129783157c5dfc38b146d2ef61558349142a246c5904bbb8b92061c14789390bad2ee62e4828f14152e8e4458ba2976f21ec1d188a4976b12f4537414d866e0dcc0a682f8868b0aac1a2471d8556036438e4bb38ee61f5c4a148e581aa23925d8c18706f109ee13d834106e12ebe1c981d90a112eb6117824c97570aac50a4ba9869217aa5d3cb4309fa25825d2c7a910e2250a5d1c79d10d6250a5d0c28d173f060c1bc46138fc60c8440c449d8c2612725cec31b06321f3a0aac15505f12e6e24a85650ba52e66378841e972f0ffc202859c972b070c2824b9390221dec406894297230a243f54b8f8382092a5c6c57d0a21074601981d0971707140f8820c97130b544f082d6970f060c30a4b85806607641094b8382ee0dca5c0c213035e0842115c54504551c761a382d68e0b167c2d282630e3a107a24fc705093d2dfe19c8aac96fb0a14147880a96f70d441a7863296f3075c2824b77839214125bac1ad12b92dce09580ce96e306041b942b38566109c3224011841a004410845818c16183431985810dc92dbe19c8ad896db0ffc20285a296d70c8c19287ce8c6b05dc19b8372830b061431a4b518b9e05745a84b69880a100c2f44b67870a244a31ac0370522107431a4b658b9e130c5a84ab38b9e0d2c2c385ea85f70bec55987fa96c7119c3d7467b8ed619a428843bf877e0eec04980448cbf173c2dc833305560dcc36386af0d7624a42c582d513ce0be45b085ed0bd6035c06c8263036611c408f81ff0cf6197a5b0c33916412d7e40e81e90e652d761528aec967f0a3c0c38b3e96b719c43544b598b0616d42f44b578aa614125aac5a309c617ba5a9c57f0aa6167a5a8c34d0bd92d3e2978aba80e301c403382a0969b160c5908b4b9262167a5a4c96b056d287e19c8a1e968f2274147818706f22d1636488c711fd19263248394968721541ec4b4191ea0ce459e4b3f8d4a23d259ec96b06e52cee19385de967319a43544b37839e24d259ac34106861852599c5270a092c9e1098b270d012cc622e882e965f15842d24b2d8b9e0ce44e34b2b830e05ec3f14b29930a167a593c9830a112c962e789c69647119c4564b218b9e2b4a58fc213005e0efc58ec3870a1125fe1428563083225fa23fc47f09121baa58dc5cf06720dc43b18ad29633116c3e14b1788ca1eea4e3c5b7138d2bde29a85c095a716d42c185ea95832b4c3d842fb85f62b044508af70f912c562dd81f90a4e1452589cb050f912bde42f860315ed2c46234883c961f12fc2618942961b00e42998212958714bc2824ac185f62b0c560463f8066083a141c42701ae18fa026c283009a0912585c601161317e44304acf88ce215a561c60110ae119c56347978b7207d42c382d5123617aa17dc2fb0f2e22843e4884b01760ccc56788f48f2f1e5c5614ae788ba21123cbc2a306661e5c5848ae715da241440a4b098f622b6e56c86c9118e24123cbc2a30f2e2b6c5738aed0fbe02d415c4aed81760ae2573c333159d2b6e3cb823706660a8c09585ff0bf22b6c4518ae70b72173c36386af0d7624a42c5874f13ce0be42f685eb01ae03640fa81f10a8a11c4348c11f0d2208aa56dc333054602ec15c86a3118e1abc3648373030e2bb4458479786660a8c3e087970f5a02fc15c8acf918e1b24556c28f06e11e5e19982a3064e17e43e585cf051e280c36386c90d76231c17c82b9022a2ab217dc2fb11421f244258acf103a2b6c3cb87e695b704ac56d87c8960f158c50d4adb86660aac56c86c70d5e28e44948b05115e17ec45b85b90b9e162c56d85ed01ae0364238811f099219843894b0588ce2282567cacf11412c0e4598b0189f61cca57fc45d11512bf63998aef83d20b1a567c2370f922b3c5778afb916e2be62fd8af788ce22ba577c333055628544598a391152162c06a899b15c711a443f4acf86661f2435786c7159e22dc2fd8ae3115d2b3e35987690d5e1b1c35a861f0d621af419987c911261e942dc85cf0bd617b4577865188ce1f2217dc65105f62b0e4218acf0f690bee56187c10bf21f2c2e785b906660bec35987690bf21f2c2f585830f8e26d627d873085f70a3c2fc87cb0b9e16e42ff87c50f7a1dbc19982ab046e28542c582d50f8e03540fa81f1136a1db43b586d10d8219c41bb818902f2018c31b86930c9e116c06a87c301c6266c05187bb05f614cc20c822b0a8216924dac5f90f9617fc3e285ed097a13044da4af592ca1cd2579c9650e592b0e2fc85ff046e2b0c19986b10d6a1abc35986bd0c3e1b1c3b48ae715e62b8c4584af3866616e42e785eb0bda119c20285cf06661e74577c28f0b0e15fc1bb81770306018c31b86930e1a2bbc578c45d09912bbe155847105f608ac0f881b101fa082a573cae311392b0e2fc85ff15ce0ccc1558a15147217fc2c580d51586119c576c2ab0666162c06a8a1514722294456899b08d221ea572c41312852b0e44e889b1586227a472c39d08a51df62a2865d800e1a4c115465191ca2b9432e8029005a1df43c2828105560ccc1b886c70d5e))) (q (q (ReplayFast.packedGroup 6 0x323e1b88379182e0cec0c489429883122c6208842991b0a8c5ec4c8b8c0617ec41c884d191304144258c878b86157c14785d511de280a611c28d03120de24abc33f1846160c1478956990b180c4234c83850a28ea640c0a9127531fe054897098fb0afc15b80b9053d31ee05480b512761f4a63cc6330c2a182c14f80ad05712de62af8b78947728ec2ed45598ab21b92629c92911ce21242da81051096170c2c185e918a62a8a63bc1d70a1a278c5ef4c758a5e075c1064c738a420414425853714ca2122638c387088931b62aa8c6c98df09fc3c7894318db17142ea4c6b8b0e15fc4a14ab1857e2ac415c4c3b820a212c2af85b70a4214dc29d8849107a10641cf8c3a98d3106429489da98cf04142af884a98cb14dc28f4c638abe14b451e4c618a5e2de262dc9230a2d29962af8a3314ca27c2620c47d0926310261bc5230b6a30da54ac523152928ce2db8583146531161e7847517e530f61bc85a50306107a61ac1870dcd30c60548440985f170c32c4bf78e42176a58fc47d020a212c30188470916124c421895d8fa618a60658440807b070c15a836b020a0b2c05480c901961ed44ae87d3035a0b1c19682370a0205ec082884b107620fc311884d0bf6211c249803c8c4727c419f88f2807b00745f485db051e0a4c13f876103c62444311867501fe18a41d9803c8ce72fa42ed828f052609fc3b081e30da219cc60b8630924f032416543ad873a00bc290840f075a20f41de88d1870e140a33dc5fd109907de27d895c820b17fc423892703ee041441082e9187904162fc884d0c0220e419f85b90bfe249c0fb8847163e1ed417887ef051e19ec06a8105189606043e989af08ca210a33dc1f7124e2c7c3da82f10fde180441c828f0bfe19ec1d588470f0a1194421845711a20e9a58fc5ff185e07da56acc4511f119ee423845f108907de49385ff108e19ec3f782f10f6a30c4493867b0fde0bc40fb883d0a462124467c3a318bd19ee29781f7907a249c2fc884d0c0220e42ff8847186a07dc41082e705d21fbc3da828f030e16e419f83770d8e239c62d8c5e83ef17e4426860110720cfc3008839107a30d433d89270b7e17e42ff8847051e20f44268783107e16e41518c6102f206245fb8b1f0e7a1da40fb884903ae2d542bd851f03de2b5416a41f78b72111c2c188cf03ed2fde2dc839d074621242c18bf698c30a8c1478c2106ee212436583a3163d19ee3f785f9109a180441c8927067e16e41788c5f073a0e8c42485830cf60e8c42485830b72316c39786b90bde29d43a84c5f88ae3176228816f01cd316e1ce83a3109230de2c18510986b249c30088390bfe211c4228c37051e1fbc1788c34986f1e1441e8c37075221142ff884708b6118442187b511a3249c17887ef0c0220e42ff884709f2234462d8440986f17e442688450bfe249c2df86011072211c61b82f105d21fbc410828f067e2c7c365837708b6060442189c90fa52c7e14786830e3e075c58f4c578c6218b402b4bff8b962ffa628c34104fe0dda626c58315a617bc2e58b0e97ff17344a1492d8712140a467c5830b721cbc39586b90ed22b4c2f785af097a233a493c5ff0c0220e42fc884d108e17044968c570b72249c4248583189a2ffc41e846b08ca1ed4628884297ff160c2dc85210a761fbc14781f917fe144c27588e70e72168a628c5f9109a16e42ff845708a2035407284bd09ae17bc253876d08821ae40648c50924f17fc30085c11072211c29a8537107a1fbc2358465051e1ed4421892718b702a406480c710421f4c0eb8181126931662538440989b21242908785073a0e9c629853b0e5e1fbc368828f06ee13ac6264c57867e213262ac5cd0bd1314e4248521073a1442496c521109a211c422845f107a14d429d8849125a1fba572c41d15c924b62c185b7067e07e449689f69667075c5994c518ea22082627c18109d9313661c85a298970ddc47187509893106429985a2988f060405f8379188b25ac15c4c438ac6167a352c8fd03021a9247ec2a311f931065fc87d2987f061c1bb4c3d88d61ed261dc58313b630e64a48510986f211c61ac4610f6930ce29d846b107930c62308844985f11ac4234c2d81761dc2615c281157130a60ee8a46984f0e1c21e4c258ae60f62611c28f067e28b450149018a5607e42c1890105b1234642088d098432854471837697ff14ac5ff4c1f92362b4a60ec28f1619253e4a7844091bf237c1bc4c1b8c8e1d6a60ccc1711c61d3a60bc33d182b05e41b94c138ce21b32608c2890ace0dd447785d4981f0dcc4b58b5c981b0b9c6004c0b8c16302636c83a0980f078415d4c058b7202fc19f877098070a8c19f82d6980307ac18682c697ff0a3c2c185b503f20cfc1bb85130cd21b3202cc12d0262055c02c862f0c652ff61d086db0dc907de289851103ee241e48383a097f7058c0734bf9818e11025fbc1f9142a145c5fac6690d692fce1cc843c957716bc2f5455b8ab62aea5f8c429085623325f7c1d3050a158c50e4bed855a0abc3054beb8ba617142e386ea97d324e42ed4be786361f4a5f2c5e9126216725e1c5c30a4214d4424855f0ba61d543ad875d11ce1c7c3388bc30a092f8e4f889330b3d2f865eb856d17bf235c3ae85d497bb16dc26085e897b71754499859c97b3157c0eb85d511ee0ada5dcc55f1771) (ReplayFast.packedGroup 6 0x231c3ab8751163f169c48e43ad875a2114573c1f70fde00f40758785159b25e42e08537074e317a4aec03d12ba05dc301883892bb180c2fd8839109a0414425867b8abe188a1d6c1f70fde00f41d682a310420b9c231897910790eb601e83ad14721acc3b485bd020a212c23088470bf621342638a6e875b0cf41a8867b107107de1d681f6923b0ae463f85d6875b14ac1d68839123a20842fe884d159a2574082884b075a20e458f8bc2959b0eb441c82e30b81247656682a3075a20e4082884b0bfa21342e1858303f216ec480851301aa1cac22a876912392b3615181f90b7600f4082884b108a036c16c86b113062de2539c6af11ce0b6428a89e181aa2a6a4b3c2e312cd257601e883d08c621142878785074e03ac62f43ad86d6081401e80eb020a212c1d689e1067e21342fd884714e6210c2e082f312ba278419f884d007a0a3c2fd8847030e04144258abd8abe2fa24aec47d09262572539c03d13c20cfc42685fb159927864f0884d0bf632fc42349e1957a210c53989e1107a00f4082884b0b86330c42483a315cd330e6608ad2997f2af44218c8988ce00f255ec9e1107a0eb41b5803d040a03ac082884b0b820bcc644884d0bf6211c0c3828f06ee1b1c36486af13061d5c65f80cb0fa6124c2eb89dd0b4e285455e8848997f110c1c38cbe993f327c3644cc18ed619a44f54a73807a03ac5398c5f108932fe2af852f0a0532ee26880e694e700f4539884d0bf632ea65ecbed0c6529ce01e81051096170c2de80db03ee07e45398ad29977118442349e1851e14c44f04a7392360b6a4f0c03d007211ac42385fb109a16e419f89e103f207de0fb884893c300f4082884b0422278433f80d501b624a44228a7314dd2d2e5a585ea99571d9c4c1850293c308444a982da875b00f41d688490a6a20f44f0833f109a11ac6594b81890a250a4f0c3ad10920a3c082884b0abe00f429a883d007214843c1883b107e32ac1088b81170a29544108aad0d921b2c36689830eae195433885a50832106c42389e11976210c65c87d302f61d6407f80ab0c1932ee082884b0abe2f5265cc0cb127532ae14786830d960dc21d6c03d051e14840fc83ad107a00e4108867f11ce27ac42686830d96298e01e8379030e32ca1d6c28f03f216ec290803d020a212c3c1883b107e0eac2af8a1d03b207241d6833b19561ad43ae8a6305b232de2d785d494c707e42dd80d701b6244430580370db208441d08a62875b0414425855f051e07e42dd8521196e16bc50a86b10d6a260c30f86690ce2084428a83ad0b4932de082884b0abe0a3c290803d076a213465586cd187e32ce2fd884699570414425855f051e07e42dd85210c3e235c33486710422140c28a85a5005e0e1c1ce840f07790ed65698583169500f6082884b076a20f465587ef196620e401e884d0b860cfc65b85210a6a21241478ad30b06157c5a54cb7996620e401e884d067e041442585b90b8632ac3f787b5126e208464987610cb1324e15186d10d5a1ae46498370807b32ac3f787b5076a20f4082884b007a16ac2d385bb109214d449b8bd9104100f66338cab0fde1ed401e8937104214bc0eb88db11f900f66598839020a212c65587ef051e0ed441e8783107620fc2908535109217ec4238c8d007a1cbc39486d10eae0de427485da807b20fc41d8783020a212c65587ef196620e414787b5143a075c41082e9191a104c20781f9076a20f428985150afa0e7465b8503070e00f41de8843005e122c10885db0eae1a0265bc7250e3e1b443ad8c8f196b12042ed4cb38cf632ac3f783b5107a041442585b91966148429a88490abe07e42c18bc30a261ca44c1850503ae2c7c4104cb392ea1ed2655c3b5107a1ed4654c53b133d329e4948ad298830d7456943b58f6a0ed43f782f10756041442587850f0620ec41f8ca7195232ac41085fb0bfa211c41c84190b82148429b8c6710920e9c64685bb08be2114620845708a2176c06a84bd0eaa1d7c35787170ea20db42764caf946a176a655cca90bf6211c6558cad8bfa20e2655c105109632b41788783107620fc60b8cab195e0de41498c670baa176c2e38cb1891e31ba657c419020a212c3c1883b107e0db44cf852118ce3232656c2f10eb61c7c63385c10a4229042818505007a210a655c37106e60a240c088090fa607ac51f4ca985e20414425884d0b8616e463389f10eaa32a44948cab107132a63ae86711951329e3da83b50fde1b1c36486cd12521d5c3388ca7107217f4178884d195317046548537109132a63018847083214a463389da994f329c1788105109632a442685c319570cfc2f585c10a6e160c4244ca9820a212c2fd884718ce31042ed4ca785e216ec4248ca58a6e1702651c197018e0432650c4db0ba5327e3ab8c2e993b120464dc5c70bad32662478c978aca176a64ac5d70baa0f9c24086e499270b5410382b6925b1b2446388fc876b1ed41da82e9125a2082646c5a5147628f43a18481091e17143688c8e99170a3c106492d820a212c29881d711fa157c46d43b58f6a322c42385c1020a212c62085210f0620ec41f84190abe28ec2ed8275051e0a4413e82850eaa1d6c3ae875f10722024494871f0ce21c5c2fe859d109a15fc2e185b9125a2c3c6498319191a2082104c3b504121432649ca6f09da0cc4648c17106fd)) (q (ReplayFast.packedGroup 6 0x263e4c4898e97fb100c5fe4b798a562de23c2c3810f092fc61c28bf0974b225c5d24bb38fb62eca520c20505f50bf618582fc8f3f1ddc3cf4a338a4628ca141c2af050514962928a4085bb16e416e459985e2166268dc0cb0e5934660628730875300b41d443a7805a0e9a19ac37106f20cd465ec1890c292e3621284270c2e1b7437583a11719322e2958c8a806700dc0198cbc9a2f083468ac685056d344e054893e9a230ccc3b840978086044c1e08097021d343e19983729a1b296c3a74b3d8b920ccc59e4d0b83d21c3a074c067007e03a40884cf38ace33ca684c89907b1341e4138d0588be20ba2a3c59b0a8d340e4c0870e98ef157c63b49078b06148c67b8cfb0e361c7c20e88e70e7a30dc680890697fb130425f8bfc9a03158c13c859e99ff00a4016845699fb1cac3b48b2099f7158c67b898513b50e9601683a499f30c5c2ef4cf783ba158c6444cf586ba2c82679c7570bb533c61c4838d119933be2e185e899c30c3c6704ced93021cca675c1dd057930e661c859c99d3070c6724ce199c21752657c44308820e1c23e8cae929f253c2214ce783860b2a672c55f17be32b24a4c9490b3d338e0e5860c926724cc2e94c538b86157c6294ce18b9200d266fc9810e6933762af8be299b726142824cd9858e335e0f3896899ab0c3c1644cd383ce1c3a668c311006a2cb419c8918999f079c39a439b87e60e6a666cccb05122c2c42f4ccb903a17e440f4cc990ae0a2440a4cc790ba0a2440d47218abe1c846564cb386fe09cc0824cb190ae18044504ac7958e22ba656c55f1911326e2dc8b7b0c66130c2f64c898a461412101c9b70405319e2af85c318cd2a562da8a9498cf174c2da8c6698e70c841624c678b0631063aa88e718750b76155834905b930ee291851296332c64619cbc3113a118444d4bc388ce11744524b198f822c643e245998a76010c110454795ca16642a3425783120db417b81b104ae183a59ec2ab142a2c7650085d696231d7433887551252148c2c189db09be17a2573c047022128fe38f850493531fec3ff845b0ff9234605f80b50f8121162e18a5e8fbb1f741ec45398a720e8c28f4843942a28e43e3483f80161c64376802908b120f6190890e9077075c15480ad05752086468843c890f121c64d4559857e0adc05880bd0b5e0a9c4ee860d0baa121c24d855890132c7421e47858c0e1b541ca41638226058c0874783888210f40548387135117660e681e1053e182c1d6c0b1057107de0e6860c831b075c28641058336063403b40fb93062f5a01ec5ad0bb100d60fb87ef007a0eb401a85b901f60bb4173883910420cfc1518105185a1d4461d86af0ce71b1c47c410581de03cc59e82b881f7041442580350b8617840fb87ef0b8214dc42480fb1072181419f8c4118e503ee0fb87ef007a03ac3c28603108e2f0c5884035909a32b4659884304ea0eb401781f70fde00f4082884b0f0620fc0c380fb05460ab441082e7051220240f58a3f04421f4c2908c670a76124c41e8a4f006a19ca07dc83f10761e0c082884b03ee210c1d68081007a061c6428275005e1fbc07d88450f1e1d8435682b910420b9c144880903d630cc1104845807a061c0fb87ef06e628e43648845118e0ae441082e715cd321635886af0eae1b1c63dc78f06e503ee1d680fb00792dd60e58c788f1f0cf43c784811961298e2e2855d0ba91e3e2eb85db0b8e1e3a421c5fb108e210c082884b14c61b243ab88c70d8e1abc1d681f70fde00f43c1883b107e1704173882118da0a8c15b82b9003202b4077855f1416176c2d385c7091e0b6437281af0c19210e0fb87ef020a212c3c1883b107e1484633853b191a106441e43ad908604144258b7510720eb42fd884d067e327c1b84843820a212c5ba8839108e00f40c383ad0f0620ec41f88430a42319c5f484e51919210e082884b007a0eb45ba883903ee1fbc42384671086061c1bc86c9118e1704173882105460ae4054844108fa2af25bacb751909314e29183b496eb07dc3f782ed16e92c465668844875b314c42383ad007a2c4441082a315da18743ad8c73820a212c2fd8c2f1099314e64483ac8e431c844f84b11807a0eb40fb87ef05ce25e458843ad90860eb442385fb109a30ec62988450b8207dc3f7853b18e620f2629c1f70fde041442585c10a6e319c629875513e130ee2dc8843108e07dc3f7803d020a212c41d883f05da0b9c41c8821067e0a8c236884518f61dc415c80d50d4611545dac929176911b615185b90b86036c51c87710d621acc05a87570ed227c42eb8a6f0bd611b41f3853f09392f0e0fb87ef0b8217f461d884c875b0eb40fb87ef16eb25e441e846b00790eb61d68b75178533165378cbf8ec623e25bac1f70fde041442582ed10721e0c41d883f052609fc5ba8cbf193a1e3a5bac7610d5a2dd265fc5d50bb631b42e3848f12852dd60fb87ef05ce2084151803d107620fc15b82b900322dd44884bc3807a07dc3f782ed10720b9c082884b10420a8c0c383ad0f0620ec41f8653015202e4056844108fa2f0c36483730676157c14985db0c661d8430586ad039a0ada5e1c2a3020a212c3c1883b107e231c3ab891d0bb6171c4aec2930f1f15943c743ad83ee1fbc01e8105109603644ae8847075a0bb4173883910420cf41518c1708ce1b1c36488430d5e) (ReplayFast.packedGroup 6 0x13ec1de83d18bf222d21dec29904a217e441b8269103d0e6e67b81dd11b10bf63568a46836f158c0db429984a220d444a8071103a13ec459826999ee1c943568c2884a30c3c04841b799ee148c594419b89162fa2084c371013723bc4cc409185ce2602038c4fb008101766948c8880831adc1e88045026e0c4c004823300ba01c414c8a9d14e209441258aa10aa20fbc0e181e90b1a042419883550336026c0a480a901a201040488d45036e20cc41b8583191216ec2e18ad70e3506de52186a30d521abc46b8a8f0a1a227c1c5887c821308cc189805d00120a6412581e9036e1adc12883ef154204dc659827305fa041404d814902120342048c8050ff620043f685c30b6a3224151871b0e4a1c7c48986ad0eb6174c218898c80e31adc1898009046601746a0809102ca01c40f289c504a6048c4a9407180123504189805d008a1adc038809102ca04dc3fd88010fe20c4c048826904ea0cc41ed8233046e06b46a2855f1ab60a8404c81bb04a60fdc0a480a907361fb406287af077a1b241bb8625830e186e2fd87fe877b1fcc3fb89830eae3224281801d03c61e2c33b87ff09162faa1cdc37105b725ac46940918466352a038c2050d6e0f6c022813706260024119805d035a04ac04881e90496094c13a80710aa20fdc1f78a5705fe0c0c0548133018a350c4e8811500f20b6c3db88570f16119c42d42db866208146a282db0a0a1c9438f86d10d121cf41bb820d077a30fc1cd43bd943a1f1a1cdcc1d02ee1c1216dc2db0f8e227c3c58b2285b7076419881f906e21b1c36486cb0d9a1abc4c187570d0619c450a82d30a0608445b685a5055e00841d883810f0a185c16d8bea81230114004823300ba186c336863d051e075c0488837067e314a048c313001208cc02e861b0c7a011433681d70b7607e409b86b70386094c1f783f707361544102824b00e20a3c6a282ff06060cc40b289d1029202443128d4f0c72209c1de839d0a2a1cbc47386d10e720ddc27585a48cdf2ab44718a8e8c370c4c119805d008a19bc12885510c361bca4d6c1f90546345464546f39ad2300a337c3130012017402289df04ea19bc198816518062ab436488c70eae0adc15f8d5f13b91ade4e589ac8cdf20cc2af8a1c8cdb0c4c0e1824b0532075c411463d83ae20ca31cc82d0abe0a3c29785fb106210642d2873b13062f52312ca070f150b6e24584950abe0a3c29782db0e361c9438f86af0d121cf410880110b4a302420f42db8916121424a855f051e14bc30382db1442084433f86830d5e1cf416985a50b3e00840a7841f0b021bdc057866f0315181e29781d9072634fa16dc01f05b61d0c2d2841f0dea1bcc60486270c1a2fb435b803b084e035c31c42db803e1b4435c83770a0610bc604841f0b4a1ce439e863d0c0e189401d80f305a70b6c2d582d28c7b0abc057863d0076053c313866d0315302600f86f50de6189c3068bed0076035c16943c38a6a0f0a497c5c3125e2ab257dc7670bd5186e6b4861a939b16dc4174045862608cc02e80451a9509262978d291665011618989cb0466017409b8d55184a154412480451399254e1fb8144808b09d44508313040a254c41a8a57018a1f245718d6915f63024048804495f713ec45981f915f530262de85bb115222cc1d1853512ed2bee5718c090a5e09d41088d610d6a19a427d88b31876160c57d4d6b8bf622ba6b0c0f705b5302613a852f1ac207641d5886f0f4a19fc35788e709f622cc0fc85bb142a145416d8bed01b630226b0ca1d1ac1254e11981d709f6254c4594d698662277a6b3c8e7125230dc5ac839d1545254e17f833112a53596357892917fa358e53a85ec96ab1b2c39e8b5506ed254e5068953151d3556119805d062635525ccc6e11731273640189cd1389358627d88b29abf02a423e81488c3714bc30d8aac938b0024538829d13892e56128824b0aa22e52601cc0310b935761478c8c9807208c6018b789ab7201462988009ab30a3c3f64d57851e1ffa6aac1bb04a5354e23587ca9aa3170c4e34d4f8ffe20c469c885a9a9b0a8c51c4d4b8376092a02ec9cb00b9352642d845f10a130962ba8c2480bb01744d6483d83d220f269ec7ff0fea117c3fe4137939604dc69e89ac9a8f2b4c4194d4384d2350a6a2c52f0a462002601c2a3180628526a1c29906d104de1198313129e350c21e81370605350e119831307320fcc0dd8a2a9a830c4c4ef4d3f8abe143269ec397096a10f269dc0b502f624d269cc92d06e134de2d385d49a6b1ea42fd879c9a6721842fd885a828f20dc2fd883080c3050c0a3808b00c134c61a48a449a5f00243774d2d918e1d5c4ee82b892830f444a04d2b817a0a7a4e5c313024a272a694c5831651349e1c585329a4b18743ad8998888b032c2224d23891e176a3a6c74d05fd34860628cd483ab07540e3860c952f2a5c0c54d1f88c622a2637c9e5142928865108210843b11ac457408f811e087259cc5271671300e35c872497fb16e46014b398b7607e45218b390a291c160118704962316d4588453383a614ca141c38317f902be057828295530a4c637497f972e2aa22a3c3ff0a8d1c165b68704928b2db44a24581880a1602299c53312fd00ce00f803299e30e046784acd85da2b32635c40518d52b961ff8ae49a3b16ec45f49018b722402587c403161d)))) (q (q (q (ReplayFast.packedGroup 6 0x31e20f1c189032f0a4c1bc4123832e1dd2052c0ad0172185a03ac043129d01ae035885500ea0294601407580d601d442a40a5814a1fe420484070b86160c544888908be2f7443a87670a76260c1dd83870abe148c28140a58ff201ac42a82ed194a224203ac5fd113101ce06d8c2c80d726240398813051201ac291844480e701ac3fc855f06d6102403a807308161034606884106c617242ea87550d5e02944488c6503de17dc54e8898814b1fe40358c0d10820ccc2e482ab0abe17543aa86bb05ee0be43ad871f046e0ad409188650f22148c65685bb0a06244c00e81b1014a001e003867503c504d609a82528ff3048c3fc460f85ce0b2a1fec28917c501ae415806b108217242af85d50ec21ab436887550d760a94432879107fa0ccc50888d3148e053417c829304fe00640e6809f0c1d241e237895c87a7108c3a2406b905601ac44c833f105601ac44c867b105601ac0b888990b861f741e985d708fa2aaa1e9c5b90b861d543b086af12521b44356874f0bd6280c52388d304c60a4c1e947dd86d617441eac4d90c0901ae6088ab90512204c13a85d100d50f4e00c88650f220ff41b987510e9e02740a783cd835e183a035c3cd07aa241c2fd888d0aee0f341e983d506e606043ee8313024601ac3fc4c118d8e1b2435788c70eae291c4698c11183f157c69b4c11920e006463688650f220ff43a8874f013a06bc30685fb111a32542e38c990dc92ae64838370932f17244cb4a93882e1692536c565148b126c2ed466f83621972100cd2b057d048e091882b0402225430085f910aa2264185c28f1811080655c888d040a21943c883fd0616224410085210a6a157c43a84190cde357442a47bf8152290a337c5fd1132048c4158559854629b2185c123105619bc42a85fd1132170c1858c1f151d0c2e522867f0cde21542ac8123105617f444c8bbd006a0c2c0fc852b0546240419888550812102c06a8c110f7e036c5494c118ab20bbc0cb837f04ea08440178110948b19bc42a85fd1132160c2e181f90b762ae4446812310560a8c204840b0d5e24a416c8bdd148919be2e88ab9024620ac1b58605120e19ba55cc12310560a8c2ff85fb112a2264536c5c317b1221623087be8d8b29344f842bd949e0af22acc12310560f341e983d50fba1b1444a88650f220ff429781d70abe236c52685588d8b0f341e983d50fba048c41585ff0c02223442a8181051e24b41bc412387a60f541e68a6d10aa0a3c36281231122221444a83250bfe17e418887dd111a226442081810672246648c8b2082471b140918813064622542af8ab882471b145368855051e10241e983d508160f346088895064a17fc2fc87dd111a22640c08cd1024530462b18ab98a5e29b442a828f040a21943c883fd0402143429a889910ea17ec446841919191b165368855051e081455c88950d8a2244100852108891b1653688550d8a2ae444a88130ace0a3c2958c531132241c2fd8371111a1b1c36486cd0d5e1d5c3388a150bb616942d784e918212ae62fc88990bfe2234362881314da215414782050a5e158c55c8891040214d443a84190b4a1d0c3688a028d8b221444a85f9113217fc4468a6d10aa0a3c19f85b90d8a224429581f90b0630ec3958b558ed22d52362c205040216fc362488594da2154147852f088b157c1e983d5079a143444c89070bf60dc444686c913061d5c2ed850308fa124c24583870fba11144424be18a5e2f82536c5fd1132180444a85c30c0622341028cb31122080429a852f10ea10645e68813063229b2659c5fd1132180444a85c318a6204c18c8ce90531314e2c1852b050a2f8e2b38be294db29b414c4a51818a2942604c33f1a71300e301888c97d72a244444bd586662dc2594c31105912c2601d86270c292b5e1408a0c8d8b2bbc3624aa18386249a483c40b081a241a486c0cb12191e4e0c4863a8e9707e4169406b8f2601cc03586c50e9607941264a9d855634c2544c40908161142536c1e90d89291606a8a92940f1d5c2ea49cb93061492100c075151213ec10049c583ae083a4c6c33906e5262644884fb0d8925f6021898892a70a8c19f8a44920f0cc42fb478b8da609dc14386328e0b05ec52446f383ba237235bc311012115e614081cf0481143650183bd91de27c214cc2e3058d094615780d705b1048e228888881a30b7c4c0408f89f60a6404780d10c022152068c6011612180442e85830bfe216c1288823109e214c3c380711016034422384fd0a1a0f6c2918cf7036e33ec38d828b04f21064494890706a23132068c601062e17fc1d488591a92034429d84b90bbe0fcc1f783ba811f0a6427d83bd062e094404785df097203442f0836b00e601d4415889106d209a44ef8812811f023c18b807500e60f541e685e106d60da44ef8578811f023c068c4fd0a19023e038831704a212e42ff85df0aa20fec1f983ef037e06ec0e082ff0606048c21e836b0d6e002429d8a6d01a205240d48165011d1ade1b586b70a46160c37982891992203c292871f0e7a206420c89da8de7148c2cf873b13061bcc0db88150a4a203a379c82d0a4a209a35bc81b1066331c44f88ad10fa077450d86778a5a10644be466d851206da31cc81708be203a2c6c2a315a9143618b83d9024a070418143bd8532143403883bc8a1b17e444c43bd8532) (ReplayFast.packedGroup 6 0x10c6d241a78192043c1658029118904460d381109b5335bc2e0466d8b0619b257acaf51031369e2d788dc9b4b03244a74da388b621626d0c315100d367e1b986c70d9224a446389e5056d36763b68d9b8da22dfa6ccc45f0fb1365e23288269b2b1dac3348c369b270a3c58d4d9189f21104638c4a718e10eb636886ad075935fe186881c9af7206c020c041150d2cd66bf8832875b2cd46bd82a907592cd613d8d7d06e62cd41bc4d8f96de205a6c6c52717ad362e18882c6967712dc59d4d8987c61e126c3c4e106e51c9e2c1872695f7079410c8297053a01da0f3c1e70e59178e2f185128b1316243228afa9b0b355c58d4d83968200d2659c2811965360602087329aff13ec3c04b35851a2cd26bec17502fe18526bdc1d5040134ae68a88469a2f206468ac0710e691eae3d5884d1596207a684ccd11029080610082b697c7129c5f14cd180e21cb265ec929165932ee12b837092d72dfc4b588d499670dc436386c91252231c4f2890498f7205c03887188ec72dc43b18b2c966f0a0459b4bd18b9e0a9419c82f90d7e1aec35e861d0d8e1d9c15b827b06e62d940ea8cbc82ab05545e849cd826e273441b4be3896613e41ec4a4d93921f8a029c56900a6091244cca4d0ba91fe626785f6896b067c0c88076826f04dc2fe8a69026e12d42fe88990c02170429b89890b721fe440249898b7222da49cc8b70b6e22a244cc2ef1ae116ae1998034826f262409b88990b5617ec2fc8d0919a2157c60f87610d5a24e468a84650a5a2f8c6594939896a32a42dd87c6913304dc4c488990a6e17ec2fc899f12713176086811301ca00fc03b4c258f1a218c43981f70c292f6619d827f06e124e625a85ab0f921f143dd8465183e157c2968c24913322641d1899b15ee0bc465d8450913314dc25a899f0b7a1f0a168cca90f9104de4c4813718f617e444c41379ad2262409b85f90b560b4440187f50a5a157c60f87610eb61ab438f82b90a0602a41c3838b08861fea2f9c1811272297a168c28f1a720b4462e4137826e31ec2f988998ff233422f9c5f9131104de4c488990b4e16ac2fc85f3026e2f622f9c3a30a6a147e28f85f308a104de4c488990bf204dc2fd8d2b115d04de4cd80d50bf207bc2d58c5d0fee1fcc3bb8803183e1d543b086af0da21ab416981e3182e0ae415b833b0666185400c8b05039a00d430680b301621fec3e681370e0531762d581d7051e14bc68b4107820e25da44ccc5d0bf21fe444c4c258ec230943e04d7988ca25e43dd4d7788ca21426bacd7508b6119443c4d759136117c43b425782f2095a624c28f189126264c48a698b7229a26b9c5b910c126262dc898894cf16e45334d718b721f2a6b7c5370a760e9a6b6c181168135ae42e8d6989f625826b0c7f119622b1c4288d271015357e05981d49abb011439844b98aea12e42ef4d5b908222b26aac39707b1352e67f800a8297052c26b4215842a0f02379c5630de5350e440853b1009350669986031a6317f44584d2b8ff21ffa512cd2b144a22da695c5f91ad534a645185f9114134562dd887c9a1316ec4564ce985122ec2668c5bb116532ce2dd889e98f716ec4004c7189662d0a62ec5bd0ff930963568be3857202a46574b0583ba075c3f544b597c6169c2d585f90bf612d45828c25113a2bb430e8cb2984b12d45f185fb0bf217f46128b050b4e16ac23388830f2a219c62e861d05720adc05c81cd0abe282c69b829304fe1d8463c86d1182d31760c386cb0eb62c7e0f18c7b17612c1658288ae896b2f8c2fe85f90b562c7c42f85bb10ba157c69b87610d5a0ae405480b5096a110258fcbe30bf617e407585ab163e22bc2dd85bd115a22942af8d370ec21ab415c80a9195e14b45f5c87b176e317258fcc71030e16ac668861d057202a45f58b1f0ec21d7c38b86d119d20ffc201897109d933a613f82930b7a16ec60b846b01d633a43d08799119e1e32674c5ab057202b405c82b701d618cc674886306c533a60e6860b10d2233c4364c5d98ba266a668c5a719671d6c32c4c7197c617e407588990b7625f446788b2984b16e45678d3297b31fc45ec885e982311ac4284c0380e21c0a58fc5ab163d2fae2d585a717621b243ab891c90cb21944824b7583b62dd25f1c5b90b562fac45b8be30abe34dc3b086ad15da0ae445180a9016a24ec3f44be38b722f8a5f5c5b90bfe2f8e45885bb116a16f445580eb18be0e8c5a74a5f8b4e297a5a7c46b110122f6038870e80d701ac45e407180d601c2020c06b00812d260358c24808b01ac022413780d604da082c06b02091a8603586a087b301ac1ec416580d605924e8c06b13a10d6e035835a86ab01ac1aa407780d601da565c06b00e2002a55cc06b00e22582555c06b00e21cca544c5bb10b929fe2b98d0894ef22d44c4c4fb0e1d25f6235887e913316f4454489598e2142a448c61d0eb630ba049c0930132087a446c5370a6a1fd2444ca77056d12d63ea84a9096a13e45a148858c0222ca43ac4691595219635488d710ab158c5a74675815202ec33a484189f61cd2415c441113d204e5a483788ff3169c2d58bd88f2322a445989f910fd19d622088a0881b13ec53f899a80d701ac44a840d0bfe2232222c537133d10365f5845f10ea22143fc853b12f9102e29289850b39102618a85de880f0ccc1b84363839a)) (q (ReplayFast.packedGroup 6 0x42e02a8b550a2e011e19f818106e61b1c36486af118e2ff446980d50152115c22a8441088611d426b806702ce042c1dc80468a2f2724271c9ff0fc90da60dd8702869f1abc49482d714ea29ba16ecbe30881041e034836880ab181402a88571b46015416e833106921fc43c481070bce27f442e852b03f212f441c8dc110460d3c30c8516869f12f4151872f0d7229e416c4107888e015442b82dd06620d2441c87f1069e0d443c481070f0e213c42981f90b0614ac23284e30e7218ac2d18b7d062a277c4b0462b8b061074209861517fe1b6c5ac83a118b5138e2c1892085bb0b7430244df8d6229e43a844278d22377216ec5d100aa215c3c487f109be208c174862b098221642e084e30a4220e416e885d15ee35844b2896085bb12f40fc8583084e2c8416e876b01aa19a4229839d0a2d18ae17487890b82138c41c85cf0bda1dac334846510a214d44f4885c870b160c4fb852b070913863518a4289bf015426f87f1097a130442c869109c2376442e44e188ca215a26fc0550fe21e246ee810793fa217202ac1070ff60cfc02a81811bae1fb430282e90ff60cfc26f84bd09821ff42e084e1006a1194446880116421dac3348c370c330e7422844e189c6002438144df8ff60ba419f84650fea2bdc40085830bde1db43688b7080ab041c3fd80551006122c2e1833f0bae0fae3aa876112521b446c38a6e80ab041c3e6805507d6138425e84c1067e296c6bd87fc80ab041c3e6805507d7274c3f64055820e0cfc3fd87770fe61fdc26f88010c3205e40c489a908ca139c27587f50b2a1ac435786b313061b1c3b488b90bde18ac2c38561071e0fac318850b0c5a005402a462b8bde17b42e68c6a8c33041c26f88010ff60cfc4d484650fea296c2caca1917f9137e08387fb067e1ddc3fb85830bde1db43b586d10d7219a45fe895301aa07f41b987930dba116c26f83a1186d137e28783ab074e115c69e43b388ca1fd2083c1070c0a0cfc1d984df16e21b343388619105a0ba42e085950a420a3c44f853510ee10642d2856315e6205230cc33f0bc724b45b844df8766130425e833f0302375c2ca85e308ca060419f828f06ee1b3433886c70d761abc26082e90b82148426184bf080603ac315853510c634bc5a984e3006a137c15585cf0b160be42d281190ac21864071462b85d2137c2d285631036259454345e3867e20cc4178d5906ee1b1c6e58d968b2b0cfc34843b3867e16545b886c70d921b2c4948c6f13061a0c2f6889f0b9e00d41478c09105a0ba418885c1058e148429a81c310ee14241d982128b2b32cc2f1848d067e0604075828f06ee1b1c36486cb0d9e1abc49486fb0d061c5c4f285ef0bda116c27682d7080a15fc2ca85ad0b9e1734232841d0826035401a879705d20c4459482c70152070c21d82130702004c375862b00751e5e4cd882e8bc70cfc0c082a3188e367c1038d0c89c70c444a6412782d6049a083c1070fbe138c302833f0bc61f4417486910fca2bdc3ec8d2715a21f3a348c427198616bc50a45e3897a13043f08b550fca11944fd44e3820e1f7c271845b0fc1138e3ef8cb30fca119420687d8886f119443e438592463472083c1070c09071e2e78a9d123617b2083c33f020e071c01a85cf1b361db42f68b2d097a226c6e88b7e838f041c21b882d05460cfc56d8d08820f041c0e383850982138c4e9882e89c700d4155833f0b9e1e5c14784c3097e100c2f186b50d5e1acc33886c70ed22dbc1bb85eb1b3a0624271857f1bb61dfc41289430a5e2cba2f1cbbd0b1603544e984bd106627646cb4385838e041c19f8437070a109c59a4385886e0e1459a44278d661da435a866903f214ac2f18ad2870b0cfc2878a1513d616bc39587691a8d071e08384c1098612fc201833f01d60a8c63d80350b9e324c3b685eb038e36e42c585b3070a109c4b98bd0838f173c19f82a315b61ac435788c70d7a1b1c47a8a4705f20bdc13d80b3038e15143484c7b867e0a8c56d84c118f612f466089f9067e0a8c56d84651b5935ee53c8bfc99832d5419f82a315b635ea5aac28f067e2a3c2c1852b0d662d52083c107198200d26e4c535126d36761928327100d330619f85cf1b3a17b24cdc8331336365a083c107086e33023c0c0710f01330659a8cb3867e160c66085ee886f03146df4107867e32cc083845b18f5041e19f8cb308ca10dc19f8ddd00e2041c03884650ddd10de582880f1b92206c4cd80d50a5e1d4435886b30ed210da083c6ed150e2bdc29a81071335377654785830d661da42f744379306231c4f284370575376e06282e90591274e06282e913a5335606282e919a937664fc885093632aec16a408983d226c2018c0310111375e05f8dd585b60dca6e9c5cf0069374636386af14f2162a6e7c5cf1b9b358c2c54dcb92521abc1d189d901aa37126e4c527151e1ac44638983148610de21b85089b8f0e8c50c8dc585ae2a8c4f24dc392ca002a478c1d3160e23c456c4dc185d20c4416382ff037225826dfc2e9165136f605f88d28f2705e43c94dbb91e62a426dcc02100460b4a6dbc28f080d36d660187ea810b021454b4dad9b5a203a6d9c80b178a0b326d8c26303fd36be4d387189b5b01c43774c6f8d5e24a46374dab92f2253a6c4c45f1155006e15f82b70a12141415382a9003636220d3c1a7118b) (ReplayFast.packedGroup 6 0x234c4f88a91003202cc2428749035e16cc35c895281d30a8c489409381d200c41e088310c96211c155885b01260b94064833f118a044c087817101aa24f21e0c09301d2216c19f879d10d6222c01882f1088a36a41f688ad0782229443d8529073e1c9c35186c7149a0d961b8837317b2020c0ba8200812703a442d833f00620bc46d48ca5115a024c43d85290d8220c435986b7108e0c8c2e7836510311b0601882f1194a03a4456889d10b60cfc3ce888b01d60a8c3848619108d024e17880928c33173c5b08b1b0eda0a4c13f86d10d5a1b041b982b9029a1862384c0e910b6227415a803105e20cfc38487e3180a375c06a817101a60432384c5d10d7b023c39a464b85ca192a35bc0910e691ace35b87348c970c4466f4619817e2a5a074c0e90c09069e692890281d3069c07480310c32216417884451b520f046a4461981d200c417883ec834f069c30241fd8d461d5448e41a781d200c40fe82f1088a36a41f683c1034e341a2f2c5cf16e21d8c3638ca7114d17666cc87e088a70b940d341fd81d200c417884451b520fb41e0833f1392114c0c08b711a1a1b1c49481fd08be27dc43e41fd867e2dc43638929036e1b3433886c9118e008c43488a710f207f42c184190a5217bc2d184c309c70a4c10044539b3227243f043c185e201a6021853b14960f041cb806887db36a44bc845108ae05bc26b83cf094e2fca0a5c0d5088e291c46981af015202c405e84410c16129c32584550296038a100c6330c2a176410043b5897a09b2074c0e90c09085e2458216875306046eb426d9b52114210bc3eb1521080e1518a7a81d300c417883a910ae0cfc652889f01d211341928311064609b2074c3a900620bc4652889f0b0636a442b833f105a085c01882f1194a0ea43ef820301d109b63ef80351992060448c421796e21b1c357892917fa17bc4fb80d5097a114c44d420387521f7c01882f1194a227c416885712f2170443b8521083233ec40a85e5042d026636886ad0d82138a049c0430a76292c1e083ed00d309b403480990406024a1d4c3a900620bc44bc8d76875300c4178833f0c32119465283a90302375c3158311064600d42e789790b8221f440785210b060a242b18b4a8753119417885f1064a0ea21b2c2890ac60ed210bc2a3088e0cfc17880eb06ca00d42e782168d2314b42b184191451186619f803105e2119465286190302375c31580910cef25e4377462b92f2209a30cc46505e217c44e183a88be325e43ec43a985e2119422d80e912f217c441340e985e235d41d480e88be30a8c17880eb12f221f4134880f0bca00d42e7851716c22c6c35186c70ece0a4c13f88d50922305c1598c2481d3010c29d8a4b07820fb4074826c842f145c35186c711ea26341b880a902e209d4089810d004e085c06a8c5d0ea21ac435986bd0ed20bdc2f58223154d179617885c11ade115c01485d1008a002a28bc5cf05460cfc35786bb12522ff417c8b650bda028c238897289c7173c4c68cbb11a912460608c06889b0b944c0872c836f101420185ee832b160c0db40e9832a03a21c2c563051219dc58340318c0a113401884911062032442d87ff0bc6211c1c2881905020ba45b781d30d8e1b2c35786830b160354384810e892300c4248444d889a1812270cbd3058d124642d833f056a216c3ff828f1a9d109e19f8426889b00c444e885b0ffe0cfc226883105d2124457a44b38c9a038a248c2e917de22b457b88f110f511363ff833f1aae34e2213c69119650e164d38734806300c430241c793ba285202ac8f711a500c602a80310fe2071c42c83851046032421389370a6a253a213c5e310720d2442e89f7124627a21c2c0311ad200c40e38385054621643f8885d03f212440548a4316721a8c3578427089a0b62248c0310fe221740fc8055038e0e14151885908860e1c0eb85270a121c6c35788e7084e0b642268a16870b1fc46b48859070a2172213c52711ce244c2f288be838f015401887f10f12208c0e38331069220e421380a912c213ec0e0885d060a2ce42f88618884f110425384b3174d071e01887f100aa1e2441181c70152258427d885d0a2e13820e3c0310fe2071c02a44158d5e24a46b18750838f1e2441184271b222172085c7550bad038614080df86f2012e67986c8806300c4302404790de170c5b3403180620cfc02a80470ffa012c3f685e3006a1d8c4e487cc8097130419f87770fe61fdc4e487cd03022dc468686c70d921b3c3578929118e1c5c5fe89c70bde037c07085cb0b9a098c52388d3035e0064306879f0dca124420a84ec808f27243c487cd008e1fb2018c10b00aa138c0188035067e272402581c70ec61f4406489a70e21071e41780c91b5d012e02581c7165a1d8c3b687cf0da22dba0e3c82f102e229c49b828115b2148429a86cd10f219c42b18a7c80970aac0fc8a15038e1abc26086c71b1d00c62f1882f0efe209441484c1067e272431587d10d8e1b3436781810d5e24a438b89e5138e17bc16a82d70b9617342c3828f03e2037c0708ae509da124463586e50c1a012c01845e3819236fa271c10b00aa272419f85e30fc2130465984e2824f0bfc093830282170154085878981920ba4316c92b0881042e02a89c902160cfc31586c70a2e2cd2315cb710fa1145e3578c6f14ea1d2a1dcc33f1ac9))) (q (q (ReplayFast.packedGroup 6 0x276657b85ff10fd274e44685c0938f13ec37749c38716157c5ef8d3e9353158c5a649a78fb2266440789a183d618b24cdc4950da525ce1c1851092a712142eb474d8b06148c66e471d8fde0c3c3e644ab818a0b2a11dc3111afd03d607a80fd83d6335a07ac9530fd5026e07e84ab0bc20dac21680991062026c4578311108e173c02287c5064a2cac3f180f5067e1d3440c886b111625cc36386c90d5e1aec49486630bda02dc2e782ab0e3a0be451c89e702361324114823b0e1604c424b86d2813703f42f0836b085a026441880450f8a12ac3a68819013617841b5842d013203f441884ab008a1f1419f874d117220623a6c30d0e9a0ce4423497396560dca255c5e106d610b404c80fd106212ac492c6b70ffd24660c186328e9b0c8c190874d115d193e32786ea895703f421388ad01fa17841b580450f8a11742348beb114908d615581550b15085e0e0824c81fb17841b5842d0132011407e8467042d01ae09e84ab00d62d2411a8252842f0dac2f08045042e0b9c2168465163224643dd4217842e0dac2f0804508ce35e43d7421788ce085c49281c306d6178402287c9058e0c8c0e987b0842f119c2e8836b0bc20cfc10b4965861e33b2492c5e106d610b4492495383d21c0a490c339159600d2374cc0119b11b8e03886e8842f011410b87c8877f01c4398420b8f021f4207ec4670f6503d602283bf1242249407a833f01fa082c144817b06e61b1c49486bb0d5e0b9c1028cdf0622211c2e782ab153a1c744f3870516c22acc17c85ed044e046c0ff84c90dc619f2105c2e71342206207ec7ff02f6355c1bb84691632117407e40f5924a24843f18325067e1adc49283bf008a03d207ec87b0d8e1b2c34180fd01aa03dc10581f9156903f649486af0e9622b45db8dc481eb1ffc6ab8427115a2c64234845d176e14bc4a9837701ea03f4109867f0d5e24a46e249538d8e1b2c35789290d06371407b8212925b06dc5c4892d0b5e326a4a6cdb50f9924f60488c0d12d124b65f68b88801b003462b492b8702142a492c467077d24861df809915d124761888924918b0c9446288be9237109c27d87c6877f026402287c50f662c6423283bf0f7524663d78427119e1f1a1dfc919070e26f43d784270f8e14d41d183be923326f43d7852f051e109c3e38535074625dc0178b26920b109c3e348c5864a024468c48bf85ce0b2245ec56518d5144e13085128f2f119c3db45758aea2d0a04cc0450132216c56787b68c9f035c30b40998c9e026402287c1113a228419f8c9f11f11d363f18b2b0e1312646dd464f867e0264022864f08ce011432780bb115e170c46986a30c3a24a4365875b0bd60dc42c989f08c9f1ef43dc876f0f8a1f242e1848b15221d543b086af12521b4435685ed0986234c0418a468a2f0cfc2c640998132227402287c10e121d3401a864f0a2e1f7a327c89d06721f040c3812b064e3324327474d862a0c5c40a8cc90c221f7a384c099113a011438487df0e9a145c01a474d8fbe22743e0879706621d3440a8cc90c211e5e3ef80b505b62dc2384c12b0132227402287c1030e1c2401a8b470cbd1c26384809919a119262e685090a0a1584324478b8dae0e52327c64f040a197a384c04501321f0440a889d19d21b2446386c70d5e2ff437dc0f111a5193e69c87fa8c23077469d4099867e011404c87c50f3a222c3278611108e2d7460785cf054a1a8c0c181770d7624a417c8ab30bda11c431d871315e1193e3f18b2b1bad184605d8d1705b622e21d4cd150fc50266233833f008a0ea43da80990a2f23446b640998df6073404c851711e902663b787b90f7a030405986110c1a193c04c876d164a2d9455980e30c2a06241498c4a81330a9404c46fb91aa145e28b86a2875301143b787b90f7a0ea43d688d1030212345b886c70d9224a433188c70df604c415f82b9002a16bc2d882a7055227942f5843b0c2e12fc2bf83e50dd50ea602287090751145e65e8516875301143d883a90f161ed445c86c712522c9428b478b808a1e2c1d487ac8f171ec42e8878b039e1cfc3d7478b91721d8e36488c7148d1cfe04787308e1317446ae46c18d92231c48145b3982e16ca359c55f0bb5011602286048d4b342c163464b9a1618b60628c728b671e2c647444b8896207a050c8bd103d020e00c8751013a020a049c0a11225011604988611162011441b82e90b66228c064862c8b6716cc402846512f622022d9c5b3064a0c8c18887e9103e21340c0873f116a11946e488808b670ba46ed87e903021c3c4b282c7103e070c14083790d961a0c2328a0d0b4722046e488b48af30b94681444b93be1c3a022c09311620114225820505e20fb42e088ab08be350a225c80510c20a3c4e486a50fd1011604988b11146011410282f10b8211946a140459146218415188b1100a112c02287e9051e311a022c8610ba20a3c0228d388897201443088b1103e0a8c482861d0d961aa446b869d0c3e0a0444b87a918ea078c45c852f0ac6305c5ec81f100c60ccc2ad85790d2608b21e6c3cd04fe0a4c0ff8c190c650f361b886c70d9a1abc338874f1b62168a12cc1f91915020e1b883730e9e020c12c83cc808b0ccc42680450e1d024e049860481d3170c19f86af125203a43a8844b14dd162624c87e28783170c151833f0b1203a43518755148e) (ReplayFast.packedGroup 6 0x104446942038d5e24a416985eb03de15ec63241eb8862234a0cbc9e1186d062e2e1855f13e21d544948b690ec21dbc3dc811e82a7170c2af89f10eaa24a45b487610f4221b408fc33f07fa293205fc6a3118e2ed426f40a383d6080c01a83390b9e028c0cb883516ba1a8c4948b610a0222ca051c0a30136136405f87a511261f2441a82f10c32160205fc3390b9e028c04d84d90abe0acc2ea87550ec21aec49486d10d5a29bc1b8837302a60a4c10a88f5054a02cc05f82f9031611c408f865b0cd508563d984451065080e0f580a30136080c4788835067e0d94459853708d221fc57b8215093e11742f788a90eda1ae42ca42158af6117445483a313f214e427782148a030a8c234887f0a021db435c8a390b2a22a2280c5ed093f12f44fc8afe86cb0cfc05d886f0f4a160c151891906ca11742f7876d0ed611a435686b90cd20aec60382d7186e073406b8c0a86cb17342e585ad0546148c2c180bb112621bc3d2809b09b212f422e88a915c60eac47286a30d8e1be438d8739057625941b285610a021b8424f843a92cb140c2cf859d071e0a4c5cc48e58d5e1c9c47282d692330a8c569876d0ed61ae433482d7147230dc06a8a9b115123c60cb82028e0305dc48c46e9871618b62968502832f0acc2af85c313e21d543b089290da21ab45b4833f0bd629bc1b883730b0e165c25e81771782065c24b88271b962cc224bc2a315d9065e3d0886d1066282457681e1039a0a7c63c8235032d080e051809b09b2080c17887c90ede1ef43d985c30abe0cfc15189f114f62932101c0a304061e944378893106a3294459866d103a0cfc6c087e7017e0ff4380876d15a616bc2d685cb0b9a0ae430e86cb06e20dcc149827f02ea250c1c7849708750ff636886ad06c9080e15980a3194a170c2af89f10eaa24a45b4809b09b21e844198203067e2932159c5830abe170c4f8875512520cfc2f541eb8566028c1fe80a305ce12cc0f58581994a22ca0f5c0350672173c05182e70cb21d543b086af12521b442f583710b2e09d42c081eb178218b429d821b03de2a72316c9c710f916061b58ca5198d12ce01a85cf05ce160c5b085230eda1d9c3b586d10eae19c450f89e90cb220743f3832119d90ff660682e706d60ff42598af713b112ce5718c0d0b86157c52588f1101d0ff660682e70b06148c1fe897913950ff61738965061e0ff437442b38146274c01a82b30672173c05182e7013613644de8ca510fa22cc44787a10abe27c45148a4c8567028c4de8b610ed619a43b387570b06173c05182e718760acc01189ff096621fc4ca89a689670b9c2e78b610ece1d5c4ff876b0cd230dc20086710b06148c4f489830eda1ae436883390716160429285090abe070c40e862d0fce2c6c1b9827f02ea162c2598d7c93ff19643e449d3937a303417389d31a4232941b589cb13b322cc663855f13b1272e4e5887f101e0a243a649cb93961f9c50b87ce93b3143445949cb8b06272c40e85c3122a157c4ff49cb8a52272a4e9c7c90f62248e2af88f18512143233ec7cd0fd62c141448d3a8b032b4c4918a328147028c2ff809a884f364c3f24411882a1a8a11ac177170d028e21382351006028c19f828f06e211a443f86c712521abc22e8dc71151028e21388030f920c2c0514345851e34e2051c09b084e224c43787a5100608d441a82e913b214bc19f867d006a0aac2e7828f06e21b1c36486cd0d5e1aec49489830ce22d4c54e83450b160bdc17c85eb0bda07c45a88471014610442b0856306ad104650d85a503b2106c20885808cfb0ba4478881d04762bf2213c235084e321c33e470983c231e233ec33f0a1e1c243fb87770b86157c2ea87550ec21abc35d89290da217ac1b883730b0e0a24149817700c619f44a68035153a0aac0ffc2f7036607fa37ec3810a05109e2e186fd0fee0a3c29784268dfb08d404d84d9190e1ddc3d7833f13a61bf46178a4d8b861d543b089290da217ac537837106e6161c0a98293152d1bf62e180bf093229ec48a8dbb1a5a16c415382a90ec21d6c0bf81750d921ab437e8371057e10ec13f801d0f3d274e2e187ed05d2274c2af850d0fda0a2453c8a290f9910e610588068783157c0eb83c10a5e10e4541492f8aca2fa21e0c52f18ed08d655a8aa7046a200449787ed0fee1fcc3bb85c3067e0f04569876d0ece1ab43ab88d30862175a497c7f70fe61ddc2e182e90f5e0cfc569876d0ece1b443ab85c317360cfc5018bd906e6175c636829302ee2e0211acaa7046a24ba498c25504a608c4150442796d224c45b642358b860ba421387c7149a0cfc436888f051e170c501850d0d8e1b242b285670d5e1aec3ab881b0bae1214568823500692b4602087e4954f2a9c55ac803084e22ca553c5c3190e1ddc3f987f710020cfc569876d0ece1b4435686b90eae266448a87cd14f21fb4523875106e6234c0a7808294f31fac19080f5058d24be2e1828f084e1e84447886d10660cfc1518c93155a24bc28687610d9215fc2b285d7118e121452382b91abe1b9252dccd50fc91c260bd8708949b247c47789148c330a9419c861891b72b2c3f3443991b610e415f49c38a5a270a525c55f0a5a2efa514c52d0abe0e2c51a891494330c8445f4a17933215b44ffc75b0e3e14924e5c9e90ac6272c39d49fb807e044a4f4c2891885)) (q (ReplayFast.packedGroup 6 0x23d401a41f383e633fc01880eb07d72b7c62f420393320a1c3b086150d5a31f20f9c3eb069e00c410181f310f221ec19f825c84071364101887310c621e41d2c33f00e5080e23183ed03c2073419f83a50b861ff444388690f32157c4fc821513e2229c306875501ae080a20dc6c911f10aa60e681e102f602d41b986c9118e1d5c15c89f118da121c154874887eb0a4c20d8c6287db157c29686c484bb04dc12e43eb8ab20d3a1e6c17b016a268c1b9434f806203ac1e6834f18be2c041d343e392521abc6e743cd869e21fc68f8030877b0a0446f436580e2352a1a7c0bf006217841b58c8706ca18140758c5f074e0e6465282e70abe1dfc4128829104e27c428686230a5a0cfc2dc87550eb609fc1a7871f0e022fb41c6850286cb321c05f80310bc20dac1d289f90c0a170c1cc8365105e20cc19f80db04061d5432c436585ce32942af862302f60d921ccc7ed0abe188c0bd8398877320bc1d6c46110610e6665c87cc86cb32e43f243578abe0ef448f430b83e621ec159c46110f109762608cc483e711ac23188a4817f00c42f0836b03e604dc04c809b09b21e54441886711420cfc039889b017e234c52380ad0172073430682158abe1434311827f046902fe09b80be83e707cc10a85b502960b9c65282c5113d08561028031013620b43ca88831142170c2af833f0212205460680350966196428686230eaa09fc4d341f3858a22840a9cc870ff5047e0388d1a81d30fd41cc83f3049d025e0d9825d06ad00c608f803101d207cc10a81370bc20dac02282b3088a17fc45981370bc20dac022815306d6160c19f87a510de224c17887e707fa1cbc3b68c370bde0e7425e8451115228cc227887f0ee214ec0548096856700c40748215023e04dc2f0836b008a0c2c2ff880282a7031c49d411f806203a410a81370bc20dac022811f088a13641598152823f00c40748215026e17841b5804509b20d943fb87770fe6157c4f8811f0ec10d962ac8214856704dc159421586d617842dc8045042a17fc41a421585ba27e410a42dd990e1fb20f9c0e903e604dc04d836b0bc201144628137013627e444f8c87088a1fea0fec81519a21f7a0f9c03102970b1441640e980621ecc0f987af01d2052c3e481fd0f8e04dc04d87c10bfe1f1416e833f0152234c351861d12521b2c5968b710f6a1cfc3d6414b806203a43e481f30f6604dc04d87c103fa1f1c2ff87c50f86178462f83a30f761064296833f0f7a1ee43b78365096e1eb40c08b710b6e1b1c36486af118e052c3704365867e04dc220843d01520e1c1cc836513c60f6c2e585cd039a1b943698679079907f619f85ff0f8a07f43e1833f13ee1db43b586b90cd21b842248c3683fb317c1ce8583186e1cbc39586b90ed21b8453a85ee831735bc62f410b8b860eb41dc847d021503a63d9813701361f040c582a30b8603a43e183b903f903a619f87b3026e03a41f586c71522139c1b943ad8b8604dc22080a906c9062e09b818a83e71ecc1f687c9136a081454f85ff0f8a04dc04d87c10f7a1ee43b787c70a4e13cc25b87ad075a1c943978743166614241f18181051e160c54a8935189207cc05880bd0f0913ce293813701361f041028a9f0f050fb63d98205153e27621dfc3bf0f6900c601882e905ce1ebc39885e11ae2246a018c3ed0bc20dac4828031123a13cc2dc804489e703242ff84f3100524762f0836b0ba2181448e80c909e7110403a84f3022524764fc80c913c22002018c3ed120a17841b58205190e247401887891311247606485ff12ae278445943b18ac6074c36486cb0d9a260c34186710a0e084c1d885a4920b0b141f6836b067e24143fd844d194a227c29189f911420c441918035102a33244d449058bc20dac2dc8045190e23162ff88a087db0b142f087c1120a1ebc65289ff0f92231448e87ad0f6a17fc3e283ed0bc927fe48287af194a27e43e34905867e321c3e489050f8e0a3c2e085ff0a4214d43e287bb083227543d6818106ee1b3433885a50ac62b02482c5e11ae2143c48249f98b6a0aca4f0caf7129d27662e1855f0baa1d6c4e9c71f1585272e1f38bce804b00940118514938f0aac5168b6e8ad715ac281454f82f6247c5c8837889ff153c0e084fe93630c942ef49a7846a1abc35d81ff8cf207fa4d0c5b90d5e24a455d8a388dd3157c37442c58b72026a07ac0f5058925963648919918e30a22d4c5af05ad07fe15585cf03fe2a72239c9290d5e161c0fa89b088db10942394423862e0c543e7401f884611b2006c01f001906ae2dd81aa88db16a45c6407380e611b2478cbb11879080e2dc8202882b04dc20a43b9826e0ee2472c52914c90176291805c8e4f0cfc45845e586721792205c529081516de09b8d0c810b0ffc042407b8b6a1c9a006c07b001903a62db80e88fdf148c67d4771826e1dc2035c32700d51d460048afa80e716f4039474f826e344237cc137185912e619384b881130c3404446e1826e1d42335c1370e9d034618e80d085c30b8452843f587ea0e6201fc03f0431196e1888da08c3302cc2cbc2a905711656149817f82fe0de22c0cbed05ad14e60c1829306ed14066558ad289df1d543b089290da217ac2cb837089bf0b944d041098512042224fc94d0fdd10c60ee881681470bc43e3409b813617fc051441185e20b9c3d94365867e) (ReplayFast.packedGroup 6 0x8ee2f08a670062321c449886f0f4a22a4147852f067e280c0d2c6c70d961b343578929134211cc3418671147215fc5c282ad13ca0abc30684c5098e185437285611525054e64389f9100101ce19485e114ce026c0a9402f83e600c4075836b005e0aa411d8073137a0b142ee80990882317c054839d074606940c383391b060c5c066433990660cfc291807b0ce5069641888ad077a148c03d86a280e707cc154823b034a0ee40188073006a0ce42e788f90d8e1b2449488c716c2109c09b85ed097a11441d188ff1001109e206883280e700c40f98315062e10346a2842700e619f2213c65b106633a4609858313d10ee621381a583e608ec154803101d6178418880350672173c0d288f90d8e1abc4948c5f074629a46e64327858a15720d2c36b005e00c407582a9064a0694188803503e617443ff83270b821774160844114810c9e29a8d85115908ee154802f006208ec1dc84e308c20cfc39f8449064e10c2271c8a5067e036c1de87650dc10ef652388d303ba02d440c83270fc508ee0f9823b05520eac188832505ce00d41de85f1194a17921dec031005e0aa41928b2b062200d419188a510320a24524423b855200bc018823b0772109c1ab8031030e138c01a8b45131908ee0f983bd055200bc018831106460c9401a833f0a0219e43088817138e229c29a85c10bba08ea280c65f0ffd138e0c38315062e11842714073862a0c5c03944e3902e16dc3f0443988c220ba213c2a9005e00c43ff883103ae355c4b58d3b006a0c5c3f1434f8bc20d3a211c8a510d6222c1d243bd805e30cc018435788c21ff2195c46111510ca62f088a11272026a154c5e1005e08ae1b5860482b3200c4ab88b2805f17fc017414b8a461402084c28f03ae34ec2134073960a0a3c69d84230cda1f92017c073005e052c154844f03ba20740e681e1067e21bc4498205006204dc15a836b09ce12cc01a850d065501ce2e1814b006200bc09b82b509b20dac16e8073006a0ca419f82a502b218d411b83710a7209fc32c81090eaa1a4c3578a0f00c5042615285c3026e157c32c875509de1aec494822b11b901ce09b82dd067e042403942dd8b862da4462876680e70b7418984b3021601ca16ec80d074a042c40b42a983e600c401783ab0552224c43787a51006075c297828f12d634ec01a87e7062620742b18741155a2e8413d83430c6618ec37b82a70e4a1d0c0c685a507ba23c2153c1d70d5a1a2441d82b703a20a9c30542a9806204dc15a836b0b860aa401a832906720a9411b85590fee1ddc2af81590cb218d41b885390eaa13bc13f86330d7624a446e868d0457279c2f581cd04550aa62ac87f70eee1fcc10a87cd06261fac1018108842b170c32c87610d5a1b440bd82a906f231441a184e2829700bc09b809b114200bc01885c30cb2157c3aa87610d5e1ab419f86e10c4603b4469402f8bfe052c01781ff906a170c3bf8829006219643aa87610d5e1aec36882dd040a27e419f843917b208540ff803484770b04220402f847600bc01a85cf067200c40f983ab0bc20d5c40e83210fce287c363892916c226f44018989051e17b438284bd0f210d5e0f989bd0b9e0ce41ab83bd07870a3c46d8370877b1f3419087ea86af173c01888db143d08ee017836b046e32e4196402f861e00bc40489230fcd00be018817b005e19ec11d402f83e626f40f9828906f21b3433886c90eae260c4cc88030ac614bc0e983bd0b4a27a4283802f081e160c1c383c31165052e2ff814b06ae00d419c8031120a0b1445087df0642042440a49058b9e0b1450f88a111b71b24462c7570cb10d5e1ab831102950d5e1ab814b061a0b1440a487990121f44189880690130c3c18687ce86af08dc1ab814b061e0b143ef435783e600c41b5812b065e26f416288a106ae1fea3e1c5cf022e130c4f282f88cf30ce433c47a78502074c511478389661f8a39fc82f09661f822aec957113d02664168137013107ce018855d03e51b161ce8c5e8abb03ac2ae465f914a1f8c40c82810e0907ce0f9865f006119e665f8b2c8133178404c882c8cbf17fc18546118ffa1f3450f80db0d8e1abc2c545b7816a2cda2aecc5f15ba0e9a29fc2890c21116622c816908f50f3624083418ae2157437542a985520f32101c341068626640ee876104061b44356837918fa08d21dec1d3077911c6186890a84bb061c2f08a670b86097447c88690f321b1c36482a30892188c2db89290eae2b5400c81af0bd602b4306853f1929056623882a5026e170c3638b6702b101ce3eb87db00e61f82238c17b016a2d020acc2a5067204dc2e186c70d921aec49488c70eae0be453788f513e2264c0ac8471015a272a21cc33f14060dcc144817b0871173609b809883ab31f40ea80ad156113ce16287fa869f20b44e6809a83e700c40f9834f043b087443f4449867e1d8c47c434f83e61124401834f017e00c422781e1039a13cc01a833910de224c09b84b30fce1436257865f0306142435186af12521b8455989108a1319d447a44f383e60d3c2248803089e077440e8031067e139e3d388db096705ec05a8dd4889f00c422780350672173c15288d50d461abc51c84151151113e3d3844f0fce023c005444f867e0f32224c34f03e621fc01880bf043a14c40eb8031051e307469d86810fce260c257880887db))))) (q (q (q (ReplayFast.packedGroup 6 0xcf419d818508ce125c445886b0f3a1874365875b18da02fc04d8aa9173e2e8a0c2c0570bf62ba205bc5c70b8a02da0acc4970c3a037e365875b013631b405f80b792862aa45cf405780ae16aa057c45b0e31015e02b80af08ce222a057c02f0bf6225a03fc47912a1015e017807f02f6061c02b83311012112c40481a513be17ec39a405781be01fc1b68187030605dc0bd8331005e0cec22e8d350c6e185431d86330e1a108469a822b04ba0c0417f8115044602dc05782ad038a07c412081b50d2d00561218241002a015a06fc07f06da0cc419d802f02f6061c0c181771a6a08d43808d350ace08ac12e830105fe045411180af01be026c53180bf0da5037e00085670ec21a7c1218c57092a0f7c1248a3a816f0d0404d81590ebd02be057809b14c6266c2ed40af8eaa1d84057869f0c1a090c00a824080ff01fc24c80b7030a037a03fc0b7030a0de436487570136298c0f9856703360de436486990d8e0cc40178d3504560c0417f81150446090c120801500fe071412e80af1199097643585fb10e101fe1bc86c90d320cc411582ff0446090c12080151a6a1b34338833b067a315c03f85a50493148412488c3100909262e085fb04770b9c3ff422b861e089e3f482038bf61f8a0f9c4950ae22fa20c2c289016d04260ef850a816f042405b8331005e119c0f986c9030a0de20f9c4990cc604b408a86650349061619e802f05ea119c69a8353021211a424c80b7066207fc0f987610cce061409641ff8fd626f440741f382121264359410986760cf408441a5903e054e2fd8818821300bc2338d3502a6253408481a5051e0de43648757013631b405f8b9312861b8c5d941a582a625345d08037051a1b2c32a868301fe0b3c2978210830b045433241598b8e12142364153901224f2084c0a90212253421a810b8d661d8436886e68213202445f40bf892a325a04dc5c712a50266158822713cd020e27e83d880f703040ed82be80e7183414f81cb056d012641983a3105d011e0e98ad68063033462c402f83e6011c01880eb005e012403985ff18be0e8c1ce89bd00f6020c19f88f90a2e1b1c05480b511ce26bc61b87e4810700c40f980eb005e011c4de80730bfe317c1ce83a300f622b46ca810880f720a43bf8825106620c419f81870b06148c61b807b0e561b1c39c87690a72314462684130ac21672039c0730bc208aa039c1f3005e011c0248cff137a00c40758c5f073a0e8c19f8073021612cc45987e70a4612bc005807b0cea023c35183ec80e720d44fc8832809300bc0f989bd06d602fc16285ff0131011e0f98049008e17fc01789bd00620cfc03984610e7e20bc15184b7067e30c456a4073914a20c406d86e10d5e1b1c29c86b1118e0dcc3b88a4717b205dc05680b90f35011e01881f3005e01244de809b00e60cfc2f08a6702a60a8c25980471152113c3f38a3903ba12bc358881d118e139c2848034808f0a8c19f85c30abe196416e86230eaa1d8427781770d5e011c36886ad11ba36e404188d282a700bc0f989bd03fd04262ff833f0ba200bc018878316421af401a409b867e0cac2f08a67087209742018cc480e722bc2118830809300c407580490bfe2c62024c03101d60ca458c85e114ce026c44d8867110600bc0f9803109b20e944de834e805f07cc01880eb02a6069462f839d074600bc3ff833f030e20043f987770fee351461b807b0e561b1c39c87690a72314462684130ac2276a017c1f3034a00c4075815302b2317c1d1839d00e600bc1b5823b030a0bcc2e083b7087a12dc024803502120ce2024c187067e01220c2c03102a601cc0ac81f3034a275459580eb0bc2317c1d1823b14d20e74017833f051e012461f803507c61b1a024cd450bc229a41b5828f187e1b1c36586cd0d9e1abc494807b0d0619c443687a1170a11cc4968079006e06144fa87a7144601242a8881b038624c20dbc1bb150d06960f9803101d60dac0d282f315ee01cc0ac8031034a054c101833f1a8a10b412481f3075600c41478c3f0d8e1b2436586cd1252260c341867108c206dc43488a7105e2b4c0eb8b8516a61922124c0311aae22b4418866d0492075c40c855112d634ec01a87e3096e10220d2c153005e00c42f08a6704060cfc0d28461051e30fc36686710d961a0c363847312521abc367879910d20a3c0c3836b0a5e2e144968079006e06144fa87a7144601242a888170386094c12a8267054106960188153040621040ac807313aa00c42f08a6702a62cac13d833f051e255c61f888f114e21b43d081a484f7178453388a50f3a21ac44587271aae06941bb423b92ae22b20acc15303e6056401884f3058a0c9c44e833f0b720a3c61f86c70d5e24a46e34159806230cc0a9c5ff00e7054c0f98073081a056210ac3d909fa002a0a9c1f300e600c407588cf02a5080e1ab87fe80e7080c4018073106a0a3c3d2886f112607cc1d5803103ae14bc4b58d3b006a1f9c555881d0ac61d045d0827b06e20de41a187010c620a9c37887250e8623c428383dd0b49080e2e180310bc201cc4e681ff0ab21fdc3bb87f30ffa157c4f882150eaa1d843e689290da21ab41018a6f0bd60dcc29c84c70b0e08d463e81cd0e11080e3bc87f30eee1fdc018820312421faa039c5e106d601cc30241a58a5e0692039c03100e60ad411d83991005) (q (ReplayFast.packedGroup 6 0x20c4199818711b60dca185c0f9016e3034185882f0bf60eb2185cc0d0bf60c2c220844307e21e044a084bb099e1fe423b8451062f0c1428e82310b1d0c2e60680eb0f02033207cc30b0152004445087fb10ce1e5444180b701d60c5c46887df064a00d407c8333055d0c960088cd0862f004441682e712dd0c2e00888a100221fec18588d30c3a1d6c36588670f2a220c18b8187163d0c5e2fd889c861700442f0882d05ce00444bc887708d6256216dc4cf05b611ea16ec2330606049c16dc16900ad0b1615285c9026e1afc35d86c70eaa0dc42ea895d0852191a158c2a50b9223d40c186a30c3a1aec365875b05f20dc448385d4855f0a942e483730d8e1b2435d88c70eae0bdc17c88f511aa264c2ea81b10a82027c23780b90e910aa605a84b311a60cf430e86cb0eb60de4243895d148a2aa2153c331066611c401a429f816a234a146c2a311ba07340f0833b067a07dc36486cd118e19c44fa8c78850f0ccc53088ef16e1099e23087fe84bb25e4185422b8926012a0c1c99311ee23d205bc183016e080e2fc8802816f02dc0c187cd0fd6159c2a786c90eae176c249861a830717e405b820304ce060c40e822b0a7e20d2115cce90d9a19c4173897904b9060e249804b102220343bd822b100e0a8c05a84b3057234b430e86c90eb6060a115c49300960b9c11542678fce1f5c3b987db0f9e01cc67487d10d9a0b9c33889790d221f62101c20302f6099c17389790bf617040758d6f18be0c2a13bc3730d8e1b2435787571a6e16a42ea422b92f206e6235880e836b1b942e38c9480e7159c1448ce914161b242d785c7118e1d5c15c80b900e502de2fc80b68213061c0da407394c617542ed85af091e1b9415c80ad00e502de05b818703720424403822b06e607fc36488c70df508ae084881d016e06e41158806848707342e3848f119907de19e833b03ed08ae19e833b00222054408880d0ef6157c0ed86c903ef078c0c187610d5a234c52380b906c5076e463875711a631fc2ed41839762078c3c74109816e06e40848183106906d606d81fe83070774523861d0d9633a2084c18703060dcc36386c90d5e231c3ab81b5021230a4417856d0455042636486c70d5e231c08486fb0dc1042667f86c90eae298c36386af1b72260c41488250ada176c69b847d091e120407b843d00161bac06b8387035a042430b41b5830e0dcc36386af1b721b2446380111106219c41686e1148e076c06c81cb050e09dc153418383ee060c19e80eb19fe33a402585670d8e1b24366828908fa120435788c70eae19c4505844107d634dc2d780a918be0e8c50788d3106620940da418388c2221c434882f0f32060a025c04b19d107de00888830f2a219c41681838306076a0dcc187002206e40fb881d0fd608ec1b980350d92172446241f783ee200c173897912f907de00881b9030e0dcc364875703ee032c2b689710bb507de3fd823b046a00d20dcc331066600d411d830f0ff60bfc48781b903d9076e0c38bb10d92231c3ab8a4711a6298c0e581db015a183430b8c950b8e0d04466848f17d1060e19e833b050e1e3c47b82a8816f0a3430d80b7053d054e6a68a010cb102de2f08a2502a6004411d82f50bf620c405b81f7117203b416d40b78f3a222c435818302ee0cec1b686330d1a0aa4354861d0d3a1b2c3ad8a630ace176c2ea80b707d2090c12281b104590aa65ba8a46854f291c0ed8c7883ef07dc45c42a183ba3392146c28d053f00d42fd88af14262062146c61b002208ec133c2670bf622bc41888190ace0a245f4837908fa1b244638c3111a5099e008836b102a20b466482a30d820de211dc30f05ce0b1c51781e683ff0dcc0fbc8e30dc107ce0f081f680af133c22a4011802200bc02b8ae083370b9c1928d0280af066c008802f106e015c2ff88b681bf35bc22b4057892e187436580570df20364008802f10e2225c3d480de83371364008802f10e2225c3d48057144a07cc0ff8805155a1b243ab8c1f0a5e066a0ffc2e7137a3294440855f0a4a22d20cdc011005e21c444b87a900ae2ab42af81f30d9203dc5bb8503175e1d5c06b838f18da066a0f9c0570e4a1c7c368875b03e503de36386c90d5e1d5c16b85af0cb100462fd8bc30bf6004413385f915f10046233844701ee17ec017828d144a2bdc008823a81ef17ec0ff80f700ae119c259883081ef17ec59185fb03fe05ec02b829f08ce1ffc6ab852b03f20dbc51086c701ee1abc3a5429f8bf609c61738270851b17ec43a41ff8bf207fa13dc4cf08b107fe0ff8af884e325e443a41ff83fe17ec133c05708ce20c4435888b0f3a1be424b80d90c3a1b2c06fcbd901bd0976348887e83ff2be422e81fe8493157c50841ff83fe17ec5e18011840a015c2338d5700220dc436386af08d221ec5db853508ae035416981ef0a3d0046102886b11161e746ab88ad06e214ac0fc86c70d921b2c35787570d06285463680bf0136004415782ad119908d62e4865883ff07fc3e682e708d217c2115ccb7147107fe233846904560c3c1908035142607fa115c5fb1249088e47985d483e70dcc1b88177017e026c5544057805e015c2338a24838b0ccc42341b58a4625120c2c54d04e2163a0acc52f03a6083202bc185005e015c41b8871112e1ea419d833d02b1069669686c88337026c46641858bf6) (ReplayFast.packedGroup 6 0xbc1e8410d85c60432114c567156d06de2e789468347032c20d410d848608a40db831910360c74459831b0fca0c1c4248349021a22b41df835d1aa104360db830710920d2420b82290b7a0c6440d831d1166159c155831b0fca068c1e9889f019204321e9c5bd0b920aac24c83d2821b043406a89f111921d5220bc2290f8e11845e542298452090e2fe88b48453229c0db831910360c74459830710921724155831b0fca21b43d085b90692105c1df87550d7624a43e189e704860be45378229023612f457285c108a214846b78bcd1001105e447886d0f420d242b385c9055627c44dc84350eaa1d843af81170232046c35d89290d3e13244f3809904861c2c38687130452185c3698637009e126c14584170c820074122444f8ada140a0dbc1b7058d112e245897b10fa0e2c2af85db0eb61c7c20144498926060455e441b8642106a223c0cb018a227c00887c688732bbc543443585f2245c2ea4215895a128c10a44318c0217fc215c5f9008910a601780e71169109e2fd88b4884722d4400853b133e10820b1c5f911661e8c14e829700ee058c05482768843039c3e3416385e2010c0b143cd8bae0f342ea441b8f4623b2201c55f0c590fb63b086ad15010fae151886487d302b42cb43e3826e114450284cf008904a623c8128877f124c4e043bd8b9e0be44f3811702322afa1dccd8d0ada2642034c44500d10b56215842917e233c42b540e385b20b540ad80e2813f090c00c89e705f217ac2a281b1013e19721dbc24300320d242c58a9d13ce17ac04e81af0ef90eb60eb839882ff31b42438a6d12862aa40bf410182022fea1cbcd550885053615185c9142219643aa87610d761b441fe814d055e0dca1a7c34f1015020e21e839701050e962b7824507ca141a1cccda711310a46148821086df167c2d28583083235021b2c34907c50d8e2e78ba886af17fc2fc833e869f15cc2ba42478602091c182403383f21d2c0d582d904ca00ca1a5c30b068711a43db433f8b9a218219cc46110b10cae41e8960864f0c3c3ea432590ba233c428430b8616215c064832510be24dc29082a8864b17e42ff832a862f0a4413e894286170ba43c38853109e0c941d5897b1b921fc442e8527064e217c19c885b0916157c18b87550eb6239c38f8bd70c0e140c5bb880b071e0c2c00f88390b922a2415587448673372442e85fb10c216d4390874d0b0630bc1038c40864f0c946e4885d0bf221842da85ff00890c9619383250bfe217a192c851064a0c9c2fd886105d2170c67389c2864f0c9c428432b9ae60112192c325064f119442d4325818a1f541c582e90bf621842ff885f093217042908a910abe28d218bc9f11a6617542ed85c9092620e466a87d486170c345e282c685bb1b5c37a42c585d20b1c6ed85fb060601fc0dd883f08b61cd2158c7b1077e1eb2157c29304fe2a5a146c4b719f1099e243837106e605d455440c383020de2049c0930185097e01788a300221f2a05dc0bb016a215c25b87d484bb04643c2424386960bdc12f85ea843b06ac2c98a0c82b30a140ac41f78bd217bc12d8bfe83b714c45eb4177805e2b120a9c333175504260ae86e081f317dc2fd84d481e30cf45c140ed838201fc18240e78bf202de02b8803016e00d42e483330cb21d84368862506e5025e08d849314be176c16a85650aaa025a05bc057100603e41b580eb016e1fb417985fb0ffe1ddc3f987f70b8214842af81db051a106a05bc057016e039c3fe85fb04cd039e3bc80eb18060c3416e800a80af087405b823700ae039c01a82a302a60ccc08485c903ee03c40bb8187017202b4076886b11161e7445286e1058a1ac435782f7118e1d5c36382b718da2f643374109915e04244544153843a039c01a805701f20ccc0788243016a1f9c3f085c902a5090e64080f083ef0ccc0ff802101b6221c43482ae81e30ccc3a7802101b60364454888710d20ac2073c21d01ce015c2fd8b2b01e2097405a80b9015a1f9c3eb87730fb61f842af82a301b607fc0fb86c9118e1d5c15b8c6d0cb2090c2ed42a98abe32ba12ec4610fc20c2c45440f18bc20972073c0b700ae01c42fd8d1508c21c6202bc21d01f217842fd8057006a0a8c073818705520ccc07881fe8553061c15c861d0d96343a073ca2510d6222c3ce81c50b920abc0bb82b1015203b422086e108fa2c7202bc0eb0bc203e42fd821d026e02dc1b28b2b04ba0aa41d580570152317c073839d0746224c3f388b30546148c25982b906760cf435186a90c3a239c46b86cb0a2214541bc81e30b260b3c6448a6b03c222ea02bc441088625041f880570975039e07580a918be0e8c2c680e70617124c13bc8d30c3a1d6c35940e78fae1dcc3ed87e50abe148c146405798be015c23b827706c2039a154c5e1043a17ec05b836504ba25f415480b508d61f62154c2a3026e234c351861d0d5e1b2c507846b11f221cc43181f684ef0c5c3fc425d96562894435888b0f3a0aa43f1421d81f202dc10e830b04ba0cc405b80eb181a0c9441780db0f021f440bd855f04ed0c961b085f501ce115210ec83505ce17ec4bc821c861703e405b830b04bb00d419285fb064e0b9c12e4327906220bc19982ab030e2972192c0eb0bf60c94193832985ce062e0c585c0864f20c414387d0864b17241938a1906490c9e2e480cb064b))) (q (q (ReplayFast.packedGroup 6 0x25a1e9c50f09fd06162878184807f372401f43d1881a00fa1d3cca5007d0e8e4fe803e8623223401f4305888a00fa175c50f1a890b1657b803e8587319401f42778a3600fa121c3a3007d08f627d803e846b143c29e42218a3200fa0dec537007d068e29a803e82c7143c0de412f89f200fa088c50f074d043e1f983f7087904360368065004e00a44d981108173002401780e70e1d028e032802d004e263a04fc065005a009c29d898e812f258401785fb0e1d01ce05c8c0680d3304c5d840558d7624a435688f5013e2352025c30906fd00fe01f88ad0c06106a01fc03f0096068c459404b80e604343e340418b9e0eda01fc0730f8e00fc08688b2807f012c419805508fa00fc42489930eb60a9438f81830b9201cc3e38ca910fa02a4025883300aa11f409b8745080610cc1c38443113d00fe03987c7195221f401f804100aa11f440d85670bb61d7433880730f8e025c034869110b901a602a84a905e213642fe8069194605bc26b404180aa11f440d85670bb61d8436880730f8e13643f2804105d617f44bc8069074e11d426b816f08ae134a034c2eb12f20e9c43e845108be229a020c85d198e030a01fc03f00d201cc051403f809620cc03987c7007e217402a847d111e21b43d0804310fa10642af852d0bb628ec3b08041052609fc36886ad0fca305c1004069807e01a40258833026e01cc3e384d9008a178442e805508fa157c2ed87550ec21abc3568163025e21f420c852d147609d410c81ef04420ae4054810f01aa0b62110c04b054620ca0b1c04b1066015423e855f00e61f1c1cc85210a5a08840b1887c80d3012c41980730f8e070c2af83990a5a32a443e403f80e61f1c11a806905360c2417587a3049a08c425a8775037a00fc1aa42358ba2015426c83f7008225042bb410d80960434419407381d601cc23088a70c0208d4459407390ba015423e804b1066223c43687a1005e10a403988b50d9217e446387571166176c0ea85650aaa175c2e386e4846b1e8c56681a38abe068a086c13709b204320ddc48b1325015602a81bb0f8d015602a8467105506ee26c804b106604dc0dd855f021a22ca115c4e509d62fa210ac137021906ee10a887d09b2012c4198137037601142fc88b31952068a0ddc21510fa06ec0d18884842b0154232882a83770bbc4bc41a3809620cc4008d450c7a0e62097c04b0c7a108a070c28f0185034e63581f70b3d015602a889f01c210dc654889f009620cc09b84d9021a22cc24580a901a6212415289930ec21ab409740d39002012c419813709b20434459889f091602a406980411036159c0e789ed0bb5034e02580d2825f012c15c8832824b159c64140e180aa227c23387c680ab02a4025883300aa212415282b901c2187442e875b0c0208d4459410d8c0210aa070c0a9005e22d407080c70fca012c41988f50c3a1b2c5ea40e1809620cc3e38b3f084101ce61a842880ab012c41980e110360434459856700aa1f1c054888f10da1e8446980730c3a21743ad89f10485043602a87c701c2206c054804b1066180442e8187166e10a202ac0e1103602a40258833018e1f9402a810d1165015602a83be821b012c41982a309b204dc2fc80451036012c41987e50c0222cc1df87610d5a33aa070c0410fca012c4198137019a10c445984930152012c13b8832812f119444f406983ca2a1a030c12500c1012e034810d10ba025c44f80110f8e0ba402582c9061a00bc45a85fb115a1e8c09788b319aa1f9466384488097043442e802f116a025c44f80110f8e1e8c03482e901c20b1c186881b0f46043442e8069005e22d404b889f00221f1c09788b30bf622b466a87e5091a331c02540e185860382097c2e90622362c070c8c10589025e086885d005e22d42fc88b301c2043442e802f116a025c09787e50926068a097c0690f461a544864097821a217401788b50346025c2b6810d10ba01a427f85db0ec21d6c36886670e3e06ec19882ff060a0c3c08a87e512aa060409780c3015208f444a41bb80d2043442e8b7111f208aa04bc81b037601a427f830d05fe0cc421c82e9181a200404b88a70d8e1b24357875713ba210a0ddc069061a043442e84ff05fe0cc4606841681c31e8c070821511590386459847d00d2043442e8097114e1e8c00581bb121a1f940c080e1019211843e340e1821a217401788b500d20b2c52b82e910360384210404b8ace043442e85db0ec21b44034804b018608ae52d87c6812f0f44459810d10ba01a401788b5012e1f1c2fd88ad030e1084147855f0456111c3f2849317d108ae086885d005e22d403480970abe0ca46a28cae812f0ba406485fb19aa178c165844112822382034c10d10ba00bc45a83d3012e17ec49b822b1ade01a2115c84907a222cc2e4810d10ba19643b086d10666105a034c0c905d201a44a74097821a217401788b5012e068e2fd88ac812f08ac40d810d10ba1f1c42483d11166172419982ab111e21b447c86c70d921abc35d875705ee0be40d180970fc9068e0d183d28457043442e87c707a222cc1e98427115a08ac02587e508fa111c2204427821a106e42e802f084d0f4e086885d005e22d41e985f911650f4e44f83d3021a217401788b500221f1c2fd88ad10920ccc2e485d50ec21b442258417955a20021e9c3d10abe22ca1e8c10d10ba) (ReplayFast.packedGroup 6 0x13042e782a505721a8c4948b59017101fe3ea87b7016a0a9415c86a308c221643db88610b9e359c23583d110a100c62e880311572002c405808f07d61fc2018c07f067e04dc02282b50faa022c018834e80ff0cfc03f880b051a1f54045c137008a1edc01380b503ba158c23082bf10b21aa446b846b19120c9203fc33f062a2cec19f8409094e1d1c093406582560332013c0270771016e47389eb0171009e01387ff043e01562af852f0759010603f85f5060100f65278a8c80570a7414b8028804f009c01585e11a8100ae458821f0056211c138823710d61e7401e883100aa0d240204055985e087a020c2a5026e17243aa80550ec100f6138802710b61cd416f831915dd00ae138802710b60c2439a81bd0082079414d823300be022c01e8831004e216c138830900821f8c14d821f10d61e74176837f1a820cc4015807900b602a405a819f0f89016e2e1813711a61dc4351861d12521d6c2f685eb090e17540ae88bc808309c409582a704e2009c42d831f008220c416f84e08083087c02086bb0eaa0714465404184e2009c42d829b00ca01041bd805a8083087c04b88cb0eaa1d8435789290d5a23d446a82a5026e09c4013823710d61e740208d40812f09c4013885b063e0a6c0918271004e216c18f829b0aa2025c39a81e51759019610f80650f8a09c4013885b063e0a6c05488f5030618743ad88cb0aa204540a0813904d609520a0c271004e216c18f829b02470bb41bf411587ce0a9410f85c90256222c435833105ee0be42a0846f093a055437c406584e2009c42d831f02560a6c10f819909be048c41883310752211c2e482a500b602a439a88f503ca1a8c30e86bb0eb60bdc55788ca80b70a9410f85c9066209c418f823710d61e740a0805b00ca22c40a4847d028604540b5843505f200a42a886bf04de187412681c311a9052615285c9026e264c0c188890eaa1abc35d8929076d050615285c90292050423e8aa4804f053420b87e3004e00f441883f70f8a087c445886b0f3a0bc418285c112f2148443d855f073207840e6841f0eaa1d8447386d10d5a0ff427a8595067a080220fc21f0abe222c435879d18da121c53685d50bb623342d7847d01620ae435488d7184e100a013c03d1062087c44e81c5083e1f8c01387610d5a36f220fc417029907162af821e829b0714423803d1062087c1fb888b10d61e742af814c882f345413842dd87ba0e5416e841e833f067c4fd427184e20ee601e883084e30a8c10f88190ace09c43e281dd12061aa430e88d70eb627c445883b901ce17f442d43b9843e159c5614271903209c43ff8a810d52235c10f88190ace073c5614271903209a41824061879e12a403040f7882e0e9a01ec0f70f8a0ba41dc82c701ee1f141dc8421113a1adc3ff82e9043e070c39a8ddb05922bbc3f180a9103212642b6803d10f600fc3908270807b0e2c29885070e461c7c37f875b007a10ea210c2e914610ee639a823d01ee1f1417483b90ffe333c16580c9113a087c06287e30932227407b87c5043e25ec2af887b082f2fdc29243b981ee1f141748417113a03241dc82ca882f087c2af84170eb61c7c6c68819061a108401a4417843e105c2ed4421843e2064309831909322cf442d441799c216221dcc21f03861c846678271843e32b439286890ffe09646a040f781ee2274008885b05c609c46ad821f082e170c1dc842109c22062210c2711ab6087c62984168773087c18d83190fc6206424c83b8882f03dc44e80111a62216a138c0f7113a09c43ff40f79ab603dc458802f10b60b8c21088eb082e2062210c583043e157c017885b0b6a1ffc35b830713e200d43aa892906c503de6ad85fd10b60fcc07b87fe821b0a3c2af891f17d21b24365849b13061d5c34185030eb22e143c540f797de206442d8735051e14bc10f879d10d6222c0d6883d0fc62cac08683730d921b2c3ab8683090e31b460f8a6d01ee2e14327441b85ce0e9a20bc31909c1103607d868087ef00bc45883f3840a039a1dec1d3160d0e8e1e982fe86b709fc19d837686ab090c62f409981320ef2161c729186d0a9e69587e284d7079439a425b839e2a043428258843f28940178ac682b7359c16240df81be1702040c1f9054604dc16c8a8f02b628344e2825b01022c220dec29b14e105961198071024d00260048dc2821b0024153410580122b2a05cc009074502be00484b4813f002456640978012041203bc0090d4101be004816480db00244e8406580120d6a016c00904d500ae00483548053002403b40278932176a005c00b0013002403280270a7602bc3774027801201b4032802b004e0bb410f829b12d217f438786010e66170c2b3802d00521bba016c065012e027a014c009012e1cd403785830b7600b4014841908be14a438c898b17c901b60328205001201b2037c065040a0024037802d005606f4161854b0b2217f4036c961133e02e43984065812e0194016802700120fcc377806d0346263a036c00900da00bc4b080970e6a33fc38c84c10b7a1c0c0fc86010b061ccc677876b0cd22a52051c2ab06663082036c00900da33fc38c80970e6a1184398406d80121c3c1f986ef00da025c2fe810d0b7e028a1f9c009015f025c39a802d0052117c22b871880db0194037806d12c6002404b873519fe02ba04bc6030012)) (q (ReplayFast.packedGroup 6 0x10843448c1d0f950f2e1de883716160eac191881f08d61f2c0cdc2e903350ef609b846b08621f2a1dcc1d90c7d05ee1dc87cb04be05ec1a387e887730ee41748a250d4a0c3442685c906421fa438781e90596032445189150ec21b4407b8db710090ee60c381810f961fa4174864a868f20f400542d383ba0e620a8c0d9076220dc169833d10c20d1c426830705c60b24054829102a205641dbc6a5103d05460a886810d0e260c32b80ff007217044408b0b034632b445b43b1826e294a148c1c303ae074c41b8967103d00de01b829086af25e45a740f781ee1f2c17389790652220423188aa85cb0ccc1558a5c85c3032c1ab40f78762228c172897b110215e4170881f09be0c8c3f488b70932157c07b42e185c221844bd82e503350b866698579076225ec44088a305ca0b8418e83190fd222dc40f84990ada03da1d8ccd3051909ee542827a875b0ccc0a988e315b10bee17d8d228753170c5f04337866e30521cbc2ab066628b45564317835625142be831686c30f3c1eb8576848f0f4c181402b80560d842fb816d048d0dbe0a48959005e215a1b1c49311110d4e07281fe869f11e40ff419b91020dac1a983d503361fa41a7878911450d4e4408a2506a63694451435782ba11021a9c34f06a61fa40e18d2113861724426419b87aa27240cd88a31a4e20121a9c34f09561fa21a7c56308ca289424c89c101ee1d6c402871f07790d0601787f0867f0e5436b8132866b1c5c27641b5805e0a3c14480e7103d011602281b4821b01140864099808a0262040c04501010c7e02283cc85ab011416a42af808a0aba18bc045062d00ce022803283ef01140fb417f808a05fa133c04504cd0bee0228340857f011446642a7808a0ff214ec0450e0108060228200852f01142d9400d808a003214ac0450f2509be0228a96803f011400f4257808a0a52124c045066908be0228256842f011423f41bd808a32320d4c0451899067e0228c84833b011462b4199808a323a0aac04502a901660228058831f01145bd4167808a250a0a6c0450795051602286d282830114375413b808a18ea09cc0450c65018e0228062826b01143184133808a1b92094c0450c2902b6022895c812b01141a94091808a2442037c045117501ae3008356805b031402b806b012203143db8467064225840f4802d012a01bc056807109fa0f641fd83ef028a04a4013406f833213f45a1402d818a1edc23381390fe22584038883903d20c840c7814d005208bc125806f005a08f4099819d0bed04ce5de8860812b25840f48321018a050442c8135027604cc04a81bd08f502560998139027611ec0b381a9012a2e3a09ac141018a1edc216846712c201c4062819f042e21640de819f07ae0f3c4b081e9064208f41e9847b0aee04d210bc5d105f50506062845d0f6d033622e8858815b08f41e984fd14560f62048c0c500d6015c190809112c101ae0628057002200bc3e5806b0bf21f22035c06b018a004439880710f6a0c8404887af0b9215440568a070d6102b61558333142a08f2035c0c500221cc403887b5015a01ac3e48275049101ae0f4806b136102b606280110e6207a4190821680af1ec4008880a808b0334022887300ae11944414045815a01142e040ad80ae220c0568893019a122c29081a30282157c2d38933172d0116022882900ae220c17182e904dd015e02b8873008a20a4066846b1b4a1ef202bc045105202b4449840507fe015c3de803f126e14842af81410b4e2f6a02bc0cd00ae0a5c0758045105226f43fb83550a4e050214bc045105203340568893137a1fdc14b8853051e17cc3ed80cb088212a42dd812e852f011441485fd05c6225c2da82c4819b052409180cc851b0b94493427188ea10f20a0c0ad1126101420083ff028102b6056860110a509be42980110f7904be097839681a72e5c06940338b7600ca135c52906dd093629683b0843f16e41b141b78b7206da0d4c4d90351085626c84ba83ff136426b41c589b21352013c4f7004d06860d08026831f063c01341938326009a0dec4cd004d067e2528026833b13c401341998962009a0aec4af004d05360ce80268293180c01341438bfe009a091c5fb004d015e2308886808b048c022889300ae01543fb40ad805e17e444b405780ae02b2018c5f90c0217fc0184057840a17440a182f105da1ef4429802f00ae225a0a1c3a7015a101420083ff026e157c2918c388283157c61c41238bf6180c066c0cd112d045602a80e6819b00bc42940ad912617fc0228892812f17fc10a408b8222317a022c6010bf200c601880450115023e59d84b914fd022e0178a76808b00c40178137008a097c04580270f96061c43887a9112e18142e8808f199a0a4c147827f0546025c05683e9148e01cc0f981cd0c2a244419e81fe815b0a8c29186a90c3a235c3658503191203c400e81cd0c6622ec3058911015a194a04bc27f0526061c2a885610aa6166c59d87e9016a12cc469833d0d562e9431087171376120c096408f8ba2061c21687a906f21b2436688c7130619c467b83e91996023c2a88b3b053e1fa2047c5230b4a140c6448413003a07343c2408b804e00c409b8045005e354a03fc055116d00c6302802710c204dc022833f006200d415285cf00fe022c4d7800b01520ae43518d670479022e25b8c3110b2) (ReplayFast.packedGroup 6 0x9c25e802902020124232882d0832051c38a81910fa2031c6d541918926313a0a3c465105a157c4c1875708060e1c2ed847d09260a9c21f4029809210642af852d01d600a2013c04b0bfa208c02484190412157c29680eb004e00a62088028804f012c2fe8049041210642af852d004e170408083a71ade16ec228882f073e2a6461c4101857a208a025c04904121194416855f0ba2009c1d5883707aa170c15082ef074e1fb40338d0505de170c2dc804908ca20b420c855f0a5a051c22a834901ca00d4025847d0ba61d743af86710e2e167453e82290bce09d402084ed06123242025c441087a04041c38533008201dc025406780ce05be62281fe80cf019c0c8816f15cd0b2e1e78822857b157c29684190051009e0248027041320d42fc895b005e0d4a013c3310092009c41182ef0bfa052441b85b90b86157c15083a70fda34140a3c465105a157c2e188250efe08243b38757028e174a153c0c70fa1082620c855f0a5a170c2f58a6f0b0e12f425f84c308a20e7415385a512fe0e2424785d30eb61b7c38f8208854f29bc2e1873b0eae3282150c049075631a4683822b9ace1ce20e3cb710d8e1b243578757038d051e23e849317f21f42013c02f106e0124296855f004e170409185f5083200a46b784511a0900a6412877f1ab206f2013c02f106e0cc4075804908221fb46ac8aad14221b2436680350eae19c41af85db14fa169423e8029081e009a024c8270092208c0178837050617e441a81471ab21fb42af852f104a1dfc11581bc82ef2f640bb86c684cb124c13242838a760fcc20885c084cb06045f4420b929206aa024c36b12b6099417687ed00922fbc020855f0a5607e4150882d0506260c2818387054e00d42fe8149106e319c249820a854f1d5c2e4890908790a0e39489eb05050a8613282ed0fda0124150848b02910a860fc8c67050717f441b404984ca0bbc3d98827009209c6230814880930bbc417804918bd099641382c50bfa20dc1b5895b029218ac3f682eb03f2157c4f58c670e5211f42458983104220b2121c55f0b920dac1028523048619643aa875d11ce24a433882650b0616d42f58ab3004a0d3402c42658b92339432c875505da20dc09b82a5039a244c0a487a90abe148c32c875b0e3e1bf4281875511ce339400e801f114625e44408111070e10645ed857d05aa22ac06f845102de09c40ff424383aa17241508836841f1f7c23285f0840f18043f342018bfa1fa200fc38b071e007a0eac34907ad071625f8c54831305e40c481388373099428941339006106c41a40878b060e8436e86db0266276c2cf8087082604ec1a881a88267155c2b4828318aa04ca0dac4dd0b3906960b681c4804f17d4013417791ce13d2097c6ad0da20a9c2ca8bd9067a0802030c16d069d00662e285c70265003e0078019041d01662cf859d010e095a02bc0fd059501160f981328083010407583d902ee207402282b500b217f4405805707ce06d440a87eb034a1f3c065855f057a2ee44078035121a21e403081c3143a04ba0d2c04100b217f440583e70fd60f640bb881d0117124c48f86c90eae1aca02cc177008a0f641ea82e300b22e743e78041145e069202cc05900820f640bb804507aa0b8c40f875511ce11ac4078979058a27ac3f5405987b205dc40e84931522207a022c80700b201040bb881d07b220343bd880b07aa061c0da80e717621b24463875703aa31b4022848f125d016602c82ed0bfa207c020880701d6022c1038c5f00820f6412181b881171fac0bb838d1039016602083d901d601643f58979074e022c31c4059900e17f440f8177103a0e341628058871b07e45bc88e91529081e1038816865f07e41d841778ba205da15ec04108d60f62103c04108c20f620d2c4671029016602081b907b101061ec8177034a202c2fe881f0b861ec41778059102a122c02087eb0abe119429785d3101e1d543ad875d11ce1c7c33882c50b062a5465682070b3d06963d880410fd605dc1478059102a122c2af8a11006a01545f48807030233543e740598f6205dc02c80410fd624dc02a880680b31ec4290817700b20aa20bbc81d02ee332a02cc0c70f9e032440380a900821fac02c880b0bfa052440f8493108a1d8435689750a422c142af82bc80b300bc40f8123092606940704041860a267c2908d6f0a76203c1f5881f0bfa048c66585f91016119440a80590b9200d419780c900810cbe23282a910290106063832f08be205c020845080b3119440a855f083219645ed83f50ec21d6c2c286d10cce1c7c2018387071a0e24221877b0152031c3e78181092601641b943eb860a267c29d8d6f0a4200bc40581490b0616d440784190c72180440e855f0b862a8c5f243d9824605241ec43e7805e0fcc40f43d9903e00bc4054099855602621ebccf5132d0f465b587e6879f00bc41b41178236045c0b343cd8a46157c2e48a3686f71a444c28cf684e702bc1bd827283432a5445541938fbe22842af84930bb500a60d0819300510c9e1e68307064d0f365f388388797034400543bd82b61d521a9c8b706a62892169c56d05a50d4e30083bd100a0f2c1d58111100a03dc41b8d8918be115c22883e306a50f2e1828d52877b2c2c1de83cb106e0f3440f83cf04be0ba435243cf906e10846a943cd9a4e1a440e988a30e86)))) (q (q (q (ReplayFast.packedGroup 6 0xa9a004c05f0342016c00480490882018402f8249010621444b081ad0582068442f805b04961f5424982a702fa09f401a85c10a4214ec03687f08107018402f8249054e11ac02d406d815217243c3842d07560b142af865919ca1d843ad81d90cce1c7c098812d0a060f9412e405f8012016c02f80490bf2002202fc0090842018402d85fd00160a9c235885108c2020c42c400980160184093806d034203cc314800916160b9c1a081e90bbe08f40e085510b062ef4105803504ea091c17f805f02d6041a079c12700da018463884fd024e03ca004c00900d9049e300806d861201b2079c06112c101b602d83d504920a62030c02f00da018445b80f304fa092c01a87e9050e016a079c06d005e03dc402805b00c222dc00582d90fd203cc143803481e708f415e833101e5028e180800a80c301b401781a10e1e03dc402828f084204040bd805b047a028c01a82bd048e0cc40b4806106ee115416586c6811b1b1c357815281130bec005406d8172016c2fc804908820324005806d18be0444041c2db010501b605c805b0bf20124220800b038207a406480cb087a0e1c11882e7058208241508185024e01b41b08089011a094a150c397006908c602d830104fa00d41e682a080b7048c02d410d84960f442e483330785036e12482c880b7050c0a480db006a09f4086886110be170c18688570abe016c2e9847d001610f405c82bd070e0cc40a5405b84621fc402d8754861b050c0a4810d10be036c01a827d1b66218411882a7061600b43ea84990b861fc42af845d0ba621643aa875b11ce1c7c4f586e906490b8601680ce821b036c01a827d005e0434216825f05d20eda086c0db006a08c40178805051e050c45b887102f609f445182e108421fa43e5891f0d921b344c186710abe14bc0868503075e169207ec0fd0c1d036e0a181490626217c43085c3054e157c32c89b9061a12f406a80db06cd0c4e0a1802f02f622dc07b88050b920a3c46d899c861b05243aa87610d5e1b44186858b10c10c36017817b1a1d0c260f4800a8083097c42b402b805601020bdc17b0081047e08f8040811f023c0204237846e3322180caef00810026004804085f7269402040e981d20102172c751008101c6038804085b320f402042d5972a010215ec9df00810ab63a3804080ef01dc020405f80be0102119c23300810a6e14d804083db08dc0f6425384a60102127c24f0081095612a8040853b08dc1964291862a010213ec30d008107960f2804083d307a4020425186260102125c3210081092618c8040811302240204231981a0102108ccfd1529072611880408213057c08441c7849601020d2c6010f91020619989ce801f07e40d581d70e5e1ab435c86891486003c040418586020bfc0c289f3034a17da080c5f90c0204020d0c323008106661428c4282db158c55b4151849209fc094410591d602e2080c7cb005e1eda07fc531051e10642af8a3a81f31dbc3dc855f0bb62fa43b0828f0f5e04bc20840f38926071a05bc32705910256082804081230a8c1b140798d4e2352024c0b7008100de531831f0b8e0bec0cc40338a5e036c43481f9006619fc38d8739006e0ee402488a900f202440e482590c02216203cc0db10d200cc33f871b0e72012445481f902b20104363852f04fa31d4108820d105e03cc0e1832305320d6c42c404983f214bc1dc80370abe2ddc048827d0b0a167a019c0db009200cc454404991ce07e40d0403397de01042af852f0b7607e44738515070613d454a80250d5e01e4455815101b6118c01983b105b21d2c02482ab006a025450e821103860764148868714ae2fb4430865701520a7407f407997de010447381ab0af607e435785bb00f20ec416c874b004e0aac1988035061a19942fb89f302da03e203cc55f0a5e16ec0fc88e70a2a0e0c27a86af01b604041988a1505560ab401a835900da216403c828f0122076450e410197de01043578101151e285401382ab057a00d2080c0db0abe07e4473852f0b7614541c184f5004a1abc12882d5143a07640e4861702021b7434183a10e7a29f409142d5851e17f442c42cb91ce07e454a82ca834317e40d042cb8bf222ac2308142857b0c341d1428d8b7629ca105c52f041509c60a4845f12f221fa0b2c2711151046e1768d78816f046c0b28035016e0d1c14682bd030e11ac43f828f01d60a840518354857b11f45dd428d868e02dc15e811b051a09ec3e4428d851e157c132827b0f59082607387ae816f0af408d8209016e1ebc13dc2e9124d082615e811b02ca00d41f982cb051a1eb414387c88237082418587b702ca00d408d87f105ce09ea165c0cb143109ee4bc8c1082cb0c3400582330ea6059208dc20910be157c2e4847d0ba61d5447383d506160cac08d87b708c2002c42c823d04f60e7458a411b86161edc42f855f0b9211f42e9875d0ce21d84333875511ce14bc42787870faa08540be846b07b60fc44288443015211840968bc910b2046c18b835485430a843e442bd83d2002a153c30b0f6d0a860c382e50fc20a1c454420986320b8c577800a8097122c2e940278096009c3d941918abe29f2025c04b0245059e6368166828f0c240204101859e00dc1dc8090805300a4024802708d61eca025c46b0091009e01380298292048c16540278092082402585fd1046) (ReplayFast.packedGroup 6 0xe6c121884d0142009c24980da808b015c41b82a310e21ea45128d41010a009c04d861d11a60adc05880950d921d5c636848714da011204ac7a910e2015c41b8095015b04bc3b0409b8d961d6c04acbd914da05fc19e8266810b015c41b8a25010a21341698094810b0204451815d1a82015c41b8a2510e21ea42e48333088202a4063818311a61dc43e586a30c3a036435d86cb0eb6275c1b888cb08de02b2040c0f9144a03e46a08057106e03e407b88710f520214364808117b203f40ba833d1bad021602b8837054621c43d488c70eae234c15b8619017e026c63680c1039a0afa040c02700ae20dc36486b10102021419e814f0dc102061b5837906e60a2404087aa810b1b245ec873b004e0dac3d482af010a0dc42d280810ace1eaa07ecdbd11ee05fa07cc0f70f96015c41b80f90ba21194440855f05a601541cc88050386166414d83d481f322dc07b87cb00ae025c41b40f788ce00446a0408f815202d40138c59011d01c6038802681eb16c42d689ef057101fe02b8837012e01fa074c8b700ae015441b4053850a073c0294083812a009a02bc0f7100a001c04187cb00ae0c2c2b180e9185600fa074c00701061f2c02b819b0615020e0418d4101ee2014297800703a6020c14287a90022050c45b80fb0d921a0439d8ba1155a0de448f8c1d03a208a430482dd07be257a041c0eb000e03dc402808310c2097c07480270166275445b40e98106218407b8805000e21c43d480ab850a030c36686710d961a0c36489830d32198c00881d30a5e158c3488b85074a141c0ac8199048201341ca82630366151436a8785067e1a2c09a80ab09062f2411640838106028e07b8805000e0b8c30088b7077e11ac3ad88810e3e3634162408385c6009c18d894b0e1d015e0a48057004e0c6c6ed405786d6015c58588b680af001c1df875b0eba1c7c338800701ee2014142852f1b1a06442d1403987c20e5419f86d70e0e298c2504027804e1f9c30085f90fd200bc3ea4027810600a400380270f9a074c01c8cad0e4a1a2447587e90bfa09643ea4039804e1f3429780830052001c2b3828500721eb401f87d900ae1f5401787e901f6048c39d8a7c80af020c0148007004e1f342fe83a90fd100e601c8057004e1f340418029000e074c2978285081a2c32041c5d1010500e605182ef05d200a43ea802f0fd217e4041401b83ae14bc0c38011051e30d446f86c90072231c00d4083804e020c3e640a381461eb401387cd0bfa048c2fc87d505e61f9c00380b38abe074c07940a38fd200bc3ea82e30052009c3e6802f0faa1804041c0550fcd009e01382f105da1eb43ea83f3005e1fa2013c0830faa00bc3f483f30f5a009c182405b948e18640f98128804f020c3ea802f0fd20fcc3d680b300b6114c013405b8146020c3ea802f016625e43ec87e90bf21f9c2af852306f603e407a83cd0a061f4c38f875b0e7a176c53e827512da016c07440f983ca1c4207ac3870fce157c291896d01b7176c3b086ad195e02a446940b3841e028e04187d5005e089a041c149040e08044bc87d90abe170c04187ad060a17641158c68810703ac230818b0fc1018615181a680bf0bbc1bf405b84661c4202bc2c50fb1006e4c1801a806f0a5401b4049800e00a2020c2a5026e172402081bb09161d543b081830d5e1aec5b386d10d5a03040598a0f11aa08bc687404183761d843688406805b1f2400888a0801f149c00740098f76004443b40078092002402d800705d20b8c02085f900ae1f0415387c9005a122c04187ac80af016c0048049000e0b8c02085f900ae228417387fb10ae0ba45b987df023e2ee401a40578012001c17482e305c20122020c009000e0ba4171804905c20102003c007006a09f4051400780ae0124004805b01b60a9c02f85f9000e1f043e4802d020d001e02b80db054e017c2fc80090092016c062800700c225ec01f83970ff5018645087df092621dc03080ff0ff501863ef88a10926060403087150eae064a030c877083213b41da8d74800f015c06d82a700be17e4199805b00c206ec3b086d1155a001c38184650ced001e02b80db054e017c2fc8061035a0ccc02d81bb0ec21b4455685c905561d5435d82f905ee239c3ad8049018a0ad423280f910c61e343ec87f50836046467283cd0726001a030c05b0e660c04030880312f201b206dc0570092002402d82490bfa18041808d190e5a1c3c39986ed0e22265422d87550e3224a455181b6819f056c44d408d90a2180443f405781d6012400480cf0496028a024c04905c6036a024c0490012015c04680fd0ff5023601780091a52016c04687c1177200d413e808881e7289c61a408d805e00241478d290abe0ba4508803504fa0b2202bc04900220234079827d034203d43e4880305d2015a07ac04900220234079824b00b600d41558333037617243aa875b0d76239c17b80f501f2041e14387ac81f31c7c4bd8937007e1fcc3bb85210b76157c32385050a0606c400fc393003d03d6024801100b62c5c024805b011a0ba402b83b281e722fc3d782e901e9023603080888107060407c406180b609f40d0824b006a01841e88083011a2f52041c0110f9200fc036c46510fd018613e803500b60a1c086405f805e002402d825f05d20edc13e81a1049600d445b82870fd10126004805b159e)) (q (ReplayFast.packedGroup 6 0x159c40185f90c020d04009400b81461fc40178013040602fc05187f1005e004c003828900161fec2b380c90b82048c29080d9006a172451e841906222a8467240d981461fc4017800b0ff6032405f85c10a42004c09180070ace0a2417a871d04f6124c1df81c314761d6c20c871f195a0c42064c0a3018f1fc40178209002502fe05187f1005e004c17482088147001c171831d06360c1c4018027006a172405f87f50bfa004c05187fd02920ef41df40bf815e178401e87af08d60522057c5fd0025028e2b389b909820522050c757090e298c4c1856d138223ec24d81df067e140a005c00b013605243f8409b805e023e09180128017001c04788030ace122c2ed875b0eba1c7c33884650fea026c3f8801105121ebc49b82e9007e14842cf857b195a070c00584ab004d002e3f8802f0026001c14488030ace176c3b086d10256060414e8375066217dc076800a813711943fa808f1006001c2b3848b0bb61d54171831b060e009c01a85c9012e1ebc22e87fd058a17f46b380a2812f17f401e40958916176a047c31d010b1fc403ac02f00bf17e4009403d807a10b4009802f00be01ac300830b0051017e01e8013005e017c014813700ea02142e1855f00961d543ad875d11ce24a438f8671011e148c2c18cf716f200945ac8ad313b6167c26181b9083a095a047c01300ea021401e805f0052023c4ba83d4811f157c2e1804b0eb61c7c2328c61062102160098075007a0214047853b00d9023e017897510bd0216009802f10be0bbc04285c0801f160c007408785de0b12042c013007a01d440187a500be00a407580850b0608d41d5800e810b068c0364075802600bc5648149002600f403a808500be00a40098c2f0ec21ab401788fd0fe2021c04781e50015023e2cc82750e9a0e9a043c013005e30bc3ad871f007a1ba4428408580be00a401782f105de01ba03ac013007a017c01481dd00ea30bc040c2fd0ec101d6009802f1591017e01780eb054e0524003856300be170c02587550eb61d7447389290e3e19c403a897b007e0bac2da85831912276c5ac8ad3004a25cc0dc81c50b3e01de11c84c30a8d01d6003856300be170c025875d0ce21d6c38f875508b6119417485c10a4201d442a831080eb1e34431892911ce16d461b8ad30372021a02fc0070ac60ad402f887f0832349c09985830815017e003897b007e23ac401403d802601d4040803d00be00a2033c06710fd017e003828505d2158c6d282c50b06082a01ec03d012e004c0428075005e217c0a4813700be00d403388fd06ca1a8a02fc085002600bc01e809710be052402f806788be22a202fc03d012e004c04283ab010201d4102802f10be052420c82ef00ce14c42e0845508a2039411a80d5044209dc04a82a3026e01dc0a3808f00be0cc416b86b1129e231c3df4095813605b2042c03d00260254017808d058a0bbc042409b96b62a0204ac01301d601d41518583120200840074081807a004c0178cb080eb00f4009802f196200f4009802f00ea0204042c09710bd0206300803d10060bbc01e814904e222a44bc80df04da03940b74075805e03ac01482e9054e1084064831d100601d41be8112807b00f4009802f0616208c2e1855f185e1d543ad875d11ce24a438f867118c200bc1858823026e1e1c3f883050b06148c5ac8ad319ee06e402cc15f00b100f601e814880df01543f8403d8ba2004c1ea803d00de00d4042802f010208143ca82ef0b86157c61787550eb61d7447389290e3e19c41d385830a462d6467b84f509860162042c0130ba20f5401e806f006a1fec2ac808185de00a40038cd50d860c1c01381c3089a124c4e087210ff61d7401f82850a5e19c40c8887680df004c01e85d107aa01bc014800701020ea43fd4081800e113420d831b0b06009c10f849306ba2702037c5d107aa0ad403782430ba20f5403782ef074d01be01e87fb0ab2004a01ec5d107aa0214009806f012a00a417785c10a42157c2e180810ba61d7c38b87610d5a1d54162803d02e2026c22f841917b613b42f380a0807b17441ea8085002601bc04a802905de170429085c30102157c2e9875d0ce21d843568755007a0b142e1809b08be064413a837f0662028647e84150ff9026e47e87f4807b17441ea8085002601bc04a802905de170429085c30102157c2e9875b0e3e1d54162855f0136075c0c68d130079026e09b87f508be1ff4169814706ca00d204ac2ef058a3692047c0af039209ca042c01300de0c12040c47d092601fe5fc802680df160c2da85c30abe148c03785030e361c7c494875b0e7a17a40da85d280df157c2e1838700de2c442e9406f88fa124c21f8057818e009a009c013008b148c05c4013808a02044518057106e0a8c03f87cb010a0dac0098205051e0bcc2e083d50ba201bc0fc825b011e075c545406f83460d4c440401380fe011404a80130f960d4c440835514b1004e04088a3008a01fc3e5808502ee025445b818700ae20dc15181370f520e6c04788d30d461aa430e88e711ae1b2c5d881e311f203c409d846b08c21b741d085150a220b3c2c985030ca6004c037408f80ae023c41b4095808a1f74042c04500fe1f2c4308085100a0bb41ab4085961603a203fc08500fe2012042c0450102228c02b883705460bc4182897911020d4c2e8855f07aa) (ReplayFast.packedGroup 6 0x32a416987b707561a8c38d873901520a7c6568503082600e40e183870b4a09d421e844301ce0ab40e3401980321b6c23083a081d300dc32c885e81531a8c38d807300fa140a037c55f0ba6148c272859c80cb148c0788823006e217c02382d3040a157c3c385c300ca01662c187550eba239c494867109ea2d6402c8ad280cb00dc4f8885e808f1fc401b885f01e203ca01ec03710be03c4411806f12c203c4411811110a200dc42f855f0a46033400d80a901d21754672875b0eba070c0ee871f0ce2253c281826b00ca0e1c13a803d05e2117c21e885907c6115c0768103021e0fe4023821881d302a40888851006e217c2af8523019a006c2e18d410832124c23585db14761edc3ad827505e2117c38f8859195a115c0e1894f020606fc10c40a981e2208c151803710be157c2918137019a006c05480e90b9220e416980708153253c05480f481e303c43f8830b137a2144194885908360a9c01b885f11ca11ac6a040f1800e2fbc05c4079932e0efc04280b6806f2c2c0a180b901e2208c03c81dd01ee216401b80bf052220e201bc0b9161603dc42c80bf006e20e205fc583043e1db43b586b90cd2065c2c5403781ee216405c8b0b028600dc1e982ff060605ac0b4845508f202fa07bc143006e11843db40f1854e050c2358143054e0c2c42880f108c20d5442c40f19616001c4de88eb0fe101e658580cd003600dc3db8339054603c415d80a900f21102078c6a311ce1b1461b40cd81e2208c21680cd00d6217a066c0cd0fe203c4079c05510450336066885101e60bc41a140f3819a214423283a701e60334428838b01e2208c2168d4100d6217c20185c31ace1c6a079c0cd10a2216423187b708ca00f2066cca90f2e00f43db80cd01e2208c151803d0a7604dc216806b1a82217c1aa855f0b86148c2c18d670e361ce43aa85030b3a174c1c3840f085e0eec322839d058503c66b580f1000e26f45f787f081e30d2c42840ed82560852013c24b004d039e09e802681c704fc01340d5896e009a062c31b004d03060628026817f17840ff401389a2004a05dcdb90b010286142824c80fb0e0419f407b8a5e066203cc003017500f6091803c80a30c1c14c40378bf200f200ec01d1961006e00e8856802b291c30e86cb17b21d6c354869d0546000c14488b9048a204c19e807d006e09ba002ca470c3a1d6c35186bb0d5e0a8c09b83330b9201e44eb88cb05ae11bc2b281548003007415a80bf0f4a00043b28a80800701d4001802f022a004a001c02f0f4a004c00d80e6800300a44b2801d0052001415188b906660cec19e8001118e01ec0f1812880030074014800506760a8c19e81e3025201ec354869d0e7600040ee82a306760cf40f1812900f61aa434e86ab0dfe0a246238379027604e431780a10d1a26fc00180c100a2005c21d84eb084a0a5c2ab80150a8a1682001c1390d1a26fc06a819d078e08b2000c33b067a04a432682a30512311c09b80110002000c0e580d50366116c07140d5848208fc2b4819c80f701ec30c8ce3056d028615181370912085c27485570b4215142a180150d2e1a6c489861d03d50016017801312321b2445c833305460a2462383c9078a00145ec81e306f20624317868d045a17e4437848b0ace176c4c380148043008401183b0808f058c127403984a2009a015c30f004d0076017801306d600ac11b80d5105a34a42fc8123003a21dc348841901421cec63181d30eae17243fd8193047600d200ec02f01aa34a400981230072148c015886707560074340804705061fea023c02b008e00e206ac02b04d200e601780130bf200ac0178013114200e40ee80550ff60fcc3e082f106de03dc050c5630d2214b466d4039905a00e420d87fa807300bc0098123105a00ac2b1836b046e14bc0e980fb01e61cec3e08191007e21da00ec757130615b4227850513823274050801d007100ae07687c1005614b429780f110ed00ae003802901da1f04015887701aa0154078cca90ff503560178d28805700bc694802b0af600bc00985d101e2048a015c0f9000e00a4017801301da34a4091855f00aa1fec015802f0026048c20c8d2910ce1e540de827f05260354358819f0eae05e465a8c9902cd03560038029005e34a41cc81c30f82004c02a87fb05e2048c1d586e10cd603540f7821b1ade115c6ba40f981da1f04017801300ea22842af812301f203f40178013000e00a403a88a100aa1fec1988ca910ee10642fb84bd020e01d445080ff0b55041e2ed8a3b0ebe0db419a40ff892607f2015c41904ea318c2e4802b006903f603a80070052228402a87fb05e214b407b40f9805e004c09180ed0f8201d40038029114201543fd82f10af603c407bc97910ed03c629688a10abe10642ce8bdb0e7617243ab80351a12064a076c02f00261e5407583f3000e00a410480550037006c51240e998361752072c28101f61b241b840db8502093406140d985c60b12065c4a9004d032606886ee805b00b442f40c785ee0be41128116817f159c24583ed0bb5028e146867e81370ecc3fd40858196009a005c00b05d202fa005c0c70ff6002c00380a301921fc4008809b0f5e0214401848b0bb61d6c38f84650fea00fc5758cac810b0214064c00b129603240f680068193002c14c40c78016108405f8369058d02fe17180c68147))) (q (q (ReplayFast.packedGroup 6 0x7e00083490422008c00f40098a5e0a140e9856315020a8c0048a3f00721aa405e80b10d36187c0298b8b0f0900262b181d3050a274c34d8245009e090402680530d7e14bc0008a8105462a2c6d380390d461aa40fa81f10d5e187c46b8a550ab60024116868f0d261a34313860d00c605340c7803b01ba04740b9810902c1007e29182ab0002173c2dc8563164208440a587670ed607ec3228669003d004e00081050002004c0178019004e00ce1718979001500b601a81e700a100ae0ee80810cb1009e00080610051006e2978bd6802b00042dc875d0ce21d6c38f87551252239c2e185630b06148c6568b5909ea167c2ce81c500ed004e000802f00320524000802f0032005400d808505c6004c16280b7177a002a00dc001005e006404b801b11d618043e4835502c9006e000802f003200a409b83ab002e1fbc2c18523032a33dc20e841304f21c6c4738929004a30dc4b981c5035200441d084c106a207da00bc2c505da26aa00ac01d000200bc00c809708ce0692009c001005e006417180c513021ccc000802f07960062008c6d90dba051409d85cb09862d62006c2df00e5002601e8000800b0a8c29781d703f2000c002832f01de00cc05189c4800b1ac435a89830c3e19a410e8ac2800707e4151852f03ae290c54586a30d52239c46b81ab0b262b0a000c0af003200240018005011e000402f800d0ac60a24008826505121f2443f80690d21004600882890ac61194132887e8023114c00d400d801226f4000400980060014047802903ba0a243b180c28007006403a80190002023c00182e7001a0044173801b08ca25e4004400d800600341748001002302146d5400d8006006404780010036003423289bd0011003600d800300320014047800101820034015803505d225ec673838510fe172467283a6801b000c174809880070014000808f0052077400c80030ac630a435186a90d5e235c338802112561a4400a82d110fd001602f8019009200143e48001001a023c178897910fe117c17888a9002209b406f80130e66040c0df82e480230bc46d5400d800a0004047801b0f9232a40364005808a023c00c8007005200142af84930bb61d6c38f86fd0ec21d543578021025d001600380290032023c2af8005085a00443dc876f001a0ac2008c019011e001402b82a8800b001c014855f003602543b086ad1b7a006c0038029010600d42af80950eba19c44fa875b0e3e1bf43b086ad0da21d5435783990c32008419b81f302a1000602f8001000a1fc4001800b0fd90016000808f000a217c3d2886f002202ac002800110be000c003883480230014000885f011e03ac016801103a614bc2b18003106a021449f85070e4a1b44674401190be03ac0168003106a02140138046800b000400c80050116023a002c0010032023c05980110036000c0148085004e0222000c001001600043f68019011e200c3bb87f30abe001424980ad0bb5001600088030abe1fb400c800503ba1fb43bb87f3002900160008803000a0062006c39903c2073409b82a50b92232c3aa87610d5a024c15c40058abe1fb4047849f026e1ddc3f985c90666284400288cb044609fc14981e1039a1d543b0817903121abc356879f017602744694001801a1f240008019002e023c00382e90842074c140803f0056030c06d86cb10fe1a0c12c82c4807f00d403f83ad15b200fc050887e802f023c41a88fd0c3a1b2c354867111ae075c3d28c1718460d1429780e1135a2d5c5ec813b00fe1cdc265807b010500360538019011e000421680170ede1ee4003828103a615b4006852f037a09943b080e508261a7c344833d014a091200bc0a7003200040478007050215b400b8a110069005e140856d04ca00ac210400d8ada074c1408a63196a326414b86c90d32260c12281db0a16005c03e400180020064047801b0016001c693800d10fe00b45f7803e8003023c00d801900520004401855f00b6122c2ed82a30eaa1d8435786d10d5a19ac0f18bd9182e291c2488619035e1e7a000c08f00360064014800106890036147800703a6158c297848b01f603944e0810b04ca0494340876102f2104c0ac82130d3e098400682448003010402d828f05460004623805480b71fcc3bb88030abe025419d833d0ec21b4435681e300b5015603880550e65010601a804100fd012600180488153232c15840a780aa00a2052c213041a07d4006409981820b2203fc333109501ce1838cec80cb035403f404796be0b3201ec34901320e4406340378c0200da00cc0191ad500e60eb88d90319006601b885f01e2208c066801b0a46157c01e804719521edc16980651a8200643b0875b0eba1ab438f8671053e32b428181c3070e00e41ed84130b4a09d421e84430196039c0718b4305aa152412a4039806e217c2af80f11046148c00c875b0e3e140c65681cd007a033402382a319521edc3b086ad00e60eac3c383e90f090066032803d008e03346a0803710be32a43db83ab0abe148c0788823026e213c3c388cb196a03a42d685c500721abc47380a9003214540fd80a5195a140c0f0807c814b0504052866105461c9446b86ad053e01cc15f80d7014e1b840ab8120815300dc42f80651932350201cc03710be03a42e280cd003600f4023855f01e2208c465883900ca350465a82a30a46) (ReplayFast.packedGroup 5 0x2c00480070052001405c400b801602e41b580970f9200042e1876f0012001c014838d0abe148c02c80a88017040403285d100160072007c0970edd003604b87c88017008c000802f0032180400480070052005c216800b001a000401780190f4a1f2400f887f001e021a011c467002d007e23280168017002c0048007078200a2005c42d0016005a00dc009000d00560048082802700bc00c40118002224414f400b80160044000800b005e006400987c108d60004005802f0032003400982ed074e21dc00080090f2a157c2e1802f0a46160c02c806f0e7224a45ee80ce8027119c08d401196c61fea006c00b1626000401780368017000401780190016170c00687fb0abe012c04d8b11010d0036000802f00320bbc1d3800b0abe000401780090b86148c006879500b227c2006c5230abe002400085c30916012c633802300b1002e00584650039002e000802f003226ac000802f011a0004017801905de14ec0218001005e0064004829b12ee26dc376400980020414000802f003205240068001002200bc00c82e3002601e43ae8671012e002c00485630652005463480b8802b00bc00c809705661eea009c001005e006400882e300160e9c006801308ca00440058001005e00640ea802c8027002443b8563000200342e1804b0012218c3c68011001600bc00c82e3002a0e9a006c001005e00640a4801100160004017801905c60e9c000802f00320024008800b0026158c634801b0e7218046b3800d1ba5006e009845f00ce034438c4013819221fa008c027001200a40098010802f000401781490031004e296803110fd004615186f28013000401780190012170c01c802b007500260088bef0022006c2168013075600040178019058a180417187a510de00240144011800200bc00c8149000200bc00c8017006600042da85230b060eac2b180110051006e000801f0b8619643ad871f0036007c01c80270836002a01cc0010b8619643ae86710eb61c7c3aa892911ce00bc00c85630b06148c2da8ce50e9a2d640128bdb12e63404281828b04720f743218b0f0291007e000802f0032052400e8001005e006400f88eb007200ee06c8028807300040178019003e23ac043806b0ca1007e000802f00320524000802f003200cc000802f0032007c014803900d6200a01cc2ed058900460ee8cf70fde065438d841d082609e44738929004a30dc4b981c500220e846d38bdc803f000401780190c0221bc4508269005200042da85230b060eac01780190ac6007c01a805103860174644827905161c6c38f88e712521cf40128c37038a276c20981a900220d441d084c101a5)) (q (ReplayFast.packedGroup 2 0x1c006800f0b8621142af8058800f00040098097000a00440038803013e22a2003c461002d001600080130c02002c00b8001000a2c0c00a8035178e02fc4544005800200240028007005216e41b580b90a4600640108bf50049006600085830a46157c00b85c3001201642e9806f0e7224a426d8b58800b) (ReplayFast.packedGroup 1 0x5c801b005200040098097000e18040028001002e075c04887c9016a000a003c001002618042918001002e004c01780050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294913 : (runProg 6 (evenMask 217) (s2294913,get4 s2294913 0) p2294913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h56 h58 h60 h64 h66 h73 h113 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2294913 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3994,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z964 u91 91),(R u37 (R u7 Z1971 7) 37),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u7 Z340 7),Z4113,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1193,Z2332,Z3509⟩,⟨Z573,(R (R Z1496 u89 89) u125 125),(R u50 Z2560 50),Z3715⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),(R u56 Z2810 56),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4018,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1022,(R Z2061 u120 120),Z3337⟩,⟨⟨(R u1 Z396 1),Z4138,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1233 u120 120),Z2354,Z3545⟩,⟨(R Z623 u5 5),Z1543,Z2647,Z3780⟩,⟨Z802,Z1787,(R (R u56 Z2883 56) u64 64),Z3929⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,(R Z1098 u30 30),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3401⟩,⟨Z460,Z1326,Z2388,Z3596⟩,⟨Z699,Z1562,(R u37 Z2710 37),Z3830⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z1869 u108 108),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z3951⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4078,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1146 7),(R u44 Z2230 44),Z3449⟩,⟨(R u27 Z512 27),Z1432,(R u44 Z2442 44),Z3661⟩,⟨Z728,Z1595,(R u56 (R u50 Z2765 50) 56),Z3879⟩,⟨(R u50 Z884 50),(R u37 Z1910 37),Z3211,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u101 (R u71 Z1997 71) 101),Z3318⟩,⟨⟨Z360,Z4117,Z360,Z360⟩,(R u56 Z1197 56),Z2340,Z3515⟩,⟨Z586,Z1528,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3746⟩,⟨Z778,(R u50 Z1724 50),Z2817,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4023,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u57 Z2076 57),Z3357⟩,⟨⟨Z440,Z4145,Z440,Z440⟩,(R u57 Z1245 57),Z2362,Z3568⟩,⟨(R (R Z651 u69 69) u73 73),Z1548,(R u56 Z2653 56),Z3786⟩,⟨Z809,(R Z1817 u97 97),(R u57 Z2921 57),Z3937⟩⟩,⟨⟨⟨Z247,Z4060,Z247,Z247⟩,Z1115,(R u44 Z2179 44),Z3412⟩,⟨Z482,(R (R Z1337 u89 89) u122 122),Z2404,Z3615⟩,⟨Z704,(R u27 Z1566 27),(R u101 Z2736 101),Z3837⟩,⟨(R u50 Z868 50),(R u37 Z1883 37),(R u57 Z3112 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4087,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R u44 Z2238 44),Z3463⟩,⟨(R (R Z545 u73 73) u91 91),(R u124 Z1436 124),Z2450,Z3668⟩,⟨(R u71 Z742 71),(R Z1604 u91 91),(R u56 Z2769 56),Z3883⟩,⟨Z895,(R u37 Z1914 37),(R Z3232 u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z995 u28 28),(R u56 Z2023 56),Z3323⟩,⟨⟨(R u71 Z366 71),Z4123,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1201 56),Z2344,Z3522⟩,⟨(R Z597 u108 108),Z1533,(R Z2615 u49 49),Z3756⟩,⟨Z790,(R u50 Z1731 50),(R Z2856 u120 120),Z3918⟩⟩,⟨⟨⟨Z153,Z4027,Z153,Z153⟩,Z1051,Z2124,Z3382⟩,⟨⟨Z446,Z4152,Z446,Z446⟩,(R u57 Z1253 57),Z2370,Z3574⟩,⟨(R Z678 u30 30),Z1553,(R u50 Z2663 50),Z3801⟩,⟨(R u1 Z817 1),Z1831,(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨Z266,Z4067,Z266,Z266⟩,Z1126,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3430⟩,⟨(R (R Z490 u66 66) u73 73),(R u27 Z1359 27),Z2427,Z3619⟩,⟨(R u7 Z713 7),(R u27 Z1572 27),Z2753,Z3866⟩,⟨Z876,(R u101 Z1892 101),Z3158,Z3962⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4101,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),(R u37 Z2291 37),Z3477⟩,⟨(R u44 Z550 44),(R u124 Z1440 124),(R u128 Z2471 128),Z3689⟩,⟨Z758,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2773,Z3896⟩,⟨(R u27 Z919 27),(R u101 Z1936 101),(R Z3236 u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4010,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,(R u56 Z2028 56),Z3328⟩,⟨⟨(R u71 Z370 71),Z4131,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,Z2348,Z3528⟩,⟨Z605,Z1537,Z2626,Z3763⟩,⟨Z797,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u56 Z2869 56),Z3923⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,Z1077,Z2135,Z3388⟩,⟨Z454,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2375,Z3579⟩,⟨Z689,Z1557,Z2683,Z3826⟩,⟨(R u65 Z843 65),Z1848,(R u57 (R u27 Z3012 27) 57),Z3946⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4071,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1135 7),(R (R Z2222 u105 105) u123 123),Z3439⟩,⟨(R u27 Z499 27),(R (R u27 Z1365 27) u28 28),Z2435,Z3644⟩,⟨(R u7 Z720 7),Z1583,(R u50 Z2758 50),Z3875⟩,⟨(R u50 Z880 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z3183 u30 30) u58 58),Z3968⟩⟩,⟨⟨⟨Z334,Z4106,Z334,Z334⟩,(R u56 Z1186 56),(R u101 Z2317 101),Z3501⟩,⟨(R u44 Z559 44),(R Z1470 u30 30),(R u121 (R u113 Z2525 113) 121),Z3707⟩,⟨Z768,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2802 u114 114) u120 120),Z3900⟩,⟨(R u27 Z926 27),(R u101 Z1940 101),(R u128 (R u124 Z3291 124) 128),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3997,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z969 u91 91),(R u37 (R u7 Z1973 7) 37),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u7 Z342 7),Z4114,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2333,Z3510⟩,⟨Z574,(R (R Z1498 u89 89) u125 125),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3739⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),(R u56 Z2811 56),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,(R u57 Z2067 57),Z3339⟩,⟨⟨(R u1 Z398 1),Z4139,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2356,Z3563⟩,⟨Z628,Z1544,(R u56 (R u50 Z2648 50) 56),Z3782⟩,⟨Z803,Z1799,(R (R u56 Z2884 56) u64 64),Z3930⟩⟩,⟨⟨⟨Z187,Z4056,Z187,Z187⟩,(R Z1100 u30 30),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3405⟩,⟨Z462,Z1331,Z2392,Z3610⟩,⟨Z701,Z1563,(R u37 Z2714 37),Z3832⟩,⟨Z864,(R Z1870 u108 108),(R u57 Z3106 57),Z3952⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),(R u44 Z2232 44),Z3452⟩,⟨Z515,(R u124 Z1433 124),Z2444,Z3663⟩,⟨(R u71 Z736 71),(R Z1600 u91 91),(R u56 (R u50 Z2766 50) 56),Z3880⟩,⟨Z885,(R u37 Z1911 37),Z3225,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4002,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z991 u28 28),(R u101 (R u71 Z1999 71) 101),Z3319⟩,⟨⟨(R u71 Z362 71),Z4118,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1198 56),Z2341,Z3517⟩,⟨(R Z594 u108 108),Z1529,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3752⟩,⟨Z780,(R u50 Z1726 50),Z2832,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4024,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1046 u5 5),(R u57 Z2080 57),Z3359⟩,⟨⟨Z441,Z4146,Z441,Z441⟩,(R u57 (R u27 Z1248 27) 57),Z2365,Z3569⟩,⟨Z652,Z1549,(R u56 Z2654 56),Z3787⟩,⟨Z810,Z1818,(R u57 Z2922 57),Z3938⟩⟩,⟨⟨⟨Z258,Z4063,Z258,Z258⟩,Z1123,Z2183,Z3424⟩,⟨Z485,(R (R Z1338 u89 89) u122 122),Z2407,Z3616⟩,⟨Z705,Z1568,(R u113 (R u101 Z2738 101) 113),Z3841⟩,⟨Z869,(R u37 (R Z1888 u5 5) 37),(R u57 Z3116 57),Z3959⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4089,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),(R u44 Z2241 44),Z3469⟩,⟨Z546,Z1437,(R u44 Z2453 44),Z3670⟩,⟨(R u71 Z745 71),Z1606,(R u50 Z2770 50),Z3884⟩,⟨Z901,Z1931,(R Z3233 u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z996 u28 28),(R u56 Z2025 56),Z3324⟩,⟨⟨(R u71 Z367 71),Z4128,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1202 56),Z2345,Z3524⟩,⟨(R Z598 u108 108),Z1534,(R Z2616 u49 49),Z3757⟩,⟨Z791,(R u50 Z1732 50),(R u56 Z2863 56),Z3920⟩⟩,⟨⟨⟨Z155,Z4029,Z155,Z155⟩,Z1054,Z2126,Z3384⟩,⟨⟨Z450,Z4160,Z450,Z450⟩,(R u57 Z1254 57),Z2372,Z3575⟩,⟨Z679,(R u27 Z1554 27),(R u56 Z2666 56),Z3806⟩,⟨(R u1 Z823 1),(R u44 Z1833 44),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3942⟩⟩,⟨⟨⟨Z267,Z4068,Z267,Z267⟩,Z1127,(R (R Z2218 u105 105) u108 108),Z3433⟩,⟨(R (R Z491 u66 66) u73 73),(R (R u27 Z1362 27) u28 28),Z2429,Z3620⟩,⟨(R u7 Z714 7),Z1577,(R u56 (R u50 Z2754 50) 56),Z3868⟩,⟨(R u50 Z877 50),(R u101 Z1895 101),(R (R Z3179 u58 58) u64 64),Z3964⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4103,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1177,Z2299,Z3488⟩,⟨Z551,(R Z1441 u91 91),(R u128 Z2477 128),Z3690⟩,⟨Z759,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2788,Z3897⟩,⟨Z921,(R u101 Z1937 101),(R u128 Z3245 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u56 Z2030 56),Z3331⟩,⟨⟨Z386,Z4132,Z386,Z386⟩,Z1219,Z2349,Z3530⟩,⟨Z609,Z1538,Z2630,Z3775⟩,⟨Z798,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u56 Z2875 56),Z3924⟩⟩,⟨⟨⟨Z163,Z4051,Z163,Z163⟩,Z1082,(R Z2142 u58 58),Z3390⟩,⟨Z456,(R (R Z1312 u28 28) u58 58),Z2379,Z3589⟩,⟨Z691,(R u27 Z1558 27),(R u124 Z2693 124),Z3827⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1865 u108 108),(R u57 (R u27 Z3014 27) 57),Z3948⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,(R u7 Z1137 7),(R u44 Z2224 44),Z3441⟩,⟨(R u27 Z503 27),(R (R u27 Z1366 27) u28 28),(R u44 Z2436 44),Z3645⟩,⟨(R u7 Z722 7),Z1588,(R u50 Z2760 50),Z3876⟩,⟨Z881,Z1905,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3969⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4107,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1187,(R (R Z2325 u105 105) u125 125),Z3503⟩,⟨(R u44 Z561 44),Z1473,(R u121 (R u113 Z2529 113) 121),Z3708⟩,⟨Z770,(R u128 Z1642 128),Z2806,Z3901⟩,⟨(R u27 Z932 27),(R u101 Z1941 101),(R u128 (R u124 Z3296 124) 128),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3998,(R u1 Z17 1),(R u1 Z17 1)⟩,Z970,(R u37 (R u7 Z1974 7) 37),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u7 Z343 7),Z4115,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1195 56),Z2335,Z3512⟩,⟨Z575,(R (R Z1499 u89 89) u125 125),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3742⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),(R u56 Z2813 56),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1025,(R u57 Z2070 57),Z3351⟩,⟨⟨(R u1 Z405 1),Z4140,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1242 57),Z2359,Z3564⟩,⟨Z635,Z1545,(R u50 Z2650 50),Z3783⟩,⟨Z807,(R Z1813 u97 97),(R (R u56 Z2885 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4057,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1102 u30 30),(R (R Z2168 u105 105) u122 122),Z3407⟩,⟨Z478,(R Z1335 u89 89),Z2394,Z3613⟩,⟨Z702,(R u27 Z1564 27),(R u37 Z2716 37),Z3833⟩,⟨Z865,(R u37 Z1874 37),(R u57 Z3110 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4082,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),(R u44 Z2234 44),Z3456⟩,⟨Z526,Z1434,(R u44 Z2446 44),Z3665⟩,⟨(R u71 Z739 71),(R Z1601 u91 91),(R u56 Z2767 56),Z3881⟩,⟨Z891,(R u37 Z1912 37),Z3226,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z992 u28 28),(R u101 (R u71 Z2000 71) 101),Z3321⟩,⟨⟨(R u71 Z363 71),Z4119,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1199,Z2342,Z3519⟩,⟨(R Z595 u108 108),Z1531,(R (R u50 Z2567 50) u58 58),Z3754⟩,⟨Z787,(R u50 Z1728 50),(R Z2853 u120 120),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4025,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1049 u5 5),Z2117,Z3372⟩,⟨⟨Z443,Z4148,Z443,Z443⟩,(R u57 (R u27 Z1250 27) 57),Z2366,Z3570⟩,⟨(R Z675 u30 30),Z1550,(R u56 (R u50 Z2659 50) 56),Z3789⟩,⟨Z811,Z1825,(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,Z1124,Z2185,Z3425⟩,⟨(R (R Z487 u66 66) u73 73),(R (R Z1339 u89 89) u122 122),Z2409,Z3617⟩,⟨(R u7 Z707 7),Z1569,(R u101 Z2742 101),Z3854⟩,⟨(R u50 Z873 50),(R u101 Z1889 101),(R u57 Z3117 57),Z3960⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),(R u37 Z2278 37),Z3471⟩,⟨Z547,(R u124 Z1438 124),(R Z2459 u64 64),Z3674⟩,⟨(R u71 Z746 71),Z1614,(R u50 Z2771 50),Z3886⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1932 101),(R Z3234 u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1004,Z2026,Z3325⟩,⟨⟨(R u71 Z368 71),Z4129,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1203,Z2346,Z3525⟩,⟨Z599,Z1535,(R Z2618 u49 49),Z3759⟩,⟨Z795,Z1734,(R u56 Z2865 56),Z3921⟩⟩,⟨⟨⟨Z156,Z4032,Z156,Z156⟩,Z1056,(R u44 Z2130 44),Z3385⟩,⟨⟨Z452,Z4161,Z452,Z452⟩,Z1288,Z2373,Z3577⟩,⟨Z683,Z1555,(R u124 Z2681 124),Z3823⟩,⟨(R Z833 u49 49),Z1841,(R u57 Z3010 57),Z3944⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4069,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1128,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3434⟩,⟨Z493,(R (R u27 Z1363 27) u28 28),Z2430,Z3632⟩,⟨(R u7 Z716 7),Z1581,(R u56 Z2755 56),Z3873⟩,⟨Z878,(R u101 Z1896 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3965⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4104,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,(R u101 Z2304 101),Z3495⟩,⟨(R u44 Z553 44),Z1447,(R u128 Z2481 128),Z3691⟩,⟨Z761,(R (R Z1630 u30 30) u64 64),Z2799,Z3898⟩,⟨(R u27 Z922 27),(R u101 Z1938 101),(R u128 Z3247 128),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,(R u56 Z2031 56),Z3333⟩,⟨⟨(R u1 Z389 1),Z4133,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1220,Z2351,Z3531⟩,⟨Z612,Z1539,(R u113 Z2632 113),Z3776⟩,⟨Z799,Z1765,(R (R u56 Z2880 56) u64 64),Z3925⟩⟩,⟨⟨⟨Z164,Z4053,Z164,Z164⟩,Z1088,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3395⟩,⟨Z457,(R (R Z1313 u30 30) u58 58),Z2382,Z3591⟩,⟨Z696,(R u27 Z1559 27),(R (R Z2696 u114 114) u120 120),Z3828⟩,⟨(R u65 Z849 65),(R Z1866 u108 108),(R u57 (R u27 Z3015 27) 57),Z3949⟩⟩,⟨⟨⟨Z293,Z4074,Z293,Z293⟩,(R u7 Z1141 7),(R u44 Z2227 44),Z3443⟩,⟨(R u27 Z505 27),(R u27 Z1367 27),Z2437,Z3651⟩,⟨(R u7 Z723 7),Z1589,Z2762,Z3877⟩,⟨(R u50 Z882 50),(R u37 Z1906 37),(R u128 Z3200 128),Z3970⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4109,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u56 Z1189 56),Z2329,Z3505⟩,⟨(R u44 Z564 44),(R Z1494 u89 89),(R u121 (R u113 Z2532 113) 121),Z3710⟩,⟨Z771,(R u128 Z1648 128),(R u56 Z2807 56),Z3902⟩,⟨(R u27 Z935 27),Z1958,(R u128 (R u124 Z3297 124) 128),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u101 (R u71 Z1988 71) 101),Z3317⟩,⟨⟨(R u7 Z344 7),Z4116,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,Z2339,Z3514⟩,⟨Z580,Z1527,(R u50 (R Z2564 u49 49) 50),Z3745⟩,⟨Z777,Z1712,(R u56 Z2815 56),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1028,(R u57 Z2074 57),Z3353⟩,⟨⟨Z410,Z4142,Z410,Z410⟩,(R u57 Z1244 57),Z2361,Z3566⟩,⟨(R (R Z647 u69 69) u73 73),Z1546,(R u50 Z2651 50),Z3784⟩,⟨Z808,(R Z1814 u97 97),(R u57 Z2919 57),Z3936⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4058,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1104,Z2170,Z3408⟩,⟨Z479,(R (R Z1336 u89 89) u122 122),Z2401,Z3614⟩,⟨Z703,(R u27 Z1565 27),(R Z2722 u49 49),Z3835⟩,⟨Z866,(R u37 Z1876 37),(R u57 Z3111 57),Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4085,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),(R u44 Z2236 44),Z3458⟩,⟨(R (R Z540 u73 73) u91 91),(R u124 Z1435 124),(R u44 Z2448 44),Z3666⟩,⟨(R u71 Z740 71),(R Z1602 u91 91),(R u56 Z2768 56),Z3882⟩,⟨Z892,(R u37 Z1913 37),Z3231,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z994 u28 28),Z2011,Z3322⟩,⟨⟨(R u71 Z365 71),Z4122,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1200 56),Z2343,Z3521⟩,⟨(R Z596 u108 108),Z1532,Z2594,Z3755⟩,⟨Z788,(R u50 Z1729 50),(R Z2855 u120 120),Z3916⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,Z1050,Z2122,Z3373⟩,⟨⟨Z444,Z4151,Z444,Z444⟩,(R u57 (R u27 Z1251 27) 57),Z2368,Z3572⟩,⟨(R Z676 u30 30),Z1552,(R u56 (R u50 Z2660 50) 56),Z3792⟩,⟨(R u1 Z814 1),(R u44 Z1829 44),(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨Z264,Z4065,Z264,Z264⟩,Z1125,Z2188,Z3427⟩,⟨(R (R Z488 u66 66) u73 73),(R u27 Z1358 27),Z2420,Z3618⟩,⟨(R u7 Z710 7),(R u27 Z1571 27),(R u113 (R u101 Z2745 101) 113),Z3861⟩,⟨Z875,(R u101 Z1891 101),(R u57 Z3118 57),Z3961⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4099,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),(R u37 Z2285 37),Z3475⟩,⟨Z548,(R u124 Z1439 124),(R u128 Z2469 128),Z3677⟩,⟨(R u71 Z749 71),(R (R Z1627 u28 28) u30 30),(R u50 Z2772 50),Z3895⟩,⟨Z917,(R u101 Z1934 101),(R Z3235 u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4009,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1006,(R u56 Z2027 56),Z3327⟩,⟨⟨(R u71 Z369 71),Z4130,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1209,Z2347,Z3527⟩,⟨Z602,Z1536,Z2619,Z3762⟩,⟨Z796,Z1749,(R u56 Z2866 56),Z3922⟩⟩,⟨⟨⟨Z158,Z4033,Z158,Z158⟩,Z1076,(R u44 Z2132 44),Z3386⟩,⟨⟨Z453,Z4167,Z453,Z453⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2374,Z3578⟩,⟨Z685,Z1556,(R u124 Z2682 124),Z3825⟩,⟨(R u65 Z840 65),Z1847,(R u57 Z3011 57),Z3945⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4070,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1132 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3437⟩,⟨(R u27 Z496 27),(R (R u27 Z1364 27) u28 28),Z2432,Z3635⟩,⟨(R u7 Z719 7),Z1582,(R u56 Z2757 56),Z3874⟩,⟨(R u50 Z879 50),(R u101 Z1901 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3966⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4105,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,(R u101 Z2311 101),Z3496⟩,⟨(R u44 Z555 44),(R Z1469 u30 30),(R Z2483 u108 108),Z3696⟩,⟨Z764,(R (R Z1631 u28 28) u64 64),(R (R Z2800 u114 114) u120 120),Z3899⟩,⟨Z924,(R u101 Z1939 101),(R (R Z3263 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1021,Z2033,Z3335⟩,⟨⟨(R u1 Z392 1),Z4135,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1222,Z2353,Z3534⟩,⟨(R Z621 u5 5),Z1540,(R Z2645 u123 123),Z3778⟩,⟨Z801,Z1773,(R (R u56 Z2881 56) u64 64),Z3926⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R Z1097 u30 30),(R (R Z2165 u105 105) u108 108),Z3397⟩,⟨Z459,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2385,Z3593⟩,⟨Z697,(R u27 Z1560 27),(R u37 Z2703 37),Z3829⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z1868 u108 108),(R u128 (R u124 Z3096 124) 128),Z3950⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4077,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1145 7),(R u44 Z2228 44),Z3446⟩,⟨(R u27 Z509 27),Z1431,(R u44 Z2440 44),Z3654⟩,⟨(R u7 Z725 7),Z1594,(R u56 (R u50 Z2764 50) 56),Z3878⟩,⟨(R u50 Z883 50),(R u37 Z1909 37),(R (R Z3209 u122 122) u125 125),Z3971⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4112,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1191 56),Z2330,Z3508⟩,⟨(R Z567 u28 28),(R (R Z1495 u89 89) u125 125),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3713⟩,⟨Z772,Z1653,(R u56 Z2808 56),Z3903⟩,⟨Z940,(R u37 (R u7 Z1962 7) 37),(R u128 (R u124 Z3302 124) 128),Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294913 ok2294913)
