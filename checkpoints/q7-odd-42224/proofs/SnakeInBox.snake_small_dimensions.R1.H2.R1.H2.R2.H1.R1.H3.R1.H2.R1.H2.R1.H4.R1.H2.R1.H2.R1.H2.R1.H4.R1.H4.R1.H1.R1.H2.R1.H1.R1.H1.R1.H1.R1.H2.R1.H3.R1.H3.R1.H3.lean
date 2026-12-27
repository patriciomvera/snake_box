import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 31339638497305) (lf 16980598971) (lf 141839281831940)) (node (lf 117108525703317) (lf 1794259) (lf 3342667) (lf 117108525703317)) (node (lf 15100813469) (lf 69825498701855) (lf 15100813469) (lf 15100813469)) (node (lf 32438747504683) (lf 132506789388457) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 22541666230281) (lf 12819325111) (lf 1720445434923302974) (lf 22541666230281)) (node (lf 10268893331) (lf 14564253847) (lf 3441009) (lf 10268893331)) (node (lf 55528088969221) (lf 123709890961569) (lf 55528088969221) (lf 55528088969221)) (node (lf 11745452199) (lf 68727060930661) (lf 11745452199) (lf 11745452199))) (node (node (lf 1302673) (lf 5704818693) (lf 3482023) (lf 1302673)) (node (lf 972865490711134356) (lf 1558297154291458074) (lf 3408255) (lf 972865490711134356)) (node (lf 1368103) (lf 1603340847750348836) (lf 1368103) (lf 1368103)) (node (lf 132503030833321) (lf 69826572574823) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 15944596496403) (lf 14832771277) (lf 3211559) (lf 15944596496403)) (node (lf 12819112095) (lf 68725987057693) (lf 1966192) (lf 12819112095)) (node (lf 1035927981531652258) (lf 1071984270166999206) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 483363) (lf 132507192107241) (lf 483363) (lf 483363)))) (node (node (node (lf 10872832132) (lf 1532061) (lf 16846250171) (lf 10872832132)) (node (lf 99516339626117) (lf 1531274456747122756) (lf 3490133) (lf 99516339626117)) (node (lf 8264866511433774596240) (lf 17114603743) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129204361715875) (lf 16040960235) (lf 129204361715875) (lf 129204361715875))) (node (node (lf 92919001325701) (lf 12819292335) (lf 140204511576254) (lf 92919001325701)) (node (lf 100615985488019) (lf 118761350283414) (lf 3449251) (lf 100615985488019)) (node (lf 125905424130211) (lf 1013431976446263456) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040583343) (lf 68726792429613) (lf 16040583343) (lf 16040583343))) (node (node (lf 1187857) (lf 125358554316997) (lf 3211535) (lf 1187857)) (node (lf 32437673631771) (lf 14832853147) (lf 1245208) (lf 32437673631771)) (node (lf 96218610196643) (lf 128108474179749) (lf 96218610196643) (lf 96218610196643)) (node (lf 11879653521) (lf 140203907735787) (lf 11879653521) (lf 11879653521))) (node (node (lf 46731190542357) (lf 15906480269) (lf 3457321) (lf 46731190542357)) (node (lf 8191210140627843104918) (lf 123709890977949) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 89464347790445215167578120) (lf 62129454243941) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12148056213) (lf 132507057856689) (lf 12148056213) (lf 12148056213)))) (node (node (node (lf 13221568645) (lf 2072757) (lf 208915800236124) (lf 13221568645)) (node (lf 6641530511650192507012) (lf 12544200349672429617172) (lf 3514795) (lf 6641530511650192507012)) (node (lf 1017906985415508131) (lf 1144037465621479582) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1417261) (lf 16846282987) (lf 1417261) (lf 1417261))) (node (node (lf 92369178402948) (lf 140200551833775) (lf 70927023743073) (lf 92369178402948)) (node (lf 84626873552489231146975240) (lf 6510288981) (lf 3391869) (lf 84626873552489231146975240)) (node (lf 95119098552453) (lf 15369789603) (lf 95119098552453) (lf 95119098552453)) (node (lf 26941055115281) (lf 130307900350637) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 14026940553) (lf 1884359) (lf 3211543) (lf 14026940553)) (node (lf 981886983952629915) (lf 14698569883) (lf 1474612) (lf 981886983952629915)) (node (lf 127005338443943) (lf 1044961022799544484) (lf 127005338443943) (lf 127005338443943)) (node (lf 8855234388183685070992) (lf 140203907735727) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 46732801187861) (lf 132506252353741) (lf 3424565) (lf 46732801187861)) (node (lf 53328528777241) (lf 123709890928797) (lf 53328528777241) (lf 53328528777241)) (node (lf 128104447402149) (lf 62129454243881) (lf 128104447402149) (lf 128104447402149)) (node (lf 12752183462) (lf 8892402629997261095088) (lf 12752183462) (lf 12752183462)))) (node (node (node (lf 13221798021) (lf 1135009372759752860) (lf 2089087) (lf 13221798021)) (node (lf 1237015) (lf 990910679573217476) (lf 3539301) (lf 1237015)) (node (lf 29140078370853) (lf 123710025212121) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906218149) (lf 62129722712165) (lf 15906218149) (lf 15906218149))) (node (node (lf 95117487743109) (lf 1564833) (lf 3227907) (lf 95117487743109)) (node (lf 88520954929301) (lf 15101272277) (lf 3506557) (lf 88520954929301)) (node (lf 125905692565637) (lf 1876069) (lf 125905692565637) (lf 125905692565637)) (node (lf 132503030849705) (lf 132507057627309) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 1204243) (lf 1925325) (lf 3490073) (lf 1204243)) (node (lf 14832345243) (lf 68725718605909) (lf 1736788) (lf 14832345243)) (node (lf 127005875298467) (lf 1612345848116068390) (lf 127005875298467) (lf 127005875298467)) (node (lf 434195) (lf 1144045712696983726) (lf 434195) (lf 434195))) (node (node (lf 99516339626131) (lf 131955422757008) (lf 3350935) (lf 99516339626131)) (node (lf 10805829785) (lf 9298154428528259072156) (lf 10805829785) (lf 10805829785)) (node (lf 1044931881915957412) (lf 7584161833) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 104465886920854) (lf 2056403) (lf 104465886920854) (lf 104465886920854))))) (node (node (node (node (lf 1204357) (lf 1126004372998013082) (lf 17114816747) (lf 1204357)) (node (lf 99516071190661) (lf 1728659) (lf 3391829) (lf 99516071190661)) (node (lf 10805780625) (lf 15101321435) (lf 10805780625) (lf 10805780625)) (node (lf 58827831877675) (lf 131957033582820) (lf 58827831877675) (lf 58827831877675))) (node (node (lf 2751668233) (lf 12819325103) (lf 140204578824415) (lf 2751668233)) (node (lf 100615985504407) (lf 14966907031) (lf 3457393) (lf 100615985504407)) (node (lf 55528894341157) (lf 123709890896033) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040452267) (lf 62129722662957) (lf 16040452267) (lf 16040452267))) (node (node (lf 1433745) (lf 55530505150469) (lf 3514795) (lf 1433745)) (node (lf 972861642219094152) (lf 14967087323) (lf 3211649) (lf 972861642219094152)) (node (lf 56628003282983) (lf 13134568226422339960868) (lf 56628003282983) (lf 56628003282983)) (node (lf 11879686289) (lf 69826438324327) (lf 11879686289) (lf 11879686289))) (node (node (lf 46731190509587) (lf 14832738501) (lf 3227943) (lf 46731190509587)) (node (lf 14966579355) (lf 68725718556701) (lf 2064508) (lf 14966579355)) (node (lf 1384489) (lf 1044962122311188646) (lf 1384489) (lf 1384489)) (node (lf 483347) (lf 132507192107217) (lf 483347) (lf 483347)))) (node (node (node (lf 1089541) (lf 2072763) (lf 16846119099) (lf 1089541)) (node (lf 117108525670533) (lf 1531274456747122708) (lf 3359067) (lf 117108525670533)) (node (lf 11208532131) (lf 15101321375) (lf 11208532131) (lf 11208532131)) (node (lf 1053937981860438178) (lf 15906726115) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 92919001391241) (lf 12819292319) (lf 140203706269886) (lf 92919001391241)) (node (lf 12282159251) (lf 122060287819926) (lf 3187075) (lf 12282159251)) (node (lf 125905692565667) (lf 1013430876934635680) (lf 125905692565667) (lf 125905692565667)) (node (lf 8781505959783715651750) (lf 68726792233005) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 10805715085) (lf 116561924366468) (lf 3244303) (lf 10805715085)) (node (lf 32437539397651) (lf 14967070931) (lf 1277980) (lf 32437539397651)) (node (lf 100616656707747) (lf 130307497435301) (lf 100616656707747) (lf 100616656707747)) (node (lf 16174686377) (lf 132507192090799) (lf 16174686377) (lf 16174686377))) (node (node (lf 46730922074117) (lf 8707854109071898083468) (lf 3522857) (lf 46730922074117)) (node (lf 1318945) (lf 139103053766869) (lf 1318945) (lf 1318945)) (node (lf 89464347826474012186542088) (lf 7047274597) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12148048020) (lf 132507057660081) (lf 12148048020) (lf 12148048020)))) (node (node (node (lf 10000375941) (lf 1417373) (lf 208915598770268) (lf 10000375941)) (node (lf 7822122132367603810436) (lf 121510599237843) (lf 3391845) (lf 7822122132367603810436)) (node (lf 1351717) (lf 1843297) (lf 1351717) (lf 1351717)) (node (lf 11068532859376786292772) (lf 16040943787) (lf 11068532859376786292772) (lf 11068532859376786292772))) (node (node (lf 1155085) (lf 140200551833759) (lf 70926889525345) (lf 1155085)) (node (lf 84628054144109948558278664) (lf 53332287332377) (lf 3416479) (lf 84628054144109948558278664)) (node (lf 99517145063557) (lf 15772475619) (lf 99517145063557) (lf 99517145063557)) (node (lf 62125695672361) (lf 139104396091621) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 14027071633) (lf 5436399625) (lf 3326231) (lf 14027071633)) (node (lf 1286173) (lf 16846119067) (lf 102266795671606) (lf 1286173)) (node (lf 127005875314855) (lf 1062975421309026468) (lf 127005875314855) (lf 127005875314855)) (node (lf 450613) (lf 140203773485287) (lf 450613) (lf 450613))) (node (node (lf 86321931657363) (lf 132505178579089) (lf 3473717) (lf 86321931657363)) (node (lf 53328528744465) (lf 139103053717709) (lf 53328528744465) (lf 53328528744465)) (node (lf 97318121824393) (lf 7047274537) (lf 97318121824393) (lf 97318121824393)) (node (lf 12752183446) (lf 1085498367919390896) (lf 12752183446) (lf 12752183446)))) (node (node (node (lf 7231862348606289805445) (lf 1564735) (lf 70927023726687) (lf 7231862348606289805445)) (node (lf 1252030385236402194) (lf 990910679573217428) (lf 3359079) (lf 1252030385236402194)) (node (lf 55528357437477) (lf 123710025212113) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906218125) (lf 68727060930667) (lf 15906218125) (lf 15906218125))) (node (node (lf 112711552868493) (lf 12752126112) (lf 3252619) (lf 112711552868493)) (node (lf 88520954929289) (lf 14564368537) (lf 3539325) (lf 88520954929289)) (node (lf 125906229436549) (lf 1603340847951945796) (lf 125906229436549) (lf 125906229436549)) (node (lf 16174686383) (lf 139104127590605) (lf 16174686383) (lf 16174686383))) (node (node (lf 10134659219) (lf 1925339) (lf 3522841) (lf 10134659219)) (node (lf 14832345237) (lf 68725718605853) (lf 1835104) (lf 14832345237)) (node (lf 127005875364007) (lf 131407277777063) (lf 127005875364007) (lf 127005875364007)) (node (lf 483383) (lf 1974385) (lf 483383) (lf 483383))) (node (node (lf 117108525670547) (lf 1745107) (lf 3547567) (lf 117108525670547)) (node (lf 15100813471) (lf 9298167940976408625308) (lf 15100813471) (lf 15100813471)) (node (lf 1044928033423917192) (lf 132506789404901) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 31339772813353) (lf 1859795) (lf 31339772813353) (lf 31339772813353))))) (node (node (node (node (lf 1335429) (lf 1532085) (lf 17114816731) (lf 1335429)) (node (lf 117108257235077) (lf 14698569875) (lf 3424597) (lf 117108257235077)) (node (lf 15100813465) (lf 140202833862875) (lf 15100813465) (lf 15100813465)) (node (lf 129204361732267) (lf 128108541542568) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 84122371432581) (lf 12819325087) (lf 140204511707358) (lf 84122371432581)) (node (lf 10671562903) (lf 122060287918278) (lf 3482023) (lf 10671562903)) (node (lf 95119098552483) (lf 1013431976714764448) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226791) (lf 68727060930637) (lf 12819226791) (lf 12819226791))) (node (node (lf 1433759) (lf 125908377247941) (lf 3547567) (lf 1433759)) (node (lf 972865490711134344) (lf 14832853203) (lf 3244417) (lf 972865490711134344)) (node (lf 56628540153895) (lf 130307766132963) (lf 56628540153895) (lf 56628540153895)) (node (lf 16174686381) (lf 69826438291503) (lf 16174686381) (lf 16174686381))) (node (node (lf 15944596496389) (lf 15906480325) (lf 3408169) (lf 15944596496389)) (node (lf 12819095703) (lf 68725718491165) (lf 2080894) (lf 12819095703)) (node (lf 89462576903014139050622984) (lf 1071983720075411622) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1482805) (lf 132507192107185) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 1482925) (lf 2072701) (lf 10000343173)) (node (lf 117110136348821) (lf 1531272257522401300) (lf 3408225) (lf 117110136348821)) (node (lf 11476983971) (lf 17114587355) (lf 11476983971) (lf 11476983971)) (node (lf 1053944579064430763) (lf 16846266603) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 83572548509828) (lf 17114325175) (lf 70927023841393) (lf 83572548509828)) (node (lf 12282224791) (lf 122059885166742) (lf 3219847) (lf 12282224791)) (node (lf 125906229436579) (lf 15504023779) (lf 125906229436579) (lf 125906229436579)) (node (lf 26941189365801) (lf 132507057873125) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 10805715081) (lf 125358017388676) (lf 3260687) (lf 10805715081)) (node (lf 50031738724379) (lf 16846151899) (lf 1376296) (lf 50031738724379)) (node (lf 127004935774371) (lf 1062977070778040516) (lf 127004935774371) (lf 127004935774371)) (node (lf 132503030800529) (lf 140203907735783) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 46732801155093) (lf 1712209) (lf 3522861) (lf 46732801155093)) (node (lf 53328528793625) (lf 121510733455517) (lf 53328528793625) (lf 53328528793625)) (node (lf 89464347826477860678565896) (lf 57731273498665) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1499191) (lf 1085498367919587536) (lf 1499191) (lf 1499191)))) (node (node (node (lf 11074183301) (lf 2072749) (lf 1711438235534458972) (lf 11074183301)) (node (lf 7822230220957885309074) (lf 121510330785941) (lf 3424613) (lf 7822230220957885309074)) (node (lf 29139809902627) (lf 106390194929471084095537184) (lf 29139809902627) (lf 29139809902627)) (node (lf 11068532857727317475340) (lf 16846250155) (lf 11068532857727317475340) (lf 11068532857727317475340))) (node (node (lf 24740957921293) (lf 9371806279240076607646) (lf 1729453183866896480) (lf 24740957921293)) (node (lf 84628054252196339615170568) (lf 5973385241) (lf 3441021) (lf 84628054252196339615170568)) (node (lf 125906229469349) (lf 15504007331) (lf 125906229469349) (lf 125906229469349)) (node (lf 11879702701) (lf 132507057823949) (lf 11879702701) (lf 11879702701))) (node (node (lf 14027202705) (lf 181426532859980) (lf 3375385) (lf 14027202705)) (node (lf 10478164982626875818004) (lf 1810525) (lf 1490998) (lf 10478164982626875818004)) (node (lf 100617059360931) (lf 1892455) (lf 100617059360931) (lf 100617059360931)) (node (lf 483381) (lf 1080995317913796782) (lf 483381) (lf 483381))) (node (node (lf 99516071190675) (lf 132506252353681) (lf 3506485) (lf 99516071190675)) (node (lf 10625756950164884652048) (lf 121510330736797) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128104447402121) (lf 62129454227497) (lf 128104447402121) (lf 128104447402121)) (node (lf 12282282134) (lf 1085498367650955440) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 1122313) (lf 69823216705591) (lf 1720445434923434078) (lf 1122313)) (node (lf 87421443301523) (lf 972894631594852500) (lf 3285391) (lf 87421443301523)) (node (lf 29139809902597) (lf 123710025212065) (lf 29139809902597) (lf 29139809902597)) (node (lf 8707655931444491223180) (lf 59930565189677) (lf 8707655931444491223180) (lf 8707655931444491223180))) (node (node (lf 918828892453707908) (lf 1613893) (lf 3350935) (lf 918828892453707908)) (node (lf 119307280490633) (lf 15101272217) (lf 3359103) (lf 119307280490633)) (node (lf 6641602578041397330052) (lf 1603340847951945764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11879686313) (lf 9298240007368015970476) (lf 11879686313) (lf 11879686313))) (node (node (lf 945840594210685075) (lf 15705260236) (lf 3522845) (lf 945840594210685075)) (node (lf 2214846487) (lf 68725987057749) (lf 1867876) (lf 2214846487)) (node (lf 819750800968704162) (lf 131407143526567) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 450595) (lf 111225898279995991999184944) (lf 450595) (lf 450595))) (node (node (lf 117110136283283) (lf 14698586323) (lf 3195211) (lf 117110136283283)) (node (lf 88521223381137) (lf 1826911) (lf 88521223381137) (lf 88521223381137)) (node (lf 1044931881915957384) (lf 128108608659625) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 31339772813337) (lf 16779067602) (lf 31339772813337) (lf 31339772813337))))) (node (node (node (node (lf 1335443) (lf 1532077) (lf 17114816699) (lf 1335443)) (node (lf 117110136316053) (lf 1744981) (lf 3473749) (lf 117110136316053)) (node (lf 15100813457) (lf 123710025195679) (lf 15100813457) (lf 15100813457)) (node (lf 129204227498147) (lf 131957033582760) (lf 129204227498147) (lf 129204227498147))) (node (node (lf 92918464454789) (lf 17114325179) (lf 140204511707326) (lf 92918464454789)) (node (lf 12282175639) (lf 122060287918230) (lf 3252619) (lf 12282175639)) (node (lf 99517145063587) (lf 1013431976714698912) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040452263) (lf 68727060930605) (lf 16040452263) (lf 16040452263))) (node (node (lf 11678236816) (lf 125908377182341) (lf 3162383) (lf 11678236816)) (node (lf 972865490711117960) (lf 16846135515) (lf 3277185) (lf 972865490711117960)) (node (lf 10847144912193109418018) (lf 130307766132901) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 132503030833297) (lf 132507192090855) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 29139004497941) (lf 15906611405) (lf 3424553) (lf 29139004497941)) (node (lf 14966841503) (lf 123709890978005) (lf 14966841503) (lf 14966841503)) (node (lf 89464347826477860678582308) (lf 1908841) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1387139475112755220) (lf 132507057856721) (lf 1387139475112755220) (lf 1387139475112755220)))) (node (node (node (lf 11074084997) (lf 1482909) (lf 208915800236140) (lf 11074084997)) (node (lf 117110136283269) (lf 1531274456545656852) (lf 3490145) (lf 117110136283269)) (node (lf 15235080355) (lf 17114587295) (lf 15235080355) (lf 15235080355)) (node (lf 1053944579064422562) (lf 15906726059) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 92368641532036) (lf 140200551866551) (lf 70927023841377) (lf 92368641532036)) (node (lf 819742003801809042) (lf 1777753) (lf 3375485) (lf 819742003801809042)) (node (lf 99517413531813) (lf 15772459235) (lf 99517413531813) (lf 99517413531813)) (node (lf 62125695688745) (lf 132507057873069) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 11879456905) (lf 125358554259588) (lf 3326223) (lf 11879456905)) (node (lf 981871590655615122) (lf 14967070875) (lf 1409068) (lf 981871590655615122)) (node (lf 100617059377319) (lf 1062977070778040484) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174686353) (lf 132507192058031) (lf 16174686353) (lf 16174686353))) (node (node (lf 29139004465157) (lf 7584096337) (lf 3391797) (lf 29139004465157)) (node (lf 18143888220177) (lf 123709890928845) (lf 18143888220177) (lf 18143888220177)) (node (lf 92919941079177) (lf 7584161895) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015642742935) (lf 1085498367919587504) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 13221666949) (lf 2072733) (lf 139105000063196) (lf 13221666949)) (node (lf 7822230220957885309060) (lf 119311307415701) (lf 3457381) (lf 7822230220957885309060)) (node (lf 55528088969251) (lf 106390194929469984315408416) (lf 55528088969251) (lf 55528088969251)) (node (lf 11068532859376786243596) (lf 1941613) (lf 11068532859376786243596) (lf 11068532859376786243596))) (node (node (lf 24740957888517) (lf 1564849) (lf 3195139) (lf 24740957888517)) (node (lf 84628054252200188107194376) (lf 6510288921) (lf 3473789) (lf 84628054252200188107194376)) (node (lf 125905424130181) (lf 15772442787) (lf 125905424130181) (lf 125905424130181)) (node (lf 11879702697) (lf 132507057823917) (lf 11879702697) (lf 11879702697))) (node (node (lf 7674638256168252833928) (lf 1794253) (lf 3408153) (lf 7674638256168252833928)) (node (lf 10478164982626875768844) (lf 68725987057755) (lf 1523770) (lf 10478164982626875768844)) (node (lf 127005338427555) (lf 1612349146718330918) (lf 127005338427555) (lf 127005338427555)) (node (lf 434211) (lf 1144046262788374702) (lf 434211) (lf 434211))) (node (node (lf 117108257235091) (lf 123159329734800) (lf 3522869) (lf 117108257235091)) (node (lf 10805829789) (lf 9298167940976811344028) (lf 10805829789) (lf 10805829789)) (node (lf 792726454291169416) (lf 7047258153) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 104465886920854) (lf 1085497268139327664) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 22541666164741) (lf 69823216705567) (lf 1720445434923434046) (lf 22541666164741)) (node (lf 100615582834835) (lf 990909030104334484) (lf 3408241) (lf 100615582834835)) (node (lf 55528894308389) (lf 123709890961617) (lf 55528894308389) (lf 55528894308389)) (node (lf 11879702695) (lf 68726792478765) (lf 11879702695) (lf 11879702695))) (node (node (lf 148437157003280) (lf 6778691653) (lf 3449251) (lf 148437157003280)) (node (lf 720660063086346376) (lf 123709622493337) (lf 3383707) (lf 720660063086346376)) (node (lf 8412526040113556504708) (lf 1603338648727093284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97318390276241) (lf 9298226494919463764140) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1220629) (lf 14027432133) (lf 3178785) (lf 1220629)) (node (lf 10805829783) (lf 53332555767837) (lf 1884262) (lf 10805829783)) (node (lf 1035923583082487970) (lf 1071984270166999238) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 450579) (lf 111225898279994892218925104) (lf 450579) (lf 450579))) (node (node (lf 86321931657349) (lf 14295916691) (lf 3244363) (lf 86321931657349)) (node (lf 10805813393) (lf 69825498701915) (lf 10805813393) (lf 10805813393)) (node (lf 1044931881915941000) (lf 132506789404841) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 31339772715033) (lf 17114833147) (lf 31339772715033) (lf 31339772715033))))))
set_option maxRecDepth 524288 in
private def p2446505 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xecc07f45bd892e104a2ddc0c10186013401745b984f6136219ec36b0679077e15782b7056213240ef84d880f701ec26545b788760d5a2dac1d509a116ce26585b1841216b22d7c4cf040e16b60ea84d68b57137c0a985a983aa135c2d3c22103e1158e09885628b4b05f40bc81250011168e10084d08b43154c28d80468b3f0724013817e831f0674103818e83fb13440fe84d48b3b0cd40a6836086b30dac1ac459b850602ac156459983ea03940f8433b847e0cea258c2b704de10cc258433b882612d424a833a8b270b742c985408b2f09fc0f58595824e04cc0044593892e1052131c29d0536098c12644b181e20b8418b84b1082905f60bc800f02f9164609b817e8b1f09941fb458d80d20b8c244828a8acb01a4171849c86d30e842b283688b170a6c2c4c07d0011161e11681f10476053c07b436987420da419e4585872e0fda054c5530152011a22cc459016502a605481f28b0705640fa4581805e03122bfc0c1001a03120bdc179009e05ea2bec2e1062904a609b812900110a0620282808af707240db8553008e028c0fb4579814e0aec27d45778a8614322bac2db082103fe1bd851281ef03fc07b4573839605e2199c3c706660d8207bc0f7008d15c60e283b7069a0d3c1fb813904be092a2a4c4ef08c9070e0d981c28a8f0e8408f85470a9115be06f81f28387070c20a456d874e10522b5c06d09390cfe100811f0a5211cc276833e8ad310b4207439b8736103a18ac31508210fee1fd82a88ab7021c0f54097812e0d32298c27b0531148e042829d095b0044061446f80da11ba253c0670a61073608f84ac812f00641254095812a000c04b41a1836602220c5c27b07f904ae0958139001104360d0810d031506e60e681b8893f037c05743a385320a6c00b824c873b154c0f881f302b6148a139c39d094d077e05384fa82cf046c0d983a302cd07760ee81df086d071e0e382730ab50f76207849f07b9159e2a783a90acb13b425b840e8a9f0ea4253453b834e057228fc3a70366142a28cc2b504de03c428c450f896a121414840dd81ba02d2223c3c90806109220bc33502b20d82180c22d03e50a0614083fc843f0cc41a940ef845a07c205bc3b3082d008601080ef016d045e08b833c8003000404d40f5888e03d206bc301043d00ce06b8291006608f400d433f823e0cfa1ccc3990679087e10f8420897f11cc220808888df14a42378532895b0db419e44a782360cf2250c1a502bd119e1e0841e867f0ddc11f833e842f085c2654197842a133a044c0230111007e00f816a806b06c401a819681130de40b64079811201e4004424184820a421efc3df08ce1282252c351069e099412541d180820742251c11b02d9122e19783fc88fb08bc287447980ee14ea0ebc1d703b210e2229c47908a5118e253846288f712b423e4437895a10da235c47b08d511b623d846c8897129425142c1897e122c160403f889600fa0d1c1a30a9d1146116823a889b113401f40018002147c2284437886e00022b1c02702ed15860a2816a8abf0cc4088455d815607ca0c3c1870221146e05681f28957155c2a8449d8a36104222fc26104ce0fca223c03f088e12ac22f444d893a11322adc3b907e50be606982f8813b0274060455981420a9a28ac1f303e2028c28a4557829e07c22aac2c505860a922a9c22b0452011a259c1c9096515462158429072207c40a983d4846308c411980468a0700ac02b44898912140c20a42fb84de0f7a17bc2fb04ae0bda2a7c3930315153621784208a9709ec14f448185c2104212ac48104a9152608f837502d9059e1b681670a8f124c19e40e183ea07cc0d280e08a8b104c2a1c4970679150611f833a8a7f104c28dc51b0515142e20781c3893e0f7a0dac1c3036a011a24bc50b092d14c615b853088b3140c22c445b8742103a222c44508b514f61ff84e48893112401f446988de02da220c44108d114ee050805c8953054c0f844678952119a29cc37b069d14de05581f488ff11fc12a449389261192154c0a7055114d605381f28a6303c42984533856a14c601180b68a5f072c1fb40bb817605da296c14b03e112460d0810d031d11c62488458887f11c421f84b5082514ae05381f482cf0db40a281668a5301b40f345278206072411d4525848a0a62291c0a3008d06e60dc80468a43073c0dd80468a3f12b421b451d89a2047c26e451b896a12162548484888711d42218489051d11f623e8254844b04940bb42238446089228cc43305ba0c5a28bc22103e514560a780468a270cb41a6451184ca098c20b450f880e080a286c3a9081d142e25284b68a13052c0fa4507845a109a112c225008d14160a7822903ed140e24884b881c30384023445d888a1172259c1b7008d124e25984928a0301f413f805c892b12a424a44ff81c6033a10ec21d084113f601f8255089212b423e448f8922123a18ac315096312c4259848c89f709ec154449f89de127a25ec4bf097913e6196837d06c111de222847689ef09ec152446f88de12cc22b444f845a10a221ec03f087a113a27ac2e1062913ce27484b489e3110c24444ef896612c224dc28507f910ee25f849a8193035c06a803701960324000803f086e12b42244439800210ec21c44ed894a125a241c4b3090513ae00082550872129c23f44e9887e11c2273c4b308dd) (ReplayFast.packedGroup 6 0x7a126c00300fa093414f45578aa6155c2d04639869a097c1f64611860a184231bc0fb06160ca231ac42d06ea159a066c4b30475032e06580cd09d518ce07d8107008d02de20080b689ff010c13b426b8a42093e05181f2831f03c427f403b807609ac1278019000a063a30cc0410c3118c6043862f84c607aa2dec2cf0621035608380fb0b790186065806101a90b3603382cc8c1b0f1c30645c18b821362316c1f503e608a4315c10b02bd18a6138832a8c4f000c003813c8c4b054c29b44bf89ae075425f45c383e6027c2e14401897e10042d6462383a6135225fc21109a1074602281d08123034c04842d38b5a1342166c201097d0b2e16582cc85a30b4416983fc8c4303ec0234075826a01d2305c10501810e8e13d83a28b7b011c29083cf07e9158608c860a89ff08042de44db86e61582253c25709fd116e10084a6834708bc0d141c982060722189c42d08b50426189810884ef0c4c13b431186260c4217bc31305ed0ca619484da864f0c9c26d4325864a136a195c32b09b5041e08384da81f703ec26d43038606136a174c2e909b50b9e17384da86430c8426d4105820a136a15cc2b909b50af615e84da86470c8c26d431f863e136a13ac27509b50c7618e84da86370c6c26d430b8616136a183c30709b50c1618284da86130c2426d427184e2136a177c2ef09b50bc617884da86330c6426d42bf857e136a080c10109b5187e0ea83fd0816135a05dc5e3029e02ec28245738a6e08a40af414d824e05341bf85728c3b067c0ae461b8662002230cc0a30a21185e042829c8c2b0b8c2ac4613852e07aa1eec1b307b918461e684248c1f0cd41fe45038aa608ea25fc119036612fc2e344df810e18020e4c1c90a050d5617180710a7d06a61aa81a887670d541d944d386aa134a0cec19d09bd16762ce84de86bf0d7c26f402f805e137a2c1c58309bd128625084de89f313e426f44a98952137a2e1c5c309bd17662ec84de8a27144c26f43338666137a29cc53909bd0e761ce84de882f105c26f415782ae137a0adc15b09bd05460a884de829b053426f415982b2137a1e7c3cf09bd0d6e1ad84de87a70f4c26f43c7878e137a19ac33509bd054e0a984de86ff0dfc26f437d86fa137a1c2c3550709057e1aa815e87ab0d541ea416186aa05821b2c36509bd0d861b084de879b0f3426f435d86ba137a196c32d09bd0f661aa83d887070d541c1425186aa09421bdc37b09bd0e1e1aa83868c1b0eb41f642d985b20a2a2b0c0230ac1182e1d48544835306a41ec460985c603fa227c3ff089d181616e841083870e9c0e1459180521642300c27b05760a6a2dec2b700461812064c11b01910ece003809f076607ca2dbc3a709610b5e20882d7081d160609b859e8adb0b84219856c8483090407045118afe160224fc51104830ea42de40b980fa16da02dc0b900b6127a035c06b0481172e078857c8b1710242c5428987520a220c9c2b30b95032607882e10752104c25d845d08da00d40648181830206b40c9454f84ae096c1df451186ee153a23ec135070205fa0d1c407034611f2098c3b507ed00e6098803889ff175c300433d8752048c19e44d384a20ab21ddc1d303aa134a1d7c3af099d067628883bb0a2500e601c819c87270b3c27f41a38346109a086c3930219025e04b834e8c0f120403385fa8c0b019c234c46903cd1626047858885af0b5c12ac3ab073e0952301c409091515de09185768c030ed41a6458b8816175a179c2f30b1515262a4840e8aef0ea42bb45ef80ee17ba042c0190011009604280248bff020c09d81ea8bd317a4252457d885e15f2291c27b0a45120621784808bfb02b402345fb89e6079a296c52d0bb917e6068805c8bef0dcc26643dd874e0f041ee45958b2a13322fac079099517ae14180ab054d0a2611f828886c70fe4205840906c501d603a81ea8b6f07ac09a85ea8a770f042db43638bae0a7a1afc36306be042c29d45f3827604b4004426384c6006414e45f18246079a2f7c0850011128605380c30b0617b2037c1d900dd120e17081d681c30db42a740c3814e030c060804d01c10ece25081f481ff120c145406f822a01ba017c0ff0766092c00c8538801f003c01745ed80ea020c00445eb83d604cc1314523814e0aec29180088bd3005c1a845e78a4e011a2f2c02904c5170e2e180088273091c09c83528bc7040c07c80468bc30a7400882628a2b029c28b4225899e0ee41d7825c81fb0ed41d6825c814b030406380a50056011a03fc0fd017e01fc0398008837f158c0df82250011015602a83ee846308c428a45df8916175a012c025018d020604084ca8bbb157400445db8806122a2ecc32d07f9175e122825c8bab0cc41fe45d38996174610984ce82bb042c0ae45cf813213ea2e6c39502210bce14c801705350b3616683fc85d70bac179825c8b970b742b543a5874a0b9420a406f80de079a244c20509ad0a2624482888b93082c26b45c78232079a2e2c381026a15ca2e1c15903e1170603684c88b7f137427083a109c5075e277841080df01bc0eb429185ba0a422acc3a9067504761418558822b047408a843889470ddc251454786ea151a2c9c36b0b250f7621683dc88df08042374369885a0da22b7c2330add158e0df85628a830dac2a04539865a14e223cc28308f1168e2d184cc81ff)) (q (ReplayFast.packedGroup 6 0x18e20ebc3b7099d071e15e827b0c6107161d4841281ab03541fb8327060e14820dfc2090995068e0b98187840a076c26b417383a613420b8c0fd0a260ccc2eb416f86f213820a5c37709b904960e284ce81ff081c26740f7885e0ac416e828881bf019c2f840c5857213da05bc17309a9015602a8276812b07942d184c880fb07f42644079856e1322037c3df011101b60a8817680b3006c26a404b84f60ae414d4049865a0d441a9837b077900fe06f8046807309ec2ae861680670e942ba806f073611fa013c2b90a61007615f860a8037133403e8125003a053c00d803909ca009c3198033022604bc0b78171026a04cc26e81b906d208ec2708553041e09d41344033899a00740a780270072006c0a5812500fa0314264821109c618cc2ab80ff09b2083c2658033056a1592019c20f0996083426784e50422138c216823b09c201e426e836b0c29009e00d81b90072139402584d7003613342ab804900fa00740a580c5099210bc0138113025e04d42ca84cf09ba01642ae850d0752086c25784b5097a078424a80d70a9a107c1a082ff078a0f0c01f84fd048610e2013c42f0aae03fc26c82dd082212bc25e8027001214b410d854d05fa09442cd4027885e0b7420882b3004e00cc026c05f0939012e102801a8073006c266801d0296053c09280c5099208b4025855d0a5a1654013859f06ce08b410884e301fe1364028820d0b0e133c26580390c2a11f426e404b899a08b4092801d029e0c0402380df047500e627180ff09b21384219860505ba12e424780330a3217d2019c4b5090a12ec22e82b3041e132c03480f10065006e266801d024a01f406284c9003613640258039029e09ec02680470bfa0c3c269404d845a138402682150426138c26584ab04760bf418480eb08660b8415b8314809b01040a5814f045a157426884ab04760c3407b80cf012900e6268822d029e114407b856f008e052c296855d009a0c341c9806d0a0e0f2412e8039012b068c2d64039840e00e2036c3ff0806101c211825d038e0862026c14f08a215bc02380f7045a113c2148447080a101c12e8219007312441dc803880971334062807d024a007400d84c900960134036855707021604296406d89ca132400d804d04a20e0426c814b045607bc2a980790b020adc004827f00da138c15682fd0b7a172c03d805c80db100405b848b05d5013626884dd009a06dc271404d89ca13640a7814104a201b4217804d030e174a036c633047607bc01d404d856e0944217806705c203c42be84810b720bf425784bb09720ab421d8445091e02641ac80b304a60c5a025c07d003a050402581a909c5012e27084e505a6081c267842d074e103c257836f0a7500ee15c84fa8037134426481a909c6006c270803b0c7e0ad42b285b28077006c0d484e30992053c11684e10aa208ec17e80eb01ee18cc26582b305ba10cc0eb848d09e9006e0d484e309921344143814b029e01b411684510ade03dc31980470996025415980530076157400d852c807705c42c28354803711442b78047009a012c029863301ee0bdc0bf801b0702092412b825904ca033c01d81a3043101b627281a909c61324268806d029e06fc159842f05ba12720dfc63302f608ea0dbc20b0b5906a62da85c880a30144310823a830f0dac2bb4051820e08ea00ec01d00a105ee11085ac81df10a42724079870209d41fa83f7071206a2028c5a909a100760db84cd024a03140bb801d03d603fc03c800d0a6e024a00ec4cd024a01f40628005000e05dc00e821102f203bc26485a703e207d4016822901320144106820f099605ec2af818d03d6054c13d809282f7133c27184e506ce13741c1861509b216e40f5805f02a606a41f983bf04ce099414c82af02520ae20a9c3370b9a0ff2094c0f108b21202092c4cd096608ac28d40ff8b1207aa03ec4cd018a05cc09284f902a604a426e818702f603fc25481eb0452023c03e800904f60cd4088860f072a06320bdc4cd02a606dc07f412982a612a41be86250aa604a40bd4187818a132426c82b5099a05cc27c84d703aa1344254822d09ca061c03481bd841e132a0c3c18709a106e610884e2830f08fc1468485042212d418984e2824b04942a984a8824b0f6c0dc837d02a61324021856303ea07c41168537001206fc0928335030e013402883d706ca0a8c15083db0426132c10a84e30b7e12c419441b9837a054c29b85a482e71334270837f02a605cc2cc81b902f206de29b859482e7133407fc5ab09a1031603f84cc817f09d402b40bb84ea0caa03fc0a70a2a141403f850909ae178c05f85ed0b6901fe03f816f0056154c0fb407f836e02ec0b980c50bce02fc02f82af0af6052c11886410aae0af429a84e50a06138403f84310436119c26584c105be03fa2f3c0bb036e05cc05f857b0296072c11d82210bda0b4a0dbc57b029e06da2bdc57b0c7906de05181ef0bcd02ee0db80ba846308c411685268a0717bc26c41738a0605cc2bd464182a614aa31fc4e5085a138a218c4e10862139231ec1770a0702ec01585028c7709fc00441b181aa0c9a07ac1b101e906ee0dd837f02a205e20dbc1b70bc50d3e196834e89b7041411d42fb88660bea249c1ff0236038424984da89f3054c2d3426980ae0fdc134803c8243041c07d8047079e054427c401f8242) (ReplayFast.packedGroup 6 0x834174825c81b7099c06c83ad01b60dfc0bc815107ea0c6c1918275063e08ec02381fb81ca097416282a681d30a1c16f825c81b7072c06c402d87ea05fc13a802c818703640b1801a804b041417d855304ea0ca416180c301b60be414a82bf020a154c1158221004a0344154852b08f209440ac8008817b099c17d8207037a0be412d82c7059208640fd85ff007a176405e82eb014603a205ec1050aa608dc114827500ae0d1c19480bd03d503a608280e905d507ee17d82c7058a086416f85ff0baa0ecc00440d9899a0acc06c81fb030e134206cc10509aa03642a9827506160c3e15e832886170bec27180d904420b541618319044a03f426e80c30482036c250820c81b3041417d84e304ce0b5426d82eb024a073c1f580a301b20b0c07e84dd04820e7206cc32901d20afc06c82c905f10ace17d830b04b60b0c16382c50992168c26681ff09aa0c3410382190baa0ff41968345045207c428d815f0a42069c159823a8453154c114823704ea0bcc1fa430d845a03ba185c26705f609740c582f9099206f42d1418b87160e340c5429d841e081a143c27f04fa0972104c2870b720aec053820905390c261bf852e860f09ec15c81e9054d01561bd8054860b09dc11782a0832309ec0c883a281bb0ad401180dd0a6504260f482f081a7034c084420d81a60832049c0d3012500f6069803c819f034c06740d181a60342174c2e90995022e04584ca81b7036c265407380e6132a17ac2f50995036606c84ca846b106411a42f788320c42179c41907b10bc621284e48543109c272429b8856139214bc3d309c908ce11984e485230c342724227844e1392116c22d09c90a3e1e884e485130f242724281879a1392117c22f09c909fe20284e484fb100c2724277880e139210ac003042909a61b883dc84bf01fc316424d84fe093211ec0710c1102e613f80b8834708040d1406b856a01aa083c32f020d07f60f281fc842b01dc1784213860a1392056c0ad06160a9a0b7c2710b1d00be0b7802f06ce0dcc19681f504f60a042ed825c83eb096425341e9861213920d1c0670b8d067631184d082af0b7419c81398296156202ac05507d9044e27284e106260892017c02f029501e62a9823704ea0fda017c16f06e601e41b3811309c610040ce802e8227068c26a8373065a01e40b7836702c6055c2688113012a07a40fa8139042907d620681d70a2a08320f4c5b109a104e629c85130462006400480a70b05044e1b3807906e605bc0d184d502ae134426c85b305c601c409c807105c614e42898113047a110c0f3415d8b6613420abc32d02ae07a42f44157865a07ac2f98157012e144c12f832d03ea0bdc1fb4157850a03f209ec3a70bf615a209cc39703ae104c27985c681bf13442d180de80f301e40b74107842604e203cc14b06ce058c1b9832d00f2144c0ab84d1020e0f1c2eb810b84fa187a083c15d0a260914123834f065a0d84085810704f6002409e80ab024a062c1f8858b04ee010413083110bd60a5c2e885f884c302ac13d82d10596017414b85ea82bb144c123834f065a03541f78125027a042c1b040d58a260f3c1e386330bae0b9c06a8275008e0c1c15c832482af052c1b3837300f20d3c0b1812d0be616240ab815d05ce012a0aec513069e175c0b883c707de148430e830b0511055e0a5836706e601e4289824502ae0a442eb415782960dcc1b38079069e17cc196815705a202ac280415786ce052c1b9832d00f20d3c09685890a26091c31d85f302c60ff4168835f058e1404150829a820f1874134815c811b041c05f4079829603f413e839706e60cb427282ed06ce0ff4165840b058e135c14785b509be13240118157085e01e4130829b054e017c046809909960b8407884590829055e0d882b907c60bcc192836102ae18ca147c4d706960a7c14785b485db0bec2714291878e0154306428f825a1622142c28505a202ac02e425786a207ac11e805f052106ae17684ca830b0bbc292414f824a0fbc12e823b024a0ce4319818503a606ac26a814f070a056a0fbc23f05f6138c0fb82d505d2132c12b85ae83b7076c26a425780e2095c14741f7861e132408282bd03ed0c4e2028610861f0cfc17f430187ee0fcc1c283ce83fb08040fe403f83e207cc0ad803e80b7016c02542ff8036188a17dc20b097d07f600d81fc85ef0f3c0e780a885e3027c2dd42eb8a42136a16fc61109c90ace19183f4854709ec2ec429985e2132a0e1c26f03850a3617185448067139c01941018202132a145c1b3074e15b425b844b06f20bea0d7c1af028d0a2615c85ea84f307ac14e827f0be5020e0418029018d09a627f83f0826309c40984265885e064a130c61306a1095e09183a9090e13b41a04253834a08ea124c119031d090e170824080c7018c145419184ca099c14c40498322012209cc139099d07460c881d08463064431342198322153a086c191021908562b884ce825704ac26741b5836a133a0c2c185099d00f60c8803c8337066c26742138762133a107c191077d04f60c8813c831b06440c6413f832204fa106c191043106660cc84ce83830704267412f825e133a0c4c5970c610526287841281f30c941308278814b0cdc0a481890221011602280f90149082625685ba840f0834267403389de00ca0fbc303064907d61bd81ef876a))) (q (q (ReplayFast.packedGroup 6 0x3c0ab84d90102022413f827d04ba0bd4300408980b60a04061862280b702dc044800f09ba138c02d80af011102de1088089801e137426880b906da06a42d984e305c2158202dc243037900e6147822d0bc602dc1278046806f08b4135823a801f003c29e80bd045a003c105821107761342015c4cd09c20b34268400f89c6022401b802b001e058c26e81e9003603bc13f827d04ba00e410383a900b6033c26c405b85720bbc02d40cf80d20b8c15a823f029103360b180b982e60162044c1bd00731344007816305fd00de015800f03d2132408280cd020a08ec0e58527057a03e431b402b801e089c26b8163005500b618d83f2803f0bbc314400f89ba043408784cd09c600b408d83a9001e007c26a822d011208140f884d7028200e4070836d0482159c24c82db05ca078423680b9086a1314261847b030606540f18037087102e623581b3004605a201cc22d03e205642c481eb057200e2044c10d021e138c016800f003e135426e83a9099a134406f847309da073404484e105020c14106401f89ba13340ff80b902ce03840a2836d093211ac00f81dd0ace130c21a40b983da02e2007c02d021e04342648105057e044c26a822d0476033c04381eb001e031a067c105045a08ec051820d03a209dc28b80d1009e027c06741138992074c0e384d0805b138c087810d09ba04bc09384d5045a081c2688113072e16fc09982510059044e26684d5040e147426885a300ce079c23984ed045a13740e6808909c2044c099c125013a0a0413f83f304e2053a044c4cd09ba0dd4268851d0b46019c2a281e705b60b94239844109da045c1cc847b08c2008c04481af02d502e615c805b05de0b9c05c825c825f1324082812709aa08b403e824f0369049e103817280b707a4183805b0649043e08684cd09c6136408782e309ba04e41034121896a125411f8342821f133426e84d10a3a043c093833f0241049e26e83a902960a32090c4c9020a138409281d300fa1352087c11f06ea0e84146410d837a0572081c1b30046151a074c1bf09ad039e119851a81a309dc182822f01a2080a072c61904420baa051c2eb041a028c28b40db85c60ad42b540d988ae116a027c2130619003e027800e80df09bc03740d1821a07c2061c22d054102f60f480ee81730a5c13e8108816f073c11d40a585a2034204ec281054100fe11d8103007d01f6116823a80eb0a14068805c804b0414001807f014e14ac30c851100ea14d40d2852104ea0094116807907e60964179837a80eb041400186190a420bac012807908be0e141ad852a80e3048c2a2402d83d20312001c2fb09c6000c07e84dd044a0e5c16a83db0052134409181d3013a15141bb80b68007000c01484dd005a1342001c2fb09c6000c1cb82d503ae03f417382e909b201c401484d080e301c421f807383a6171c02c402d85ce07dc26c402b8036076a014c073005200ac16182c505ce02f4008402b80e600a4266802d05aa0bec03e4029840e099c17d81cb037a01d417c8029075a00aa03ac2fb04b60864052807480e700b416a82fb00e61364173807d015f006c008407d89c603f426e8241044901ce1cb82d505f6012403984e301fa132417480690a7d01ce016807306d61372039c39705aa0bec271833b09b9012615a84c8805b00b413382fb037a081c17c8219058e0b142ec402d8316099c015c2e704b900460c384d48007000c1f083e501b20bec1338389005602940bc81a70186097416382e700220a040b08005021e081c252820e80230e2412e83e107ca0bec0528179034e05fc179814d06ba081c107804909360044004402b80060f8c1f2838907c2030c06c826705f601f426d825d05d200b40e4802b033605fc1078137007900b626882230b59000e0398251018600b403e82670006097415e8554805b0bec13380d90006029401680b9040e083c03ac3810ab6164403a80ae81730bec13380d90006029401681c107d2083c2ff80750c360d442ad824a815f186c25240a5826a083c097402d800601cc06180d904ce0bec0e5802d06460fd41c0829c805b072c17d823b040e083c1c081350b8a00b40d2800502c1000e061826705f6096c1c6838b015e01f40de82f900060a4c1fe400381b2030c05781cb00fa000c1c7838b075e099c14c80b9007a0024093802d022202941f3817500a218cc02b832901ce011a057c26701b2096c1d68073075e02bc014c2fb037a00a415f82f8815f0b5417d809d89c6137426881c5092e0cf2014c1bd05f200560438188800701cc128809d07d2000c061801501f60c741908105015e0aaa00ac0050186036411d80db02c2005400280c302c20eb412d80d904ce0bec01440db875a096c06180d904ce0bec0d28015005301f40de813305f205dc04785970572178200ac02902ee005415e80c6813b001403980c301b2072c1fa817d0646094c0b0407381d20ebc12d80db01b20dfc061826705f604841f5832304ea0c7c2ce823b04460394004815100fa04fc10681bb00e602740234151837a02e417c40e582fa054402380e50afe01f40de813305f205fc04785970bc104861bf81cb07e903a613380e901b2036c17d8267041e07041bf80c3033205e40a880ff00a20fd411a831b063e07ea06dc0d906fe099c17d81d7075a036c09a81cb024208ec1fa82750446) (ReplayFast.packedGroup 6 0x81c0de801909b2132415a801709c20e9c216858c802f00a40088207037a000400d8163019e005c05180b9006214dc0ad8633015209d40e7805701fa00f200bc029003203440f580af002e0292000c4e3002200a400d81bd040e0004017828b09c100060148011040e06f400c84d905620b7400d81ed01a210bc240803f095e12ec25a84bd088a121403181030142028c05c85dd050602ac110822b09ae035c0f08001099217b403a4001856201a4078802300d60004059402989a206dc268801102f6019426884e30052016c008801b0232058c00c84d903da13242e08095056a008c237852908ea11cc23884f10882037405a82d90132025c0bd8080812f0d540ec825508a6026a040c011003601ec0b2814103f101ee0d680f480cb004426884e300ca1324037c17b0a6a0042032c01909b2064c1328433005e138202dc011020a170c02ac0a7057a15fa027c2cb036100ae067804f01a20a04015404f8502042201fc01909b20b741b380cf03861382017c01901a20a0406780e1050e025c178829101ed0046008819c80570384143401980ca00fc07f808100ca07b402d81e509c6016426481630b5e0064027802f01ee00aa017c01903da01640b181e500f600ae01585b2803307b402c8119045a08040178019072e015403784e080ab033c02a827f013900660f6805902320804017801909c20e9c037c1b3086601ba040c2fb00ca07b402d84e300b2132410081130232020406480d5027a075403380e881ab0344270810b01ed03260f680590402058c0f2807b09c20e9c2168549022101ee06880cf01aa01ec064408183da016408c82010c0e16ca00cc1ed00b2058c0f280d1019e03240408231003200240ac810b01c9044e2d7805a818f031c2d6408b858e0bd40ea825d0812135a03dc081082e08c4042406184f601ec055859b00c20172041c0830116152a03dc009035601ec130854a81ff100407f405581a2044c14080f700a9044608c81a080cb188c02dc05b09a2081c068827b00ca02840ac811102a600d410280430319003e30d800e80ab0154007411383ea003a087c185001d041e083800e81ab0354007410384ae003a017c02f001d03fe151800e81fb04c400740f984f2003a07bc0fd001d03be095800e81cb05c400740e38baa003a070c1ef001d037e2ff800e81a30cb400740cf86f6003a064c539001d031e1b1800e8187177c00740c1843e003a05dc603001d025e04b800e817317cc00740af894a003a052c351001d028e09d800e814304b4007409f848a003a044c349001d020e123800e81030d34007407786a6003a038c331001d01b6197800e80cb003c0de858903d6081409d85f30bba02ac280822b0149018607182f6809f09fc027405b8022134201fc07f0576029c10a85830a4500d62a985a102aa07c2014c5af09a1003e00780ff001e081c169401d80ee027c00e401580f600fa007c00f002a1374176863500b2061c05c401589c201c401a806109b2005401484cd09ba016c03282d5093d019615c8191074618a413880fb0c661484180402983960dfc0a6858900ca01b4014831f061101b62c48597053e05bc0f5824d010901962cb862e802b016c03084d9006a005426e8065099a0e14249824109aa0b5415c827b004e0e8c056852102dd01960388163015d018600a805b09ba0ea40678088802b00d403884c9002a071c26c401580e200540de805b099a052c26e811b07520b8c09081c4802b01c401a806109b20afc00a4061806a01c40de805b020a13741d482e3038a12d424a8541029a17b415e80c10106028400440458176144201ac045099201c402d808900da122426e800f085e143425d846d0752046c01a845d095e12f417080f103c2035c03080c900ca10dc0c0844880db02bc038405b837201c2022c4e100e2028c271804500b213540b1808109b2021c10440458112028c27184dd05c20ea4022811b00d9011604480a309c6003c21782e1082212bc25e8071099a030c0a685ed00b613642cb804480b7003c051805b09c5030e007842f09ba0ea406184d9010e081426b821d05fa0aec08e859503d5030e007842f0b261372051c21100e102260de807185da13741d484d102ba048c05c8163011201c4264809501be11cc274844109da12d420982db05ca052c011811704e605ac251847f035a118c0e9814680e31384268815d05da02e4038840d0c46028c110820c8113058c27084dd01c209040ea849905c20b8c26b847709b2068c0e984c909aa041415f80e48103003c02dc0f709b900e613f829101dd003e02d820709a200e4040800f09ba02e408f818e807f022c0044039817213242688081007213741ba80890742047c007843305c2150c20a403980b613840928039033a08b401f40398072020205bc22d0a6900e6270814b00b604942688089001e0b8426e811f02c615140ce839700720e141f7408989c6016c0cb40818ba6016e04084e309ba0ea4044811b00b6003c0de82e100db052c2a240458576098c2f28045018e12cc03685e2811302bc02d40818422016e26880b900b606a4271800f00e30b8426e83a9029601c202dc4dd00b6134405c82170102058c27184c9012a075426b8277044e027408184e08103134410b84e309ba0ea405c800f010213840d98375086609bc285408189ba)) (q (ReplayFast.packedGroup 5 0x10bc15b801503d6017c004849d09b1005600881ed00b2058c00180a10146005c05c4009800209ec00882b703da01640118003037a094402f858900e200d4020812901320ab416582f6800700041288009003e000c0ce822d0049000e26884c90006067400d85b3059a16ba001c0010992007c268800905f607f4271819d0036005400183730046019c26c804901b608f421a81d908ae119426284c701ba008408a844d028605aa00fc009003e0674013800104a215e4000807f07b60e1c000810504a20af4053805507f6097c0574027803e06740048026803301fc00c402780fe0064270401f85da1344264819d0036002400f842d004e00a426c80db0ba500a6000842d0782132400d820104a2174c01984c1083a0bf4062402784d2000200fc4c9033a006c01184d1040207b400a806700061364024823d08ae037405a85af00e6025c23a84f105b1000e00084d1002a132403384e10036008c1008251003e03ac001811900e611a423a82af08e2173c05840038002002407d852104a20ae413d84f70076043c18180ab04ba000c013401f802a138420680010012094415c827b09ee00ec00f80ad060602ac290825d0006009c05d820c804f0c0c07b827b020e03bc04880770186012c1c8802c802b0004264801b0046134410083730012005426c85c10092174c08c84690a5211d423984710882037403d816c802b000414c810109c2094415c827b004e012c27b832b003e02b400a830304ea011c290815504ba03dc0a983cb01120fba012c1e9057a0a941fc80bc8033041415e80a7004a0112004c00909a2006405b862280331344264819d0036057412485ae801313440db80090562138c16e842f09a200640378622803315ac264400989b200040ce82510af200240ce81ed0992134400c805880131364000819d04a215e40ce81ed09a200a400484c904920162004c001019a02540ce84e30bee09ec00482f50356022c00183fc801309ec26481ed00b210bc15b80230056017c00480c701c500ae000811903ce11a423984e901e603b422084b502d60b5c0a1843c801300540044029833a13440f684e30992016421785d309060362004c00104f60944041854b0012027c03080ab0b36000c167805c8033085c1248196802f00042b985dc800701b412e40018052084400084e3002200a400c84d9037a081c001822d0056138400b84c901be170a00bc2e3074e01a415a853e8007138c0148011040e000400d801701be04142e1821b000613841d38379085a15a428f84af04da12f421082fd061d000e008802901be170c1ce80d1019e09d403c8003009e03da00bc4e30052) (ReplayFast.packedGroup 4 0xbb400080050006004400380df00fe0414004800b045a01f401b81f10766067c1c3800f0c5602ba005c0010022000c003820700fe1334005826909c1002e0038011000a0062004c00500060044043855b057e007407c80a10109001e0028011000e08b40f88009000207a405e829b04fa069c1ea4009800a004411681e901ce0a6c290828f00a1001e08684c90016001c15a800909b1002e000801103da01641b98003040e0f7427040078002000c008820509ae07b402c84c900460dcc086801503d6017c00484d90aca001c005800d0026006c28d81f103e614840a08099047603ac059845503c2005a00dc0050022154c11b8239017d005e171800303d6017c29f80010876000c10383ab073e032c1ab841b03c60b0427540078022000c00a81eb03da01640b18093000e005a004c011000600540f581ed00b2058c002820704f60ae42c4808f015a043c01a80310a4200f40464005802200241168535000606e40008009000600440de8207099216dc27081ed00b2058c11681f1002a039c2ae803903d6148407b823b01a6014c02183f302be0a24002825d0182027c049400985da0004004810d05c20044217825103be0004001801104a200542bc81eb009a1362004c0030372000c26481bd05c2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446505 : (runProg 5 (evenMask 217) (s2446505,get4 s2446505 0) p2446505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h25 h32 h36 h58 h60 h92 h94 h100 h107 h122 h123 h124 h128
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u89 := (R u25 Z1235 25)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1408,(R u121 Z3138 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z479,(R u121 (R u107 Z2102 107) 121),Z3670,Z479⟩,⟨(R u96 Z800 96),Z2392,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1025,Z2686,Z1025,Z1025⟩⟩,⟨⟨Z158,(R u96 Z1580 96),(R (R Z3234 u59 59) u61 61),Z158⟩,⟨(R u107 Z523 107),(R u107 Z2205 107),Z3828,(R u107 Z523 107)⟩,⟨Z880,Z2474,Z880,Z880⟩,⟨(R u71 Z1167 71),Z2764,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u36 Z1727 36),Z3335,(R u71 Z320 71)⟩,⟨(R Z595 u92 92),(R (R Z2299 u41 41) u61 61),Z3882,(R Z595 u92 92)⟩,⟨Z917,(R (R Z2566 u49 49) u58 58),Z917,Z917⟩,⟨Z1221,Z2811,Z1221,Z1221⟩⟩,⟨⟨Z441,(R u101 Z1933 101),Z3500,Z441⟩,⟨(R u71 Z739 71),Z2345,(R (R Z4162 u60 60) u124 124),(R u71 Z739 71)⟩,⟨(R Z969 u67 67),(R Z2642 u123 123),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 (R u25 Z1253 25) 57),Z2886,(R u57 (R u25 Z1253 25) 57),(R u57 (R u25 Z1253 25) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u96 (R u94 Z1529 94) 96),(R u121 Z3149 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z483,(R (R Z2138 u41 41) u58 58),Z3713,Z483⟩,⟨Z806,(R u107 Z2414 107),Z806,Z806⟩,⟨Z1062,(R u101 Z2729 101),Z1062,Z1062⟩⟩,⟨⟨Z181,(R u96 Z1584 96),(R (R Z3260 u123 123) u128 128),Z181⟩,⟨Z531,(R (R u107 Z2220 107) u123 123),Z3861,Z531⟩,⟨Z894,(R Z2486 u128 128),Z894,Z894⟩,⟨(R u71 Z1175 71),Z2771,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z334,(R (R Z1759 u97 97) u100 100),Z3384,Z334⟩,⟨Z602,(R u101 Z2311 101),(R (R Z3957 u60 60) u124 124),Z602⟩,⟨Z944,Z2583,Z944,Z944⟩,⟨(R u96 Z1225 96),Z2834,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z453,(R u101 Z1941 101),Z3512,Z453⟩,⟨Z754,Z2359,Z754,Z754⟩,⟨Z993,Z2648,Z993,Z993⟩,⟨(R u94 Z1331 94),Z2898,(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R u94 Z1539 94) 96),(R (R (R Z3181 u30 30) u58 58) u61 61),(R u65 Z65 65)⟩,⟨Z487,(R Z2143 u58 58),Z3763,Z487⟩,⟨(R Z859 u89 89),(R Z2432 u103 103),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1076,(R u101 Z2740 101),Z1076,Z1076⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),Z1597,Z3272,(R (R Z191 u67 67) u100 100)⟩,⟨Z567,(R u36 Z2234 36),Z3874,Z567⟩,⟨Z902,(R u121 Z2523 121),Z902,Z902⟩,⟨Z1194,Z2786,Z1194,Z1194⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3424,(R u71 Z367 71)⟩,⟨(R Z649 u69 69),(R u101 Z2320 101),(R (R Z4031 u60 60) u124 124),(R Z649 u69 69)⟩,⟨Z950,(R Z2591 u122 122),Z950,Z950⟩,⟨Z1231,Z2841,Z1231,Z1231⟩⟩,⟨⟨Z459,Z2051,Z3566,Z459⟩,⟨Z771,Z2368,Z771,Z771⟩,⟨Z1000,Z2654,Z1000,Z1000⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2908,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z1551 94),Z3211,(R u65 Z71 65)⟩,⟨Z493,(R Z2164 u122 122),Z3783,Z493⟩,⟨Z875,Z2462,Z875,Z875⟩,⟨(R u94 Z1120 94),Z2754,(R u94 Z1120 94),(R u94 Z1120 94)⟩⟩,⟨⟨Z285,(R u96 (R u94 Z1635 94) 96),Z3321,Z285⟩,⟨Z573,(R u107 Z2250 107),Z3878,Z573⟩,⟨Z909,Z2541,Z909,Z909⟩,⟨Z1215,Z2795,Z1215,Z1215⟩⟩,⟨⟨Z387,(R u101 Z1892 101),Z3437,Z387⟩,⟨(R u94 Z688 94),Z2335,(R (R Z4137 u60 60) u124 124),(R u94 Z688 94)⟩,⟨Z958,(R (R Z2618 u49 49) u59 59),Z958,Z958⟩,⟨(R u57 (R u25 Z1245 25) 57),(R Z2858 u103 103),(R u57 (R u25 Z1245 25) 57),(R u57 (R u25 Z1245 25) 57)⟩⟩,⟨⟨Z472,(R (R Z2060 u100 100) u103 103),Z3613,Z472⟩,⟨(R u96 Z790 96),Z2380,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1018 u92 92),(R u36 Z2666 36),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u121 Z2940 121),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1499 u89 89),(R u121 Z3142 121),(R u65 Z21 65)⟩,⟨Z480,(R u121 (R u107 Z2106 107) 121),Z3708,Z480⟩,⟨(R u96 Z801 96),(R u107 Z2409 107),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1032,(R (R Z2694 u100 100) u124 124),Z1032,Z1032⟩⟩,⟨⟨(R u36 Z161 36),(R u96 Z1581 96),Z3251,(R u36 Z161 36)⟩,⟨Z525,(R u107 Z2214 107),Z3829,Z525⟩,⟨Z882,Z2476,Z882,Z882⟩,⟨(R u71 Z1171 71),Z2766,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1731,Z3337,(R u71 Z321 71)⟩,⟨(R Z596 u92 92),(R u101 Z2304 101),Z3888,(R Z596 u92 92)⟩,⟨Z924,(R Z2567 u58 58),Z924,Z924⟩,⟨(R u96 Z1222 96),Z2817,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z447,(R u101 Z1936 101),Z3501,Z447⟩,⟨(R u71 Z746 71),Z2348,(R (R Z4165 u60 60) u124 124),(R u71 Z746 71)⟩,⟨Z970,(R Z2644 u123 123),Z970,Z970⟩,⟨(R u57 (R u25 Z1254 25) 57),Z2888,(R u57 (R u25 Z1254 25) 57),(R u57 (R u25 Z1254 25) 57)⟩⟩⟩,⟨⟨⟨Z35,(R u96 (R u94 Z1530 94) 96),(R u121 Z3150 121),Z35⟩,⟨Z484,(R (R Z2140 u41 41) u58 58),Z3733,Z484⟩,⟨(R u65 Z840 65),(R u107 Z2415 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1072 u69 69),(R u101 Z2732 101),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨Z184,(R u96 Z1585 96),(R (R Z3262 u123 123) u128 128),Z184⟩,⟨(R u107 Z535 107),(R (R u107 Z2221 107) u123 123),Z3866,(R u107 Z535 107)⟩,⟨Z897,(R Z2487 u128 128),Z897,Z897⟩,⟨Z1177,Z2773,Z1177,Z1177⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1760 u97 97) u100 100),Z3385,(R u71 Z362 71)⟩,⟨Z605,(R u101 Z2313 101),(R (R Z3977 u60 60) u124 124),Z605⟩,⟨Z945,Z2586,Z945,Z945⟩,⟨(R u96 Z1226 96),Z2836,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z455,Z1957,Z3515,Z455⟩,⟨Z758,Z2361,Z758,Z758⟩,⟨Z994,(R u36 Z2650 36),Z994,Z994⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2901,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 (R u94 Z1540 94) 96),(R (R (R Z3183 u30 30) u58 58) u61 61),(R u65 Z66 65)⟩,⟨Z488,Z2144,Z3776,Z488⟩,⟨Z864,Z2435,Z864,Z864⟩,⟨(R Z1098 u30 30),(R u101 Z2742 101),(R Z1098 u30 30),(R Z1098 u30 30)⟩⟩,⟨⟨Z247,Z1598,Z3278,Z247⟩,⟨Z568,Z2236,Z3875,Z568⟩,⟨Z904,(R u121 Z2525 121),Z904,Z904⟩,⟨Z1195,Z2790,Z1195,Z1195⟩⟩,⟨⟨(R u71 Z369 71),(R u36 Z1825 36),Z3430,(R u71 Z369 71)⟩,⟨Z652,(R u101 Z2322 101),Z4034,Z652⟩,⟨Z952,(R Z2592 u122 122),Z952,Z952⟩,⟨(R u57 (R u25 Z1239 25) 57),Z2843,(R u57 (R u25 Z1239 25) 57),(R u57 (R u25 Z1239 25) 57)⟩⟩,⟨⟨Z467,Z2053,Z3568,Z467⟩,⟨Z776,Z2372,Z776,Z776⟩,⟨Z1002,(R u36 Z2657 36),Z1002,Z1002⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2909 u128 128),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z87,Z1553,Z3219,Z87⟩,⟨(R (R Z519 u3 3) u43 43),(R Z2166 u122 122),Z3784,(R (R Z519 u3 3) u43 43)⟩,⟨Z877,Z2463,Z877,Z877⟩,⟨(R u94 Z1122 94),Z2755,(R u94 Z1122 94),(R u94 Z1122 94)⟩⟩,⟨⟨Z289,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z3322,Z289⟩,⟨Z577,(R u107 Z2253 107),Z3879,Z577⟩,⟨Z910,(R (R Z2562 u49 49) u58 58),Z910,Z910⟩,⟨(R u96 Z1217 96),Z2796,(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1901 101),Z3439,(R u65 Z415 65)⟩,⟨(R u94 Z697 94),Z2339,(R (R Z4150 u60 60) u124 124),(R u94 Z697 94)⟩,⟨Z961,Z2627,Z961,Z961⟩,⟨(R u57 (R u25 Z1248 25) 57),Z2859,(R u57 (R u25 Z1248 25) 57),(R u57 (R u25 Z1248 25) 57)⟩⟩,⟨⟨Z473,(R u121 (R u107 Z2093 107) 121),Z3620,Z473⟩,⟨(R u96 Z794 96),Z2381,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1020 u92 92),Z2674,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1396,(R u121 Z2942 121),Z1396,Z1396⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 (R u94 Z1527 94) 96),(R u121 Z3143 121),(R u65 Z22 65)⟩,⟨Z481,(R u121 Z2109 121),Z3710,Z481⟩,⟨(R u96 Z803 96),Z2411,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1053,(R (R Z2697 u100 100) u124 124),Z1053,Z1053⟩⟩,⟨⟨Z178,(R u96 Z1582 96),(R (R Z3258 u123 123) u128 128),Z178⟩,⟨(R u107 Z526 107),(R (R u107 Z2217 107) u123 123),Z3830,(R u107 Z526 107)⟩,⟨Z891,(R Z2484 u128 128),Z891,Z891⟩,⟨(R u71 Z1172 71),Z2767,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1755,Z3339,(R u71 Z330 71)⟩,⟨(R Z597 u92 92),(R u101 Z2307 101),Z3889,(R Z597 u92 92)⟩,⟨Z926,Z2568,Z926,Z926⟩,⟨(R u96 Z1223 96),Z2824,(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨Z451,(R u101 Z1937 101),Z3509,Z451⟩,⟨(R u71 Z748 71),Z2349,(R (R Z4166 u60 60) u124 124),(R u71 Z748 71)⟩,⟨Z991,(R Z2646 u123 123),Z991,Z991⟩,⟨Z1288,Z2889,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 (R u94 Z1537 94) 96),Z3158,(R u65 Z63 65)⟩,⟨Z485,(R (R Z2141 u41 41) u58 58),Z3759,Z485⟩,⟨(R u65 Z849 65),(R u107 Z2420 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1073 u69 69),(R u101 Z2734 101),(R Z1073 u69 69),(R Z1073 u69 69)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u96 Z1586 96),Z3266,(R (R Z189 u67 67) u100 100)⟩,⟨(R u107 Z538 107),(R (R u107 Z2222 107) u123 123),Z3868,(R u107 Z538 107)⟩,⟨Z899,(R u121 Z2516 121),Z899,Z899⟩,⟨Z1183,Z2780,Z1183,Z1183⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1761 u97 97) u100 100),Z3386,(R u71 Z365 71)⟩,⟨Z609,(R u101 Z2316 101),(R (R Z3996 u60 60) u124 124),Z609⟩,⟨Z947,(R Z2588 u122 122),Z947,Z947⟩,⟨Z1227,Z2837,Z1227,Z1227⟩⟩,⟨⟨Z456,Z2011,Z3534,Z456⟩,⟨Z765,Z2362,Z765,Z765⟩,⟨Z996,Z2651,Z996,Z996⟩,⟨Z1341,(R Z2906 u128 128),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 (R u94 Z1541 94) 96),(R (R Z3184 u30 30) u58 58),(R u65 Z69 65)⟩,⟨Z489,Z2150,Z3778,Z489⟩,⟨Z866,Z2458,Z866,Z866⟩,⟨(R Z1101 u30 30),(R u101 Z2746 101),(R Z1101 u30 30),(R Z1101 u30 30)⟩⟩,⟨⟨Z261,Z1605,(R (R Z3289 u32 32) u60 60),Z261⟩,⟨Z570,(R u36 Z2238 36),Z3876,Z570⟩,⟨Z905,(R u121 Z2529 121),Z905,Z905⟩,⟨(R u96 Z1210 96),Z2791,(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨(R u71 Z370 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3432,(R u71 Z370 71)⟩,⟨(R Z675 u30 30),Z2329,(R (R Z4047 u60 60) u124 124),(R Z675 u30 30)⟩,⟨Z954,Z2594,Z954,Z954⟩,⟨(R u57 (R u25 Z1242 25) 57),(R Z2855 u103 103),(R u57 (R u25 Z1242 25) 57),(R u57 (R u25 Z1242 25) 57)⟩⟩,⟨⟨Z469,Z2057,Z3569,Z469⟩,⟨(R Z782 u32 32),Z2373,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1006,Z2660,Z1006,Z1006⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2910 u128 128),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z1566,(R (R Z3232 u59 59) u61 61),Z141⟩,⟨Z520,(R Z2167 u122 122),Z3823,Z520⟩,⟨Z878,Z2465,Z878,Z878⟩,⟨Z1125,Z2760,Z1125,Z1125⟩⟩,⟨⟨(R Z298 u69 69),Z1712,Z3328,(R Z298 u69 69)⟩,⟨Z587,(R u107 Z2256 107),Z3880,Z587⟩,⟨Z911,(R (R Z2563 u49 49) u58 58),Z911,Z911⟩,⟨(R u96 Z1219 96),Z2803,(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨(R Z436 u89 89),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3458,(R Z436 u89 89)⟩,⟨(R u7 Z710 7),Z2341,(R (R Z4155 u60 60) u124 124),(R u7 Z710 7)⟩,⟨(R Z964 u67 67),Z2633,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u57 (R u25 Z1250 25) 57),Z2881,(R u57 (R u25 Z1250 25) 57),(R u57 (R u25 Z1250 25) 57)⟩⟩,⟨⟨Z476,(R u121 Z2096 121),Z3663,Z476⟩,⟨Z795,Z2382,Z795,Z795⟩,⟨(R Z1021 u92 92),Z2677,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1397,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z1397,Z1397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 (R u94 Z1528 94) 96),(R u121 Z3144 121),(R u65 Z31 65)⟩,⟨Z482,Z2117,Z3712,Z482⟩,⟨(R u96 Z804 96),Z2412,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1056,(R (R Z2698 u100 100) u124 124),Z1056,Z1056⟩⟩,⟨⟨Z179,(R u96 Z1583 96),(R (R Z3259 u123 123) u128 128),Z179⟩,⟨(R u107 Z529 107),(R (R u107 Z2219 107) u123 123),Z3854,(R u107 Z529 107)⟩,⟨Z892,(R Z2485 u128 128),Z892,Z892⟩,⟨(R u71 Z1174 71),Z2768,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1758,Z3382,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z598 u92 92),(R u101 Z2310 101),Z3890,(R Z598 u92 92)⟩,⟨(R Z943 u3 3),Z2580,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1224,Z2833,Z1224,Z1224⟩⟩,⟨⟨Z452,(R u101 Z1939 101),Z3510,Z452⟩,⟨(R u71 Z751 71),Z2356,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z992,Z2647,Z992,Z992⟩,⟨(R (R Z1314 u30 30) u58 58),Z2897,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R u94 Z1538 94) 96),(R (R (R Z3180 u30 30) u58 58) u61 61),(R u65 Z64 65)⟩,⟨Z486,(R (R Z2142 u41 41) u58 58),Z3762,Z486⟩,⟨(R u65 Z853 65),(R u107 Z2427 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1075 u69 69),(R u101 Z2736 101),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1592,Z3267,(R (R Z190 u67 67) u100 100)⟩,⟨(R Z540 u67 67),Z2223,Z3873,(R Z540 u67 67)⟩,⟨Z901,(R u121 Z2519 121),Z901,Z901⟩,⟨Z1189,Z2783,Z1189,Z1189⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1762 u97 97) u100 100),Z3390,(R u71 Z366 71)⟩,⟨(R Z647 u69 69),(R u101 Z2317 101),(R (R Z4014 u60 60) u124 124),(R Z647 u69 69)⟩,⟨Z948,(R Z2589 u122 122),Z948,Z948⟩,⟨(R u96 Z1228 96),Z2839,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨Z457,(R u36 Z2028 36),Z3564,Z457⟩,⟨Z769,Z2366,Z769,Z769⟩,⟨Z999,(R u36 Z2653 36),Z999,Z999⟩,⟨Z1384,(R Z2907 u128 128),Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 (R u94 Z1542 94) 96),(R (R Z3205 u122 122) u128 128),(R u65 Z70 65)⟩,⟨Z492,Z2158,Z3780,Z492⟩,⟨Z868,Z2461,Z868,Z868⟩,⟨(R Z1102 u30 30),Z2753,(R Z1102 u30 30),(R Z1102 u30 30)⟩⟩,⟨⟨Z264,(R u96 (R u94 Z1634 94) 96),Z3319,Z264⟩,⟨Z572,(R u36 Z2241 36),Z3877,Z572⟩,⟨Z906,(R u121 Z2532 121),Z906,Z906⟩,⟨(R u96 Z1213 96),Z2792,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z386,(R u101 Z1891 101),Z3433,Z386⟩,⟨(R Z678 u30 30),Z2332,(R (R Z4062 u60 60) u124 124),(R Z678 u30 30)⟩,⟨Z956,(R (R Z2616 u49 49) u59 59),Z956,Z956⟩,⟨(R u57 (R u25 Z1244 25) 57),(R Z2856 u103 103),(R u57 (R u25 Z1244 25) 57),(R u57 (R u25 Z1244 25) 57)⟩⟩,⟨⟨Z470,(R (R Z2059 u100 100) u103 103),Z3570,Z470⟩,⟨(R u96 Z787 96),Z2378,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1017 u92 92),(R u36 Z2663 36),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z2911 u128 128),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z155,Z1569,(R (R Z3233 u59 59) u61 61),Z155⟩,⟨Z522,(R Z2168 u122 122),Z3827,Z522⟩,⟨Z879,Z2472,Z879,Z879⟩,⟨(R u71 Z1161 71),Z2762,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u36 Z1726 36),Z3333,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z593 u92 92),Z2262,Z3881,(R Z593 u92 92)⟩,⟨Z915,(R (R Z2565 u49 49) u58 58),Z915,Z915⟩,⟨Z1220,Z2804,Z1220,Z1220⟩⟩,⟨⟨Z440,(R u101 Z1932 101),Z3469,Z440⟩,⟨(R u71 Z736 71),Z2342,(R (R Z4159 u60 60) u124 124),(R u71 Z736 71)⟩,⟨(R Z966 u67 67),(R Z2641 u123 123),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u57 (R u25 Z1251 25) 57),Z2885,(R u57 (R u25 Z1251 25) 57),(R u57 (R u25 Z1251 25) 57)⟩⟩,⟨⟨Z477,(R u121 Z2100 121),Z3665,Z477⟩,⟨(R u96 Z798 96),Z2385,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1022 u92 92),Z2680,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1402,(R u121 Z3132 121),Z1402,Z1402⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2446505 ok2446505)
