import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (lf 100616656707747) (lf 14027432133) (lf 7449747505)) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 123709622509781) (lf 17114833145)) (node (node (lf 18143619751945) (lf 102266795671606) (lf 18143619751945) (lf 18143619751945)) (lf 136901614297241) (lf 139103053717661) (lf 3211553)) (node (node (lf 35736342732817) (lf 17046683727) (lf 35736342732817) (lf 35736342732817)) (lf 680003) (lf 15503777959) (lf 3342667))) (node (node (node (lf 2483134469) (lf 11543830572) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331913224) (lf 1712209) (lf 8523817079)) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (lf 106114751783085) (lf 136904298930377) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 116560715481146) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12617998506) (lf 140202833862871) (lf 3244331)) (node (node (lf 106113677893777) (lf 126458870415456) (lf 106113677893777) (lf 106113677893777)) (lf 98531217821735768159698950) (lf 136904835915945) (lf 3359067))) (node (node (node (lf 40133852209157) (lf 14362402902) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318601250) (lf 6107619411) (lf 991336)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 14967070875) (lf 3178765)) (node (node (lf 10478164980977407000588) (lf 136352327729216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 103915996946589) (lf 15101321433) (lf 3473719)) (node (lf 1368227) (lf 12101532530700077006856) (lf 1941613) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 98966247473176) (lf 24740957921293) (lf 24740957921293)) (lf 11068532859376786292748) (lf 120960574849172) (lf 1711436586065690716)) (node (node (lf 30238247673875) (lf 139649520484396) (lf 30238247673875) (lf 30238247673875)) (lf 11437512780695877238806) (lf 51132995575837) (lf 3277079)) (node (node (lf 253979) (lf 15302459464) (lf 253979) (lf 253979)) (lf 8523309103) (lf 1892455) (lf 3178821)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 1135037413930401964) (lf 3506545)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (lf 127005875364007) (lf 15906480325) (lf 1657385143260479568)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (lf 3288719401) (lf 123709622509769) (lf 17114800321)) (node (node (lf 1261021641035644936) (lf 12214460470) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 53332690034775) (lf 3178789)) (node (node (lf 53328528744465) (lf 15302557780) (lf 53328528744465) (lf 53328528744465)) (lf 11953832472922519257092) (lf 7047274569) (lf 3342673))) (node (node (node (lf 1105927) (lf 12214919222) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 6510223433) (lf 8523800679)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 9150593986187843240136) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 9371954918371161129118) (lf 3440941)) (node (node (lf 123708011454617) (lf 15436906598) (lf 123708011454617) (lf 123708011454617)) (lf 1035945575865442438) (lf 128108474212521) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 1867911) (lf 40134926016521) (lf 40134926016521)) (lf 102815948431523) (lf 51132995510293) (lf 136904768684216)) (node (node (lf 29139004465157) (lf 105564659515436) (lf 29139004465157) (lf 29139004465157)) (lf 1387137825643986964) (lf 68725987057755) (lf 3162383)) (node (node (lf 121506572230805) (lf 14227767363) (lf 121506572230805) (lf 121506572230805)) (lf 9298023808194401632412) (lf 1892581) (lf 3244351)) (node (lf 29139809902627) (lf 128106595131529) (lf 8389501005) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 10201096216) (lf 95118293082253) (lf 95118293082253)) (lf 8707655931444491223180) (lf 65427317907479) (lf 1711436586065690716)) (node (node (lf 84022336846697872777953286) (lf 12080144436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3424537)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 11732696719620588290078) (lf 65428391780391) (lf 3227975)) (node (lf 1368103) (lf 128657491869900) (lf 7449960495) (lf 3506547)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 663631) (lf 1657384043480219696)) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (lf 35737416605713) (lf 119311441666201) (lf 16711950529)) (node (node (lf 101715094462613) (lf 123157516910646) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184537) (lf 69825498701855) (lf 3227943)) (node (node (lf 87046200935750735069642768) (lf 139652204838996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125908377215173) (lf 57731273269289) (lf 3490133))) (node (node (node (lf 581639) (lf 1105987) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 101553310987325458780586000) (lf 7986798647)) (node (node (lf 82814444134824463330082835) (lf 13892911144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 864788446912512144) (lf 6241869851) (lf 3416479)) (node (node (lf 119857371906203) (lf 12885450816) (lf 119857371906203) (lf 119857371906203)) (lf 139100906021045) (lf 53332689952801) (lf 3375413)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 57729796874311) (lf 7449976939) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 16644104312) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 99516339658901) (lf 13892943916) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 68725718605853) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 15435874371) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362559519) (lf 1892515) (lf 3350935)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 139104127639781) (lf 3244399))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 1433647) (lf 12618104422856248672278) (lf 16980353213)) (node (node (lf 118208171548823) (lf 116560312827956) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974313) (lf 121510733455517) (lf 3195163)) (node (node (lf 1318945) (lf 15033172047) (lf 1318945) (lf 1318945)) (lf 175926222913568) (lf 13208400242012188368934) (lf 3457353)) (node (lf 56628003282983) (lf 7315529805) (lf 69826438324327) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (lf 10920688686960707141640) (lf 1712335) (lf 1007699)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 3288670225) (lf 123709622493337) (lf 138555109933248)) (node (node (lf 7969714099905612644488) (lf 138550679928886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405433495704) (lf 105785658228184424664121374) (lf 3424553)) (node (node (lf 123705863954585) (lf 136353804124246) (lf 123705863954585) (lf 123705863954585)) (lf 1630279) (lf 66527500509225) (lf 3424599))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 58826892337187) (lf 1008921229322190992) (lf 8121139304)) (node (node (lf 46730922074131) (lf 15302197288) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 6107586587) (lf 3547567)) (node (node (lf 51129237020685) (lf 117660629778496) (lf 51129237020685) (lf 51129237020685)) (lf 106115557138605) (lf 12986944728738600452128) (lf 3506485)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 57729259970569) (lf 13355992209000642732074) (lf 3490145))) (node (node (node (lf 900803498022609030) (lf 17046757502) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941055082509) (lf 120960776315076) (lf 8255266875)) (node (node (lf 98966516727957) (lf 15302230060) (lf 98966516727957) (lf 98966516727957)) (lf 103366241058964) (lf 68725987057741) (lf 3358995)) (node (node (lf 1302559) (lf 13422420040) (lf 1302559) (lf 1302559)) (lf 8523358263) (lf 15369543845) (lf 3473729)) (node (lf 125905424130211) (lf 876621) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (lf 385063) (lf 999917878962077846) (lf 8523800671)) (node (node (lf 963857191877664902) (lf 126455917625396) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288719513) (lf 123709890863261) (lf 3440925)) (node (node (lf 53330676293663) (lf 16643981391) (lf 53330676293663) (lf 53330676293663)) (lf 12953460897) (lf 13208400242012120989734) (lf 3195211)) (node (lf 88858040197222780681601030) (lf 5167947789) (lf 1076488969238724782) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 14832771277) (lf 7315726385)) (node (node (lf 1433745) (lf 98966515908636) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 119311441764553) (lf 17114833121)) (node (node (lf 10330320810210796666888) (lf 105565330604086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288703129) (lf 139103053652125) (lf 3244321)) (node (node (lf 53328528777233) (lf 17047347326) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 1071984270166769830) (lf 3178833))) (node (node (node (lf 4630618117) (lf 12080021511) (lf 4630618117) (lf 4630618117)) (lf 101716168335525) (lf 53331750395977) (lf 8121147495)) (node (node (lf 11879456905) (lf 98967321215016) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 123709622395033) (lf 3252619)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 12617998490) (lf 140202833862815) (lf 3309867)) (node (node (lf 123705863938193) (lf 136354475212896) (lf 123705863938193) (lf 123705863938193)) (lf 127008023060679) (lf 128108608430249) (lf 3490139))) (node (node (node (lf 40134925950981) (lf 15033171975) (lf 40134925950981) (lf 40134925950981)) (lf 96218878664867) (lf 5839151123) (lf 16712016089)) (node (node (lf 29138736029701) (lf 98967589650476) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 122060556427418) (lf 3195149)) (node (node (lf 10478164982626875768844) (lf 138551351017536) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139100905971885) (lf 15101321425) (lf 3506487)) (node (lf 1400995) (lf 128107132035271) (lf 8389501035) (lf 3424615))) (node (node (node (lf 9887797112474236461060) (lf 100065759117336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786243596) (lf 990910679573102740) (lf 208915598884972)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 68725718556701) (lf 3293463)) (node (node (lf 253975) (lf 126457259802696) (lf 253975) (lf 253975)) (lf 8523309087) (lf 65428391796839) (lf 3227973)) (node (lf 125906229469349) (lf 1794253) (lf 1957999) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 13758931085) (lf 1657385143260479536)) (node (node (lf 927837191354318982) (lf 10469531676) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477615) (lf 136904298930391) (lf 17114603713)) (node (node (lf 1261025489527685128) (lf 13893025846) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614280857) (lf 69825498701915) (lf 3227941)) (node (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (lf 11953868503918561476612) (lf 7047274537) (lf 3375445))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 53331750363153) (lf 8523800663)) (node (node (lf 1812111379) (lf 11274838056) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 9150593986187708924056) (lf 3318163)) (node (node (lf 10404369013426501148690) (lf 136351925076026) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187757) (lf 1843297) (lf 3457325)) (node (node (lf 7084274890716363292816) (lf 16644866168) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1646665) (lf 136904835670185) (lf 3293535))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 1531274456545771588) (lf 8523849851)) (node (node (lf 46732801187861) (lf 11543273516) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 53332555816989) (lf 3211535)) (node (node (lf 121508719730843) (lf 14362001475) (lf 121508719730843) (lf 121508719730843)) (lf 9298023808193998979228) (lf 1925349) (lf 3277119)) (node (lf 29140078338083) (lf 8560262142083443769540) (lf 8389500973) (lf 3359083))) (node (node (node (lf 112710479126669) (lf 109961363914776) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 65426780905495) (lf 208915598770268)) (node (node (lf 84023517438318590189256710) (lf 109963242962996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167352037526) (lf 123709890978005) (lf 3473689)) (node (node (lf 10671579287) (lf 14227767375) (lf 10671579287) (lf 10671579287)) (lf 11732696716321784971294) (lf 61029808136231) (lf 3342663)) (node (lf 30239321546787) (lf 1679437) (lf 8523735143) (lf 3228023)))) (node (node (node (node (lf 1335431) (lf 10200743943) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 647239) (lf 1007735)) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (lf 4362477613) (lf 136903762043033) (lf 139654890193088)) (node (node (lf 119307280507029) (lf 15302311990) (lf 119307280507029) (lf 119307280507029)) (lf 136901614182553) (lf 69825364451415) (lf 3309863)) (node (node (lf 88521357631641) (lf 123159664394326) (lf 88521357631641) (lf 88521357631641)) (lf 125908377247941) (lf 8121032777) (lf 3539285))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 123709085556937) (lf 7986667575)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 864788446778294416) (lf 6376087635) (lf 3449251)) (node (node (lf 119859250970779) (lf 109964048269376) (lf 119859250970779) (lf 119859250970779)) (lf 103916399599773) (lf 53332555735073) (lf 3391797)) (node (node (lf 2885984291) (lf 138553901154406) (lf 2885984291) (lf 2885984291)) (lf 44535120453641) (lf 7315742763) (lf 3408225))) (node (node (node (lf 110512261177481) (lf 16912449543) (lf 110512261177481) (lf 110512261177481)) (lf 1053937981860438178) (lf 1531274456545656852) (lf 8523833451)) (node (node (lf 117108525703317) (lf 116559775957036) (lf 117108525703317) (lf 117108525703317)) (lf 103366442524836) (lf 53332555767885) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 16643981379) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523358267) (lf 1925283) (lf 3375425)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 130307900350637) (lf 3285391))) (node (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (lf 401455) (lf 12618104419007622332438) (lf 139104060407996)) (node (node (lf 118209782161559) (lf 117659824472116) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 139103053766813) (lf 3244315)) (node (node (lf 35736342749213) (lf 1867855) (lf 35736342749213) (lf 35736342749213)) (lf 12953559217) (lf 13208364209916567142438) (lf 3490121)) (node (lf 56628540153895) (lf 5436448781) (lf 69826438291503) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 11274616839) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 1695943) (lf 1007667)) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (lf 4362477585) (lf 136903762026697) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 139650191573046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150449853405299277976) (lf 105785658228184424395685918) (lf 3457321)) (node (node (lf 88521223381137) (lf 138552827412566) (lf 88521223381137) (lf 88521223381137)) (lf 56630687899719) (lf 136904835916005) (lf 3473751))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 5839167571) (lf 8121139304)) (node (node (lf 29139004465171) (lf 126455112319016) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 104576584825608357357961242) (lf 3178761)) (node (node (lf 10477894764999764770828) (lf 123158187999296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 106115557138589) (lf 1585320401457250336) (lf 3522869)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 12101532530700077023300) (lf 15906726059) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 59926403915789) (lf 990910679573102740) (lf 8255135803)) (node (node (lf 116558702772373) (lf 126455380754476) (lf 116558702772373) (lf 116558702772373)) (lf 1499191) (lf 53332555702301) (lf 3227925)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 8523358255) (lf 130307766132933) (lf 3506497)) (node (lf 99517413499043) (lf 745551) (lf 130307497500845) (lf 3441009))) (node (node (node (lf 647215) (lf 138548666662936) (lf 647215) (lf 647215)) (lf 7449468967) (lf 122060287959190) (lf 8523735135)) (node (node (lf 963870386419851398) (lf 136351522422836) (lf 963870386419851398) (lf 963870386419851398)) (lf 136902151184567) (lf 139103322218653) (lf 3490077)) (node (node (lf 18143888220177) (lf 16644694136) (lf 18143888220177) (lf 18143888220177)) (lf 869298094524989600) (lf 131407277777095) (lf 3244363)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 1144045712696787118) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (lf 127005875314855) (lf 15906513101) (lf 7315529777)) (node (node (lf 1302663) (lf 100066027552796) (lf 1302663) (lf 1302663)) (lf 1071953480082866342) (lf 136903762043093) (lf 17114833089)) (node (node (lf 10330320810210796666888) (lf 12214362166) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184565) (lf 9298167940976811278492) (lf 3277089)) (node (node (lf 53330676293661) (lf 117661971955796) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 1908841) (lf 3211601))) (node (node (node (lf 2483200005) (lf 12080701492) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 5436448841) (lf 8121147479)) (node (node (lf 14026940553) (lf 100066832859176) (lf 14026940553) (lf 14026940553)) (lf 106114751766697) (lf 136904298930329) (lf 3260675)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (lf 103366643761306) (lf 140202699612375) (lf 3375405)) (node (node (lf 106113677861009) (lf 138553498501216) (lf 106113677861009) (lf 106113677861009)) (lf 963883583378350214) (lf 136904835899593) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 15033491552) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 1744981) (lf 16712016057)) (node (node (lf 46730922074117) (lf 100067101294636) (lf 46730922074117) (lf 46730922074117)) (lf 169328347856932) (lf 1810525) (lf 3244301)) (node (node (lf 88521223397517) (lf 139650862661696) (lf 88521223397517) (lf 88521223397517)) (lf 139100905971869) (lf 15101305041) (lf 3522871)) (node (lf 1351717) (lf 114912455614601) (lf 7315742765) (lf 3457383))) (node (node (node (lf 9887797121270329483268) (lf 102264782405656) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6936768500368374268044) (lf 1761367) (lf 208915598884956)) (node (node (lf 47830836387863) (lf 102266661453876) (lf 47830836387863) (lf 47830836387863)) (lf 12349530278) (lf 68725718491165) (lf 3375385)) (node (node (lf 6375596055) (lf 136352864600136) (lf 6375596055) (lf 6375596055)) (lf 8523276335) (lf 61029942616103) (lf 3342661)) (node (lf 125906229502117) (lf 1925325) (lf 7449960551) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 15906611405) (lf 1657385143260282928)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 123709622509721) (lf 16980582625)) (node (node (lf 1261025489527668744) (lf 116560447045686) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115288604825) (lf 69825498701911) (lf 3309861)) (node (node (lf 53330676293649) (lf 136353669906516) (lf 53330676293649) (lf 53330676293649)) (lf 117111747322053) (lf 66527500755017) (lf 3391829))) (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 5436416017) (lf 8523800631)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 864788446912544936) (lf 1794139) (lf 3326211)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665325) (lf 53332690051153) (lf 3522861)) (node (node (lf 8265006124671624741008) (lf 16913301628) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 44535120453701) (lf 1049465172316979368) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 15436144742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 1531274456545771540) (lf 8389615723)) (node (node (lf 46732801122309) (lf 109962706092076) (lf 46732801122309) (lf 46732801122309)) (lf 169328347742228) (lf 68725718605909) (lf 3244303)) (node (node (lf 88521223348365) (lf 15033172035) (lf 88521223348365) (lf 88521223348365)) (lf 4362559543) (lf 1876131) (lf 3309887)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 7315497005) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 12618104422856248672326) (lf 16980484317)) (node (node (lf 84023517546408279781031942) (lf 12080242740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282282134) (lf 123709890977949) (lf 3490073)) (node (node (lf 14966579355) (lf 14228774996) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 65427854647335) (lf 3408201)) (node (lf 56627600613411) (lf 5436448837) (lf 7449927727) (lf 3252619)))) (node (node (node (node (lf 1327238) (lf 10201653272) (lf 1327238) (lf 1327238)) (lf 26940786647049) (lf 778319) (lf 974931)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 123709622493385) (lf 139654889996480)) (node (node (lf 119309428007063) (lf 126456051843126) (lf 119309428007063) (lf 119309428007063)) (lf 7084382990303170461848) (lf 69825364418591) (lf 3375401)) (node (node (lf 106113677910173) (lf 15302574166) (lf 106113677910173) (lf 106113677910173)) (lf 125358017413317) (lf 8121032745) (lf 3359063))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 123709085556881) (lf 113039213253971785714155574)) (node (node (lf 15944596496403) (lf 117659019165736) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 8255168603) (lf 3482023)) (node (node (lf 1286173) (lf 12885549120) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 1585320401457348688) (lf 3424565)) (node (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (lf 57729796874309) (lf 8255299691) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 16912539772) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 121510599237781) (lf 8523833435)) (node (node (lf 117110136316053) (lf 117659287601196) (lf 117110136316053) (lf 117110136316053)) (lf 103366442524820) (lf 68725987057749) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 16912449603) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362526767) (lf 128658297356450) (lf 3408193)) (node (lf 95119098552483) (lf 647245) (lf 139104127639725) (lf 3309935))) (node (node (node (lf 647185) (lf 15302066200) (lf 647185) (lf 647185)) (lf 7449485359) (lf 12618104422856248573974) (lf 2089087)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 123709890928845) (lf 3277083)) (node (node (lf 35736342749209) (lf 1867983) (lf 35736342749209) (lf 35736342749209)) (lf 12953559201) (lf 13208400238713586106406) (lf 3539273)) (node (lf 56628540137507) (lf 6241755205) (lf 110621361574202983892762670) (lf 3277179)))) (node (node (node (node (lf 4630585349) (lf 11275395112) (lf 4630585349) (lf 4630585349)) (lf 10920940888539839889416) (lf 1827023) (lf 679987)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 91880723694654925561987088) (lf 119311307448473) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 105565599039546) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 105785658223678075989245982) (lf 3522857)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 98530627489893313900199942) (lf 128108608659625) (lf 3490135))) (node (node (node (lf 13745036271621) (lf 14228185172) (lf 13745036271621) (lf 13745036271621)) (lf 10994520702001000833058) (lf 6107603027) (lf 991350)) (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 14967087323) (lf 3211529)) (node (node (lf 10478164982626875818004) (lf 15302393920) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139101174472885) (lf 1585320401323032608) (lf 3359031)) (node (lf 1351843) (lf 12101532526851584983048) (lf 16040943787) (lf 3539297))) (node (node (node (lf 900812294652502150) (lf 92369177608216) (lf 900812294652502150) (lf 900812294652502150)) (lf 11068262641749675245580) (lf 120960776315028) (lf 114248139091603012690067514)) (node (node (lf 116560313385109) (lf 136350985551916) (lf 116560313385109) (lf 116560313385109)) (lf 3691307031) (lf 68725987057693) (lf 3211543)) (node (node (lf 270367) (lf 117661166649416) (lf 270367) (lf 270367)) (lf 8523358239) (lf 128108474179749) (lf 3522881)) (node (lf 125906229436579) (lf 876623) (lf 139104127393965) (lf 3457393))) (node (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 909359) (lf 118761685827734) (lf 14093884496544902529118)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 139103053717709) (lf 3522845)) (node (node (lf 35736342732825) (lf 16912449615) (lf 35736342732825) (lf 35736342732825)) (lf 565315) (lf 128108608413863) (lf 3260747)) (node (lf 88859811120685952352403462) (lf 6241755149) (lf 7449976913) (lf 3441021))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (lf 127005875298467) (lf 14832738501) (lf 7047094321)) (node (node (lf 1433735) (lf 102265050841116) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 119311441764505) (lf 17114800353)) (node (node (lf 1261025489527685140) (lf 109963377180726) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973658265) (lf 1826911) (lf 3359011)) (node (node (lf 35736342700049) (lf 123159530176596) (lf 35736342700049) (lf 35736342700049)) (lf 46734143692805) (lf 8121032807) (lf 3244369))) (node (node (node (lf 4630814725) (lf 12214255623) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 6510223437) (lf 8121147447)) (node (node (lf 7674638256168252833928) (lf 102265856147496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 136903761928345) (lf 3285391)) (node (node (lf 50031738707987) (lf 15302344762) (lf 50031738707987) (lf 50031738707987)) (lf 12550750362) (lf 8265145767599913156766) (lf 3391789)) (node (node (lf 123705863905425) (lf 139653010145376) (lf 123705863905425) (lf 123705863905425)) (lf 1035941177416278150) (lf 136904835899561) (lf 3162463))) (node (node (node (lf 40133852274697) (lf 1867783) (lf 40133852274697) (lf 40133852274697)) (lf 129204361732267) (lf 51132995624981) (lf 16711884985)) (node (node (lf 46732801155093) (lf 102266124582956) (lf 46732801155093) (lf 46732801155093)) (lf 169328347856916) (lf 53332555817045) (lf 3326221)) (node (node (lf 103914654638235) (lf 13422362691) (lf 103914654638235) (lf 103914654638235)) (lf 139100905906333) (lf 8302034753247350751392) (lf 3359035)) (node (lf 24741763391523) (lf 119310502109321) (lf 68726792478765) (lf 3506535))) (node (node (node (lf 9887797121271134789636) (lf 105563317338136) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707709976289488486564) (lf 65427317907527) (lf 1711436586065690716)) (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (lf 12349530262) (lf 105180088500219139439820828) (lf 3408153)) (node (node (lf 778271) (lf 138551887888456) (lf 778271) (lf 778271)) (lf 8523276319) (lf 65428391780423) (lf 3211591)) (node (lf 1026915284316102818) (lf 1925339) (lf 8523735147) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (lf 8486322024707295297670) (lf 15906480269) (lf 1657385142991847472)) (node (node (lf 1140957193) (lf 10469629980) (lf 1140957193) (lf 1140957193)) (lf 3288703017) (lf 136903762043081) (lf 16980582593)) (node (node (lf 84122774184073) (lf 117659958689846) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184553) (lf 53332690001951) (lf 3211559)) (node (node (lf 87045020344130017658339344) (lf 138552693194836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125907840344261) (lf 66527500754985) (lf 3424597))) (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 6510223377) (lf 7986798679)) (node (node (lf 1812127763) (lf 11274936360) (lf 1812127763) (lf 1812127763)) (lf 864788446912544912) (lf 6376104027) (lf 3350935)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 53332690051105) (lf 3178801)) (node (node (lf 1335331) (lf 17047519358) (lf 1335331) (lf 1335331)) (lf 40136939708425) (lf 1925227) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 16643981319) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167055019) (lf 1531270608053633044) (lf 8389615707)) (node (node (lf 83418980732527781374738436) (lf 11543371820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447573) (lf 51133398294557) (lf 3260687)) (node (node (lf 121506840682637) (lf 1867843) (lf 121506840682637) (lf 121506840682637)) (lf 4362559535) (lf 1925351) (lf 3326271)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 68726792233005) (lf 3539307))) (node (node (node (lf 112161729937549) (lf 116558433779736) (lf 112161729937549) (lf 112161729937549)) (lf 8707709976289488437388) (lf 12617996332616565440534) (lf 16980484285)) (node (node (lf 100615985504407) (lf 13893009460) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719541) (lf 139103053766869) (lf 3522841)) (node (node (lf 14966579351) (lf 14362001487) (lf 14966579351) (lf 14966579351)) (lf 4362477601) (lf 13208400242012188368966) (lf 3424585)) (node (lf 30239724216359) (lf 6241787981) (lf 8523735087) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 10469212167) (lf 872488965) (lf 872488965)) (lf 57727649128457) (lf 909391) (lf 974899)) (node (node (lf 5435957257) (lf 15302098972) (lf 5435957257) (lf 5435957257)) (lf 4362477609) (lf 136904298930389) (lf 139654621561024)) (node (node (lf 6789122479188201341064) (lf 136351656640566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594008) (lf 105784551419033653416149022) (lf 3408169)) (node (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 125358554316997) (lf 7047028777) (lf 3408215))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 123709085524113) (lf 2039929)) (node (node (lf 29138736029715) (lf 123156577386536) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 6376087579) (lf 3514795)) (node (node (lf 51129505521677) (lf 116561118134336) (lf 51129505521677) (lf 51129505521677)) (lf 139100906021021) (lf 1585320401457348640) (lf 3473717)) (node (node (lf 10699336765825203077155) (lf 138555109113976) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 44535120437257) (lf 7449960491) (lf 3473761))) (node (node (node (lf 756688309946753158) (lf 17046683655) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417261) (lf 119311307415701) (lf 8523833403)) (node (node (lf 117110136348821) (lf 123156845821996) (lf 117110136348821) (lf 117110136348821)) (lf 101167217803412) (lf 53332555767837) (lf 3490065)) (node (node (lf 8117414157133615890572) (lf 17046683715) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362526751) (lf 15638241477) (lf 3440961)) (node (lf 99517145063587) (lf 630851) (lf 139104127590605) (lf 3375473))) (node (node (node (lf 385055) (lf 126454038577176) (lf 385055) (lf 385055)) (lf 385067) (lf 122060287959238) (lf 8523800687)) (node (node (lf 819742003801809030) (lf 15302295604) (lf 819742003801809030) (lf 819742003801809030)) (lf 106115288719529) (lf 123709890928797) (lf 3391773)) (node (node (lf 53328528793625) (lf 15435874383) (lf 53328528793625) (lf 53328528793625)) (lf 12953526433) (lf 108203214782563847118569510) (lf 3162443)) (node (lf 56628540203047) (lf 7315497029) (lf 140203773485231) (lf 3375485)))) (node (node (node (node (lf 1409392645) (lf 11543085063) (lf 1409392645) (lf 1409392645)) (lf 10920940892388331929608) (lf 1958095) (lf 1666398940255895602)) (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524526761) (lf 136903762026649) (lf 3195139)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11585104749883086422042) (lf 123710025195735) (lf 3195179)) (node (node (lf 123705863938201) (lf 15302656096) (lf 123705863938201) (lf 123705863938201)) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 14362001415) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 5704933395) (lf 8121139304)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 14832853147) (lf 3227913)) (node (node (lf 10478164982626875817996) (lf 126456722931776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115557073053) (lf 15101321437) (lf 3408183)) (node (lf 11476983971) (lf 12101532530700077023240) (lf 1925291) (lf 3359079))) (node (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (lf 11068532859376786292772) (lf 118761551593620) (lf 2072701)) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (lf 7986405415) (lf 68725718556749) (lf 3227927)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 8523309111) (lf 1062977070777794724) (lf 3547567)) (node (lf 99517413531813) (lf 876611) (lf 1067481769849749676) (lf 3482023))) (node (node (node (lf 1187975) (lf 92369446043676) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 122060220711062) (lf 17114710238)) (node (node (lf 18143619768341) (lf 139650057355316) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 121510330736797) (lf 3178785)) (node (node (lf 53328528777241) (lf 16913129596) (lf 53328528777241) (lf 53328528777241)) (lf 581699) (lf 16040911047) (lf 3293515)) (node (lf 96218610196643) (lf 7315496973) (lf 7449976881) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11325bfc5a7135d2df6331872f94761842150c2a90542022a14ec29d0e5e01f2374c6e90fde1ed45ae4b7b954a1bb2377c7ef0dd11ae635c86ee8d971b2c03e4b7993a61db25bbca1d02192dd61cd856e96e7035416a4b7181ae0b525b7c18b134d09b6036826c96db16944d746b58d6a1c6a5b5c07d0f061fc43644b6993ca088238cc7ef0e312d9e0f282d896cb03045a44b6381be0b9a5b0c68d134d27964f2871896bf27943b74b5d885214f25adc62712351dee3bd83e0895712ac23e4a1b8e361f7c375478d94361e325acc0f308f92d5e297810696ab07a410d4b5385fe0b9a5a8c18b020d2d3e2498648969b0a5c1b84b4b81e60b9a5a4c17f16892d1e1c18452968b012c0864b438c4626d25a0c0f3167f0bf41734b3d818e113a59dc20105c91df63d286a787c21a9c3be4b3981be2ae2137c06d04dd2cde0f98574826705ac0994b358f761bb2599c9e50dd1069e15b8a04833306640d34b318b2e10a41df4b2f81e60ba231fc6270c7d2cb6016802f05c12cae0f9859104392ca60c58a490cc52c9e06382cc8f2b201c3ca4b25897e04c2591c07d06d62c8636787d30e952c7e310863c8a3f147c23b4b1790322c5a58ec55100292c6e44b8b198a92226258bc9eb112d2c561d184768eef0e243bb87f10ec11a7634e877707c12c4e0798ab883ef07dc0fa89e296231fcc34f4b0f8646130433f4b0d8c96198a585c9ff0cc52c263f787fc939718b42f5858b13952c1e0b684c10a512c1621d847096070ef404b83ba9603031c163861d089d2bfe2cc864095fb1ff43c7c7ef0f1d2bee124832095d7186c3324abb95d22baa556cabb15592be621e84cd08a12bde2f5860895eb17043394af3874611fa3bcc77907c11bee19683228d6f1adc37d46b186e218f43aa86150d621e342274af18c2a18f2577c35f12892b660698ad895db185c31e4ae595ca04ea504ca0906412bae507808a95d309141904ae78b5226aa572c9d70df12b8e06981188b67097413185b30481118e1c88462939f16ac4e74ae1896e12c429c4adf89aa14f256eca19089d2b6e19b832295b3140422e42cb94320b2a56bc1d9045d2b562d288b895a7161c568c8b9159f152445d4acd86862b2e0ed82d89593188c31288bb074622d2563c9eb11711bde3fd86f6958b18ec2c38ac3950e21d2560c1c100292afe312863c957b077c5344a3d859a1cce51e873295772a741e883d3071e10e21cbc39707992ae61d1847c83ab075400a4a3d8d6228f255bc6270c792ad62718ab38ca21992558c6190cc92ab65568400853f098c54d866283ff126c32441d583aa0a7c0ff822c955f20bc4f5893c955b0f4c1e8838d08712aae15a82c8835306a4252811e9553080400a4aa7806e0052552c7bb10012a8e00a8aa184020ba254fc6b50e6d2a7620c841b07a51bf635c86fc95371ffc395c7df0e55208641089eb11b10a8e151808a953323dc41289ea952f075c1694a958d621ecc29e4a93860e2a4625386e38b561922355c6ab0dc52a3e253864888030f4c1e88401072d28fe26b8a3e8d671acc3da4a8d89ba050a545c43b089d2a262538a74950f152443b4a858a4211ea541c54911f11bc63f986f08e4f1fec3934a7f94fe1cd2540c851002929fe3f78728947f14f451f878c94fb131422e4a7b83be0b5a53cc825002929de45c881d13d529d62d2864894e7274c3aa4a719042005238fc7f30e3d29be43a8a6d902a27aa535c33905a529a61a182d293ef27dc37b4a678bb219ca532c4a7093a2632531c5870c75298641e896d0115297e4178014905720ac00a48e791ce23f434788fa94bb261c4c886871319296e25384911331287e2e88a1e94b319f440287b094af101c1ca4a558bda1794529c07d07c21b2c3f9877894a30f9c2824a4f8eba0dc2526c38308bd292e27b845c949327cc1b847b98f761ee22aec6430aba117a523c30b148b127c3244a438a6e29063fc8a3f8ff61eca51ec75506e128ee4f887d89473182c33e8a37900a1f5a51ac1e505a51f0e3f787c28e8b1ae43a24a3389ae061429b4a3193d20b5a402c807100928be0e18014945b1efc2b84a2b82d603da514c12f0985289e0be8370944b08141724a23901628863f78798943f175c1f444ed89f213b41f4473b8d721cea50ec73314371fec37347e58c3e19943f288070fed28664fe8738942f076400a4a1589c619920d3c1a70115284e3f2861e942301f402786c90fe21aea507c12d0645283606b82d894170cbc16c4a09849200523b5c06904dd1b4e3b586af80fa1abc3694a0789ba14da502c1cd0589083e0df820e94071d0435a87c50ae12806249895c93ff275c3fe49fd8d6e1e424fdc2b7058d27e627584f507d127de3fd875493eb19944f9c75513e31fec3fc49ef83b600524f6c8070f7d1cf6403873c93d7153400a49e983ba00524f3c1bd0aa927963f7875693c7004403e869f0fe61b2a351c0110d431a8c35049e1856e0b124efc2b50589277615a82c68ebb1ae43ae49db8ff61e324ecc01107c21a843f6877a93af1acc39a49d58ca2198a356c0110d5e1ab24e9c7fb0e651cbe36487f10e5d27460eb8014939f0c2432449cd837600524e5c1f30ae1272631980e708e5271e279850307d1136e21384db0a79271626585090a6d270e2c3891493830e4422c49bf8b0e26a24dec34d1255) (q (ReplayFast.packedGroup 6 0x165c2148b450782112429e4b658aa21d42374c17f09ae1ba45b24c67978e14da632c04b1661318e34788a898bb1a3c346893a95df2bbc4a089b712561a141af89b895df317457789430d120d7c4dd4c618b4a26b2577c68f0d022bba62fc5a51279317648e868f1259316e060868f0d1a24cc49d84d702fe1ba45a44c598e321f6a62bc4130da60e82628c59f0b4a26a24dec9bd069a0d644968681125d307e599810c982722bc45589e2907b05ac07d4819929a25c442189e2900f0a2c2e18a528ed70ccc3b547fb8d5e1eba3fac41b0f4e278a3f9c2a5183d1fc615c82bb0d451fbe335866309a21394326877a8fdb09243e947eb8c6631423f4c84500291f9e42a80148fbf205400a47dd905200523e9c83d00291f3e42080148f9b206400a47cb909200523e2c85900291eee40e80148f5b20d400a47ab90720fa23d3c83700291e8e01480148ea300e400a441b90620052107c037041d0ea620d83a8874b106c1d243a788360e9a1d0c41307410e7e209839e873b104c1ce43a186fe0e821cfc37f073d0e761bf839c8e9f1d443a746c78ea21b1a1f0c7ad07c101f63d6807c80231eb400847a18f5a1eaa352c7d30d4918d63f686348e231fb4388470b8fda1c2a36fc7ed0dbd1b6e3f686da8ed31fb43b447798fe61de234fc7f30d3d1b0e3f986c28d931fc4364475f8fe21e9a38ec75f0e391cb63af872c8edf1fbc3b746d98ff61b6236ac7fb0da91b463dd86d08d9b1eec366479d8f761e723b9c7bb0ee5027e3ef809e8eff1f7c3ee47718fbe1f12383c7df0ee116e640385b88977201c25d41b7900e06da058c807016119763fa865c8c6b1fac31a461f8fd2187a36cc7e70c3d16e63e585b88daf1f3c2dc46d58f9a16e225dc7a109751b463d184ba87c31dfc1f041b78e0e06da058c6d90161027e36a809e8d9b1b5c04f407d8da201f2364c6c900f91aa6366807c80231aa400846a58d4a0042508c2f114490da614b83688bf300ac50844ed916213b22fac48f157106a618881a883fb00bc0fe41f9805e07e2074c02d01d107ee01781fa87130df41c44529882e17d228ec4150a39145e20a85168a33105428c438b86fa0e2a027c02b009d0136015804c874300c41d0439f80620e7a1cec031073910c620884308a37105428d40ed805a03b2075c02d01d5106620c8c1280b700cc02d40578066015a02cc03300b110e620c843881f300d407c40fb806a03ea07bc03501ed083e13f820e841b00dc106441f883e17e2105c0370415107620e85288bf7107c2fd4527883a149a02ec03300b92f161408bc498ab05245924b07883a2c1a515c0351455314e5c7866498a310ec07384708d9f1b3c03e4b1180222c4436e4c1b89c6306a627c4d50cc9313615d82b9039e1a8a625c0c713f5312617b837a8d3f1a7c0084c478c1218442f3829914a51d1e55b89108e13201c3a3469b8022074c34d87f10e1131162468a84988703740ab4c4182520c7a61fc9fb187b1cc4509c8071425174e2ed85d307d11a8609480110d421bca61dc4370a8d30e62838476986f03d41734b8997120b1a61ac665186727fc1664c318a4219fa5e9c2fd17a530be5c08664985b20bc5f547bf900e1efc2b74b0981e611e2171c035006e0b8a39acb090e6930ae01b803505d930a607782e894c7188c5314abb86662aea613c3331411145628a851314a530962838c238bc619fa37fc6ff00f9308629a83ad08d9307e186837a8dff1b243f886fe983b07842af4c1b81962f2260cc5951169305e0f985eb0aed2c8632586648eef1ddc1f0436985120a641b48b2100f91b3e3e986ce982b16543204c13880610e25adc62116b52c265848ab298230e0c2108399079d303e492892f0a1a248a516c807145930361998c06981712fc1914c098706157a603c24b064130161c180b308a1300e2a488b8980310ec2264bff92262ff62a4891497f7213400a4bf981e6046a5fbc549135d2fd625e847697e7152443a4b438c422d0a5f8c54912790bae06f82ea85f30be45a54bef839a22e25f6c0370072160a2ccc2b5140913b6276887e85570aac2cc858d11750aae456858f12c50a8e15582a297d72aa41724be981e6047a5f3cbcb12792a9655b890e8f231e44552866a97cb199430c844a97c72adc4894be1887611ca5efc2e717bb00d400a4bdb8a92244a5ecc4290c212f5e2ca863a97ab15244d04bd385ca080c04580ef05cd2f464d08bcf8a92267a5e6c6170c2a2ee25e4cbc9058d2f2e2a4893e95db2bb431e82c70c262f2639a8b090cc92f1e06f850708f52f162de825297871104284846c80d301a40cd815697831fc434d80108ec71fb43b14bbf81c2042235fc7ed0d7d1e6629b86b38d661e625dec9b50c62246a54ac99d0c66246a3fcca950ff12eee4f6871497730b1c5dbca1908992ed626e86648f031e041f04bb3818e2e9a5d8c32d05b12ebe0f482ec975b0bd41734bab82162ea65998370974f1bb40864ba5856a0b825d1c9af0a9226d2376c6ed0f761ce4163422785ce089c1764ba190b227ac4d74b9f890611725cec4f7092a116a5cdc42b077d2e6610182e4972f02cc0864b9597222bf43324b93894e16ac02a83d0972313542264b8f8c3211325c6c34105a52e2e1648b898c3a11325c3c50708fd2e163ca8714953f2c9c38dca9f0e352e0e3348b8195fa) (ReplayFast.packedGroup 6 0x29ae0f28a6a9a631b2c697c1c90d3d30de61b899e9a5b215c4ab8a529a57210c4a68a529a530a54693c18706e1349644a834111ad30de2a687e88efb0dec61b82a089cf1df42734d2386be1f12690c4df0b92198268fc1e51a3b07745384d1b87020df42254d19965a209a68bc411082e182268ac88719be294a689c8cf103e232c5294cdd92e6253c4238a528893112466e8ad395a61902688c1870a61343e14988a09a1b17942b74d0b830e1aa2684c91d0215196e30c86590cb60fd43c04d07844206c410f4d0583160dc2653cca705a5247648e821e85df0bbc1724b6b96d610c24bfc97f07d1340e2a4898a9a0310842a3496d92da0fa267fca8311ed05ee022817b021933f63f8877a99f70bbc1694cf98d46330a67bc045030e043267ac13501b533ce0dc82e499e3076c13783e88bd31a7c35186cb0bd21dea677c4c70a6d33b6016802b021533ae0e282d899d3104420b860e87db0fbc1f6845299cf1ee429d4ce582c6041a671c411082a14ea670c03f004e088266cc42709a614d21fac44d07ea113a387c0270d3e1c3a28bccd90a2d337e1c0837d089d337660a844898df31bc4704cdb82ea05940834cd9887a12bc22646cd83121b3225dc43d098e142c25d4b11962203b266bc6c90d961d8434f843f089a113c1fa838899ab105c20a867c99a70e0450946cd808a0a6421786cc99a310fc5094449889222fc66888bc916322c41f440a587a20f2c052805699a3229c34788a90d020d4c46044498892333a634c297031631a41b84ccf935a15343f34ccd89422bba665c8df03b61f9a664c1b90fcd329e0ee87e697b3165c5ec41fd8e2207f2224c44918b932962838c978bd618a433e4c67887a131c2264a398b1617ac51c4c5d968e26aa62dc48908ed3046315899896df17443394b478a9a2a02473c6831345112622488e6937b29cc16249299316247e2a4898891cf24843478681126e0d4c4c84449937a329422488e6923b07a4463c0df05d922260e688d8910f00b401581088a631ccc4fd44498d1e112448185311239195e653847c8a631a3c298828f11920adc49e8c5d0d1e231c48f8889087605fc44389388a63320c62e868f018e14c4322893d0b0a16942cd8933127e012c21485eb0c1e1f8c38e86b9043e0424175c1e905d514c6347893d056e3174641868f0a6224e421d862b0a1a195c48f88c9034e2ecc39887390076012c3ca89fd0f7224cc2368b3d182214ea48fcc5d0d1e231c4448c7d143232c232bcc5d190618ac21d82b70cae1a3c0bf8889118e232461e81a6918f0d1c5334531856e320c32b8c5d0d1e24d4498882d018e14c444388c9034e2ecc3988737008a20143bf8549127e162c2f586290c1619f41b085c5192d221e62e868f018e299c1a38c7d11121ce462d84d7166a1ee42478c67020d14c615b8c830cae317434782c717961cdc3bf8731100a162c2f586290c1e14c433e44498d021a34063829716de2494497818b052e221c49385850b4a166c48f89290bd61122443c0c7052e062c463892714ce17641a38a3d06e2221c0e2875509ae157c4ed8b46918f231c663c1cd1479331628880ec99870d6c1ae86a896df27ec4e9875506e20d4c5b74cc18b4a23da65fc5eb073618bc3e4856e997b1c7435c8c0e9977175c2e888ef91de0fa2607c221043e07140f482d705d202cc06f810894d3062c0be88949217242c1f4492383d20b92473c6810d1a1a3c4de8ca511ce240448e88e5124a24bc14b818b14d2248c607862b19760d141b888870eb6135c3dc853699770bd416a80b316c610ec5a88471195b1e543724a698d1e2474346892503160bd414b8681125e29a4494858b0bd6112448f8cb3124d328e0dc820c889310a430787e30fb61f8435c844894d30bd417282071055239e34789bd194a328c4818c5d1906239c32b82f5195a24fc31485eb14d224e4286867d101e1e7465acb63160929a63478a691279329e07a841d08ed29a6641868f127e17ac2c582f518ba32cc4998429196a32bc534834511922224147817f09ae329c3074cb98f721f8265ac1dd14bd32c606084d7089932b63478bf0994732946568cb105ea32e4651829719620bd4340868d06a60b944d389b503d2062c2c58cb499731a042a48353135d32de17a8648994707146518cae996b086c35a875906e132ce2d2848f0c9132c6340835311fd31a63ad87b90eae1dbc3778c68995f0bd41694cad8d020d4c48d4a238cfa288c2364cab898e134c3c04ca98856108c6474ca78fc21ee429e4ca590ca1a3c340886706a621f2651c2d719430d1406d4c9f87060e641dd4c9d891e2bbe2cf8648937b26f45774c9b8a9226ca64cc6a90ed20e7a5abc0e708761cc439c8795166a27f45ab4b318ede1f6a595c0c705921cdc35a804b1656031c16487390e6e2cd43b986b5191a012c2cb8b45043a2cc40bb81ef18ad2d5e3f58b570899325e2e68c8e992b26c4649c5491355324653389aa991f142c2888a52991b01140c4810c9917012c2cb8220991315244d84acd959a2a02643c43f01c202c2642c43f0899320e3478681128932066388b3098ff134c29e4c7d818e0b1a63dc9b318f315244d64c7796be0f0263ac7e718e7076c1694c718e0e1baa637c6730bb226ba636c42714a531ae0088723047d11263b787b9089131a60c584498096))) (q (q (ReplayFast.packedGroup 6 0x8043f34e8189421a52403c4d50895199e2f5898a824b0a6c09e8667024a201a73fc5ab00aa08ca495c38106fa1142300cc6d0c0216e219ec331067a24ac1a989409cfb062c5a2416b82d603e273dc0c30082043273cc05b023d39de2be83a69ceb1ce44eb89fd0ffa314a600c4e31801028e11580a3045d39ce06580bf10dd39c626e8a429cdf192c5da4e6d806a2c72735c6190cf936c61cd862b0a1a36c250fc97b143d39a63d580149c8b39141704e6786822832732c4cb0a1614da731c4290a693986079848708f92bb626e80bf15d938a62688e289cbf0e8c2488b589cbb0bf4077811e9cb709cc29e8537013a059c35444b1828612c40954e59840a0bf41724e5781760b1a72ac6230b1f163c31d47f98ff219aa729c4850c913946242845c9c9b0d5c72684c909b2380a727c64d0b8e198a726c6650cd6193c4034e4b8f521472558c9f113b613545588b909c93030c05b869e9c8f0a6c403c5c9100d278e3098e1483df132426c877883d707bc0f589e29c8b084c0844e15858e38543324e1d89ee27023a0c63101ce0e6c70e84730c3a0b843a085749c3b18c470e879a9c87062c720c4d50a6d38fe6bc86ca9c7b12146eb4e3b897a107271cc0b9018a1a7a71bc4cd14a5292e06b8a4a9c6b034c22d4e338b560c4c5474e3186262d3a70dc64f1786386c3324b8d83be2e32717c5a70c9138b62d086489c570674069811a9c53193c3324e2789b238962e4866a87f7199433183fb09921dea711c6110e5e2df43f184c909b219343ae8e209477192c3308a3b15ed38861b8835706aa06345294e1f8b3619226e3c2951b8d38763b885749c3727c43cb46b38d6614d270cc50f0a12294a70bc28f0e5d2dde05f817d16ee0b3270ac0b314f9384e4e98e11859a0b1406187f09c1f1b2c354869f0fe202dc163472f8e5e19aa706c5cb0cd5382e26a8bb7818e2edc40187fd0e761e3c5c44bb7818e2bac3328c7d0c322eda511c4410a2618ac2f5839b144538262c585ed0c1d381e6fb85349c0b16ac0ff4e018b863802701c28b100e294c700c64d0cc537fe2f785e714a537f61668c4d058d37ee21d8b9589aa2e526fcc43b018e2e42521ca430cc937de52086649beb10a42c48af69be716842c14db39b661eca6f8c48f0dc537be1c283ba9a772c343328d210b86133469d4a9f953e3662598c049085a37b4598860e815302a40744ded8b120e6c1df4deb8cc2290429a46b38d6611b26f4c3e3097a35f26f3c18b16993796661821f1a0e07f26f1c30b151d378606a82d69bbf17ac6b64cfb867233ea6eec20705d9376e6cd84749bb310a429d4dd788fa11dc0b780f69bab17ac2b74dd38752123c1d34dd18d921b040314dcf85360dc26e2c6531b89373621d846c9b9714ec6e4ca4f0f79371e0c683709b8b19545294dc3873215ba6e0c9ed1b7d31b62178c6c9b7f248c2b84dbd84ee2c8a5a4c0bf169136ee1cc84749b7302fc376c6ed020d2d5e15a8b569b6f10a42cb860e9b6b0614065837114e729cc1634db393b611326d8c56f0f8e1f0c3ce880b08da18646b24b57818e2d5c63e4daf93b61e5a6d6ca7318f936ae4e98c7c9b530e0c22c4b558d6a2d523c6c17d089a1e340834da781be040a65cc4d70852061465c4da583ba0b4a6d1c18b052e012c2148597021a1bac377877f0f6a183c33d853a9b4311c465681069407162c0f985eb14060b826cfc2f1167536760bf810688af157c22b86489b371e743e34cb98a7a32e430847b785ea19c416a47078e0e1eda6ccc2971915295e52b845c9b2f0f8c1ca4b6996d20dc26cac9010ca2246250cca19058d364e0b881209767062c5d94d478c221dfc3ac4b818182138c5c08ab49193351c4644d91890a11da6c7c30918c1363634f87670739307e0618a3d06e2006c60f4d8984fe362256ec0c315ba043437389d313b60b240138b3c95bb006c00e8adc9b172bec3f34d89837e094a374c6e9117e169c4d64c6183be0cb416943b38ea61d5c3ac89ed0dde1dfc2b7810d0766183a580c9d313b62c02374c6e90d22250c6c48c6112cd36266ac86ef1b0f1d5c5134d8585f60b9a698c1cf1a612b7656e82c882c304f40a1816100ca1b0c36546d38ae215bc0f886d28dd326b44d285a50b4e259c37488be8da71b4c1ce4d838506107a6c0c0d308b935fe2bb87418ee21d026bec39508b135ee17982e881cb039407189e29af30af415f869e9aef0e4422f4d758f321faa6b9ca490cd535c63c9873b18f935be33e8a370c1135b65868d6b9476182a57ec66515fa30026b4c6ef0f69359e1a08caf03b61f4a6b2c62b0a1a19f26b1c6631ac328ec3044d5f8cc627fc1624d5d88a6319c1c28a529ab71e340844d59818205f45a24d43887a13346a186649aaf172c1478b7c9aab16942508cb694b3296429a4d538d2226826a8c2f505ad353e208841319d22cc41df4d478682351a513c297144d3536217818915bd2956308860b085e109c52a4d4b89aa35126a4c4d5087618ac2868b9108e203fc29b4d47995e076c52f4d458ca2062c14b8a490cc9350e3fe878f089534ae4b88d2a9a83152469fc54d17f534f621f844e9a7734a469a41c7838e097269bc9130a9a1f7213dcd3712e509d613d8275043534e6218860e82b7056c0844d378a9a1e9a69ac35b06ba294a699c04b071120ae493854d1055) (ReplayFast.packedGroup 6 0x3eb41634faf83160a5c7d44fad8e721ee47d5c6790a6d3ea630b89bd937a0dc2231c49b08c53e9e4c6889b0a0226da7d2c53707de14ea7d1c55109062f7455c4fa18b420c4c5224f9f85fe19227cec58907361efa7cdc01d0bf13e261a28f889f330e0c1cd8eea9f2f06346e747f3833a1fca7cac2f705c928ee214858909aa28ea7c9c4931c5d3dfe1498f7e9f23126c6bb4f8f873611b223cc49308f13e360d882e0847f08fc18f4f8b8b921b36272866a83d707ac170405f80be1b32793cf2705993e260688f709f0f062c7c2c2971b9337246ec4f839c7e1dea2aec0d50616291c2ae82d69f0317ac2c5828f1eff172c6b64f7d8b3e328a7bdc4291b9214f2105c1bf04153de61448db69eef0fec05b8e3e9eeb17347b349758c961f5c3ec880513e219f42578664907320e44f58974989b31345934f73839a0b327b8c2f305a93dbe24084769edb07945d84a0b81ae282a7b5c18d0d5d3da65b1810698c30bc463042278076042c06f82269ecf0a340e6825e9ecb0c141694f5d9ec23d727b1c4f314513d8619b81c306413d7e24988748c0b26a4302899e9ebb15344d64f5b89aa35ca7acc309152d3d5e4c480c710e93d5659981029437012c10f8a1b021104461038ddd02220b925c5c0c709aa198440187fd0e761e3c5c54a1d943a041a7a9c62b11e53d4617d82e4965f0c045974f4f9a3602f434f4f4d818e21e20fec1fd19853d2e14b88a29e930a5c45b4f479e7622e27a2c93b12662514767893e9ccf076c7334f2b916e22b445a8f2b11753d0e4898f4186b224f279fc8b90b1626a279ec33315f53cee2cb89609e7302fc0be8a3c9e6f237434388e09e6b184c3314f3390ae1a1c4214f31928a1a1c49d4f2f92361a1c4884f2d90e61a1c43e4b9b80922e6a795cecf1181392678981091c921b2a794c9d313e22bac1634a5187ca2942793c0c90fe13c9624d89c09e47031c2264c8581723212144c29905122ab2790c5fd0bde14f429a818915593c7e32a850b0cfa17f429a4f1d96de19cc2eb890a9e3707443f84f19859a275c3fe8b0c9e2f0e9c23e4f15922607743ee4f13831201140854f118e3a0882787c9db17153c360e187dc9e1706ec3ee4f09825e0c8a2ddc5bb06413c1e36786e101d93c164d78f0386b2244a517c47d1b2200d45838a2f064d3c0626c866a8fdb1fb41904eff8992294a57ec4e315f93bf617a8efb85c62c7272dc0d11d4538fe0e781c90d451bfe37f81909c07259c63489a512321a1c1ac89ba88030d3448c405780ae10026aec2ff117d32fe26b80cb08762ee2092c65102492cc62c48cbe8f1b03043c6439f85322cc215fc0b9057d0ace26a864b0cca1fdc4028d650f2a10ec315850d08da1ff43c7844b10021ee4610827d160a058c20b802d0a6e14d404d86a90ed217ac1cf42ad855a020c1594d178536380a1d9c5890765335e66f8cd6988f345c623460188221802495c92b1ab929566748a548bd3105c2f44b2b856a2caa70ccce31cb52cc62cb8b309c1300ac71f4ca9882a32a26ffc4171bfd31b62088c6c99e3105470c41eb805e07aa501c62d1405039601680e4947318a451c4515882a1452647c34119e11fd63d187f4955b10546474a9d953a2ab23dfc62f0f7d288e32a8a229b170ccc6c54d2d930234b2609c81b1825350e1448e08990f193c6a142bf857e321a77cc2ff1c593bde17f8a249cff0c4c73f44bb8caa12ea62bc03118ad3bd606b87d291a323441f4497b92f60fa273bc0371ced374e01c8dd2875300e41d443a780720e9a779c371069e06343544ef1837e0832777c58b052e086a71fc045007e38fa3c6c4e30f191c6e38d82c49b2700ec6c94eed82e2046a6cec0e71b393bae214858907753b9e0f98ee69dd327fc33540fb8102014407d811e9d9b172c7664ee78b221d024c1c98307d13b964758ecf11e518164b08ecf1329180630286009dc73b8448d8b571be22672770c2ff1dbf2cec3e24da785d202cc6d34edd813602643064edb84022a0276cc55708b1365e2a788b0993f0eac2428d97193e11626cbc4850cae365c22c4ed7806a00e423e426996761f2a12ac25504d10e9601c83a49dab2cec5fd41d983b22fea769ce53090a169c2d083a71da336446f486569d9f16242f58db09d9b27c4335466993e219a2763c3e50729028e0518ec6885710ac0c6853c9d9710ac29d4ec996761f7a763c059045d3b166cf87ca8c3f11cc3ce861e9d872a5c3f34ddb8c620e6c0738ddb0add3afe2148ebe9d83224c19f88d48ff313740c287f897cb276c4f88be494af295c22f4ebf82fe13743fc4ebd8456028c1574ebb8c5e18642ba8d9b08e53ae60b582e69d6f0a9c3b54eb585ca2aa601b8aa89d67072c3514eb18b962c32202c40508713abe2e085cb10be307443a4db3830a135c6d94ead89aa143432587fd0f6a202c33085350bfa3592755c0b305ad3aa66b388d29d0f3a1c1724ea7855e08ca752c1d714e13a8e19782d48f230304271879108993a861988e9f86a620aa74ec33106453a6e442834505a63a660eb87dc9d073a0c1724e97807608ca74acdf1121d3a4e74882931906250a748c8df0d022382747c9370526234a746c93f0526236a745c93d052623626d7c50d1bf236bc5824e898f2a2c126d9cdb30a6d3a1e10087ce9d0b0b4c16b832f01b53a0674086489d07)) (q (ReplayFast.packedGroup 6 0x36b449b4c41988222dc7bbc8bf1c1622ca620c6130c2e1ccc421894d12e2261c4d28f4918fa306c4eb88950eae1ff469483710cc619947008d2102ba172c2668a5311ae0d3c4158f3d178d1cce309861703161ccc705829712d620ec4a48b291a0a3ea42e1875513a627c47bb82c68e67263c14b8732949b191c4e386890d02085430b8c4111523cc44a1893d1f7e0b1c4f180b30ffa35dc3b78933009610a42cb8a4d07813efe4e386890d02250c3098215127a3cc4323873913ae1dcc3fe8665098a3c94499804b0852165c6d4cda9078131067df8c4111713f0679e87ba9883271c3438fbf116e062c34088bf103622ac457868901fa0b0c18a82db0c8e085430986171f820b1c1628fc513c602cc06180bf016e0a6c14587f7100235dc38487b9115a10a46ec853d02ce12bc70786cb164606cc3788c409f83062c40d88ab115e184c39c89d70f721d5c3fe83710cc619942e484c509923c9468b88ad02ce37627dfc9c70d0e3efc61b49e38c2e278a7dfc9c70d1203f416183150d023f044d68fbf1f87184c30b82c7058a030c05b81c912e6211c4a786a31f853f0616d89c70c8e1a0430b8fbf058e0b1405980c3016e07246bb8fc1052e3f1630b86131a0a38543aa4fc3852e2ca468285c30eaa27c41fd4fc18316214c4aa89670d4a0a5c02586e117563e1c234816501d93efe0c589d7169b1d5c5a64ba3933a18bc5d14fbd868e140433984590bba0e527ddc91b0c622e8a539c21514e625125dac6131769155e24584f708b2155c4d74fb99c0234527dbcf3d0f893ebe27b8e1c938f08545d048399072271a151c8390545174e41c85d293f320e44fc4c8f9072323a3bec8390ef90a8641c82a087d320e41f44bd390722f4a0ccc83903312aee41c8aba811720e40454fab84ae085430b868d134e062c14b8a7306e2227c3aa834718de274c2808c7d13213de610a8bf69e43240c318893e9cdb2214318889898c7240c319893898172464319899a978f30ac00a4b1b981639a2517c0c716a1085610a8faa8bab041c5e38dd8842b2ffc517862b0c5208544cb84850916262c4d080c7163617544d94b1b8c2a184c5ca45d58c520854517862b132e122c4d084851316185c347893f03160d4c6ad8b1b1056236c26284d7066a19cc44c8a670baa3cf42aa4215945e08543158c6309163bdc45a4c639dee318c51782150c56185430988b5116e22fc24288b31b5b031c5ca4c639dee085445b8215145e18ac45a84851166318c10a861703162c6c1a98d5b098a135c45388a1117221fc19b8a669ab70a4c399c73318f931c614085fa945f28bc5ffc62d0c522ffa517c629042a31c45174d538b42394a638c21518e2327e2d0859b117131c610a8f9f18052f9e1d18dd696f30bfc7024a2f917626a417f8e2e842b18845e78d5b0c5226a46ad862d1226084407e8d531ab62f9c10a893d18e23ebc1d58f470cea1a4417d8e53108e253c4cf8a2f085220ac73685c90b862de42628ab30ffe20043bf87b90a6a3c847bc4b798c5619d464f8b791b593ebe3168faf120e0e8c71e4faf85f632744b04c718c56356c4ca4c6598e231925f3cbe71ab63792517c4851ea215f45174d5b8c5218846ad8c889cdb10a430986771ac5387624189c09ab708543148bcb1aa618ac31486751ab61a4417d8549132e12147298cb3074e364432b84bd1db1356e314862d0c56354c6ad80fd0c26185c48a890f090a1a444888e3d07320e8c4838c650eea1db439d8e1593e238526adcd5b05f61a3c48c4d5b9cda166c729868f1335354e315862d0c523eac5f38e1d132e24544c582fb135232cc6a989631ab639b634789b29c3b247c2a48e1d17ce3eac348899e9c3b031c30b82c7018e2f9c7d586150e7227f45c88de58d1e26b25f3c2150c522f9a6adc4d500962d8c6ad4c91898a324269dcf3d150131ee1038a80842b188410a8bcf8c52325210ac2150c5618a470e83ab179e265c4d083a7091611f401a89eb0c5226a25e7cbcf0a9234ec31580fd18f6275c6d684f71f5d31ee70e83ab1e76012c63d862b0c5a18a407e87570ffa0d6c6948b21098a36b439b86b512e6211c14b8de483fb07f410f4bcf842a2f3a69dce6d12e6211c4a78d3b131139b62a4862912ee25444258fb69c3b085431586291cda25dc4a8884b132e26844b18e1d1f6f34ec4c54e1d891629cc4d48e1d113139b63158fb5042a2f3c63d86171cda2564419894714e6223469d895b09ee394405982c70f5a275c3fe8353161a20ac2e58f3d119934ee63d86130c2e31f44eb87570ffa34ea736ce6d0be931ee3148c7b042a18a47d58fb70d1a26827dbc2150d1a2f3a7dac54913293ece3148c889f6326dc4d2848b13353ebe53988968e37185c38d822094e7185c05f8a73144d356e30a80c71ab63c8a7d6c0df175536b630b8fad058d24a659084c51e4908560c5862b0c5203f430b89291b5a08547d583710eaa274c16380b31f613eae3148621192908566d689291f5e18ac314862101fa08547d580b3192a3ec67d68549132e39444c54fad81663d5c72889949f57062c30b8ba69b5b3ebc30b8dad042a2eca6d6c6171b5a341258dc18b0c2a3eaa494c18b0c2a131458d89291f573c8c3c787b51f552c6e0c58617017e3eb2494c18b098a3ec43148c7b1252140458d4fb18c2619e633c8a429f5b) (ReplayFast.packedGroup 6 0x18cc2ab8f31043a297463e89d70eae1ff433284df099a049c34388b71c0234a41aa83571a55049e4d389b5133a122c093421d9e5e18c47bb821c8aaf1a4434489a6843b087434389a1097b387c4cf421d824e26d20ffc17703fe1a2410e8e0b0cbe3fd210ec1ff0d1205dc0588539043a22943188633117622d464f8e52843b08744818c630c62394c49f859b1279087614b86130c2e34143aa89d313e20b1c7e18665016615242628e511fad07fe05882151f7505de0588539042a05dc3408689128622fc6058fe3193a380c7f784851c3e26b20bbc215016226ec48d8c830c6226d42a48f04824f387c4d740b18c6e085430b81ff16da049c0bb86890d0e3cc445b895f12e23d242cb804b0162087452e40b192be165c4cf82db0a7212f4321859b074e3f2c23e8e1501be1d5438b87d9016112f67298a4c82ef049c5b681ff0a72085430b89811182269c4b4869100962514539889f052e165c4d78177132208760638c7d19c22eda0bbc4970c92387c4da862f0aae2672093cb6d1c1612f43448b6d03fe14e409386430cae24dc4998935126222a4416804b085224f470f83a7127e3f1c23e821d01be072470a86e70fb2042c6a181771c91195e32f818b0e66195c64f88ad074e3f3c5cacd910a0e38543d98dd88caf197c7ea8732824f12f43448539024e24dc729893d0a923f1a093cb6d03fe049c45c853916da197c3998e530a923f3a093c5390cbe1ccc729818b0a56184c09382971a0a15245948fa90eae11ac2e081c50ede012c2cb84291882157a25ecb6d03fe085446084bd1c16264225ec21512d2012c2958b950b0a190c21489af0a920e9c4da862f133a364432b8e15097a1db46d44c4187060f025d1c62f13392e5610a85391ca62e8a5b6c1ff042a2d845b686810d12250c45f896703160a5c0258f870a0e2e544cd8733090a3eb423d4b95809611a42338c6502152db610a81ff118226ec4b48c830096165c7f38fab1d2107fe29c8215172a07fc2228b610cbe2db4344868718823cc25b6cb610cbe269c3488b6d1d012d867f98b61137507fe31b821514ba07fc2d28ff11fef1a1c4cf4ff38d021a1c4d24b958c2a184c7f980c7172a3fcc2228ff70d021a2439989429fef085430b88c11376320c0c58d5b1f5623827f9c5391fe63fdc32185a51fe21a2449e865f0e6638543aa8d05052e22e27fbc65f0a7208540ff89910d123fd639989369fe708547f781ff0b4a3fc434089ac9fe308544d74fef93221a044c74fed8c62258a7dfcfbf1f8a3fae2a48fd28c6b18d43544fe9934218c44884773852634122b6cbaf043108762c88617058a1ce439b87730d6a0efc2b6821c9fcf0734146871a99c32e9c39c873713ae137c266818702ea2cd44fe86b50ffa38046704fe5931618bc4c24fe3936618c448c45d18ba2175c1f44fe1921a18c44c54fdf8c2e31f44eb87570e722cd4063861503162ecc5a88add1f2e0dc4699c16304e617e2670c0c70c2a2cf466f8d1519c21a7413c87611a66087a7eec63111493f6e4d4863112253f6623e803513d53f5e7df8fc49f8f24e4317893e84ab1dac12a4765912618bc44c446b92c618bc4ae43bd9f7e15247e241279e76049c0c5899e824f184c14b8847129e25844ca83711f52012c3aa8757039e07247e38bab13e21dbc05b846b0cc61ab41de85c90eca0e2a058c2150c2a185c14b8fd5108625344b8895f1342012c38d81cf03920dc4694821f02ea09e459185691c1e2064307860b0e6202dc05883f10b86049c5294e158c26185c70a4fd5852e184c30b8d050eaa38564e98e149fa7244c31989949fa3036422f4fcf917618bc45a4fcb934218bc4c94fc9932a18bc4d44fc78c2e25840258ba69f7f18c47df4fc5922a18cc4cb4be797ce266a7dfc62f121d3dde2428497132618cc4884be78c5e26ca5eac62f133529364c9862f17a927261a6882a91132fbc44488a08a73271c3438a4d05fe14e4488863117a114e607e8539138e1a1c34086891f7e191c52682ff1392185c705890d12d620ec4a48bcb13ae0b1c7ab86311a052f2e3ab8b398ffa278e7cb8e4d1a09272610a86171232214c4be8c0b134a263c3188633031631f44d987391f922cd44b38b39145d14e64e386890a7224f44e386890a72293417f89030c622f2a29cc9c70d0e14e44cf8539138e1a1c52682ff122218c45ea453993923ddc0c58a4d05fe191c30b8fcb0dde275c16380b3122618cc7e289e310021ee45f38411082a25bc29c84c51ca12f9e145829b0c6618c40c5821506ae2f9c2148ced1f8d2f9e07e896113522f9c4ca4fcd9e7a1f727e5c6130eae1ff468286630cca1724264891312e6211c4a783571a2d27267bb818b149a0bfc32382150c2e27241638fc513c602cc14d828b100235dc3dc8fcb085229f429e4fcb8c2e0b1c061890712b220cc4a383571c1e06bc3d649c98316185430987310e72275c3ca8b350f721d5c3fe8f971a0a198c3328e010516172426284c91e4a3f2c6768ce31bb2059c3578a530f5e0dfc48289c90a393f2e48389591066251c7264f77938e1a047bb89ac9f9310a439c89d70f721d5c1ab8f9706e20a2c7e3c6af0f5e376429e84af0a393dde4e38681149a0bfc48c8631193529364e386870d121a0407e82c3062a29346208fbe8e671ccc7bb4fbf842a18543098f311286)))) (q (q (q (ReplayFast.packedGroup 6 0x1b444004dc988520eec1e08467007604840b88dc89c930a5c309873713ae1dfc3ab87fd1c2b2fdc7cb83710cca09f40ae8efe9ae30a5c6b8871b1f5200ec0b8812101a6225a701c68105ed2a3e5f882f70d022a3c2a489c7060229146fbc99f135a25847a388b90852184c30b8297132a211c4a7898916fa13546fd85c90cca310406680bd10061ffc4008179031a1cec3bf87b9058a2fdc29a81c90a1217a26b5cd6b0cc52fde14b8db6951f15244e38301151d0bde17b8bf7177b2ef4314862d12292fde5fb862d17b535c60c28fa8952b2a54316862b121d354e43e862d10c530b62528c2c9a67124c616c0f308fa3e7c5e6c5a10b560e9a5b6c4c509ba1174069889a85ef0bdc4d58fb313712d6e19b8e9e96872cbc2be8b58905b20b47294b1586022fca342c05917e50bde34282f7135218a44d742f78d0a0bdc4e3868b0d0a2b764ca862b135d271e02c88748d17124c07986490d1611f2416ce610d1715f4597468585ee01642a484770ace195e24980f319663c5a2b3c6570c5218ac4cb447790fa18a443b43bd817a38fa17bc059060221f410ac629158507662ee85030ce5016617b80590d16271a02cc3bd105a188c4d483bd105a188c17b821500b21a146d685210ace03f416186150c2e2b744d98477131631f4320873913ae16144fe87fd167a3cd41c185c103b2157a23bc48108ee0e9c567c39116d920b602c89ab0c2e016417b83bd042a1a144a08add136e20b44c68c7d13ae1ff40638851109e254c4bc85670c26348460d8f350cca226c2e085cb099a237456781e110563adc55d4acf86a23cd47008e470a62061c1a78a52905b11144168ace95bb01641de82f7042a1a0c342491f8c4e2f6a1decf79077a0bdc6b88521162a15246414685968626e2255cb5b13710bde2b384ab0c46189c342891f122a0bdc76a491f89561a143138d528d0b12ac3118bd10956188c61686851316247c49f468589561a145f8891f8c2a185c63e873913fa2cf44eb87570f722cd42b3821103162ecc517864106e22b7467183b9012a34ca342cc2d123d12ae61689c700b2268c4c680c7095625045e684d50d0a26da255c059134630b44c68617077a31f439c8b35145e037c6d680fd1bee0e9c2554df780b2159c4bc821107563f7a279c4f30a0625ea6d6cdad0c4618944cb4dad933218bc4d84d5397b6159c1028f94985b30b43118d531a7f34fc4d44da98a96316a6a9cc2d1aa630b46b8c6251f69358e27e83e89aa715247d18c8399061902670c12f07d1320e2c989609883184c6fb8b5c8acf310402c856698cb120462d845898c715443e54c5b87260fa2620cc15185b01644d58059168d2f261c985db0abd2b2631288b51592316a58ac48916292e8e2a483a6972b18944ca4b6d9f5e3f42567c98d13620e9c3178a73933214847b74a4d840e0b9249aced7002924c657f8960905b184c30b83910a9226c4317899909063874399c45f098a02cc5e44567917a22e43118ace8a730aac32043bd80b2324a12ac50101b1087670e84fd09de07fe2a5897a82cb26643178c94824f2fdc5a140b19fba22ea050c59f12c101660b286130c2e18dc05082150a7202c402c812714ba31f44eb87fd0cc6170439c89fd1e5e18c430a85cb02ee169c59e83830a92157c0f088da82ef3fdc4d741279e5e18c40ff8f770d0e19242d089a08143059470580a1131205947058059014215247f040a1816214e402c8e0501fa028409386430b42244c1d386311bae3f12093c059014214e47298fd2814314e405880591c5e12141de4059816214e409380590d1230b202cc1270d0e02c40b28637042a185430986170e66016452e8c7d0e72275c4fe87fd0cc617042e588d7133e07842d3821c80b305943998e0b13121ccc05880fd024e05947058539123e3f946f8895b13161a242d3882d0b82172c2a688d303c205dc2af80bf0a960e0c4488b990ace0a1c1198059014209522b3c589085234143ab87590ede1dfc1dd85670c1d20b62c484290c263cd45948d630ffa0a1c74785670ede078474b83be8e6714e40588127144a1a1c3998fcb090a38bc4cf473381621ccc2d38643031614e47028a25074e05944b08b951f911cce399862f0a7202c47298e868e6714e40588557944a3b520bbc18b0c2e0b1c5d389d700761d5c11982871a09049e0b280b10a72085430a861302ee25143488557024e36b44c8412790b238140934657974626d20bbc165016218dc10a86150c26185c0bb89911c1631f44d3873913ae27f43fe86630b822dfc2e58f37135e078410ecc09167905de10a80b10a7205941b6865f0d2a125c71789ae82cb08740b2868118f23f8a0b2c21d042a2d840bb8fef016214e442b89811dc626ec48d8969190618cc0b2421d842a2d840bb8fef016214e410e86810d12214c4a1897d0cae26cc317899b1be2259c0b2c18b018e085430a861717660b1c5dc80470e72275c2638b350f721d5c5178dd91a0a059428e828b0ff5195e77b80b0843b08545b086171376320c0c58d5b1d2226bc2d386150c2e17640f0855f070635c459e4177816214e410a817703fe1a046058d531fc507fe48d86310c6626d46a9899c82ef085429c80b102ee1a0474141779c0a2d842958859024f3b4c4ce862f144a26d2058c5390c6e08543098617016205dc0ff8f2f0c62) (ReplayFast.packedGroup 6 0x1ee42158a29039a2374547c353066620aa514c64b09aa1994401873b058a02b616680ad0572033467c49f583ae2a0233cc18b0c26135433c49c7952e2a02399c9910c562612342c7c50c561f3a17ccc111371028602c8f5311fd0166050862305f218dc6d6805910ee189c48a868505fa03cc5508bfa8d0b0be40508623182a22ea30bced713d50be6399868505f203cc54786171805247e0658db28e67247c050471b80d6055a2eec5dd07d1185e17c85490d0a02843138617122518d62a783e88c2f028472f893088d71174262853685f315245ca80a082ef02cc61740a180b205dc43c80a108d636b44d8863105f2245a23bc47711b91686292867e88ef34ec44d446b82ee324a174c0f308fa160417442f7834a065c045417781420164344817708ee159c17c8bbc856326ec31489b282ef016405086890a9205dc7af8adc82ef0284158854900b21a240bb8649193a271c17b89130c5a26ba17bc0f308fa39dc59742b18d12152456e4275934e18ac4c9426f937618ac4cd417786220bec6a940b180460582050c0b10142245c3188c948163028402c80b102ee3f5c1378313092638bc7ed426f90c618c443b4177816202847f585a10a9238c44e3416586263e4a058c0a105ee05947df846b02ee3c8405883a704de1a047f18fdb0b2e0a5c30a86130c2e1a1c7f482b1085239b413a8fe10ae6135440187fd0ffe3104617873b0f1e1dfc0bc818d017a0b1468d860f19d22db413e88271a6109d62498d9101a61cca137cfed120d05de5f88c0305ee19d42a4817705ee028423586811f7e15244b08f3b052e158423286750c2610a413a81c51112244c4d68b7d0b92170c2e082b1112e27244a7884712e6153c31a826f07d118d630984ad0a4a28a471084c513e90ac60c28a49176909be199855104db09b41378245056201fc00a4275852e185c162871b1f521cdc015804902f21ad43bf821b1b6e33a413a82df0c692ebe2788c5a88d70bdc05081651f7e124c2b48f21016211ac7ed45738c26313a235c3ab08ca184c30b86870d023fa47f1829708d63f8426a86650fee200c4f6875d0e763e5c1b882c7058a05e405e80cd03922db441389051b1a15ca5b6c63106aa212c4a889771a6115ce41389051212245471f858b0d5217b40f885728ad31524631416580b2218c3188ac28143016405088790ad20bf40b280f31db60ba2547c20505fa0ba23b6c2fd0ed917662808e348ad302844a0805910f20bdc2b480f317ce2f4c2ec89b700b221e407988bd109e254c4bc86130c2e2ebc4d581cd16da237433288030eba1cec1638c09131a306c54780bd113638fc611882b1e7a0bb41998ae90419308e1a783510d960a547794c09890e398423583a6975f016443c86130c2e0b144eb87fd16da19922ecc9ab117a016443c80f313621a0c4d18baf039a237414b86170bb230244c68db511360d1c339854b09e53026730821d074d2ebe30b82c50e6e1ad45d78eee97cf02846494bd3988a268a5b6c4d5131a121c5b64ad789ea25ea2b4c0a102c9119e611860c81430bdc05084671a661a04233867500b221ec79685690b4e21d22b4c0591dee21dc43a861305fe394c43784d50cca20043dc87ff0efe1ff43c78615196621ac2148589089614d41c185071d5e308c30444679dee016469782ff08ce190c7e485690edb0b8c5e9456980a215a43e7862f17f515a61008ad688cf3bdc17f8e2f1f91028617b868705ee016405084670ad2195c433456988ce15a432b89c68ecb124c5ac465781e60c04173456988ce15a418086568ad31a04233805910ba21cc43d805910ee204c434886d0c2615a4242848f10de21ac26a8429188219940bc818d10061ffc39d877f151e1db22b4c05910ee162c14b881310d221b430986170ad20e9c435842916fa17242e18e49058e02cc3b2886f09aa2a3c3328c410ffe05e40c6877f0edb350c36547659b221cce22f85251b5115a62c5829700b2204c434886d08ca184c1d5846b10de135433287f7100627b43ae873b06e23e5c547815d0ece1b2c1ce82790bda15ca235c6130c2e27041c8873288cf3f3c7e3868117ce3f247e580591a5e0c0460486431f9601646978301181216942358429052e161430a86130eca3f9426a8c2f0cca310405988030ffa1ffc400817102f2063438e876f0efe1ee40908bf70a6a00ec13e821f077e15a42338c568ecb3f2c02c8d2f060230242d2846b0b0a185c3b282c7058a02cc0e781c91b2602cc2148613052e2df42e485c30c5e212c4a889770ed9364e3098297132e29f433288030ffe1d7438e877f17ee15a41b88d93043d1d967e580591a5e184c4eb87fd176a19946e487649813016469786150c26185c52286491fca129c26a846b052e10a4332859716fa200c3fe85c10e761e3c162844b038a3022697c8710c5e21da5a7ce1f127902860508b4f0b36271c5a1c49316852d3e0508549138e0c045a74a8f8c2e0b1c1628025017a34ba050ca8f0b36028449e4dc9898a3602050ca8f0b36380c4e383010b3e37dc4ca80a1117135c62d78cf08143190c2cd85850142267c3098617052e10a46b881cf039226b44b98847129e2df42e485c31c920b1c059876d9d0237243ba876d0ede1d744f887db1c293a0605984450c2a184c1c1838b08b61d843b184c50d3a2f041fd85090156)) (q (ReplayFast.packedGroup 6 0x143423a8a2110160614286839b08ea1e543d8835d1cca060c7d2835b14a637142f88d64893b093454044438ca6195469a42ab967e010e02182ab088612740898bac893b21646a889e9135d110e2b482ab136a230472a89b8855715a4155893b127e12742218940893b15a4155893f0b1e22a2155cc370086127415588bd0926127c1a9882b09523852155c49d00860aac459848701aa22d47b8850d06a6229c198832f117e311443f42ab893a111429c88bf182215a424882ab0c7114e624e80431f1221fc30f88b50a1a10ec6d980b31ee20d4c19888a6893b010c2b4849d0c6e124c24f85391d2e17cc2868ea1131e192c2f48e35112114e625385390ada14342f482b31366259c44e87998736061426b8799193117a61798e5b1d3d15b629c84a709260bcc4cd883f1296265c4ae84d50b222c843fb8801132a27b43dc835b0ada224c0c28a070a7a32a42f88dbe8adb124c0688d5103ba1f3a29cc4a91d3d127602185690ada12742f4850d163e26dc4c6864b01aa3dc43708e350a711b861978e9e8bd315b458f85e88c3f14bc021449d893a263406a833d1ee1127624e8e55131517ce17982d505a6035408987d3037235ea2f4c999090e26322b6c5e90ada2c7c15989b68adb010c179863d0ad917a602182f31f1218f444d85e90a1a10ec19e82d5016636ca2f4c2f30adb2d2c4cc452f85e62d2a254c2f306620b5416981131af606e470140438ad218f40218941128a24ec49f84438926129c49c8ecf1265010e31e8569008623d44d189a7134222dc1808493094e127c4c9895f130e0e6c2c88443134a3a7c45b84a9112a02b46d444a989c62cba221c9a31d3e22dc4d084a712be164424989930736127c4c38301015322dc0568add11ad010e31e8569008623ec47f88f90926129c77240438c7a15a40548043137223044dd89b50602124c253849f133a25a44c8843b0736164426a8115113e110c4158651056e1f92221c8c1015a0bae7db88e0822b032c65f861b1bf502b614681cd05ce0b9406f81e905d62f82021c0ad14ca0b6c07e81150926127c74b88b31316263c4b5883b1292256c286839b0b2231146d888910be2010c4698d531d3d108e325850d1642290c70d880102f206343dc8a53084614d208aca65131a26dc4b2848713321434622889b022a3a7a021c50d0c960a340e6835d008611b423a861d088603a416286df13ae1ff41fd4043839a1e7c3cb873b0e3a27c4502822100860fea08ac9b1090e26641cd850d117a164408a8d3b11ba0a340e682e705ca037c0f4847505d72e1410d41159362121c4cc88bd0b2236c42f985f10a1a213c4a98979022a34ec46e828d039a15b41ae84d90992294c0c6804916d102b622282eb0926385417580ad1d3d07b615989b2815b124c25381ed0602111415980ad1846237c6048e7683db20fc4b7894b12ba266c26a81ed16410bae4bc8953109e22f44db82b309aa296c590896503db1ff4400878f0f720d6c1ae842b14521b2c35481c9039e38fc7a7843f172102a631e856901fa12a44dc88c1136a0c0424984a7093e26744b4899105d620ac2c8839b05b602a414681a7039a1cc439b87950d6a39b2054c2b7197e227c2c8839b087626044ab885711c20d1c14b85e9069e0dc47cb83510d961b3c3708bc30a5e2ee406680bd01521a7c0f68ebb0c3d2f0e214839b08761acc2628c6e8bd30adc2c8839b08761d4c3aa87570eb21e544e9876f0efe11b45e182c513f62e6c7758bf70a1e07240e780bd070a17a2175c8c1136a16441cd8e89113e135c0658b890f821e5c2ba82eb17c139b65f082eb043512a631e8569095222f424984a71e5512a631e85691d5e12a453285391cda124c24f8e9713163ade767895a9cdb0614532898d12ca121c4cc850d1f0914e644d849f112112a625483010926129c60d8e6d0a723a7a736c50d0876247c76788988a73224c26b80cb17121d5429c8add866a3a0a254c89b030a135c065835310562e243aa87b306e214dc14688dd0952143452d44a9888a12a44b280f315ba39b25c4c9d313b62e22757c5691d3e0cdc34b83011d053a5e4cc849f13093a461808e89866e3a0e19082e51d0309fc7784e779e7a2ba410682e49ce3023455d4e49837e392229cc8930a722352736cafb1c9114e60c28e30893b127429c41bf85da06fc1904e4985da0c8413f820c9c6b06147384e31851a0dc270acc11117d380e1798bde8307060c7654df7852a330a0b9c17303021aa26e6ce3f1b15372619a8a669b53235c6c9cf3d0fd1131e29b8fa5098e1de264cc50d1b99104e2098c989b1b00b40188be1107d362e79382c49aa73cf43e94d33883a11fa697c9f505ad31ee0798c7b1af533e616b8cc783ba2a0265ac50d1889313e15989ac988b06145e94c239336263c5be889c983725744468b7d8a1a2df2608c8b5056622ca604c3370666266c05688de97e315247a34be79b16237a056c50d12aa214c4be898f015a1d4c3ca8cb4815b0a342868371031a0b9c05680df1d112f4e3258e7096fb10ec48f40ad839a1cc40568a048adb0a3432586651486200c0c6873b0e3a15b45028cc30087010c3f84add95ba226c0c280cb09ae0d4c4158b2f136e0cd45b6c8dd16b70a346634b2f8196192c60d861d185d2b7656e8b5b136d2b76427895312f2135432586651002) (ReplayFast.packedGroup 6 0x274c70a82c9098a134c655861b0ce637fc2e086d4849b134c213853c81bb1a5c37a835910c60d4c41580dd066a0cdc42f885b1ce606145be84d716b621c442e82ff1be221ac5ae8b890f6503761ac886306a620ac409886910da0c8c09180dd180e093442d8e73030a2df426b813d10e21be437b89d70eaa1ecc32a8b5d10ba21ac17f8df0849b076467040dd86a620ac191812310be037442d8e73030a135c09e86f70eaa0a4c1b840dd90be0d64431835310560c8432f80dd10ba0bfc5cc8f5d0b7e094a06ec323025e283c09a8123064208d4409886910da0b0c25d80cd01ba1f7c5ad801304a209340b8883907d21c6c04544bb839a0a4c5028f970ea61d5425d872713a6097c7ba82c50b8a33f2502c1cd05260d6c1ae8cc30fe2281439b872b04ba3dd46e84e1593a63c3a662c1c919ad311607686dd857631121d7c61d05720aec59e801d0d3e2f0436e876107120edc1d7853b193233126bec38106fa252459e8868945f00b441d8a2f10252dfe5bf88c0943328644704d3d85b206ec3e24a1995f61f1237ac5df17411b8e05e8a191a7913be2ec889284b324544878ecf120d04fe3718df11b2211f4717816f083a0f8c2778d7c813b14f470c809d1b161b3c36486f50d8204ac09e813f01920fcc12c80649c070d6448c4df793ae277a0fdc1b103f5311605e8c449bdf152c4684dd58a06152c4774d3d817a34f26e6c3131c5d372e3f881cb058936fe728845f07220e9c6c8847d02de38ea6d9c59f14ad187e2868e628bbf187c55744098812177a6bdc35911c5187e30f83591a6d358e0698b16945b17ac5164d3b98ae37ba698c43b087e03aa677ca6506620c8478582d2998f387c4894cc18b3e378a65fc8c319533cf453c4c6f9e7a1f2a62fc0d106163a8a622c43f1771308e4f88b209837152c4584c11812e14f2604cafb0fb92f0e2778d629777032c4ee4b8582f23daa5a7cc6313512cfe7e088a0965f2b5446c4add86b2244256cc35912192b560ed87ca95470d644524aa186b2245253ec359121d299e1ac891694cb0d641a98900945307743dd41ef83de1b2a4e8c34f1a61187e0218ba0823b238426284d513760d1c63740a985fa02a402a80d505ae078c52b40a981aa047416b803513a1010e02180a90d2e3be430f46e3979a192230fc04301520bf434b86e3008602a434b82fd0c3e38bc30249e9872216a41e8493b957e265249cc63d1355187e17e80f316b2156e5508750897b3b9447c444393d2236a174c4e3127e200c59040a98d2a110c49d86970152187c2b640a988861a5c18080430c9202a42d2899e8153110c49d88f50d2e010c18082e9132612f44af88b7060219242c289a10b5a17ac1cd8353124a02a44c3855b11ae073417281e91dde229e5dd85768ab70cd453384fd89de13f429c40a993420e6c1a980a912490ba634b804316b20ba41d344438d2a1a5c0218443196e229c62f8301169e156a3dbc0d50f6e1172453c6970886187c74f479b9a3e32ba30fce03066206f465744438d2e010c1808443169e0c04021864918be156e1d38f4516b224e2221c6950886156c30f86970602327c522461f8d2e110c2ad865706022994522455b8d2e110c02186570ab6010c34b8ad90cae0c0470f8a450b3e2654286829712c229f444b455b860229142ad8a2911f1156e74f8301148a156c2d285851d1226a42f5829712e6211c4a788a7112d156e1808a450b5a187c74f85850ab61e6a53ec429030a372a3cdc79b12c620cc4ac888d128e0a5c2f588a7830a0dc43aa875913a61dfc329860f085e330a3cdc50d1d9e22640c2879b114d156e19b855a8bb32264767888c8ab714042ec855b0ce5187e180899712ba0a5c1a985eb10562fdc3f1875d06e2061474183371125110e34a86970086110c60183010c92187c532cad51e55187e180864916b22b541d3444380861a5c30f8442914f1ef46ec461f86023bea174c30100860ba2221c3010cae110c47c898b132e0d4c21d850d1056247c744889888870c043248e9f1d2228a42c28a650c3e20ec4a4896b112217ac14b88a70fc62044305860f1aca10bc1f884428c3f143421d891f0c3e169444b4a65912626140c280cb16b62b7446a4a2999823b924f4c8d51d9e23324dac0b3059925a60b18470928b39bc4a0c803127f1d7439d8654926715442a689a891530cb446f48a78e761d744b5883b129219523cdc73b0eba212c4a889770ca91e6653e8b208ee32c1c23d465582e6194e6e682bb1cad05ce1ad81731bee0dc231cccc7135517ce19882d28bd3192c2868c968b1f27ec4154569932a15343e745398a960fa2155c50b19dd044e26b889e8087044c02182fd1dbd044e34b811300860bf42b489a10a72124c4c984a712be0e6c24f898701be2f843cd877103db16246ea41838b4e267a089c697008615a40c181ed05fa0b8c0898aa283db35440f184a7092618120c1c697094e124c2b481831e8a24e20c1c2ab0d2e127c24980430ad207b42c780df093e129c24985e90be6187c4ad896b107625240c188908c3f3b3c60d41ed8d2e127c24985690c3e262c4cb81ed06a620ac7b08bfa8c3f1a5c02185f3094e0bf459d8ecf0f5917ce24982fd1d0d17a647988eb11e2220c28687988b1f23e44c5899716fa22622b6c353124914e655087e88953075c3e941838736))) (q (q (ReplayFast.packedGroup 6 0xaba7afc05102413d4e2c489b09e9f16b43244f49894a387a7a2c9b11aaa258a79dcccd0f592c2658489969e6312947174f2d894a1a3470f89b2961302cc0688afd1131075e0eb87ca891b12345844f2789be1de2790c37f0add3c6e21d8f8e9e2f13343324f0f946a172c42f41ed873607b2680c60f0a0e13146804f0d8bd616246cd4f0b9e1623e2276cc0709d93c2e2f58d9b11d53c1e2e58dde9df73bec3dd4eff95023bee0dd8320822320ac5d684a5195e354419882e50c92037c07981e90b0a266c3f38111136617ac6cd89671aaa26b26cdc39b17c2366c2bb4a2983c628a225cc35d06b60d4c01586cb0de2113425c843f025522a619888a89de3192c5d682e51dca35440dc8a709dcb03cc46a80b315f93a9e7538ea583be3a92753cea711413b8e0c386ca9db70bd465782e503721fa2769c18b0182135c4fb4ecb85ea3b261ac88629d870cbc7614c75868231d24f7c34113de0b4a664c32f19920b4a51ac32d14693aee0168f068d2f19d41b684450d2e3a8a757cb3b14e13a9e0ed87ba9d4719d4748c36d0d293a261698e8783ca2b52611cc230f6539de1a98c27105531be44b8c6f11b139b6465888b1e7a106a734cc6f112d1b5606286d49ccb3cf43ef4e639952220a72dc6f70dcd395e1ac8353122220ac2ebc3310bad2d4e06d892a8baf38ec19045038a06175a011c02308a51a5e5a98ea10d2e2d4c1ac835310560c847868e3b85ea32bc17189cc9c6f23146ffcfcd110937560dc87ca967f2cfc43f4c118eae1d6c37787b9182204321c2c37d003a0a5c6ff8385009d34867ac8d8f14e133f617882d499c3005c6e84cc584a22a024fbc37113ee04f265dc2f1157932664fa82d898ff18f44274c4581820a4c5a88b331a09310e47b8f63197637543394b7d81821b9c37786f713b61d5c0a1845306e20d6c694802307f20a340b04b53801a2a62517c30905a924ae17a82d4801b003455745d78bae19ca463c6f10d9520e645982ff05c627ac4c44819806a39223f6c2bb142508b60f4803b04591b5601f810c8ba30bfc764456d844e07240e784bb161a200c3ae873b1a52383a25dc0c70b92170c1d787551a52383c52989d7099a1ff459043af93a63ca416384cd19f9089e32580c7164e28f44eb81870ffa2c846908e011c6d003634a800d130e1bd44378697044e3a7c0c58335066e234c747889106b21dcc79c80bf121a1d5c0e686ef1166093e17f8f68844f003437a8697044e3a7c448898710de0d6448687ed0646048c19080bf0316234c3b98b5b0eaa22cc37b82ff131204f45cc8b3b098a2dbc1294227844e0d4c38d882a844f00344c386f510de062c34b865f11a63a3c3b9875b0f720d641a9835d06b624344158a0f06460c84097822711663d7417f8b9905ce094c0b585bb1be219cc4ad84c516b9089e11a89870ee61d543938135031625ac41d81cd16b63d9c7ba825d018617046e88673011a140c530824f12d9003634b86f5001a0ebc4398227066a15b2113c0c711ae0a4c1a9882b066e22545348f391ab62d6c1b8835906ba0d6c0e281cb03a20aec45b87571222267c40c82ff0dde169c0468b99044e3a9a1d7c6f5001a21cc34b835906a6244441583230642048c11a83af0e36225453480c7108625344b882ab0eaa1b9c1b881071e92037c5a942ab818e1bdc4e98b89027631f459384c5099e1384010861b05720aec33986a30b820aaa1d7c35310560c8c091835b06ba031c46b8293075e22545348f391ab60dc40e581d105761d5440c86f700c204ea1d7c8d705260d4c415835912220c8c09788d7064208d4421894d12e20ebc3aa8371030e330c20787370e5612ec6c483e905ca140c17f8673116e17047b344bb8b7e0c82207cc7d1e362c9a1d7c0c71712131433985d1133d03762d58f9e801b1a5c37a80dd06a620ac0068335066e0d6c1ae83590316031c1d787550dce1ecc7cb8773145e2d446718cc311021b7c20743af818e274c4ed8b8918fa2c9c6be84d70572205c447888511021dcc0e887571c1e1bbc41c400d86ba0d6434b80dd03160d4c41580c70dea00341d787550dce1ecc6828f97145e2d4467182971986037c36f840f09762212207cb7d09ae31121d7c0c713a6276c5c48c7d164e35f463384c509ae134c30d861d0ce6205c4478321167a170411a80270fe20aae36a877a801b0d6c1ae83590d2e03740c583531056031c37a83af0eaa1e5c37387b31f2e1dcc5178b51021a0aac6718cc301be1b7c00688c6875f0d6406e818b018e1bd44e989db1712103c63e8d7d09a61dcc3a987570eb61e5437787b9145e2d441d7810c801b0dfc0068c9901d9231e38d88c505ce0bb419082ff1b1222842d780451a2631b463f483996a2323406f84bb96a621fa207c3531056103c38d881e881f1a5c06e835310561bd44ed8d7d06b212ec046842f0e36103a36ac5e70da9103e06388c5141e2b6c19081ad025e103c41c84c50ce616ec4688d890bae0b9417f88889073062c29e87bd0d7216fc5a88d89118d103e56d812f018e0b0c70a84c50ce616ec468840f188512ee1a9882b06b60d741ac84bb0e37076479e8c0d15b604bc73444bb86a620ac4ed80c70cbe233c46286af0642283c11a84bb0e3622847ae82ff17320b9c12980f90b5e37c4655892b11991c6e0638da3039e331225dc9db18ce) (ReplayFast.packedGroup 6 0x21ec06385eb0b160a5c1ad835d0206330c0cf87370efe182c30783f11b8a026a0cfcc4d18f9040e0c38d29008a1d5c3778719123a040a04dc6970a560a5c2c585eb018e0d6c1ae809b0392073c0cf8cc281370b344e9809a812f02b434b852b012e206c45588af117607f445188a7044f17ac325835306b60d74113829b198625d454f8e4705361b2c38f82931a2e1de43fb88030b721cec11e82b918f925d606384cd12ea30d2113c227153f137c5db4227818e089c0c383af86e21d5460f83ae844f0d741ad82270bd6192c66186af0f1225d469a85c31c0235b43ff85890efe28de218860c92eb031c266866510061ff439d878f18fa2be4477c0270fe1229e42e8301154507f617a8aa2833f38fc3f88e0f087e30f204bc0ad03fa067c1808097109625dc4a888f910ee15b614b835b06ba15b204bc0ad03fa067c1808353012e20aa374c58b052e3bbc11081f1097701140258b6a81371c5c3ec8c8b0442183c0228b6a812f192c14b858b091a026c04b448d99aa28dc674409b852e162c2f5817701360df44748f2116021f020bbc031005600bc453821e81370d741ad82970b1617ac6b6848d052e162c2f58d6d0c960d6c1ae84bb1efe026c60683330b92170c41281770eaa27c433284cd1ce234d20bbc5eb0b163dfc14b8d6d0c960d6c1ae809b097617242e1869706e234a40b88d35095a133421e88ef09f201b40bb815681370a5c46188cb103e233c2464097852e162c2f58d6d0b92170c3258861102621a443689750eaa1d644f8877f0cca183c2668d350ef6026c04b86e916d107f618582f51542192c1ac858b0bd6218c7bf8111118a22141a98fcd105502b60568e03015a07f45514a7591420d0475382d283fb02b40fe819f95420a5c1ac858b0bd6209c484890511c635b41ad835d091a0d644848827120a0ba444285eb0b160a5c325869710c612940cf89750ea61d543ac880513e21dfc64b8d010cc925d614b8d6d0b92170c17486970a560dc45b1809b0126183c3f187d912ea1c743bd82210dd3073c71f80bd075d07f60fe8aa084b722641a08da517f507f61ac858b0bd63dfc4628f61122502b634b80ad03fa206c45588af117e22ec12d88a3018e22e43cd88ad176e137c26682e701be29d43744387976e137c0638b01070e0eba53ac35d06de345c4f9cb7b020d1ba62c485eb1ada170c69a86e1830e011c5d5425b8bd61a5c1a9882b1172355451a88ad114216247bf41fd815a0b6c34b825b109625dc4a889b30c960a5c08882d111f2031c4d4879b12c6165c0258a9f176e073c0e484df075e1d5438b835b1a5207f21d7c9f11c020eba168c8990dc207766578bfb03ba26a212dc0ad0d2e0a5c2c583531056096c16888fd018e26b43cd896705ce037c4918a1a85a3162c31b852b135a35544b3804b197a2cc47d88cb70dd222741978ca684b717ac2c582970d2e192c0888f7f0436096c25d879b05a2031c6b6835b06ba0b9c17280df03d2286c4ac8947106612323cdc4a114e90b462c585eb1efe0b4446144bb8c96044414b8883102e223c4458d6d06b60d74246c227039e072425d425b8b1617ac7bf864b0222225c16888d8843731bc51a8881065e1e6a088ca2713e62852056c6970222086c056885d114622fc45d84a50bd619242c285a5074e3dfc45083531056096c7e0887e84b7032c32584e315fa3ca445a8809194a1232056c21b02220b8c34b825b10f6214c4aa897d11fa26cc252858b0c920d4c2d2882b12ce2d2c4cd839b015a237c584893f184e22725b1c29706b60dc41ae86fe96131f240f6425b82220b8c34b825b10ee212c4bb895111f212941748649113216140cf8b09024200ec5aa8e7711b52d5614b8eb1039a3c444014b0981662fec25c88db1e7a3a7a25cc28d039a0b341728b550e6d096e10d81110d2e162c2f58353105612e425286490b4a2d2c2f5858b052e35b42e582e705ca037c0f4825b05a20b940f482e701be2c245b18f0d12b2251c41982e911192c26479896f129620fc174889289730a5c409886910da2184174885b1ada172c42f82d186663a0a12dc8cd1b36235210dc8b9135a26a479f8111052e17ac1a9882b11ee211c4a789731ada172c46c82e91cd1044634b81111aa2086c6aa81e504b622fc45d88ad11423d8c2c485eb052635b212dc1111aa2086c0f281dd1e1e1f9c34b8bfb094a32dc2c282970bd60d4c6b6882b0b96317c7788880843722e408889ad1e7e24ac10d89a8822318dc34b811104b635547a28967115a0a5c2c585eb06a620ac6b68a350b96233212dc8b91e7e0b944d689a904363754657421b852e17ac1a98d6d1056172c19688d882230b9434b83ab1e16044442e88bf117603442f58f630b1221fc6b68293097104460f480b31e1e03440888caf1b4a07943e687e717f6086c53841118d2e3c3c168825b06a6044212dc64b04b62c240798bac84b7034412d84b91ec2220225cc64b06a62eb44158a351dc9096e34b84a5196e16141468f0684370a343258697094a32dc2c28a1509c61fdc40187fd100a1d7437e871d0f1e33541b8821f0436060425c814104b6377a787c87b10ee0a5c2c583530bd621947878d6c9e173d3c2528874994332844e34b6391d616245b18f0a9ed70b9406f81e91e193da64f88a149ec722e42e588a11ec328d474f4437886e)) (q (ReplayFast.packedGroup 6 0x287e10a80e90c4218b433a8a1f177a2a5448b84930616331a50fc21501d218843148675145a085418580e90cea287a10ac21501d12b167a48694945b0be463d89b0943f3bf45a585668db335e436c46d1887a1b42502c337066a22024d3ce6510b51ba620886e88d9300ac364482d860220b204ec2730139108e31584228fdb0df43f644c799c6131a4cbc4c91c351df60c48c108e37395c4d3470f85c61df2371c629145904fe242813e8d93023c67046558c5636ba31dc3370e3513861848ec289830aec37144a386023cc20ecc34703b112763178f1a882700c4209443789062c4a1d6c0590c790e5602c8bd684ff0eac7a3422988160e52105c27f041501460288228867b02f40ccc2bb058d03a6074835916f603a4562819905fa2d04512863b157e161c4cb41998c762afc2ca85870b2622d445d8e5f115904de36487830bd607b4305860f07e210c207ac03501ea022a074c35304d2025c34b8879105603a409b8141913613ec56d8337025e26ac50f8672826f025c45e835310560d6448b82fd144a26c42f58b4107522664134833d11f6213c4a9885106b61a5c1b68135019604dc3a9875513da274c4ed82cd038a1c3c2c28f5312ca128c02a8141045e0f4c1198203086d04de04b835310560d6448b833d11f60bf451289b11682266409b829b030306041b8414180aa0cd4574832303323974098808b164a130461d4137812e213c4bc8cc3019610ec4a9835d06b60d4c24e836f026e186c6e284e1177104de42789790d961bc4065843b1056254c09b878b0f26201439d86fd192e362c163851313560aec3f8812b004207441d68140826f032c4bc884f12a60fd4226844f098a133c09b8a530fda1cc439b8a130e561fc432a85c503a2098a3f6cd8b11de0b1a24ec84f12f2330c06583531056254c1b8829311ba0cd419181230f3e1e4c24e479f8e761bf46c582c7027600843f8449d8196324422640e9812e21e41a9882b06b2245c19e88fb12f2213c4a988510d2e14ac074889b09f62b6c19b812d064208d424e808b011a330c5b1875513a637f405980cd00d2281446e43ad898a0eb2074c09710f20d4c4158359122e0cf447d80cb01d21d544e98b89059a13140e6865593560eb66e488dc81d3025c427897910f20d4c4158359122e0cf447d8953127e1e4c065829706ba0d6c32a817306e21cc436f81810cf60eb40748d310fd919ee30c8bfa875b0d6c04b884f12f20d7414b835310560d6448b833d11f60dc40c086cf0f52254c49f88110f26032c34b852b075a145c64b8c94875b025c4bc884f06ba0d6c36487830fc61e7c3c9829708762f8423883f5089e19ec61a84130b2e0eb43074c358fc61f2414b86970a56162c0f68d38867b0cf41798eff05a530b62e0860a97f70fd46e24b9782fa03040834b7b96f618ea4e1c54913852b5615c8ad48e1f10ec16382cd05720aec2b881f90e1e113a5bdcbdb13852cc6062804f02151a4e5cb82d884d319d404b836d0d25089e6378926812f089c04b826910662c561ac8bfc90670bfc77b8ed4844f1a5c346822687670ecc1b8422796622c545bd80970d2e14ac11384a101ba30b2113c96712b220cc4a382269663025c5fd8b150d2e025c1348b3106b230d2598cb011e6221aa58ac09716622c5417f8b7b0d2e14ac616c35918792c5634b8269012e169c5b58b3106b22dec34b852b185a2c5461ec9191212209c4828226985b266c41f896f1296089a598c09716622fee18982ff1d912cc634b8269012e169c5b58359012e09a434b8c2d04d22cc404b4b7b8d2e1a3434b809704d22dec5fd4c358f36241a5fdcbfb06b2238c48383090f3530b6798886297f72c044758d9f0f592dee04b82690b4e1a5c5bd848b1f3e2fea5bdc09716f62fea607c5a70612078c0514bfb86b2299448c88e31b1e17ac2c48f7f11892dee04b8b1516f52df67238b0c96f723cc4cd85eb0b123dfc46a8d8f1d3d2dae245864896631a5c7988b1510e109a634b868d04d12c5604b82ff1ed60b9a584c3130612218254fc44713b909a613480970d2e26b447b8a9f12e6253c423852b0cea3c141138ef713512a7e04b869710ea12941898e2d135217ac04b8697094a0c4c71689a90cea3c146168b011f3e0b9c172899512c2161454f4b018942037257ec1751dc52be615a8c7c95ab1fc470784bb1b9d2a7e06f81e91b3527ce38881f884d3025c184835904d2244a04bc6970d1a025a48ecf39112d229e04d87568adb05f406089f3142912ee0ba8d0a81371bbc38c8c0e812f026c63c809685d305f42718b7d1ab1026e04b8c03012e026c2a489728137026c04b82e90a92253c423856c8203200c3fe87ff0e3a1e3c3bf821f020218421f6c89706822b5465742e9812e0ba41dec35917b50ba62a488f705ea0b9410387ca820300ac08083ed0975026e04b8697013621b44b98f49060207f61ac89088137025c04d8c02833f27741de89de8137025c1ac809b1026209c18082e5040e1e8a056c8f718be225a04dc359012e2f6c04b809b0d2e2c541ae835b052e14ac17182e705ca082410387df1e9203bc045808d129e0ba405686ff09be17246b940ad85d2192c5b1875513e2199470084cd1a69026e04d82f50602218204dc09705ca081c77e8a78812f02b404b88bf10a625544be89b306b2246417a830111fa) (ReplayFast.packedGroup 6 0xaac1db8517084a14e402c81fd0cea0db437a85eb052e0d642c581771efe241427e8a65118a3c9448382f91bfd14e633a836d05a20c0452285850c960b940f48ed9098a199428ac6e30fed1096541867506da109437a85150d1a23f228ac8a30ac219d41b684250dea23a441185eb052e0d642c588e306021e6c1d388eb1cc223cc1cd835b0ade10b62f5864b13da1f0c3eb880b0c16183c64b85c30b9210b428a451785560db47a1830105ca07043e544fd904e24140fe864b098a13dc33289411109109633a86290c5a028447c882d11c50ede1b6867500860aac16883b700b2025c2128ad889830164251c0971311109602c8097129225ac41d867506da1bd4180868d131e26242518f490c921e6c459898b0b0a256c1a985eb12423dfc17c88d30847354c44843b780860bce03088f085a3124c25280a10de90aae02182ab10ba174476442ab90c20aac43d8059012e21bc43a84fd10ea1a344398a8700b2025c43782970bd60d4c43282d10fc61d741b8818510b60cdc50d42d19b6e0eda155c2ab10c22fcc409886910da0bcc439894510b6016404b886f10ea0b444358f2509fe13c429c42d180b20bcc43a887707560e9c439886d10d2204c1688fd910e10bce43a854905e50e162cb82970c96172c0e68d5716aa0a7c21286c885e7016404b886f10ea0bcc1c283b79e4a21aa1c2c8770b2221b443488130bd60d4c7bf886510be269c17cc2971ada170c2e4893f0fc6200c3078e29085a34d2179c64b10da21a440984c509ee19944a0885a85a30d6c2c8839b1b620b442f884d908450b461cd8db1132e17c469a8b9b16be371a155c86100b2025c4378875092e21cc1c28a868087010c155887905e6299a155c30b1d9504ee1db8610815318847014043815204ec02180d506b23c5416b413b80c2010c56c40a99d92010e030867506da04ec15582d1131a22f4054848709320be402142d180c20aac09d82d1093e157405488b885a319d41b688b31cb2262c31486f509462622155c13b10ba367c3ef413b80c2130416884c10556018433a836d0a2e15d434685df0276127c3db413b931604ec399457580c20aac2608517131e26cc06a8a47093e15746d945178cea0db431486f50d1a263c2ae89ac89830b940e087de870b121424d88711d9e21aa155c65f0cea0db434a83850556197c030867506da130428b898d01aa33e228bcac50aba262a260c385055601844d584a5098203544d48ccd14ad130677e898a870b0aac56142d1931a035431c82d6855729bc03082e3055628c40308a6f0556081474f89ab11b20cb449542ab81aa08563e9854d13110816146858b02bf17ac31485cb0c1637043eb41418b1a2582018c031005e15d209dc493168632da07ac99b01e621ea030ce9f163e0182074c20505d90186030821505a219d4074805911f6220c19b83230d1a2c1c62140e980c2085434b8097028101960af80af1d75018658f82d101ea0aac07480c100ca1d544e986f700b2025c4bc8953109e05f410a831d00c2237419a83230246324409e406186ba0cf4060817d081e1bcc66180610276050c267812a855723ec04b86290c5a0aaa032c0f505a20d6403280590c5223ec155c8e31dee23e2032c0e902fa0d6c1b88097109e25e407482d111f6254c0be82150526237419a832302460c8411a82ab0dce0a6c66180e9018205f43cf88110f260d7435787af0d961b0c35f82930d2e14ac1ac867b021a041c03285171d7619f436e84c1099e0e12032c0c108762a2c1fa87ed003a019457240f5963e2c94168821501d21d544e989db154e2c4c1ac80e905a203040be80fd06da23ec18d884f12a625e445e8917149a37f45748cc306460b9c04680f502d52c9607482d102fa2c9404b80591e960dc2592ca2711792c4e07482d1018205f410a8335147e1d544ed8a4d154f025c30a805919622a5e34688f4949b23ec5b688bc947f05f45138d0f06e128b60ef82d8943f3c7448945558b7e070c2aa467785e22a5c5ef462b85e20b9a168cb1f05a113ee0ef8bb085a319dc53382d1042a03a404b86150c5618b445283091d363a54346817d120e13ec488467781d219dc10a82d1117a0bc407e8445194234ba4e3c345138d13ee2148a3f19610b4610a80e901fa0db410884fb05a218dc18c862186b233ba168c4fb0cea188434b862d05a1188627d82150c4218b434689168c4313ec04b8a6689f713ec3108677179d13ee27d86770c7a324a4fbc16b1bba2a9c17644fb86a620ac34b8677042a0cc474e812313ee18f427d4a1b9e12140c5b783e893ef19dc49c44fb842a03a414b89b10bd6162c27d889b02fa286c0608673098a27da50dc2970b82182c3f1875d144d13ee27d868b9e12140c5b7897a8cef0854134c5d71d3d08561348059042a18a467f4215842a2ffc13442d197b62ef210ac2690c4218a464a821505a2284460142d1842a09a431488331175085674f821505ea19d4074826905a2327414b821105ce0b9406f81e9040e19dc197892b01661eb45f88a1a8cef03a41348613042a0bd433a82d1193a0b9c06f82e503d21a2c33b889d111a165c7bf8881146a0fb2345c297022203044b3859714350b4617a8a4d0d09085607482690c52184c33a82b102220b42074c67501d20164314862d0c42085450f88fb11c623e405083010d15))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc04d85490cea0ac404b898f04db121430b409b8062026c29f89a51936057e4cd81379d9e259a04dc0310a7e026c030898f092e169c7cf8e02813700c445f8e03006201844c784970a7e010c1a9882b01362e8c28f85390859026e4b3867504de266c030898f0b2e012c295809b11fa165c14b804b10a625544be835d06b615244d985eb073e330c09b8d991a0e073c71f80e5016e3e743728108826f1c5438c89ed0fb604da04dc29705ea057c04d8d87113900c60188ea283f3241c4878ecf17f907b617f8eb482ef2e8c71e415f85ea1092018c53f0a9214fc13684970062169c7cf815f008603f41d381dd00860d644838909120a209c4148915121e16242f58f7f118a39dc0bb888483bb125c6eb4177817e05f42f5805907660d740f640319d3e09b424b853f06da010c07e815f058605dc18a8e1f04360e9c2958359114a20a448a81dd006239dc46241778a92086c1d384970a56010c1ae835b02ee04d427b82e9085a07e445d896312ee0e1446d442d8a3e152c63242e99cee0ccc40c421b840a22ec2cb8962840b16242c588ac83f30d6c1ae80590bd63dfc45088cd1196207c46788d5052e176c21687e3073e04da0bbc3a705b600c445d897712a2212c44c8297017e289c08187551986274c329403186b60164222864b0bd605dc3a9875513da20144e989f11e42335464b8b0d164238042e484af0ef6139c38880bf058e0ae42b880310ca607e20bbc35d0c9605dc457881b115622b443f817d017e0dc40f688b51b22141c64b880913e23ca471484e51a2d07b62f58a231c8e2c347ce87f682ef17ac02c864b052e289c6948177091a35b444585c90b86176c69a880310222c842578c9682bf09b429f815f03da125c2d38f9f1af507b624b83091c5d057e74f826d0a7e057c6bd8549154607741ac88c5065a30220eecaa10b960a5c33a8bbd074e192c1ac858b0bd628e4483860b0a0e1f5c6c889ed03da29f20afc26d0a7e010c0af88a31e9615244758597009620941d388f903ba230c613888302fa289c3ab86ef0e3234220eec5eb0c52165c32585cb1472182c28387d71b2227b45ba88f282bf125c17a8cb71c3e28d42c2815f12460bd451a804303ba012c7a282051199077617a8297043e1c643ab8a27043608140ee832f1131057e45d88a10526057a136c67506da09b4174805900190ba6136853f00860ba42c788f11d3e03f418481e31d09163e04b86290a9219e44d042e984da14fc0218e9f06b20ba44ad88f1130e22cc486804b05ea2eb40c58a3501be234c1468baa85d30d6404b862905d22ff210dc2f504350ba604b8679108625c44af88f5116e0ba476d832f112909b629f80431d3e163c02c809712b609b42d38059012e25244b5883b06b20d741ad890d05fe3bdc1728b6b131607a44c285890bd60e6c51187bf0aee1fdc5be842c84db016404b826d12b5176e3ae873b1a52330c17cce111c7e02dc6fe417382fa02fc5bb8ba7021a073c0b9426d86b6016404b88b3009625244b5883b06da0a5c2cb85df16aa071446982f91122303479e83331e1225b42ed826c85f3165c02c8097129225ac41d85490cce0be22f8c06115b1163e1ac858f00c224322c7c67506da163c2d382ff1dee2dac2b3809712b623c44c58d8f0b12234c747815e8b1f163c03088b28b1f17c40be858f038a01844ad88f100962eb46a88a2701be02cc7aa45f180c223c444882f5065e152410d820503b9163e0308297144e256c4f28c8a8b1b23c405080968a7f26b4021858d00b20b0c15580fd0cea0db43258605090a0d6476b89130be222e477c8f9f0d2a26a41d385851b2217ac283853f1efe19f472888d9102202cc06c80150e763cf42c746058b1a0aac33a85f11e0a22e417f8733144a1812399c2ff132a258402184971dee3e7c4d485850bd60d4c7bf882b11b2212461382e7112e037c0be80bf1f3a1b94083471799a61cc2379c8b71dee268234bc35b01ca330c3f886ec8be317c42c6467b8a1a3e1a2f8c9610086012c4248973129e211c108835306ba0d6c41585f1039e2224613889702fa02fc0868ba702e71bbc3f8875702e517c6025884912e62ddc44b8c27070a23622efcb69044212ec70987168b1b26b4155804301fa23dc424858d0bbe22e41848e53179a2fac71e45df8556163402186751e0a2584025848506da0bd434a8cb71496161444b817d144e0a5c3ab8b690dde1c640e2821f1aa207a46d3458d8556163445c86751d8a3c122e8cd9f002916364b08043009626542c6899f031614341ac8913175a037c0858bab0dde0a343da88d9140e0fb22c6c9610086012c33a858d112e125c525458d9e0a125c17a8cb70b0a0a5c4538a268a2f121479e8934884b0cbc5b843b7890a3b42168cf3d1de90aae030898883fb13ac56b404383fa010c5a341fd9356010e021867506da0aac16885171b9a145c1db8043055607f458a842500b219d41b686f505a20c045228f2d1e9222ec425897712a23b6426284f71642250444c41fd80860aac1db8517084a016433a836d0dea1a340fe45758e7626d20fec04305560edc28b84250cea0db416881fd1c06016433a836d0dea0c045228ed909d614e627a84fd8a9625fa0fec04305560edc28b84250cea0db416881fd1546016433a836d0dea0c045228ed909d613d460d41fd8086) (ReplayFast.packedGroup 6 0x1524277c35b04eb23dc45c8043129e25cc42388490bb6200c5868eb10b92236413a8e77112d139e26180310942010c07e83a9097a010c295867506b6028404b88f71e7e22e44ca864b129e25cc14b88471352176c2f58803102235b433e8e0116421724289827509cd130e33a835b01420bcc1378409812e010c4b589490a56192c41d88b30bb626244018811161a380459085c904ea139c2578c971a050d6e1b686750d2a0d6c2a48c6306b7010c07e803102e610241ad84c189360ea478184bd8b4a12c61c880a4881332bc17a8ccd05ca082c651435b8cea0d6c1dbca95012e2b621adc173195e0bd417281b90fa619d434280968563261477a84088417022407c8bac82e700c402180fd06da05cc1ad820b091e0ac44e780610ce203947288e9f066e0362158c03106b605cc1b684c100c203941db835b09823a7c02188f7056222e2105c35b02e600c410584c1001a0edc78144a3869a2442105c03104160d6c0b980dd09363a84006420b86b600c425e820b076f19c4792420b86b60edc2588d7b09462a8c0218e9f03160cd419b8359118a082c44244b186b60cc453243b7806212f424d835b094612c445c80431d3e062c19a83371112130c14b8f39076e2812158c335066e222415844c391aa082c44944b1896223da25ec1730982003633a836d0142003425e44c19d420d6a25ec6750b1912c6134835a815319d405444a382e6267a235c5490751102665a8890876f14345ad8e3101661d6c3dc846a873f39bc05f8c3286bb23c447a88fd0cf2025a137c675131e09bc04b435b9d4605ce346817285630a5c48e417382e600c4158839f06b62c042d5835909460d740f08bc90a963c94275890a873f00c41ad8b011e050d761ac88c486b700c41db85a5056205cc1ad88bf073e0a5c0188391008622742a48a271e7226cc3ac81c50bd6162c3bf8c2d0abd0d6e1a9882b063a00c40b982b100860edc1c889291006016432587f7100a335420488ab10361bf439d875d06ba0d6c25188a1066621fc0be80bf06e20b34163829b05762b5466186cb00421e7c37884b089470b0c1b68257073e0d2a204c75d008600c42048353144e20ac73685db088700a440f8c27102d1026161836d04ae3ac40e6834b100615d45ce43b782e626b40218e9f1172253c42389730bb6200c5868eb10b92236413a8333112d0ac60b98059012e263c0b98059012e00c415888b3074b2c0456c42b1929225ac41d80430bb6200c5868eb10b92234c13a8a8f112109d67008a271c521d54158877a82e71a340b9827500620e945808d7a874b00c40b9827511ee1694295839f1e96228c018839111fa208c0218883144e152447c835d0eb21dfc3ab87190bd6162c305860f0b8217242af81c50dd10e7e27b8f2484eb00c413a84a11aee0b3c3cd42759d3e0cbc44b832d008605f446c829306e21d544f8826d9d6226b20b9ce9f02e60cc4179417382e60bcc196806111a5096610d88830666230a10dc32f065a22020b9c17305e60cbc030889082e70aac12b803106da04d41a58d550be100c60b98031168d07e64fa8a0a82e700c44d5413f9c3e0e9a072c8f100b219d400688f0815309d404b8986806300c4021835306b220ac09f80e5015205cc10d868d03f2244210dc0fd05fe2cec5cc82e7088605ac12b83270a96094a072c04300620d4c415813f01fa039412c817384da14fc02c862915050396021803106a620ac1ac80e5114a241c48781730cf624420b9c68d0061039609f81730cea028429f83a501fa154434685490cea3cac534835b052e086c1cf8959128e257444680bf1e72289c60f810303921d5c07286ef020d0e7e14b804b1a9e0e7c27780bf1b450e7e14b8a691326210c4a68895134202fc79c85eb073e307c0e48696874b1a3447a85490979082e05f8b5a82e70cc4105413f81fa19d40b980a9074a0edc242868d027e0bfc6eb8b65074d0ede33a836d05e6016429c43a592c20d640b983a50cbe03f41db85511eba1f721dbc35902e602a41db835b0d1a128c53480fd0812244c221c68d05fe3bdc173816b06460cd422188d688130a4c1b88c1f0eae1bbc20444a39126221444a8ef70bb1102605f8f39021a041c0e58047129e25cc0728994876f238c17f8a25097a2a5a1d2c6750152028425140a98cbe0c2413480a882e7258407e817304b20d641d284850cea102447b84c1076d102676b85011f7a10221dbc68d09861a3445288a1076e0cd457d83a70b022f7417644c3852e29a41b88757112e1bbc4cf80bf1cf913062428ed704ae13042808409866e005433984590aa61022260cbef052624721d2c4c111ed096633a82691d3a1884515868d0c8e1dc2105c3a506b219d4134862106421a34322820b0e3609642c185bf18e105ce1ac84c312c203f447b858f02e61a342a88911114a19ec48741738b8e05cc2868f87117105ce45a81731125171e2ef81730b8d154631d85508bbf1a3445b4173809605ca2e3c68d112905ce423894f12e605ca2c7c675014214fa2a8c501066e2b6c339832102d616ec6c482ec8a7f025c33a836d11e214e6346800c89870d6433a8269114a241c487868d0cf61c6a246c47f085b28ac261442589920ece2e785c70f010e16266843d185d00c60188b47006226aa174c551074d0ac64e982f881370cb450440318062)) (q (ReplayFast.packedGroup 6 0x1d5439384430eae1bbc1aa8357097913064d18c311331110e1978443113d12f6190823504c2097c36481c50d25125626f85cf1ae511ae039807106d509564a98bad1209001e02283710eae1c640038bab01660952221c8950d0e226a20dc91b1c7626e220cc9a31db62442204c5cf0cd50fb6000820d06e218f43aa861313e2172c33140ed814a01c4003804506d602e40768baa841b0a4c000c001063a08341f68755081209cc1b843ed8182029455883ec8813058400043ed89c61bdc09e81230df60ef679b88d682c3138c0608161052b0dc43aa89db13e209be5c78a1482c3085c01684e3018209bc40187fd0d721bf43c7810d0286114c04a801707f20582137c217005a138c0608a150cd62e3c3c986b90dfa04340a18095002e0ffc0b0420d841a09cc1b8863d0eaa184c7b4420d842e058c27180a5156e0dac106874b06e209a43aa42178ada18643c6420d89c603041b5874b04d21b9c676810d012a1b3a0d1c217167d000610d800104e209cc1aa83710eaa1d5c37781a3042e2cfc14a80b308ee2ac45a2826f05ea32bc1728edb03723cec106426f877a23120d1c63d0c46350463740018346000410b8b3f04de058c1f643bd84360ef40f28c6e87db041c3778b4c877b32bc6ff43b795621ecc72043698c9e1334368426f8346000410b826f167d0d761c283f514a509be003829706e21d543ab89db13e21bbc1588e01062a345210bc21b1a4211da000c1a30002058c08386410dce1bbc4f8875706e218f43018f348003068c18e80a50002001c2218ab71645001e67b8b331a5100060d1831d014a2adc1b5874b0e9e085c3678001000e002440f88171e7a1fd210bcb3f042e18f41b886b10c2618543aa837d070a30bc4f884df1c021e0210bc21b050e025408686e713b627c41348cdf0562137c31e8b170d4e188c79a8f090b5e0b042e08c8f04dd068e05981a3042e0d5c14ac477043624ac71b4217814a068c0598217167e0c7414a88030eba1ae41b88ced06d10a5618a82b1052a068c10d835d0cca19341908d1304921e8c20d8a5286bb1354052835d074b3ccc427435d89aa0ac40528e0114a634b469583598d0e254a14ac1a30166085c59f8d290eae1c6414a804504362eac12a82f311ba24ac46242f396ce26ac1f6891284d327c415889db0cca19ac5f28d1b0c9a0fdc353425585ba33ac10c4217843628bc23b41a381660bcc1ab816302ce18f4309835903460dc43aa89f10ae609a433241a3816618f41ac8613043609543328a4310061ae40858641042e228445b84ed0345095605984c509aa09521acc623043628b41604269898a095660a81a3843621fc12a88b7034609a2179c0b304360c7405282f30c7a189c591881f16ce211a18ac4df1c490bce05c831d014a02341798255008a0a5431e8ab7175618941b580ed81da1aac3a642f3816618f4311862709f60b064628a1111b50ac63278f1684eb23bc593426f98c21f72134c87f11423c24606815700da22c212ac81d10fe2aec45041fd856e30fa0eec55307d105ce05480e5819a074416640a99b961a8a052cb1f0019025e14b8293117a32ec46e4061866219ca021c4950a9607f44e0400d808600345a34043801a26aa018cc2f0fca0b0471c400d8062010c07e8675014a003424789cf00c20374054868d1c7a0e8c04b8e1d04aa36fa054c359001a0184018848f012e0e4422f80b31c3a02942d580dd139e05cc48c88e31252200c39d89fb059a20ac0e2854b0abe15342068b1a812f0d6401880a5001a123c06e891280c302940068031091e273c1b6809700c21a340724097814a0034018848f139e02a41798059012e0e92054c0a5001a00c424789cf04e90036006854903b9003601880a50b560ea4054849b001a1a340ee839113d20f2c02984191e49003601880a909360ea40068043014a16ac1348add03160d6448c890f122614341c88929079620042108ce684d300c4054849b075202942d581dd07220f2c2a28f2484173cf441541dd801a3c0a054c675076e00360528ef70062029417f8e0502e619d42b38097015209bc346800d095232ba054c6750ace025c01880a505fe381459d8173160202a400682b11255029605281dd0062126c0b98fa30c2e0d4c105882a83bb00c4052849b008603f41b681dd04d20c545778031014a010c07e84c104d3010c13480fd06a620ac0b989f7064509a60b9804301fa0d4c415832302d639220eec031014a126c0b9804301fa07741de804301fa00c405283a9055605cc24d81dd04d10aae24d84bc84d305cc532820b8aaa0c820eec2f5195e32dc172820b1ef902960ee836d0be2029403080e4814b00c405282f519660aaa052c0a503ba19d40068269076d077634680a583ba00c405289ad091e185a1adc0fd01b109d6021836d01ca025c02c835c83bb19d47488031014a010c07e81dd06b609d42478ace84eb077413a435b83ba0bcc02c840883bb00c4052848f008603f41ad846b0b3e0e8c65b81dc88d700c4052835b098611ac78144c39c3a152c4fc446b85ea05cc1a982e510563a04190435b80c200c41ac890d1aaa2622052c46b09860d6c02180fd0062003405289ac8987010c07e803106b611ac00684ef014b126c05244a1941e03e2235c4e70062010c07e84c3094226b4052c5a5072211ac05244e789ce) (ReplayFast.packedGroup 6 0x210c4eb87570ffa380418a82b11a2e349c69543498002070c1608355105623b447a818b09aa1994401875d0ee6230c0b08e628583238c7058910855b23ec70589a2814f193c32680a6852b1a1c47d41c38a5602940e18f2f122d09be5db84df018e0eba12dc15d02c6368210dcbb709be031c0c3829b075d070e000835506ae1a1c4a9884f12f223ec088caf900f3275c3ab87fd022101d60638af900bb039c50e4001814a01d409380750c6e197c1b6807900020d3c1a88699043605f40e1864100ba2afc60c41c3843605f4290863d0c8216542c9805d159222b202eca630c8228440e1895112ee212c02e421b8ca230ac10d83710c8218f43aa86150c4627c45c08663182a172c0e18ac6847718f431b86251b5a284460a88b4843718f432086150c462e0460a829315a2070e16d8a1105e20b0412d89be80030004415407980ea01e41a681bf9226270c3204111856204067008315014f294c68b8d2680bb194414985cb0cc6200c3ae83710c7a05f430a805c80f3000455b890080eb0004415834f06a20d3403a80790cbe3a4203cc0a5123626e417a82e503d2255c42c898110ae20ac32880a7133a10ec5c0889f13de238408088c1051a01e2080c91b020a26e2053c52b014a21644c08b6b0b0a029c0888297113e27bc47085cb0cc6200c0808a4e814f02945bf4075800220ac1a68351069e317434380a7175a037c0df81c3042e01d410d8d4b112901d63288d4b052e25c44a6884311ae264c2e5843b00e9070e17a82e503d219440e182571a9604446928eda84370d046a58418838719446a5829712e2235c2e586631006267c3ae8cb306e2257c2cb8100837f31740df8257088a03f47538caf1aa20d0406d41bf98ba0bd4172882b0d0e194432f836d037e070c1a48419125632bc05981b91bf61f3a0e1c2f5026a041445a88b7115e29d440d8dfb0316135414985cb016603143328d51100620040e2872d0f72098c6a6824d1ba106fe41586510cbe11141b680fd037e0d245a941bf85ea041445b8a750316135452182930b96199428387ff100219fc3bf87b90bc6182c5ae8585115a123c65b410585ea3ad2053c34f069a1a1c32889091222062c26a866510061d741b882931a9623140b088a5110a01ee1848b8c80f3172c03ac6631492017632886630ffa1e3c401872d030e2bf4361805d04c20e941ac405d8ca208ec11b8e3906b90006000841500ba25e403a8971031601e444780c1076d01e64bc807512e20cbc190818b106e10541db80b3139a0b6203ac0a50d0e260202ec00107ba0f6c1ea807b00f201d420b841100ba344c05386fb111e048c0be80c109c604f437c86b70f1e200413740a7865e2bec3d3405d8526172c30687d913e23cd431e4001814a00040be810504362864052800102fa041410d8323030e05d418e80fd052a070c591827100ba11940b5821b014e23140df8a7080bb05c40be818b06da03f458b821b06420c8c784805d0436029e57d806b978e1f7202ec12d11ae23544628521185619fc045813b0b7a0b9446882f109f210d403582ad0a8e029c244805c8387086c40f8afb0f4504160828abf03850ee60df8014838700040be81c304ab0cbc58b41c3814a0c8412a81c30f89049e093863c84ab0a54000818b064603f412a890f02d606fc3e74255864209540e187e8876b18f43118bd084ab0c8412b852104aa19fa14acab7020906de26f8408820b0294000817d0316041410d8a1904360ef423b8afb0d0e1fa2082c00106de062c0c3817502fa02940db829502090e9626f83f90895041618e83a5020a2c8a15ec1b90f89041613b827d0836172c15e82b11c9e0c543bc87810f0a1b1c1ac87270fb2182c2cb8104857b1ffc3bf88030e5a0984305860d0b2e0fcc21883590d8e1e2212ac1c3178906de000836f0316061c0ba817d063a029407e82950b9606dc232843b057a2c8c07f82b11c9e0c5479a83b11116095419784a0876309dc13e87810d3a1a9c36387830f520d6428c87250e4e1e543ec846d0c1a182c1d8810481ff09dc13e843b0b961fdc40187fd0ffe1e54396878f0efe098412f860d0c1600841f980630d821b0c3af8785041a04146438a8b0762146407f846e857b00a4427882710360bd45f541b78b960c741d2844308362c8c191827904ee048c15e82b11c9e0c5433187790d3a186c30c87850d820d6439287290e4e1e3c3ec820d089e02cc05c80c513b233ac0db435984c2097c0108062857b09dc13e85cb0fee200c3ff88010e5a1dfc130825f0c1a00841f980630d821d7c28d83690d3a19342dc429580020dbc1aa80a502fa062c0c38175074a12ec57e83a50b96110c20d83230642048c11a8295057a0ac472783150ef10af615e80030b9601f43ea87f710061ff43ff873d0e5a1e3c3bf826104be37440d883d909be0fcc1fc872f0c1a14a42b182e101fe114a14ac2950562393c793866a852b1fdc40182bf0e5a1a8c130802104bd04ee2de8d88820b01cc13e8a3680e3113c106836b00e2058c082801d009e0ee409d420d80e609f4306860b076a10c2000c00109c603041068294800300041f6820d06e21d544f882b11c9e12542e58f5b014a0d6220dc953129a1a1c4ab435986e21d543938443064208d4130825f00420c7425e841908360d643c086c70e9e11ac03144bd86e2))) (q (q (ReplayFast.packedGroup 6 0x31543aa875704a20fa457a87270dde0fac13086c9021902be018800110a625f448c89a506aa0d5c0c5810111520cbc3b98293113a1d5c3ad80c109ae3b4c37787b916a21df429b80af096e231c0954101800226940c5891906ae0d544be885301fa0c8c0918a2b0262040445f8c69052e001c4b38d050d5217d43a987691fc626cc4f6839d0b162cda080c4e11b1e227446f82931da500c6000868700621a0c4db8c150c7a22fc3118a11136500c6000868312321a1c018408989ae04f2041c1bb0fcd01e655b897880632adc4db4001814a00040188857130223fc4ab8083069e0d4403c4083814a00c400088ff125e0eb44dc898110ae020c16d8bb709c6227c77088c102c20baa041c0a50062000447f89571302215c48d835506ae0442018c14b087600c402c80c70202000404181c300620eb41568059029610ec06381031c16210c4a6884512e2119416d892501122edc13884e3112a051c45b816111ae303455d833301023c241f48527035619fa0a3c0fd05fe051c59d82e70cfe05ac0b783270646149c19983e704a5051e07e82ff16760b9c06f816b0f1a0c9c191889506662f12018c14b0876020c00088ed104623a447a818b09aa051c328834f06a237ec5218665018a200c40086b90f72352c5ae8d4d0bf21b2c08584690061051e000808311ea052c23281c311ca051c26a818b11d223b40ea8f4b114634146b98c690eaa17242e189f115622f9415880c50eed075607e82ff05ce037c0b582170646096414985cb1ae5052e041814b1c1630da0b0c5cb018e02945ad816102ea061c6de41ab8106382c5db84e3112a00041d6882b055a0f946d480831c16210c4a689710436070c16d80a50526172c1378175164609c413b841f02c215843794161839a3d9c53f8b268297000404188f509aa062c41188ed03860b6c0a58651069e0d446a5866510061ff4400875d0d721e3c3dc8d051f2e321470c8b5d1d761afc5988b50829720ac0008083029623d426a818b11da070c05281ab0a0e059c33f816106e21d544f882690562392a0d5c18b1c860edc3de80c10eba220c3b98cbe8297020c0a3c65f02630db434c41018ca207f2041c295075a1a1c04140ff88ca3634656888681132edc266821b0111020e14a8059018e020c21d8103176e138c26f84cd08ca14ac0e182db000202941b680fd12a6213c4bc889b04360224139834f04de20ac08080e902d60c8c19988dd0b9603fc70083b081d303a41604101814a070c295829500b2020c21d8bb7099a137c27180c70206213c4a9897904360b6c044834f105604c4138841f020104c6139889b12f2254c2d78c0d11ba172c1d841019362070c16d829501062edc2668953109e25e410d8059018e10ec0818089069e20ac271889b000202941b680fd020222f418d858b09723a0c1998f368207059c12d41019362020c23283a9052a213c4a98979043621445db84cd0876031c02c81c305b619fc28385230a86150412d808904e2022c080896500a62b9c1e94101870e1e5c24e4089814a2c8c08089d71895020e34380a50a56106c4cc84c10106324c1b6800101fa0c6c45e852112f2213c14a80c713620d742c58965091202241f385f70b7a052c081815906a205744158a4d064e30340984103852e031c0e180a500f20b6c0818b228113070c20f828305c9020e29584c10bc62664290885112f2213c052841b04220e944b28489192626c404183e70bee16f40a5808902b20d444158321064e051c098414b90a20a540638273069e20ac1908327028e226c0be84e306e23ca43aa4147828e04b40a58c3b0115022614a808900f301e46254089852a14ac0e182db014a20ac591836b064e061c14d87490e9a048c1b887690f421d6c1ce851b06d20f6a041c521074a259424481c319260f544d882110bc621444bc884f052a0b6c000865f06da03f44bd841f095a147c138808301120a041cc83db06a220ac1908327025e12fc0d5834b0a8e0f0c1e281d487b70164052810113ae1f0c63e8c4b05720dac2bc89f30e9104063ab87fd02010f561f183e50866107c138808301120a041ea835110560c8419381310296051c2a343d587d60f8c4bc884f052a031c0e182db07b6226c098817d064e0f54415829b0a610f6e1f5885112f2213c06382db014a13e42a3817107aa0a6c1b885310eaa20ac1b589d315761d2420788dc87ab031c05286a916461944625853112ea275c1dec7fd1a2d0e96290829519260d765db84e31136213c4bc83870fb20eac2f189b1074e16241ae827104e60d3c20f860b105630342e588dc86bb031c1c386e7075e2edc26f84cd043601640e182db014a0d7459183a514a50ebe0ae8ce4874b19340fe435d976e137c26680c70c3a11fc63e80df0e72275c08389fd0ffa05d47dc429580020a541a4ca6319fd0b0618d82e682c300044768273052605841498f4b1186096417f8a2515d2301c20f429580020a520e1c1c300020b041d688e285832adc0e1c00103860d3c1a8834d11c6312c4eb87fd018e209c482890915660ac426f8e011a2e344452941c38002070c160835706aa0d241d28e0b15f225c44a6884313ae1d5c3fe835c874b193c32688ed104623a447a818b09aa31b429e87bd0f661d744f8835d862a029a1a4c00103860b041ab83550692382c57c8971129a) (ReplayFast.packedGroup 6 0x226c46e8d5b05260ae460f83710d4a2f043aa87590e961aec3c189db17121dfc1fa8cb1099e01c42e289d880ef0db407e82e706360bb410180e90646048c03c889b0112301c20f867f161e05b403b408991ba0a4c76988e680f30c84173831b05da080c5078f0900f204ec33f80778d06149a013c0110d06009c0c5807680f30c841258323025a03a417382ed1c9230ac1118225011617743b54027815e01e400380590c7a001c02c8c7f0022031c4bc895301121b9c4e989db17120cf45938c7d1896319c26984d70c3a0ae4415889b167a0cdc784802713b216bc058408992a625e4003805918fe031c05283af020e04340448273012a1abc75d8b23067a0aec21f86dd0e6232ac32c8a128113307c1b8875513a60cf40d18c7c807b031c0868107075e016401e8c4b056e14c43988739012a27f43578ebb0cb6334201ec0a516460dac7cb803d0e9203b43aa4079815e0044003834d06aa0d5c0638af90e722cd408380e113fa319c07e84451afa275c3ab87b90d6e0ad45d3802b014a016431e837100f220ac04a86cb0d5e1bc43d7812b0a3a0224263889b066e16bc02c863d1e1202c64bd8503135502be008868300ef02c44d140319bb2011c018401180020404052801103162d82008c007018e01dc000810100b210ec0818131123225544be885302f602bc0a3827d04e609dc51e8c1f06e21d543ae89d313b60cf463e8c6715160fd430d82b913b200445e086d70e1a1d842e2838918d2074a0a3c00112aa25f442980a516460dac7cb829b0e921d5460f80ed8fe236aa057c101000202945b040778002040431b80af031604c448c8007018e05ec4968077028e03b444e86e709ae2e2203bc00112aa214c063807704e6307c1b887550eae274c377833d18fa041c0d1c2b9162105ee0638001189614c439c8297166a093c45f41478316000418e80ed0dde1d5c3b98be681db000448c80a512fa214c06383af020e2c8c06f829b01da35741734131800e000408080a502622d5c5b04131800e2be44eb87570e721ee44fe8b350e620ad41ab8355069a02940808637000225f442980c7015e062c5d98371012a356c027c297009d04060038001075a26da058c3ad000d025e2518924810710bc29e403f8c1e309429d40318ff61472003c031000e00fc0418abf11f5020e3408006807f2afc01f40658b7a0a0420f403f807e0b6c3408979012e1a0c4d1818b1a0a1d543ab875b0e4e1bbc3dc824d01062e5c0838bab113602cc1a28cfd05b222f403281c51e2620ac1a783510d9202c433985c104c60bcc46e40b1909e254c26284f31ae214da041c03f01be0bb434081c1150101960c58130807f00fc3408683122e268c1a6835506ae20ac74e83310642048c11a804511363c24662889b031625e4279897b00c20fac0ec85c111ba1dcc149875517561c9c3648260808b062c0608b971cb6022201fc0e7028d001e0188abf000223f40188465136e001c07e8001136e2eb40b580df014a0bd4172897d10a62d840c58065125a0d3c01f8001136e0bd405282e5175a037c07e816b16c201944968351069e062c4aa897d10a60db409a8c75020a237c74988bf0ee62eac3aa87570eb6011439386ef0f721b2c5a8824d1c721b2411b81c680cb000466486fb113a311446f4007814a00044be885308ca2464605835501ce2d840c58007007f22740608b9709ae1b9c37786f713b61d5c3da814308a61dcc7cb84db0161001e0c58001069a24b41ab835512aa25f4270832f117e0c8c14b81231a0a2eac0038753007e382439e82bf03d500c6018834d02020194479890f0d0208ec4cc4065820200c4032808282c31a040804065869a0d441a78065037e3054569814b98561742032c683028e1a0404b89a312f234140c587550eae1bdc377814b117a058444d80c109ae2e5c09e817b00c9058634086831346025c68287570dde052c45e8c6912ca062c36a875b0f7209343aa8727109e254c4bc8135068a058406f810717563c4c05980b90d921aa416c8acd0d46071446e823704b9058634082ed02c20f9c29285a115e6360a0b0c9ab068a140c0ff414b8c560bc406f89c7172e226a0a3c681122d04060008cce815f269434389b6806300c4041c083069223ea041c0010d0223f2018c0311055013e03e87230d9e1ea435486bf021a319c0a3851d047a3764001804e806302bc01880830d0204040c583b51345040604183310d0219dc74e8123020204c40a580c102c1052e60a833110fe3c243208587117622e42818d968263025c68287570dde0cc409880b30c720b62098c3311856041c06f83b88203268c60a88b6810700044d2818b010622a41978773113a1d5c06086ef020e037c5d6813081070c840988083195d02be00080af13362a943408998815f00c405786810202062c4888ab71345040605783310d020c841b680fd02020c642f981bb1df630545404101815e1a0474e8123006204040a580c10e8e058604486f90f1e2bc4658414b86623a7455b88851e1204b474c82d918aa287a0a3c6cf0f52319c0868cdf0a3a14ec6ec85f9003a113c30c86008203084474e81231346245c4bc835506ae040406084d701121be437b86ef0f1e1d543d9810d08a63e5c088cb5d1f3504064bc821106620c8411a8e9d1136068c7848c99025a1dcc14980b31502)) (q (ReplayFast.packedGroup 6 0x234c0c580fd0b4e01e446a80e70146200c4f187530eaa1cf44e982e113ba277c06180b703621a6a03cc4851dae01e427f84f11bdd01d60218c5d011201d466740a3856a01643ae873b0d721d141b889df02160b8414381c5045901d605180e300ea1dcc0708755098a274c72880b313ba23da071c0e300eb01d407386330ee603843a987550eb2172c149879513e21dfc331861908e2141c296846680eb25bc4a588f3107e01d2071c0fd090a3b5c03c84c501c31dcc766875480f3387403c40a3800225ac41d894911e201d603a80a2811300041a6882b01120cbc4598321141a06ec51481e68147062c682875513a627c44ef89dd1c9e072c0e880b70d461ab41fd864f0766276426c8d7280eb0d5c1aa82911c9a27fc03a4079802a0ba46eb404380f2010c0588675014620ac1a68f2e814719d45b086751e5e028c053c68711ad028e0008089063a1a1c47a884312e225340c3817506aa0dbc365871f00ea1cdc4eb872b0eae1ff472785cb0cd6198c05383fd04c2098c0d9824080eb277c0e580e08087245c4e48001122e26dc46e898d117a01e41b680fd03f20c5c2e589ab19120d54000898d134607e447d8075030e05d42b080e300861584000898d134601d433a80a301d1038e4d186750b52038c074c3a714e5038e4bc884f0d5e1ebc02c89530b0a16a42ce896513621d041cd81f501c21cc44eb87950ffa11d433584af0a3103864ef81d11c1d028e4b2839b000226340fc88fb056a01644bc884f030e05d407e83550d5e1ebc05182e10e861e74239847509661462051c85103d2285c05140af869a244a03cc079105602bc415868709450306000834d121902be1a6891680f301e405780b18d0e22da057c6750002022479780a18cea027434389a511ea25344b8884311ae172c02c82b5052635cc1b884c50ea61d543ac873d13a627c43bf89df13ba380433181cb03a202cc05b864f1ca21a8c4ec89930fa20fbc07386110c1a0d5417085650a51027600080958d0e261a044c32f06120b4c5b884a880bb01744ee4079917a000448b89a300ea23744db898d12a625e4427831d00f20a4c2e5837117561d5400c872713a627c40fc88fb016e277c0548e0106aa0d5c0e587210d520904047826080f300044d1807511ba01de0838293175101d64c680df01ce26642408a8480e3149423d406b85b22d9c68e406181823002022c3a70089013e15a82b712010116292848c807b3d643e540278b4e1f2a008c2e305e22072003c3150562345a000c02700ea0294000800713762d84008803d008a24bc1a1834d11c2246c3b98bad0eae037c3778b968023135c060817d002210ec23280a5000e255c4c0885711fe028479186dd17122ee448f81030f261d543d982b70a121cec37e809d06e10116013813500ea001c052844501fa00f4497834d16a6246a01ec02700ea00440528001000e26ec74e85d70246246c0738044804f001c052889f00ea004421d8465000226ec07e80270cde2d840c5803d11fe031c5ab891b009e24bc15b8bb91ab60472027ca0f0c7603e417683210b76362201ec89f007a24bc1a6806b123500f674e85bb025e01e2013c075002210ec23280a50002001c4dd898110ae2d840c5803d11fe02840638b570206009c33984c517122ee43aa82b71f2e34141398b22807b02940038001137601d442c83450ce601dc497834d12360bd456082e480230294000807116c2001c4dd804f11fe031c030866f002200f44e98b89189624bc2dd81131e1201e2008c001014a001c0388b61009e23fc063834d06aa0d5c57c87310e72275c59a89fd0f721d5c0084071800e029402788ff075a26e2027c0a50002001c4dd80610cda19bc22280fd00e22d84044804f0bae19dc224404f89ae03040c580a50002001c4dd898112360d341aa835710563a74091804e811302940388001000e26ec030866f113e022416d806b85ea32bc17281b900d502260528001000e26ec337808880e3029400080071376018433789b9182a230433b80708113246c1a6892f1e1216ec03cc9830a0626ba030c007014a018447f80c7000226ec1d689b916c201e433984c517121d5437387b3007a0ebc1a6835515f21cc439c89fd002101e6052800116c2062c00389bb11fe031c1b68027113e135c5c48755007a34141a68e93066a24ba030c007014a00044dd807500c20bd417280790ce20af4657407985ea26ec2eb844501fa3b7c2244061814a000403a8b610316001c4dd898112360d341aa835710563a740308123098a01dc44f80c1009f013c37c86f70dde1e3c3aa87b3021a114c7cb8a27022101de4dd833106423a740a48d3c80eb001c0528127137101c600380a5137212ac31e404f82fa030409e403d8316029400389571302215c3aa86e71a0a09cc01e4027866e0d1c49788e1052614c2008c18b014a260442b87731a0a3e5c027400782c2001c1d680270316239c0084027800e0eb44a98007004e01d406380590876040c07f80a500e21b9c37789d313b61d5c63e8c4b15160dc413a82730e920daa038c95312f2001c063802700b210ec08180ff021a01c4415834f18960adc29887310e7202544fe86af0cb6284a038c027000e031c08380e301be01d448b895312f2016407f843b08ca004416180a506da03f418e82e70636084403b8337066a) (ReplayFast.packedGroup 6 0x29a403a80b100f603a407089ac81d31214728845f14a2101c07640e18166225c48984dd1e521d541b882731f2e27741ab873913ae1adc3fe81431c0219ac71483ff19b901ee2d585170d0e12140f08bc91e4a14145288dd7097e01ea058c67518ba010c07e8095090a1a1c008851700ea29a40bb89130162036605f88968163277439c8b350f7217544b0407b81c2168203aca6916c224444a68971108601d444a404398ba010c17f8b3b016229e2021cc5d0022010c03d882b01fe02cc074407b808602cc62e80950022363c47e80d91952220c4718c5d0d0e23d44798c5d06aa03e424d807b11d503e61aa807b11d635dc47b407b89ba05f447488231d7e2d742e485c30f7a23dc3ae854906e23e5c47c85ff0c0633c46ed4043802201ec42a8919008623f203dcc5d012a004407c882b0d0e03fc18481df00f638140808643012e0d34081410589ba2d72081c885120e244c75f85c108ae0b5a080ce2f015d03fe1a688e281f3317404a80111b1e238c41188ed11d203644798ca9110605f434388f51b3a137437386ef13e21d5c3da83570cd60dc44e28e4681b3363c242868701b2394422f840719522944076c5050a4a168425f8d9101c30c9c2bf8245083d03666c780fd1952036204ac0e1012903a61848a7a812b000448680951166317400889c90002243400080fd01d239cc21140e9800223c46c789c8812b0254070cc5d000220e204ac001131e004462e80011166038448689dd13ae1ff43ab8949107625ac4f1809481c300044a4883b12d619d44788d8f10560d344868d671122297426e817d06a22eb406f81070dce1bbc37b89f10eae04941b840a793f60d44022853113ae139426883bc81430adc02c87f710061c243ae873b06e20b1414d86cb1c1e1bc40d98a13063e1104094409b943a277203cc9fb008a14c44eb84d909920ef203ac0bf13ba0d5c4eb87570ffa0dc47148e470d9a345a021c34d013620aa018c0bf13b900460218c5d0d021a1c008887f114222fc05088b68023010c62e868714d21a0405380310cea0bfc77b8e0501c2004403c807511be235c46688c301c7137405f80a396ba3ca43d9407580020a4c1b887550eae1d6c4e989f10dde1dbc3dc80750142028c0808ce309b6266c4d9896711fa17144e2839b1cf61dec7758763071501d66768b6112be25344b888f50b9639ec03a4011806200442e840e185fe121476b8bea8163004400a407980f22252053cc5d0d02010c000889111a619d44c78a5d01431374070407580ea1fba022cab313fe27ea018c031117a011434088be808b010c018887f114222f42e58a3f0eaa27c433584dd016101060be849701c623d2018c0410d02010402186750002213c4bc898d11ba245c44d868313461dcc3ab86ef008a23ec05f8d9d13562664018821d12c900c63b987570dde36743ad87b902fa2d742658030808b1a0c4d187730eae1bbc48b8045133236741a680b310560cc464c40458d0626ac000898d043a00044c6846513461dcc3ad87b90eae1bbc0be891712f2213c33a80fd12ca2d7426284cb006202cc23083930a961524022897a806337640868cdb06aa00c204ec0e70dd90106021800118ba0104295818b00f202744c788df12320a4c3b987570eb61bbc3dc80a111fa02fc79c89ad1b3a07142d3899b090a17544b38e1d072229442af840d0bc102863b987570dde00044c78919061226b42d381e31ca6266c7558d9c813b137407088c509ba038446788cb103e027446182b5017e0b1c79489d70eaa2ce204ec4dd01c20004469818b06da03f41848e05119a31045ae8ebf0f621ef44f6875d11b2341460785490c0617fc0f485711d1901e60008891113a222c40b888f110201e42e582930ee6220c3ac83090efe381444684290c22225c2c48b18808319d40748b610cea3cbc053817d01420c2404e85cb02fa0a4c1b8875513e219ac79a8e050d0e257c4a689711086060c729899301ce0d541ab804081d31a1c44a40e381ce0ad46dc40b5930e12144c9404182fa0dc43ab86ef0eaa1c9c3a9873d1756041c3708041016a04e43658d790d3e3e34131404398ba1a0462e804301c6228417f8eae81c7317402180e3117e22e42e580011166206c45588af0d0e22dc3b9875513e219ac262807911460bd406b82d70ab21182071cc5d008603a407185cb1359038e17f854d0d0e03b470281350fd2172c3b985c50b9a25f44aa89670eb61ee407140ed800203b44c740e98086317407c82ff1c0a03a407f8a25014503fe62e8105008503a60218c5d01f23fdc17f86871c0a00041b680e90a922cec3f480a3831603fc14987730eae1d643ad86ef0ede1dfc3dc8ced19c6040403c8967014626ca080c37f06fa251c775895081ff23ac47c842905261dcc2c48d4681f300044c7804318ba03b4000898881db00044a4883b12d619d41b68a5d01d201e447840e985fe169c0f18b991aa23af41008ef481c7062c0008dd916ba12bc35387a509d1028e21485890c2102263bd864f07f501d63f8807480f3172c149877316521d5430d864f13a627c416380c300f1010e02186810086000409a865f1f4e245c4d5834d10560cdc3454043808634da03cce4f0cc619ac30d84d90ef601d616380b70151010e03a88d900ea237c0218c5d0112230c15a8059119e232c40f88a10002)))) (q (q (q (ReplayFast.packedGroup 6 0x158410741638b0634fa0b0c56113cd05262a78d3e827315841d441278ac20e9a085c01314be050c14b804b026a042a021c12b10a2004c021881d012a1fa409c8a5f02862054093814782562144189801314be00343e280eb010e01fc01b8033106220dc0148a45046208bc34087d3055e07140ef8855104a37dc0034143802604ac006802d0f8904c6095885100fe00e40198013153a126c0984139802602543f48043103a04ac42880eb00fe00e40198831106e00a409c8841028e20d42d58a9d0936129c3e987df025e216404e8142828f025409c884100862074095885100261fa41f28689025621440438039006e21642fd8ecf1be6213209dc12b10a201fc01c80330b56123c54e413982562144344809507c6021401c80351a6502560958851012a1a4441741278b4e212204ac0130256214400686870f89010e09588510026025452f800d0f8a010c343812b10a2004c52f8127102a129c1f2808700fe00e40198035153a167c20f847d07c604e2093c12b10a2021c042807f007200cc0008a61071a126c1e6840308b1010e009809514be0a5c41a85970086012c093807f010e02140008a61025621440098497090a1fa40858840824f04ac4288013012a297c02188350096165c00687c5052e00e401a847d1082042c3438844821703ac073812b001a004c3e284290316042c37586ef0efe1ed401f4043902a025409d81270026025452f808707ca107c0958851001a1f141f18085007200d423e8042827704ac1f283e310a2021c24984a51092152420f813980260214293812b14be003433f87c4825f04ac3448850812b04ac428868907c604ac4288095025e21342cd8848825f04ac428812f102a04e441a85a5109104be095885101d6021401c80351092169441a8ee7108204ec0758ee7025d050e3478854812b021c1f285fb07c603ac01c8037002600d42c18d3f012a20d409c87df1dce210423e812b10a203ac7738841010a00e401a813b891634ca09cc8590256214404280390066004c01a81a90fd2107476784791081025642480eb010e0f942fd8039006e160c69f81f310b217ac09c862d025621440198013071e0f3c1e88433091e129c2b887e910821f7c3e487c70f861ae43a2879d1016025209cc039006e16142c58583109904d62c8812882631f4c25380010fbd02561d580eb01ce143404a847106ca0d9c30e861905c235942b585e3109a104c5f68f130b462072097ced7108104ae55b80ea82532134093c549109103ae6158828800f1d5c3fe8357000e03aa092c4d5156504760ce830d00aa12440904105830a0412089c351069e07bc5594111852e01ea086c49117d104263278384820f172c70b41038d1e1a0437a40ff852e03fc682410194822d7207fcb331cf903e6243845c81db371c4e840eb9c020c541588e2081d30bf4100805180a21db2071c03b0781038633284250cc5028e05b819880fb393c0db82b10ef5006e07380c7056a01643c587930e7a1e5439d86b905c22f841648109020e0ebc13c8e450036024c2fc807d07361c4c05140d989ba3832062c49308f902d6170816301d502c67008e291f16294c68b8180814f11641c681dc8147084c0fd40a18bda07c42bb409f80920a6410f409d89aa18b4325850d087635d43f5836706ca06243cb86cb13b62e4406286d8813705fc5e9409793b627c462940958a1a11d203dc18506e101e62d38c1c80eb00344c8800110f9019e242845880bb27b44e5405380a6341426e818b0c7a19045da88010f72181c29e40538eaa27c45da863c809f244c023c34d124d010e33f86870a4d01060598d76805b3174340801194ee31740f68043012a3174008825700f600b4415804f00820d344828827121224644888d95121e062c03c80bf018602dc1a7835101422acc7008663098a1364264878118da244c7238a530d8e3c941b88067120e1d64023809e80831a1c62e402d80f6010c04a8c5d012e014c24b849b14d20174020802d0a9201d202eca69110a246448880e3120d00b662e80950936125c0168041892e0b0c0008895008202d2029c043012e01ec62e8095002219d404d868714d2014c02e807581b2027202ec895017e0172029cd7700ea15240168885017e014a016ca69005a02fc06180b71116205c4478893111a226407383570b121d0405381f6813b00b4489405d94d2244402e899280a729a40f085a70a920ea403a8053005a221448c890709ba028a029c39113d2157c1e58053080900b615a802d013a266a04dc09700860b0c1ad409780f6010c04a8c5d00220db407e8f3d0136125c04b87cb06663cf40f085a71792152c00a807f010a1eac0d684f1025e054a053c29b0dc1025e04b87e88137004462e8687014e026c79e8751002a00cc03f8a9c81370254021807b00223cf462e809b0d0e364c04b8a56814f004462e8095008601ec79e809b0d0e364c04b85ab14ad026e79e854b0d0e364c04b845f175e1172016c18b0136277401680e713ae25bc4a58bca812f062c05987cf00ba1f7203dc04318ba025400880fd0d0e01ec4158097031602bc058834d120a209c4848885123202fc05340798316016416387310e7a34641a8834d120a242403c8918816312140f085a71792152c1f484f100e31494216807080f7317407e8675012a1a1c02180110a2e) (ReplayFast.packedGroup 6 0x20ac0088279012a062c26282db113a289c3ad87b916ba259c24d89ad0b4a32dc20042db898a351204ace87012a1574536409585b621d2008ce8704b60254008885d05b70c2c6f040118c6e004204ace870c6e096c04a82db10ea0c24717845505ad0b6e1848de080870cb4021425b84b62aba165c2971ef5096e19c83051d11024e2878968803b10a410d82230ece0e8458183bf003a024c56f825a8593135433441198b82172c08c88208583135433040a18a12143c317839b0b1210a40508bf71a861794678842b0e0e2e6a050c5890fae1f6c4f6876f1a1a086c0508b9b041d0a0e6a08429009637b41418774857f0cac410419782de37a40fa416f8102065c0b78e78855f137415742bd8c6e16ac04a8b090c910abe0c28d7284b70df412d838a855b05e40c6820e82db05b40f842a385360634217803e81070634041416982d200a2150c3f707e20f02106cf8b1c52194c700820c853b162c60b4295893603aa148cc8d1ad2353200dc01b1bf10a160f9827485071d746f342819872296213dc18516b907ae1af81eb06f5099e5a0856883bf15a45ac856905fa03cc2ad41bd850a00e201bc013037a00da028ca5b1402259201bcaa905fa00dc02841c787ee0fc41dd4173838e077c6c0407d93e205cc03e422b9c7e08220b1c1e905ba36ec0b141e19dda14da0e7c1cf01862aaa08cc2a50b4e0c3c0f08267023208aa063c4d5018e2e2c30d82cb171d09e6733801284eb01645d24173867a05ca138c3571b8e0d54104425984b23c02137c3031b4a1f4a134c0a70025096e3b1820c811309ec044412b84f604aa070c27b01c1044e13d811281db09ec076401b84f6006a03ec27b00f902c613d80b084b309ec1d9425384f62762128c27b1709093e13d86fe849b09ec14e424b84f63bca11ec27b195508ee13d8d16846f09ec711423584f6383a118c27b1ba108be13d8e20845b09ec369422584f6335a111c27b14a5087e13d83e0843b09ec353421b84f61de210bc27b0d5d084e13d86ce841f09ec365420d84f61dea104c27b0d51081e13d8b2284073d344c64201955e03440008a6e83ff369400941fd84e608320fdc62f1f1d02862c580a0813f165c04f4103861a040a0fcc52b0d2907de295843883eb14ac20e41f18a56149a0f7c4eb186d07b627a8c3683bf13dc61b41c7893230da0bac4a5186d051e3488c368287125c61b413f8d0e30da09dc6810d1e0eb45578135801a2e82098c553002504be24f8301024104ae4e989f1067a277c15883151c023e0a094c5c1070601e208cc1751a81045e2e089d482170bc416b4103834a3d7a07cc301092604fc3b240eb98a21922062c465027102762c48d4081370c2c5b94095842200b2045c1bd0025021e0e082e480c7013403186c30d7900de1868c29006d021606a80f880ff143404d404395f6004a003c007038d00e600382f6806f001c1514035800e0a82019c00713d500a6003808a804f138c33540158a22057429b4013802a001e009800703be009c0948013012a1fa40ef8039006a040c09787c5005200cc3d68ecf018900ce0148043012a01fc21c81df007200cc25383d28053004c0818007006e00cc0ef830f04620a94538812f0f8a1a3c3f3864b0b9600a408587ac8053004c00381df02060c3c34787e70fbe04bc3e280950fd203ac043808500fe20c441b8029027638143e7809d14c1042e00980950fd204a42f580eb0c6200e401a84291d9e16243e78b871add040e0038211002602543f48a5f028e050c3ef40078026025400381df02061eb424d807f007200cc54e85a50f95040e0758013000e04643e78633012a1fa40ef81170fce1a3c081810b0fbd045e003801302321f3c0ef80950fd2045c52f868903e21f1208cc1df007200d4242847c822f004c04a87e908521eec09a800701d60a5c08b83710eae1d6438c877f17ee18442d8812903e6350c04f811706e21d6c3dc8013012a1fa40ef8039106200a47bd84d91bb2141c6c88cf10f9d045e00980950fd2077c019803502e206140c587cd0fbe127c571400780261eec04a87e903be04ac043808500fe00cc01a8a6102621eb40f78a5f001a00043e287df0d021f9c26a829703da1f3c21d80070232191c0fa8116800f004c3f380950fd2135452f80eb106220dc01480b3089a1e3c00341198026297c04a87e9006600d408c81f582e23dea0f6c01314be00040f687de83df077c01c8013006a1a243e281ef0fbe07d4062c0c50f9d07d600980950fd207c6767812883df004c0ef86890f8a1a3c3f3864b012a1fa426a80eb0c5a10a401c8831106e00a401a809d02521f3c2f58b8714b104c603f8087010a298400980950fd2077c0758831106e00a40988a5f0d121a3c3e287e703de123c25387cf013a1f7a0f7c043012a01fc21c81df007200cc0f78a9c826301fc043808514c202540ef8043007200cc00980010fbe129c098843903df16941cb41ed83be00e401a80c483d70ca441541df82562142032c56100c9077631a8d3e83b3330469f41d59c5a34fa0e3cb1d1a7d070e21b8d3e837f20b469f41bb9f4234fa0dccc9f1a7d06de2b08e808367158479f41b18ac2374a0d6cc9d1a7d06ae70f8d3e835317d469f41a3957234fa0ccc2091a7d061e2be8d3e8307081c69f4181874634fa0bdc5610b5905de2bd8d3e82eb)) (q (ReplayFast.packedGroup 6 0x275c35a8757000a0882032c4d5024a011440180bd0eba1cec07689e0809f266c325899c807f35941af890e8023004401f804f05ea0c140328937061601ac67a8891057a2722032c011009e0c2c1828201007d013e01f80110c6e013c03280a100ea01c4043806a81430194027803f00221a2403580a1014e080443740a7807e00440008ea901b5028601f8011010f232406d406b92062434000886280cb013c01f801105ba03440438ea503c60a84032882b155e2a44050890d1232221448384d500d60492050c76d049603a40094087810e1a3c34082cc810f013c01f80d100220b74043898f1232332c4aa8853113a22fc0ff84d7155e061414b89ad1512350407c8967040a2f544cd8b5d085232e41cd843b0f6a1acc3b781c70141021e027803f01a2004416e8071155e029c48688850fba13540ed80871056049440087b904f6241c5448912814f00fc06880b300220b7400981db014e021c5448d4101f220ac32880c11076252444888b312b6261426e84290ff2381c2e480a08183135404b8dfb0f66257413d8892814f004401f80b305ba076c043882b0ca226246fd8b4b132901c61058070809f029c4158253009d029e08a820b0d120aa4691408784a60b4a01fc03f060a0b6a01fc03f010e0a9c3e54087955e00fc0438913165e354201fc03f0616347c16b406b830a040201fc0110056347c01f402b8056262201fcaaf002218dc03a868104f220ac6a88aaf00220b7401f820d00d500fe060887b007e216a043c253139101c615482070f9500461658011155e01961058f648023004409a404f8552004a008c00705ba1a04008816101aa004c027806505ea021a032c4851c7a049c03880a6809f001c16e86810022058400981c10a9a0b8417a82cf00ca013a170c2a905ca094c027416188ba118424d864705ae347c763816085bb04fc168402b805624f216dc20b05a9092612480128403080406d42d1828e0b3655781358c6e04d2165c1db002507ee0fd88208087010c41042bd85a22082154cc7310410a9e5658820854b174c41042a1957a208212bc2571d150a663878820806b00d4410406980d2208213ccbb1104109ae5748820848f091c410424384862082124c24910410996152882083cf095c0f3406f84ae01ba12cc26b104101b6036882084a70cb441041db83b62082125c2a710410916154882084670cfc410422d86662082106c3411041082e19c8820840f29ac41041ff99f6208205cc0b9177d07ee19f87f283cb082c41041e39b1e20820b6c245104104c6132882082530ca418181fe822b0d34557410593e20832032c32306420194587816d0cfd01262148b9b0532012430840dd9f2e0d44125828b041101e60988bc2808313740c28078807f00fc02040799c6a14dc30c87b10f2a07ea020c86709ba21bc03c886b03ca2174020827b08520a4c3d987f9104204a45f2407990ce01e40f2885c80f3169443784dd01ba123c438843b022a2a6458481e300820a1c149823310420f1c6c7807910ca17043288eab170503762d2886f09ba18dc006887d102621a47cf82bd10c639cc5dd83551e52275c1ab875501631ff4058403f83ca217443381050526208426e8637001a21f401f886b09360e4406e82bd1aee01e443180b30b820ad477482c6807f219c0f2885d020a0a4c41084dd030a10a401f84850a7a1fe443887b50b821dbc03c8f991a81041626e818506e201043aa875b10de27c43dc866b01b2170441080790722041443541e589ba219c0c28297008221bc01f849b040d01060c283710eaa27c406c882109ba19ac2e08aeb0eb61ee44ed8db5156a28545ae8a991056186443581e51eda1694602855e807f219c0c28637001a21f401f880310021d7439d87b9020a21ac1b8829710ba037415e886313ba010443a403f90ce1374335887501b220842e08f8b176a06144098869007e21742d380791f3e152c1c88c5b10c621ac256835704763dea01fc637001a21f410882971ef60dc443587530eb21d6c6a085a5096227b43bf87b90b160e6401f85fd0add081e7bd886a834f162c2f58429085e1434288822c80930e8462b876700920a8410d412f81fa3d5a089c9af01c3003449e40638b96357a01dc5cb1dd2277a017c73513c1004600888208057000443a40199c9e038200bc28d0eba0dc40bc8dc70e3a1cec0d381cd000a166410c802f040d00166e381cd051a006412c80050e5627841a989ff002d006601d802b051a0dc40b88d051b8e01ec0e6805906aa09dc13e80630ffe1cdc7278f73058a02cc00c82bb05722bac26484d909aa18f4129894912a62414097886880c70734395877f1b6e018a002c02b051a0dc40bc8d051b8e01ec0e68259041e0824395871f0d7e001402681130fe20b144eb87fd002e2bfc00642599b8e0a34682837102f200ac10486bf039a083c38f8005009a1cdc4ef89e115fe0034103401786e205e4015820f0e3e0014128807b1c9e005c103811301c303843278259045d044e107871f001e0f5c11885b2802f01644f08651056e1c5c0894005805600140018019002e0b3439b89d70e561ff42d98e4f0225018e12e825f002e0ffc03141f798b236da07dc5ab094e2e4c02a838f01f5069624d85ab172601541c680fb87a607dc0d280fa84b72f34729409583160b2a008c25b0086) (ReplayFast.packedGroup 6 0x1e04c8675000e029e58f89aa814326ac04dc3ad11ed02665d0803712261a2403ec9ab0c7e1f2c2c3893280eb02fc7b9407393561a04089407182ae2c5a037c5cb1e31018e32581cd00c501762788b1680b70b94173819902d1013e052893c804f21ec2e5829310d2204c02487550fb20dc40ae802710061cec39680e5067a02a4362804f055e3e5c028c20904ee09f41ac84270c19013e01388030e7603944348813067a02a43c387030ffa1e3c396829300921d541b8815d0fb2172c222804f032208242718e7304ee0414228826107f207f2027c02710061cec072886910260cf405487d10e421cb414980490eaa0dc43ec85cb088a02945d080731dba02441318261039616dc120852913f6298c09f8202804f0a4c409886900921d541b8815d0fb2172c0528ba11c0219ac18a82b1004e087410f84d50e0a1f540c880731dba14a4531813f10f101264e9807c802f172c26a866b10061cb403a801680770a4c45288bf1166172c26a8f5b0cd600ec0c681791006072c39d8355067a304a01fc0d7162d00e609f8006802b1a24003c0390c6e2e8400384a7092605d401f801100b6013c6a085eb0092057c00a8d650b960b24404404f92c226544d684290a1a192c26a85cb1bd501265d0864b026e013a01fc0391532001c24981750066265409d8070802b01444cd85cb1475001e1668147174200e400a8311000e2a6454481d900222a4c42388b91bca0076147864b0b960b040378a38800f2e8401c80150622034c34789ad00e226540038b17019639bc401873b13ba2d2c489400781a60c4434789ad09aa192c02c819d0f96001c059803f0fee200c4f6873b003a04344ee8912803b043c00e403f89aa0b0455985cb03c9001e188819d0d1e26b408d811d01e622e4489800700ba1fdc590401d823e01540d1847d0bd606cc6e1401585a22e8431b800d155e0c4401c803f09aa03f45d080991a8207544b08847129e09fc45c809b0bde179c02485cb00222a6402c8015156639bc11340158b921fdc3fe8801100a1dbc3dc861f002a3c7c00e40498852135432586611bd61ff43ff85110a1a142c3b7877f188e012469d409b88521354325809b1ac2198204dc42909aa192c31b800d0b9617242e180111532016452c85110a1a142c144821b0c1e1d9c38087d90fb61f841d089f10ede1ee45cd8e6f031e2b7a04cc311007200fc26a8ba1024e02643248585013625840b288ad08fa03cc48381f30a2a2c8204dc5eb0c521354325842905010266188809b0c5213543258637001a17ac51d84291d9e16242e585c90b8629644a5883f0a22308c56f8b210ffe1dfc307827305120264126409b8c5213544ae8ead087614342f4878f14422e444078b0501661ee406f81e0807f00fc02dc68f059900fe31b8ba1001a250c4d6814717423504093896701fa3b3c4cd816508fa22fc06f80f5123200fc0538a98807f07cc2f5858900220a3c6db86e30fad00e6166868f199e2e8431b8039094e127c249817512b63a5c767800680730b340a3865f174207e41888039007e00dc4c48d410b4e0594050898501f63ada01fc65f03f200e402d882b007e026a069c3111511026e54c81291311016e5d080391076197c0fc83110c96016c54c80110b96026c459828f131206ac1378a39067601bc06c8b1680b700e432f81f900b62e8404dc03706be243202dc0390cbe07e401fc311131206ac544803911662e844ad81271d9e261423e80df01e6029c48640398cbe07e401f83111742016c729803918a22a245a588b9108e253c48980d31532026c1b9837503d5034e0f985eb0c520c4472985850c96034c33e850708f6364406f83991afe0a12069c81110121d1406d8285162e037c71540398cbe07e41888e530b0a00fc0698ba101c622e40cb896102f611ec6c88429037e03c40c381771226041c1af803510560afc1bd803902da06f2071c03f06222e8432581ab024e3644283816f192e07d44048bf513e236047378b1680b7197c0fc803f1742016c1888ba10c96034c3328ba10fee200440287b90bd2187c6a0829512c1034e26284dd00d3360458b405b8622192c45a89950356038c64b8809101a27c43bf81030b9639bc58b8ec101a606740908b21098a3c94034805a8207192c3308df5026a0e444ae40e3862206ac2c585eb0c5220fc325810301c619843fb87ff13da1dfc0d3860881c7137409a852d162e0e0c1c88af701a606744ae87db02421dbc0714103907e252c2e485c3051201bc7378b1701a61e62037c58b0bd618a43fb87ff13da1dfc0d3860e807f0c445d0864b006e06ec31485eb00de040c2e58b210fee20142f4867d0a0e058401f899510560afc08c416184b63642081c64b0cc206ec18887f70ffe20143bf85e91bea040c0b28df112c1040e0dd8037062204e40d2895c80df00dc18884c509ba04d458b80d3033a38ac7288103107a05440fd840b00dd04d626284dd1ac6116a058c35706aa1d5c058411584662c5a082c61d0c322c2c1634089852e34143aa89d313e20be47008e27011104060b98b1681f30a6475c40e9851e172c5ec40db93a60412067c48304d1030610b87ae817b074c00580ce814f0ad450140a183621922043c429046d0066128801880eb09dc7b34071989e26ba035c2b700b2194426a87e4800b073414682c50e6e))) (q (q (ReplayFast.packedGroup 6 0x320203cc039135a011c4c484d5016a0c4403c8927056626542498039135a004447b804506be02cc5fc891280f30c4405a811506f600d40448249064901de2e081c5018d01ce02580f3165602e41154071927a004447b806d80b2009c49c4047803a011a030c2651891014e1ca88b8808f26ac0338043828e038201cc01101a600e4039403d835e1f2a01cc68f005b26ac00ec0110135004e048806d00e1004600e8913002624f4177801113561f2c5318182803b01f4008c013127a051c009893d060a00f404e80f5002624f44c48027005a26b401c88b90022172c009893d060a211c325801d05821fdc3fe87ff10021e543c7877f0f7203a44b08015035a21d46a48994807b00b44d68011007222e414785cb002624f4182884701b21ff43ff878f0efe03a44b0801510ea00f44c48061132a06b400e8026807b0a542c5860b0bd6009a01cc011005a26b4009893d060a00f404e8039002a21d40a3803b8b963afc7028960807300b44d68013127a027400885cb060a262401d8039007f005443a403b8026051c49e40399d7e1e444b0843b1be22652016c0130d1e24f2009c043007e004c00689ab007221d40be829306e21d544f8802d00ce03644d640398086004c4d5800d007e00e4016802b852626b406c88030eba01ea009cbe306da004c04a802a802724ec0528047002600ec0678c828027011c0098b9f1905004e01f805310ea010c059801300ee120c49981410c8101de0be847b01be01da029c047010a24ea023c04703de07b41f48a630291011e01f804710ea014c03c89ac808f305445c830701aa03f201fc36d015a00ac02388b9011600fc02e80911caa077201fc08b008e22e41b680ad005600fc498863d173e2e52045c36d011601cc4d6408b86da00fc07f882b04aa022c16c40ff9356003403386510086172c02388b9051a02b45948874808f0db401f804703ae042a023c36d007e244c0eb82d904aa011a056c36d007e02b418380fd83ae0b5a056c8b9015a30544d540ad858602b4415836d007e0c2c02182d7069a244c67981e68087010c49380fd029602ba07ec011135622e472a8b4e812b14bc49d403f812a00fc01540fb86c20d8c11a40f5807e0b52073c05d08b90096402879500b2039c286802508e2178c73540258f2a1cf4073850d004a09d204fc42909aa07cc51d85eb0c960d942e485c314b22ab414481f7013d03ce025815b168903c60aa8b1681db054458b40e382a62c5a06ec193162d036e0ca8b1681af053c58b40d1829a2c5a066c1a1162d02f60cd8b16816b067458b409d86762c5a04ac0d1162d01b60368b16812313fc58b4089825a2c5a041c145162d01ae33f8ba080cf04fc5d0403b8a4a2e82016c6811741009e3448ba0804b0b7c0b140238c520a7200cc9df13ae1d5c1aa87fd0e6e1cac15a80010526098c4de8357012200641274003856a01641618b2d0005003e26a812510021ee45ae8179085214d4022834f010601aa005c2b700021d7439d80dd058e0b1436d870b004a02f2004c3570562389c700823b045d000600480330002002c1d6800d174200b4423894f0111002e1d6800d174204fc1d68c5c800326b41d689b7001a000410a8ba1005a002c1c1839112ce2d8402585971bce10a463b400b875a26dc0008215001a2e84016800b098a003c0118967012a050c22f4023801e0eb44db80011f220852007c00b075a00345d0802d136e0a5c1088001042a03f4059800f12ce0aac2d28b610316379c5ad8a3d0eb235040e2877f0b1604e42af85c1054a182c2f185a0801f000410a84c5075a00345d0802d012a07b40f784fc80170eb44db8001042a00345d0802d001602cc22c8f25028603fc4b3400b80020854033899b08c6116c4b38283028500261d6800d17421a0462e4003842a034c54c800f056a000c3aa87590eb6274c3bf87b901ca166406d804901a600345d08a99042a00041aa83570412002434080268013034c0068ba115321a0401d89ad06262a244b3809d0545000e10a80d31532003c15a834d06aa0d5c00189d301b63e5c1044003852608540698a99001e0dc41aa82b506ae3e5c10480db13ae1ff400c87370e561ce44fe87310fb236d410b820f0d86035c00680030012074436e86a280130ad41aa83571f2e082406d87370e561ce44fe82931b6a0dc410b820f0d86035c38f85b3001203340114009841e1c7c2d980e304620f64120400386aa0d5c10486df0ec60ad41498db50f661e5c02c80010006002c0e580e3036a08e413a80b51a62284c225800919b230841c440e384be09742e6823081b7039419e8eb30589035e15a805909a608f429985c50c1a16dc2da83590e4a1ca450989d7153d003e0068ba112a6035c3aa834d001d035e1be838113b61a044038954801f0ad41498db507be0f5c00783551f2e0dc415686c30e3e0904340895509aa172c3358a9b06b103060768926810710f421d84470a3a020c0604009801e002425a865d04260874269808281a718f402c8a98818b08b458b40998222036c3aa4097927a0614015898909ba211c4a78097021239d43aa87b30fb22b7c5198421013223dc06288b9052e30544d581670022378c0ec85cb0b0a2952062c02b15260c1c4d58a63156e155c4894099875a2eec08889ab122622e425385ab03be20cc02a80c507a5) (ReplayFast.packedGroup 6 0x21d40018185007226b426e894f108e001c48982670ff23dec41985c90b860a6c1458cf10081001e00888f7000a08440238039135a000c4a788470162275c4ee89df0176032401e802b0d35001600380a7001225840018039135a004447b8047000e39bc40186fd0e76001445c84dd001621d403f817f017e00c403a8995027a0114489848f0246249c17d82bf05ca03ac0db8324801700540024009800600e44d6801111ee011c0038e6f10061ae400288b9169200fa003c01111ee22e40098027000b253c00888f7007226b40018047117224f442380988007001458f800f00160014001801111ee00e44d680091356003417f893d0b96001c01788750ffe382c3bf89891c0a25846fa8556801f003c58f8004801f001402189aa80170014053800f0016002400888f717de22e401c89ad000a192c001894f108e0bec2e5802f00c63e04147806f053e200c3ff82b90576007c38e877f1ea21a7c07481e90d7a258410c8295025e023c026400f809e0012005c01111ee22e400581470025002e002801111ee24f4029800c800b004447b806d000a000c00888f7127a000443a82670016005c4c4801111ee24f400088751ac6000c0078004802f001400d8003002223dc01c89ad001201644a7884709aa012470587550f2e1f6443a803704ce24f421d85cb04ae19ac7cb86dd1006024c39d872d01ca02a43628050800b004447b88b9000a004e1ca89aa800b004c00b8989002223dc45c8003000221d400289ab15fe395455f896103862652002c0171312004447b800110ea358c45c8009051a006c0018039135a127c1808a450b96039c2c280050c36195c1738d6b01de178c0f8806a802f002400888f71172006c01c89ad00b218f44d58017004e2aba001c035007226b4001864b122600247a08019004600b443a8ab713560c3c01787f7100a00942f58c971aca141c02b40258422004447b81d5037212140128994804700244898003006a00647a0801111ee00e44d689891c16008a00cc011003223da01ac02d10ea004447b8001127a01640a38938805f00e4136402d8006244c004802d000e3d02016c01111ee244c00cc2b5007226b403188b88007244c00888f7000621d4000893d156e009c4d540039226000c017802d005224f400888f7007226b4004894f108e172c149801917de0c4c7198a4512c21614043402f8202000a014c0151356004401a88f680070024038801b1312004447b8913007226b44a78847075a01244d5873f0005006e00888f700b2019c49c4013804e24f2007c49f16f2295a004c013014a0022005cabf1355002600880a1002223dc009800110ea006c00489891ac6127c073800b002223dc009800100d221d2004c039135a006c493801111ee00240b88013000221d4023894f108e13540078125005e258440181c50eba0d441b88065050e39fc45c401b802223dc009800110ea002405e80dd005203141354009802223dc009800110ea00246b1849f01ce31bc493801b148a046c09081330016116c07683c90451002e01c89ad124e194400888f7056e11140098047129e211c26280911566011401783e90fee200c2d787090eba002c1a88f9701820d3c0e4820f01561c7c11f401b802223dc009800110ea0c040574009802223dc009800110ea011c01c89ad129e211c10a84d5001231bc493800f008a258405984a702420d4402a80651171002600888f7000221d401c89ad129e211c1808313122622e4095875504e20024401873b033d004e038801b127a011c637892700260334025805d014e24f41bb805a80bb24f400980cd01b600a41bc8c6f124e045401c89ad002223dc05980d113f61f2c4eb82430ffa045c12c405b9ca226541af891308ba126c4b08ecf00b5012e49e8013019a036c014837918de012c493401380e2029c01c89ad002223dc637892700e224f408a8047129e211c00a8875002602cc4fd80450e72275c26284d909921ff41af836306c23804489822305f6018407c88b900be03c2009c01b127a0054637892700e20454009805d01c639440b5835f1b0a244a02ec01b127a005443a8039135a004447b8c6f124e0adc038864b022a011c4a78847098a01745598045005e0d7c1f487f71006200405b80c3122616bc384873b0f720d8c1b080611172072407d8c6b085e062418f8ae10d41015e0b089948097006c08a8039135a004447b84c500ba024406b802f07d207141238130806b001c0294023800e21d200dc01d007226b402380711312135449e8115002223dc4d5807910ea3d5c022882b00360de406680db005205b41928083026201dc12c401b80f221d44c48115008e00e44d6801111ee006c17d82e70532037c32a89948037011c4c4807910ea004447b8f57007226b426a8115129e211c489801b132a015c1bd8265006a22e40ac836505220824025876912c20e7403980230359015e4238039135a262400888f7008e01e443a89130036265403d8f5709aa253c18786450c8e22e41b2829106ce0824025876912c20e7403980230302015a03dc047131201e443a801111ee3d5c01c89ad09aa04544a78847011a0204122837b05f60c3c48988b900360d944ca836704121da40258961073a03dc0d4802300e71f243e0873b13b638540e781c90449012e1b2801b00b2027c025807318ae)) (q (ReplayFast.packedGroup 2 0x4447b8047000e39bc40186fd0e760014108894f108e002443a839f15da05fc05f8e0b014626ac54682c713120c3c01082b900761a6a004c0290001001e00e89ab004e000600880a1002223dc49e800110ea00140238039135a000c18980071c0a26240658096800f011c00289610852004447b893d0002) (ReplayFast.packedGroup 0 0x6600040018039135a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h50 h56 h58 h64 h66 h73 h113 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,Z945,(R u101 Z1932 101),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z320 71),Z3961,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2250,(R u128 Z3291 128)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,Z1430,Z2374,Z3470⟩,⟨⟨Z772,Z4130,Z772,Z772⟩,(R u37 (R u1 Z1677 1) 37),(R u113 Z2636 113),Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3902,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z996 u28 28),Z2011,(R u57 Z3000 57)⟩,⟨⟨(R u71 Z361 71),Z3980,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1210,Z2266,Z3321⟩,⟨⟨Z598,Z4056,Z598,Z598⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2414,Z3521⟩,⟨⟨Z798,Z4148,Z798,Z798⟩,Z1791,Z2682,Z3733⟩⟩,⟨⟨⟨Z156,Z3924,Z156,Z156⟩,(R Z1049 u5 5),(R u57 Z2076 57),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,(R u57 Z1253 57),(R u101 Z2317 101),Z3372⟩,⟨⟨(R Z677 u30 30),Z4076,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1543,(R u128 Z2467 128),Z3577⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z1844 u44 44),Z2753,Z3786⟩⟩,⟨⟨⟨Z261,Z3942,Z261,Z261⟩,(R Z1100 u30 30),(R (R Z2168 u105 105) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,(R Z1365 u28 28),Z2347,Z3427⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4108 u50 50),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R u31 Z1568 31),Z2594,Z3632⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,Z961,(R u101 Z1937 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z330 71),Z3965,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1189 56),Z2254,(R u128 Z3297 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4039,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1435,Z2383,Z3488⟩,⟨⟨Z776,(R Z4134 u50 50),Z776,Z776⟩,(R Z1735 u50 50),(R u56 Z2653 56),Z3696⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z1017,(R u56 Z2028 56),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z389 1),Z3984,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2270,Z3325⟩,⟨⟨(R Z621 u5 5),Z4060,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1527,Z2432,Z3530⟩,⟨⟨Z803,(R Z4153 u50 50),Z803,Z803⟩,(R Z1817 u97 97),Z2689,Z3754⟩⟩,⟨⟨⟨Z160,(R Z3928 u50 50),Z160,Z160⟩,Z1054,Z2135,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z457,Z4002,Z457,Z457⟩,(R (R Z1312 u28 28) u58 58),Z2332,Z3382⟩,⟨⟨Z685,Z4085,Z685,Z685⟩,Z1550,(R u121 (R u113 Z2516 113) 121),Z3609⟩,⟨Z866,Z1860,(R u56 Z2767 56),Z3792⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,Z1125,Z2189,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z514,Z4020,Z514,Z514⟩,(R (R Z1391 u89 89) u123 123),Z2354,Z3434⟩,⟨⟨(R u71 Z736 71),Z4113,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u31 Z1577 31),Z2612,Z3645⟩,⟨Z917,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u56 Z2810 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z336 7),Z3971,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1196,Z2258,(R u128 Z3309 128)⟩,⟨⟨Z575,Z4043,Z575,Z575⟩,Z1439,Z2392,Z3501⟩,⟨⟨Z780,Z4139,Z780,Z780⟩,Z1752,Z2657,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1021,Z2033,(R u57 Z3014 57)⟩,⟨⟨Z410,Z3989,Z410,Z410⟩,(R Z1233 u120 120),(R u37 Z2285 37),Z3331⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4065,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1533,Z2444,Z3563⟩,⟨⟨(R u1 Z814 1),Z4159,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1824,(R u37 Z2703 37),Z3758⟩⟩,⟨⟨⟨Z184,Z3934,Z184,Z184⟩,Z1067,(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z478,Z4007,Z478,Z478⟩,Z1331,Z2339,Z3388⟩,⟨⟨Z700,Z4093,Z700,Z700⟩,(R u31 Z1556 31),(R u121 (R u113 Z2529 113) 121),Z3613⟩,⟨Z881,Z1868,Z2784,Z3821⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3952,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R Z2193 u44 44),(R u128 Z3200 128)⟩,⟨⟨Z526,Z4025,Z526,Z526⟩,Z1422,Z2362,Z3443⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2616 u49 49),Z3656⟩,⟨Z924,(R u37 Z1908 37),Z2817,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z991 u28 28),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 Z1201 56),Z2262,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z594,Z4048,Z594,Z594⟩,Z1445,Z2406,Z3510⟩,⟨⟨Z791,Z4144,Z791,Z791⟩,Z1765,Z2667,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1030,(R Z2061 u120 120),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z444,(R Z3993 u50 50),Z444,Z444⟩,(R u57 Z1244 57),(R u37 Z2294 37),Z3339⟩,⟨⟨Z670,Z4071,Z670,Z670⟩,Z1537,(R Z2459 u64 64),Z3569⟩,⟨⟨(R u65 Z840 65),Z4166,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1834,(R Z2722 u49 49),Z3762⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3938,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1088,(R (R Z2164 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4011 u50 50),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1339 u89 89) u122 122),Z2343,Z3401⟩,⟨⟨Z705,Z4103,Z705,Z705⟩,(R u31 Z1560 31),(R u113 Z2577 113),Z3617⟩,⟨Z894,(R u37 Z1876 37),Z2797,Z3827⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3957,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u31 (R u7 Z1146 7) 31),(R Z2218 u105 105),(R u31 Z3230 31)⟩,⟨⟨(R Z541 u73 73),Z4029,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1426,Z2370,Z3454⟩,⟨⟨Z768,Z4126,Z768,Z768⟩,(R u128 Z1652 128),(R Z2620 u49 49),Z3663⟩,⟨Z938,(R u37 Z1912 37),(R Z2855 u120 120),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,Z948,(R u101 Z1933 101),(R u56 Z2872 56)⟩,⟨⟨(R u71 Z321 71),Z3962,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2251,(R u128 Z3293 128)⟩,⟨⟨(R Z567 u28 28),Z4035,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1432,Z2375,Z3471⟩,⟨⟨Z773,Z4131,Z773,Z773⟩,Z1712,(R Z2645 u123 123),Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3903,(R u1 Z42 1),(R u1 Z42 1)⟩,Z998,Z2022,(R u57 Z3001 57)⟩,⟨⟨(R u71 Z366 71),Z3981,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2267,Z3322⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2418,Z3524⟩,⟨⟨Z799,Z4150,Z799,Z799⟩,Z1799,Z2683,Z3739⟩⟩,⟨⟨⟨Z157,Z3925,Z157,Z157⟩,Z1050,(R u57 Z2080 57),(R u128 Z3095 128)⟩,⟨⟨Z454,Z3999,Z454,Z454⟩,Z1288,(R (R Z2325 u105 105) u125 125),Z3373⟩,⟨⟨(R Z678 u30 30),Z4077,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1544,(R u128 Z2469 128),Z3578⟩,⟨(R u113 (R u65 Z856 65) 113),Z1850,(R u56 Z2755 56),Z3787⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3943,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1102 u30 30),(R Z2169 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z497,Z4017,Z497,Z497⟩,(R (R Z1388 u89 89) u95 95),Z2348,Z3428⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4109,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u31 Z1569 31),Z2599,Z3635⟩,⟨Z905,(R u101 Z1891 101),Z2806,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,Z964,(R u101 Z1938 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3966,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1191 56),Z2255,(R u128 Z3300 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4040,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1436,Z2385,Z3491⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,(R Z1737 u50 50),(R u56 Z2654 56),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1018,Z2029,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z392 1),Z3985,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1225,Z2275,Z3326⟩,⟨⟨(R Z625 u5 5),Z4062,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1528,Z2435,Z3531⟩,⟨⟨Z805,(R Z4155 u50 50),Z805,Z805⟩,Z1818,Z2693,Z3755⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,Z1058,(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,(R (R Z1313 u30 30) u58 58),Z2333,Z3384⟩,⟨⟨Z688,Z4087,Z688,Z688⟩,Z1552,(R u121 (R u113 Z2519 113) 121),Z3610⟩,⟨Z869,Z1865,(R u56 Z2768 56),Z3801⟩⟩,⟨⟨⟨Z288,Z3948,Z288,Z288⟩,Z1126,Z2190,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z515,Z4022,Z515,Z515⟩,(R (R Z1392 u95 95) u123 123),Z2356,Z3436⟩,⟨⟨(R u71 Z742 71),Z4114,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u31 Z1579 31),Z2613,Z3651⟩,⟨Z919,Z1905,(R u56 Z2811 56),Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,Z973,(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z339 7),Z3972,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1197 56),Z2259,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨Z576,(R Z4044 u50 50),Z576,Z576⟩,Z1440,Z2394,Z3505⟩,⟨⟨Z785,Z4140,Z785,Z785⟩,Z1755,(R u56 Z2664 56),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,Z2048,(R u57 Z3015 57)⟩,⟨⟨Z440,Z3990,Z440,Z440⟩,(R Z1234 u120 120),(R u37 Z2287 37),Z3333⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4067,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1534,Z2450,Z3564⟩,⟨⟨(R u1 Z817 1),Z4160,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1825,(R u37 Z2710 37),Z3759⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,(R Z1072 u69 69),(R (R Z2143 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z479,Z4008,Z479,Z479⟩,(R (R Z1336 u89 89) u122 122),Z2340,Z3390⟩,⟨⟨Z701,Z4097,Z701,Z701⟩,(R u31 Z1557 31),(R u121 (R u113 Z2532 113) 121),Z3614⟩,⟨(R Z887 u50 50),Z1869,Z2786,Z3823⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3953,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u31 (R u7 Z1137 7) 31),(R Z2194 u44 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z529,Z4026,Z529,Z529⟩,Z1423,Z2365,Z3445⟩,⟨⟨Z761,(R Z4120 u50 50),Z761,Z761⟩,(R u128 Z1647 128),(R Z2617 u49 49),Z3658⟩,⟨Z926,(R u37 Z1909 37),Z2824,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z992 u28 28),(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z343 7),Z3977,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1202 56),Z2263,Z3317⟩,⟨⟨Z595,Z4049,Z595,Z595⟩,Z1446,Z2407,Z3512⟩,⟨⟨Z795,Z4145,Z795,Z795⟩,Z1773,Z2675,Z3721⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,Z1032,(R u57 Z2067 57),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z446,Z3994,Z446,Z446⟩,(R u57 Z1245 57),Z2299,Z3351⟩,⟨⟨(R Z673 u30 30),Z4072,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1538,(R (R Z2460 u44 44) u64 64),Z3570⟩,⟨⟨(R u65 Z843 65),Z4167,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1839 u44 44),(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3939,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1095,(R Z2165 u105 105),(R u57 Z3124 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4012,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1341,Z2344,Z3415⟩,⟨⟨(R u7 Z710 7),Z4105,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u31 Z1562 31),Z2579,Z3618⟩,⟨Z895,(R u37 Z1879 37),Z2798,Z3828⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3958,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R (R Z2219 u105 105) u123 123),(R u31 Z3231 31)⟩,⟨⟨(R Z545 u73 73),Z4031,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1427,Z2371,Z3456⟩,⟨⟨Z769,Z4127,Z769,Z769⟩,(R Z1653 u95 95),Z2626,Z3665⟩,⟨Z940,(R u37 Z1913 37),(R Z2856 u120 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,Z952,(R u101 Z1934 101),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z327 71),Z3963,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1177 u95 95),Z2252,(R u128 Z3294 128)⟩,⟨⟨(R Z568 u44 44),Z4036,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1433,Z2379,Z3472⟩,⟨⟨Z774,Z4132,Z774,Z774⟩,Z1723,Z2647,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3904,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u56 Z2023 56),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z367 71),Z3982,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1219,Z2268,Z3323⟩,⟨⟨Z609,Z4058,Z609,Z609⟩,(R (R Z1497 u95 95) u125 125),Z2420,Z3527⟩,⟨⟨Z801,Z4151,Z801,Z801⟩,(R Z1813 u97 97),Z2687,Z3746⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,Z1051,Z2117,(R u128 Z3096 128)⟩,⟨⟨Z455,Z4000,Z455,Z455⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2329,Z3375⟩,⟨⟨Z680,Z4078,Z680,Z680⟩,Z1545,(R u128 Z2475 128),Z3579⟩,⟨Z864,Z1851,(R u56 Z2757 56),Z3789⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1123,Z2170,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z500,Z4018,Z500,Z500⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2349,Z3432⟩,⟨⟨(R u7 Z723 7),Z4111,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u31 Z1571 31),Z2601,Z3641⟩,⟨Z908,(R u101 Z1892 101),(R u56 Z2807 56),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,Z966,(R u101 Z1939 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,Z1193,Z2256,(R u128 Z3302 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4041,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1437,Z2388,Z3495⟩,⟨⟨Z778,Z4137,Z778,Z778⟩,Z1749,Z2655,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R u56 Z2030 56),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z395 1),Z3987,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1230 u120 120),Z2276,Z3327⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,Z1531,Z2437,Z3534⟩,⟨⟨Z809,(R Z4156 u50 50),Z809,Z809⟩,Z1819,(R Z2696 u120 120),Z3756⟩⟩,⟨⟨⟨Z163,Z3930,Z163,Z163⟩,Z1060,(R (R Z2140 u44 44) u58 58),(R u57 Z3110 57)⟩,⟨⟨Z460,Z4005,Z460,Z460⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2335,Z3385⟩,⟨⟨Z689,Z4089,Z689,Z689⟩,(R u31 Z1554 31),(R u121 (R u113 Z2523 113) 121),Z3611⟩,⟨Z875,Z1866,(R u56 Z2769 56),Z3803⟩⟩,⟨⟨⟨Z293,Z3949,Z293,Z293⟩,Z1127,(R Z2191 u44 44),(R u128 Z3198 128)⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2359,Z3437⟩,⟨⟨(R u71 Z746 71),Z4115,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,Z2614,Z3653⟩,⟨Z921,(R u37 Z1906 37),(R u56 Z2813 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3896,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,Z2260,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z582,Z4045,Z582,Z582⟩,Z1441,Z2401,Z3508⟩,⟨⟨Z787,(R Z4141 u50 50),Z787,Z787⟩,(R (R Z1761 u66 66) u97 97),(R u56 Z2665 56),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,Z2052,Z3024⟩,⟨⟨Z441,Z3991,Z441,Z441⟩,(R u57 Z1239 57),(R u37 Z2290 37),Z3335⟩,⟨⟨Z652,Z4068,Z652,Z652⟩,Z1535,(R (R Z2456 u44 44) u64 64),Z3566⟩,⟨⟨(R u1 Z823 1),Z4161,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1830,(R u37 Z2714 37),Z3760⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,(R Z1075 u69 69),Z2156,(R u57 Z3117 57)⟩,⟨⟨Z482,Z4009,Z482,Z482⟩,(R (R Z1337 u89 89) u122 122),Z2341,Z3395⟩,⟨⟨Z702,Z4099,Z702,Z702⟩,(R u31 Z1558 31),(R u113 (R Z2537 u97 97) 113),Z3615⟩,⟨Z891,(R u37 Z1873 37),Z2788,Z3824⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3954 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R Z2195 u44 44),Z3211⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,Z1424,Z2366,Z3446⟩,⟨⟨Z764,(R Z4121 u50 50),Z764,Z764⟩,(R u128 Z1648 128),(R Z2618 u49 49),Z3660⟩,⟨Z932,(R u37 Z1910 37),Z2832,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z994 u28 28),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1203,Z2264,Z3318⟩,⟨⟨Z596,Z4050,Z596,Z596⟩,Z1447,Z2408,Z3515⟩,⟨⟨Z796,Z4146,Z796,Z796⟩,Z1787,Z2677,Z3722⟩⟩,⟨⟨⟨Z152,Z3922,Z152,Z152⟩,(R Z1044 u5 5),(R u57 Z2070 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z450,Z3996,Z450,Z450⟩,(R u57 Z1250 57),(R u101 Z2304 101),Z3352⟩,⟨⟨(R Z675 u30 30),(R Z4073 u50 50),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1539,(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1842 u44 44),(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3940,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1097 u30 30),(R (R Z2166 u105 105) u122 122),Z3129⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4014,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u31 Z1358 31),Z2345,Z3424⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4106,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u31 Z1563 31),Z2583,Z3619⟩,⟨Z899,(R u37 Z1880 37),Z2799,Z3829⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3959,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u31 (R u7 Z1149 7) 31),(R (R Z2220 u105 105) u123 123),(R Z3232 u64 64)⟩,⟨⟨Z546,Z4032,Z546,Z546⟩,Z1428,Z2372,Z3458⟩,⟨⟨Z770,Z4128,Z770,Z770⟩,(R u37 (R u1 Z1666 1) 37),Z2630,Z3666⟩,⟨Z943,(R u37 Z1914 37),(R u56 Z2862 56),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,Z958,(R u101 Z1936 101),(R u56 Z2878 56)⟩,⟨⟨(R u71 Z328 71),Z3964,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2253,(R u128 Z3296 128)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4038,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1434,Z2382,Z3477⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1727,(R u56 Z2652 56),Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3905,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1004,(R u56 Z2025 56),(R u57 Z3003 57)⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,Z1220,Z2269,Z3324⟩,⟨⟨Z618,(R Z4059 u50 50),Z618,Z618⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2430,Z3528⟩,⟨⟨Z802,Z4152,Z802,Z802⟩,(R Z1814 u97 97),Z2688,Z3750⟩⟩,⟨⟨⟨Z159,(R Z3927 u50 50),Z159,Z159⟩,Z1053,Z2124,(R u128 Z3097 128)⟩,⟨⟨Z456,Z4001,Z456,Z456⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2330,Z3380⟩,⟨⟨Z681,Z4079,Z681,Z681⟩,Z1546,Z2483,Z3589⟩,⟨Z865,Z1859,Z2762,Z3791⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3945,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1124,Z2187,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z503,Z4019,Z503,Z503⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2351,Z3433⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4112,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u31 Z1572 31),Z2611,Z3644⟩,⟨(R Z913 u66 66),(R u101 Z1901 101),(R u56 Z2808 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,Z969,(R u101 Z1941 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z335 7),Z3969,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 Z1195 56),Z2257,(R u128 Z3303 128)⟩,⟨⟨Z574,Z4042,Z574,Z574⟩,Z1438,Z2389,Z3500⟩,⟨⟨Z779,Z4138,Z779,Z779⟩,Z1750,Z2656,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,(R u56 Z2031 56),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z398 1),Z3988,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1232 u120 120),(R u37 Z2278 37),Z3328⟩,⟨⟨Z635,Z4064,Z635,Z635⟩,Z1532,Z2439,Z3545⟩,⟨⟨Z811,(R Z4157 u50 50),Z811,Z811⟩,Z1822,Z2700,Z3757⟩⟩,⟨⟨⟨Z164,Z3933,Z164,Z164⟩,Z1064,(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z462,Z4006,Z462,Z462⟩,Z1326,Z2336,Z3386⟩,⟨⟨Z693,(R Z4091 u50 50),Z693,Z693⟩,(R u31 Z1555 31),(R u121 (R u113 Z2525 113) 121),Z3612⟩,⟨Z878,Z1867,Z2773,Z3809⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3951,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1128,(R Z2192 u44 44),(R u128 Z3199 128)⟩,⟨⟨Z525,Z4024,Z525,Z525⟩,Z1421,Z2361,Z3439⟩,⟨⟨(R u71 Z749 71),Z4116,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u31 Z1614 31),(R Z2615 u49 49),Z3654⟩,⟨Z922,(R u37 Z1907 37),(R u56 Z2815 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3897,(R u1 Z36 1),(R u1 Z36 1)⟩,Z989,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z341 7),(R Z3974 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1200 56),Z2261,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨Z593,Z4047,Z593,Z593⟩,Z1443,Z2404,Z3509⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,(R (R Z1763 u66 66) u97 97),(R u56 Z2666 56),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,Z2055,Z3052⟩,⟨⟨Z443,Z3992,Z443,Z443⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3337⟩,⟨⟨Z667,Z4070,Z667,Z667⟩,Z1536,(R (R Z2458 u44 44) u64 64),Z3568⟩,⟨⟨(R Z833 u49 49),Z4165,(R Z833 u49 49),(R Z833 u49 49)⟩,Z1831,(R u37 Z2716 37),Z3761⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3937,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1076,Z2158,(R u57 Z3118 57)⟩,⟨⟨Z485,Z4010,Z485,Z485⟩,(R (R Z1338 u89 89) u122 122),Z2342,Z3397⟩,⟨⟨Z704,Z4101,Z704,Z704⟩,(R u31 Z1559 31),(R u113 Z2570 113),Z3616⟩,⟨Z892,(R u37 Z1874 37),Z2796,Z3826⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3955,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u31 (R u7 Z1143 7) 31),(R (R Z2217 u105 105) u123 123),(R u31 Z3229 31)⟩,⟨⟨(R Z540 u73 73),(R Z4028 u50 50),(R Z540 u73 73),(R Z540 u73 73)⟩,Z1425,Z2368,Z3452⟩,⟨⟨Z765,Z4122,Z765,Z765⟩,(R u128 Z1651 128),Z2619,Z3661⟩,⟨Z935,(R u37 Z1911 37),Z2847,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3901,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z995 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,Z1209,Z2265,Z3319⟩,⟨⟨Z597,Z4053,Z597,Z597⟩,(R Z1472 u30 30),Z2409,Z3519⟩,⟨⟨Z797,(R Z4147 u50 50),Z797,Z797⟩,Z1788,Z2681,Z3724⟩⟩,⟨⟨⟨Z155,Z3923,Z155,Z155⟩,(R Z1046 u5 5),(R u57 Z2074 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨Z452,Z3997,Z452,Z452⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3353⟩,⟨⟨(R Z676 u30 30),Z4074,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1540,(R u128 Z2464 128),Z3574⟩,⟨(R u65 Z849 65),(R Z1843 u44 44),(R u113 (R u101 Z2745 101) 113),Z3784⟩⟩,⟨⟨⟨Z247,Z3941,Z247,Z247⟩,(R Z1098 u30 30),(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨⟨Z493,Z4015,Z493,Z493⟩,(R u31 Z1359 31),Z2346,Z3425⟩,⟨⟨(R u7 Z716 7),Z4107,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u31 Z1566 31),(R Z2593 u122 122),Z3620⟩,⟨Z901,(R u37 Z1883 37),(R Z2802 u120 120),Z3830⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3960,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z547,Z4033,Z547,Z547⟩,Z1429,Z2373,Z3469⟩,⟨⟨Z771,Z4129,Z771,Z771⟩,(R u37 (R u1 Z1672 1) 37),(R u113 Z2632 113),Z3668⟩,⟨Z944,(R u37 Z1915 37),(R u56 Z2863 56),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
