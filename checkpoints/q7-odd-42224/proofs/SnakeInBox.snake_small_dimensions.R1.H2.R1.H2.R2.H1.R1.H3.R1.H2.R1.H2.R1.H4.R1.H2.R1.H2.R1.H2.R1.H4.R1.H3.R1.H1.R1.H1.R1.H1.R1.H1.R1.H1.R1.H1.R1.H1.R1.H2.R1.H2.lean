import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2469963 : Store4 := (node (node (node (node (node (lf 1204357) (lf 869299194305052832) (lf 3309861) (lf 1204357)) (node (lf 1318945) (lf 1108007568553853078) (lf 1318945) (lf 1318945)) (node (lf 8560081976655523119240) (lf 9076870068535266394310) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 409636) (lf 1085498367919587504) (lf 409636) (lf 409636))) (node (node (lf 112159850864772) (lf 114912455614661) (lf 1376296) (lf 112159850864772)) (node (lf 11476983971) (lf 16980353243) (lf 11476983971) (lf 11476983971)) (node (lf 8707709976289488437388) (lf 1080992019110232232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12953526441) (lf 1126035161941164210) (lf 12953526441) (lf 12953526441))) (node (node (lf 1237015) (lf 62128917192777) (lf 138550679928886) (lf 1237015)) (node (lf 125905424130181) (lf 1144036915530088606) (lf 125905424130181) (lf 125905424130181)) (node (lf 35737416605737) (lf 130307900350637) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738356244535) (lf 17114816731) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 12349341832) (lf 14430134419) (lf 2064508) (lf 12349341832)) (node (lf 819750800968704162) (lf 1876069) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 132503030833297) (lf 132507192090855) (lf 132503030833297) (lf 132503030833297)) (node (lf 140200686117023) (lf 69827176546398) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 13221568645) (lf 125907840344261) (lf 3277119) (lf 13221568645)) (node (lf 6510092321) (lf 6510288969) (lf 6510092321) (lf 6510092321)) (node (lf 102816082665643) (lf 9076870068535266164902) (lf 102816082665643) (lf 102816082665643)) (node (lf 34088551858198) (lf 1085497268139327664) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 1433745) (lf 1044949476249731208) (lf 131952670539816) (lf 1433745)) (node (lf 8338730055520019054755) (lf 16980353229) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449468967) (lf 16040943787) (lf 7449468967) (lf 7449468967)) (node (lf 549473243359494170) (lf 16577781975) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 12282224791) (lf 132506252353737) (lf 125356808634426) (lf 12282224791)) (node (lf 56628003282983) (lf 123710025212113) (lf 56628003282983) (lf 56628003282983)) (node (lf 62126769446953) (lf 132507057823917) (lf 62126769446953) (lf 62126769446953)) (node (lf 35738356211743) (lf 2072701) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 270363) (lf 1802450) (lf 125358687682646) (lf 270363)) (node (lf 26940786663461) (lf 130307766132933) (lf 26940786663461) (lf 26940786663461)) (node (lf 132504104607889) (lf 132507192058031) (lf 132504104607889) (lf 132504104607889)) (node (lf 140200551866543) (lf 1148555360443678942) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 9731907717) (lf 15369543813) (lf 3309935) (lf 9731907717)) (node (lf 123708011454623) (lf 16846151899) (lf 123708011454623) (lf 123708011454623)) (node (lf 129204361715875) (lf 128108608659625) (lf 129204361715875) (lf 129204361715875)) (node (lf 9076653869361651925158) (lf 2023651) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 5436219409) (lf 15705260236) (lf 125355869110316) (lf 5436219409)) (node (lf 6778331173) (lf 140202833862875) (lf 6778331173) (lf 6778331173)) (node (lf 12819226795) (lf 62129722662957) (lf 12819226795) (lf 12819226795)) (node (lf 106115557187757) (lf 8523849851) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 118209782210711) (lf 1080987069898653896) (lf 109964048269376) (lf 118209782210711)) (node (lf 100616656707747) (lf 123709957996704) (lf 100616656707747) (lf 100616656707747)) (node (lf 132503030849709) (lf 139104127590573) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115691405495) (lf 8389492828) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 6375858207) (lf 1761367) (lf 139653278580836) (lf 6375858207)) (node (lf 128104447402149) (lf 1044961022799544484) (lf 128104447402149) (lf 128104447402149)) (node (lf 483379) (lf 1144046262788374758) (lf 483379) (lf 483379)) (node (lf 35738289045536) (lf 1148553160883421374) (lf 35738289045536) (lf 35738289045536)))) (node (node (node (lf 13490069641) (lf 15436677319) (lf 3219847) (lf 13490069641)) (node (lf 123708011454609) (lf 1810525) (lf 123708011454609) (lf 123708011454609)) (node (lf 1417261) (lf 132506789388457) (lf 1417261) (lf 1417261)) (node (lf 9076653868811560468630) (lf 2056371) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 7674638256168252833928) (lf 14832738501) (lf 1490998) (lf 7674638256168252833928)) (node (lf 125905424130211) (lf 140202699612375) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040583343) (lf 132507057873125) (lf 16040583343) (lf 16040583343)) (node (lf 105565801365676) (lf 16980599019) (lf 105565801365676) (lf 105565801365676))) (node (node (lf 10738647176) (lf 1761491) (lf 1835104) (lf 10738647176)) (node (lf 127005875314855) (lf 15369789603) (lf 127005875314855) (lf 127005875314855)) (node (lf 106114751766697) (lf 1957999) (lf 106114751766697) (lf 106114751766697)) (node (lf 106115691372719) (lf 139104999932092) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 10671579287) (lf 1108007568553951430) (lf 10671579287) (lf 10671579287)) (node (lf 128104984289445) (lf 7382818854) (lf 128104984289445) (lf 128104984289445)) (node (lf 12282388627) (lf 62129722499121) (lf 12282388627) (lf 12282388627)) (node (lf 106115691421857) (lf 3211535) (lf 106115691421857) (lf 106115691421857))))) (node (node (node (node (lf 1335443) (lf 869299194036617376) (lf 3227943) (lf 1335443)) (node (lf 4362346527) (lf 9076798001593970114710) (lf 4362346527) (lf 4362346527)) (node (lf 8560118009301034123400) (lf 9076870068535266394278) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1499191) (lf 8892402629997261095088) (lf 1499191) (lf 1499191))) (node (node (lf 112161729912964) (lf 936859236700815496) (lf 109962437656616) (lf 112161729912964)) (node (lf 12013854883) (lf 15101305037) (lf 12013854883) (lf 12013854883)) (node (lf 3288719399) (lf 1080992018976014504) (lf 3288719399) (lf 3288719399)) (node (lf 105565532897448) (lf 17114783975) (lf 105565532897448) (lf 105565532897448))) (node (node (lf 47832447049751) (lf 53331750363153) (lf 1523770) (lf 47832447049751)) (node (lf 125905692565637) (lf 1843297) (lf 125905692565637) (lf 125905692565637)) (node (lf 62125695672361) (lf 139104127639725) (lf 62125695672361) (lf 62125695672361)) (node (lf 35738356244511) (lf 17114816699) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 102265185853586) (lf 14698569875) (lf 2080894) (lf 102265185853586)) (node (lf 1035923583082487970) (lf 884837) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 106114751733905) (lf 140203907735787) (lf 106114751733905) (lf 106114751733905)) (node (lf 105015911309487) (lf 69827176546366) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 13221798021) (lf 15369576645) (lf 3318163) (lf 13221798021)) (node (lf 53330676293649) (lf 14967087323) (lf 53330676293649) (lf 53330676293649)) (node (lf 102815948431523) (lf 9076870067985174806694) (lf 102815948431523) (lf 102815948431523)) (node (lf 30239925518358) (lf 1007667) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 1433759) (lf 1794253) (lf 138549740404776) (lf 1433759)) (node (lf 1351717) (lf 1826911) (lf 1351717) (lf 1351717)) (node (lf 7449600047) (lf 9224444023324234498218) (lf 7449600047) (lf 7449600047)) (node (lf 105016045559979) (lf 16577781943) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 14429708439) (lf 123709085524113) (lf 131953878499386) (lf 14429708439)) (node (lf 56628540153895) (lf 123709958095056) (lf 56628540153895) (lf 56628540153895)) (node (lf 62126769446929) (lf 139104396091597) (lf 62126769446929) (lf 62126769446929)) (node (lf 69823350956087) (lf 8389607532) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 761889) (lf 1720516) (lf 131955757547606) (lf 761889)) (node (lf 26391030841380) (lf 130307497435301) (lf 26391030841380) (lf 26391030841380)) (node (lf 8855234388183685070992) (lf 140203907735727) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9371810785588751483038) (lf 1148555360443678910) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 11342520453) (lf 1026932878649892996) (lf 3252619) (lf 11342520453)) (node (lf 12953329809) (lf 14698569883) (lf 12953329809) (lf 12953329809)) (node (lf 129205167022243) (lf 132506789404873) (lf 129205167022243) (lf 129205167022243)) (node (lf 9076653869361651925142) (lf 2023635) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 10805715081) (lf 14027432133) (lf 131952938975276) (lf 10805715081)) (node (lf 6778363941) (lf 140202833862871) (lf 6778363941) (lf 6778363941)) (node (lf 16040452267) (lf 68727060930605) (lf 16040452267) (lf 16040452267)) (node (lf 139101174472891) (lf 8389615675) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 963870386419851410) (lf 1008921229187940496) (lf 138551351017536) (lf 963870386419851410)) (node (lf 127004935774371) (lf 123709823778976) (lf 127004935774371) (lf 127004935774371)) (node (lf 106114751783081) (lf 130307497500845) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691405487) (lf 139104127525053) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 10805829783) (lf 6308954199) (lf 138554572243056) (lf 10805829783)) (node (lf 97318121824393) (lf 1062975421309026468) (lf 97318121824393) (lf 97318121824393)) (node (lf 3959873587) (lf 1080995317913796782) (lf 3959873587) (lf 3959873587)) (node (lf 4362469408) (lf 9408965512754617893054) (lf 4362469408) (lf 4362469408)))) (node (node (node (lf 13490266249) (lf 15436792007) (lf 100066832859176) (lf 13490266249)) (node (lf 1008911880453079184) (lf 8389402717) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 59926672416805) (lf 128108474212521) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115288719529) (lf 1859795) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 12013723795) (lf 15906480325) (lf 117659958689846) (lf 12013723795)) (node (lf 125905692565667) (lf 140202699612319) (lf 125905692565667) (lf 125905692565667)) (node (lf 8781505959783715651750) (lf 139104396091627) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 138551150198956) (lf 16980599003) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 12349341846) (lf 1794259) (lf 1867876) (lf 12349341846)) (node (lf 100617059360931) (lf 15772475619) (lf 100617059360931) (lf 100617059360931)) (node (lf 132503030833321) (lf 69826572574823) (lf 132503030833321) (lf 132503030833321)) (node (lf 106115691372703) (lf 1139548160517701820) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 14966579351) (lf 999917328870719638) (lf 14966579351) (lf 14966579351)) (node (lf 128104447385737) (lf 843814) (lf 128104447385737) (lf 128104447385737)) (node (lf 12550824099) (lf 132507192107217) (lf 12550824099) (lf 12550824099)) (node (lf 7121298999747529801888) (lf 3244303) (lf 7121298999747529801888) (lf 7121298999747529801888))))) (node (node (node (node (lf 10872832132) (lf 869298094524989600) (lf 3309863) (lf 10872832132)) (node (lf 53330676293663) (lf 6510288983) (lf 53330676293663) (lf 53330676293663)) (node (lf 8560118009301034107016) (lf 8781695141208057757862) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 34638307581975) (lf 1085498367919390896) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 148437157003280) (lf 1044945627757707400) (lf 117659019165736) (lf 148437157003280)) (node (lf 15235080355) (lf 16980386013) (lf 15235080355) (lf 15235080355)) (node (lf 4228259887) (lf 16040960235) (lf 4228259887) (lf 4228259887)) (node (lf 1531963) (lf 17114783959) (lf 1531963) (lf 1531963))) (node (node (lf 12282159251) (lf 132506252353741) (lf 109963645616186) (lf 12282159251)) (node (lf 774711505958748292) (lf 436900847076180000) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 62126769446957) (lf 139104396091621) (lf 62126769446957) (lf 62126769446957)) (node (lf 69823350956091) (lf 16846250171) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 119857371898002) (lf 14832787653) (lf 131954818023496) (lf 119857371898002)) (node (lf 1035927981531652258) (lf 7248584740) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 132504104607913) (lf 132507192090799) (lf 132504104607913) (lf 132504104607913)) (node (lf 105015911309471) (lf 69827176415294) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 1122313) (lf 13490495621) (lf 3195245) (lf 1122313)) (node (lf 12953329823) (lf 14832853203) (lf 12953329823) (lf 12953329823)) (node (lf 129204227498147) (lf 132506789404901) (lf 129204227498147) (lf 129204227498147)) (node (lf 105015642742935) (lf 999474) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 11678236816) (lf 1925325) (lf 105564659515436) (lf 11678236816)) (node (lf 3020234789) (lf 69825498701911) (lf 3020234789) (lf 3020234789)) (node (lf 11879702695) (lf 1941613) (lf 11879702695) (lf 11879702695)) (node (lf 9224227824150620029098) (lf 16577650871) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 14429905047) (lf 132505178546321) (lf 138550948364346) (lf 14429905047)) (node (lf 1324087980348211239) (lf 123709958095008) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 91882494582086001678942224) (lf 139104396091565) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69823216705591) (lf 8389607516) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 50579682574348) (lf 14765670596) (lf 138552827412566) (lf 50579682574348)) (node (lf 26391030824968) (lf 1062977070778040516) (lf 26391030824968) (lf 26391030824968)) (node (lf 1466419) (lf 140203773485287) (lf 1466419) (lf 1466419)) (node (lf 4362584112) (lf 1148555360443547838) (lf 4362584112) (lf 4362584112)))) (node (node (node (lf 13490004101) (lf 127008023060679) (lf 3187075) (lf 13490004101)) (node (lf 15100813457) (lf 16846119067) (lf 15100813457) (lf 15100813457)) (node (lf 837765199746654370) (lf 132506789404841) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9076626847213796245654) (lf 2023603) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 14026940553) (lf 14832771277) (lf 138550008840236) (lf 14026940553)) (node (lf 1315106069726691365) (lf 123710025162911) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 12819226791) (lf 68726792429613) (lf 12819226791) (lf 12819226791)) (node (lf 139100906021037) (lf 8523833403) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 10805764233) (lf 1080978823225868432) (lf 1638472) (lf 10805764233)) (node (lf 100617059377319) (lf 15504023779) (lf 100617059377319) (lf 100617059377319)) (node (lf 132503030849705) (lf 139104127393965) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115691405471) (lf 139105000063196) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 12819112095) (lf 51682952798230) (lf 12819112095) (lf 12819112095)) (node (lf 101716168335497) (lf 1892455) (lf 101716168335497) (lf 101716168335497)) (node (lf 12550856883) (lf 1144045712696983726) (lf 12550856883) (lf 12550856883)) (node (lf 106115691421881) (lf 3293449) (lf 106115691421881) (lf 106115691421881)))) (node (node (node (lf 900812294115631236) (lf 5906235465) (lf 102265856147496) (lf 900812294115631236)) (node (lf 11208532131) (lf 15101305051) (lf 11208532131) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 132506789159081) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12953526455) (lf 1859763) (lf 12953526455) (lf 12953526455))) (node (node (lf 12013756563) (lf 15906611405) (lf 125356540198966) (lf 12013756563)) (node (lf 95119098552453) (lf 1008928926708973726) (lf 95119098552453) (lf 95119098552453)) (node (lf 1450033) (lf 132507057873069) (lf 1450033) (lf 1450033)) (node (lf 138551351550124) (lf 16980598971) (lf 138551351550124) (lf 138551351550124))) (node (node (lf 12349259912) (lf 1728659) (lf 1884262) (lf 12349259912)) (node (lf 127005875298467) (lf 15504007331) (lf 127005875298467) (lf 127005875298467)) (node (lf 106114751766673) (lf 62129856897071) (lf 106114751766673) (lf 106114751766673)) (node (lf 140200686117047) (lf 139104060407996) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 14966841503) (lf 1108007568553951382) (lf 14966841503) (lf 14966841503)) (node (lf 6789194545579406164104) (lf 7382818854) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12550824083) (lf 132507192074449) (lf 12550824083) (lf 12550824083)) (node (lf 869299194305118384) (lf 3260687) (lf 869299194305118384) (lf 869299194305118384))))) (node (node (node (node (lf 11074084997) (lf 13758963909) (lf 3178801) (lf 11074084997)) (node (lf 4362346513) (lf 5973401673) (lf 4362346513) (lf 4362346513)) (node (lf 96218878664867) (lf 9076843046387410583718) (lf 96218878664867) (lf 96218878664867)) (node (lf 34088551858214) (lf 1085498367650955440) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 1302673) (lf 1044949476249747592) (lf 125355600674856) (lf 1302673)) (node (lf 12013887651) (lf 139103322218701) (lf 12013887651) (lf 12013887651)) (node (lf 4228243495) (lf 16846282987) (lf 4228243495) (lf 4228243495)) (node (lf 67624193450011) (lf 17114783927) (lf 67624193450011) (lf 67624193450011))) (node (node (lf 14429642899) (lf 132505178579089) (lf 117660227125306) (lf 14429642899)) (node (lf 1368103) (lf 436899747296051232) (lf 1368103) (lf 1368103)) (node (lf 35737416572945) (lf 132507057823949) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356211759) (lf 16846119099) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 119859250946194) (lf 14765670596) (lf 138551887888456) (lf 119859250946194)) (node (lf 1384489) (lf 827428) (lf 1384489) (lf 1384489)) (node (lf 132503030800529) (lf 140203907735783) (lf 132503030800529) (lf 132503030800529)) (node (lf 140200551866551) (lf 140203773386943) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 145138219352073) (lf 15369609413) (lf 3285391) (lf 145138219352073)) (node (lf 15100813471) (lf 14967070931) (lf 15100813471) (lf 15100813471)) (node (lf 129205167038635) (lf 128108608659657) (lf 129205167038635) (lf 129205167038635)) (node (lf 7010591510958326464662) (lf 2056439) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 5435957257) (lf 1925339) (lf 1409068) (lf 5435957257)) (node (lf 55528357437477) (lf 123710025195735) (lf 55528357437477) (lf 55528357437477)) (node (lf 11745452199) (lf 68727060930661) (lf 11745452199) (lf 11745452199)) (node (lf 9224227823600260169882) (lf 2056315) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 118209782145171) (lf 132506252353681) (lf 1572928) (lf 118209782145171)) (node (lf 96218610196643) (lf 1013431976714698912) (lf 96218610196643) (lf 96218610196643)) (node (lf 106114751783085) (lf 139104127590605) (lf 106114751783085) (lf 106114751783085)) (node (lf 96114251522628260181950494) (lf 68727664902236) (lf 96114251522628260181950494) (lf 96114251522628260181950494))) (node (node (lf 4228128799) (lf 1802436) (lf 131956697071716) (lf 4228128799)) (node (lf 92919941079177) (lf 1062977070778040484) (lf 92919941079177) (lf 92919941079177)) (node (lf 450611) (lf 140203773452463) (lf 450611) (lf 450611)) (node (lf 4362584096) (lf 1148555359906676926) (lf 4362584096) (lf 4362584096)))) (node (node (node (lf 11342585993) (lf 14362935495) (lf 3195259) (lf 11342585993)) (node (lf 15101075617) (lf 9224371956933029675162) (lf 15101075617) (lf 15101075617)) (node (lf 1053937981860438178) (lf 132506789388489) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9076653869361651826838) (lf 2056403) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 14027202705) (lf 15906513101) (lf 102266795671606) (lf 14027202705)) (node (lf 95119098552483) (lf 140202833862815) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040452263) (lf 1639371844329701420) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472877) (lf 1702429936701104186) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 101165808402568) (lf 1080987069898653840) (lf 1753174) (lf 101165808402568)) (node (lf 127005338443943) (lf 15772459235) (lf 127005338443943) (lf 127005338443943)) (node (lf 132504104607919) (lf 9298240007368015970476) (lf 132504104607919) (lf 132504104607919)) (node (lf 140200686117051) (lf 139105000063164) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 14966595743) (lf 5906292758) (lf 14966595743) (lf 14966595743)) (node (lf 97318121808009) (lf 901223) (lf 97318121808009) (lf 97318121808009)) (node (lf 12282388643) (lf 1974385) (lf 12282388643) (lf 12282388643)) (node (lf 106115691421873) (lf 3162383) (lf 106115691421873) (lf 106115691421873)))) (node (node (node (lf 1155085) (lf 5906178056) (lf 105564391079976) (lf 1155085)) (node (lf 11476967587) (lf 139103322218715) (lf 11476967587) (lf 11476967587)) (node (lf 8707655931444491223180) (lf 1080992019110461640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12416639145) (lf 1728691) (lf 12416639145) (lf 12416639145))) (node (node (lf 945853788618670227) (lf 1712209) (lf 131953610063926) (lf 945853788618670227)) (node (lf 125905692598437) (lf 1144037465621479582) (lf 125905692598437) (lf 125905692598437)) (node (lf 62126769446959) (lf 139104127639781) (lf 62126769446959) (lf 62126769446959)) (node (lf 1564735) (lf 17114816747) (lf 1564735) (lf 1564735))) (node (node (lf 101165808402568) (lf 14698602707) (lf 1966192) (lf 101165808402568)) (node (lf 127005875364007) (lf 15772442787) (lf 127005875364007) (lf 127005875364007)) (node (lf 132504104607917) (lf 1648386740367253550) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200686117039) (lf 2089087) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 8191210140627843104918) (lf 1108003719927611542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560118009301034123428) (lf 127008828350631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 837769598262853778) (lf 1085498367919587536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 869299194305118368) (lf 3293455) (lf 869299194305118368) (lf 869299194305118368))))))
set_option maxRecDepth 524288 in
private def p2469963 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16ce19d82308a4b09842924193833a064a289c17b05ba02dc28945b1821e0cf41b0832a8b5f127c17645ad8416127a2c0c4f905420f522a9c2df0aa515fe186857e89df0b54277455382f6154a2a1c2d50a8508261a3820889d70eb42754539862614e2237c3450b0110ce19f846e886310cc218407380e6014a2d5c21104d516a6019801c8483090410e455b841609aa03cc1af00f2156a1c8c39105dd169e06c83ab0abd16960e881750321157e188855e866302cc19882e48b470b7406983028487090c04582c68b430ab4139459f801203f211cc26b04d208e4109400781fe001c081459d817a0412068c17701a1166e06081048b33006c082459782ee03740ca44eb82f213aa1cac0b90009063e1ca818e8937096424d4595815a106a2c9c16f0919065e0d0816302a6148c0168049032d1646022805c8b1f012402d458d8166162e19a83cb83020e2c1e5458981620b9a2abc3ab0aad161e19784c28b0b12fc0c04583833e012402f407380c201cc02e4581861a12d229cc36105b614e22bfc2d5069202fc177457d842a15522bdc15b070115d62ba83cc81d305bc07481ec8af30ec42844277872609aa074c18701d20602040c08104ed15de1c982688aeb0a641344573841609ba13dc35b05ed01f605680ec80a309ec13f850d073e01f4028457184b2099a2b7c2db074115b6135800900b915ae15082688ad30834135456781620b922b1c3bb05420f621eec3dd06760d2c23d8563046114ee1ee853b0acb0d0c23d456387760f621eec3d707ba0ee423d45618176030c002455f85aa0c1a276c041055613b22a2c4f90a89157621b83b30881156e03281ae8a6b072404281ee822f04bc08b44c982f614d208bc0a1022d059e0b384c8897305d425c4559873e09a22abc19d0a4606440c980df09a115561d6804d0931154e08980a88aa305dc0bc80048a9f082c24f82f087c30ab41f0454d826e03822a5c3ab05ba037418141e38752078a2a4c2d905e5151e0a481ec8a8b0d141ea446f869e08c2219c34d08dd10c62198345086114fe1c68173087111be1a8846e8a3b06dc29f4209841214722a1c209061e0bb22a0c3b9067e0f6a29fc20503fe076c27f452d815a14b229ec355068608c229dc3d907ba0ee41dd835504611456013816a8317031c0c5804101eb016407a805a83f7005c016410b83a206c40ce851503f6053c27f8049021514560ac81a103f5042e0ba818f03260e3c1d581ad0216038a140c17d050208c2276c27b04fa0ea410c441985ae0e8220bc17d02f60012209c39704d510361cf826c861305bc0c44305860a0e44184440b851213b214bc3bb052d0096205802487eb102c1fa44038826100a1dbc419076d0ffe20c840c876f105c1db402587fe00921fdc3fb004912de0cf84b6852f096c14b41d582ea0752260c173098112960cd84a4891704bc24541338266145229cc3a9042a0c0229bc2d901510f3e1d883ce82c3013c0c9415182c205440164535821606b2299c10d015114c600b806080a30eb402881928a5f006c0304281878a043c0d640a5814a028e05183a084f709ec1c9828084ef003402c4185830a09da296c0b1086114ae0df82008a530684102452782de1212292c04704f912de0c98191009212da146c28d051609e2291c1db03b200b2290c16f091d128e0b184a287e3013402f4039802e00e21f7c3f1071e0fba28fc4bf091d147618b82ec8a370ec41e6451982ca080a28bc041055609f228ac329022d144e08580a88a23010413b450f86960f52255c19b0955143613f828104be0afa285c3b30a130a6c1e6450784b209aa282c325070d140e1c9826689530964134429785420a5a09ac195032604d42544501873e09aa27fc15d029e00b227ec35907090fe61fc802489f705040f944f9877211ec27bc39704d113d6058847e89e703640c844f1811207ca277c30d05dd13b612082c689d7013c0ca44e9829207ca273c04d0325139618882ee89c7015407e40d181a20642270c20f05e5137e0b8848e89970b5418884ca899b0ccc1fb440f862203fa204c2a109990ff604981630342080a0e7c025039e0ff4207840889bb0cbc1e544db841e099a26cc2d504160c3c17844d78182084417844d586760dfa269c36105b60c02157c2af04be09e2268c0490059133e04081ee899b096c13344cb81720bba264c1550059131e19c82d705d913160b481570059130e1d883ca805f087c017821c898307340c444bf87160f320eac10903a90a0e10582ec83c7085414141d583c606b20e9c1d303a912f61cd82688977040c04e8104897307440c944b781aa00b225ac2d505d912ce1a882ee847708ec11c83d4896308541d4827e895f0ecc1e644ad81a205dc0ca41d583aa00b2255c0d5094f129c0ec8395872a065a254c0750059129e0ec818e894b054c06a81028947054c01644a184b609a224fc39b04d512760e683e489370a94134449984b209fa24bc2d506220c0a24ac25904f1124e12e82688923023401642c585360b12247c0ad0301123605981808917028407244898196061a243c16f030d1216058818084c7098c1d04483815e0b92240c0b305c911fe0b8818088fb05bc0c0447b854210561548230880f02240f743f787660f2a0a6c025029a0fdc20a840688f3032c17c44778416099a23ac14503d9) (ReplayFast.packedGroup 6 0x76424845f7836615222fac5230405170619685be840b06740ff820502d2148a2c5c1430b8113b6024818e89d7067c27641638b1613ac04684fe8073058c01c45d184b20ea41d0445d892208020d6c1ad08b9097e12f845c847708ec22e40ed81da1172269c4d308b9169e2e8845c8b47168c22e44ed89da11722cbc5a708b912ce259845c80a3014422e457d8afa11722bfc59708b915be2b7845c832f065c22e4497892e1172003c00708b915ee2bd845c894f129c22e421f843e11722b5c56b08b910d621a845c83c7078c22e45138a2611722afc55f08b9155e2bf845c896b12d422e45398a721172277c4ef08b911be237845c8a97155c22e45438a86117226cc54b08b9132e265845c8963136422e440f881e1172245c4b108b9037e06f845c81af035c22e40d381a6117206ec0dd08b9085610a845c86d30da422e436f86de11721b6c36d08b90d861b0845c85bb0b7422e40d981b211721d1c3a308b90ea61d4845c862b0c5422e4311862211721d5c3ab08b90c3e187845c86270c4c22e42f585ea122a071c2f501c50dce17a837281cb0bd4072430b86161172182c30508b90c0e181845c860f0c1c22e4301860211721b8c2f506e10d9e1b3845c85b70b6c22e42d585aa117210dc2f504350dd617a8374863f0bd418f421985ea0862186c30d08b90c8617a8320838b059418c838880d307141da817100d117ce0d081b309d607fc0b181d28be30ecc0b8838c8bdf128411843f1803601341f884ab0921075614281d48bdb0a6425745eb85320cb41e845e9865e166e14d83d08b1708140ff815d03a5153e1de81b307b115260d084ea8a7b004c2cd449d876a1272288c20503fe076c25144e58b7a15221e5c0af0b150abe19782e284ff02b419983ca84bf0b54272401584be09e415782b900290986130804704fd13ee14d848c89d708140fe809303a510b62148180840f081c11843958a9e0c6c26b839486bb14f421642fd817a08c20cac39f0a220652064c35d01920bf20f2c1cd03c9123619983d0849b09341c341ad82ea13ea0d5c1710919044e08981ac826306ac098811486bf0c64275407380e601720d4c14103510096012835e868f0d1c1c44565836a172c2b283d886130d04184416182f205822efc5db0bbd09061208454885305bc0b88436847708ec1a784b486530e9c06841178652045a0d4c145085103b60d480ed02fb05f400245df868e0bb22e9c3c7074107961da81e5098116d616b85b48a9f0c6c2a745cd877a17320a3c21104dd021e0a380868ba30b5418684ef05da087c2e7c00b000917161a585b28a7f110c1da853e89670c44259456d84b215b20cbc3ab032d0e460da83908ad70c342e944e185b21382267c3ad099d087e1d5821e88630b842184517825e1712259c2d5096514360a58087810e07ca27dc3ab032113ce19682e489db0eac27944eb86920e22267c261009e09f224cc09b07090be609382f887230d0c087811c86130b5c17742ff86aa0f6a00ac01508c50ab61d8816f0719005600a845884eb0b5c2ef40bd84b615aa00ac44f030e005421c40b7817a02dc0024263817e0e420f5c5170611079627683e4839711841d8838c83530b740bd80ec83330a842ed41878396101a04ec17d04c501d6094818680a30c1c180809d0a99006611c800b04d500562318459002a006403a8457050a0ab400c819f0756036413a804100a101d606c83ab033e013427584ad0bc2001202cc01b04160c6c112401580b200640cf801480a3016c0c785cf00e9006622c844f035200640408051026b09c414285e880a302240f781bf08ba115c1d58175009a066424c825905fe03b200cc01908b100561d6804d00a200cc02e8219002a1542019c3ad009a017402d80330269075615682748033113c00c81a98112174422140ed877a0e8200cc4210032013402c4019803202062bc84608033020400c80598bd20a1422b4019877a0bd41d6842f036a07540d481bf03ca143410c8019099e0162040c141015a13ec04080ec83530ef40da81750351026e11f82c680eb01d404d81ea8b970ef42e541a98352066405081ac835306640d6812f01c501a62e88069035117a62d084568bc7022427d45978756165a075c0c7027a03aa2b7c3b90add087e16e85e2801f087c017800e8adb01342b68004894f067424880df094d179e026805a832f03640cb45e58026006c11c40c38422030c1794491812612422bdc3150af512ce05f84b283f7016c030804b03f500de01b83808bc70374183409b8052026a20cc4190bb5104e2ed8412802300440304019803200b22f0c01300b9177e19f82f2800f036400385508bbb0bc42edc20f0461176616c83a0841b083413745d784b2156a070c09d01c117561cd826505e5174e16a8349050516c601a803702050a4614883a0886b0b6c1e285b0886310c421a834908e517460e281ee8b9f05d40ca45cd836a0f6a2e5c1b507ad022e045814b03e515d612c83b10ae917260a484f08b8f0a6428d45c58142038228fc29b0a3d170e022819489cf0eb427341c18382101a2e0c0ad01d516fe1de81b307ad16e619684c282e705cc2dc45178a2e0f92289c0d30a25138605d835309c116f61a08353046116ee1eb823d07b116e60e681868b6f08442064411870e08dc1c04025804a10422dac33905dd)) (q (ReplayFast.packedGroup 6 0x10ba1f8c565085d0c26184842e822f046408b43e58b9a10ba1f0c4b3085d02de05b842e87230e4421743bb8aae10ba1cbc5bd085d0d5e264842e86ab138421743538ac210ba1a8c1190a590a06140842e869b13fc217410b821610ba083c107085d053e0a7842e80470464011410f821e10ba086c10d085d0d0e08c835686830d0c217433d868210ba0acc159085d031608c80c482d704640b541158232045208fc11f085d0ad61a9842e84ab0d54217411d823a10ba090c121085d06ee08c81ba846b0cf421741c9869a10ba0dec351085d06d60da842e82b7056c217415d82ba10ba03ac1190379009623c848900ea0724012416382c610ba088c2df0a65033e16882cd046a0952054c2df019e044405441fb834200ac04681fa82130424217415382a617da07cc2ab056a03e41f2438f877a06cc2ef438989ca10ba0b9c17307c6031c30543718c3605e41d04127824e073a1a4c1f3027a0a6424c409b827a026c1c44329869210ba0a2c14509e1098e18c826283630ee419283d682bf057c0d88200833311bc0cc8544817702ec217423d8ab615cc12d823d04610c7e16e8004817f02fc217431b870e1044014c2530b6200a401a80e5897603920c2c287030a0bea17cc51d085d0b8e0af842e85b30aa428742c3836210ba12bc5cb085d04ce0998115025e0c0a0dbc1b7085d092e2108223806610e210dc033041b155421240cd88060332095c12b05f107de066800f07ea10120f5c08f05a500de01b825280bb016c2d4805c82f70e5c1dc83bb040e09b207ec0d701f903be1d680ee82270f140bd811282a7054c2f941c784ba0964029419784b20ea40f5418d811e0b3a0c4c32d0b3501d60e38074827707240c4412985b205ec1d040fb865a0b8a07cc4c50a5503de1ff83f881e70a4430340f1898e08c2077c1770bb103461ac82f6819b0bdc17d81290199002e005859e80bf0b6c195405782b61662019c457033e0eb402684ad00ae00140bc803280af01340cf85e08027004c2ce405588fe1112003c19f000e03bc02b80f700aa1872003c007094a067c02f8049094600b4081818d07f9027e0ed84ec800f001c02b819f01e60fc418e821b032e164404f822301e211642918257000a08d428180d081e3001c1f8821b0446025c125852301f5027e0cf859106360c7402b80f101f2173c2a8809f03ee04ec0ee83288277067c2c883f1000e015c055820d012612441c78523095604ec1ac8371045e01e4173847108d211241da83e0841b067c29741f7833e063a0cbc21b001608340c78459044608d412b418f812e0182079c057031e065c00280c101e5065e02b80b901e5063e022805e81e7015c0798393003103ce02b80f1033e170c079800501a2116429140f380ae03c40cf8007063e081407981910a4607e400840f380ae0e7c00c405f833e12ac02f40ef80ae067c07780170a46063a02bc19f032e0b0c02b81f7032e067c00b80f30be90b0e0fb80d5081d07de0cb82c3033e187c25181f709d9103e024818d07fa00b20cbc15309c503ee0cf82030b06128a003c19f01b2065c00380fd081e005c2a5839f0bc9001e0cb819f0c42005c07d80070a9518860cf86210c47024c03046218a960e7c0bc81770b9e09aa30fc19f01fa138c30ec0170be9023e04a808f0059186e12e8004837304640dc41238246053230cc2cd011e018a30bc24905a51526152849282a7054c248419b8a92117a04cc097040502460cd82c30132024425181fc84530c7412482288c2b0a941ea46038562180a153c2a707a9168614385a08c27032c17d40998a460264161428d87520854146415182a20e12308c02904a5183e12782d0844f0c74113429f853e0a9c118443585aa0d842da84c706720f1419584350006027c2e745dd8b6a177223bc25b053a11da301c3a30c0508ce1d48259046514561518511853a08c225bc47f088d104e12282d28007000400180c4871f0e3c1cc84b6852b00ac28a429187720eec20942058a220812147c28f05210a4e1498295074117e604b805a84cf0a2c14782668507091415182ca84f30c3c16a82828467085413c422784920e22112c227044a08cc11845df854a0f62298c22b0bbd138e0d084e28a2306742fc4459834214c201cc09300710fc60ce83f08587066c28842538586094a12bc2c304ad09461618250857f0b0c15f42bd85860af2168c2d108b10b3e1678458859b0b3422c42cb85961162169c2d308b1025604a84588133026422c408f811e1162048c09108b10a7e14f8458853b0a7422c4097812e1162127c24f08b1092e12584588493092422c42c98592116215ac2b508b10ade15b845885630ac422c42b385661162122c24508b10a8e1518458854f0a9c22c42a5854a116226ac36109a9183619f82828a870d3c2a14549836605942a4449b89361162139c28704e5159e110826a82c706c40b1432f865e159a271c49101aa138c2554599863a16622e1c1790b85182e1ac830a825b04b407045078732064a02cc20b00b2141c10d460987620f8a303c2d5074117e62fc808d0989181610a82608c070d9c1f441f1827e071c0f84065808a0192300c3b905b60d8419545ff81660b9a298c0930a6117f618a816506760d841c044b78a4612da02fc49100bd17ee16e83ab02ee0e82041c1c3010607ba2fcc20503fa) (q (ReplayFast.packedGroup 6 0x183a18fc2b1052e0a942a4861886270d9c1ff41e7853e071e198845e8207108422d8103062611820d7c393038d040e22d832f08be116c21d852708720e9c0bd81e9011e0d8c28a810282470e9c1c9817b03ce048c0d741f5877e0d8c0fa42c986c60adc16483de862713e405884f30c290b2e10b829082070b4c166824f056e040c01681e9872607a416541ad83ce06b20fec459025d059e0fe801b0bd6059c114430b833a081420781bb009212e2182c19d01310be60a081f300d61612173c3ed04020adc1a642e583ae0faa167c2b100b5063e0c782d283230f0c1674123822e0642074c0e9090e048c0f6417b872605ea132c1dd074e0faa108c2650422154420c42dd85ae02ec061837106a50b4602982d085230e8c1b683bf06d20c2a049c19d0012024c0ae828c82d305a410140098a9605dc0bc8005052200220b5c2d107d6080c1b7816a85a30d9c1f542918a9605dc0bc8005073e129c0268569042e0042146c1dd040508ce230845b046617fc12b40bd817a171212bc1b504ad08ce034844280f709642b4807b04660eb41d48417063e0a3a12bc3bd05fe095c2b1834104610a2e146807a849b025c2f3418f83be0b441c2828b05820f0a006c00d031d091e29084408457067404f840e8427077c1c040af815e0b9a103c29f08c107e60dd802303a6093c01c41f585660e941f441df853e17ac230419785660e9424a417b874e0fca0abc42b08f2110209cc13906ea039400b812f83c2077c016411580a60f9411840a1874e0fa202dc3a703ba0fb2029c3c1077e08c2000c0a1074613e41b383eb03c213140ef802d00a600042b18290800302841b383a309f20fac0f084c503be00b402981d707d20a7c0db8001057a0964118833b086a15ba029c34b048e0e12000c0a1074613e41b383eb03f207d40f084c503be00b4126819907d2077411582b900a60004109840880a7014c02d40a1832e028409785c5022904be12d80a104d104560bd83d481430f740cb831307a602840ab848881430a8415483dd036e06cc0508115067608c2050c12f032e0a84154831305ba08c41b0833b014209dc181412f85420f741e981b70366065c189820704ca0d8419d84d5025e159c08a80a10609028e16e80a2852316cc1eb407b85f201ec1194197832e06dc1ee41978332065c05684df0a420a44224843d03660812148c2e5065a16fc2214197888a06640cb842683330a7c1488199068a0c3411d8361006d065e14f85fd0332054c0038449087a0ed409a81cd032e11a2222c0b30b2611140d983b8888b1114102841a888b054c003842c886b029c08a424d862609320f1c2ab0082078a1f9c1e707d50fbe1c981e707dd01ee03d82be87bf08d40a842cb86d60faa124c35905ee0d9a0b3c2490c2e0c7416580770562059c2828206857f0f7c15f437587be0dd2160c3df05810fbe1f9846287d30fa423143ed87da118a1f5c3eb08c50f9e1f78462856f0adc231436d86da118a15dc2bb08c507a60f4846283c3078423141df83be118a15cc2b908c50dbe1b7846283af075c23141dd83ba118a1b5c36b08c50d8e1b1846286cf0d9c23143c387ce118a0f3c1e708c50e8e1d1846287830f0423143bf877e118a1d2c3a508c50e9e1d3846287270f0c231434986920a7a01fc179007d06561c981948737000422240f1873603c21e2c30d08690c8e1488322820f067c08342638176098a04ec3c70139017e1e2805e81b702ec06d447185ae18321afc15b06bd013e16b804e82bf0ca40af409f833a027a1d6c3a90c090cee19d860082c30eb40b041038726040a12ec5ad04b910ce019859704e2085a158c2b108c50bfe15482fe845b08b4298439d861a0b5c1b083028707172422f437f82b60c54009405f821e017a1a3c47704160c5c26382310a620e6c24c42b38566118a149c16508e100de01b837e825b0a842a2404f867a030a01fc04f04b20a4c01f40e1825a0d1c07043698a2e0caa110c04700b904be0ab812f07060884182420982ea174a078c20b0412096c0784323886618520b9c39307360ed40b940118756001c00484910126037c2a5839d073e0c2c18385ab06d20c8a004c19d002201842a580090a01126615184da89170a74250448986d20e021dcc47f08850a7e05e83b904620a7c1a5839487730cec1dc861488e3025c294435186a210b203ec07d08551116022805c881f131404c43e58c06118a112c1350849005600d831d0a720ea410a801504490e5627b861484bb082c1ca825d04d50bd60db840e80430bd401041c7836a0a9417f83e5068217ba083c08f00c2016c00b84d081b7036c0838536803b007401381c6887713d42214131814e04c21c4c32909dd0be612c848a844f025c08541fd82b6089a0ecc19d036e0be424881d9029e07f21a3c6110705091605d8388823b09141a341098212047209dc3290b5d010e021813a85df0bbc17d442f806610ea177c421019610e216fc2a304d1040e164826881cb0394081410d85be0434195411f863216d2010c021023d08e630d823884c70e5c177415f84c610ba099c15f085d004e009842e82330464099405780ae10ba0a8c151085d0bfe17f842e8187030c217440f8a7610ba14ac1190529000e08c8002880b144c21744038ad610ba1ffc57b085d04c608c813082230444217435f86be) (ReplayFast.packedGroup 6 0x220e0c3bb001106ee2778008836f169c00441b5872e00220d7c35f0011069e1848008828f051c004419b84ea00220c9c5ab0011063e2ea800882e7176c0044171886200220b4c3550011059e237800882c71504004415d8a8a00220adc4d70011054619c8008829b0cf4004414b867e00220a0c2f1001104fe1748008817302e400440c18182002205ac3170011005600a80b4827b005419b4123856a0022090c34f0011045e107800882030bac00440fd85da002207dc2f3001103a616b800881cb0ca400440e18632002206cc20b00110336004830d041609e4263823c816f163c1a640b384b60822048c00905aa0bcc14885da80f700241d182d5061a0ca41b38389045a0384181401980120e8c16a830d045a134c08a401585c2002622d807b089e002400385890841002603d844f0012116c21c816f0b12108400a853f039609ec0cd401580f610e42278009002a04d400c845680f70054004857904650186003819d0afa01341cd857f0ad900660d0825900320054004807b00c2110a02bc35902a1005600a858908b500d60e98132803701142fc40158842006c02b845b006a00241198453054a0e5400a84a106b9015e00d845b006a002400a8461036e0244152854f0a7d00d62c380088037108400d803500120ab421c401b802a117c0ad819f01660c7400d80570b22048c11440b3806609c40cf801508be085c059831506fe087c11c40b38066060c07440af86b2182204fc2950405018610a81cd093a13040b981e280a308540284035840e117a017c2470855002e1d283c105720fb2004c0610012116c017800a8057027c05b802b04ca02bc1f3400b8166018401a800b0012058c28584428167002c0d0842080c3018423040b187460b6c1b6830280c300d417a800a803300642f281fb00c2128c07e8490806b116c01a83a3001602cc058858d066211cc1b383b9018f0e4c17240b1806a002c00081c708b502be1cc83c109ce0af2036c2bd022e0fba01ac00b0012116c01a80af016201b421540b1800e164c0368440806b116c198803509f2002c05880d104c902c622d800b090617041a8408389f202c201ac45b0016117c27c8593006a02c420d40358012002c041845f09f206840b282d9018e0cb42c0823106c60e1412980350c45031e240845a816302dc132408388b60cc40588082816f0dac04f40b1815e116a041c00b0106117c05b83a7016102de22d8593083502c6102809f06d607a413284f90375027e0ce81dd074e12440b4809f0059020e22d81c708b6002c00d81a1000e059418e859901ca02ac1b584f3070101b619a859a803f06e41ec40158bfe116a005c45b0bfe02c40738009002a13e4227800b08be072404483f107aa110c14c81ef03e607040418125029a00c416382850445002e22780150162002422d80c70112039c0f981ef027a04fc0a581bf003e06d422181c300da06ac23d8439033e13ac06c840d00161542036c0cd07f5007e00f84f908f603ec1ed401f89f20bfc04481ef037e07cc09e834107b60a6405b844302e211fc0558121003e01b40d3838c816f08bc1c88281016d031e2278009002a0f240e0808903e205bc286853507f20edc1c6401588c2113c05880090282057414d845f097e0604055801508aa059c21c4015853612fc0c080ab011207cc203812508be056c0738535029a1154018801b063a0b1c0808285018e115c17d801482cf067c02b415d81ce0a2414d808909e2101c1628243024a053e038814c828300242f4845a824712ec2e740b181621082071c40b084502c622780b1028213c400440b1816213e422d83f10875017e1b6805e81631084230800908b600be14d84bf09090026004802f03ce116a017c00909f200bc0db85de8013116c01780090162048c0a7809701c6080a0a7c123016200bc00481590131048e01781fd0011038e0b281c6816300bc0d08009805e063c00480b100ca1102058c009031e00bc0588065083502c600483cb08b500260c7802f024602c42208097074e07740ce820302ba0d340a78009013f012404f80e302ee064a091c41b074e07740ce809702cd02c60c7802f08b6048c1978097016206bc1f382cd03ee067402d828d07320efc0ae814f05c60dcc2a541f7887e0d8c28a41af812e0adc1a6820104060b0c0ce842c8247075c0ee855d09ba048c21f418f831e164c22d412383c21314091418f88b6063c293842a83570e8c1df836d07d5063e017845b055e061604b845f05c6048c0c2818f07ce0b341b18510831f06141588231077e0b241b1857707d5061615184128247025c0f0812f049e0254159818e80cb025c0ce81dd040607fc1d3830b03760a541c981750972048c167806482d70e8c097816a82f70adc03f4167851a0d3415b80490a0e016a017c45b005e079c081c4f90c2a09541a081af063d00be22d802f02060cc422f858d088209240bd81ab0885040e01784610206039c22d82af08be059c0c28271049506160ad80e7085e03a4189833b046e08d408a40e988aa010e14381f6805f116c2c98461089e040c22d82af08be059c01782b3032e07d41418219022900be22f815b042e115c0178313067608dc0298344805f05bc0218455050e061401780e8863f0c7c118434587ca0e8c1b3831509a61044118433b86ce0c541c34095812a)))) (q (q (ReplayFast.packedGroup 6 0x122c08881ff03e2173c07e403f8936000a01ec27d0096018a00bc0170002000c01e8225005a113c0cc8382807b00640018001047a066422f8145089d005e01e81fb000613e42e8816d002e000400c848f009900f60018017009d0006001803f000200e604b800b81be094a000c003007e0e8c005800109f207ec0168217007204840a5823104b60a84136813f060e028c01e4039800613e40fd83d50b020a4420a402d800603640f182070416102411840238366031c2a781b108f5000600183a30002006427c81fb047a08140ad821703d20c1c011830104a204dc01c836d025e00b411882bb07d9002e001803f09f207ec2e8806900d604840a5823105420ae40058493052e0784031406b8032000c27c81fb07aa16041eb82a904620db40d58131065501460fd81e300a2074a034c03f000607ec27c83a30366027406381b10b7608c201fc003007e014e2458252807f00fc00c805300d20894214848e80d305040298003007e006427c81fb04b217440b6848f0836079420e4053807e000c027c04f0242052c17e404f80f607fa01fc003003213e40d985df002e00fc112848f02de10e201fc1530005005e12c8193002d006600181bd0452006401f8199020608d4058845e807f006401f844300d2113a026c41f00d2107201fc2570005006617a8002802f07ec1d480ec8007000c00b8019007e072c22780450352060c22f804d034a07cc23a806f00be10ac04381270b15013622f8091020101161d181fb06ce071c180804d019a085a01fc019002e072c0018045007e113c22f8461088610840a481f300d612ba01fc3a303f60d9c0e3822d01ca090c26c830100a6030c12a803f000901161d181fb02ea02cc1c983a10176013c06181230461006600b81cb000606740ee8019012e00ee1018065033a02da00cc003002e072c00c803b0202000c00b80190076077402281cb0189011e26f844a808b0e8c0fd81c7045a0b4201dc1dd00c206741d181fb02ea02cc1c981ad09720114024806d00f1006600b80030125005e001801700760064023812908c1011e001803b002e10e400c83a308fa011c055808f022e035c100404783f608140ad823d00320e8c23e80ab022e099410085a3042e001402380f4820306dc21540c588be024613f816880f702ac2164019838e006201dc0170006118401d81590122117c199807a81230e8c0fd8367038e08b4180830300a6085c12c85d1014604640bf852504d60ae410a823102020caa01dc03b07260e8c0fd8367038e024404e80c4812307ec180823d02b6168c048821682d3133420e4159831208a2094c45f00bf09fc210403b89f6117a00bc461000607ec00b825d0076017c21680ab0916084413185ed0885017e1d181fb013a06d40fd83a3013a030c02f81730386186c16f8230813b096c04e812900ff064c00240178006005c082407b87ee110a00bc01700f6117c1d1807f0163113c2e4842080ff07ec102815b017e101403f821080f707040e4807a802f0e8c00b8097016204162f8844281bf0ac414e82cc81630e4c0eb82c305cd005e00b8429071a0ecc2214017807607ec1c981d705860d5c00b8189042e030c048c17d0ba1005e00b83a303f60e4c0eb82c306ae062406180910c3602ac1d0816d030102461d181fb0186024403fc09d000900f60fd83070a9a0c0201dc1e303a602c412d822e802f0e8c0fd81a1040a056c05f81590422041407f825b0782005c06b80d3074204bc0168491000a00f401d82bb00fd000e0b481bb00061182062c1fb038e08b41074003818a097c0e583ab03f6071c125804d042e0c1c180800301be0dec2f581ea818b097c0e58245009a085c2dc8002809b071c0fd822d03960eac026825904fa064c2a8828f042a08c406280dd048d0916114829b065a0f3a0e5c23d048906ee230816903f6130c19680c30aa2171c05d8268836f137c22640038376000c0db4169887205bc0e541118242045200cc24b003102ee12d861b02d2037405d8111046100fe1d581fb045203f401f8216841f083c118403f807e05ca0fac229043e081c08ac14b04610386070845e803307ec1168019022a07d410b4265840a0e8c0fd8019022e0c02058c0bf03f606d407e8173077e0db41b480b0829b03ec0a6823084c707ec137826902e604fc12c82ca82830a2c2544117840a07ec0ff8141064a045c1a1425d817e097212fc4c30666117a12ec1fb040a122c108c141034e05ca094c3c702510026108800883330664004425585ba0022116c22d0011094e1918008809f013c004412d825a0022125c347001103c6078800881df03bc00442498b6e0022123c39d001109162198008838b0714004411f823e0022121c389001108f612e8008827704ec004411d823a002211dc5d70011036e06d8008817f02fc00442398b5a002211bc353001106f60de8008846b0f84004415f82be0022061c0c3001108ce1318008817702ec004422f8ab60022094c129001103ce0798008845309e4004421f88ee002210ac5dd0011083e1e28008841711c400442098a7a002202cc0590011081e2a18008840b0c440044201892e00220ffc25f001107ee16a800883ef12d400441f1899600220f4c23b0011079e2af800883c70c3c00441d3896200220e6c573001107262018008838f0c3400441c3848a) (q (ReplayFast.packedGroup 6 0x5cc23e85850882041c0aa83650425005624984a90039004e22f80e10022122c08f80210429004600880150b92002a008c0150016178c000800b08be0044013817101120064009815d01a20d2200ac4210002005402c801900020164120401588be002c00980bd02ba04b414c82a908420004044805901c200dc00a828504620d8c0c38222802b026c0f9401388c2004600080110026002c2a3808b09d2021417b85f105f603241ad80cb039d004e00b801100260a6c044859b09e20de41634013800e000420f801300b20052008c01108be006411780b501e1006614484548023004428f80010022002c04481ef010e166c162812b00e203dc09e40118022005e1428289002e108c11d8424802f0004144805908a9004e0038001083e016422840118016004428484f10716060408d859a8023002c14d8089080e07cc1638031024a053c162400f80020ecc09581ce801b0d8c1df80a08017113c003c011000e002c01c803a80170044003800d001e004c0088007012e003400584408027025c005801e801f0044003800d03fa068400b800f0026006c220829f087d004e22f829f085500360008011000e0034009837700320c8402f8439012e05bc0c080df0156069c108802182e6127a00cc1fd0342005e1bb8097001a0ff410184a3056e033a009c439001e06142908420801f025c07081a108be14640b2812f049e07141c381df0321001e00880070026000413d800f002e11cc1c78046802f0a7c05680e70202148422081d1060a03ac115400f85ea11cc17182f5003611041138305089a0ed40074013800e0044000827b0026148428d8299012e10e4245819d049a0b342c782c08027117c261832d012e04141718133006a06fc12784fd0c11003e07281bf03b6148c1f1824f00ad001e0008011002e09ec003845f053e004c007842a8027117c04b800d0026108c28d829904e60aac166401381c205940d08099037e130c19680af0701001e00c845f0842000417180e501c206bc00381a1017e004c08e824f004203fa00bc0190022117c00b8023001e1092011c45f053e003c2ba842a801f0a7c070800e802f0004008845f01ca0b8c04b8023084a038405f800703420e0400b82028047000404b845f053e003410c802308560ec4106853f058600d407c80948047000417180e5001a0864070815f017e001c0d083810412098410180ff0272001412c83270149005e08f8138802300440068015002d007e215801b8c26000200bc00d08a9005614482408023000400b80150022001c041845e8023117c00b8011017a16fc214801f05e9005e00a801708be00040ee819d000e00aa00bc01508be005c00d802f053612fc00fc48f0841006e07282e308c2005414d84bf030202ac08281d70586042422e4017800200340d080e102ca005c18d836b0921005e000800d034203840b2820306360d8c09c40118342004200ac017002a000413d8001001a08642aa801b0b42086c23580bd03b216fc01e401b800e00342328423017a07642df80ad00a9005e00a8001001a08642aa857908ce168423640158032020400a800d05ea117c05e815d0b7e10a4216848f01561654112841d031e079200ac1a10032004600084f9001a117c07080bd02ca0b6401481c4801b004400684f9002e001c0ce801506ee006c17a81dd00b6008c00680d904ce007c15e4023811a027a00fc19d09f2096400f80ef0ad9006e00c8015802a117a00bc017001a0364204827704de008c154823100f6066a00bc015002e006613d8000802f08ec00b4011801a004427c821f022a185200bc13508d5005606c800d016a13e405e82d901fa160400b400d802a000401f802d00b2092c215847306b6055c0ce801b039a0a8c00c8143001a01f200cc21f0462036400c403b812e001c0ce81dd007500fe01f8015800200b402c821f0082025c0ce81dd00360194146810b00290106000805905dd00fe2e381cc803303a400c402d805a1182013c0d9004d00b611c80d905360f4419680fb01561612013c0b50275007e0b084cf03b6077413382be803308dc0a6401781d208c200ac34d00ce01240bd401189f20484153400f8342059408e8293013208240fc4003802a003c1fa84008003000c000801704a6000400c8011008a009c0e5801e804f000c00b81cb003213e40ce806100b60af403b802702d50046001800109f2005c1d5803f0012059c008845f053200b40e5844f0b9202240714011800200441cf817702f201fa008c02d0002018410b819d0396000c00b83ab007e03cc088839b0022063c00280ab00ba037402085a503aa12da01fc0030002005c27c811107a900f626f8446802f0eac27c825b054217ec079817904920012000c00300a600b40018199002e000400c801f889e06a42784017802e000c016803d042e0e8c0fd820506020db400f817303ee0484118401f802e0e8c00181fb040a056c01e802d042e079c069861b01e6000400c84f90542105c00f403d800607ec00b83a3007a00fc12c819309f217440008019082e06e402582a90462052c1b6832b009a029c0d18221000901360fd820503e20462025c57102c605ca01ec25905420ae404e8493007a0a5a01fc23d00a1005e001801703ea000401f804b0a920a940d1801d828e09a4039801d00b9012e2a481fb040a) (ReplayFast.packedGroup 3 0x434047837d05a5004e00381a30029000e008848b04a6000c21040098002004424581cd0926051c25e832104660012001c0010026004424580590006115400b82a3003208c42208033020e067c14380d504f606541df83a7001209aa00cc0010022016422a82190b8e065c021842e802f000402c84550022122c2498147095209bc2ac8005085e05cc05c8287043a09cc054823f05560632001c4610002004c23e80ab00b2086400880170532171c246819708aa115c1438002802f05bc008848b0926051c1378559000a05cc054808f0316154c08240138842004422f848b01c2004c05580b90182186c134826b0532))) (q (ReplayFast.packedGroup 2 0x7b40df827f020201d4089400d80261184000801108be077c14c80030916002c2e38017010e16142f684bf079a02ac1d7818f004a09ac0b980e906c60b24195800d021e10da009c01108be092c00180e70916002c249814709ee09bc2ac84bd000a05cc009801508c2005e05682f8802b054400880db0466) (q (ReplayFast.packedGroup 1 0x3400284610002002c0a481ed03e601bc28682990b8e0f3417d80cb001d0016003800b000600340a4837701ce00442458493028e09bc004800502e6) (ReplayFast.packedGroup 0 0x4424582530006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469963 : (runProg 5 (evenMask 217) (s2469963,get4 s2469963 0) p2469963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h10 h14 h26 h28 h30 h33 h52 h58 h59 h60 h64 h108 h122 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u76 := (R u33 (R Z3946 u12 12) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u106 := (R (R u33 Z4085 33) u42 42)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469963 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z1656 u128 128),Z3495,(R u65 Z21 65)⟩,⟨Z758,(R Z2221 u108 108),Z758,Z758⟩,⟨Z1019,Z2641,Z1019,Z1019⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2907 u128 128),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1845,(R u33 Z3985 33),(R (R Z295 u69 69) u78 78)⟩,⟨(R u65 Z849 65),(R u106 Z2361 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1128,(R Z2698 u124 124),Z1128,Z1128⟩,⟨(R u76 Z1437 76),(R (R u121 Z2945 121) u122 122),(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨Z493,Z2028,Z4048,Z493⟩,⟨Z906,(R Z2434 u103 103),Z906,Z906⟩,⟨Z1193,Z2786,Z1193,Z1193⟩,⟨Z1554,(R u121 Z3143 121),Z1554,Z1554⟩⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u108 108),(R u121 Z2106 121),(R u33 Z4099 33),(R (R u76 (R Z598 u74 74) 76) u108 108)⟩,⟨(R Z964 u67 67),Z2541,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1224,Z2833,Z1224,Z1224⟩,⟨Z1589,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1750,Z3610,(R u65 Z65 65)⟩,⟨(R u14 Z774 14),(R u60 Z2240 60),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1051,Z2645,Z1051,Z1051⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2911 u128 128),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1870 u108 108),Z3995,(R u71 Z321 71)⟩,⟨Z859,(R u106 Z2372 106),Z859,Z859⟩,⟨(R u7 Z1148 7),(R u101 Z2742 101),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z3039 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R u76 Z525 76),Z2054,Z4059,(R u76 Z525 76)⟩,⟨Z924,Z2463,Z924,Z924⟩,⟨Z1200,Z2792,Z1200,Z1200⟩,⟨Z1559,Z3158,Z1559,Z1559⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z4141,(R u14 (R u10 Z653 10) 14)⟩,⟨Z971,Z2579,Z971,Z971⟩,⟨Z1228,Z2839,Z1228,Z1228⟩,⟨Z1594,(R Z3258 u128 128),Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R u106 Z1758 106),Z3824,(R u76 Z178 76)⟩,⟨Z794,(R u101 Z2316 101),Z794,Z794⟩,⟨Z1062,Z2677,Z1062,Z1062⟩,⟨Z1389,(R u121 Z2936 121),Z1389,Z1389⟩⟩,⟨⟨(R u7 Z344 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4011,(R u7 Z344 7)⟩,⟨(R u26 Z879 26),Z2411,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z1169 71),Z2766,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1528,(R u57 Z3106 57),Z1528,Z1528⟩⟩,⟨⟨Z538,(R Z2058 u103 103),Z4067,Z538⟩,⟨Z945,(R (R Z2486 u108 108) u128 128),Z945,Z945⟩,⟨Z1212,Z2797,Z1212,Z1212⟩,⟨Z1580,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1580,Z1580⟩⟩,⟨⟨(R u7 Z725 7),Z2170,Z4157,(R u7 Z725 7)⟩,⟨Z1000,(R Z2591 u122 122),Z1000,Z1000⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2853 u103 103),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z3262 u128 128),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3868,(R u76 Z185 76)⟩,⟨Z804,Z2329,Z804,Z804⟩,⟨Z1076,Z2686,Z1076,Z1076⟩,⟨Z1393,(R u121 Z2941 121),Z1393,Z1393⟩⟩,⟨⟨Z386,(R u101 Z1936 101),(R u33 Z4036 33),Z386⟩,⟨Z894,Z2420,Z894,Z894⟩,⟨(R u71 Z1175 71),Z2780,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1547 u78 78) u90 90),(R u121 Z3136 121),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),(R u121 (R u106 Z2093 106) 121),(R u33 Z4089 33),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,⟨Z952,(R u121 Z2523 121),Z952,Z952⟩,⟨Z1219,Z2806,Z1219,Z1219⟩,⟨Z1584,(R (R Z3207 u122 122) u128 128),Z1584,Z1584⟩⟩,⟨⟨(R u71 Z742 71),(R Z2217 u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1009,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z1009,Z1009⟩,⟨(R u121 Z1277 121),Z2875,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1635,Z3384,Z1635,Z1635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1657 u128 128),Z3501,(R u65 Z31 65)⟩,⟨(R u14 Z761 14),Z2222,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1021,Z2642,Z1021,Z1021⟩,⟨Z1341,Z2908,Z1341,Z1341⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1866 u108 108),Z3987,(R (R Z298 u69 69) u78 78)⟩,⟨(R u65 Z851 65),(R u106 Z2366 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1135 7),(R Z2699 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1442 u90 90) u124 124),(R u121 Z3036 121),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩⟩,⟨⟨Z512,Z2029,(R u33 Z4051 33),Z512⟩,⟨Z909,Z2435,Z909,Z909⟩,⟨Z1195,Z2788,Z1195,Z1195⟩,⟨Z1556,(R u121 Z3144 121),Z1556,Z1556⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R u121 Z2109 121),(R u33 Z4101 33),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z966 u67 67),(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1225,Z2834,Z1225,Z1225⟩,⟨Z1590,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1590,Z1590⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u106 Z1752 106),Z3756,(R u65 Z71 65)⟩,⟨Z778,(R u101 Z2304 101),Z778,Z778⟩,⟨Z1054,Z2646,Z1054,Z1054⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2925 57),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1891 101),Z3997,(R u71 Z330 71)⟩,⟨Z864,Z2382,Z864,Z864⟩,⟨(R u7 Z1149 7),Z2748,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1475,(R u121 Z3040 121),Z1475,Z1475⟩⟩,⟨⟨(R u76 Z526 76),Z2055,Z4061,(R u76 Z526 76)⟩,⟨Z926,(R (R Z2482 u108 108) u128 128),Z926,Z926⟩,⟨Z1202,Z2793,Z1202,Z1202⟩,⟨Z1560,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1560,Z1560⟩⟩,⟨⟨(R u14 (R u10 Z665 10) 14),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z4143,(R u14 (R u10 Z665 10) 14)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2586,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨Z1231,Z2841,Z1231,Z1231⟩,⟨Z1603,(R Z3259 u128 128),Z1603,Z1603⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z1761 u97 97),Z3854,(R u76 Z181 76)⟩,⟨(R u76 Z801 76),(R u101 Z2320 101),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1067,Z2679,Z1067,Z1067⟩,⟨Z1390,(R u121 Z2937 121),Z1390,Z1390⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1932 101),Z4013,(R u71 Z365 71)⟩,⟨(R u26 Z882 26),Z2414,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z1171 71),Z2768,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1530,(R u57 Z3112 57),Z1530,Z1530⟩⟩,⟨⟨(R Z545 u67 67),(R Z2059 u103 103),Z4077,(R Z545 u67 67)⟩,⟨Z947,(R (R Z2487 u108 108) u128 128),Z947,Z947⟩,⟨Z1213,Z2798,Z1213,Z1213⟩,⟨Z1581,Z3204,Z1581,Z1581⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z2191 u35 35) u41 41) u59 59) u171 171),Z4163,(R u71 Z736 71)⟩,⟨Z1002,(R Z2592 u122 122),Z1002,Z1002⟩,⟨(R u57 Z1248 57),(R Z2855 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3263,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3982,(R u76 Z187 76)⟩,⟨(R Z808 u78 78),(R u14 Z2345 14),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1089,Z2689,Z1089,Z1089⟩,⟨Z1425,(R u121 Z2942 121),Z1425,Z1425⟩⟩,⟨⟨(R u65 Z427 65),(R u101 Z1937 101),Z4042,(R u65 Z427 65)⟩,⟨Z897,Z2424,Z897,Z897⟩,⟨Z1177,Z2781,Z1177,Z1177⟩,⟨(R (R Z1551 u78 78) u90 90),(R u121 Z3137 121),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u108 108),(R u121 (R u106 Z2096 106) 121),(R u33 Z4091 33),(R (R u76 (R Z595 u74 74) 76) u108 108)⟩,⟨Z954,(R u121 Z2525 121),Z954,Z954⟩,⟨Z1221,Z2811,Z1221,Z1221⟩,⟨Z1585,(R Z3209 u122 122),Z1585,Z1585⟩⟩,⟨⟨(R u71 Z749 71),(R Z2218 u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1012,(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),Z1012,Z1012⟩,⟨(R u121 Z1279 121),Z2888,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1653,Z3385,Z1653,Z1653⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1658 u128 128),Z3505,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z768,(R u60 Z2229 60),Z768,Z768⟩,⟨Z1022,Z2643,Z1022,Z1022⟩,⟨Z1358,(R Z2909 u128 128),Z1358,Z1358⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1868 u108 108),Z3991,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u65 Z853 65),(R u106 Z2367 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1137 7),(R u101 Z2729 101),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1447,(R u121 Z3037 121),Z1447,Z1447⟩⟩,⟨⟨(R u76 Z522 76),Z2051,Z4053,(R u76 Z522 76)⟩,⟨(R Z911 u90 90),(R (R Z2458 u64 64) u176 176),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1197,Z2790,Z1197,Z1197⟩,⟨Z1557,(R u121 Z3149 121),Z1557,Z1557⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R u106 Z2148 106),Z4110,(R (R Z647 u69 69) u78 78)⟩,⟨(R Z969 u67 67),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1226,Z2836,Z1226,Z1226⟩,⟨Z1591,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1591,Z1591⟩⟩⟩,⟨⟨⟨Z141,(R u106 Z1753 106),Z3811,Z141⟩,⟨(R u76 Z790 76),(R u101 Z2307 101),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1056,Z2674,Z1056,Z1056⟩,⟨Z1384,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z1384,Z1384⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1892 101),Z4002,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u26 Z875 26),Z2388,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z1161 71),Z2753,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1495,(R u121 Z3041 121),Z1495,Z1495⟩⟩,⟨⟨(R u76 Z529 76),Z2056,Z4063,(R u76 Z529 76)⟩,⟨(R (R Z938 u3 3) u17 17),(R (R Z2484 u108 108) u128 128),(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨Z1205,Z2794,Z1205,Z1205⟩,⟨Z1566,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1566,Z1566⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z4145,(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2588 u122 122),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨Z1235,Z2843,Z1235,Z1235⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z3260 u128 128),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z1799,Z3866,(R u76 Z182 76)⟩,⟨(R u76 Z802 76),(R u101 Z2322 101),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1070 u69 69),Z2680,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1391,(R u121 Z2938 121),Z1391,Z1391⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1933 101),Z4015,(R u71 Z367 71)⟩,⟨(R (R Z887 u2 2) u17 17),Z2415,(R (R Z887 u2 2) u17 17),(R (R Z887 u2 2) u17 17)⟩,⟨(R u71 Z1172 71),Z2771,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1535,(R u57 Z3118 57),Z1535,Z1535⟩⟩,⟨⟨(R u76 Z577 76),(R Z2060 u103 103),(R u33 Z4079 33),(R u76 Z577 76)⟩,⟨Z948,(R u121 Z2516 121),Z948,Z948⟩,⟨Z1215,Z2799,Z1215,Z1215⟩,⟨Z1582,(R (R Z3205 u122 122) u128 128),Z1582,Z1582⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z2193 u41 41) u59 59) u171 171),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1004,Z2594,Z1004,Z1004⟩,⟨(R u121 Z1274 121),(R Z2858 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1633,Z3357,Z1633,Z1633⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R (R (R Z1839 u34 34) u35 35) u52 52) u164 164),Z3983,(R Z190 u67 67)⟩,⟨(R u65 Z840 65),(R u106 Z2356 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1124,Z2692,Z1124,Z1124⟩,⟨(R u76 Z1426 76),(R u121 Z2943 121),(R u76 Z1426 76),(R u76 Z1426 76)⟩⟩,⟨⟨(R u65 Z430 65),(R u101 Z1939 101),Z4044,(R u65 Z430 65)⟩,⟨Z902,(R Z2430 u103 103),Z902,Z902⟩,⟨Z1182,Z2783,Z1182,Z1182⟩,⟨(R (R Z1552 u78 78) u90 90),(R u121 Z3138 121),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u108 108),(R u121 (R u106 Z2100 106) 121),(R u33 Z4093 33),(R (R u76 (R Z596 u74 74) 76) u108 108)⟩,⟨Z958,(R u121 Z2529 121),Z958,Z958⟩,⟨Z1222,Z2813,Z1222,Z1222⟩,⟨Z1586,(R (R Z3210 u122 122) u128 128),Z1586,Z1586⟩⟩,⟨⟨(R u71 Z751 71),(R Z2219 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1017,(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),Z1017,Z1017⟩,⟨(R u121 Z1280 121),Z2891,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1654 u128 128),Z3386,(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u106 Z1749 106),Z3545,(R u65 Z64 65)⟩,⟨(R u14 Z772 14),(R u60 Z2231 60),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1050,Z2644,Z1050,Z1050⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2910 u128 128),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1869 u108 108),Z3993,(R u71 Z320 71)⟩,⟨(R u65 Z854 65),Z2369,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1146 7),(R u101 Z2740 101),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1463,(R u121 Z3038 121),Z1463,Z1463⟩⟩,⟨⟨(R u76 Z523 76),Z2053,Z4057,(R u76 Z523 76)⟩,⟨Z917,(R (R Z2461 u64 64) u176 176),Z917,Z917⟩,⟨Z1199,Z2791,Z1199,Z1199⟩,⟨Z1558,(R u121 Z3150 121),Z1558,Z1558⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R (R u106 Z2164 106) u108 108) u122 122),Z4112,(R (R Z650 u69 69) u78 78)⟩,⟨Z970,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z970,Z970⟩,⟨Z1227,Z2837,Z1227,Z1227⟩,⟨Z1592,Z3257,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),(R u106 Z1755 106),Z3823,(R (R (R Z162 u2 2) u3 3) u12 12)⟩,⟨(R u76 Z791 76),(R u101 Z2313 101),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1058,Z2676,Z1058,Z1058⟩,⟨Z1388,(R u121 Z2935 121),Z1388,Z1388⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1901 101),(R u33 Z4003 33),(R u7 Z341 7)⟩,⟨Z877,Z2409,Z877,Z877⟩,⟨(R u71 Z1167 71),Z2764,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1499,Z3105,Z1499,Z1499⟩⟩,⟨⟨Z535,Z2057,(R u33 Z4065 33),Z535⟩,⟨Z944,(R Z2485 u128 128),Z944,Z944⟩,⟨Z1210,Z2796,Z1210,Z1210⟩,⟨Z1579,(R (R (R Z3183 u30 30) u58 58) u190 190),Z1579,Z1579⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z4154,(R u7 Z713 7)⟩,⟨Z999,(R Z2589 u122 122),Z999,Z999⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2850,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z3261 u128 128),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3867,(R u76 Z184 76)⟩,⟨(R u76 Z803 76),Z2325,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1072 u69 69),Z2685,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1392,(R u121 Z2940 121),Z1392,Z1392⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1934 101),Z4034,(R u71 Z370 71)⟩,⟨Z891,Z2418,Z891,Z891⟩,⟨(R u71 Z1174 71),(R (R Z2776 u38 38) u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1541,(R (R Z3129 u45 45) u53 53),Z1541,Z1541⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R Z2061 u103 103),(R u33 Z4087 33),(R u76 (R Z593 u74 74) 76)⟩,⟨Z950,(R u121 Z2519 121),Z950,Z950⟩,⟨Z1217,Z2803,Z1217,Z1217⟩,⟨Z1583,(R (R Z3206 u122 122) u128 128),Z1583,Z1583⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z2194 u35 35) u41 41) u59 59) u171 171),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1008,(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),Z1008,Z1008⟩,⟨(R u121 Z1276 121),Z2859,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1634,Z3382,Z1634,Z1634⟩⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z1842 u34 34) u35 35) u52 52) u164 164),Z3984,Z247⟩,⟨(R u65 Z843 65),Z2358,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1125,(R Z2694 u124 124),Z1125,Z1125⟩,⟨(R u76 Z1428 76),(R u121 Z2944 121),(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨(R Z436 u74 74),Z2011,Z4046,(R Z436 u74 74)⟩,⟨Z903,(R Z2432 u103 103),Z903,Z903⟩,⟨Z1191,Z2784,Z1191,Z1191⟩,⟨Z1553,(R u121 Z3142 121),Z1553,Z1553⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R u121 Z2102 121),(R u33 Z4095 33),(R (R u76 Z597 76) u108 108)⟩,⟨Z961,(R u121 Z2532 121),Z961,Z961⟩,⟨Z1223,(R (R Z2830 u39 39) u53 53),Z1223,Z1223⟩,⟨Z1588,Z3211,Z1588,Z1588⟩⟩,⟨⟨Z754,(R Z2220 u108 108),Z754,Z754⟩,⟨Z1018,Z2636,Z1018,Z1018⟩,⟨(R Z1282 u90 90),(R Z2906 u128 128),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z1655 u128 128),Z3388,(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2469963 ok2469963)
