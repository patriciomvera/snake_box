import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2375672 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1062946280693858444) (lf 794719) (lf 116558433779736)) (node (lf 10403094675) (lf 12550750362) (lf 130307497500845) (lf 2031823)) (node (lf 120409073868947) (lf 1035941177349128326) (lf 3350935) (lf 120409073868947)) (node (lf 55528894341157) (lf 1540279456575832086) (lf 3318163) (lf 55528894341157))) (node (node (lf 13221666949) (lf 26941055115281) (lf 7181475939) (lf 116559507521576)) (node (lf 117108525670547) (lf 4362592311) (lf 1007715) (lf 117108525670547)) (node (lf 4228128799) (lf 100344827939109294114897932) (lf 3326247) (lf 4228128799)) (node (lf 125905692565637) (lf 123709622395033) (lf 3408241) (lf 125905692565637))) (node (node (lf 6198790635083801870468) (lf 3691405331) (lf 7047258185) (lf 102266795671606)) (node (lf 1237015) (lf 11806208975238779502624) (lf 1007723) (lf 1237015)) (node (lf 53328528777233) (lf 1958095) (lf 3359035) (lf 53328528777233)) (node (lf 792726454291169416) (lf 68725718605853) (lf 3506557) (lf 792726454291169416))) (node (node (lf 927837191354318982) (lf 3691421737) (lf 1941613) (lf 13423370312)) (node (lf 972865490711117960) (lf 55530236715013) (lf 7449862207) (lf 972865490711117960)) (node (lf 8264866511433774596240) (lf 679955) (lf 3342667) (lf 8264866511433774596240)) (node (lf 129205167022243) (lf 123709890928797) (lf 1695879) (lf 129205167022243)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 123160269275294) (lf 16644243480)) (node (lf 29139004465171) (lf 68723570860085) (lf 1957999) (lf 138552693194836)) (node (lf 51129505521691) (lf 128107132035209) (lf 3547567) (lf 51129505521691)) (node (lf 125905424130211) (lf 5973385241) (lf 3490145) (lf 125905424130211))) (node (node (lf 581639) (lf 3288702993) (lf 13134568226422340206660) (lf 138549740404776)) (node (lf 117108525703317) (lf 4228309039) (lf 811059) (lf 117108525703317)) (node (lf 10805829783) (lf 15906480325) (lf 3309867) (lf 10805829783)) (node (lf 8412526040113556504708) (lf 1794139) (lf 3359091) (lf 8412526040113556504708))) (node (node (lf 24740957921293) (lf 3557072917) (lf 128108608659657) (lf 123157516910646)) (node (lf 87421443301523) (lf 140750441922736) (lf 1711436586065690716) (lf 87421443301523)) (node (lf 106113677910173) (lf 53331750363153) (lf 3350935) (lf 106113677910173)) (node (lf 1044931881915957384) (lf 53332555702301) (lf 3408255) (lf 1044931881915957384))) (node (node (lf 9731940489) (lf 3691323417) (lf 7315693645) (lf 1884227)) (node (lf 50029725442067) (lf 117111747322053) (lf 210014103650366) (lf 50029725442067)) (node (lf 11208532131) (lf 12544182333624451366932) (lf 3391829) (lf 11208532131)) (node (lf 90673421184014633310388236) (lf 139103053717709) (lf 1884167) (lf 90673421184014633310388236)))) (node (node (node (lf 1597603) (lf 12819226795) (lf 12986944728738600517664) (lf 13087506460)) (node (lf 29139004465157) (lf 35738221977645) (lf 131407344877774) (lf 15436906596)) (node (lf 88521223397525) (lf 12175328519692063703106) (lf 3211535) (lf 88521223397525)) (node (lf 99517413531813) (lf 53332287332377) (lf 3342691) (lf 99517413531813))) (node (node (lf 1630343) (lf 106114751766697) (lf 129757943210180) (lf 16644407340)) (node (lf 99516339626117) (lf 106115691405471) (lf 1892535) (lf 99516339626117)) (node (lf 14966579355) (lf 15906480269) (lf 3375413) (lf 14966579355)) (node (lf 127004935774371) (lf 14832853147) (lf 3449251) (lf 127004935774371))) (node (node (lf 95118293049477) (lf 12148048020) (lf 136904835899561) (lf 15436562490)) (node (lf 1677910037) (lf 581699) (lf 1711436585126035516) (lf 1677910037)) (node (lf 106113677893785) (lf 123709085524113) (lf 3342661) (lf 106113677893785)) (node (lf 58827831877675) (lf 68725718556701) (lf 10201653272) (lf 58827831877675))) (node (node (lf 11879456905) (lf 4362412057) (lf 68726792429645) (lf 16913031292)) (node (lf 10404368998033204142098) (lf 125908377247941) (lf 141303956119745) (lf 10404368998033204142098)) (node (lf 1351717) (lf 119311307415701) (lf 3539285) (lf 1351717)) (node (lf 130304007577765) (lf 9298167940976811344076) (lf 16912539772) (lf 130304007577765)))) (node (node (node (lf 13221568645) (lf 8781505959783715651750) (lf 9445746397716005191840) (lf 138548935098396)) (node (lf 86321931657363) (lf 68723570810925) (lf 7047094321) (lf 16913465468)) (node (lf 720662262378037388) (lf 1925315) (lf 3244315) (lf 720662262378037388)) (node (lf 125906229469349) (lf 136903762026697) (lf 3457381) (lf 125906229469349))) (node (node (lf 110511187370117) (lf 797232803100295312) (lf 129757741613220) (lf 123157382692916)) (node (lf 6641530511650192507012) (lf 105015911309471) (lf 140754200363224) (lf 6641530511650192507012)) (node (lf 53328528793629) (lf 909391) (lf 3522869) (lf 53328528793629)) (node (lf 8486322024707362447494) (lf 53332555817045) (lf 3391869) (lf 8486322024707362447494))) (node (node (lf 9961593105864873607174) (lf 4228309015) (lf 7449960547) (lf 123158187999296)) (node (lf 720660063086346376) (lf 1613893) (lf 17181941980) (lf 720660063086346376)) (node (lf 106113677861009) (lf 696403) (lf 3490121) (lf 106113677861009)) (node (lf 102815948431523) (lf 139103053766869) (lf 12214919222) (lf 102815948431523))) (node (node (lf 7674638256168252833928) (lf 105015911211163) (lf 130307900350637) (lf 14228774996)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 3227907) (lf 120409073885339)) (node (lf 55528357437477) (lf 120960574849172) (lf 3490135) (lf 55528357437477)) (node (lf 1062946280693907620) (lf 9298167940976408625308) (lf 100065759117336) (lf 1062946280693907620))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 6510338079) (lf 123155503644696)) (node (lf 10403111059) (lf 35738222026805) (lf 139104127393965) (lf 123159530176596)) (node (lf 981871590655615122) (lf 1646665) (lf 3416479) (lf 981871590655615122)) (node (lf 55528894275589) (lf 1777753) (lf 3375457) (lf 55528894275589))) (node (node (lf 13221798021) (lf 3288703017) (lf 6778806307) (lf 123156577386536)) (node (lf 117110136283283) (lf 4228341815) (lf 1007699) (lf 117110136283283)) (node (lf 6375612447) (lf 14027432133) (lf 3162411) (lf 6375612447)) (node (lf 125906229436549) (lf 136904298930329) (lf 3441009) (lf 125906229436549))) (node (node (lf 7379382255801213173892) (lf 3959840803) (lf 7047258153) (lf 105565330604086)) (node (lf 3691192343) (lf 141300197744801) (lf 1007707) (lf 3691192343)) (node (lf 53330676293661) (lf 5436448841) (lf 3391803) (lf 53330676293661)) (node (lf 1044931881915957412) (lf 53332555767885) (lf 3539325) (lf 1044931881915957412))) (node (node (lf 5435957261) (lf 3691421721) (lf 7315742821) (lf 14228676692)) (node (lf 1269787) (lf 55531042086981) (lf 210014909087838) (lf 1269787)) (node (lf 1335331) (lf 1744981) (lf 3440973) (lf 1335331)) (node (lf 1053937981860438178) (lf 139103322218701) (lf 14228185172) (lf 1053937981860438178)))) (node (node (node (lf 1335431) (lf 12819243183) (lf 122610177917086) (lf 92369446043676)) (node (lf 46732801122323) (lf 33539064438813) (lf 909419) (lf 15436873824)) (node (lf 51129505521685) (lf 7969930299079227113608) (lf 3178765) (lf 51129505521685)) (node (lf 99517413499043) (lf 6510288969) (lf 3514795) (lf 99517413499043))) (node (node (lf 1122439) (lf 97318524526761) (lf 13134568226422340206628) (lf 13087637548)) (node (lf 99516071190661) (lf 4228309023) (lf 1666398938913718322) (lf 99516071190661)) (node (lf 12819112095) (lf 13758931085) (lf 3326251) (lf 12819112095)) (node (lf 1368103) (lf 6376087579) (lf 3391859) (lf 1368103))) (node (node (lf 24740957888517) (lf 11363464594523139899412) (lf 128108608659625) (lf 15436529718)) (node (lf 100615985504407) (lf 140750441922720) (lf 1711436586065690684) (lf 100615985504407)) (node (lf 106113677910169) (lf 5436416017) (lf 3408193) (lf 106113677910169)) (node (lf 1044931881915941000) (lf 68725987057693) (lf 3441023) (lf 1044931881915941000))) (node (node (lf 10805715085) (lf 4362510377) (lf 7315693613) (lf 1884355)) (node (lf 50031738724379) (lf 125907840344261) (lf 141304224751841) (lf 50031738724379)) (node (lf 11476967587) (lf 12544200348022960848916) (lf 3424597) (lf 11476967587)) (node (lf 90673421238057828838834188) (lf 121510330736797) (lf 1884295) (lf 90673421238057828838834188)))) (node (node (node (lf 873787397950718084) (lf 16040452267) (lf 12986944728738332016672) (lf 123155772080156)) (node (lf 46731190509573) (lf 35738221912093) (lf 131407344681134) (lf 16644866148)) (node (lf 86322065875085) (lf 1794253) (lf 3244303) (lf 86322065875085)) (node (lf 95119098552453) (lf 48933972287513) (lf 3375461) (lf 95119098552453))) (node (node (lf 1122313) (lf 97318390276241) (lf 129757943210148) (lf 100067638165556)) (node (lf 117108525670533) (lf 106115691372719) (lf 17249018089) (lf 117108525670533)) (node (lf 12819095703) (lf 663631) (lf 3424565) (lf 12819095703)) (node (lf 127005338443943) (lf 14967070875) (lf 3187075) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 12148048020) (lf 128108474212521) (lf 16644522042)) (node (lf 2214797335) (lf 811075) (lf 141304224653533) (lf 2214797335)) (node (lf 123705863938201) (lf 1008921229322191048) (lf 3211591) (lf 123705863938201)) (node (lf 10994736874783114616866) (lf 68725718491165) (lf 10470088732) (lf 10994736874783114616866))) (node (node (lf 14026940553) (lf 1531963) (lf 68726792429613) (lf 116561655005256)) (node (lf 102815008792731) (lf 125908377182341) (lf 141304157634784) (lf 102815008792731)) (node (lf 55528088969251) (lf 120960776315076) (lf 3359063) (lf 55528088969251)) (node (lf 130304007577741) (lf 8265136760400524181660) (lf 85772107743256) (lf 130304007577741)))) (node (node (node (lf 11074117765) (lf 1450033) (lf 9445746397716005126304) (lf 98967321215016)) (node (lf 99516071190675) (lf 68723570810909) (lf 1657385143260479536) (lf 99516071190675)) (node (lf 990879889489084564) (lf 1925339) (lf 3522845) (lf 990879889489084564)) (node (lf 125905424130181) (lf 119311307448473) (lf 3506533) (lf 125905424130181))) (node (node (lf 92919001391241) (lf 3691421747) (lf 1062977070777794724) (lf 15436513332)) (node (lf 7822122132367603810436) (lf 864796144030826654) (lf 1024123) (lf 7822122132367603810436)) (node (lf 18143888220177) (lf 1712335) (lf 3359031) (lf 18143888220177)) (node (lf 8486322024707295297670) (lf 68725987057755) (lf 3416479) (lf 8486322024707295297670))) (node (node (lf 1302673) (lf 11437260579116744491030) (lf 16040960235) (lf 15436611648)) (node (lf 972865490711134356) (lf 46734412161093) (lf 16980476124) (lf 972865490711134356)) (node (lf 123705863905425) (lf 6107603027) (lf 3195211) (lf 123705863905425)) (node (lf 129205167038635) (lf 139103053766813) (lf 12886007872) (lf 129205167038635))) (node (node (lf 1812111379) (lf 12752216234) (lf 139104127639725) (lf 1884239)) (node (lf 102815008776339) (lf 1630279) (lf 3252619) (lf 102815008776339)) (node (lf 55528894308389) (lf 990910679573102740) (lf 3539287) (lf 55528894308389)) (node (lf 8707655931444491223180) (lf 1826911) (lf 105563317338136) (lf 8707655931444491223180))))) (node (node (node (node (lf 1335429) (lf 3154468903) (lf 778331) (lf 125354526933016)) (node (lf 84672462880915) (lf 33539064504365) (lf 1067481769849749676) (lf 15436775508)) (node (lf 981886983952621714) (lf 44535120453701) (lf 3449251) (lf 981886983952621714)) (node (lf 95119098552483) (lf 6510288981) (lf 3408225) (lf 95119098552483))) (node (node (lf 188423) (lf 35737416605713) (lf 13060772240729089523746) (lf 15436415016)) (node (lf 86321931657349) (lf 4228341807) (lf 1007667) (lf 86321931657349)) (node (lf 6375596059) (lf 14832771277) (lf 3195179) (lf 6375596059)) (node (lf 6641602578041397330052) (lf 136903761928345) (lf 3457393) (lf 6641602578041397330052))) (node (node (lf 7379454313395251101828) (lf 1482805) (lf 57731139051561) (lf 13087719478)) (node (lf 3691175955) (lf 141300197630113) (lf 1007675) (lf 3691175955)) (node (lf 53328528744465) (lf 6510223437) (lf 3440955) (lf 53328528744465)) (node (lf 8560081976655523119240) (lf 68725987057749) (lf 3359103) (lf 8560081976655523119240))) (node (node (lf 5436088337) (lf 4362526761) (lf 59930565189677) (lf 15033983072)) (node (lf 32437673631771) (lf 55531042021381) (lf 210014909087806) (lf 32437673631771)) (node (lf 2886000675) (lf 12544200349672429731908) (lf 3293521) (lf 2886000675)) (node (lf 1417261) (lf 123709890863261) (lf 15033491552) (lf 1417261)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 1843297) (lf 100066027552796)) (node (lf 46731190542357) (lf 68723570860077) (lf 909359) (lf 16644833376)) (node (lf 85837127663781805736280084) (lf 8560262138234951729288) (lf 3195149) (lf 85837127663781805736280084)) (node (lf 125905692565667) (lf 6510288921) (lf 3228003) (lf 125905692565667))) (node (node (lf 1237127) (lf 106114751783085) (lf 13134568226422339960868) (lf 123156845821996)) (node (lf 117108257235077) (lf 106115691405495) (lf 2040039) (lf 117108257235077)) (node (lf 10671579287) (lf 15906611405) (lf 3457325) (lf 10671579287)) (node (lf 10846892702916925472774) (lf 104576584825608357357961242) (lf 3424627) (lf 10846892702916925472774))) (node (node (lf 9887797112474236461060) (lf 1482916) (lf 128108608430249) (lf 16644489270)) (node (lf 819742003734659206) (lf 140750441808032) (lf 1711436586065559612) (lf 819742003734659206)) (node (lf 123708011454623) (lf 6510223377) (lf 3522881) (lf 123708011454623)) (node (lf 32438747504683) (lf 68725718556749) (lf 3506559) (lf 32438747504683))) (node (node (lf 11879456909) (lf 4362510361) (lf 8389501005) (lf 2031683)) (node (lf 50029859659795) (lf 125908377215173) (lf 141304224751809) (lf 50029859659795)) (node (lf 11476983971) (lf 12544200349672429617172) (lf 3473749) (lf 11476983971)) (node (lf 90673421238059478307602444) (lf 139103053717661) (lf 2031623) (lf 90673421238059478307602444)))) (node (node (node (lf 4630618117) (lf 12819226791) (lf 12986944727638820388896) (lf 15436316700)) (node (lf 46732801187861) (lf 68723839311917) (lf 131407076245678) (lf 2031846)) (node (lf 121506572230805) (lf 1925325) (lf 3293455) (lf 121506572230805)) (node (lf 125905692598437) (lf 53332287234073) (lf 3391845) (lf 125905692598437))) (node (node (lf 40133852274697) (lf 106114751766673) (lf 1062977070777794724) (lf 105565196386356)) (node (lf 117110136348821) (lf 106115691372703) (lf 17249018073) (lf 117110136348821)) (node (lf 14966841503) (lf 647239) (lf 3473717) (lf 14966841503)) (node (lf 127005875298467) (lf 122060556427418) (lf 3219847) (lf 127005875298467))) (node (node (lf 918820095555379332) (lf 12148048020) (lf 136904835670185) (lf 13087801408)) (node (lf 2214797333) (lf 1614019) (lf 140754468831452) (lf 2214797333)) (node (lf 106113677893777) (lf 941365585509941392) (lf 3227975) (lf 106113677893777)) (node (lf 10994736881380318601250) (lf 123709890978005) (lf 11274616839) (lf 10994736881380318601250))) (node (node (lf 11879587985) (lf 94905178124558541550665770) (lf 59930162339885) (lf 15436677192)) (node (lf 120407194837147) (lf 7822338331541218279556) (lf 141303889002688) (lf 120407194837147)) (node (lf 29140078338083) (lf 120960776315028) (lf 3408215) (lf 29140078338083)) (node (lf 130303739076749) (lf 9298167940976811344028) (lf 92369177608216) (lf 130303739076749)))) (node (node (node (lf 13221601413) (lf 26941189365801) (lf 9445746397715736690848) (lf 100066832859176)) (node (lf 117108257235091) (lf 68723570745373) (lf 1657385142991847472) (lf 117108257235091)) (node (lf 990879889489084556) (lf 1053962173398220994) (lf 3178785) (lf 990879889489084556)) (node (lf 99517413499013) (lf 136903762026649) (lf 3539301) (lf 99517413499013))) (node (node (lf 110512261177481) (lf 3959857203) (lf 1071984270166769830) (lf 16644472884)) (node (lf 7822230218758660702340) (lf 860289795624386718) (lf 8389615707) (lf 7822230218758660702340)) (node (lf 53328528777241) (lf 1695943) (lf 3424567) (lf 53328528777241)) (node (lf 1384489) (lf 53332555816989) (lf 3441021) (lf 1384489))) (node (node (lf 1433745) (lf 104465886920854) (lf 15906726059) (lf 16644571200)) (node (lf 972861642219094152) (lf 55530505183301) (lf 140754468831452) (lf 972861642219094152)) (node (lf 123708011454617) (lf 5704933395) (lf 3244363) (lf 123708011454617)) (node (lf 102816082649251) (lf 123709890928845) (lf 1597575) (lf 102816082649251))) (node (node (lf 1812127763) (lf 12752216218) (lf 139104127590605) (lf 1884367)) (node (lf 120407194820755) (lf 12027628456416746422278) (lf 3293443) (lf 120407194820755)) (node (lf 55528088969221) (lf 1540282755513466950) (lf 3359067) (lf 55528088969221)) (node (lf 1062946280693907596) (lf 6510338139) (lf 13087473688) (lf 1062946280693907596))))) (node (node (node (node (lf 1597573) (lf 7449600047) (lf 778271) (lf 15436283928)) (node (lf 1220629) (lf 33539064504349) (lf 1135037413930401964) (lf 16644735060)) (node (lf 1286173) (lf 99135754527527676485861384) (lf 3514795) (lf 1286173)) (node (lf 99517145063587) (lf 5973385289) (lf 3440993) (lf 99517145063587))) (node (node (lf 319495) (lf 4362477613) (lf 1876069) (lf 16644374568)) (node (lf 99516339658901) (lf 4228341791) (lf 811091) (lf 99516339658901)) (node (lf 4228112407) (lf 14832738501) (lf 3244331) (lf 4228112407)) (node (lf 8412490009117514285188) (lf 1117015867454554312) (lf 3482023) (lf 8412490009117514285188))) (node (node (lf 1155085) (lf 4094074901) (lf 7047028777) (lf 116560447045686)) (node (lf 3691241495) (lf 106115624206496) (lf 2072701) (lf 3691241495)) (node (lf 87045020344130017658339344) (lf 6510223433) (lf 3522875) (lf 87045020344130017658339344)) (node (lf 1044928033423917192) (lf 53332555767837) (lf 3383707) (lf 1044928033423917192))) (node (node (lf 82209907429036952849055752) (lf 4362526745) (lf 8389501029) (lf 15302418532)) (node (lf 32437539397651) (lf 97926090784102505085681668) (lf 210014908956734) (lf 32437539397651)) (node (lf 6644129827) (lf 12544200349672429731860) (lf 3375445) (lf 6644129827)) (node (lf 90673421238059478307651620) (lf 139103322218653) (lf 15301927012) (lf 90673421238059478307651620)))) (node (node (node (lf 1597587) (lf 11745452199) (lf 12986944728738600517712) (lf 105563585773596)) (node (lf 46732801155093) (lf 68723570860061) (lf 131407411994799) (lf 138553498501216)) (node (lf 85837127663781805736230924) (lf 8560262142083443769480) (lf 3162383) (lf 85837127663781805736230924)) (node (lf 125906229436579) (lf 53332287332425) (lf 3309923) (lf 125906229436579))) (node (node (lf 1368199) (lf 106114751783081) (lf 130307766132933) (lf 15436447788)) (node (lf 117110136316053) (lf 106115691405487) (lf 2039991) (lf 117110136316053)) (node (lf 12819095707) (lf 14832738445) (lf 3522861) (lf 12819095707)) (node (lf 96218610196643) (lf 14967087323) (lf 3252619) (lf 96218610196643))) (node (node (lf 95118293082253) (lf 1482900) (lf 136904835899593) (lf 138550679928886)) (node (lf 1253401) (lf 565315) (lf 14020088513050138345532) (lf 1253401)) (node (lf 88521223381137) (lf 101553310987325458780586000) (lf 3547567) (lf 88521223381137)) (node (lf 32438613270563) (lf 51132995575837) (lf 3539327) (lf 32438613270563))) (node (node (lf 10805715081) (lf 3557105689) (lf 8389500973) (lf 2031811)) (node (lf 50031738707987) (lf 125907571875973) (lf 141304224555201) (lf 50031738707987)) (node (lf 93469629776035) (lf 121510599237829) (lf 3490133) (lf 93469629776035)) (node (lf 130303739125901) (lf 139103053652125) (lf 2031751) (lf 130303739125901)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 141302345474209) (lf 16644276252)) (node (lf 46732801122309) (lf 33538661785629) (lf 7449976913) (lf 16913318012)) (node (lf 121506572230797) (lf 1794243) (lf 3440913) (lf 121506572230797)) (node (lf 99517145063557) (lf 123709622493337) (lf 3424613) (lf 99517145063557))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 127558718357668) (lf 116560312827956)) (node (lf 117110136283269) (lf 105015911309487) (lf 16712016089) (lf 117110136283269)) (node (lf 1318945) (lf 778319) (lf 3506485) (lf 1318945)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3375485) (lf 8486285992611741450374))) (node (node (lf 918828891648401540) (lf 1499191) (lf 1925227) (lf 116561118134336)) (node (lf 88520954912905) (lf 1630403) (lf 17181941996) (lf 88520954912905)) (node (lf 123708011454621) (lf 1008921229322190992) (lf 3293511) (lf 123708011454621)) (node (lf 102816082665643) (lf 139103322218715) (lf 11543830572) (lf 102816082665643))) (node (node (lf 14027202705) (lf 94905178124558541550665754) (lf 139104127639781) (lf 16644636744)) (node (lf 102814874558611) (lf 8412634141899923931268) (lf 3195139) (lf 102814874558611)) (node (lf 55528894275619) (lf 118761551593620) (lf 3424599) (lf 55528894275619)) (node (lf 792728653582860428) (lf 9298167940976811278492) (lf 98966247473176) (lf 792728653582860428)))) (node (node (node (lf 11074183301) (lf 3288719405) (lf 9445746396616225063072) (lf 105564391079976)) (node (lf 99516339626131) (lf 1564735) (lf 1657384043480219696) (lf 99516339626131)) (node (lf 990879889489035404) (lf 5167947789) (lf 3309863) (lf 990879889489035404)) (node (lf 125906229502117) (lf 136904298930377) (lf 3375473) (lf 125906229502117))) (node (node (lf 110512261243017) (lf 3959873587) (lf 1908841) (lf 138550545711156)) (node (lf 7822230220957683957892) (lf 1581121) (lf 8389615675) (lf 7822230220957683957892)) (node (lf 35736342732817) (lf 1827023) (lf 3506487) (lf 35736342732817)) (node (lf 128104984289417) (lf 68725718605909) (lf 3473789) (lf 128104984289417))) (node (node (lf 1433759) (lf 4362526773) (lf 130857723322538) (lf 138551351017536)) (node (lf 972865490711134344) (lf 55531042054213) (lf 8255299647) (lf 972865490711134344)) (node (lf 123708011454609) (lf 745555) (lf 3293515) (lf 123708011454609)) (node (lf 129205167055019) (lf 139103322218709) (lf 13422878792) (lf 129205167055019))) (node (node (lf 10134659219) (lf 104466155389082) (lf 139104127590573) (lf 2031695)) (node (lf 120409073901723) (lf 927851487757353094) (lf 3326211) (lf 120409073901723)) (node (lf 29140078338053) (lf 1540282755513466902) (lf 3490139) (lf 29140078338053)) (node (lf 1062944631225090188) (lf 6510338139) (lf 109961363914776) (lf 1062944631225090188))))))
set_option maxRecDepth 524288 in
private def p2375672 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16022bec5ef0afd15e62ec857c8acb176c2bc45638bc6198a2afc5eb0ac9156e2e985628a93179c2af431d8bae156a180c5df0a910b5e2f0831c82db00c416b402f805e05b217fc33d06010bf619e82fe85a30cd416882fc863b177418e401180220c72003c0070639003e007831c80271994009458b8ce2004a2c0c5fd002515fe33780128afb191400945798caa004a2b2c66b0025158e30880128abf199c009455b8c56004a2a4c66100250c5e18b801285af0b5c00942d585aa004a295c5490a5514862a485208623160418840598b020162000c581000115662c085648aaf16042ab44fd8b5e13f22aac5af0aa9153e2da855a89ef16d427b450d8b6a143221ac5b30869148e2d985228a5f153c29744ab8b6212aa287c5bb0a1d12462c584908a2f162c2bc45158b161562289c5a70b490eb62e383ac895716b4255450f8b5612aa173c58f05cd13f62c682e6892b164417343ad8afa0eb2248c57f07590c862b183208623157c18840678a2e019a02cc51500b110d62878058884b144c02c400189fa0002086c28b02190c161c5830486af08d43b642f98dfe0be21aac3890efd0d3e16b8710835b112c21a4027804e06b2173c2d308490b3e16782e685fb00a417e433b86660d3a17ac33b0edd011616a82f4805700ac02240438056010a1a9c33b06a9083e19d8356819b0cec1a9402d805a03320b6c20f02d906e601781b8836f00bc0db41bb805e06ea17bc2d505ed0d061a0849089270d04249440b8682125219fc33f0815102619f840886030b5c18042ff85ae0bfa020c02b00811cfe08a873e8eff0d64061837e89ef13dc00045438a8616ec2e4454780761c922a0c54f0a8d04ae2e3854080eb01d4095477d895210aa2d4c5c70b5113fe000842509fe15242c8477b83b209ea28cc0c9010913e604b80f181e2000427c851884f309e40fb4501862214042954779865a0cbc0fe47598eb213323bbc03f01c11dd60ed827a8ee7040c13e451d880e101436a4305881e0c141be414780b2051c28785b30a390af602e805b05791dc625d84cc8edf0c941ab476d82be0b3221ac19508690fd60a8815d07e91be615a82b300c10fe611b86f880f300ec03c43f587f20c4c1fa476b830a07640fb43fd83b205ba1afc35f07fa0df23b4c4bb09cd053e027814f023d15de01f81c88a0b030c09e837f00df10442828576808301bc00b80d700811d9e25f83cb09990ed61ec83b48e5b1d8439684cc8ecb16642154763874a115401f830c8ec30f141b3475f873e12e23aec4a306cd1d6e26787598e5a0d9a3abc4cb0d92127a3aac451086d1c2e11a822d00c1166638585988ea7119c26545118a220162098c0b5049d041609881048abb157418846cb8d961d2a3a8c2df088210b23a7c0950e9b0f1c3a5c38f0e951bc616f86f08e970b7c1b64749889610ca3a3c2ef086d1cde22587368e3f12fc151871f09951d1621584a109951d0e1ec83788ae7171c2b94741855a09f239fc0810762040a39ec2f106e51cee1768449086d1ce60cd82f3086d1af635e85408e6f062421947358976132a399c23d0512092c2b784ca8e630d641bf472f898a09d2396c5bd0ad716c42b5472584621c9215bc2b700c203cc15c827c856f075c15b472b845e0b1c10a81c88e530bb4218455b8ab60c4215bc2b704f51c9e25785f88e4b06140e0456183b20a02280c5010ac11bf615786fc8e471004273472184560182373c4550dcd1c1638286588e3f139c2e285b68e3b07240b481ca8e370f1420a46bb8d76092a388c0310e211c6623f84328e2f0ca419384d48e2b066412646e587461b92389c4bb08e6132a388c4ad06011c3e25686968e1b12b4303452d83da14b4265470b8b4e16fa384c2ed086d1c1e0d781c08e0b1b9432f470382ba0e8c06f470180261bfe16a82d706190cc60fb81f90662015237ec2b100c11bee2cc85a70ad904ae105812b00c1146e1d286e28a13142428d452d8b7e169c29646f9845e01822d0c49f085a16842cac5bb0b2906a60e581c902d206a237bc18704991bd60c5824c85f30c3c186832305f1141628285868de712b431246f186b20da2377c29b07a2133a376c44d08aa1a52365c4150ad31b2c2b446eb8136093a374c47f09ad14962da85248a07165428185a1093d1b9e1d284b88cc7198c00943a1874a0e8434646e589d612e2371c4ed09711b861d2839b0d0d165e2d885968dbf066412a46dd88a212e236dc5c50b051b66057824e8daf0a8c27346d580b20c4428885b50ab51b4e1f083748da30fb426c46cf87be0dd22c4c58b0b111b3620885b98b721b2e2dd85848d9314ec2d0459f8b8a167a363c0a3049d1b1622884328b8b171c2e246c3816e0952360c401082114f62d8853c8d7f16c42bb45398a1214e235ec5c70b6d1aee28385368d7302741ba45a98b5212aa35bc0b504a51ad6027806082db05b40dd46b3829a057c03046b1810e093a2b7c5330b79141e283856e8d5f0d641b3454b8a9614ee2dd85b8834f171c29d410f800600340d3410d821e043402580e701ca1ab6000805909ee16d428844fb800213e627d84f88d57169c2cc454d8a121532354c5bb0ad11a9e000831109f216bc2ae45338a0a14ca352c4bf09951a8e0c8824c8d4305ac0f183198632004a34fc3bd07fa104234ec25f0c791a6e12f82670bed) (ReplayFast.packedGroup 6 0x92622082df0ad6165c3c482490ea115961bb8375064e0bda0e5c1930395034638684af01a2098c3b040d181a2183a069c39101a5126e23383c509361b2426445058336072a24bc143078e1eb2068c0d10e190e7e1c283c5080212ec2de85870b96132420784970ca9034625780d1073e093225ac4550a090e7e0cb8187095a093c2af80a30d090346068878b08aa0d8c2d384b501a612b432c839f0ac912d622a878b06c6169c28284bb01a60d6425a86130b7602c437b8012896b1f6414e86a30c5902c6058860c81a31e2c22a80d10e1e15e4371839f096915e6256865a896b115427684d90dc6093c38a824d09ae0e640c38191065a19e41f9c3f3090903463c5845501a2197c25a868f0a0b0e7c3de44b586c610342c0824c81ab0a8c2d940d188aa1e2c1b185a701a2035425c850504990356256839f096a1a2c30c80d487e70c6c1f940d581860d64200837f0aea1aa406a40d188aa190c32784ed0dc615e41cc839f0c8e192409e80d08fb302341e887588f17099c2ee4761895a192a306c19704a915e630685bb049a093c0c3857881a310041c480d10c330edc26c40d58d621c6a069c40106b21e2c06a80d30c321d823c5c38d078a034620885830b0a15cc354873101a21c6a382c65b044e18ba30cc78b0e61183e256863a8bbf0b1c10c81488b5f195c27686888acb1ef432d450586c6169c282840d0f7a1c12282c3630b5e16041ac84ed0c8610042b285050c1d16be2d7868e842308440f145658faa061c0cb8565049d1606344868f0c9e0d64200826306aa18fc2ba8187032e1aa42c085df0b761862288c2ab0a22100c27347ad8f5a10420ddc71d03751f5e20085730b8a1cc412c87228d371a6c2fc47d58faa1f5c32147d584da1f52341c64b04c618ea282c3c70a09180611f82a304b5169e1c185a70f7a195c1c485fa8b4f169c1c4838d0d05169e2d386008faf18d413185fa8fab1a6c31947d3807e072a01ec03d0395005e06d801701bd1df63be824a8fa31f3c30f825f0c391f3e13582610c851f3631083850c451f2e1e8871a8f93070c03881c68d9b12ec1e586cc8f8f1a0423b847d0b610856108821502dd1f160c7824c8f870a2c13b475d8eba13223c4c369094e10a23b2c347081d19be210866e8e271d943894155877a0ffc207412981c204a406e414982aa0522329c7890ca505260a480608f83119c39a47bf89e2055c16647bd89e212e23ddc4e70db610422cfc59f09c91ee635483648f6f0a7c09b82c68f6b122432a47b3891a122c36a472d86b20f14396408f86b2023c3b046cd8d9a13323d8c017003e071a3d7c515060d1eb636585848eaf119c22087568f57162418283648f5313242dc840e8f4f0f2c3b84799886e10cc23e80448a7f0d1c209453d8a7e14f428b85cb0f3115a62b484108f2f1e5c2184435886a142c02642db87860b6c333856906c91e7e260879e8f4b123427447a386b20df23d0c4c30ca91e7e26186d48f3b130c391479b814e093a2dac34d0b691e661bf84a30e451e5e0118044882b0d1c20a479588d6126a20ac38f08291b2e3548366872b0e541a3808d027a0f1c365479382aa1e4611b82cc8f1f0f1c3c6c35906ce0df43c5c6a90ae91e2625686508e970e6c1bb44ab895616f22a5c22708de0b042a584ca888b0b7c222874b0df610b23c3c0f704f91e161e3813d07221b041e3808d0b0a1aa438d478387c202a41ba478180420bda356c4650d5907860f0816e80df0e4403783548eff1cd4364849a8edf1dbc23987758d5616fc265476f88e617823b6c429094e0d923afc44f0ebd1cce23782230ead027e30a80b1013d15e630680b10af11c461c883c50e22132238dc3890d5d05161c8834d028a1c6a393c56b0b2e10b42148171094e095404383688e2316f42b5836c813f185404f855e8dff0d741b446ad8842178233cc0b1013e158a338c421085119be2ae842309f5198e15184e488db122c27243cd879a11b42644173884605ca234c4630cc611a42a7458d8cf21632155c2ab055214420b9c173085515fe04f80b10afd19ae1dc84108ccf0d141e1840e8ccb11fc26d412386b60ee41ff83ac8243048409184e6854b1314152848d09c9198e231842d05c6153a330c19d04a9195620084e28c8b09bc31e446388c61084215462b8916118c24d46118be21932175c2eb089210c22cfc59f093517f623b84da8be312c434a458d800e16322f3c2cd05960ad438545e584de1c9a2f1c68b06b2177a2f0c1790855159604f85648bbf0e4404683c706cd177625684af0c95067e0cf824c8b43088c23583470b411096212855505a116c600385b08bb709a430445d987fe100c36a4221844201240f645d786ba0d9a2e9c4ed09b11746058809f0af9171e23587508b77027c12745b5868a1b52000c0010a52074a2d9c4c50e451636008858c8b630044007857c8b5f13b427586588b5b073435645ab8446127a2d3c3850c05073e21b8433036f0ca4022412d839e1cba041c12d010600b2065c2ad04ba0b1c116870b019606da12ec231058d06de12e84b104f607640db45a58eea003a2c7c58f04f90ae607982b904fd164611682350b21021606480fb0109164637e806101e609fa2c7c101062d163600785628b1710043b4434f897e1cca19ec33d069d004e2f280128b0317c42c5457f8ba2)) (q (ReplayFast.packedGroup 6 0x93c2c7c09b015615f22b0c401092f0d6435884968a7b1664216453586b217242e686a90a2e1eaa299c187032e15f2281c251032e159221cc6f7049e093400f857c83430bcc0d08438890305640a5806088bf066c0c4857c8817065438c43f9890211e417f43f1813215f219fc385071619ca196c47b05fd069600381a4862b0bcc17882d7001e004416a40cb801e0044003855e80a7032c029400581960012172c0cb07f10aee06586828293032c0a442b98196179a003c0cb000d003e065800e856f032c2d242ad81961c2a008c0cb002108ce06586f88427032c359420981961bf2030c0cb00c107fe1b983750e2e1e020e4c07300ee07220fbc213092507c6200853c837313b426b41b582a20972065c0cb0d0105f623784ca82d3163c13e411586b2100424b411381560952065c4ad0cf902f620087230f6e1042037c40100dd01d622083470a05014e3c986fd0d05002e0c486c4800b002c256800480171bd400280bd0c79001602981d900160ae41198005062a0d0403a86f50c4a05f432d4075855a032a005c00b03b2014c03a85910ed607dc0c5811481970764029800b0b2207dc0b485de80eb001400581d900a6032c08981b500ea06e40c2823303fe03cc15d41b9819618920dac76b0c49044e06581d900a609fc07982330c49032e0de81d900a608540c581f702de08240dc40058ac2076402980110ef600140fe845f0416102c00281d9050203cc25882b6800b014c0ec828101e608cc06581130c3e0014312411380a607640058113031607dc2c881d90226062c0b7877b00a60a0407980cb0f9206d432d41138196044c31a80bd0cb5044e3bd8005055a044a065c05303b20a0407982330ef6032c31284b1017a186c0c587c88197032c0f8824d02f905ee348817b0c7507c6065818b02fb09ac31d4111888605f417287b28197076402980bd0962032c0fb818b095a18f2065c1f104ca093431940bd8962001418287d0808714d429986ab0b7a1d12002c005055a1dea002c1d900160c142c8800500860764029800b0b2207dc0c583f103b2002c2c887bf0009010e3df8626800b0cb40058043000a00340ec80530b2207dc0c585610222131c19f811f017a032c18284ad09eb189c1f8c4b70c790cfe3bc83f0865b002c0a482af0ef50ade0ec805303fa002c3de877a842b1f3c31a82650c6504462b081d900a608540888699056e1dac0fb8629031618fc25782610c9d0ade005856103b2014c10a81110b2207c415b8629046603cc14042bb865a047215bc65f04d6093431f4215842a1a5c10a84ad0d3108361068492842b136c0ec800b00a607f42c8827b04160a0409783e709ae0aec25784f480870cfc10a83050ef60adc021863d04d6197415684b784c219321f5c64d04ca1972029c0530ef50c160d88304856f010c313423380161dac1198720842f1a4c2338698842b010c34a411582261892029c1d900161584029804f00221bf4140812f056e0aec10a821703ea117a088c48308f60042021c33f03b2002c257811104f60a041ce8399096e04bc3de8043095a04543124043800a1c743b5806900850cfe0c586b6822b12b425781138c96098431d411183b2002c2b086b50f3200443bd8281053e04bc257833f07d61ef408987c903fa05c40c5847b0ed6044c08a82d9095a12bc3eb864507c21b4c088841909e218b23ebc7d503fa1184312869709761a4408bc42d0b26171408b82610e4618e208bc7230c91044e08b811306e91ef610587bc8fab189422186908f930764005821503ee1ef62c882ba822b0dcc08a837687d70bb41f546b583b2002c2b0877b0f7a063410a83eb05e2004423c828103fe04bc35a43eb831a0dcc21c83eb08f200423dec77b03b200142b287bd06e6045414047bd83b2002c00282f706520c9c19581fd00ea082c2c8811d025e12bc15d47b388ce10b23ccc2e907d60dca3aec4d7065a13622b0c0f90ac11d6632584ad0c99084616f82108b4f11cc0bc852c840f139c10384e283bf0abc0ef827a89730e8c25c45a188e60b7c2d3454b8d5214ec3ae44cd85320092223c1d703ed0ff622e827a86730f441ac83870eb10c160c283fc852b00ec06c421182f2111a093c2950a9500260048210804b0f1425d84cd0b6e171432a83850ae60d64200837d0b7a15ac1b285c10b120c1439182070e62049c19c80250822103c0328424888f111c2d045b5870a1f5a28ec3390f650cce19985b485b70e3c16d4337866e14722ecc3370bb11cb61c2872c8f0700143cc4767851e1d9a047c391011d048e26181228c8b0e5c3c145b18c8a189a2bfc0a70afd0bfe34085b0810b0274042403180620bfa3d6c41d075f0ebc19f478b85f21836055860c8f1311ec26b470f80b600ec1a9c02d01bd0c8e19183528b1f0abc140816b03c50846080800d00060c6c2c7821105010dc638785f106e100f611b803c8eb7114c218470f895e0dc236ec2ad05950bf601882fc8d931f2402181c686e30dc434dc63d04c61932341c2c9059608bc0a44371895a1a0a0dbc4510dba066436f8021086e10cc1b881b68043008421b468f811a1d32309c4ad0c2519e637d87508c87099c3b043498692104a316c7d50d3617ea309c65b04ce192a307c35907a202343ad45b38c92099c32c45a7899e16f42b585970ed9160614c81810495) (q (ReplayFast.packedGroup 6 0x7540f440b181621bdc2af44eb831e1f14271410d8a061a5c08684ea8a1309a4312450389da1a52275c68b09e21a52273c68b0bc604f41e380dd8ad60372086c179021913962d2862e804313c4010865a89c70954055855e833b06740c5855e813f16ec37a809f0cc2157a26ec2770d7a132a268c1130cb512462768490897b02a408f419189761dc40c885b6889b119c31143b3807e11340e342ef88a60bba082c3b3020912e61e584b8861b0b34164815904110b5e26282770e5e039407385ac80331a2c34b863b041e1852001c56506ee000c00c420f8b160a6c29d85c8814f12b41ce84af014d05b61078453061a1ce40c4816c859f0b3c0ea852b0aa1001e16b8011000e003c16a8372863f11d40f6831f08590bce262866281bb161c17940198032037225cc46f053a1342258c2a704ee049427343fd84120ff2248c4eb0025087632d84ad0cb9043609e83cb051611cc25f84cf0b8614242978221021a073410e81e689071bec0e2420389c613a4101879e88f311e4219432d89060cb221dc08d0f950fe60c08750847b08ec11e864086b70fe43184243897a0efc1ad412d848604b200ec32b0039105e3cb843287d700142af42f3871a1b0215fc255016e157a09fc45d0501028e05b80a30af9044e15f813f02250a860c082a084f309e408c42bf895e190c08942a188e61c4a0fdc1c905ee0ca40fd4265813a18fa107c4530e11049e17982648227049c089820f024e17c2132c0ad06f5008e01182d48323171410341278cd6044e01082bf06da044c34380af00260e5c09386cf0d31049e1b6802102261a1c319864d054202bc13286270dbe0afc0098397015e189c21480e1026e189c25d81270c620644128426582260afc1f5411386da044c13282bf002602bc20b84ad0dbe189220bc6f3073a02bc1ba842901c2105c37382f8885300fc01b856484cb18cc340411380420db4319826502261882132c2650c8d109631286f7013d0d6e1ad84908817189c30d860887c7112c2054337870a166219ac38508490ba61c58534852b0a6c366429385a619ba138c3850c3d00a6014833484cf056414a422589e212e20e4c32b0cf9070601d81c0838b0e1c378416587c6120c26e411582ca009a010c115004204fe1338610822b0afc0e280208217110411240218c6600840858115041e182c21d4115895a0082085c4ad0c11008631984b10c0e072430384b10c6609c401082e90c75008608a83a306c6008438a867508aa00fc19e878a80430d8c15f830306b20e1c01085e90cd21a4422082df0f361a8c30a862f0e0a11ac149810b085210b433884a102e2167c128848d010e1bc42b385710ada17142a6851309ce04fc24f8343066d00860cc845109ca008412844e5833211440e744b18c66192c1328624887300ec07043f187e2185a124c38704910da60ce818b0af90b062578694821716742cd854d0a0e0b041b4810b06c9105635585c6844b0b7c23387750f6504fe149813f04490e4612686eb0c9d089611282c086db1c34304435d86361dca138c633054219341508760842b14cc3134045849a18c40c58590803b007402241438ba2185a08ac2bf028604542d984b10d1504560a18115038b12bc309411582860e440e281150c2d07160e2814304e216ec21c8626838b0dc40a14115811a04520a1c1c5002617dc3018609049e021c10a85f506ba03442f985ff02860f1c1c784150b0a1aa41b6874d05b218140cc8754842b004c13282150bf10d7612786f70afd071600981c50bf609141b8431d86ba16a2187c4ad0d1509b627284030a3908562588606838b004c0e28245095e18b20e2c01304da182203ac18503620712009c075042a0c3c31c86f70c1a1bac009430f8c6601d4324825f0cb101d603a857900ea1972107c63d04be193203ac075042a18cc32f8563073a12b419e820f0c760be605782f8860306ac30042f984a2066428142e984be192a107c39d014f00fc22a8763061e0ba405341c98c9a097c30d40758bba01d410a86570226097c31b41bb8ad6161c24b40a7841e017403b81bb039101d603a85790bcd01d61c285e7042a1a0c37b86eb0c1a01d42b0855a80eb1bac37b860d02da029c03a8255074a00fc22a819905f101d637586f7014e02c412a830102e206440cc831d00ea1522341c5e70cd712b431d865f84be1772311c4410851179e32e8563842a182c34e85dc82271bdc37585630bce044a30dc63d0c171bdc2c8422781161bfa03ac46b044e01d42e345dd8c661d6206ec129005a0372223c48309b508ae1158446842b085432c86230c661a0a24bc40107161d9210ac4970c6608543e886d90c35085624b86330db20852097c27b025e0a0221dc65f0c4d0bbe177843a892f19ac2bc86330bba182c3e8861b080218843e684968c17177430586af0f36186a357c6330fa1175e04585d68bbb09942ee453b8a761e9a2eec5dd0cd504be0978102834702ac330418f831e068c2af468384ca1922340c2650ec10fae31983ea8cfb007417b466b8c660fac313465f84ca1932327c1a3031e15f2322c3850d0d0c3601f82ed08a60c3231fc0ad0af918d61ff866a8c6712bc2f8461f812a1e3a2f3c187032e158a2efc3a50d29169614e80248b330f1c04a86ae869305041a4451f8aae147a212c4010f450cd619a84248b23) (ReplayFast.packedGroup 6 0x1a54009868500160e741ba40138d2a1034009869700d61362009c01300160094010863b0bd60a6c14482990c2a19443178151029e046c10480f3055a0b1a009c40d0025028628d8012811f0d1c0aa849708020f24209834902721474101849c80171a5400580b680330b3416582350411002e005808f0031002e0058685004a006634b84d900161a1405080188173023c01240a1881a01ac34b80a1011f008431d828905320a6c328808f0c5d0286206806b0d2e021c25d872c811f1854018c099014a0faa00cc02100161a1431d86070226196c2768697073e15ac047400b8062028405c80310016194405483830d2a103401081130c6612cc32d864b05461b8c00c40b980621a54010863b017212bc325838b0cea1b9c1308624817300c4050c38d0c0d00c600586510d2a00c4010863b05060a2432d85d30d2d01ae27680128063134405b869500d619d41cc80310016194420680210c7619a42f480a90c2a029c31284c501421a5c28d84ed087e113c257869102f60dcc32584d505b20a8c23081168143100426283cb0ece083c14a81910b6e170415381410ae617142c480290caa103c1af848b066501ae005865100d61a440508697097e1d4c2e08589016e02a430a80b38796125a050c06b0d2a134418184ed0166181c1ce81fe80d702dc34a800b0ca2008431d80a90c2a01ac31280a104d6196a050c39d0802028434b86e309da1354217837281430f2c3b385b90ec901ae34a839d004218ec0898451095e196c371864b0d2e0a8c107400b816e02b404e80a900d6021c00586330c95002e2af80210c7617ac12b825f0476098432d86250d2a028431780210c76185414b85eb01720b9411b814b059613b434b84b90b8614e42c0824b0d2205c4228800b086e0ff4194848681730b1c240814b035e07741ae8341043102861ce82af04121204387406b804218ec050861501ae03442af80b903b203a434b829b0d2a0e74160864b04be08ec130865b0c4a08c40c2876b066201ac03487a70a8e097406f85b703560a7c06081a704b503a626c84910d29035e05680b681a3027405bc607016700841b840a1816602841f540b1806e141204dc04f00a208243c3855e80430084268407188de16aa02ec4c50dad0106146817c8043010401086910582192c12681990a11008634a805d0d1600843178041058209341278171010e01c4342809b096a19d404fc4830b8d026e284864a80e30104160864b033e142202ec0410582192c28480210c5e11ac34a8041019e067c342805d0c2a09340b8807101a219d2038c6790d1d01762dd80b080431a540208021053e19a42f4809f00ba1a14046838900e21a5c25d83d1013613c4233868b0a961c4409e85850b920b8c3dd81450d3e09b204dc05d0d0a027c038869707a2008425d81e500820a7c160864b0cf619a42f584e706ae030c1ac843b0412159c2b58651034e04ac2b985bd047e0a3c30083550b5209d426784050846108410281d308e21402038c69500820174342809f09da139c0b284d909ae0f5c23d80ca80df093c12682b10e7e04fc0b4405d8d8e067437a82be8083181c02080210582192c37581e90c5e0174312869500de1a2c03884ed0db2088c34b868501d21e6c30a40718582008430386eb03d2017434a806f0d1618943178041084e192c111879b0db2185434280e90d2e136426b875d07e501be0ae84f107460b34105823900b601c41a9405d8dee18342af404180ba1a42010c0410d220084303805d8dd613aa010c695008203bc34286910582192c02e868b00421d7c0db850880bb01040c780ef0d0a0f1c05b8137058201bc325404181de1a1405b85eb0082026c303805d058a0b9415d814d01ad017604d860701de1a1405b85eb00ba052410980d789ce185202ec2c901ae095404d8041037a03bc34280b700ba041c21240d7813601040778685016e065c0c3855f0b76017602f805d02c2008434a409b808202dc2f58481045e026c0cb81870dd6157a04dc2550156026c06b87070abd0106020862f021a181c0f4c6eb0dea0674271409f813e1852086c625058209a432540418c4a0b0432581e901de1a1405b815d0d160e14077868506b200c405b862502a218540ae868b021a0f1c0ac8179084e1f54235824f010e010422283670cea15b42b586ab0b7a10b425c82d90d2e0c2c28182f509b104361e3810d0bbe19d2086c17905be0e0c1ac8365082a15b2077c24f033e1894160864b015e07a205bc67b0cd217a416580ef033e189405b81630f8a1bd4127824d02621a443178087015e05ac30a860704f6043432840b78d8e157c05b824e833f1b1c37b855f032e1b0a077c2cb0d0a03bc348819f031f1a4430a824d0b76063a0cfc5030d2e1a54010868b0b4a067c31741e984d2181a077c68505960b1c281869701de1a5410d82c10c96008434580e90c4a08c427240e988ce0f4425d84c90b7e144c2de85970b6e17142e0867b0cd217a4221811102e6126c315849f091a0d341a285110bb213dc2a780e9048503be213868505960b1c10d85030d2e0b04325867b0cd217a430a8695004209342dd868b08ce05c40ce83c5097618bc26485b70b8616f42df85c10b8a14bc2cb8513016218943ea86ad022205cc3d9849b093e0b8c246834d0a221764286852509ee153c121804d01de)))) (q (q (ReplayFast.packedGroup 6 0xa320a4c14905190d76392828c835307940d4404f809e0a320f7c1ef051907ce0f9828c845b08b414641db83b60a321abc1e5090d07d60fa828c86ab0794242405180a20a320ecc1d9051908c6118828c80af079402b423983ca08e20f1c1e503c504160f2810483fb07f414641f983f20a32100c20105190d4e23f828c8327064c1464185830a0a320c5c18b051908d611a828c86a31aa42ca8367094e17821a7c10d058d0cc604584f883071a8c14641778dd20a320b2c3c708020cc2010c02102c900060bb818300010d36260846c80ff037c03f80e0868313b41a0434584461e521a0c1130bf50cf637a828c86731994146419588a606543e942b186b20ce439840ff856203fa0c6c18d05190ce63dc85748667193c12a43318ad20cda197c19505190c2e20085c50ae619543d084e9094a128c185837c8657005c31e4329847e0a8c397414f829e0a32191c29f059109b60ae81b30595090629c85950ef908ce16b821d04da09041198627063b17c425b41a5848a0692119c233063318cc184c245056b1a6c304423387da08cc0a880a90c66046c041826701b200dc02b832b06f109b612081310c79090627686d080430c24010406b80d615da103c3a102ba03820adc2410639051e0ae83a105960b3415a811700ee056c1d781fe81af06cc136406587fe130c31a820700ca035c0a3431787b20dca146c0170c61005614687c10b6e170c2de852f0b2e0052024c04b009203be11f80ee842b189c36386f7042a028c12a42bb871211cc30740e581d6039415d41cb806e072a188c15d036e0382077c12d01dd075e01f83a101bd05ee31e86530d32085c1a7409f812a027a039c37b064601cc070415b82b6075c0bd430f836e06d435c430d87421dda07fc0ff04fd03161b080c506fd0c2e2e2830b05a219542a984c1054d0c2e26f85a908b20b442aa82a0861308bc0b0430580621ce40748136832f066c0cb406580ca104217ac03f07360382032c065081d0bae0438580805701ac17e802a81f704bc07d806085d31aa42ca876c85cb06d426a42bf821a09ea12fc28d0d4900562e2812b051a12ec23581790446110c399876f0b4e1ab40b9831f085a1dfc25484a700c60a9400a825f0a3a0afc07782e5078213841d642e581ce03ac162414d85920b2c0a6815485af005c34342d586b20e1c1b34295812a0a520d7c1130cb901e60d78078811f06bc04740ef835e03ba162c1af0d4d0a4e0d78292828f06bc0a342c1835e144215fc1af08690aae0d782aa857706bc36a42b9835e11a2156c1af06210a9e0d7854e80b306bc02c42a1835e157214ac24b0a6e141c19b428f8c4e1824141c2690c9906962d88608802300440d241c780a6071a13cc02f0e5109b60da84d884d712fc26e425f898a12c2121c299054108ce0a884bc844f11ac1fc4225881a13ca10cc40d074d033620680cc84271034204417b883a05ea104c41b02f5080e20c817a83ff107c0bd415b82b605ea0afc15f02f505360a6817a83d30f5c0bd41dd87aa05ea0aec15d02f5075e1a8817a83a70f740bd41c187ca05ea0dfc3e102f5054e0a9817a83730f9c0bd41b7872e05ea0dac3df02f5055e0ab817a836713bc0bd41b188ee1ca205bc47d016d06be00b867e8143115437280a0835b025419c419f85be0dac253844c833b014c068419788a61d1a0c8c1590871063e14486a4830f0f442d0417d82f2171a0bdc30f0d1905b61cd816c825f043413e4079844e025c149401985361e9a006c01902ca052c0a44005801a0764002812e804f058403c810d04b9008601380208033009c00c4169804e0ff2011c02700450596013830c82c3009c2404155804e0b920a7c0270571052601382ac828b009c16a4137804e0c5a09ac0270e0104860138318822f009c119410d804e0822030c02700c1041601386a081df0a2c16b40e980a600aa06bc40302421042001c749000503461d9800281970f8c001407580ea000a05cc305000502de1758002814f06b4001409b8e6e000a040c73b000501ae0d9800280a706c40014041891e000a018c44b000500be2248002805710f400140278bde12b42f5402585a2147c0134017895a000a005c0810209000e34a80b70226196c005802500061a2c0ae85eb059a0b2c105801700c201dc3d6841e802f057416582cd044a016c09a8133083a1c0c00b81bf061200aa012c0b700061a2c1d1869480430c3416582370411004e25f80408017000c34584f109a1000e05b800b081a008431d82c10c96097c13086950cb61894001803f074a1b9c012806b0d0a1a5c1fa80b901c1000e160864b00160edc33a80030d0a004c34b8497097616d42c140138cea000c34282c10c961a54206806b004218ec130862504be196c00583b70bd6100424b82e90b0a01743548651066e014c30a40038cea008431d82c10c960984312825f0cb61a5400583b7073a100424b80130b061a5c2e286e307da0fa41ec805d08a2032c32880030372027422e812e8027008431d82c10c96097c32d84bb098e0d1c130862500160edc1c58401092e1ea42c1846108ce11bc2e286910c5e01740ca80130ca1009619e80a6802708c4005840d0bd6080400981f9065e0fdc0eb83b109021d0412e802f03820822009c23102a206d4018801304f1002e00580b6802700142f5809a8017) (q (ReplayFast.packedGroup 6 0x5e42358687009a0f1c221866d060609a4304824d049e021c2c7864506b20d140b5835106ce0b4413d85c90ada154c14f879d0571024e30884c5004a1a1c02683c70bda19b415184010c8a035405687bb0b9e024c0a0854101dd02b60c7844308d6191406a83510b9101960128063863a0caa012c025042a009434c8113043a035c195861104c6189c308832b009a0a5c376823b031e06041b1863302260874304839b007e04a4043809d015a099412581a900a614c40aa822f01a217140a5810501aa037c3298083026609fa012c6110c4e1a640268303022608743438063048a102c04687850366053414f806f0ca60a2c1ac8389018600942b386190e3500960d3812b0ae61804194812d0702073401240638d0e18cc30886270d320134089821d031e0cac0c08297047602541258531034e1bb403181b3056a05741d0803f00420c340eb807f0ca602fc06083010f61018e0c7832b009a0a5c308823b03020a54343404d802e01340988237009b1774343804d048e1a1c052804c80ab0784249404d8bda19b4089821d00ca055c02a84bb031e11ac195818105321d4c2e185bd0b7e14e429785970a2605641118443022205cc356807105de005429681e7063e1234031804d03aa148c28541598656189c308815904760bac1864131863a04c41954237822608740f6821506e1015600b8113043a019434c81b300a9019611b813100c9091e15e85da846f005c1958065063a044c10e837103db189c304815106bd019600b8065014a0af4097c28d0c11029615f86f706f901961b88065057e022e1958017063901961b6832b0606044c10e812f0dda063c0c08633002e054401f85ed0d0e184432283590476100417d80650496029407e40658802063c0c0846b010e022c04b80d90182020c398811b0aea15cc35f83b70b2a0b8c2c185cb00ca0bd2097c36d031e10fc19581810606044c10e846b0c66005c0a8803f0d0e184411d8401070a0d6417d81ed01fa091c052c0a501b203040418731023615d41db86ca814b044c10e81510e5602940d48237025d07b61c2824b010e036406080830e62046c08c857b0ae60edc023852f0b06103c24c81ec85f70e14200866d022608740a885310a6e15cc2c483350e62199c17d80c10616036424480e905d10e0e1e982dd0a7a133a1bec143049d0dee06a865285c70f0c23a82e286ef11cc04a86ef0ade1602102c2550d8e08120c2c18504c90dd60c182be86e71bb43e9428184620a0217ac29308550b96172858c80f701ec1d64129807e1bb437082f50252055403541598c660ad201dc63302b200ea1afc0a905e90ba605283f085c70b8c17442b98d560ae2005c1b9023e002c08e435589ae1d741aa415f82be06dc01d428580a6028a120c017027a18220dfc57b048215d204fc181013d03e60df81b7015203e2037c4d900de135a097c12f01e601820fcc15f0f210586041811880ab06e426c401b83fa07e400d805481ff1a4c220867680a30144052811e80d701ac0b040f981fe03e20f1c33109b103fe0e4811e81b7014c0f040c985460392015c0db019200ac03040fd8ca60a1419540bb801e03f428c405f8636017c0f180fe803f0934127810f003e02ea1a2c4010c8a1e32159c181012a1d3414b86ba8503054416641d9836e02a40df8374820f1184237832f086503e605481bf06f500160ec800501f20a0201cc039014a038205dc107017502fe08380be80ab041c02a4103820e040a08cc1190565047608e82b2837306e415941c183820aca027c04f0565014602882b2814b0294159415182a20aca198c3ed0565026604c82b2864b0fbc15940f981f20aca07ac0f5056503ce07982b281ef03dc15940e585160392077c28b01dd0126145804885a702541984001830200020c3c29d030d009e1188026832b0b4c27f4165870a05920c6c18d03290bbe221834483d307a41924205802e0d7a0cdc19b05dd0456102811486d3044c2d742c587d20da2044c09101120b12192c1b309b1097e19280cc83bf12ac265418f802e1a4a022c25f031e011419541dd836e07741ba411f823e0aca0d1c4b70c4d04f60d186eb067a04f2034c06901b1046e08d82b281f7077c07d413182620aca172c3db0565008e0118376800f0b9423e8477000d074e0e9873c86d70bf407442c98842119421540e584ea1f0c0e680e4800f06d40db8006845708bc1634193832608aa05ac0b505650afe00b8626841b08340e1415382a60aca01dc03b00fe1c3a15ec79b05650aee04182808523125c36d80d4841308c416640a981520aca0f2c29103c905b6176816d013a1d2a0f2c29703ca0aca0dfc1bf0565002e005820882af055c159c0170c2d08d60d982e4832b076415f823503f102ae1188194806f02ac01b80e0845b053c0b082b3045a0b22146c2690bb908e614e82ba827b005c2be40dd878e04f406e871a8467044c10e40238316008a105c2cd057a082c11c4195832a0a320e5c1cb051907960f2823286d3111c14641a183420a32006c00d0519068e0d1828c800b00141464027804e0a32008c1e50021029e053828c80eb01d414640b981720a32037c1e500dd0d963c4828c821f0794087422b84560a32196c32d05190d8623c828c83f707ec146435f86d20a32065c0cb051900260f28008856f0adc146425d84ba) (ReplayFast.packedGroup 6 0x3740004037800a00041b1800d037a002c2d8824d049e062c0a1400586c6002c120832b00020c74006400180020b5c00b8005008600dc3084043825e0016089821d0016057409e832b000a1a640d9814f00b2068a002c00b027a0cac002829b07a20254089821d0092189c1188611047612ec0c787530b8616f429c856b0b2e092c0cf817106e619da002c00b027a0cac0248627098e044c10e818f042e001432980450b7a010c1248676808700fc1d08042800b0574313825d0c66001408682e9009e05841334049801604f403140378016189c01b8183065500de1318608804708c41b94001806e06dc000800b011602bc375802304a900de00580370656005c127833d014500de00081bd04c217940d24001857e00040268017035e00fc00b800b02ba0c3401b82648003005c0d7804d002e03fc0db800b031e057402482f900b2085c33685ed0c2219dc34c832b047612ec14d87c10b6e16f409585c50b2e016c32982a306520a94135834d01ce03ac000817b070610ac048829280b7002c0ae863304ba057c086405983660822026c6330096005c15a404b802e0852024c15301f1003600b800c80670c94172400d801600341ba832a801b003418c402584c60caa006c2bf002e0034089821d001608c4263813d06560894140801f8646083a006c00b027a0cac089821d031e007c01280330c4e1754314862109da0b7c006822d0ca608f430e84c505460d6420080d5005a0b6c2e483b90d52143c03c81c480670b5c00b818f004a007c005813d065600cc1e381bb0e9d00ce1a383030226087407f800b031e0b7c1188151058e0a7c0248653098a086439180430b9a00cc3d7404982a202e408682af05d2013c013825f023d010e0a880e105d200de029835c804b0afc0128035802e19da012c00b027a0cac0128113043a08c400f803f0dda005c0e5857700ea01ac30881ab0afa08ec20082c7053e00d406080c701b202640b2833704e205042b380290b8a1e9201ac1f104b500963438689014219ca00fc33f070a1a1c34480a10c410056130832a8017005c308800b002a00941954015863a002e0058215006a007c31386110c66063c005801501fe044c10e846b06560ad40c08299047606dc0218581010e10a41884035803e184400580150cee03fc2f6866d006a08541954035868e12ec0c7846b03020a64121823b0e6a010c3ab84a70842108c2db85bd0b02087c11485c50b2e0b0421682dd05c2176415384f7077601ea00fc611006a0cac00f8025804a002a01ac31d003f002c34c8015031e189c3088633042a0cac00f8181056a06d4089821d036608ec1b181e502ba06dc01081ff0406194c1fd80350496021c03940358a62171402e401f802a19dc308800b0d320d8c07f85ed0cda063c235832b030207941b8801f006a10b4215846305ba0b8425084a7084610041c58037077a0a4c04481bf018900de1c58401005a125c2c1857304b20dfa01ac67701fe17b433685930b36165c2e285890b460e2c047402d8e461b6c24b401f80161a641988113043a005430481510152047c0e483788017005433b80ff0bda19b40c7846b0d0e002c25d801f044605f42c985970b8a16f42d183cd099201c4177862b077e0d2c28e82a7080e18441558768803f063c00a86770d0e002c25d80ff003e0e1c0c3401f8016063c00a86770d0e12ec00f80a50655007e0c082990215002e3438699003e002c1958611031e005433b8211037a044c10e82570bb606cc056806f04d9002e00a8677031e1a1c00f869904de0db404f818f002a19dc1088113043a05740d982610c9a1b7416582cd022e01dc036800a803f1a640c780150cee1a1c16f80ff0bda19b4089821d08d6189c308801f036600b412280a5081607e40a68393021a0a7c39386530a8a131411f828b009209d40e88037019204ec11480350696019a01bc3cf06860c82016c113043a06cc31986110c4e1a1c00a8677031e0cac0c082270476164c2ce812b0a720ad40ae80210ca603f426282a3049609dc043809501c606e408d401f8d0e005433b818f003e091405283950815007e34380150cee0e3c1a38611031e0b7c07f8113043a11ac1958371044e08ec304859b0b2e0acc0a885150b460c1c24f803304360b1c10c863300fe037c099802c802b005c0268303031e11ac33685ed003e12ec14e87530b8616f42df852f0b2e144c01b836300b205e41118443002a05cc17785a703ce1ab4216831f091a012c1674059806e085400f86270c2218cc01b83630976063c026829d0ea6170c29c8113043a0cac15a823b05d604a201bc01f0976063c026829d0ea616fc28985bd0b2e170c29785b70bda19b4181846b0d0e00dc0bc8223088600543998221022205cc17781e7063e0b2424681d50a4e14a427d855900b20ab40768123067500de026801f0d0e12ec0c78113043a189c308805b00ca0cac01b82390c1100de376815d074200fc01b807f0afa14cc0e3406584760dda02dc687003e1694026401f803e1842012c6d90bb5007e01285db00ca1b64089821d0d32019401281bd009a024c0d981e9003e194c26c84d706aa05a409f805b0e7e040c0878252803f1a64089821d01260194012804d037a007c32682730bb602b60d9815d041609b200fc1b3028e007a049c61100ca024c329818f004a))) (q (ReplayFast.packedGroup 6 0xad40ae800308de0a6426585c30b7a14bc2b5800f001a0edc0e082ff08ae00641ac838705aa077c2eb8097000a058c0ba816703d6079c023821b023201bc003401981320ba403c80da801f19dc00081ad0d0d003600481af02ba00c4007800d01320ba403c805300aa0daa006c15d0019000e0458002801706bc00482b502ba0064005401580620004189831b002a0ad400d8011035d006e1ab805c802b06bc00a80930569005618d8313065600040d7864d00120d5c03282630c12057400583a1007e00541034019800201c41d0803f061a005603f80be802300c400082310136072c02c400f855e08aa006c11b01e6020c0aa8267069d002e0ab8031074200fc03f8039026a006c0ce40098c9a002404480270c1209a431340098c9a0cac01180310012194c262864d0546005407e800d0cee0cac11d8001001e1a1c3368011009a0ea41ac840101aa0b6c2e785c90a82143c194812d03a2002a004c00d002a1934195800f035e0ad400480228023004426d4009800200c4010801909b60134004807900b2012c037805f02a900662698010801b0054326832b047600043438303001a194c07e84c505460d6406a85cf0b9217342a0850f0a2e0ca4096833503a20b442ab8042801b0c0c00a832b001e06bc32680010d0e0ad41308627070a10040068165066e09c409c81410ace00a42e282a90f49003601f802100e201b401780010d0e0544395800d076e134c035804f05d20b6406c80c10561003602482ff0012003403c803c802b0cac007864d011e008a008c001002a0c9c02e400f835e003c00086870d32034c0448608801f13d4013832b00021a1c34c84bb056a003c04a829b0e59003e34c80010d0e133401b400d80ae018407a811c80170114150400781ee0482001c001013608c4043801d0401000600b8633001600040078003036a06dc02d800d06560c3c32681af0366001c17e80110045003e044800a80070cac326801f004600040d7804d00060034195823b0cee19b42f6800f006200540288457003210041c58653098a0a8c06a802d0b9e17341e485410b120d24072401f8656193400f802384c2189a00fc031004a003417e831b00020cac11d800f06c60794005801f00a6006c07481f702dd007e18d831304ca15f405d8213076a038c0808653098a0a8c019400d8016027c006401180620c6c09b807500a6006c106400d801e0004005800d073600bc033806d00e60c5c008401980620094005806b09b600541ec836f028a014401d80fa801f18cc0d78001012201dc03d8235076e193433b800f0522194a007c00100f60fa41ec8091011a020400580a10afa027404282b7001e052408682c303b607f415d8068800318cc000400b802e18cc05240038662136a000c2330d320294005864d003e06dc0ae84b70c4e00c400081d905361cd42db85c500c600ac24482f30ca6000c00d807904ca02140ee81910146018402082fe800700c4001802308b600641ab402b813e00c4012836b0afa09940c8802a80c7026c018823100c6070c0ee805304c9007e32684bb014a002c25b86270062027c0008677003e026c14c87350b6e17042e2858901661ed4053401f813e19dc0188001044a12ec00180230032007c14c83570e6a116c2db85c10b8a162405980a78062009404f836b0afa03543918653053e03dc13e401f850208c400f40638046018c02840a58612002e00b86330015000608380008147074c0004007800e0002050c18d0001027e0b68000800b00140ca409b865e0002049c0ab000102461a98000811f032c000408d82ee0002045c35b000102261c88000810f029c00040818342000203dc339000101e622f800080ef09e40004075860a0002039c1b1000101c60cb800080df02c4000406d816e0002018c0310001000e001800080d7026c000402f805e0002033c081000101960cd800080c70d84000405d882e000202dc127000101660e7800080a30c54000404f8eb60002026c7c70001012e3c18000809317f40004045800a13f2021c00505cd00d60028494804f1c5400040258e720002011c4370001006e0c4800080330bc4000401588620002006c2ed0001002e195800b0c1202bc00086eb0665002e1418001019e0cac31380310e7206640408251050a1b22002c427000318cc00282d70eb200541958261002e0054195800d0032194c1518287098a08ec0008627004a182420080d50b9e17342a0858904ee002c01a802d0716042429f400b846600140058129030a008a00cc0170466002c00a832b0032003400280010c4e1a6411880b9058a00943048265025203340138743065a0bfc0ed82bb04ce006a013c2330016072417b8193004d009600a80248033003400084bb079600642db85c10b8a16241308263002e1824313837b0466002c1188005000202e413281290cee0e2c05e40158016005c326824104d20852006c233001a001416b400d80860054000800d00960dc2021c00b00860cac05a8204808709bc00a403384ee150c06a40158c6600543ac8033008618241a081e2808700cc198800b04820cac0a880a9002e047c02884db065a07bc0fa81f30e8607ec13081ec8067131c002800b0d0e0da426c83650065005600a836d0016000400b8627006f0894140401580161d641208014800b005c0028037011a) (q (ReplayFast.packedGroup 2 0x9c000c64d0656008c1958699097606bc32680010d0e19b42f680150016000c3298289056a003c1518289037a08ec25d801108de004c38f826b0b6e170c1d58125034e04ac2e28539065204b41a682d3049605fc078807d02b6180401a85210229000e33b80310c9a0cac11d84bb00021a1c0d785ed0012) (ReplayFast.packedGroup 0 0x2e18cc00481af000206cc0f4804d09ad00060008089051e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375672 : (runProg 5 (evenMask 217) (s2375672,get4 s2375672 0) p2375672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h51 h56 h58 h60 h63 h64 h92 h94 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375672 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1128 u94 94),(R u63 (R u43 Z2388 43) 63),Z3951⟩,⟨(R u65 Z418 65),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2798,(R Z4127 u60 60)⟩,⟨Z644,(R Z1817 u107 107),Z3328,Z644⟩,⟨Z882,(R (R u43 Z2194 43) u59 59),Z3756,Z882⟩⟩,⟨⟨(R u65 Z70 65),Z1194,(R u57 Z2493 57),Z3990⟩,⟨Z473,(R u63 Z1560 63),(R u57 Z2923 57),Z473⟩,⟨(R u7 Z713 7),Z1931,Z3506,(R u7 Z713 7)⟩,⟨Z909,Z2267,Z3827,Z909⟩⟩,⟨⟨Z188,(R u57 Z1251 57),(R u56 Z2659 56),Z4034⟩,⟨Z493,(R Z1630 u64 64),(R u63 (R u57 Z3116 57) 63),Z493⟩,⟨Z773,(R u101 (R u71 Z2000 71) 101),Z3589,Z773⟩,⟨(R Z1017 u92 92),Z2339,Z3878,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u28 Z1396 28),Z2753,Z4080⟩,⟨(R Z598 u92 92),Z1728,(R u63 Z3231 63),(R Z598 u92 92)⟩,⟨Z806,(R u57 (R u43 Z2080 43) 57),Z3670,Z806⟩,⟨Z1067,Z2368,Z3920,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1161 71),(R (R Z2433 u107 107) u127 127),(R Z3957 u60 60)⟩,⟨Z446,Z1507,Z2806,Z4138⟩,⟨Z656,Z1863,Z3339,Z656⟩,⟨Z894,(R u43 Z2227 43),Z3762,Z894⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z1198 56),(R Z2562 u58 58),Z3997⟩,⟨Z479,(R u63 Z1571 63),(R u57 Z2927 57),Z479⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z3524,(R u71 Z736 71)⟩,⟨Z915,Z2276,Z3833,Z915⟩⟩,⟨⟨Z261,(R u28 Z1302 28),Z2676,Z4043⟩,⟨Z520,(R (R Z1654 u92 92) u94 94),(R (R Z3179 u58 58) u64 64),Z520⟩,⟨Z787,Z2029,Z3613,Z787⟩,⟨(R Z1021 u92 92),Z2344,Z3882,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z361 71),(R u28 Z1402 28),(R u56 Z2765 56),(R Z4093 u51 51)⟩,⟨Z606,Z1749,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z606⟩,⟨(R u65 Z840 65),(R Z2141 u58 58),Z3708,(R u65 Z840 65)⟩,⟨Z1099,Z2372,(R Z3929 u51 51),Z1099⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1169 71),(R Z2458 u64 64),Z3967⟩,⟨Z457,Z1511,(R (R Z2853 u120 120) u127 127),(R Z4153 u51 51)⟩,⟨Z679,(R u37 (R Z1888 u5 5) 37),Z3384,Z679⟩,⟨Z901,Z2236,Z3774,Z901⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1219,(R (R Z2588 u113 113) u122 122),(R Z4014 u60 60)⟩,⟨Z483,Z1582,(R u123 (R u121 Z3040 121) 123),Z483⟩,⟨(R u71 Z746 71),(R u101 Z1941 101),Z3563,(R u71 Z746 71)⟩,⟨Z947,(R u101 Z2311 101),Z3861,Z947⟩⟩,⟨⟨Z290,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2688,(R Z4060 u51 51)⟩,⟨(R u28 Z549 28),(R u37 (R u1 Z1672 1) 37),(R (R Z3184 u58 58) u64 64),(R u28 Z549 28)⟩,⟨Z796,Z2055,Z3641,Z796⟩,⟨Z1032,Z2348,Z3896,Z1032⟩⟩,⟨⟨(R u71 Z366 71),(R u28 Z1411 28),Z2770,Z4100⟩,⟨(R Z621 u5 5),Z1755,Z3309,(R Z621 u5 5)⟩,⟨Z864,Z2158,Z3715,Z864⟩,⟨Z1115,Z2376,Z3936,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1177,Z2484,Z3978⟩,⟨Z467,Z1518,(R u56 Z2878 56),(R Z4165 u60 60)⟩,⟨(R Z699 u94 94),(R u101 Z1899 101),Z3445,(R Z699 u94 94)⟩,⟨Z905,Z2263,Z3780,Z905⟩⟩,⟨⟨Z182,(R Z1231 u120 120),(R (R Z2592 u113 113) u122 122),Z4027⟩,⟨Z487,Z1591,(R (R Z3104 u92 92) u122 122),Z487⟩,⟨Z762,(R u37 (R u7 Z1974 7) 37),Z3570,Z762⟩,⟨Z968,Z2330,Z3874,Z968⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u28 Z1347 28),(R u37 Z2712 37),Z4072⟩,⟨(R Z593 u92 92),Z1712,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z593 u92 92)⟩,⟨Z801,(R u57 (R u43 Z2067 43) 57),Z3658,Z801⟩,⟨Z1054,Z2361,Z3906,Z1054⟩⟩,⟨⟨Z386,Z1487,Z2786,Z4115⟩,⟨Z635,Z1763,Z3321,Z635⟩,⟨Z877,(R (R Z2168 u105 105) u122 122),Z3722,Z877⟩,⟨(R Z1124 u94 94),Z2381,Z3943,(R Z1124 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1137 7),(R u63 Z2392 63),Z3953⟩,⟨(R u65 Z424 65),Z1501,Z2799,Z4133⟩,⟨(R Z647 u69 69),Z1818,Z3331,(R Z647 u69 69)⟩,⟨Z884,Z2223,Z3758,Z884⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1195 56),(R u57 Z2497 57),Z3992⟩,⟨Z476,(R u63 Z1566 63),(R u57 Z2924 57),Z476⟩,⟨(R u7 Z714 7),(R u101 Z1932 101),Z3517,(R u7 Z714 7)⟩,⟨Z910,Z2268,Z3828,Z910⟩⟩,⟨⟨Z189,(R u57 Z1253 57),(R u56 Z2660 56),Z4035⟩,⟨(R u43 Z503 43),Z1642,(R u63 (R u57 Z3117 57) 63),(R u43 Z503 43)⟩,⟨Z774,(R u56 Z2023 56),Z3591,Z774⟩,⟨(R Z1018 u92 92),Z2340,Z3879,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z338 7),(R u28 Z1397 28),(R u56 Z2754 56),Z4086⟩,⟨Z599,Z1729,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z599⟩,⟨Z811,Z2117,Z3674,Z811⟩,⟨(R Z1072 u69 69),Z2369,Z3922,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1163 71),(R (R Z2434 u107 107) u127 127),Z3960⟩,⟨Z450,Z1508,(R u63 (R u56 Z2808 56) 63),(R Z4148 u51 51)⟩,⟨Z665,Z1866,Z3372,Z665⟩,⟨Z895,(R u43 Z2228 43),Z3763,Z895⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1209,(R Z2563 u58 58),Z4004⟩,⟨Z480,(R u63 Z1572 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z480⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),Z3525,(R u71 Z739 71)⟩,⟨Z917,(R u37 Z2291 37),Z3835,Z917⟩⟩,⟨⟨Z264,(R Z1313 u58 58),Z2677,(R Z4045 u51 51)⟩,⟨Z525,(R (R Z1655 u92 92) u94 94),(R (R Z3180 u58 58) u64 64),Z525⟩,⟨Z790,(R u56 Z2030 56),Z3615,Z790⟩,⟨(R Z1022 u92 92),Z2345,Z3883,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z362 71),(R u28 Z1405 28),(R u56 Z2766 56),(R Z4094 u51 51)⟩,⟨Z609,Z1750,Z3302,Z609⟩,⟨(R u65 Z843 65),(R Z2142 u58 58),Z3710,(R u65 Z843 65)⟩,⟨Z1101,Z2373,(R Z3930 u51 51),Z1101⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1171 71),(R Z2460 u64 64),Z3973⟩,⟨Z458,Z1514,(R (R Z2856 u120 120) u127 127),(R Z4155 u60 60)⟩,⟨Z683,(R u101 Z1891 101),Z3385,Z683⟩,⟨Z902,Z2238,Z3775,Z902⟩⟩,⟨⟨Z141,Z1220,(R (R Z2589 u113 113) u122 122),Z4017⟩,⟨Z484,Z1584,(R u123 Z3083 123),Z484⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),Z3566,(R u71 Z748 71)⟩,⟨Z950,(R u101 Z2317 101),Z3866,Z950⟩⟩,⟨⟨Z293,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2689,(R Z4062 u60 60)⟩,⟨(R u28 Z552 28),(R u37 (R u1 Z1678 1) 37),Z3198,(R u28 Z552 28)⟩,⟨Z797,(R Z2058 u120 120),Z3644,Z797⟩,⟨(R Z1046 u5 5),Z2349,Z3898,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z367 71),Z1447,Z2771,Z4105⟩,⟨Z628,Z1758,(R (R Z3311 u120 120) u127 127),Z628⟩,⟨Z868,(R (R Z2164 u105 105) u122 122),Z3716,Z868⟩,⟨Z1118,Z2377,Z3939,Z1118⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1182,Z2485,Z3981⟩,⟨Z469,Z1519,(R (R u56 Z2881 56) u64 64),Z469⟩,⟨(R Z701 u94 94),(R u101 Z1901 101),Z3458,(R Z701 u94 94)⟩,⟨Z906,Z2264,Z3782,Z906⟩⟩,⟨⟨Z184,(R u57 Z1239 57),(R Z2593 u122 122),(R Z4029 u51 51)⟩,⟨Z488,(R Z1604 u127 127),(R u63 (R u57 Z3106 57) 63),Z488⟩,⟨Z769,(R u101 (R u71 Z1988 71) 101),Z3572,Z769⟩,⟨Z969,Z2332,Z3875,Z969⟩⟩,⟨⟨(R u71 Z320 71),(R Z1367 u59 59),(R u101 Z2729 101),(R Z4074 u51 51)⟩,⟨(R Z595 u92 92),Z1723,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z595 u92 92)⟩,⟨Z802,(R u57 Z2070 57),Z3663,Z802⟩,⟨Z1058,Z2365,Z3910,Z1058⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2788,(R Z4122 u51 51)⟩,⟨Z637,Z1765,Z3322,Z637⟩,⟨Z879,(R Z2169 u122 122),Z3724,Z879⟩,⟨Z1125,Z2382,Z3945,Z1125⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1141 7),(R u63 (R u43 Z2394 43) 63),Z3954⟩,⟨(R (R Z436 u89 89) u105 105),Z1505,(R Z2802 u120 120),(R Z4135 u51 51)⟩,⟨(R Z651 u69 69),Z1819,Z3333,(R Z651 u69 69)⟩,⟨Z891,(R u43 Z2224 43),Z3759,Z891⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1196,(R Z2511 u51 51),(R Z3994 u51 51)⟩,⟨Z477,(R u63 Z1568 63),(R u57 Z2925 57),Z477⟩,⟨(R u7 Z720 7),(R u101 Z1933 101),Z3519,(R u7 Z720 7)⟩,⟨Z911,Z2269,Z3829,Z911⟩⟩,⟨⟨Z190,Z1288,Z2663,Z4037⟩,⟨(R u43 Z509 43),Z1652,(R u63 (R u57 Z3118 57) 63),(R u43 Z509 43)⟩,⟨Z776,(R u56 Z2025 56),Z3593,Z776⟩,⟨Z1019,Z2341,Z3880,Z1019⟩⟩,⟨⟨(R u7 Z343 7),(R u28 Z1399 28),Z2760,Z4090⟩,⟨Z602,Z1732,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z602⟩,⟨(R u1 Z823 1),(R Z2138 u58 58),Z3694,(R u1 Z823 1)⟩,⟨Z1076,Z2370,Z3926,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1165 71),Z2435,Z3963⟩,⟨Z453,Z1509,(R u63 (R u56 Z2815 56) 63),(R Z4150 u60 60)⟩,⟨Z675,Z1868,Z3373,Z675⟩,⟨Z897,(R u43 Z2230 43),Z3769,Z897⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1210,(R Z2567 u58 58),Z4010⟩,⟨Z481,Z1580,(R u123 (R u121 Z3027 121) 123),Z481⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),Z3531,(R u71 Z742 71)⟩,⟨(R Z940 u51 51),Z2299,Z3837,(R Z940 u51 51)⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2683,(R Z4047 u60 60)⟩,⟨(R Z545 u107 107),(R (R Z1658 u92 92) u94 94),(R (R Z3181 u58 58) u64 64),(R Z545 u107 107)⟩,⟨Z794,(R u56 Z2031 56),Z3619,Z794⟩,⟨Z1025,Z2346,Z3885,Z1025⟩⟩,⟨⟨(R u71 Z363 71),(R u28 Z1406 28),(R u56 Z2767 56),(R Z4097 u60 60)⟩,⟨Z612,Z1752,Z3303,Z612⟩,⟨(R u65 Z849 65),(R Z2143 u58 58),Z3712,(R u65 Z849 65)⟩,⟨Z1102,Z2374,(R Z3933 u60 60),Z1102⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1172 71),(R Z2461 u64 64),(R Z3975 u51 51)⟩,⟨Z459,Z1515,(R (R Z2857 u120 120) u127 127),(R (R Z4159 u51 51) u60 60)⟩,⟨Z685,(R u101 Z1892 101),Z3388,Z685⟩,⟨Z903,Z2241,Z3776,Z903⟩⟩,⟨⟨Z159,Z1222,(R Z2590 u113 113),Z4019⟩,⟨Z485,Z1585,(R u123 Z3084 123),Z485⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),Z3568,(R u71 Z751 71)⟩,⟨Z958,(R (R Z2325 u105 105) u125 125),Z3868,Z958⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2693,Z4066⟩,⟨(R u28 Z558 28),(R u101 (R u65 Z1692 65) 101),(R (R Z3205 u122 122) u125 125),(R u28 Z558 28)⟩,⟨Z798,(R Z2060 u120 120),Z3645,Z798⟩,⟨(R Z1049 u5 5),Z2356,Z3899,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z368 71),Z1469,Z2772,(R Z4109 u51 51)⟩,⟨Z629,Z1760,(R (R Z3315 u120 120) u127 127),Z629⟩,⟨Z869,(R (R Z2166 u105 105) u122 122),Z3718,Z869⟩,⟨Z1121,Z2378,Z3940,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1183,Z2486,Z3982⟩,⟨Z470,Z1520,(R (R u56 Z2884 56) u64 64),Z470⟩,⟨(R Z702 u94 94),(R u101 (R Z1904 u69 69) 101),Z3469,(R Z702 u94 94)⟩,⟨Z907,Z2265,Z3783,Z907⟩⟩,⟨⟨Z186,(R u57 Z1242 57),(R Z2643 u113 113),(R Z4031 u60 60)⟩,⟨Z490,(R Z1605 u127 127),(R u57 Z3111 57),Z490⟩,⟨Z771,(R u101 (R u71 Z1997 71) 101),Z3575,Z771⟩,⟨Z970,Z2333,Z3876,Z970⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1388 u89 89) u92 92),(R u101 Z2736 101),(R Z4076 u60 60)⟩,⟨(R Z596 u92 92),Z1724,(R (R Z3210 u94 94) u122 122),(R Z596 u92 92)⟩,⟨Z803,(R u57 Z2074 57),Z3665,Z803⟩,⟨Z1060,Z2366,Z3914,Z1060⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2796,(R Z4123 u51 51)⟩,⟨Z638,(R Z1788 u51 51),Z3325,Z638⟩,⟨Z880,(R (R u43 Z2191 43) u59 59),Z3733,Z880⟩,⟨(R Z1126 u94 94),(R u43 Z2383 43),Z3947,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u7 Z1149 7),(R u63 (R u43 Z2401 43) 63),(R Z3955 u51 51)⟩,⟨Z440,Z1506,(R Z2803 u120 120),(R Z4137 u60 60)⟩,⟨Z652,Z1844,Z3337,Z652⟩,⟨Z892,(R u43 Z2225 43),Z3760,Z892⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z1197 56),Z2541,(R Z3996 u60 60)⟩,⟨Z478,(R u63 Z1569 63),(R u57 Z2926 57),Z478⟩,⟨(R u7 Z722 7),(R u101 Z1936 101),Z3521,(R u7 Z722 7)⟩,⟨Z913,(R Z2270 u107 107),Z3830,Z913⟩⟩,⟨⟨Z247,(R u28 Z1300 28),(R u56 Z2666 56),Z4041⟩,⟨(R u43 Z512 43),(R (R Z1653 u92 92) u94 94),Z3158,(R u43 Z512 43)⟩,⟨Z779,(R u56 Z2028 56),Z3596,Z779⟩,⟨(R Z1020 u92 92),Z2342,Z3881,(R Z1020 u92 92)⟩⟩,⟨⟨Z360,(R u28 Z1400 28),(R u56 Z2764 56),Z4092⟩,⟨Z605,Z1734,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z605⟩,⟨(R u1 Z830 1),(R Z2140 u58 58),Z3707,(R u1 Z830 1)⟩,⟨Z1098,Z2371,Z3928,Z1098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1167 71),(R Z2456 u64 64),Z3965⟩,⟨Z456,Z1510,Z2845,Z4151⟩,⟨Z678,Z1869,Z3382,Z678⟩,⟨Z899,Z2234,Z3773,Z899⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1213,Z2579,(R Z4012 u51 51)⟩,⟨Z482,Z1581,(R u123 (R u121 Z3029 121) 123),Z482⟩,⟨(R u71 Z745 71),(R u101 Z1940 101),Z3534,(R u71 Z745 71)⟩,⟨Z944,(R u101 Z2304 101),Z3854,Z944⟩⟩,⟨⟨Z287,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2687,Z4048⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),(R Z3183 u58 58),Z546⟩,⟨Z795,Z2033,Z3620,Z795⟩,⟨Z1028,Z2347,Z3886,Z1028⟩⟩,⟨⟨(R u71 Z365 71),(R u28 Z1408 28),(R u56 Z2768 56),(R Z4098 u60 60)⟩,⟨Z618,Z1754,Z3306,Z618⟩,⟨(R (R Z859 u89 89) u113 113),Z2154,Z3713,(R (R Z859 u89 89) u113 113)⟩,⟨Z1112,Z2375,(R Z3934 u60 60),Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1175 71),Z2477,(R Z3977 u60 60)⟩,⟨Z460,Z1517,(R u56 Z2862 56),(R Z4160 u51 51)⟩,⟨Z687,(R u101 Z1898 101),Z3394,Z687⟩,⟨Z904,Z2262,Z3778,Z904⟩⟩,⟨⟨Z181,Z1225,(R (R Z2591 u113 113) u122 122),Z4025⟩,⟨Z486,Z1590,(R u123 Z3086 123),Z486⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),Z3569,Z758⟩,⟨Z966,Z2329,Z3873,Z966⟩⟩,⟨⟨(R Z296 u69 69),Z1341,Z2700,Z4070⟩,⟨Z583,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3206 u94 94) u122 122) u125 125),Z583⟩,⟨Z800,(R Z2061 u120 120),Z3649,Z800⟩,⟨Z1051,Z2358,Z3902,Z1051⟩⟩,⟨⟨(R u71 Z370 71),Z1470,Z2784,(R Z4111 u60 60)⟩,⟨Z631,Z1761,Z3319,Z631⟩,⟨Z873,(R (R Z2167 u105 105) u122 122),Z3719,Z873⟩,⟨(R Z1123 u94 94),Z2379,Z3942,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 Z1186 56),Z2487,Z3984⟩,⟨Z472,Z1553,(R (R u56 Z2885 56) u64 64),Z472⟩,⟨(R Z704 u94 94),(R u37 Z1912 37),Z3505,(R Z704 u94 94)⟩,⟨Z908,Z2266,Z3826,Z908⟩⟩,⟨⟨Z187,(R u57 Z1248 57),Z2647,Z4032⟩,⟨Z491,Z1606,(R u57 Z3112 57),Z491⟩,⟨Z772,(R u101 (R u71 Z1999 71) 101),Z3578,Z772⟩,⟨Z1015,Z2335,Z3877,Z1015⟩⟩,⟨⟨(R u71 Z330 71),(R u28 Z1395 28),(R (R Z2748 u113 113) u125 125),Z4077⟩,⟨(R Z597 u92 92),Z1726,(R u63 Z3226 63),(R Z597 u92 92)⟩,⟨Z804,(R u57 (R u43 Z2076 43) 57),Z3668,Z804⟩,⟨Z1064,Z2367,Z3916,Z1064⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1497 u94 94) u125 125),Z2797,(R Z4126 u60 60)⟩,⟨Z641,(R Z1813 u107 107),Z3327,Z641⟩,⟨Z881,(R (R u43 Z2193 43) u59 59),Z3739,Z881⟩,⟨(R Z1127 u94 94),(R u63 Z2385 63),Z3948,(R Z1127 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2375672 ok2375672)
