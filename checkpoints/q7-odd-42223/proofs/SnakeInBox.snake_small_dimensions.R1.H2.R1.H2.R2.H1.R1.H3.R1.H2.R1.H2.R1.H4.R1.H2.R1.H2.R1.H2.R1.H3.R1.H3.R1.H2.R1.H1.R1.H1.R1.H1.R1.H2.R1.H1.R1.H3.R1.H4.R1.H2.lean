import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2296214 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 2751766533) (lf 15906513101) (lf 3277083)) (node (lf 1433735) (lf 130303739125925) (lf 5973401625) (lf 3473751)) (node (lf 7822230218758660702340) (lf 12550824083) (lf 1585318752055656528) (lf 11274616839)) (node (lf 2214846487) (lf 860289795624386718) (lf 1007707) (lf 100067101294636))) (node (node (lf 2483200005) (lf 30239724216359) (lf 663569) (lf 3309867)) (node (lf 14027071633) (lf 11879702695) (lf 14967087323) (lf 3424613)) (node (lf 118207768879251) (lf 1499191) (lf 24025546790) (lf 1105999)) (node (lf 14966841503) (lf 140750441808032) (lf 140754468946156) (lf 13893009460))) (node (node (lf 581639) (lf 26940786647049) (lf 1744981) (lf 3359035)) (node (lf 46730922074131) (lf 3288702993) (lf 8389369885) (lf 3441009)) (node (lf 972865490711134356) (lf 94905178124557991190806554) (lf 7315497005) (lf 13087473688)) (node (lf 106113677910169) (lf 1630279) (lf 3260675) (lf 12482895930))) (node (node (lf 24740957888517) (lf 10994736874783114616866) (lf 990910679573217428) (lf 3342663)) (node (lf 99516339626131) (lf 3691421747) (lf 1826911) (lf 3416479)) (node (lf 981871590655615122) (lf 34638576148527) (lf 203417839091762) (lf 116558702215196)) (node (lf 11476967587) (lf 1925325) (lf 3211535) (lf 14362001475)))) (node (node (node (lf 1597573) (lf 95119098552483) (lf 14832738445) (lf 3522845)) (node (lf 927837191354318982) (lf 792728653582860428) (lf 119311441764505) (lf 3178845)) (node (lf 17044108140563) (lf 1387137825643986964) (lf 1585317652275527712) (lf 12080021511)) (node (lf 4228112407) (lf 175926223028272) (lf 16980599019) (lf 13087637548))) (node (node (lf 13221568645) (lf 3691307043) (lf 6107603027) (lf 3375413)) (node (lf 3422724115) (lf 12819226795) (lf 14698569883) (lf 3359079)) (node (lf 118209782210711) (lf 1396146124410372118) (lf 15906726059) (lf 14362001415)) (node (lf 4362346527) (lf 680003) (lf 8255168575) (lf 102266795671606))) (node (node (lf 1630343) (lf 1333091880732491784) (lf 51132995624981) (lf 3277119)) (node (lf 29139004497941) (lf 4362477585) (lf 139103053766869) (lf 3539313)) (node (lf 1269787) (lf 1126004372998078618) (lf 130307833036972) (lf 117657945423896)) (node (lf 106113677861009) (lf 13356277897) (lf 3350935) (lf 138550948364346))) (node (node (lf 112711552868493) (lf 102816082649251) (lf 1761367) (lf 3260747)) (node (lf 99516339658901) (lf 3959873587) (lf 6376054815) (lf 3539325)) (node (lf 10478164982626875818004) (lf 4228309039) (lf 1859795) (lf 98967321215016)) (node (lf 15235113123) (lf 1925315) (lf 3326223) (lf 14227767375)))) (node (node (node (lf 1597587) (lf 95119098552453) (lf 647239) (lf 3227943)) (node (lf 5435957257) (lf 1062946280693858444) (lf 1777877) (lf 3408225)) (node (lf 47830836387863) (lf 1387137825643986964) (lf 23891640388) (lf 12482723847)) (node (lf 10805829783) (lf 175926222913568) (lf 16846119099) (lf 117659287601196))) (node (node (lf 11074183301) (lf 100616656707747) (lf 102157552558725185994768402) (lf 3506485)) (node (lf 10134659219) (lf 1450033) (lf 8389369947) (lf 3506535)) (node (lf 18143619768341) (lf 100617260679318) (lf 893035) (lf 85772107743256)) (node (lf 35736342732817) (lf 1859779) (lf 25636356158) (lf 12214460470))) (node (node (lf 9739988966106397196292) (lf 1044931881915957384) (lf 12544200349672429731908) (lf 3440961)) (node (lf 46732801155093) (lf 106114751783081) (lf 121510330736797) (lf 3473779)) (node (lf 10404368998033204142098) (lf 1564735) (lf 24696946768) (lf 98966515908636)) (node (lf 864779649745617040) (lf 1044949476048404616) (lf 3547567) (lf 13893107776))) (node (node (lf 253969) (lf 1053944579064422562) (lf 999917878962176198) (lf 3391829)) (node (lf 117110136316053) (lf 12282405043) (lf 6376104017) (lf 3441023)) (node (lf 121506572230805) (lf 106115691405487) (lf 2097384) (lf 11274838056)) (node (lf 2751766563) (lf 5436448837) (lf 3277079) (lf 16912449615)))) (node (node (node (lf 1409359877) (lf 810740302977712260) (lf 1827023) (lf 3424553)) (node (lf 11879456909) (lf 4228259887) (lf 6376104027) (lf 3514795)) (node (lf 84023517438318590189256710) (lf 12148162708) (lf 195720318058532) (lf 1597447)) (node (lf 12819095707) (lf 106115624206496) (lf 208915598884956) (lf 105565196386356))) (node (node (lf 1105927) (lf 1384489) (lf 14698602707) (lf 3424567)) (node (lf 10403111059) (lf 4362477615) (lf 8389369941) (lf 3457387)) (node (lf 10330573015638421454856) (lf 11584834533905444192282) (lf 893005) (lf 100065759117336)) (node (lf 4362346521) (lf 11953868503918561476612) (lf 3187075) (lf 138550679928886))) (node (node (lf 10268844169) (lf 58827026571307) (lf 121510330785989) (lf 3547567)) (node (lf 46732801122309) (lf 106114751733905) (lf 995415378645057692) (lf 3187075)) (node (lf 102814874558611) (lf 35738356211743) (lf 202317387923504) (lf 10469531676)) (node (lf 2885984291) (lf 12175328519692063703106) (lf 3326217) (lf 1695811))) (node (node (lf 1302673) (lf 11068532859376786292772) (lf 999917328870719638) (lf 3539285)) (node (lf 117110136283269) (lf 12550856883) (lf 6376005665) (lf 10200743943)) (node (lf 990879889489084556) (lf 105015911309487) (lf 2056315) (lf 116559507521576)) (node (lf 29140078370853) (lf 6241755205) (lf 3473689) (lf 138552827412566))))) (node (node (node (node (lf 1106053) (lf 3557138469) (lf 15906480325) (lf 3375389)) (node (lf 1433759) (lf 130303739125901) (lf 5973385241) (lf 3490135)) (node (lf 7822230220957683957892) (lf 6863008549520194945170) (lf 1585318752055656480) (lf 11275395112)) (node (lf 4228128799) (lf 1581121) (lf 1007675) (lf 102266124582956))) (node (node (lf 4630814725) (lf 3154452519) (lf 114912791199888) (lf 3391789)) (node (lf 14027202705) (lf 12819243183) (lf 16846135515) (lf 3457381)) (node (lf 100615985504407) (lf 34638307680279) (lf 1908905) (lf 1695879)) (node (lf 1318945) (lf 1597507) (lf 140754468946140) (lf 116560312827956))) (node (node (lf 1122439) (lf 1333091880732508196) (lf 48933972369477) (lf 3391803)) (node (lf 29139004465171) (lf 35737416572945) (lf 51132995575837) (lf 3457393)) (node (lf 972861642219094152) (lf 105015911211163) (lf 8389500973) (lf 10201194520)) (node (lf 88521223381137) (lf 12027664488512300269574) (lf 3285391) (lf 13893058618))) (node (node (lf 9887797112474236461060) (lf 102816082665643) (lf 972894631594852500) (lf 3162443)) (node (lf 117108525670547) (lf 3959857203) (lf 6376087639) (lf 3441021)) (node (lf 981886983952621714) (lf 4228341815) (lf 2056419) (lf 117658213859356)) (node (lf 15235063971) (lf 1794255) (lf 3244303) (lf 14362894422)))) (node (node (node (lf 1204359) (lf 99517145063587) (lf 15906480269) (lf 3178785)) (node (lf 1187857) (lf 1062946280693907620) (lf 1777879) (lf 3277149)) (node (lf 30238247673875) (lf 169328347856932) (lf 15772442787) (lf 12080701492)) (node (lf 6375596055) (lf 175926223028256) (lf 16980599003) (lf 11543371820))) (node (node (lf 10000375941) (lf 3691372583) (lf 5704933395) (lf 3391797)) (node (lf 1812127763) (lf 12819226791) (lf 9224371956933029675162) (lf 3408231)) (node (lf 6715326495144419672198) (lf 1396149973036613654) (lf 15772442795) (lf 14362402902)) (node (lf 18143888220177) (lf 1614019) (lf 25636585566) (lf 105565330604086))) (node (node (lf 1122313) (lf 792726454291169416) (lf 46734814781461) (lf 3350935)) (node (lf 46731190542357) (lf 91880723694654925561987088) (lf 121510733455517) (lf 3359091)) (node (lf 32437673631771) (lf 1126004372998013082) (lf 16040935630) (lf 138548666662936)) (node (lf 725166411895472272) (lf 15637995657) (lf 3449251) (lf 12885450816))) (node (node (lf 95118293049477) (lf 129205167055019) (lf 48934106587207) (lf 3342667)) (node (lf 117108525703317) (lf 3691405347) (lf 778271) (lf 3359103)) (node (lf 10478164982626875768844) (lf 4228309023) (lf 1728691) (lf 100066832859176)) (node (lf 8338730055520019054755) (lf 1925339) (lf 3391763) (lf 14228774996)))) (node (node (node (lf 1597603) (lf 99517145063557) (lf 778319) (lf 3326247)) (node (lf 5436088337) (lf 1433647) (lf 14564368537) (lf 3440993)) (node (lf 47832447000599) (lf 169328347742228) (lf 23891640356) (lf 12483354682)) (node (lf 12819112095) (lf 141300197744817) (lf 2072701) (lf 138550008840236))) (node (node (lf 13221666949) (lf 100617059377319) (lf 14430150867) (lf 3522869)) (node (lf 10403094675) (lf 3288719405) (lf 6241869853) (lf 3539303)) (node (lf 13745439023113) (lf 104465886920854) (lf 8389501035) (lf 92369177608216)) (node (lf 4362346525) (lf 1613893) (lf 17249050817) (lf 13893025846))) (node (node (lf 9740061023700435124228) (lf 1044931881915941000) (lf 12544200349672429731860) (lf 3473729)) (node (lf 29139004465157) (lf 106114751766697) (lf 139103053717661) (lf 3539315)) (node (lf 10404369013426501156891) (lf 35738356244535) (lf 24696946736) (lf 100066027552796)) (node (lf 864779649611399312) (lf 1044953874094915720) (lf 3178761) (lf 116561118134336))) (node (node (lf 647185) (lf 1417261) (lf 999917878962176150) (lf 3424597)) (node (lf 99516339626117) (lf 12550840499) (lf 6376103969) (lf 3473791)) (node (lf 121506840682645) (lf 106115691405471) (lf 2097368) (lf 13087604776)) (node (lf 29140078338083) (lf 6241787981) (lf 3375385) (lf 16913129596)))) (node (node (node (lf 2483101701) (lf 1368103) (lf 1958095) (lf 3457321)) (node (lf 10805715081) (lf 3154468903) (lf 6241869907) (lf 3539297)) (node (lf 84023517546408279781031942) (lf 99517749035156) (lf 2932806) (lf 1105987)) (node (lf 14966579355) (lf 140750441922736) (lf 1711436586065690716) (lf 12080144436))) (node (node (lf 73735) (lf 26940786663461) (lf 14430134419) (lf 3473719)) (node (lf 7748434236364146507923) (lf 35737416605737) (lf 6241820701) (lf 3285391)) (node (lf 10330573015638421438472) (lf 11585104751532957909034) (lf 892973) (lf 102264782405656)) (node (lf 4362346513) (lf 14295867589) (lf 3195139) (lf 105565599039546))) (node (node (lf 11342651529) (lf 32438613270563) (lf 117112149942421) (lf 3178821)) (node (lf 86321931657363) (lf 797232803100295312) (lf 1135028616763703452) (lf 3219847)) (node (lf 120409073885339) (lf 4362592311) (lf 1007699) (lf 13087506460)) (node (lf 2886000675) (lf 1695949) (lf 3178765) (lf 1695939))) (node (node (lf 1433745) (lf 11068532859376786243596) (lf 1777753) (lf 3359063)) (node (lf 6641530511650192507012) (lf 12282388643) (lf 6241853521) (lf 10201653272)) (node (lf 990878240020267148) (lf 105015911309471) (lf 1024123) (lf 117659019165736)) (node (lf 3020234789) (lf 7315497029) (lf 3490073) (lf 3020234789))))) (node (node (node (node (lf 1204357) (lf 3557072901) (lf 13758931085) (lf 3391773)) (node (lf 1695903) (lf 130304007577765) (lf 14564384981) (lf 3539287)) (node (lf 7822230220957885309060) (lf 1482805) (lf 1585318752055590944) (lf 11543085063)) (node (lf 6375612447) (lf 35738356162593) (lf 8255266875) (lf 105564659515436))) (node (node (lf 10000343173) (lf 3691323431) (lf 1728595) (lf 3522861)) (node (lf 7674638256168252833928) (lf 16040468655) (lf 14832853147) (lf 3506533)) (node (lf 118209782161559) (lf 1396149973036711974) (lf 1630370142566047786) (lf 14227767303)) (node (lf 35736342749213) (lf 565315) (lf 139105000063196) (lf 117659824472116))) (node (node (lf 1237127) (lf 1333088032240467976) (lf 48933972369429) (lf 3473723)) (node (lf 46732801122323) (lf 4362477609) (lf 68725718556701) (lf 3482023)) (node (lf 972865490711134344) (lf 855786745484361882) (lf 139104127639725) (lf 13892780056)) (node (lf 106113677893785) (lf 963883583311200390) (lf 3293443) (lf 116560715481146))) (node (node (lf 9887797121270329483268) (lf 102815948431523) (lf 990909030104334484) (lf 3195211)) (node (lf 117110136283283) (lf 3557187619) (lf 778331) (lf 3473789)) (node (lf 1286173) (lf 4228341807) (lf 2056403) (lf 138548935098396)) (node (lf 11476983971) (lf 1925327) (lf 3260687) (lf 16912449603)))) (node (node (node (lf 1335431) (lf 99517413499043) (lf 1695823) (lf 3309861)) (node (lf 2214731785) (lf 1062946280693907596) (lf 14564384921) (lf 3318163)) (node (lf 47830433718291) (lf 169328347856916) (lf 128658095751330) (lf 12214255623)) (node (lf 6375858207) (lf 1441187619047604256) (lf 16980598971) (lf 13892943916))) (node (node (lf 11074117765) (lf 88858040197222780681601030) (lf 6107619411) (lf 3424565)) (node (lf 5570256915) (lf 16040583343) (lf 1810525) (lf 3424615)) (node (lf 7895918115861830975622) (lf 104465887019174) (lf 9224444023324234498218) (lf 16912449543)) (node (lf 35736342732825) (lf 1630403) (lf 25636585534) (lf 12214362166))) (node (node (lf 22541666164741) (lf 1044931881915957412) (lf 48933972254741) (lf 3375425)) (node (lf 29138736029701) (lf 97318524526761) (lf 139103053766813) (lf 3391859)) (node (lf 32437539397651) (lf 1126002723126591642) (lf 16040706222) (lf 92369446043676)) (node (lf 864779649745649816) (lf 1044953874766020804) (lf 3482023) (lf 13087801408))) (node (node (lf 112711552966797) (lf 129205167022243) (lf 12617996333166656897094) (lf 3277139)) (node (lf 99516071190661) (lf 3691405331) (lf 122610177917086) (lf 3383707)) (node (lf 88521223397517) (lf 96111964126363120197550110) (lf 137454121795762) (lf 102265856147496)) (node (lf 1351717) (lf 1053962173398220994) (lf 3211543) (lf 14362001487)))) (node (node (node (lf 873787397950718084) (lf 99517413499013) (lf 1712335) (lf 3375401)) (node (lf 5436219409) (lf 3288719403) (lf 1777817) (lf 3473761)) (node (lf 47832446984211) (lf 99517816152213) (lf 23891312676) (lf 12885426183)) (node (lf 14966595743) (lf 141300197744801) (lf 1711436586065690716) (lf 100067638165556))) (node (node (lf 13221798021) (lf 100617059360931) (lf 14698586323) (lf 3359031)) (node (lf 12013707411) (lf 35737416622121) (lf 51133398294557) (lf 3359083)) (node (lf 10330573015638421454868) (lf 855784546461073558) (lf 7315742765) (lf 94568200896536)) (node (lf 35736342700049) (lf 5704884293) (lf 17249042624) (lf 116560447045686))) (node (node (lf 92918464454789) (lf 1400875) (lf 12544182333624451366932) (lf 3506497)) (node (lf 46731190509573) (lf 97318390276241) (lf 139103053652125) (lf 3252619)) (node (lf 10404369013426501148690) (lf 35738356244511) (lf 202317387923504) (lf 102265050841116)) (node (lf 1335331) (lf 1044953874766020744) (lf 3211529) (lf 117660629778496))) (node (node (lf 9961593105864873607174) (lf 26941055131685) (lf 972895731106496662) (lf 3473749)) (node (lf 117108525670533) (lf 12148170915) (lf 6376071249) (lf 3506559)) (node (lf 720662262378037388) (lf 106115691372719) (lf 1900760) (lf 11274936360)) (node (lf 3020202019) (lf 7315529805) (lf 3408153) (lf 117661971955796)))) (node (node (node (lf 4630585349) (lf 30239321546787) (lf 1712209) (lf 3522857)) (node (lf 11879456905) (lf 4228243495) (lf 8255135771) (lf 3375461)) (node (lf 87421443301523) (lf 99517749035156) (lf 2932774) (lf 1597575)) (node (lf 12819095703) (lf 140750441922720) (lf 208915598770268) (lf 13087703092))) (node (node (lf 188423) (lf 22542605918217) (lf 14698569875) (lf 3506487)) (node (lf 1220629) (lf 3288703017) (lf 8389369933) (lf 3375473)) (node (lf 119307280507029) (lf 11585104751532957909018) (lf 8389501005) (lf 105563317338136)) (node (lf 87045020344130017658339344) (lf 14295801989) (lf 3227907) (lf 12482797626))) (node (node (lf 1155085) (lf 58827831877675) (lf 121510599237781) (lf 3211591)) (node (lf 99516071190675) (lf 864788446912512144) (lf 1135028616763637916) (lf 3375485)) (node (lf 102815008776339) (lf 4362592303) (lf 1007667) (lf 10469629980)) (node (lf 3422871587) (lf 1679555) (lf 3195149) (lf 14227767363))) (node (node (lf 1695889) (lf 97318390292645) (lf 5973401685) (lf 3408215)) (node (lf 7822122132367603810436) (lf 12282388627) (lf 6241787937) (lf 10469212167)) (node (lf 990879889489035404) (lf 864796144299262110) (lf 8389615675) (lf 138549740404776)) (node (lf 29139809902597) (lf 7315628109) (lf 3522841) (lf 29139809902597))))) (node (node (node (node (lf 1335429) (lf 88253503491431971867082756) (lf 15906611405) (lf 3440925)) (node (lf 1695919) (lf 130303739076749) (lf 14564384981) (lf 3359067)) (node (lf 1237015) (lf 29140480991253) (lf 1585318751787155488) (lf 11543830572)) (node (lf 6375596059) (lf 1441187619047604256) (lf 8255135803) (lf 11543273516))) (node (node (lf 11074084997) (lf 30239724199971) (lf 5839167571) (lf 3178801)) (node (lf 1204243) (lf 11745452199) (lf 14967070875) (lf 3539301)) (node (lf 118209782145171) (lf 1396149973036711958) (lf 15906726115) (lf 14228185172)) (node (lf 2214846489) (lf 581699) (lf 140754468831452) (lf 138550545711156))) (node (node (lf 1368199) (lf 1333091880732508168) (lf 51132995625029) (lf 3522875)) (node (lf 15944596496389) (lf 3288670225) (lf 105181121517887267174711324) (lf 3506545)) (node (lf 972865490711117960) (lf 1126004372998078634) (lf 139104127393965) (lf 116558433779736)) (node (lf 106113677893777) (lf 15637995717) (lf 3326211) (lf 117660227125306))) (node (node (lf 95118293082253) (lf 129205167038635) (lf 990910679573102740) (lf 3244363)) (node (lf 86321931657349) (lf 3557187603) (lf 778327) (lf 3506557)) (node (lf 85837127537679366701088780) (lf 4228341791) (lf 2056371) (lf 94569274638376)) (node (lf 15235080355) (lf 1794243) (lf 3293455) (lf 16913031292)))) (node (node (node (lf 1335443) (lf 99517413531813) (lf 663631) (lf 3211559)) (node (lf 3288473609) (lf 1062944631225090188) (lf 14564384921) (lf 3375457)) (node (lf 30238650343447) (lf 1387137825643986964) (lf 7315431461) (lf 12214919222)) (node (lf 10805829787) (lf 1441187619047604256) (lf 16846250171) (lf 116559775957036))) (node (node (lf 13221601413) (lf 96218610196643) (lf 5839151123) (lf 3473717)) (node (lf 82814444134824463330082835) (lf 8781505959783715651750) (lf 6241869909) (lf 3457383)) (node (lf 1253401) (lf 104465887019158) (lf 1941613) (lf 16912539772)) (node (lf 2214830105) (lf 1728707) (lf 210014908956734) (lf 13087719478))) (node (node (lf 22541666230281) (lf 8560081976655523119240) (lf 51132995510293) (lf 3408193)) (node (lf 46730922074117) (lf 106114751783085) (lf 139103053717709) (lf 3424627)) (node (lf 50031738724379) (lf 9224227823600260169882) (lf 7315529777) (lf 94568469331996)) (node (lf 864779649745649808) (lf 972891882010476680) (lf 3514795) (lf 12885549120))) (node (node (lf 918820095555379332) (lf 1053937981860438178) (lf 12617996333166656897046) (lf 3375445)) (node (lf 117108257235077) (lf 3959840803) (lf 6376104025) (lf 3408255)) (node (lf 121506840682651) (lf 106115691405495) (lf 17248887001) (lf 105564391079976)) (node (lf 29139809902627) (lf 1679437) (lf 3227927) (lf 14362992726)))) (node (node (node (lf 1089541) (lf 774711505958748292) (lf 1695943) (lf 3408169)) (node (lf 10805715085) (lf 3288719399) (lf 1794139) (lf 3490145)) (node (lf 47832447049751) (lf 12148162724) (lf 195720318058532) (lf 12886007872)) (node (lf 10671579287) (lf 141300197630113) (lf 208915598884972) (lf 102266661453876))) (node (node (lf 7231862348606289805445) (lf 783718705347707014) (lf 14295916691) (lf 3408183)) (node (lf 14161191059) (lf 3288719401) (lf 6241820749) (lf 3391851)) (node (lf 10330573011789929414664) (lf 1531963) (lf 1024109) (lf 98966247473176)) (node (lf 2214797329) (lf 5704818693) (lf 3162371) (lf 117659958689846))) (node (node (lf 10268778629) (lf 32438747504683) (lf 12544200349672429617172) (lf 3522881)) (node (lf 46732801187861) (lf 106114751766673) (lf 1135028616763703500) (lf 3449251)) (node (lf 102815008792731) (lf 4362592315) (lf 24696717360) (lf 105563585773596)) (node (lf 2617548835) (lf 1044953874766004360) (lf 3227913) (lf 138551351017536))) (node (node (lf 1187975) (lf 11068262641749675245580) (lf 999917878962077846) (lf 3490133)) (node (lf 117110136348821) (lf 12148170899) (lf 6376071201) (lf 3539327)) (node (lf 990879889489084564) (lf 106115691372703) (lf 17181769944) (lf 13892911144)) (node (lf 3557072931) (lf 5436448781) (lf 3424537) (lf 138552693194836)))) (node (node (node (lf 2483134469) (lf 2751782947) (lf 663629) (lf 3195179)) (node (lf 11879587985) (lf 11879702699) (lf 104576584825608357357961242) (lf 3391845)) (node (lf 100615582834835) (lf 12148048020) (lf 24025546790) (lf 1695751)) (node (lf 14966579351) (lf 1153027620231053472) (lf 141304224768221) (lf 12080242740))) (node (node (lf 319495) (lf 26940786663433) (lf 8043744303020015894674) (lf 3522871)) (node (lf 29138736029715) (lf 4362477613) (lf 6241755165) (lf 3408241)) (node (lf 7969714099905612644488) (lf 11585104749883086422042) (lf 8389500973) (lf 10201096216)) (node (lf 106113677910173) (lf 954875284410613892) (lf 3252619) (lf 13087752250))) (node (node (lf 24740957921293) (lf 10994520702001000833058) (lf 990910679573217476) (lf 3227975)) (node (lf 117108257235091) (lf 1466419) (lf 1135028616360984732) (lf 3391869)) (node (lf 120409073868947) (lf 4362592287) (lf 679987) (lf 13892812828)) (node (lf 11208532131) (lf 1794253) (lf 3162383) (lf 14228676692))) (node (node (lf 1302663) (lf 97318390292621) (lf 48934106603545) (lf 3424599)) (node (lf 7822230220957885309074) (lf 12550824099) (lf 5973352481) (lf 10470088732)) (node (lf 2214846491) (lf 864796144030826654) (lf 1007723) (lf 98967589650476)) (node (lf 3557105701) (lf 14027432133) (lf 3195163) (lf 3557105701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140a3fdc2bf0711 0x14223fec4b309c6 0xc9a25fc41f097e 0x13a41ac846f0abe) (w 0x8ac28e4117822e 0x1ffe112851c86b3 0xc5a1f4c3e90029 0x1b643134801841e)) (q (w 0x1b8431546278bbe 0x20162be85969007 0x199a403c5cb0c59 0x41ec85bd0daa) (w 0x202e37086709013 0xc32406c5d10cad 0x1b14351480f85c2 0x144c409c62f1023))) (q (q (w 0x42df85bc902b 0x16ec36d85e08b7b 0x52c2dfc00100ea 0x5ac0b48061029a) (w 0x206636b8650902f 0x206e002800f042d 0x5411b80b10661 0x207e3768634903b)) (q (w 0x1bb435448218c9a 0x1474412c69d1047 0x20a61128513104f 0x124c2b9482b83f6) (w 0x20be37086de905b 0xe2c2cc88318c9e 0x20d6418838a9067 0x9c2419c1b91065)))) (q (q (q (w 0x20de148828d03c2 0x19da41cc2e30619 0x201c37145cf8b9e 0x20ee0ff830a8cef) (w 0xc2a41ec0bd0631 0x7e4185483f8406 0x1d42e485e89083 0xc722f4c6610b93)) (q (w 0x1b642e9484381ee 0x211603a80530bbe 0x1662365c6cb0ac1 0x173c3184847898a) (w 0x18ac37085f49093 0x212e21984708c57 0x1932319c5d10c65 0x1b5c33f484d8dda))) (q (q (w 0x11bc428c6f1109f 0x18e636b863890a7 0x134c2d248558de2 0x21662e886f690af) (w 0x15b242dc4e70a05 0xbc4197485d8b1a 0x1ab436b86f090bf 0x218e37686ea90c3)) (q (w 0x6cc1c648658d3a 0x12ec0d9850290cf 0x18fe2e8863e90d3 0x1472356c6d70d59) (w 0x21642d7486b90c2 0x213437546578cae 0x16b2426c38f0dd7 0x39418c48598dd6))))) (q (q (q (q (w 0x218c35e486d85ee 0x21c62a985ab10df 0x11d2439c82f0d7d 0x1b8434848758866) (w 0x1b7e28186df10ef 0x195434bc6990d2d 0x21ee26985a290f3 0x4b243ec80d0721)) (q (w 0x21fe1968331033a 0xf642f086db0cc9 0x1bb42f9488180ea 0x220e09a86358c6a) (w 0x1af2442c3630b5d 0x142c2b648878dda 0x222e40f86149113 0x220e08388830651))) (q (q (w 0x16ac446c8630d1d 0x224642c8388911f 0x50a449c4950aed 0x16cc3d3489581e2) (w 0x125444a48978f32 0x1efc3898014912b 0x1a8636b86a08f7f 0x226639387eb0111)) (q (w 0x522bbc5b30aed 0xbcc18b47df8fbe 0x187e36d861e9137 0xc6244ec8030c9d) (w 0x19c244fc2f701ba 0x1b84311467190ee 0x17fe36d85fe8c47 0x109c22a48778bda)))) (q (q (q (w 0x228e24a85749143 0xefa2e5c5cb0d25 0x22961ea83d307fe 0x1254453c5230ae9) (w 0x22ae17a83169153 0x1a7a456c20b062d 0x22be35f869f8dc2 0x1822458c2d10111)) (q (w 0x12542bb46098ba2 0x105420b83d48aef 0x22d62e6862e9167 0xa8c45bc1930111) (w 0x22ee1ba83329173 0xdcc04448bd8466 0xeac1d683d2917f 0xf4c1dd84229183))) (q (q (w 0x16cc2b848c387aa 0x231e2488574918b 0x1b1437248c98a46 0x230e46188a49197) (w 0x165a466c55b0b31 0x23462bd88cf8a86 0xe44469c89d0625 0x1816370860491ab)) (q (w 0xc7246bc20d062d 0x18bc18948d9841a 0x236e28a86a30b9a 0x1df446ec5b30ae5) (w 0x2386154808891bf 0xcba471c8490621 0x221c35448e586de 0x221e25c85088d53)))))) (q (q (q (q (q (w 0x224a473c8630db9 0xb3404448938a46 0xd340c988e091d3 0x139c2d748e18692) (w 0x22fe1b888be91d7 0x23b6269843308c1 0x9941a648ef81d6 0x23ce178831891e3)) (q (w 0xf6247ac379068d 0x148c46246658cca 0x23d613188f491ef 0x23e60ab837b0691) (w 0x166247dc8f50112 0xd8c19348fd8aba 0x19ce36b867291ff 0x204c18549018dc6))) (q (q (w 0x240e2ae85151027 0xcea482c55d0b5d 0x109c23749078b06 0x66c25384ec9213) (w 0x73403c81d28337 0x74e36b86e2839b 0x1562253c57b0b2d 0x16ea485c2c90842)) (q (w 0xb8c185490d8db6 0x244627385b0921f 0x16e62dc866307b1 0x118a489c3bb08bd) (w 0xd6c1c4491581de 0x246604f8088922f 0x19262f286bb0c91 0x2cc48dc4a502c1)))) (q (q (q (w 0xbe41b78348923b 0x19ee376867a923f 0x176a490c0d10625 0xf6403186630db2) (w 0x582331c41f0842 0xd1c1a28591032e 0x24962ae88909247 0xc92493c2250485)) (q (w 0x4941984929844a 0x24b6133828e9257 0xe1c497c8190bed 0x17ea499c1351263) (w 0x65c0b145fb8d32 0xeec242845e926b 0xd8419249378aca 0x1b414849398442))) (q (q (w 0xf642e186689277 0x19a6118832c8b87 0xcba49ec0d108a9 0x16cc2d3493f824a) (w 0x250e24785729283 0xe424a2c3510659 0xafc1c84947858a 0x252e24a85729293)) (q (w 0x144a4a6c48b0ae5 0x2e449a494f8a76 0x120c0dc8134926b 0x254e279813492a3) (w 0x185a4aac12508e9 0x1b142fc49578d3e 0xe2a4acc13b0c36 0x199c1ec495b835a))))) (q (q (q (q (w 0x257609383308ccf 0x142240cc8190c31 0x1b5c30c487990f2 0xcc405883188c33) (w 0x14242a7851292bf 0xcba4b0c1af0976 0x2c440e83310556 0x21fa40ec567001e)) (q (w 0x20341c6496383be 0x17362e6861a92cb 0xa3a4b3c1250285 0x18e4494496980da) (w 0x3dc18c496b8ca2 0x25be078831892db 0xc244b8c62b0275 0x1d2184c2e303fe))) (q (q (w 0x17442fe45e18bc2 0x17de36b85f68ba3 0x1a8a2fec5370b2d 0x6bc28446a39196) (w 0xb2c31380749197 0xb5c16780888597 0x25ce08983268c4f 0x186a4bac23110fd)) (q (w 0x157c229461b916a 0xcc24bbc30f116b 0xb8418749798436 0x16fa4bec1ff12f7) (w 0x114a4bfc10f0216 0x20844b949818ab6 0xe1e1a982e9070e 0xf4a4c1c4b908a5)))) (q (q (q (w 0x261624a852300b6 0x166c4c3c6a30a25 0x15624c4c55d0b37 0x14224c5c421011e) (w 0x163c48f498d8d26 0x260c4808598931f 0xcbc15588b69323 0x134c23048b78662)) (q (w 0x265617083289327 0xc324cbc52f0b49 0x144a4ccc13b0c56 0x9224abc92712ae) (w 0x16d42b9499b83fe 0x2086410838a933b 0xf624cfc49101f9 0x13042cc43d98cd6))) (q (q (w 0x268642484528cd7 0xb4c1cd49a3861a 0x11dc21c84ec934b 0x172c33f49a788ea) (w 0x6bc23785cb8a06 0x16c1eb467f8226 0x175a1ebc4950a46 0x16c12845d78daa)) (q (w 0x34406b81bc9353 0x1b642db80009357 0x19c0e1817c8b6f 0x26be2bd85ae935b) (w 0xa224d8c2e30621 0x11ca4d9c20904ca 0x26de08389b589c2 0x74e31681d30b31))))))) (q (q (q (q (q (q (w 0x136a316c7130111 0x51226dc4df07be 0x15ac19844df824a 0x26ee16c88b09373) (w 0x26f61bb83750111 0x74a4dfc0310205 0x109c22941d38af6 0x270e09084729383)) (q (w 0xa3a225c44b0a29 0x90a4e2c06b0422 0xefa30dc30f0c36 0x139c3e343bf8756) (w 0x27261708928938f 0xd161a585670689 0x1d21a5c6bb0bc9 0x16e432d45e58c92))) (q (q (w 0x272e2bd85988c93 0x273603d80790701 0x6f42ef86d90c15 0x7fc39941bd80ea) (w 0x163c1338346939f 0x18b24e9c2f913a3 0x1024146462d8f86 0x22d418649d5880e)) (q (w 0x275e094832e916b 0xd1a4ecc4e108e1 0x9941a349db8b1e 0x1b2e37686ca93bb) (w 0x22e24efc127065d 0x1bb432048b9813e 0x191a4f0c6290c83 0x2f40bb46478cb2)))) (q (q (q (w 0x16ee2dd800093c7 0xb1c1b6c5e506d9 0xadc2d58553031a 0x17b22f2c5ad0aa6) (w 0x464486c001121a 0xd2e1a5807493cb 0x279e213811308dd 0x24720cdc4190335)) (q (w 0xeb41e2491d82e2 0x14361d8850c878b 0x152a2a6c41b0a99 0xebc21f441b8836) (w 0x13b620c84ec887f 0x4aa11bc047046d 0x114096412b808a 0x108e20a8422825b))) (q (q (w 0x4622a5c2f511ad 0xf408d4119807a 0xf0e02083c28237 0x14a028c03b00a1) (w 0xe941dc40538076 0x10c61d484308773 0x23fa116c03f0459 0xbd446c48ff85d2)) (q (w 0x23d617c88f491b3 0xcba496c5451259 0x11fc4f349e985f2 0x211601d884493cf) (w 0x23ea452c8c11149 0x103c33148fb85f2 0x25fe01e897e8cc7 0x230a40ec0111039))))) (q (q (q (q (w 0x120c4b048c19182 0x171e2e380009187 0x22e0c5c10001 0x178c03a40018b8a) (w 0x177e2ef80748b8b 0x2ba03ac5e700e9 0x19b421840af8bd6 0x127e343849e8863)) (q (w 0x14922f1c6b70a49 0x1ad429245e78d72 0x17ae36685608a4b 0x1582336c6cf0ac1) (w 0x1b442b046878da6 0x127e376849e8ac3 0x1aba292c6ed0a49 0x1b1436146af8d8a))) (q (q (w 0x179e36285e68d6b 0x190a341c6990d05 0x1b8405746438dc2 0x178e37085e2815f) (w 0x19b22f5c6e10bd5 0x1964312466d8dae 0x187632c861c8c4b 0x17722efc6d90bbd)) (q (w 0x1b6c2dd45dd8db6 0x196636d86648b77 0x17ba32fc6d50cbd 0x1b5430845ef8daa) (w 0x170635d85c08c23 0x1d2000c68d0001 0x192c2ec40758d1a 0x184e32586128bb3)))) (q (q (q (w 0x522e3c64b0b8d 0xeac00a43b18762 0xf761ee80148757 0x521d7c3af0029) (w 0xeb400a43a38746 0xf9e1f38014875b 0x52325c7190029 0x1e2400a46658fb6)) (q (w 0x1a663b980148d1b 0x5235bc75b0029 0x1e7400a46b98fc6 0x1b0e3e680148d77) (w 0x52362c7af0029 0x1f9c00a46cd8e82 0x4600883ec802b 0xfb2004c00907d9))) (q (q (w 0x1c741f640138026 0x10441d383c287db 0x199639186648787 0xe8a1e2c4170789) (w 0x1241d643a38e36 0x192e01c864a875b 0x1a321f6c72307d9 0x1c0c34c468d8e0e)) (q (w 0x1ade37f86b68d33 0x1f7a35cc72b0d71 0x1c2c35d46cf8e4e 0x1b0e38b86c28d77) (w 0x1b32362c70f0d89 0x1cbc00a46cd8df6 0x1b46005881c802b 0x99c369c0110d85)))))) (q (q (q (q (q (w 0x99c00487d104ca 0xbc03746d58fa2 0x11961d58464805f 0xf9a36bc0110d9d) (w 0xc041a6415f82be 0x16441f3815f0db3 0x1b6e170832682bf 0x57c370c2ff0699)) (q (w 0xd120afc4a50b22 0x1bb645f808902ae 0x10dc08e815d0175 0xb5c376411d8602) (w 0x154052415d859e 0x55c1bd834480ab 0xb9417385bc8e33 0xc0417f83e68e3b))) (q (q (w 0x12ae2c884aa8e47 0xc34393c8030c6d 0x4236dc2e10db6 0x4a3a0c30113a2) (w 0xe623adc26513b6 0x48c4f4477385a6 0x1e261b783990c4e 0x16fa3cec56508c1)) (q (w 0xc923d7c7750ee2 0xc623e6c2e90442 0x1f6e07e86cf05ea 0x3c17b8217062d) (w 0x122c3fa47db8fb6 0xe0403c82da8fbf 0x1e61ce83a10546 0x1f6c3d143818b66)))) (q (q (q (w 0x1f8e497813a8fb7 0x161422984c307b1 0xce419d849d0ab6 0xba42e3897f04ae) (w 0x25fa19cc10b0196 0x142422b840f074a 0xc9224ec0cb0976 0x1f3424e87e7843a)) (q (w 0x202c326881f05d2 0x4d432a86970c9e 0x17dc09d804f009a 0x32c15d83910ca2) (w 0x14d413c449d835a 0x12d433381fb04b2 0xc942af84530986 0x32c4bf85bd0442))) (q (q (w 0x1f043de810b0576 0x42c17587e68217 0x188c326881f093a 0x13401d864f1016) (w 0x17dc09a813b009e 0x6b415d83910ca2 0x256a085c35b0196 0x1e0c174835312d6)) (q (w 0x160c2d642598216 0x1934261c863096b 0xaec1a983890a6b 0x96439a873b0fcf) (w 0x207625d816a84b3 0x18440e492f80be 0x21141138324903b 0x43c497881d0672))))) (q (q (q (q (w 0x202c2fb81350276 0x194440f86410c0a 0x32c0d6864d0c9e 0x1ccc174835312b6) (w 0x1db43ba87010ee2 0xe22113c2590ece 0xba41a9825992d6 0x1d543f3874c8673)) (q (w 0x1cea113c2270e9e 0xce615d84830672 0xce619c84830e69 0x89c19c84830e65) (w 0x17b40ea85ba844f 0x11cc08d843b075e 0x5a427084eb0156 0x1eb43db84bb0a06))) (q (q (w 0x216a40ec1070e1a 0x4ec026881d0976 0x193c30280cb026a 0x195434b86510bee) (w 0x120c15d81ad0722 0x1e043b587390ea6 0x2632113c7db044e 0x7ec4ab481d8bee)) (q (w 0x20ae29d882a925f 0x1f344b0c21d12fd 0x134174881f064a 0x95c2df498d809e) (w 0x87402f881684af 0xc943e689d182d6 0x17cc2fa881f0c0a 0x23743c249eb85d2)))) (q (q (q (w 0x237c3b749ed8f26 0x1ee446e87aa91bf 0x89c4f688df1056 0x1fb41a9898c844f) (w 0x4d408987c70fc2 0x193432885f70276 0xaec06581ad0722 0x1d8c0dc838691bf)) (q (w 0x11ec24588df0eaa 0x1e43ea43878576 0x1eec1c087c891bf 0x1e603c8756931b) (w 0x12ec4f6c4e70cfd 0x1e424588df084e 0x2744194407988f6 0x27ac40f860506c2))) (q (q (w 0x44c09a85f30bea 0x122c3fc84bb035e 0x1cb43f287f10196 0x2634174847b0eca) (w 0x1f5421389ec86c3 0x16cc3ab84bb0916 0x1e623d836100f2 0x1e21b0c22112c1)) (q (w 0x16f203cc7db070e 0x10842e2881701aa 0xc9c1928115043a 0x12ec0d981170a12) (w 0x1cfc23d848b0e92 0x181433d87430df2 0x1f3432a86970c9e 0xaec1c4864d103e)))))))) (q (q (q (q (q (q (q (w 0x1cf206ac35305d2 0x1cec39880d50702 0x89c3ed80790e96 0x1edc25d89c080f3) (w 0xe44327880b0916 0x32c23d82bb035a 0x3541c087aa81ab 0x1e43dc87390ea6)) (q (w 0x254203cc2270fb6 0x19443c885f70226 0x1e0c1a9895b0916 0x1e1206ac74f0196) (w 0x1cd43c080d50702 0x89c3ed80790f26 0x356245877a80f3 0x256c326881f12e6))) (q (q (w 0x45639982e906a6 0x1df408a83810edd 0x1e43b6876b0e9a 0x4c36b4079844e) (w 0x16242c58547022b 0xc9208bc5a30b4e 0x4435b422786c2 0x25ac1c743878026)) (q (w 0xba41a981b9058a 0x4c00887be8daf 0x16242c585470f9b 0x1ffa46fc5a30b4e) (w 0xe3c326895b9046 0x25ae1ad82c512c3 0x274636b8755035a 0x27ae00980110d99)))) (q (q (q (w 0x169c2c4858b0a8e 0x218c2d649ed8b46 0xb1442c891693df 0x274439d83530b06) (w 0x27c624589c693a3 0x23fa4f9c48b0ff1 0x89e1b182e9044e 0x1bec1a984830939)) (q (w 0x1e438387130dfe 0xe2203cc3210fb6 0x190c327449d8576 0x1bfe15d8389067a) (w 0x1c1e0dc82c5071d 0x25823edc2e91251 0x1e0c15d81b906b6 0x21dc08c49618dae))) (q (q (w 0x139c27280ab02a2 0x23fc2d786ff0316 0x193440f88630b06 0xaec17483530712) (w 0x21de0b287350e76 0x21da4fac1ed062d 0x202203cc07912c2 0x241c25f821d04ba)) (q (w 0x1a5c0a6814f064a 0x195437f881f0c82 0xce40d985830c9a 0x1be43a18731093a) (w 0x1b5c39a87470e7e 0x1e400b82e906a6 0x1cec19c810a8dff 0x1bfc3aa87830f8a))))) (q (q (q (q (w 0x5f4016831e8217 0x1f9c3bf833981e6 0x1bfc19c87968dff 0x2203cc0790216) (w 0x169c2c4858b0a8e 0x6e41c7410b8b46 0x1bfe20f88808673 0x1f9e17b80e10631)) (q (w 0x1b3243bc10b13d9 0x5f24b0c54b0fce 0x1cdc4b0806b01e6 0x6e44b549618dae) (w 0x237e08588de93db 0x25844f6c9ed0e75 0x5203cc07913a2 0x207c3ed496185ea))) (q (q (w 0xc340a489e28fb7 0x193c3208803067a 0x160c16289170c9a 0xe2248bc35305c2) (w 0x200c32789d1858a 0x245c39880d7061a 0x245e1a982e10e8e 0x193c4f1c1b90715)) (q (w 0x1c1a4fbc30d1006 0x1b5c48b47078a6a 0x245e068830c8daf 0x27e632788031081) (w 0x1f0c46f49fb893a 0x1e436b89ec91bf 0x1b5e3a2887680f3 0xac20580110201)))) (q (q (q (w 0xcf40a4817702f2 0x168c2bc85890b16 0x21542d648778b4e 0x27f6110832513db) (w 0xba4494858313d9 0x42c00986d293db 0x169c2a385450fa2 0xc5a369c5a30b16)) (q (w 0x159c36983a1050a 0x1aea4ffc5a70b46 0x151c2c580130022 0x25042d1810b0a8a) (w 0x28063cc88970f42 0x1b0a4f6c36313d9 0x280e00980110012 0x1aea502c94d0fa9))) (q (q (w 0x281e00980110012 0x45a504c42b08a5 0x91208bc7eb0216 0x6dc09d4a0b809a) (w 0x13ac4404a0d809e 0x1c9c1874a0f89ca 0x1f3600487cc8e4f 0x1eec2d988df1319)) (q (w 0x1e603c832113da 0x114a4c6c48b0ae9 0x147a4a9c9e712a6 0x173c4a94a11844a) (w 0x18a4318867b0bf6 0x254e08984270906 0x1e603c89ed0f91 0x169410a86d10d99)))))) (q (q (q (q (q (w 0x1cd418b820d0632 0x1ad42a9852f0a76 0xb1417885ad0de6 0xc5a509c5b30e7a) (w 0xcc4155823703be 0x1a0c4848107065e 0xd5c5094a158dea 0x1cec2d9873d0b06)) (q (w 0x14bc2d34a138e72 0xb144ff8734942f 0x1afc2a94a19857a 0x28762898a1b8d3e) (w 0xbc450c8a1713ea 0x85c0078962942f 0x258e18c83170062 0x1ce439b8a13142d))) (q (q (w 0x200c4e7890e9427 0xd5c16283890c9e 0x224250bc5b30e7a 0xf62448c58306ae) (w 0x253250cc4af096e 0x3644044a1f942e 0x15641fb825b018a 0x161c13d82790622)) (q (w 0x189431986bf0b0a 0x1a74353869f0d96 0x1cd415e853b0a26 0x1d0c37c873f0dae) (w 0x1d244e7842705c6 0x1cec5098a17143e 0x1b5e42c838e87ef 0x6e4509c58306ae)))) (q (q (q (w 0xbc418b4a17858a 0x28863758388943f 0x3f2511c2c51121 0x287a512c00f000e) (w 0x257c43f4a2783da 0x28a62c188ea92bf 0xfda515c2ab046d 0x12ec2294a2d942e)) (q (w 0x1b0a517c4830196 0x1a5c3634a3181c2 0x4a427684709467 0x122c2b2858b0253) (w 0xf0410d85a50662 0x144c28d851d0a5e 0x1bbc379869f0d5e 0x49c0ef86c2946b))) (q (q (w 0x12d41a8885f065a 0xc640f68031146a 0x28d617885b3143e 0x1f542738a150b55) (w 0x120c2c182f1146a 0xfdc51687ab112e 0x1e0a50ac5b300f2 0x17d42a5869f129e)) (q (w 0x41c09389510f7e 0x28d60ef8236945b 0xcbc51bc3310556 0x2f40188a2d1473) (w 0xbc450f831903da 0x17ca516c5b30f76 0x25442378a3b8cf6 0x90a51ec4270906))))) (q (q (q (q (w 0xd4410d838f1032 0x28f4083832f0662 0x287c18c81ed017a 0x28ba40cc1b905e2) (w 0xb1440c4a3f9016 0x290634b85029033 0x28b43e389c71031 0x28543d487bb0f2e)) (q (w 0x20662d9807907ee 0x4c00480110d89 0x2c40964a158f66 0xcb4198819d145b) (w 0x29160fd85129487 0xe42503c7a1140d 0xd5c4754a478372 0x237c4b14a498b06))) (q (q (w 0x2534389c2f10e26 0x258e51187a90f2e 0x1eac1c0c9ff0701 0x24d40bc4a4b8f2a) (w 0x3c0ef80fd0662 0xc42a482170816 0x287c18c85890b16 0x293617885a70b46)) (q (w 0x258c52589ff93fe 0x293e34f85129497 0x122c3d288eb0dde 0x14bc2bc835103f6) (w 0x1dfc2d385a3073a 0x292c3cc8a010ae6 0x206640c807912c6 0x258e33a88110a29)))) (q (q (q (w 0x20e4401864f148d 0x25664ac899a9403 0x292e1ae835f0b89 0x18ba528c1f911a9) (w 0xc3c28d8a538d5e 0x295632f871d0786 0x200c2d6855d061d 0xe3c326864f10c6)) (q (w 0x1340278a551496 0x34423481ff12b2 0x1f043de8711058a 0x186a52bc4830372) (w 0x296638e85bd043e 0x193452dc8630b61 0x292c52fc38f14bb 0x2564026804f14b2))) (q (q (w 0x4340dc82c503fe 0x295c4e387c7147a 0x1c443de87c10906 0x43606882c51402) (w 0x144c2d58531141d 0x14541da822312b3 0x218c2fd8811141a 0x186c31486310c5e)) (q (w 0x1c5406881ff061e 0x120c2d987cf0f96 0x11d2500c2e30b06 0xed44ac41298252) (w 0x18bc43188110a2a 0xb1c0ff830f0c52 0x160c1718a01056e 0x1c543e587cf0f76))))))) (q (q (q (q (q (q (w 0x4362d980d1021a 0x23524acc89d0715 0xb1406881b903fe 0xf401d81369403) (w 0xe1e004838694af 0x256641c835712b1 0xe74314835113dd 0x15e417181ff061e)) (q (w 0x34436985a311be 0x1f445014a59821a 0x298608383349407 0x298e2d3852f0aa5) (w 0x298a532c94f0f01 0xc4c531c62f0d6a 0xfdc068810d03fe 0xaf41d0878494cf))) (q (q (w 0x43452c8a670562 0x189a086c3f71402 0xdde1d0839d06ee 0x24f21fbc1a70269) (w 0x18cc2e7830f0abe 0x280628a86a70d4a 0x43603c810d1031 0x1f4a40cc535071d)) (q (w 0xee250bc5b3142e 0x45c52646498c92 0x29363e28747142e 0xc2a08ac0090229) (w 0x20541854a59913a 0x1e3c0fc853b14cf 0xb8c50b87a3022e 0x1d1c3da8a4d0f46)))) (q (q (q (w 0x43603c810d0f8a 0x20da50bc86f0aa5 0xd9c2d7406980d2 0x29a62988552949b) (w 0x29ae21484af08a5 0x2562536c5310a25 0x109c3434a6f8372 0x295433346878b06)) (q (w 0x145453683b5076e 0x173c408868714d6 0xc3c318862f0c66 0x1fc43f2872d03fe) (w 0x1fdc24182e301a2 0x1a1e3e487a70e96 0x257a538c2e3122d 0xd4442f495f85e2))) (q (q (w 0x242425a810714e7 0x29d6273867b10c6 0x1e4a53bc0e10029 0x54289820d0a76) (w 0xc6437780310d3e 0xd4409384b5143e 0x29e6178832d0662 0x14e42108365141d)) (q (w 0x144c2ab84b50b56 0x1a7c35e86f314da 0x147435588230d5e 0x1f943968a790436) (w 0x29da53cc5830fe2 0x29de18c81df0062 0x19bc5178765143e 0x1fe44af842714ea))))) (q (q (q (q (w 0x120c178872f14f2 0x230a4afca270e96 0x1bbc37a869f0d2e 0x540708765096a) (w 0x7b410a820d06a2 0x1f5c50f83190732 0xac415e82c50f26 0x230e178874b12be)) (q (w 0x1fda4afca330aad 0x1ee43e486871186 0xe8203cc079021a 0x80c1888a630562) (w 0x1d9c17185b301a2 0x1c0c3bb85b306ee 0x1a1e0688a6e821b 0x1dba461c3570969))) (q (q (w 0x1a62086c10d0d0e 0x1a1e00480130022 0x4363bc810d0e65 0x77c01880e10d31) (w 0xcc43a68a1f0632 0x11bc28181070976 0x139c37a86830d2e 0x28ce17884271492)) (q (w 0x10a4531c5390ccd 0x75c2f5851314da 0xdf4149822d03ba 0xcb41988613033a) (w 0xf0c10d86610cbe 0x1a7c357851b0a3a 0x1dd446186ef0de6 0x160c3b783210ee2)))) (q (q (q (w 0x6e42418a330eda 0xbc43b685b30ede 0x1dec0dc8a3283bb 0x1de42b9847b0916) (w 0x27fc08687690e66 0x1da43bc873303ba 0x2562086c76d021a 0x218c46141dd81a2)) (q (w 0xd4c309c38b0c9a 0x44c2738a3c93ff 0x28f610a831e9467 0x19b43784a6f81e6) (w 0x23fc31a895094eb 0x27fe0dc89fe94f3 0x29ee39985b30ede 0x1ddc18689e110ed))) (q (q (w 0x1ccc3bc876901a2 0x35608980d490ef 0x3542398425145d 0x173c3bd85af09c2) (w 0x18c4083811310c6 0x1d3418686db0c52 0x1ccc3b480d110ee 0xd8c3bc8a7b05d2)) (q (w 0x29ec3b783810b06 0x3563b6810d0ed6 0x1cca1c0c7770d0d 0x43406a876b13fe) (w 0x1e603c876d0efa 0x29b428c83b50cb1 0x160c1b285ac81ab 0x160c2758a4c821b)))))) (q (q (q (q (q (w 0x1b6e1d486ca8d0f 0x16ba43bc4130b55 0x46a0c2c183030a 0x139424f490d921a) (w 0x46a24fc429095e 0x17ec09d49e189ce 0xea41d2845493ff 0x29ee1a885ac949b)) (q (w 0xfe622983f908a9 0x29f620f84b70a01 0x29fe20784130a0d 0xa74121850f0aa5) (w 0xec42b64a81856e 0x103c2ab43b1875e 0xf401d81389507 0x2a1e2578502950b))) (q (q (w 0x1b6e36d82e90f59 0x1b32544c3570939 0xe2a545c0e101e6 0x162c4f54a8d8366) (w 0x292a4f5c7450b12 0x2a460fe8a8f8b7a 0x1782549c1f10a25 0x281a54ac36b06d2)) (q (w 0x1e1254bc5470a8a 0x6ac09d46d38da6 0x162c5014a99809e 0x244f54a9b8b12) (w 0x27ae2c585890e8a 0x274208ac7eb0229 0x4400a4a9d86ae 0x2a7e3f980130012)))) (q (q (q (w 0x171c21580c108a9 0x14e4298850f07b2 0x35429c86589543 0x80412440d594da) (w 0xd841934249809a 0x77c1964361864a 0x2a9620785509547 0x2a9e1d483a508a1)) (q (w 0x16b2554c2f70d89 0xbdc3664aab86c6 0xad41ae8388955b 0x196454a85ac955f) (w 0x2ace10d832c9563 0xcf249cc2e91271 0x15f4423417f82fe 0x2ad617785ea908f))) (q (q (w 0x2ade07980e10d9d 0x5fe1aa817f0715 0x6060c0818b0a05 0x62e371867308ad) (w 0x20ca1aac14f093d 0x120c4c148338972 0x2aee4de839c9573 0x154c55ec23b0a39)) (q (w 0x2b060f68512957f 0x8345184ac3943e 0xbc450f83190062 0x1b8c3508ac29463) (w 0x25ca561c4b90b2a 0xd8c1748a2910aa 0x11bc0988502958b 0x12e421384e71306))))) (q (q (q (q (w 0x10840db88868263 0x11fc4e048878906 0x2b26178831a958f 0x120c25c818b0b29) (w 0x228623f88a08317 0x2b2e3a980f30d89 0x2b363a787e70d19 0x19ec33986970261)) (q (w 0x165436e86e30dce 0x1402567c47f0972 0x21bc2ab488f911e 0x2b4e341863c95a3) (w 0xc2a522c5431489 0x14dc0ff85970cee 0x165c439855095ab 0x2b6627385aa95af))) (q (q (w 0x2b6e40886e50b2d 0x2ada522ca450a86 0xbc418c8a1f041a 0x2b7e2fb869295bb) (w 0x2b8625388730aa5 0x1a8435a8abf0a25 0x1b7437186e51046 0x15ec55fc5370b2a)) (q (w 0x21be437855095c7 0x172e24185cb13cd 0x16ea572c56908c5 0x4ea175c2eb05da) (w 0x18ea063c04d018e 0x2b1c4f942ed8d5e 0x2ba6291877c95cf 0x27ce09a811313e5)))) (q (q (q (w 0x2d407f82f10f72 0x1d2c0d78165017a 0x27ca575c6790ba2 0x120c33c85d1035e) (w 0x1a444058ae693e7 0x2bbe10d851c95db 0x174409a81070662 0x19bc33c8aeb1046)) (q (w 0x12ec241844115ce 0x2bae3a580bd035e 0x29b438e87fd0ccd 0x1ff620f81ff061e) (w 0xbc45648a3710bd 0x31c08387fd0f4e 0x18cc2e88811026a 0x1fe457386790cea))) (q (q (w 0x2bac57685090916 0x1f9439685230efa 0x120c065812f0fe2 0x2b9a3fec4bb035e) (w 0x1ee425d80cb13e6 0x17a41e147fd8ffa 0x2a64089810f0bd3 0x17441ac851f026a)) (q (w 0x89433786791046 0x147c52086b093e7 0x11d423983c109c2 0x157c3fc8883044a) (w 0x27cc5178ac7084a 0x1cb4291877d044a 0x12ec3fe84830fe2 0x140a441c0cb035e))))))))) (q (q (q (q (q (q (q (q (w 0x17ec34b8135136e 0x16ec0f880d493e7 0xedc28d83c30cba 0x14e42988808946f) (w 0x1454288820103e2 0x27cc35886a5146e 0x10a421584270ff2 0x1fc43f2872d084a)) (q (w 0x8f428e4a418906 0x86c4dc4a998a2a 0xf041e2851f08e6 0x12c54c83b3079e) (w 0x19bc411872f083a 0x142409d86751022 0x19e42e88135020e 0x19cc349850309c2))) (q (q (w 0x12ec0658a41145e 0x220c3dc81af0906 0x28da3fecae90ffa 0x28bc5358ac70856) (w 0x208c405869f08ae 0x120c065868f0d22 0x88c2f448838976 0x28024dcc51d0a36)) (q (w 0x197c3334a0183fe 0x86c4a24a2f8786 0x239617c88e4946f 0x1474520c6af0ca5) (w 0xcc41a8821b071e 0xe3a54cc2f110be 0xc407e4a419482 0x2ba6107889a95cf)))) (q (q (q (w 0x2bae170835b064d 0x279a576c1e504dd 0x5641a44ad395a6 0xbfc4ee4af18602) (w 0x2bce102830e93bb 0x1f8a576c2a715d9 0x33446a83910036 0x2bd632e83c28fc7)) (q (w 0x1e12425c4871095 0x1ad43294a319462 0x25960d1896495ef 0x5140a181c30205) (w 0x1ea42be87b88207 0x2bee26787cc95f3 0x15ca57ec49108c5 0x285c56c4aff8922))) (q (q (w 0x2c0e515885e9603 0x2bea582c1af0269 0x25d257dc7c30992 0xbb428e497585ea) (w 0x4d2583c2250652 0x2bea51dc46f1476 0x2bee2d085a70b12 0x9623e6c5890f99)) (q (w 0x18a212cc2c506b6 0x3445004b098d96 0x2c2e40189169403 0x1e5a586c5b31299) (w 0x2c3e05e80d111e6 0x2c460e382d90741 0x26f40df88b10735 0x412458cb111576))))) (q (q (q (q (w 0x1f3207fc0ff000a 0x169c2d084cd09aa 0x148c3b641058f86 0x7fc18b87968f9b) (w 0x2b6255dc51303da 0x125446e4b138ab6 0x145416f89f4962b 0x19d440f88110652)) (q (w 0x237c25684510cde 0x894089882b0f06 0x2c5e5008797084e 0x287c45081ed12c5) (w 0x1e5c58b87a9161e 0x1cec24085b31402 0x228658687c7162a 0x168408286d101f9))) (q (q (w 0x19d44088abb0a5e 0xbc42568031158e 0x2c3c38988f3143e 0x8e43e2873b0f8e) (w 0x1b462d98b0d162a 0xca456382df1079 0x1acc355863f1016 0x1e0c46f84ad0a3a)) (q (w 0x1ea411281131056 0x1f1c3e2873b0da2 0x1b462d98b0d162a 0x1c7433384e30b55) (w 0x20441878a6d0aba 0x19e433a88630c66 0x1c443de87c10cde 0x1cec0688b0d0f8e)))) (q (q (q (w 0xaf458044e3962a 0x168c3c1852f0af2 0x2b1c25688df0b4e 0x1e5c0ff80d109c6) (w 0x22841db83b50da2 0x1cec58687c70b66 0x23143e687c5162a 0x1aa6354851a89c7)) (q (w 0x138c368c49111b9 0x1c4e4a5873a89c7 0x1e5a43ec87d0d91 0x144c0f681ff143e) (w 0x6e443e85529143 0x1c4c27187bb058a 0x26e44f986b092c7 0x271c27384eb0916))) (q (q (w 0x220c2ab85030842 0x15943aa84830196 0x168408287c5095a 0x1ef43e08afb0b4e) (w 0x258c29782c50e22 0x21f427187bb0372 0x138c3dd82c50372 0x1d564058452820b)) (q (w 0x1e0a082c1050e25 0x13242d1471391be 0xb8441d48838b16 0xe4444e830c9077) (w 0x155a46fc1b301ae 0x254c48b49638d52 0x15c255dc2e101a2 0x4143b68afb8a46)))))) (q (q (q (q (q (w 0x11bc2ad88ea820b 0x193433d8863161f 0x144a58bc48113c6 0x157c2374b1983fe) (w 0x2c6e089848112e6 0x21ae112886b1221 0x13fc2ab4b1d86b6 0x203435a8b1f871e)) (q (w 0x2c8648886f70de6 0x1604591ca750b55 0x107c196888105be 0x29a410d846b0842) (w 0x1ad428e851b0aae 0x108437f446b8d5e 0x24561de89148dff 0x15ac17e82fb0f7e))) (q (q (w 0x208c28e821b065a 0x160437f85570d7a 0x11ac3798ad90afe 0x2c841a8835f06ba) (w 0x1db41628b1d0f52 0x12043e2873b0a46 0x1f043e389c708fa 0x11ae23d87110f7a)) (q (w 0x1f14590c3bd08bd 0x1efc39d84a10906 0xbec092812908e2 0xcb4199856b05fa) (w 0x258c28e83c10436 0x120c39d412988f6 0x11dc42581250f8a 0xf0428d4b2588f6)))) (q (q (q (w 0x4a416287cc964f 0x16ac2bf85810dfe 0x218c5938b2509c2 0x1c443de87c11046) (w 0xd6c3d4835d06be 0x1bc42d5412986a2 0x1bfc4dc85810d5a 0xb142ab8a690842)) (q (w 0x2c9427085230eda 0x11a438887bd0f82 0x1bfc2c085aa9653 0xb144b18a6909ea) (w 0x148c356876d0de2 0x1af459483c1164e 0x1c443de87c10252 0xd6c3d4835d06be))) (q (q (w 0xe3c27f89628253 0x1acc3b6880d058a 0x2ca61e08b270a46 0x203435a82c5163d) (w 0x148c37b86f30eda 0x2ca459284e10b62 0x2c962648460963f 0x15d42358129163d)) (q (w 0x4a627187bb08f6 0x3bc23180290285 0x208c35e85568053 0x8944b5851d09fe) (w 0x1ea4291876d058a 0x1eec23d85750252 0x15742d6412989c6 0x18fc378892908d7))))) (q (q (q (q (w 0x89428e86b30d5a 0x15d4291876d12d7 0x2c7e27187bb06b6 0xc62594c5391101) (w 0xb145104b2b81d2 0x13e452089b89443 0xe3a520c2c50842 0x208c40689b90376)) (q (w 0x29042ab86bd0d92 0x139c16287110f82 0x2202520c5b109d6 0x28845204b2d8b02) (w 0x283a510c4e30f76 0x29062d685b10afe 0x1f32597c43308bd 0x155a3e6c5751442))) (q (q (w 0x1a5c35a8507070a 0x141a510c6f50de6 0x10840dd82c912be 0x160459488a092bf) (w 0x1afc2d5869f0afe 0x1ef43e085571442 0xb141ae835f0e22 0x288627187bb12be)) (q (w 0x86c2f582df0659 0x1abc4dc851d085a 0x16042d586ef0de6 0x15fc29888709653) (w 0x257c5108b290dfe 0x4a438887bd0f82 0xd7c1a88b1f0f52 0x1db416287cd06ba)))) (q (q (q (w 0x138c3dd85750a46 0x258c53486fe92bf 0x197c41183c30d7a 0xd741af8a4b1372) (w 0x14c45314a21858a 0x21f643e855694c7 0x139451081bb0842 0x1db4162895f09ce)) (q (w 0x1f042ba87cd0a46 0x138c3dd87110f7a 0xd7415c838e8f9b 0x27c64f887cc92bf) (w 0x1e5a128caef04a1 0x4ec08380d110be 0x124439d87c50272 0x1db4128804b092a))) (q (q (w 0xd6c15882c50f52 0x208c2d8855706a2 0x1ad42e8868f10c6 0x946283869b0d2a) (w 0x2cb2236c42708d9 0x2b641ae8b1f8afe 0x218c48481111222 0x1c443de87c10cf6)) (q (w 0x125439d841f0842 0x122c3e384910f8a 0xd7c2bf88809653 0x25e2596c91115b2) (w 0x15fc336851d05be 0x1ea408381111102 0x1a0c35789e71212 0x2cb437a86f30de2))))))) (q (q (q (q (q (q (w 0x109c38887bd0f82 0x1a3c4af8503095e 0x1f1c3e28b290c9a 0x125424584910e76) (w 0x9461288421083e 0xd7415c8ad10b61 0x6e424a873a8f7b 0x138c3dd89f104a2)) (q (w 0x4143e6856f0252 0xe3c57b8554820b 0x94616483908253 0x18a271c4910f89) (w 0x16c2031c5df0bb6 0xcc41a8810710a6 0x19c428145db865a 0x15ac0d089d68ce3))) (q (q (w 0x11de23b8475134e 0x18e434186f1161d 0x1bc42d847cd8c7a 0x25e62bf85ac90a7) (w 0x2c409549a78dfe 0x27c623a8471033e 0x218c360857b0bc9 0x1f04450869d0d42)) (q (w 0x14dc291876d0e22 0x2b4619081050f92 0x1672587c2c50aa5 0x21942d54b298d46) (w 0x1db4596c5371142 0x1f242bd85750a46 0x91a598c47b020a 0x13bc5984ab39566)))) (q (q (q (w 0x148c450876c89df 0x13bc2ce86e30d42 0x11ec2ba81050f92 0x13be08287c90a6e) (w 0xcc415581a106f9 0x21cc5874b3188e6 0x148c3b685370b2e 0x15d408287c915a2)) (q (w 0x125408287c90af6 0x1486430852095a3 0x2282430c8e7094d 0xe44327869f0a6e) (w 0x6e4291876d058a 0x4143e48ad10e76 0x2cce401830a961f 0x229a587cb0f1319))) (q (q (w 0x1d543484b358916 0x218c36085e48eab 0x14dc450869d0d42 0x1c443e08b350eda) (w 0x4143e4857b0642 0x1b72388c7c7161e 0x124423047c193de 0x1f242bd8ad89143)) (q (w 0x4c427149ef820a 0x1bd440586830d2e 0x4143e489ef0dde 0x1c44568873b09de) (w 0x2cb2271c5230aea 0x271c08287c90af6 0x138c3b6871108d2 0x13be36f859889c7))))) (q (q (q (q (w 0x1b7e21380d11305 0x1c4621384b91321 0x1db24c1c8c90f89 0xd7c44049c79192) (w 0xb9c2dd49ef86ba 0x2c3e0ff824295a3 0x7fc28c890315b5 0x245c2ad89a09207)) (q (w 0x23f606888fd0b32 0x1b8c31986731169 0x23f606888fd0dd2 0x2c6240ec81d0275) (w 0x2fc18649a18a6e 0x17842e285bb0e3a 0x6b44b88312965b 0xb1449249718192))) (q (q (w 0xc2a59bc35b04b2 0x93211dc3250476 0x1cea126c21b03da 0x2cd43e34b399152) (w 0x1aac41785968f8f 0x15ec29b82250a3a 0x138c3d481050f92 0x2ce659c876d09c7)) (q (w 0xe2259dc0eb08cd 0x2034319863f0476 0xb8412c423b85c2 0x285e50b85ac84b3) (w 0x16ea59ec2eb0651 0x13b259fc0c1019e 0x27c40cf84610942 0x10cc243884b10ea)))) (q (q (q (w 0x16bc446850293e3 0x120c25c8502911b 0xbdc3df4b418372 0xf0423a47bf85ea) (w 0xca428f8b43820e 0x26825a2c81f1046 0x2ca44d04b478d3e 0x67c0954b498a6e)) (q (w 0x67e11e81368257 0x886110821d0b7d 0x4e42ac86b50bf1 0x271a11ec1b7058e) (w 0x233455c49c789c6 0x2336417880b0972 0x260a351c6a3094d 0x138c3b68b390906))) (q (q (w 0x23f625c88fc9307 0x2d2e219848708c1 0x1f1a0ebc1d70615 0x260c4e387c50262) (w 0x19ec271876d1672 0x1a5c37186730dba 0x1f242bd85970dce 0x4143e48537020a)) (q (w 0x138e00e8844820b 0x141a3b6c5d1026d 0x2223e3c091011a 0x16f24c1c1c7037e) (w 0x30c18649c783ee 0x2d3614b851c9673 0x140c04a818d0b89 0x236a5a7c2990a12)))))) (q (q (q (q (q (w 0x118422f80bd0766 0x2d46091814491b7 0xee62db865b0771 0x16de22f83b30a29) (w 0x21d232dc98711a1 0xcca4c3c1250912 0x15fc3654b538246 0x140a218c6670862)) (q (w 0x11525aac4b309ca 0x11562878aa10852 0x7fc17380bf061d 0x2d5e4c085948a1f) (w 0xec20cfc19f0651 0x4400483ed0606 0xaac0f543038026 0x164454f4b598552))) (q (q (w 0x63c48c4b5b8b1a 0xe1e3af83869233 0x25723afc2f30691 0x15ec335495d85fa) (w 0x35c06487468cd7 0x2d7e17d83ac96bb 0x960a080250289 0x218c2a884f50b55)) (q (w 0x2d8637286b50dba 0x16fa5b1c1970259 0xe1419d81d9052a 0x149437f42958376) (w 0x148c02d8252870b 0x149623d88a684a7 0x16fe3a3847d0e91 0x16fc24184810fe9)))) (q (q (q (w 0x2c4e589846e8b7f 0x1ac435686830de2 0x14725b2c4e70a3a 0x2da636e8b679046) (w 0x234233fc4bb0cfd 0x6bc2774b6b905e 0x2da42ca4b6d8982 0x2b3e29b8ace96df)) (q (w 0x1d8427384c11119 0x2f43884b718fee 0x2dd659a874896e7 0x2dbe29b857b16dd) (w 0x1a5c2ca854f0a01 0x2b6437786f5105e 0x140a5bbc57b09ce 0x13ac2d747558eaa))) (q (q (w 0x2dee54a85e116f3 0x2db25bec5370a25 0x9ba5b6c57b09ce 0xeaa5bfc52b0552) (w 0x2e06230845f01ca 0x2e0e3e985b30fed 0x2e161cc82af1305 0x24425c3cb350f49)) (q (w 0x41c378832f06a2 0x2e2628e8b650d5a 0x2df25c5c9830731 0x2d5a351c5370d46) (w 0x1a9435085cf0dc6 0x1e3a5c6c53716fa 0x176a5c7c7d3057e 0x109c2738b890436))))) (q (q (q (q (w 0x2e2620183be8bb7 0x2dce23e8b731591 0x168a5c8c4c10e61 0x82c5654b93895a) (w 0x1d4c3f383170632 0x2e5e109831e972b 0x1e3a3afc58d0ebd 0x14dc5704b9995ba)) (q (w 0x2e761f584d89737 0x19fa5cfc3631451 0x3cc5cb467f884e 0x22b617a88ac9743) (w 0x2dc63b081af16e1 0x15ec5d1c6f115b1 0x82c1098aac974b 0x285a556c31f0632))) (q (q (w 0x1d525d3c57b0a6e 0x16b23aac1b30976 0x1bbc56c4ba986ba 0x21cc2ca4bab8bd6) (w 0x21ce29b84b90aa6 0x2eb637782df0bd5 0x2bbe196882315dd 0x1bb40cb898f04dd)) (q (w 0x2e2c16982d90112 0xcbc19682330462 0x2d8a16cc2f906de 0x2cd435c40b98172) (w 0x19a617d86688ddb 0x263e29b8adb16f9 0x2d8e02280470661 0xcca354c6a90aa1)))) (q (q (q (w 0xcb25d7c045008e 0x5ea0cec331033a 0x49c23c4bb182b2 0x2dac3774bb38876) (w 0x2ed647384b496d7 0xe6c1ce82d11305 0x22c62d988b085a3 0x11c24a7c203129d)) (q (w 0x2ee61968bb78ad6 0xbe448f80b9065d 0x8cc1bc832c923f 0x2d8c43f4bbb85f2) (w 0xdbc2c6891e90ff 0x253c4578550923f 0x18cc34d48af8a76 0x11560fb8454977b))) (q (q (w 0x2efe29d82b30aa5 0x2f0627384e5145d 0x1b0428d8bbf0bd1 0x1a7435084211046) (w 0xcb22f4c94f115e 0x16925e1c36f05f2 0x174409a491b9236 0x2f1e24188fc978b)) (q (w 0x2c121c2c54f0709 0x16825e4c1130902 0x99c1a64bcb8a8a 0x12c05e8142979b) (w 0x1c9c1944bcf820e 0x90a393c2e101a2 0xf0c28d4bd1858a 0x8da5eac66117a7)))))))) (q (q (q (q (q (q (q (w 0x171c5ea4bd783ca 0x1241e24bd58856 0xbe202802e878b 0x2d6a202c2f30f7d) (w 0x37c08e47bf8b1e 0x2a2e0748a8a823b 0x127a55bc0f7156d 0x161c1aa449f8b02)) (q (w 0x1b7e24186de86ab 0x1d6a45bcb63116d 0x1c043d7475b85fe 0x2d6e11c80788f5f) (w 0xee24bac00f12e9 0x11f438843b9874a 0x2f062098bc08e23 0x283a460c8b31181))) (q (q (w 0xfc1104a0f8826 0x1bfe20786fe8443 0x4c233fc4830cfd 0x139c58b413188fa) (w 0x2d3e53f8b4e962f 0xe1211ec4210479 0x21dc5584385881e 0x179643b85e49563)) (q (w 0x2b62429c4e710a5 0x15ec2cc86dd10c6 0x344ba4bd98972 0x2f061d38bc092eb) (w 0x176a11ec04f0479 0x103c4d345db88fa 0x12ae0ad84aa934f 0x8944be8a530a3d)))) (q (q (q (w 0x2f6e31f86a694a7 0xcaa127c09b049d 0x24a231ac1390c6a 0x85400a4bdd920a) (w 0x2e8400a4bdf841a 0x16f25f0c7e7115a 0x1e025f1c1fd03de 0x46a5f2c76b148a)) (q (w 0x270a1a5c34b0be2 0x14a44ed45f18876 0x270e13182888a53 0x276e070820d0d89) (w 0x2f9e26884cb1429 0x25da370c58f0dc1 0x20bc5ab4be99016 0x13c09c4b579016))) (q (q (w 0xbd45544beb836e 0x2fb60ad81789553 0x2b2a5f7cbc10a35 0x2fc618f831705ea) (w 0x15642c285870cc5 0x1894360856104f6 0x1a9c3508811084e 0x15cc2458a650f6e)) (q (w 0x1ea416f81ed0f5a 0xaf429d801705e6 0x8543c082130ed6 0x5943f38bf11552) (w 0x1ee457c8be484f7 0x854179827b0b66 0x1f9c5f88aa90426 0x286c532427b82ca))))) (q (q (q (q (w 0x1e0429d82bd03da 0x1dac5f880f313b6 0x1f9c13d8319172a 0x16cc2d1427b82ca) (w 0x2aa401a8afc8b0b 0x3dc5f883190ad6 0x59413d87b510da 0x189627285aa84f7)) (q (w 0xadc50746638b02 0x30450449db858e 0x2bcc22a830e9437 0x1c8c478445581a2) (w 0x1c72478c15b0b22 0x133c50a4a6581a6 0xbcc18c4b958992 0x2fce1b1832497cb))) (q (q (w 0x2fd62d084070b45 0x23525fbc89d1075 0x117a0d6c0c9035a 0x24a21ddc3bb09a2) (w 0x24425edc2e117b6 0x15b228cc51910ca 0xeec009850b0b1e 0x3400388f105fe)) (q (w 0x210e106884297f3 0x2fee2a385450025 0x23c42c684d30b4a 0x14b25fec00d000e) (w 0xdfc5ac82ad050e 0x1b842c7819911f6 0x19c00988bf0a16 0x1c47882ff00da)))) (q (q (q (w 0x25ca5ffc265001a 0x121c5fc4c0185c2 0x15ec4754c038866 0x301e1628768980b) (w 0x1ba431989890615 0x11640be459d8b3a 0x28c1e283cf08b6 0x22e4051c089013a)) (q (w 0x300c006828916b2 0xd1c5ff834d0332 0x15a417f82650aca 0xf3a22cc49117f2) (w 0xa8c051445b878a 0xe22051c4911172 0x219458c45698ca2 0x2df2432c7a71222))) (q (q (w 0x30144c4c6ef0d3e 0x16b2432c8651813 0x1fe44c4c57b1312 0x2dba432c1ed10ca) (w 0xd444324c0b844a 0x1164051828d0a5e 0xd1c1a6819917fe 0x300c5fc856504ca)) (q (w 0x3417f884317fa 0x30243be40a38922 0x7b41a880a30ef6 0x9941a388c908b2) (w 0x300c2488bf90aca 0x1df2051c2ff17fa 0x163443d44598d46 0xa242978ac09087)))))) (q (q (q (q (q (w 0xb544744865851a 0x1d6a43dc00d1366 0x1c478806d17fe 0x293c32748e9801a) (w 0x222c4e44ac193a2 0x3142dd488b924e 0x15342964aa7954e 0x1c47884d50026)) (q (w 0xbfc1a382a303c6 0x23a4146858d051e 0x16342d28265001a 0xa96152854c8547) (w 0x283a445c35b1115 0x14b4045801307de 0x88c2bc857f11f6 0x218c28e85ad0b62))) (q (q (w 0x1f9439681e31046 0x5743eb888b0f72 0x8343d382090efa 0xac4006800711e2) (w 0x99414781ed051a 0x19341c448fb91d2 0xac40ae87d711f6 0x3413288e9051a)) (q (w 0x16ac1e089d891f7 0x2fe641188630a36 0x222c3dc894511f5 0x1e9c3be87d7054a) (w 0x824158815d0546 0xa340f681df041a 0x99447482ff051e 0x7fc50e42a3801a)))) (q (q (q (w 0x1e9c17f8316854b 0x5e2445c2b1054a 0x22e43df88fb880e 0x21ec0ab8345069a) (w 0xbfc142888b0efa 0x23a41518bfb0a5e 0x1c00688f104ca 0x25162da894a9117)) (q (w 0x14bc3eb82c50549 0x8343d389b30efa 0x994474888b0512 0x1c47882a317f6) (w 0x204458c4bfd801a 0x1d2c068897d0c5e 0x2f6c58c4bff8f72 0x2ffc0e2839906a2))) (q (q (w 0x2ff45e187b90a5e 0x1df40ef820d0f4e 0x1fdc44589b30512 0x99447482a317f6) (w 0x28c006800711e2 0x1b8c35088648547 0xd444ee85790b2e 0x4d2432c2651582)) (q (w 0x19cc4bb462b8c56 0x165437486e30c66 0x222e06884b90906 0x2b062bd885913a1) (w 0x20ec189844f0f69 0x16762ce8903102a 0xa240f582a105b9 0x1d6c1a88ac083d7))))) (q (q (q (q (w 0xa8c006800711e2 0xb761588ba68543 0xd44132883b8512 0x263c2ae830a9207) (w 0x2df43b486a70c66 0x240e48181ed041a 0x21ec3ad82a30542 0x23a413286e102ae)) (q (w 0x3400388f10026 0xd444c482a28543 0x3400388f10eb6 0x5740ff879897b7) (w 0x2f6c5fec1ed0512 0x23a4132800d0542 0x26225edc2ff11ae 0x1dbc0ae828903da))) (q (q (w 0xd4415182a117b6 0x1b840ab887b0eb6 0x3400388f10026 0x255a150c8e904ca) (w 0x16723adc7950a6e 0x28c158875b0a6e 0x894413459d8546 0x219441487aa8eb7)) (q (w 0xa8c2ce828d0a5e 0x2e9a2cec26511d2 0x7fc3ca886586b6 0x23a42ce8bfd058a) (w 0x235c151800d04ca 0x7b422c459d85fe 0x1dac1ad82dd0512 0xd140ab887b0ede)))) (q (q (q (w 0xa8c2c9826511d2 0x26cc48142dd8b3a 0x255e44e880e91e3 0x23a4151859d1205) (w 0x55c47d490385ba 0x240c104887b051e 0x167416e88f11172 0xa8c006826511d2)) (q (w 0x77c5c242098542 0x23a4006815d0512 0x16408042dd84ca 0x22fc0e380a502fa) (w 0x1004106841b05ba 0x574146828913aa 0x994474800f0412 0xf84051800d000e))) (q (q (w 0xdbc16e40a58542 0x26240f6883a82bb 0x82647482650546 0xd4417f8aa30511) (w 0x99447480a50412 0xac429b8a1c85bb 0x49409e845a8b3b 0x27c0be810113d2)) (q (w 0x2e242038401013a 0x3c0f6828f03d6 0xd444ee856305fe 0xf8420d815d0412) (w 0x21ec15082dd0146 0x1c47480a50e32 0xa8c16e859d04ca 0x27e0c48134813b))))))) (q (q (q (q (q (q (w 0x27617f88d70139 0x2961c4883111a1 0x4f60ce8bbb0111 0x1fe20aec41f1481) (w 0x1a7c4a7419d966a 0x14ec2a986bf03d7 0x22b43d387930413 0x2c4445f82d0851f)) (q (w 0xabc2c7841a8543 0x2e2c1178269068e 0x1bba117c2ff001a 0x107c457426983d6) (w 0x8bc1a882691482 0xa3c15882c10566 0x1fc439688ad0f4e 0x1fcc04e87930fca))) (q (q (w 0x9a615f8208845f 0x2743c983830fae 0xa3e45687a70fe6 0x8be147822f0fad) (w 0xb844a782031025 0x13342a485a4851f 0xabe04e858d0026 0x3c4648b35087d)) (q (w 0x74445c824e85bb 0x148c1eb810102fa 0xe0c0068007001e 0x117c2b788c6849f) (w 0xd1c1a68157049e 0x15b40f381e303d2 0x102c201840105ba 0xf7c5fa84d50b4a)))) (q (q (q (w 0x93e2c688ad05fe 0x142c2b683eb05b9 0x93c15782ff0b1a 0xab6156854c849f) (w 0x1fbc2ed88c90fd5 0x152216ec2ff166a 0xe0c16e837f13ba 0x21c04283e507b6)) (q (w 0x1fba127c24f0b1a 0x1e3216ec5db166a 0x28541bf828f13ba 0x21c3d087eb05ba) (w 0xe0c17f83e5010a 0x14b41568346851f 0xa3c157850b04da 0x169426984d5099a))) (q (q (w 0x163445682ff049e 0x16cc150424f845e 0x344089876c851f 0x1cf402586a7171e) (w 0x253c104847b0922 0x10041e6898507a2 0x1e1426a85a50806 0x232421f42a18a46)) (q (w 0xabc1f5850b0ada 0x3c1e287d50542 0x1e6404e858d05fe 0x3414787ab115a) (w 0x576431815c8543 0x82434e88af0582 0x2d6429781ed0a26 0xab41bf852d0526))))) (q (q (q (q (w 0x1b841a3815706a2 0x163417f850b04da 0x9b63e587cf0e2a 0x218c2f4836b1481) (w 0x82434e82c10566 0x9b415783ef129e 0x1e143d582a108d2 0x1f2c3e78715013a)) (q (w 0x3414788ad0f32 0x1a74159815c84db 0xd444a78209115e 0x8c409e86690116) (w 0x2743c282ff04da 0x1e643e587cf0e2a 0x4f6456800d051e 0xb4c1a6816f0741))) (q (q (w 0x16842d1854904ca 0xf6c1f287d10b66 0x8bc2c6824f027a 0x7e413c413d85fe) (w 0xd6c192415d8576 0x16c459416f85c2 0x8c60ff8244845f 0x93e17c858d068d)) (q (w 0x23ca136c8c70fd5 0x199213cca1f15ce 0x23ca147c20d042a 0xba45f9429381ee) (w 0xab6112832a8543 0x1712157c1bb0b91 0x6a4028c0510bae 0xbcc59542dd811a)))) (q (q (q (w 0xf3629c83d88657 0x6428984e50b8e 0xc4c48282e505ce 0x7fc4cd8a690616) (w 0x218c3ec871f081a 0x193c34f88030c9a 0x194c35a86510c32 0x155a1efc2c50712)) (q (w 0x24443e440b95ee 0x12642cc4091811a 0x1afc431882f0b56 0x166220dc57b0d7a) (w 0x2034417839109fa 0x16ac24cc6f70dde 0x220420d855709ca 0x1f6438f840d0122))) (q (q (w 0x14f42bd835f06ba 0x1262048cae10a66 0x10344408625058a 0xd7c1ae87d90e3e) (w 0x2b84299853d0af6 0x2aca20dc421058a 0x106c2ab86c90c3a 0xbe41a882c50122)) (q (w 0x2cdc3d98357020a 0x106e2a0815c8123 0x12662d0852f1631 0x93c27ecbd70659) (w 0x41417c80910fe6 0x8e4043835106ae 0xe22048cb370f66 0x1262127c92513f2)))))) (q (q (q (q (q (w 0x41432787bf0d3e 0x1fcc1ed88910712 0x24604882c51582 0xb844b9863910a5) (w 0x1fcc48f81048933 0x14ce3f78c051452 0x14f6096800f046d 0x21c0428bc311ca)) (q (w 0x1fac22a8b188ac7 0x1c7c20685730922 0x158c3e182e30fb2 0x1bbc319880b0d3e) (w 0x12643d985330dee 0x4bc04887d10472 0x1d12048c7ef0902 0x122c04884999296))) (q (q (w 0x14f419640918ae6 0x11a40438085065e 0xcca299c239025e 0xbec17e812d046e) (w 0x21c04284690a66 0x4bc04883510472 0xbee24587ee8123 0x1faa048c5730122)) (q (w 0x122c24887ef1576 0x12642b980910f66 0x14ce074831e8123 0x1faa29ec9010b29) (w 0x122c24887ef0bb6 0x1e842b9856385e2 0x5cc1d0459d8122 0x1fcc3df82db0b46)))) (q (q (q (w 0x1f9c5d28319051e 0xe1c427889b05e6 0x2b1433f89e7020a 0x1f41f283db09ce) (w 0x1fbc11c83e3010e 0x15cc248848b0fd6 0x16743d980910f42 0x1e8203ec94b0e8a)) (q (w 0x2c6a048c0910ac6 0xce4326881f0cf6 0xd6c24a874502e7 0xb1404887b309ce) (w 0x25343f7807d0fa2 0x7b44c7407d8ae6 0xb6e2bd83170123 0x158e03e85b30fe6))) (q (q (w 0x1f0a2cec0ed063d 0x158e2b182f313da 0x287a2f4c2f312d9 0x1fcc370c57b0122) (w 0x158c3d9807d0b66 0x1c6616288648ac7 0x89428e86ad0ad1 0x1f4416287b306b6)) (q (w 0x139c3aa45698ac6 0x16fc1c3876d884e 0x37407087eb0fde 0xa3c05e80e51766) (w 0x15a41788a1f0632 0xf8c1f2841907b6 0xa3e2b187d1082e 0x16341a6891d0b49))))) (q (q (q (w 0x7840ef832d06fa 0x287c18c8031042e 0x1524043808505e2 0x1eca042c3e507b6) (w 0x8e429d8085125e 0x1e342b187d1058a 0x15ec0484085851e 0x1b8443287b28123)) (q (w 0x1f4416280850fe6 0x7fc35140858ac6 0xf6e04287a1051f 0xd1a1f1c057028d) (w 0x4142c682f909fa 0x1f441ef835106ae 0x21c1ed87f30b66 0x2143d0807d0472))) (q (q (w 0x21e3e38880810b 0x1fcc2d98b370fa1 0x1f404287b307b6 0x21607488f280fb) (w 0x24221edca650625 0x7141cc43df89ce 0x13f6035817a87cb 0x164c0dc85b50931)) (w 0x20341c544998706 0x12642d685638dee 0x4998af6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,1134996176338190460),(18,972865490711134341),(20,7969952822022146015365),(23,108312365498509),(40,193132549882357630730099539972),(41,1188972292932182020),(42,62870636635070970534658181),(49,1582216129874555527191914881269764),(52,584378428267149782079415623825),(58,14942214005766452543494),(60,66498742336053757865033852),(62,1695785),(66,100617461932185),(67,3925075450285218736056908815689326626875711494),(72,1351805),(78,927844339186688157),(79,84628054283725385901482004),(81,7859240819739455676573),(82,562985691710357549),(87,126033542186047456325828627),(92,117658147291287),(99,84628054184646193965113349),(106,118790096264288498558189604),(127,954862087519273109),(129,4381525415372725074774249677324420),(130,1523770),(133,9445872497405120061573),(134,25636069423),(138,1053962173800874068),(139,9445872497405522714708),(140,10256777031044749778962),(141,10256777044239291965458),(142,959369535638675603),(148,3984857043629741834272),(149,1004402782663532690),(150,963857191877664914),(152,106398091230326383329320985),(158,842266049990860924),(174,90673421260580225223573545),(175,8154447271713762754692),(183,1396151622304178214),(185,28412966787180675398500377),(191,96725650673923516201844767),(192,1585317652275126295),(194,210014908456991),(197,37783433354946640403963924),(205,1826971),(206,138549807513686),(207,51513264129248584031846933647941877780),(214,2398315446753187569689),(222,1582186419313723367543556622385158),(230,105563922071704),(233,20737663068),(235,1387137825644011555),(238,3136239258945552908313),(245,27984830509),(260,3557163053),(272,1582191373794258791636246970105860),(275,6287740115727599337909132443385860),(278,10846928735012546469922),(279,1044953874698674329),(280,1333094629511577608),(283,95668787273890),(285,15975173135896802664489),(286,3984893059230138023953),(292,1333091880732401669),(294,1044931881914916901),(295,2398355981899418411049),(296,175926222782481),(297,96768365985945),(299,106179065807071620372715647736749119029252),(300,35737819324457),(308,4362510381),(310,15570952276),(316,7822243745500931227794),(317,869294795788623926),(327,8389042217),(329,117110270763165),(330,234973840050218156577256988285099744626166611094585348),(336,170428262178854),(337,7600900826617349382268),(338,59377185062953),(342,1396149973036638230),(343,123615543040430598565117958),(357,1582186420220897410657437207363590),(360,77378853383193828546289798),(364,62266800995639601359200390),(365,12148162685),(366,193138292870337147372077891588),(373,14499438109751106387972),(374,2941239),(381,14564319318),(385,619040749846845863079555023028),(388,217895280525605781154371371016),(405,102816485187737),(412,1441187619047604249),(418,104466155389082),(421,1744480360882367976155257424183302),(426,1860036679587815453),(428,24025423919),(432,51509167028041400470556865141441429508),(438,1582186424452580546205703156662278),(443,77378853383189980524052614),(448,1053962173263708200),(450,68623869959221617696857326177248067590),(451,1053962173263609884),(465,89070240825411),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,9224173766658688598148),(476,25390246427773483714920452),(477,972894631594926237),(479,116561924366468),(481,21878194247),(482,1753287),(486,15053034114786534211650),(491,114362364010649),(492,15053020595190753755202),(493,983017480915911201266231123974),(494,923326993851793540),(495,1540279456911499286),(497,972865490711117957),(498,869299193499590809),(499,986377388634980484),(500,1058434982672908420),(502,128657491853447),(507,10330573015088665640980),(508,12544182333624451440660),(514,99517815881786),(517,21542600752),(525,90672277562447655231373353),(529,14027423888),(536,562212939585236645683277424204355721379858),(543,981902380739747986),(549,1603328202158407701),(554,462835196501314579508794221970742669680646),(556,138549739716644),(557,972895181216448648),(562,544758000333823975430472908932),(565,25636094003),(566,12617996333166656921670),(571,7969961827025397670038),(588,113807842615358),(590,1441187619047579689),(591,227055258738714),(595,25502392428),(597,8191345281055680061597),(602,25636094011),(607,1585315452513681437),(609,27716468795),(621,138553297895580),(623,7969961814378463568008),(625,23576599340355015929888777),(630,14967062686),(631,4612235509265148346400),(638,8117346601489736564869),(646,15705333922),(647,1387137825039917075),(652,486436593075732516),(656,25703268390),(658,1384537),(660,1067482317055287474),(665,99516809453721),(666,21542453307),(670,1535796200598241372),(677,12148121763),(678,1958062),(688,233104653041714),(689,210560839303200),(699,139103791751321),(706,139104999932097),(717,563017030879117348),(718,99516809420933),(731,13135072691160773967908),(732,14352044320389790793794),(733,14499438098204019703812),(734,14647012050793696116740),(735,117661972496473),(736,14794586003383372529668),(737,14794766178158820032578),(738,14610172612439680614406),(739,15089733908562725355524),(740,15089787958356128956422),(741,28413151353713248679755801),(742,3481897),(743,3514709),(744,3547417),(747,3252489),(748,3350793),(749,100617260032085),(750,3219725),(751,14351918195407746891782),(752,14462598659850004201478),(753,1878068122071425066),(754,7748791629340074425058552451506182),(755,1914096919090389034),(756,117110539198621),(757,229256362344498),(759,3252503),(760,999917878961709203),(763,3449113),(765,3514649),(766,25502392442),(767,3219739),(770,3416349),(772,3547421),(776,3252519),(777,35738289135648),(780,3449129),(781,16020112000496532172603412),(782,3547433),(783,3219755),(785,3416365),(786,25636585563),(787,7600927850414807957638),(789,11400484171913575448596),(790,837765198806908986),(793,3547445),(794,217896187293743957622208512008),(796,3449143),(799,3547447),(800,3383611),(801,3416379),(803,3547451),(804,262470492258846274375257702404),(805,89070240825351),(811,176479804309566),(812,14499618272979467206722),(813,68726724861988),(815,3252551),(817,3129435),(818,113810326306948),(819,14610298737421724516418),(820,104465886945443),(821,25502392349),(822,231455385600050),(824,1535779156154581024),(825,3449173),(827,3121461),(829,3383639),(831,3468379745757912342553),(833,3514711),(835,25636069407),(838,774708206148550700),(843,3514721),(844,756693807639068712),(847,3416421),(848,3449189),(849,1024036),(852,7248412742),(854,3449191),(855,3481959),(858,3481969),(859,729668911339962396),(860,963859390498111574),(861,810737003167514676),(865,864780198695960640),(866,819744202422255670),(869,227057339088946),(870,729666712316706840),(871,954852191243370580),(872,16980287681),(873,9445872497404179644460),(874,65893984305373307922112576),(875,549474892828246048),(876,1126002722589589651),(877,1860086709849972795),(879,12544348967910376906777),(885,3137857),(886,761197407266439254),(895,32039854998548797636984838),(899,292768064599302169),(904,563017029469773844),(905,9445872497403776942124),(908,68723839262761),(910,14647012061241271173124),(913,986391134744920196),(915,25691703047370651400871958),(928,65894058146394448495747219),(938,28413003770751811152224276),(941,23958315049),(943,1139515171880214682),(950,3247018816874068811796),(953,869299193298362528),(964,510089633756279616533794332806),(974,1130524467246309524),(983,415961757322706005379592093700),(990,51682415747119),(991,138002401026172),(992,25569476670),(995,1585318751786639369),(998,11474298200596664533014),(1005,1860020734924349481),(1007,119311239397460),(1009,26598766346968594762637317),(1011,12147990675),(1021,175926223028269),(1022,9298208420038216753177),(1023,24025423913),(1024,99517749108905),(1025,3416373),(1026,208915598770235),(1027,3449141),(1028,2150158270771006118228631549427716),(1029,3416405),(1030,3547457),(1031,169328482099220),(1032,3481957),(1034,20737523748),(1035,25942680003081725013854013281011702741382419578886),(1036,292768064599359520),(1037,94569275629715),(1038,27808540838399007952896008),(1039,3383607),(1040,170978420703264),(1041,3383655),(1042,2941285),(1043,2924582),(1044,59377319223332),(1045,3691356201),(1046,17181614233),(1047,3416445),(1048,3121473),(1049,4612235504315533869081),(1050,209461327675424),(1051,71335257271255916770336908),(1052,169328750534676),(1054,12148162581),(1055,169328347856941),(1056,1387137825644060713),(1057,1153060607123480733),(1058,23575750763100529028571140),(1059,1711436583582261277),(1060,2793781),(1061,122060220833990),(1062,1724914395571945504),(1063,3449175),(1064,3137879),(1066,3137847),(1067,1139548160517644445),(1068,21542944830),(1069,1585317652275585056),(1070,1139534964633067698),(1071,104465887043734),(1072,25703719020),(1073,3383679),(1074,68723839262768),(1075,1441187619047604253),(1076,12986931214640713572381),(1077,47832917008425),(1078,14295670931),(1079,25703579728),(1080,67077457821744),(1081,68727664713776),(1082,972895731307823254),(1083,25636585551),(1084,1445706063827042336),(1087,7896030720147173081234),(1088,2150158270771006118235229424582662),(1089,140754468692181),(1090,1720442134173540407),(1091,1585335794015608849),(1092,1126029113553207459),(1093,37783433354946639397421081),(1094,4501428942933544386592),(1095,549490837760442448),(1097,17181253785),(1098,959366236701114504),(1099,1157524068602740788),(1100,954858789118541908),(1101,12550840484),(1102,2629941),(1103,12147957907),(1104,120960574963860),(1105,1900697),(1106,8560262144282265190532),(1107,1769641),(1108,1384601),(1109,12148048035),(1110,12148088995),(1111,5369143341),(1112,76472159018479008374562950),(1114,102770058275972434868215828),(1115,7600882814967484694672),(1116,927846538478362758),(1117,869295345141858454),(1118,869295345141883030),(1119,7600927858112328761478),(1120,8560262136582059917444),(1121,25636118587),(1122,16980443329),(1123,1900757),(1124,1745065),(1125,12986922207441122992153),(1126,1878069769794691092),(1127,208915598884909),(1129,176475173322772),(1130,2398315446753187594260),(1132,99517413482644),(1133,8117540287063796391972),(1134,16980312257),(1135,3136239255646816829469),(1136,619032286222284303674125713542),(1137,1535756613347213332),(1138,106115422937238),(1139,3137917),(1141,210014908899390),(1142,9335025397028340605076),(1143,9335025397028340605081),(1145,12282405012),(1146,1126002723462176941),(1147,16980123817),(1148,9224214310602354712733),(1150,562998337637621785),(1151,170428262178838),(1154,210013029646387),(1155,1414164371814629418),(1157,202317387800593),(1158,1744450650320982405170890815881220),(1159,169328750534692),(1160,25636298814),(1161,990910679573217485),(1162,972894631594500229),(1163,1387155418031472665),(1164,7600855791170697257094),(1165,76473782525598534024257682),(1166,121506639339669),(1167,9335016377732713341080),(1168,1387155418031357977),(1169,57430876315712655801376914),(1170,35738289070128),(1171,1333095729492992036),(1172,1396149973036711977),(1173,968374537145335961),(1174,9335110950025413558412),(1176,1265547233580154912),(1177,217897094246408121622296969236),(1178,119859250946199),(1179,1130524467179200717),(1180,1396148323769245737),(1181,8707786537483153735837),(1182,102761941677051505598177305),(1183,968378385771675801),(1184,139104060408001),(1185,17181630617),(1186,16913006745),(1187,175926222856224),(1188,175926222888992),(1189,2097305),(1190,2097367),(1191,23891189805),(1192,10330559522981481201684),(1193,11400479697453019504660),(1194,7969961829224420925593),(1195,176475307679764),(1196,292766414929133588),(1197,27716411433),(1198,118209782268051),(1199,175926222905376),(1200,9297974263098257735804),(1201,5369282608),(1202,1950147153700044848),(1203,7969961814377993765000),(1204,8707786535833684967581),(1205,4161200169),(1206,117110136520861),(1207,117110136520857),(1208,26598766346961997491544072),(1209,11437373172956055093273),(1210,7896030721796641939608),(1211,841892317396766186440424194068),(1212,25636462654),(1213,1387138925356941332),(1214,1387138925356982292),(1215,1582191373794443236556237485244420),(1216,12544339963460102823956),(1217,7600927848764735201414),(1219,968391031162069145),(1221,202317387407369),(1222,1900759),(1223,8389607460),(1224,37783433282890696774795284),(1225,9335025395928627650708),(1226,1396146124611698710),(1227,139104999932013),(1228,26598323611591230288461832),(1229,1333094629981364232),(1230,16913203392),(1231,8006589573104699326596),(1232,195721458786345),(1233,27808540860944495759736852),(1234,1153027620231028905),(1235,945813393833641670783663325190),(1236,1044931881915957401),(1237,713079154663467799570886598672),(1238,8117346601489669456017),(1239,210015110283326),(1240,1387141124380196884),(1241,6899875012220888047756),(1242,972895731106103391),(1243,972895731105652759),(1244,108202034046793302115745798),(1245,7600927850414539522182),(1246,7600927858112060326022),(1247,7822230225905956069522),(1248,12544200349672563974164),(1249,6899875013320668119180),(1250,8707642418996274503813),(1251,119988322805680797674160132),(1252,1396149973036736553),(1253,25502392412),(1254,105015844192401),(1255,756688303839027224),(1256,175926223028265),(1257,1058450378587562157),(1258,995408229403304106),(1259,968378385771675807),(1260,972895731106496607),(1261,32040039443471536797065222),(1262,1126004372998037667),(1263,968378385771675795),(1264,10256817576635938299922),(1265,175926223028249),(1266,1744450644276205706123557501714436),(1267,12617996332616766644249),(1268,104466155495574),(1269,1139548708125474840),(1270,3959873577),(1271,2150158270771006118245676999639046),(1272,968391031162060952),(1273,8701688575051048747328949752897556),(1274,12148162597),(1275,2398355981899552464916),(1277,2398355981899552628777),(1278,4501284807401953157161),(1279,15827702749603867820040),(1280,3247009800328160026649),(1281,1053962173263904832),(1282,140750373961792),(1283,1053962173263806516),(1284,12544200349672429223955),(1285,10920657160113913798661),(1286,10330573020586223763473),(1287,32040039443471536595533830),(1288,196817279442985),(1289,35738087718944),(1290,1053962173263822902),(1291,67077457559600),(1292,15053020596840490975298),(1293,12544200349672429264915),(1294,7248150564),(1295,12282405028),(1296,1825629813591896169034146979643398),(1297,4362559529),(1298,954852741670437013),(1299,12282404901),(1300,210012559884347),(1301,105014636109986),(1302,963857191877664917),(1303,32039855021073394857205826),(1304,7084373982552615551020),(1305,3210116310531607568404),(1306,95668787273893),(1307,100617259835431),(1308,824256599619313814),(1309,232759326963785795111649198100),(1310,99517413359749),(1311,1878047779360841753),(1312,945809766871715386159043575814),(1313,7896030720147173081237),(1314,68727664386089),(1315,175926222913561),(1316,210012559908923),(1317,14610172622887255670790),(1318,1531272257522393108),(1319,27985281060),(1320,19647000139807061178581012),(1321,315282214042804244),(1322,982950385532922581099623792644),(1323,1261056275853246471),(1324,176475173437476),(1325,27716730942),(1326,21542715454),(1327,423374103261872160),(1328,855784546461073431),(1329,1783485381862867010),(1331,59377185079332),(1332,24696938544),(1333,1531273906991308820),(1334,23891632164),(1335,99517413433477),(1336,1387155418434150425),(1337,100617461874751),(1338,210564664672306),(1339,76169005158808874831290492),(1340,25692072009283068466741268),(1341,25637150842),(1342,1585318751787196493),(1343,193519952715808),(1344,13578136741677311057961),(1345,24696709168),(1346,1261056276323049479),(1347,12986931216290182504480),(1348,1441187618846253097),(1349,815240603533221912),(1350,175926223028253),(1351,1582191376817384974887467786223620),(1352,106179065928810646858612778957927484620806),(1353,195720317837347),(1354,14462598669197530759174),(1355,9335119974267568365620),(1356,6752323564977984503840),(1357,1139548708125802560),(1358,175926223003689),(1359,1135035763589218428),(1360,3791275061817783478329950221978200104230764548),(1362,24696946767),(1363,65305221540006800557070358328972984324),(1364,819754649997312054),(1365,210014908670007),(1366,815244451488366616),(1367,175926222905385),(1368,7748182558004378710765725481566214),(1370,1878068120326201379),(1371,815240603533221972),(1372,12544348966810663723028),(1374,196815870042149),(1375,68727664771113),(1377,6752323551237914853461),(1378,47832715681817),(1379,12544200349122673451028),(1380,100617461989524),(1381,55012803243485373355442204),(1382,6678496062888065990684),(1383,563017029469773849),(1384,118779396986073866154590212),(1385,11474298200046774444057),(1386,563017027187785769),(1387,68727664902224),(1388,25636585559),(1389,196271215165548),(1390,7822243745502072119380),(1391,2892057),(1393,8389361705),(1394,1022435876964696212),(1396,102816485318825),(1397,1396151622304178198),(1398,128654404575399),(1399,227061903319218),(1400,1126004372997906579),(1401,1387137825643855877),(1402,26307379271),(1403,3023169),(1404,1135009372893569078),(1405,2097321),(1406,117112082825364),(1407,2097365),(1408,67077457764400),(1409,6752323574880435191958),(1410,10330573013989154013204),(1411,30239925542934),(1412,169882734444594),(1413,1878047777414856729),(1414,16980304065),(1415,1333094629981364262),(1417,14094852755069610942486),(1418,16980123801),(1419,391848905870090262),(1420,195720317935657),(1421,103374594981762692249215001),(1422,47833118335017),(1423,304556826521888394964130463750),(1424,990910679573217413),(1425,67076518199346),(1426,9335038908376978964628),(1427,2932935),(1428,196271215050844),(1429,99517748977817),(1430,419240837358325359305714266051415610802180),(1431,990910679707459780),(1432,4381532852081343464872944732618902),(1433,229251731570724),(1434,1761449),(1435,4362526761),(1436,1387137825643929619),(1437,8117540287062857719961),(1438,973114565064546966433114931204),(1439,118780098020886115820675078),(1440,12987070829527696941081),(1441,972895731105456151),(1442,124829560837039677111681062),(1443,229256563433513),(1444,68725651185705),(1445,120960709206164),(1446,24025374767),(1447,980554899980744526055151501318),(1448,7969817686545936883848),(1449,855784545655709849),(1450,1585317102519320605),(1451,126035128867282862048190484),(1453,66498742336049359281422377),(1454,954846687443263509),(1455,896316943174353028),(1456,209465153257561),(1457,12282380423),(1458,48384350404630),(1459,3383334),(1460,3121190),(1461,25703718957),(1462,562998337771642905),(1463,8389361702),(1464,5111692153849486314960389098946585),(1465,55315034707383034153984085),(1466,92918933798936),(1467,563000536862482481),(1468,210014908694559),(1469,970660447716868197602820227078),(1470,23891779620),(1471,1022422130317680802),(1472,544758907139085341769740632196),(1473,1157541660788949056),(1475,98967388602420),(1478,4612100397977322160148),(1479,954868685662224433),(1480,702645113142878232),(1481,140754468946013),(1482,9335106465120168362038),(1483,99517144924293),(1484,7822243745500997779500),(1485,1024048),(1486,1058467422695686300),(1487,210012559859767),(1488,99517144998021),(1489,28186722391),(1492,210014908719151),(1493,67076048437298),(1494,210568490205266),(1495,12752183431),(1496,8117409651884117090444),(1498,25568985147),(1499,999917878962077875),(1500,67103352950434546010480806),(1501,102816619552937),(1502,2892085),(1503,24696447021),(1504,58280492236871),(1505,106115422937254),(1506,15975276702193544249364),(1507,68725181423641),(1508,10330568524683446263828),(1509,1153060609606901933),(1510,9224430485583491866778),(1511,972861633695227913),(1512,1333101226581344292),(1513,24027643990),(1514,886391063169774318940890120196),(1515,95668988608679),(1516,8389320789),(1518,14094708639879789994025),(1519,9297974259800998035580),(1520,1135006623242363004),(1521,119988322805682997972582406),(1522,12550840468),(1523,8634071639123922493494),(1524,1032535083446714748774889324564),(1525,10330573020586223779857),(1526,8117553783565672751244),(1527,196819695689804),(1528,6715430084532582662172),(1530,140754468946125),(1531,176475307679785),(1532,1860105407789940858),(1533,9335119974269313196195),(1536,11437373172956055117849),(1538,210015110225982),(1539,810740296265924657),(1541,68725651202089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296214,get4 s2296214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc2538aef0db9 0xd6c3d982f90ad3 0xf5a24cc49906a2 0xecc03e8777082a) (w 0x165c37186a10a22 0x12643e1857d0a6e 0x291c15c8b2c87af 0x103448583d70e8a)) (q (w 0x7dc10287d90e3e 0x1b9435a8633131e 0xb8c374880d02fe 0x14dc2cb86dd0c82) (w 0x1e8424c87c30afa 0x263c0f68ac882ff 0x19921ebc57b02fe 0x3c407280f912ea))) (q (q (w 0x1ddc20b84191096 0x2dcc3f7441580fa 0x7b420a87eb166a 0x1ddc0bf83d7131e) (w 0x26421ebc57b00fa 0x1dda20ac47f084e 0x1834103441780fa 0x76405680018002)) (q (w 0x2df428886cb0046 0xc1403e87d90e3e 0xcf437186a104e6 0x165c36e86410676) (w 0xd4c2be82e90a6e 0x105c0bf8ae90f86 0x2192056c3d70f66 0x1ecc056878d057e)))) (q (q (q (w 0x2cd420b40ad87ae 0xd8c50f87b282ff 0xbea103c89b0f86 0x1f0c2be820711d6) (w 0x1b7443185751136 0x105c2918537094e 0x63416542078122 0x2545a685ab0b5a)) (q (w 0x2b5c101882310c6 0x129c3518b9b0dba 0x1f438f840d0af6 0x81c3d08537015a) (w 0x2b600d884480fb 0x942103c8010a91 0x28bc28d42518376 0x105a17dc57f0b02))) (q (q (w 0x16cc2d043538a46 0x1fcc1a988c487af 0x102c1c7407d80fa 0x5fe0bf87ee86a7) (w 0x105c2918495045d 0x279c4288910845f 0x1036273835b0817 0x10660dc85631221)) (q (w 0x1f440bf822f0e8a 0xbe42ed447f80fa 0x1ecc1ab87c30933 0x5fc1178745081a) (w 0x9b423f807d0fa2 0x1f3203ec4170a46 0xbe4198417f89ce 0x9b61ab838a845f))))) (q (q (q (q (w 0x134c26484cf070d 0x13442658a9e881b 0x169220bc7f70eca 0xfcc283447f8b1a) (w 0x99c3c043f38a06 0x6841a4834505f2 0x163c1f5819b09da 0x1ed426987528a0f)) (q (w 0xe5419745978f72 0x74e0e9830a8c1b 0x2d605a82ff0d89 0x264229ec53d1571) (w 0x2542332c4b90906 0x241d846e181a2 0x1c7e03e89d30e82 0x58a3a0c19b08e5))) (q (q (w 0x58e0ba817d094a 0x22fa044c07d0111 0x1f447044a580fa 0x1dde03e88b68e8b) (w 0x26f23c6c07d1171 0x1f43c447a180fa 0x4e03e80128f13 0x42a313c07d0c4d)) (q (w 0x1f4008410b80fa 0x2603e80088023 0x260a1bbc07d06ed 0x1f423b47b380fa) (w 0xb6603e82d888ef 0x22c2181c07d0605 0x1f416847c380fa 0x1f3603e891885a3)))) (q (q (q (w 0xa8a051c07d0145 0x1f45fd42a380fa 0x1f6603e89ba8fa3 0x11c203ec07d0139) (w 0x12b4282409d8256 0x80c0ff87668257 0x1fbe2678a028fd7 0x291a22dc3b308b5)) (q (w 0x15141c047f3857e 0x133408a4813899a 0x11d241dc5a30a8a 0x14f2429c0450092) (w 0xef4233453d8972 0x21ee17e8b5e90cb 0xeee21984850775 0x5ec0c8809703a1))) (q (q (w 0x103420b487d82ee 0x11c5e1440d8882 0x135450a42d985b2 0x6cc4ac4417899a) (w 0x70e0e181469123 0xa52458c0590111 0x1640e142958352 0x73e03d81ce8387)) (q (w 0x1d9a459c4d31675 0xc0a409c74d1026 0x4436643038a8a 0x7240e08088916f) (w 0x1c7e1f6871e9173 0x22de0048013116d 0x2ea45fc0d70ea9 0x3e41d848d182b2)))))) (q (q (q (q (q (w 0x3dc47648d781ca 0x49c3a080ba91c3 0xa523a0c2fd0876 0x13ac4d748e9818a) (w 0x16ec2de85e11496 0xc4c05482e501b2 0x18cc36e88630616 0x15ec25c85990dd2)) (q (w 0x23ee15d8a5091e3 0x2a417280d9151d 0x22fe21388be8153 0x1bae54686eb1491) (w 0x227654e889d121d 0x140a480c58d0b41 0xa541c449038352 0xe240fe88e8852b))) (q (q (w 0x1f22474c90f1072 0xc2a484c7f91492 0x17121edcbe307b6 0x292a0d2c1a50362) (w 0x35c4e041b18586 0x3b41d849198976 0x1634479892f81ba 0xe424bac2f116c6)) (q (w 0xf7c3fb49838576 0xa9c11b43df8ff2 0x5da4c2c335068e 0x7941a34989899a) (w 0x10c45841e5866a 0x7960f289849163 0x222049c0930379 0xa9c5eb41bd935a)))) (q (q (q (w 0xbe41a3832d130b 0x200c4828840935b 0xe24326864f10c6 0x202c45a43898576) (w 0x28ac19748b59006 0x27ba4ddc2f9045e 0x11924dec57f0b02 0x84c3674465875e)) (q (w 0x183c11649ef8416 0x73c1be49f98b76 0x1efc3a241cf8326 0x15ac43d89548e8b) (w 0x28be2728a869457 0x18cc32388e90715 0x1712474c2e3101a 0x241438e8ba909d6))) (q (q (w 0xc34189801f0aba 0x218c302880302d6 0x224326864f0116 0xd441bd83790716) (w 0xbe40f2401f8366 0x13b40ca813e83cb 0x118423184a10792 0x21d4219813f88e6)) (q (w 0x1e742d243c9824a 0x26c3bb44a189a6 0x26e09281430282 0x26c0a1805710f5) (w 0x40a04dc12508ee 0xdec04488b1062e 0x3c003823503be 0x2d8c4dd822f065e))))) (q (q (q (q (w 0x2172081c2f9024a 0x8bc5b183b103ce 0x163417c81250866 0x79e54487908287) (w 0x10cc5158b31065d 0x6c41c84235824a 0x69655781a50716 0x6c61ed82e71671)) (q (w 0x1c943ee81a5834a 0xf6e319880d0fd2 0x1e92474c35711d1 0x12724ddc7971492) (w 0x692469c1f911a6 0x10fa528c80d0c66 0x10fe2b6834d0952 0x1fba254c18908dd))) (q (q (w 0x2d8c1d847ef8992 0x299617c858d00fa 0x1b5a23bc12508ed 0x5140d18959180e) (w 0x2f41e5858306ae 0x40c04d8477020a 0x22204dc575024a 0x23e44d683790386)) (q (w 0xbe45b1858d0387 0x1e442ed878e86f3 0x39c06d88d314ca 0xd4417c8379017a) (w 0x1e921bcc58d135a 0xde4469c7a30bb6 0x288c082437985f2 0x12ec00f89ac9447)))) (q (q (q (w 0x1fb439487e101ae 0x2d8c2c687630fea 0xfd44de401f85f2 0x155c4888ad90842) (w 0xf6c36486f70aa6 0x1f743f48761058a 0xbe400f85db0e4a 0x288c17c837911a6)) (q (w 0x1abc28d401f8136 0x7e24a801e8137 0xf04461809b0de5 0x26e0818477020a) (w 0x4142c18a751185 0x109c2ed82df05f2 0x7c3bc809b0ef6 0x7e24a899d092a))) (q (q (w 0xa406f81430469 0x26e09284330792 0x27420a1c0eb0941 0x26b41a8892514b2) (w 0x8d62c681ff058a 0x2d8c2c680eb0385 0x241418541c385f2 0x193432788631006)) (q (w 0x8d451143798716 0x147451b8910846b 0x26b21e4c82310c6 0xf24326838d06a2) (w 0x16340e187510366 0xf6e60387a505f2 0x14bc0a188670ea1 0xd5c37b8871101a))))))) (q (q (q (q (q (q (w 0xf6c08289bb0b06 0x8d43d28c0709ce 0x8d600f84950136 0x11fa1edc1ff1139) (w 0x4ae297854f0256 0x1544288841d08b5 0xdec1c688b10256 0x1d9c47a89ad06a2)) (q (w 0x1a7435e81b3129e 0xf243a6864d0d1e 0x139c17c858d0386 0x70e24a809b0ef6) (w 0x16ec130820514d9 0x76c116860f0c3e 0x253c217851d0536 0x1a7c2f586af0676))) (q (q (w 0x1bdc37786f30c8e 0x160c1ab82e31452 0x1dc419081c3020a 0x26c3bd87690e02) (w 0x16d400f8235092a 0x1f5200fc01f105a 0x1f4c08181c38bb6 0x76e00f849505f2)) (q (w 0x1bc421289b50b55 0x146c35586ad0bd6 0x8d609284770782 0x1f5414dc4271755) (w 0x160c1718495046a 0x1e643e981db0f76 0x247457241db803e 0x280c36a834d0a5a)))) (q (q (q (w 0x15341bd84c9099e 0xecc47a89ad0b4a 0x253c28a852f0f0a 0x16341e4869d0a26) (w 0x8d63b781ff05f2 0xecc23180bd0621 0x1a7c2f58515084a 0x16ac37b86ef0c66)) (q (w 0x8d43dd858305c6 0x139c3cc876f03fe 0x12540ed809b0faa 0x20b200fc945003e) (w 0x78421f409b8b6a 0x40c0078a1f03c6 0x40e17889750b1a 0x230c16281b31099))) (q (q (w 0x5120edc3570ec6 0x11dc42f83cb039e 0x1dea0a2c575024a 0x176c3b041cf83b6) (w 0x8d623e886883b7 0xe3411a82c50ef1 0x203434b81db0366 0x139c47586f70dea)) (q (w 0x160c1ab8145039e 0x2141788103020a 0x25ba0e7c495003e 0x5140e141db85e2) (w 0x76c08181cf0fa6 0x125400f82f1010a 0x7e24a85730b6a 0xdf2042c55d14cd))))) (q (q (q (q (w 0x1fc0408baf045e 0x264a081c045008e 0x5c41a6414581d6 0x1254453801e82e3) (w 0x73e1318bd6803f 0x1ea20edc43b11a1 0x2f7211ac35b06ae 0x1452188c81f10c6)) (q (w 0xbcc42e433b876e 0xf260ad898886fb 0x76a1bfc19306fd 0x1402090c3010242) (w 0x2a2049c5030126 0x260c18583130376 0x292054c80d0c66 0x20d44e540a58576))) (q (q (w 0xabe0d482ae83b7 0x4141e5c0bd17c9 0x2f8a1fac5830eaa 0x35c4bb84530856) (w 0x3b40f086c28877 0xc6418b834701ba 0xc6221fc2f30b1a 0x116e179858d125e)) (q (w 0x13f2090c0db0241 0x195c24e447781ce 0x13f6100833a8943 0x14b6452803507a5) (w 0xe2a2a6c57f17dd 0x1452307c0d712ae 0x113e0ff897d089e 0x160c2d788e90ded)))) (q (q (q (w 0x1bbc41789ca8caf 0x1d563dc84b9135e 0x2a9c41ac42b1345 0x7bc0fe8be30e3a) (w 0x19cc52585e111e2 0x166427786e30376 0xd7c3d887ad0e1a 0x1ee425c857b06ba)) (q (w 0x13be195879483df 0x68c1f141ef83de 0x1a3a1f1c0e70a06 0x99c20b484d94b6) (w 0xc040ac834d02ee 0xf8c0d186c501b6 0xf8e2c6807d0a06 0xd340bb82a906fd))) (q (q (w 0x1b1439180db15e2 0x151450a815b08ee 0xf8c25685a50a8e 0x41403e858d109a) (w 0x1c341c486570f02 0x213638787b10f5a 0x8542c184a10f01 0xc641798aa9020a)) (q (w 0x21343ca80e9063e 0x1a9c4a744a18eaa 0x1c341f187810152 0x7fc11a87b10f5a) (w 0xa0420b85a487c7 0x2eda3aac58d04ce 0x1bfc2ab484d964e 0x1d541a28149093e)))))) (q (q (q (q (q (w 0x1b141d9806b006e 0x112c025807d08a2 0x266c3c08a6d017a 0x202c34f86b512ee) (w 0x1a54319861d0152 0xf8c347869b0d22 0xd7c3d887ad0e1a 0xb141a88af106ba)) (q (w 0xde0ff82350b1a 0x1a5c4cd8a6d010d 0x1afc363861d0d3e 0x169429785530d92) (w 0xdc25684b7095e 0x1ec43d6870d03fe 0x1634162835d06be 0x7bc11a84ef046a))) (q (q (w 0x125400f84a1046a 0xe3c16e899a806f 0x12e162880d0c3a 0x12c1c784ff0f79) (w 0x16c2043c2c5101a 0x1b1400b80870dee 0x1e04082807d0242 0x1c3409783890cae)) (q (w 0x11f43db87b10f5a 0xc641798a22810f 0x14ec15240a981d2 0x105c0de41ef858a) (w 0xd24133826302ae 0x6f62c6870f068e 0x1a741ec85810d95 0x145429885390b8e)))) (q (q (q (w 0x111422682a5043e 0x1874587830f018a 0x1ec43d6870d0c66 0x105c23b42a583fe) (w 0x1acc426819b0a0e 0x39c0de82df054a 0x1e0403e86c5002e 0x8d409082c503de)) (q (w 0x2a43ca808706a2 0xdc4ce847d0f6e 0x1bda01bc495003e 0x16bc0a382c512ca) (w 0x41411a80270b06 0xc7c18c82f31552 0xb14127408781d2 0x12c1118b0e8243))) (q (q (w 0x1ec4386812f0c3a 0x19745e9404b858a 0x1a9c35980d5054b 0x1b140ff80170096) (w 0x1eb4090878100fa 0x12e3db85f10f62 0x12e02583db0209 0xf04510842112c5)) (q (w 0x1b1407381bd176e 0xb140f7878100fa 0x1c340258351046a 0x17c427287b10f5a) (w 0x1edc054879509c2 0xdc00f899d09ce 0x7c3da8753092a 0x5645e68010806f))))) (q (q (q (q (w 0x1334008404b8602 0xdfc0ba817700da 0x2bc41a6826704c6 0x163406d830102b2) (w 0x36e35787fe8153 0x39e1ad85b10de6 0x48611d86f70b59 0xda06dc0db0c75)) (q (w 0x9c1d64037966e 0xc7c0a382f5176e 0x4120dec0e91656 0x21542d741ef93da) (w 0x28f211dc5830542 0x2a4448242dd81da 0x237c46a82e505ce 0x1bdc28282c50842))) (q (q (w 0x6cc06b8a510d36 0x12ec3d887ad0e1a 0xf661628a5e86ff 0x78436243db8366) (w 0xc5c06e80ed07c7 0x16341798319068e 0x1e541ed8351046a 0x7c24a899d06fe)) (q (w 0x18040aa816886ff 0x7f432785c10c0a 0x23541c882e505ce 0x35c4ac82c511be) (w 0x12ec3d6870d0366 0x108441189b882ab 0x13ac1c783530c9a 0x5821edc2c509ce)))) (q (q (q (w 0xd3421c81998332 0x78c0f0856d068e 0x1634179845b062e 0x41411a8818888b) (w 0x5543ca82c5088a 0x267438781b302ca 0x13ac27387b70be2 0x1ed41bf84e109ca)) (q (w 0x2cdc01b8495003e 0x5560628a08806f 0x1ebc08c80d91381 0x1dd42e285ef02aa) (w 0x10ac08c41558e02 0x2c7c2f5437f884e 0xdfc5e9847d14fa 0xabc2e286610bde))) (q (q (w 0x8ac1c581a90376 0x1a5c3578aeb02de 0x1bd4379880d0c7e 0x4bc2d886f70dde) (w 0xd6c38087710eea 0x1de400f876b05c2 0x68c1c641a9806e 0x1d9c0a3880d057e)) (q (w 0x16bc10a80270dee 0x41417a85830d32 0xcac18f87e70632 0x12540d4876901d2) (w 0x1d3400f876b06b6 0x2c7c2d64027806e 0x1a64035828c8353 0xac403e82670a8a)))))))) (q (q (q (q (q (q (q (w 0x255c3fd838f0ece 0xfbc08c8381018a 0x1dd42e28a410bde 0x4661ad87010ee2) (w 0x1bfc08c82c906a5 0x16b4461857f020a 0x158c1ad87010ee2 0x41c11584730872)) (q (w 0x1dec1ad8aeb02de 0x1394097835b1042 0x139c3bd85f109d6 0x4663b5877909c2) (w 0x1984337882317a5 0x8ac11482af02aa 0x1c043ba8aeb02de 0x13dc0dd84e709d6))) (q (q (w 0xed42a6415589e6 0x1bc42d6855b08a2 0x18ec31c880b0d5e 0x13dc1ad81550c6e) (w 0x1de4097811909e6 0x2bdc2a941198ed6 0x1d9c29d82bf071a 0x68c17a8699042a)) (q (w 0x3a40de831f0632 0x1dec2f881190ed2 0x125401384e109ce 0x1d3400f876b06b6) (w 0x9e24a899d006e 0x6cc446855b07e9 0x203454640e98976 0xd6c08cc5b10dee)))) (q (q (q (w 0x3b4006869882ab 0x5be1798319088a 0x109428d83c108e1 0x1bbc37985eb0d5e) (w 0x4141748583096a 0x139c3bd85f102de 0x5941ad815509c2 0x6cc3078769133a)) (q (w 0x1dac3bc835b004e 0x9e24a801f006e 0x7c3b7896b0f55 0x17120aac027006f) (w 0x140404984210876 0x24e347866f0c52 0x197c2d583c30a41 0x108420f85c5163e))) (q (q (w 0x25f44d5812a82df 0x155c16385df0c16 0x1a3c35e816f0aa2 0x1f3c1128b670c52) (w 0xda41b587150f96 0x1eec21f87990ede 0xd4400f87ab06c6 0x11a401387d302aa)) (q (w 0x1a7c225897c8257 0x1aac35785610c66 0x16a40ff87ff0d66 0x1e64170876f0256) (w 0x1eac1b187bb087e 0x1f4c0aa8351003e 0x113c049412b804e 0x8945b386290d3a))))) (q (q (q (q (w 0x139c38a87cb0f9e 0x4bc1b5836908fa 0x1eec21f87990ede 0xd4400f87ab06c6) (w 0x1f4c09587d502aa 0x9e24a899d004e 0x24e0d984c103b5 0x142c5ca81ff0b6d)) (q (w 0x55617f885c8257 0x5540b7c4b50209 0x17c448a86c50256 0x1a9c21983d909c2) (w 0x1c343d88a510dee 0x4ae3d688ef0ea6 0x4aa0ddc1ff06f1 0x4ae47787530366))) (q (q (w 0x3bc05a88890d89 0xecc5ca846301be 0x7fc2c6851511b6 0x2944353812b046a) (w 0x1ec43d6870d0866 0x11d205ac8ef0ea6 0x203c08380bd027e 0x193c40f880315d6)) (q (w 0x10cc0d9838b0c9a 0x96405a412b86b6 0x2d600f8495004e 0x1d440d98c07071d) (w 0xc444db82ac827f 0xd6c09f864d103e 0x10cc00f80b50f2a 0x2d6013849511de)))) (q (q (q (w 0xc6401a82f50755 0x3c4231831f10da 0x2d409fc43310a6 0xeba05ac027092a) (w 0x22cc05180a9077a 0x6cc0dd40a3828a 0xc0a054c7b709ce 0x28c3ce84350a8e)) (q (w 0x165c07581450286 0xe243c080a90ea6 0x1c3c18285930882 0x1522054c7b709ce) (w 0x15ac2d285290806 0x51445984d30146 0x15520ddc58d0e1e 0x141425685a50a5e))) (q (q (w 0x1c340d88a4b0842 0x8d42c687b10f5a 0x1a5c16288030366 0x193c32986550d6a) (w 0x6ec3a981b3128e 0x139c0548351046a 0x9c24a801f0f6e 0x1fac28c40a9816a)) (q (w 0x15141f641b18f22 0x100c0a284350146 0x22cc2c684d30b4a 0x28c4fd81b08147) (w 0x134c1d985a50a5e 0x1634170835b1166 0xd1c0cc834c8363 0x6ee58e87628333)))))) (q (q (q (q (q (w 0xd6c0dd8bf71519 0xd6c09041b18362 0x2a40d881050b06 0x2d40138495003e) (w 0x4860788be48153 0x139c09080e70f29 0x1d4a073c1210f4a 0x1e5427386eb010e)) (q (w 0x19340f340878f6e 0x24a411d881f09ce 0x50a0d8c2e9044a 0x2034544877f152e) (w 0x10d459589bb0dee 0x50e08281450ad6 0xc7c43682150d71 0x6ee3d280f111b2))) (q (q (w 0xc7c43682150d6d 0x1bac3a880f111b2 0x21c0a181b10376 0x2a40738105046a) (w 0x2d40138495003e 0x1d340958768810f 0x2cca054c8ef027e 0x1d9c3fd864f0fd6)) (q (w 0x28e3b582e10146 0xcf40d1814902ed 0x1bdc406864704da 0x28c08285831492) (w 0xb841ad80eb09a6 0x4643a640a38ed6 0x139c3b5835b0146 0x5142b58b2a8147)))) (q (q (q (w 0x48408286eb0e9a 0x2a43bd80a30ed2 0x1dac1ad8027092a 0x12544ce801f010e) (w 0x26e04d8026810f 0xda051c50b02a9 0x13b42f84037810e 0x28c48a86c3023a)) (q (w 0x2d2c26484cf1406 0xf0442540a38866 0x7a41a78a530336 0x3bc36182ff02aa) (w 0x163405180bd01be 0xdc1a883630f76 0x1254219813f0f32 0x21c3b7801f0f56))) (q (q (w 0x1b540cc40a3804e 0x134c26788410f0a 0x10dc21a85650ad6 0x2a44cb8b188153) (w 0x15944ad86290d3a 0x1dbc1b187bb05c2 0x21c00f80370f56 0x25bc3cc4037804e)) (q (w 0x15ac0438027006e 0x7fc3ad8514806f 0x9c01b84630766 0x1dbc00f87ab092a) (w 0x256c3144037810e 0xdc05e80a992fa 0x21c00f87ab0ede 0x2d61b1886a806f))))) (q (q (q (q (w 0x7c3d581210f76 0x28c3ea80370f32 0x26c01380870ede 0x1d4c3f38bf0804f) (w 0x21e16689c2806f 0x26e24a88a7004d 0x28e273847d117d 0x167206fc4130b61)) (q (w 0x22b444f86cf13de 0x3be06c8af281cf 0x115a08cc0c51069 0x3641db80ef1092) (w 0x9b414a890e81df 0x13ac481411d8b06 0x4ae59a87628243 0x47209fcb350fa9))) (q (q (w 0x47640686330c8e 0x272c1ad857b0f81 0x216454641438972 0xb5403741458b06) (w 0x1514133892d0516 0x66e21a8b2482ab 0x2f420d8c8230a35 0x1b8437c41bb844a)) (q (w 0x1cfa0dec03d0e4a 0xea41d287dd127a 0x160427285ae83b7 0x151413389c483cf) (w 0x133402588b70d9a 0x164c151858d09aa 0x1c44f087c68477 0x16ec2ea85ed00a6)))) (q (q (q (w 0xb94173893d076e 0x25e42e140718abe 0x79e0f384c70d16 0x46c08cc2e70231) (w 0x9b64018be884b3 0xa0c0e881930689 0x56c1e4817b00ce 0x151c2a288b7052b)) (q (w 0x1cca157c58d0b4a 0x1b643664303914e 0x56c0bc806b0506 0x16942a38545116e) (w 0xa0e2c685930546 0xc4626a85470b49 0x2c7c195c5e31101 0x200c492830a869f))) (q (q (w 0xafc3fd83538c9e 0xdfe39a820306f3 0xdfa1c4cb350e65 0xb141a9437f8136) (w 0xd4e39989cf13a2 0x218c401846b0619 0xe2c1c6c64d0c9e 0xabc14180bd0346)) (q (w 0x26c1bf83530476 0xa0e1c68a8c8477 0x26c11d873116ba 0x135426688b68477) (w 0x476171811c855f 0x31408e86f70969 0x1be439f874301b2 0x3662618628818b))))))) (q (q (q (q (q (q (w 0x2242062c0c51072 0x31439d411d96ba 0x1cd2062c09b0476 0x193c4a4423b84d2) (w 0x9a625d81690c0a 0x1634188815b116d 0x193c0d2838886a7 0x1d243038605100e)) (q (w 0x6cc05184bb02d2 0x274c1a9873116ba 0x1d0c1a481490476 0x16341a886f90e7e) (w 0x1ce41ab810505f2 0x31604d80c506b6 0x4a20d2c95f1481 0x8ee2d882b909e2))) (q (q (w 0x8ec0d443539482 0x12dc20f85088353 0xdfe1da84568477 0x254427580231219) (w 0x24f449081db037a 0x202c2fb88eb0b5e 0xb9417388631006 0x19442ae855f05c2)) (q (w 0xe2c4fb864d0c9e 0xe260dc848301a2 0x178a1c5c0c50136 0x28642ae85a50a5e) (w 0x200c136830f095a 0xcbc59a812c871b 0x9541c681ff0ece 0x172417c834711f2)))) (q (q (q (w 0x120c068878b0f02 0x774082858d15e2 0x954195412d8372 0x16941a388770a5e) (w 0x12b425b82df0aba 0x200c2c6826d061e 0x1c7a195c80b14d6 0xbe44e9834902b6)) (q (w 0xe362c6831100fa 0x16f41a784b71435 0x178430f8aa104be 0xd741af84831496) (w 0x5c0fb87b11016 0x1f4195838d0d8a 0xd741af835b025a 0x120c068880b14d6))) (q (q (w 0x4141a8858d15e2 0xcb2096c1b903ba 0x12b42d2852915da 0x25445768a6084bf) (w 0x1a6c2b685d10a56 0x120c2298509084a 0xbe41a3825f0372 0x202c2c680d10f02)) (q (w 0x14bc12a85e284bf 0x1c742d283470cce 0x12b425b82df0aba 0x200c2c6826d061e) (w 0x12aa195c80b14d6 0x5e42b581d1032a 0x105c50a815b0692 0x1ac19581ed125a))))) (q (q (q (q (w 0xc441c686c5002e 0x22c210825f00fa 0xd6c068812d00e6 0x26c241880b03b6) (w 0xe2c1a8858d15e2 0x3140dc81dd020a 0x1c341c6870480e7 0x6e40ee810500e6)) (q (w 0xe2c1ad8351018a 0xcbc59a80b880e7 0x97e4f48780825b 0x17242a98a690799) (w 0xea64f487528657 0x200c03982031241 0x5c4224073818a 0x97c03e838d0d8a))) (q (q (w 0x4ec53f82c5020e 0x291c12887f312a2 0x1cc32785f50d22 0x163424180d115e2) (w 0x3140dc81dd020a 0xd741af835b06a2 0x178c33340738716 0x14bc12a80230e3a)) (q (w 0x1bf43ae8347127a 0xb7c2ae855f0b4a 0x29ac25684bb096e 0x22d448b892103b6) (w 0x120c06888031016 0x12ec12c40238b1a 0x41c2f783a90146 0x6f44a88a7f1496)))) (q (q (q (w 0x193c2fa869104a2 0x34404d80730046 0x6e40ee81050906 0xd7c1ad8351018a) (w 0xb1403840238716 0x6e42418391122e 0x4ec0ed880b06b6 0x202c34b81bd12a2)) (q (w 0x1bd440686330ba2 0x26c01186f70dde 0x3140dc848301a2 0x13345f640238716) (w 0x1514133828a80e3 0x1e3c5c7824e80e7 0x150420f81288147 0x16b448885810862))) (q (q (w 0xc2c0f985bd0b82 0x2e3c3f487dd0e4a 0xde2062c8630f1e 0x6e405f80c5060e) (w 0x1fcc32788030c9a 0x11ac4fb40c58f1e 0x2e3c0dc87e3018a 0x1e3c3f9864d10c6)) (q (w 0x1d1c05187790a4a 0x452051c09b0046 0x22c26a889904d6 0x334297806308fe) (w 0x23ec0ae841b04ee 0x6e43f4872503f2 0x1fcc327862302ca 0x4b43bc406384aa)))))) (q (q (q (q (q (w 0xd1c0ad8063018b 0xbe42c688f90692 0xd7c1ae87b5020a 0x28c1a8835b06ae) (w 0x26c3a3878f171e 0x14e432440638046 0x28e2c085150a26 0x1fa43ee8a690b5a)) (q (w 0xfcc0f38502825b 0x195434b864d10c6 0xc4c066812c82bb 0x218c3bc82c503fe) (w 0x193c34f88030c9a 0x1d1c4f186530d6a 0x4b659a809b0046 0x16fc3fa84e702b9))) (q (q (w 0x1f742c989e3025a 0x26c3a381b90fd2 0x412096c1650046 0xd6c1ab87b5071a) (w 0x8c031812d06a2 0x4b61ed83d880c7 0x1d8406482830ec1 0x6f60ff81ac82bb)) (q (w 0xbe41a480c5058a 0x5741a8835b0f6a 0x3163b087470b1a 0x1d84062811d0209) (w 0x8e011809b00c6 0x15ec25c87c11395 0x3161c4874b00c7 0x2dba08ec0230136)))) (q (q (q (w 0x57617c832d0436 0x26c3a587390972 0x147435785f883b7 0xcb4083821b0dc2) (w 0x2f1c3dc82f9065e 0x4741a8835b03b6 0x2da4253411d8046 0x4141ab80c483b7)) (q (w 0x316011809b023a 0x129a026c04d0275 0x776417811d8a6e 0x76a0f3c9e30c9e) (w 0xd442b441db8a6e 0x1ed41ab810505f2 0x1d1c3fb81e706b6 0x8e06280230136))) (q (q (w 0x16b2062c7c70271 0x120c0f3c4530ab6 0x11fc297851283e7 0x16b42c187bb03f3) (w 0x7cc256862f1022 0x18c431488630b9e 0x26c39e80d11242 0x9462c685a2849f)) (q (w 0x93e011824f0fa5 0x96626a84cd1405 0x24b4025806b0d85 0x133412c82030f0a) (w 0x9662c681ed09aa 0x14c2bf85b90ba5 0x1f340bd425f8b5a 0x3c003810102fa))))) (q (q (q (q (w 0x25a449d829f04e2 0x162c2c48a0300da 0x245a080c7170b4a 0x7cc33c863308d6) (w 0x120c06888b50dde 0x26644c5805284cf 0x1b0c03580710346 0x17642e386b5014e)) (q (w 0x15fc1868a190c5e 0x1c543e587cf0aba 0x12ec3ab848301a2 0x80c3c2820503ee) (w 0x199c12a85e6814f 0x245c16f871d069a 0x16b437b86f30c66 0x12dc38a87cb0f9e))) (q (q (w 0x280c0ad80a7095e 0x80c3c283110a8a 0x4f42d2852f040a 0x1d5c25685930b1a) (w 0x29e3b782670976 0x1eec06cc0d914e1 0x1cf43e981ff014e 0x29e04d8023049e)) (q (w 0x3544f981a70bc1 0x10943ea88110916 0x114c56386310c5e 0x1f2c3e78a6b12ee) (w 0x69e24180d10e2a 0x29b438e86630ccd 0x19d43198811061e 0xed454081a70cf2)))) (q (q (q (w 0x1f2c3e78a01076e 0x1bbc35f86170e2a 0x120c13685f5141a 0x2b1c09f41a781a2) (w 0x140c273813e849f 0x26c0d3873c827f 0x69c127876e834f 0x34449086310b9e)) (q (w 0x29c04d87d30e7a 0x2eec13741a78046 0x1eac1a38529071a 0x1634187897b05be) (w 0x4f423f852f102a 0x99e2c9873d01a2 0x1b0c49a80b110f9 0x159c2c58211065e))) (q (q (w 0x9ae33485a50202 0xd941b380d50bc1 0x1f3c50681f90f76 0x120c06887150f96) (w 0x69c25784ad014e 0x18bc40886310bf6 0x8c39e87d31242 0x253c3c241f98136)) (q (w 0x144c297830504d6 0x99c3dd83630f56 0x18bc40881f90ede 0x12b425d87571242) (w 0x8c3e9873d034e 0x69e05383510136 0x17d20fcc5471405 0x4d40a9842b015e))))))))) (q (q (q (q (q (q (q (q (w 0x17844bf85ff0b76 0x12ac0ca81d10116 0xda41a481a30ad6 0x56c03882e106d6) (w 0x1ac50187ab092e 0x1e142a28547071a 0x7dc102820308fe 0x1dbc09e82590d86)) (q (w 0x1f3c0b28af103fe 0x120c06887150f96 0xd442c9873d0fa6 0x4fa038c58d066e) (w 0x22e45a876f0d22 0x1d5c0d784bb03fe 0x1f4c24180d100e2 0x18cc48b40718e7a))) (q (q (w 0xb8c068824f0cf2 0x262c42240af8ede 0x81424180d10276 0x16aa09fc6bf0bea) (w 0x1f3c377813f09e6 0x12b4080852f1616 0xc141018785015e 0x160c0f6873d0fa6)) (q (w 0xd941b381ff05c6 0x12ec04540af8f76 0x7fc0578757035e 0x1cf424180d100e2) (w 0x29c04d80230fa6 0xa7428e4071834e 0x120c47e87d68117 0x26c39e87d300e2)))) (q (q (q (w 0x2cdc39c40238046 0x2dd2053c8f300e3 0x1cca057c7310dd6 0x26c39b80a7155a) (w 0x6cc54c41018046 0x2a2c36687310162 0x1ce429d8735041a 0x26c0188b37143a)) (q (w 0x287c038413f858a 0x8c04d8737027e 0x22b454541538202 0x3a42738b74832b) (w 0x54c39981950e62 0x8c04d87370202 0x229c053873281d3 0x287c0388732814f))) (q (q (w 0x229c39980a7027e 0x26c39b80e908f6 0xc436640a78046 0xc6418b80b103be) (w 0x1ce4178885f065a 0x2872074c35106b6 0x3a405341018a76 0x29e04d80230e6e)) (q (w 0x1cc2074c1951559 0x84c366413f9516 0x122c3a441538416 0x2c0c4ae41958ae6) (w 0xf6c28141a78162 0x1c2419c86550d2e 0x301c0dc84830f3e 0x4043bf41d18472))))) (q (q (q (q (w 0xd5c3ca8105071a 0x301c0e8835106b6 0x93e01180a70472 0x6e43cf87090259) (w 0x154c1a786be84b3 0x2bb419a8107047a 0x14bc294834704aa 0x16341c6847f05f2)) (q (w 0xd7c1ae8795020a 0x9641a8835b06ae 0x93c25684b7095e 0x1e7c3cd8709180e) (w 0x29c11c80230906 0x74601181d0847b 0x28740cb852f1235 0x163417c834903ca))) (q (q (w 0x1db43d2848b0e82 0xd6c1ab8795020a 0x12ec60381d106a2 0x8f407f87510196) (w 0x8e401184830136 0x230c08240ff814e 0xe3c16481a4832f 0x8f62738b86834b)) (q (w 0x20344f1424f8a06 0x24443d242558d36 0x278c3268863166a 0x8c05380ff0ed2) (w 0x2e42348b8684b3 0x99e2c6832f0692 0xd5c3ca810505f2 0x26c12c835106b6)))) (q (q (q (w 0x3fe01180ff0ed2 0x200212cc3a50a2d 0x1940b3426b85e2 0x1962e88609018e) (w 0x31e2d1858d0e25 0x1d4a0b3c2eb06c1 0x7ca137c7810eaa 0x218c40582f3107a)) (q (w 0x6e41c7864d0c9e 0xec01f863484e3 0x202c0f9403b807a 0x7ce326864f10c6) (w 0x1a44431880b03cd 0x138c22b41e78d1e 0x1bbc2e8880b0276 0x1dc415c89a70dee))) (q (q (w 0x29fc5178509058a 0x120c0f381b90906 0xd345bf837c83cf 0x1a3405980b70ebe) (w 0x22b457483170062 0xbcc2c6831903ce 0x26020f3c2710796 0x48444686911016)) (q (w 0xb14380412189d6 0x207213bc70515d2 0x9dc0f38095011e 0x120c13883cb0242) (w 0xbdc34641e78372 0xc7c18c8213041e 0x14d44f14271915a 0x79c141c10504ef)))))) (q (q (q (q (q (w 0xa7e0188acc83cf 0x9c44568a1f04d6 0x7416280528573 0x108443c838e803b) (w 0x2ec434c430b8592 0x1d9c03e8287042a 0x169418e82c50e9a 0x12b4082858d05e6)) (q (w 0x16b219ac2710976 0xb143b582e914ea 0x23cc22483350b06 0x1b121a7c0bd04e2) (w 0x236414382151762 0x6a2143c7810ea6 0x11ac193810f04b2 0x169418e852f050e))) (q (q (w 0x6e4082858d05e6 0x23cc25b84bb095a 0x2a1425a825981be 0x207c431869f0bee) (w 0xe3c326864f0ca2 0x6e424180bd069e 0xa1e05380ff03ce 0x1d343b380e114c9)) (q (w 0xcc410d8242869f 0x17dc30c8135020e 0xd3c162838f0ca2 0x23cc50f82b90062) (w 0x3cc34c42b985e6 0x1d343b3807d01c2 0x2ba414f8316869f 0xb1414fc34f115a)))) (q (q (q (w 0x41417984bb066a 0x218c40f8258866b 0x2a14327869f0c9a 0xcd41c786510bee) (w 0xec212cc1b90906 0x1c3c03e80e101e6 0x2cdc17987810ea6 0xae412c829f0976)) (q (w 0xbcc25d81b90906 0xe8a12cc1050b1a 0xa7e3ac80e101e6 0x79c143827704b1) (w 0x4a212cc0a701fe 0x14bc0dc82c90842 0x414256858d0b4a 0x6e416486d684ef))) (q (q (w 0xb0c49842878b06 0x9da15cc1b9141a 0x3fc0f38259050e 0x9bc18e41e7814e) (w 0xec212cc2f311e6 0x287c081803103c2 0x1e044ee8aca84df 0x1d7c12c80b304de)) (q (w 0x966179858d068e 0x3f43c08215062d 0x5945f280b304de 0xbcc3af834704b2) (w 0xd6c1ab81050b1a 0x3fc04d81e706a2 0x59c2ae8b7a83cf 0x85a0b3c0df06c2))))) (q (q (q (q (w 0x287c198803103be 0x4b43b5425985e6 0x41c06f81b904b2 0x22b414f8352825b) (w 0x12b42d2852f025a 0x218c06f858d03e6 0x1a5c11d8a850c9a 0x19442fb81350caa)) (q (w 0x4b60dc8483017a 0x12b42d2852f0251 0xe3c096830b0842 0x9cc0dc8483057e) (w 0x6a2094cbe50b1a 0x12b42d2852f149a 0x202c01d858d03e6 0x193443180df0c9e))) (q (q (w 0x43c32a86970476 0x2f432885f7026a 0x242a096c1b90906 0xc2c25685a50a5e) (w 0xe3c32986b5025a 0x16340dc8483057e 0x4a61418be50252 0x12ec096c1f31519)) (q (w 0x4a609482598196 0x9bc56581e1062d 0xd1c3af8be50166 0x9ba13bc2f30b1a) (w 0x9a2137c8f30166 0x1d7c0a482770196 0xd441ad8357020a 0x6e407f81e70252)))) (q (q (q (w 0xd5c09640a7814e 0xd1a07fc4bb0196 0xbc42c6875f04de 0x15ec4394129820a) (w 0x16b44738594825b 0x9a6079801483cf 0x1662031c0630f4d 0x12e42bd8691105e)) (q (w 0x1e540ae810484df 0x18c1a8835b06ae 0x1cd2031c7a70972 0x23cc545820d014a) (w 0x1ce2052c2f1062e 0x24c39880a50286 0x29c3a5802300c6 0x77c54540938136))) (q (q (w 0x49c13c88f3143e 0x217c1968bd90e92 0xd441ad873905e2 0x26c3a587330126) (w 0x24e01180a700c6 0x218c40f846b06c1 0x136067804c814b 0x50e16182b502cd)) (q (w 0x194405285f70099 0x50a052c4830c9a 0x20342e88339009a 0x1a3c34d881f10c6) (w 0x24120a1c1b90906 0x139c205415d90a2 0x9de2bd883282cf 0x24c141cbd916e9))))))) (q (q (q (q (q (q (w 0x110404d82770127 0x20c452342778706 0xb1409642878b32 0xad6245899c825b) (w 0x83419781270d31 0xc643bd876b0062 0xb0e1798ae9062e 0x1d9c18ecb350f21)) (q (w 0xd6c1a8812d0586 0x2d042738357020a 0x4e40678052825b 0x175c2f7811b12a2) (w 0x2a1450d82bb1496 0x20342e88673148e 0x4b42cc86e90dc6 0x29fc1af835b0af6))) (q (q (w 0x139c24184b90372 0x25414340539682 0x120c137850900a6 0x8c05380630372) (w 0x110413b84b90af6 0x110404d80930706 0xf41a540538706 0x2f6415a87488127)) (q (w 0x4b615a87f88237 0xe0c09cc50309ce 0xc5a13bc4830372 0x9da143c2f314ee) (w 0x32c25d895115be 0xcb408382870eca 0x1f243dc82f3065e 0x9de1a8835706b6)))) (q (q (q (w 0x1d2c24181b90271 0x110405380530136 0x1d2c13b82550706 0x29c03180530136) (w 0x4e61c184410046 0x294083822f0f71 0x1e4c15d83391266 0x2f400a82b90546)) (q (w 0x1f9c18b83190062 0x4e425d8765050e 0x6e43f887e505e6 0x26c3a582770906) (w 0x29c011806300a6 0x52052c3830882 0x4e63f382f514de 0x1f9c018820d0029))) (q (q (w 0x242212ac3170632 0xa8e3268863056a 0x9de13b8383093a 0x9dc3c9813904a9) (w 0x29408280ff0eca 0x8c03180530e96 0xe0c04d8441014e 0x22402a8014814b)) (q (w 0x49c02e82b1083a 0x5ac1c8850913ae 0x1814328869307be 0x17cc2fa85f70cf6) (w 0x7343b280cb12a2 0xcb43348107050e 0xd6c3dc8bbb065e 0x120c0dc872f06a2))))) (q (q (q (q (w 0x8c031809b0e96 0x110405380a50efa 0x96425d80530706 0x18c3a58be10eca) (w 0x2943be809b0046 0xe0c22080a700a6 0xd5c15189e280ab 0x26c3a58055020a)) (q (w 0xe0c22080a700a6 0x1ee40b3812c80ab 0x15417982f1046a 0x26c3a5802300c6) (w 0xe0c22080a700a6 0xe0c04d811a80a7 0x25404940558b26 0x17d42158a4712a2))) (q (q (w 0x139c46689910c9e 0x29fc5a08509017a 0x414179826f0636 0xd5c1ad835d06be) (w 0x120c0dc84b90af6 0x14c0f680551066 0x7cc19c40558af6 0x12e45b740638482)) (q (w 0xbe41a8832d0436 0xd5c3cb835b0f2a 0xe0c220802300aa 0x1e942c982b4814b) (w 0x120c052888d09ce 0x15ec04d87370372 0xe0c22080230972 0xbcc4fa405580aa)))) (q (q (q (w 0x14c1ab8105014b 0x2960528052814f 0x279208dca2700a5 0xcf4343821d0156) (w 0x1904431832511fe 0x2a34375864d103e 0x2a2c3668731002e 0xc5c18f82f705ea)) (q (w 0xba439f86f90b06 0xe0c04d811b0e72 0x414053805303da 0x9a43b240ab814a) (w 0x18c4ff863c824f 0x2d6c00b84ad044e 0x26c22081cd01fa 0xae402a80530706))) (q (q (w 0xec0a18a7f017a 0x11d201dc1b90906 0x3cc1d686b90916 0x29e451981070076) (w 0xbd405e8bf1053e 0xc5c18f856b05ee 0x3fc053805303da 0x294055811b020a)) (q (w 0x1ccc07480ae8077 0x59c095874c80c7 0x14c0f68a1f006e 0x41401d806301fe) (w 0xe0c04d80a7014a 0x3cc37686988157 0xbd401b81670156 0xc5c50f831f05ee)))))) (q (q (q (q (q (w 0x41401d806301fe 0x7b41c1809b014a 0x4ea01bc0a700a6 0x69437b85d1015a) (w 0xc2c0f9895f0476 0x115a01dc1b90906 0x1744405813b003a 0xe3c01d869b0d22)) (q (w 0x7cc4af85df0ba6 0x7624181b90616 0x177403286c914d1 0x142421086ff0bc2) (w 0x1e6c3848a2f0476 0xd7424181b90f3e 0xee06584bb06be 0x174435a8a0d0655))) (q (q (w 0x1a3c34d8695093e 0x1d4460380cb0076 0x1e6c384877f071a 0xd7c1ae84830f3e) (w 0xbe41a481490472 0x1e5c2c6835b0f2a 0xee0fd835106ae 0x1e5c17c835104cd)) (q (w 0xd6c3ca876906ae 0x24ca01dc7370076 0x6a42e380c10212 0x7c4534890b1432) (w 0x65c026847f0a5e 0x17dc35a84ad096e 0x194432981d110c6 0x1c2460383390c9a)))) (q (q (q (w 0x120c0dc879f0f36 0x1cdc029803b0472 0x8c02a87a70136 0x13601b83830882) (w 0x18e3268863032d 0x32c25d81210039 0x6e43cf879b0e12 0x278c39b401d8906)) (q (w 0x195434b824e80cb 0x1da424181b900ca 0x26c39b803b009a 0x8c01b87a700a6) (w 0x19602a83830882 0x11fc2a28295140d 0x16341888065095a 0xec026801d0ea2))) (q (q (w 0x26c39b80550f4e 0xe0c220802300a6 0x1bbc2d64065806e 0xbbc0ec83410c86) (w 0x17842ff8b3f02a2 0x13ac18580c112be 0x120c0dc888d09ca 0x692052c5350b06)) (q (w 0x455a864f0dde 0x160c05284b70892 0x3040678065020a 0x1e7c3cd8709017a) (w 0xec026801d0372 0x26c39b80550f4e 0x1104011877f00a6 0x278a000c0370706))))) (q (q (q (q (w 0x242c12f401d83e6 0x17dc35a813b0036 0x1934328865310c6 0x12dc23f852f13c6) (w 0x1e6c00e84ad095e 0x13424181b90f3e 0x1cdc02a87a70076 0x110401180530136)) (q (w 0x7600080370706 0x6c4228111170d 0x1bdc2e881350276 0xe3c4af82c90b5a) (w 0x160c3b481b90f3e 0x400e810500c6 0x134029803b0906 0x26c02a87a70e6e))) (q (q (w 0xdc1c184410046 0x28640fa85c68003 0x1e6c38485ad0afe 0x1a5c12788630f3e) (w 0x44f1864d0caa 0x1e9c01d804d0ed2 0x6e4241805500a6 0xdc39b80cf0182)) (q (w 0xe0c04d84410046 0x97c11e87c68003 0x8ec000813b0036 0x218c2fb8697145e) (w 0x278c32686510caa 0x14c01d804d0ed2 0x1e7c3cd80550f4e 0xdc39b84830372)))) (q (q (q (w 0xe0c04d84410046 0x159421e804a8003 0x21f45d880bb00da 0x83434c401d82b2) (w 0x1a3201bc767042a 0xdc107820b0426 0x1d3410986b6806f 0x1360fd81008077)) (q (w 0x42029c3a70a35 0xc4a025c04b0b1e 0xe9428840558cee 0x1d94070812680c7) (w 0x163c0e78aec80cb 0xbe419689ad068a 0x29e2a38a14814b 0x1432055cb430a35))) (q (q (w 0xb241c740ad8a4e 0xb9c18640af836a 0x3061788aa88177 0x204a07fc58d07ad) (w 0xf840aa4101880e 0x4461b489fc8213 0x246208dc3570289 0xaf4026412188fa)) (q (w 0x49e2138bd4809b 0x426496802b0211 0x4b600480130761 0xd1c01880b307c5) (w 0xbcc2c6889b17ca 0xd441ad82350ebe 0xd441ab81288273 0x12b456341298706)))))))) (q (q (q (q (q (w 0x14ac0f4850c8287 0x1fe4092874a828b 0x10401f851e8293 0x5561c1809a82a3) (w 0x59e1c184911339 0x65e00087470b26 0x65c11c8383004d 0x86c52188f2804f)) (q (w 0x244437986af0a3a 0x69609482f10e92 0x21742c681e311ad 0x1cec44d8be50353) (w 0x238439881b31426 0xb1424881a50866 0x1b320d2c2f116c6 0x1d2a0dac0f901ca))) (q (q (w 0x40138747034a 0x2324399402782aa 0x9c0008747034b 0x9c1c1801e804f) (w 0x2f940728152803f 0x46c39d40279136 0x1ccc07480270e62 0x7c000874700e2)) (q (w 0x9e59b87b4803f 0x12a00fc155003d 0x7600e84d10996 0x12e07180f50d99) (w 0x1c600084910e8d 0x287439d852f08fd 0x8e44e782c5113a 0x30c06983b881cb)))) (q (q (q (w 0xb1428e88d5043e 0x2c6428a83fb0366 0x1cc452886a70d66 0x1cfc37c80e509a6) (w 0x273c00087470e86 0x1cdc0cb874b0472 0x7e00f80710606 0x7a038c0010f45)) (q (w 0xd41d5401f82aa 0x30e2a1865a806b 0xc7c18b82f5156d 0xd6c0898b1681cb) (w 0x2c8407183aa81d3 0x2c845c0411b88be 0x5565ef879282a7 0x29208dc11b08c1))) (q (q (w 0x29617c832f0172 0x243a0cbc2030185 0x22b436741b383fe 0x2c6a0e6cba10fce) (w 0x5760bf897302ba 0x1520bfc0010fed 0x1de202ac66b0192 0x8c03841cf8002)) (q (w 0x1daa0e8c38300e3 0x9a074c77b01d2 0x28b442f40278002 0xbc452180830556) (w 0x2dc40588a7283e7 0x43fa8ab70d9e 0xc452181df0b7e 0x4bc50f82f111e6))))) (q (q (q (q (w 0x7ee0bf857b003e 0x1ed400087190ef1 0x59c0bf81fb0002 0x5fc0b381d082ff) (w 0x8fc359851c82cf 0x12044b881ad14a2 0xe0c15a816682ff 0xce42738a5c82cf)) (q (w 0x4a400082c50fea 0xb140b94129839e 0x1fd43da84e706b6 0x73c0e881290002) (w 0x69a094c01f02ce 0x1343c74173801e 0x5cc07e800115ba 0x4bc50f88f30062))) (q (q (w 0x4a609481cf003e 0x1c2013c027039d 0x9e1c180270252 0x23cc52181f31469) (w 0x59a038ca1f05e2 0x139c1ec41298272 0x6e40948b370f6e 0x3a400f812f00e2)) (q (w 0x1c600f812f00e2 0xbe41a480b903c9 0xd441ab81050b1a 0x28a05cc01f025e) (w 0x16b40ff824914d2 0x244406f87e10f4a 0x218c34f86190d6a 0x193432786510ca6)))) (q (q (q (w 0x110400f82c50672 0x28c20c877a8147 0x9c00f80710172 0x14bc50e40b982ce) (w 0x5fc2cb847f058a 0x1ec438687ad03fe 0xd6c11a87b70f2a 0x3a422080a30b26)) (q (w 0x9c00f80710172 0x5141a3407182ce 0x4142c682f910ba 0x4a051c35106ae) (w 0x16242c5859f126e 0x2e621981e30ada 0x6a406fc7070209 0x7c50f82f111e6))) (q (q (w 0x10cc051849110a6 0x3a60b3802700e2 0x6641a680b30e81 0x2ce17c83eb0a56) (w 0x7a407d819b0331 0x2cc286800f000e 0x1522059c2f90b1a 0x11fc08d852700fa)) (q (w 0x217405984d30776 0x2ce219885305f2 0x4bc05180e901be 0x1c401384330922) (w 0x6fc01f02ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,696385),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1134996176338190460),(14,4320628671076741273409537705148563),(15,532504),(17,14228652085),(18,972865490711134341),(19,14228455489),(20,7969952822022146015365),(23,108312365498509),(26,887299847174111366),(27,815242252061605928),(29,54709981492775205646696476),(37,7859042644861767557144),(38,368681),(40,193132549882357630730099539972),(41,2932803),(42,562979092895604761),(49,23891640387),(50,9297974253752610160668),(52,584378428267149782079415623825),(56,14362673217),(57,9335110950025614958756),(58,14942214005766452543494),(60,66498742336053757865033852),(62,102815948365981),(66,67627213299748),(67,6899870508621260685452),(68,95668115996806),(69,24025489455),(72,1351805),(73,212949262803023434589264822288),(77,1573017),(78,534855084482612888824553070738),(79,84628054283725385901482004),(81,1139526166727106623),(82,7896062250293507981464),(83,76473302901278405414985782),(84,30240126869524),(85,1612407428284563479),(86,15906660514),(87,1441187619047415825),(89,626462949805720930306747695256),(90,47832715681833),(92,77682818931132251327733923),(93,169328347611155),(96,99517815881782),(97,8388976676),(98,871594415932664957789681139729),(99,1153060607592185900),(106,118790096264288498558189604),(108,382840057146810393),(109,20871307305),(111,100616588763177),(114,99516809453652),(115,954862638147510356),(119,3394597273062567460869),(127,139104060186811),(128,76473302842704113206362140),(129,12886401159),(130,1523770),(132,626468691170166277785617924245),(133,1153060607593128069),(134,25636069423),(136,549469394464792617),(138,1053962173800874068),(139,9445872497405522714708),(140,414379549934395411),(141,66498890031626627358892166),(142,3113085),(144,1531271707766464541),(147,108201997175836896997195780),(148,819754649258565695),(149,92919202234396),(150,75566497784037700388667526),(152,106398091230326383329320985),(158,842266049990860924),(159,6678451021395374866456),(161,12544781313474604245012),(164,9297983254902872915992),(168,2932743),(169,66498890031626628634001542),(170,9297974255401676275756),(174,28413003779748014619566102),(175,8154447271713762754692),(177,56220954281838906400981132),(179,16912810049),(183,25637109822),(184,75566018029065901303898261),(192,1585317652275126295),(194,210014908456991),(197,37783433354946640403963924),(202,140747689607192),(203,8389042221),(204,75565907348601459046580370),(205,1139531116745236628),(206,138549807513686),(207,51513264129248584031846933647941877780),(210,117108189233176),(216,3383366),(217,169328750534697),(218,7859128216003466666008),(221,1333101227520892964),(222,2398315446753523114009),(225,7896071255293403242560),(230,954862638147543124),(232,14228553793),(233,563000534513369124),(235,1387137825644011555),(237,1024038),(238,3416189),(243,563017030879117374),(245,27984830509),(247,12482699305),(249,7896030721797044502677),(252,76473302901278406086074432),(259,8744810645413466357929),(260,3557163053),(272,1582191373794258791636246970105860),(275,6287740115727599337909132443385860),(278,10846928735012546469922),(279,102816619479190),(280,1333094629511577608),(283,95668787273890),(292,1333091880732401669),(294,1044931881914916901),(296,140754468700347),(297,96768365985945),(299,106179065807071620372715647736749119029252),(309,100617462063273),(310,126033911292098154030465044),(312,99517144924204),(316,7822243745500931227794),(317,869294795788623926),(321,761191908298629144),(327,8389042217),(329,117110270763165),(333,67076048461874),(336,170428262178854),(338,26309607510),(342,1396149973036638230),(343,9335106465116410019864),(357,1582186420220897410657437207363590),(360,9445602264932320256134),(364,869297544702009501),(365,12148162685),(366,99517413400709),(373,14499438109751106387972),(374,2941239),(381,13208422746814440636482),(388,217895280525605781154371371016),(392,1139548158436941981),(398,94569342091308),(412,1441187619047604249),(413,195718774292485),(418,104466155389082),(426,1860036679587815453),(428,24025423919),(432,51509167028041400470556865141441429508),(438,1582186424452580546205703156662278),(443,9445602261084298018950),(447,12544200349672429690900),(448,1053962173263708200),(450,68623869959221617696857326177248067590),(451,1053962173263609884),(465,89070240825411),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(476,25390246427773483714920452),(479,116561924366468),(481,21878194247),(482,1753287),(494,923326993851793540),(498,869299193499590809),(499,986377388634980484),(500,1058434982672908420),(502,128657491853447),(507,10330573015088665640980),(508,12544182333624451440660),(514,99517815881786),(518,1053963823134769180),(522,37783433282890147018514452),(529,14027423888),(554,462835196501314579508794221970742669680646),(556,138549739716644),(562,66498779121444518171295876),(566,12617996333166656921670),(575,139104060407995),(588,102816618831957),(594,869299743993495686),(595,25502392428),(596,103366625961301253300936735),(602,25636094011),(607,1585315452513681437),(621,138553297895580),(623,7969961814378463568008),(638,195718774333445),(647,1387137825039917075),(662,8560262144282265428104),(665,99516809453721),(670,37783433354946641343488020),(677,12148121763),(699,139103791751321),(706,139104999932097),(717,563017030879117348),(732,14352044320389790793794),(733,14499438098204019703812),(735,117661972496473),(738,14610172612439680614406),(740,15089787958356128956422),(741,28413151353713248679755801),(742,3481897),(743,3514709),(744,3547417),(749,100617260032085),(752,14462598659850004201478),(754,7748791629340074425058552451506182),(755,1914096919090389034),(756,117110539198621),(757,229256362344498),(765,3514649),(766,25502392442),(772,3547421),(774,9482495749232052674710),(776,3252519),(777,35738289135648),(781,16020112000496532172603412),(782,3547433),(786,25636585563),(787,869292046472691846),(789,11400484171913575448596),(790,837765198806908986),(793,3547445),(799,3547447),(800,3383611),(801,3416379),(805,89070240825351),(812,14499618272979467206722),(815,3252551),(817,3129435),(818,4612235504316674416660),(819,14610298737421724516418),(821,25502392349),(822,231455385600050),(824,1535779156154581024),(825,3449173),(827,3121461),(829,3383639),(831,3468379745757912342553),(833,3514711),(835,25636069407),(843,3514721),(844,756693807639068712),(847,3416421),(848,3449189),(849,1024036),(852,7248412742),(854,3449191),(855,3481959),(858,3481969),(859,729668911339962396),(860,963859390498111574),(861,810737003167514676),(865,864780198695960640),(866,819744202422255670),(869,227057339088946),(870,729666712316706840),(871,954852191243370580),(872,16980287681),(873,9445872497404179644460),(874,65893984305373307922112576),(877,1860086709849972795),(879,12544348967910376906777),(886,761197407266439254),(895,32039854998548797636984838),(904,563017029469773844),(910,14647012061241271173124),(913,986391134744920196),(915,25691703047370651400871958),(930,505136059878268190525427335292),(953,869299193298362528),(955,824256599149428880),(964,58337570702943275355152518),(966,105015240040582),(974,1130524467246309524),(976,869299743725060230),(983,415961757322706005379592093700),(985,869290396399935622),(991,138002401026172),(992,25569476670),(993,9334921796641772249222),(1000,1139541012483776675),(1004,869292046204256390),(1005,1860020734924349481),(1007,119311239397460),(1011,12147990675),(1013,94569274712101),(1015,9335106465120168443968),(1022,9298208420038216753177),(1023,24025423913),(1024,99517749108905),(1026,208915598770235),(1027,3449141),(1028,2150158270771006118228631549427716),(1029,3416405),(1031,169328482099220),(1032,3481957),(1035,25942680003081725013854013281011702741382419578886),(1037,94569275629715),(1039,3383607),(1041,3383655),(1042,2941285),(1043,2924582),(1044,59377319223332),(1045,3691356201),(1046,17181614233),(1047,3416445),(1051,71335257271255916770336908),(1052,169328750534676),(1053,5192923331761314468430139832377428),(1055,169328347856941),(1057,1153060607123480733),(1058,23575750763100529028571140),(1059,1711436583582261277),(1061,122060220833990),(1063,3449175),(1067,1139548160517644445),(1069,1585317652275585056),(1070,1139534964633067698),(1071,104465887043734),(1072,25703719020),(1073,3383679),(1074,990910679572709509),(1078,14295670931),(1079,25703579728),(1082,972895731307823254),(1085,109413689352324),(1087,7896030720147173081234),(1088,2150158270771006118235229424582662),(1089,140754468692181),(1090,1720442134173540407),(1091,1585335794015608849),(1093,37783433354946639397421081),(1094,4501428942933544386592),(1095,549490837760442448),(1097,17181253785),(1098,959366236701114504),(1099,1157524068602740788),(1100,954858789118541908),(1101,12550840484),(1103,12147957907),(1104,120960574963860),(1105,1900697),(1106,8560262144282265190532),(1107,1769641),(1108,1384601),(1109,12148048035),(1110,12148088995),(1111,5369143341),(1112,95668116070537),(1115,1053962173263577112),(1116,869290396399902854),(1117,869295345141858454),(1118,869295345141883030),(1120,8560262136582059917444),(1122,16980443329),(1123,1900757),(1124,1745065),(1125,12986922207441122992153),(1127,208915598884909),(1132,99517413482644),(1134,16980312257),(1137,1535756613347213332),(1138,106115422937238),(1141,210014908899390),(1142,9335025397028340605076),(1145,12282405012),(1146,1126002723462176941),(1147,16980123817),(1151,170428262178838),(1152,140754468831419),(1155,1414164371814629418),(1161,990910679573217485),(1167,9335016377732713341080),(1169,57430876315712655801376914),(1171,1333095729492992036),(1172,1396149973036711977),(1173,968374537145335961),(1174,9335110950025413558412),(1180,1396148323769245737),(1183,968378385771675801),(1184,139104060408001),(1185,17181630617),(1189,2097305),(1190,2097367),(1191,23891189805),(1193,11400479697453019504660),(1194,7969961829224420925593),(1197,27716411433),(1199,175926222905376),(1200,9297974263098257735804),(1201,5369282608),(1203,7969961814377993765000),(1206,117110136520861),(1211,841892317396766186440424194068),(1212,25636462654),(1213,1387138925356941332),(1214,1387138925356982292),(1215,1582191373794443236556237485244420),(1216,12544339963460102823956),(1218,11476992167),(1219,968391031162069145),(1221,202317387407369),(1222,1900759),(1223,8389607460),(1226,1396146124611698710),(1231,8006589573104699326596),(1232,195721458786345),(1234,1153027620231028905),(1235,945813393833641670783663325190),(1236,1044931881915957401),(1238,1126004372998119592),(1239,210015110283326),(1240,1387141124380196884),(1241,6899875012220888047756),(1244,108202034046793302115745798),(1247,7822230225905956069522),(1251,119988322805680797674160132),(1252,1396149973036736553),(1254,105015844192401),(1257,1058450378587562157),(1258,995408229403304106),(1259,968378385771675807),(1260,972895731106496607),(1261,32040039443471536797065222),(1262,1126004372998037667),(1263,968378385771675795),(1267,12617996332616766644249),(1268,104466155495574),(1269,1139548708125474840),(1270,3959873577),(1271,7822234731705210650708),(1272,968391031162060952),(1273,8701688575051048747328949752897556),(1276,1338772745269375909803418336673796),(1280,3247009800328160026649),(1282,140750373961792),(1285,10920657160113913798661),(1286,10330573020586223763473),(1287,32040039443471536595533830),(1288,196817279442985),(1291,67077457559600),(1294,7248150564),(1295,12282405028),(1298,954852741670437013),(1301,7969961814379738636420),(1304,7084373982552615551020),(1306,95668787273893),(1308,824256599619313814),(1309,232759326963785795111649198100),(1311,1878047779360841753),(1312,945809766871715386159043575814),(1313,7896030720147173081237),(1314,68727664386089),(1319,27985281060),(1321,315282214042804244),(1322,982950385532922581099623792644),(1323,1261056275853246471),(1329,1783485381862867010),(1332,24696938544),(1333,1531273906991308820),(1334,23891632164),(1335,99517413433477),(1336,1387155418434150425),(1341,25637150842),(1342,1585318751787196493),(1345,24696709168),(1349,815240603533221912),(1353,195720317837347),(1354,14462598669197530759174),(1356,6752323564977984503840),(1357,1139548708125802560),(1362,24696946767),(1365,210014908670007),(1366,815244451488366616),(1368,7748182558004378710765725481566214),(1371,815240603533221972),(1372,12544348966810663723028),(1374,196815870042149),(1375,68727664771113),(1377,6752323551237914853461),(1378,47832715681817),(1379,12544200349122673451028),(1381,55012803243485373355442204),(1382,6678496062888065990684),(1383,563017029469773849),(1384,118779396986073866154590212),(1385,11474298200046774444057),(1386,563017027187785769),(1387,68727664902224),(1388,25636585559),(1389,196271215165548),(1391,2892057),(1393,8389361705),(1396,102816485318825),(1401,1387137825643855877),(1402,26307379271),(1404,1135009372893569078),(1405,2097321),(1406,117112082825364),(1407,2097365),(1408,67077457764400),(1410,10330573013989154013204),(1411,30239925542934),(1412,169882734444594),(1414,16980304065),(1415,1333094629981364262),(1417,14094852755069610942486),(1418,16980123801),(1420,195720317935657),(1423,304556826521888394964130463750),(1424,990910679573217413),(1425,67076518199346),(1427,2932935),(1428,196271215050844),(1431,990910679707459780),(1434,1761449),(1438,973114565064546966433114931204),(1442,124829560837039677111681062),(1443,229256563433513),(1444,68725651185705),(1445,120960709206164),(1446,24025374767),(1447,980554899980744526055151501318),(1448,7969817686545936883848),(1449,855784545655709849),(1450,1585317102519320605),(1451,126035128867282862048190484),(1454,954846687443263509),(1456,209465153257561),(1457,12282380423),(1458,48384350404630),(1459,3383334),(1461,25703718957),(1462,562998337771642905),(1463,8389361702),(1467,563000536862482481),(1468,210014908694559),(1469,970660447716868197602820227078),(1470,23891779620),(1473,1157541660788949056),(1475,98967388602420),(1478,4612100397977322160148),(1479,954868685662224433),(1480,702645113142878232),(1481,140754468946013),(1482,9335106465120168362038),(1483,99517144924293),(1484,7822243745500997779500),(1485,1024048),(1486,1058467422695686300),(1487,210012559859767),(1488,99517144998021),(1489,28186722391),(1494,210568490205266),(1498,25568985147),(1500,67103352950434546010480806),(1501,102816619552937),(1502,2892085),(1503,24696447021),(1504,58280492236871),(1505,106115422937254),(1506,15975276702193544249364),(1507,68725181423641),(1508,10330568524683446263828),(1509,1153060609606901933),(1511,972861633695227913),(1516,8389320789),(1519,9297974259800998035580),(1520,1135006623242363004),(1522,12550840468),(1523,8634071639123922493494),(1525,10330573020586223779857),(1527,196819695689804),(1530,140754468946125),(1532,1860105407789940858),(1536,11437373172956055117849),(1538,210015110225982),(1541,68725651202089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b405c80f90d31 0x15cc50f82f111e6 0x184c08240b98922 0x7c09780a30166) (w 0x37c0dc80b90866 0x1c40b38491003e 0x6c432640a3804e 0x4a4059c2c50672)) (q (w 0x28c09789f10782 0x2e600f802700e2 0xd6c3ca81bd0ea5 0x2cbc26982c50166) (w 0x124405c898d078e 0x28c4f883c102ce 0x1c400f812f004e 0x107c29c85508167))) (q (q (w 0x1bc4057895f1482 0x6c4356864d0d7a 0x1dc438087750a36 0x2cc3b5835b0372) (w 0x1c405189f10782 0x9e00f812f004e 0x27bc5c780b11531 0x6e450f88f304d6)) (q (w 0x7c1c1800103a2 0x572038c0271192 0x44c2df80a389ce 0x4bc3da87f506b6) (w 0x60388001003e 0x600088c9004d 0x7e08984810145 0x60138b350001)))) (q (q (q (w 0x25fa013c48110b5 0xc94193822b0452 0x2c00186cc80e3 0x2be03e87808147) (w 0x5dc03680670e89 0x96c48340b382f6 0x44c31540b985de 0x3a617585ea81bf)) (q (w 0x4b204fc183013d 0x10a422941298022 0x4a61f68128825b 0x4a209cca3f0be9) (w 0xbb450841298622 0x7cc11b41459252 0xb8417187a882bb 0x5ce25b837e82cf))) (q (q (w 0x271a0bfc0f31599 0x37c4074183840a 0x69e2be88ce81bf 0x1fda0d4c8c90ef9) (w 0xbf44ef41ad9192 0x76180801c8363 0x6e6188883b0b41 0x26a0dec94d0fe9)) (q (w 0x43eb41cf9172 0x77c43f41d186de 0x42d9878483bf 0x76071801c83c7) (w 0x7962708b271095 0x12b4359869b0a06 0x107c17d85aa83d3 0x1acc3e787cb09ea))))) (q (q (q (q (w 0x79428241f38dee 0x1a6c0d781e903e6 0x9c3ea84ad0d66 0x1cf40d7869b095a) (w 0x38c36141e58136 0xa6458f41e981ea 0x2ee20f9c5ab0b62 0x86c1e0835109c2)) (q (w 0x147428d85ad0b56 0x6620fdc82310c6 0x121c597420b8b1e 0x8a62be8ad48427) (w 0x79626981e50ead 0x169c2d1858b0fa1 0x8d60658bc88457 0x576178815d1485))) (q (q (w 0x1f400e80f50d85 0x8de171883e803b 0xd9c19e81870b5d 0x8ee03e8734830f) (w 0x8f616382b71101 0x202c55c80cf01d1 0xda40db867d0bc2 0x7c2e589e706d6)) (q (w 0x12e42bd84e7084e 0x3a63498026819f 0x4e621381390469 0x25ec1948bcf0489) (w 0xb84319863f0c3a 0x7e62a281f8846b 0x8a211ac2350d65 0x160c555422985c6)))) (q (q (q (w 0x9061638246847f 0x123c495856b12a9 0x93e2488022848f 0x95633d88631625) (w 0x441d583af08bd 0x9661f680130012 0x2f1212dc1f90f09 0x1ac391425f8226)) (q (w 0x2ce0ad817b0166 0x95a0bdcb6b1809 0xcf4483814b029a 0x724252414b8b06) (w 0x21120a6c3a10736 0xa740cf801b011a 0xc3c09b8135013e 0x18cc2e88c010652))) (q (q (w 0xb843378679103e 0x179a00dc11301a2 0x2ea046c58304ba 0xaf410440bb817e) (w 0x3a633980e8817f 0xc7a09ac4bb1195 0x6ac0b5413781f2 0x6ae2c18884833f)) (q (w 0x16120e4c2e3067d 0x16cc41642578b1a 0xe7416b84a484bb 0x123426f42678742) (w 0x9be0f9855284d3 0x1714440818314d9 0x4a42a288568307 0x9de2bb809a8253)))))) (q (q (q (q (q (w 0x261408f81c51245 0x23941b782f90f12 0x173c4c042879786 0xa7e3528512852b) (w 0xa8e21082c70ab1 0x49413488bd1171 0x8bc31642b580b6 0x1fc03b8047008a)) (q (w 0x2d8a117c70f0102 0xae638780030182 0x124022848510e9 0x11e427089ae8577) (w 0xcc4199856b06a2 0x114538862910c6 0x1c2c3878049008e 0xaec367822f0572))) (q (q (w 0xaf6006800b0006 0x11c15e82470df5 0x1b0a123c70f0092 0x91c39742bd8002) (w 0xb0e5b1870e848f 0x23ac37b86331071 0x8bc385857d017a 0x114023833306a2)) (q (w 0x12b445042c98e1e 0x23ac377882f0b32 0xccc1a8822f0afa 0xb5e3878045008e) (w 0xb2416b8bd90d9d 0xc00582c30ad6 0xae4123872b001a 0x40c38742478e5e)))) (q (q (q (w 0xccc1a880d88207 0x3400580030d9e 0x11c15c870b045e 0x1bea023c70f008a) (w 0x40c1238047162a 0x11c3688102808f 0x3345794047848e 0x3160db80c481b3)) (q (w 0x7b43858405062d 0x3fc3978b7d1342 0x1dc00182a10c5a 0x1acc31f808100fe) (w 0x89428e86ab0d3e 0x3fc3974103808e 0xc15e422f8c5a 0x40c123c00d0016))) (q (q (w 0x148c24588c08207 0x1dc02480430006 0xae608187030543 0x28c0678ac5045d) (w 0x230424884950d9e 0xe415c872b0a46 0x124021871b0e42 0x11c040807f00ee)) (q (w 0xc00581030e06 0xc00582bd001a 0x12541e740a3801a 0x100420180490086) (w 0x2d92081c6fb0146 0x1c0c089822f844a 0x11ec24585230e56 0x10c08183cf07a2))))) (q (q (q (q (w 0x100420180470092 0x108c1e740a38146 0x28c03b80490086 0x44c241822e8207) (w 0x1fc44c8699008e 0xc00580770102 0x122c08142b9801a 0x1ae400180a3077e)) (q (w 0xc006800b0572 0x12541df81028573 0xae436680a30006 0x40e006800b0006) (w 0x1b34089848116c9 0x40c15d86b90573 0x340058699044a 0x8d2161c0470006))) (q (q (w 0x124416187ff03fe 0x1a6402382250206 0x8d6001800d0016 0x8d435d88950571) (w 0xaec35c8043008a 0x1a6402382250206 0x116001800d0016 0x232435c80cf1131)) (q (w 0x1c6c39080390542 0x11c040807f00ee 0x91c46280150d9a 0x340058003008a) (w 0x10c24a83d48007 0x28c03b84230092 0xe02285230006 0x11d2005c3630fb5)))) (q (q (q (w 0x324407400d813a 0x10e243800c8073 0x140a022c0c91609 0x1d4a023c4eb030a) (w 0x92024c7a9015e 0x222012ca2b024a 0xc25240778006 0x206001878c80ff)) (q (w 0xf72044c0030f41 0xc0af409d8006 0x2be00183ae8147 0xf9a081c00307d1) (w 0xc1d5415f8006 0x8d60018626830b 0x1eca123c00306ed 0xc3e142a18006))) (q (q (w 0xaee00182d08573 0x22e2161c0030fb1 0xc23242c98006 0x54e001815285a3) (w 0x53208dc0030235 0xc01a414d8006 0x2ce00180b2806b 0x99a0e7c003039d)) (q (w 0xc14342678006 0xe00182b4850f 0x3c132807d0331 0x5340e0823480fb) (w 0x13c2e4414d84ce 0x17343308b4d0462 0x18a431783c31046 0x294c30d8113021e))))))) (q (q (q (q (q (q (w 0xb84068872712f6 0x23c02841c1844a 0x62449382310532 0x89417083291392) (w 0x23e2458bf880a3 0xb0a0c4c1eb0d55 0xd220f5c39316a6 0x2e40a542b580fe)) (q (w 0xbd401a846285af 0x124c18c831f0ad6 0x27a2078c89f01e2 0xb3403b42e78322) (w 0xdc41cd42cd85aa 0x99c0df82a1046a 0x3c00380fa8543 0x27e04f8b7881f7))) (q (q (w 0x14231856b0331 0x264017806f0212 0x7b40ff892d0ede 0x24b2017c6d50b1a) (w 0xb3403b82190132 0x82c47a837b000a 0xb7c3d5807d068e 0x1634182830f12f6)) (q (w 0x1bc31981e480df 0x1cf43ab80c9005e 0x132426786d50fde 0x8c04d824f08fe) (w 0x1f44538218805f 0xc0417f86c280df 0x1cc146802d00de 0x1fbc12786d5005e)))) (q (q (q (w 0xc1423f84cf0992 0x2172016c58d0046 0x2cc0fc402f815a 0x134c2c9801d08fe) (w 0x2a6c1278912803b 0x134c12d88570aca 0x2194361406f8046 0x2fc3b7813d03d2)) (q (w 0x210c09481e3049e 0x10d421b859309a6 0x229c3b740738046 0x1244056c0bf0133) (w 0x1e12084c25b0167 0x7b4101805d125a 0x18cc304831302d6 0x12b43f785030d36))) (q (q (w 0x3240d7810908fe 0x120427380730eae 0x1cf421984350faa 0xb202ec09b0046) (w 0x1e12016c02310ae 0x1ce011802d0166 0xba059c0b30045 0x96c127819b01f6)) (q (w 0x8c04d83050166 0x1dba017c07300ba 0x46c3c2813d017e 0xbc269824f003a) (w 0x164c04d802300ba 0x1fbc2a2802c803b 0x12440568b210f0a 0x15ac18082ff0d86))))) (q (q (q (q (w 0x2fe200ec023003a 0x160c56c402d8b06 0xb8c186862910c6 0xb202ec0c9005f) (w 0x18a402e87d50866 0x1cf406482e3061a 0x1f52016c7570922 0x2b43c2402f805e)) (q (w 0x11840cd856b0252 0x134c248802f017a 0xc345fc8628805f 0x10cc24388ed017a) (w 0xb8c2c1802d005e 0x26c011801d020a 0xb42c5806e803b 0x8c00e858d020a))) (q (q (w 0x20444a7402d8136 0x41401682370c5e 0x1dba00ec01d0b1a 0x1f5c14780231192) (w 0x146a016c001003a 0x148c13b402f8822 0x1be46287ce80bb 0xb2039c5370d51)) (q (w 0xb14541402d918a 0x2ce03d81ce815b 0x27e205fc19305cd 0x160c0c340fb807e) (w 0x46e29b829e8213 0x11b2094caa504dd 0x4f6209841108fa 0x1fa2037c00100dd)))) (q (q (q (w 0x1ac4341813d0da2 0x1f3a09ec7ed005e 0x1af43ba813d015a 0x1ba017c02f1046) (w 0x1f3a017c02f0a46 0xbe0178001161a 0x1fc4208840f00e5 0x43c2402f805e)) (q (w 0x42a586c280df 0x1ce07080f300de 0x2b63148863173d 0x205a011c5b30045) (w 0xbc4bf413d805e 0x61e017822682d7 0x199a0ccc02f0b89 0xbc03a419b805e))) (q (q (w 0x73e01785e080eb 0x19620f2c02f0b91 0xbc2dc41e9805e 0x35601780d483f3) (w 0x2a52105c02f1101 0xbc1b04219805e 0x8de01789b8844f 0x2902110c02f0441)) (q (w 0xbc5bd424f805e 0x9be01782ca84b7 0xdb213bc02f08a9 0xbc58f429f805e) (w 0x24e0178092858b 0x2022038c02f00e1 0xbc0a542cb805e 0x7ce01781f28297)))))) (q (q (q (q (q (w 0x298a11ec02f0479 0xbc00d42d5805e 0x33e01780ce8037 0x7020c1c02f0305) (w 0xbc02841c1805e 0xbe01782d680a3 0x24fa053c545014d 0x74a02cc0590112)) (q (w 0xaa403b41d38982 0xb9e27387de85af 0x7e626381f90d11 0x8d2177c89f0d9d) (w 0xdbc133839b017e 0x8d40c78344817f 0x226c133839b04fa 0x6f20c7c0010fa6))) (q (q (w 0x1f4c05f87b5003e 0x1d1c0c783510002 0x2fe00087d3029a 0xb6a0c7c2dd05dd) (w 0xd8c3e0426785ee 0x2fc3e2857d023a 0x1b3c10a8a1f0f6a 0x63a133c54b04ce)) (q (w 0xb9c446427d8a96 0xb6e23d858306c6 0x85450f87b50ae6 0x168c25680bf0f8a) (w 0xb760dc8761035e 0x1ec4e68a350661 0xe841cd81930396 0xa1405880010fa6)))) (q (q (q (w 0xbdc18b88010632 0x2fc2a582dd0d9e 0x151408a858b0372 0x1fdc13e87470a8e) (w 0x64c16b41b984ce 0xdd403480888327 0x64a034c3e10736 0x25e148828b012e)) (q (w 0x1ed20c9c583131d 0x15cc08a806905b6 0x168425684a30b12 0x7b40c987f70b4e) (w 0xe6c1d080970346 0x1f4c0dc80bf0f8a 0x2b140de40698002 0x2040c8885f0f6a))) (q (q (w 0x91c4f687b48103 0xb4c11a87790102 0x152c0c7874700d2 0x2fc3e280010fa6) (w 0x2065ce854880d3 0x15c4291804d0ef1 0x2912034c0690f1e 0x21bc25a40978af6)) (q (w 0xf541ff83d2817f 0x49405987768327 0x13c12040b384d2 0x6f61008a0a8373) (w 0x80608d82951115 0x12e406881ff0a6e 0x34410042418906 0x25ea100c4830972))))) (q (q (q (q (w 0x1d4a066c1fd019a 0x99e3ca81fd84f6 0x21b435b8215026d 0xc8c23742698a96) (w 0x8ec025427d8abe 0x2ba025c73b0e62 0x16c125423b886e 0x2d4416141eb83d6)) (q (w 0x8cc164805b04a6 0x7ae449849503d6 0x57c04e84dd04b1 0xf1429642338206) (w 0xc29188c9092a 0x2e32001c1eb00b6 0x43ea41eb8972 0x51a125cb350006))) (q (q (w 0x35c47140338066 0x2ed40d341478242 0x9662408b6c84a7 0x18402f82e9005d) (w 0xaac0d088b080bf 0x21ec49f892b0166 0x261c219802908e6 0x1e4a014c1250912)) (q (w 0xb1c11b406183c6 0x208c5cd8ad90d0e 0x15ec2fe86dd10c6 0xa3c078877e824b) (w 0x1cd403088a90ece 0x1cd20d0c735105a 0x101c04041e39296 0x1d9a142c25701fe)))) (q (q (q (w 0x1e3c25c88a9157e 0x1842bd87350342 0x5fc47941a183c6 0x1d9a0bfc77f0e9e) (w 0x25343c841e391ee 0x6bc24080de8517 0xa2c0d080df8192 0x31a145c59300c2)) (q (w 0x7043c784d313da 0x6842c980610e0a 0xa2c3a787eb0ece 0xd4400f81a08523) (w 0xc742c980610576 0xa2e145874f0522 0xa462c9806115f5 0xb8c2c18b09061d))) (q (q (w 0x1e3c3c180d1084e 0x25342488791123e 0x1e042b982910fd6 0x1840d0812f0516) (w 0x77c0bf428b8b26 0x6840978a1f05e2 0xa2c3bf87e702ca 0x44c240822e82ff)) (q (w 0x25343c8817f0f02 0x5fe0d0859300c2 0x5944568ba11599 0x77c0bf876683bf) (w 0x267a0bfc28b0efe 0xc6418b88dd1036 0x2042d041df8ace 0x8e40ef85a317ea)))))))) (q (q (q (q (q (q (q (w 0x1840d0812f02fe 0x2bfc145877f0b26 0x19e2040c59300c2 0x32c563878104be) (w 0x2bfc3c782790976 0x4bc4a687910902 0xa2c3bf859300c2 0x6840bf874f035e)) (q (w 0x1bc0f18081000a 0x1861128994800b 0x1be2bd8b771601 0x206241801b0dbd) (w 0x1e4436e848b03f5 0x15ec25c8bd90b32 0x1d9a0bfc0050f26 0x143c988c915c6))) (q (q (w 0x143c9874f0982 0x1d9a0efc17f0f1e 0xa4c3bf88c9051e 0x1e4c0bf878f03be) (w 0x209c4d0417f800a 0x143c981df844a 0x78e3bf817f0f02 0x23243c780810639)) (q (w 0x1e4c0bf87810342 0x1dfc0f18767000a 0x1433587928103 0x8be3ff876683c7) (w 0x1a5c0138791166a 0x1e0436e86e71046 0x143c984c102fe 0x78e0f181a1035e)))) (q (q (q (w 0x5fc3c08ba1045d 0x165436e88230e9e 0x2040f1857b0a6e 0x2ac2117c0050f26) (w 0x5cc096888714da 0x1e3c0f680bd0906 0xbd44b683170632 0x1a8434b822f159a)) (q (w 0x1b8c37388630ce6 0x1e1c38285950dba 0x5fc3c0857b0342 0x2040f185370e9e) (w 0x1e42096c0050f26 0x17a45a58783158a 0x12b425c878f01ee 0x6840f1874f025a))) (q (q (w 0x140bf87810f26 0xb940eb40058102 0x9ba040c0bb01f6 0x154414c80bb812a) (w 0x12344b340fb8aa6 0x154c05d8550825b 0x64010824482e7 0x8630881988033)) (q (w 0x2620bfc05d0edd 0x4dc35b4099809a 0x5ca01dc86d0076 0x8e40cb8109021a) (w 0x190417186fd0706 0x1b9435a86dd10c6 0x4263a88537100a 0x4243b285230059))))) (q (q (q (q (w 0x4c439841098ea2 0x22a433d86730d2e 0x4ac36e86e30dce 0x14dc3b084b90b2a) (w 0x8e4456803a8263 0x23dc3b2857d0262 0x109c376403b8212 0x2e8426981cd0cda)) (q (w 0x1bc417487e7115a 0xaec2c183510b5a 0x42615c827b0b66 0x168c2d38567040d) (w 0x27408185b30212 0x4265d088ad0fce 0x4c611f8b570ddd 0x14f40c584b90886))) (q (q (w 0x2f455b8a8b1596 0x15f4002827104d6 0x23433186fe826f 0x76c14e836710c6) (w 0x94c36e86e515ae 0xe8c3258137100a 0x542be85371742 0x2e843f388ad0212)) (q (w 0x84116403b8076 0xd8c1b381f5012a 0x76c56b8709053a 0x65c12980c31736) (w 0x5ca010c5370afa 0x16b4086815106ce 0x1b9441188630d6a 0x8e401085fd0dba)))) (q (q (q (w 0x8629b857d0706 0x12b425c8b2f0f45 0x1b7428885950766 0x15ec29b81fb0d3a) (w 0x1abc55e8b7c811b 0x2b6437786f30d3e 0x15ec04687a51602 0x1da446e87a70a6e)) (q (w 0xe6a046c5750a46 0x16b4158809586a2 0x1ffc3b440c38aa6 0x1bcc35785750a46) (w 0xecc109410995b2 0x12e434f87a30a22 0x1ffc5b786ab095a 0x2e1c3b482250a6e))) (q (q (w 0x2343ca81090f4a 0x15cc1c188970af6 0x42632f8198811b 0x2fac0de82eb0431) (w 0x9f434285d10c3a 0x44c1128329055a 0xca09bc4e70902 0xf5445283d30142)) (q (w 0x28629789008067 0x23604680010f31 0x15ec5674197892a 0x12443d181970e6e) (w 0x686046848b0f4a 0x176c0e6cbad0b55 0x122c3d2842709ce 0x75e04684910f46)))))) (q (q (q (q (q (w 0x1e544f3884f1745 0x139c0cb873703ae 0x12443d1848b0f4a 0x31410c41d7811a) (w 0x11441da81e9003e 0x19ec2e8880b0d1e 0x44c4f386850cfa 0x1cdc23d879b0e12)) (q (w 0x1e9421384e7032e 0x2e4c2bf85810916 0x23424887a30af2 0x6843d381d7112e) (w 0x247c3ca41e38002 0x75c2c1810503c6 0x43cc81a10f4e 0x236046848b032e))) (q (q (w 0xdac10c82211679 0x68625c8594832f 0x14720ebc2470009 0x13a425441e3843e) (w 0x2be4065841483eb 0x81e3dc82670f6e 0x84e04e815f09ad 0x88607c845d0465)) (q (w 0x136c3f38a6f0425 0x39411042138a96 0x8864368441063e 0x2f9c36e800b0209) (w 0x13742ca82930bd2 0x40c0af85370af6 0x85401b8bdf013a 0x152c109886d0442)))) (q (q (q (w 0xaf2005c273095a 0x26c39e403790da 0x1be29b806e8427 0x6dc35a86f10251) (w 0x1a0442783f904ee 0x6c4a9836b1476 0x7c08989e705c2 0x34427384270906)) (q (w 0x2345f087648037 0x12643dc867f0036 0x4a627387e50e5a 0x232110c2e30bd5) (w 0x1fdc21382210076 0x16ac3778523118e 0xb64082858309ce 0x176c3fb403b82ca))) (q (q (w 0x88604682f1118e 0x12ec090c6710241 0x6bc27388c70fee 0xc3a582210902) (w 0xee291803b0eca 0x1d2c0948ac50209 0x108a01dc03b0f72 0x16c01983d50326)) (q (w 0x23243fb803b092a 0xb1456c40338a46 0x1a3c3788a7d018a 0x279c12a884f0be6) (w 0xdac08984e708fa 0xca00fc01f06d2 0x154a019c469078a 0x14dc549816b056e))))) (q (q (q (q (w 0xee11281bd0372 0x18fc49c889b0209 0x90c35987a503da 0x89415b8359161e) (w 0x16e089895b0c2a 0xf0c2d980950289 0x249c0dd82b10faa 0x5ac175865f03e2)) (q (w 0x1fe402d81cf0332 0x1af40dc81bd0076 0x8944ad86150d3a 0x44c3f0810f007a) (w 0x2400883ac8077 0xb840e9405b8026 0x3161b1817a812b 0x412087c2af0e61))) (q (q (w 0x13ac11b411397ca 0x2bd2094c42109ce 0xb1428d81e903ea 0x16ac111855b0afe) (w 0x198c0948b670b62 0x107c33d882310c6 0x76413041298842 0x190440381c90626)) (q (w 0x161c0b486030c0e 0x82c31084b3029e 0x152c002407580ea 0x53e044839a828b) (w 0x139c2ed85830399 0x1d24213891f0e76 0x5ae000873c82d3 0x122c248874702d2)))) (q (q (q (w 0x16cc0b541698ae6 0x25320b4c16902d7 0x2d43a4417b82d6 0x1cec0b4873902f6) (w 0x72c1cf40b58b1a 0x20dc03d80830552 0x167c157840913aa 0x27ac2a3858d0b12)) (q (w 0x2d439982d31282 0x1cca03dc9eb0a8e 0x140b58afb009a 0x28c26c407b80f6) (w 0x95c10a85470502 0x20e44d828501fe 0x28e2d18bf509b1 0x2f4229895b0cdd))) (q (q (w 0x1ce403d8b93063e 0x109c46e847b02d2 0x2d63a3894d0e92 0x14bc05a81ed1051) (w 0x5a439c807b0b42 0x2d457d8732816b 0x6600c8050816b 0x25f207fc0690f45)) (q (w 0x18cc31f861d0032 0x8943ff81ff0d66 0x1eac125876e8033 0x64e144800482f7) (w 0x48625d84e70241 0x14720ccc2630009 0x2ba400241898312 0x6ee1b789ac8373))))))) (q (q (q (q (q (q (w 0x120dec20f0009 0x83400241c9842a 0x73610880048397 0x120e7c5470009) (w 0xa34002406d80da 0x766139821683a7 0x120f8c2d30009 0x1ac002420d84ca)) (q (w 0x83e2a2800480d7 0x12108c2cf0009 0x19c002421584fe 0x85e46c800480cf) (w 0x12110c9d30009 0x45c00242239366 0x8b611a8004822f 0x12117c7730009))) (q (q (w 0x2004002410b8216 0x8d64d280048467 0x1211bc9dd0009 0x21c002424584d6) (w 0x8ae1158004810f 0x12123c2870009 0xb34002424b9796 0x1f603e800484ab)) (q (w 0x120a6c14d0009 0x63c002425f8542 0x9861348004831f 0x12053c0a70009) (w 0x43e940058016 0x92e2c4824a8017 0x98e3a587fd00c9 0xbdc0e4831505a1)))) (q (q (q (w 0x9a65c8874a84cb 0x9ae0e481cb0475 0xd8c44684e70d71 0x11ec24385830982) (w 0x6bc0a980150182 0x9842b580f9036a 0x39443680f1063e 0x4144558005062e)) (q (w 0x2b7c5e440e58882 0x3920dac1af004e 0x1a5c08d40e59136 0x1ae40d784c1004e) (w 0x1b344b68487070e 0x5540af809d0206 0x3c4436826502a6 0x7240e5826b000a))) (q (q (w 0x27636880e503da 0xdc07c81c9063d 0x166a01bc09d028a 0x7ba04ec4b90a6e) (w 0x304138869917ca 0xbdc18f81c9042e 0x122c00640e58632 0x16cc00a80cf0d72)) (q (w 0x192c1d680af00e6 0x3f40a28ab70746 0x4bc19080e5006e 0x6d44c687f8801b) (w 0x16cc03282630976 0x3c09780e5017a 0x27cc35887fe801f 0x6d43b787d50916))))) (q (q (q (q (w 0x1d5c25d81af0466 0x2dc17b80bd001e 0x120c00080e501c2 0x33e0f68b8c801f) (w 0x2f400784b9062e 0x3e24180e505ee 0x16543bc895b0db9 0x14dc0de84c10af6)) (q (w 0x2c1c183171706 0xbdc070800f0ec2 0x1fd2007c0e5006e 0x165436e8259011e) (w 0x14dc2b584c10af6 0x2c1c183171706 0x3407987610392 0x38601b80e5001e))) (q (q (w 0x14dc2ca8bf90db9 0x15d413184b90afa 0x4c207ec56b0916 0x120c3fc84b90a6e) (w 0x4c62be86648237 0x109c098813900c9 0x3f408d4131817a 0x2f42d983170262)) (q (w 0x340e48007025e 0x1e07080e5001e 0x1f5459a89ed0edd 0x4140008007158a) (w 0x3c00681c91136 0x1b74431823e800f 0x1d1c0b5874b108e 0xdc07980ed0e62)))) (q (q (q (w 0x1d22006c00701ca 0x211c38886dd011e 0x1d2c39880b70af6 0x2f401b86cd0e8e) (w 0x3e07281451516 0x218c24789d90355 0x211c38886dd0d72 0x541d680af0d6e)) (q (w 0x3c0c7889f0b06 0xdc2d981451516 0x3400380e5017a 0x3e0008212801b) (w 0x302a006c007001a 0x2be3a5873304d2 0x5404ec57b0139 0x16cc057889f031e))) (q (q (w 0x72454580010426 0x6e444d814503da 0xdc003800d020a 0x2740c7400781ca) (w 0xdc18b814503da 0x1c07280ed0182 0x1ee40aa8a1e801b 0x1c07280dd001a)) (q (w 0x342d9800e801b 0x43d5400d825e 0x15ec29b8ac2801f 0x1ce43a3816b0e96) (w 0x2760068037000e 0x2be25c84831719 0x1e205bc1ed017a 0x5405888e50c1a)))))) (q (q (q (q (q (w 0x287c12281c9016e 0x27400680e505e2 0x16cc01b8145000a 0x39405e80ce800b) (w 0x1b7203cc4b90906 0x81c2b58847011e 0x1e444d8317020a 0x1ee4133857b0972)) (q (w 0x2740038305000a 0xd440b740058b66 0x1b7419788e510c6 0x14dc36785950162) (w 0x15ec3b081c90982 0x2e0c5cc82f1143e 0x3940a280050f6a 0x1601b8001000e))) (q (q (w 0x28e203cc0e9158d 0x9140e486c30162 0xbc45188317144a 0x340008005001e) (w 0x160728037000e 0x12ec05e80791409 0x3940398757035e 0x1403480010426)) (q (w 0x168c1314007806e 0x1dea006c4ad0972 0x4142b3823313da 0x25343fc80a10b42) (w 0x3e29b852f000a 0x19f44a0880b0285 0x139c33f89e700ca 0x51407280bd001e)))) (q (q (q (w 0xdc0028069000e 0x1e2007c5370a5e 0x1edc1338073835e 0x159c256823302ba) (w 0x2f418285a11282 0x51401b806901ca 0x1c002894d025e 0x23c1318570811f)) (q (w 0x5140728537001e 0xdc0028069025e 0x8943bd400f8a5e 0x1bc5b7808f8f6e) (w 0x148c131815d0972 0x4bc0a280e50ae2 0x14034894d0906 0x2314003409d806e))) (q (q (w 0x218c53d839a8163 0x144c50e869d0562 0x2b6411f87b6816f 0x2b1c047851c8183) (w 0x1bbc379880b0d5e 0x159c082800d0182 0x2dc0f683171136 0x2f4058852302ba)) (q (w 0x2534097814501ca 0x140078069000e 0x20a006c09d006e 0x342c1810504be) (w 0x1c0028037013a 0x15f43888194801b 0x226c08280b50e96 0x1403480bd0392))))) (q (q (q (q (w 0x394003800d006e 0x2d40f5874a801f 0x25343a4847d017a 0xdc00280e500d2) (w 0x1b3417b831703da 0x340038145001e 0x702002c0051296 0x344529804103fe)) (q (w 0x36002808c800f 0x1d8c09b84e715a5 0x232007c6fd0eb2 0xde0f68203062e) (w 0x2c02041c24b1729 0x1d5a047c57b0a6e 0x23143b2409d8002 0x93428e40b18a46))) (q (q (w 0x1bcc34f86af0a26 0x23c56c82b10dde 0x14dc291812b0af6 0x1d32047c09d0162) (w 0x2ca2058c08f051e 0x1d3205ac9a10972 0x234002808f009a 0x16cc04e40b18162)) (q (w 0x1d9204ec0b10eca 0x43ab80b10da2 0x4142c18b228183 0x1d4c2ed891f05be) (w 0x1cc42738427001e 0x1d844a6894b0ec6 0x27400087570182 0x23c3a680b10eca)))) (q (q (q (w 0xdd4108839a801f 0x412047c1d70592 0x19c044409d8366 0x48c116816307ca) (w 0x3ac2498141023e 0x262c09d4089838a 0x3ac00740b1836e 0x30625684c108ce)) (q (w 0xf0c27c865f169d 0x16ac2d685510aa6 0x1ad434b806f0a36 0x2d8401f882310c6) (w 0x2dbc36e86e50dce 0x15ec1d980c10b2a 0x2b6c28840c18a6e 0x3062bd85370182))) (q (q (w 0x492067c0f10119 0x1de406080dd8e4a 0xc1401040e18182 0x3862c985b501c2) (w 0x1407380970ef1 0x25e06080e1011a 0x38604680911135 0x414070828f0ef1)) (q (w 0x5ca072c0c1012e 0x16ac4a7835909d6 0x208c43186a10d6a 0x47436e86e30dca) (w 0x8e4392857b0a6e 0x407080030f6a 0x30404b810501ca 0x3fa001c5930b6a))))))))) (q (q (q (q (q (q (q (q (w 0x129c37186a1129e 0x43e9814d0a7e 0x25c06e8104812f 0x843bc40c18006) (w 0x1f4c04b81050182 0x20b4001800100d2 0x6340b940038006 0xe24a80028043)) (q (w 0x1df400180330339 0xce24988dd0006 0x4019817f0fad 0x1743bc40338006) (w 0xce00180330fee 0xc0008b831295 0x2c1c01e801880d3 0x2c5438a409785c2))) (q (q (w 0x14e416540c18e5a 0x2c6453681e301a6 0x18cc34f86af1362 0x1bbc379842d085e) (w 0x3c56c8b230dee 0x414044858305c6 0x1fe402684e7048e 0x9743f287b90052)) (q (w 0x8e40ff80690006 0x25c060809b0066 0x4001812f0066 0x1df2001c069019e) (w 0xa600288a9009a 0xce13a84eb0709 0x14c04586630aa6 0x15442d585ad02a2)))) (q (q (q (w 0x218c35086b50a26 0x1b7437186e51046 0x14ec014857b0342 0x1640594029800a) (w 0x26fc015819280b3 0xe5c09688bb054e 0x9402b82c9038a 0x52402c82fd1456)) (q (w 0x1ee414d812f0ff2 0x4bc2c182e30032 0x1cb4014808d0882 0x15bc3be80010fae) (w 0x1ee2012c0031296 0x1cb409782470032 0x4143be80010fae 0xc014808d004a))) (q (q (w 0x26a200cc8a91146 0x86c3be82b10a46 0x2340c4804d0412 0x6600180190052) (w 0x13ac012c08b0175 0x16ac2d685510aa6 0x1ad44a789a102a2 0x1b9441188630d42)) (q (w 0x14dc0d086dd0dc6 0xa404680190af6 0x1972001c0030002 0x49c1e186cb15a2) (w 0x154a00cc8230a36 0x1af407d40298532 0x18c10281f70032 0x42200cc94f0a26))))) (q (q (q (q (w 0x22c2a883c30842 0x1a8441186c10a36 0x2c6400c402b8d3a 0x13ac2d68ad90056) (w 0x8d43bd40198b56 0x258a015c17b1286 0xe945e0823d0dfe 0x2fba02bc4eb0a2a)) (q (w 0x7fc02b869d1046 0x4141b1810d0056 0x14c429c80a10a76 0x422080230032) (w 0xd442d5866315b2 0x250c39440198b5a 0x11040118ad90032 0x1ffc02e877a8033))) (q (q (w 0x250c3ea808f0f6e 0x114a015c4410046 0x2842568513060e 0x19b41718105018e) (w 0x253c015842708fa 0x1bc4405869f0d5e 0x8c00c86ef0de6 0x28a00cc4410002)) (q (w 0x159c17a80ed02be 0x7b401b8533063e 0x14ec2d9889f016e 0x6404680050426) (w 0x662208001025e 0xc4a585b30135 0x4368876e8007 0xac5cd877c8057)))) (q (q (q (w 0x13040ea813c8057 0x3e40078699035e 0x1c043b880bd01ee 0x118c243877a806f) (w 0xbd43b58035018a 0xc7c18c88f30ad6 0x4743748609006e 0x3c439985b30efa)) (q (w 0x1dbc43682c10566 0x2bfc002802b057e 0x16cc22c402b820a 0x2bfc0f680010ede) (w 0xae01582f3062e 0x1ccc2d980af0ef9 0x15ec05b40358006 0x7b401a80050a76))) (q (q (w 0x1de45f280bd1136 0x16340b840378056 0xd401b877d04a2 0xac3bc8a2503c2) (w 0x2f9405e82f30006 0xc40ec889b03da 0xc60028be51136 0x13140a5805f033d)) (q (w 0x5c07980b9001e 0x1dac05e869906c6 0x287c18f82df05ee 0x19043048091062e) (w 0x1dc40d386dd0dd2 0xac3bc80050e02 0xc408280030e66 0x141608a168057)))))) (q (q (q (q (q (w 0x1ad437780c2806b 0xd401786450c86 0x160c29d87010ee2 0x41400283630b66) (w 0x5c079800f0062 0xb7c17b876b0d32 0x1df418b8a1f063e 0x14ec05b40178056)) (q (w 0xc40828583000a 0x5c0f685b3005f 0xba00bc02b0efa 0x5c17a831703da) (w 0xc5c0f684590b66 0x1dea00bc01705ea 0x43b7402b929a 0x3dc0074017802e))) (q (q (w 0xc60e68086805f 0x1dba01acb450c29 0x7340c94037851e 0x1334007405784aa) (w 0x1760bb800e80b3 0x1c3202fc17d001d 0xf601e803f132a 0x1f2034c0011705)) (q (w 0x120c09a407d85fe 0x22623e8120810f 0x3a028c1ff00a1 0x5b4007408b82b2) (w 0x25e0ab800e8123 0x3a04dc15b001d 0x1b400740a389aa 0x2be071800e80db)))) (q (q (q (w 0x3a059c4d3001d 0x3d400740b7838e 0x1ae035800e8173 0x3a033c067001d) (w 0x5e400740bb837e 0x3e0ba800e8183 0x94a061c16502c1 0x20ac3b740c586c6)) (q (w 0x7c3ea848b114e 0x143e587150f56 0x2cd40e1401f8426 0x1dba00fc01f05e2) (w 0x7e002801f009a 0xb600f802d0f31 0x1b4a067cbc70e79 0x148c01640d3895a))) (q (q (w 0x1f5c45480ce805b 0xb600f8799005a 0x1e6401682410edd 0x120c4bb40cf803e) (w 0xb8c3dd8251095a 0x1a9431985cf061e 0x2c6406ec0d10d4e 0x110406787d70046)) (q (w 0x1e64016876f03fe 0x34c56340cf803e 0xcec16a8a5501a2 0x1f2c38a848314d6) (w 0x18c42e780dd0a76 0x2843dd82e3061e 0x14dc3eb84410046 0x1e640ff80d1019e))))) (q (q (q (q (w 0x33e016876f003e 0x8c067894b0e79 0x8e220801f0f32 0x8c3eb85370169) (w 0xb43b7801f0f32 0x7c464800a803f 0x124404c80048047 0x23fa005c01f0016)) (q (w 0x1bcc31f86af0156 0x1e6200fc23f0dee 0xd3200ec00b003a 0xb6106807d0136) (w 0x1f5c00580370f31 0x842d6400b803a 0x218c35a83590b56 0x8636e86e51046))) (q (q (w 0xd12005c0230015 0x72011c0c1042a 0x28c2d3401d84ae 0x1f605985a2806f) (w 0xad204cc08b0029 0x8dc00a83010116 0x19e033806b00fe 0x1da04dc2f712c1)) (q (w 0x8b40a740ab816e 0x2d60eb80bb016e 0x8a016c2ff0059 0x83c1c04023812e) (w 0x168408085a2812f 0x25e0e780968183 0x29c45b80070229 0x2fd42d18059016a)))) (q (q (q (w 0x452067c24b0b42 0x13f4028405980b2 0x10440f85cd1022 0x25f452986290c5e) (w 0x121c01a404181ae 0x4cc01d82310866 0x89405480db00c2 0x1a9c289403585c2)) (q (w 0x7fc52786be8077 0x2441a240518a6e 0x34e10f83b880c3 0xe841cd80b700fd) (w 0x15fc27585aa81b7 0x197433081e903ca 0x11f403480da81bb 0x156c2c181f5020a))) (q (q (w 0xf0c2738ad903e6 0x14c331824f01ba 0x208c431851b02a2 0x1a7415882b30cf6) (w 0x144c1048421083e 0x4005853b115e 0x1d2a070c08d0406 0x26c18c40e382d6)) (q (w 0x2ab2032c065172e 0x2314005409b827e 0x148c45680650002 0x194026801680cb) (w 0x38c06d40e181c2 0x160c0fa81050902 0x139c56c81f30ab6 0x198c12780dd0786))))))) (q (q (q (q (q (q (w 0x218c0a8851b00a6 0xacc34e867b1046 0x253c210841f0562 0xc04688af0412) (w 0x5a071c0010016 0x7f4032811313da 0x384071802f11e6 0xca032c0010016)) (q (w 0xd642a985510cc6 0x15ec29d8b7d0b56 0x1a8436e88631046 0xce37286b50dc6) (w 0x234070c203131d 0xcc3db40e38af6 0x1bc561803f0fc2 0x12e40d0848316de))) (q (q (w 0x2b62019c57b0a76 0xcc037c7f510c2 0x2cd404d857b0a76 0x38c0018017115a) (w 0x7f2019c04d00ca 0xbc4798113018a 0x2c01980e1011a 0xbe032857b0002)) (q (w 0x3741e1808515b1 0x54428d80530cc6 0x107c159882310c6 0x22bc104869d0842) (w 0x14ec019c203129e 0x12ec065807280cb 0x23143fb874b0ff2 0xc00b8b350a46)))) (q (q (q (w 0x40058065011a 0x283a017c04d005e 0xb0413a83f10bce 0x2b5c0298bbf0a22) (w 0x263c5cd85ab02a2 0x1b7443188230a76 0x1b9435a86e30d42 0xbe017857b0bfa)) (q (w 0xce29d80330119 0x124401988a7002d 0x372017c04d005e 0x15441e1841f0842) (w 0x14c0a88b4d0cc6 0x208c43186c10a36 0x144c50e869d0d42 0x13601084a68067))) (q (q (w 0x202c34f82770a21 0x14e37b86ef0c66 0x2a02cc0a300b1 0x672032c00111ee) (w 0x2343f2872d0036 0x67200dc02f000a 0x49a039c58315b2 0x111c077826d03ee)) (q (w 0x1bcc02985eb0d5e 0x160c17180730dde 0x34424187e50e5a 0x8bc0c880aa80a7) (w 0x4140e88bbb11ca 0x23400d87b900a6 0x1d2c005802f000a 0x6bc044819c8037))))) (q (q (q (q (w 0x1943fb874b0036 0x1404680010006 0xdc1c0401b805e 0x92c060858b012e) (w 0x6bc044802a806f 0x1ccc04685b3006e 0x6c00b877d0ef2 0xc000800b005e)) (q (w 0x60c01485ac8037 0x10ac52b809f0162 0x1ad41d283b50852 0x14f443185d10d42) (w 0x1ba437186e50316 0x68424180d10dba 0xa629b857b0506 0x14dc2bd8b3500dd))) (q (q (w 0xbc002808d0052 0x29a2014c01b0006 0xb2c3d789790532 0x10a4215809f0162) (w 0x1ad410281f7076a 0x62c29e88630ba2 0x1b7437486e50402 0x2340d0848301a2)) (q (w 0x1c043bc87330a6e 0x15ec01480170ee2 0x1b1200bc0030036 0x52014c0af0172) (w 0x19a00ac0af0172 0x22c0c2402b8f7e 0x17c233805d00d6 0xe433b811c806f)))) (q (q (q (w 0x14e000800a8073 0xb63ce802d006d 0xde4a08883014d 0x25e453482c70431) (w 0xaa02ec2cb0b76 0xbc002402b80da 0x8e011822c80cb 0x19e34e88630bc9)) (q (w 0x1ae28986a10d82 0x232036c441002d 0x1be0178005051e 0x2f044b1406d80da) (w 0x216001874a80e7 0x534087408980da 0x16cc1258105018e 0x1b44f6801a812f))) (q (q (w 0x40058089012e 0x1ce204dc02f0882 0x22404b85830032 0x26c01780010016) (w 0x23400387b88033 0x1b400d802f000a 0x163406740078882 0xbc002808d020a)) (q (w 0x25e000800b0b66 0x28345358a6d0415 0xf404dc10d0d0e 0x218c2fd85cf1022) (w 0x18a4318862f103e 0x1c04b82e3061e 0x34450083a5076a 0x7fc00c812f0906)))))) (q (q (q (q (q (w 0x6c0178005011a 0x22200cc44100da 0xbc00c80b50b66 0x189204bc0010016) (w 0x1604257826d0dde 0x25c068848303fe 0x6c0178005011a 0xfda04fc44100da)) (q (w 0x186c318823d0bf6 0x28e0cd871d061e 0x28c2bf853100d5 0x239410d8107013e) (w 0xc840ff81051786 0x2d42d987e50e5a 0x344000800b0032 0x23450083b7076a))) (q (q (w 0x1b400d802f000a 0x1ae04b84830882 0x17ec2e788110135 0x18a4318862f10c6) (w 0xed403582e3061e 0x25c24180d11402 0x2d42d9872d0fca 0x7fc000800b0032)) (q (w 0x6c0178005011a 0x1ce200cc44100da 0x1b400d814d0082 0xbc002808d0032) (w 0x400580890b66 0x35415240418882 0x208c1aa88110db6 0x26c40a386290c5e)))) (q (q (q (w 0x10408281670b06 0x1104036801b03fe 0x14046801901ae 0x23c0b44041805e) (w 0xbc02080890b66 0xa7a020c0010016 0x18cc15b89a712fa 0x414050803b0aa6)) (q (w 0x60404386ef0d7e 0x17d45068a57008a 0x9b43488b55074a 0x6bc0ff84bb01ae) (w 0x140468a010032 0x120c036801b005e 0x400585b30082 0x464049403b8882))) (q (q (w 0x1a035c10d030e 0x1ac082803b11ca 0x283402281070302 0x18dc2fa86910dde) (w 0x9b41d283b700f2 0x1042418a01035e 0x2c00c84bb01ae 0x1404681ff0002)) (q (w 0x1104036801b005e 0x2e0018738800f 0x16200cc0030df1 0xbc03481170496) (w 0x1f200dc593000e 0x6c001816b00f6 0x10600187468077 0x1404681df002d))))) (q (q (q (q (w 0x1c3da87f7005e 0x2c8c21288a0808b 0x12c5a5874909ce 0x842ca8805095a) (w 0x23417081df0a6e 0x15ec37c802f000a 0x114001874b0e72 0x69201dc03b0706)) (q (w 0x1d2c003874700de 0xc0b440458006 0x7a201dc03b008a 0x218c408825b14da) (w 0x8c2022c6290c5e 0x89c0cb821d0266 0x18dc30b86ef00ba 0x2d1c066897d0a1e))) (q (q (w 0x2d2425884bd008a 0xb8402881110546 0x14046853703fe 0x1ed43fb80170af6) (w 0x116003802f0e4a 0xb601784910059 0x1dc0cc806103a5 0x2ec05b822d00fe)) (q (w 0x8a403385128097 0x77c386853700a2 0x342bd838303fe 0xd4046400d805e) (w 0xbc00687b9000a 0x132006c03b008a 0xd629b857b005e 0xd401e82ed02a1)))) (q (q (q (w 0x34002808d0706 0xd440f34035805e 0x15ec0168399095a 0xc4362403d8a6e) (w 0x6641a280910116 0x2ec05b839500ee 0x36c0248029007a 0xa601781f1066e)) (q (w 0x81414b86330101 0xf60ed8b9b0dd2 0xa43d488050d46 0x23401a876b0a6e) (w 0xec022800d000a 0x15c0814029805e 0x10341b9808b0686 0x88c0168399001e))) (q (q (w 0xd12007c02f03e2 0x1dc0cc80310132 0x3c05d80b7072a 0xac06d8223002a) (w 0x7a007c02f03e2 0x2b143fc84870866 0x1ee43be800f020a 0xec022800d0052)) (q (w 0x5410681d2801b 0xac025805f0046 0x15ec2788ad6801f 0x77437740158a6e) (w 0x562bd80150b56 0x5442a980470049 0x1a5c5b085ad0aa2 0x1b9c41188630d6a)))))))) (q (q (q (q (q (w 0x542ca86dd0dca 0x15ec1c1802f0a6e 0x744007401580de 0x4141718b22801f) (w 0x1604272849b001e 0x14bc1fe853103f2 0x543fb8005011a 0x12b4017800d000e)) (q (w 0x8e00381ac803f 0x1b042a884fb0251 0x7fc289869d0d42 0x1cb400f80230efa) (w 0xbc00a8005011a 0x3c110840c803f 0x276c039400f83a2 0x34c28a4025911e))) (q (q (w 0x1a7412182490a1e 0x4a42a786150c52 0x14e40ff8007004a 0xecc57e40258a62) (w 0x1a741878515017a 0x1fe421981fb0c52 0x160c17180250902 0x14bc00781050922)) (q (w 0x8c3be81ff0e5a 0x14046803b003e 0x3400380150fee 0x1204094400d805e) (w 0x1a8436085510066 0x7fc00685130d3a 0x1404680230efa 0xec01780150e5a)))) (q (q (q (w 0xe0c00e8104801b 0x2cc4a0400f8166 0x220a00ac00d0036 0x364038401d8b66) (w 0x1bdc21086330c7e 0xd8c17184b5017e 0x542978005011a 0x3400d802f001e)) (q (w 0x74053400f8076 0x6c0178015001e 0x16cc01b400f801a 0x3c2d980b4802b) (w 0xe8a006c02f001a 0x92c0e7800f8022 0x2504441822b0216 0x18a00dc0b30b66))) (q (q (w 0x1f9429b851b104a 0x341d387dd0036 0x360298007005e 0x6743be401b81be) (w 0x7600680390036 0x15ec33585370041 0xbc00e80850032 0x250200cc001001a)) (q (w 0x14c01781cf099e 0x8ec02186b8803b 0x2402d80110036 0x92c00e8013116e) (w 0x64008c5b31106 0x660298003005e 0x2543a580c90151 0x64008800d03fe))))) (q (q (q (q (w 0x234029802f0006 0xf402a401180ca 0x5200cc00d0cd6 0x14c01785b30106) (w 0x1ee41478018802b 0x234008800b002a 0x2b4082400b80ca 0x250c0a687f5013a)) (q (w 0x7fc04a806900a6 0xbc002808d002e 0x2a2008c007001a 0x14046801116ba) (w 0xbc00580170f6a 0x14a005c00d000e 0x11c0b940118da2 0x2d8443186b50d2e))) (q (q (w 0x1b94373803f052e 0x2e6c0ed85370dba 0x6a42bd84c10cd6 0xbc000800d0022) (w 0x12fc53680748003 0x2044027810d0d0e 0x18bc18488630d2e 0x27408286290c62)) (q (w 0x3406481af03fe 0x40178005011a 0x7fc02a800c802b 0x164406183448033) (w 0x6ec0d889d7130a 0x340e882f91786 0x7ec314400d80a6 0x34082809d0b06)))) (q (q (q (w 0x292006c0190472 0x1fe4240801503a2 0x23400c872d001a 0x411c802f000a) (w 0x212006c00b0006 0x124400640158d46 0x23400081ff002a 0x36008802f000a)) (q (w 0x23400b80190081 0xbc003800d000a 0x9c5de809c8023 0x12b40d187f5123e) (w 0x45c0eb848b0e8e 0x1fdc03488dd011e 0x5c002808d0022 0x1c017800b001a))) (q (q (w 0x64000400b80a6 0xbc002808d0fca 0x1c3ee80030e7e 0x2400740018016) (w 0x74441824b0026 0x2c3ee80010b66 0x17800700a6 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  intro h28 h30 h48 h50 h51 h56 h58 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u50 Z2648 50) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2296214 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u50 Z880 50),(R u101 Z1934 101),Z3446⟩,⟨(R u71 Z328 71),Z1109,(R u48 Z2230 48),Z3721⟩,⟨Z490,(R u121 Z1280 121),(R (R u48 Z2456 48) u64 64),Z3899⟩,⟨(R u7 Z710 7),(R Z1605 u127 127),(R u63 (R u57 Z3117 57) 63),Z4000⟩⟩,⟨⟨(R u1 Z43 1),Z922,(R u56 (R u48 Z2031 48) 56),Z3524⟩,⟨(R u71 Z369 71),(R u71 Z1161 71),(R u101 Z2304 101),Z3778⟩,⟨Z523,Z1341,(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3919⟩,⟨(R u71 Z751 71),(R (R Z1658 u92 92) u94 94),(R (R Z3206 u94 94) u122 122),Z4024⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z982,Z2117,Z3589⟩,⟨Z444,(R u56 Z1198 56),(R u48 Z2345 48),Z3828⟩,⟨(R Z595 u92 92),Z1473,(R u56 Z2769 56),Z3947⟩,⟨Z790,Z1765,Z3323,Z4054⟩⟩,⟨⟨Z264,(R Z1046 u5 5),(R Z2166 u122 122),Z3651⟩,⟨Z472,(R u57 Z1239 57),Z2382,Z3875⟩,⟨(R Z647 u69 69),Z1564,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3971⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),Z3384,Z4087⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z891,(R u101 Z1940 101),Z3458⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1123 u94 94),Z2253,Z3742⟩,⟨Z494,(R (R Z1309 u28 28) u30 30),(R (R u48 Z2461 48) u64 64),Z3903⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3136 121),Z4004⟩⟩,⟨⟨(R u65 Z65 65),(R u51 Z932 51),(R u57 Z2070 57),Z3563⟩,⟨(R u1 Z395 1),(R u71 Z1169 71),(R u101 Z2320 101),Z3784⟩,⟨Z538,(R (R Z1365 u28 28) u59 59),(R u101 Z2736 101),Z3923⟩,⟨(R u48 Z768 48),(R u37 (R u1 Z1677 1) 37),(R u63 Z3227 63),Z4034⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z996 u28 28) u52 52),Z2124,Z3610⟩,⟨Z452,(R u56 Z1202 56),Z2361,Z3832⟩,⟨Z599,(R Z1496 u94 94),(R (R Z2802 u114 114) u120 120),Z3952⟩,⟨Z801,(R u100 Z1848 100),Z3328,Z4063⟩⟩,⟨⟨Z289,Z1060,Z2170,Z3666⟩,⟨Z478,(R u57 Z1248 57),(R u48 Z2389 48),Z3879⟩,⟨(R Z675 u30 30),(R u63 Z1571 63),(R u121 Z2942 121),Z3981⟩,⟨(R u65 Z856 65),(R u101 Z1899 101),Z3390,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z902,(R u37 (R u7 Z1971 7) 37),Z3501⟩,⟨(R u7 Z341 7),(R Z1128 u94 94),(R u124 (R u100 Z2263 100) 124),Z3759⟩,⟨Z500,(R (R Z1313 u30 30) u58 58),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3907⟩,⟨(R u71 Z736 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3150 121),Z4009⟩⟩,⟨⟨(R u65 Z69 65),Z945,Z2086,Z3569⟩,⟨(R u65 Z415 65),Z1182,(R u48 Z2332 48),Z3791⟩,⟨Z547,(R (R Z1391 u92 92) u123 123),(R u56 (R u50 Z2754 50) 56),Z3939⟩,⟨Z772,(R u101 (R u65 Z1704 65) 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z4039⟩⟩,⟨⟨(R Z163 u36 36),(R Z1021 u92 92),(R Z2138 u58 58),Z3616⟩,⟨Z456,Z1213,Z2373,Z3839⟩,⟨(R Z621 u5 5),Z1553,(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3962⟩,⟨(R Z809 u112 112),(R u100 Z1867 100),Z3339,Z4069⟩⟩,⟨⟨(R u7 Z304 7),(R Z1075 u69 69),(R Z2217 u123 123),Z3708⟩,⟨Z482,(R u121 Z1265 121),(R u48 Z2437 48),Z3883⟩,⟨Z685,Z1581,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3985⟩,⟨(R u50 Z868 50),(R u37 Z1906 37),Z3427,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z914 u114 114),(R u101 (R u71 Z1999 71) 101),Z3510⟩,⟨(R u71 Z363 71),(R u7 Z1137 7),(R u37 Z2278 37),Z3763⟩,⟨Z515,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3912⟩,⟨(R u71 Z745 71),(R (R Z1653 u92 92) u94 94),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4019⟩⟩,⟨⟨Z88,Z970,(R u121 Z2102 121),Z3575⟩,⟨(R u65 Z424 65),(R u56 Z1191 56),(R u48 Z2341 48),Z3806⟩,⟨(R Z571 u28 28),(R Z1468 u30 30),(R u56 (R u50 Z2765 50) 56),Z3943⟩,⟨(R u48 Z777 48),(R Z1734 u36 36),Z3318,Z4048⟩⟩,⟨⟨(R u100 Z185 100),Z1027,Z2148,Z3620⟩,⟨Z460,Z1225,(R Z2377 u112 112),Z3866⟩,⟨Z631,Z1559,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3966⟩,⟨(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),Z3359,Z4082⟩⟩,⟨⟨(R u71 Z320 71),(R Z1098 u30 30),(R Z2222 u123 123),Z3715⟩,⟨Z486,(R u121 Z1274 121),(R u48 Z2444 48),Z3895⟩,⟨(R Z702 u94 94),Z1590,Z3105,Z3990⟩,⟨Z875,(R u37 Z1910 37),Z3436,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u50 Z882 50),(R u101 Z1937 101),Z3451⟩,⟨(R u71 Z330 71),Z1112,(R u48 Z2236 48),Z3722⟩,⟨Z491,Z1282,(R (R u48 Z2458 48) u64 64),Z3900⟩,⟨(R u7 Z713 7),Z1606,(R u63 (R u57 Z3118 57) 63),Z4001⟩⟩,⟨⟨(R u1 Z45 1),(R u51 Z924 51),(R (R Z2061 u112 112) u120 120),Z3528⟩,⟨(R u71 Z370 71),(R u71 Z1163 71),(R u101 Z2310 101),Z3780⟩,⟨Z525,Z1353,(R u124 (R u100 Z2693 100) 124),Z3920⟩,⟨Z758,Z1659,(R (R Z3207 u94 94) u122 122),Z4025⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z992 u28 28) u52 52),Z2119,Z3591⟩,⟨Z446,Z1199,Z2347,Z3829⟩,⟨(R Z596 u92 92),Z1487,(R u50 Z2771 50),Z3949⟩,⟨Z795,(R Z1787 u36 36),Z3324,Z4055⟩⟩,⟨⟨(R Z269 u5 5),Z1051,(R Z2167 u122 122),Z3661⟩,⟨Z473,(R u57 Z1242 57),(R u48 Z2383 48),Z3876⟩,⟨(R Z651 u69 69),(R u63 Z1566 63),(R u121 Z2939 121),Z3972⟩,⟨(R u65 Z847 65),(R u101 Z1895 101),Z3385,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z892,(R u101 Z1941 101),Z3469⟩,⟨Z334,(R Z1124 u94 94),(R u124 (R u100 Z2257 100) 124),Z3746⟩,⟨Z496,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2532 121),Z3904⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3137 121),Z4006⟩⟩,⟨⟨(R u65 Z66 65),(R u51 Z935 51),(R u57 Z2074 57),Z3564⟩,⟨(R u1 Z398 1),(R u71 Z1172 71),Z2325,Z3786⟩,⟨Z540,(R (R Z1366 u28 28) u59 59),(R u101 Z2745 101),Z3924⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4035⟩⟩,⟨⟨Z141,(R Z1017 u92 92),Z2126,Z3613⟩,⟨Z453,Z1203,Z2362,Z3833⟩,⟨Z602,(R Z1497 u94 94),(R (R (R Z2853 u115 115) u120 120) u127 127),Z3958⟩,⟨(R Z806 u112 112),(R u100 Z1854 100),Z3333,Z4065⟩⟩,⟨⟨Z290,Z1064,Z2172,Z3670⟩,⟨Z479,(R u57 Z1250 57),(R u63 (R u48 Z2392 48) 63),Z3880⟩,⟨(R Z678 u30 30),(R u63 Z1572 63),(R u121 Z2944 121),Z3982⟩,⟨Z859,(R u101 Z1901 101),Z3403,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z904,(R u37 (R u7 Z1973 7) 37),Z3506⟩,⟨(R u7 Z343 7),Z1129,(R u124 Z2265 124),Z3760⟩,⟨Z503,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3908⟩,⟨(R u71 Z739 71),Z1641,Z3158,Z4015⟩⟩,⟨⟨(R u65 Z70 65),Z948,(R u121 Z2093 121),Z3570⟩,⟨(R u65 Z418 65),(R u56 Z1186 56),(R u48 Z2333 48),Z3792⟩,⟨Z548,(R (R Z1392 u92 92) u123 123),(R u56 Z2755 56),Z3940⟩,⟨(R u48 Z774 48),Z1712,(R u124 Z3303 124),Z4040⟩⟩,⟨⟨(R Z164 u36 36),(R Z1022 u92 92),(R Z2140 u58 58),Z3617⟩,⟨Z457,Z1219,Z2374,Z3841⟩,⟨(R Z623 u5 5),Z1554,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3963⟩,⟨(R Z810 u112 112),(R u100 Z1868 100),Z3351,Z4070⟩⟩,⟨⟨(R u7 Z306 7),Z1076,(R Z2219 u123 123),Z3710⟩,⟨Z483,(R u121 Z1268 121),(R u48 Z2439 48),Z3884⟩,⟨Z691,Z1582,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3986⟩,⟨Z869,(R u37 Z1907 37),Z3432,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z917,(R u101 (R u71 Z2000 71) 101),Z3512⟩,⟨(R u71 Z365 71),(R u7 Z1141 7),(R u37 Z2281 37),Z3764⟩,⟨Z519,(R (R Z1338 u92 92) u122 122),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u55 55) u59 59),Z3913⟩,⟨(R u71 Z746 71),(R (R Z1654 u92 92) u94 94),(R (R Z3183 u30 30) u58 58),Z4020⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z971,(R u121 Z2106 121),Z3577⟩,⟨Z436,Z1193,(R u48 Z2342 48),Z3823⟩,⟨(R Z572 u28 28),(R Z1469 u30 30),(R u56 (R u50 Z2766 50) 56),Z3944⟩,⟨(R u48 Z778 48),(R u100 Z1749 100),Z3319,Z4050⟩⟩,⟨⟨(R u100 Z187 100),Z1028,Z2152,Z3632⟩,⟨Z467,(R Z1231 u120 120),(R Z2378 u112 112),Z3868⟩,⟨Z635,(R u63 Z1560 63),(R u57 Z2924 57),Z3967⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),Z3372,Z4084⟩⟩,⟨⟨(R u71 Z321 71),(R Z1102 u30 30),Z2223,Z3716⟩,⟨Z487,(R u121 Z1276 121),(R u48 Z2446 48),Z3896⟩,⟨(R Z703 u94 94),Z1591,(R u63 (R u57 Z3106 57) 63),Z3991⟩,⟨(R u50 Z877 50),(R u37 Z1911 37),Z3437,(R u50 Z877 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u50 Z884 50),(R u101 Z1938 101),Z3452⟩,⟨(R u71 Z331 71),Z1115,(R u100 Z2251 100),Z3724⟩,⟨Z492,Z1288,(R (R u48 Z2459 48) u64 64),Z3901⟩,⟨(R u7 Z714 7),Z1614,(R u57 Z3123 57),Z4002⟩⟩,⟨⟨(R u65 Z63 65),(R u51 Z926 51),Z2064,Z3534⟩,⟨Z386,(R u71 Z1165 71),(R u101 Z2311 101),Z3782⟩,⟨Z529,(R (R Z1363 u28 28) u59 59),(R (R Z2722 u49 49) u55 55),Z3921⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),(R (R Z3209 u94 94) u122 122),Z4026⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z994 u28 28) u52 52),Z2121,Z3594⟩,⟨Z450,(R u56 Z1200 56),Z2348,Z3830⟩,⟨(R Z597 u92 92),(R Z1494 u94 94),Z2788,Z3950⟩,⟨Z796,(R Z1817 u115 115),Z3325,Z4056⟩⟩,⟨⟨(R Z270 u5 5),Z1054,(R Z2168 u122 122),Z3663⟩,⟨Z476,(R u57 Z1244 57),(R u63 (R u48 Z2385 48) 63),Z3877⟩,⟨Z652,(R u63 Z1568 63),(R u121 Z2940 121),Z3978⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z3386,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z895,Z1958,Z3495⟩,⟨(R u7 Z339 7),(R Z1126 u94 94),(R u100 Z2258 100),Z3756⟩,⟨Z497,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2537 u114 114) u115 115),Z3905⟩,⟨(R u7 Z725 7),(R (R Z1630 u30 30) u64 64),(R u121 Z3138 121),Z4007⟩⟩,⟨⟨(R u65 Z67 65),Z938,(R u57 Z2076 57),Z3566⟩,⟨(R u1 Z405 1),(R u71 Z1175 71),Z2329,Z3787⟩,⟨Z541,(R (R Z1389 u92 92) u123 123),Z2748,Z3935⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),Z4036⟩⟩,⟨⟨Z155,(R Z1018 u92 92),Z2132,Z3614⟩,⟨Z454,Z1209,Z2365,Z3835⟩,⟨Z605,(R Z1498 u94 94),(R (R (R Z2857 u115 115) u120 120) u127 127),Z3960⟩,⟨(R Z807 u112 112),(R u100 Z1865 100),Z3335,Z4066⟩⟩,⟨⟨Z293,Z1067,(R Z2191 u59 59),Z3703⟩,⟨Z480,(R u57 Z1251 57),(R (R Z2432 u112 112) u127 127),Z3881⟩,⟨Z680,Z1574,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),Z3424,Z4116⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z907,(R u101 (R u71 Z1988 71) 101),Z3508⟩,⟨(R u7 Z344 7),(R u7 Z1132 7),(R u124 (R u100 Z2269 100) 124),Z3761⟩,⟨Z509,Z1322,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3909⟩,⟨(R u71 Z740 71),Z1642,(R (R Z3179 u58 58) u64 64),Z4017⟩⟩,⟨⟨(R u65 Z71 65),Z954,(R u121 Z2096 121),Z3572⟩,⟨(R u65 Z421 65),Z1187,Z2336,Z3801⟩,⟨(R Z569 u28 28),(R Z1393 u123 123),(R u50 Z2760 50),Z3941⟩,⟨Z775,(R u50 Z1729 50),(R (R (R Z3314 u112 112) u120 120) u127 127),Z4041⟩⟩,⟨⟨Z179,Z1023,(R Z2141 u58 58),Z3618⟩,⟨Z458,Z1220,Z2375,Z3854⟩,⟨(R Z625 u5 5),Z1556,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3964⟩,⟨Z811,(R u100 Z1869 100),Z3352,Z4071⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1077,(R Z2220 u123 123),Z3712⟩,⟨Z484,(R u121 Z1270 121),(R u48 Z2440 48),Z3885⟩,⟨(R Z699 u94 94),Z1584,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3988⟩,⟨(R u50 Z871 50),(R u37 Z1908 37),Z3433,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z919,Z2011,Z3515⟩,⟨(R u71 Z366 71),(R u7 Z1146 7),(R u37 Z2296 37),Z3775⟩,⟨Z520,(R (R Z1339 u94 94) u122 122),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u55 55) u59 59),Z3914⟩,⟨(R u71 Z748 71),(R (R Z1655 u92 92) u94 94),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4021⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z973,(R u121 Z2109 121),Z3578⟩,⟨Z440,(R u56 Z1195 56),(R u48 Z2343 48),Z3826⟩,⟨Z576,(R Z1470 u30 30),(R u56 Z2767 56),Z3945⟩,⟨Z779,(R u100 Z1753 100),Z3321,Z4051⟩⟩,⟨⟨Z247,Z1032,Z2156,Z3644⟩,⟨Z469,(R Z1233 u120 120),(R Z2379 u112 112),Z3873⟩,⟨Z637,(R u63 Z1562 63),(R u57 Z2925 57),Z3969⟩,⟨(R u1 Z825 1),(R u101 Z1890 101),Z3373,Z4085⟩⟩,⟨⟨(R u71 Z322 71),Z1103,(R u48 Z2224 48),Z3718⟩,⟨Z488,(R u121 Z1277 121),(R u48 Z2450 48),Z3897⟩,⟨(R Z704 u94 94),(R Z1603 u127 127),(R u57 Z3112 57),Z3997⟩,⟨Z878,(R u37 Z1913 37),Z3439,Z878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z885,(R u101 Z1939 101),Z3454⟩,⟨(R u71 Z332 71),Z1121,(R u124 Z2252 124),Z3733⟩,⟨Z493,Z1296,(R (R u48 Z2460 48) u64 64),Z3902⟩,⟨(R u7 Z720 7),(R (R Z1627 u28 28) u30 30),(R u57 Z3124 57),Z4003⟩⟩,⟨⟨(R u65 Z64 65),Z928,(R u57 Z2067 57),Z3545⟩,⟨Z387,(R u71 Z1167 71),(R u101 Z2317 101),Z3783⟩,⟨Z535,(R (R Z1364 u28 28) u59 59),(R u101 Z2732 101),Z3922⟩,⟨(R u48 Z765 48),(R u37 (R u1 Z1672 1) 37),(R (R Z3210 u94 94) u122 122),Z4032⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z995 u28 28) u52 52),Z2122,Z3596⟩,⟨Z451,(R u56 Z1201 56),Z2354,Z3831⟩,⟨(R Z598 u92 92),(R Z1495 u94 94),Z2799,Z3951⟩,⟨Z798,(R u100 Z1847 100),Z3327,Z4057⟩⟩,⟨⟨Z287,Z1058,(R Z2169 u122 122),Z3665⟩,⟨Z477,(R u57 Z1245 57),(R u63 (R u48 Z2388 48) 63),Z3878⟩,⟨Z674,(R u63 Z1569 63),(R u121 Z2941 121),Z3980⟩,⟨(R u65 Z853 65),(R u101 Z1898 101),Z3388,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z901,(R u37 (R u7 Z1962 7) 37),Z3500⟩,⟨(R u7 Z340 7),(R Z1127 u94 94),(R u124 Z2259 124),Z3758⟩,⟨Z499,(R (R Z1312 u28 28) u58 58),(R u50 Z2560 50),Z3906⟩,⟨(R u71 Z733 71),(R (R Z1631 u28 28) u64 64),(R u121 Z3149 121),Z4008⟩⟩,⟨⟨(R u65 Z68 65),Z944,(R u57 Z2080 57),Z3568⟩,⟨Z410,Z1177,(R u48 Z2330 48),Z3789⟩,⟨Z546,(R (R Z1390 u92 92) u123 123),Z2753,Z3936⟩,⟨(R u48 Z771 48),(R u101 (R u65 Z1703 65) 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4037⟩⟩,⟨⟨Z158,Z1019,Z2135,Z3615⟩,⟨Z455,Z1210,Z2372,Z3837⟩,⟨Z609,Z1499,(R u56 Z2875 56),Z3961⟩,⟨(R Z808 u112 112),(R u100 Z1866 100),Z3337,Z4068⟩⟩,⟨⟨(R Z295 u69 69),(R Z1072 u69 69),(R Z2193 u59 59),Z3707⟩,⟨Z481,(R u57 Z1253 57),(R u48 Z2436 48),Z3882⟩,⟨Z682,Z1580,(R u124 Z3095 124),Z3984⟩,⟨Z866,Z1905,Z3425,Z4117⟩⟩⟩,⟨⟨⟨Z35,(R Z913 u114 114),(R u101 (R u71 Z1997 71) 101),Z3509⟩,⟨(R u71 Z362 71),(R u7 Z1135 7),Z2276,Z3762⟩,⟨Z512,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3910⟩,⟨(R u71 Z742 71),Z1652,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4018⟩⟩,⟨⟨Z87,(R Z966 u115 115),(R u121 Z2100 121),Z3574⟩,⟨(R u65 Z422 65),(R u56 Z1189 56),(R u48 Z2340 48),Z3803⟩,⟨(R Z570 u28 28),Z1447,(R u56 (R u50 Z2764 50) 56),Z3942⟩,⟨(R u48 Z776 48),(R u50 Z1732 50),Z3317,Z4042⟩⟩,⟨⟨(R u100 Z182 100),Z1025,(R Z2143 u58 58),Z3619⟩,⟨Z459,Z1222,(R Z2376 u112 112),Z3861⟩,⟨Z628,(R u63 Z1557 63),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z3965⟩,⟨(R u1 Z814 1),(R u100 Z1870 100),Z3353,Z4077⟩⟩,⟨⟨(R u71 Z319 71),(R Z1097 u30 30),(R Z2221 u123 123),Z3713⟩,⟨Z485,(R u121 Z1271 121),(R u48 Z2442 48),Z3886⟩,⟨(R Z701 u94 94),Z1585,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3989⟩,⟨(R u50 Z873 50),(R u37 Z1909 37),Z3434,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u51 Z921 51),(R u56 (R u48 Z2025 48) 56),Z3519⟩,⟨(R u71 Z368 71),(R u71 Z1158 71),Z2299,Z3776⟩,⟨Z522,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3918⟩,⟨(R u71 Z749 71),(R Z1656 u94 94),Z3187,Z4023⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z976,Z2112,Z3579⟩,⟨Z443,(R u56 Z1197 56),(R u48 Z2344 48),Z3827⟩,⟨Z594,(R Z1472 u30 30),(R u56 Z2768 56),Z3946⟩,⟨Z787,(R Z1763 u114 114),Z3322,Z4052⟩⟩,⟨⟨Z261,(R Z1044 u5 5),(R Z2164 u122 122),Z3645⟩,⟨Z470,Z1235,(R Z2381 u112 112),Z3874⟩,⟨Z644,(R u63 Z1563 63),(R u57 Z2928 57),Z3970⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),Z3382,Z4086⟩⟩,⟨⟨(R u71 Z327 71),Z1105,Z2227,Z3719⟩,⟨Z489,(R u121 Z1279 121),(R u48 Z2453 48),Z3898⟩,⟨(R u7 Z707 7),(R Z1604 u127 127),(R u63 (R u57 Z3116 57) 63),Z3999⟩,⟨(R u50 Z879 50),(R u101 Z1932 101),Z3443,(R u50 Z879 50)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
