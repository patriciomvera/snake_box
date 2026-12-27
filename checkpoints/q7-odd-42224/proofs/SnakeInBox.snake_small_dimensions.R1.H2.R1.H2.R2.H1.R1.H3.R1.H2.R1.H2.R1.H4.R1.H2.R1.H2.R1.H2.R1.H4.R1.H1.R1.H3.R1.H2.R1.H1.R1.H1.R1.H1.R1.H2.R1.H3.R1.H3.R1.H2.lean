import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 13691846853) (lf 3219847) (lf 9518817198302440767492)) (node (lf 86871620378758) (lf 123709622509781) (lf 139648446742556) (lf 86871620378758)) (node (lf 3557072931) (lf 53332622835744) (lf 1884227) (lf 3557072931)) (node (lf 103366442524836) (lf 68727664902236) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 1630343) (lf 1679437) (lf 1638407) (lf 1630343)) (node (lf 120409073885339) (lf 122060556427418) (lf 13423181868) (lf 120409073885339)) (node (lf 32438613270563) (lf 7315742763) (lf 1966287) (lf 32438613270563)) (node (lf 105016045559963) (lf 3162371) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 5435957257) (lf 1695943) (lf 17046683655) (lf 5435957257)) (node (lf 1318945) (lf 123709890978005) (lf 117659824472116) (lf 1318945)) (node (lf 16040452267) (lf 139104396091597) (lf 139653010145376) (lf 16040452267)) (node (lf 139101174472885) (lf 3277077) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 29139004465157) (lf 50583239802900) (lf 138548666662936) (lf 29139004465157)) (node (lf 123705863938201) (lf 1826911) (lf 138550948364346) (lf 123705863938201)) (node (lf 434227) (lf 1007699) (lf 434227) (lf 434227)) (node (lf 1581121) (lf 3244363) (lf 1581121) (lf 1581121)))) (node (node (node (lf 4630585349) (lf 127008023060679) (lf 10470088732) (lf 4630585349)) (node (lf 13745371906056) (lf 119311441666201) (lf 12886278208) (lf 13745371906056)) (node (lf 95119098552483) (lf 1013431976446263456) (lf 1638479) (lf 95119098552483)) (node (lf 409638) (lf 16980345020) (lf 409638) (lf 409638))) (node (node (lf 253969) (lf 7315628109) (lf 14227767303) (lf 253969)) (node (lf 51129505521685) (lf 68725718605909) (lf 123156845821996) (lf 51129505521685)) (node (lf 129205167038635) (lf 15906726059) (lf 123159530176596) (lf 129205167038635)) (node (lf 106115557187765) (lf 3260675) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1543675923) (lf 132506252353741) (lf 94568200896536) (lf 1543675923)) (node (lf 35736342732825) (lf 121510733455517) (lf 138550545711156) (lf 35736342732825)) (node (lf 35737416605713) (lf 1957999) (lf 16913399932) (lf 35737416605713)) (node (lf 103915996946589) (lf 3195163) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 83418980732527781374738436) (lf 120960776315028) (lf 102265050841116) (lf 83418980732527781374738436)) (node (lf 106113677861009) (lf 69825364451415) (lf 12885549120) (lf 106113677861009)) (node (lf 483379) (lf 8523849851) (lf 483379) (lf 483379)) (node (lf 4362469408) (lf 3195229) (lf 4362469408) (lf 4362469408)))) (node (node (node (lf 1105927) (lf 936859236700815496) (lf 12080021511) (lf 1105927)) (node (lf 7969714099905612644488) (lf 1008925627905638600) (lf 15033761888) (lf 7969714099905612644488)) (node (lf 1368103) (lf 1925283) (lf 16913072252) (lf 1368103)) (node (lf 106115288703145) (lf 2089087) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1302673) (lf 14832738501) (lf 15033171975) (lf 1302673)) (node (lf 2214846487) (lf 53332555767837) (lf 139649520484396) (lf 2214846487)) (node (lf 6936768500368374268044) (lf 1941613) (lf 139652204838996) (lf 6936768500368374268044)) (node (lf 103916399665325) (lf 3162383) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 46730922074131) (lf 8855446076609906966672) (lf 10201096216) (lf 46730922074131)) (node (lf 35736342700049) (lf 123709890928797) (lf 13423296570) (lf 35736342700049)) (node (lf 132504104607919) (lf 140203907735783) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115691405487) (lf 3326247) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 117110136348821) (lf 51682885648406) (lf 10469629980) (lf 117110136348821)) (node (lf 1335331) (lf 123710025195735) (lf 123158187999296) (lf 1335331)) (node (lf 1482805) (lf 8523833451) (lf 1482805) (lf 1482805)) (node (lf 869299194036617376) (lf 3318163) (lf 869299194036617376) (lf 869299194036617376)))) (node (node (node (lf 581639) (lf 630851) (lf 12885426183) (lf 581639)) (node (lf 1269787) (lf 6241869851) (lf 17047027838) (lf 1269787)) (node (lf 6789194545579406164104) (lf 7315431461) (lf 15033172047) (lf 6789194545579406164104)) (node (lf 105565532881064) (lf 8523726942) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 927837191354318982) (lf 647239) (lf 1966087) (lf 927837191354318982)) (node (lf 10671579287) (lf 68725718556701) (lf 13423247412) (lf 10671579287)) (node (lf 3288719399) (lf 8389500973) (lf 139652339056726) (lf 3288719399)) (node (lf 139100906021037) (lf 3293455) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 46731190542357) (lf 6107619411) (lf 117657945423896) (lf 46731190542357)) (node (lf 106113677910173) (lf 139103053717709) (lf 117660227125306) (lf 106113677910173)) (node (lf 132503030833297) (lf 132507124990160) (lf 132503030833297) (lf 132503030833297)) (node (lf 140200686117023) (lf 3350935) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 5838675991) (lf 122060287959190) (lf 123155772080156) (lf 5838675991)) (node (lf 1351843) (lf 1843297) (lf 1638467) (lf 1351843)) (node (lf 29140413874196) (lf 8255135803) (lf 29140413874196) (lf 29140413874196)) (node (lf 680003) (lf 3309935) (lf 680003) (lf 680003))))) (node (node (node (node (lf 1335431) (lf 14228750533) (lf 10200743943) (lf 1335431)) (node (lf 1253401) (lf 119311441764553) (lf 11544100908) (lf 1253401)) (node (lf 29140078338053) (lf 53332488618016) (lf 1966147) (lf 29140078338053)) (node (lf 103366442524820) (lf 8389492828) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 110512261243017) (lf 5436448837) (lf 1638535) (lf 110512261243017)) (node (lf 119857371906203) (lf 1810525) (lf 11543371820) (lf 119857371906203)) (node (lf 10994736874783114616866) (lf 7449960491) (lf 16912449615) (lf 10994736874783114616866)) (node (lf 104466222637226) (lf 3195139) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 3288604689) (lf 1958095) (lf 17046757502) (lf 3288604689)) (node (lf 35736342749213) (lf 139103322218715) (lf 123157382692916) (lf 35736342749213)) (node (lf 16040583343) (lf 139104396091565) (lf 1966310) (lf 16040583343)) (node (lf 106115557073053) (lf 3211543) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 46732801187861) (lf 46734747664404) (lf 11275567132) (lf 46732801187861)) (node (lf 106113677893777) (lf 69825498701911) (lf 139650460008506) (lf 106113677893777)) (node (lf 3959857203) (lf 1007667) (lf 3959857203) (lf 3959857203)) (node (lf 532528) (lf 3260747) (lf 532528) (lf 532528)))) (node (node (node (lf 2483200005) (lf 1035941177416278150) (lf 1376391) (lf 2483200005)) (node (lf 17593863946248) (lf 123709622493337) (lf 1638568) (lf 17593863946248)) (node (lf 99517145063587) (lf 1013430876934635680) (lf 15034024032) (lf 99517145063587)) (node (lf 409622) (lf 139104060407996) (lf 409622) (lf 409622))) (node (node (lf 385055) (lf 14027432133) (lf 14228185172) (lf 385055)) (node (lf 8117414157133615939732) (lf 68725718605853) (lf 15436447788) (lf 8117414157133615939732)) (node (lf 1053937981860438178) (lf 1958123) (lf 15436775508) (lf 1053937981860438178)) (node (lf 106115557187757) (lf 3285391) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1812111379) (lf 123709085556881) (lf 98966247473176) (lf 1812111379)) (node (lf 53328528777241) (lf 139103053766813) (lf 139650057355316) (lf 53328528777241)) (node (lf 1369121227842879504) (lf 69826438324271) (lf 139654889193596) (lf 1369121227842879504)) (node (lf 139100905971885) (lf 3277083) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 99516339658901) (lf 118761551593620) (lf 105563585773596) (lf 99516339658901)) (node (lf 123705863905425) (lf 69825364418591) (lf 13893107776) (lf 123705863905425)) (node (lf 417827) (lf 8389615723) (lf 417827) (lf 417827)) (node (lf 869299194305118384) (lf 3244381) (lf 869299194305118384) (lf 869299194305118384)))) (node (node (node (lf 73735) (lf 972888033719779464) (lf 12080701492) (lf 73735)) (node (lf 7969822190145161576596) (lf 1794139) (lf 1884328) (lf 7969822190145161576596)) (node (lf 3154436131) (lf 15705358498) (lf 14227767375) (lf 3154436131)) (node (lf 106115288703129) (lf 69827176546398) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1433745) (lf 15906480325) (lf 15033491552) (lf 1433745)) (node (lf 6375612447) (lf 68725987057741) (lf 102266661453876) (lf 6375612447)) (node (lf 8707709976289488486564) (lf 8389501035) (lf 123159664394326) (lf 8707709976289488486564)) (node (lf 103916399665309) (lf 3211535) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 29139004465171) (lf 5839167571) (lf 13423018008) (lf 29139004465171)) (node (lf 53330676293657) (lf 139103322218701) (lf 12482895930) (lf 53330676293657)) (node (lf 106114751766697) (lf 140203907735727) (lf 106114751766697) (lf 106114751766697)) (node (lf 106115691405471) (lf 3260715) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1237015) (lf 47834259308566) (lf 13892812828) (lf 1237015)) (node (lf 2617548835) (lf 140202833862871) (lf 15436611648) (lf 2617548835)) (node (lf 3557179428) (lf 8523833435) (lf 3557179428) (lf 3557179428)) (node (lf 869298094524989600) (lf 3342687) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 1122439) (lf 745539) (lf 12886007872) (lf 1122439)) (node (lf 32437539397651) (lf 6376087579) (lf 98967589650476) (lf 32437539397651)) (node (lf 792726454291169416) (lf 16040911047) (lf 1884239) (lf 792726454291169416)) (node (lf 105565532782744) (lf 17114710238) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 1187857) (lf 778319) (lf 1966215) (lf 1187857)) (node (lf 12819095707) (lf 68725718491165) (lf 12080242740) (lf 12819095707)) (node (lf 7449485359) (lf 68726792233005) (lf 15436873824) (lf 7449485359)) (node (lf 139100906021021) (lf 3326223) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 29138736029701) (lf 1744981) (lf 123155503644696) (lf 29138736029701)) (node (lf 123705863954589) (lf 121510330736797) (lf 123157785346106) (lf 123705863954589)) (node (lf 106114751733905) (lf 132507124990128) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200551866543) (lf 3211591) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 5838659603) (lf 118761685827734) (lf 15436316700) (lf 5838659603)) (node (lf 1400995) (lf 53332690051105) (lf 14227767363) (lf 1400995)) (node (lf 3557064724) (lf 2072701) (lf 3557064724) (lf 3557064724)) (node (lf 1613893) (lf 3342703) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1327238) (lf 1630279) (lf 10201653272) (lf 1327238)) (node (lf 18143619768341) (lf 119311441764505) (lf 12080971828) (lf 18143619768341)) (node (lf 3557138469) (lf 1013431976714764496) (lf 16912449603) (lf 3557138469)) (node (lf 101167217803412) (lf 16980476124) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 95118293082253) (lf 6241755205) (lf 1105999) (lf 95118293082253)) (node (lf 1286173) (lf 53332555817045) (lf 116559775957036) (lf 1286173)) (node (lf 102816082665643) (lf 16040960235) (lf 17046683727) (lf 102816082665643)) (node (lf 104466222637210) (lf 3227907) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 5436219409) (lf 1712209) (lf 85772107743256) (lf 5436219409)) (node (lf 35736342749209) (lf 123709890977949) (lf 15436513332) (lf 35736342749209)) (node (lf 1450033) (lf 139104127393965) (lf 16913318012) (lf 1450033)) (node (lf 139101174472877) (lf 3227927) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 46732801122309) (lf 50583239688212) (lf 94568469331996) (lf 46732801122309)) (node (lf 123705863938193) (lf 53332690001951) (lf 12885450816) (lf 123705863938193)) (node (lf 3557187619) (lf 679987) (lf 3557187619) (lf 3557187619)) (node (lf 532512) (lf 3342667) (lf 532512) (lf 532512)))) (node (node (node (lf 4630683653) (lf 1035945575865442438) (lf 11543085063) (lf 4630683653)) (node (lf 17593863929864) (lf 119311307448473) (lf 14228455508) (lf 17593863929864)) (node (lf 99517413499043) (lf 1925351) (lf 1884360) (lf 99517413499043)) (node (lf 3355754518) (lf 139104060407996) (lf 3355754518) (lf 3355754518))) (node (node (lf 9961593105864873607174) (lf 14832771277) (lf 14362001415) (lf 9961593105864873607174)) (node (lf 8117414157133615890572) (lf 53332555767885) (lf 16107536428) (lf 8117414157133615890572)) (node (lf 1417261) (lf 16040943787) (lf 16107864148) (lf 1417261)) (node (lf 106115557187741) (lf 3326211) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1220629) (lf 132506252353737) (lf 102264782405656) (lf 1220629)) (node (lf 35736342732817) (lf 123709890928845) (lf 105565599039546) (lf 35736342732817)) (node (lf 97318524526761) (lf 1648378493627121710) (lf 97318524526761) (lf 97318524526761)) (node (lf 139100905971869) (lf 3178785) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 117108525703317) (lf 1761367) (lf 10469531676) (lf 117108525703317)) (node (lf 123708011454617) (lf 105784551419033653416149022) (lf 116561118134336) (lf 123708011454617)) (node (lf 417811) (lf 8389615707) (lf 417811) (lf 417811)) (node (lf 869299194305118368) (lf 3277149) (lf 869299194305118368) (lf 869299194305118368)))) (node (node (node (lf 188423) (lf 972891882211819656) (lf 12482723847) (lf 188423)) (node (lf 7969822186296669536392) (lf 6376104027) (lf 1966248) (lf 7969822186296669536392)) (node (lf 1324083581831888902) (lf 892997) (lf 14228774996) (lf 1324083581831888902)) (node (lf 101716973658265) (lf 8523825262) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1302663) (lf 15906611405) (lf 1884167) (lf 1302663)) (node (lf 6375596055) (lf 68725987057693) (lf 105565196386356) (lf 6375596055)) (node (lf 8707709974640019669132) (lf 68726792478765) (lf 15436791894) (lf 8707709974640019669132)) (node (lf 139100906021045) (lf 3244303) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 46732801122323) (lf 6107603027) (lf 10201194520) (lf 46732801122323)) (node (lf 53330676293649) (lf 123709890863261) (lf 13893058618) (lf 53330676293649)) (node (lf 97318390276241) (lf 8855513644349823500462) (lf 97318390276241) (lf 97318390276241)) (node (lf 140200686117051) (lf 3178801) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1677910035) (lf 51682885550102) (lf 116558702215196) (lf 1677910035)) (node (lf 2885984291) (lf 140202833862815) (lf 138551351017536) (lf 2885984291)) (node (lf 3557179412) (lf 8523833403) (lf 3557179412) (lf 3557179412)) (node (lf 565315) (lf 3211631) (lf 565315) (lf 565315)))) (node (node (node (lf 1237127) (lf 12175328519692063703106) (lf 548871) (lf 1237127)) (node (lf 10404368998033204142098) (lf 4501428942933745877018) (lf 102266124582956) (lf 10404368998033204142098)) (node (lf 828759099802173576) (lf 130857387475110) (lf 1884367) (lf 828759099802173576)) (node (lf 67074169126954) (lf 17114710206) (lf 67074169126954) (lf 67074169126954))) (node (node (lf 2214731785) (lf 909391) (lf 16912449543) (lf 2214731785)) (node (lf 12819095703) (lf 105180088500219139439820828) (lf 13893009460) (lf 12819095703)) (node (lf 7449468967) (lf 139104396091627) (lf 16107962464) (lf 7449468967)) (node (lf 106115557138605) (lf 3178773) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 46730922074117) (lf 51132995624981) (lf 15436283928) (lf 46730922074117)) (node (lf 123705863954585) (lf 139103053717661) (lf 15436562490) (lf 123705863954585)) (node (lf 132504104607913) (lf 132507124760752) (lf 132504104607913) (lf 132504104607913)) (node (lf 140200551866527) (lf 3227975) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 5838725143) (lf 999917878962077846) (lf 16107405340) (lf 5838725143)) (node (lf 1351717) (lf 53332622934096) (lf 14362001475) (lf 1351717)) (node (lf 103915996881045) (lf 8389607532) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704818693) (lf 3252619) (lf 5704818693) (lf 5704818693))))) (node (node (node (node (lf 1409359877) (lf 1468216364241534982) (lf 10469212167) (lf 1409359877)) (node (lf 17593863946260) (lf 123709622509769) (lf 12483625018) (lf 17593863946260)) (node (lf 3557072901) (lf 1013431976714698912) (lf 17046683715) (lf 3557072901)) (node (lf 103366241058964) (lf 16980476092) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 112711552966797) (lf 7315497029) (lf 1695879) (lf 112711552966797)) (node (lf 51129505521691) (lf 68725987057755) (lf 117659287601196) (lf 51129505521691)) (node (lf 102815948431523) (lf 1941739) (lf 117661971955796) (lf 102815948431523)) (node (lf 103366643761306) (lf 3252619) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11879456905) (lf 53331750395921) (lf 11275534360) (lf 11879456905)) (node (lf 53330676293663) (lf 139103053766869) (lf 16107601972) (lf 53330676293663)) (node (lf 35737416622125) (lf 1080994218401956012) (lf 17047535742) (lf 35737416622125)) (node (lf 139101174472861) (lf 3277079) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 83417800140907063963435012) (lf 120960776315076) (lf 98966515908636) (lf 83417800140907063963435012)) (node (lf 123708011454621) (lf 69825498701855) (lf 13423345728) (lf 123708011454621)) (node (lf 3557187603) (lf 8187953202) (lf 3557187603) (lf 3557187603)) (node (lf 4362469408) (lf 3178845) (lf 4362469408) (lf 4362469408)))) (node (node (node (lf 4630814725) (lf 7969930299079227113608) (lf 11543830572) (lf 4630814725)) (node (lf 6789122479188201341064) (lf 123709622395033) (lf 14362673238) (lf 6789122479188201341064)) (node (lf 99517413531813) (lf 1892515) (lf 1966280) (lf 99517413531813)) (node (lf 311318) (lf 139104060407996) (lf 311318) (lf 311318))) (node (node (lf 1187975) (lf 15906513101) (lf 14362402902) (lf 1187975)) (node (lf 2214846491) (lf 68725987057749) (lf 138550008840236) (lf 2214846491)) (node (lf 59926672416811) (lf 1925291) (lf 138552693194836) (lf 59926672416811)) (node (lf 139101174472891) (lf 3350935) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 29138736029715) (lf 132506252353681) (lf 105563317338136) (lf 29138736029715)) (node (lf 53330676293661) (lf 139103322218709) (lf 12482797626) (lf 53330676293661)) (node (lf 132503030849709) (lf 140203907735787) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100905906333) (lf 3227943) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 117110136316053) (lf 51682885648454) (lf 13423050780) (lf 117110136316053)) (node (lf 8265006124671624773776) (lf 105785658228184424664121374) (lf 117660629778496) (lf 8265006124671624773776)) (node (lf 3959840803) (lf 8389615675) (lf 3959840803) (lf 3959840803)) (node (lf 869299194305052832) (lf 3277151) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 319495) (lf 972891882211803272) (lf 12483354682) (lf 319495)) (node (lf 7969822190145161560200) (lf 6241869907) (lf 16912810108) (lf 7969822190145161560200)) (node (lf 127004935774371) (lf 892965) (lf 14362001487) (lf 127004935774371)) (node (lf 106115288604825) (lf 8523825246) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1433735) (lf 663631) (lf 1884295) (lf 1433735)) (node (lf 12819112095) (lf 68725718556749) (lf 12080144436) (lf 12819112095)) (node (lf 3288719403) (lf 8389501005) (lf 138552827412566) (lf 3288719403)) (node (lf 103916399599773) (lf 3260687) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 29139004497941) (lf 5704933395) (lf 116558433779736) (lf 29139004497941)) (node (lf 87046200935750735069642768) (lf 139103322218653) (lf 116560715481146) (lf 87046200935750735069642768)) (node (lf 132503030833321) (lf 132507191877809) (lf 132503030833321) (lf 132503030833321)) (node (lf 140200686117039) (lf 3326257) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 2080579607) (lf 122060287959238) (lf 117658213859356) (lf 2080579607)) (node (lf 2886000675) (lf 140202699612375) (lf 139650862661696) (lf 2886000675)) (node (lf 29140413874196) (lf 8255266875) (lf 29140413874196) (lf 29140413874196)) (node (lf 581699) (lf 3285391) (lf 581699) (lf 581699)))) (node (node (node (lf 1368199) (lf 128657491869900) (lf 1105987) (lf 1368199)) (node (lf 102815008792731) (lf 14832853147) (lf 11543273516) (lf 102815008792731)) (node (lf 828759099802157192) (lf 7449976939) (lf 1966159) (lf 828759099802157192)) (node (lf 67074169126938) (lf 17114579134) (lf 67074169126938) (lf 67074169126938))) (node (node (lf 3288473609) (lf 1712335) (lf 16912539772) (lf 3288473609)) (node (lf 14966579351) (lf 105181121531399715726917660) (lf 116560312827956) (lf 14966579351)) (node (lf 12819243183) (lf 139104127639725) (lf 138553498501216) (lf 12819243183)) (node (lf 106115557138589) (lf 3195157) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 46732801155093) (lf 50583239802948) (lf 16107372568) (lf 46732801155093)) (node (lf 106113677893785) (lf 139103053652125) (lf 16107651130) (lf 106113677893785)) (node (lf 132504104607889) (lf 132506990543024) (lf 132504104607889) (lf 132504104607889)) (node (lf 864796144299262110) (lf 3195211) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 84023517438318590189256710) (lf 122060220711062) (lf 138548935098396) (lf 84023517438318590189256710)) (node (lf 29140078338083) (lf 53332622934048) (lf 15033172035) (lf 29140078338083)) (node (lf 846777897163456660) (lf 8389607516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117111747322053) (lf 3187075) (lf 117111747322053) (lf 117111747322053))))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1802056c5190755009601280ac816b02c405a82fe815f0794057819e8cbf04ec10e465d82d201dc0c5465b869e0e6a203c40708da15ba199c33306f9196621c85030add0eae21884ff0add0af61d582bc8caf07e40fa825e89470224328856e893f128c206849f0add1956243848d088e125c32b86550911195e1fa8485071207342eb84628cab15dc1fa848486f303441d4437786c20ddc1bc83e707c916fe1ba85be8a2b145410f424984920c1a290c343068a148410f4653819e0792325c64b04c20ec61f383b088d704ec1ca4013802a004c04543ed8382073423541cb839607342324237846e08ec18043e784c2089413143b181d60fb415f42ed8c960ec412883e707de0bb4129859104c2089415f465183f207d4131464f818a0792326c0c5016a021a325c255052a0982324c375016a0e5a323c0b3072d191611e823b0725190e0fc83668c830b9c1cb44eb89d6087a044c0150026022231fc1cf071912f625e821e8c7b034c06484788c77016415882608c730dd42d94637854a0ab41f24635838a0e3a319c25704c10a6e14d809c87f3015c0ba43cb80be05d2091c09d0796048a016c02d07f20bba318c10d030118be2c085f68c5b13fc28c8431074d18ae1b485f303ca078c1bf80b3052a0bb402183f3875e0fca314c16502ce0e92313c161031518960b081888c13049409383d900710cde1d2833707c117de21980048bc710fc00245c1880a0012215c42b0009109e2178004881310240024401888600121ffc40b00090ff6211800487ef109c10f43f1884a00121f4c0210009090620f8004841b0904106420b8482082a1ecc4270009081e11c81f7040d0f5e1ec83d687a30f641e8402d87e200b2000c3f700010f3e1fe83ce878b0ff41e243dd87fa0f721dfc4010b810e8e20083a2877310041f443b588020efa1d8c3ff076100b61dc802c87630ec401643a9876a00b2000c3a900010d76304835c86ab00542f1421d847a087218ac4d506290d360b4818a822b005c08a42ef847a0d32176c23b05d908fe11d82ee840f0064103407f802a01fa116c23f0459020600e80808487090c1aa4141828217da05cc01d0171188e129807904e118861e3825184a200b230fc2af06fd0fd602f82cc87470e8c00043df85e60c161268287060905660ac814f0071097612e8366843b08741a683df08020fd230ec2e104ed105e26a84168c370c3427945e181fa017c2f04619841213ca2b1c1d5034505460ea81ad02a10f3601683b107fe0f321dbc063006509f6104827c84a30fdc1db422d845a09422b0c34906390e0607e811a82a315840a843158ac611a2132c26104ca0d8418a83808c2f065c0f9461584a6097a309c1110311184612982608c1f10dc002435d86ba0d7c11a8325043d183605e80388c17007c010831c8c13090c11f835c8c0f0dfc302c36104bd180e12982728c030da41bf45ff86ca05d22fec01d004209fa20bc417007117ee2e181748bf30b8413c45f7865a04aa2fac109024e04c22f9c369072d17c609c81888bdf018c2efc5df02e917b61b785eb856a0dfa1f2c3e5043917a602f808c8bcf0abc13045e586c209822f1c07700ea0e9a2f0c1770bbf0d9413045dd85c209fa2edc07903150ece1d9802c8bb301c40c143e187c208722ebc0c903c90f8e0698086877b017c13143ab87da03ae10e83ab07c5037606e80ea831b005400b818c8743017c0bd429f853e028a034c00100d20e841ff83bc8bab03040f245d381fa05ca2e8c47b0812057e187800482a3057c0a880388b9f0da41be403d807e00f40f345cd84a609c22e5c375033917261b183968b8f0a3c0e945c5824e068a2e1c36306fd17061ef821c8b7f05a40cf45bd839a06540c145bb83b6077401c45b985e60e7a2dbc09f034d16d609381a68b4301b42d041d381c202420e8c1d103a516ce1718396829b053401c45b1832a16be03581828b5b06ec1c445ab85ae0e222d4c2d70b4f07341c445a5838e0e22185c2d701c20766126828f0615075e0eb81d90071168e09381328b430b7413443118622087a2c0c10d0b010e3e1a1838e8467055c1a1835e846308cc11883848b3f043c2c0459d86860e122cdc20904f516661b4859786720df22cac2b904570dbc1bf421582c205da0e9c1d30071084e085818084070854109822b0405164e07680908b23094c131458f86860e1a1e4c4010791163621d80048b17106c2a74589854609a22c3c4130009161620780048b070ac41324153832e054c08c4581839606022bfc195032e12d22bec24d042915ee2158515007115e620d800487a7105c00243cb87960fdc1e9457783820e222bac0ed061515ce179839a8ae308c4100456f805a08741d9840107bd15b616e83888ad70b3c1344569859e0a2c13445678562033c17f40b9817202022b2c0a10541158e16a82c5043d03ae07580388ac3027c0d243bb8366061a1d7c02d075e0eea2afc10502e515760ce837d025e078a166c16302e90b0616082cd043d156e06981e48ab3093c18343a7800200b41d1840107650e9600083a70749155e0b181728aab05840b9403382c205d2018c0310066077a2a9c001043a0e941fe83e08aa30b3c1c243ad80020ebc1d643d580860396016814b07620ffc1ea40db81ca036c01c454f82160012172c07d05ca153613883650315) (ReplayFast.packedGroup 6 0x13e40258380847b08f411d839887030dec23784d1004e0ff2034c16101060e04276842909f612940ba86270ca6155402480ff020601a21c0c4870c860e04284c42109de088e171822309e5108614484e68703108414880230701108614484210a1213e40a643818c4a078c2aa8111028a0e02321c64305121282321c207094d02860dd80a08b3f06542cf414d8cd6078c0f2814702920ea41d9814d055a0bec33d8396829b177c032814d0b1318a407f8172878b0f1403f44878922121c356456d809a05d2246c68109e9069e28283690c85028e0d180a3034d0c063298466848f0b8c1cb836306e20dcc0c482e507320c0409e82ef043a0fec12383ae890f1bb424684870ada125c242806f0b111bb624684870ada125c37685888dab0da430086d5072d1bb602680328adb123424385a10ad91b3e129825700fd18ce02a8632871f073c1c740a38176028a331c4ad0b1b04c42c642fd8262161a111c62504460bf230ec1390276198c0c445a3808a03922b0c10d0b45123630e856109191876243861d05c2124c13e848a8c3b172430e818a8cd317cc244c669072d09f6104827d00e6122230ec0730916166c2494489831618742e4448789221224243856d8ca6118a247c6050729005e00a8017031d121e24886cf050a121c247849705c617ca243c6cf050a096c24381bb0ad91b3e248848b091a0a242b0c207091d0f6e00083c100cd028605086ce877f136c0b4837506cd088e2b08398840f09b413582fd0b6608e4103837106e6088c1ed82ad077d00b61cb85c907320dc40c6823d00591bae1ba83968d97002c07980688a9f01540ba4095812a08c60118230812b01bc04a8185003a153a2c4c5890c0117ae36585ea8dd3006c04a46e78a2e10b427e804b09b108c6037823080970b3402585568dcb12ac371c1310c1d1b86013842a853f069414f82688dbf1ae426446dd8d7213d236dc5dd0acd1b660f281e30086051c06b404b8016058c1ba819f03ca012c0f146d78d7214da341c04d0d051b5617d81e48bd711d42f5852e8da7082c13f46d1898211dc34b8526890f121c31c848e8d9f0b2c05546c983ca033c36484748d9b194c204467d818603341d4460389520f7609885f685fb0b8c33e426b83ee09ac27e4019802a0064301842c84470b8c2d9826b0c2a0bf41b88373040e088c1ee46cb8d2e1b2635c847e8adb15b424646c7818e0bfa07ac4a70262109a025c04b01e91b1601384268d870cfc10f40f5818e03d232fc31f0cbd158608882050ac11ab6279830f0af116ae01385c0868b0d1435641ff83fe087a143c2870611071e0e385aa8d830d3c10f46bf81c6082a13bc2f304ed04d60988400808f04d402342c1826a0b02013c135004d04c609a813081b304d406c421f826a087a2ddc1350b75075e09a81d682a304d40a84159826a056206ec13501b9074609a81d0807304d401c40db826a036a2fac1350262178a1f1c05f07c5080610082668b6f0c3c2154565858a15921c6c1b9071916d607983a68b5f1a24176451d839a16ba1ecc68907650eee16b81bb07150c460da818284ef0a0413b415580e20eea09fc169031104d628e830f07b1049e0a4856e804f06dc2da8127004e04d4188813e829b195c02a83a2826b049c01381b7026904fe24b85b7000617d40aa814c826306dc09885c4826b03e409a41318262000c35f80bb02b204fc01c815509291afe09381b7034d15c60b085da8263009c09381b701f204c2013c5b5004d0c461a28570804f009c18846738ce60e1a2dac1b7014216d235ec1030c511aee19e838a8d3f064c0c1460d81420692023c01b03e607b409f80470c190f36035869e81af0f3406b464b8ca2192a35cc2af0c010bb611d82ec8c9708ec32546598a3e1962203c471080d0fe60b183f88d6f01c421546b580d61702290c33f0a41135626a821e841b0084106420b8042082a10bc28f042d1ace19f8386819701e406546b1836a0e22357c213080109ee00e802104f51ab616f838a8d57042c307468586661a12135c2e30b660d841374231846209aa354c0cf08891a9e08585c08b17162c0c046a5842617da351c10b084d1a8608585848d3f06cc0c1469d8216163234dc10b0bed0f5e1eb83e48d33042c2f146418c820eca09bc1c902fd03d606a819d01ea04dc1d3456b850215aa2fdc06300ae115a2f5c3690bd511ce239821e87d3082418e4005800a109c1f4801d04fd0d4e1a9835a86670dac19943378bf604040838053066d1a1e15a80570bf50aae15586868d2f0ac42f74695879e0ea2071c3510ae5036607180d900711a4e19e83868c2f037c30b469181e605ca347c36b066a0df2340c1750d020dfa346c2af05fd1a2e1b282728d13014402e83a28d0f0db41bf468586fe0df411482a707c11a0e060808e8d0301342c4405b82f605cc02d86288cff0ecc1d483a30c52013c0ba408184f6020413b40bf868a0e32040c0bf010119ee1b8867a8cfb094c137467b86e615ba33cc2c704d119de03c85db06ca09c233ac105093919ce11a83888ce30a8c1c4466f80be19b6082817a8ae30cfc10f40cb8196021a118c57104d1080611882008cd7031c0f24177820e05da334c37509c1199e0fd820e87bb0f741f04217849a085a332c06d04d1198e1b183948cc305ac0b683a287270b8c1c943ab8572)) (q (ReplayFast.packedGroup 6 0x1fc15a82b3054e12040f1849900ca072401384b080ff0004014854b00fa132c1bf838306de0ce427184b10362019424c4027828e009a03ec00109ee15042928507088201ee0b081750cd601ce0058554805704d425840278cd61a3c09381e28017002c3138049004d00a60008029099613dc2a0802b00ca0734329848080cb0654357402b80021262014c00109ee00a424086530a8100a600080290a6213dc2a085a102c214942838441050a05d429c862705ca155403d800b004d00a600084f70a8205842928507088205d4335855500ca0154013c1e303ca189402181390b690006243800109e2009c29f80730052130c015853306d217cc1ca82eb05d218040f181e50b9e010c09d8229063e02b2039c001004e13c4294853f06d210c428c808307560e540f181e5008604ec32380d6804f00042438029098613c4013819500de01cc11885d5012d01ce146850a805300042438029004614f429d807302ae17dc0848117023501ce254806d820a1552014c0010a15009e000852909e2121c0148253004e130c0ca806d009a01ac13084790bee084c0da81e509b6029c2df406d832a0c441df40278002009c2784029800213c424380290986065403684db036a1a92036c4310a32020c1ba8169027e0d341ca8649027a0e0423c81e5033e19f404d83c4805300042788529004f10c428c808302c2189c31281e303ca05d409c80430162018c06b4001890e0004014802700da01a2014c001004e12d4014806d02c213d41b4848c80db0a342734029804e00a427782e30c4a16cc1cc811106c20d241378205063a13ca022c13d0cf500a60b0856d004e00041428269058e0b6430d84ea804f00042438029004e00ac36a81950a0a10f4291853705c6091c067847f079a1222015c28500d1009e01480270daa1322013c0010052009c052802a804f096c041816102ea1b540d3843d0c4a009c313402980520004243804500d3065404a402980520c0400085a1008b194c2e884870002011403685bc808b0004014828d097100b605084bc805300a400085a1005705840ba86250c4e063411e866b0ca607940f18555009211b406a813901e6002c1d340298106000412d828502c206340ba826b0c4a189c32980278aaa01243654001804e13b400086d50a5d009e01380010dba00a404186b909920794067847f03661384334816905f600aa014c5eb005a06dc01440278002121c36e8653004e081c36b402784da020c00b823d008a04b401386df032a043c0bf804d00d2179c15783650745009e01386c8808b00b436f80450d7201a623f806b0d3205fa022c1950dbd009e01380298d7200a2016c6b90a0a10f4291814d095d00a6282843d0a46012c270402782621ae42f14001800213b424383b5090e0004276802705c6144c27d8429097e189c123807d01aa18941cc813d0059009e1da851309f610a41bd8083097e058402584d70c4e194c23a86e1094a01fc0248174800300a42438027000215fc25a858b036a133431c84ef09ce008c30c82028003009c11186270c4a020c02281610832139427481770a9e0002022c1610d21009e0138487008a07340f280cf0ba101160b8808300d200ac158819504260e04204402b802e081c17380450ca600aa034c5b10759009e041802700d210440f28207018e03540678467037612cc1ba8169072e0bec0154069804e020c03482a5055a0ac40f280c701aa0bec1cb80170c4a08f41cc837506e204f433d84070376133a034c20702c205d403280b4804f00a40418113040e1304034816d0562119c0398169004d01ce26084b70312062c03981fd097209f41528399027a08720fec3710bf20e5a0b6c12d097612dc20882e707460d8c0b6839503fa033c1e143a3808a0b9c0c4802b019e079c1d1830280d301a41e3818b00e6166c26243c78b9209f6170827d0989097e0b681fc80570624015818a83fb0d940b5826104be07f41ed42e785ce1b1a1e1c1e7060604ec2d143a38272168a03fc1e30cd605240a3862100fd044e1bd8017047a044c135814d040e1b9c25386c50da10876156821d0731044e1368083042a19c405ac23d0c4a189c00b86570c6602d403f8001078e044c128804581aa079c0228302842b0194083821482ef01940bb4029890e00a41d184ed097e0ed61da81cd0ca611d21dac195042610aa1d1c029090e0e8c2bf84b50b160fb41588421052213bc01182e304a6173413082ff00e61a0a1d1c3a30052121c1e18207098206541da85810d990f0e1d184870b3e0a2401484b8804f12cc1bd80270b0d0e8e01484870746081c26083b50ca611da1dac195039a01ac351817e874700a4144806984da121c04183a306020ed4034819504261b321dac34d03160eb40da81e5019e11a21d6c19506ca084c0c1804d04c20ac420443a389720e060ca851c80d306d40f280cf08d201a417d86ea80d308f400b8657016a01a4015818906ca05ac0b6825f04c20034000406981aa079c0a484a0805708f4015826106c21b3c1ca83c7027a0942015c23d009201fc1e183c7076a0944033813d001a123a014c37b00d200a4276842909f6144c02584d70ca61b8423a402987021422000c3ad00020e8c1e3807f005600a405a864106e218da1c0c38100d2081c0b8837b0da21b143734381851201a434b8017047a) (ReplayFast.packedGroup 6 0x79402180c505f200b40448147047a0dec03b83b9012a021408f82190436069a04dc16f0242172a04ac23d0ca20332044c23d0396163c24e840d06ea031a016c043047a0dec281843909be0dd41ca813b019a02141a64029816a0dec00482f904b6020c05380950bae08f40f181e500860304062809b0162051c016805f00520224066402d847a0dec17c8411096e119c06682d703760eec02686bb068200b204dc5030872131c256809b028e0ea2058c1770186126a04ac0a7016a0dec00482f904b6020c09681b90bae009c02f8029012a0e841e585df042602240078629044a0fac15f82930a4202c2053c37b00120be40da80a70bae03c428184390a3e12b40f181e5028e010c062812580ee0334042811f8d1205ac0c540cd80fe0bb41cb40a7836a04b42c7858d014e11f205ac00904b602d41bd80830bae04d423140b5801203342eb8495090a19bc05a40f1870e0e2433980d7046103360048131092901f61ca83970c9a01f2012c125004a1822058c0b108f9030e04a80d708c902561a181570716025415185e0804f009c26340b185ae0e32056c589074902a600085b70a5501b60ca80f0804f119c08d849a800302a4013806d000202b405885d10616091a05ac4830236118a058c5030872147c23e8495095a04dc00584c6815b02a4013806d000202b42e8830b016902b6054800105f210e428f81e501621b62054c0a9004e01b400080cd0186045c05683b7097102b60ca80ac819b122c061c24d03c607940a280c104660762054c49500da143c05483b7098d02ce03181748153008c0ca81e3028a1a7408f402780da00040a480a905f202cc24b81e508fe10f428285230016132405881950db2009c25740b385f20da400b823d0be60e5405981e2815307941d584970a8a144414780230afa085c10481fb0a6e18540548590814f08f400b81e303ca0334061861d01c901b6000845f014e087422282d7071e11242d3806d0895087600080a704a60874225425388be029c098844d022f0dd408840a788c2100c2288455014d02560bb80bf012a0e2c1dd8116848f11bc08d84a084670b0c1ae4231867a045a10ec0010bf60872059c13b0165088e03182cc843b117c229824d02f6111c08282330891084e2ff826280030e440f080010012115a103c10f03350816171867681f303e430741fd8b86176a0fac1cd030d02e613f80b90541073e2e7860104520a5432f41c986760cd41f2413f80f21a2c2ed413d85a20a2c332411b8686046a088c169027e172c1ca813d0646044417783d107f506de011828f0af9009606d8024834f0afc32b40b18162191c1b1818a822305a41ba8111027d05fe12a829c82ef06ec0dc8464816707940f18043016501fe1b4807e82e3073c1a24095837202520b6c1b10ac1059e035858680ab01540b38174829b19840c5400b8c4e0794019800b0aa903c614780f082931524281851f0872029e1b4839500120be405381e3027618aa053c60105520adc1b485f3072a078c0f282eb0276029c1ea4137832a009a078c02301e101fe1b8837306c201fa03bc0c500ed02d605a850c826b0b5c32a40a387120e1c33982c30d860d1c19480a2817f0b4c05f4131836a04a61c383890ce60cf4093c2c3043d046e16b863e822f0b0c23940d785ae16b2059c0b301ad044e062837882230674086c0f702290116022849a8213003c314400b8162002a079c2d3070903c6070806b012d0356106857c816b0c3c1fe40ad89a206d410983fc804f043c013408d85520dfa025c04b021e1a82025c04b090500f60a380a6801300f40f0839104b60024046803d07220784000845b09fe10c428c8601056e0aa40f181e5028e0314053408d807a0e440f0825b011a0026004853e811b00f41c881e10002116c218851906d20e5432781e303ca010c03ec13b01c901de06883b2807b0e440f0825b0079012e08683fe808b0bf4233403d8002002403e40158bea11fa004c0b5002a02b400481cd0bae11e2004c0ad0bae02d4056843109fe146400a837b007a124400480d1018a01dc0228395072e0bb409e834b03120d94325404586c60d84025818907ce01141cc407780ba0144042818b031e0d8c0b58395027a18b2004c43109fe14641bd81e7028e052406a804d0bee023404380f100ee0d541768009072e0d8413140d58d36061a03fc3b10bc900f605a80ad000210c400a837b095201fc26d83750cba0d3409f8395072e04f4317819b021e00f4068808505d900f62188187009a023401e82ec818f11ac0724015802a130c05ac55b015b000400a844b08b602b405a804d04c20d941b08253072a11641a4845308ba184c1f440ad8002116c22580ad039a1aa40f240ad888e112c35380ac816b0ac422286b5061e1172056c1870895005600a800109da019422740a78d1e049a050c25504ae027204dc3cb0d7a0e8204ac33f025204ca03fc3dd08f10056000801508ae156c2944015802a000403e845b0a7e017c0ba836502f60ef418c85ce80fb156c35c8460802b000400a845b0a52019602f803280970d841b8864a802b000400a80290096156c22b404b80021a5c2ad844500021154025844d029a11241bd85aa805307e40fa84fb077a114200ac01508520f8c201402780d604da000c0010a8213dc014854b0a4a141c220807d0996))) (q (q (ReplayFast.packedGroup 6 0x1440894027802a009c01680318ab612a2016c1e501a618f403e84db0d36055200ac015095e009c0f0802d0a6e01e421e852303ca078c2ed818f028e05ac08983cf022900b60168030802b009c01c804b002a126c2b884a680a301d4081805a802b0be41c881e5018a034400a807900ba00fc028841102c2063200ac42d0a2e13f4260803f002901460288239047609d202ec1f703f209ca025c0270072017425381e501921194025849d00ef05a42ed404b8096055202ec07700b901f61b781690ab901de1b7859680bb079406480c501a20be41c885d1007e01dc26c84cf082a134c02e407785f20e440aa810b002e09041f886a300bb01e4028c251075e0fbc028837f06fa072412c829504e101461b0836d047e09c201fc14703c500e601681e100630a04179827904f609dc01f85b9073600c405e8143007100fe17985b90736076c195831b048500b617982770cb60b041ef86be804f002401384bf02c2062c0f2808502e9009e2ad80090a52020c296802709ae05a42ed852705e6038c32d85d703ca11d4060803f0076145410582c500b9009e004852d0a52009c293807903ca03040648475036614a4293802d03b607742a680510af5009e00482f30b7215cc0ed81dd0af600bc01385d708e901d63148175009e02b2015c36d0566154a00ac55501fe1554081867e8027177434640098012004c01584cb0ab6150402f80150a96175c044402b8012004c00a854b0ab607942a080c90b52120200ac0130012175c24085070a4a110400a81e509c603140f1803d0055004e2eb8012803316e4179839b0286038c03a801903be00ec05e86d280eb01f4179865b0b72087c16182a103420e22002c0030009004e03280750026156c261405d85ee02e2009c0750026119c06b84b3096e104425d805c80eb174400981cd0b4e0e1c33982cb064e087a00cc0b703bd004e009801900ca132201dc24d05e60a1a00cc01300ea006401d40758ab60194261403b80ca131a00cc2f9001200ec00c8074807700ec032846680eb0194260403b84da0bcc0f280c1007e00ec17985650d8215ca009c01300ea10f4291850508fe06cc02e84e080eb17442ad800900ea00660f281e3001e0314068801880eb06cc01dc0150129004e009803b087a148c28280790b9a176c0c781e503c605ac09c80c501a2034c2d7807680a30b842ac82c500a100ee009800903ca078c00780c501a2034c00cc26d003201e409f8623031e08e411f813907e5004e009803b087a148c282805d82d2062c0c4865d03ca078c03a80850272034403b83af07920ddc0cf809d01420a64130403b802600560b4836f0cba062c0c4819f033a078c007837d00ea04e407b8321025e048a009c095002a02340ed8013087e11fc29b803b008b156c29f403b81b60bcc1cd8565064a087c1178235060d004e1988045002601742ad84ff086616ec0f281e3001e0e0c1be803b018a0adc1b1836b0be215ba022c33103ca078c007838306fa030406280d105460adc1b1836b031606240428139080e011425182f3084a0e6c18385650b760c94125821e812b078426c855b09b6079406084df0ae602542dc8143017600c420b409585e60e6c234834f007e0c5415084d4811b005400b81e503c603140a2808d08fe11dc23684710c7a00f4232847d02da0bcc1cd80e3069e0c4a046c1e501a6076c046843f0a6e14fc2dd82f30736009c2a4408d83c6079406980c5002e023402e84ff007a180a046c1e303ca031400b808d0a2e13f401e80f4811b078c0f280d1018a0304179856500a2198c00780290d1e051c32c405187360d3c10f803f85aa0922013c0db0ab20b1402886c0802b17440d2860d0132068c00a85c5084e0794069803e802b0794069801503ca034c06280270a6e10b428b84fd03c600f6014800f0079009e2dc839f073a004c02e853f09fe0b84196821f0442009c01e81e28113120406b82cd09c501fe0c38207030501f61a080f280bb14640698236802710c40698012808b145c022405181b60b542ac404589fa10b42b74029856e00a201fc5b90bed00b61ce81a301f60502014c33b0705009e1b682a902fd0096007837f0706181c32b836b044e03aa00ac4a90b72129a007c36d0119002600a81e5018a03240f18043001e009c014800905f210f4270850506ea0e541cb813b012a044c03b805100ba0e941e4816f0536067a00ac1e5018a078c021802700520da430085cf072a0aa415b813b063e1664072814b083a0f5a007c0270052002417c81e303ca010c06480c5002a009421e84c90a0a003c02f814700fe01f2012c01503ca031406481e30086009c01483690c02173c1ca82a9056e04ec18f84a300be00b420884b70079005601381e501920094282843d018a078c021802900120be400a84af028e0492012c1e5018a032406081e30086009c014800906d218042e7839505460aa415b833102760c7c2518407009a06cc055809f0b3206cc0a280e5093e012c00880250265003e0138029087a1324282805f07420f2c1098165001e011433f811303d200fc2f4404582120e82016c05f008900a632283690a45009e00482f906f600a401685d701120dd41fa864f047a078c0f28395082212dc01380430276033404d83d88113137c23484b3023619d41d0402d802e00a42eb81e30012) (ReplayFast.packedGroup 6 0xdc01a802f014a17b420b81d5053d00c633c83870aee0b64016c3f7067a10ea014c003002e170403c802b0bee00bc010801b005a0024308805f0c2a102420d841303f606fc0188039087e0e1c16f82cb07ee0cf411680288073170c0c540318c22017c2098009083615dc0fe843e8057000c2fb80170b8209ec217802b009a0a8c134842b005a017c15784090826169c21f402b80f2021c17d854c8053083c2114017802e008400d82030845008e0198412802f005c00cc0190815005e209816102ea006c00e804d0122005c01a802f004603bc013c1970815008e00d801d009a0244060800301be07942bc401980de065400b40018926009c02680190a76008c279803b007203b400084c5086e00c416684dc804f008c2798039004e065c24940278002131401184f30076006429d803901da00a404b8093008e06bc26e8163005614ac01382d7016611ea013c02309e600ec015852b0002131401385a509ba088c23d402b803214ec01d8029059e09a400c853b004613cc01d82cf005612ac00084c5009a0e240d7810509ba058c0bc403b803214ec01c802309e603b42a1803b03b2122c2a18039003214ec01184f301da00ec0148575049e151421b819702ba07c403e81d103ae137408885468077124c00c853b0546008c27985430a8a00e4076819702ba07c403e837e8053000401c80190a760a2c295802309e603b4262843700521514249803109ba058c0ba8063038e11ea018c197035e00fc0f6815b03a100a600084c50072006429d828b0a56085428d8501086a00c423d800f09561b8c01484dc801f0154007402986de012a011c023003214ec01c80830052151c09e80a8805300e400c853b0a86008c0708039003214ec04a850d00760832011c47b0046151400084c50a36140421a8333055600cc2aa806100a600a408082bb0aa500c615c85ee804700c42a180190a760b3c01c828b0926099c100802300a20352018c001098a14ac0188161003214ec00084c502ea018c01e40318002131426e80310a86010c2a384ab003214ec1a18039086e011406e804f00b20d7c126820b0129016601c80190a7610dc0ab815906ae122c17a828f0611013e1ad835902ae09342454045829e0d4a021c4ab0072020c00c853b01520b3c2ce8542807b035c23d4039807a137400084c508ba00e41b1817500ae11ec2af86e4807300f426e80390a8a0004262845d00860ce425586e308f6015c18b817a808700e41be8544807b00e42a28001098a00f400c816304b6117428d850102ea015c0224039807a006429d82cf08ba000426285430072137406b838908f606e402b866d095500e600084c508ba006429d83f90aae11ec08d8038807b010c295402b803214ec0e2802b017e00f2021c45d00020194262403d824e0e2200cc0190a8500ae0e286b2801f02b40074027835e0e2200cc4930056151400084c502c20064279815d007a117402181af038a009a021c197086e00fc0f581f309ba03a40eb81170a8d00f600084c5003213cc0ba805700be11ec295855f05ba18d4255402b800213140b0851b0a0210d4021847b00b211740b98175020e040402783a50d0a0ccc015803c80b3010c23d801909e605740cb80df0c2e07c40e1807d00e1010e00084c502c20064279815d086e1a1c22e855f032e12ac2f684dd035600fa01ec01909e610dc300837f04560e0c2a3807d09ba0cc40d68151011100e608284aa804f137401884aa80330004262866b02c2146c280843500e605d2000c05d09e6000400c8545036a009c29d8543071219cc1c3833d043e0b2c329847a804f000400c8545036a009c09480a2804f000400c8545036a02940788542803300e4013847b003214ec249806d0a1900e6000802708f606cc02e84f300b60dec22e80090a56176403f819b002a00e42a340278926017427980270a56002415c845d032a09941c1804d00ea0612013c05d09e6006429d80270bae1172013c28b00d1006602e84f30032156c22e401980320654249401980ba13cc28d8501086a006401384ab0926156c22e803d0a5601bc035403d8cd600f2013c0270001006600080190956009e0d880588033000400c847b0366176419c852b055e0e0a00cc05d09e6033c0f3400180ba13cc26e80430a8a023429d80270a56002422e80010a8e150c00c820d012b124c0db850c804f017427980430a8a0b3c0b4809500de11742ed80270a69025602e84f3008615140b4856b0a6a15a42ed845c811b0174279865300ba13cc26e80430a8a11ec0e6808d05960b7c10f86930a85023602e84f309ba010c2d38544811307bc1a980d880bb01740c8849280bb01740de84ab0382151419c81a909ba0dbc1be407d86de0da426e81d50a8d01c6038837c80eb043c038c339095501ae355818480bb03e40c040438a3610d41b7816903c607940c4819d015e04e402186950219016e038806b0a56002422e40598c62183a013c0270a1a150c028c30505e207fc19e85508073140401c404b859a058c12e837e808b0dbc0b1822b06660df411482bd052e0d9a014c38306fe0dac1558336801f1a3c014800f07c100fe0f981eb01d2074201cc3690be60e540e781e28063058c2af402d80b2032a013c28104cd005e00e86e8802b00540228015004e00c401f855b002e079426184ff0a32)) (q (ReplayFast.packedGroup 5 0x15e4002842300121014010801b00060a3c0038409057210ec303824d0ccd001e202801b0006007435a85c6800b000c009842b001a00141db8412800b000c2fb8013085600341588005000e003c0268611085e0a24211400f800617dc00780310d3e0012007c00f0006004c21585f7001a0ac42bc856705c2033c1818007003617f40fd824500420844148400f8006004c21585f7001a0ac4010801d001e15e430a86db085d003e0018013085617dc0068005001e10fc2c1804d00c6104c0e0869e801f000c009842b0bee003415886050006004c215800d0bee0ac41bf400d8006004c21580050812003401c8023087e058420f8425002208540b9800f01fa009c2c2400d800617dc011843f002610ac1578005010600cc01d818b007e0094006803c807f000c2fb8023087e004c21582af0c0d00f6132843e804b10fc1578265087e020c212804900ce00941e0403b883e004412f4033800615e420f8425002201ea011c00308120014011804d0066059a011c023000615e420485d5000a006c00e808f007600f40fa8198807b001400d801d011e000c2fb8579083e1094008819500f6104a01dc0050036007404780fd081606542aa84128047000c2048005004600e606f801b0006007420981670326023a011c1610ba6008c00280278816007c00d81528047103c011804d0cd9008e0018409000a037c00d801d002f009c0474013800a001c1468422800b00d40178037002605a420b8003000a100400b842f06ca170400385f708460a0c2158009007618ec20d84090ac6075430683650c760d8c0018409006e0cbc1fb812b02e2187c21f400580260d8c1cb80170009004e00185c1007210ac00983cb0825004e00185f7007210ac0118017085e008400e803d002610fa01ec0030bee170401c842b0012106c0118017007a0a8c2bb403d85fe001617080048077002420d803100ca104a01cc017085e001c14184228047008c20980030b8217dc069802b883600a6205801f0036064408e815d0875008e00185c10316021401940178006170400185f7002e1004307860b06a210ea00bc07905c609c41b083930692182c21b4007800e00ac00180170b8217dc0118029085e00840404029809a000c06586110d6e1022011c04d0045001e003827b085d001e0158003002e17042fb841f084a004403c802901a60b94043808b0606001c020818f029a079c09c83b28053000c00b85c1083600a42b884128053000c00b85c10bee00c40148205088500c600181a9038206fc1e9843f0bda1022014c02f006e00d4014857b000617dc018843f0072102413482db05920fdc18680008073) (q (ReplayFast.packedGroup 3 0xbc00d801d00c6015c2bd84050516164a006c065002e1012004c01b003a074a003c02f006e00d4003857b000a0024202828b003100260158009085e00bc01b8035000601dc20b800d0366004a006c005005e00dc01a80070af600ac004842f00ee105c0068003001e004e2eb8408801f10fc04181e1005e00dc01a857b00061adc2ec807f0336103c00a85990885003616786b0801300bc01b8035000e15ec002828104f5001e00180070012106c0d481c1037e0f4c21f8595081100260038009080a007c00d801d03c607940a280c10816065408c817d011d001e003843f000a0e1c1c48673058600b2003c0030052) (ReplayFast.packedGroup 2 0x302be0002001c003000e104c20f84250022002a001c41b000e104c0b080050036000c00e8175009a003c20480e70012003421540098836000c0028007082605840ba800f0812013400485c1002a0a0400940158006013400784090012170413d80138ae210ba004c28b0011003e0268037006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 5 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h50 h52 h58 h60 h64 h66 h73 h113 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3868,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z540 u73 73) u91 91),Z2250,Z3979,(R (R Z540 u73 73) u91 91)⟩,⟨(R u50 Z873 50),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4093 u51 51),(R u50 Z873 50)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R Z3183 u30 30) u58 58) u190 190),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1905,(R Z3915 u36 36),(R u71 (R u65 Z127 65) 71)⟩,⟨Z635,(R (R Z2325 u105 105) u125 125),(R Z4005 u36 36),Z635⟩,⟨Z1028,(R u37 Z2710 37),(R Z4125 u56 56),Z1028⟩,⟨Z1476,Z3317,Z1476,Z1476⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R u71 Z1997 71) 101),Z3937,(R u7 Z341 7)⟩,⟨Z758,Z2356,Z4026,Z758⟩,⟨(R u71 Z1171 71),Z2793,Z4152,(R u71 Z1171 71)⟩,⟨Z1539,Z3417,Z1539,Z1539⟩⟩,⟨⟨Z457,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3958,Z457⟩,⟨Z797,Z2382,Z4063,Z797⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u57 Z2924 57),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1606,Z3665,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1799,Z3898,(R u1 Z39 1)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2258,(R Z3984 u20 20),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z891,(R Z2486 u128 128),(R Z4103 u36 36),Z891⟩,⟨(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1913 37),Z3921,(R u7 Z304 7)⟩,⟨Z665,Z2335,Z4010,Z665⟩,⟨Z1058,(R u101 Z2736 101),Z4133,Z1058⟩,⟨Z1527,Z3323,Z1527,Z1527⟩⟩,⟨⟨(R u1 Z389 1),Z2051,Z3941,(R u1 Z389 1)⟩,⟨Z770,Z2362,Z4032,Z770⟩,⟨Z1196,Z2806,(R Z4163 u56 56),Z1196⟩,⟨Z1543,Z3443,Z1543,Z1543⟩⟩,⟨⟨Z462,(R (R Z2166 u105 105) u122 122),Z3964,Z462⟩,⟨Z801,Z2394,Z4068,Z801⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 Z3106 57),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3743,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z88,(R Z1867 u116 116),Z3903,Z88⟩,⟨Z594,(R Z2270 u124 124),(R Z3992 u20 20),Z594⟩,⟨Z917,(R u121 (R u113 Z2532 113) 121),(R Z4112 u36 36),Z917⟩,⟨Z1431,Z3211,Z1431,Z1431⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1936 101),Z3925,(R u71 Z320 71)⟩,⟨(R u7 Z710 7),Z2342,Z4016,(R u7 Z710 7)⟩,⟨Z1123,Z2753,Z4139,Z1123⟩,⟨Z1531,Z3382,Z1531,Z1531⟩⟩,⟨⟨Z444,Z2061,Z3946,Z444⟩,⟨Z775,Z2368,(R Z4053 u36 36),Z775⟩,⟨Z1217,Z2837,Z1217,Z1217⟩,⟨Z1581,Z3506,Z1581,Z1581⟩⟩,⟨⟨Z485,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3969,Z485⟩,⟨Z811,Z2409,Z4072,Z811⟩,⟨Z1288,(R u57 Z3116 57),Z1288,Z1288⟩,⟨(R Z1657 u128 128),Z3756,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1874 37),Z3909,(R u7 (R u1 Z101 1) 7)⟩,⟨Z599,(R u37 Z2285 37),(R Z3998 u20 20),Z599⟩,⟨Z1017,(R u50 Z2560 50),Z4118,Z1017⟩,⟨(R (R Z1442 u91 91) u124 124),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u7 Z1971 7) 37),(R Z3931 u56 56),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z742 71),Z2348,(R Z4022 u36 36),(R u71 Z742 71)⟩,⟨(R u7 Z1135 7),(R u50 Z2771 50),Z4146,(R u7 Z1135 7)⟩,⟨Z1535,Z3388,Z1535,Z1535⟩⟩,⟨⟨Z453,(R u57 Z2076 57),Z3952,Z453⟩,⟨Z787,Z2372,Z4057,Z787⟩,⟨Z1224,(R (R Z2906 u116 116) u128 128),Z1224,Z1224⟩,⟨Z1589,Z3613,Z1589,Z1589⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z2219 u105 105) u123 123),Z3973,(R u27 Z503 27)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2435,(R Z4079 u36 36),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z3124 57),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3824,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3895,(R u65 Z26 65)⟩,⟨Z546,Z2251,(R Z3980 u20 20),Z546⟩,⟨Z881,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4095 u56 56),Z881⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z187,(R u37 Z1906 37),(R Z3916 u36 36),Z187⟩,⟨(R (R Z647 u69 69) u73 73),Z2329,Z4006,(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1046 u5 5),(R u37 Z2716 37),Z4128,(R Z1046 u5 5)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3319,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R u101 (R u71 Z2000 71) 101),Z3938,(R u7 Z342 7)⟩,⟨Z761,Z2358,Z4027,Z761⟩,⟨(R u71 Z1175 71),Z2794,(R (R Z4158 u51 51) u56 56),(R u71 Z1175 71)⟩,⟨Z1540,Z3424,Z1540,Z1540⟩⟩,⟨⟨Z459,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3960 u20 20),Z459⟩,⟨Z798,Z2388,Z4064,Z798⟩,⟨(R u57 Z1242 57),(R u57 Z2925 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z3666,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1814 u97 97),(R Z3900 u20 20),(R u1 Z43 1)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2262,(R (R Z3987 u20 20) u36 36),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z892,(R Z2487 u128 128),(R Z4107 u36 36),Z892⟩,⟨(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R Z3208 u125 125) u128 128),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z314 7),(R u101 Z1932 101),Z3922,(R u7 Z314 7)⟩,⟨Z701,Z2339,(R Z4012 u51 51),Z701⟩,⟨(R Z1072 u69 69),(R u113 (R u101 Z2738 101) 113),(R Z4135 u51 51),(R Z1072 u69 69)⟩,⟨Z1528,Z3324,Z1528,Z1528⟩⟩,⟨⟨(R u1 Z392 1),Z2052,Z3942,(R u1 Z392 1)⟩,⟨Z771,Z2365,Z4033,Z771⟩,⟨(R (R Z1205 u20 20) u56 56),Z2821,Z4167,(R (R Z1205 u20 20) u56 56)⟩,⟨Z1544,Z3446,Z1544,Z1544⟩⟩,⟨⟨Z478,(R (R Z2167 u105 105) u122 122),Z3965,Z478⟩,⟨Z802,Z2401,Z4069,Z802⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u57 Z3110 57),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z1654 u128 128),Z3745,(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1868 u116 116),Z3904,(R u7 (R u1 Z89 1) 7)⟩,⟨Z595,Z2276,(R (R Z3994 u20 20) u51 51),Z595⟩,⟨(R u27 Z928 27),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z4114,(R u27 Z928 27)⟩,⟨Z1432,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1432,Z1432⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1937 101),Z3926,(R u71 Z321 71)⟩,⟨(R u7 Z714 7),Z2343,Z4018,(R u7 Z714 7)⟩,⟨Z1124,(R u50 Z2758 50),Z4140,Z1124⟩,⟨Z1532,Z3384,Z1532,Z1532⟩⟩,⟨⟨Z446,(R u57 Z2067 57),(R Z3948 u36 36),Z446⟩,⟨Z777,Z2369,Z4054,Z777⟩,⟨Z1219,Z2841,Z1219,Z1219⟩,⟨Z1582,Z3522,Z1582,Z1582⟩⟩,⟨⟨Z493,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3970,Z493⟩,⟨(R u1 Z814 1),Z2414,(R Z4074 u51 51),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z3117 57),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z1658 u128 128),Z3757,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 Z1882 37),Z3910,(R u71 (R u65 Z115 65) 71)⟩,⟨Z605,(R u37 Z2291 37),Z3999,Z605⟩,⟨(R Z1019 u116 116),(R u113 Z2632 113),(R Z4122 u51 51),(R Z1019 u116 116)⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩⟩,⟨⟨Z334,(R u37 (R u7 Z1973 7) 37),(R Z3932 u56 56),Z334⟩,⟨(R u71 Z745 71),Z2349,Z4023,(R u71 Z745 71)⟩,⟨(R u7 Z1139 7),Z2773,(R Z4148 u51 51),(R u7 Z1139 7)⟩,⟨Z1536,Z3390,Z1536,Z1536⟩⟩,⟨⟨Z454,Z2117,Z3953,Z454⟩,⟨Z788,Z2373,Z4058,Z788⟩,⟨Z1225,(R (R Z2907 u116 116) u128 128),Z1225,Z1225⟩,⟨Z1594,Z3644,Z1594,Z1594⟩⟩,⟨⟨(R u27 Z509 27),(R (R Z2220 u105 105) u123 123),(R Z3975 u51 51),(R u27 Z509 27)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2439,Z4085,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3158,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1712,Z3825,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1765,Z3896,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z547,Z2253,(R Z3981 u20 20),Z547⟩,⟨(R u50 Z882 50),(R Z2482 u128 128),Z4099,(R u50 Z882 50)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z287,(R u37 Z1910 37),Z3919,Z287⟩,⟨Z652,Z2330,Z4008,Z652⟩,⟨Z1051,(R u101 Z2729 101),Z4130,Z1051⟩,⟨(R (R Z1496 u89 89) u125 125),Z3321,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z2011,Z3939,(R u7 Z344 7)⟩,⟨Z764,Z2359,(R Z4029 u51 51),Z764⟩,⟨Z1182,Z2799,(R Z4160 u51 51),Z1182⟩,⟨Z1541,Z3425,Z1541,Z1541⟩⟩,⟨⟨Z460,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3961,Z460⟩,⟨Z799,Z2389,Z4065,Z799⟩,⟨(R u57 Z1244 57),(R u57 Z2928 57),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z3670,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1817 u97 97),Z3901,(R u1 Z44 1)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2264,(R Z3990 u20 20),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z895,(R u121 (R u113 Z2525 113) 121),(R (R Z4109 u36 36) u51 51),Z895⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z3209 u122 122) u125 125),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1933 101),Z3923,(R u7 (R Z317 u5 5) 7)⟩,⟨Z704,Z2340,(R Z4013 u56 56),Z704⟩,⟨Z1076,(R u101 Z2742 101),(R Z4136 u56 56),Z1076⟩,⟨Z1529,Z3327,Z1529,Z1529⟩⟩,⟨⟨Z440,Z2054,Z3944,Z440⟩,⟨Z772,Z2366,Z4050,Z772⟩,⟨Z1209,(R (R Z2829 u51 51) u56 56),Z1209,Z1209⟩,⟨Z1545,Z3469,Z1545,Z1545⟩⟩,⟨⟨Z479,Z2170,Z3966,Z479⟩,⟨Z803,Z2404,Z4070,Z803⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z3111 57),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z1655 u128 128),Z3746,(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1869 u116 116),Z3907,(R u7 (R u1 Z99 1) 7)⟩,⟨Z596,(R u37 Z2278 37),(R (R Z3995 u20 20) u56 56),Z596⟩,⟨(R (R Z940 u20 20) u51 51),(R u52 (R u50 Z2553 50) 52),Z4115,(R (R Z940 u20 20) u51 51)⟩,⟨Z1434,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z1434,Z1434⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1939 101),(R Z3929 u51 51),(R u71 Z327 71)⟩,⟨(R u7 Z723 7),Z2345,Z4019,(R u7 Z723 7)⟩,⟨Z1127,Z2762,(R Z4142 u51 51),Z1127⟩,⟨Z1533,Z3385,Z1533,Z1533⟩⟩,⟨⟨Z450,(R u57 Z2070 57),Z3949,Z450⟩,⟨Z778,Z2370,Z4055,Z778⟩,⟨Z1220,Z2855,Z1220,Z1220⟩,⟨Z1583,Z3545,Z1583,Z1583⟩⟩,⟨⟨(R u27 Z496 27),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3971,(R u27 Z496 27)⟩,⟨(R u1 Z817 1),Z2418,Z4077,(R u1 Z817 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u57 Z3118 57),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3820,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R Z1888 u5 5) 37),Z3911,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z621 u5 5),(R Z2299 u173 173),Z4001,(R Z621 u5 5)⟩,⟨(R Z1021 u116 116),(R (R Z2645 u116 116) u123 123),(R Z4123 u51 51),(R Z1021 u116 116)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R (R Z1469 u30 30) u31 31) u157 157)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u7 Z1974 7) 37),Z3935,(R u7 Z339 7)⟩,⟨(R u71 Z748 71),Z2351,Z4024,(R u71 Z748 71)⟩,⟨(R u7 Z1148 7),Z2781,(R Z4149 u56 56),(R u7 Z1148 7)⟩,⟨Z1537,Z3412,Z1537,Z1537⟩⟩,⟨⟨Z455,Z2124,(R Z3955 u51 51),Z455⟩,⟨Z791,Z2374,(R Z4060 u51 51),Z791⟩,⟨Z1226,(R (R Z2910 u116 116) u128 128),Z1226,Z1226⟩,⟨Z1595,Z3645,Z1595,Z1595⟩⟩,⟨⟨(R u27 Z512 27),(R Z2221 u123 123),(R Z3976 u56 56),(R u27 Z512 27)⟩,⟨Z864,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4087,Z864⟩,⟨Z1331,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1331,Z1331⟩,⟨(R u50 Z1732 50),Z3854,(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z1788 u36 36) u51 51),Z3897,(R u1 Z37 1)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2254,(R Z3983 u20 20),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u50 Z884 50),(R Z2485 u128 128),Z4101,(R u50 Z884 50)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z293,(R u37 Z1911 37),Z3920,Z293⟩,⟨Z656,Z2332,Z4009,Z656⟩,⟨Z1054,(R u113 (R u101 Z2732 101) 113),Z4132,Z1054⟩,⟨(R (R Z1498 u89 89) u125 125),Z3322,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z2026,(R Z3940 u20 20),(R u71 Z366 71)⟩,⟨Z768,Z2361,(R Z4030 u56 56),Z768⟩,⟨Z1184,(R Z2802 u114 114),(R Z4161 u51 51),Z1184⟩,⟨Z1542,Z3427,Z1542,Z1542⟩⟩,⟨⟨Z461,(R (R Z2164 u105 105) u122 122),Z3962,Z461⟩,⟨Z800,Z2392,(R Z4067 u36 36),Z800⟩,⟨(R u57 Z1245 57),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z3742,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1866,Z3902,(R u1 Z45 1)⟩,⟨Z593,Z2267,(R Z3991 u20 20),Z593⟩,⟨Z901,(R u121 (R u113 Z2529 113) 121),(R (R Z4110 u36 36) u56 56),Z901⟩,⟨(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R Z3210 u122 122) u128 128),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1934 101),Z3924,(R u71 Z319 71)⟩,⟨(R u7 Z707 7),Z2341,Z4015,(R u7 Z707 7)⟩,⟨Z1080,(R u113 (R u101 Z2745 101) 113),Z4138,Z1080⟩,⟨Z1530,Z3328,Z1530,Z1530⟩⟩,⟨⟨Z443,Z2057,Z3945,Z443⟩,⟨Z774,Z2367,Z4051,Z774⟩,⟨Z1212,Z2834,Z1212,Z1212⟩,⟨Z1546,Z3501,Z1546,Z1546⟩⟩,⟨⟨Z482,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3968 u36 36),Z482⟩,⟨Z808,Z2406,Z4071,Z808⟩,⟨(R u57 Z1253 57),(R u57 Z3112 57),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z1656 u128 128),Z3754,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1870 u116 116),Z3908,(R u7 (R u1 Z100 1) 7)⟩,⟨Z598,(R u37 Z2281 37),(R Z3997 u20 20),Z598⟩,⟨Z947,(R u52 (R u50 Z2554 50) 52),Z4116,Z947⟩,⟨Z1437,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z1437,Z1437⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R u7 Z1962 7) 37),(R Z3930 u51 51),(R u71 Z328 71)⟩,⟨(R u71 Z739 71),Z2346,Z4020,(R u71 Z739 71)⟩,⟨(R u7 Z1132 7),(R u50 Z2770 50),Z4145,(R u7 Z1132 7)⟩,⟨Z1534,Z3386,Z1534,Z1534⟩⟩,⟨⟨Z452,(R u57 Z2074 57),Z3951,Z452⟩,⟨Z780,Z2371,Z4056,Z780⟩,⟨Z1221,Z2895,Z1221,Z1221⟩,⟨Z1588,Z3551,Z1588,Z1588⟩⟩,⟨⟨(R u27 Z499 27),(R (R Z2217 u105 105) u123 123),Z3972,(R u27 Z499 27)⟩,⟨(R u1 Z823 1),Z2420,Z4078,(R u1 Z823 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z3123 57),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3823,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3913,(R u71 (R u65 Z126 65) 71)⟩,⟨Z628,(R u101 Z2311 101),Z4003,Z628⟩,⟨(R Z1022 u116 116),(R u37 Z2703 37),(R Z4124 u56 56),(R Z1022 u116 116)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R (R Z1470 u30 30) u31 31) u157 157)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 (R u71 Z1988 71) 101),Z3936,(R u7 Z340 7)⟩,⟨(R u71 Z749 71),Z2353,Z4025,(R u71 Z749 71)⟩,⟨(R u71 Z1163 71),Z2788,Z4151,(R u71 Z1163 71)⟩,⟨Z1538,Z3413,Z1538,Z1538⟩⟩,⟨⟨Z456,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3956 u56 56),Z456⟩,⟨Z796,Z2375,(R Z4061 u56 56),Z796⟩,⟨Z1228,(R (R Z2911 u116 116) u128 128),Z1228,Z1228⟩,⟨(R Z1600 u91 91),Z3663,(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩,⟨⟨Z515,(R (R Z2222 u105 105) u123 123),Z3978,Z515⟩,⟨Z869,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4089,Z869⟩,⟨(R Z1335 u89 89),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z1749,Z3866,Z1749,Z1749⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1191667 ok1191667)
