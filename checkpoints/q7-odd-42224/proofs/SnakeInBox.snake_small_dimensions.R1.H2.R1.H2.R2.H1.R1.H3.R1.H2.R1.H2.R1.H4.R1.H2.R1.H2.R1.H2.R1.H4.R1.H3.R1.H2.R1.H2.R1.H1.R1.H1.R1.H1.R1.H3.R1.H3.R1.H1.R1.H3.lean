import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2472505 : Store4 := (node (node (node (node (node (lf 155653) (lf 12617969311018801217558) (lf 1523719) (lf 155653)) (node (lf 98966516727954) (lf 8389501035) (lf 138549740404776) (lf 98966516727954)) (node (lf 125906229469349) (lf 141304224751841) (lf 15034081376) (lf 125906229469349)) (node (lf 1116994424494424216) (lf 3457353) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 581639) (lf 68725987057755) (lf 15436144742) (lf 581639)) (node (lf 12416393353) (lf 7449960551) (lf 12080144436) (lf 12416393353)) (node (lf 6789194545579406164104) (lf 3162383) (lf 136354475212896) (lf 6789194545579406164104)) (node (lf 811075) (lf 3424613) (lf 811075) (lf 811075))) (node (node (lf 1187975) (lf 12986944728738600517664) (lf 125354526933016) (lf 1187975)) (node (lf 2214797329) (lf 679987) (lf 15033876576) (lf 2214797329)) (node (lf 11068532859376786292748) (lf 3277083) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12175328519692063703106) (lf 3252619) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 11879456905) (lf 1892455) (lf 126454307012636) (lf 11879456905)) (node (lf 55528894275619) (lf 140754200363192) (lf 1695811) (lf 55528894275619)) (node (lf 3557187603) (lf 3375405) (lf 3557187603) (lf 3557187603)) (node (lf 1695943) (lf 3359103) (lf 1695943) (lf 1695943)))) (node (node (node (lf 9518817198302440767492) (lf 66526963769431) (lf 13422362631) (lf 9518817198302440767492)) (node (lf 1252047976952643590) (lf 7315693613) (lf 11543273516) (lf 1252047976952643590)) (node (lf 1324114368157466630) (lf 3195139) (lf 15436734566) (lf 1324114368157466630)) (node (lf 103916399665325) (lf 3260747) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 1122313) (lf 53332555702301) (lf 16912539772) (lf 1122313)) (node (lf 120409073885339) (lf 131407344681134) (lf 117659824472116) (lf 120409073885339)) (node (lf 8560118009301034123400) (lf 3326223) (lf 138553766936676) (lf 8560118009301034123400)) (node (lf 15302492360) (lf 3424615) (lf 15302492360) (lf 15302492360))) (node (node (lf 1695903) (lf 1153045214564843680) (lf 92369446043676) (lf 1695903)) (node (lf 123705863954585) (lf 2039991) (lf 16912924796) (lf 123705863954585)) (node (lf 1450033) (lf 3178785) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 3449251) (lf 1925339) (lf 1925339))) (node (node (lf 1812127763) (lf 1612345298024710182) (lf 98967321215016) (lf 1812127763)) (node (lf 55528894308389) (lf 1007723) (lf 15435874371) (lf 55528894308389)) (node (lf 20669964324) (lf 3391797) (lf 20669964324) (lf 20669964324)) (node (lf 5436448841) (lf 10200743943) (lf 5436448841) (lf 5436448841)))) (node (node (node (lf 10872832134) (lf 66526426882073) (lf 1695879) (lf 10872832134)) (node (lf 1253401) (lf 68726792429613) (lf 117659287601196) (lf 1253401)) (node (lf 127005875314855) (lf 3350935) (lf 16913129596) (lf 127005875314855)) (node (lf 139100906021037) (lf 3490135) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 79791760605864921497911300) (lf 1826911) (lf 98966247473176) (lf 79791760605864921497911300)) (node (lf 1279039888305635340) (lf 1657385143260282928) (lf 136351522422836) (lf 1279039888305635340)) (node (lf 102815948431523) (lf 3277079) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 3375473) (lf 1646665) (lf 1646665))) (node (node (lf 1140957193) (lf 7181492323) (lf 12483526684) (lf 1140957193)) (node (lf 11208532131) (lf 2039929) (lf 1695930) (lf 11208532131)) (node (lf 401453) (lf 3227943) (lf 401453) (lf 401453)) (node (lf 7315628109) (lf 3187075) (lf 7315628109) (lf 7315628109))) (node (node (lf 12147957907) (lf 128108608430249) (lf 109962437656616) (lf 12147957907)) (node (lf 88255274378863047984037892) (lf 208915598884956) (lf 117661166649416) (lf 88255274378863047984037892)) (node (lf 101717107974313) (lf 3522869) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510223377) (lf 11274616839) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 1105927) (lf 66526426767385) (lf 15033491552) (lf 1105927)) (node (lf 10330573015638421454856) (lf 139104127590573) (lf 136350985551916) (lf 10330573015638421454856)) (node (lf 26940786663461) (lf 3514795) (lf 136353804124246) (lf 26940786663461)) (node (lf 139100905906333) (lf 3490145) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 24740957888517) (lf 6376087639) (lf 109961363914776) (lf 24740957888517)) (node (lf 2214830105) (lf 1007699) (lf 13423263816) (lf 2214830105)) (node (lf 1053937981860438178) (lf 3490073) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1477229061658451976) (lf 3482023) (lf 1477229061658451976) (lf 1477229061658451976))) (node (node (lf 3288604689) (lf 1603340847750594596) (lf 13892812828) (lf 3288604689)) (node (lf 1351717) (lf 25233924184) (lf 15436562534) (lf 1351717)) (node (lf 97318524526761) (lf 3457321) (lf 97318524526761) (lf 97318524526761)) (node (lf 647239) (lf 3416479) (lf 647239) (lf 647239))) (node (node (lf 1482899) (lf 1117020816129196200) (lf 123156577386536) (lf 1482899)) (node (lf 99517413499043) (lf 17181941948) (lf 136352864600136) (lf 99517413499043)) (node (lf 101716973658265) (lf 3473729) (lf 101716973658265) (lf 101716973658265)) (node (lf 1761367) (lf 12080021511) (lf 1761367) (lf 1761367))))) (node (node (node (node (lf 548869) (lf 12617996333166656798742) (lf 1523847) (lf 548869)) (node (lf 1237015) (lf 7315742765) (lf 98967589650476) (lf 1237015)) (node (lf 125906229502117) (lf 17249042680) (lf 15301640271) (lf 125906229502117)) (node (lf 12617998506) (lf 3490121) (lf 12617998506) (lf 12617998506))) (node (node (lf 1237127) (lf 53332555816989) (lf 16643981319) (lf 1237127)) (node (lf 828750302635278472) (lf 909419) (lf 109963242962996) (lf 828750302635278472)) (node (lf 8560118009301034123428) (lf 3211535) (lf 138553498501216) (lf 8560118009301034123428)) (node (lf 1679561) (lf 3457381) (lf 1679561) (lf 1679561))) (node (node (lf 1433745) (lf 12986944728738600452128) (lf 126454038577176) (lf 1433745)) (node (lf 6509830169) (lf 1666398938913718322) (lf 15302312036) (lf 6509830169)) (node (lf 11068532859376786243596) (lf 3391773) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695949) (lf 3375481) (lf 1695949) (lf 1695949))) (node (node (lf 14026940553) (lf 61029808136231) (lf 136349911810076) (lf 14026940553)) (node (lf 29140078370853) (lf 1024123) (lf 14362001475) (lf 29140078370853)) (node (lf 1482805) (lf 3391789) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 3383707) (lf 1827023) (lf 1827023)))) (node (node (node (lf 1204359) (lf 53332287348761) (lf 13422878792) (lf 1204359)) (node (lf 100615582834835) (lf 8389501005) (lf 109962706092076) (lf 100615582834835)) (node (lf 96218610196643) (lf 3227907) (lf 16643981391) (lf 96218610196643)) (node (lf 103916399665309) (lf 3342667) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 40133852209157) (lf 68725987057693) (lf 85772107743256) (lf 40133852209157)) (node (lf 120409073868947) (lf 7449976913) (lf 123157382692916) (lf 120409073868947)) (node (lf 8560118009301034107016) (lf 3490065) (lf 136354877866086) (lf 8560118009301034107016)) (node (lf 56630687899719) (lf 3506535) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1695919) (lf 1153045214564843680) (lf 94568469331996) (lf 1695919)) (node (lf 123705863905425) (lf 1892567) (lf 1523779) (lf 123705863905425)) (node (lf 3288703017) (lf 3277089) (lf 3288703017) (lf 3288703017)) (node (lf 128657491869900) (lf 3473785) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 1269907) (lf 1612349146650951718) (lf 12215189544) (lf 1269907)) (node (lf 29140078338053) (lf 1007707) (lf 16643981379) (lf 29140078338053)) (node (lf 103366442524836) (lf 3424565) (lf 103366442524836) (lf 103366442524836)) (node (lf 6510223433) (lf 10201653272) (lf 6510223433) (lf 6510223433)))) (node (node (node (lf 872488965) (lf 66526963769417) (lf 14362001415) (lf 872488965)) (node (lf 1261025489527685128) (lf 68726792233005) (lf 123156845821996) (lf 1261025489527685128)) (node (lf 8486285992611741450374) (lf 3416479) (lf 123159664394326) (lf 8486285992611741450374)) (node (lf 139100906021021) (lf 3539287) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 92919001391241) (lf 53332690034775) (lf 12215058456) (lf 92919001391241)) (node (lf 1279072873855819802) (lf 202317522141232) (lf 138550545711156) (lf 1279072873855819802)) (node (lf 129205167038635) (lf 3375385) (lf 129205167038635) (lf 129205167038635)) (node (lf 1477229061658452038) (lf 3408241) (lf 1477229061658452038) (lf 1477229061658452038))) (node (node (lf 3288473613) (lf 6913024035) (lf 10469531676) (lf 3288473613)) (node (lf 11476967587) (lf 25233924184) (lf 14362820694) (lf 11476967587)) (node (lf 3288670225) (lf 3375401) (lf 3288670225) (lf 3288670225)) (node (lf 1941709) (lf 3219847) (lf 1941709) (lf 1941709))) (node (node (lf 1253523) (lf 136904835899561) (lf 11274936360) (lf 1253523)) (node (lf 95119098552483) (lf 208915598770268) (lf 123158724870216) (lf 95119098552483)) (node (lf 101717107974297) (lf 3375425) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008921229322190992) (lf 11275395112) (lf 1008921229322190992) (lf 1008921229322190992)))) (node (node (node (lf 73735) (lf 1794139) (lf 15301640199) (lf 73735)) (node (lf 1261056276323049480) (lf 139104127393965) (lf 138550008840236) (lf 1261056276323049480)) (node (lf 1333091880732508196) (lf 3547567) (lf 138552827412566) (lf 1333091880732508196)) (node (lf 21475229728) (lf 3514795) (lf 21475229728) (lf 21475229728))) (node (node (lf 42334217805837) (lf 1843297) (lf 13892780056) (lf 42334217805837)) (node (lf 2214830097) (lf 1007667) (lf 1491023) (lf 2214830097)) (node (lf 1417261) (lf 3522841) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 3506545) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 5436088337) (lf 195719848542244) (lf 117658213859356) (lf 5436088337)) (node (lf 29139809902627) (lf 25233924184) (lf 16644522104) (lf 29139809902627)) (node (lf 97318390276241) (lf 3522857) (lf 97318390276241) (lf 97318390276241)) (node (lf 778319) (lf 3441021) (lf 778319) (lf 778319))) (node (node (lf 1286297) (lf 7315742763) (lf 125355600674856) (lf 1286297)) (node (lf 125906229436579) (lf 16980476092) (lf 14362001487) (lf 125906229436579)) (node (lf 136901614280873) (lf 3506497) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232641372183) (lf 12080701492) (lf 52232641372183) (lf 52232641372183))))) (node (node (node (node (lf 286739) (lf 122060220711062) (lf 548871) (lf 286739)) (node (lf 47830433718291) (lf 68726792478765) (lf 12215222316) (lf 47830433718291)) (node (lf 1368103) (lf 17249042656) (lf 15302516836) (lf 1368103)) (node (lf 12617998490) (lf 3195211) (lf 12617998490) (lf 12617998490))) (node (node (lf 1368199) (lf 68725718605853) (lf 16644104312) (lf 1368199)) (node (lf 155037179535378) (lf 909415) (lf 12080242740) (lf 155037179535378)) (node (lf 8560081976655523119240) (lf 3244303) (lf 126459138850916) (lf 8560081976655523119240)) (node (lf 1876169) (lf 3539301) (lf 1876169) (lf 1876169))) (node (node (lf 1302663) (lf 12986944728738332016672) (lf 136349643374616) (lf 1302663)) (node (lf 6509830161) (lf 2040039) (lf 15436529766) (lf 6509830161)) (node (lf 8707709976289488486564) (lf 3490077) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794255) (lf 3408249) (lf 1794255) (lf 1794255))) (node (node (lf 14027202705) (lf 1612349146651181126) (lf 138548935098396) (lf 14027202705)) (node (lf 55528357437477) (lf 8389615723) (lf 15033172035) (lf 55528357437477)) (node (lf 169328347856932) (lf 3457325) (lf 169328347856932) (lf 169328347856932)) (node (lf 1958095) (lf 3441023) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1335431) (lf 66526426882121) (lf 1695751) (lf 1335431)) (node (lf 100615985504407) (lf 8389500973) (lf 11543371820) (lf 100615985504407)) (node (lf 100616656707747) (lf 3252619) (lf 16644694136) (lf 100616656707747)) (node (lf 139100906021045) (lf 3359063) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 40133852274697) (lf 68725718491165) (lf 92369177608216) (lf 40133852274697)) (node (lf 981871590655615122) (lf 202317522370640) (lf 125356405981236) (lf 981871590655615122)) (node (lf 1400875) (lf 3211543) (lf 138553901154406) (lf 1400875)) (node (lf 963883583378350214) (lf 3539303) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 927837191354318982) (lf 6913040483) (lf 98966515908636) (lf 927837191354318982)) (node (lf 1335331) (lf 1892535) (lf 13423296584) (lf 1335331)) (node (lf 3288703017) (lf 3195173) (lf 3288703017) (lf 3288703017)) (node (lf 6241787981) (lf 3506553) (lf 6241787981) (lf 6241787981))) (node (node (lf 10403111059) (lf 1071984270166769830) (lf 12483625000) (lf 10403111059)) (node (lf 55528894341157) (lf 2072701) (lf 16912449603) (lf 55528894341157)) (node (lf 12282290327) (lf 3473717) (lf 12282290327) (lf 12282290327)) (node (lf 53331750363153) (lf 10469212167) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 2483101701) (lf 53332287234073) (lf 14362402902) (lf 2483101701)) (node (lf 1261056276323049494) (lf 139104127639781) (lf 125355869110316) (lf 1261056276323049494)) (node (lf 8486322024707295297670) (lf 3449251) (lf 125358687682646) (lf 8486322024707295297670)) (node (lf 139100905971885) (lf 3277149) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 110512261243017) (lf 6510338139) (lf 12483493912) (lf 110512261243017)) (node (lf 1279072873855819788) (lf 202317387923504) (lf 1523894) (lf 1279072873855819788)) (node (lf 102816082649251) (lf 3408153) (lf 102816082649251) (lf 102816082649251)) (node (lf 1477224663142154248) (lf 3441009) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 2214731785) (lf 1876069) (lf 109961632350236) (lf 2214731785)) (node (lf 11476983971) (lf 3080313) (lf 15033909344) (lf 11476983971)) (node (lf 401449) (lf 3408169) (lf 401449) (lf 401449)) (node (lf 1695823) (lf 3375485) (lf 1695823) (lf 1695823))) (node (node (lf 12147990675) (lf 128108474212521) (lf 13892911144) (lf 12147990675)) (node (lf 99517145063587) (lf 17181941996) (lf 125357748158536) (lf 99517145063587)) (node (lf 101717107875993) (lf 3408193) (lf 101717107875993) (lf 101717107875993)) (node (lf 6107619411) (lf 11543085063) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 188423) (lf 6376104027) (lf 15301927012) (lf 188423)) (node (lf 10805780631) (lf 1067481769849749676) (lf 12215287860) (lf 10805780631)) (node (lf 1333091880732508168) (lf 3178761) (lf 125359358771296) (lf 1333091880732508168)) (node (lf 581699) (lf 3539297) (lf 581699) (lf 581699))) (node (node (lf 9887797112474236461060) (lf 53332555735073) (lf 117657945423896) (lf 9887797112474236461060)) (node (lf 53328528777233) (lf 811091) (lf 1695926) (lf 53328528777233)) (node (lf 11068262641749675245580) (lf 3195163) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 876621) (lf 3539313) (lf 876621) (lf 876621))) (node (node (lf 5436219409) (lf 195720318328868) (lf 123155772080156) (lf 5436219409)) (node (lf 55528088969251) (lf 17249018089) (lf 16912957564) (lf 55528088969251)) (node (lf 97318457409680) (lf 3195179) (lf 97318457409680) (lf 97318457409680)) (node (lf 909391) (lf 3473789) (lf 909391) (lf 909391))) (node (node (lf 1482905) (lf 15906726059) (lf 126455112319016) (lf 1482905)) (node (lf 99517413531813) (lf 909407) (lf 14362992726) (lf 99517413531813)) (node (lf 136901614182553) (lf 3522881) (lf 136901614182553) (lf 136901614182553)) (node (lf 12617996333166656897094) (lf 1490951) (lf 12617996333166656897094) (lf 12617996333166656897094))))) (node (node (node (node (lf 548899) (lf 53332287348809) (lf 1105987) (lf 548899)) (node (lf 1252013892092182534) (lf 8389501029) (lf 12483657772) (lf 1252013892092182534)) (node (lf 1324080283297005574) (lf 17249009888) (lf 15435874383) (lf 1324080283297005574)) (node (lf 103366643761306) (lf 3244363) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1630343) (lf 68725987057741) (lf 16912449543) (lf 1630343)) (node (lf 102814874558611) (lf 7449960551) (lf 13893009460) (lf 102814874558611)) (node (lf 8560118005452542083208) (lf 3260687) (lf 136354743648356) (lf 8560118005452542083208)) (node (lf 1876173) (lf 3359079) (lf 1876173) (lf 1876173))) (node (node (lf 1433735) (lf 123709957996704) (lf 138548666662936) (lf 1433735)) (node (lf 10625756950164750401552) (lf 2040023) (lf 16644489336) (lf 10625756950164750401552)) (node (lf 16040468655) (lf 3522845) (lf 16040468655) (lf 16040468655)) (node (lf 1925327) (lf 3424633) (lf 1925327) (lf 1925327))) (node (node (lf 1204243) (lf 1612349146651181094) (lf 94569274638376) (lf 1204243)) (node (lf 29139809902597) (lf 8389615707) (lf 15301640259) (lf 29139809902597)) (node (lf 20669964338) (lf 3375413) (lf 20669964338) (lf 20669964338)) (node (lf 1712209) (lf 3539327) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1335443) (lf 48934106505241) (lf 1105999) (lf 1335443)) (node (lf 118209782161559) (lf 7315497005) (lf 13892943916) (lf 118209782161559)) (node (lf 127004935774371) (lf 3285391) (lf 16912449615) (lf 127004935774371)) (node (lf 103916399599773) (lf 3424599) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 40134926082057) (lf 12839366271999406604316) (lf 94568200896536) (lf 40134926082057)) (node (lf 1286173) (lf 202317522370608) (lf 126455917625396) (lf 1286173)) (node (lf 163834346430498) (lf 3227927) (lf 138555109113976) (lf 163834346430498)) (node (lf 1035945575865442438) (lf 3285391) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 1187857) (lf 6778806307) (lf 12215091228) (lf 1187857)) (node (lf 2617548835) (lf 1761463) (lf 1523791) (lf 2617548835)) (node (lf 3288702993) (lf 3211559) (lf 3288702993) (lf 3288702993)) (node (lf 7315529805) (lf 3539321) (lf 7315529805) (lf 7315529805))) (node (node (lf 10537345171) (lf 128108608659625) (lf 11274838056) (lf 10537345171)) (node (lf 55528894275589) (lf 208915598884972) (lf 13893173320) (lf 55528894275589)) (node (lf 101167352037526) (lf 3506485) (lf 101167352037526) (lf 101167352037526)) (node (lf 5436416017) (lf 10470088732) (lf 5436416017) (lf 5436416017)))) (node (node (node (lf 2483134469) (lf 66526963769369) (lf 15033171975) (lf 2483134469)) (node (lf 1261056275853262856) (lf 139104127590605) (lf 126455380754476) (lf 1261056275853262856)) (node (lf 1384489) (lf 3482023) (lf 126458199326806) (lf 1384489)) (node (lf 139100905971869) (lf 3408225) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 24740957921293) (lf 6510338135) (lf 10201096216) (lf 24740957921293)) (node (lf 1318945) (lf 1007715) (lf 1491011) (lf 1318945)) (node (lf 129205167022243) (lf 3424537) (lf 129205167022243) (lf 129205167022243)) (node (lf 1477229061188665352) (lf 3457393) (lf 1477229061188665352) (lf 1477229061188665352))) (node (node (lf 3288473609) (lf 195720318328930) (lf 10469629980) (lf 3288473609)) (node (lf 93469629776035) (lf 25233924184) (lf 15302344804) (lf 93469629776035)) (node (lf 401425) (lf 3424553) (lf 401425) (lf 401425)) (node (lf 663631) (lf 3391869) (lf 663631) (lf 663631))) (node (node (lf 1286291) (lf 136904835670185) (lf 117659019165736) (lf 1286291)) (node (lf 125905424130211) (lf 140754468831420) (lf 126457259802696) (lf 125905424130211)) (node (lf 136901614297257) (lf 3440961) (lf 136901614297257) (lf 136901614297257)) (node (lf 5839151123) (lf 11543830572) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 319495) (lf 6241869851) (lf 15435874311) (lf 319495)) (node (lf 10268893321) (lf 1135037413930401964) (lf 12483723316) (lf 10268893321)) (node (lf 1333091880732491784) (lf 3178765) (lf 126458870415456) (lf 1333091880732491784)) (node (lf 680003) (lf 3391845) (lf 680003) (lf 680003))) (node (node (lf 148439304372230) (lf 12986944728738600517712) (lf 123155503644696) (lf 148439304372230)) (node (lf 6509830173) (lf 811059) (lf 14362787926) (lf 6509830173)) (node (lf 11068532859376786292772) (lf 3244315) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 745539) (lf 3359091) (lf 745539) (lf 745539))) (node (node (lf 82209907429036952849055752) (lf 129757943210148) (lf 125354795368476) (lf 82209907429036952849055752)) (node (lf 29140078338083) (lf 17249018041) (lf 13422362691) (lf 29140078338083)) (node (lf 3557187619) (lf 3244331) (lf 3557187619) (lf 3557187619)) (node (lf 1712335) (lf 3539325) (lf 1712335) (lf 1712335))) (node (node (lf 1482909) (lf 1941613) (lf 136350717116456) (lf 1482909)) (node (lf 125905692598437) (lf 210014909087838) (lf 15033172047) (lf 125905692598437)) (node (lf 1116994424628641944) (lf 3547567) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12617996333166656897046) (lf 1491079) (lf 12617996333166656897046) (lf 12617996333166656897046))))))
set_option maxRecDepth 524288 in
private def p2472505 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17c61d083db0689150607483a384ba15041d1423983ea08e415285f08c1f0a0430746118b5a0e14307c2e505dd15762ae82f08c1b09cc07f81228b4704141354591850e1642197c1670b4605a2043c32f010d182e074811a8b0f0a942c34589854a1622304c36b066a093c303c16901ce16e62dc81668c0b0f7c301c33502d10c7e11583ae807f07ac122403d807e0c7c01e460182ae066a2fdc2e90bf517fe0aa819a877707c41dd45fd87560e721ddc0c502ae0eec12245fb85d60e122fcc2bd04c917de2a2826486530ca404a45f585120aba1d5c36b03350e0613283ab07520e041f281fd05721772161c2c306cd17ce16484b48ac301cc2b045f183560e3a2f1c02f0bc517be18082f88b6305542d845e98bd2066a2f6c295052e072a1abc357033517ae10985428bd30c941bc45e782f617822f2c3130336005409245e3866e026a155c0a7030906ce15581b28bc303f40c4816a861f039c18745df86d60efa1ecc3d902cd04de09b80d6861b0214186455b868a156c15743a387460f7417745dd846e0bfa156c2ef0ab60ab22edc28d029a16421dfc155077d176615e8268861f0c8c06d8308849f054c060819a845f0c3c11740dd849e03722ebc15108cd175605c858c8ba70e3410045d1818207ca12cc11f019e047206ec0dd04b1173e0af816101ce0c322e6c01d003602622e5c1d703ba0aca2e4c1d703b609122e3c29905f5171611d83068013002404445c383ba076c17f43bb87760aca2e0c2310b7f0a9417f45bd852a0bea2cbc0e30b2d025e00e801b012d16ee07183128b7316940f945b78186066a2dac0c3017211722d9c38d06650ece1d982ae87770e641dd438f85fe0e3c0fe45b1805e047a03ac07507dd16be07c816a8b0b0b141638516824b161404d405f806e07bc02f40a1824a028409145ad85020e122cec15b02b21672098c13101e6043406b402582de0b340c18131004916ae2808217087516a6280820909f9169e25c821908650dc62d383710871169e1068219087916960af8161061502ae0c280ab002106be0f081ae88331064008442188520042208c3eb00210fbe212801087a70ffc00843d187f600421e0c41500210ee62108010876f0fbc008439b883a00421c8c3f700210e0e205801086ff10440e541ad83c206b21a8c3c106a10cbe1e0832e86130f4c184403f87a200fa1adc37f06b5017e1cd805e87030e6c1c8432b87360e0a192c3b9076d0c861dc838080bf0cac02f403f864200fa0f9c325007d00c600d80308213007c0844107803e041a043c01d010d022600e80888227077c0f94025804a044a08ac02502290aa60f282a88b3f078c0ef859e8af70a94196c24d04cd0c9e193803e801300242bd832c8b4705840af80e70615168602d82b286130c24004459f848e14021f1c2bf04b10b0e1f182c2840b04c40c1408f811e08122cec04d0047008c012816e879313441e4459b831e04cc0c1459984720e121a4c03f06420f441a443af85c60bc21a6c3d306990c9e1d783268b2f03a424a459581da038c23d459385c60d661ac82f08793100c02643c78262035a119c1f5046607f21c5c3c707920ed21a9c54506a507061c581c08ae3026c194c32902cd0f5e13f82fa86b315c41eb4317862e0d622c8c2ef0ab60ad22c7c1ab04d10cee14382ee866f0f2419b431b86360cea2c6c15106f90c8e191803e8b170ca404d45898356161e12682648a8702fc1be4357823e150c1ab4387870e070229bc24d04ad0e560a8819a871314dc16d430f872a0704187838886730b6c04a83cd07360ce22c2c543066d15fe137857e81970324065458384320b6a29bc53702cd160629b8164871b0f8c1c6457f81ee097a2bec24d04b115ee1e983088a830adc15d825b0a8205922bcc4b101d2149a2a5c2a705fd0ec615d82f0868b0b8c177431986320d12170c30705f109ee0c982f8828705f413b82e0827b04f40a1827b025d0df60cd837d0a960b5a095c20905ad034609480d102550e9e1d883a6828b04c40a2457781ee049a0d7c027035d0f6629b82d486870f641a1457583a60bd21b4c0fd032a05aa189c16906260da22b9c2a504cd0c4e1898375033515c618983c505a515be171829105dd15b629c839f873e0b522b5c565033506be16282c7035d0d960a1836505dd14e6126825a86db04340b74317862e0db21a3c31b068d0d961ee83b906c90e7e29c839e87670ecc2b4c3d9073d159e07a816a8acb0df42a582d4867b0f4c19e436387b20d8a1aec3d306b9158e18082e087430f241d04561880600421d8c3e307610e1601f81c106460f4c1c2455f8a92066a1ccc39b0731157612083d707b20e5a2adc547076515661f083b087530f241d443e187c60f822abc3c9078d15562a283c28aa70a94157455182960efe05c819a871f0f941e4838e86e30844278433586360dc2194c36907b20cd218ec27f05dd032e065804c85870efc1614031807e00c419083d106390c4601f83110651153e07181648a9b03b40b2454b86360f3a2a4c3750a8f0f641eb454587c60e9a2a1c3c906ed0c36004803f06120f4c191430b80120c34185454186da0e8e1dc83a286d70c6c1be4315862a0daa29fc2ef0a7b0b5429dc3d70a730f641e24537878a14d61ec83688a67088c11982408a6314c4104821309e114c6289820d09e5) (ReplayFast.packedGroup 6 0xb6c1e783350952104c27d84e308b60d2c2a180db071d12f600e80210405129e22d84a7092107b605f819b02a607b2253c0bf0875123e0c982e088eb053c0cd4459817e133a21dc14b033510361e182d283db0b5c1e783350696036c0f940bd817a07b21c7c15303e50d2e0b08388865b06442e342f7817e14ea178c62d06f50a760a585ba84e3159c1f7424983220bda120c10d0aed07960718499053207860f1818683bf01dc1f74139853604e20d3c1a7001d07560aa837c839704140b741c78b2a165c23341c381d616e2007c00f03950136007804c825315d40d4406380c6019409440c7834a13da036c51505321242033c241039a0912007c5a90a1a0b5425e806d001e129c25e80670a22031c0e381c302e20da4268818d05f605ac080829c801f13440338511079e0dac00782fb0326064422c848f02a2066c05b80bf0b3d003e13f800e815b0644170400f83be0f2c19283c30a8a003c20681d5034a141425e80ad0a1215f415280e1065a0abc08381570c51077e26880670a220f2c19283cf06d613bc0f0850503ca0bec2e3827f091e054415782a503be12f20f2c0670a22064c0c88459091e05440cd85eb016e167a0f1c19105f5078612a81c3035102b606382710159077e1668508838b03143004111810605ba063c00f08e902b6007847502220792047c1510b55019e25e80670a0a0a1c0474067859a1424033808f868a0f6c2ab82d500db0b242864067801e11d413f828d091e03fc12f828105160a94171800f08ea138420681d504e6143416a83c3079e0f141e583e106d6151c19285bf05e208742d683850b42066a025c28b0b31003e0aa800f05c616a428682ed09c210340ea81df03c60c0c16a853f079e0f14145828106d6151c0cd82f1016e092428082210c2d0126145822d05e5009614380ca801f14442d4850d097a003c0f0808f02aa077c0f1837d016e091a007c5a90a1a0b541e58325079e0cd41b581c7038a070c2f9838f03060614047823b02aa066c007805b07ae0ad2007c43b038e07140e185f3022e138420681d5009601240f983270696031c05780ad001e019c0368139004a05cc25380db81b605a21c7c1c7038a070c2f985a90a1a06340c884a7091e038c16a8603079d023e2d4850d011e14040e281c7038617cc31e85a90a1a05540e281c70386064c2a1838e8c7b16a4170460b857216fa2fec0c302aa17f401f419983320bea06ec60b01ba04221d1c28707450536152814d0b570a342ad45a9859212f22a4c083040513f602e8384811f023c2d543b38456164a0f0c2110765023e0f081e3011e16a21d9c2cf09f90b760b885e0853f053c1c2413782e205aa06ac5490689018609b86310326060c06980d5026a0be416f82dd00c1074e0a883b2826f18f4162852d0c6212cc24d8151054a0ecc29480f704e6097c0e9829f026e043426443b385120eca31ec18b0c790ece1d986268c7f189c1dac3a1076a154e14481510aa518f60bd85668c770a9431cc2d50a5518de29280e9095d0f1e08783c68197032c16a4635854a17c22bec39f0af918ce0aa84788c63063c102462f8ad2187a189c0b90625184629a85470762059a198c35b023d02a6054818484fb09f40c14089864e0cc40444599844e0bca06dc0e701b60c2a1a4c349018d0f1e07983c68157002c05541e583c20794136430d82ae1842175c01d0619076e0ed859884730bac11c45f389a2072a26dc50d0395061e2f984da826704cc0c345f981de096a194c20f0651150614385408157003c0554201835606b61c685450bf20802013c027035918b61cc803e8c4f03b4144857c8b1f0a941c041ed83da09120aec24d0b1d048e17182fe80c3048c030815c8bb3176410043a7874e0aba30dc0df0615186614683448be30a1c2ad45ed831a06122cec1510921045614385f1022915ce03c8010822b0a1c2be40d181a204522b0c18d09b51576015809a824f04d406b406182460184093453b85c6133e115855c871f11640e543818356081c11b8381056e0af41c744038a1a17b219fc48501c611aa11ac223046a090211fc1eb047d087e1128618819714ec1a240538c4e186c076848701d211b407780d9043e17cc26d84010996133c2b984d505aa0f3c1b58335068e032c21a80b902ce066c0b085a5067e014c2dc40cb806a134420184b502ea158409081590b3a032c0514561821a1582312c0bb0c0115ce2f984db0c3603a423680ef01b2087c31284010996133c05f82d507860f3c2a2836b066a0c6c0cd862d086a00d405f819b029212d40ba8121020a15ca316c0bf042e026c02b85b8814705d404680a2843f087c30dc1690a6a0f1430d4343817607ca10fc5f309b6133431280e901c2189c10f83430be6136c20084cf05b20f0c2a2837d017612d416784d3035609a4315c1070c530d440f9421f8be6136c31482d9043e0f12314c5f309b60d0e10684d3059e12d210fc4010996133c29a834301de03840b381610b4a0c2419f832300a702ec02980b1016a087c052462789b20b3425a4581857e03a42c082d48c4b0afc2f983d909b5188e07786148c430afc0b3461f82ca0afc12d461d81c20c2a30dc5f305aa136a172c2a305610a16172828505dd16b60ab828b0b59186617382f08c2f03141c2458b8172162c0b446158b4a059a309c3e302c9)) (q (ReplayFast.packedGroup 6 0x88c11482fb070e09fc1724145858e051402e81ed80fa12720e9c3fd096e12ec264831f039701ec227414580ba11ac02e807b098e0ff425b84bb089e04ce1af845680df0a9403740d381a60f4a053c0a70266003a06ec2890c4e037207cc0f9028903ee07d83ee8383017426041ad80b60d220adc15b097d05b614c824882b713142c784b880b301640f6405d80fa0172093c1b706420f2a037c54507c2099c15b85be80bb0b24166805d0a42049c29182e300de0b3c29881a5010e1472037c06f02ea0b5c1e28547068a056c0d282870a39056e28f84f3017a0b3c289412780ba147c29084ab02b60b3c29881a50a3a0b541e28569024d056e28f852100de05d416b83c50ad20b3c28980bd09e6069428e8127860e189c26a8511092502f625281ab05ae0f0c05e808305fa06b205ec3c30a8a140202ec05d017a0b3429782e30a560b3c28c823700f60c3a05ec05d00de0b3c03d80bd0412056a05ec0bd046e05b416b83c3071a0f3c19a8127010607fc1608166824f05d4039812682db113417b84b2824f008c1b68010817b146c1d9845a810f0a1c29f405d859a01bc0ba82cf010e017421284b10a5614642c784f9006a02f4045808d02da0a941f780f303a6126205ec17500e613ea02ec07b059e01bc05e8209046e04ac1e183cd071a0f841cc819f097a049c2838461017e0914033837d00ba04642fd82a30bb9049e11b820902560f0c1c684bd07c205d40e581d9046a0ae40ba807306da0eda05ec08700f60b3c03781750952145c22d80bf05aa0f3c1b584d30336052405e80350a7605b409080d9060e15f42ce827f049102f622d80bf05aa0f3c1b5819b079a0e641e28569066a0f0c1f08545049a138c0ba853103820bf4133810502de027c1268267020a052409080d90c3d021e16780870a56149c28c858f034a13e2043c07b059e01bc04381a5094d021e1678531010e08cc2544087859e024416b83cd0732049c20f85070a2e13dc2308237017a080c1a58086824f0b3c16b83c3071a067c1e6839902ea049c11b84bd0a1a11540e54127859e05d428a84f108b617ac2698149004614f4019853b011602340b683c1009a03dc093453d859e05d429d808b02da0f0407b81208a7705d41b6807307810ae604182b88a23064417c450f8aaa0b4a270c05308a1129e29285030836139c22f82350a2908ce11b84b1095e14c411944a585ae06ac0e583c286a70d4c13541cb871a15240e5406f859201ba09ec191090501be03e806f0a4212ac16a8479082e139427f83cf06d60cd40ac807b08b901be03e806f08fe108c275850b096201ec231831f0a5e04f40c3431f863e0f7c1afc36b066a056209ec4b1017e17fc1ba8535084613ac285832f006e02b424c403786be14d41b1814b01c6153c0f9815f006e04f2037c4a500de0b3423e44a580fa0b5403783cf06d60cd403d82cd083e13a428384af02b2118222bc3cf05a90e3e0c4849a84b706440c240db8b02096a037c0db09aa036c290847900de01f4255406f882e139427f809105aa0f3c1b5833506b6056422e84e100de18c42494159865e048a0a9c16102cd048e1a1838f0335046603385330709036e06d818701b601f403d82cf08a2134c104846d0232127a06dc07d00f601cc06d850b09d6108c23f81530961036e03d807d02b20b3c0ad820901b6048a0adc53d02b5056603e807300f60b3c22b815908e611bc1f8850e82b301f403d8073059e115c10482db079e0dac0ac80bf023210ec1e884a7090505660ac844c88af11dc254845b078202fc14e84a709210c3e1878462824712041f8846f08e6048a0adc51b063e116a06dc2d507860e340cf80db046e12f425282d5078a151c1e7833506d6056c23284570245129625984a50245143e11a84488a1b02fc2e482348a1306340b5415388c60fbc05f85090a5e0c7c1ef836b066a066c0b4816702a6173a284c4b1053a1264253c1910409123616a83c50a8e0c7a188c22b0c220f1416a430f863e0c441ea4235817e08dc104812b06fa0f0c1e683e10732091403385330469048e11b82090256164c1e183cf079a089c11083e106d60e6409182a7070a03140cd81ed80ba09120acc2d5079e0cd403d836b07860f84167816702d20aec0b080e30b8605640c881ed017e04640cd820902a6104c271830e83db01cc10283b682330b541e7833502d20f0c1f0854507120aec15f81610b86150c0a9811904d200840ce830e82b702fc0cd8153063e143c27684270c0d0566253844b07ea1234244820903d903ce079812102b2056c026450584ca0acc15b825103de07a40edc1db0b7d140617e85a302dd0af6184834f020d01be037841883970e342a281fd057a072c13444fd81d60c2a267c2e307030b5c1e1831187c216fa15cc60b03fd080e10184f708c202fc16b862d0799080e16b83c3079a0e341f08399033e070425e81ff04060ae40fa81d908aa0bfc05f82a706fa091403384fc838313c422d80bf017a070211ac05d0bf6152c1c241c180ce1724209845b0bf60c4411a82ff054e0702119c3f909421294251844d095206ac05f82d307020f0c1e682a7071a0e6411980bd099d13ee1b683ee89df054c1a44087810e07ca0cfc19d033e138c11b81fc89c3052c071843b023e134602a8348899f0c4403381c088ab11840d5845481b7) (q (ReplayFast.packedGroup 6 0x3bc0e34115813615c419982c1071a151408a81fc83df0bac0f985a50651071e1718287019e0d141ea83df07b60f8419a83a10b8606840e385b9058a107a0e3c15703de16420d4c0c90352071c28a4229846e006a0e3c4f50076083c01d802f083a140c273841b022e061c11480e7038e038c22f80b9013615c4091c3370b4a0ddc0914229805e1074281858b08be038c009849483cb01dc20c41e18b9a16cc25e41a98a82032606482e482fb052c1ab40c981920c5a071c63101bb01dc00840c98592032417b40d5819e08a2064c03b0592028c24e807f089d028e14380d5077d027e10a820f0a25019610e81f503f9013e0b485a5058500ee02780dd051e00ec04f847f034a149c03284c6813f06942bc403b81ba027c23f8445019213e402780d9098e0b3c086851901ae0a8c0d5803a813f037414784b1013e028c0f2804e8147061c05180dd0a5e0c0c2228043098e0b342958243093204c4064c07307dd028e0c380dd08fe14bc26380dd051e12c402780e3093213e4222850b084613ac03983ef0c620b34231852b054a0c8204fc04f01ba0a3c258852701da126404f81e1053606a204fc0dd051e013c29385790a5e033c04ec52b059a131a027c0dd098e0374222807302fa05d4027803507de019429382750481019606e8445006a0a3c258804300e60fbc086817500ca03cc24c863f0559019606480a2809f05f406e844500e613e41678519061e0b341f7852b021a03dc0d580d700770a9408680cd01ba11140ba811700861094285842309d60db40c3807b011a027c04e8131026a118c0908499009a0524032804f048e07cc191823106a20d74083826b00de0ea41b083e500760bfe2fd82fe861f05f406e8527088a0a3c2588073030e0b34295863f07de04c424c417d861e069414780dd096211fc22280430476142c21184eb02aa05f416683a50a4e14e4295430f81ba11fc0aa82cf059a146427c830f075a0ef41e783e7084613ac295863b03561412187c28f01ba11fc2588445008608ec285842309d60dac1af817d09de17fa17ec2cd019e14aa0d7c2a504c905f61b5835b06be09a40cd411585fa099206ec31f01ba04540be82c504e60b240218563034a131416484c905920b1c1528273097212fc0d5808f090a03fc12f827f068a156c1ea81490a8a168c3064115822a0b241584115851e0c7c06e81e90086045418082c908d60a940aa818702da0cfc17a827f055e180c1de411585ca0454164846a822b0a3c06e81e9059212ec152815503da023c25b84b5090a069425c8321035e113a06ec317022a0c7c02180dd02fa081c172c2c90991081e180820702510376147831f03d20454164846b0086061c25d84b707fa1324180827b05f2113c0c8835f090a0e941de82e501b9045618b830f058a045416484c4861f0c3c18bc2c909850c3e1478235061e0b1423e430f8a8207a6164849c83a7064421a415b832616f40ad830e81bb037418b815880270554171828d01c6176c0e9836503d2004a198c1a508710c860aa855b05020a2c1af83bd07be0acc10f81ef07090c7e1648432861f02a4007430580ee104217bc0cf05610b9614480e506ea0b862b4825c8573034c26442b1858a1312147c07d051e10ca151c2c905590a3e03e82c9088909a611f811e8113008400f826880d301a404441d781720efc2eb819a837b0f3c05c83aa80a3061c02885ec81a712d42f6818d0a12060c03580d28283177c1e7412f8152056c2de84da807706f4147803b025e050200dc2150bf9004e00d80128233172408c41af831e0a8a0d6c1d7035901460c681ae8027014400940f3801a03ca07cc18901f1029e0c780a6827b063409e42ad859a14aa151c2ab053f08141e942778036007c1f881550239092e05d819a84930cd41a3816902ce02c400b85a4848b09bc12f4243854a0b8c0a88619051a0f541ef83dd07c20dac19285bf03360ac411880b703ce092a11fc01b09a108d615285f102aa033a119c08f090908a616284f6844718fc2888484840f09dc2b14115822e033e152828705c60d1408a8635055a0f540ab81d70a8a15ec00f80cf0c55080e1a8810683ff14b416684c882370b3421940dd8296038c08d801f0b96048c1a880dc8343068412b41f18b8615642e541ed8042006c00f83530239074e0aa861901c60cc41ef41cb82a217d20e1c19d034209920e0c46d031611220ddc1bb09ba065424341bb831a0e3a0b5c4c902e2120203ac49900ea118a081c189020605aa044c01d011101d63188074807b0b242604013802600f20d7c17100d609c20bcc17106d1056e14b82fa82870a1414f401580ae00542dc405d838605a2021c1c1006e010c0ad82c700ba06bc0a18178835f010c1824179897e08dc26482e30972081c22c81ca82b7017402184c9098e01ec246844e808700dc02e8179058a06bc163815b02fa00d413b81bb0346010a0bcc05d098e0b8403d844f017e12d40c884850227115c1b5839481a3066c0ab806383e6188c0b440438226010c03280d100c501c624e84b502f206342b3807107a500de02e80370981051611b8207047d00de02e846b00ba07b401b805d03a500de02e846b00ba07b40a2805d097e08dc03d844f017e17fc1ba837906f60c941cc81550a6a02fc25a84bb096e0ff419781f3006e07c424282430322) (ReplayFast.packedGroup 6 0xeec25b83fd09760ffc0618001096a081401e80dd089d00f611b806306ce0dbc1f083990bba0ba408c4039800200e42f7803c80370b2400d4083834a11ea00dc0830002006a027c4850c62029c1e9403f854e046201cc005059206940274001858e020c01f8005036200ec04c81170592023c24e81a50982030c25f820b046e061c0f084c3097606440c98485089e03b42c5831302d2015c1b7803106460c641cc800100720cf429980a50161026600281a501060b24047849d013211ac01d81870186064414e84848133020c01f803b08f2147425580e90c660c4c0c3819308b9023e0478083800a069416282c9009f130c2648235098900fe00281a501060b1402782c9030e0c0401f4083800a069417282c90076013c0c384c309760ff425b805f03da113c0c7848480bf0b8c19d83df066a0dac05c80d0809f07a4047804f03d101760d28004809f00140d281870316013c164844e809f062401d80b9009e0b24242404f82a2066c1ba8547009e05ec16482b90ade130a027c15103360dd42a385690c3214a4240802d8512039412e40138316062422540058026001416784c6800b061c0098005009e017c196849900ba12c428c84f90a16108c275803b025e00b4231405f80260174258803b000a064c23181910932146427c850b084613ac016c0b9041e0544189819b0bca037c1bd81ef005a017a02ec013000a013c27c803b0a32083c0c6832d05f612642018151015603ec284807f08c602e40cd808306ee178c23f404f830e004c263801309f2149c002851900ba12c404c82fb04fe142c21184eb059a14ac2c4804f075a055c19a80628133001401d80130322064c24c802b08c5023e0c6818680bb01740c3406182e207f202ec00500ba004c0c6806103f9020e009806182e2131a02ec187000a004c29384f908fe00ec0178519041e017425885790b16118c0c982fb04fe16c4170835480bb0014009852709f211fc28c818d05f609fc0aa809d009f162415283a6807f130c11184c48027001401d818700260b1c164814d060209ec17a82c502da113c13f84c5090a02e415281510bd20aba009c2c7002500ae0a880ed0625004e027801305da00ac0c982ab059201841e9402b802600ac0f48083007e081c17c8177032212fc2278485041e02e402e4083802600ac0f48301007f16d404f82c9098612ec25b83fd097e130411b803e80bb05440cd85e506ee0cdc189809b012a03b406f802d09ce140c175851480570bb40bd82c90571004e163801280370be416f80d28027004c015801b009f0b2425c401b83d2006c0c985ef059213042358229097d006e02782150186017411b81e1003611ec239846f007f00fc1ce836b066a0714031405d88ee020c22d404f80ba083c0278083011d013e23c804f08cd020e0178082811f117418081288107162c074841b09ce140c091405d8922144c027c1910bdd00ae00982c9098611ac25c84bf093a03b4017820f02fa162c061844f0982064c2f740138592063423584b9097e0be41078301007a030c11b815505e216da002c08f098e0b3c04782cd0a5613e401d8519030e14bc285842309d6004c258858f000a126411981ab041e02e40158571057e0452015c0b9035600ac01681ef02be094c0b383670a8a06ba002c1ab041e00140418099066a013c060805c809f0c6c002820f0aba013a04cc39307be0ebc0328124809f0dac18d819b0132053c0f9804f05d5020e00281ab041e00ac01681f3009e0bac2dc830b06ce07dc2e9404f8b4a0b8c06f825302ca013c18a81f507b60492002c20f0172001404d85710b160cdc0af80eb06ee11d40f7400581720b8c015802d03e60c9c0f781c70682001406f8253014a07d40274013811e004c166852b09f200ec28c820f02e201fc231807901720fbc1b68083012a0ccc15282008027004c0c34125868a0ebc14281d1045d004e167808f08fe0494258803b0846142c27584f9005e1464107812308c608c401d808f0a5e12c427c847f005e108c28584eb0a32083c0918012824b023c11c849900fe118c16781248473062403c820507dd04960a5808f09f200ec28c820f005e02e4092819a8467077c23142318932077e31881de83fb01e413841ed8ade03b4302417d81ca05f20d4c07f08c5023e04782e4829b130425c84bf0b1e0ac204fc09f09e6027c10584f081930944132408f858a03240a68273059206a4163808e838f07cc12483df068a0a1410f82930709023e01d84b9097612dc1fe83ff098a12fc152808f090a03fc06a844f054a071c2ad827f04bd071e0ab81f306460cf40f6414d807606a416482c508d60ffc262814d038e035424241c785c60a940e3837306ea15141f085350a8e070c2e185bf068a0ebc307828b043a0e1c1a88167057e057c1338089065e041a0e3c1c708e60fc42378471089202e40cd815703e60c8c19e81ed058e11da0f8c21f045a0c320f6c0b9054a083c11c85ad068a0f541ef82010492021405241c7854a0b8c0aa83bf049e07b40f8855b08a60a2c1408609070a0f7c1f383af043a16fa0d4c1a9030e07a416485e7058a131415282328353061c164849d058a11ac0a68485031201e414f414d829a1312091c0b90b1615c404d80e70245032606482e481c704142bd40d581c6061a064c2c7062e06a406480d50746)))) (q (q (ReplayFast.packedGroup 6 0xdac02f4135849a0a2407483c4805b0b541e28569005904ce1e783c506d6151c06a409f8172075202fc19b078a151c06a809e802b017c00a40fb80be03ea063c05f018d027e02f809e825f017c17f40d580be0352034c05f00d104b602f85d080c7017c031412980be050a092c05f0bf5048e02f81588233017c1af411580be0d0a088c05f0b71043e02f82ea8217017c1c240ff80be08ba07ec05f064503d602f81f28063017c018401f803e0af201bc247006d017e02f80230975037607f803880bf001406e82b700be0b5206ec0dd0a8a0f0c16a40dd83b2077413240af89ba010e24d800b8c62002a01bc4d5000214842b2804308f200dc21f83bf01ba1172021c0af0085037607a80dc815f02bc06e84d501eb18c40f240af8002148416a80af0b6a117407a84ab082e139427f83cf078a0dac2a3861103e2066a07ac4c101ba05c42f084d481d315a412b40e585aa05440de40dd892602bc000852101a70a3406540c983260bea057c0010a4602bc22e848f09a902be26a8521060e02ba053c0a705a902be05785110926054416a83cf06d60322021c043087d03260cd80430b6a10fa056c545054a06ac2d1806480eb0e342a285d880d704d403a400b80160372026c00b0ae50076005804c8033011400c4009803a0022032c2a502220802008c00b002100e6122803880c30f1c01c40478afe00e2022c10f007101061658038807709bc01c4023859a00e200cc26d00710036130827880170ffc0228041008e0f2401d82cf082a0b2421280610422008c1668039003205c41f9807f05b60f3c1b5800d00160efc1db4019801a002c2128211080e103c00c83fb00ca00541db406584220fec16b83c50a8e0f3c1e1823b080e103c00c80af00d610a41a2859303a2019420581a501ca1072032c545071a101c20781ab00ca0324117406b808e00340c982fb030602a413e813906fd018601182c9084a101c2078019001a002c1f5817302ea0fec1f982d5079e0d7c03d83b6807700ec02183ea80770ffc167841505921094006800b083208240228041008e0f241668039018600ec056858d07ed00ee11b8209099e10a201cc4d900d6125c01c80f5095e141c274841f00e60184230803b098a11f409883b880d703d4257800505a201ac2928639014f0f3c1e283350ad2029a035c1a500d600e403983b9019a001408c851702a203d425782d10122141c274841f09ee083431c837d079e0f3419a832b018e06b411f81b8818f0d2c1a184fd02d100e626c80c700721184074815b0a59031e07a85250072118406983c50ad20f3c19a84af014e125c03084d8807303d4000852b088612bc28384e9083e031c01c852481d303d406983c50a8e12bc1e7833502ce0aec19d852505da0004295806b0a3e14b4074844281a7000431c40a78a9a03b414483e280d71364040844300d6125c000852b042e030c2c640818476010a035c06b01ea01840408461095e029c29580fd0a5a064406940fd81ea0c4425740a780c2118407a84af00d60204053852d04560ee4308839701fa14940d284f7028a161207ec0f5095e095414382f307be0cd40b486370215029e0c880fd05f101ae030846100e6110c035852d014e0012035c06b04b5018603b806081eb131403c80010a5601fc03e83b908c2110c05c812302e203d40868125034a149416a84d90a1204542964125888613dc10c81110671048e000852b00fa110c03f8461077211f42b280b90876136424b81890409046e2b2843a82330b3c2624115878a151c2b784c505ba125a069c2fb01a613dc13f82d5079e0f1419a8569034a14943108256821711f409884c481a709fc0f5821301a6125c03983b9040a136207ec3010085027e16a83cb064a0f142a3828d0c1e14fc17982b505ce08f404f40fb86b609a2063c0c70a0e13a420f801581720b5c1be83cf066a0c6c0b48015013503a628384e9083e03a423080b9018e0b5c2c9837d078a08b41128547061903a607480c78432031a074c4d9015e08ec28384e905ae164c1e28547068a074430c860f092e08bc2cd821b034d039619a808f00c5036e16a800481af046c22140d58c1e087c0248385061a092a069c15105b60e2c15a40d1879e0f1419a862e816302c4217400185a20002064c2a10191030605f819a816318c418240ab821a03ca053c21707650296106850f02b9028e02e8614813f0734117409d81de187204cc0fd026d023e060815706f901d608580d680c318c41dc405f87860f842e1405d81d605a2028c20d05a500ee09980048073001416a83cf06d60cd43128062805703a406d401b8bee0f0a002c001098e00140d280010036118c212802b01aa1262015c0010a4e00ac258863f054500ae00081a90037000400d803b015e149c0488039096200ac24c81870322020403581848073000401c8526807b063417d40398036000401d80390ac201440c3849908fe054414480e5077e060c1ba812d06c604fa00dc05d0002149c297801b096207b424c818703be000401d84eb0846142c02f84628037000426380010a4e061c000801b093214bc01d818900ea0184051847e8073000411c81868037000426380010a5e15bc1ef836b00760bf40a5819b017206a2000c2c7058a00140d280390592130c164801b093a131431f8485054a00ec25f820b046e) (q (ReplayFast.packedGroup 6 0xbba071c46d031a120404f81c101c601f421640e388e20fc423782190172164c16b837d044a08b41e2854702510256000847e80f701ec02b407982fe038c0264057812a117c03c80e9026a015a074c00105aa118a03cc07908ca025422f82870002118c04a845f00ae0b541e2824d01d101e6000846300f20b52079c0c5009901e622880a5078a15a404a845f00ae093403c409588a2000423182d5078a151c1e7836b01e6015c22983ed01be1194307834505c60ebc14580950442071408540f5861603d202fc15100bd028e05180f481e70004231805708a60fb40a2844f059e116a030c0610099015e011844e8013015c00440e78332002206ec0dd0011038e2d7800880c30184004409981320022070c13b03ad037e196800881af078c00440cf82060022064c1790011031e0798008818b081400440b18bc20022055c131001102a614c8008814b0644004409f8312002203ac0f90011013e10984b900ea13240d284c303da0024188844f034612d4054804e80eb01d410984b9034a130c12682d50ada0f1407685690012095c13f81e30969026e16a808b82320f3a03ac209008212fa005c00b001101c602a843080df01ec22f406b832a002201ec06b016200f4223800500de0b5c1e28547079e0dac1f4843701a900f60388441007a10c403a808b00120cb421a408b800a01bc16b83cf066a0fa421b858d086a032421580c701be05a201ec075007a10d203ac071088201bc002827f053200240a882d307960c9415782a501ad01c606b800500de093416983c50ad210d404d807880df035c045844700de0fa421b807100ea0252038c08b00de035c22383e9086e01c404ac00501960b54145828107860f3c1e283e106d6151c06a85bf075e087407f408b886a035c0458441012a026e0c68191086218fc004409581ae00140458441049a0e7c03c408b800a10cc0d28085859e0dc2037c00501ae0a941718447086a0b541e58325010a1104196800902a20abc13f806f05f5021600280d705aa0f2c19283c50ad20b8c2238435056e0a940e58009032201e617d827f04ad01c608b844700e2110406780d680e3111c03883e9086e001417182d706b2004c1e783c5044e0dac2a381c50c1e042a03ac42d02aa00141f48437088e0b54065856b078a0a2c14080c50a8e04dc1d74071800a084c198406f80d6074c004406b800a035c1f48437028a10f4167843280cb000416b84b080b700a424e40578c6201dc1cd4055800212c410884a9059e1272019c46b00e210ca009c2e704420d62004c4850066125400481a5091500260098009000a0b541e7835b02aa015408f80e706d6047412c85ff07960c941e6832b09120fd402b8309069e03f4084805b0566098c0da40578026001416a83cf066a054a02ac013000a002416a83cf06d617fc19a848907ea015419780f480670024002801300570b541e28569005500be15b8256803b14dc01140098026019424d801d090e10bc01784950066001400480c907ea122413f82d7078a15a41e7833502a602743094009800a0b5c1e7831b066a122422580b906960e240b4809501360df40af80ef0012015c0874065805e049a028c025000900ce00e814f085d00be002801d085e12241fa802305aa0a941e183cf0a8a0c6c0d2848b059e08642488201003606ac042825304d6041c00f8351025a157200ec01d020a119c09f802f092a008c00282d507861514152806f04d607ec0d28050803b119c0178495004604fc0ba8005003a09d416a848b07860834032401d805e12542338175090e00cc0b7808d011600741c880f700d500ce2338175005e1254019824100e60e42017c02308ce00bc245803502ea001400983f505aa0f0c1e783c50796151419a8569064a038c2bd82a50c3e03640708121029215ac159805b040603d2017c013000a119c09f820d05b20f142b48489005e0afc0af81610bf2008c00f80a4805f004c0028467027e08341c44013890601e4245802f093602ac217809f090e001410c846700ea0b5c1e28547079e0dac24483f501aa004a04fc079091602ac217813d000a086404f413d82b2120a017c48300f2122c0028023059e124410681ab00fa10bc2c183cd0656121c09e807508ce00bc0db4079890602ac03c814c82b301fc225414f829e001203cc42f000a01e40a7c211059e124203cc42f00f2119c03f844b01720754002407980f201d60b8856700e9053624d81a5024f00140128494815701f42414079831a121a03ac0790721014609f8075029500a60a7817500e60f44014814d011a02ac01184ad049a120c14483b504ad00a609f8029006a128c01181ab000a08340938050829f001409f8175034a128c011820d017905360ba836d00e60f4209fc2cf027e01ec22d413f827e01f4254413f800a01cc1e082d509a60f3c19a84e3082604c4248813f0b3a15aa09fc0cd02ce05a40b080eb027d052e039814b0705051616a83cb064a0f0c1f082a50289052e16784f1054a137c20482d507860f2c1f08325099a04c4245814582a20acc2b582af039e016c141812503b501d610681ab00ea1032054c18f0151050e0a780f4827f0c2c08a40b1886a02c421540198076006400841398b8a0be202cc23700b104de110810a813b027409680f502ae15aa00dc0510356006a02fc2d5079e) (ReplayFast.packedGroup 6 0x6601c80070392004400c804500620aa40a380a0802b008c25b8014801f00bc0074007804600140238029007a00840428043000d003e019800e809f000c2514007800e035c25a403f800e01ac17d40158992011c00a803f07fa017c002403f87fa001403d80cb002609fc01f846a808f0054001803c802b000400a40438baa01fa003c0a9000d00fe06e80068077037c00340198032001a01cc03b000d00d6023800680670a54003403181ee001a017c297000d00b612f80068043069400340158046127400a807d007900562648005093a005401683cf06d600842a8807e805b001c01882d68043001c17183c50a8e11ac080831d007100560038091002a045c0bf80cf0969005604884b500c211a400a846c800f00840288006805705c405840298866000c24e4017802e004200ac09f002900962658401021500860108005004a034c2944021805a130c0148021095a000c2208175005500b62618021095a001427a80290006110409f820d02ea02f401140298052008425684e70836004c23d402b80e600d41cd4029804212b4001807b0881009617680068043008403e844080430084003807f0172024a010c4d70042027c04c84c2804301fc03e84410002149c23d814105a9007600184a88013000c2594007800a007400385290966000c22384dd05aa1324004848101a203b403980ab084100260158004800f001400e800700120084001803d00e600440128151014e106c27382d50ad60f3c261802908f6165408c80fa8053000c01e8005027e05140114025814a0312010c009000a12b416a83c50ad2008406b827f04ae093402a4021800a0b541e583250aa60152004c009093e001405384d68013135c24f80250041001e00e8007007a000c24f80c3000a0b4401981130009001e002801d05a200b401f80bf005e001c00484a9025612741e7802906d611a421d8033814a04e2004c2cf093a001e0038033059e0ff40044033859e12da004c00505a200fc05f804f05ae00241e7833502ae018a003c00505a200fc00384bf000e138c2098005027e0b540458476800f02fc00281f9041208dc095800907860f3c1e6838d066a0e640cf84bd000e018a017c00505a200b401f802f0066145201fc043027100ce002812b079e0dac1e6839907860f8426182370412139c20d80bf0182019c003812f007e008a017c01d095a07e403784e70836004c23d813f098500b600e84d7000a00b424f802b08d900b625a8029004b014c03d401d805a0074012802f031a135a017c025009a159c0b884c2804b01fc00282d507960c9408b8163004a154c0898023017200ca012c00505aa0f142b480c900d60bec13f8257049a018425a401d805a001416a802505f609fc017807d007a0f3c1e2836b0ad201fc070801d002900be06d83cb064a11ec01282fb04fe055415782a50046130a012c07d007a00140358025005e02e408d402d80ae12042948005005a017626e809f01e5016626481bb0131015e294800505aa0f2c192811703fe05ac26e855301610156011849c8097015425083f900be05442ea84b3055e010c1eb4035821a00d4063808d02dd010e0c98056804b065c02b401780ee015a00ac00100f1004e04d800480170834056400986fa0012003c20900b1000e002800700160b5c1e780090172000c00a83350026017418d808f012e132c088401582b6015a001c00b05ae0f3c19a801300ba002405c80570006005c066800309da109c00582d7079e0cd40a9808f01e9004e00480b900ae000c03640098006002c2c6808709da0b5c1e7831b0b9a137400a804300ad000e005800305ae0f3c1e2831b0a8e002406180130b9a023c307804b02150026012800b05ae0f142a3800300120e2430782bb07620bbc14580fe804b002c16b83cf0636000c04b8014801700c4003c007014e139c20d800700d2084416a808f01460f3a003c00700ae002c012806d810e02ba005c0070016015a003c0830836139c00380150422021c03640078106139c20d80b908ae0dac19a819b02d2054c0758006812718640a8855e810702e42b581510172020c043c091004101b605c808300d3145416784c28043001401e806904fe01b416a83c3079e0f142a28335063615a430981a1010e00842c3809704220104209408785aa0f3c19a8153013901b6002803d00d202a4036800b8016135a036c0a90836139c02b80150422130c167806c80d3039c06b805709c2132c20080950029005e03b8420800f186c0a14003804a139c01880070006101401282d7011e0f3c1b58335002e015c05c83bf0b1a05a4078834d01f9005e16b83c50a8e186400584ca8013005c1738087001200c416b83c50a8e0bbc1468359043a09fc1c080dc802f06fc1738087001200c4034801700ae0b5c1e2854705de0a34005846c80d30b5c1e7835b066a045c0ea8277065e04b2018c1a50109005e1738225043e02e41ac83df043208441b5833506360d1c2ff862502d202cc05a8069002e00c404940098012135a009c2170025002617382d50a7e0f141468547043e002402b40a3866a028a042c0910b4e024404240958432135c0d284cc81070b542b583cf078a0f640ab83350a8e0aec0b4833b01de109c276811080ff01fc02b402f812a038c236818d0902027c16a83c50106151c2b48291005e))) (q (ReplayFast.packedGroup 4 0xf3c19a816900f60f6415f83c30a8a0224006815101d615ac08a85a5033a06ba006c003000e00840008009001e0f6415f803b096a0a9400d813e801700ec24f40018006001c16a83c30002120426480210016003a000c003000e0b541e78335001205a406c83d9057e0aec1e6832b000214fc13f8021005a00340078017027e08340d581b30035005e001800705aa0f1403d83cf06d6151c00483d9043e012430783c30a8a0afc0448625096e042a005c13f02ea002a00ac0810005003e0018007029612e2004c00300b611a2001c005007a003c0728003007e0174002800f007a02e4001800905c615ac29f814902aa11b413f807500990026007803d0172000c004803f00b100260038005054a0b8c16a856b07860f3c1e2853f02ae15141b5854705020a2c0e180d5043e009401583fc8007003c01e800309420fe40388065079e0f141b58547093e00ec06a8008801f01fc0038005054a003c01e800300e20b6c1e583250096127a008c007000a0b541e18545054a0afc0af801f04cd003e03f8007000a0b4401e800f03020b541e18021009e000c24e82cf00160072007c03d0006127c24e80ab002d001e0028023000e01f400a80210082009c0078007093a0b541e7836b066a0ff425b846b024601ea007c00700e6006400780350021) (q (ReplayFast.packedGroup 2 0xf6416a82bf0786151404482a50386004a004c00300120fe4250800100f60b5400583c30796046c1f08325016e02ec0038155002a0a9415982af03ce073c01b81250b81002600183f9094201ec259813305a90006000800907b20b540b083cf066a05a4006846f08da00ec0758010801b000c003800905aa) (ReplayFast.packedGroup 0 0x14001807d0006001c03d80010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472505 : (runProg 5 (evenMask 217) (s2472505,get4 s2472505 0) p2472505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h52 h56 h58 h63 h89 h106 h108 h110 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u98 := (R (R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s2472505 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2194 u59 59),(R Z3907 u29 29),(R u1 Z5 1)⟩,⟨(R u74 (R Z487 u66 66) 74),(R u56 Z2755 56),Z3997,(R u74 (R Z487 u66 66) 74)⟩,⟨Z905,Z3302,Z4119,Z905⟩,⟨(R Z1446 u96 96),Z3656,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2332,Z3930,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u74 Z586 74),(R u56 Z2807 56),Z4020,(R u74 Z586 74)⟩,⟨Z1017,Z3382,Z4150,Z1017⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3778,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u71 Z319 71),(R Z2458 u64 64),Z3954,(R u71 Z319 71)⟩,⟨(R u32 Z775 32),(R u57 Z2928 57),(R Z4043 u27 27),(R u32 Z775 32)⟩,⟨(R Z1100 u30 30),Z3446,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3854,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u71 Z366 71),Z2594,Z3975,(R u71 Z366 71)⟩,⟨Z873,(R (R Z3104 u108 108) u122 122),Z4082,Z873⟩,⟨(R u57 Z1245 57),Z3527,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3880,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2229,Z3915,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z519 u15 15) u27 27),(R u56 Z2766 56),Z4003,(R (R Z519 u15 15) u27 27)⟩,⟨(R (R Z943 u23 23) u27 27),Z3319,Z4123,(R (R Z943 u23 23) u27 27)⟩,⟨Z1531,Z3666,Z1531,Z1531⟩⟩,⟨⟨Z141,Z2344,Z3936,Z141⟩,⟨Z635,(R (R Z2856 u120 120) u127 127),Z4026,Z635⟩,⟨Z1021,Z3390,Z4156,Z1021⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z3787,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u71 Z331 71),(R Z2485 u110 110),Z3960,(R u71 Z331 71)⟩,⟨Z791,(R u123 (R u121 Z3029 121) 123),(R Z4048 u27 27),Z791⟩,⟨Z1182,Z3469,Z1182,Z1182⟩,⟨(R u101 Z1901 101),Z3861,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z2618 u52 52) u59 59),Z3981,(R u1 Z398 1)⟩,⟨Z879,(R u63 (R u57 Z3116 57) 63),Z4093,Z879⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z3564,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2023 56),Z3895,(R u56 Z2023 56),(R u56 Z2023 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z2233,Z3920,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z546,Z2771,Z4009,Z546⟩,⟨Z952,Z3328,Z4129,Z952⟩,⟨Z1535,Z3722,Z1535,Z1535⟩⟩,⟨⟨Z164,Z2382,Z3942,Z164⟩,⟨(R (R Z673 u10 10) u30 30),(R (R u56 Z2883 56) u64 64),Z4031,(R (R Z673 u10 10) u30 30)⟩,⟨Z1054,Z3427,Z1054,Z1054⟩,⟨Z1818,Z3826,Z1818,Z1818⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z2499 57),(R Z3964 u29 29),(R u7 Z335 7)⟩,⟨(R u65 Z840 65),Z3052,(R Z4055 u29 29),(R u65 Z840 65)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z3501,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u37 Z1913 37),Z3866,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u74 Z469 74),Z2683,Z3987,(R u74 Z469 74)⟩,⟨Z887,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4106,Z887⟩,⟨Z1422,Z3570,Z1422,Z1422⟩,⟨(R u56 Z2031 56),Z3899,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩⟩,⟨⟨⟨Z88,Z2243,Z3926,Z88⟩,⟨(R Z571 u28 28),Z2797,Z4014,(R Z571 u28 28)⟩,⟨Z971,Z3337,Z4144,Z971⟩,⟨Z1546,Z3762,Z1546,Z1546⟩⟩,⟨⟨Z264,(R u63 Z2394 63),Z3948,Z264⟩,⟨(R u32 Z770 32),(R u57 Z2924 57),(R Z4038 u27 27),(R u32 Z770 32)⟩,⟨(R Z1072 u69 69),Z3437,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1844 u34 34) u52 52),Z3830,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2563 u52 52) u58 58),Z3970,(R u7 Z342 7)⟩,⟨Z864,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R Z4060 u29 29),Z864⟩,⟨Z1209,Z3512,Z1209,Z1209⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3875,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z2698 u120 120),Z3992,(R u106 (R u74 Z476 74) 106)⟩,⟨Z895,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4111,Z895⟩,⟨Z1434,Z3617,Z1434,Z1434⟩,⟨Z2170,Z3903,Z2170,Z2170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z2195 u59 59),(R Z3908 u29 29),(R u1 Z7 1)⟩,⟨Z493,(R u56 Z2757 56),Z3999,Z493⟩,⟨Z908,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4120,Z908⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z3658,(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2333,Z3933,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z597 u108 108),(R u63 (R u56 Z2808 56) 63),Z4022,(R Z597 u108 108)⟩,⟨Z1018,Z3384,Z4151,Z1018⟩,⟨(R u106 (R u98 Z1749 98) 106),Z3780,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2459 u64 64),Z3955,(R u71 Z321 71)⟩,⟨(R u32 Z777 32),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4044 u27 27),(R u32 Z777 32)⟩,⟨(R Z1102 u30 30),Z3452,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u101 Z1889 101),Z3858,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u71 Z367 71),Z2613,Z3977,(R u71 Z367 71)⟩,⟨Z875,(R u63 (R u57 Z3106 57) 63),Z4087,Z875⟩,⟨Z1288,Z3528,Z1288,Z1288⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3881,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2230,Z3916,(R u65 Z25 65)⟩,⟨Z522,(R u56 Z2767 56),Z4005,Z522⟩,⟨Z944,Z3321,Z4126,Z944⟩,⟨Z1532,Z3670,Z1532,Z1532⟩⟩,⟨⟨Z156,Z2345,Z3939,Z156⟩,⟨Z644,(R u56 Z2862 56),Z4027,Z644⟩,⟨Z1022,Z3397,Z4159,Z1022⟩,⟨Z1773,Z3791,Z1773,Z1773⟩⟩,⟨⟨(R u71 Z332 71),(R Z2486 u108 108),Z3961,(R u71 Z332 71)⟩,⟨Z802,(R u123 (R u121 Z3039 121) 123),(R Z4051 u29 29),Z802⟩,⟨(R u32 Z1193 32),Z3472,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3862,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z2619 u52 52) u59 59),(R Z3982 u27 27),(R u74 (R u65 Z418 65) 74)⟩,⟨Z881,(R u63 (R u57 Z3117 57) 63),Z4097,Z881⟩,⟨(R (R Z1336 u89 89) u122 122),Z3566,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u56 Z2028 56),Z3896,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2240,Z3923,(R u1 Z36 1)⟩,⟨(R (R Z567 u10 10) u28 28),Z2773,Z4010,(R (R Z567 u10 10) u28 28)⟩,⟨Z966,Z3331,Z4140,Z966⟩,⟨Z1536,Z3724,Z1536,Z1536⟩⟩,⟨⟨Z184,Z2383,(R Z3943 u27 27),Z184⟩,⟨(R (R Z675 u10 10) u30 30),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4032,(R (R Z675 u10 10) u30 30)⟩,⟨Z1058,Z3432,Z1058,Z1058⟩,⟨(R (R Z1839 u34 34) u52 52),Z3827,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z2503 57),Z3966,(R u7 Z337 7)⟩,⟨(R u65 Z843 65),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R Z4057 u29 29),(R u65 Z843 65)⟩,⟨(R u32 Z1199 32),Z3508,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z3868,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z2688,Z3988,(R u106 (R u74 Z470 74) 106)⟩,⟨Z891,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4107,Z891⟩,⟨Z1423,Z3614,Z1423,Z1423⟩,⟨(R Z2061 u120 120),Z3900,(R Z2061 u120 120),(R Z2061 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2276,Z3927,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z572 u10 10) u28 28),Z2799,Z4015,(R (R Z572 u10 10) u28 28)⟩,⟨(R (R Z992 u28 28) u52 52),Z3339,Z4145,(R (R Z992 u28 28) u52 52)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z3763,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z267,Z2435,Z3950,Z267⟩,⟨(R u32 Z772 32),(R u57 Z2925 57),(R Z4039 u27 27),(R u32 Z772 32)⟩,⟨Z1076,Z3439,Z1076,Z1076⟩,⟨(R Z1869 u108 108),Z3831,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z2565 u34 34) u52 52) u58 58),Z3972,(R u7 Z343 7)⟩,⟨Z866,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R Z4062 u29 29),Z866⟩,⟨Z1220,Z3515,Z1220,Z1220⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3876,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R u37 Z2710 37),Z3993,(R u106 (R u74 Z479 74) 106)⟩,⟨Z899,(R (R (R Z3209 u110 110) u122 122) u125 125),Z4116,Z899⟩,⟨Z1435,Z3618,Z1435,Z1435⟩,⟨Z2188,Z3904,Z2188,Z2188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2218 u105 105) u108 108),Z3911,(R u1 Z15 1)⟩,⟨Z497,Z2762,(R Z4000 u27 27),Z497⟩,⟨Z917,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4121,Z917⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z3663,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2339,Z3934,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u63 (R u56 Z2811 56) 63),Z4023,(R (R (R Z625 u5 5) u15 15) u29 29)⟩,⟨Z1019,Z3385,Z4153,Z1019⟩,⟨(R u106 (R u98 Z1752 98) 106),Z3783,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩⟩,⟨⟨(R u71 Z327 71),(R Z2460 u64 64),Z3957,(R u71 Z327 71)⟩,⟨(R u32 Z778 32),(R u123 (R u121 Z3027 121) 123),(R Z4045 u27 27),(R u32 Z778 32)⟩,⟨Z1124,Z3456,Z1124,Z1124⟩,⟨(R u101 Z1895 101),Z3859,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2615 u52 52) u59 59),Z3978,(R u71 Z370 71)⟩,⟨Z877,(R u57 Z3110 57),Z4089,Z877⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3531,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3883,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2231,Z3918,(R u65 Z26 65)⟩,⟨Z525,(R u56 Z2768 56),Z4006,Z525⟩,⟨Z945,Z3322,Z4127,Z945⟩,⟨Z1533,Z3716,Z1533,Z1533⟩⟩,⟨⟨Z159,Z2349,Z3940,Z159⟩,⟨(R Z647 u69 69),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4028,(R Z647 u69 69)⟩,⟨Z1023,Z3424,Z4160,Z1023⟩,⟨(R Z1813 u97 97),Z3792,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z2490 57),Z3962,(R u71 (R Z333 u69 69) 71)⟩,⟨Z811,(R u123 (R u121 Z3040 121) 123),(R Z4053 u29 29),Z811⟩,⟨(R u56 Z1195 56),Z3489,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u37 Z1907 37),Z3863,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2643 u113 113),(R Z3983 u29 29),(R u65 Z424 65)⟩,⟨Z882,Z3158,Z4099,Z882⟩,⟨(R u123 Z1387 123),Z3568,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2029,Z3897,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2241,Z3924,(R u1 Z38 1)⟩,⟨(R (R Z569 u10 10) u28 28),Z2784,Z4011,(R (R Z569 u10 10) u28 28)⟩,⟨Z969,Z3333,Z4141,Z969⟩,⟨Z1544,Z3746,Z1544,Z1544⟩⟩,⟨⟨Z187,(R u63 Z2385 63),(R Z3944 u29 29),Z187⟩,⟨(R (R Z678 u10 10) u30 30),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4034 u27 27) u29 29),(R (R Z678 u10 10) u30 30)⟩,⟨Z1060,Z3433,Z1060,Z1060⟩,⟨(R (R Z1841 u34 34) u52 52),Z3828,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z2541,Z3968,(R u7 Z339 7)⟩,⟨(R u65 Z849 65),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4058 u29 29),(R u65 Z849 65)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3509,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z1958,Z3873,Z1958,Z1958⟩⟩,⟨⟨(R u74 Z472 74),Z2689,Z3989,(R u74 Z472 74)⟩,⟨Z892,(R (R (R Z3205 u110 110) u122 122) u125 125),Z4108,Z892⟩,⟨Z1428,Z3615,Z1428,Z1428⟩,⟨(R u57 Z2076 57),Z3901,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z2278 37),Z3928,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u74 Z573 74),(R Z2802 u120 120),(R Z4017 u27 27),(R u74 Z573 74)⟩,⟨(R (R Z995 u28 28) u52 52),Z3351,Z4147,(R (R Z995 u28 28) u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3764,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R Z269 u5 5),Z2450,Z3952,(R Z269 u5 5)⟩,⟨Z773,(R u57 Z2926 57),(R Z4040 u27 27),Z773⟩,⟨(R Z1097 u30 30),Z3443,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u37 Z1876 37),Z3832,(R u37 Z1876 37),(R u37 Z1876 37)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2567 u34 34) u52 52) u58 58),Z3973,(R u7 Z344 7)⟩,⟨Z868,(R u123 Z3083 123),(R Z4063 u29 29),Z868⟩,⟨(R (R Z1232 u96 96) u120 120),Z3519,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3877,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R u101 Z2736 101),Z3994,(R u106 (R u74 Z482 74) 106)⟩,⟨Z901,(R u63 (R u31 Z3231 31) 63),Z4117,Z901⟩,⟨Z1440,Z3619,Z1440,Z1440⟩,⟨(R Z2191 u59 59),(R Z3905 u27 27),(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2228,Z3913,(R u1 Z17 1)⟩,⟨(R (R Z514 u15 15) u27 27),(R u56 Z2764 56),(R Z4001 u29 29),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4122,(R (R Z938 u23 23) u27 27)⟩,⟨(R (R Z1498 u89 89) u125 125),Z3665,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2343,Z3935,(R u71 (R u65 Z127 65) 71)⟩,⟨Z631,(R u63 Z2817 63),Z4024,Z631⟩,⟨Z1020,Z3386,Z4155,Z1020⟩,⟨(R u106 (R u98 Z1755 98) 106),Z3784,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z2483 u108 108) u110 110),Z3958,(R u71 Z328 71)⟩,⟨(R Z780 u15 15),(R u123 (R u121 Z3028 121) 123),(R Z4047 u27 27),(R Z780 u15 15)⟩,⟨(R u71 Z1165 71),Z3458,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 Z1896 101),Z3860,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z387,(R (R Z2616 u52 52) u59 59),Z3980,Z387⟩,⟨Z878,(R u57 Z3111 57),Z4091,Z878⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z3563,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2011,Z3886,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2232,Z3919,(R u65 Z31 65)⟩,⟨Z529,(R u56 Z2769 56),Z4007,Z529⟩,⟨Z947,Z3324,Z4128,Z947⟩,⟨Z1534,Z3719,Z1534,Z1534⟩⟩,⟨⟨Z161,(R Z2351 u42 42),Z3941,Z161⟩,⟨Z652,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4029,Z652⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),Z3425,Z4165,(R (R (R Z1049 u5 5) u23 23) u29 29)⟩,⟨(R Z1817 u97 97),Z3823,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨Z334,(R u57 Z2497 57),(R Z3963 u27 27),Z334⟩,⟨(R u1 Z814 1),(R u123 (R u121 Z3041 121) 123),(R Z4054 u29 29),(R u1 Z814 1)⟩,⟨(R u32 Z1196 32),Z3500,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u37 Z1908 37),Z3864,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u74 Z467 74),Z2677,Z3985,(R u74 Z467 74)⟩,⟨Z884,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4104,Z884⟩,⟨(R (R Z1388 u89 89) u95 95),Z3569,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨(R u56 Z2030 56),Z3898,(R u56 Z2030 56),(R u56 Z2030 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2242,Z3925,(R u1 Z41 1)⟩,⟨(R (R Z570 u10 10) u28 28),Z2796,Z4012,(R (R Z570 u10 10) u28 28)⟩,⟨Z970,Z3335,Z4142,Z970⟩,⟨Z1545,Z3759,Z1545,Z1545⟩⟩,⟨⟨Z261,(R u63 Z2388 63),Z3946,Z261⟩,⟨Z758,(R u57 Z2923 57),(R Z4036 u27 27),Z758⟩,⟨Z1067,Z3434,Z1067,Z1067⟩,⟨(R (R Z1842 u34 34) u52 52),Z3829,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2562 u34 34) u52 52) u58 58),Z3969,(R u7 Z340 7)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R Z4059 u29 29),(R (R Z859 u89 89) u113 113)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3510,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3874,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z2693,Z3991,(R u106 (R u74 Z473 74) 106)⟩,⟨Z894,(R (R Z3206 u122 122) u125 125),Z4109,Z894⟩,⟨Z1429,Z3616,Z1429,Z1429⟩,⟨(R u57 Z2080 57),Z3902,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z2285 37),Z3929,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u74 Z574 74),(R Z2803 u120 120),(R Z4018 u29 29),(R u74 Z574 74)⟩,⟨(R (R Z996 u28 28) u52 52),Z3372,Z4148,(R (R Z996 u28 28) u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3776,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R Z2456 u64 64),Z3953,(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,⟨(R u32 Z774 32),(R u57 Z2927 57),(R Z4042 u27 27),(R u32 Z774 32)⟩,⟨(R Z1098 u30 30),Z3445,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u37 Z1882 37),Z3833,(R u37 Z1882 37),(R u37 Z1882 37)⟩⟩,⟨⟨Z360,(R (R Z2589 u113 113) u122 122),Z3974,Z360⟩,⟨Z869,(R u123 Z3085 123),Z4079,Z869⟩,⟨(R u57 Z1244 57),Z3521,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3879,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z2753,Z3996,(R u106 (R u74 Z485 74) 106)⟩,⟨Z903,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4118,Z903⟩,⟨(R Z1445 u96 96),Z3620,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2193 u59 59),(R Z3906 u27 27),(R Z2193 u59 59),(R Z2193 u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2472505 ok2472505)
