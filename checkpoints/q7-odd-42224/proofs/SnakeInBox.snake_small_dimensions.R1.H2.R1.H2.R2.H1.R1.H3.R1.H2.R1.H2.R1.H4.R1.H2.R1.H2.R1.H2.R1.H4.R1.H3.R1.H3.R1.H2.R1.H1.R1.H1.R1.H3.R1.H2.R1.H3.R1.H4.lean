import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 20669964338) (lf 140202833862875) (lf 3473717)) (node (lf 10403111059) (lf 69823216705567) (lf 7047258153) (lf 3375485)) (node (lf 35736342732825) (lf 12101532535098593280008) (lf 974899) (lf 126454307012636)) (node (lf 12416589993) (lf 122060287819926) (lf 140204578824415) (lf 13087801408))) (node (node (lf 1368199) (lf 105015777091751) (lf 1013431976714764496) (lf 3342663)) (node (lf 12282159251) (lf 140200551833759) (lf 16040943843) (lf 12214255623)) (node (lf 123705863938193) (lf 5167947789) (lf 1859763) (lf 139649252048936)) (node (lf 3288719399) (lf 15101272217) (lf 3350935) (lf 15436636262))) (node (node (lf 9887797112474236461060) (lf 12416524441) (lf 1876069) (lf 3473749)) (node (lf 32437539397651) (lf 581699) (lf 16980484325) (lf 16912539772)) (node (lf 15369347241) (lf 6510223377) (lf 16376463576) (lf 548916)) (node (lf 35737416622121) (lf 51133398294557) (lf 3326223) (lf 17047347326))) (node (node (lf 3288473613) (lf 16979959965) (lf 108203214782563847118569510) (lf 3506533)) (node (lf 2080595991) (lf 125908377247941) (lf 140203773485231) (lf 126454038577176)) (node (lf 127005338443943) (lf 1531274456747122770) (lf 17114816747) (lf 123157516910646)) (node (lf 12953460881) (lf 123709890928797) (lf 3178785) (lf 12953460881)))) (node (node (node (lf 1597587) (lf 2523189) (lf 17114587355) (lf 3408183)) (node (lf 14295474329) (lf 106115691405487) (lf 1908967) (lf 3539325)) (node (lf 53328528744465) (lf 1794253) (lf 811091) (lf 11274715176)) (node (lf 32438613270563) (lf 53332287332377) (lf 140204511707326) (lf 123158187999296))) (node (node (lf 1677795333) (lf 855785096552530070) (lf 1013430876934635680) (lf 3490121)) (node (lf 1261025489527685128) (lf 1581121) (lf 59930565189677) (lf 12886007872)) (node (lf 123708011454617) (lf 14832738501) (lf 2007269) (lf 105564659515436)) (node (lf 4228243495) (lf 104576584825608357357961242) (lf 3482023) (lf 17047249022))) (node (node (lf 1302673) (lf 11585104751532957909018) (lf 1603340847951945826) (lf 3277149)) (node (lf 10404369013426501148690) (lf 1630403) (lf 16980484269) (lf 92369177608216)) (node (lf 15302230178) (lf 15101206673) (lf 15571026104) (lf 14227767348)) (node (lf 35737416572945) (lf 68725987057741) (lf 3375385) (lf 138552693194836))) (node (node (lf 10805715081) (lf 1564735) (lf 131407277777063) (lf 3457383)) (node (lf 10805829783) (lf 12027736546106338197510) (lf 16040960209) (lf 94568469331996)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 2072701) (lf 139650191573046)) (node (lf 3959857203) (lf 139103053717709) (lf 3424553) (lf 3959857203)))) (node (node (node (lf 4630618117) (lf 65424633159703) (lf 6510338141) (lf 3359035)) (node (lf 1237015) (lf 106115691372703) (lf 15638241449) (lf 3539327)) (node (lf 106113677910173) (lf 1794243) (lf 2056437) (lf 13087604776)) (node (lf 1053937981860438178) (lf 1777877) (lf 8523849793) (lf 139650862661696))) (node (node (lf 2751602697) (lf 106115288719529) (lf 6778806307) (lf 3244363)) (node (lf 1261056276323049480) (lf 1441187619047604256) (lf 59930162339885) (lf 14228185172)) (node (lf 2886000675) (lf 647239) (lf 16443547861) (lf 123156845821996)) (node (lf 16040468655) (lf 14832853147) (lf 3383707) (lf 15034081376))) (node (node (lf 1433735) (lf 12953542813) (lf 128108474425541) (lf 3318163)) (node (lf 1286173) (lf 5704884293) (lf 9298226494919463764140) (lf 102264782405656)) (node (lf 56627600613411) (lf 5704933395) (lf 8389615675) (lf 16912449588)) (node (lf 106114751783081) (lf 105181121531399715726917660) (lf 3490073) (lf 138553498501216))) (node (node (lf 14027202705) (lf 69823350956091) (lf 1071984270166999206) (lf 3482023)) (node (lf 12819095703) (lf 5973270537) (lf 130857723298000) (lf 105563585773596)) (node (lf 1333091880732508168) (lf 9003002018649834406084) (lf 16980599021) (lf 13893058618)) (node (lf 3691405331) (lf 8265136760400524181660) (lf 3195179) (lf 3691405331)))) (node (node (node (lf 319495) (lf 11437512780695877238806) (lf 123710025212113) (lf 3440961)) (node (lf 10256632915856606773254) (lf 140200551866551) (lf 7315742763) (lf 11275395112)) (node (lf 123708011454623) (lf 1679437) (lf 2056419) (lf 123156577386536)) (node (lf 1351139265060642858) (lf 1777817) (lf 3195139) (lf 15033983072))) (node (node (lf 92368641532038) (lf 12416639129) (lf 15772459235) (lf 3178833)) (node (lf 12416458905) (lf 12953526449) (lf 15906726117) (lf 15301927012)) (node (lf 1859747) (lf 1695943) (lf 16443580633) (lf 139649520484396)) (node (lf 16040583343) (lf 53332555817045) (lf 3211535) (lf 15436734566))) (node (node (lf 927837191354318982) (lf 16980074653) (lf 65427854647335) (lf 3375461)) (node (lf 1279072873855819788) (lf 6778560517) (lf 17114718439) (lf 13892780056)) (node (lf 56628540137507) (lf 1728659) (lf 17114833147) (lf 13087719478)) (node (lf 12953460909) (lf 121510733455517) (lf 3326235) (lf 139653278580836))) (node (node (lf 1237139) (lf 34638576148527) (lf 1908841) (lf 3252619)) (node (lf 18144022470681) (lf 12101460473105837752328) (lf 129757943038128) (lf 13892812828)) (node (lf 11879653543) (lf 14564253847) (lf 2089087) (lf 126456320278586)) (node (lf 12550824099) (lf 1826911) (lf 3309873) (lf 12550824099))))) (node (node (node (node (lf 1204359) (lf 20669964338) (lf 17114603743) (lf 3506485)) (node (lf 12013756563) (lf 69823216672815) (lf 15638257893) (lf 3416479)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 1007715) (lf 138548935098396)) (node (lf 15637881001) (lf 122059885166742) (lf 140204578824383) (lf 12885549120))) (node (node (lf 1630343) (lf 105015777091735) (lf 1013431976714764448) (lf 3375433)) (node (lf 12282224791) (lf 7084410014100092207262) (lf 16846282987) (lf 12214919222)) (node (lf 123708011454621) (lf 14027432133) (lf 1728691) (lf 11543150636)) (node (lf 4228259887) (lf 6376104027) (lf 3416479) (lf 16912449603))) (node (node (lf 9887797121270329483268) (lf 864792845495894168) (lf 59930162520133) (lf 3490133)) (node (lf 50029725442067) (lf 680003) (lf 15906676941) (lf 17046683655)) (node (lf 11544101026) (lf 12396644407632502292496) (lf 16376463544) (lf 1597492)) (node (lf 35737416605737) (lf 53332555767885) (lf 3211543) (lf 123159530176596))) (node (node (lf 3288473609) (lf 105565599924380) (lf 108203214782563297027211302) (lf 3539301)) (node (lf 4228112411) (lf 116561924366530) (lf 140203773452463) (lf 138548666662936)) (node (lf 127005875314855) (lf 1531272257522516036) (lf 17114816731) (lf 125356540198966)) (node (lf 7084346957107568115856) (lf 139103322218701) (lf 3227943) (lf 7084346957107568115856)))) (node (node (node (lf 1597603) (lf 1499191) (lf 17114587295) (lf 3473719)) (node (lf 10470228114) (lf 106115691405471) (lf 15638257833) (lf 3359103)) (node (lf 53330676293657) (lf 1925325) (lf 811059) (lf 100066832859176)) (node (lf 58827831877675) (lf 5973385241) (lf 140204511576254) (lf 125357211287616))) (node (node (lf 2751537157) (lf 828762948696850582) (lf 1859683) (lf 3539273)) (node (lf 1261056276323049494) (lf 4362592305) (lf 68726792478765) (lf 1597575)) (node (lf 123708011454609) (lf 15906480325) (lf 2007253) (lf 13087637548)) (node (lf 7449600047) (lf 14967087323) (lf 3514795) (lf 14227767375))) (node (node (lf 1433745) (lf 12819325083) (lf 1603338648727339076) (lf 3342685)) (node (lf 120407194837147) (lf 1728707) (lf 15906480301) (lf 94568200896536)) (node (lf 15302230184) (lf 1008921229322190992) (lf 134155989614776) (lf 15033172020)) (node (lf 11215841098488869093392) (lf 68725987057693) (lf 3408153) (lf 139652204838996))) (node (node (lf 14026940553) (lf 35738356244535) (lf 128108608413863) (lf 3539303)) (node (lf 12819112095) (lf 1035941177349128326) (lf 16040927441) (lf 10469408796)) (node (lf 8486322024707295297670) (lf 121510599237829) (lf 8389615725) (lf 105565599039546)) (node (lf 3557187603) (lf 121510330736797) (lf 3457321) (lf 3557187603)))) (node (node (node (lf 1170973287317045253) (lf 11437260579116744491030) (lf 6510321697) (lf 3350935)) (node (lf 30238247673875) (lf 140200686117047) (lf 15638241449) (lf 10201653272)) (node (lf 123705863954589) (lf 1925315) (lf 2007267) (lf 11274936360)) (node (lf 1417261) (lf 14564368537) (lf 8523620417) (lf 14227767363))) (node (node (lf 2751668233) (lf 106115288719513) (lf 7181492323) (lf 3260747)) (node (lf 12416393367) (lf 12953575609) (lf 68726792233005) (lf 15033171975)) (node (lf 6644097059) (lf 778319) (lf 8523800679) (lf 125355869110316)) (node (lf 11745452199) (lf 16846151899) (lf 3178765) (lf 15301640271))) (node (node (lf 1433759) (lf 16980123835) (lf 9003074085041039229124) (lf 3408225)) (node (lf 51129505521677) (lf 6778626117) (lf 1957999) (lf 105563317338136)) (node (lf 30239724216359) (lf 1745107) (lf 8523833403) (lf 17046683700)) (node (lf 11879702697) (lf 123709890978005) (lf 3522841) (lf 139653010145376))) (node (node (lf 1204243) (lf 35738356211759) (lf 1044962122311188646) (lf 3359091)) (node (lf 14966579351) (lf 7047012361) (lf 130857723297968) (lf 10469531676)) (node (lf 1333122667527872550) (lf 14967054547) (lf 16980549869) (lf 116560715481146)) (node (lf 12550856883) (lf 9298167940976811344028) (lf 3244331) (lf 12550856883)))) (node (node (node (lf 581639) (lf 11437512784544503480342) (lf 123710025179297) (lf 3506497)) (node (lf 100615985504407) (lf 140200551866543) (lf 7449960491) (lf 11543830572)) (node (lf 106113677893785) (lf 7315529805) (lf 2056403) (lf 125355600674856)) (node (lf 1351139264859291660) (lf 15101272277) (lf 3227907) (lf 15301640259))) (node (node (lf 24740957921293) (lf 106115288604825) (lf 15369789603) (lf 3375445)) (node (lf 14564139161) (lf 12953526433) (lf 16980484331) (lf 15435874311)) (node (lf 11476983971) (lf 1827023) (lf 16443580601) (lf 12214255668)) (node (lf 1450033) (lf 68725987057755) (lf 3244303) (lf 16912449615))) (node (node (lf 1187857) (lf 12953428125) (lf 108203214782563847118798918) (lf 3391845)) (node (lf 1319069) (lf 55531042086981) (lf 16040911023) (lf 116558433779736)) (node (lf 56628540203047) (lf 1744981) (lf 16980599019) (lf 12214460470)) (node (lf 11879686289) (lf 139103053766813) (lf 3391773) (lf 138553901154406))) (node (node (lf 1269907) (lf 34638576148511) (lf 7047274597) (lf 3449251)) (node (lf 35736342749209) (lf 12101532530699875680264) (lf 1007735) (lf 116558702215196)) (node (lf 12416524455) (lf 122060287918278) (lf 8523800639) (lf 138550948364346)) (node (lf 12550824083) (lf 12913153249393756454942) (lf 3375413) (lf 12550824083))))) (node (node (node (node (lf 1335431) (lf 20669964338) (lf 15101321375) (lf 3522869)) (node (lf 14295441555) (lf 69823216672799) (lf 15638257893) (lf 3441021)) (node (lf 53330676293661) (lf 1695949) (lf 1007699) (lf 139648446742556)) (node (lf 8560118009301034123400) (lf 1777753) (lf 140203773386943) (lf 13893107776))) (node (node (lf 1122313) (lf 105015642742935) (lf 1013431976714698912) (lf 3408201)) (node (lf 6715326495144419672198) (lf 9371810785588751483038) (lf 16040943787) (lf 12483354682)) (node (lf 106113677861009) (lf 14832771277) (lf 1126034062429536434) (lf 100067101294636)) (node (lf 7449485359) (lf 6241869851) (lf 3449251) (lf 16913031292))) (node (node (lf 9961593105864873607174) (lf 1531963) (lf 59930430971973) (lf 3539285)) (node (lf 50031738724379) (lf 811075) (lf 15906676909) (lf 17046757502)) (node (lf 125355869667490) (lf 15101206733) (lf 16376332472) (lf 647220)) (node (lf 26941055115281) (lf 68725987057749) (lf 3227927) (lf 125358553464916))) (node (node (lf 5435957257) (lf 138550948757660) (lf 128108608643271) (lf 3359079)) (node (lf 4228112407) (lf 125358017388738) (lf 9372022478413690945710) (lf 139648178307096)) (node (lf 100617059360931) (lf 1531274456545771588) (lf 17114816699) (lf 126456051843126)) (node (lf 1466419) (lf 123709890863261) (lf 3375401) (lf 1466419)))) (node (node (node (lf 106663500726406) (lf 34638307581975) (lf 9371954918371161129118) (lf 3506487)) (node (lf 14228324498) (lf 140200686117051) (lf 15638257833) (lf 3383707)) (node (lf 87046200935750735069642768) (lf 1794255) (lf 679987) (lf 102265856147496)) (node (lf 10994736874783114616866) (lf 6510288921) (lf 140203706269886) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 855785096552431766) (lf 6913040483) (lf 3162443)) (node (lf 1261056275853262856) (lf 4362592289) (lf 68726792429645) (lf 1695879)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 16980549861) (lf 13892943916)) (node (lf 11879702695) (lf 14832853203) (lf 3522821) (lf 14228774996))) (node (node (lf 1695889) (lf 9224227823600260169882) (lf 1603340847750594628) (lf 3244383)) (node (lf 120407060603027) (lf 1859779) (lf 139104127590605) (lf 10200973336)) (node (lf 1368103) (lf 1728595) (lf 2056315) (lf 15301640244)) (node (lf 11215908654132681342992) (lf 68725718556749) (lf 3424537) (lf 125359358771296))) (node (node (lf 11879587985) (lf 35738356244527) (lf 131407143297191) (lf 3309933)) (node (lf 14966595743) (lf 4765294601) (lf 16040927409) (lf 100066027552796)) (node (lf 1384489) (lf 14832836821) (lf 8389501021) (lf 13087752250)) (node (lf 3959873587) (lf 139103053717661) (lf 3506473) (lf 3959873587)))) (node (node (node (lf 73735) (lf 11437512784544503578662) (lf 106389051217826615441096736) (lf 3375425)) (node (lf 30238650343447) (lf 140200686117039) (lf 1908905) (lf 10469212167)) (node (lf 106113677910169) (lf 1925339) (lf 2007251) (lf 13892911144)) (node (lf 59926672416811) (lf 1843417) (lf 8389402689) (lf 14228676692))) (node (node (lf 92919001391241) (lf 12953526455) (lf 6913024035) (lf 3293515)) (node (lf 101715631349911) (lf 12953575601) (lf 13429720636300764741676) (lf 15033491552)) (node (lf 1368227) (lf 909391) (lf 8523800631) (lf 126455380754476)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 3195149) (lf 15302516836))) (node (node (lf 1695903) (lf 12550774941) (lf 1892455) (lf 3490145)) (node (lf 1279039888305635340) (lf 6778691653) (lf 16040943847) (lf 13087473688)) (node (lf 56628003282983) (lf 14698586323) (lf 8255266875) (lf 102266795671606)) (node (lf 12953460911) (lf 139103322218715) (lf 3195163) (lf 126459138850916))) (node (node (lf 1812127763) (lf 35738356211743) (lf 1071984270166769830) (lf 3473779)) (node (lf 14966841503) (lf 5436383241) (lf 130857723101360) (lf 13087506460)) (node (lf 1333122667058085896) (lf 14967054535) (lf 16980484317) (lf 123157785346106)) (node (lf 12282388643) (lf 9298154428528259072156) (lf 3457325) (lf 12282388643)))) (node (node (node (lf 1122439) (lf 93696104730988573316399126) (lf 123710025113761) (lf 3522881)) (node (lf 10671562903) (lf 140200551866527) (lf 16040960235) (lf 425991)) (node (lf 123705863938201) (lf 6241755205) (lf 2056371) (lf 126455112319016)) (node (lf 1351139265060642828) (lf 123709622493337) (lf 3252619) (lf 15302418532))) (node (node (lf 24740957888517) (lf 12953526441) (lf 15772475619) (lf 3391829)) (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 15906726061) (lf 15436144742)) (node (lf 11611218083) (lf 1958095) (lf 16443449529) (lf 12482723892)) (node (lf 26941189365801) (lf 53332555816989) (lf 3260687) (lf 16913129596))) (node (node (lf 1140957193) (lf 16980123821) (lf 108203214782563847118798886) (lf 3424613)) (node (lf 2214846487) (lf 46734412128261) (lf 17114718383) (lf 123155503644696)) (node (lf 88859811084653856798556166) (lf 48933972369477) (lf 16980599003) (lf 13893025846)) (node (lf 12953460905) (lf 123709890928845) (lf 3490077) (lf 139653412798566))) (node (node (lf 1466515) (lf 69823216705591) (lf 57731273498665) (lf 3187075)) (node (lf 53328528793625) (lf 12101532535097922191368) (lf 974947) (lf 123155772080156)) (node (lf 15637749927) (lf 122060287918230) (lf 69827243663423) (lf 139650460008506)) (node (lf 837769598262853778) (lf 12913288357382577569822) (lf 3391797) (lf 837769598262853778))))) (node (node (node (node (lf 1335443) (lf 20669964338) (lf 140202833862815) (lf 3359031)) (node (lf 14295474323) (lf 106115691405495) (lf 128108608659625) (lf 3473789)) (node (lf 35736342700049) (lf 1679555) (lf 1007667) (lf 94569274638376)) (node (lf 32438747504683) (lf 6510288981) (lf 140204511707358) (lf 116561118134336))) (node (node (lf 22541666164741) (lf 855785096552530086) (lf 1013431976446263456) (lf 3457353)) (node (lf 1253401) (lf 9371806279240076607646) (lf 1941613) (lf 12885426183)) (node (lf 123705863905425) (lf 15906513101) (lf 2072821) (lf 102266124582956)) (node (lf 3154468903) (lf 6107586587) (lf 3457285) (lf 17046683715))) (node (node (lf 1187975) (lf 11585104751532957909034) (lf 13134568226422340206660) (lf 3359067)) (node (lf 10404368998033204142098) (lf 1614019) (lf 16980484301) (lf 85772107743256)) (node (lf 15302197410) (lf 14027432081) (lf 134155989614776) (lf 1695796)) (node (lf 35737416605713) (lf 53332555767837) (lf 3277079) (lf 126458065109076))) (node (node (lf 3288604689) (lf 138551351410844) (lf 131407277777095) (lf 3408231)) (node (lf 6375596055) (lf 1630279) (lf 16040960233) (lf 92369446043676)) (node (lf 6715398561535624495238) (lf 1531274456747122756) (lf 16846119099) (lf 138550679928886)) (node (lf 3691421747) (lf 139103322218653) (lf 3408169) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 65425170161687) (lf 1843297) (lf 3522871)) (node (lf 14228357272) (lf 106115691372719) (lf 1908965) (lf 3408255)) (node (lf 87046201075363972919820304) (lf 1925327) (lf 13651140118577370775602) (lf 105564391079976)) (node (lf 10994736881380318601250) (lf 15101272277) (lf 8523849825) (lf 138551351017536))) (node (node (lf 1677860873) (lf 855784546461073558) (lf 7181475939) (lf 3195211)) (node (lf 10330573015638421454856) (lf 4362477601) (lf 68726792429613) (lf 14227767303)) (node (lf 8264866511433774596240) (lf 663631) (lf 16980549845) (lf 116559775957036)) (node (lf 12819243183) (lf 16846135515) (lf 3547567) (lf 15033172047))) (node (node (lf 1302663) (lf 12953542829) (lf 1603340847951945796) (lf 3277151)) (node (lf 981871590655615122) (lf 1613893) (lf 139104127590573) (lf 100065759117336)) (node (lf 30239321546787) (lf 6107603027) (lf 8523849851) (lf 15435874356)) (node (lf 11879702701) (lf 68725718556701) (lf 3473689) (lf 126458870415456))) (node (node (lf 14027071633) (lf 35738356244511) (lf 1071984270166999238) (lf 3285391)) (node (lf 10671579287) (lf 5436399625) (lf 15638077617) (lf 102265050841116)) (node (lf 26940786663433) (lf 14564368581) (lf 1711436586065690716) (lf 12482895930)) (node (lf 3691405347) (lf 139103053652125) (lf 3522857) (lf 3691405347)))) (node (node (node (lf 188423) (lf 11437512784544503578646) (lf 123710025212121) (lf 3408193)) (node (lf 10256524826167014998022) (lf 140200686117023) (lf 1925227) (lf 10470088732)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 2007219) (lf 116559507521576)) (node (lf 59926672416781) (lf 15101272217) (lf 3187075) (lf 15033172035))) (node (node (lf 83572548509830) (lf 12416639145) (lf 15504023779) (lf 3342667)) (node (lf 119307817394327) (lf 106115691389105) (lf 13429788191944845393964) (lf 15301640199)) (node (lf 1466531) (lf 1712335) (lf 7986798647) (lf 138550008840236)) (node (lf 16040452263) (lf 1810525) (lf 3162383) (lf 15435874383))) (node (node (lf 1695919) (lf 16980074669) (lf 57731273252903) (lf 3514795)) (node (lf 1279072873855819802) (lf 5704818693) (lf 17114718443) (lf 10201194520)) (node (lf 56628540153895) (lf 1794259) (lf 8255135803) (lf 105565330604086)) (node (lf 11879686313) (lf 139103053766869) (lf 3277083) (lf 138553766936676))) (node (node (lf 5570256915) (lf 69823350956087) (lf 1071983720075411622) (lf 3539315)) (node (lf 1318945) (lf 12101532535098593296452) (lf 130857454665904) (lf 10469629980)) (node (lf 1333122667527872520) (lf 14967054487) (lf 1139548161054703836) (lf 125356808634426)) (node (lf 12282388627) (lf 9298167940976408625308) (lf 3178801) (lf 12282388627)))) (node (node (node (lf 1237127) (lf 101717107957911) (lf 123709890961617) (lf 3547567)) (node (lf 12282175639) (lf 140200551833775) (lf 16846266603) (lf 1105972)) (node (lf 106113677893777) (lf 7315497029) (lf 1859795) (lf 138549740404776)) (node (lf 1941677) (lf 14564368537) (lf 3285391) (lf 15435874371))) (node (node (lf 42334217805837) (lf 12953526425) (lf 15504007331) (lf 3424597)) (node (lf 32437673631771) (lf 565315) (lf 139104127639781) (lf 16912449543)) (node (lf 15369314467) (lf 1712209) (lf 15638143161) (lf 12885426228)) (node (lf 35737416622125) (lf 68725718605909) (lf 3293455) (lf 17046683727))) (node (node (lf 2214731789) (lf 16980123805) (lf 108203214755541699262988326) (lf 3457381)) (node (lf 4228128799) (lf 55531042021381) (lf 140203773485287) (lf 125354526933016)) (node (lf 100617059377319) (lf 12544200349672429731908) (lf 16980598971) (lf 116560447045686)) (node (lf 11879653521) (lf 139103322218709) (lf 3522845) (lf 139654889193596))) (node (node (lf 1728659) (lf 69823216705583) (lf 7047274537) (lf 3219847)) (node (lf 18143888220177) (lf 12101532535098593296392) (lf 974931) (lf 125354795368476)) (node (lf 101716705222823) (lf 118761350283414) (lf 115457101795695841518534718) (lf 12885450816)) (node (lf 20669964338) (lf 15101321435) (lf 3424565) (lf 20669964338))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22042ad87f701ee23bc47548e581ee15643e0855b0f5206543e587f7110223943908241047a23b2477c1030216230438248e58ab223943b482350ab21ea43e08881032a1f2c2ad87f701ee23943b4823911db1b943c8810b11d71f4c1cd88e98a36144447448e582da03dc2ac87c10ab61ea40ca87cb0fee220410588e50dca23ac3e988ed0e0a041411f879091db15640ca80890f9523ae28d8511073a23a2472c0f70ab21f042ad87a9032a1f2c3fb88810a36144405388e50e0a040c3e9839b11d310a4191837091cb097c12145a98b5217aa2f4c67b0bd1236601981768c6318c418142a580960a9240ec81d0c79233632d85e6919710b422348c585aa1fca321c87706c118ce04f837e832b15c40ca45ab8712042c05545a38732151a0cac55911b21e442af877d0ea623343ec88cb0e0a0984288873911ca07a410186030b56190c30085a90cbe17f42d186170bf616c4308854d0a220e141ca87d311d2150c31988c506c61c842848241046e11343728769021609ac42c8195048d23a61c2847911cf0b5446bc44b0a120d8a465c5590abe1df43a981e90406180c2d58643119a1f6446b81e90406180c2d5864311c21f4c28888cb11cb15040f482030c0216a432f82d508f2112c21688e389121f72470c3c711bb0e1c46748d98ab2157c3be87a90f8222043a988cd0fb207a412f87050406180c32b864311b21b9446e83b707c61f4c1c488ce91bb15642af877d0f521f044408753119a1f6412f870503d2080c30186570c86236437285fd0b46172c46b823d05761c8446e87d311bf0e2446848dd91960d1421448cb8a7e232a46bc5110a8a235c46dc3950fa5235e1c288d691b3144411f8545070a0e843e988d7878e233e16a8366919b156446687d30f521f0446787050ea6157c3be81e90402220428c851104be1e4446b87210926150c2298181064613e246bc511091e1504462c5fd0b46172c1c383990dca042c46248d5847e234e1cc854491a3040c46248cf8ab21d4c2af877d03d2080430185ab0c86146428888cd0fa60f1c247854108a60e141678366919b123c465c51111930e542a048c78716231601980b0918708e41d085449183097c3c846338a32144416782d50c6522fe16a88bd90a21ff23f9c87706c518ce22987d88b3f0c0c2cf86328bff054c13c82148ba3195c2e845a58a5a146421c87f30aed140e2ff86010b4a16a4342865f0ade140c22448bb8a520e6441b48b9813e08aa45bc53702ae085245ac479089d22ce00b8019043122c623e815702e522be0ab847f02e90ec6294848f0a85033e1d880ce915b100c2c348ab89ae12ec27848a987fe0d5c1bd48a78802161a0e9c1d300b1229625c843908a5228e0b18472914314642c4485f8ab2217a0eac1e103aa016244fc349084d222e149888a8c5b14141b045978b2e18b4181489d8cfe166244dc38b1133080c2868362912f154c12348958a06141c4294893836e06c40c248918d0a18fe33d863e911f14d413e8216911b165438c45dd8b561772445c5590b15222614d829d00b1221e0f48876910b13043c5428b8806162a144c2890515220e14c82289103156c2ae8316852f0a5414b805890ff10b4225487d826a061243dc5270a8121e632185ab0c06082243bc81b040d21d622588738cbe16a4438c601041121be21b84528bb71a0c2ed483f907e0822436c4a7076e15da435c1d7099213e2434c421085203b40964867854208a2432c32b065215da431c1e70ffd21862ac857690bb130442e485f89b2162242ec5590a5a15da42dc5290a8d216613582b0849b1594126480b9016112a343c6710d0d215e09483a10179212e425865e90ab0a4c2c44853840a2146401844a85170a2c02c454b8a4e152a427c65f0ce21902075c1af01d60162426c1e90ffd07460e8815f0309212e10388498b5218022efc5af0bbd17d633885f48cb71a0c32d4847830a04d40a44845879e15ba421c5c30bab19fc2ea484183ae0774394483f8bee185a2f8c67f0be11e563ca800c907b1ac43d680588cbb19ec32e476d8eda1a94006483b83ba061241cc5590b0d20de24285408c2b09ac30a4835900e1792419c3910a8920c6055882f8c0e1a342e4462f808a0c0c2dc867f0c5d20b62478540905712142a146558cae1952414c39f0a8d1a2e1a9837e8c1f16bc30746658d1a1a2a077c66508b9020607780810149209e10188258b5e1812411c35306f520862748424903f17f440ec6830b95206e40886028ce7079c40b423b852608ea310c6730a1d170631085a1808a16842e047e9894e15ba11dc23b052e077402c80350fd1205e29b88169033079c40bc157042a205630385b10bf60802409c1e90ade080c3f38684902316ac321480f847220361cf852b0a89202e32c88098d1a199230ac5370386055c15882150c2a201e3468606900b12542a1459d800201142cc867f0b71166e000859d0b35200e30088018ce2197a3ffc5a30bfa08023fec1e904011fee1ab83828ff3079c101461d8b5e18723fbc3d707d20c5a3fac6830c791fce1ea83e3062d1fc6024804b05451fbe00083030b3619e431847ed87be15da3f5c31507e91fa60c2813502d51f9e2d285fe8fcb0d240ef84f68bef1a0c2fe41cb808a072c2db867d0bed1f8e090811300b11f863bb877305aa0d7a189c3130019) (q (ReplayFast.packedGroup 6 0x97c37d41998896198c330882510222262020c19d033201040c585970b652666408880111cd265e2fb8208932b1ca43928993846a150a4a5c785129526461c588e6931f08244c6c81f118d262e24081769313005c00a80ac930f00cc10489858bd605da4b8c97106fd260e3138600930310b423e844892f30f1c4bc88de92ff19044bec801089525ee331844a92f3172c4bbc7f511b925463a3895092eb024405649738216040437e46758eba002c004867492e3028c206837a92df0e241e3836092db11bc0db896b826a059a4b4c8950c41259e216885292cb0b54225496387720f0c31b4961806602b24afc53702ae11f44aec42d08bd239e24088e692b7123c279495982721492084c02d021202c24abc72b0f9d251e38289470e011e8639684c70f412556004863492a7097c375495180160024334494f85aa2536240844e9297002c0048670929316a40bb4947891213642a18945856616223d4c5190b0d0bf624082fc8f4b12242a147a18012002c18b479d84fa14d40f6888f0f2a08523b6c00b00121db23ccc00b0012191a33ec00b0cf91e560a9879489f700cc3ac427984f213ea3cac14f10911e0629387508eb302b4417888e8b830b5c1b342c1866217041604743894e1122395c5270e2312242a046f58a6a085227dc1ed02a6061c10a84fb048d1b563cb87af0d661672358c34908511ab60f388150d191aae2fb86088d3714c434bc4390a4909360f9829904991a360f382168cff079c10a467d8012195a11dc295047518560f68614801b1ad400646798d8219e233bc6930ced19d635186748ce31aa433846698d3e19a232bc6b10f29194635e86568c8f1a5c32846358d72191a30fc6c50c69184e34c861e862f1a6c30942eb8d5a0c5a164c02305910ba619c82ea85830cc416082e8862f1aac18b400b80160c5a004c009062d00363cc800c8cf31e9400646778daa003233ac759001919c63c0800c8cd31d0c00646578f420032328c6f50019191e3ce800c8c6b1ea4006461f8e220032309c72b00190c46188800c85930b2400642cb85960032183c30700190b1e163800c859b0b3400645d98c261762181c6510605011632880448bc719e42f145c58cf217122ccc67f0b3116d633f85b48b6f19f42db40138c3e004a2f7c61f0bdd18a632b86288b4f19c42d346278ce219a22dfc6710c4d0ea634683a88a1f19d428745bb8cee143a1d4c64707510c0e31a8302808b16fc02245b78b6e01122d6c5bb0089004e2d680128b4f169c0094849802e2122219c2c5086523a61ee88e88b4b0b342d2488f83da223a0e8c23103a1215e11f885682bb00640ae43fd86660ff21fdc33307f50ba600d82e886870cbc1a14099802e026204bc017012d240e2458902920b0cf4482465f847a197a41bc529106d250e295883285c70b1c1714039803a00e201bc01d006d0d2e19b834a814b007c0524169804205a20b3c02102cd05ae010816a881b0cec20642e5858e0b92272c33d09c90bae16482ea905714a44154081803e02024a0c42d08b9227614982bc8b87100c21145bd8b7a0112000c001113a170a2ccc59900010bf616a82fc927f055c0ba493d81220dfa308c4d308b903ae346861080db01b4075493b8a3211c249cc50b040918863468620926f076c0e78058926b1ff43b5493383720162498c0a3045124be28e858a875f0ebc1d5858a920f1dc4483492d89ae1622196c325065a13d2495c4d909e5178602285b70cfa1782494c04b00920a9a04ec09d080a0e02493c2030ffa079c3aa466f860a0c341fa45bd8cde16f2450c4d911422402492c1e7116d03be34680ee9247135c25e84f49243079c321491f8122086248ec157123708142f58172923317ac10246838d0a1fa22fec6830bf9245e148828f00b1181630f86050ff124562578880922709443764911853e0a8402c47eb86161faa487c33d066e13da440c50311010fde21b846e87e70fdc18483f291032204103490d8a0213fc321490b89b2161a484c4371201241e3528058920b10dc21c84e49207144c0b084db08e1228e28988a29203136423748ff898e15da47ec4a709f123ee1bf838106ae103247cc1e711d923de3ee85370ed123d61ca837c91e712542a446378c6e0c0a476c20311cb207c05448d1871207fa465c2430a912246216847d1162233422448818a0e142c2b785d3089110ce21984350fdd21a61e2836090930254049859c8fef0534115463d85aa232a2fec5fd0c7a081428683608bd721242f546878ade22441b0467b872a151232fc5111009174e343865e8b9b0e6c2a245b1871a234215dc67b0b990a962ac87a90f8206543e5851111ca1f4c2d8855b0fee2204362855f0a3a146c2e9837111d20c8c06d808b084201e4076837f05d615142a082bb091a11ac4348243054a08ba2e9c55911ca1f4c0ca839b0f9516be2d785d291cb15644728721092a23b22dcc5b9008923c6425844891cb15642d886e511ca157c3be838d00661d4c477c1e903ff07fc40f80b091db15640ca87cb0a22238e1c885408b6315640ca87cb0b621e44303c23f101916c62af85590efa1d4c0f481950f96144447687210ffa17ec406839f047216c42a087690c0e09ac45b88e291db15640ca87cb11d7090440648e58ab206543e588e511d6203437248eb8ab206543e587a90f82) (ReplayFast.packedGroup 6 0x180c30088111002264251cc5490912151429487770a2a152423c86a505d20b543198a390da129ae16a836294d3123423a4a678066265e05889970b9527664ec8300925f24bc1144a6588e2144c2a04a638b221df2418c8310d19286e1bf8a1b06f529761a9837f1426286e0798079014923ee1c0837f11f6148c07a893092ff10dc293830b097e1846171845285ef0bdc22d88090c450bd6413862a83ef07dc0fa82c88333079c39e40b981721dd430886d112fe1dcc1c4852705ea150c23c848f0eee0b540cc497f92860bd64bf876b01721dd417a859305490bd650d82370eaa1cf40f3849512fe1dac05c87750c221b4408585270d4a15041c283910ee6080c50b86030c0217444088655100216ac0488a5d0aee0edc1b088dd06ce0d343bb82cf05ea114c20a843707f20ba41c14a5d894e13043bb82d506c6296e284844c94371844368897f0ed602e43ba810b0e1a296c39e8a5d0efa0a943528a6314ca263c3b9853f05d2149c34583530446087c51185890942139c50d857694cb25fc3b580b90eea1844368810b0a4e15041c8898f0ee5298e244872b14c313642c4858704420dd423a41b1891e114c19184f909e206c42724a5f89f213c40d8890494bb25fc3b580b90b261dd252dc97f0c22090a52cc4d90b12161c23880f514220a8a40bc1e704ee205a308c6110ef2295e1cc872a93331fe44b6c6031332180240cc489086e25b4239461194ae1dcc406852714ae1dcc1cf897f0ed6090411c870d0e7a1d5423f853702ae15042478777085a20643fc826904ee17ec3be82a5101218442c44a578a4e295c3bb848f0a862964120870c94b3149c52b8777091e0d6c260854304721d544bf876b08fe1cf452c842b0a16114c10185fb05c6201c43288b704ee0a9252cc97f0ed608e43aa853702ae079c10185fb100e202445b845d04d209dc269877d054a162252bc42d08f60b5452a82390e7a1d54428c8510ff1295629388d294a712342a14a518412207e40f85b0949f196c2254a4d847e28f6293854492ff149c4bf88d50da125fe51e870d047a250c4bf877294930814521c81b11b925fe52184930eee0b542468779085a11e405c877504be1bbc1e3897f11b928f62938a490eaa281c1c88773147a290c05c877512f2292e247877694931cf452184890ef2291e0f38a45840a27d601989f4948702e43ba852713261d5439e81e70a82150c11f823d0da21c341c88773040a180c2e888df1479290610c882f015928fe11e8542947b097c377419983321cf251dc39b0a8128ce3bb8a2b89020b5451c40b9817222d629388c88657213c1af40b98a4e19ec05c84c106561dcc3bb80b9094e22d44d78662916b0b5445a432b8a7e02e4515832b05c928ae1ef85270edb0d4c1b840b98a4e1dc45158a330ee60e6c1ef85770aba156c2a085450eda23a405c80db0116001c0c1814694730e2c0cc4a378a0a0d8a40cc2410e1a206439e4a358c4217ea519c527145623243bb873d04121804400847905aa28c6225842d145f12243bc4a2d85aa0d94284844a9457149c514c48f1191289e2938542923b079c48e4a25900e20244fc4a1b8ee20f5c50d4a238ab21492510c6190561287e21b8472943b0a944df4a1b87d21db250cc38903ce21dc4344a178216234250ac8070429284e1c88822942306d4507c1b70b112836201867b141714541bd419183660642007c1ff001e1fca0c8c13b0321074e0ef81d29413150424482e8940f08d42a24a0583ce09dc10b4a03872a100c1bd83810a2a146c1ac867b051608dc07880a4940317dc3fa889a8333066428585090fe516d602185b50b7127fe313860a93370b941b84599923205d2251c4a91335127e251849f09e907c60fa81f7058d07be0f781f10b310e761ce89fd8806208a4fdc87713ad1386270858893f314dc0ab845d09a626c410a49f7840227d630089eb8b5222ba4f0c5290a82264c4f082b71255242648484d913d527ce11a89930a2e08a24f8c033115d27be257844893db11cc23781b702cd278626c89e113d70dd42c649e9888e14241af49e7849201d44f2c2470492126406385d90c6d278e08088c693c3121421b847308de138c4b549df8e62277612d86fc93b719ec3e749d98b7e190207cc0bf01f2035a4ebc38910d117fe0f685fe84f707b404a827a93ab135c2b0858693a7053411346318c6210c42cd466d8cb61fd416f88d68bf31c8c12d86ea839b07b445b4045808a17e40e644b5896a0c0e181866c93a30d3c1af49cf8d861e9c31749cd81fa025405749cb852608a24e4c0e104911a8645986a0938f26244d4862e938b08543ca821684f709ec10b49c38f7a002c0048678938320943fe87488cfb1eb433e49bf8a5a13042bb49bd8ab615744a54955898225524ddc1c502ed1fde0ba80910fed26e601680ff016125563da84c7001625524dbc4c10e9926d626087329367130437f49b184d216224d7c82504121cf24d6c02d020e02c22cfc31d07510b3616582cd0a490c761b0831d06c50ea62cf864907a10e8e1a780c507820e8c1d449ab87460fea4d4c2c3057e0d8a4d3c6eb134b098439143a3869e0e8c1b0400186a2000404c410f8bc2043a4d0c7151341268e26984709343002c004861292cf0b544b3499f918a1c6a4cec25f0dcd266e217844891330d3c1dc83608b2f))) (q (ReplayFast.packedGroup 6 0x2bbc1044af385aa1204515844f0dc6198c11c88250ff21d9a578c4f109e601c40bf81ad0572078a4ccc7d1070e12244cc82090e3e08f40eb878f15df180c300881110020e1c16a83630a12113425384f30b2613643ef499994561b8c11c89990ecd2bb61d0824111e52bae2a08545092a090a574c52913252b06152852f07ae15da556c231158106c626181b080030b0c0004a0d872a2832543c021004611d2517c339067a11d2076caa101d927de23f8a86836314a40d841ef83ce27da00ac01503dd0b4e15f82d28b3b08f45174019803216721d1c5570745242624189088003005c00049cf8f7e273a497c2a1125d28260118a088c7b11ec31e421d8a6a0872511c23715590b062938a228037006c16047a189921e82499c4c1126526d626489b485d3008c174413b827605a20f7c02d004e07ba2ddc60f0b752b9e216885090c7218c3044ae584d61ab2571c04b09c917ae2f588b095c3055c1048adf8c0216a423f81728ba7174c2b74add87a60f740054adb85b2112a56cc7c10016002430f4ad78a4e1f7a56ac42d08f61122243c487143d04fe243813e95871f5c12f86fe83a309640474037809600dc0e849d993b20d7a4aec1bf15791fbe23d895c833314ac0cc434186820c02169c2d305b21fba525cac314952b4e27984f7064e01bc1a549e98aca0a642c4463f8ade1a1431f865d13d12b46376825b0e492b3e48084d9159b0dd42c34a718a5229c2565c01f004208aa564c15f053e089a563c4a10a492b162a185110b152b0e0b18378946b1ff40f48a3495830a4c11382bd02be0442221c295088503b602c8297057a03b42c5421d83da09f410e4abf8a561d2255ec5bd0bae18bc063855504912aee0858aa8957300a40584ab7880202f62b1858a807300e405e4ab58dba2ace3e18ab18e322abe51587cc828f001c0a34aad94a6145c2468163114615241bcc379045504fe21b813f059211ca3ccc7d911c21f2a37cc6f90f312aae4df83b70c85266e1a9838f0a5e0f7c4cd4aa980660e340584aa786220b2400f87fa814b0bac004800b05960b24201838306f60e5c05241fd801607f2552c009011507f600482eb03fa0b32551c55915430cf419d8586953f0d8c28484468c6310bc3184393813e0e4c34544e389c60a542c44a7d86e20b3c43a47ed8a5e1fb2519c40306f506960d281a108b924ce2418777886e1dc62968452823f13644564111823e0442386c4d5087a11c2088c11100b11a9626c858701ea1622221c4dd0b1106661c88546817306643868443014e28cc05c877b0ee21a943bb876b14fa0e542c8877d08062a5c28885150b16161c1be87f101e224ca54bc3951406150424682e894fb02e43bd877714fa1daa3bbc1990e1a28cc3aa80b90ef608f454b8775100a14ac294873d0ee61ddc54ec1e714930f145244a9783321c3424a8a968b9b14ac2e64a9783321c341ca89e0952312542a04a6d847a2012517c52b0722151c24682e91515278611e85488b3b054c0a7859c8333110c5198755033214ac29487730e7a1ddc53687f88fd303cc0524199952e1de4244819911921dd20ccc8e308862a443b58a2f0e7a066454b877914661d540b680b90ef61dcc1e28a2b0eee2864101858f0a0a1f9c3be86850fd2278254dc1d9098a114c27c832305c528be2a18a97145d2a662308827904e19aa54bca330eaa1cf40f38a330eaa29142214a95869613e20ccca3303321d52548c0b90ef616543ba839515212a4e2448a8c952302e43bd85910efa16543ba82a902da110c0538a330d4a232c24482e9151f100c1bd83810a360d6405280f10b1507be0f785b8951b1364450890108ea10fc0da816695170d4c1c88a1a9513042c4c74a8588060e541c048298a5620a2221c6d10886298c3864a8383ce21da531c241092a29661cc8548935f200443f485b8926216a3f0c24111a5110e36889af0e7a08fc3b58a5908861ddc531877908fe1f82531c0b90ef620dc1d08a7c8fc31cf4519875503ce08fc3b582010c0216a42fd880702ae22dc281c2ab02e5110e519875501721dec24087f90bf6180c3008809102216a440087e1073e2a0c54285030886298c543c53702ae22bc176845e950b2a0c16783b70ed92a0e225842d14c71c443bc47e1888202e43bd877305aa112c284842d0ef212242a0838507421f841e2877494b31dac519875501721dec28985110a5614a429d87730eee120416a87f90c022004225842d0ef2296453149af935e1b42518c5ef02e526be1cc880d0a9215143b984790a521ddc16a89af0cc628c2302c6050cc52a06244854894f3121442d4a778a521512519c73d01721dec53b876b1466298a533c10b14cd23964728208946728cc3b9852b0d4a0e442a0848905d2208c2018a790ee929fe080899694fb16543ba4a7b846e201253cca770ed602e42ca877a90cf0a4c0ea84ed10aa163428e80f310cd29de519877314eb08d44a1492f81d203b44974a738a5208dc538c4930a85292e11b848d1146294a519ca3314960e64368487f85aa11ec43f4a4b946602e43bd8a4b10f229c416a8a7294e30e1405c877b06ce0f145384a738eee14a44c9876b0b2a29c61ca8774949712545254a6f852628e62c58377045128ce51c823704721c343688a6f0a8214a45194a6f947208e4368823714971c345158a4a94db) (q (ReplayFast.packedGroup 6 0x20dc3c547b58a6a14cc3dc85330a6a1ed43e0823509120ec44c985490a2e0e141ca87f70fae1f143e68843878a24323fbc0330902140410286030c0217442d487f701591f063b3875f091228ac3b1852911921ef62c787608f6b149c3dc87b504be1bb424488c914a21d823dcc7650f8e08d41d88a2b0fa91ed6293848913251ec603a80c710860262337c5910cdd1eb608081fe8f0b14a4514466f8b2619bc3aec6f5014519be33785930a66149c3ae87cf11921e1424787d48f0b14cc3ae85930f9e149c4648479072a13f428082050c02200422582cf0eda28ac3e3475d8eba164c395839507221f0c51589330f991d762c984ff0a020b3c3958385072a0e443f987c28e8f2334225472d81b6022a38ac2030c0620441b182cf126519be3378385076e164c27f8501072a0e4432187c28deb0e543e8466f8cde028c1db853307be149c2a084890f8e0e2c48646d98a0224640bb466f8b2614cc4ab87d08a8f26d4262873689a31d9c3af83ed0dd9009e280802703fd0fde11b8a530a92145c525433d846e29cc4a187d514d61f1a19dc2370a8d0ce611e8a70866f094405c4179826a05a202bc2590171015612980b8809b0cdc19e804d09a21ed402b866f0f0a05e436c824104721c543a3875d07ee1ee427a81bb00aa2bf43e04179809a0cdc19e84f1092a1c5426887b506720cec0bc466f80ae13443da8339067608f411f866f0e29015e02b87b106720cec33d83951415015e19e8337009a13c424a871509a21ed419c833b00ae19be36c817994261eb4515874680af015c52a87bc80af0cf419b804d00ae1e1427884950e2a13443da84f503b21cb424487b9037612bc0bc88910eb905e602b878502f2163c3e04057809a0cdc19e8057092a13c202bc71500ae1ef429385450e8e1bd433787b08deb13443da85cd07421eb451586d88cdf2a8c2c987c087ef12241fb40578ad21c542ca87b10cde1d1a02ac05700aa0cec19e858d15421594151466f866e13443da833b0b9a1eb451586d90742109c210811d0cdd13460268337067a123c278430f838622c2109c1570425078e0f68af682f30cec19e8304809b05e419b833d09a21ed4262848f061e1ee4026875d02ae1d1c0f384f7040206ec56f404d891e14a40b68057009a264c0f1890e89a305e40cf844102da052a1fbc33900ae0cf42378a2f087e059a0bcc71502f2075c24a890e860b0a4c2c641798e2a0c1424a8179121d0c3e19c833d07ed0c360f382770de90c161878305061a1ef42688b070f0a015c02a833b067a2c1453982a30b2216343e0430d96121ee4186830f161a2552478c42d08f607a44784b0d894e15cc3a38a7b0eba1fe4585c60110022b52584c48b145d2c165828784960f12440ee890e960b16443e085651541147e28f838296072604401c8030ff92c064258980843703940554213843614041094aff8a1613f410a4afd84ee2bf245cc23911712bf6458883512492bee3908abb0dc92be638c858f0e3d2bde13e86f495eb14b42bb84cf04c52bce38c871f078e267252fc56508850c9e27b832709e52886174838290270f1440949f7878a0d9a4b4c48f0a52297c229492d89ae1632465c5190b1521c625782d50c7d20be2b0892c902712bc313c5511025171e2de85c70131182e295839b140d138e23a846f0a3210fc42a84e302cd178626184b9138508ce1198228821b178408645e9905e085a250c5e91441127e134826b0b16159405c40a38ea2232c24787d709121f6c21684950e3e0ba423c896901220ecc3b3809f0dc628ac3e4852b12860d4c41180a3044613ac438880108960b3c1b8841907560c944b889c30ac21622051c8cb092a1c7c24487db091e1f5c23c8969012214ec1d98767140e08e405143b3885a079c29b815704321824305865b0b52189c4fb844a8147232c29d84950e3e123c3eb84890fb60ba423c89690dc6090c51580330146028410f87c906a6208c2508871076610b42d4880102ee260422581bb094e0b3c27a849f06e216044e183dd081912863eb86e314561f24411835300661f6c216852510e216a440081771302112c0dd84a7059e13d41b884a10756270c1f5808a919715042a487810a5214ac3eb87c9119608dc11c8af29197150429587c90a521f5c3c08549119608fc11e8af38dc62bc6515871e9197150429587c90a921e04288896915e202cc4654af18f1e1d9c04882410dc608242fd8603100e174450285ab0fbe1f4414588ad04d2136435685370fb5209e23e8826940b14d45024aef89b20ba251bc71f0f92268e51587d69333071c4244827885a14dc0f38157104e117a4b4c9990d160dfc3e48515069a15042a28479091e122424a87d70fb61c7c21682d513461b8c11c87670ea214dc0f387f912d217ea4d1ca2b0ea12666174883709121f5c2a085490a2a0df41fc8999080610143ef852b0f920b543c0851309121b043de89a30e3e090411e823712061b8c3c7876700b20e2c500853504ee1f94104868f09a6180c2bf8811146d268e16a848114562254371823f04721e3c3b381e70ff214d413b85fb100e199410a857f029a268a4ccc4890a8214ac3e485490f0220dc3eb87d113322bbc26c87df15e61c7c51586e3047e2bc2579c23d15e3164c3c74aef906e1f5c24485490fa2299457884a715e61c7c11e817f0f1e) (ReplayFast.packedGroup 6 0x1c445518adb945628a2108c0ad042205d21dcc451004e029c27f8501106e0ba454780331546080c1c586030c86174440883b7015a02441bf851b06ae2a9455689d7077214dc3e74aad8fb614dc3b34aa590c212fc266825303f92a8e3af85370f8d0726228823503921e1c38787b50a02114411a87870406180c40885d10416009c41b82e90892231c57b841312b907262a0845109fe14040e487170406180c408848f14d71c6c2dac38b14d507262a08451004e12240e4848f0b6a16541748449155d16d617485950f861126201837b0702146c111828a8393150424480270a0220b40e482030c0618044088801014611241db8af68893156423c84fd10c2129c27384bb0b0e102422489548393150423c8451004e13f428087c90f561abc3e287c700662c0410086d9094e180c30081c90386070443085dd10021cbc1db826104ae2b6c22586fb01720c7c08080d901f216d24abc7c90fd31cbc13086fa8f5b14043d64451814e11441c887e90e22255c387871d046a294629b870a94531f5429b876292af1c441a98027014e0ba4345837b006602442018a1b0fd2082c4ae838d12ae172c05649b587be0cea4aec789046a1d823f4c3910552029c3f4823715d51fa62a084790fd2009c28085950e220ba41a9868b06f6024420187190066080436c8603055e174405449578a021ffa3f4c0a70fd2114611b84508fd30e443f448d98216140410086030ba22aa2462c48108f61c7209cc36b08a604e4290843900120bac16648a384461a2a3f4c163004e0aa405382430fd2156438882e90e871d0c34582230b111fb6048868a8fd30e4405147c19142136411084748e8715042ac84d709ce15dc56083e907da2a8a228c391041d0ee65478760841f150424682e914b907c63f4837a804f058c28081f10e72009c3e983b90e420804107860108a216a43b482350f22070c46c847911910ee611b87690a6e1f7424688c8841f058c15280270fa6140410086030c022044400820f0f9628ac3ec8af7076e26fa107c2a509fa1fb41cd83df094e150423c8449137e1f62013c163004e1f7c2288769046a16543c8402782c607c439c87bf0f4e1b0c27f8501004e08dc11e87690f2214dc08587dd091a15041c283910f96080c3218a170bf6180c3f383c3078e0ee401780eb0ba2186438285ab008309641078095012602e44ae82b0804f058c15281f10e721efc3d384ff0a021c8410086030c02174440885f50e861f2c1c48643063a22644b78109076e1c142bb825f04b2129c3c880b90386042c01380408e8714040b187210402180440082a509fa1f043ec84810e8615dc1f68a510e091f060b188a30f2208d43b485370f821f72451c50102c6080430185d1118907c60b184ff0a0207c411b87690a6e1f742468541070a0e443e582030c0605044088a6b0fb107c60b181f1046a1da412e845182c614dc3ee845109122322228c1630fbe14dc3ee84ff0fa628644da87ca83e3058c390879103e2228c464845102c6232423c83950a361e442808a290fb2255c1f08705141204041bf8033012223b2451c163054a2a943ef41f182c61e4405382430e42140445187df03e21c1408085950fa623241ca848f14121f6401988ed1456024434587ca83e3058c3c88aad119207c4228c7cb091e28ac3ec41f188f20e5436283e106a61db40f8852508a2255c3ec4aad82c62a962ca87d2809b013456e4aa3809a2a92052c04d014907f602681fc93c3013455648fb809a23ea433c04d10cd0446026811083a701340e94009809a0022005c04d0015245e026891680db01340364911809a2442444c04d11110a5e0268296926f013449b41d5809a07522d2c04d0b490a2602682888477013411d4059809a01623f1c04d0fc5228e0b187910e42140445187dd04ae098438282030c06174440889e10fa62a8c3ec8b01094e1fb44f187ca9547058c2678af50fda0edc57b87ca93c3058c462c0a715f5228e0b182610e0a04043958501070a00cc0ff47bd8eae14dc3c6466f8dda14dc38043798716231219ec25f01150cee1b8886505c9058e29a816306761d9c293833c867714d40b1833b072a1ef219ec1630a6a14cc3b2866f0e16294c29a816306760e543b0866f0e1608f42c9875682c714cc0b1833b0cde1c741c284ff0a0221dc19e416386760e5419d89e1046e12340b18aa30a2e0de44514aa3954627864f0866f15f1278629389e1154708dc52949e18a4e19bc38c84891326164c387433b8cde14d4299833b0eca1c2c2468aa313c21d5c582c8b50b221d9a551c53506761d845518afd8b1e1d9a551c535067614cc3b2866f0e16123443d433b8cde14cc19d871d154308dc479433b954219bc19d8aa295ef13fc1c5836095bf01ac038818495471c5c1c584ff0a0220dc4cf4aa1846e292e2468548867719bc29a85330a56292c295866f0a662a8438e849506752a86295871094971d943858a0b891a150238ac2371285019e24684850e35011605680b101ba019c022466f8e2a19bc29a85330a56282c1c88a2f140e1d92517c52b1369282e29585330f1a26d61c8871092af0e441a9852b121f13f42808371059e214a448c23507611f061c888368f73097c3ed47b594561e2a38ac66f0a6613fc28087b50f1a1e1c3dc8385072a1e24515878b10861c543c747b99456)))) (q (q (ReplayFast.packedGroup 6 0x280c3fd8788928f0e544a348db8a22145c51c416386f21ed40b187910b2a236a3dac08305d2019c05387b51406255c0338083128e2a843de49578f6a020c1748067004e14ac29485270a2a029c27f87d70f1e1f24501837f0b6a1f4404886450b5e16aa3dac0670106058c3ee853715421da2033c083004e145403382e90f6a23461ca8a328f6b2344013852b0a52251c3da870e928f165425f4945803e008c1bf490d9222162c2c4840b11b3137402c48d1804e14ac2948527146d0fde1ca840305d20dea041c083091a009c29585270a22144c0b184ff11a20e541fb88d9159e1f2c3e98a190ed1236656787de91a32344525808291a3020c24680270a7a21dc26c817b14c912fe013852b0a5212fa1bcc0270a5614a429384ff0a021f5c1bc87c890ef009c295852902c613fc28087d906f21f2a3d6c5110a2e29ba041c083004e14442898067091213644808acd0a91020e013852b0a5214440b18083042213644a2417994561cca041c0270a7614f429585290a22058c05382430422136404140e5804e14ac2948ab281072994110858880cf009c295852902c60842013c163004e151404180e500ce236c1c8867b0f121f3c29b876102f229c425f40e581ca019c04180270a8a0e144a187ad0ff620cc421c80502f30a4c434851d0452089c1bb858d036e05e2419caad10862a8a3fdc78f10861e1a3d6c1630fbe210c3e5466f803e1eb2072c027100a1fec4198163054a019c0138545070a039412f8869154619bc1e3890c90d30a4c2c58377045208b40fa8a1102d11fee04180270a8a0e14280870f12861fec3c34833804e15141c28943100a058c3e585010e421fee019890d082623423d6c02104591bd631e884f0b69084639080af815e1f62041c0270a8a08441c88083072a12fe27f850110ee121e3e185b50f9911463e6863d0f9d0d663e183e70df50846108802710090b06134858a8423009c2a283850a86020c072859509fe1404530810b08f2140401988d10f5a2bd44ab413f876e2baa072c027106502be51587ca8107009c1d84067804e1e92020c0e5015d009e27f850100ce08dc10882030c06204425f8067046e084427f85010406180c408804113ae009c46487610a6e16d43e782c10f99010628082110406180c4088067046e13fc25f8067046e010428082110406180c4088451004e13fc2a083850c860edc46486f50ec2218429b85b50f9e1f3421b897f02f604fc243835906ea020a020c5010422080c301881100ce08dc27f8041097f124c24685b5145101060338237004e08f4280821109fe0e2432183b700820ba455688610f7a13fc28082030c0620444b7866f04b215642e885ab012216d451484bf099a07f4066c4090ff501062288067004e08f42808211040613fc301881112de0e2432183b700821e3c378855910c216d43c5897f099a252c0bd813f08120d5c06683b48083019c11b80270a02084410184ff0c0620444b783890c860edc44c831d135217444c485ab0216285c16080410b6a1f5a020c50104061f9c30c8603102217ec07584ff10c213242da802f0f661d8c39980410dfd0b0621b817b0391020e2ac84cd0582002404183b48423019c11e823708a21e1c551848d11921f0c10884598b2a1f22108c45100ce08dc551848d0a82009c2ac84d90d4a2a1c2c381d3159e1024193843d0cf9019e22880a709fe140403383850a7e116412182110e2e23243218719078a2bca108c45900ce0e1427f850111b2084410186031022268c434894708aa2b6a4d1c21111b2019c29f8aae928f084428082030c06204427f88d9014e1164121802702c625bc4d1855904be251a108c8d908b2019c1c284510ebe1f143fc86030c0217442d480330902084246cc0a708b2090c033853f070a114401384ff0a022ad4551864311920edc46c8aad078a2a963e785370ec123662ac88d908122a9255ac437014e116412180670a7e009c4cfc4d9121211c414a896a91b3156436cc2b30b151166033838508a213fc28084590db2267c38b46d988b208d422886d90f6b1ed43c346d988b2019c29f86d911b21654557c8c9155d236622888c907711b6636c845900ce0e5455a88d9155d2bde30185d115752bae2538860956b0e1422887c50f8e1f2423e80330f5a2bd43f446d988b2114427f85010db2298638b83790e351b6636c8067070a13fc280864308b211440538a61078a0e5455a4add8b0e163428c822108e1298636c806708b214fc01387c109b2268c1ba88388db308d403384510f0e1b641ca83b88db31144033853f004e1f242ac8a6088b308d4033853f070a11440b184ff0a02116438787170c8623241db87190b2a287438f445995ba08d4033853f070a11440b184ff0a0211643c382030c86232430183b70f12204450e88690f1d116629f838509fe140457b864315d60f141ca87cf08fe00cc57a8731098a116436c4aeb8a022bdc10186030ba213fc1c2802715762bac37a4af78a7e0e1422887c711921f0c019847f0f5a2bd42ca895688b306ec27c833f08fe140410086030c0218a42d482ff08b205d257ac1c30db12bae2ac8aaa95bb10dc033853f004e1364238822112110ee62ca87c283931364238406788a213fc280854103920ee438b870b040614dc301871d102216d403343b9814e072412184510772) (q (ReplayFast.packedGroup 6 0x267e1f78ad892fb131c4a8493b84aa1dd2194c32911ed246e3fe87729217196c3fa88e691ef0b8c49948ad8b1e1e3a427c5910fa1210e4e489e68fe716543ed47bd8a5e26d23d6c4b90ce904fe09f858a89ff0fa41bc446b8376246a1bcc00b115908ce2b08563001506de205858c827f102c02c4125868e078427c4067824a045402c402780ce009c09f84ff0f5a08fc57c80670f5a0e640db40b7847e0ec204dc0b70136075415e41b78f5a08fc013813f09fe181c51e85450a92145c2888529036e28a45518aa5155a0f145378641092a20042358378836f0a4c565823310aa089c04d81b700b2049443382bc8f5b009c09f84ff0fe60a4c11a87ad0cf6144414547ad804e04fc3f9823509fe1b743de87ad10851ef6013813f0fe608d44a186db147a15142a486e30a520f1436f8a6f0c8212544008a0c89ff13fc49d88f7073225f42a2413f827e08fc55a450185aa214209fc90b0f7a009c36f813f12861b6c280848d15ea1b22280c5430a92144c2888ace827f1224013813f0dc6242c11e86c90dbe14042958af50db514062a088c907221b7436d83c5109e11aa09fc027121608f436486df0f7a120409f8501155e1b6a280c53f046a297423382b311f504fe2408527004e140443d838507221b6c16a813f0405242e3de8485086e20ac41b8ae9047a267a3dec02712160e541cc86dd0dca1ef4555c58f0dc5283623586c8909f213c537490b804e13fc54047bd804e13fc3a1c489144d13fe11f8235147111be2c3837508dd027e2b184090b0d019e033809f004e1d0c27f87bd0fe609041cc8a3d155a0ba45068b048fe71b3c29b86e089ff1d0c013848d09fe22ec36944ff8e86123404f87f309fe22ee1208a5889ff123401386df09fe1b8c2ca86dd08062324288890a89ff009c246887b070a0e4436d82d509fd22b600486768fe71d0c24680270a5222ec46486dd14c2027c3a18837086e12342ac8ace89ff13fc28087f28e87019c04f8743073222b43de82e915ba2ab457d8a29118a2aac16a8aa3073a2c162ca8aa495f714a44164add85d20e6451e887b08f2123c5148aab05aa2a8c498c0b30d1522b60338743073222b43878489117615043c5852b09022abc3c348ad813e019c3a1839912622b7438f84d90912150428888ad11192b763a1839911762b7426c84890a82144429588ad0f861f3457ac2d509022aaa56ec9310e862b6e1cc85950145295e004800b0c6924c652b8743804e1b3c12185370e861b8247dc5590b111d0e01386d3091224c2038c4f100e213ca033c067046e2b6c1cc88fb0e852b6e11b894314e6009c36986df0db624c423c8aae9263009c51385490dc60e5456d44fd80b22444498413f89fe13f43018601102220041af813f088d019e04f806715ba2bd457cc2e914192bd61ca82e908912b761ca840309b2122456e854895d70edc21445a3874228f2033c09f004e168c0338af50da5019e0338aeb15eb0ba43a1c399047218cc28a854480cf009c52a86c90dc2019c36f847d15560ba416a86db072229542ac85270af21d0c51e406780ce295611c8a5480cf15e40138af3070a0e4403386da95e7149c41645a3804e168c3698239156b0e6454045a38912168a425c23911a5168e2d1884b15d608e452c484b804e140429385430a8208e41c886c90dbe212c36d45a3813e14a455a8aeb0472168a575c0270dc6009c56dc5950db92ad621b85290ab22b3c2a04aaf85aa2aae27e850110a529862ca86e2813f027c47b802714720e645308241149529be27f82d5070e0d7a530c8f714c21c843b48489155614a429587d90f9618142354a6191ee29bc530853509122c12425c84b08d52aae47b8a6f1192298247bc8f70a6614d43b24a6f8f2214d43ab4a6194c21f4c2448a6f0a4e2842537c02714720e642a04a618a6a29462c9876094731b9429a86ce92fb14544be4a33846e275e1ca88f291f7152443bc48d05d111ae27e848112c9027e04f88fb08d621dc1d085490a8a14541d089a9891225f6174863283ef07dc0cc4877804e21da47dc46b004e08e443bc6e50da61644371446b813e149c33d809f004e13f42808239127622d423c84850dbe21dc10086db0c020b544be409f9352275c2358399013e0ba447d4a118b2a1f7a235c39908d6145c2a2446b8732027c45c854908d623ea4d4c027047226a24fdc2d510a5275e01389a98dca1b4c1c9c5930db907de1c9846b03ee22e249dc6e50a661b8226fc4d90916137a026c3d30099137e49d88ac88ef137c21e8476934709244abc0e10f61251e2ca8760921f0a640f9822e90471804400844c809b0f741c7804d00120b244114883871e0b843b6487787be14bc1a9838f121d058e29683e302c520ce1e786428ff70024005800c8fef13140a1c00b02850b8617082eb0012002c16347b584b61cd2396c0090016194225fc53107d2058e266886081cb07cc441408388060d4c1c783df06fa108c03c872c80cf13fc28081951555009e04180a710ee03941748a0300ce039411e88770106009c2958527097e058c1c287ad1065058e03380e5047a152424a80e590ee020c013851505d223440b180e486f3294438e416386f213fc28089fb004e019c041852b0a52145c38b8aa30f8a08d41c687f680cf020c013852b0a4e029c03382e90f6a0e141bc8163128e) (ReplayFast.packedGroup 6 0x25c41f874d0a4e043405c82710aa61d143a08569061a269418186ea861b00cc0e1898b0bce1fd432d899086070b54240803307160aa406889e304c617242e585cf032603ac3fa865b0b7e0d8c1d18a9f060214341818499048d043616a84810716157c12c86eb13c6172c3fa865b06ce21b454f4097850220fc293850f0f0a17cc1d088c30e56103c2e386bb0f6e1e7c3ea876509020b543fc889504ee079c42885fb0c0618043f38509086210bc40380eb102216a44008619140a0c342278153021a025c39a410d85aa070c4c584b1056200c406e810d078218ba2e3c81708fe171c3b145f38502143c3c28281107e1b7c24082d504121804400844b085a1b841ca872a8a1f0a0441f85270d9a0e84416883f05020e84395874f050217cc3a6847f02ae0b54216818d0e46095c05c850f03c517ce29388c30e75063621681c30e8e22c204bc2570172091c124818d01c201d42f985c5012d0f061e0836490b30f5437c484f872a20da41fc5910c960a023d8c47f055f00cc104898f0c020abc4a4475d8b221d42325c40f0eb906c618581b08bab095439a45c7885a0b5443a459f8a121172009c03d0052004c4bd449b87c615da064c3a706a20322140c57905520d6c1404017802e171a243c5950ea11046247874c87f7167c31643d18386262a140c0bf018b164c3a540bf817e1e2406288ac84ff06a422e40c5818a10fc05f87890da61e1c1c4827f0e1e149c53d82090eae180c13e88110ed6157c4da8b09092a149c3c4836711ba0b3c3c58885137e24cc2298969064a10e40c0834b15c613ca13fc0bf018a10fc3c487870da60e24353878307a21bc412c876b03d209f413f8281040a180c2e881090b5a17141fd841315510fee56e809912c10f461c483c7031317f42e585b081ab0fbc1ed894a818b02fc3c3843f0da61e241c4877f0f0608242fd860301d619942e888111132031420983c7082202ac37882590ed6154c0f48897049215fc24d80e100ea2c1a062c43f0da6082430188110bf6201c293878907121dfc3c1836106ce143416782d7018a0b54387878b110a125453d893308a625a43ab878d0a321ab410a815b02b226fc424832500b60d2a062c2090c0620441c4836705ae0d84282850d113217442fd80eb100e1dfc3c1810911be263c01986f101fa02b44e282590f6209243b540c18baa16e205fc0bf0b26213a05fc85b0a4e10fc2c986dd0f2e1acc06a826104ae132437e89730eea1ff42a9827103d217ec30187e7100e03ac33285d10c32225c12482b1017e031406081bb03121c6424a8a7b09e61d8426982150afe04c41fd864d0a82166c1c28ab883131b744c687fc81ab1b74293873103121bf44b98263048a157c06a82770ec229ec0dfc98f0e31035629383a50e32125453d876103ce1ab43fc85fb0fce201c30c8541042a0ac40df83850ff218044008603102217742e880950126079c35987970f5e07fc55c802f109216f40ac81330bae1f3c19487cd090e0b541a7844d0192065c06a4329937e0ca449943a5838620fc15841898dba1acc3cb87af01a209641d287750ffa154c13881e90bf6180c3f3880701d617444088619112e09240c4818707a21d84356827b15e60e143258107109216f416b85d7018e0d8a325c859157226621e8c5690d661ebc2938a7b15e61c641c281c3135a0ac407d85a10b7a192c2eb80c7063a0d82063c34f06a2031a1d2c0d104b21dd413885530dba1f3410486011002180c40885fb01d6149c1d28a2b0e310e960f487cd0f2e1ebc53d87610d5a121c16a8509069e11342588842863b0c741d283d085b70b6c1b34a1187de0f6c1bc485b8b261f0a0f5c1eb15b90afe16182bf06c61e4a3ccc24110b510fe21f87d30f3228443c84799887e1d4c52a843f0f221f4c3cc8b0f0a4e0e7c3b487210e56150457d87dd05d211e43ec87ed07651e6621f8a550ed21f2c1cc87990482216c2a48a4b0fb211e43ee8ae785aa2b9a3ccc76903ce1f4c58882610e0a080c301881115f61e62588c7210ed21e4439c8b1115f61f62588c1e7040218042d481c311621cac3ee4b0f84822722586c031003110fe5868789087e213a2a5c54b0a5e284c345885b01e6103418483d705cb0b943b64b0d887e164c4564b07818e17644b1454b90ee152a21fc43f149f09044da481b85be081440d83668afb1cac33987ce887f10fc2be87d10b221e222bec43f0f121c6452a876104ee0e6439587cf0ce61d2a287ca4f0c1110fe287852b0b261c3c52a875707320d4c39f854108f2122424782e90f1a1e2c49e83b283f310fc0fc89e686070c6c181450f873229542c987570e1e1e1c583858f0f1e1cfc0f385270e5615043c68479091e1e2c174842d07660b5457c80910896199c1bf880112820d342be850e96130f1c12c86f0960f164c456859314aa0e64395878d0e7e1c3c3398756960b095c3744af9870e242a426c84d0c112bd6395874e95bb0d44321494182ae2502565c15703c512de3fc874886070c0c25b4ab585aa1cca557c551146929561cc8a550fa61e4411c859515ae15121fec643069e0ff252acaaf0f1229544274aaf8b2629544564aad84721512537c5fb0ff928a612b8722941b10b423e89ee93cf157c2978524939316543ef89b5892a289a195c42d05aa0cac22541b38b26284209dc1b30275))) (q (ReplayFast.packedGroup 6 0x2bc3a847bd85161d2a3bdc28b0fa1168e13480af0b461ef43bd4817878e035a3dec0af07ca09a439e85890a961d443a584d90e1200cc3a7847f04b228a437581c311be25242e7477b84d202bc2d183e5055202e42c585890812102c26e84d7014e1d4434f874b12a20164263834704b212843758709048625e41d8874c8b470a2c1f2c5590aca1dea057c38b00ee0f943a985950fa602bc2bdc39500ee0d6c3c28aa1042102be03b83e50ea616543e9835b0ed209cc13a81e70ff2180c30085d1102220043c282ad03fe02ac04880af0f0a1f641ca86c50e421254464851506fa0ffc20281d30a4a2b6424b802f119e0efc1e689ce8a4b0d1427c84a70a170b5452d85b487cb1494285859504d20f942a58719055a263a0edc34703b622522b3c48f0219152e24a823714f614ce46d85488a4b235c285c4a504d2146c288846788062324468858d08ce0ba210dc0df0435118e244890087cb029c13483e504d6251c1458511086b143c24343e587ca251c13a8273017215941348595055a162c2c4874b0d6a134c26e84d90f9e102c02c805b0716003e3fc86030ba217ec40481e7004e07fc055820d01260bcc2848435001e1b52179c46305e61172252c269051512860e9849509f10f9613480b9074f15941454303880616341d384d9003e0c0a1d3c34507ca0e9a243c395151d0f0623e8a0d1462198a1d3c58d084a13743f143038806146c51042d38b16162420388d8832312940c842c58e0a1bf408f870083f707ec162844a859315741ea89be83f70efc4e841f9800619da0fbc215042e056c0ac88488263142c22640db890e1d2a05fc03303f501de18181f7014e15e42938077017e0e4406d854b046e083a06dc3910a4e19ec11b885a817f01dc18182a90af614d404b83c1017d0316080868c80ef01dc18180c507222bca062c07705521e140988097004e031203bc1f7060601dc44280a7072a1c24013809701b61c5a03bc30303ee029c2bc82a900ee07e41c889430e56090c17482e483f301dc0fb8593021904c63a48027017d04363e687c314561d2a03bc30303ee029c1ca88b50e5611e4164809701b607dc0fc83030066043405c85530f8a1d2435787ab0f8e1ff40f4842d1606168c2fd860101d616a44008897049205d4225849900ee0e9c09882d28593009c2998af4821b00cc2938259021a009c04b87c50df604040fd8566821b1d34086874881b70d4c4cd83df067623a406d814701150aae1cd882c84ef09644b940bf8af202fc3a44271890226143fe41fb838612844c541f9860607dc053857904e209dc05c82ab0f7a15ec1a9852515160ba421b81f913ce07ec16447bd83ee0c0c13880b90556029c2bc82a90f7a0e44292824314f217ce1748a8a8a4b0d4c1c8855f03e6279c21b82e90a4a0f7c2f947bd8abe1ef4013853306521d3a3dec0970af20aa43a48785017d0aae2af82770af20aac2bd839106a61ef42a5823714a115ee2bc82a90af6009c05f8097102e08dc3af463994f61d7a2bdc73b08cb08dc4da42ab814e15e4154857b0556119404b87490f8a1c5c31bc481130d11962af839106a61ef429389430a82090c0f982e513ce1194174456784ae1cba254c4a9089902061c18081076912ce25984ab0c6d0d0e2db863906850c0e2c88303115914961a9894503e614a4174868b142625c403c83ab0ace1db4292843b058d258615482668d370e6c52e45f386a622a434d85f292830fe45094931804e02fa46bc5950e9522b62c987d091372bdc1044895899613e2442c5930e310c26295839b0e210b96295839106a6284c4b8830907560b92436c1e90171168e2a98630888f14ac1cc882c8727090451e41f78726111c0fb83990b451d760158b0c8b47009c2bc82a9087e14ac2d141f7855215e40fb843f0a560e642d1c50f1262250a0fbc5330a6a1d3c0fb873a888f0e4c2238027012e0aa42bc83990b461d7c21f85910f921d7457687168ebb09dc01380970ff217ec40389250e561f1a2d1c027012e15e4154843f0472168c2c887c8888f111c3a443938eba0e4c364886d0d99220e295854090db009c04b86db0a562a4242dc353116a21dc50d43938d9a1d742c886e30726009c04b86db0a56150423c882d004e025c36d852b07be216c39586e090b71b7c2168a7d0a3615dc253883f90e626023aec6cd004e025c36d839b072516ee21685bb116d111e04b85350a661d74366873b0e9e08e43a140e1895a111a03ac0e100ea005a418c0d1011d17a62f483fa859b002c1664817872a28f216ec2dd06cd1ab612c8b04865711ec195467f8b26272216cc5370cfd07de11c81f680270b640094631804e28d219dc52f0675152e1c8854a858b0b14318468d804e20c233fc47d128117ce29888828bc3009c57243b388fe0eca242c48512fd172601386ac8b8f009c3464397804e19fa04ec3970139151e22085468b7f13042f0450f872a2822218c3b706c90fee08080aa850314141fd4181830213e204bc281107e025c1e0c49511690e8e12086cc8607164432542af85aa226a04bc2810f0a025c140883f0e360abc38482090c061804408880107160b5445a847911ad0abe04b8281107e149c36488c30e160e8438d872b0e3a10b446282d510a21c2204bc097050220fc18182af08f222d2186c033071629fa181c2810f0a) (q (ReplayFast.packedGroup 6 0x58c4c482bf076e190c316834f0492255c2d580ab0f5e098439880fb020e061a0b1c38b04b2098405c87fd0c0620442e885fb01d607a4105800f00ee287453d8ab1021616ac44c8957049214141b18ab5074a29aa089c11301960204060835b14f61b9c51589b30dfe16940b1826f891e18420c3c1e904de091c12481870b7a175c32480c7063a190a089c113018109be2aa85570501044e201883907ce218424e885b04ee000c0028aa705d5032e04080270182003c03b80cb0de61bdc37681e70ff217ec300880710020e5c0a6826f03221bf43808029142d032e06080cb055201dc0ca811307b60fbc12c81fd09ae12ec16242db87860b6a065c0cb01810b2604885e0819701dc0ca82a904b2218442d84bb03fa027c1ab8409076a13742c580cb0545044e1f380bf90c2096442d84bb017e07f40898401156e20e40dc82a2855b079c0f48754817f0f9c430825910b612ec0fe8401104220e2040c081055a1d2c1c4810b0dd60304007885b14f6269c38481c30562186c32a82c9076e0f6c4a889d507f2105419f88ab091e02fc3a642c994f61c240078861017e26da040c0c10dd6216c1568077032a0aa412c808107b615d40fe84d7058b27542c480f50fe20a8c0d7834b09e9020603b8195014e218425d8951013e1364174835708120202156c0c10dd60f9c430869f10b612ec4a88401107209de26e84e90fc61092139c4bb12a909be2078195058a100c4ea826f0dfe18f4253857707c62162137c16305921be2060c0c10ea2192c3e8826d0ece29ec544871e84db1f4401387a30f76003c0f387f9142e17ec4038397029a064401487da81830304136835b0b2a09bc53d87190ace15042a1810d121208840c8426f8b2a29ec38c87cf0f62235a136c0c1019f143c067422989121f042a140cf8cf60e5422440c18182033c10dc00f128e16543a587f90bf6201c1cb814d03231c4424484d908ea11c41ba87a8819f0aa406741618cf62a5c12140cf8a1e2a4c24a84d908c62a1c4508a690fca14640b088890d4a0a8a060c00f019e251c1c585950e962a943e787970f5e1acc0f385c90ff2025404985fb0c06201c314881100520e5c0ff815902b6041c36a82d70181033e17480a7090d03061b383cd06860c0422b82f8815f1fe40f385fb03fe201c014c02f005207da04cc711091213645668a8c80eb22dc4ff895e80cb03ec4f2403f81220fea007c03f001e01dc0578ad6807f003c03b803f015e1f7c1ad875300ca29ec260821080cb01d41c4810b00ee09a400780af0fbe065401f8753041615dc1db85fd0b9616ac058821b012201943be81f304b208a4382823713c61c82032c1eb0132171432685fd0ca609b40f483fd00c901d603b800f007e1d4c2bd87d280bb16bc05881010b5e177c1fd80d701b2017403a403f801e01dc05787df0a4e01dc0078769015e1f7c135803f0ea6079c3e98389021609d413987f9142e180c30085dd1022200406084a70982142c3ec40c18efa06543df86c30aee09641db87050c86035c06c80c900ba030201fc077001e1da4135877d04ea09cc15480af0fbe029c12c870502021d4c0f382030c0618042ee8801119219ec1ca82431416124c3ee87d9071618f40ff84a704b21c140ca857704ae0edc1f183d50e72190c06c8ad9069e00fc02e8497139d003e1568411019e02e43fe86030caa17440f4826f04da003c105807704d20f940ca858b07f2149c0c88389142e16ac03283b710c209a447d849d094e02e40f485270812255413b80090016217c2a586511602184a13bc2770f4101960f58415065e019400b4277855206fe0c9885b04c506461c58077032a0a2c05c87fd0c061744058854b00661c62067c26908220f9400781bf071201dc0ca858b0816102429381f304ae096447d885f0a96137426b85a3098e15dc1db85fd0b9616ac048890f032205a41268007019d06fe03b826907ca0654208800f04ee0a2c2a581be801f10441f2807704d206542c588fb001e02e413587fd0c060a2c204840b0ba2221408586a30a4e137426b805903fa0d1c26388c70865003e20883e5071601dc13481950b160fe447d8277001e1a8c145840908161d8412c86ed078e17f42e58653082a0cfc26b8675098e16c4219c4a10e1509de1458276801f104413a827307ca0e2c03b819504d20a2c00742f390ca13343bb400f84d2162c13488fb09ae217c3fc86030ba202ac106809303ce07fc01385fb100e22cc32a88110bba202412283f909a6102412c800f11320bcc1e3896f102e1054064832f00ca0302179c0270df21bdc1798700801f079c0ff87cf005e003a02bc26b00ad0f9621980af0a361444134846702160f92233c4670fa10f960578269082210cc1f2826b0ece1ff430185d10d7d1dee20188f48d7f152c463871e886702bc2198767082209a43bd810b0a96263c38f4433815e09a43bd838908221fe430185d104d202bc3bd85ab041a024c0f38a17021620442fd88090f761afc0138899093e162420484d309ae13644e187db05e72ae418c843305e522163ba826b0ec1216e26383ef10c1168e17588848823216c2d1826900ee0654145874b04d61cec34f8245015e0aa4486858b0b12102426b8951068e131c024869f0f021284430870907de1bac13189790822076a1b0c34f06c1221600482cc90b7) (ReplayFast.packedGroup 6 0x17ca009c0cf0a4e015c007802f0026041c39740138a4e003c00981070ebd026643d84bf0ab215e4260885d158204e2009c0a700260e4443d88771515004e154800f0156103c29381010ab21eac3c98749092a150c04c838d004e079c3e382e9018a1f143fc842d08f6004a062c57910ba044c1d683af07560e0c1348091018902ae29381070ab202943e1402f8a4e003c08386fa802717ec301801303fe214440388090ba200bc17681f7015608343f74163812217220aec3910f85033e4b08057801e015c06784650e2e0fb442e814a82b32b54021871c819f015c0ac871f111a003c38b852b019d056602b871502b1056e1f583d90ff5056602b800f0f9204ce0078a330771015e00780c10ab2149c02b872f07da15dc08f85690a8d015e00780c10ab215a406880570ebe134409940578182015c2ac83ed0267217408fc391017f0d4c19d4057801e03042ac85270f561e4c38b8749004e079c05f810b00ae1fe42fd86030fce201c2e886190562071c04c8a910f8e0e1455c81f6817f003c293855901a20aa41ac80bf0f850306060800f0b2a1f2408f871e81f312bc56a40db871e27f2060c00f0552029c07c800f0266003c06d80c10a22125446441338f86047e2958107892a238a060c0c1001e1d2401381e7092a129410085fb100e085c10a8091029a100c46484df007d03e638b87190486173206dc75f0ec2030624a852b1475018e0af829f045d00a6275842080230d5c204837c801f01dc00880630fa6042c00780290e421d4c2ca83a50fbe1ce412b80330efa07a450b402980ee004403187d3005208dc33f40638052004403b857b0ea500a603b80110f4e1efc361800f06b61da43a980270ff2079c2e485fb0c0618043f38095100e20444008619072e03043e9810b0b2a285c15887df00c605bc0d081950b5a16840e585e300521f740ae832902661f6446e82d50952258a060c01100ee1d4c1ad87850422004403b800f0ed21d4c2e4809106b6030428a88f5080a0ffc1ca837f0f0a1f643fc85fb100e0e5c0a686011002180c408849505d21b140e9870d0a4a2b62060c7851192125410840af8d6203ea032ca2b0e15018629385290fad017629387668023017400885110a261e04293852901461f5c29c8acf05aa1f6c216847b10e901760088511001e01742948061015e03042c585950e961e5c3d787cf004e10b401f80910b921d8414c80db017212b42b587fd03d22abc2fd8603069e0d4407585d10716003c1fd80650155030605780110a52018420585950e961ad43e780c10ec2036c25384af0e6224dc55884950a96161427940db81b620fc38c40db8a960a640c380b8818300442948061015e16543e7874b0d661ebc3cb838b0ff2180440085fb100e079c2168027001e030408381f705be206c2b6844c8183003c3fc85fb100e0e5c0ad87e70c32180440086730b9202540f3842d004e07fc158806303ee072c16f84af089902be2b480110a22144c007848909b211c42378589029a152411080db128e02063fc86ab072d01862ca87cc80bb004428a8511023e0fda01fc5151441004601f8011008712241148711032213642a1837504421632008c03f0416058c0408101001e29ec1c580af078e165406080110562185c30c85fd0576278c3844011878e040402e85db0fea17f406c83670d3a1d14384806100220c840e181c100861c8c2d9825701f101762e583fb0122194c33381bb078e0ba403b810106b6278c38987090e3a009c0ac81810e3610b447088c500b9060650e84c109f20cfc19284150c220fe428f41598e260f1c0808479091e1c6c216805d11c103061e3875103121c7a057c74b061a1c6201fc03f02c601dc10d80af032a02662448711032213643a1809902fe027c23783270a4210f42d140af82c609b406d403f82c6020408082a9014e00fc12183b1015e1c744c7874e815f0e2c05787090e9625e43a6403f85d2058c1c580810496030401f80af0faa1f3c3b280b195062382057c0270202003c05783c70bfa185c33385cb05620fec0588ab9005e05643ad8763085a238423d805d834a01743224159878e17f430487f903ce0e5c301864302b2056c40882c3109223843d940af804e1e5c3d780af0ec100fe03b8495100a058c1c5808101a20d6c50e8113076e10241ab85fd0706172c01f40c180ee092c24a880502da0ba40b1838b01020404068800f06b61a743a2874f0e761d2c29b83c70182044c3a6842d11c211ec31d86450c82202430e85af0bbe200415883fb0162036431e81a5012a00bc0cb81ca822728741f884c1064a0602060c40906ae03041c1896f0122044a125c1630716020406d824b04db058c13687668497009c080800f079e16544a385fd0f2e1ebc3e781e70c1200a40ff4187900618f20b1c0cf014e10d207cc0b901f216da089c81d07f503ee48882d2814b0a2c20188390372275408f80cb014a0a8c07882e90706148c1ab85a2814b032c20189d505160a7405283d506ae092c1da40cb898e126a060c00f069a14341c180910bd1020604080c10196044c07d86fd12e6003c1c4820b00ee065453d86e7074a1ba426486ad0aee1bbc1db87fd03d217f432185fb0b9614141a780eb134616aa07dc0c101960964089808101721ff430188110ba217ec07581e9041615a4007835b0716))))) (q (q (q (ReplayFast.packedGroup 6 0x1fca015c74f00ee1f7410d87c7039a1c741078701020a065c370880f0eca0e7c46282e90f6e1e7c35d802b0e6a08a43f9402b8ff21f9c30c8601100217d42d486030bba04140e180cf094605dc0b982b1006200ac0d48275003218bc1de80c301ad08a63a782570d160b243bc421b801e1b8410d81870ec9086e10d87d50e9e083c05887008437003c370821187322bea107c7f3041e08443e3800f0dc20e6443d420f84221f1c10787790e9e123c24a87d50e3a0e1c4b687fc8423022403b87dd039a1c743a7820f0ef21b841c6803303d2042c0ff41cd82da23ac0e6420f84b21fca0efc04b00a604ba0ebc5630ac21cb20e9c07701821f720e6c0c10dc1072e4498ad28037040c4cb40178036055c00b41a1804e0d5c1bd88a9081210fa0a5c14b1419066611f8a630c0e06641d887c483331d2411f81870331026e11f866f0a92026c4f9419d8912136427141998e2e1d7c1cc85490a8a122428a87c705d224f41d94191847e29620c4c7c70e86060e2c787c882f7245c15e41338266052e25785d28277163c3e541398ac22b1c2c4404d8a56100c145876d0ac20132072c56109c10356175800b00120b1c1658370819f12c40ce8321089d026600780a701821f2c0678720811b070c043c03304e102061cc88b90a4618ca03fc81106cd01f621682d509021d1c457407b8a4e123c04c407988062752039c55110e1018e0438188808b021c022878b091e14a40318afb0176150a031c0630eae06643c48787070e01143c58529076201cc387873f011a023c0c4807f00f21fe430187e710221a1403d838305d205ec0c8407b8f0e14a4205840900f61e3c2df885b01a901ee35481d3091e14a41e283670c5a0b3c2b784a70942114c279843909ba252c1a3805880e701143c5806302da123c294814a80c706643c48787070e01143c585290f06082c53983b10e1e1cfc11c81890da60234021803300e601e403d878d027611fc49a86030c0217442d48aa9021202b407e801702aa05d2022c0450102061c36981990f121e1c1c382d50d521cfc0468189145601f403c870f092a29ec11b8a2300c6152c293803f09fa03943c685850f1e077c3b5847b09e60f142a884a70c7d020639f87570332079c09c849501021e34174842d08f622ec54589fb0f0d02060cc8081145e0622040c1990272298c3ab878909b2020404f80570f0e060c1ba872b153a1e3a0c1c4d9092a27542c3894b0a321444193813702fe150a040c4d9092a1d5c4508a6904d2053404041398eae1c3c0e087f90f1a17ec2448807027213640c183990e2229942888195829a162413483968307065402b8786827304e40c1818883331e143c581a115da0e8439f870f090206643ab87f90c061804408880103821e3439583090f1e1e1c0e3c2d5089e112c284856d06c907063fc8601100216a4240842d104e22bc0d2c2ed0895066639f83a1101e06643c341a1810e1e1c36987850f161cfc515870f011a01e403f808f0716125416a86a9072a23241be819906fe10143ab82e90ff2240c30187e300b220441a48aeb06cd0666550870f1456061c369419780660e344cb41958da628ac387418992621e420c3c239073215142a485151351060e1218198829306140eb814882df0f5c27f41618ac6229a098c131040104ee126813b121d052e121854281ab14b44de857701aa10e4137414780ee1f2c00786e4827b0e643cc4087827a051c022878b091e14ac043878f02de052c2ad855d05c224ca0a5c16f0a3215642ad855d0362252a0a3c045088e1e2a022c52b027a11040a5814702c2011438741618e1e1cfc013857902c210fc1cd83090a1e230c3c6875703031fb41d941618e7e022c1308160827b061c0c18181027a033c0448267073e28f20c3c0cf048220a20c0c671010a033e29580ce82df13042bb836d105905863c782550ed6163c013878907c20e6c184878d118a10b453e834d155d011639f8045011602ce1cf880d0e2202cc174868a808b082430085a90c0617443c881930d4e1e0c04486d3090200cc0bb8175034201141c2838d0e221e2417480da826f122c0e440cf94f6015a043c70f0da6021c1558788810f1cfc10486030ba216c437880870ce210ec09b858f0f222bec1b7836908a6130c067415987221db209cc43f004e1cfa099c48113dd037e13581cc819f08cc4ac404181be0102055c38f08060d4c1be80cf084203a40554113868e130c27c40c1801e029c06081330e2e044c02b41338182004c2938a7b0266095c29385590af2132424a81d710c22b0427983e909ae07f2099c52704c20aa4264849514f62a4412b886110d60c9420f83f10696041e3f883ae818304cc38f80c1020e14ac02182e901b62232099c1070e2a04b608380a7072214ac1074107801e1f24083800f0e2e029c1dc8a2305d2280a083c00f0f92003c38b8107014e16543af82a90f86280c2018023093e05842e48515012223d2083c00f0e91033e1c785c28027033c0098943046e041c38f81138ab2250c11b8353072214ac0218afb05d20cec34583e907ae088c4d084d711f5041e00980cf128608dc38483910e0e14ac57d871b095e21cc0ac40cf801e004c38b820b019e149c31c40cf801e1f2400981330e2d03165858208815701bc09640138026003c38b80a700af14ac017c3910e22) (q (ReplayFast.packedGroup 6 0x121400c420f90be00620fcc933003107ce529801883d71a9400c41df94ca00620d8c4550361075e4f6801883a724ac00c41cd8e5600620e3c837003106a623680188347136c00c419f88d200620bdc4d5003105ce22a823a82d7123400c416988aa05a20b1c45502d5058623880188293136400c4145886e006209fc45509c9048622a82e8823b120c00c411b8912006207dc82b0031030e00280c30196130c2658144819f0a342b285888187030c06580fb0d31032e00280030196033c33880770d8903ee23c8023004211fc24086bd143e1ae2061c051009e011c07d811b107a048434f80190d8a01dc35480cb0d3200a408e80c3091e070435c4121808e0144027811b145e20f208dc0fb0d8a01dc35480cb0d320014011802102361af424484730a2610dc3d286b9047e07e4515869e823703ec36280770d520c2c028845509ca1a7c06586990052055c0e0811b12b61ae207dc0290416008c06786991526006407d8121047e0ec435c869f038200a2090c005019e1a64014802304162a4c00c81f90d3e079c48c8080823700a40f3846a81f700140018671004600a410580cf15260064028804f008e03ec35c8afb0732046a07dc005000610b404e80fa823b00a410580231515046e0fc800f00ae20f207dc65705aa00a4428869e819f008400e8005000605b424a80cb0ce20304349824107620522065c4950042007411e883a815f08f447940a58046007c5424089877e0d82015c023003e00aa040c033127d00ae28a837e80531a8c0118021000a000c0148657014a001400180290cae1a7c01586a3004600842938a7b046a0ec434c86b914560202014c02b0d460014001852f01121ad41cd860b0a8219c403b861f054a0f7c29788610736032c01484bb05d5022600286a3101e07e40158089000602bc33885930c3e1c5403d86990d721a7c0468033071a0c5c53f82610c8d02be53a86a281571654006402b8d821a8c0118021000a000c04e865700560296338800f01030204349402b800a000c3518021003e08d4115822d0a2e0a4c33d802b0d890276011801f07221a2a044c6a300a2013c0238907003e008448786c5000a000c0f9822f050e01dc338402b8b1e003200cc02b01121e3411f80190f9e0e843a781290d7a0ba44ed8187013a14543b281d506fe02ac15e40898112033c3ea4089814a1de404487db005600643e7874f15da1ff430186011022200405787c7118a071a057c02b00321f3c04487db0b221f74295850f07390296052802b00321f3c576856500321f3c01580af023a1d3c04487db0d7a033c3ea83a1118a175448a83b70d62222416940cf842200aa057c0cf05520224133802b00321f3c35e807707421f7414e888900321f3c01581270d7a24dc1a480af0d62248c2c28401065a1cb2067c0190f9e01dc1d387dc815f049c44f402987a605842008028815709a40b140a580ee1f72044c0770fba156400c87cf055200ac29388c3014902160dc84e480630f3c2fe402b80561c7437081d30f1a08f400c89d70f9d00ae01580190f9e0ba401887c70c161a6a018c0310dc101e63f38682806300643e7874f14561e143ea402b8dc200643e7878d001e01dc3e387dd00560f741e980790e5900ae3c680770fba00643e786bd02da1b8400787c70b9a090c01580310242244455b87e301ca1cb418180fa806300643e786e10f1a003c3e3807701561f72015c6e10f1a003c3e380190f9e01dc0b685cd04860e6c3ee86bd015e00643e788e903ad00663a7801900621c74042877903d2022438082010c0620442e8802b0f1a16c447086e10c0e1f1a04dc88711c10226015878d0f7202243e3874f010a1de40f4801900561e342a883c504021f9c342856f095e1ed2044c02b0f1a097c3ed874f010a1de40f482010fce1a1430185d10aa200ac3c687b5003200c438e802b0f1a12bc2b784130c0e2aa4370408580561e34128802b0f1a1c04129824f0fb61cd400c84af07961d3c01888c5110100c6015878d047a1d3c018876503ce00644da88050fb614ac52487c6806b0a5c09f4031892a103c01580190f1a08c40ee8031113a0af401a874f050e1de40cf87350e2a26d43e388130fb500d63c68291051e1af448b823103ba13e42798adf09ca089418a840d007e264a018c03100561e3411881dd081e1af401a81df092a2b4c0428059125e1394185849d152902163c681dd15a600d40ef806f09f2127427280378526152a01ac6bd0222125401b4031892a00c4380874f00561e3404482870ef207a435e8917006a08c40ee801910fa081c3288603010a204447087c6811300ac3c68495013500c624a802b0f1a077411880310032110412d8846806300ac3c6823103ba046c35e803502f500663ea802b0f1a1d3c01387b70f3e00c438080890f8e097c3ed83c5019e1b841c481eb0bfa18242e585e70a52123c4c985430eca08f40f387f914321c7430187e70a0a0d3c08488110d0a0d9c2b780330b820b444e689c5003205c412d81a30e6a12ac4e340cf805602dc3c6408980621c0404487d5091e00ac3c68531132617ca018c7d500561e3401883390e3900c6015878d0e9e00c43e383c7070e17f42e585b10a522354370403180561e3424780c30dc2040c01840c3847e20a2018c1970e9d00ae03b87dd04361f1c01587d500f6) (ReplayFast.packedGroup 6 0x14ac07a895c804b1cc402f801300821c643fc8601100200940c8848f023628343e6402580821c6401282690416009c3c4843f110a070c2b28ae1043506460c880248083298c012c6dd004a01040d783390f11010636e87190ff218042d481cb0f86003c00987f90c0216a430188110ba21ebc3cb86b30716263c0198041011202b41068171038a06f42d0810f096600120e5c7190dba00cc45781118722071a012c20b00ae1f340f386dd00260804300880104d212bc5598013035e12543c4823d03ba152415e838501ee04443e18005132e1bf401281cb019504462958ad50031039e08e81450391017e4318397029a079c39882010c02200402f80770fa6039c38c88b70292046c0ef81610732051415d40e7802606bc24a86dd027a090440687cd0a8615243e184af0a261444137822e80bf1cc40f388630402180440080130f12017c3e684af01ce2b543c4823d00be1f3400984af03ce080430088010c062044105816b14b21b74088850b0f850aee10586dd00ae0432073c73110c6017c3e681e70402180440080130e32283408d80e703221b72073c719156204340ae888280bf079c1cb82010c02180c40885d10bf619940a683390e3222dc08e814502c2017c0a487d280bf079c45b811d072e05340a2816109a6053c0a98529004e085c00987af0f2e1acc2a7857f01ce150c0e3823f070a1b74049815d118e1d744d5864d0c9e166c2de82d700be169a10dc1490b1108161e7814a835f01dc0bd87d28027004c3a5417b82da030207ac00f0f85025e0a4858680ab05ec279403d909a081201ac5890b0e13cc03880f5011606bc04e82a28027004c3e187d10a4e00d400786dd00aa1cc45278719012e1f3412b803d01721ff42fd8807109608163b088851249025e01380970fa6149c10486030c02204440082d50902113c22584a70a1210c4430405580261f0c01a800f0dba1f4429380550f9a08143f08718840b082400786dd0a4e180442585a9001e1b743b0830f033f0e6414840558f86003c36e803d027a1c640e183b104722b843b0403d8732071a01ac7d10f120aac3e880130dba1f0c01e87d3054a067c3c487f90c0216a401a823d0566162c20487190f86149c55889f10436047414e87fa806b015401a80fa833f1e24293876112ba222c1498993140e21541bb822d00aa00d40cf403d8f121f0c01e82ab0dba01563e687890a4e2ac413b847b085a0b5412988bd017100f63c480550f8608143c4852705561b7412e825f0aea1cc437e8035028a00f2155c52711a908164df87890a4e094c05c85190aba156c3fd825d099a097c39886fd007b1e2401e80b70db900f60f4878906721c6410386030ba217ec40386010f2e1ebc1c58033006a26e407d811d12ba114c3ce82cf007a169a009c7d1002601dc3c4835b0556181c10286dc85570d6c293829782ba0a42144c27d00a909de11e81f2840b01dc3c480350f9a149c0438719047a26d2043c1c105561d8201ac78906721c6410480330c0216a4457895d0761004e3e887d3006a1b7413b80b90026098412e8789018225cc01981e911de23b41c28091039a048434540138fa61f4401a827701721b7439882050f12004c0e1808700f61f32102c527051207a41ad807b0f9a08142fd8809052e0aae0ae8a06852f1d8414b81110e310a5e47d84d305b2083a144c35b056605742a2427784a61e243e980350dba030412b807b0e621f3411dc1c30c6d00d6303839f11d6203c3c487190ec2079c01a873103862bcc0e687cd0bd6081201ac80f0ec223ac38c86070f120e7c12b88850af9000e001803483e3000c25041d580060b32033c00300cd05ce001890c81db000c076413580062782088c0030b39035600188668197000c08840c380060b1a055c003122d01b6001806c813b000c488408b8006222202cc003052d01460018936809f000c0ea404780060a22015c00302e500a60018058804704d40b4400d801e195c01186790a5e029c03b861f001a0fb40454023801e195c1c88003001e195c29580a7060e0c4418980d501160f84055400d80060c1c18883130cd2008c338800f0182195c06a83850736299c0064023814e0cf2010c1f106fd007e1fc857e803b137414a858c800b0f3c00282070c061f9c4088685002318b42b740058a0e14343434003819602740238051009e20f4001800504ee19dc155823f000a000c3348027003a10fc30980c30046007c1cc802b002215041bf82eb0a3600a401180210476055c0028003003a003424784d70c6a162457c82690c120e5a155c005000609dc33b83990056234a13bc0050006011c028804f107a184c3348277145618d213bc003000a19a430980290416008c13b803303de00a2052c8af0bfa179a00ec0cb0052082c028804f008e008c00e8005003e000c30980a510ae19dc3c28635151620f45158668814b0014001867100ee029430f408588aa021200cc7a500310a7e4278018826f04dc00c419d833a00620e4c1c9003100fe22a803e853b0bcc00c404380860062148c71100310a2e5408018850f0c2400c42818652006213bc819003109d647b801884e31d0c00c426f88aa1142136c4551189099e22a8aa2849b1154434424b90de006211dc477003108c63e08018845f2b3c00c422b94460062114ca8d0031089638680188437))) (q (ReplayFast.packedGroup 6 0x108c00942c58842004a161c4290025049e0938012825704ac0094117822e004a08cc11900250aee1ff801285470f54009429f87a6004a094c12900250a5e20d801285130d240094287883a004a137c419002508c620280128453101c00941d78802004a0e7c4030025072e1a28012835b0f74009419587c6004a091c3e10025044620b801281f70f7c00940878742004a040c39b002501360918012804b021c36b80810e2600940ca8783001e1eac01980770f7e03ec1218331065e06b431581110f66120417f82fb070a0e341678013009a0d4c111877a8223003c08887aa835b009404386d7032a1e0c00787ab01021c4c2d78abb033f0a1c009419581f608d43ad81e705ea00940408713010e1b5c0ca87ab14561ecc14f8013023a14a41c5803306620cbc17c82cf03f2092c3dd84a7078a001431383370ded0656012815d8a560e4414840fb810e1b5c0408713004a03ec3d9815d0a8614ac51587aa82bb009408d4087810e00940adc11b14b104b608e8542810f08e411f875b0f0604b43dd808700ee1efc01287f9027b17ec403813982360a440a48511032a077a096c025021b149c0cf4081804a05ac04087bb144e090436b816d047a1e0c03b80c10f7d02060b685690102090411e82370dae1e0c03b812d0f7d0206012816b0a9207cc28985110102036e1ca801281031524012822f01b50096040802514c61c4a012c47f01020cd41988027004a08e409c4025804a020409e8783010e29dc23f8081004e1ecc216810d0cce203432d89650f5504f623f8081004e08fc30387ab027a151429487b3085a043416a880a827b08fc1c281ad07621eca043c3a1010d020e3fc898305b1020601280810026020c2ca87828107020400986d7004a0cd4198832f004e020c389838d08fe00cc17f862310120434230858f0f6605340ab87bf0a5205743ad4083892a020c3d5852b147d036e2c787be8107004c1c6823d004e06b453887b281031b5c0138395010214ac29487ab0f660e2c0d640818dae0cd419880270106281c3ad867b119208f423c871302ae118433585ef0101020e36b8783001e01dc06d87aa804b1eec2938025070a048409e86d7071a0e2c00987ab06a619ec04187bf143601dc11a8782827b00941c287bb0a4e15043dd8025070a04f41c98712827b04f43dd84790662009c19a8527118604e209ec121004a0e143dd8527066a0cc40138013070e1eac4a1880f06a60dfc120875b0a82024438981e702ae11e423089ff043100963dd80250f56056c3898027035a1ecc09e86d7001e0ce43c141ad866a0cc4197842d08f60b5417b413d8f7600943d5815b027a1c4a086c42d08f604320adc52706620cbc013847f035a235436b803305fe188c3158809104a056a0d6c47f0a4e0cd419880270f06003c36b884b02731d6c0f38157153100963dd8527004a1efc15281ad12860d4c1c8812106fe284c048840900f61ecc19d83b307d21d6c10f82230272168a0d6c7bf0a4e1c4c47586d7018229b43c140258f7606b42bc80250722149c503875b03221c4c0e58afb0f65072e0f38331051201d20d6c333066a009c1cd80db00ee1e0c129860b0ede1d6c2a9827d0afe1a4430789250359036e3df812101b506b63898191847a28f20aec2350526281c113851d0499056e49c810d86620cd422d40a995f61cca043c5950025018e29588e2806314ac4168a1d091e0fa41eb836b114a2b62012c06300ee009c21f86e5004a01dc04c402580c601dc0098027087e226c3724021846208a2009c02100260d6c295829680430084009835b02ba2bea010c74b02421f34216810d0e3211f4009835b038208243b086030c021744400844b059e14ac40786dd010e00cc3c4815d06a6250c172815906fe024410f8223015204e40ad89728027008400986fd0f860094018893a807b10b423f850080631d2c0c88789021a1c641228031035a08e401e41ad8e96043438c83b10f9a11fc21688be806300940c989df004a1d2c0138031087e067c03fc1490236144c2888161045e16240f5854904420a8a018c11b0096073c0d184f7064e0d2a010c0130f8600940c986dd001e06b2009c74b0f86072c36e80310716004a003c1d7000e0082018c10d091e2ac2009c26f00fe1f0c00980310cce072c36e8025001e1e240ec8027021a1c6415d8ae9098a1d8427981e702ae134c2cf883285771f0c0868ab084df1f0c0e586dd001e1e24086802502360aec558407f8f86004c1e781cb0dba003c3c4802508f209bc15d87cd04120014301844500fd0aee2948145153509be086847f0e31072e00981870ec21fe41e78399021a1c6457d87cd0902180c408839915f61f343008801145906b64ef878883232774012410d821a1e2411e8191070a23ca0c8c10d0f120ce43e6874b047a06b43ba81910dfa004c4a187c3079e0b540dec88706cd06be2218002835b0094086824f0f110646012810d04b61e22086c1af14c61b72012c0250e9503d61bd8aef0b19010607381d3035a25aa012c041004a061c3b040c59006113a020c0250e621b7402080c507622574007815c818b1d8436e804100261f3425786dd01ea1c64062822a81eb0e44086405f8bce196c50640418ec2004c57d80410f9a125408d8719141a198c019810d0bde262c29581c3140e1e22020c5410a92) (q (ReplayFast.packedGroup 6 0x8fc36d80330475034e3b9815f01a600fc09d40d38e9203a411a875f03ce08f438b823f0db6036c57d87c5006612042cc80db023615040e687c9029a077c26980e9046a1d7c3a481e7102a1d24074823d0e2e2bec3e28515046a1d7c0f3823f0db600fc3e587ff090200cc0a9814f0a9e1dcc01386af0d1e007c2e38169050a10bc12886fb0ff223e430080ff0bea0c1c12785f10e5e063c257891501a6066a00fc091041a007c1be416989021fe4300880113de099a074c0e90236152406d803f0f9603a40c4415f84a61f22074c19901d103e611681f502d103a60bb86db0e9203a438b80f9148e1d7a07cc17704d203a438b88910f8a1d2410486010b5211f436d803301f205d428b89d281d309a401f87cb03ba125415e854903de1d7c31c89f30a2e149c07482270f92057c014858f025507be13e877304a607ba0bbc1770e2e29b40bb8717007e1f2c29382150f9107be0f787c8842b12542a481ef8b1e036a0bbc6db0e92009c01f87cb01f2145c28a85290a4e1f143e4847d0a9e048401981a70ebe163c10485fb0c02036c33285a910020dec0ba817713020fe40a681bb094e15fc11384d301560a2427a41a785f6249207cc6db00661d240d386fb04a2097c12d87730f921cbc0f787fd0ebe1804448880101f21f120d3c6db00661d242a283850036036a072c15703da27c441a8214807f1d2401f8717042e0a4c3af80e509a6052404187c505660ec2072c21700b2078402d81990db608dc07284f3094e091c29381a70f91091e10b805903c208dc193803f0a86150414a819d013e0dd44ea867c842f08dc12385630ac219f410b858d064e102c0274217842e0a540a44247842e0a5410d4217807e1c5c11b85490a860ec428887c5043616242698083049a1d7a01fc03f03321b6a01fc237047a289c3e48549070a20140ee865f088603b407282170e5e096c37d83cb0206091c134828d05261dcc3af86270d1a129c048807103a6161401f4247809208f40ee82bd049e01bc3b981f1094e189a10bc1dd0cbe110c11e80ed00b608dc51387c906721f140728193095e069c15e8069108d069e01386af0f2609a414682930ee61d7c15689270aa217ec3f3880701d61a1413d8217072e091c2b78093034e0f2c1dd83c906250a5611a875f047a1c5c11f86db148e1d22133c24f0e5d08ee3a4823f0db6006c2cb423788f2125408d848f0e2e04843e2842d046e08fc11a853f0db61d7c3a4803302ae079c1d98175012217941bf88071012146c4fc423783321b6c072811b092a1c5c24787c5046e1cbc11d8295006610b423c82b50ebe099c0ab88af0bca201c404845d13f2134c0f680cf0ee50ad611d80e50236125438b848f0f8a08dc39782950006078444e80f7032e1d2214ac54d0ab21f24506814b0cc60f2c2f786fb13e2032c3af80d5113908ee11b872f091e1f1424a87170236137400e8295088623ec28e85110f92151450683770732198c4e586db0bde27c43af4237892a1c5c08d80e503b2096c11d87490096014c2218237025e0a0628888d484771d2411b80f700ce065c36d423785a60af43af82690ce5039614085630ac219f40e5823b056a08dc39781d901ca13d409585810b06004c29f82bc856b0a04288828684770a042b1851104761cbc11b828781b61502140c1cf0b160164095828901b6004a124c0db15f508de11b87c90ab2092427384c70976161c0eb867c846f123c3e2811b095e08dc3a442498a4e15644308195054619f426b89d50b1209bc15a84f4846f2b5433188251236159414681b081cb016411b824f0ee609743e4855101ca00a41148281059209241db84a70ade2704344428180b203940148229125a072c05e867c8493016407280290452076411b82bd09f214fc00940e583b2137400e81d7047613d40e580e50cf908ee26584bd0cf908de0ec81190052137400e81d7050e248c27a84cb0cf906c60e7858a82a300941404141828200c43ec823b0066149c3c8815104be0e14040801b0e0905061528033014e1f2c0a38a2b0f221f644488141050105463c88a07052205060f78768825b158434b40c781021502012c52d0ad214642a6855f0ab6157415282e10ae201dc05c812d02820ce424982f505f21e1c3bf87290ee2289c0f48319059e08dc120854104021d5c369838504c617ec301827d0b9203440758811012a091c124836306ce062c1a780c7004a176418a412d854a01dc022825d025900060a88000825b156c2ae8143063a15c42ac85190a5a06c4096811d0ee20c8c15c84f8863b0a9403b8044827f04fc27a4025804a0ea20fdc02503f50c5e01284b283ef00940fb4015804a005218ac02512c50c4e0128abc86230094421410f804a043a187c02509690c3601289c6861700942d04309804a16f2183c0250b710c0e012879485ff00943ce42fb906a27c217bc7f90d562b2a17ac3390e7d0b8624782f70ab6157417082f485f301dc4a542f78ab615741708519092215c43b842f58aba156c28c8771099a133c0a142f38d96003c39442ed823200a2175c1cb035a0b12174c2c700de0b12172c1cf13a90096012874483ef14dc0fb42df8a6e16ea020c11d0081005e1988016806301ec01842d3846a2272097c40f025d0b4620783f0859b103c1a542cb881e0fca009c42700250b262128012858f) (ReplayFast.packedGroup 6 0x1d34148847b11f6134c27384d705b2218433583af0c1e254406f83e901721d2451482d5031901d603b813c80a31d3409d875104321d4c2a0873b04d228f411f873f014e0e8c38482910242084c45788b1038601e412b84c9134a1cf443086eb03da037c1db805100ea18243068977020a0bc417786550e92250420a4213824217942f388070cb6084c43f80910d161d2210cc077149a1cfa09dc13b027b04f439f413b84d21cec3a680770ea60a4454885450a82048438481570b2a096c03c805104320a24045873d0aa207b409d82de84330b140a982290b0a075c4a884cb0231014610c805084b7070c1e0421989d6072c137858713aa158c4a8405182a6086411483ab0b0a014419689508433048400980b50701054e25e815282cb095c03c413f83b601e200ac1570a6e08641098283050a005405640ff957e003c39f82350a521d343c085150a2e0e2c039812102d20dec1bf8753046202842a7804f01fe089c09581650cd103fe16a85270a560a3c05580ff05120b0c1db82650c7e096c25387eb027d08de3668033157e14a43a6807d0d9a14a43a68abf0f021a7408d8237049714f403980da846f082c019838b090205b416a800705ce07e417e40078a2a144c00341f98c4a1fd432d866d01620d8a0a0c073047a1c2412586eb047e1b3411a873b0f0214a43a685110566086c12d814100f101ce3c085110a2601cc38480af092a08dc12e40738a521d342408781157e0e1c1e2807303f21baa11bc237045d097612e878084cb21c403c425d8b1e1d4a0fcc781157e14a43a689790d9a056c55f85290e9a0e1c1e282d503f20d9a125c5290e9a2afc11f89790d9908de294874d157e0e1406d83c508f601cc37581fb91c207e64d7864080e714a43a68abf01a2094439e80730bf107ce384814112f217e20f5c25b00f104ee1a6813a838f14ac04085448357097403c417995861e2a0acc1ab04fd04d60f5814909e6013c01a40ef822e0b0a070c27d0622223a058c50906a203840fd40a982ae03ba052c31f06360c0203cc0b10e6e099405480a702b2003c17983890e4601e43838841092a08f432f80a50e4a265428b858f0e720a4c56482d3026a089c076806f02fa1ba2052c0a9014e056417980790e0e08f43918265071202c439b83b1156a2a0c4fb407982b202a4391826501621cdc1e28389014e0bcc0e382350e4a05e40198a2b0e66123c0f989f70c5a0b3c05287f900f2092a0f9c0a902b21c8c05382f3038e08d4541872482f302a40ac87230a5205e20e3c723015205641d8817882b31cbc29580b10e6e09944a183910a820a4457d849502421c1c15a85950e5102c639180a901621ca411b870700ee1ce405382f30e5e149c1328033071a00c453f86e907da056443040b18e46097c37480a904ca040c05881970e0d02c629380b114f61c92058c1f3015209940588707103e1fe2058c1c70e66099411e894301621cba0e3c3391122097c37487070e4a0a5405480250a4e09942d885cf0b5227c40e3829d004a26fc13a836b03f10a560548265023a00cc2d889eb0b9d099613280a901b62bec39980af0e0e0b1c2a0852b05290b1e13280db015e1c1c57d811b02421ccc13280a9056a250c14a42b58e6602a4053823515160a5614a8722818f14ac063429594561cba133c2350526227406a804f04522b12132c0a9014e1ca417980770e5e1ce42958081048f150408d8121024d07ce12f86e8827b08fc2a240a98d960e640f9872f0d96298c38380a90e46061c39282470236152411f872900ee1fe409e8738848f1b2c2948733030e1c9401e872281531b2c0548aad0e4902a614881f30e5e150457d80a908f22ad421688510e4507ce365852b073e07cc148848f0e66203c3928a630e0e0704391423b87ae15741aa833a83e70e7c44141598ae6056438381f30e66129c36582370e52094c478872683e707cc13b82410e521b2c11bc07702f61ce20acc7330aea15cc2538209046e0b3c55a81590e5d08de3008801129905f60be88fd000907a60f48236825704ac17682bc846f10b423d89fa825704ac15e4217857a013413242158c0618044088801153d0586269816083eb02ac14482c283df163c381419b8b1e1f5a0c7c8e10e05049e04083530275045e09381170051062612886ea81f704a415e4055858e0b0c15d82310396014402a40bf8fbe0a94220808101f602fa0a0ca0d119a27c202ac05515b1047e08f8753054a149c2bb83ed04be1f2c3c88147073220b45568541039a1f643b4847915cd047e25d8141023e1c820a0c18904b21df4152875304c21ce450e87d90a4e05042bb86e5094e0e645818290823f23040c482a5143a063c08f87ca831f003c52786e483130f6c4cf41838a5e03ec2bb4083909a037a01fc03f0f920a94041403f8f9600fc3b9856501071d243af87cb010619cc26989b0807f1f2c2a88749085a00fc3c386310b2a0d340bbc12102d3073c06d837a82bf1624144809c82a7135c4ea82290231053e229832309e104ee0e7837a8233014427a40ff823204ac01440e98512004a069c0e9047e08d411e86db0ebe1c5c06989f501d208d425b875e81a71d2407482350ebe009c01f87cb0236034c07f8a6f0aa6201c33281e3111e053406d854103be1454269801e81ff00fc3e58183039a0e14074823d0e2e)))) (q (q (ReplayFast.packedGroup 6 0x6541bc40f9898a01e207aca2702da090c110822301ce048406640f3828e01dc24980250982287401a826309ae2842077c31511320b7418640e58a5e0fa443040d18fb201dc3c540b784c201e2058c565051a162a054c00f0dbd029e081808b832e005203fc87d02c501ee06086c880e700cc385401783da09f444b401580421d4c03b873f002a01cc3a6807b0522046c13b8019070a264c384823f0e761b34019807f01b6022c04a8093014e242c16a85350902182431281e30bfe0bf41a08016814f0054010875300ee1cfc03d82770e1201fc00c80730e9a08fc366829101b625e419b86ea81170054010875300ee1cfc03d82770e1201fc00c80730e9a08fc366829101b625e4375811b13261cec1c284fb066d01fe00a807b024a0a4203dc01500421d4c03b873f01ea01fc03d8749010201f6503802e80f701cc3a680f50d9a01fc03d84950e1200cc00a80210ea601dc39f80db140e01f439d407f80f6125438480f50d9a00cc039874d00421d4c00a80770e7e022c4a1874900e61d34010875300ee1cfc2c781150ea101ee0108753002a01dc39f807b11aa1b3203dc0a7002a00843a980770e7e264c39d80730e9a00bc536874902221c22039c0210ea601dc39f833900421d4c03b873f00e602dc36640738e122bec12480210ea601dc39f88910e760e443a4807300f602e44f885ed0ba2237c0c4407b8a6a09f4072407380421d4c57d839102a21d442c78248802b00843a980770e7e0054384824b015d0056010875300ee1cfc12580730d9a14a43a68481002a00843a980770e7e152408d80ff046e1cea00ac0210ea601dc39f807b157e01cc366838b0a521d343c087410d3a14f411e82350a761c2439d80330152201c058807f0b96189417e82e7000f0e2c28a800706fe024400a407f89020e2c16a87f50cb619b403f40b1806612041c582d50d3a0edc1e786eb009a0b0c19f81f9060102a6019848107160b5434e862301520c041db83cf067e1bac02682c2803f14d440386651596223c0f1814d02c2007a054c48107160b5431d86590b8201fe058835e80f7008412e40738a5200843a980770e7e08fc039807e80a70a4c02980f300e303e44e5402180422bec02886cd00e202bc077407180422bec02886cd00e215142a48515157e046c00781210e7e05040b4407180422bec02886cd02be01c455f8141001e1cfa038c02115f6014403d815f0e1201c4010829115f601443a686cd0066022e11a873b005e05ea03dc02115f6014436687510f0228f4548807b0e11008601083b10e9a02a407a86cd0116036a054c12507321b34089802101521cfc05d83b10e9a092c06d8543100a0f1438481b7057a06d40258053088604bc2a680d1029617e20dbc04f09da06da0dac709057a032c4bc86ea8227044c1cc86cc8227044c092c3910e91044e054873f05261cec01083b101761d3412580db100a07ca05dc0190236144c288822e815300841d8874d01ea1b340078749010216540454021804202ec366402180421cfc00780c10e9201ec04080718b2a1cfa010c53d14da08d438480210e9a01c40a48041013e130c25c895080e314f45368709047e1b3411a873b01b601ec1c88749078a00843a6853f070a0484089807109860b8a038c2cf02ae14dc0198749024a1cf40f68071035e146428d8611029e27c42c085e50706201c48f40718a6e11fc0f0807109f2134c19f89d9060214240548622824b159452f8003024a0b8a089c8a5036a02e42b2828d14be162c001840903c2044c4a841b5914a055c29b847f03da06d4229842b0a3227c451285e4836b07b42a884a7098625442b184090ade162c34082691429008629f816d036a05240108375013e27542c68951056e0c9a0dac23f0d9a00cc11a873b072205ee03e874882bf036c0c686cd02be003c0bd873e835b076403c418d8522052428881cf0b0d05ee0908169039e146c36c415f957e091c3a4413d83ae0a7c174809d0b1504ee26b815f02a5017e02f83d080f71d442ac807b0882022c09d87490102060c11d84bb12f904ee3a8807b01161e04007873f046a1cec06d8291022300cc03e407b8ab21d344db848f15f601ec42e8749001e1cfc15982b904be162c1d784f902220c9416840f581ea08443a640f588820e64028408b8ea21e041c680f50e1200cc0458749001e1cfc485862505fa0b9c0ce811590fe198440888e112a503d653680ef82f61cfa045c0a70ea215643c0844102ba0484074808b07d223fa074c3910475022e4a884d70b120e444a188a3005d01fe043805180a22ab4028851500fe0484319407f84720a2a028c74d00a201fc39f823f00e6152455f87810a2a02bc08d870901d2022c12782510ea601e4375854f040903a639d8549023602bc384815702421cf40b4837f0ea6024410e86090cb621fa03fc515055201dc3a980ef01d205dc28885130236086c03f81b5039103a607780770ea6022e0e785110b160a6c045811701d103be2ca878081bf093c03c407580920454079803880a3014439d874d052201d43a9854115221514384823f0e7e037c3a880ef0e7a15440f6826b05be0d3407a8595039d03be2b2858909d6137426b856502ae1d4412d807904aa04ec2ca80ee82771d441d7895102761d242ca81ac82770d6c16587bc81bf1d4c54887090a82) (q (ReplayFast.packedGroup 6 0x30c07c84528017007426b8003004600ac2478529003208f402085a30012002c29080c30fee114a020c01908121b6200ec019046a08f4011800300560074020848f0a5208fc06784f3097203e40298059081207f202cc5630281014e2c6858704d2158c1bc81a70ce9007657d819d0292039c03383750b0e00741198166808300641598019047a000c011802b091e14a44178041105e162c46585631342130c27c832308a5010600c823d0006008c015848f0816102407e89a080470ae400cc0030762010401581bb03c2013c0ee80590e3611fc011858b00a60062011c3b10056077438d81bb008214442a180d5003324743b140038006008c11a823f00ae034c00c870b14561b3a00cc0230006110415c80188047000c15489430082034c216812104da008c28085790e1628ac36788d30a2a017400081688007077411e865f015e12544a180410886000c1c2807101a611ec02482d500b601ac03481f1057a129c1468215124d016e03f818480a307ac37340198056016c303823f02b60064469839901a604841368269051a14542938051017205a405186730aa20f1416a838710e207ac08986e680b7016c36480210056082c02b80d309020b5403181490236074c06784a7018a02e2031c1c10d91016e010802b0416015c0698a2b006e052408d81d300ce033c04f89a101720b9409b84bb10261c7a020c11b0176152201bc60510fd00ae01080410e3600dc015805b00c21f5c10780630ec6079c52286de80c7083c11a80f5140d016e01b82a90af2016c03180010ec608d4503812b0a22110a031c0410e3600dc417802b0dbe016c03180d300ca295c033815703ce009c090803307162904048838106fe073c1a68a1880c714ac03e405b806e20bc02d806500c6295a02dc2a90af200043b1823504ce016c14b801c80c7019c015804100c61b7a033c14902360c9a032c4090179018e523871a80b700ac020871b006e1b7c1548579017604ac5238000808300dc11e865f100a02bc24a82bd088603b4030852b070a0084065806900de034c37f817d030900de01586df0f3609a41468059052602e402d876303da00dc38d823d100a02bc030852b070a02ec01080d30ffa17ec30188071022036c0fb82d713ed00de14680b900b200dc0a4811b00c6074c27b809f01a6129c14482730fae0f143138020806f0a4c3b1828d017207b413488b70c1217dc3fe8020805708fc0ad801904d200ac149871b0ec619cc010402b847e056c24a802a803300641408442803308fc0334001808a000402080370032008e038811b052608d401189cb045a019428e8a0e804701cc26e802280e708d4182885506ee14442a24023852608d4039824d0a8a145c01140738a3a008e011822680e30a4c11a853313250196149807080331c843ec823500ca006429580d3145601ca032c06500e7061c3724065871a00cc00d870503d609442578b030ef900de022804100021c5406983c5006e01943ec4041800201143b18041047a201429580d3078a019643c88dc808300043b180450082034c303805680831c2c1e280650d9e08fc0ad847d10fe0e1c19586610a0a204443888e115a100060228afb11220ce43b4804100020e440694041912214a40a481450082027c08187ac800322441d8823f0d9e0f141c283390242000405882ad0bfa190c2e5834d070601cc4ba400191220ec411f8339091e14a4367870b070a01cc204840b06e6013c000812d0cea03f6261832709f213741a38028800311fc1e281e5040217f40ff86430c06172c2f380fd102202b40ba85c100010036005800c829f1d5c3af800f0d9d02a605487c4801b00240068676815302a43c5414b838e1514043814681e7064c07941198326085a03cc11900f1050e0a9807880ab015403c41418326050a09dc86b00f104de25e8078824b132c03c4115899201e2016c02d1375044e1e781bc811f198c32288e680cf019c15e4043811e149c02182350031010e04785270da601dc02186e4811f023c36988910dbe08d407f89430db60494330881104be238436340f58ab20932047c6cd011e1b7c03b82a50dca149c07a829913d2162c26b811302de15dc263840906f1044e36d8111822a082207ac08f0dbe1194364847d085a01dc15282a90a4e1b4458187fd094e18042bb8801089603d413183ed022103d603b86e501ea23ec26b8112811f01dc15286e50552123c2608031143a00d426b8a11011d04be284835d10a503fe07f86e500ee1b4c36682530da2149c0978235047a1b3c364827d01b619cc148412f81fe1b9403b86d30d9a094c36880db0a4e00640c88a070d920bdc3674125912221fc36f40ff824a04bc07f88ab04de2752097c12f024a15cc143412f8a4e2182092c1250ab2149c43084c70976139c1bc81d70b0d049617280fe823b05240b581cf012e275428c856306f204dc0bf832681eb02741508559099203d414481830276046436d8149023a217407fc2a301fd047614c86d10dbe07a43664115935e180207ac0f50dbe132414982990da2149c00a886114f6098436486c70ffa180c30088111002045408d812111c21b6c1c888a3128504562ac8135006a10b423e84d70896044e0b7811185aa1b6a07ac293013a15e442e852d04c2123c53d803103b61b2407a82d082070474261814e81ff) (ReplayFast.packedGroup 6 0x4010c0db0a910006001800b008a0ec43ec800d1286034c1e280150002290c3fc4013892a004c39040198016011406f886d0029003600680a3001a28f2009ca2b0029003606d800d00320ec400989b50e35004e0068012803300341d887d68027002c00483b10dbe029c0bc400d80160114009802300320034005804500421c7c24a85430f0200ac02e822b10fe198c330882510220aba015c2d5140218243d1838903ce1fe42fd86030c0203ac40888010b6a238444c82db0a0a1424381825101720384226402180320054138842d0016011451389b508f20b5443f88bd0cc202e440882510041008e00c80090dc626d436440198016011400480190dc6097c13886c703f6250c36d401b8ff2005200cc0150016011451580139286034a007c00b03d60112006c00900061b943ef89b5147a047c39083850e0a00cc00d80148017000c03b8009028e14ac00588050e41002e0068595001500360018009028e14ac0a5400b800601dc004814705520ec406886e500661f7c05f838d002a000c03b811f0e0a002400d86e4801308445318013001a000c0048015001602e4009800f001a000c011801903d6163c382809b0331008647086e6803312bc2a8858f00061c840cc82d5070e12041e2863e8017004c007800d0016000c12880df0032034c01080150fb21f7c015870480430054010819a80570e1c257800480431fe430188110b1e063a00cc607001d004e155800f801a002c001804501a201dc3908481001e047c38280130f960b541c383c7002a2484284885080270e7c0e6801502420602007c045000606ca006c00b0006021c006804501a201dc3908481002a003c08d81cd05221f7c29587f90f9617ec301860105aa201c40885a9100221442278509094e12bc009814d03be068c08b843100a9004e2818afe801f011403b812107660244105803d0d1600fa006c0870016082c001823f0252152408d801901f6181c00682891252004c161825104a60eac3f583f5010a0cb2006c23f010e152400c80fb04d204a400580390122172400a400b8016021c007823f015e152423c811b003203ec0cc800d00560052006c00b010e003c11f8129015e152400c80fb0042003408d800300960a2416183b711aa061c02e87630e160a9c2a7842d0266037a015c0ab008e1d8c1568966804301240788038803304a402784ef00ea004a007c04500ee0032005c0150016008c293800d00ee2354022400d8006061c3b4400b8b2a163c000400983361f62001c0210006006400680090222003a004c10d0015000e001804500162b6c00440238732028a006c00900060114006871b005600c2006c00b001a079c0c38762801b008c0048003008a16543eb803500060114004800f0046165403087d702ca070c10087e70c3200341db86030bba17ec40482450d6e009c08280d70562036402080e304d200ec28480c9041e175c23f8159061100362b2825910c21bfc1398105001a0ac2020c023001e00241c387d70c860f1c01ac2590dfd008e0058399004500c63f0800a8047000c02280b90012008c015c59500c1008e001804500162a4455682910e36020c3b1400f801e14ac059800a803b1fe4385400f801600240018045001e09044da845880330844005400f801608443a48717001615e43e2800f0ebe1fe42fd8807007e0e6409c400f830e002a006c4090581002e0048003008a002c060889b0041002e0048003008a29842bc800f006203a40018045001e002c00e84c70019002e00580b9001e135c4f48056801f002c0e880b88017149c2ac800900060114122800b14f6010c007802300321c5c1c68033024200ac1d8848f137e130401a817309ae010433e81bf027d01060668223075d00ae00787490152023453f87e88047002c293815d024215e4018855912860d4c1c8837f04760cec10f822301420fa441781d4803b15e456080e50019002e02b8019000601140a7826b048a008400586db0ce6030200cc5590006011408d8135012e12ec26384090019002e0018021029e0114005807b048600f41d880a88017000c0a780450a4e002424a800b022a04ec43080b7064a0b4408382cc8017003c07980370151002600180190056048406d8afb0012049c05440098012000c005816d0032090c0158023053202e401080451606007404680ff095e1b8a00ec003008a008400580190056008c004816d0486088c15082990172027414480db00822c0c253814300f200742c2813d05d60032020c7fd0c02200458184a7024221fc36d808d00f216141c0402b81b60632011c12100450076090801c8033021c0c681210032008e00e81b08033021c0c681210032007628d81688033021c0c681210042000c0d082e504d2021c0c680090472002c0108019039619cc33a4019810e063457d80090472002c0108003008a006407b811700da06e414d84f709ea02e4156853b094e07f458081250c2a1d8a00cc1cf0025002e005800900060114060818d010e0474364400b8012000c02280c10242002c0438169039e145428d85870702150427580b50025002e36480db02d2125428a85408013036c2a2818d0a2a05da001c0210006008c0158529091e002426184f9068e0c8c2298519035d002600180230056123c2948019047a007426b800b0a32158c11980590012))) (q (ReplayFast.packedGroup 5 0x144f885e70bee006a00cc00f001a09240008015046a001c004871f0e361c2c293802f006e034a007c015000e067c06980db001a001414881cd15e20182003c249000a00240018007002a067c0a3804501a6006400787d88033001c00a8005033e000c0048147008a034c00782490002000c0048007033e051c02282350ec6003438d854f003214f428a8513002a001406982090fce1a1430085a90c0620442e885fb0cca201c013811b00660e2c4c780ad01120374048801f06fa02e41fc8021072e15fc0a684d303bd00863cd86b70a9e0a0c106825102e21bfc0e2884506160c5a00cc00702360a1a003c00d000e0052006c0010012000c24a823d008a031c0a34007849200140008003000e08d402280d100ee1c84019805e800f092400280010012090c003853b001a00bc069400d84121804400800d100216a450689f10ec5001e004800104860924002800301b60a1c06380d3041217ec3018601100e1744400800d024228343ec879b000e1d8a006c87f0e35002e0048003028e123c06340058012001436d852b001a002c36f400d8012000400186e500ee011411e86c9000a1b6c2958081052211f42168015046a1b3c0ab8a390ff217ec30088090b52200422f81a502e9001600482490dbe000c00486e500ee0114002800d03d61b1a006c00901fe1b8c00080030dca01dc0228015046a1b3c11e86c90ff2180c408882503ce0f3c16a8481011e04bc1b240058012092400286de8017123c1434005801203fc371800100061b9403b8045002a08d4367823d0d921fe43008801095e253a000c0090016011400685690002153c00289430762034c36f802101b602bc2a485450d92046c28a8121085a0dfc1bd8015012208c41d9804f10fe1b3c32e8685003212bc0998845076e1b1c128804d03ea046200cc0050012002c02283b10dbe250c069802101b6152408d801510fe198c4128019040d0086006858f00010016000800d0b1e0012009c1eb0dfd00160058045000a071c069400f895e0b5400785b50a1a14244118200801f12bc3228641104a2004098400580420e2c006800b08f2123c24a811b00261c6c35b879b0066003c00a89970412180c30085d1102216a4056808902ea00b406e81550616043c18b8004801f125424780130e3600cc3cd847907160034000800b008a06b400c800f002a037c37f80b9079e20cc2fe820303fe189c1a786250bf603dc052830f01d60af424c8269112d004e08d849508f20e2c006800b008a0b5400a8a2b0026003c06f86e7022602e2009c42d05aa12bc429850d0de9000600580450012000c37283b10fb200040e380d30026) (q (ReplayFast.packedGroup 4 0x14001800b0a52123c003871f098200942bb82b909f213cc19282cd00962414308839115f5002e000800b001e034a006c235005d002e000823d0e360014003871f0016180c40888e11339002e000823d002a08d400e4007800208f400280030b1e1c82002c249000e002c0008235002a0034002801901a6004c38d870b05aa0e2c00d8527146e01441e78a8306cd006e00a800d0002002c11a80130e16079c38d80030e42036c00c8009052204842168a1b0016034c0038015004e0034002834d0b6a06ac31d8a370a9e1882009c0db000a001c00a800b0032034c0008235004e003400d876303ce00cc1c5801f052204840ab8a4101220dfc1a681ab146e20cc009401f80160064069800500360e2c0198007000208d43b180030fb200840488759003d0086000853b0a2a036c003800b035a0dfc1be812104620aec01081a909e60c9c09b8a568043001c0ef82250346295c09f80288037001400a800b0032006a00fc0df01710066000800b001f08d400480568017005400680050012000c0228077028e002c39087d90a5602040cf847d085a048401983530d1629f404881230e0a040447240078012000c1248007001e01140688077017e051a007c0190002005411a800704920014004800f00ba1d8c017801b9456034a007c019001e) (ReplayFast.packedGroup 3 0x30012000402280770dca02640018001008a01dc00280090dca042c0454001800e14ac004800d0001001e001800b001e1c14003800504a607ba007c251000f02e400180090002001411a8015000e034c005800f0026009c00886c70e0a1a543798203071209f42fd86030b92201c07585d11022024c04a85ff03c6042444c831306060f0c16e4011804e097c0f587fd0bf6201c350801115561b92008c7fd0bf603ac40382790fce1a1430188110ba2009c1c4827b02120afc18580110fbe0bfc00b818b01dd004644c83c5062e0042009c7690dda097c57e400f83ce244c156400b801220c2003c001047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h36 h58 h60 h64 h74 h82 h94 h100 h107 h120 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2411,Z3568⟩,⟨(R u65 Z424 65),Z1569,(R u36 Z2663 36),Z3873⟩,⟨Z770,(R u36 Z1844 36),(R u57 Z2922 57),Z3975⟩,⟨(R u82 Z1007 82),(R (R u107 Z2221 107) u123 123),Z3251,Z4066⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1372,(R Z2482 u128 128),Z3651⟩,⟨(R u107 Z535 107),Z1598,(R u101 Z2738 101),Z3905⟩,⟨Z799,(R u37 Z1912 37),(R u121 Z2943 121),Z3998⟩,⟨(R u7 Z1135 7),(R u124 Z2268 124),Z3328,Z4094⟩⟩,⟨⟨(R Z269 u5 5),(R u124 Z1440 124),Z2541,Z3712⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R u120 Z2790 120),Z3936⟩,⟨(R u82 Z903 82),(R u36 Z2029 36),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z4020 u90 90)⟩,⟨Z1187,Z2336,Z3390,Z4131⟩⟩,⟨⟨(R u7 Z337 7),(R u94 Z1546 94),Z2619,Z3782⟩,⟨(R u7 Z716 7),Z1755,Z2847,Z3955⟩,⟨Z950,(R (R Z2140 u10 10) u58 58),(R u121 Z3142 121),Z4043⟩,⟨(R u120 Z1228 120),Z2368,Z3469,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),(R u107 Z2420 107),Z3574⟩,⟨(R u74 Z479 74),Z1581,(R u124 (R u120 Z2678 120) 124),Z3879⟩,⟨Z776,(R u101 Z1891 101),(R u57 Z2926 57),(R Z3981 u90 90)⟩,⟨Z1028,Z2236,(R (R Z3259 u123 123) u128 128),Z4072⟩⟩,⟨⟨(R u36 Z156 36),(R Z1390 u123 123),(R Z2487 u128 128),Z3658⟩,⟨(R (R Z567 u10 10) u28 28),Z1606,Z2760,Z3910⟩,⟨Z803,(R u101 Z1936 101),(R u124 (R u121 Z2974 121) 124),Z4002⟩,⟨(R u7 Z1146 7),Z2299,Z3335,Z4102⟩⟩,⟨⟨(R u71 Z320 71),(R Z1470 u30 30),(R (R Z2563 u18 18) u58 58),Z3746⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120),Z3940⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u120 Z2057 120),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z4025 u90 90)⟩,⟨Z1199,Z2343,Z3432,Z4138⟩⟩,⟨⟨(R u71 Z365 71),Z1553,Z2627,Z3789⟩,⟨(R u71 Z736 71),(R Z1791 u43 43),(R u120 Z2888 120),Z3961⟩,⟨Z966,(R u74 Z2147 74),Z3158,Z4049⟩,⟨(R u57 Z1242 57),Z2372,Z3510,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1361,(R u64 Z2438 64),Z3589⟩,⟨Z493,Z1585,(R u120 Z2686 120),Z3886⟩,⟨Z787,(R u101 Z1898 101),(R u121 Z2931 121),Z3986⟩,⟨(R Z1072 u69 69),(R u124 (R u107 Z2252 107) 124),(R u64 Z3268 64),Z4078⟩⟩,⟨⟨(R u36 Z160 36),Z1425,(R u57 Z2497 57),Z3665⟩,⟨(R (R Z572 u10 10) u28 28),(R (R Z1627 u28 28) u30 30),Z2772,Z3922⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1971 7) 37),(R u121 Z2980 121),Z4010⟩,⟨(R u71 Z1165 71),(R u101 Z2311 101),Z3341,Z4119⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1529 94),Z2570,Z3756⟩,⟨Z652,(R u36 Z1723 36),Z2804,Z3944⟩,⟨Z921,(R u57 Z2074 57),(R u57 Z3112 57),(R Z4032 u90 90)⟩,⟨Z1213,Z2353,Z3437,Z4151⟩⟩,⟨⟨(R u71 Z370 71),Z1557,(R Z2642 u123 123),Z3830⟩,⟨(R u71 Z748 71),(R u36 Z1827 36),(R (R u120 Z2906 120) u128 128),Z3965⟩,⟨(R (R Z991 u18 18) u28 28),Z2164,(R u94 Z3193 94),Z4055⟩,⟨(R u57 Z1251 57),Z2377,Z3519,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1365 u28 28),Z2463,Z3616⟩,⟨(R Z519 u43 43),Z1592,(R u37 Z2710 37),Z3900⟩,⟨Z794,Z1905,(R u121 Z2939 121),Z3992⟩,⟨(R (R Z1098 u18 18) u30 30),(R u124 (R u107 Z2259 107) 124),Z3319,Z4090⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u124 Z1430 124),(R u121 Z2519 121),Z3689⟩,⟨(R u74 Z584 74),(R u94 Z1643 94),(R u120 Z2780 120),Z3928⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 (R u71 Z1997 71) 101),(R u124 Z3092 124),Z4016⟩,⟨(R u71 Z1175 71),Z2330,Z3384,Z4123⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1536 94),Z2614,Z3775⟩,⟨(R (R Z678 u10 10) u30 30),(R u36 Z1728 36),(R u120 Z2837 120),Z3950⟩,⟨Z932,(R u121 (R u107 Z2106 107) 121),(R u121 Z3132 121),Z4037⟩,⟨(R u120 Z1223 120),Z2362,Z3449,Z4157⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1564,Z2647,Z3854⟩,⟨Z759,(R u36 Z1840 36),(R (R u120 Z2911 120) u128 128),Z3970⟩,⟨(R u82 Z997 82),(R u107 Z2205 107),Z3211,Z4060⟩,⟨(R u121 Z1279 121),Z2382,Z3550,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u107 Z2414 107),Z3569⟩,⟨(R u65 Z430 65),Z1571,(R u120 Z2674 120),Z3875⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3978⟩,⟨(R u82 Z1011 82),(R (R u107 Z2222 107) u123 123),Z3252,Z4068⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1373,(R Z2484 u128 128),Z3652⟩,⟨(R u107 Z538 107),Z1600,(R u101 Z2740 101),Z3906⟩,⟨Z800,(R u101 Z1932 101),(R u121 Z2944 121),(R Z3999 u90 90)⟩,⟨(R u7 Z1137 7),(R u37 Z2278 37),Z3331,Z4099⟩⟩,⟨⟨(R Z270 u5 5),(R Z1441 u90 90),Z2547,Z3713⟩,⟨Z606,(R u37 (R u1 Z1677 1) 37),(R u120 Z2791 120),Z3937⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R Z2035 u56 56),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R Z4021 u90 90)⟩,⟨Z1193,Z2340,Z3424,Z4133⟩⟩,⟨⟨(R u7 Z340 7),(R u94 (R Z1547 u90 90) 94),Z2620,Z3783⟩,⟨(R u7 Z719 7),(R (R Z1760 u66 66) u100 100),Z2850,Z3958⟩,⟨Z952,(R (R Z2141 u10 10) u58 58),(R u121 Z3143 121),Z4044⟩,⟨Z1229,Z2369,Z3501,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1341,(R u107 Z2427 107),Z3577⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1582,(R u120 Z2680 120),Z3880⟩,⟨Z777,(R u101 Z1892 101),(R u57 Z2927 57),Z3982⟩,⟨Z1032,(R u36 Z2238 36),(R (R Z3260 u123 123) u128 128),Z4073⟩⟩,⟨⟨(R u36 Z157 36),(R Z1391 u123 123),Z2488,Z3660⟩,⟨(R (R Z569 u10 10) u28 28),(R u64 Z1615 64),Z2762,Z3914⟩,⟨Z804,(R u101 Z1937 101),(R u124 (R u121 Z2975 121) 124),Z4004⟩,⟨(R u7 Z1149 7),(R u101 Z2304 101),Z3337,Z4114⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1476 94),(R (R Z2565 u18 18) u58 58),Z3749⟩,⟨Z629,(R u101 (R u65 Z1703 65) 101),(R u120 Z2795 120),Z3941⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2059 u100 100),(R (R u124 Z3104 124) u128 128),(R Z4027 u90 90)⟩,⟨(R Z1205 u56 56),Z2345,Z3433,Z4139⟩⟩,⟨⟨(R u71 Z367 71),Z1554,Z2630,Z3792⟩,⟨(R u71 Z739 71),(R Z1814 u100 100),(R u120 Z2891 120),(R Z3962 u90 90)⟩,⟨Z969,Z2154,(R u64 Z3160 64),Z4050⟩,⟨(R u57 Z1245 57),Z2373,Z3512,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R Z1362 u28 28),(R u64 Z2451 64),Z3613⟩,⟨Z496,Z1586,(R u124 Z2688 124),Z3896⟩,⟨Z788,(R u101 Z1899 101),(R u121 Z2932 121),Z3988⟩,⟨Z1076,(R u107 Z2253 107),(R u64 Z3274 64),Z4085⟩⟩,⟨⟨(R u36 Z161 36),Z1426,(R u57 Z2499 57),Z3666⟩,⟨(R u74 Z575 74),(R u94 Z1633 94),Z2773,Z3925⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1973 7) 37),(R u57 Z3010 57),Z4011⟩,⟨(R u71 Z1167 71),(R u101 Z2316 101),Z3372,Z4120⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1530 94),Z2588,Z3759⟩,⟨Z667,(R u36 Z1724 36),Z2806,Z3945⟩,⟨Z922,(R u121 (R u107 Z2093 107) 121),(R u57 Z3118 57),(R Z4033 u90 90)⟩,⟨(R u120 Z1215 120),Z2356,Z3439,Z4152⟩⟩,⟨⟨Z387,Z1558,(R Z2644 u123 123),Z3833⟩,⟨(R u71 Z749 71),(R u36 Z1828 36),(R (R u120 Z2907 120) u128 128),Z3966⟩,⟨(R (R Z992 u18 18) u28 28),(R u107 Z2197 107),(R u94 Z3202 94),Z4056⟩,⟨(R u121 Z1274 121),Z2378,Z3521,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1366 u28 28),Z2468,Z3618⟩,⟨Z525,Z1594,(R u37 Z2716 37),Z3902⟩,⟨Z796,(R u37 Z1908 37),(R u121 Z2940 121),Z3993⟩,⟨(R (R Z1101 u18 18) u30 30),(R u124 Z2261 124),Z3321,Z4091⟩⟩,⟨⟨Z261,Z1437,(R u121 Z2523 121),Z3707⟩,⟨(R u74 Z588 74),(R u94 Z1644 94),(R u120 Z2781 120),Z3929⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1999 71) 101),(R u124 Z3093 124),(R Z4017 u90 90)⟩,⟨Z1182,Z2332,Z3385,Z4128⟩⟩,⟨⟨Z334,(R u94 Z1540 94),Z2615,Z3776⟩,⟨(R u94 (R u74 Z690 74) 94),Z1729,(R u120 Z2839 120),Z3951⟩,⟨Z935,Z2117,(R u121 Z3136 121),Z4039⟩,⟨(R u120 Z1224 120),Z2365,Z3452,Z4160⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1565,(R u36 Z2650 36),Z3861⟩,⟨Z764,(R u36 Z1841 36),(R u57 Z2919 57),Z3971⟩,⟨(R u82 Z998 82),(R (R u107 Z2217 107) u123 123),(R u64 Z3218 64),Z4063⟩,⟨(R u121 Z1280 121),(R Z2404 u43 43),Z3563,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R u107 Z2415 107),Z3570⟩,⟨(R u74 Z470 74),Z1572,(R u124 Z2675 124),Z3876⟩,⟨Z774,(R u101 Z1889 101),(R u57 Z2924 57),Z3979⟩,⟨Z1021,Z2223,Z3257,Z4069⟩⟩,⟨⟨Z141,Z1384,(R Z2485 u128 128),Z3653⟩,⟨Z540,Z1603,(R u101 Z2742 101),Z3908⟩,⟨Z801,(R u101 Z1933 101),(R (R u121 Z2945 121) u123 123),Z4000⟩,⟨(R u7 Z1139 7),(R u37 Z2285 37),Z3333,Z4100⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1447,Z2553,Z3715⟩,⟨Z609,(R u37 (R u1 Z1678 1) 37),(R u120 Z2792 120),Z3938⟩,⟨(R u82 (R Z913 u66 66) 82),(R u120 Z2051 120),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R Z4023 u90 90)⟩,⟨Z1194,Z2341,Z3425,Z4134⟩⟩,⟨⟨(R u7 Z341 7),(R u94 (R Z1551 u90 90) 94),Z2623,Z3784⟩,⟨(R u7 Z722 7),(R (R Z1761 u66 66) u100 100),Z2858,Z3959⟩,⟨Z954,(R (R Z2142 u10 10) u58 58),(R u121 Z3144 121),Z4045⟩,⟨Z1235,Z2370,Z3508,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1358,Z2432,Z3578⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1583,(R u124 Z2682 124),Z3881⟩,⟨Z780,(R u101 Z1895 101),(R u57 Z2928 57),Z3983⟩,⟨(R Z1046 u5 5),(R u36 Z2241 36),(R (R Z3262 u123 123) u128 128),Z4074⟩⟩,⟨⟨Z158,(R Z1392 u123 123),(R u57 Z2490 57),Z3661⟩,⟨(R (R Z570 u10 10) u28 28),(R u64 Z1616 64),Z2770,Z3920⟩,⟨Z805,(R u101 Z1939 101),(R u121 Z2977 121),Z4007⟩,⟨(R u71 Z1161 71),(R u101 Z2307 101),Z3338,Z4115⟩⟩,⟨⟨(R u71 Z322 71),Z1499,(R (R Z2566 u18 18) u58 58),Z3753⟩,⟨Z632,(R u101 (R u65 Z1704 65) 101),Z2796,(R Z3942 u90 90)⟩,⟨Z917,Z2064,Z3105,(R Z4028 u90 90)⟩,⟨(R Z1206 u56 56),Z2346,Z3434,Z4147⟩⟩,⟨⟨(R u71 Z368 71),Z1555,Z2639,Z3816⟩,⟨(R u71 Z740 71),(R u36 Z1822 36),(R u120 Z2892 120),Z3963⟩,⟨Z970,(R u74 Z2156 74),(R u64 Z3172 64),Z4052⟩,⟨(R u57 Z1248 57),Z2374,Z3514,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1363 u28 28),Z2457,Z3614⟩,⟨Z499,Z1588,(R u124 (R u120 Z2691 120) 124),Z3897⟩,⟨Z790,(R u101 Z1901 101),(R u121 Z2933 121),Z3989⟩,⟨Z1080,(R u124 (R u107 Z2255 107) 124),(R u64 Z3280 64),Z4086⟩⟩,⟨⟨Z184,(R u124 Z1427 124),(R u57 Z2503 57),Z3668⟩,⟨Z578,(R u94 Z1634 94),(R Z2776 u56 56),Z3926⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57),Z4012⟩,⟨(R u71 Z1172 71),Z2325,Z3373,Z4121⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1534 94),Z2594,Z3762⟩,⟨(R (R Z673 u10 10) u30 30),(R u36 Z1726 36),(R u120 Z2833 120),Z3947⟩,⟨Z924,(R u121 Z2096 121),(R u57 Z3123 57),Z4034⟩,⟨(R u120 Z1217 120),Z2358,Z3443,Z4153⟩⟩,⟨⟨(R u1 Z398 1),Z1559,(R Z2645 u123 123),Z3839⟩,⟨(R u71 Z751 71),(R u36 Z1831 36),(R (R u120 Z2909 120) u128 128),Z3967⟩,⟨(R (R Z994 u18 18) u28 28),(R u107 Z2201 107),(R u94 Z3204 94),Z4058⟩,⟨(R u121 Z1276 121),Z2380,Z3531,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1367,Z2470,Z3619⟩,⟨(R u107 Z526 107),Z1595,(R u101 Z2729 101),(R Z3903 u90 90)⟩,⟨Z797,(R u37 Z1910 37),(R u121 Z2941 121),Z3994⟩,⟨(R (R Z1102 u18 18) u30 30),Z2262,Z3322,Z4092⟩⟩,⟨⟨Z264,(R u124 Z1438 124),(R u121 Z2525 121),Z3708⟩,⟨Z597,(R Z1657 u128 128),(R u120 Z2783 120),Z3930⟩,⟨(R u82 Z891 82),(R u101 (R u71 Z2000 71) 101),(R u124 Z3094 124),(R Z4018 u90 90)⟩,⟨Z1183,Z2333,Z3386,Z4129⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1541 94),Z2616,Z3778⟩,⟨(R u7 Z710 7),Z1730,(R u120 Z2841 120),Z3953⟩,⟨Z940,Z2119,(R u121 Z3137 121),Z4040⟩,⟨(R u120 Z1226 120),Z2366,Z3456,Z4161⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1566,Z2651,Z3866⟩,⟨Z765,(R u36 Z1842 36),(R u57 Z2920 57),Z3973⟩,⟨(R u82 Z1000 82),(R (R u107 Z2219 107) u123 123),Z3226,Z4064⟩,⟨(R Z1282 u90 90),(R Z2408 u43 43),Z3564,(R Z1282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2418,Z3572⟩,⟨(R u74 Z473 74),Z1580,Z2677,Z3877⟩,⟨Z775,(R u101 Z1890 101),(R u57 Z2925 57),Z3980⟩,⟨Z1025,(R u36 Z2234 36),(R (R Z3258 u123 123) u128 128),Z4070⟩⟩,⟨⟨Z155,(R Z1389 u123 123),(R Z2486 u128 128),Z3656⟩,⟨Z546,Z1605,Z2753,Z3909⟩,⟨Z802,(R u101 Z1934 101),(R u124 (R u121 Z2973 121) 124),Z4001⟩,⟨(R u7 Z1141 7),(R u37 Z2294 37),Z3334,Z4101⟩⟩,⟨⟨(R u71 Z319 71),(R Z1469 u30 30),(R Z2562 u58 58),Z3733⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120),Z3939⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u120 Z2053 120),(R u124 (R Z3102 u123 123) 124),(R Z4024 u90 90)⟩,⟨Z1196,Z2342,Z3427,Z4135⟩⟩,⟨⟨(R u7 Z342 7),(R u94 (R Z1552 u90 90) 94),Z2626,Z3786⟩,⟨(R u7 Z723 7),Z1765,(R u120 Z2886 120),Z3960⟩,⟨Z964,(R (R Z2143 u10 10) u58 58),(R u121 Z3150 121),Z4048⟩,⟨(R u57 Z1239 57),Z2371,Z3509,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1360,Z2435,Z3579⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1584,(R u124 (R u120 Z2684 120) 124),Z3882⟩,⟨Z782,(R u101 Z1896 101),(R (R u57 Z2929 57) u58 58),Z3984⟩,⟨(R Z1049 u5 5),(R u107 Z2250 107),(R u64 Z3267 64),Z4077⟩⟩,⟨⟨(R u36 Z159 36),(R Z1393 u123 123),(R u57 Z2493 57),Z3663⟩,⟨(R Z571 u28 28),(R u64 Z1626 64),Z2771,Z3921⟩,⟨Z806,(R u37 (R u7 Z1962 7) 37),(R u121 Z2978 121),Z4008⟩,⟨(R u71 Z1163 71),(R u101 Z2310 101),Z3339,Z4118⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1528 94),(R (R Z2567 u18 18) u58 58),Z3754⟩,⟨(R Z647 u69 69),Z1712,Z2797,Z3943⟩,⟨Z919,(R u57 Z2070 57),(R u57 Z3106 57),(R Z4029 u90 90)⟩,⟨(R u120 Z1212 120),Z2348,Z3436,Z4148⟩⟩,⟨⟨(R u71 Z369 71),Z1556,(R Z2641 u123 123),Z3823⟩,⟨(R u71 Z742 71),(R u36 Z1825 36),(R u120 Z2904 120),Z3964⟩,⟨Z976,(R u74 Z2158 74),(R (R Z3183 u30 30) u58 58),Z4054⟩,⟨(R u57 Z1250 57),Z2375,Z3515,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1364 u28 28),Z2462,Z3615⟩,⟨(R Z515 u43 43),Z1589,Z2700,Z3898⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121),Z3990⟩,⟨Z1092,(R u107 Z2256 107),Z3318,Z4089⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R u124 Z1429 124),(R u121 Z2516 121),Z3670⟩,⟨Z579,Z1637,(R Z2777 u56 56),Z3927⟩,⟨(R u82 (R u65 Z845 65) 82),(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57),Z4015⟩,⟨(R u71 Z1174 71),Z2329,Z3382,Z4122⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1535 94),Z2604,Z3763⟩,⟨(R (R Z675 u10 10) u30 30),(R u36 Z1727 36),(R u120 Z2834 120),Z3949⟩,⟨Z926,(R u121 (R u107 Z2102 107) 121),(R u57 Z3124 57),Z4035⟩,⟨(R u120 Z1221 120),Z2361,Z3446,Z4156⟩⟩,⟨⟨(R u1 Z405 1),Z1560,(R Z2646 u123 123),Z3841⟩,⟨Z758,(R u36 Z1839 36),(R (R u120 Z2910 120) u128 128),Z3969⟩,⟨(R (R Z996 u18 18) u28 28),(R u107 Z2203 107),(R Z3205 u128 128),Z4059⟩,⟨(R u121 Z1277 121),Z2381,Z3545,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1370,Z2472,Z3620⟩,⟨(R u107 Z529 107),Z1597,(R u101 Z2734 101),(R Z3904 u90 90)⟩,⟨Z798,(R u37 Z1911 37),(R u121 Z2942 121),Z3997⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u124 Z2265 124),Z3324,Z4093⟩⟩,⟨⟨Z267,(R u124 Z1439 124),(R u121 Z2529 121),Z3710⟩,⟨Z602,(R u37 (R u1 Z1666 1) 37),Z2784,Z3935⟩,⟨(R u82 Z894 82),Z2011,(R u124 Z3098 124),(R Z4019 u90 90)⟩,⟨Z1184,Z2335,Z3388,Z4130⟩⟩,⟨⟨(R u7 Z336 7),(R u94 Z1542 94),Z2618,Z3780⟩,⟨(R u7 Z713 7),Z1732,Z2843,Z3954⟩,⟨Z948,(R Z2138 u58 58),(R u121 Z3138 121),Z4041⟩,⟨(R u120 Z1227 120),Z2367,Z3458,Z4167⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1568,(R u36 Z2657 36),Z3868⟩,⟨Z769,(R u36 Z1843 36),(R u57 Z2921 57),Z3974⟩,⟨Z1001,(R (R u107 Z2220 107) u123 123),Z3237,Z4065⟩,⟨(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),(R u107 Z2409 107),Z3566,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
