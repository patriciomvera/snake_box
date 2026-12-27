import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2062404 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1024045) (lf 8892402629997261095088) (lf 123159530176596)) (node (lf 116558702747780) (lf 8707854109071898083468) (lf 141304224751857) (lf 116558702747780)) (node (lf 99517413499013) (lf 121510733455517) (lf 3473729) (lf 99517413499013)) (node (lf 16040583343) (lf 136905372803273) (lf 3408255) (lf 16040583343))) (node (node (lf 2751537157) (lf 139650796044462) (lf 1728691) (lf 2064508)) (node (lf 121506840682651) (lf 6107603027) (lf 3449251) (lf 121506840682651)) (node (lf 10920688686960707141640) (lf 1576312652513886238) (lf 3211601) (lf 10920688686960707141640)) (node (lf 132503030833321) (lf 16040943787) (lf 94569274638376) (lf 132503030833321))) (node (node (lf 95118293049477) (lf 15503794375) (lf 8523833451) (lf 95118293049477)) (node (lf 6509830175) (lf 1777875) (lf 3424537) (lf 6509830175)) (node (lf 102816082649251) (lf 7181459491) (lf 3490145) (lf 102816082649251)) (node (lf 1466531) (lf 1135039063399415980) (lf 123156845821996) (lf 1466531))) (node (node (lf 11879456905) (lf 1794253) (lf 14093884496544902529086) (lf 11879456905)) (node (lf 11476967587) (lf 6241869851) (lf 3391789) (lf 11476967587)) (node (lf 1062944631225090188) (lf 1908841) (lf 3539313) (lf 1062944631225090188)) (node (lf 16711622837) (lf 140203907735727) (lf 139650057355316) (lf 16711622837)))) (node (node (node (lf 2483101701) (lf 4228341807) (lf 1007735) (lf 136353669906516)) (node (lf 18790645768) (lf 53331750395921) (lf 1157564759124410608) (lf 18790645768)) (node (lf 1324114368627277863) (lf 139103322218701) (lf 3178821) (lf 1324114368627277863)) (node (lf 7583703087) (lf 1117020816129196200) (lf 94568469331996) (lf 7583703087))) (node (node (lf 9740205152083120300036) (lf 1613893) (lf 8523800679) (lf 138553901154406)) (node (lf 121506572181645) (lf 1794259) (lf 3178761) (lf 121506572181645)) (node (lf 8560118009301034123428) (lf 17114587355) (lf 3473749) (lf 8560118009301034123428)) (node (lf 1080961229026328720) (lf 68727060930667) (lf 116559507521576) (lf 1080961229026328720))) (node (node (lf 148437157003280) (lf 57729796874249) (lf 2072701) (lf 148437157003280)) (node (lf 6509830173) (lf 1827015) (lf 3195163) (lf 6509830173)) (node (lf 1053944579064422562) (lf 128658297348258) (lf 3391851) (lf 1053944579064422562)) (node (lf 1387137825643986964) (lf 69826572574827) (lf 136350985551916) (lf 1387137825643986964))) (node (node (lf 7674638256168252833928) (lf 1679437) (lf 141304358887615) (lf 7674638256168252833928)) (node (lf 8338730055520019054755) (lf 14698569883) (lf 3391797) (lf 8338730055520019054755)) (node (lf 7449468971) (lf 66527500755017) (lf 3408249) (lf 7449468971)) (node (lf 94905178124557991190806554) (lf 1144046262788374702) (lf 1523770) (lf 94905178124557991190806554)))) (node (node (node (lf 13221568645) (lf 8523341855) (lf 1007699) (lf 126458870415456)) (node (lf 10404369013426366930962) (lf 12396644407632368042000) (lf 1157563659344281824) (lf 10404369013426366930962)) (node (lf 11745435815) (lf 121510330736797) (lf 3342663) (lf 11745435815)) (node (lf 3288670225) (lf 7315742763) (lf 116558702215196) (lf 3288670225))) (node (node (lf 92368641532036) (lf 112713432342661) (lf 25233924200) (lf 139654083887216)) (node (lf 990878240020267148) (lf 1531274456545771540) (lf 3211535) (lf 990878240020267148)) (node (lf 8560118009301034107016) (lf 1585320401457348640) (lf 3277149) (lf 8560118009301034107016)) (node (lf 3557187619) (lf 13429788191944845393964) (lf 131952670539816) (lf 3557187619))) (node (node (lf 1140957193) (lf 8560262142083443769540) (lf 17181941980) (lf 1140957193)) (node (lf 6509830161) (lf 16711885013) (lf 3391779) (lf 6509830161)) (node (lf 90673421184014633310388236) (lf 108203214755541699262988326) (lf 3285391) (lf 90673421184014633310388236)) (node (lf 99517749035156) (lf 69826438324327) (lf 109963242962996) (lf 99517749035156))) (node (node (lf 5704491029) (lf 5436448781) (lf 140754602934462) (lf 5704491029)) (node (lf 29139809902597) (lf 53332555767885) (lf 3195197) (lf 29139809902597)) (node (lf 11879702699) (lf 62129453998121) (lf 3506553) (lf 11879702699)) (node (lf 483381) (lf 62129856716849) (lf 139650460008506) (lf 483381)))) (node (node (node (lf 13221666949) (lf 12819325103) (lf 679987) (lf 139653010145376)) (node (lf 1286173) (lf 132505178579089) (lf 3252619) (lf 1286173)) (node (lf 1384489) (lf 8265136760400524181660) (lf 3260747) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 16040960235) (lf 131951865233436) (lf 91882494582086001678942224))) (node (node (lf 95117487743109) (lf 116561924366468) (lf 140754200232120) (lf 95117487743109)) (node (lf 6375858207) (lf 990910679573217476) (lf 3326223) (lf 6375858207)) (node (lf 102816082665643) (lf 8302034753247350751392) (lf 3318163) (lf 102816082665643)) (node (lf 1482931) (lf 139104396091597) (lf 98967589650476) (lf 1482931))) (node (node (lf 5436219409) (lf 8560262142083443769480) (lf 69827243663455) (lf 5436219409)) (node (lf 1335331) (lf 123709622493385) (lf 3424553) (lf 1335331)) (node (lf 130303739076749) (lf 1071984270166999238) (lf 3441009) (lf 130303739076749)) (node (lf 1515687) (lf 13503584176538450182190) (lf 126455917625396) (lf 1515687))) (node (node (lf 117108525670533) (lf 14832738501) (lf 141304359002337) (lf 117108525670533)) (node (lf 99517413499043) (lf 105181121531399715726917660) (lf 3350935) (lf 99517413499043)) (node (lf 11745452199) (lf 132506789404841) (lf 3391869) (lf 11745452199)) (node (lf 434221) (lf 13577312604388730732592) (lf 126457259802696) (lf 434221))))) (node (node (node (node (lf 1335429) (lf 1024029) (lf 9445818464107209818288) (lf 1736788)) (node (lf 116560313360516) (lf 1712209) (lf 141304224751841) (lf 116560313360516)) (node (lf 810740302977712260) (lf 139103053766813) (lf 3506497) (lf 810740302977712260)) (node (lf 1450033) (lf 136905372803241) (lf 3441023) (lf 1450033))) (node (node (lf 2751602697) (lf 516145) (lf 15168323762) (lf 2080894)) (node (lf 86322065875085) (lf 5704933395) (lf 3482023) (lf 86322065875085)) (node (lf 10920940892388331929636) (lf 1576329145188302878) (lf 3342673) (lf 10920940892388331929636)) (node (lf 132503030833297) (lf 15772442795) (lf 98967321215016) (lf 132503030833297))) (node (node (lf 112710479093893) (lf 15436677319) (lf 8523833435) (lf 112710479093893)) (node (lf 6509830175) (lf 1827033) (lf 3473689) (lf 6509830175)) (node (lf 129205167055019) (lf 15772475619) (lf 3514795) (lf 129205167055019)) (node (lf 12550824099) (lf 1080994218401956012) (lf 1409068) (lf 12550824099))) (node (node (lf 11879587985) (lf 1925325) (lf 14093884496544902398014) (lf 11879587985)) (node (lf 15235063971) (lf 14967087323) (lf 3522861) (lf 15235063971)) (node (lf 1062946280693858444) (lf 66528037642343) (lf 3391859) (lf 1062946280693858444)) (node (lf 16711622825) (lf 140203773485287) (lf 109963645616186) (lf 16711622825)))) (node (node (node (lf 4630814725) (lf 4228341791) (lf 974931) (lf 138552693194836)) (node (lf 18790744072) (lf 62128917192777) (lf 1157564759124410592) (lf 18790744072)) (node (lf 1324114368627269666) (lf 123709890863261) (lf 3195205) (lf 1324114368627269666)) (node (lf 3288703017) (lf 1925227) (lf 98966515908636) (lf 3288703017))) (node (node (lf 92918464454789) (lf 46734143692805) (lf 2039929) (lf 139653412798566)) (node (lf 720662262378037388) (lf 1744981) (lf 3178765) (lf 720662262378037388)) (node (lf 8560081976655523119240) (lf 139653010940122) (lf 3490133) (lf 8560081976655523119240)) (node (lf 1080961229026295952) (lf 62129722712109) (lf 123156577386536) (lf 1080961229026295952))) (node (node (lf 1433745) (lf 12101532526851584983048) (lf 8389501021) (lf 1433745)) (node (lf 270353) (lf 122060287918278) (lf 3277083) (lf 270353)) (node (lf 1417261) (lf 1892455) (lf 3244397) (lf 1417261)) (node (lf 101167217918116) (lf 62129856929839) (lf 138550008840236) (lf 101167217918116))) (node (node (lf 1220629) (lf 5436448837) (lf 141304358756543) (lf 1220629)) (node (lf 1351717) (lf 999920078253867162) (lf 3506485) (lf 1351717)) (node (lf 4228243495) (lf 66527500754985) (lf 3424633) (lf 4228243495)) (node (lf 104466155454634) (lf 1144046262788341934) (lf 126456320278586) (lf 104466155454634)))) (node (node (node (lf 11074117765) (lf 69823216705583) (lf 1007667) (lf 131956428636256)) (node (lf 120409073885339) (lf 12396716465226405969936) (lf 3162371) (lf 120409073885339)) (node (lf 15503532199) (lf 139103053717661) (lf 3424585) (lf 15503532199)) (node (lf 7583703081) (lf 7449960547) (lf 123155772080156) (lf 7583703081))) (node (node (lf 109962438189188) (lf 117111478853765) (lf 141303956185305) (lf 138555109113976)) (node (lf 990879889489035404) (lf 1531270608053633044) (lf 3244303) (lf 990879889489035404)) (node (lf 1400875) (lf 1585320401457250336) (lf 3162463) (lf 1400875)) (node (lf 3557187603) (lf 139104396091627) (lf 136350717116456) (lf 3557187603))) (node (node (lf 2214731785) (lf 7969930299079227113608) (lf 16980476124) (lf 2214731785)) (node (lf 123705863938193) (lf 15101272265) (lf 3457315) (lf 123705863938193)) (node (lf 97318390292645) (lf 131407277777123) (lf 3309935) (lf 97318390292645)) (node (lf 101167217803412) (lf 69826438324271) (lf 116560312827956) (lf 101167217803412))) (node (node (lf 5704425477) (lf 6241755205) (lf 140203706269886) (lf 5704425477)) (node (lf 10773132750418740527108) (lf 68725987057749) (lf 3277117) (lf 10773132750418740527108)) (node (lf 11879702695) (lf 66527500509225) (lf 3539321) (lf 11879702695)) (node (lf 483373) (lf 13577312605488510992432) (lf 116561655005256) (lf 483373)))) (node (node (node (lf 13221798021) (lf 17114325179) (lf 13651140118577370775602) (lf 1884262)) (node (lf 2214830101) (lf 132506252353737) (lf 3285391) (lf 2214830101)) (node (lf 26940786647049) (lf 1826911) (lf 3293515) (lf 26940786647049)) (node (lf 97318524526761) (lf 15906726115) (lf 136349911810076) (lf 97318524526761))) (node (node (lf 95118293082253) (lf 1630279) (lf 136904768684216) (lf 95118293082253)) (node (lf 10551960982613844549658) (lf 990910679573217428) (lf 3490065) (lf 10551960982613844549658)) (node (lf 102815948431523) (lf 9445746397716005126304) (lf 3375457) (lf 102815948431523)) (node (lf 12550840499) (lf 139104396091565) (lf 102266124582956) (lf 12550840499))) (node (node (lf 82209907429036952849055752) (lf 876621) (lf 69826975227967) (lf 82209907429036952849055752)) (node (lf 2617548835) (lf 136903762026697) (lf 3457321) (lf 2617548835)) (node (lf 792728653582860428) (lf 1071984270166999206) (lf 3457393) (lf 792728653582860428)) (node (lf 1564839) (lf 132507192090855) (lf 131953475846196) (lf 1564839))) (node (node (lf 117110136348821) (lf 15906480325) (lf 141304358969585) (lf 117110136348821)) (node (lf 99517413531813) (lf 139103322218715) (lf 3375425) (lf 99517413531813)) (node (lf 12819226795) (lf 136904835915977) (lf 3416479) (lf 12819226795)) (node (lf 434205) (lf 141303419363505) (lf 131954818023496) (lf 434205))))) (node (node (node (node (lf 1327236) (lf 11658900732827557789724) (lf 9445818464106941382832) (lf 126458065109076)) (node (lf 2214764553) (lf 53331750395977) (lf 141304224686305) (lf 2214764553)) (node (lf 56627600613411) (lf 139103322218709) (lf 3522881) (lf 56627600613411)) (node (lf 3288719405) (lf 132506789159081) (lf 3539327) (lf 3288719405))) (node (node (lf 4899086345) (lf 516129) (lf 8523817079) (lf 131956831289446)) (node (lf 121506572230805) (lf 1745107) (lf 3514795) (lf 121506572230805)) (node (lf 10920940892388331929608) (lf 15101321435) (lf 3391829) (lf 10920940892388331929608)) (node (lf 132503030800529) (lf 1071986469458690218) (lf 102265856147496) (lf 132503030800529))) (node (node (lf 112711552966797) (lf 44535120453641) (lf 8523833403) (lf 112711552966797)) (node (lf 270365) (lf 1777863) (lf 3490073) (lf 270365)) (node (lf 129205167022243) (lf 15504007331) (lf 3539297) (lf 129205167022243)) (node (lf 1482805) (lf 1135039063399170220) (lf 126455380754476) (lf 1482805))) (node (node (lf 14027071633) (lf 1925339) (lf 14093884496544365527102) (lf 14027071633)) (node (lf 11476983971) (lf 14832853147) (lf 3178801) (lf 11476983971)) (node (lf 1433647) (lf 62129454243913) (lf 3252619) (lf 1433647)) (node (lf 136901614280873) (lf 140203773452463) (lf 116560715481146) (lf 136901614280873)))) (node (node (node (lf 10000343173) (lf 8523341883) (lf 974899) (lf 139652204838996)) (node (lf 153933775536136) (lf 53331750363153) (lf 1157564759124345056) (lf 153933775536136)) (node (lf 11342766243) (lf 139103322218653) (lf 3227973) (lf 11342766243)) (node (lf 3288702993) (lf 7449976939) (lf 102265050841116) (lf 3288702993))) (node (node (lf 110510650499205) (lf 1459208065542299652) (lf 206716307161192) (lf 136355548954736)) (node (lf 990879889489084564) (lf 51132995510293) (lf 3326221) (lf 990879889489084564)) (node (lf 8560118005452542083208) (lf 1843297) (lf 3539285) (lf 8560118005452542083208)) (node (lf 1080961228892078224) (lf 68727060930637) (lf 1376296) (lf 1080961228892078224))) (node (node (lf 1425552) (lf 12101532530700077023240) (lf 1711436586065690716) (lf 1425552)) (node (lf 6509830161) (lf 15101272277) (lf 3326235) (lf 6509830161)) (node (lf 3288703013) (lf 108203214782563847118798918) (lf 3309933) (lf 3288703013)) (node (lf 101167217918100) (lf 69826572574823) (lf 139649520484396) (lf 101167217918100))) (node (node (lf 5704425491) (lf 6241787981) (lf 140754603065566) (lf 5704425491)) (node (lf 29139809902627) (lf 1810525) (lf 3522869) (lf 29139809902627)) (node (lf 7449468967) (lf 66528037642313) (lf 3449251) (lf 7449468967)) (node (lf 104466155454618) (lf 1974385) (lf 131953878499386) (lf 104466155454618)))) (node (node (node (lf 13221601413) (lf 69823216705567) (lf 811091) (lf 136354475212896)) (node (lf 14631010459) (lf 114912724066449) (lf 3195139) (lf 14631010459)) (node (lf 15503515811) (lf 139103053652125) (lf 3490121) (lf 15503515811)) (node (lf 62125695639569) (lf 7449960491) (lf 1277980) (lf 62125695639569))) (node (node (lf 1155085) (lf 112163609419908) (lf 140754200363224) (lf 139654620758136)) (node (lf 4228128799) (lf 1531274456545656852) (lf 3260687) (lf 4228128799)) (node (lf 25841543503907) (lf 1585320401323032608) (lf 3211615) (lf 25841543503907)) (node (lf 3959840803) (lf 132507057873069) (lf 138549740404776) (lf 3959840803))) (node (node (lf 3288473609) (lf 8560226109437932765320) (lf 140754468831452) (lf 3288473609)) (node (lf 15033704604) (lf 16711950553) (lf 3178789) (lf 15033704604)) (node (lf 130304007577771) (lf 128108608643271) (lf 3342703) (lf 130304007577771)) (node (lf 12819308711) (lf 69826438291503) (lf 123157382692916) (lf 12819308711))) (node (node (lf 5704687637) (lf 14832771277) (lf 141304359002361) (lf 5704687637)) (node (lf 95119098552483) (lf 53332555767837) (lf 3326269) (lf 95119098552483)) (node (lf 12819243183) (lf 136905372803303) (lf 3187075) (lf 12819243183)) (node (lf 483357) (lf 13577312605488510795824) (lf 123158724870216) (lf 483357)))) (node (node (node (lf 7231862348606289805445) (lf 140200551866543) (lf 1859795) (lf 1966192)) (node (lf 6241361941) (lf 123709085524113) (lf 3326211) (lf 6241361941)) (node (lf 57727112224777) (lf 69825498701915) (lf 3342667) (lf 57727112224777)) (node (lf 132503030849709) (lf 15906726059) (lf 138548935098396) (lf 132503030849709))) (node (node (lf 112710479126669) (lf 21878079559) (lf 1153058409375531192) (lf 112710479126669)) (node (lf 1318945) (lf 972894631594852500) (lf 3375385) (lf 1318945)) (node (lf 129204227498147) (lf 9445746397715736690848) (lf 3408225) (lf 129204227498147)) (node (lf 12148170915) (lf 132507057627309) (lf 109962706092076) (lf 12148170915))) (node (node (lf 10805715085) (lf 876635) (lf 69826975096895) (lf 10805715085)) (node (lf 87650737709102135901454371) (lf 136904298930377) (lf 3506473) (lf 87650737709102135901454371)) (node (lf 1062946280693907620) (lf 1044962122311188646) (lf 3482023) (lf 1062946280693907620)) (node (lf 104465954128038) (lf 140203907735787) (lf 136351522422836) (lf 104465954128038))) (node (node (lf 117110136283269) (lf 13758931085) (lf 141304358969569) (lf 117110136283269)) (node (lf 95119098552453) (lf 123709890977949) (lf 3408193) (lf 95119098552453)) (node (lf 16040452267) (lf 136904835915945) (lf 3359103) (lf 16040452267)) (node (lf 1024053) (lf 141303419347177) (lf 136352864600136) (lf 1024053))))) (node (node (node (node (lf 1409359877) (lf 1564735) (lf 9445818463007429755056) (lf 131955623329876)) (node (lf 18790744084) (lf 62128917192781) (lf 141303956250849) (lf 18790744084)) (node (lf 56628003282983) (lf 123709890928797) (lf 3547567) (lf 56628003282983)) (node (lf 3288719401) (lf 136904835670185) (lf 92369446043676) (lf 3288719401))) (node (node (lf 4899282953) (lf 175926021586976) (lf 8121147495) (lf 136354877866086)) (node (lf 88521223348365) (lf 14698586323) (lf 3547567) (lf 88521223348365)) (node (lf 10920940892388331913224) (lf 17114603743) (lf 3424597) (lf 10920940892388331913224)) (node (lf 1080961229026328744) (lf 1941613) (lf 109962437656616) (lf 1080961229026328744))) (node (node (lf 918828891648401540) (lf 44535120437257) (lf 8255135803) (lf 918828891648401540)) (node (lf 6509830173) (lf 1728711) (lf 3522841) (lf 6509830173)) (node (lf 1053937981860438178) (lf 15772442787) (lf 3359079) (lf 1053937981860438178)) (node (lf 3557072917) (lf 1957999) (lf 131952938975276) (lf 3557072917))) (node (node (lf 14027202705) (lf 15705260236) (lf 14093884494345342271550) (lf 14027202705)) (node (lf 15235113123) (lf 14967070875) (lf 3309873) (lf 15235113123)) (node (lf 7449485359) (lf 62129454243881) (lf 3375481) (lf 7449485359)) (node (lf 1531963) (lf 1080995317913796782) (lf 123157785346106) (lf 1531963)))) (node (node (node (lf 11074084997) (lf 8523341871) (lf 1007715) (lf 1835104)) (node (lf 10404368998033204142098) (lf 62128917192721) (lf 1157564758855909600) (lf 10404368998033204142098)) (node (lf 127004935774371) (lf 139103053717709) (lf 3227975) (lf 127004935774371)) (node (lf 7583703085) (lf 7315742819) (lf 109961632350236) (lf 7583703085))) (node (node (lf 110512261111941) (lf 117111747322053) (lf 25233924214) (lf 138554572243056)) (node (lf 990879889489084556) (lf 1531274456545771588) (lf 3162383) (lf 990879889489084556)) (node (lf 8560118009301034123400) (lf 53332690051153) (lf 3244381) (lf 8560118009301034123400)) (node (lf 1466419) (lf 13429734148749316948012) (lf 126455112319016) (lf 1466419))) (node (node (lf 1187857) (lf 12101532530700077006856) (lf 17181941996) (lf 1187857)) (node (lf 794657) (lf 14564368585) (lf 3490079) (lf 794657)) (node (lf 7315234853) (lf 108203214782563847118798886) (lf 3211631) (lf 7315234853)) (node (lf 828761849185206420) (lf 69826572574767) (lf 102266661453876) (lf 828761849185206420))) (node (node (lf 3557007381) (lf 7315529805) (lf 140754603065534) (lf 3557007381)) (node (lf 29140078370853) (lf 53332555817045) (lf 3359035) (lf 29140078370853)) (node (lf 7449600047) (lf 66528037642281) (lf 3473785) (lf 7449600047)) (node (lf 102816283967642) (lf 62129856946257) (lf 138550948364346) (lf 102816283967642)))) (node (node (node (lf 11074183301) (lf 11732696719070832476190) (lf 811059) (lf 138553498501216)) (node (lf 14631256219) (lf 123709085556881) (lf 3227907) (lf 14631256219)) (node (lf 1035923583082487970) (lf 9298167940976811344076) (lf 3195211) (lf 1035923583082487970)) (node (lf 7583703057) (lf 109412288176133265261609002) (lf 126454307012636) (lf 7583703057))) (node (node (lf 9887797112474236461060) (lf 116561655931012) (lf 140754200363192) (lf 139654889193596)) (node (lf 6375612447) (lf 119311307530389) (lf 3293455) (lf 6375612447)) (node (lf 58826892337187) (lf 141302345441441) (lf 3277151) (lf 58826892337187)) (node (lf 3959840787) (lf 139104127639725) (lf 139649252048936) (lf 3959840787))) (node (node (lf 5435957257) (lf 8560262138234951729288) (lf 2089087) (lf 5435957257)) (node (lf 15033704592) (lf 16711885001) (lf 3227943) (lf 15033704592)) (node (lf 130303739125925) (lf 131407143526599) (lf 3375473) (lf 130303739125925)) (node (lf 1564857) (lf 13503521126143666995246) (lf 1474612) (lf 1564857))) (node (node (lf 99516339626117) (lf 15906513101) (lf 141304359002353) (lf 99516339626117)) (node (lf 99517145063587) (lf 68725718556749) (lf 3277119) (lf 99517145063587)) (node (lf 16040468655) (lf 132506789404873) (lf 3219847) (lf 16040468655)) (node (lf 1024059) (lf 13577312605488242360368) (lf 1638472) (lf 1024059)))) (node (node (node (lf 1122313) (lf 17114325167) (lf 1859763) (lf 2031736)) (node (lf 88521223397525) (lf 1728595) (lf 3350935) (lf 88521223397525)) (node (lf 57727649128457) (lf 69825498701855) (lf 3178833) (lf 57727649128457)) (node (lf 97318390276241) (lf 16040943843) (lf 139648446742556) (lf 97318390276241))) (node (node (lf 112711552868493) (lf 21878325319) (lf 8523849851) (lf 112711552868493)) (node (lf 270367) (lf 990909030104334484) (lf 3408153) (lf 270367)) (node (lf 129205167038635) (lf 9445746396616225063072) (lf 3440993) (lf 129205167038635)) (node (lf 1532083) (lf 139104127393965) (lf 116559775957036) (lf 1532083))) (node (node (lf 10805715081) (lf 181426532859980) (lf 69826438225983) (lf 10805715081)) (node (lf 11208532131) (lf 6376104027) (lf 3522857) (lf 11208532131)) (node (lf 1062946280693907596) (lf 1071984270166769830) (lf 3506545) (lf 1062946280693907596)) (node (lf 12416622761) (lf 140203907735783) (lf 138550545711156) (lf 12416622761))) (node (node (lf 98966516703364) (lf 15906611405) (lf 141304358904033) (lf 98966516703364)) (node (lf 99517145063557) (lf 139103053766869) (lf 3440961) (lf 99517145063557)) (node (lf 16040452263) (lf 128108608430249) (lf 3383707) (lf 16040452263)) (node (lf 368669) (lf 9445818464107210014896) (lf 138551887888456) (lf 368669))))))
set_option maxRecDepth 524288 in
private def p2062404 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d2a3a8c2d706f610ea3a7c429079a11823a6c0e308451d2e18e831f0ced1d2601180cd01191d1e0138371024d1d162e387438772099a3a0c2a305611cfe17883348e7b121422a46dd80ee00121cac44508c207a40b483950d9f01242a983d68d8f01dc05946b18baa15ee34980048aef0a1c33b456d899e15042b64575819e15b6013837105161b6c12782ad066912e60f985c10b8e033c0c98226818f031c17a84b90db9159612082528ac7009c363455d8a6e0c822adc31b08e112e614584c10e1108fe25c823e8a9315242c481f30b1915260fa81ff0b75125e240837508690d661f1835888d70cfc23583388367070c00241b1836206cc24b454384fe09ec15f45398c5604540024533837e086c0f5451b805601a228ac1c303dd144e09f82668a1f057c1da826689f30dcc367400189f2000227ac4f909e9133627c84cc895b13e4256425f8a72097a024c5390091135e2b284d68a17159428745078aee1ac224ac577092913c62bb850a89c715dc27844af8aea12ba26fc5750a65134e28384de89a3141c27144cf8ada144a20dc57b08350e5e2bd8396896715ec25940bb8a8602ea02dc54300b512ee2a1851481bb157406e44b78aba156a20dc56308350e5e2a4839684bf146c12f40dd89a60372259c4d101b902ee26780ba80b712ec02d4049896e0122257c4af00911276259804880031274000465d83be1972359c1bf0d6512861b684a08d930edc36446af837e1aba34ac1bd0d291cee10d8472887b121c21e4693837a1a4a38ec17d0e391ce605286c4896b12d40244495892a00022bfc36f0c3915e6179857889df15fc277468d80c61a3239bc43f084a15e62bc844c8a9f04ec0f5429d853a0ce228bc25f07ae145c2bb854e8e6b199c2b3473385c611c2398c32708e51cbe23f86a28c8706fc09f81ea89d310fc35f8643089912a603a84e90af615a4217840d081612a40e44685884e1a12396c19b0aa3067c026419d8346067402644b58aa212d2395c27f062d1ca617281ec8e4f007c12c4407880a101c13f87258732099a315c4250c55087e10f804c8e4706fc0f6472184ca0c5a38fc36f08591c761d081468e3703d409d815a8e3304ec0744717887e118a249c57509260002286c5650a1915ae2b5856d0ab11c561a284228e2707940e944a989520ac228ec313054a0afa262c51d04bd129626284a5085d1c460dd81d08e1f10ec21c838109191c361d384528c830a9416782ba8af315e4320842e8e170e8420044a1851610c4250856a8e1314fc19a470780ea023221ec38105ba10f2292c411056113a627485250e0b072420c82b08e070b5421c4351820a0d42272c4e5009113062b684c08e0315cc263c08d094f129c26346ff85a20aea258c4b100911bf603586d28df701ec0e6468f808a058226dc68f09b5128e25184da8df3012428f8575095d1bde1c382d708751bd60ef86f382260772375c0fb0dd513662b684d88dbb01c436e46f18cd60cd2328c4810ca11bbe24186188c9b049c113864d09b11bb632685128dd7077c0e546e989b6157426146e781d6072a372c0750dc7033c04346e1812e02c236fc2d708691b7606386db804e0232315c4270c551b6607581c88daf01d41594519877e1152086c10d03b9126e12f849b0a311b5602281628d9f009c21886cf01111b4e21886d1810e1b3e2b886cd8a861312365c64d09811b2609f81608d8f0dc4145824c8d870bfc36146c585ca025227bc1bb0395085e0248217096a154427b46c3854e0afa360c425085d1afe212842c8d7b065c14783f88d7707b417384728d730e641f4818102fa07aa029c05500a6089a233c2e706551196233840908c91ade206841308c505fe1b9843082ef05fc0bb812e8a4f15b429346b5890a1a2a359c04d0d5f04e435746b18a2e097a357c21903d51ab623a84508d57185c354c2010b811a9e10e804c8d4b11e4351c32708e11a8609d81ee8d3f0c4c15282ba8d2f07b434b81ee8cdf164c2ce859f0b1211e4337469d83f207c42dd469b8276057234cc1f903fa172a34bc17b00991a5607c81d08d2703e40e5469187be11ba347c4a30add129625285708d1b05d402640f781ee072a345c3bb089d128619a84a10a7d1a2632782268d0f0bd415a44c98aee1322270c57b09c1196e19a865b0a491a161b1842c8d07078421c468189fe128426080868cff0aa4211453b8cce14ea33ec1b9039519ee0dc81d08cf30d1c21146778092097c25885770a2d19d60f082d1087119ce11482bc8ce30c1c15d466f889e11441db864a8cdb0c4c228466b8a0615062a185408cb715ec29e45578cce155a2bec65b0af919a617a80c90661199e2bf857c8ccb18ec0e546638ada15aa330c2a50845197e18984528cbb06e408981dd06ba0d7c1a1818107d1196e2bf84fa89db129c2764659854a0b2a254c52b09d500a60248029095e15d4254465780f60742288c03b02c512e6288849f8092127c25c452b894a14aa328c3830ca105260b1815f01c2052232ac57b0af1194e0f084368ca3079421b45478afe151a327c56b0c9b15b427f44998002012424a85770961125e0008499092d141625385048c970bfc18782668c9315ec292464780d60742322c09303dd190e2bc86418af615a231fc57b09d11396257857509c918f6069804c8c7703dc31cc0ff0009) (q (ReplayFast.packedGroup 6 0x6400247858902194a3c1c305090611423c0c1b903c207323bfc1930e8d1df60fe81f70b9d14ae0fb852a8a0312dc280476d85a219623a1c1e50ab91be60bc86f88e0300142a7c1c30a9d1be607281468c63121c21a83750702090a309c1e30e05157607d84f68aa707ec2ef454d85720aec29bc019046914c60f087028a5707f410082030b9e16ec2c6876d075d14260dc81e1039a19f407c86dc867f121c14d82dd067d137e36e8596883706f400242a38eda19f20dbc1b70546106a26ac345022a0d6a1d7c1cb03a606f436e425f875e097c2a643d387a61182251c31b074211ca24dc6dd0b250bde17b83ad0899124e00585ac824b032c24e40db824e036c09244478316172a085c10b02490f6603686d28017002c31043cb8df20a42005c60300161142191c3bf04cd0c863a1861c85c30eec30e400b801617a2060c0c10da50ace07680b68417008c065808c841302640404105824e049426b80db021500d6139855c801700d4082800a83d31a540b4c101000905660b38460823f0bbc198410580e201ac0f984530cf6170c0ac805b81661652005c0350946016c0058023023e04141b7843101961c0208fc7490d9a0c8a005c11f020a0dbc21885690c92002a082c1050c62121430c410588f211dc309400b8016082c05f822a80170dbc218856f096e064c0058453074e0fe4079c26d04d60ad2005c36f086215cc2b784b709a6159c27781930a120314005841908220a8415180f30412114c1d383f3079605a426281e9099a023a079c19306de10c42b784b7095e13e426f400b818a13bc0c982b10566002c190825d088e0b8411281f308a60e9c1f980f302d205b40f48125036a06dc013849309bd03ce00581c5095e012426a84df0aa6009c3a383d9024a0414079432183260c8417c8531096a0f2c24d450986de10c42b984a70ade12dc0c986db0456082425784df88a6147c1d3829107f1047e08f852b064715c4218836f0645047e08f80c1041608ac191c623045b11dc30e422b86de064c3448430823f1de42058273056618140678783023e0084115808d0d9a1304281853f0a6d047e067811f0d9a130428185710a7e05fc29b411f819e1b6c046877d0862047c3c0822d04121424278822709be1484281832305261504199477d8ae615c428285410a6f1df425784b50a3e14dc149832306651df60c38209044d1de621787758ae614d625386e28993002c11643218e1a0fca005c0210016049a02dc425088a10bc2b385730ad213bc3338505094e19243bc820d08c611843be81f5032a016c371816507aa0f4c19085350992141c139841905461dfa139c2b104e60aca2aec49b0a620be20b2c1950ee9016e212845708560fb4109848f096a0cb42ae4035894605943c2806b00ea01c403680730bc2162c23c84770baa176c067836f032610c42b9857103e6141405985b9044e00d402082090416016c25880d909291e160f885e108f211dc2ea85db019e1e0e1b786d28f0312bc284822d004202223bfc08f07291de622280b5010d05962518425085e15cc28285670cce111410681f503e6118c0f8858b0b721df43bc806b00da01cc059803b0082036424a8165017e0c7c11385d5032612142ed41658962059402640d981b200123bcc425085e15cc282820d0efa129c3bd87788efb064406582268ef702fc0434779884a10bc2b48649088a159c333820d08c606542b981f1094e1b8c2ea84850bb6084c3bac4b50ab9065615082df0561033601180cd011502de25784b10a12125415182b1056609cc11640b5816a02dc231405b80460654147805a842b111418f82148427111410983cf08c1128e25187750b651dde02080048eeb16940f885a30b4a15ee0dc81e103e619f40e685a1002e15ea251c4a30bde18cc3b8c1f10ee2177a3b9c3810dbd1dc60f9876f8cfa172c3b6c1010ed703e400240df81be1d7a3b4c5df0ecf07c42f744a38946187a275c4eb0391020e04180b28ecb0ccc1f884648c0b0a8417782b0842b0854231457d8776114a2abc55707e5007e00f808c8947128c2f2857d03e2174a2bec5e508a207842418475090218043068607019e08340c9822709f613fc33384c109b215f430287510be6009c1b881ce89471d8c25144eb89d61b34043476383e217a23b0c20f04221272251c4a308a115d619a84c7898e15120e7c1b9024e03ac0e7806b011115b606780c50b2515860f985b88abf064c0678575044d128e240861d094617a22acc28b07ee15842ac855f094e15b23afc01700091d7619582ca8d6301c417a82b08973078421d44a3894612e226ec4ff09821b8a25cc4750972083431144b989ba06e40f0819308ea120c25c84fb09fe199c260875d0afa1ac430c475d8d6218423adc0eb0cf915f6222874e89bb064c23a85e10bb210a41e68445041a11842be84b88947064c24184a301d61d743af85750eb613723afc4750972083433e85e08ebb03ac33e85d48aeb140c2a084ff099e13042ba41d983b20d7226ec0eb0cfa1742251c4a309b91ac60e6806b0dc513763ad85f68947064c23a8483004e0dc409384dd09461b3425d85410a0212e410685750c3112e624084830972089c0fa80cf0baa164c0f081b90d6201dc0e6475b8ea21d660f085d68cfb078433e475785de0bc4262475585060cea3a9c28d050a) (ReplayFast.packedGroup 6 0x14041fb433b8c9e1e4a16fc30d08a90ade07e87da847302f404341d58582108a0d5c1df0ab904a60f1812882eb120c202417383f2175a0afc1e501ed02d61f58066813b16c42bf862c80cf04ec3f88067016a08e404e415b844a021a07ac5b70b5e16c42d983cd0d7e15ac1f940e980ea180a05ac19d077a057a04ec7f1027611ac29980830fd21f9407c815b02c2060c1d3861d0c4610fc2ab861a80cf000c350813b0fe2099c2a7834700ce057c1d2819d02ea0fac07a406780061a8413383b50c3a1fc423585ad0106000c3508267076a0e9c3f8813b08d6153c10383eb0fd2019c04e85330cfa1fea04ec7f10276000c350826708d60ed41f587e901060e9c2a7820701f21fe429985e080cf0fac00186a104ce0ed41d387f108d6153c0418449056e1ff41da87e9074e04ec28a8207068e11240e180f902b603a40b9806300ce013c29981d50912074c39c861f0326000c29c842d0ace15cc2b786670a0a12dc11383f907e6027419d831b0e2e188a04ec38b013a10fc2748463079e02d413682df0ced0276306861908920cb41798263086202cc2b4806b013905ce0ad80e902e606aa330c5050f250226374808887d7020c0fe813b03860d1408a80e901f2175a041c7f10276000c35087f300061a8433080828473081c2a740f58a660faa041c6210cf204ec3f8815f02c2070c0f5868d056e000c07c808302761fc40af816101ea070c0f581750356019c030820701c60adc00186a1061a0c5411c8267074a113c234848f07d615942fb86030c1e157c2d6456585ae159233cc7f50c3919861918620856f070c15b83450cc1043e087871888d71cb438d42b7856e153a20fc1fd0c650ade3f887ef083e000c350813b03861a3c15b815f0a1e200a15bc41f100204ec3f887ef0cf2070c347868d02ea1fd4026806709221224183846b01660adc21180e302c2200e1d387fc883f1fc420f871a900319b40e1868f0bae1ffe0fe86208ffb081c10d87e90fee188430e87fb8bc21fe60fe85d88bc31fe40fe85e08ff310fc0c985568fef168c0fe85b48feb04ec3f880030d421fce0ce850e8cf30a9416886788fe300ec35947ef80061a84189832308a51fb61db82668a1f057c1de850e8d1f03e432b467980061a840e1868f0fc619e413347eb8bb61d3c2ec47e98b5a186c1b3861c8d1f04ec00181a90d1e0ae405285148d1f04ec0e18003046a09ec3a6868e86e318741b885f68fcf07f42ed47e583fa175a3f1c22f06220ae23f0c23300f20af23efc01b00091e760f2879c8e4311d4056c44f04fe1142023c0ad01620174023426384c61c820e6c1bb03991a8604981b30d411d1e03a82b08e8301b43a044db86de10c426d8746880b0c3422843ff880a09dc1ff47dd828a14523edc04102c50276324865501391f6632487048faf04e40ad47d5812607b23e9c39d03d51f461d9844e8e33070c1a280f50e311ed604980b0878b024c17543c186fa1ed20d6c3c104c60f120d3c1a7009606b22acc3710ab11f0e20e87868017046400547b583c61ed2018c38100611dc60f187c282ef078c0bb474583ee1dc21acc74506470edc19142e185c2170a08bc34306b1039607281168ce70d9c0c9812284331204345415380d619ca050c1e30ded00e61528608801f00e400d800f02a6055c0f680690502028404a4111837e044410c81dc8f9f01e4002478785721e1c15d45378eda1d7413082e3067e14dc15c47b58f6a10ea146c28d01a20cd21ccc6dd0b290606238846d03020f9c1cc844e8f9b086c35141a9857a0aec13c8234825b04a409681a8821b070408643d58852083c1ea846087eb0e9c1fa43fb81920bd41fd40f7837a03da3e5c07701fe1c4a3e4c2ed08a11f1e30584810c0d1e5e2e584750b9915460c785c287f71e5c19843e9819e1b6a096c12900c204b21abc09503dd04be3ce811306fa0d5c1f487c707f604ba20fc1750aa105de1be843b0f6a1e7408987c9025e05dc1fd81130f5a0fa620f834303ba11a41f447b582260b143da47c986fa10ec16287c782260df43da835d083e0d140ee8005030200ac02647c5837607b23e1c37d08751f0615282cd060a15323dfc3b90766099a37fc37f0dfd0276292844c8137026c04e83348da31b44217469188ee1a421edc3150772114a1adc3db06860d6a203c303080d0ebe0ef83ae8dff09041af43af8c760eba203c31504cd0e1e213836b08590cfe15286fe867b0df41c382428537033c02fc2f3066100c616e84870536094412c80110062017c030833f067a0b8c203453b88c614ec198467180f619c23dec06b0119125603680730929155e3a783cd0aad1eee0f1879c8f730f3c3dbc3c90ced1ed61be835e844311a40c082208f2f1e5c29e43fd88a20ff422947b385160cca3d8c3f10aee110423047af844e14041fa47ad858a0d723d2c4410f491eae1078189044d1ea615282b88f4f0f343a7846508821d2a3d2c4430ced1e8e25884e304091e861a184228f3f0bfc15d4577851e15da3cec37d086d1e6622783b70f3119ae236846f0636081c199866b044d1b7e1c386de8f370bfc228479988a20efc3c747978c920ac23cac4a701151e4e06782268f23009c045478f8606099a3c6c4830e051e2e18d876c8f13033c0c9802705160dc404684c3098212dc27f853f07ee089c22f83328f0f))) (q (ReplayFast.packedGroup 6 0x134017819f028e14cc34e42eb80ea0be4377425183f607e40f885910b7e17940df8533021e07b400280930d6603f4289819f04a10b8e0fe863303f607e40f8859b0b9217a4041c21b037e190c041822e84a30efc288422f8d6607b40cf82e3083900e60fe8038834b0d6c0d240398072156c0378251045d069623b83e108da069419483ff04cd094621381fb03f207c4152825102260de41ef835b06be0bac1b685ef05921cea1b6c47708a10aa6154861c845f156c05b81fb03f207c411786170cde17042f38313043606fc22981ed0c860b8e1df812e845f156c01c822f019e07ec0fc81f1054a070417c806b05c618bc2cc85c70bda0c4c34f845305860f1419142e3855210c42b8854106da12442f785ff04360b8a1b6c2a9086215c42a085c30bee16542f487b30626147410d831b08a609ec1e2834285f3033c30e86d305530db42fb422f819e07ec152806f059e0aa4120837f045e045c03582bb05d70aac325860c855307c40fc81fb054a109c128c6290b2e17142f5821b0fde190c1a485b6845f0a94167806f04820dfc165811706360ca404384c10a7e0ccc1418251045e099a01cc1fd03820aac2ad80390c6607ec0fc81f10b3619642e485e908a60efc1db826706520f12148c093068500be03a806f081a1b9400284bf005e18fc36c812a84bb0a9416787e283b70aa417541c786e617da0bfc2a50b6d01be0fe81c700de156c2da847902fe1a8a0e3c1fd00de0cb437781c704ba109c2ad81db064e187423683df0c35097603a840b03260dbc0fd84310ae615a42b781fd03f2129c2698649096e082c3a386d704e613e426484f10a1a1484297854b05220be41fc825d0761076e23c847f0c5d071e0fe81fb00de156c31084790b2a19b4301406f8c1e16b43ff80cf0dde01bc213861a80df07c42ad86ef00de180c03a85e904361a442bf86d280df1ffc03785ac82ff086c347406f80de156c0bf81db084e18440e381fb08ee19b42cb41db8556189a0bfc60f0ab601bc37780cf038e11dc34883df08da0c6c0ed817f0ae215043e4833083b7086c0f885e2838f15fc2188573094e17dc1f4861d086215cc26981c70efd01be2d686ef084e186c377855b059e09040ed860f019e01ba0edc3610afe1a441ef81db06bd01be369806b00de1a7c2ca46ef8382187a313c449038207ec2cd865903f207c422985c90bd20efc1db81bf04361f5413346098f2a15ca1f0c21f08de0f8402645e18c320c342cf447d88fa1bbc31b447d88ea11f430b455b816e188a171c55b0f650ae6189845305c60ae41df82348afb0c0c3f64097815602cc1728096838307043ff456b83f607f42ce441f83fa18da1cec72904cd070622480b703f207c42f481c10f2e1734192c451015a113c10d85330e660e7413341c1816e07c42f481c10436188a0e0c1f10bd206fc2a7844903f207ec0f885e903da07ac0e08729064a0d0c3cb871d08de17321a1c64304cd0c9639083150b3d0706224845108a611d43cb83b7077e167c097c09304cd02de212812f083e1d8c212812f016e07e40fd85c90b360c3422983b7077e099c1928528816f04bc21284290c4e02dc2d9811303f207ec2e4859b038218b41bc835b07760f6c3c78452838304bc21286150382115c1f68715091e1f220e0c425025e10a4313860900720d0c166830505c607021a1c763084a04bc21484490c1200e431381bf08460d0c2b581f903f617842be456b884a04bc22b83ed0ad50b8e15c8019057504be214861b05c61c643b1811303c60f041be8111025e1eb238cc0b70b590b8e21482e30c351c5620587470a5a1ba625386e48d7f07f4314468f83e21692171c0b705c60df42d642e3816e15742d641d985c609040ec468d89060cfe182833f057116de0df84228ab30bf4294c2a9078902de0fe80b689d7090401840b78c4203a405b860f08b707ec0ba8594867f1f0413d8454838300140e08714823b07ec2ca40ef83f6164a076c7cf067d02de07481fd016d03a6212861e816f10a430d80b70d1a0cb422b86210c0603a415282d103e2125c2f4861d037e1e2421182e30bed03a6035833f01d102de34684eb01de07f405b81930b6d02de06780750d02033c03a84eb01da03c4113820f042204742a2853d094e19241f48749016d0476067822708ba0844107845b0d1e0bc40fe80750d1a13ac07680f101de0ccc2ac852d0a52129c25b811c8ab301d42ac85b78b6e18822acc559051e02da08ec0cf07d202343a484af023a147c14983f3074e114c310468f819e102c3a3852d0a4e141429f868e8d1b13ac067840b05da07ec35f80750e8e14b42938505094e14fc046833102361a3235fc1fd0d7d19e6240859889d707f4275806f00ea01ac33c86bf8c42180c350c3130b291a3e198868d88ba089a33cc4250cf115ae247856a8cf3187c19f860289d7033c27546598c12166c189863289d71034275426d866209b4199464f8f220a4a2f0c60d0c961784304460d8c161674303c3110602099a2f0c64b0f8e16fc34586068afb18cc2e4857d0c5916de1708452883b1acc00280fd0a210b8e1a2841d04820b3c32c875d05c61f0a2b5c1fd03f618cc336859a8abb078c21d43eb87d6089a280c5010669056e03a815a8aaf006c11a453983be074a28ac077008202c2280c2ed0e1911ae1d3815087d7) (q (ReplayFast.packedGroup 6 0x10ba003c211019e1b042b985050f5615c42a084a7066a1284147808b010e001c01443f5844e065c31b43eb872e0ecc22943b987661c2a1cbc36507b6099a1b2c3030a510ba60388086856700942eb429f8096035a148c3b908a909ce0ef80f6835f077c0e6419f873a114a0ccc0930e450626230864b08c504c635981a30a210086010808c825306443a486cb0f2500963ff80250c0503c605680f082230edc09f815c804b0094307404985da0bd433c8450804b009410385e503e217a40fd81f9009204442c482190b3104460df811103da171c049848107b61f44133404980ea012425f40f18e520c62024c025044607e40fd820f0422081c2f280cf03e217a403a81290b1206fc0f6846700920a3c37184c3098212dc29f833506660bb422f83f508a501260f885e9037e07b4357854f0c9201d407880eb0092161c0f181770dee013439680050d8a0254121802b026211441748433059504a60f885e9004a081c2e1811180de06fc14881ec81e31924302863f0a3a072417682f1035e104c20b84530f7207ac1d38133072e19da024c0750f1203c415940258bca01d40fd81f9009214d406785890432166401284fd0a7a089c08f8197025100962c482190b32033c03a8111032e089c27f84c1011a1d24012858703c61582088c0750c9218142cc80cf0cde161c0f181770b2e0f343a78465082211042b0831f04e619dc145836503120faa024c5e502220122096c4e50331012602482190c3904462f281f10bd2012403a840d0a6a033c08884fd0a7a047c094c63702270bc41438334822318fc32480750c0a033c0f885e9037e012405a865901d619bc2d686b30076067c28886c9074e044c1a48423053e1d1c1398111063e12f4371411386fa044c094404983f2139c0fc866f009104463dc852f0d22149a024c5a107da033c0f885e900ea078c088804d009e0124324868f01d604b42e285810b0a14142a882268b03033c2c082ed05e2114c1d3869a825b078c1be811302591a6e1e687a708ca1a460c4832f0f5d18de3d582270a5e0c7c3b24581856210443a784610c6e1712024c4fd0a7a16043d58227023e1d9418f852f00921cfa347c0750c7e192432c85358a6a1612337c0750326137626e87928cb318140e4870508261adc17884610c970c7c3dc4637878e0f0231ac3bf08a5147631f87d88013002403a8023004e0aca25ec4bd0982199c27f853f0a3918ae1af85c8897f12fc3714627880e0d7a306c55d08c117962f2860e8c17015404545f18bc210ba2f2c61f085e15cc25386e50c05178637485728a9b0a9c3cf433d839a14aa195c33d054a1bdc3b6832b04c20bfc2a6457d80d6074a21dc0fb03a50cf619e843a8ac31bdc2c740c3863e030a2aec227066a059c02440d181a2089c02c833481ff03fc0e9419b83361f5a2adc49b02d2074a2aac27b07850f5e0e18422851315dc1eb85170aaa0a2424f454b8b9607dc2dd452f8f721e94230452788ca118c22187b88a3b1d9411345138bb2125c2ed44f1890205e2273c5c709021144227830307660d62024c05900921ec42738198897303e434d44598f7e123a0c6c0d1031a089a21bc1f7040217a42e48711016a05a2213c10103a1107e02b8334802b005411a42e584d60aba128c1bb084505e622880ad02f2113a055c041016602ac00e82e504a106a60d4801b05791076228844f0fa6101a114c439045210ea207c0b50009103602786b287ff192c2c843e585060cd208fc31d023d058e1dd816285f30e0c17c43e383ea07c42c543d188c20f541e8874a869f103c22c834e87c306740b1417987661e3a072c1bf03d607740bc80e487631c5c112833086ff07d406985ce86f307fc2c5426d866209b4177850686eb12743b08187044d0d7e22884530776123a1aec6990bbe08042dc435b8d3a15842e74043862a010c05940c381860cc21a2c77d0ed10be6240843684b3078425c843904530dd42464011881608a400882af04b2149c1418708822b0d1408a42eb80f61a7a171c3750f090b2603e8004857300f40594279859211ca128c279062d08be31b84290c5107062c3857d0b4106963f685c0822b04541ae40b786fa0b542ae4083854a0ae2037c3bf062a114a01cc3450f8500be05b81c10072020c017806f05c6109c35f81f108f21f342f540838c5618d201cc02f00de02dc041841f034a086c2b5832708e60f8c1f2863d03fa1a642b581f10bde06fc38086b303da0104015819f012600e40344083805e01bc05b808308f21a8c10d80d3021f11e420240d383f607c42c64083865a07ec0fc81f10b3e17842e685f1021e1acc069819f007602bc049800501fa146c3648039852e099a017c6ef084e156c037802f0c2207ec0fe81f903e2164c30b85c10bce086c0df810f007100be37784270ab601bc01786bf03fa07ec0fc81f10b2e171404185ea843f086c0df80398c8608ba017c55b00de00bc0898039043606960fe8766807300e408b86ef00de01d406781fd03e21a642f786b30e02067c07e802b02560d84369411783fa182a017c0390ab6094410d82f900de044c01782eb06f20f7c0d2402f8ab6087c037811306fe090437f811706ba0f7c2348345015a113c1e1819f005d0be60f885e484a3156c348806f00720944175806f02260dfc120835d068a156c37f83e5022e) (ReplayFast.packedGroup 6 0x1640af875f0cf9015602a85e9019e0174113857b032602ee33e878103c206e43af80f901c6171c2118481058210e202ec4450a760c7c2818541005200da02cc15f0c721c4a02ac0cf00ba00a409b80bb00b201542ba4137863e030c29d853d0c92149205dc05d0f0219f400b80bb0267057c00240bb8f0219f400b85ad03ce11240c384b509e608241024037866a047c27d84fd09fe199c32484c1006d0176067822709f613f427f85030cce1924260854101860cd402b8335023e00a401bc08d056a1494079805c805301ac3c040018002083410382b3017600a417682f5006e17a42cd81b90f8a1074229809308b100de111803680a306e41464037885e0bb401b820d040e033c2f4857309a2129c0998051011500de067842f0ae6134425382f105ea021c108820f095e12ac176820d040e01cc01b85e9026706ec0f58453026611aa014c0bb00020acc014861e826b06e40ac4029819e10bc2b98571094e150419a8057005103760b884008053033c21785710a820cc422f83350ad219242b984a70ace151c2b7820f04221d8425884d70dc6022c0398495026a062c01482470ea6091412482af026e0d0406e4135819e10bc2b885410422083c25885690c9215cc25383310ec21b8c24a807300e2022c25784ab093e148c26b845f066a13442b385470ade0834103813504e209bc0a881330bd206ec0f541358e9600dc09b834102a20eac1498027048e091412482af01bb0d3420c810901b902ee05d800108920094089861e825706e43754113819e10bc2b984a705d2033c21785710a820cd42b984a700ae083c108820d0f45017612381890291000630f8001019e1124012842f0ace15cc2b886670a0a1504113805d0226007c0ff818f0b31044e08f82f505e20fd42cc401f819e10bc2b88541023e159c33385730a0a0cd400f828707e90176000805d012307fc2ca405d87da00042248025003e0bb417a835f0b11007e067842f0ae2150408f85670cce15a43248573094e141402e80c3066a0344038868701e6023412381488003009400f848f012218b43cc85c9031e026406782270f92033c28185410226047c27e864909c213ec333818f01860cd4147852f031210442208741089e0ac426283a700e612b40008037026a0542048c48f0f92033c21785730a0a089c2b885410ace199c04c844906620cd418d805d0316063c0f98185072617b43a9836507160c84227405d885e15c42a080cf066a030c2b486490ae61414068811f044e159c333805d08c20fc42ae816706ea142c04880270819024621785670cce12c40a4825b04d60a2411e835080bb1044172826c803f017406782b302ba0bb4048835f0b9206342c28505094e089c0f981830bd206ec22983fd07661efc049863b03de074437c806b003e04aa0c6c2b300ba0574176809106be0a140c685c8850b11142f481b5837605620c6c463063607cc1f585e882b3077c332409182ba0bc406783ed085e159c2b985710cce14142a08227012202ec0c681f3030a06d418d81590e9502ee176835f0b850246067842f0ae61414113805d02ba0bbc178811907da02640128285031a07cc0c28091063e0c6c0ac867681230fb421785670cce118c22084650ae20bbc1788099019e145c33b875706d213341ec809101750a16067842f0ae6141411385670cce129c178828508c6118418f832e850b1124136415d894201741598285055a05721c2c06b035d057606783ed023e030c19a8283072a13f427f86490982198c36085fd070a05742e4839701e601ac0d781b6872f033c0a4805780ae022a0aec0fb03420eec0ae83b9080e114a1cac0cf066a0a0c198831b0186047c08c83ed044e03440c183930bfa05241c28269072a07cc2f481bb06ca1efc1338453077207bc052828c872b089c0c183350506172407d83bb02ba0ee4313439381a2033c11383350186047c21785730ad2129c324814904d603cc1578073082211840b3802901150a1615680cf00ba0094142861e851b18ec0e84285866a0a14198831b051a030c08c83ed0132112421785730a0a089c09681f3030a1d4c0acc38b072e17a2096c26d02b204b202ec05d0b590cbe0b3812d00a6022a02ec05d055b119c29f426d888a1104221820509ea1312127c3ed036a0c6c229835f0f7e17241b281b783e617a20dac33308c60a4c220826d0a41017602e846709fd052614985210a3e141c257844107a5017606780990892009411381830316061c0c8841305da0bc4127805d063e12d424f84f3082a08140a485830cc61b04315414987da18ac047c42f0ae6129c2b384ef0ad21184067831f096a132c258811f0e960f441c981b7011e0e540da8495010d01761f6844906660a4c290851f09c612bc10281e7042a002c2c180d70cc6012c02e86c10b9209b41dd838b0291093e0128413019e089c0c580990942105c197861f004e10bc1b985730ae2129c25d83e9055a093a20bc449082e118c2228204882f009c06784f5082a105c231441588821d5a209c0cf044e06440c3818b023e0fb404c844901860cd424e84b5095e12c428584f30a3e08142228413052608f412d826b082a0a2423084a18b06119e33184338d82187a20ac61f06a310bc1b585670ad2151c32482b5055e125420a8350882f1e542c24413804e033c30f840d8c12)))) (q (q (ReplayFast.packedGroup 6 0xb74318803082c3040438840678b2e019c2e2412582c213fa085c0bf0249036e06d810a80bb01743104161898213640e7414d816a047a09ec203040207dc2f4812d811e0614388405d83fa017207bc5950b8602d41cc80f680bb07dc2f482010406175c33e805d0f0104a615185c2815f18f405740f3810a03cc0114127816a1ddc059411f8dba03da08dc367032619cc09381070047008c01383ca80cf019c26f80f782d21c4206fc67d0f02137c07c82010b89035622882fb0f7e113a061c0e30009029e3a787350d09023e31d85ac80a707fc2c9401d84f6007201bc1f70bcd0006000860e800f078433e878101be0772000c0c3000203ac33d845705560094000800701ee00dc035808f085e15cc28280a700a5023e0478171006e16cc2cd82730db9029e067814d044d023e03580cf01ee00dc0ff82f5014e023c21740a782e200dc0ff85b3011b04ac2e44053819e15c42a0811f0ae6141411384a70ace199c0468053011e0bd4178826d07ea118c18f812c811f15a43248525011d00de22b82ab0002001c07b81710c42033c075867b00d604a401b82ed05de0bc409e800b01aa029c08d84fb09fe140c33384c10cc6150436d86c1049e17a431684450311046e06780eb0f26060c0a6811b0326023436685710d8217240b1862c827b000407b817108ae03ac00386210cf601ac01b82f105ea0bb409480cf08a2123c09e84fb09fe140c33384c10cc6150436d86c1049e166a09ec06b006e0bd40678793029a046c07f84a5011900de0678036815302a41818407064604f40b041718eb60002089c6dd0b3903de10680f70bd104260ef85b481ef000407b81bb01d6074403587790c3d03de10685e903c206ec37340c388ae0aac159400788ae0aac01285d70892000400380cf03c2042410080f703be030a07bc1e1019e0bcc075867b00d600de01b80f701190426003800103c203ac1008203041a19ec0358775085e17a407fc5c902e2166a01bc129023600dc3c940f78d9a15c4217861e800f000407584f70a55000622b82ab0002001c31040cd8402080c19e852b0396061400b80cc800f080c22b82ab004a175c10081f70bd206ec003833d0396017600b805c819b03dc002405d8b2a103c2e1400788ae0aac0128759000d0086039802080af03f4002401f8272143a003c0250002175c02e801f040e001c10086330d8215cc25381df021a1b8c002806b01fd001e10680cd000e17240d585e8800f0bcc21f8119085e15e42b385730ad215c42a38667094e15041d8800708be033c19a826f023e097c1c7839100ae1924067820f04221d8425784b109ae147c149808b0dc6091c1248245092a0abc1a68419021212ca066c20d0b96044c2f780fb05ea077c2ce817103a5007e0c88119019e007c21f82f3011e10ca00fc0cf023218cc00f86c105ea0bc417785670ae615c40c686670a0a129c2a08463044e0fd418f860b0259017601280010bae01740668191840218820c3c02706e6049a066c5ad019a0bd41018113822618ca066c187019a172410685e90b3602d436e8436819b0bcc21f80cf041e084421785790ae615c42538541023e0cd41378191019a083c108849f0a46193a0c8c3a90aed061e1078211041a18cc3608573094e081427980cd0969017601280010916017410086330b6a1b040c5833a80bb033c061805d05ea080c00f8632818716d42d9843f05e610bc047c53b0ace15cc2b8831d0cce14142a080c280bb0174067808f09f613f427f85030cce195433185410d82047c319843f05e611842268335071a09bc12f408f80ba1e4c0c8818703d2023c2c186630d820824319408f811e08260fb85e8811f0634231831f096a13cc319801f040a1b0417885710a82023a0f4c4a103ce1e4c0c38191031a118c18f84b509e60814179846308c21e4c0c38191019e07a4316842f0af215c41c685410e9609bc19a41e9819e1e4c23083c70306187c179842f0af215c41d3854107ca100a0c6c43f0c66007c178826c80bb033c02e85b50b6610fc179842f0af214ec2b385730ae20eb418e86670a0a15041fa405d819e08ac0c986330f2610fc17984fb09fa14ec02e86670caa0c7417b81888187030c306416d8d8205762b98151818a129c174412188c611942088441088604840428035806a1492090c121024e05b41b7836b0d9d0526349855a8003000430741378b8203460dc80bb83d20742024c49b02d20742000c0010566012402c81ff0f02034433e8017026601ac06780bb0316059a068c78100d6033c0c78166806f140c2a080cf026e00da05dc5b109e2161a024c0010566012402cc207041a17a402ac1bb03d61e0433e801701c20012024c0010566009402a805901761e0403581290292057c36e80488177033c0cb8029844e13fc2608029010d016601282b30002015417782f102a2034405d844500b213ec333821508c2084c3db4059819e089c0c980590af5034617685e908a206ec240845302ba01242e380d1016a1b740e8415d8bd20bd4067815c830b161c2d08171816a1b720aec7810cfa016400b815d0326059e340822682bb161c20785a082a30acc014800081a301242e381570c8a0c8a02ac0cf00aa00a40a88053098e03420a8c4ff0a0613042a0841f011905262d082190b6101760cb828f0de2089a02ac05500b3) (q (ReplayFast.packedGroup 6 0x16fc284859080ab0eec16f403586f60762014c4230047038c1644021841a17a2005c00b004600d4014802100ea175a014c035084a10bc2b984a702b600a201ac26d005e00a600585d68047031403880290046002c0fd85dd00ba10a40bb85d8804701c4062802300531094368402380160224014805d005e168c01181ff0baa120c0c2402983f61772005c029006a0154005806d004201ac028406d841a0ebc2c6400b80aa00d4014800b0b4a0834010806780d6023c33d4035805201540538035070a008201ac029084a10bc2b98505014e03fc02a8067011206ec2b784b70002002c1f684570b0e0c3422983a70d720084035806d00e619ec096818f044e02f401a80b3079e004c1f9800506c2135201ac0bd017e02cc24c801301b10086212842f0ae6141407f85670cce15a432484a700020cb40108034814f019c0dd800b040e1bd42d64067811200a42128001001601540dd845702b2019a042c3a301ce0d22033c42b07da161c046830d08a604b41d3818f01e901560b680298052002c09a85b28053002c04483ed08ae01740f0840b08521e3401480990f0201542d6837d0ee20b1432e40558b5e057c26f402983c215b4014875102ee169c2d5858705161ac417a865a805316bc2cb812b03fe1712011c40b032601c435883fb0a5a1174330400b80161094014400b80020cb4014836f004608ac217857309a615a4324856f096e002c1a58055074e03140448453061a165202ac0bf03260fe41f983cf021603cc082400b885e159c333856f096e151c11580cb017e03141b78001065a064c044800b061a0c2417d859704ce0f34053838b07e60fdc2328443024209bc0838676801708ac05e808908920aac0058193085e15bc25b822b019602fc062836f00020cb4044844903ce114c1d383f3079a0f3c033810b09ae0212014c0290c3d008e10685e900aa0d2c1078211040e000401481b90326022430f836f085e15cc2b784a709a612dc06680db065a0fb407b859502960c34229870d0fa60f0c1fc82690045036e04580db09ae042a066c15d085d0156014861f0c360dbc0c9842f0ade12dc2b984d3094e083c1088001065a06e41e683f307ee029c137811b0f4a03ac323820a8053064c044805d03c210a402a85e9041a186c3c68751019a17d40678028819b0784044878d00ba10a402a85e9041a07d42af81f30292170202ac1e1032604640e6806b019a1e343a88055040e064c06f84dd0be9037e2af860e819b03943c6820709ba184205bc02f0bad02261f68009005e175c04483ed01d20022044c1b907da115c0f0808901be02dc06685b4811302243a285e88113037c0f08751029e19f43c080eb00ee02242ff8005040202d42de408980d6009c044877e829f053c2ce8201054616220a7c2030c41037e1f680090852115c117820301bd02de05b848d0f39034e069858a801f09840074021887e008209ec2d10655035624280d4800f06e4003412188120d3a086c27f038103ee04c837e802b09f400a408d86de16b201ac77b00690026004862080af0314174400980ae1f9c02b80090406166410081f70b8e17b407d80b50dba14e202bc1fd0bae015c046842f0ad2195421f85670cce11842b984a70c921c5c17b83c9079e141407f810d00d6080400481210a9603ec29c4121811a10bc2b984a70ad2192421f85670cce015c38b865505ee11841e483cf0a0a03fc086806b035e0022086c77b032a19da07fc0cb032e089a046c2010012017404685dc80af0024103820d0406080402b85cf0b1a16ec0ef80fb03a6043436e4057801203fc100820700ae0d8c2eb81bb03be06ac37985c480af002407f82010406081c00081210b1616e405a822500ae190c0df87d504ce011418586d300d6049c0cd863c8243089408c81df0da6023c2be40ff841a01742ee85e903be080c10085c901fe10ea004c05d00020cb4090813d0b6a18cc317819306de10b42b385730ad2199c28281fb0c9200241138075017e032c01a80218882110c010403588c2118c1e781648043104401a4009894e13b4107821100ea082c112876100421c1c0d88009039104f60fe8121827a1882042c36f085a15bc25b85690c9215cc26985670cce036c079808507f205940a78120827b093c11f813d0b4508fe123845700ba1224136823f04be175a11fc43f0e3e15a432a82f70ade12dc2b884bb0c9215cc26985670cce064c1b780010456118423180bd017e032c1e483cf0636096c22583ef0cee042c15081950a1a08fc1578085049a132212fc2010406083412f426d80ba187a033c0670bd509ae0fb82010406097e07b85e884b713a41fc82ed0ea9029e1e6836703260e1c2b784b707e60fdc137857309a6129c2b38667014e0f541088023023603ac11287bd0cf509261018599040207dc12485c6848f1884123824f8402176c2e382030b3207dc124c14d0bd9091e21f834b0fd20174000832d079a187c2d6842d0326029c2b985690ade083c1088225094e195425b82f707ee008c04542458ed6162211ec4830c2508561cd834884270e0c24386530bb2121c3dd42058c4207a610085c280bb000402e845b00ba0644000417182e215220e7c3090a3106460c48483031b10141bc81848313120c29841858b7205c62278451015a0edc0b4c2fb04cd058e0ce86d48063) (ReplayFast.packedGroup 6 0x7c00884250002002c013805d0bda07cc2e3805500d6034202ac00b00221094000801f0012009c02e85ed03e6171c0958011084a10bc2b984a70002009c186844900120aac11c8492804f1884104800980221094000800b0012009c06a8598804f002400884250002002c0418404801308142ca8011084a002400f8001004e0ed41de8055016a06ec089826705fa024c0124055877a0ed40978011074e1cdc17680b5003e1454002402780221094004801f0046103a012c0b100761a5a011c04102020f8200fc011084a0004005801f03f607fc01a85db0d6a16e200fc011084a00040058027003e004421280010016015403681f9004a18742428023080a1622011c4850776068422a802305da03ac254406d80221094000800b0bb612140c64055803e0044212800100121fdc3ff835d0022109421785690caa159c33385df0b1610fc03683a7076a0ef4226826705da01541e2831b0e2e081c0cc4055812602d402a406d816a068415b8004803f004421280010016007c013c34501a60d6c186814b004e07c4170873d0bd9009e01385da803f004421280010016007c03681f905c201fc041c4850c3901fe16f859480db176c2c5805d890a101200fc62106ba00442128009023200040fe858b016a017408180170082007c17e830b04ce04fc28781a30d65007e09380b10c7a024c0ce801e80bb017410381bf0c861f5413383bd02c5017605a843f0022109421785690caa159c33380010e2e0c6c09883a7076a0ef4226826705da024c1e28055884200143ea81ef008205ec05740358406154a014c30b04cd009e242858b00aa16e2012c5b1090a168402a85868047073c088816908a9004630f802301420094011801100ba0b6c0138457006a01b401485a3004601fc3b14035806a1d42036c0270046004402e8025054a0b6c03680830c1e01fc2f4844501d2064c3c984fb0cce07c43f5407f854a06fc211807f062609742298787073602d41e1407f837e02241a4800301ce01fc2a68356811306fc13283a306ad020e0128029854a19f40dc80290f0101b6103820d0bd206fc211808503d500c60fd865f0b250096013801100460b5c0188025016d017624087728063008c16b80110d06078424087510c06002c02e84290c49009e008802305ba120c3c1868308b6009a008c62100460b5c018806d00220a940fe877d04060d742c580b50fc20012008c02305ae02dc005805d0fce00bc21483810baa176406782f30efa080c1ae82410b1602d4002801104ae00b4359406d8062008c16b8457010500c63f2802305ae080c01882a50ce21652018c02300620924005806c810707843874059831e16c2013c027004500c621e81e50061009e2e9800b00ba176c21485d9042613aa011c61f0112115c0118027047a036a013c0230112033401180890ca2009c02c860280e71f2c09940598016017421481b90c4a0f0437a82210f39009e0f2874302be073401385bf0dba07fc2c840278016017421481770c490096005809b00b9008e0448457004e01cc01185a3005e009416880590112009c03984570046168c017802505a207ec2c380830ec5008e0138089014e16a401185e905a20bac0fa8586814f002c02e85b108520b8c2d7407389060b540c485a3005e017407985a8804f022422b807301e2009c1688059892e090c0534027804e01cc02c8088816f174c01780ec80b3120410c8451089e0ecc06580b700b9009e0448073090219d4078807300b2022401385f300ba10a417185f8804f120422783b308a20864065802700b9032e0bc85bf03fe0ffa013c0270432120421480cb019e194c1b081e105c6036406f40cb85c6184204dc02f0852144a039c059011203c404d85e901c603a403980cb03e21742065c2d101961a7c035878903e21752071c37100e60b4417580e303ea163a071c2d105d6038c0fa859881c70b441758193004e15b43ad864c8137115c07a807305a20394041809b0196038c2ed40cb8ada064c11385030a8203bc06587b304761e2a077c0ef0ba903d6039802385a20a94128867d004606a2039c0730c3903c6078808881e70a9419f40f188b60642076c457004a174a074c1f10bb5037e092822681b3062c2e2409b81b2174202cc089041a17a422b809b00b2033416882a50d1a036e0f1813c819b115c066802f047a0092066c5d303c6002c17c85da8137115c02c809b0ba200bc02e85f305a20394240808301b1026e02c820708ae036c16882a50d1a03942408083023a0a9416884570b4617542ed858b014e0dc414587890476026c066853e81070a9418980830f0e114c06f87a881cb0b44152868d086a06fc053842306aa090a071c48103f6166206fc3d7068e155206dc45701b600bc22d802481b7174c0df800b0bb612042788451031a03c206cc1fb0b1d02fe0dd8656817b04d42ee40898c3e18840fe8089017e02f42ef40cd804e130426783e902a6092a05ec2d1054a115c05e86710b3a07fc3b740cb8326158c3768792817f07dc2f482030112115c16882a501960d742c580b5017e029c121822903ae02d407686430c0d032e15282d1040608040f080bd067a19f4338807d048902fe1838786817b0b4405382590485029e16882a50a6d0226044802f00ba045a044c5d70c42080409440738016180a036c2010406))) (q (q (ReplayFast.packedGroup 6 0x372019c71d01ae012c0328063028e1f4c200402b819e001c2b985710a0a1504113805f088e01a2013c6ab019e086c03b800500d606ec005800703d6038407381cb004e059c100818b00d1005e0dd8017008a00cc015830b05fa00d413340338376086c29987d500921c74398402b80ee06ec002821b064e00ac31e85590d4607ac0f6847f028a028c0d38267009a0a5c0194017837604ac00b830b05fa099c146803580ee02943ee8004802f1f3415581bb064e005c015863d01360132015c21d03d605f42394017864e156423f81bb0056087423486a70c7a005c133828d00ee00140a28347035a0e9200bc297007a02cc03b801680570c9c2ac81eb08e605f41d0871d009a099c0018297007a005e0d682370501002e01a8017001617a200bc0170c3e11d4228830302ea026422782ed0e4200ac00380350bd207cc08681a5019e015c0c982270a061504198831b010611b202bc32306b20ecc2e34035802e015c30f402b802e00ac01a81f10bd2015e23a8324806b005c015803508ea113c39080570bd215241f18219076e1e7413383290301015e23a844f08a21c8415585d703ca057c3ce81bb0e06085433f8318806b005c01584750dbe005c015847508a20c0c22787210fda005c015807308ea1144181817509e2175404185d10b72176c067828b031e19aa015c017017a07ec2cd81f10bd207e42e480b5043d007e23b868a802f015c00b834506ba00d401586330b3a01fc3fb8081037e086c35786b30faa190c380801f04cd0206004862f000e17fc2af861708fa1f3203fc35d068a00d42ce802d837e086c00ec6b30faa190c38081ed003a099a015c017068a00d41ae8057000e07f42ee85db0b1602d40df821b0d5e1acc02e86430faa07b42ea8267000a00743fb855f0ba2007e14a8231005a00aa00bc2ab003e18cc3a2867d0f0217a400b807f0101007e1558203040207dc2f4861f00fe007c2c4405780ae0d141ae8035013e02742ce409f80ae0d1401a835d03fa162c04ec0b5001f06fc10d85330d66190c3ea800e80af0274319847b0e8a015c2f4409d83ee17a430f847b00ad026e169829c80ff06e410d81eb0cfa1e0407086dc80af086c02b4069821219942da404f875e16c2003c0070012188a011c7d304cd001e103804f004608940038075005e1b4430f404f8ffe001a015c2d70aca094c1f38278803b00ac04f801c808711dc0bc4007800e175a011c4750111001e0dc8006801707d42ca4007840e02740ac800b000e08940068595003301c404686d2801b08b40444007840e022423b84750d4a0894003859b0c5a05640fa81ff0b6617a42e480c70a9e190c35785fd00d20bd4334833506360a0c23983e70482001405d8019001a0954129835303a9002e04e82250086079c0f981b90016081c027815900fe02342e180230dfa1a54002407f807e1872027c07f08ea0aac2e4815901761b7407c80a908a6124c191809f0652076a021c5e9040e06e43ea809d03d61a94112822302b2183c057804302de05ac027808d086215c42b78541096e0fcc1d3845305da0c5419884a304cd013e0dc8159007e16c403084310ae6134c09180eb0155010e1038009037205640f58043011a10c42b8856f0a8212dc0538217018202e4035833103a20bb40708453000a1f4c0ab80130136051a021c207037205643ea803f0086013c10b80b900c210c42b8854106620bb422987d30641010e0dc87d503d6035c02681430282099c36e8043000902be103807f08ea187a055c6fd03a1029e14785010d790286314836b0da50276005862081370a7c059408388ea1c84041408988de114439980ad01071c94227407f88de1144056844f06061c92036c06f04cd01a60a8854480c310ac04e403f88ee0f6c1b6846f0e660f74133403b81ae025a005c1fd001500ae01f872d056e09dc28d401d807600ac39680fd003a1b52005c00b0bad003e13381a3000a0a641de800f0a21017622482030efa0d74299858b037e1abc3598643016a00ec3ea863d04ce00141858297024e0064006828102aa01a2005c00b0411015e23882c30d05015623882e7012901260a0814504ce18f4026830b0571011605a8005004701dc213400b8402080c1038009001617342cf854f023d002e101800b0b29007e33e878102020202005c00b040e07a400f842b037607ac09f854f0faa0cb422486dd0e02040413381d300461244238831b053614fc33184310afe077c2d64023877a008a013c1df0b4201ac36985b706c20dac16381150b89002e10082030376081c00481eb001618642e6859f0a9e04fc09c87d5000a099c31e80448017081c101859503760804101800b0b82153c024400b837607ac100820308920024155800b027218f4013400b83761f540f5805500160c9c0be873a80ab1aac193847302fa18f2014c6bb0129009e0dd81eb08921f54005854f0d6600ec013849b000a02cc080872b01560184288402783761f542a781eb027e1acc01d86dd005202ca005c1bb0b82002c1f6832708e6013401383a10e3a0774133800303be0c2c14b803d034e00ce19c806905a600ca022c30b008a1b1a013c3a10df1001e0038614803f0a8c30f400b8b9a170439785c680130044212842f0ae6129c02b8011084a00040058009003e16642c681f70b3a12140b8401f8012) (ReplayFast.packedGroup 6 0x16a001c5e900ba1a84008842b03e6114c022803108a1000600480050c420044001800b038e10c42b984a7002e000406487908003004400080c503ea08ac2f6400b83fe002a00bc1f50bc5002e0fa802680070014310805d002210ac0ff8003003208d40058017006200a401540178032113c3cd804b04cd002e310805d001607fc0dd804508a60bfc01282c9011e0742005c1ff002200140e3862100120174005804d004a0bfc0628453086208ac02285730bf6129c030400b80be0172004c0050c420024103805d0042002c16481ff00a5002e0048207004206e40f587c500ba074407087df0d86015a004c05d00c606e43508453054a00ba002c1350009001e35080630c810016310805d0b5a01642b985710a0a129c2a08009002e0b3c15280350016001c002400b8b5a033c00585e90836006c3c9818303160b8401f8004803717a402e820703d6007400d4017819e002c30e801700b9002e008842b07da08ac0188207041a008c2f4400980b215bc25b85ad00ba00440048001005200ec2bf861d074e064c1f983cd001501663608010801b00342eb4007800e180c0fa806303e6013202bc099012900c622b803080ab11dc31140258386009201cc1bb00b1006e0bf85e880330c3c02b400d8ffe07e40fd859503e20064025804704ce0c0c02e85e900aa1f3c00640198cbe017200bc2cf002e006c00c831b0666022c1418726803f187c35680388027108402040018026007c0008450803f004c0328267003e0a42032c0130fa1018e03d859480c301ac03d86db018a165202fc00300090166153805880930124229405d800e180a02cc003004a0012020c04d03a20104002404380861f7a02bc6350b85000e00185c2804b00942e1400d801a170a02ac0b50b85014e2a785c2809f190c2e1404d8d2a170a025c3b70b8501260ab85c2808f0efc2e140458776170a021c0f90b85010608085c2807f12e42e1402383761144056844f0e52008a01ec68b0b8500ee01484528073004431140378256170a01ac23300fa0af2017c2bf0a86155c0e8402b805e1ea200fc0010056099a00dc2a50032007a005c01b001500ce014845080630cb4247400185f60002017c2cd000100b619b800080570c240004029860a0002009c4850001002616c8000800701f40b04001800200dc00080290006080c2c9800903fa175408080be8013103c001c6a90003000430a801108fa004c2ea86750051000600085e70052000c00985d500f607d42c940018052004c2ea86170002170421581bb00060b242a7802504360bfc1af40038026175409b80018002014c00985d5000600a2000c14b0856004c2ea86170c321094000860103e6179c02980bf00f60c4c336865f00121162009c0290c2e07e42e081fb03e200c42c985e7076e0efc18980128053001c3004025827602d41ab401f859e0b2a00ec34b0109006e01c861a8033090430d401786ee186a009c267001a01e4207400984c200240498013008d003604980b1004a01040d9400b854a108c0de87868007002c03d82a5057e0aec1678015001a005c001823504c21b8200bc2a5001601ec15f81b9000a006c0e8400f83160162006c00b00f60afc05f85b70036030a005c1b90cae0a943a6800506220c0413381b90cae004c03d8307054a108c1d18533007606e432b801b00f60a9415e82cf00f601440dc86fb0cae1e041888301060e0c4c13380130f42108c1c4839b073e0e8c299809700c601940eb8401002d002618087b4800f0024311800d0032001c07d80d2800f003400c8549001e002c00f801d0ada15240a58007005207d42cc822b005900a62a4814b000e17b41158026803b11e40b84019801a00642f481f10bad0066007810f003200340058007003a08ac0db8029025602342188573094e019c0434029875e1682013c5bb0256169200ec00f00861872006c00f037e086c0f6801d001a009c2b6400d803a033c00681bf0436003c3ea86a50baa07e42e0864300d90076006800f037e086c0f6800b003a009c2eb802f03f610bc2f08592804f11e402a401d801a086c0df800b000e009c1158029003a00bc03a86d0803b00742d1402980160034007817304361a942e085b9005e17c2013c1bf04361f54006800f0052015c0df821b0faa00fc2298027062a0d0a014c14b00510036007821b011211e40068019819e183a006c00f036a002c003802b001a08ac0488019005b161c0958588801b003c10d800c805706fc04c8159005608ac046812d0862063c344402b837e086c0ac87d5011211dc0278061086215cc28282270316171c02b806f0c86067a014c043004f176c0fc85c6801f003c01380290bde07d42ce4029840607dc2c64027801e15ac0058007004e177c2ce80c500e207fc2e5821b0f8a00ac2da822b0c5e028410d81bb07be00a2015c12b0bbd009e1018594801f1884104800b001e00bc0fe8027001e0714005802b0fee07f434c8075037e086c35786430d661f5431e826706160c9c04d84f90bfd009e2f88616802f1244237400f8016001c00b835d016a009c2ea80cf00561fdc115800f0bb500ae00b802d06b9009e00b85df0436017200bc017029a1aac00581bb08560aac013867b043614cc3ea80e1000a1c74009846f08e6124418d802b08620d8401980b304c60c5c395814704ea)) (q (ReplayFast.packedGroup 3 0x136c00385f68013017413586210d42007a002c00b00a1000e0dc800300160102001c20300ba000c00486210002001430e81290592003c01b85ac801f031430f822b03ea081c02985e8800700243108001000a1874094861f00ba0314001801903a2023c11581f5040e17a402781eb073a0122004c6210016002422986a100b9002e031805c80131884023804b04ce017400186c300860742002c0550079000e0dc800c8003003431080050002017403186a10022000c0dd8453005e0744153803901d618ec3df800f055210c42b984d30bee061c2d6400380ba000c03186a1006600240db801280130afc15d8015005a) (ReplayFast.packedGroup 1 0x1a000c0ff8003040200142d680030012062c02e81b90016188400086a103a2114407580550c3a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2062404 : (runProg 6 (evenMask 217) (s2062404,get4 s2062404 0) p2062404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h64 h75 h91 h96 h107 h114 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u12 := (R (R (R Z3954 u50 50) u76 76) u114 114)
  have u32 := (R (R (R Z4073 u50 50) u96 96) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have good : Claims4 f s2062404 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u32 (R u30 Z1515 30) 32),Z2908,Z4133⟩,⟨(R (R Z488 u73 73) u76 76),Z1957,Z3301,(R (R Z488 u73 73) u76 76)⟩,⟨Z907,Z2362,Z3617,Z907⟩,⟨(R u71 Z1175 71),Z2690,Z3882,(R u71 Z1175 71)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1603 u79 79) u96 96),(R u121 Z2944 121),(R (R Z4156 u50 50) u114 114)⟩,⟨Z682,(R u57 Z2070 57),Z3333,Z682⟩,⟨(R Z991 u28 28),(R (R Z2404 u39 39) u43 43),Z3690,(R Z991 u28 28)⟩,⟨Z1221,(R u101 Z2742 101),Z3980,Z1221⟩⟩,⟨⟨Z290,(R u107 Z1799 107),(R u57 Z3116 57),Z290⟩,⟨(R u12 Z765 12),(R u107 (R u75 Z2200 75) 107),Z3434,(R u12 Z765 12)⟩,⟨Z1060,(R u57 Z2506 57),Z3762,Z1060⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2801 u114 114),Z4010,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1891 101),(R Z3233 u64 64),(R u71 Z366 71)⟩,⟨(R u65 Z843 65),(R u37 Z2285 37),Z3528,(R u65 Z843 65)⟩,⟨(R Z1127 u94 94),Z2647,Z3832,(R Z1127 u94 94)⟩,⟨(R u91 Z1424 91),Z2841,Z4033,(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1555 32),(R u57 Z2919 57),Z4137⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),Z2026,(R Z3312 u96 96),(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44)⟩,⟨(R (R Z942 u3 3) u27 27),Z2369,Z3632,(R (R Z942 u3 3) u27 27)⟩,⟨(R u32 Z1191 32),(R Z2697 u114 114),Z3961,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z164 u3 3),Z1712,(R u57 Z3010 57),Z4160⟩,⟨Z696,(R u121 (R u107 Z2102 107) 121),Z3351,Z696⟩,⟨Z1018,(R u107 Z2420 107),Z3712,Z1018⟩,⟨(R Z1232 u96 96),Z2755,Z3990,(R Z1232 u96 96)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1837,Z3158,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u32 Z774 32),(R u107 (R u75 Z2214 75) 107),Z3443,(R u32 Z774 32)⟩,⟨(R Z1075 u69 69),(R (R Z2537 u97 97) u114 114),Z3803,(R Z1075 u69 69)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2808,Z4014,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z386,Z1905,Z3246,Z386⟩,⟨Z859,(R u101 Z2320 101),Z3564,Z859⟩,⟨(R u7 Z1145 7),Z2655,Z3859,(R u7 Z1145 7)⟩,⟨Z1473,(R Z2856 u103 103),(R (R Z4059 u50 50) u114 114),Z1473⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1563 32),(R u57 Z2924 57),Z4148⟩,⟨(R Z624 u5 5),(R Z2033 u39 39),(R Z3316 u96 96),(R Z624 u5 5)⟩,⟨(R u91 Z948 91),Z2373,Z3651,(R u91 Z948 91)⟩,⟨(R u32 Z1199 32),(R u37 Z2710 37),Z3971,(R u32 Z1199 32)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1751,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4164⟩,⟨(R Z703 u94 94),(R (R Z2140 u44 44) u58 58),Z3384,(R Z703 u94 94)⟩,⟨Z1022,(R (R Z2458 u44 44) u64 64),Z3746,Z1022⟩,⟨(R u57 Z1244 57),(R Z2778 u50 50),Z3995,(R u57 Z1244 57)⟩⟩,⟨⟨(R u7 Z335 7),Z1865,(R (R (R Z3207 u94 94) u122 122) u125 125),(R u7 Z335 7)⟩,⟨(R u32 Z778 32),(R u107 Z2252 107),Z3479,(R u32 Z778 32)⟩,⟨Z1099,Z2618,Z3823,Z1099⟩,⟨(R (R Z1339 u94 94) u122 122),Z2817,Z4022,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u12 Z453 12),(R u37 Z1909 37),(R (R Z3260 u123 123) u125 125),(R u12 Z453 12)⟩,⟨Z878,Z2340,Z3599,Z878⟩,⟨(R u71 Z1158 71),Z2666,Z3863,(R u71 Z1158 71)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z2869,Z4064,(R u32 (R u30 Z1501 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u91 Z1590 91),(R u57 Z2928 57),Z4152⟩,⟨Z652,Z2053,Z3322,Z652⟩,⟨Z970,Z2377,Z3666,Z970⟩,⟨Z1205,(R u101 Z2729 101),Z3976,Z1205⟩⟩,⟨⟨Z285,(R (R Z1763 u97 97) u114 114),(R (R Z3101 u122 122) u123 123),Z285⟩,⟨(R u7 Z725 7),(R Z2164 u122 122),Z3390,(R u7 Z725 7)⟩,⟨Z1051,Z2483,Z3756,Z1051⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2793,Z3999,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z1869,Z3225,(R u7 Z344 7)⟩,⟨Z811,Z2260,Z3510,Z811⟩,⟨Z1121,(R Z2641 u123 123),Z3828,Z1121⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z2832 u39 39),Z4029,(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨Z484,(R u101 Z1936 101),Z3293,Z484⟩,⟨Z895,Z2353,Z3613,Z895⟩,⟨(R u71 Z1167 71),Z2680,Z3874,(R u71 Z1167 71)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z2885 u64 64),Z4109,(R u32 (R u30 Z1511 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 (R u30 Z1516 30) 32),Z2909,(R (R Z4134 u50 50) u114 114)⟩,⟨(R (R Z490 u73 73) u76 76),Z2011,Z3302,(R (R Z490 u73 73) u76 76)⟩,⟨(R Z914 u114 114),Z2365,Z3618,(R Z914 u114 114)⟩,⟨Z1182,Z2691,Z3883,Z1182⟩⟩,⟨⟨(R u12 Z158 12),(R u32 (R u30 Z1608 30) 32),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4157 u50 50) u114 114)⟩,⟨Z683,(R u57 Z2074 57),Z3335,Z683⟩,⟨(R Z992 u28 28),(R (R Z2408 u39 39) u43 43),Z3696,(R Z992 u28 28)⟩,⟨Z1224,(R u101 Z2745 101),Z3981,Z1224⟩⟩,⟨⟨Z291,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3117 57),Z291⟩,⟨(R u32 Z768 32),(R u107 (R u75 Z2203 75) 107),Z3436,(R u32 Z768 32)⟩,⟨Z1064,(R u121 Z2525 121),Z3763,Z1064⟩,⟨(R u121 Z1279 121),(R Z2802 u114 114),(R (R Z4011 u50 50) u114 114),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1892 101),(R Z3234 u64 64),(R u71 Z368 71)⟩,⟨(R u65 Z847 65),(R u101 Z2304 101),Z3534,(R u65 Z847 65)⟩,⟨(R Z1128 u94 94),Z2652,Z3835,(R Z1128 u94 94)⟩,⟨(R u91 Z1429 91),Z2843,Z4053,(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1556 32),(R u57 Z2921 57),Z4138⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z2028,(R Z3313 u96 96),(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44)⟩,⟨(R (R Z943 u3 3) u27 27),Z2370,Z3633,(R (R Z943 u3 3) u27 27)⟩,⟨(R u32 Z1193 32),Z2700,Z3962,(R u32 Z1193 32)⟩⟩,⟨⟨Z179,Z1727,Z3052,Z4161⟩,⟨(R Z699 u94 94),Z2117,Z3372,(R Z699 u94 94)⟩,⟨Z1019,(R (R Z2432 u79 79) u103 103),Z3713,Z1019⟩,⟨(R Z1233 u96 96),Z2757,Z3992,(R Z1233 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1842 u44 44),(R u30 Z3178 30),(R u71 Z321 71)⟩,⟨(R u32 (R u12 Z775 12) 32),(R (R u107 Z2217 107) u123 123),Z3446,(R u32 (R u12 Z775 12) 32)⟩,⟨Z1076,Z2594,Z3813,Z1076⟩,⟨(R (R Z1336 u94 94) u122 122),Z2810,Z4015,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨Z440,(R u37 Z1906 37),Z3247,Z440⟩,⟨Z864,(R Z2325 u125 125),Z3569,Z864⟩,⟨(R u7 Z1146 7),Z2656,Z3860,(R u7 Z1146 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z2857 u103 103),Z4060,(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1568,(R u57 Z2925 57),Z4149⟩,⟨Z635,(R Z2034 u39 39),Z3317,Z635⟩,⟨(R u91 Z952 91),Z2374,Z3654,(R u91 Z952 91)⟩,⟨(R u32 Z1200 32),(R u37 Z2712 37),Z3973,(R u32 Z1200 32)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1753,Z3095,Z4165⟩,⟨(R Z704 u94 94),(R (R Z2141 u44 44) u58 58),Z3385,(R Z704 u94 94)⟩,⟨Z1023,(R (R Z2460 u44 44) u64 64),Z3750,Z1023⟩,⟨(R u57 Z1245 57),Z2781,Z3996,(R u57 Z1245 57)⟩⟩,⟨⟨(R u7 Z339 7),Z1866,(R (R (R Z3209 u94 94) u122 122) u125 125),(R u7 Z339 7)⟩,⟨Z799,(R u107 Z2254 107),Z3483,Z799⟩,⟨Z1103,Z2621,Z3824,Z1103⟩,⟨(R (R Z1340 u94 94) u122 122),Z2821,Z4025,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u12 Z455 12),(R u37 Z1910 37),(R (R Z3263 u123 123) u125 125),(R u12 Z455 12)⟩,⟨(R Z889 u50 50),Z2341,Z3602,(R Z889 u50 50)⟩,⟨(R u71 Z1161 71),Z2667,Z3864,(R u71 Z1161 71)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z2881 u64 64),Z4105,(R u32 (R u30 Z1502 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u91 Z1592 91),(R (R u57 Z2929 57) u58 58),(R (R Z4153 u50 50) u114 114)⟩,⟨(R u30 Z664 30),Z2054,Z3324,(R u30 Z664 30)⟩,⟨Z982,Z2382,Z3668,Z982⟩,⟨Z1209,(R u101 Z2732 101),Z3977,Z1209⟩⟩,⟨⟨Z287,Z1765,(R (R Z3102 u122 122) u123 123),Z287⟩,⟨(R Z728 u11 11),(R Z2166 u122 122),Z3397,(R Z728 u11 11)⟩,⟨Z1054,Z2485,Z3758,Z1054⟩,⟨(R u121 Z1268 121),Z2794,Z4001,(R u121 Z1268 121)⟩⟩,⟨⟨Z360,(R u37 Z1876 37),Z3229,Z360⟩,⟨(R u1 Z814 1),Z2263,Z3512,(R u1 Z814 1)⟩,⟨(R Z1123 u94 94),(R Z2642 u123 123),Z3829,(R Z1123 u94 94)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2833,Z4030,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z485,(R u101 Z1937 101),Z3295,Z485⟩,⟨Z901,Z2358,Z3614,Z901⟩,⟨(R u71 Z1169 71),Z2681,Z3875,(R u71 Z1169 71)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z2894,Z4110,(R u32 (R u30 Z1512 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u30 Z1525 30),Z2910,Z4135⟩,⟨(R u12 Z557 12),Z2022,Z3304,(R u12 Z557 12)⟩,⟨Z921,Z2367,Z3619,Z921⟩,⟨(R u32 Z1184 32),Z2692,Z3886,(R u32 Z1184 32)⟩⟩,⟨⟨(R u12 Z159 12),(R u32 (R u30 Z1609 30) 32),(R u57 Z3000 57),Z4158⟩,⟨Z685,(R u121 (R u107 Z2093 107) 121),Z3337,Z685⟩,⟨(R Z995 u28 28),(R u107 Z2409 107),Z3708,(R Z995 u28 28)⟩,⟨Z1227,(R Z2748 u125 125),Z3983,Z1227⟩⟩,⟨⟨Z293,Z1825,(R u57 Z3118 57),Z293⟩,⟨(R u32 (R u12 Z770 12) 32),(R u107 (R u75 Z2205 75) 107),Z3437,(R u32 (R u12 Z770 12) 32)⟩,⟨Z1067,(R u121 Z2529 121),Z3764,Z1067⟩,⟨Z1288,(R Z2805 u114 114),Z4012,Z1288⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1901 101),(R Z3235 u64 64),(R u71 Z369 71)⟩,⟨(R u65 Z849 65),(R u101 Z2311 101),Z3545,(R u65 Z849 65)⟩,⟨Z1129,Z2653,Z3854,Z1129⟩,⟨Z1435,Z2850,Z4056,Z1435⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1557 32),(R u57 Z2922 57),Z4139⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z2029,(R Z3314 u96 96),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u91 Z945 91),Z2371,Z3635,(R u91 Z945 91)⟩,⟨(R u32 Z1196 32),(R u37 Z2703 37),Z3964,(R u32 Z1196 32)⟩⟩,⟨⟨Z180,(R (R Z1735 u33 33) u50 50),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4162⟩,⟨(R Z701 u94 94),Z2135,Z3380,(R Z701 u94 94)⟩,⟨Z1020,Z2435,Z3715,Z1020⟩,⟨(R Z1234 u96 96),Z2767,(R (R Z3993 u50 50) u114 114),(R Z1234 u96 96)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R Z1843 u44 44),(R (R Z3179 u58 58) u64 64),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u12 Z776 12),(R u107 Z2250 107),Z3449,(R u12 Z776 12)⟩,⟨(R u30 Z1087 30),Z2615,Z3816,(R u30 Z1087 30)⟩,⟨(R (R Z1337 u94 94) u122 122),Z2811,Z4016,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u12 Z444 12),(R u37 Z1907 37),(R (R Z3258 u123 123) u125 125),(R u12 Z444 12)⟩,⟨Z866,Z2329,Z3570,Z866⟩,⟨(R u7 Z1148 7),Z2664,Z3861,(R u7 Z1148 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2859,Z4061,(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1569,(R u57 Z2926 57),Z4150⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z2050,Z3319,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R u91 Z958 91),Z2375,Z3658,(R u91 Z958 91)⟩,⟨Z1201,(R u37 Z2716 37),(R (R Z3974 u50 50) u114 114),Z1201⟩⟩,⟨⟨Z247,(R (R Z1761 u97 97) u114 114),(R (R Z3099 u122 122) u123 123),Z4166⟩,⟨(R u7 Z713 7),(R (R Z2143 u44 44) u58 58),Z3386,(R u7 Z713 7)⟩,⟨Z1024,(R (R Z2461 u44 44) u64 64),Z3752,Z1024⟩,⟨(R u57 Z1253 57),Z2783,Z3997,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z340 7),Z1867,(R (R Z3210 u94 94) u122 122),(R u7 Z340 7)⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R u107 Z2255 107),Z3488,(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1106,Z2623,Z3825,Z1106⟩,⟨(R u91 Z1372 91),Z2824,Z4027,(R u91 Z1372 91)⟩⟩,⟨⟨(R u12 Z456 12),(R u101 Z1933 101),Z3291,(R u12 Z456 12)⟩,⟨Z891,Z2342,Z3604,Z891⟩,⟨(R u71 Z1163 71),Z2678,Z3866,(R u71 Z1163 71)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z2883 u64 64),Z4107,(R u32 (R u30 Z1503 30) 32)⟩⟩⟩,⟨⟨⟨Z87,Z1594,(R u121 Z2942 121),(R (R Z4154 u50 50) u114 114)⟩,⟨(R u30 Z671 30),Z2055,Z3327,(R u30 Z671 30)⟩,⟨Z986,Z2385,Z3670,Z986⟩,⟨Z1212,(R u101 Z2736 101),Z3978,Z1212⟩⟩,⟨⟨Z288,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R Z3103 u123 123),Z288⟩,⟨Z758,(R Z2167 u122 122),Z3432,Z758⟩,⟨Z1056,Z2486,Z3759,Z1056⟩,⟨(R u121 Z1270 121),Z2795,Z4005,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z362 71),(R u37 Z1885 37),Z3230,(R u71 Z362 71)⟩,⟨Z833,Z2266,Z3514,Z833⟩,⟨(R Z1124 u94 94),(R Z2644 u123 123),Z3830,(R Z1124 u94 94)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2834,Z4031,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨Z486,(R u101 Z1938 101),Z3296,Z486⟩,⟨Z902,Z2359,Z3615,Z902⟩,⟨(R u71 Z1171 71),Z2682,Z3880,(R u71 Z1171 71)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z2896,Z4111,(R u32 (R u30 Z1513 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1553,Z2911,Z4136⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z2025,Z3307,(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨Z924,Z2368,Z3620,Z924⟩,⟨(R u32 Z1187 32),Z2693,Z3960,(R u32 Z1187 32)⟩⟩,⟨⟨(R u12 Z161 12),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z3001 57),Z4159⟩,⟨Z689,(R u121 Z2096 121),Z3339,Z689⟩,⟨(R Z996 u28 28),(R u107 Z2414 107),Z3710,(R Z996 u28 28)⟩,⟨(R Z1230 u96 96),Z2753,Z3987,(R Z1230 u96 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1831,(R u57 Z3124 57),(R Z296 u69 69)⟩,⟨(R u12 Z771 12),(R u107 (R u75 Z2211 75) 107),Z3439,(R u12 Z771 12)⟩,⟨(R Z1072 u69 69),(R u121 Z2532 121),Z3784,(R Z1072 u69 69)⟩,⟨(R u30 Z1305 30),Z2806,Z4013,(R u30 Z1305 30)⟩⟩,⟨⟨(R u71 Z370 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3236 u64 64),(R u71 Z370 71)⟩,⟨(R u65 Z856 65),(R u101 Z2317 101),Z3550,(R u65 Z856 65)⟩,⟨(R u7 Z1139 7),Z2654,Z3858,(R u7 Z1139 7)⟩,⟨Z1447,(R Z2855 u103 103),Z4058,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1562 32),(R u57 Z2923 57),(R (R Z4147 u50 50) u114 114)⟩,⟨(R Z621 u5 5),Z2031,(R Z3315 u96 96),(R Z621 u5 5)⟩,⟨Z947,Z2372,Z3645,Z947⟩,⟨(R u32 Z1197 32),(R u37 Z2706 37),Z3968,(R u32 Z1197 32)⟩⟩,⟨⟨Z183,Z1749,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4163⟩,⟨(R Z702 u94 94),(R (R Z2138 u44 44) u58 58),Z3382,(R Z702 u94 94)⟩,⟨Z1021,Z2437,Z3745,Z1021⟩,⟨Z1235,(R Z2776 u50 50),Z3994,Z1235⟩⟩,⟨⟨Z334,(R Z1844 u44 44),(R (R (R Z3206 u94 94) u122 122) u125 125),Z334⟩,⟨(R u32 (R u12 Z777 12) 32),(R u107 Z2251 107),Z3465,(R u32 (R u12 Z777 12) 32)⟩,⟨(R u30 Z1094 30),Z2616,Z3820,(R u30 Z1094 30)⟩,⟨(R Z1338 u122 122),Z2815,Z4018,(R Z1338 u122 122)⟩⟩,⟨⟨(R u12 Z452 12),(R u37 Z1908 37),(R (R Z3259 u123 123) u125 125),(R u12 Z452 12)⟩,⟨Z875,Z2330,Z3589,Z875⟩,⟨(R u7 Z1149 7),Z2665,Z3862,(R u7 Z1149 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z2862,Z4063,(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1579 u27 27),(R u57 Z2927 57),Z4151⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z2052,Z3321,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R Z966 u67 67),Z2376,Z3663,(R Z966 u67 67)⟩,⟨(R u32 Z1202 32),Z2722,Z3975,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1762 u97 97) u114 114),(R (R Z3100 u122 122) u123 123),Z4167⟩,⟨(R u7 Z714 7),Z2147,Z3388,(R u7 Z714 7)⟩,⟨Z1030,Z2480,Z3754,Z1030⟩,⟨(R u57 Z1254 57),Z2788,Z3998,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z341 7),Z1868,Z3211,(R u7 Z341 7)⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u107 Z2257 107),Z3501,(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1109,Z2632,Z3826,Z1109⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z2829 u39 39),(R (R Z4028 u50 50) u114 114),(R u91 (R u75 Z1373 75) 91)⟩⟩,⟨⟨Z483,(R u101 Z1934 101),Z3292,Z483⟩,⟨Z892,Z2346,Z3610,Z892⟩,⟨(R u71 Z1165 71),Z2679,Z3868,(R u71 Z1165 71)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z2884 u64 64),(R (R Z4108 u50 50) u114 114),(R u32 (R u30 Z1504 30) 32)⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1597 91),(R u121 Z2943 121),(R (R Z4155 u50 50) u114 114)⟩,⟨Z679,Z2064,Z3328,Z679⟩,⟨Z989,Z2392,Z3689,Z989⟩,⟨Z1220,(R u101 Z2738 101),Z3979,Z1220⟩⟩,⟨⟨Z289,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u57 Z3106 57),Z289⟩,⟨(R u32 (R u12 Z764 12) 32),(R Z2168 u122 122),Z3433,(R u32 (R u12 Z764 12) 32)⟩,⟨Z1058,Z2487,Z3760,Z1058⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2799,Z4008,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3231,(R u71 Z365 71)⟩,⟨(R u65 Z840 65),(R u37 Z2278 37),Z3515,(R u65 Z840 65)⟩,⟨(R Z1126 u94 94),(R Z2645 u123 123),Z3831,(R Z1126 u94 94)⟩,⟨(R u91 Z1422 91),Z2837,Z4032,(R u91 Z1422 91)⟩⟩,⟨⟨(R (R Z487 u73 73) u76 76),(R u101 Z1939 101),Z3298,(R (R Z487 u73 73) u76 76)⟩,⟨Z904,Z2361,Z3616,Z904⟩,⟨(R u71 Z1174 71),Z2683,Z3881,(R u71 Z1174 71)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z2907,Z4112,(R u32 (R u30 Z1514 30) 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2062404 ok2062404)
