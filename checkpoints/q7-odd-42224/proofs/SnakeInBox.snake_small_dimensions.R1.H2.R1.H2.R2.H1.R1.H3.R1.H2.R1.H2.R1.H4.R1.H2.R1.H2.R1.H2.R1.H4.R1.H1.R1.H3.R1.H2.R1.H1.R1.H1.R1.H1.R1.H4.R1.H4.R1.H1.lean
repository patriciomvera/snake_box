import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 98966515908636) (lf 548869) (lf 548869)) (lf 95119232770189) (lf 123709085556881) (lf 2089087)) (node (node (lf 11879456909) (lf 102266795671606) (lf 11879456909) (lf 11879456909)) (lf 3959840803) (lf 14967087323) (lf 3244303)) (node (node (lf 88521223397517) (lf 16107823216) (lf 88521223397517) (lf 88521223397517)) (lf 8389140525) (lf 141302345490641) (lf 3227975)) (node (lf 1351717) (lf 127008023060679) (lf 69826572574827) (lf 3441021))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 46734814781461) (lf 1153061708313116862)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 12282290327) (lf 123709890978005) (lf 3277083)) (node (node (lf 6375596055) (lf 131955757547606) (lf 6375596055) (lf 6375596055)) (lf 34638576148527) (lf 7315431461) (lf 3490133)) (node (lf 98967322140834) (lf 972891882211819656) (lf 1974385) (lf 11543085063))) (node (node (node (lf 756688309946753158) (lf 139649252048936) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416605713) (lf 122610110881991) (lf 141304224686273)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 16711590057) (lf 8265136760400524181660) (lf 3178801)) (node (node (lf 35736342732825) (lf 16913465468) (lf 35736342732825) (lf 35736342732825)) (lf 105015911309471) (lf 598057) (lf 3514795)) (node (lf 2751766537) (lf 6241787981) (lf 1153054011597390000) (lf 14362001415))) (node (node (node (lf 9961593105864873607174) (lf 139649520484396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 123709622493385) (lf 3350935)) (node (node (lf 10268893321) (lf 116561655005256) (lf 10268893321) (lf 10268893321)) (lf 12550750362) (lf 140202699612319) (lf 3506491)) (node (lf 123708011454617) (lf 565315) (lf 8389533805) (lf 3309935)) (node (lf 102816082665643) (lf 778319) (lf 8523849851) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 792728653582860428) (lf 132505178546321) (lf 14093884496544902529118)) (node (node (lf 11879587985) (lf 12214460470) (lf 11879587985) (lf 11879587985)) (lf 1387137825643986964) (lf 1810525) (lf 3457297)) (node (node (lf 121506840682637) (lf 16913129596) (lf 121506840682637) (lf 121506840682637)) (lf 8389042205) (lf 8302034753247350751392) (lf 3195211)) (node (lf 29140078370853) (lf 1646665) (lf 69826438324271) (lf 3383707))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 1531270608053633044) (lf 141304359002337)) (node (node (lf 46731190509573) (lf 123157785346106) (lf 46731190509573) (lf 46731190509573)) (lf 12282405017) (lf 121510733455517) (lf 3522851)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 13208400242012120989734) (lf 3424599)) (node (lf 56628540153895) (lf 876621) (lf 62129722499121) (lf 12214255623))) (node (node (node (lf 9887797112474236461060) (lf 105564659515436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446953) (lf 118761685827734) (lf 141303956119745)) (node (node (lf 47832446984211) (lf 138551351017536) (lf 47832446984211) (lf 47832446984211)) (lf 16711688345) (lf 69825498701915) (lf 3424565)) (node (lf 53328528744465) (lf 140200551833775) (lf 7315742763) (lf 3424613)) (node (lf 11342749833) (lf 100344827939109294114897932) (lf 1007699) (lf 16107044871))) (node (node (node (lf 1302663) (lf 12080144436) (lf 1302663) (lf 1302663)) (lf 106114751733905) (lf 119311307448473) (lf 3514795)) (node (node (lf 1269787) (lf 131954818023496) (lf 1269787) (lf 1269787)) (lf 4362559517) (lf 9371954918370892693662) (lf 3309885)) (node (lf 8265006124671624741008) (lf 46734412161093) (lf 8389500973) (lf 3482023)) (node (lf 102816082649251) (lf 1827023) (lf 8523833435) (lf 10201194520)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 1062946280693858444) (lf 8855378520966094717072) (lf 14093884494345342271550)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 30239992635415) (lf 68725987057749) (lf 3277079)) (node (node (lf 990879889489084556) (lf 123159530176596) (lf 990879889489084556) (lf 990879889489084556)) (lf 1564735) (lf 9445746396616225063072) (lf 3391821)) (node (lf 3557138469) (lf 12101424440460528091144) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 22541666164741) (lf 13892911144) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 990910679573102740) (lf 141304358969537)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 16711688375) (lf 139103322218701) (lf 3326247)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 925799) (lf 3277149)) (node (lf 6715398561535624495238) (lf 1794253) (lf 132507192107217) (lf 12886007872))) (node (node (node (lf 112710479126669) (lf 13892943916) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526761) (lf 119311441764553) (lf 3162371)) (node (node (lf 963857191877664902) (lf 14362001475) (lf 963857191877664902) (lf 963857191877664902)) (lf 1116992775226982552) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 106113677910173) (lf 1581121) (lf 1941739) (lf 3359079)) (node (lf 58826892337187) (lf 14832738501) (lf 8523800679) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 116560312827956) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320616) (lf 136903761928345) (lf 3211529)) (node (node (lf 102815008792731) (lf 14227767375) (lf 102815008792731) (lf 102815008792731)) (lf 8389091381) (lf 53332690051105) (lf 3375425)) (node (lf 2885984291) (lf 117111747322053) (lf 139104396091597) (lf 3539315)) (node (lf 1053944579064422562) (lf 62128917192781) (lf 8389501021) (lf 123155503644696)))) (node (node (node (node (lf 73735) (lf 131951865233436) (lf 73735) (lf 73735)) (lf 7449485359) (lf 5704933395) (lf 140203773386943)) (node (node (lf 46730922074131) (lf 138550679928886) (lf 46730922074131) (lf 46730922074131)) (lf 11437512780695877238806) (lf 68725987057693) (lf 3490073)) (node (node (lf 2214846487) (lf 138552693194836) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 15705358498) (lf 3342673)) (node (lf 99517145063587) (lf 972891882211819716) (lf 140203773452463) (lf 10469212167))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695688749) (lf 1761367) (lf 141304224751857)) (node (node (lf 116558702772373) (lf 12885549120) (lf 116558702772373) (lf 116558702772373)) (lf 12953493673) (lf 121510330736797) (lf 3260715)) (node (node (lf 35736342749209) (lf 139653412798566) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117047) (lf 7584145449) (lf 3408225)) (node (lf 22542605918217) (lf 1925339) (lf 1153054011731837104) (lf 1105999))) (node (node (node (lf 139271) (lf 126455380754476) (lf 139271) (lf 139271)) (lf 132503030849705) (lf 136904298930391) (lf 3252619)) (node (node (lf 1261025489527685140) (lf 2031683) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015911211163) (lf 140202833862871) (lf 3522871)) (node (lf 123705863938201) (lf 12953575601) (lf 1941613) (lf 3457387)) (node (lf 10994520702001000833058) (lf 14832738445) (lf 7986798647) (lf 92369177608216))) (node (node (node (lf 3288473609) (lf 131953475846196) (lf 3288473609) (lf 3288473609)) (lf 3557187603) (lf 9150562459341049888920) (lf 3244301)) (node (node (lf 119857371906203) (lf 15033172047) (lf 119857371906203) (lf 119857371906203)) (lf 4362510381) (lf 12986944728738600452128) (lf 3506497)) (node (lf 1351843) (lf 56630687899719) (lf 1135039063399416012) (lf 3219847)) (node (lf 7315267629) (lf 62128917192721) (lf 17181941996) (lf 138548666662936))))) (node (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (lf 130303739125925) (lf 132505178579089) (lf 69827243663455)) (node (node (lf 10805715081) (lf 105565330604086) (lf 10805715081) (lf 10805715081)) (lf 3959840787) (lf 14832853147) (lf 3260687)) (node (node (lf 121506840682651) (lf 2031695) (lf 121506840682651) (lf 121506840682651)) (lf 8389140509) (lf 123709890961617) (lf 3342663)) (node (lf 29139809902627) (lf 963883583378350214) (lf 69826572574823) (lf 3506557))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 51132995510293) (lf 140203706269886)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 104465886920854) (lf 139103322218715) (lf 3391773)) (node (node (lf 10805829787) (lf 16644751446) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 195720318058532) (lf 3539285)) (node (lf 1368103) (lf 972891882211803272) (lf 7584211025) (lf 11543830572))) (node (node (node (lf 900812294652502150) (lf 98967589650476) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446957) (lf 122060287959238) (lf 141304224555201)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 16711590041) (lf 9298167940976811278492) (lf 3309873)) (node (node (lf 53328528777241) (lf 17047683198) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 7583899689) (lf 3539297)) (node (lf 3288670217) (lf 7315529805) (lf 1007735) (lf 14362402902))) (node (node (node (lf 1187975) (lf 100067638165556) (lf 1187975) (lf 1187975)) (lf 106114751766673) (lf 136904298930389) (lf 3416479)) (node (node (lf 14563877013) (lf 117661166649416) (lf 14563877013) (lf 14563877013)) (lf 104466155389082) (lf 140202699579551) (lf 3522875)) (node (lf 123708011454609) (lf 581699) (lf 7584194637) (lf 3342703)) (node (lf 102815948431523) (lf 909391) (lf 8389615723) (lf 105563317338136)))) (node (node (node (node (lf 1327238) (lf 109961632350236) (lf 1327238) (lf 1327238)) (lf 1062946280693907620) (lf 132506252353681) (lf 14093884496544902529086)) (node (node (lf 14027071633) (lf 13893025846) (lf 14027071633) (lf 14027071633)) (lf 12148056213) (lf 53332555817045) (lf 3490065)) (node (node (lf 121506572181645) (lf 17046683727) (lf 121506572181645) (lf 121506572181645)) (lf 8388976669) (lf 9445746397716005191840) (lf 3244363)) (node (lf 3020234789) (lf 44535120453701) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 13745036271621) (lf 11274838056) (lf 13745036271621) (lf 13745036271621)) (lf 12819226795) (lf 12544200348022960848916) (lf 141304359002305)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 16711606453) (lf 139103053766813) (lf 3309861)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 16040911047) (lf 3490135)) (node (lf 56628540203047) (lf 876611) (lf 7583965233) (lf 12214919222))) (node (node (node (lf 9887797121270329483268) (lf 11543273516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695639569) (lf 999917878962077846) (lf 141303419248833)) (node (node (lf 47832447049751) (lf 139650862661696) (lf 47832447049751) (lf 47832447049751)) (lf 16711491737) (lf 69825498701911) (lf 3473717)) (node (lf 53330676293657) (lf 140200551833759) (lf 7449960491) (lf 3457381)) (node (lf 792726454291169416) (lf 14027432133) (lf 1007667) (lf 16107233392))) (node (node (node (lf 1433735) (lf 109963242962996) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 136903762026649) (lf 3522821)) (node (node (lf 10404224882845128286226) (lf 16644636744) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389140539) (lf 9371950412022486253726) (lf 3326269)) (node (lf 8265006124671490523280) (lf 5704851525) (lf 139104396091627) (lf 3359091)) (node (lf 129205167055019) (lf 1958095) (lf 8523833403) (lf 13892780056)))) (node (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 8855446076609906966672) (lf 141304358887647)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 11437260579116744491030) (lf 53332555767837) (lf 3375385)) (node (node (lf 990878240020267148) (lf 126458065109076) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738356244535) (lf 1925351) (lf 3457357)) (node (lf 3557072901) (lf 119311039013063) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 16040583343) (lf 120960776315028) (lf 141304358904033)) (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 12282306713) (lf 123709890863261) (lf 3424553)) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 843849) (lf 3244383)) (node (lf 8486285992611741450374) (lf 1925325) (lf 132507192107185) (lf 1105987))) (node (node (node (lf 112711552966797) (lf 116559775957036) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 136903762043093) (lf 3187075)) (node (node (lf 963870386419851398) (lf 15033172035) (lf 963870386419851398) (lf 963870386419851398)) (lf 1116998272919339160) (lf 123710025195735) (lf 3408183)) (node (lf 123705863954589) (lf 4362592305) (lf 15906726059) (lf 3359083)) (node (lf 58827831877675) (lf 15906480325) (lf 8523800663) (lf 16912539772))) (node (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 8855301943827363070096) (lf 9150593986187843240136) (lf 3227913)) (node (node (lf 120409073885339) (lf 14228774996) (lf 120409073885339) (lf 120409073885339)) (lf 3959791645) (lf 53332689952801) (lf 3408193)) (node (lf 2886000675) (lf 13691846853) (lf 139104396091565) (lf 3252619)) (node (lf 1417261) (lf 53331750395921) (lf 1711436586065690716) (lf 126454038577176)))) (node (node (node (node (lf 188423) (lf 16644276252) (lf 188423) (lf 188423)) (lf 4228243499) (lf 1744981) (lf 140754603065566)) (node (node (lf 46732801122323) (lf 139650191573046) (lf 46732801122323) (lf 46732801122323)) (lf 11437512784544503480342) (lf 68725718556701) (lf 3522841)) (node (node (lf 4228128799) (lf 139652204838996) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 892997) (lf 3375445)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 10470088732))) (node (node (node (lf 110511187435657) (lf 131952670539816) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 12618104422856248672326) (lf 141304224751841)) (node (node (lf 116560313385109) (lf 13893107776) (lf 116560313385109) (lf 116560313385109)) (lf 12953493657) (lf 139103053717661) (lf 3309867)) (node (node (lf 53328528793625) (lf 16644964464) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117039) (lf 6912811049) (lf 3440993)) (node (lf 26940786663433) (lf 128657491869900) (lf 1085498367919390896) (lf 1695879))) (node (node (node (lf 253969) (lf 131952938975276) (lf 253969) (lf 253969)) (lf 132504104607919) (lf 136903762043081) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 16912449603) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12752216234) (lf 123710025162911) (lf 3359035)) (node (lf 106113677893777) (lf 12953575585) (lf 7584194667) (lf 3211631)) (node (lf 10994736874783114616866) (lf 15906480269) (lf 7986667575) (lf 94568200896536))) (node (node (node (lf 5435957257) (lf 16644472884) (lf 5435957257) (lf 5435957257)) (lf 3959873587) (lf 9150593986187708924056) (lf 3326221)) (node (node (lf 1286173) (lf 15034081376) (lf 1286173) (lf 1286173)) (lf 4362510365) (lf 1585320401457250336) (lf 3522881)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 1080994218401956012) (lf 3375485)) (node (lf 90673421184014633310388236) (lf 101553901283135817486237712) (lf 17181941980) (lf 139648178307096))))) (node (node (node (node (node (lf 548899) (lf 102265050841116) (lf 548899) (lf 548899)) (lf 130303739125901) (lf 132506252353737) (lf 69826975096895)) (node (node (lf 11879456905) (lf 12214362166) (lf 11879456905) (lf 11879456905)) (lf 1482805) (lf 14967070875) (lf 3293455)) (node (node (lf 121506572230805) (lf 2031823) (lf 121506572230805) (lf 121506572230805)) (lf 3557138461) (lf 123709622460577) (lf 3424585)) (node (lf 3020202019) (lf 1035941177416278150) (lf 69826572574767) (lf 3539325))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 91277957943850287122169894) (lf 1531274456545771588) (lf 141304359002361)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 12953510069) (lf 123709890977949) (lf 3522845)) (node (node (lf 10805829783) (lf 138552827412566) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 1892455) (lf 3359063)) (node (lf 30239321546787) (lf 647245) (lf 7584210993) (lf 12080021511))) (node (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (lf 62125695672337) (lf 999917878962077846) (lf 141303956250849)) (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 12953395353) (lf 9298154428528259072156) (lf 3375413)) (node (node (lf 53330676293661) (lf 139654889193596) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866543) (lf 1925227) (lf 3375461)) (node (lf 10920688686960707141640) (lf 5436448781) (lf 974931) (lf 15033491552))) (node (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 123709622493337) (lf 3449251)) (node (node (lf 14563942553) (lf 123158724870216) (lf 14563942553) (lf 14563942553)) (lf 4362559541) (lf 8265145767599913156766) (lf 3195197)) (node (lf 7084274890716363292816) (lf 680003) (lf 7584194605) (lf 3408241)) (node (lf 129204227498147) (lf 1712335) (lf 8389615675) (lf 10201096216)))) (node (node (node (node (lf 1409359877) (lf 10469629980) (lf 1409359877) (lf 1409359877)) (lf 1062946280693907596) (lf 8855446076609906966728) (lf 14093884496544902398014)) (node (node (lf 14027202705) (lf 116560447045686) (lf 14027202705) (lf 14027202705)) (lf 12148048020) (lf 53332555816989) (lf 3211543)) (node (node (lf 720662262378037388) (lf 17047347326) (lf 720662262378037388) (lf 720662262378037388)) (lf 11658900736126495326236) (lf 9445746397716005126304) (lf 3260747)) (node (lf 29139809902597) (lf 5436416071) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 22541129293829) (lf 109962437656616) (lf 22541129293829) (lf 22541129293829)) (lf 16040452267) (lf 1531274456545656852) (lf 141304358969585)) (node (node (lf 46732801122309) (lf 131953878499386) (lf 46732801122309) (lf 46732801122309)) (lf 12953510057) (lf 139103322218709) (lf 3211559)) (node (node (lf 12819095707) (lf 16644833376) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 16040911015) (lf 3539287)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 13577312605488510795824) (lf 12483354682))) (node (node (node (lf 9887797121271134789636) (lf 109962706092076) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62126769446929) (lf 122060220711062) (lf 9482770506746634698944)) (node (node (lf 84023517546408279781031942) (lf 13422362691) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 864791196094234776) (lf 53332690001951) (lf 3506485)) (node (lf 53330676293649) (lf 7084410014100092207262) (lf 13355992209000642732074) (lf 3506533)) (node (lf 1400875) (lf 14832771277) (lf 679987) (lf 2031623))) (node (node (node (lf 1695903) (lf 12080242740) (lf 1695903) (lf 1695903)) (lf 132503030800529) (lf 136904298930377) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 138551887888456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959857197) (lf 1843297) (lf 3277119)) (node (lf 1335331) (lf 5704884293) (lf 132507057873069) (lf 3391859)) (node (lf 129205167022243) (lf 1712209) (lf 8255266875) (lf 116558433779736)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123155772080156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 5839167571) (lf 141304358887615)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 11437512784544503578662) (lf 68725987057741) (lf 3408153)) (node (node (lf 990879889489035404) (lf 131955623329876) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823350956091) (lf 1892515) (lf 3178833)) (node (lf 88253503491431971867082756) (lf 119310502125705) (lf 140203907735727) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 117659019165736) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 118761551593620) (lf 141304358904001)) (node (node (lf 117110136348821) (lf 12885450816) (lf 117110136348821) (lf 117110136348821)) (lf 16711606441) (lf 139103322218653) (lf 3195179)) (node (node (lf 14966841503) (lf 16644882534) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 843817) (lf 3318163)) (node (lf 1384489) (lf 1794255) (lf 141303419347153) (lf 13422362631))) (node (node (node (lf 112160656195725) (lf 117659287601196) (lf 112160656195725) (lf 112160656195725)) (lf 132503030849709) (lf 119311441764505) (lf 3195139)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 140202833862875) (lf 3424567)) (node (lf 123708011454623) (lf 4362592289) (lf 16040943787) (lf 3391851)) (node (lf 58827831894059) (lf 13758931085) (lf 8523800631) (lf 17046757502))) (node (node (node (lf 5435957261) (lf 123157382692916) (lf 5435957261) (lf 5435957261)) (lf 3691421747) (lf 8265118743802991411352) (lf 3326217)) (node (node (lf 120409073901723) (lf 14362001487) (lf 120409073901723) (lf 120409073901723)) (lf 8389091373) (lf 1585320401457348688) (lf 3440961)) (node (lf 10699336765825203077155) (lf 14228750533) (lf 132507057627309) (lf 3449251)) (node (lf 3288703013) (lf 62128917192777) (lf 141304224653533) (lf 131951596797976)))) (node (node (node (node (lf 319495) (lf 138548935098396) (lf 319495) (lf 319495)) (lf 7449468971) (lf 51132995625029) (lf 140754603065534)) (node (node (lf 15944596496389) (lf 105565599039546) (lf 15944596496389) (lf 15944596496389)) (lf 12819292327) (lf 105181121531399715726917660) (lf 3195163)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 69823350956079) (lf 892965) (lf 3391829)) (node (lf 99517413531813) (lf 936859236700815496) (lf 9372026984762365821102) (lf 11274616839))) (node (node (node (lf 110512261177481) (lf 16644374568) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 12618104422856248672278) (lf 141304224751809)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 16711688373) (lf 139103053652125) (lf 3391789)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 925769) (lf 3473761)) (node (lf 3288670247) (lf 1679437) (lf 9445818464107209818288) (lf 14227767303))) (node (node (node (lf 385041) (lf 16644407340) (lf 385041) (lf 385041)) (lf 106114751766697) (lf 119311441666201) (lf 3293443)) (node (node (lf 1261025489527685128) (lf 17046683715) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12752216218) (lf 140202833862815) (lf 3391803)) (node (lf 123705863938193) (lf 17248559265) (lf 8389501035) (lf 3244399)) (node (lf 10994736881380318609451) (lf 663631) (lf 17249018073) (lf 98966247473176))) (node (node (node (lf 5436219409) (lf 138550545711156) (lf 5436219409) (lf 5436219409)) (lf 3691405347) (lf 6376104027) (lf 3162383)) (node (node (lf 85837127537679366701088780) (lf 15436734566) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8389140533) (lf 1585320401323032608) (lf 3547567)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 1135037413930401964) (lf 3391869)) (node (lf 97318390292621) (lf 123709085556937) (lf 140754468831452) (lf 92369446043676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739076749) (lf 123709085524113) (lf 69826438225983)) (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 3557187621) (lf 122060556427418) (lf 3326223)) (node (node (lf 88521223348365) (lf 16912449615) (lf 88521223348365) (lf 88521223348365)) (lf 8389042221) (lf 9445746397716005191888) (lf 3162443)) (node (lf 3557072931) (lf 1035945575865442438) (lf 69826438324327) (lf 3359103))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 1531274456545771540) (lf 141304359002353)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 12282405033) (lf 139103053766869) (lf 3178785)) (node (node (lf 12819112095) (lf 139652339056726) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 6912794663) (lf 3408215)) (node (lf 30239724216359) (lf 630851) (lf 62129856716849) (lf 12080701492))) (node (node (node (lf 15944059559941) (lf 102266124582956) (lf 15944059559941) (lf 15944059559941)) (lf 35737416572945) (lf 122060287959190) (lf 141303956250817)) (node (node (lf 47832447000599) (lf 16644571200) (lf 47832447000599) (lf 47832447000599)) (lf 16711688361) (lf 1826911) (lf 3391797)) (node (lf 35736342700049) (lf 140200551866527) (lf 7449976939) (lf 3391845)) (node (lf 11342766217) (lf 6241755205) (lf 974899) (lf 15436144742))) (node (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (lf 132503030833297) (lf 136903762026697) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362559533) (lf 9371954918371161129118) (lf 3277117)) (node (lf 8265006124671624773784) (lf 1613893) (lf 8389501005) (lf 3457393)) (node (lf 129205167038635) (lf 1695943) (lf 8523833451) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 13892812828) (lf 2483101701) (lf 2483101701)) (lf 1062944631225090188) (lf 8265082710607389065360) (lf 14093884496544365527102)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 53332555767885) (lf 3227927)) (node (node (lf 990879889489084564) (lf 117661971955796) (lf 990879889489084564) (lf 990879889489084564)) (lf 11658900732827557789724) (lf 9445746397715736690848) (lf 3342667)) (node (lf 3557105701) (lf 44535120437257) (lf 140203907735787) (lf 3473791))) (node (node (node (lf 40133315338245) (lf 11274936360) (lf 40133315338245) (lf 40133315338245)) (lf 12819226791) (lf 120960776315076) (lf 141304358969569)) (node (node (lf 99516339658901) (lf 16644522042) (lf 99516339658901) (lf 99516339658901)) (lf 12953510041) (lf 123709890928797) (lf 3309863)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 96111964126363120197550110) (lf 130857387475110) (lf 3391835)) (node (lf 127005338443943) (lf 1695949) (lf 141303419363565) (lf 12885426183))) (node (node (node (lf 95118293082253) (lf 11543371820) (lf 95118293082253) (lf 95118293082253)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 9482770504547611443392)) (node (node (lf 819742003801809030) (lf 14227767363) (lf 819742003801809030) (lf 819742003801809030)) (lf 1116998272919437480) (lf 69825498701855) (lf 3522869)) (node (lf 87046201075363972919820304) (lf 9371810785588483047582) (lf 16040960235) (lf 3539301)) (node (lf 25841543503907) (lf 15906513101) (lf 1666398940255895602) (lf 2031751))) (node (node (node (lf 1695919) (lf 13893009460) (lf 1695919) (lf 1695919)) (lf 132504104607889) (lf 136904298930329) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 139651399532616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959857181) (lf 53332690051153) (lf 3350935)) (node (lf 2617548835) (lf 5704818693) (lf 139104127639725) (lf 3424627)) (node (lf 1053937981860438178) (lf 53331750395977) (lf 2072701) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 6107603027) (lf 141304358756543)) (node (node (lf 29138736029715) (lf 16644489270) (lf 29138736029715) (lf 29138736029715)) (lf 11437512784544503578646) (lf 53332555702301) (lf 3424537)) (node (node (lf 1302559) (lf 16644735060) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 1925283) (lf 3211601)) (node (lf 95119098552483) (lf 114912455598217) (lf 140203773485287) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622125) (lf 120960574849172) (lf 141304358772929)) (node (node (lf 98966516727957) (lf 109964048269376) (lf 98966516727957) (lf 98966516727957)) (lf 16711606425) (lf 139103053717709) (lf 3244331)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 7584145481) (lf 3375457)) (node (lf 26940786663461) (lf 1925327) (lf 1153054011731837136) (lf 13422878792))) (node (node (node (lf 112161729937549) (lf 123156845821996) (lf 112161729937549) (lf 112161729937549)) (lf 106114751783081) (lf 123709622509769) (lf 3227907)) (node (node (lf 13745439023113) (lf 16107044931) (lf 13745439023113) (lf 13745439023113)) (lf 94905178124557991190806554) (lf 123710025195679) (lf 3506487)) (node (lf 106113677893785) (lf 1441187619047604256) (lf 1925291) (lf 3441003)) (node (lf 58827831861283) (lf 15906611405) (lf 7986798679) (lf 85772107743256))) (node (node (node (lf 2214731785) (lf 126455917625396) (lf 2214731785) (lf 2214731785)) (lf 3557187619) (lf 9150593986187843240088) (lf 3178765)) (node (node (lf 102265185861787) (lf 14362992726) (lf 102265185861787) (lf 102265185861787)) (lf 8389091357) (lf 1585320401457348640) (lf 3473729)) (node (lf 11476967587) (lf 1630279) (lf 139104127393965) (lf 3187075)) (node (lf 3288702989) (lf 53331750363153) (lf 140754468831452) (lf 16644243480)))) (node (node (node (node (lf 581639) (lf 139648446742556) (lf 581639) (lf 581639)) (lf 4228243495) (lf 51132995624981) (lf 140754602934462)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 12819292311) (lf 105181121517887267174711324) (lf 3244315)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 565285) (lf 3424597)) (node (lf 94569275629730) (lf 972888033719779464) (lf 9372022478413690945710) (lf 11275395112))) (node (node (node (lf 110512261243017) (lf 138549740404776) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 12618104419007622332438) (lf 141304224686305)) (node (node (lf 17044108140563) (lf 117660629778496) (lf 17044108140563) (lf 17044108140563)) (lf 12148088985) (lf 9298167940976811344076) (lf 3457327)) (node (node (lf 18143888220177) (lf 139654083887216) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309487) (lf 925737) (lf 3490145)) (node (lf 26940786647049) (lf 5436448837) (lf 1153054011731607728) (lf 14228185172))) (node (node (node (lf 647185) (lf 138550008840236) (lf 647185) (lf 647185)) (lf 97318390276241) (lf 136903762043033) (lf 3326211)) (node (node (lf 1261025489527668744) (lf 13422420040) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104466155389082) (lf 140202699612375) (lf 3440955)) (node (lf 123708011454621) (lf 1153027620231053472) (lf 7315742765) (lf 3285391)) (node (lf 96218878664867) (lf 647239) (lf 17181909208) (lf 100065759117336))) (node (node (node (lf 82209907429036952849055752) (lf 139650057355316) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405331) (lf 104576584825608357357961242) (lf 3211535)) (node (node (lf 88521223397525) (lf 16107044943) (lf 88521223397525) (lf 88521223397525)) (lf 4362444829) (lf 141302345490653) (lf 3211591)) (node (lf 1400995) (lf 98531217821735768159698950) (lf 1957999) (lf 3416479)) (node (lf 130304007577771) (lf 132505178579145) (lf 16980476124) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2294978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a394c215052919ce3b98672807f11c401f83a28ccb13dc3328728957315c42fb4ab79272176444d4ab5924e176c44d4ab385fa232a387c70f07592ac623685de955f09d414c4aad85ca22ca555c45108652aa62aa85ba872b111c1ca844c954f025406f4aa58e7613f2551c491084d2a862e48426953f030c0608964953b063c4f34a9b851217342134a99898e113254bc45b088d2a5606385db052d094e131825300e12a4e0a184fc8d2f1a5c3ba8a918e76274234dc7750d2d19b6336869a8cff19fc03046b38eea1aca547c0a115012a364cf84fc951718ec49849d187ea13f2385c70b075926164e88a828e3b261438e4a8989e20362543c14b01b12a161b589d895070dac2164a81828629fe01b80de94fb18f42fe470d814e10a232dc3ad0cb61c3253dc0bd13d929e60d3832105291a663a0869892cf259c34b4a7783ce083a53ac5d903520a52392c7890e4929ce19882dc94e3120c07c46ed8d061d7c376425984b201c2537c79b14db14540054a6b8b22186a534c26f04b601c2533c33b0c3929962b58a6094c710240384a618ae20eea383c3810885194e32987070759297e3bc865494bb0b74242862282d7153c2ce8233045a0b6a0b3c16700ca05aa308c07900ee0d5a273c12f090a139a307c6110b86183a520c5c70b961832517c18f10f528063c0871f8eea1c7a363c5d5064a0a5a331c3030ff90d060f182da867f00ac038802f81e20d0416e402b83c20cfa006c02d005e0034007807300ee01e401587d9107a280433182c91051198e3cf8831056e209413a82fb0ffa0a2436382e505f2198c41388210de60d5c18882db05ba07845204a2189be121a017c02b145e00bc51045498a92148a52dc5590bfd296631585f88cd30e04226402f805628bc006800f00e601dc03c802f0fce004433487f694af067405c828c94ab1c241d64a0b816a284a19fc33f05b519a616087eb0f2e1f7417d87d705fa0b9417c87f90fc21f6c33487ed097617fc2b78577077603cc1708a0b040a0442334c2b50fbe09d4334828894a718942fd4a5185ce22c2527c92f0602215a526c88105da2112525c7230d9e279a524c345068e01c2523c6cd13cd29163148a4389b2187a520c0f100e128fe07882e0947b12d431485fa9477078c1704a398162284a4f0c33313c128de265860c92f325e416d4a0b85ba0b840938a0a946b09440384a2f857e28bc4e24a3383d20b6a517ca2f00f201dc039800f001a0b2c159889710f609d43e7890505121b1c17282f90cc622bc42e86f306ae0c4418d8943146625f40384a3383c228c61a282da945f271451782cb103528be17d89ca945b12d42fd4a2b93f20dd2514c2f905ca211a513c33b067a01c2512c49109f9288e4e28a218fc60b1c3fb4a1f888e1fba50cc2cb0fcd1c864c184288cd31b1c36686630cd21bcc3908a1906ae0bf418d87f90ff6287631285de94370bf43fc4a1988b610a420a87ee942f078c1054a1585f20bf442f4a13897610ca508c5170775283e43d8a0d85fa2502505c22b00e1282617c885c940f066c1464a0585fe2082351c77f0d45280e31685de940326e441149ff8ab227f624485f693f709842b985c093f30f4c1e885f693ef0b043ee49f588da27ce31d85de93e3164430e49ef8ae617da4f6c381089127ae2988934873f0e7c1e549e988e20f2a1cfc3a1073e0dc420949e784ea0a224f2c3390c39278e104820b07b601524f0c33500e1277e113812700e127761f283e707411a9633686a484af095c03847478efe1d1a1e5c3a1073e0f2c1ba46658cca1cea4edc2c91079276620a842893af15cc2fc469d8ef21a7235ec77f0d7927563e5800a93a71f3c00549d189fa26764ce871c939f1e9c00549cd8f46002a35ac7790d69135e26b84868e970afc16288668ccf199c3a5852293970b2c4e4c2bf10f5271e2388469122d271616582c5118d270e3df88f300e127063d8800a8e931dd43a449bf8f5a002a35cc75f0d7126f6332871f085926ee433887d0c7a21ea4dcc2c3057e20f24dbc47108ba248a135c26b0b7d26d630489b38f0e1cda4d8c12f01f126be1e88372935b0c9430649ab81b21b4636887890d2526a603083ad0cfe1de438449a7895e10ca4d2c4bb0bf5268e2568432934313dc4cfc6f90e7f1d0439f499d8efe1ce236cc66d0db1266e249814509ed1e1e3c4878693330b6c4cbc17f0015265609580ce932703cc2434991899613da4c7c4bb0bfd26363c686d58eea1b524c5c78d13131dd439446cf8cda1b3a4c3c6c7130b1dfc34a498392e21b324c0c76b0b9d25fe03080390cfa1ddc337497d81e20b724bdc0b5051925e60f1800a8d0f013c108466180c21984343497784ca0d7a4bac2c7105925ce20a85ce92e319a4390496f842208340bb81f08efb1dfc3be47518f121d424b6c6f112d71e24368496982f214624b3c7750de9259600380610caa1de433f46598b8a109a32bc0070cb2195a4b1c7690e951bee33686fa92c31dfc38e495f812a0a32364c6650d912576205826d0b7d197e00386610cbd256e07982e092b31b4414b49578efe1b1a360c061049e19f43bb86c085b30b64106415d82ba054c03849558b2a18724a9c36b084925462ed80c7087d253e25584bd0775253606584cd063210f42e6829692970fc424b84fc929322bc4a3c2e710b9) (ReplayFast.packedGroup 6 0x111658d84450f5a211c3f08b330636294c4594b33847e17ec31d86250c7222a445988ad029617541ab86f112d61e1c29c85431156227c22d8b3715d229023d6c7ad05ce1f6a3d6c445062609ec2fd863b0c4a18e459986f112d62a543d68b3505ce21342a1885a8f5b249c49f845b0f47150c4774445967211143d182e70f592ce63ed82e70fc111162fd863b0c4a18e42228b3896772c444354b39908e22a445988ad047e052c2ea831b06ae1bc44b587870a7222ac2a1889f166e2904263870715d12cde54a829714aa229a597c42309f91116147827b06262ccc37886f512d61a6c54a8a75165e2cd449389311272052c1c088d3012a043c4ca84e708892cd6189827b14ea2a5436380bd05ce21545888858965f0c4c59986f112d62cbc4778543127d2cce173885710b62cc60a5824906ad2cbe189827b0d8e2a5405e8b2f05ce2152597c449165b0e14595c5150e5d1a5e0a184930d2e2a3a592c3250baa09ec3638b1d052923e61a888f905a62c94594c81d05d222c2592c5dd0bf523e61a88b2505a623e43f082e90fad23e647c8805116202840a085fb0c76189431c88a9116622b4249831b04920d5c37986f50df2258434d873f0a7210b454080df09fa13dc4558367113e00a41f68ae907370e041cd48f984f60c4c174881d0bf618ec3128639102a207c40c814b04920d5c378896b152a29d43638813102e02f458885431015234e53d80d88cb3028406f80d9006200cc469849309fa10b41ee8361163a196414a48d391a623e44988b1d0f892c9e56184f6964b229417488109643297c3f14b1d834e2c72399c3110c3d13460618a9f0cae0fdc39984fd09f6122c2684b1b962a2c6c5904b238c7a18ec4604b2190ba217c52f884896372c6c45782f310352c6e58c82f316352c7e38d8737085a13f41b383ed07452c760d28a9e9637201c52f881c9633227458bca5f11612a9634d8aa4962b2c543ff82e710092c5617482ff108d2c4e31c85de94bf18f42fd4a55817a2c423e2c5d505291efe417882b12c9034e09580d28f77255c369479b84ee09e432b478987ae0f4c21b44d786860b6a07ac0f50942135a3bfc48305c11de613a82968eef09d414a4775841a15b41dd434b8c6a0d2a3b9c5db14bd1dc63e2800a8edf1f4c005476d8f2e002a3b4c7ab00151d9e3df800a8eb31f0c00547578f36002a3aac7d500151d4e3cf800a8e831edc00547358f760eea397c02700151cae3d9800a870f0f9c1c3438387ce0e0a1c2c3e707091bbe3dd800a86ff0f7c1bf437d87be0df21bdc3df06f50dfe1b1837e86fb0d8c1be437b86c60dea375c6ef0dd51ac637786b08cf71bbc33d46758dde19d2030c73500c1001e39a80068d1f1dcc34747018ee61c0237ec77914a919563bc86548dcb1de4372466b8eee19aa0bac6fd02e9005637e80148d7f1dd435f47058eea1c12354c77f0d511a163bf868488ff1dfc23f46818efe1a0236ec77f0db919f63a0867c8e271d0439546898ed21a221e4c769079108963b4822480ff1da403f47118ed21d9a345c7890d15173e3b885ce8d7f1dbc2e746a98eda173a2a6c7570a991a2e3a9854c8d131d642a646858eaa153223fc72f08fd0f2638983c88d031c441e442258d7e08920bac6a902e901fe344807e8cfb1a2c03f40618d0a0182335c67d00c119763408060802b19ac00a40078cba001a56bcacd15ad2a7e00d8a9e929b176c4a643ad87c60eb20b5c3eb02d525fe00c897e9623116c4f64a778ade29da363c27b0d8d06b600e81ac87f70f741fd458d87c61632268c3e109a100e600c803886ff007c1bf437d803e0df21bdc01f06f5033600d80cc961f0d0c311404180420102208c3e50821103e1f2840e88270f94209440d87ca1032068c02301a1034e01180d2819f008c06741b3804a06ca2cdc3eb0b3506c601281b08b3b0fac2ce44eb87d213aa272c3e909c913a61f484e88b3f0fac2cf40438042010a55fc22d157d29c60828a7089cf0fa4273499580462652586c63709b2142a52fc415018e10f2341c68300c11bb60038a5f0d190cbe376832e8cab195400346e38dfa1b8a585c3b1077215e24efc52108591b6e3c486da811302244ef4b0989aa187a583c63314852c1605d811484ab099c12a807093031e244c047098f6205e400543ad875a163438487790eb52c0e26384429603120430f4aff87ae0f641064afd804600941514ac591462b1257dc58f0c3916f61e683d70b792be62a7861c95ef0cdc16d4af58c6a16442dc46a78d4e01821c5c4f5071610ea353c67d0eee1a9a4a9c5c912a525663c489588ebf0c24178880488970e0422546ed8dda0182341c75f0d052bce178888095e3182c577c1a30afe14ba576c27514e92bae24182dc95d322a445984cb114d2b9e14282d092e70c441af476b8f121dac4b94ae5866e0d7a571c5910b7d131607d84c495c3079c16d4adf8a3e10b256ec415084d2b6e1f583e70a5d2b663e3800a95af16fc2e083d70a9e0eea56ac48108852b4e1e883cd07312b461888a74959f0094013852e86970cdc16e835f01e229a2134c4d90885095e134825686930d241a58070959b0fac1f285be9597105421f4ac98046002a563c0bd088d2b163d68070958702f4560c4c7088d2afe2aa81ee832f065c0f18208957b1e042f94abb8bc21832328c7770ca2)) (q (ReplayFast.packedGroup 6 0x2e5e2988838972b1b1c3688a8697271afc3c64b918732021c0204b5f8baa031c2658b5e971b209c5c682ab10452e3615882e51051251e18a8b20812302444a38899116225045c68b8f855621f25c6c2b116c12e2e1fa898496c30b94464494781222d8445789470bf621ec29f893b0c820b944634b8989f6169c3074b87882e122c2134329865218324a3c897128e0a944634947915e14fc49d8b85128d2d264e9853516912e162b985fe9707174c4914b818a2a274a5bfc02901bd2dd6172887096c32dd45b04b7992522de448f4b7d856221125bdc8bb07752de620a8b5696ef006c00c80da96eb17ec31e86390a7e22b417288c4964f2c9c06c4b738de21e1c3074b71863a0c7c32e4b6f87f6194c38a4a8f8142124c5478b6d8d2a25845414b6196c217ea5b5c5eb062a19625b4c86f07752d9e2a7859a96cb052c0a0881496c7222c1dd4b61812218e429f8895055621e25afc415150e10f45aec7250d252d6e4b0842c96af02842498426966b17ac32c4b218bd60c82586c48b091e1c3a51bc3f707de2d4250fc2ab0fbd19662e98a36864317442c1860a831b066c3b640918122287c48c87d1120e23243fc88b1128209ec0c68659014e2cd44a28b57125e2c3449284151642031c2ed827b0d8a1b344b587250d322a5414c843f01b60c8c19081a9006e00cc5acc65d0e020df25abc7f91232029c458827b031e0a245ab8a8912492d5e3818b4c9513031c20a86c50d9a1c9434c897115112d563818b1895131dcc5448426966b029c13d8325166a2a5453a86c7124a24dc05e8b11169b15044764b358da6255c590c18f0511196646482bd10f906364a088c90c621924323892f127a2d544a2890711b61f4432c82ed03191966192827b16990636053827b064a17ac59a85d50da61b5c4b586d512ae1b744b086990cb21e341448b4f0c1a182c0c1818d099e13242c08b2103b613c45a14b55928226ec15e88c8969b2a5453a86c7124a24dc05e8b111633150c4764a1f8122287c58c88ae943f024450f8b4c96a718ac2fd4b4d969a17ea3ddc7bb0511076e03086830d761a840ed80ed05ad2d4626484cf13512d3e019814901bd19662498143166a1754349871b0e6e19644a584f709fa1b54264878d0c16160426783f913512d364638641169714fc49d4b498a2a24d25a3ca0713a52c8606f80d900662a7a50fc091143e2c825a2cb1312552c3622c8b0c94c32144530885a8cb313b40a18658968710642134a1f943e0c942fd8b418c7a18944654a1f943e17ea59fc45b116d287e13d863d1646189431c88c5119617542f58b3f0daa1e342a1860d0c1622dc26384cb0b0622fc50f88c2967f2a5453a86c7117e230c05e8b110a8622da59ec48f09f92cd62ea81a70b0a0a544c6860a81230244147835105a52b06322844588b2177a048c44511620244173885e94d700a41e540918122234a3d6c92511da1c0e22d85de81231eb4189827b1582024453a84d1926e04e628a876e81230c4c13d87f9120e1f4448c86d30dae1b5436e86990e261e34048892f08b211b449288ed0bb610540638773006e10fc06d84c701ba0de404a850d0272051c49b810f022a03a402780530822168410e8a6b128908762f5860b05ae08742a580610ec21632048c96b0de21b5c389869901f60c4c3fc890711b61f4448c814b06ae091c11d8249012213440638773150e133404c80a50cba1c0c32b44d18e7e1a6448388db0fa2249422d88ed006e29fc06e8099014a1c0c26840918daa1e3436b86990da61b7413d89070fa217542f5860d0c16132c26784c9124a0184341845b0ec21a84476809105ae152c29d858c9583177c3d6c7ad11a70ba440e47ad8bba07cc189827b0ff224243d68a9514ea249449b8ac1128a18bc316892f127a052c12483570dea1a6c2a188ed0702234c04a8115009e01041cf4ac1862609ec53a8937152a249436380bd162223b4560892f0c8a2cc62a1893c95830c4c2ea86c7017a17ac0a58b3106ae1bc43c38ac10c192cc613d83130baa06f414a47ad86261fe44b586f10f5a2514317862d125e2cc449e47ad8f5a24bc3228b1b8a7e24f23d6c6d50f1a175418985eb0c1a182c4b586f10dae1a6436986dd01f609ec3fc89070fa2052c26784c906ae091c11d80610d061aec350809105ae152c0ed870382da1dba222c4450f5a1c0c3f085fb0c76189431c88a9116622b40a585d5063609241ab86f112d61e1c29c85431156227c59b8a41098e2ba450fc45b0e0d1c0e58d87ed0bf6177431287fb0bd6175418987030daa1e3431c87f50c4a1fec30585830fe614543b647038c721fd412486250ff617ac2ea863b0fe21fa43ca831304f629d436382950fe602f40d38a1f0f261e4437d871306ae053409e86610e062cf420a84cb166a10ea59ec0bd0fde2c442a187e6943f18943fd863b0fe2183426384cb143d2c6e2fd86390c4a18ec0f98b1b06261b4c36b896b0daa1b7434c86f10f1a2cf44988b31127d2cf6189827b01f617542f5860b0c1a0f8c59c814b099e13241ab8247047609243e480610d061aec350809105ae152c0ed816d13a9024607680910182036259cc53f12552cd62a1837c963718e43128b1b0a7e24fa58dc31304f629d454a86c7017a18e429f8b1a96670fc44d44b1b924224cc58888f98a8223a23d6c28f11f1) (ReplayFast.packedGroup 6 0x323e25e85710bfd322e0ad8c8a991b0e0423b4c8b82a201c2457c133115d298e5718c8714c532262b585f8990f164430d81350c39321603d807709f531a62e58a9493570fd44bf41339356209c0998c691161320e229843298d30b1c1608c6899030b046084965834e06944b249ab8a6a26aa63fc1b901b531f62368bfc98f710544a84c7188da31c25efc46d0c8a10141d08041010602145ef850f09022b5a62ac6590f261e4436c871318a931e60a5865901ba19b43c94c778b2227c42978515045e06c221fc5cd087d31d630689b309ed31ce22980ce935726ac4554c718c5e177a637c0db18db0264052865498d702d44d34c6998222272552caa501bd310e2448426980f16142c089a8966f10540538aa2965f155c0f84b1798861ce21c5c73f07161092574c0b5086528a61558c10935714544df496d87ea13ea450c9ab0ef104ce5148b2f0265033e22480cf0885227e21783730dd315dc2ff4133945218944598639115a1ba444e8b171152301c41382cb05820ad43f088651102052c2ea831b0266229c57480c7181e13ec2d5896c8267301c41382c110ca0ad444082751452189445986e9113a0c6c2ea8b1711520b2c3f0814b113e177431c88ad114214c44558b3707021b4c36b896b0daa04cc4ab86990e7e1bc43c688a506ae3174053824d1712300c06f84cf12fd301e51486390a7e22b2099c449180e033e09980ce98cf169c59985e70c15314636b86d50e261e346284c65933a13da631c38708b60e12607c7370e861e1c37d860f0b4a0d5a597c6390a7a22b2382c357181e16b21c8c14b07ea093401a83570dea1be434d87050e7e037c597839098c326742124c5b8bce316a62fc4150875317618e823d06ad316e2f489a88dcb19fc372830e958f2b1c14b4c59894e10ca599c3f91665315e0638c55952a173421e4c53813e2a02628c43d0b921962514ca29115a1ba444e88a30bf217ec2b585710ae60eec2558b14988f17342e28562945314fc4138a2905822192514c6e9113a0bec51488050bf215bc623496d86ae25b43bc4c4f8c361874263831109f6267e4cf8356989b129c2fd4c4b88ce177a624c71d150d311e45185fb0aee305a622c3d70bf5310e4b084269883052c1ab4c3f98762b7261ec63d0bf130ee24485fa98730fd44c2c0a1130930ce4c18a82930b050c24989849427114c50946e98c7a177c16388270dd2229c22d8541113d1ba631e82c7104e0b243f085df057a21941588881018e1ba44528467113e00dc61b8c330bf530de06d8c2b8d2a255c54e46e9962e029c61588a8861b1ba41864c3585321b4406d4c3388d612ec3f0809f100930c60538c2b95122a7260bc4ab07752c5e31d8c17162e229416487e1058e209c15e88650562220461586cd12e2029c2fd848915ba11144534c2b814e2a7258bcc17095a17bc58b4c17982e30ac44e88a3096212d425183bb0ade2c52617c56f077530b62a8857a985718ec2fc4c29884e1c7406c4c2788de177a612c63b0889308e0a180d898431e1c32c4c1f94ea30764b683569837189430e4c19895a305e31d85fa982b153c2fc49af935e10ca609c9f906e5304617e82eb10c9303e38886f6981b0aac172887c981722741558bcc981325ac14a4c0788a6110a602c22f046218725ffc22917fd2fde0518bf701be1a544ab89610512004c3864c0383260a225fbc00f00222fda600c3410edd2f7654a8bdd0ee52ffe0bd81ee84b309b412c4bfd8c8a177a5fdc27506360a5a5fcc13301a12fde390828897eb0bec4644bf38e021c2a593c6990e7e2c9a5f8c373085d0276018809d01bd2fbe2e5860a97db09f413f86548ccb19943b94beb87ea2a9453f4be98d361cea5f3c19b0ecd2f962e984cb0c112f8e2168b8706d226a25f0c4290e3a036a5efc645080a11b42884bdd8e261b5a4dac9b509e926f624889bd0be52f6e192827b166a263454a4bd9833627024dec9bd0f012f5e18886208833098c3434121883210a208cc119024213da5eac2810d512f4e10c83ac94f309ec53c432384f6030c1914bd18b1e186a5e7c799101226a25e6c2eb05e2219a5e5c5890c152f263e488d713512f1e09d80c301b92f161ee83e109e92f0e1b2836108492f065bb8b8d13512efe42787a1109626a25dec03501bd2c7617388208ac70a5458e829686470c8c14b455b8ac6156c290870f0cbe106404c8428977724241dd4bb9898e1832479c8f307752ede5bd8571118904fe019813f01bd2ed62b9857712020eea5d9c32d065619fa24ec0fb017111f62268447070211ea141c28308321aa21e3c47d084e0f1c24e4bb18cfa09ec4424baf891613da5d6c01b003203725d5c18105192ea65d4893f0c7e24c25d4c6290c4e24aa5d3c3c1077e10b2374c0070dd12e96387865f050226025d1c3dd07c213ea5d0c3f1091e13d21e3c427078e10a224ec65b0e6212725cfca7504392e361b28361085111f620b847d084d1bb626580cc8497052412546a7882a106437680cc829f1a9c0a7467d86ca2602125c03304960fe433e43298bd6133c19443278bd60c9c2c2860a8123024441f8b8d10792e6641883ba971b209c4198b8d104a17ec31e863b0c4a18e44148837108220ec172882305ce17744108b9d012a2e625ceca070ea52e663ec8b5f172a20d405e8b99173714f44164b9993da))) (q (q (ReplayFast.packedGroup 6 0x10ba01fc3511aa6002401f80bb022a05a404480829aa714c429e88e69aa30eec079817f05c1353e17c88769a9b145429889369a9711b422c83829a7b047c06c4c2f898e1dca14dc96b05270a6c2e3829295e71bec6204a3b8a82221a51ac0a7092217cc3c287810d9e1c7c54d41978ba621ca029c05303c62bcc0cb8a3b1a79065e57981e300a628d45088b1b032d0e6e22d839a8ca319443374a3f814e1fda51dca1117c528d60f180531a79065e41f8a3f032d1dd628a87750681065e004819704be28d23baca3b0eea2e5a51dc0530012065c12f8227185e28ea6a4c83b031e21e26a3c93b0ac225026a2c2fd1185350e17e88789a8321e412488228eeb078c16d82e1025a014c0048af304aa1dd269fc837049224aa69ec179041d34ee43c886b0a86208a69cc5e10cb134de41f82fd105134d617e88c09a6709d454a4a1b94361f72698c2490e09014e5798052985f04b40384a118aee30ba029c05314211dd610685750ee934be0cd897a9a5b21e41908876972f2e5c29a8d2b8a7e24ca5cbcb97107523e629f88f89a530bf43ee4d2786e212e42174d2588be11c41c14d218c4a311662285f89a37217431788609a1b250c496863312751f1619287c49a0700243a04b43894e12dc5b14af381e628ea20bc0a71806105c1444a4d814e109a16cc0991685042619982de820704241ad810305b22934579884519e22264681888095e70b6444082f51a1a2262526c2d915e6218c52682d911022bcc431810319e20bc444c4af382121eac4458c8b02a229a4686889915e6211414681070ed2077c1044af385b23482519c5bf079e16e216cc7ab111604245198c8a82132bcc16c810912ed0b6668d8af304ca040c3d5888b13c2013c08882d901e615d42b68b629a3f013c68ec043011d346e440810315e633c468e4af3908a343457988989a2b03cc0884d09892210b2579c3071a3528ce51987688207225c08182bd10c5088e30682230c1107ae0a4803301b9055e1998156820707ac68481030212345468f835f1a4a2bcc3d5888b13c2013c08682d909060f5c5b14d1f84ca34920f5c103021207ac6844cff88a6177a0f5c7ab11160bc41838881108a09944bb856d03ce33fc4f0415783d60b6a081c1030213191c44b41039a121eac4458c8b0206056c0848af313c207ac16f41099a121eac4458c8b02a229a40af889102ae1f7c08181370912347c44680a702121564290873909fa0fb42df8233045a0b7c579452192c21df429041098f56222c645815114d2040c08485b9046608b410682df1499349618388449a47258454d4d159a2a345e0bf87689a2b345442281051a1a226417a8d169a430bd44404d09913219046844d1f897212a45b14d1785c2220268acd151102347c68b4d039a060bc44314d1f8ae6347644c82f11a37218c68cc2bd112d345e132810b041a08440bb87689a2b09940858d171a2a083268bc3d70ada2d8c3bf8d1583c61da2689c0f305b934462a982da9a1f12ac2fd4d0d8c82342e2fd8d098bf2323c255856b16c5341e05a8d05851a340e0cd87688d231a0c34880cc9a0332e42ef4cff809e083267ec499028a132c63a4cfb8a5e14544f28a670361334e5208a7498cf0374368829a8107020c0e54bfb8baa2fea5f1c5750ada2eea353c3dd18cd0f1e5c683c684e70d94353427184e2019c139442b88562f8a1e3c3e1078d33162e98cc4977317145dc4a3787c228da62bc5d319a5301e1f18c0696670f745994965803a2592623c365188d2d462ed8c5693bb0f845a8439f93ba0e7a353c01b0d4d2f2647f8bc8979f20345e74cf9836a02423dfc79d0f7d33de3168c76995719042fd4c0b8c6a32aa514ca29181530361758c0c94c32ed45304ca59966329267ac0b50ecd33ce057876c976b15bc5da4cf18c8227ba677c851077533b648283ba98c7009c6314387804e0e1a1c2c02707091eee13a80a70f760a62675ca9519d31b642e74ce78c72275a672c56f0bf1308e0638c2292cf259c06c4ce3921a0eea614c415018e30a2670c6f506ad337e2658bdc99bb2e0449a4cdb86d610a266cc2db03c6274a66bc023004e112220bc187082d0e0e01383828d1712f42fe41d383a61a2a66ac373086d0fde1fb814d09f9334e26586590b9210ea207c5b90b7e0f3c045840e9947170465185be99a30d0c30e4ccf8882186a4d7c61b026a139221ac9af0869333617b880699970fb4014839c8b17174418e858b0c1533262ac85ac88270f3c2094b17828a124c58b4cc788361272662c5eb16d609ec5c94cc38f021d263a48522998324bc31c892a997f24f4312893e997b18e44ea4cbb87a60dd265cc9190c72245265bc85f0c4a218265accb50c8e18f449e4cb5918a18e44644ca7994e232c31688c49967191432488c49963270432389d4995f2c8c4974cad8aa607ba655c33b12a932a62ea8bb30cfe133c3064b17962e13da653c6310c8e24fa652c8c10c8e24aa651c54f0b3d10ae1b28361085532860a58a7e825704ac0684c9f89362b7264ec541106d2fd61848bf49937008c536480f901e0eea64cc64104d5325e22784ad17e129964828a64992b0e042974bb98b922ee42434c9380161d6439780230899324639a800a98ff31fc14c4521954217ca20bc5210ab6105c214448d891a132427b4a678b32299a134c38104d1) (ReplayFast.packedGroup 6 0x174c5668601056220a4172882717360e0428989ed08860a8414f84e70a5e0b8c2cec22d0b3903ae2ea85d101d6224c69bc5150ed103ae04b80eb19330ad441d8b1317c70ac469b40eb8baa025c64c8be3104a0b1c44180eb095e353617d880281d72f8c2ea8097104a0b1c44185df1932168420d86010c9a17bc17d80ea99370bec3fe4be38ba2025c2ea85d3159a14f45f14c998ba217542e98097159a03542178c99193620942ef82c71106353431d8d5185fa22626a6c5d5012e209416383890b421804326837319770f4c2ff4c9b99360ac404b8cb98bbe0ad431d8d36993717442ea85d3012e2b3421780d519320e242d0837307a618042ef82b10bfe193264ccbe31126221c641c381019d2f8e5f18c51856a20e25f1c2b5114620b2566c835056a223a51dc987115d025e3ad8a3b012e14fc5f185d50ba62b3422982b1112a308632385de97c7174c2e888c3117e228c5c244b9895212e45efc51316f52d1617888ae91f712b447d842e95930bbc4574a3b8a7e2b2404b85d30ba228ec46188bf117a2d145e7c45b170b150445b4b45918a2c4c46480a7036a03542e285c7031e150414488b70d9a24044b88aa3118128ee2ea85d3159228ec1588ac89307260c1444a3b911e2254323870314752b6e2a088e6959b0ac44474ac9812e17142e388c7122e029c5098941159221740c482890d9a25c452684890a7e32ac49d4ac9850a28bc04b88c7122e284c4a080a70b8a171c14486cd12e229342448cf1169529c642e85fb0962128c6728cec94270bc41848307140322bc4fcc81b13e721744c3c06d0eea274a04bc2fd012d241664d8b1092030e045ef474d8a2a275204bc0970ba61d344a0892f0d762ff458d474d8eb6025c2e9874d1202174c04b874d184a2412486c0831021241604b85d312091d3648684590e99243648e846d12131504471490593e62472480c53f168923ee4fc8c968ebb14543b8475b8ba233723a7c2fb10351d3622d854111c91cc617d88128d772504497845912491ad62898cec874b0bec40b41bd85f62052051c14b0b8a2934391871f0df61cec0514097831e174c2e88097012a029c04f82fd05f214fc398866711f60ee40de83a50976204c40c849f88a62c4a1d2ccb910a62ed42fc41bd8a2624da0bac639103103ae44c888d0976200a051c4f70c0a0d5a04bc14b0146025c2e382890d9a1b2434c873f0dea2eb46508b4f17460d5c18e831f0c0a19ac1e084fb0e2a14fc1fd40a38b8e00c405180df130e0a2204bc247049208ec11f814b01d60bf417d82e506a606f4267817507860efc1d280a7012e148c3a7874d0e7e127a333c917103612ec4a043a58b8e0a240eec6670d9505d60a5823f0476092412380eb05fa0b941a981bd099e171c0ba83a50ba6175404a80a7012e1cc424484fd0e8619b45d6865d00c219fc34786bb019a07740dd80dc837b0ea42e885c707821cdc3a187870d9e19b43078289175a163404b875b0d6a06f40ee447f926e2c4447643c189ee0f0427d40eb848e092411d823f0296171c17e82fb05ca0d4c075817585121b3434c81c301bd047622d844a81d7174c2e885c7012a029c04b8731091223ec2a28901023a13dc39b87430f0e19b43078bad01d616340dd875d0eb6195c35a8174823b132426789dd179e1f4425d87bc81d717442e285c3175a03744ee84f70e6e1ce43c3860f17a6163423f875b023a1a74075490191b2234440488cf1426236a47dc8fd11ee23ec48b48fd9232207425c84a9177523ee47b8cb910a6275c48a48f78976129c25b880e8e6322ec39885fb197218e464189209177250442e8b8512751cc64928c831231127e5d1866d175a174c2ea865d0d0619ac030867f0d1e1cc438a86bb019a037401b81bb03ba0fec27e84fb0992127a0eec5c7074e0ea432a817583ba05d2451c51508a22b244f6488b85fa0bec4a089a5103521be1b5870c90a3132c62848318b5613ea1d7c01112fd01b60368531075d1fae1b3839c8d57003c4bf4195800e1aac0ca43eb831e28d21f4c41509962c5a0bcc179033d0f9e62086f112d61c945a843e5940217ca037c17b036101b6482806d0fd60b2c15b806f106101b648283e707d223f42ee88f700da24041f283eb120a23f42dd82350c5a243431c89090bc2191447d88a3117629c443782ab11160c6c4288c4094e3228c45d8905120223f431c82fd121123f6036890107ca0fac2db48a3920a01b448083e507d6191c2db485198421bc23e2c19d04151bbe100810c876f06a414943b584f61f120f8c17d036501be037853511f901be0378adb0a2a06c2036c06d0a6a0eba036c901076a20c40368bb517c624140f882c110dd07c64828261159a191c0f843af91fa145437741f185fa22ea036c83110a201b41db83af0af901b648081f100da228c53882e7117529c645182ed057221ba036ca7110de0ae4538886f05c20b6c03681990ddd29c61f283eb19320be445d406d80de01b41468a71054e17ec313834e83e301bc1db81f102fe07ba0f8c1f103c61bba47bc44311ed07c603783b702fe07c201fc515007e0b1c29888c2807f353428a803e882712ac4c9408799760e641e58087082500fe01f853111f9020e31d8a2c807f00fc28b8d50807f0b0462284bd0c7617fc1ed83d3079e05f40bc817f05b60b84078803f0bba)) (q (ReplayFast.packedGroup 6 0x35cc31b829f1282165c4918a430672150444b88eb0bb2115c13489348b2f18dc14f85d70bb624d444b833913ca2c242cb8ced096217ea2e3c2ef1039040e0818894810f0a7c4968a59014e021c14f894311160a142e285c7145e0a243668971154629344a0848916a5296614f888b122e360c043829f128618ac4d28a591b02206c2b7830510b933ee2c88cfa9b07284c4a049f393e622ba6c0c5fb188a129c6764d7f8b2216da445c88b1ae60a7c14285c50b8e20f44638917014e0bf44a08a2f05121b344b88a4d091217ec3138b4a9afb335c0054d7b89ae0bf41728a1518a222c2445c88b053e35e650688c69aef0a7c41e4bb7918a15ac5db4d758a8223aa445c29f107a35cc14f88c7053e14fc49d8627111535ce043829f128535c63818d6e838f071c1d04d6f969a20fa6b6c911096a20426b5c5fb0ade12ac4794d6991da275c4264d67895615bc5cc4d658a7e20a26b1c5c3115d2a2e6b18a8b1289358e312862f125d358625583ba9abf24dc2ec88989aab12dc5bd4d539aa635526aec8c1056222426adcd5b105a14cc41c4d5b8a8214d44734d59894e025a6abc4ad012d354e2ec8d529aab224c2ed891e853b27c42c8829d0a5d354e2eb888e9aa306440c788209a8b0e045814d03915e322e3ba876898271dd43a9489f8976227a4a7c7750ea901b6036894e84af01b412b4a1180da2842029c06d00a51dd6036877494c701b45314bdf80da322a12cc06d04b1094e0368252877701b41dd408980da02221a4c06d069129260368a48944f01b4513434b80da0d2a12ac06d04a929a60368a68867f01b419f49e180da2782038c06d00e10576036815c94cf01b43ba800a853f0a7c15a82c714ce304c5fa86251a4217ec60b88831092176418288c3100e12ac5ef4c178c4a17ec69082f905f621143ff85d9095621642898cee9827299c14f82c7056a0a146098c17179b22bc1728bcd119132e60368775138132666a28936982f01b4533829f058e0ad460984d70eea305c628c06d0eea1dba60bc2fd13812fde5fb82fd165d304e03686251a4217ec2fc85730ade305c6098b309857220c2ec88c2982718943818c1305f604644624c1390322d8629e880a9663304c17d8b2f9106176c45f4ab3895615bc6714a67853e0ad40438b608b3314543aa429f810e0354142829f15660b345338ae50c622cbc1788307115e211419b85d90c3a21642cb85990a2a07bc57b4b2f810e2b943188899107e217c5fb85d905da24dc4578703066e23b430e859116612b9643083071289299e559829f15ca22bc17882ef103a01b444c85d9126e035414282cd010e25143e98c2b06b2289c3188a67050a14540278b2f03420822615c08718562512572c0d5050a2acc166808715ca0cdc5b0c7d511361764536893895cb03541428ab3059a0a7c1a08b6118560c243ab80d5050a0b34318861d06822b9401187ab0ea617642ed8ad90eb2164458889d50a86340a572c63115c930ae03686310c3e226441f87d317ee176452184e3126e24bc1298a670e060d7c4768c8b103a027c6158a809827200c2ed881297ef22642ed892495cb187c1a0806d0ed217642ed8ad90eb2299c2718c8b04a62b925b0c341010e1d52559c29f05622d845598bf5942a2324183884896c322bc5148b60956701b414f82b109ae021c17183430eea1e8e57e800a89af2fd440e82fd100d0b8e5598944853f035414282e3059a18f42fd848909ae1e8c45782ed05de20843ff89a510a6063c14f47a389ae035414282e3059a18f42fc8c450bf61e8c19b806d15f22c041dd47a3810e17ec244884110c20624182881f134a0a7c48d44d780da035414282e3059a18f42fc8c450bf615cc2b784d70f4622bc1dd82ef0946129c25587fd1022200c40a8be398621504409870310151e8e19b8b010682324226bc0871082226c49f85db124e1c0c3d142e3810e0ac417184d6959b17ec62285f90106128c407856f0ffd135e4658b411a4217ec2fc8acd16f615bc2a9884909ae0bb44574acd960212ac1a18ac9100d0b8e2f7808705f20b9445782e3196e21842fd8c450bf20d0c26b8b010aa633ba171c08705ca22bc17d82e30686170e036881f0eea1d52171c2e5115e2bf44bc40eb814e2a1a043c0870eb5028e25384b719d9025e609842e810f17540758087012e2262043c5d501d6021c2e9888f08a622340538459112217142e182e2812f17540758087012e209416385dd1106028c44a82f90bf215cc42240a38baa03ac04385d3111e114c4468097104a0b1c4418459112217744448c3b014503ae15a80eb012e2f8a075c2b501d526ae17288ae823314f445b40eb812e03ac41d8639056220a417c85f90ae62082075c097010e174c41a845b012e2e6a043c0970ba6175408c888f104a021c1638883184a3542043c5d501d6046444680a70b8a170c448808711320b8e2488aa30e3e0bf418487811106200c2f981030ac22252043c5d501d6046444688910ba2224c04b88250ba6223c4448b13058e225444180a3091217fc043853d110d021e1c080868233174408c809718a1046608c809719310a7e2e380a7130617145264119812e0a7c1588cb881471714526871f0e761c8c33686fb014e025c2e3814b18ba2a1c0518bf701be13f408c824d13550a861728826853f025c15a85a10baa) (ReplayFast.packedGroup 6 0xd5c05482471c99117622e8d7499ab006c00e829281cb389444b40e381c611ac46380e301ca11ac4a0830110ba0bac457846b130d039607184bb016211a407285ff022a0f6c66a4e45982620826f8ccb917e916662cc8dda9ad7049c1a740e381c635ac2388c9d993a23926b5c0e312591ad60798df081c7038c23882c30bba1ad445b8cc58a8220a235ac6b510460bf441f882d17b214f441d4bd98bf631142fc84ab0ad62e624e3c5f90aee35aa35ac54110d60b9409982f91c9221321c5c4cb09220e2c69c44738ade2112071c0e3118d0b3e5ec828c81c720f435a843908e6391471282cf01c6271c7128897033e261c45784151989067e0cf828c9c9f04542ff83db00ad393614a8297019225924dbcc8b10891ad67228e25059e039407189b711d61ad45a3885c9c97066c4e946b58602150c1738941127622bc2cc810f191e03cc35a4e498eea1d020cfc515033d391e1b5884c9c8b24d4721c5351079334e4b5878719a5220618d83151101390617c82fb155b2ab440f4d359a6a24ba71fc5f90aee15bc2fd84a7077538f62fd85f91a22360a71dc2fb103138e617c8dc89c4b0adc7124e3794ce20026aac4a71aa938d64328b6b10e538ce17c8e3190b238be3ba8ad89bdb37b443b4e2d89ce111a715c8011c531dd44e74e2791ee20426fdcddf1bf5389646382a910f626ac1548e2390f61d3c710c9d30eea282270fc82305f61ff46e6c7530eea37325d7c4c9175d38762b982109c370ba417288009c330ba44094e1786062492294c2150a51385617d830310f9384e0f489d29533172454c458b8c16162c2c389dc9c230bfc42b4e0f85fe214a706c56b1ac1382e299886a9b5315ac6d44e098a6620b2703c81b08d62042702cce710312a6654c860c9c0724d429d88ea9c030d5427b4dff98a2375a556c861129e2ab26fec4bd19c537be0bd8dee9937326c41147318e6221ca6fdcdf710e100ee010803a9bf315c45b44df785f2214a0bdc2a302f60b6a6facdcf1be7210c17f88009be312ac0874def85460b6c11481b28edf1d5c181876e8157124c0558adc9bdb14544e74deb9bce22a26f4c8571bcf1dd43b84de589ee0f0424586fc98bf132c62f4b5987be2d623e0c01b003e2b2c3e04a0d894e28326f1c2fb0ffd37862448ddb9bb617ea6efc7750ecd377642a8b6b108d376e2ff85730c9d285650a887d0602210a4dfc9bf139d376609e84f69baf30445e6887c85430a844114dd5860624626e9c91919fb178467e4a918e3e2a426e8c2fb1021373e17d82f90ffd370e41a88330ffa132c6e1438b882a1e2c3c889610e260e2a6e6c2f91041372e17281329b93314442f4dc790aa37163ba87589b8710546dc4dc194ca17fa6dfc19913a516d62fd85b50bfd36f648d85d3121d36ee47785d311c52e0e5c18942832f021c0cb887e836306c430f4db981562c5a14fc29f0bfd36de0298770941b12dc309c51307750abe2048ae28363138c0384087810e184c3fb81b1141a24d42ec82af112d36d626f8622941b2e04309c1b1141a0b2404382c70fb2184c3818db38a821f9a309c0870562184a6d8c9450baa22626d6c93f0ba62482506c087036218c45064da79262174c48e4d5f928a174c4924a0d85920ac45064c1790ba15d42b68cec9663137c30d49c59b06206a343c0a30bfd06c60d888c705f60be4172881b10ba22bc0d889868b33144c6c141b18362021c2cc89c50fc5184e3ef85db0fdd16660d886870b32021c17e8b311abe184c0438625182e17e416585730fce359e29e87f49abf021c22d8a1d0c270b2c3fc41b18d0e184c6d381b10b321a1c6d68b3108be0bf46af8d67140624f26b3c2fd1b5a2cc46af8b19963220fa6afc45f1439354e3fe8d67104130ae6d5885683631a1c0d886138b322cc46d6845f18560bf450e8d5e836316643438dad16620e0467b8613036220a429f88c48c270e0422f852f17ee184c22141b18b321a1c5988dad08be28740d84bf788be177a070c0e1079506c626b8bf5179a0bf402981b1045208bc16d4b319aa6144c5fb8b310c4a34846d7cd610bf536b614282cc8b6f15043ec408d8b6e02342dc4dab8ade0eea01dc03b00e116663438599156f2adc2e885d51125367e46585d5110516666cf85989b5312ac6714d9f8baa34da55acab50baa174c4474a0d8ff617543ef4687810e1a1c15a82b30fed1a1e6cf88c7141a367c4638687169620f2343c5ef0f9e0a1417d82f905ca206c42e88af00a615cc19f826703421a1a6d3c5151381369617e8c50956717ec62285f9103e2acc4304da3906a368629f89209b3f021c15b87e31b3b0bec17e82f905ca1f5c3ed87e11b37014c3b64d998aee12f42ff4d978ade33b25e6c2851799363e5fa88c905ca363a6c4c8c705fa36244634d95924a0bc44534d9392320bc44524d918eba24a26c7cc011161363645e82fd123126fe17289be911722f417288a4853f12ac25e8b62810f021c14f888b126a176444b8d8d055a231a6c6c29f1b170bf46c4c2fb05f20b9440d885d1b0f22bc6c2c05313a5360e25584bd19d935de17888aa9ae7137c1dd4b438bf221142b78b429a4f0b5c0e6820896a7189c2fd4b09896e0eea52cc993176928be1a182a291170a7c5c045d788a2349a2cbc4a719c5021e6bb8087053e284a134c93b12ee2172043c0871116)))) (q (q (q (ReplayFast.packedGroup 6 0x4f40548a390586326a016cac3027a03840548e251b9e0b0c43988630f4a21a443684cb063628e472888010de21bdc37c814512d61e1c39f8a410cb2183c53a8295052e179c2f485850492069406480cb166613e424b8c070e16195c023802c9b9f04f407080a91472373c17d8e5281f30b6c07c82e099a70f4c2bd4ac3827a0b0c07080a9147204f47128e5d10c60c6c72886f11bda25ac6698ac3076d394640081451ca20d5a72ec0a901c204f451c8e5d05f628e453788169cbb14e46fa8ce71c753966599858d075a1d8c1f98660827b04f472bc94114770c0c51d881a94a30c04528484790be0bac4234dff84fe25926f8ca151acb38a4608413d907a0384054813d10f602cc21980a30a6a2bb6289893488bb019c1a7413d827a35ea1c5c2f9050a37fc42f413d85f603840548a391035038609e80e108ba04f4712888307162324184880715da0c946f8889c97a7231465a8bb799ce17ec2fc8849176e12ac1828806871704f407080a917a617bc1c54bd3827a3592576c13d15da038422e8b0391920c24127c24f100d2bb6070813d08ba02a4070813d0bde0e2c09e8e25015203845768829098e132c45f8e570a722f4c58188c29caf2c4c4624dfb8a6a230a5e9c54310511de6428877895db220c41487b115da29b4461438b996a177a09ec0e1027a2f4c17d838a9a83301c62d860a97a7038409e838b027a2f4c3fe4bfb8c1e18342f48c0694ab29545fd4c6197120d5a5e9c13d17a5268663a84f70b92318209ec0e1015204f472b89a105f60c0c71949a19bf6268426584c7028a124c17d8b131cb20b0c18d887710e629d46a083570de21be4225873f13a221aa72cc5391cb126864d08dfb85f637ea4d0c2fb1626268472cc2c310f12686249831b028a09244d083569caf04f472b80e081f304b407c4e579c4a0bec72b4b738492160c5b98356827b04f40708e591cb70b0c4004e5985fa0be440e87ff1ca7339c6b4c53f103104f609e8d6901c2385e719830105d6385a719c2c310f9385e09982c31c2d35a617e82f910be03841728c51026504f6070813d1ad204cc1728dfb858621c26b4c13d1ad203826e9c5fb188a17e42558dcb8ad623ca6b4c2c31bf52cee4218ce710f104f609e8e5301c104f609e80e11b960be426580e101522cec6b4892119ce21526b4c2f9098e35a429a87071b8f216467389329ad30be42f7854111d218e46b44db990b633563ba89d496770be42658dc7098e02a459d87070b4223e259dc5391c6504f60708db90152374c099813d05ca0b0c53acb1310f104f618d85eb0c1a1e4c36c86c7017a09ec53a8a7919aa1e4438986fb04920b941ab813d029a0b0c59d887318be150c5ac4b3b90ee150c59d4dd381c2374c729c2c31c9b381c701ce0310f1385e71488429c0f18e464785fb0bf212ac2b58b689c0714e46f64dd381c2374c3ba8ce70a7e27526e9c2f90a7e373642d86390bf617e4255856b14c12bb657685830daa1e343074db981c238946dc88029b87339c44a4db99c4a36e214fc1e704060a7a685c6391a1536e672b82f905ca2114645813296071c1c45b46c389fa01d407e40e181c2231a353c7071185093e6f88bcc81c3038441e40e580fa018435386c3049d0386070814501ca0c6c46c89171b72267e265807f1606267a6dcc0e1015236e40724a178336285a6dcc923122e0c6c6dc86f10df21cfc4cd84c70a6a24d42258d749b73248c48b831b028a23641ab8db91607092411d8493063605144cd8c750e6e1ce42e485e70bd21e1c66989610c1e10941b683ac80ff132c4cd402d805a01fa2ccc2fb10f5067e17d887081c3206c41e80e101ca067c48b831b1246250420a85e1092234e43c589610efa109428d85f2833f2c0c0578535126a16640cf40e181c220f2120c14d04820d5a51dc30110ba0bac51d40e1815203826dcc4c71b72150438388ea9b7314d449a40e18a6a24d42a088eb070203844f64cfd9bb62172506c2eb1bbe2292225c78712d60e0422580bd14192b6642c8a0715b12c0e5078b0310462f4e1728dcd104d2c26504887a960721ec17c885d0a6a166449a4a7b870229ec506c2971606290245dc07b09f9038e42283410ed102a6054846b01c624b2234c4a71611038e054846b118e02a4235883d1c4a038c054841b08aa11ac7038897063611a470b8cfd128111a671280a908d6115423480e30836381c44b88eb1246380c0a2831b09960e342f782ff141a22ea1c6c249133e25b2054c0e30152230440a838d05f613d61618874871b24b4054c0e3015222f440388c708be11c445f88b70996124c5e9871b0e3e1c9439d8c5f071a13d25e9c0ab08bb0b0c43340a981c602a441e845f1b860e2e16188228153038c71280a908be11c46dc838b08ba0c6c5e98dd3121d2f4e0a284930606236c49288ed099610544cd853b18ea1cdc3a187390bce17a43c386fb12c2183c1ab8bd308490e2e4018e07103a204c405831b071536e6238845f1c9a394c18d888d111e132c20a8db91caf0b0c4314e539ca639562a088e09ca7394c37c873f1336132c16187309ca705141ab82fb058639466fa8ce71a812f4e124836917a539362388e498a82202a22ec303113102a607180e50636240c46c89171036124c0a2845d1246132c20a899b18ea1cdc3a185cb12d61c9437d8b17129a) (ReplayFast.packedGroup 6 0x362c346814b05ca04cc2e68d99014e0484348827300021e4c3c587910f1e1bec367866d0db2258439f8c5d06ae2a1c06f83651746092403c809b050e003c05f818384f20a5205fc14b014e037c5d18b87150e09cc0c18489091e17fc2b78b8916c5026e05389e71cb5000634680a702961a441398d8b05ca04cc2e68d9902420e2c000824d07f20d5c37986f50df2255c4b0869b0e7e0d945c380df09fa0034244848f0bfe156438285810e161e6c14481870a3e026c32b4001814e052c1398001017d09ce00d88a10f5100060a580a70002000c0028885171a09d445080c30e361c8c4b586fb0d9e19b414a8c5d06ae279c06f81a3036e1efc11a81810052072a05fc38b029637341c582f90296029c4ab896115360a1c0e080bf1142030406182250de21bd437c896b0d361cfc14a80df02de003c32a865f153e19c43288039161a2742112c0a7170e0e2c0a58c5d1b361ac205fc1c1014e2e1c1c5814b04ee1bd437b86f90d361cfc54380df0306122424785ff0ab215bc2778b63099e02fa0c1c00f014e09cc0c1817102de08f42c2822484ef07040538b870716052c62e86b10912123c2ff8d410ade133c13b8b62817f03cc05f46b1829631741c580a7178a109c21687430b92004c336860b0c1a037c2c084cf085625fa348cd8b0d1a052c17281330b9a36640538121051e2a6435886910f261e2c3c886fb0cda258439f8c5d06ae2a1c06f83651746092472d82870306122424785ff0ade0ad40538b8717322e2607980bf098e264a0c1c14b17462b0c0c146b18eea052c12683570dea0ad434d8b4f0ea51a461c5828f0296029c358836300062e3438d87230e3e1c9437d866d0e76317c62e8357150e2e2426786908d630e2c0a586b11b9b1bcc39c8baf17f7397c1f8c48f07e213f2358c95712c21ac254cc0eb0d361bd41ab8249056a1e72358c0a705ca04cc2e68a9b050e070415a80a7170e0e2c6cc814b0d62122424785ff0ab215bc2778b99099e09de0798277017d1ac6213842d0b92182c30685850b020db44ee41c1814e052c1248c410dea1a6c0e080de8b9b0be46e682f9109e212c0a580a71ca63984422827511422a644ab86b105121e4c37d866d0db231741ab80df052a01e42e64a9982961bcc34a89811cb91ac6053814b114202f413a8cdf10aa030c42787a11096255c4b08289170e2a64244848f0bfe1564277805d049a0fe41ab87050de2160c2c0896b161a0a543588c0289df301c6a084ef17f52a6642787a1084e172454c83210c160ddc42c85850b020e0442683910855398615a882089df08f427787049cbf31741ab8d41099e2e2272ec84f0f42212c37987390f1631741ab8baf1712133c6a080e51679396e0a580a712ae25841448a9b0f261e44336873f150e016c06f4e5385f21e8442580a70492310437886f30dea1e1c4ab89610d362d3c0c78a9a84e72b0c139842695372e1c1448a9b0b962904247860b1c67133c6034e178c72383664785fb1c0338342fc468d8d1a362a6cdc48f1a81049e07986b50226013c1028169024e0b7a691c74309f91a3609082e50d1a04ca630c9571a451a3617d87d705f21a320c1c00f014e293421684fd04e60e3c03d818312fd2f160538b870296293456185c90e19260630880de8e53179c4b58787052a182c2c381ac8ca3179c18d85890c161e4c37d86d90e520d5a13bc6930d361e1c37a873b18c102fe0c980a70296037c05f86f10f0e2ee413b40bf8296029c06f8a870326061c1ab8c5d13021e4439f896d12fe00e405f86509303064c5dc8b8904ee1cda3cacd831bb51c3651c860a8ddb17242f383c68d1b1e543ed4497892e05bc10a8a9e8b9b003c13cc16f153d09de43780390ce226042f386fc80b7173413b827910de1c341b786550ce21a3401c805b0dda32124e5cac3178a272a3cac5ef1b350d961b28361119e1c343f240eb80361ef407587949be317a42648e010c19253e71288608b87253c43041218242232c6f8894505d622cc18088610606170a6f8c1211be221fc1618e169c4b0d043aa4e178242250a6f8c12111960bec40f85ef11960be417288611166014c3aa4ded8ae203826ecc03f0ee129de2fd8a77188a358253bc5ef12563304644425f8ade079c53b820b04be01526c3c87d1acb0c0c6f888008e97224c44a8537110d093e26b8bf514ce2f32090c121005a3594464874b049d35966ec8db71b0e0afc6b24d879b0e135a3a5c3090e95376617d8303057e21f2127c24f0e95373e4a0830110b9359643e8d65100136de15f8a149b0f36945e64121805a0b2c0904d358a7a21e264dca5b0a45300e0b781ac93970d5c4e584fc8e431e1c43487a50636172c520858b098e112c43b40ad815a0dbc39084969587133c6ec4a3986ae13f410c80e49397085407248a9829a0d5c03e84fc892f02b460141218242272c016413d85fe206a090c13d118d026e04d8120827b125c09e44f99b0a206a24bc5ef05f6206c1728d8687170f8c1f0860e827b217417c88c681c315ac1dd402d805a038409e8d3509e904f6070802d118213d42f782f910ae0b9417d88a91b6e2052070c02d1259032e6fd8828805b00b4064c829008f270428a8dfa805b00b409e8047019238cc1818e5a819304f401680471c2d02a61758132808f00b426b802d05fa0e2a016c02d01c2)) (q (ReplayFast.packedGroup 6 0x105c2e4836d0cae1adc38585810d0a086c0ec455b86561a9a278c5ef09e21d5c41444f18f6206245338848864315dc5bd41d5800207542f78bd3118d075600088bd11820c844638493100e001c29f81d510510c8600080070242230445e87e3118e029c63087390d2a14fc4148321100e050c06c84fd017a0fd445b82b50ce2291c4414321918e07560ea830d913a0c9435341d58642231a003c5ef0002001c5e98690838317bc5e9416f885a13f406f807b174e0e3c1fd80390cea1c62003c6910002230409081c1117a1f8c0b7818f10520c3444e85eb030e064c278878b12c220a42f58187032613c43c587930db21e3c24587af116a22e42ad82830cbe001c58686af0b021a240ea8531035a1ddc35344f1814e1ebc45a88b90c160ad43068581110613c458688a10182197a186c8c102de124c190880682df0a1c46081210fc61ebc45a88b9031e20a4186889d0bd60bb417786b10e361c7c4b586db0f0e1cec19483270c160ad430685811106132459986c7052a030427e816f0292076a358c0a715bd0c3609087e31182063c41480a70f5e22d445c830d0e361c8c38f87870cda1cec19088070286123406f84fd1296003c1fc83f50d1a00e42f386530cdd0c862f78756861b04843f188c1014e10b416c8add002622fc19087910e7e0c34403814309fa2c9c1fa8b3e861b0b542f787af116a03ec0c3819106190c86216832106d622da25ec4bd09562dea348c001118d10ae5db88c48383000409087e3118222f446385ef014e1a44414842b196a0ad4441827519be279c45f86cd0d961c0c4b88963038222da215c829118e1ac436286cd12d61e1c34c89710e7e0ad4441827502421f8c46080a7118e10ac2498807091e2e1c2f78cdf052a22fc0d186b50ecb22743abc03f13811ad63d788b50bd62c84306860b0d1a230c278857f192a037c01a88b688572e1c3d788b51172109c2e4860d0c16133c2c2858106422ccc45b84fd029210aa358c82902421f8c46380a713ce1a9e15a88828d23000409087e3118222f446385ef014e14fc65a8541116e1c0c45f84cb0d220a243668971187d1a46520878b18763182346c60b1c661832190c42715ba172445f860d0642116c26386a684e7123c13946718e7e25c456e84f7117e131c54b4651990a03722e6c303102900060008d7a892f162438543638062037a13cca91085900060008dd1000209e44454353818e1de2089c0f30d6a044c027816884f309e40008dde84f300046fb42778bf6073662281cc83830dac21689ff0a4505d62f78cc114ed03ae2b781e7041500066c5800105f2215c17d82e50266379c40a40bf89563452006c489092605d42fd400180020c446c582e502660bec17c800d013638143ff409b80b60b7442d80f30c72323c6448cee801b00041a982f905f60c7c18d8d8b0d1a052c1728133014e048400687270d2a1ce43b280eb150e037c5d180bd017e2dc434781c10136200c15a82258a7e1ff20e6caeb098107061b1800318be033204dc31102962ebc18e831f0636016c04d40bf87f2321405f84fc830714f429f897e8137211415182db056a2ffc410854500662efc5998b3c801b000417c82fb0622362c006809b0ffd02fe2448607199217fa04dc2e5026601761a08756801b00041888d8b05ca04cc006805b0f4100366c5868d05ca04cc0008311024225841b2831b001a01cc02d8845005e05a402e82b51aa1017616e80f3014e0a1463084890bfe344467783db16090036172813306220c7418f831b001a016e6cc877515c20b740798c90801b0b9409980a7109e211433082db039a00340c78e60801b25845c3895718c20a24244848f161a172c2ff8c070ab21a12000cd8b0d1a052c05382fb05f200043cc880d10121ffc6738819001a1e4c3c586fb0d9e19b436c8c5d06ae2a1c06f8249049a026c143800f00b6060c401405b86ae092402d400d82961ffc6738819101220343cc800d0de61ce41ab8baf049a2fea006c14b0ffe339c40c8809101a1e64053895712c22e1c05f880304ea228406089e70382017412683f906ae1bc437a86f912d61a6c39f829501be2d3c27e816f001a123c32b86550e161ab439441c1814e052c45080c3018209d45c381c1044a1bc437a896b0d360a5406f816f001e09e205fc8190296029c05f824d06ae1bd434d8b4f00b502fe053896112ae206440487991536070402dc2b50ff900066c5868d0296029c2e68ce70002235c47f80bf0f261e2c3c886fb0d9e19b436c873f06ae2a1c06f861100b6225413a8295092e279a02dcce711ae1f24142828f0d22258405382890386016a05fc14b014e194405f86f30d2a260205fc65100ba052c17281330b9a339c47f88d70f92029c1428961017e2e1c1438d49031e061c0c982b5112a228406086570cbe195435686710de21ca413b467180ba052c30880df0d261a6c394873b161a22a2328c14b0b9a339c47f87c905f2029c32886f30da61a541ab8a8701be19c444a827501860a5410a81bb0d811a4615a8d488ce3052c053869501be1bcc3388ce7056a20ea338c14b03860d5a328c14b05ca04cc2e68ce711fe235c3e480a7050a258405f8b87050e35240c38193056a225445080c104f32a7c32b865f0ca209de3858b0d04e70db421640bf92ae31841448489148217fc2638a588003) (ReplayFast.packedGroup 6 0xe3c35a4049830e02fc327890311b21f3449d810510ba090c07d814b06ae30ec0a586f90e7e0fc45d786f312c21af4378878704862b0c27e83f91a821a342e485e705b217e4213870f0ab2029433d865f0092073c0fd41058bf633946c140bf83aa061c0a58007020a12246ed885d017e1e4c37d866d06ae0b9c11a88af0bfe15ac53280f31b7e0b841468bff012a2dfc0e540bf800e075408284891bb602fc11b885c817f17ac64785ff115e299407982dd05c20a9c115834f1ad6019402b80be846f183426382e7115e07e62098dc083ef0d842914105830e052c3e681d50b42001c08287930f161e4437d89610e7e0d5c4548ba3158613dc27e823503ee156c42e82370cd61c5439e83fa83ef2364263878f0dd62172082c1870296075400383c9020a1d0c39c86fb0cda25841ab82350ab6217412082e703ee07e411b88af191e151439084c7082629942da860b0afe16ec1f6836d0d0116d62e4836d0849151646c838b02961f342da8c75098e27742a2841319d916d646c81b50b92179c2f48c5b084e1c2c052867300720a9c5e388968ab706742b9855b04220a3408585b4820b052c2d08baf158613f408286f30dea258434d87610e7b1cf45d3476191b20e2c0a587cd0d6a01ec06f873d812a1d822adc19d04c215cc105855b1b0617fa082c14b09fa0fb427b84c715862ebc1c587cd0b420d5c454823511b21ad41de873d05ce22bc2098a6519da17fc2ad82e1020a1d866df828c8e7b0d5c11a84fd07da21740ce85730416156c3ca43c9830e052c3e681d5000e1d843a187390e7a1bec4b083570f1e21740fb81f904820b9c457895318ea1e641f7836907911d860c3814b0f9a07540da800700022ebc27b84fd07ee0fbc3b086f312c21e3c42e87490f3323642638413191e33b44a9858b15d91e3e0ce895f15051d860a584f711b213f41f784c7071603ec2f7835707521bae1738237115e28dc2098545191e33b20eac1d510790f0e1df83c30a450ea65618a390846182a0eac1870296075439b87430f0e1bec1ab823f0476091c42e8de10716061c0a587cd0b4203ec2f780010dd60ea439084cf0d0601843738761061e17ac30585350b191c861b689a08dd721742b988d9071603ec2f7842318ea27742ff85451b05108e2f585e70bd20c3c375870e83ab061c0a581d50de21bcc37a87870e8e1a6c2a087210912123c3bc8b4f0846326a3bcc8d90b421c5c26385ff1bb6299442e84130e930b9c4574717974613ec30683fb0bce379438b4721830e075437a814b09ee132c49184c709fa2b0c37887870d36150447588d9175e2e8c3e685a10d6e1ad40f580bd0a6a19a449a46b7877e0f0c3a446b587f61c5c38a86fd0cd6179c5e541d5830e052c0008357047e075410dc48919f907560a58357048e08ec11f8baf17461f342d080fb0bde2b0c27b84fd0d0619ac3738715061e17ac0ea83fb074e0ea41df83c30a6a396430587490f1907560a587cd06ae091c11d865d0d1e132c01b81d50f2619b436c80df01ba029404c80cd11b22c920eac5eb0c1615fc1f6823f046a21742b985ba800f0754000821b1046001c18d843d856a218a003c00110ea061c10d882303aa19d443c814b10d21e9421e88010142124c35387370e861ce43c386fb12c20d5c216824d16ae2e1c00346a7892602840a58baf133601fc56184fd07e22744263887307f221ac22d82b510c61a443498b7f163d10f60008875030e086c41181d50cea21e40a5886d10d21e94353848f091610f439b87430f0e1bec1ab8c5d049a1ad46a0443d800221d40c3821b1046075433a86a7091603ec43c814b0d6e21ac21e8133061a1e4c37d86d906ae1c8443984cb10611c8615a88630d8e02f42988b1110ed10f643a8879029621b443487a50bde0b5439086f10e4a1e1c29888770eae21cc2658415087a196427d860f018a179c2c28e588eaf1e1c4b5845b056a29ec431472182960d5c1268689099e20c235bc00110ea061c10d882303aa19d469a46a781f621e40a5886d0f4a17bc35387370e861e1c37d8357049a1ac41c4830d05aa1a2435ac4cf181d1ac629e886a8d4f052c43688690f4a17bc5d78ac309ee13f41f889d1098e132c1fc886b10e6116c15a88630d221bc433886890f2609ec36c8ac68d2321b443487a512d61e1c390844b1a820a540d588768d13052c1ab8c5d04861b9233ac6391c0e200405083e910e61c0c435898507da27ec6f9467186ae093472f455b8ad62aa2186c86b026638d42f5831508b634b46a2860c843707540c3800110ea086c4008e03014218e41f48a8f10e61c0c435421b800239340eac00110f5061e09080010fba086c3fa8187061a0752278c7030fcd0c3631c830d0fe21f9415587df1c2e1f5c0a28db30e06267c3f7441799e60cbe29c85150fe50c3618d8a1e850f1f6429c8c830fe5086e000818702421f7429f81d4831b06343ed41d585821f620c9c3cb06ea2e420c3c1210fed001e2e4836d0d19000600080071605047e4d4832f14962e1a00ac0310029001e000800703821a42003c1d5000e04840008691023e063c1868828823f23043f188bd014e1ebc45a88b905aa13c440381430926063c0c381930322047c4ab82870435047e41488b90d2a1ce406c80df09fa047c1fc83f50ab625fa10dc0a712c22e1c213842d05b2))) (q (q (ReplayFast.packedGroup 6 0xe2c155848b091e12240a581330bf618e42ff828d0ab201e40eb8215052e030c0fb84ee842b172c0fb868c83db2a5414b8563017a234446689ed11a9075e682884482df025416082ab083e0294245848f091205bc0eb80ef026217ec0f6863911fd07b613d85eb043a33a459241d78bd609243ce8825105609ec5c9868c82df0b042498489026617ec31c85ff051a01e412480cd9c8a1ff203cc00d10b6080c4ad8bb48023052c03c81330bd631d42648011019a039430882411151039637a86f90d361cfc45d80de819b052c04e805905560b040988033048e0d5c37886f30dea1be437d87870e8e1a6c359873f01ba13f41f980ef043a035a04ec24d07f22a341ab40118296004400c82ab0f51004603c8133029607b41ab85eb18ea132c26784c907c203940b787370e861ce44b587870cda258430580df01b210b410c801106c21974339868f019a05cc3608b25013905ce1b080110492301c1b48038819b0a3c16c80cc82df0b040a5807901ca04cc0f683570bd631d426783e10bde0aac0b9816f104a1b0410c82150c1626341da416f829607b42f58c75099e0f840a5835704761a0c35082e90992073c13d8b95018203b40b7803101be1a4c4b586db0f0e2e7a0b9c2e902960d5c2f58c7509920f8412483f1104a20ac1d48b950f261e2c060866d12c2075c06f801108590396099814b03da0ba41ab85eb18ea133c26483e1014a026415582c104421cdc4b586db0f0e182c10c80e50d06092435088250f7e03b413d83b502e60b5a110c14b05560264052813303da0ba42f58c750bde075c0b7c131043a052c1ab81cf05d2133c26483e104761a0c33f86a101da05ba10ec84b19ce235a0b7c27b099e0f840b786d30daa1b743c685350439075e27e83570bd631d426784c907c208f412483f10b4e16a433087bf10560ea4387878b03ae1a120f6c5eb18ea133c26483e10de21bcc37a86f912d61b6c3c389610d361cfc3058bad04360284052809900f60b04072c2ab00fb17ac077827b076a088433f816f000a0eac0ed407b8bd631d426483f117861a3203cc14b00f607b4115823701ca01f403c8aa484832fa406f42378f420b04673879d04921f22115c4cf158631d439c81c392c22a82072c07b03da0b5415582c10296073c07287370e861ce44b587870cda25841c580df085a2a841b081c281cb052c5d18baf09fa08ac410882b19ce20ec11e89d101ca1e4c3c5866d12c2037c1d7842c8457073c2f7823b04921a0c33f86e7061e08ac1d38015974e0efc1e2871b0e4600544b5807e8457198438c8a8f07f5070e0088c750c16132410c81c30cba19fc1b4867300fe00e210dc4fd175e1bc437986f50f0e258434d809283db052c15582c1039e084c00c81ed048e093409840198036006400e8c668427052c2678ac3018631d439b85cb12b107b616080a105aa17bc10987370e861e1c37d838b0d1207b40984213812a0b0416a814b174607b40fdcb9d104107b605085ef03ab08ec37241cf904a027612480ee80f7052c1ab86f10de61bd437c86fb12d61e1c4b087470d361acc39f8bad175e2b0c27e809d07f20fcc03d80df01ba0aac5e180ef058204c406bc099014a0e2c0e281a50522195c38585e70c16173c2a384210a45027627e8baf175a0e2c04980950142029406b82ab051a2f0c16d82c102ee02743a9807f017e19fa0e1c38b0cfe35040b74093975a0e2c06f842d15422e9c1b0809281af2ebc1c5809501420294155828d05822f0c06b867f02de0fc46a0416f81de01fc098c82119ce20ea077cdc31089035e04a8213069e35ac09682e1013a02fc41086ef0ff902fe0d381c501ae0a4a04ec845053e200a03fcbed0ac5012e153883c8093012c0248315062222bc16d82dd05fe206c71e80f30c9e323c67681ed13a5012e10d818702961f34024831d063e0c5418d8311000e240c44b88af10ba2b8416e8ddb01d2120c6c184c110360ef462280a10c9e1684153883d151e012c09f86950d361a8c39d86c28097198433587190cee0fec691866d0d4a027402580fc8093012440d82ff00fd024e1c7868d0d6901fe024881b0926061c0508903029601fc49d80930f261e2c3c886fb0cda258439f835718ba037c2168ac31152274412483ae812701fc49d864f10ba012440d8493030e02843e688d90296001c09080930de61bd437c89610d361cfc55080df175e2b0c27e83f10c1601ec60340938bf6206c050814b06ae0ba412488af107a311415384c107d214c42408aeb0906248c49a82e103c20d3c098847c80ff012440d8493030e02843e689030296168403f87930f161e4437d866d12c21cfc1ab80df085a2b0c27e88a900222e9c1c783fb02de1c5411d866a80ff1684024881b0926061c05087cd11b2240c0a5807f0de61bd437c89610d361cfc21680df175e2b0c27e807b174e02fa03fc5a10092206c249818701421f34481814b000e0d5c03f87430e7219b44b080df0c222a8463a860b099e08640e186c080ff206c174814b06ae124c05087cd12062ebc4cd807f158613f445484c71246073c1f783c5174e23ac38d87230ea219b435280d901fa02f404980ef0cd21a7c35089350e021a0c1bd82190a51073e0a5849309fa22a45618baf0b421f3446c89030d6a2a3c41e8a391396182c15385cb12a6225c604871a817f) (ReplayFast.packedGroup 6 0x236c40e80bf091e314448387d111b6052c42f823f06ae1bc437986f50df61e1c3a3869b0d66075406b81c502d50756052836281af1e1c4b5856300fe172c13f827d0c16195c24b40bf8426024c11f824703a9024e109814b09fa2ebc1ab86f10de61bd437d896b0f0e1d1c34d86b30126029405f807f006607ac1f980d681271bd434d86f312c21bc43c3814b02d6024a1c8c005030e0e3e09087f906061f5c3fc830105d61f6c1bfc13306f71dd43b643699bae0c9e43e830110860c7e1818e2a863b0a9c44b42d998a2207214fc82706060332120c6610e3212442f08baf09fa09044d483fb0aba092e1b58cc30be509062b386b71579061e0028e5682eb0c044a0404985d622ba003cac30e1900160c38007000a01240ba824105820aac4488e11106e02840a0824b19ce34fa148caff07b216f4116896e849717bc1ab86f50d3629fc47282370a7e031c6608703123905d60248007058205d2120c31b055622420bac005009220540ba853f106d08de4b38356809b215c6738b38809324b4002c049030e001c002804d06220c6c18a813305b60aac68b404d85fe0132110c0e501c5086e1738132842b052c00c8b5f047e085210cc835105a2c4441c41fb85562092062c14b012a1bd434d80d90df21cfc1f88baf175a1bc43c380e3058212242ff8559017a0e2c0a582ab110a209429c84ef0a86224c06288871622223a071c6f90e7e052c115821a809b052c15582c1009a038c5af801903f6069411f816b042b0d5c37886f50df225ac3c3869b0e7e0e2c06f80d914fe00c405e80c30436122424785fb0c72177446b892111d2158c38b89ed0b96162c49941fb82962d7c16085a104860d5c37a869b01be036405e81ed02d600d441a882d08b627b45cb41ed82961bd434d80d901861be439f83f1175e1bc43c3838b0de6258400c821b091217fc2ac8b8d09dd038e16088250a7e017a026c2c10556052c052804d00be00640d2823f06ae1bc437986f50df21bec4b587870e8e1a6c359873f175e038c05f8489091e17ec31c88d700fe071601980d703d501fe1c5856300fe172c65440e3829608fc1ab86f90e7e2ebc37a86b30d361bcc3a386f10f0e1bec00c80e3006607ac0e284fd07ee02f406381a907e6085406b41a590761ff431c8bd881c7084c0a58019014a08fc1ab86f10de61bd44b5878712c21acc1c580bf0cfe2f0c03f405f912a342c401404d8582052c12183570de21bd437c87870e7e0e2c5d783f1009a038c244841f0bfe17ec2ac85dd00be0fe438284fb0b02160c26384cb0c0606944158839106a1bf422586ff105a0dfc1c841a58d661a6c01981eb038a0a4435f405f81c6052c1ab86f90e7e0fc45d786f50d362eb43788787071625ac02f882b0d1a13bc2e580c3052d017e0a583570df21cfc1f88baf0dea1a6c5d686f10f0e0e2c359896b014a150c29c81ed0b96290432c84c7099e017a071c14b06ae1be439f83f1175e1bd434d8bad0de21e1c1c586b312d6027456184f713a2131c265805f105620d4416868d1a82116c2e5844b052a06ac41c405f8f0e0e2c4b580bf0a72350446888cd034a2352026c2c1055614fc41240058092001c002831106360c5409980118556038a002c049030e001c0008121002212240028073009a016402f41d7891232f42fd416b82962d3c123811d8d36338202fc2d50bde0b0404881690252048c2fd81fb0c72216a02cc5eb00be01640a5824d06ae1bc437a87870d362cd430589470c1a1604263816b01be03645a78035017a0b044168839023a20d20b5c48b091e029404c841f05562ec45d2404d891204cc2fd86390bfe05ac10e84890bfe15640a5824d07f20d5c38286f10dea1be42c1869b0d661cfc27d84c70996180c02682ab01be2d3c01a82c11072209441a882d034b116c225404d891e124c04a80a501320aac16081d7009a20e43fe8821159e299a026c0590066092c0f581c5009a0a440d286790cfa195a03cc1310bd60b540a58357046a0aac07780790f2619b436c80df03760ed203cc60d098e01e40fdc5ff090e2ed203cc60b0afe216c6ee86390e06103a002c121030e001c024800100221224249848f091601e410c800302960aac16080ef02622f6c13d8b950032030c06080bd0bfe17ec2ac86391242001411d8c1d14f1001647f85eb0916123c2498bc90d061a8407680050f161d1c35481db883a148a002c5eb0c1618342a58587098e0b5c6e386690dbe23a434d8ca0800717ac00180050de21bcc37a878712c21a6c1c583290c160c9c2c08bc0800b052c2f7835718ba08d412482ab058217ac16a80910f3a20943fe8821105620bc083827b172a030c060868d0d061d4c3c986a103361b8c0768d26800717ac0a582ab058207ec37886f50db61e1c34d838b0652182c1938bad1a8216040018005110a09ec0ed41fb82960d5c12481fa8433122409985fb0c72086410ecdb90019086624481330bfe1564249814b055605bc1ab86f10dea1e1c34d8bad01b201f405e838b0916123c249814b0a8607dc5af80c30a7213bc10ac8d511a22c4446641f7908a322c401416f8266124c124807d8582033203cc001030e001c02480110916123c249814b012a029404c82ab058205bc1ab86f10de61bd44b586db0f0e1d1c34d838b175a01e42f583291762182c346807c80f3)) (q (ReplayFast.packedGroup 6 0x1bc437c873f175e13dc1f880799586274426384cb10d621cc22d82b50d22218a029c2d510021f740a5886d0f4a21f41a883570d1208d408b80eb16d212ac08940139046052c43688690f4a028424986a704561ce40e180188023000c300835108360004049887d02421f7400a800d002239344004011836a03ec05084931ca205ac071400d801a0c6c43182b5104500360c58311062a21944218341139d000e0018bab0029000e02980950c020d4400a80930022000c00680131282052c3e6818111b2240c41e881b13a605b4153889700f2217403f86f10dea02fc3c3869b0912122c24780d901be030400786550cae1ab438585e70c1a182c26385810b1224ec39481f904f622ba05fc14b044101fe0a581f506ad01e6082864f0ae609846ed810b0421014e1a886010242331a009c60106a2106c00a80930022000c00681211282052c3e68181051a02540b580130912122c247805319f2059c08380790de21bd437c87870d361cfc53f88d90ef222bc49d85eb0d1901e60c08c41046a07d4124885d1c3a24ea029c0150022000c00683510c0206040498941051a0254009848f092612240b5814b0bf6193c02986f10dea1be43c3869b0e7e29fc3bc881a80a702540098493188207d44fc401382d6052c3e681870456038c06f8c410d261a5434d82490f0e258439d838b1be210b427e8361174e0dac35a400d86a2180409087f7000700540c0828d001a0b040f2801302660ba41558825050617ac417882b0f3a024c41f8011002a0d443008121083602540d2801905ce000a009c1e500220aac160800d104a04a4049883f029600540c0828d012a004c0d280cd048608dc1ab80bd0dea07b434d80e507f2037c24480350bfe08642ac85830e09004e417882b0f3a0bfc24988210426339c41d80190bd22a844ce80128033052c04e80e318ba19ac337835718ea132400987370e861ce43c3866d12c2182c06f81730859004e0a5809d01c631744e883f10ce21e4c33686ab01bd003600a8181051a0794006813305d217ac03f814b05560b040088093002a0d4430081210836025400c8013091233e40b380ff00a61bc437a896b0d360ed40dc80de80a73104173824900f100660b587a9110a017c1248c410de2038c3c3848b091e1a32006c07f03ca0044049801503020a3404a816b017e004c24485fb0c7200640f6800d03ae0854029885a803312242fd863905aa31040fa816f0439004e0a58019030e004c06f836116b61a5205fc1e5002200540c0828d012a05ac03f82ab058202fc0718493018a017a05fcc4103ea073a03fc1e505560044049801503021f4446d8907113201fc099895f029602fc5d7816b0026123c06b8c41037e06dc06f86d1076901fe04981e500220aac44c814b11b61f4405f8baf120e00540c0828d012a05ac0098493091e207406b8c51188207d442f401382d6052c0c380e301be3104349869512d61e1c4b0807f002610b20f2c3510c02048416087d9012600540c082410fae0a343fc8e17082e1fd2036c10b095601b450881e5041d09061a8860102420b043ec80930ff20aac00a8181051a09043fa8095092605141a8860102422e2c1f487e70fde116c143424199ce090202cc9b312d9000e24480590916123c0014011862a22bc00a801106360da418e883c86d30054188801119b2062c42e424183161f6a008c31b062a04cc16082ab104a0c440c5801081270d44300841b0002024c11dc5ef1ac9024e00a82411476052c248818105820aac11d830306020bac099828d012a03340c3809301bd0d8e180827f860607da120c60106a204843fb85ef06a218041c7418782d606fc0718c4081271a544b089df0a410056300835108360004002818706d2024c16082ab002a0c6c44c40938c020d4420d818701260004002824106d1091e4b085210a3610b2120c2ab04770c6c180884506060c6c40187ab062a299c45740938c020d4420d83910c020d4420d8001000a061c1b482eb115e0c0418182c1019a052c3008351083600140c3800106d209fc00c849101261ce405f89611785024e3008351083600140c3800106d209fc248823b0126235c5e1824915e61c8a049c4910296006417588af06020c0c04982491b72206211dc2eb115e0c04181823b109620243ba872a84771684248814b0c020d4420d8005030e00041b4827f0032178463a84cf07c2024c123823b048109fe155830310060c0442287ab05d6299c0994015830e0004002836905560e4446d87d1107e226405f8129124a005413f432996aa24f213fc2ab113204a40e2cd71124904a62658cdf0ee604964c58a40817f052c39b874312d61e1c37d866d1882075403f4015830e1774002864d00020da41558899107e0e440a58121175e005409981c50912024405f807302d204a40928446817f0a0c174848f04f617ac48387d111b6052c05f80d7188208ec13f428386462634194427f8e8e1b7434189a90d420a0c35480ed083a152416b40d78de21bd406b869b03a907160a585a1120e1f4446d84fd0426024c123823b017e1d1c33587150a820f0c1fd40bf8da61a540ea8b2480ff091c11d807e802b052c002864d0b42061c00083690556226448387d111b602fc0508493045605ac27e8093047619ac33f8715151e00541fd40bf85aa052c5d789070fa2) (ReplayFast.packedGroup 6 0x53601887f6813b053404e42418bb633aa11ac3e31cb108ae1d9825e8453021c4504221934a374a10ec3d71aa5086604387ba803f007c5ac4215810e1dda109c3511bad07e66a58bfc83eb0f541b9406f845201ba0f6c5ef10360aa443d8d851411079601882fb0fee0766154887a83af050405080d8839f06540188940828f051c1268356838f0c0c4fc41c385d61f820dfce39103906de06088aa832b00c451d4187954e0a320c1c30110b60c0c40c82eb19aa22b2029c87d06060c0440088431c523202018c00300a603ac01841738282028411b403180a600c4001863b0582038a06bc2cb13ed014e001803102e60b2c27680d70ff2014c20a80e5056a226418d8275030633aa072c2c110f9035e17e8173036e000c01882b501ca21dc431831b0f4a21a40c385e10c8a06d42228c7d10e621ac1c18415018e0dac18080d70e361d145428425013202942f8852319d609f40ca40d792d61e1c06b41b782e6000c01882c118fa382a0c3c031030b0b2c1608d28830709d418d818517b905ce07281731a8624f20b9c0e506a2375c0728031000605cc01a887d030614c449b82b5113209d40c3853d11da11b42ef81b7037e2f7430789250f261b6452a41bf800613b426381850e0e24920dbc57f0c062f7449283810e0e325428081c6830f09d4001853d11da11b40c387930db22a5452a8924830f09d4053800309da182c3068581098e1c1c4928415152a0bec3698961078d061613a80a7152a0bec36989610dd9060e018831b056a22620b9c0310596286a072c2c10063000c018863b020e00c40018173026618ec07241738c7628b42fd85f9188a05c62518dab02df15ec2a980f882db18ec08340e585d2020c072416b85d2020c405412994222132072cb15024e17ec07285f8824f12c42bb85fc822f15dc5b14113945a17ec2fc8c451006128c5b182ff08e5042e188888105ba0b6c2fd85f9188a120c2a98b62820f17e42fd8c450ad603b625183ba81d718ec17d82f9159903962b784a3101d038e05482ff145a2002054c8430bf215dc2b785fb09462da2026c53b126d00c6001804d006201ee41f8c7d1699014e27686bb17f900c617e807b0006013463e804d00a602a401880d500060c0c6088a1510020d4416687a700560cfc0ae840b04ce347a018c5250bc2000c1558c7d15820e0c18082eb026609fc18d8541119a1ed44718415018e33ac13e80e315960df437f8bed18da00c41b78be081c71cb44c486d90f1a035e5788292818b38ac50a40c19c62205a029c04d000619140298c270fb9014e1618052815301340018c7d1ab50136026807f927a14fc41f404d809a01fc3a6409399aa206203fc53f00f5014e18082eb06061f6c1bf87d6809b014c026807b86060c041758079819a04ca026c04d0a720c0c40b830105d62164717813280a720fc49e8539126d013618188190602216c66a80a880730b0c3fa4035942a0bf418f40199b8a204a00acc5109ad004e1818816800b18fc2fd85f909462992001c003125a18041a8841b0002000c43a800500230b0441b4005800624b4002818b00060044026892e8023000c3b880030b9a215c3ba80a8800b000c30083510836001449780a906a21804001841b000a24bc180860106a2106c0018005125e37a42e6400d902a001e6f38a4e800718041a8841b0002000c43d83510c02048420d800100061f740a5886d10d21e94049887d002a003400888230cea21e4003807f04861bc437a86f70df21e1c34d87110e7e2ebc1f880130912296c00c80df001e00e41fc8035190a16b443584cb0b0621cc3ab887680731a3427785e7099e194c4b6866f007100661a886010242106c00080030fba029404c814b0126005443e800d0022208c33a8879000e01fc37886f90e7e004c37b8711048621b443487a500a60fe42d685810031014e1a886010242106c00080030fba029404c814b0126005443e800d0022208c33a8879000e01fc37886f90e7e004c1f88baf0f0e21b443487a50d1a179c00ccb0d030a197a009c3f1175e027403c84f6800f000c300835108360004090809310fa1f740088823002a003433a8879029621b443487a5000e004c09985eb0032122c24780530de21bd43c3869b061a2ef434640538bd6208c0a5886d10d21e941ab8c5d049a1a343c9866d0db2037c0078183064610f200cc14b04560062009c007000618041a8841b0002210c00a81210fba024c43e800d0022208c33a88790026200443688690f4a0b546cc80530912122c24785ff0ab215bc5b480f300f61bc4379878712c22ee405fc51f085101ee0a5835718ba0c3c211824d0dce1a3435c865b0f161604342817103b1014e0a5822b017e02743444007800618041a8841b0002210c00a81210fba024c43e800d0022208c33a88790026052c43688690f4a025404c80a500a604cc2f580070916123c20f819517aa1bcc39c878b0ce1001e0a5809d000e1bc437986f90f0e258439f807a800f17ac0a58c750992133c04e809918ba19fc34e8c6d01da0a040b882d70dc21b7439f878b000d014e001860106a2106c000801502421f74049887d001a0044411867510f2004c4008d9900a612242ff856f024e2da2029c0930c020d4420d8001000621f400a81210fba003400888230cea21e400988011b32052c0c0809d00a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9a1d4c53d1076248401b80c7075103be4128887111e22440a584cb071a017e02f82ff01dd026e3008351013601be0cb803100dd026e06a860105562ad40188833121e223447080c7006e026c23a89111626052c265838d1229026e419863b0106041c40889150282092408e405b800e00b418a88af0636035402d82c10136042c0e6c453056a033c5958384821710f40438031056a223204dc05b0636026c15a88868137180402d82c1032e00c418d831101aa10f420782fb021614f404d410b856a200a037c1cd10e1016e06a805b00de042c4358087006223842298cff0c720fdc1fd410b81aa016c03783110216114c67f863907ee34ec17d84130ff90fde66b84bb113e002c2ff83f7085d105e31c8e3a87ef145c669410b8c020d440858087039b03ac000410b90e202a443c86391c0e17ec07181cc80df0c4430082ab05ba01bc4ca863b0bba38b2037c31b0556042a02dc31b06220354300806f032e00c41fb886b11c2221c17d805b10150fde06a8601032e00c42078351071e03ac000841707ee026a20bc2fb0ffe1ff467384138a862062207c2f905fe218c438805b100101be1c1831b06221804155810b05b618e4037874b0a5e155c2ce43f780b6150c412405b80b60fda1fdc2fb10150fde25d82dd0bfe0b6c0958d1117fe0a8a1f9c63b08c6355a1f8c44d07df265424343e992f6206a003c0071cad0f260fa8436878f132c62a43c588c6033a062c0c712d61c9406243c3810e00021dfc0a90062175444a43ab90e2065c0184353810e0d4a0a6c03f0015001e003814d037f0b9417d81bf115d0dfe5968c72829b0bf400341398aea1702003c02d01aa05341bf800710fa0aac639813907090dfe003887d06fe0e2e160883e86ff001c476802d124a18046af887d029a00dc1c588990636031c1bf892f07530c344288c6886ff23b449280c7063600dc231837f127a092408e81370282207405a84af022a0e9e0fa8430823b047406e438b800e2e3a062c43f1529001e17588af000e0c0c062807d86060c0403e400785d622bc181814d005a0eac003845319ae0ea4229838b1c91001e18180c50c022ad418183010bc20e9c00c83bd000e132c1df88870636031c186885107ce06ec14943bf8bc200dc18689b6877b200c4058815006e0c3200cc01910a90e9e181830108c60e9c29d80c118d629ba1d7ca151002114c3ba8d7c87570aac2a0886a875338dc50a43a798d6202a1c5c0b508690dfe2318bfc829b0d440a68287810e00c46c6414d850e0dfc0a6887086ff0b04143c28706fe0e2c1c8c86b071f1504411438b8baa0e2c155888c871735bc2ea802d05562094443889106022a3c17588451a06200a1bfc03106f724641b4c30110a60c0c5068810861b0c6c0638c78850f18041438369061a00c42ea836308790da614382c110e202a443c430d858221c2143c30d0c8a18041438363088a065a1b1c6450556111455a4287805a0c34322803110e2238448c88330556223418088530bbe2f9c18d803703f2116448780c70a76244c143869312be036a143c0c712d60a1c5778292861f1dd467a430d861a060c49e430d815209fe29f8832847718046de80a91b5905de3e7853114da24d2016c177005a21ec4d5823b02ee00b443d85ef05f20bec27c885c847700b4507817784fe00b4186817704760d44043860102420c3c17d80eb103a02c44d3427f805a0c340bb82fd047718041a8827f024208ec60c887c84ff175413f4035806a30420bbc30d02ee021c01883510c02048417e80eb12310cbe4298ddf102105de016817710e10c3e22f846f032e0482186c02d1b3a1f72154c37b0fc100b61428177061e1fdc15482bf122e0d44016860106a2225c2ea8121016628ec186430f85861fb4161830f0ff20b043ec876d065e1fd41b0c639067f17ec25b84a719120eea187c2c3061d0c9e69c87ee861f0c0418187db0fae34bc3b6430d93462502016c60108aa11945c1802c832b0bac4024177832a1754186887b02ee1fda186c1950baa0c3413f87dc861b06542ea82c3143d06560188195128200c400182d781520a06002893a81530a0405489aa85030a0443d80310baa218c15a82d681530a0405480870baa21ec43182b50152021c16bc281039f14fc41140a981520a04018887b1c42206a054c0a905020bec43d814d8062175421e40a98502073c2cc8031010e208c0a682ff10ea18ec054428385b6155c0bf851885030b5c140828317010b5e140828313d50a1e2ea896b0f0e2fbc54a42838a7e00c42ea82c110490a0615582078a7e012a0a6c14d0b8a09240508b57162e1c8c3028af2839f081c1098207039e021c1934207840e073c2ea88990092073c2ea820706c62262103c1cf0ba20aac66e41e58a7a1d020a6c14d010e17540f2820710f609fe15b8862840f07940a685d5040e0b0c44b4207855207960a685d50fbe021c3ee82ab0fed05de154889682b30c0c3eb414d829a079401887f7103622bc4a482e510f602bc5a3414d83ca053400181cf006218041a887f7103605644c38b0882b312d40ac80af040e0b6c2ff828d130e384c0bb8cac840f02bc2ff8115051a043c10380f108ba393a0f2c2fb03c9097e1b781ed97da1aa20f2c0310a7e076641e89c90fed05360f289ab029a00c40ec41e583ca05340e7803103d9) (ReplayFast.packedGroup 6 0x17e02f80931c3e0a82049c007002a000418e805f0a7e21e40b582f9115e216c17d809280bf001c0008467049e0054016860105562ad40b6805f0a4a2c4c1b1836906fa368426580c703750df6016814b000e0e244478889110a2254265824918821bc437c87250f0e1cfc62b860f0cb20f041be85810bd22fca1b4c02d0556093c0b6875d00bd0d8e18d8d3682db180455a8837106a2094265838c80bf000400a8007063a001c0008467002a282c016860105562ad41278b651672017c0b6853f124224cc0638851076d05b644788951126132c5b9405f86220a0c4404001849e005400383510002116c02f82ab01de0ef202fc24f000e0054000836108b600b40b685ef077e017c488888d1a020c6c2ea824918821bc44b5878714f50d8631c8702800300b400a816d049e1804115800105562ad4018890f111a132c18d83e7049208fc1fd8362849f005400cc9f5000d00561a880190fa60054127887c802b00b400c883f000e005406a8601055636c4018891918e60e0414fc535126d006600a8019053e0cbc17e8c1106060eba1a9c51700150cbe1a883bd0062021c6b2429f802a0aac14f82eb06020c0c45780cd000e00b406a8c7307020c3429a8e30861b14d440b429f800e005422d82ab005a035464182eb115e0c0c180860105562adc018832e8033001c00a801918fa241417e818390f214c443b4019800e005422d802d01aa31f417583010606060c457801918d61ff4155853901820e041e24019800e31f40c180a9055622342ea8352802b0d4400c829f10fa2fd41728015115d0a7e01a8019805a18041b0829f05562ad400c892f107e249444c80c709960c6c0ddc85105260a5c0dd85cb061900663008ab5005a17841758301060622bc00c83690636031c1e3800c837706ec1f34369908a341c401429f86d220fc1758301053d0da60038c7d1636001c63e853f03050d8608582ab0c022ad41a9c03106d10c7631c8c4a80bf0efc02f40018c020d440cb800105af18041d5422b8c020d820b6c16d1065042e30089191abe00c202cc007005a03543008871015200c443c85d10baa065c43b8863056a2402003c0070456106c02c810b10f60e9c2f7860106a2103c16b885d07ee376a16bc05902160ea2115c059021621ec04380070c020d4448b82d70001042e02c810b063a08ac457835310ba067417483e886a71d24115c31d02160d4c00380590c020d4420980fb05fe21740ce8ddb0456028a209c1cd10350c76085835300b2245c18e8002881f113c256842f1976325a18ec5d506390fde17d866687530be443d43a780b20e9c43d89ab00b2388c1d3c10b00b2248c3008b8306a624b4265802d054e225c1c6c31b018e04964288a95024a2d421b9c81b033a25ea1a9c00700b205de0028177127507366df897a82170164037c8eb0a8220f202dc4370f120dca02cc02d01aa016403781cd071a01bc02c805b000e00b4085841b074e18e415a822107ee0fcc39880c706a60ea440a43f790020bfc673884287e7353443143a7856a0e9c29e8921125621e41a98894874f221c43588e306a62392085c06f07e6001a037c059000e0d441c6806f021617540188c25074d01be1c6806f000d0ea60a0809f045101be1a8860100dd0e36160805883f7154c170416d806207ec043882281df02a41d4803080bf244c29c891480b30164003860106a2017c0b680ef1046021c000845316260164003805f02da18041a880ef1046021c000845305f60fdc3fe40ef80be00b402c80d503f603bc41941fb806217540fd416d8c7611640b68823010e00c46ab883282db116431d88fb055620cc41285d50061017e02c800711f2127c02f816d11f2001c1c6802c877b21c404383a6871b0e3431c8ce70bf617e42b583bd0062021c43a8e07151e200202fc00711f2016424f88f900be001a1fdcce710a5017e31c85f90ad617ec67383bd00be00c21dec22110a60bfc713405f8b421754155805e8753021c53a438d90d623841bfc087006105b6003816d11f103be2298cd705560dfa04dc63b01d6038a02cc05b000e00b404d88af00b203bc172886a81df03bc02c85a107190e9e300800110e10e3617382e5167503be02c809b01de05ac15082e5071903be02c8c1901dd05ae172887881df18040cb803116e9016602c88e302d623945ed82ab110d016607785eb074e016431c83a9106a20dc2e9814b099631d424489ef16390ea61d4863913490ea62f582ab1c320ba41de4059874e23e441a883b106e132c5b5814b00b10e9e1f980ee847714ec40b40ef81aa0e9c077847504750d866d38031122108ee589823b06c600c4419890f06c224421d3c6011b7600c44704363847600c448a40ef8c020e9c1b180ee874f08ec077c03105d2243204dc09b01de0e9c31c83a90c7217e42fd856b05f623da1d4cc450bf217ec2b584a716d10e9e04d80ef074e26941d483fb10d50ea629e8e3b10f10e9e04d80ef07e60e9c47c882c874f180429e892110f224ac1a9841705f2225425d802f10b617fc2748a58871b21cc43a83618996052c1c640ef81360d8404d8c19055603bc1d3882d11c623a4472824909960f9a1d3c09b074e269462285f90bf6129c0b7856f08d10e9e04d8c190c020aac0778ab5075220dc69f891d006e031c08e813716ca12ec05a81150bba)) (q (ReplayFast.packedGroup 6 0x5ee188801f012207920b4c6270bf617e42558a64824b1894687817a80eb01d407fc311003e21ec048c625045501d603a801f01220c44115862515fa206c17482ff115e25e442e4075812201d41748313100501d6188801f008601d4048841b06a2035445782770c4a206c17f885d01db295c1694091803e03b416a82e70626010c18881250402189420d80d5124621741538b4713a6066c03685ff0122284407f8a20824b0804312889680a7014c14640ed915e0c4400f82010c4a0c440f240758c52291451680ed10260ba4453401f803e010c4a0401f82d2105421c804310fa0d541888125125e099c45882db05ba042c074881d05560bfc05084931132155c42f8c230cca0c5c18c81bb0582078434986950d36131c49e883f0e4a1a8c39d86230d2e254407e84fd0b3601d4292801e82170b6c16e8d13180203c4272810a824b010c317812505562262133cc0d062622620b4c0431282249443e80d502d20aac316893d0622226418988b105820b7441f89950a6a150c23f416980860c4443e82c1107e05a419442618ae21a2a127c6251a4217e42a78b68837f06fc151422b8c3a17ec58081f1988a07c42fc42018c3a17ec62285f9095607c62a783ba83cf1554116859a83cb0b6c0bf89d2837f30140f8412580860c4c4588311180204920ddc043062622c406387d3062218b430f84c70ee61cb433681d7103a299c0924183903a12cc497417b8c4a34842fc8af916d103b64928629188a17e42fd82db0aa603b20b4c62d0c3a163c2c8861f09be0b040b48d21077505a638188ed126e14ec41f41398806099c09c415d88721f045ae8b768237046c69e4043808617bc01a414d921220d2077c71d15b9010e1758043115d028e11d880a80bb0b7430f8051890a26c2021c301062200144a7804306220c0c02e40438622028c028831105ba0b6c05181e7068203c4689804306020c0c1aa80ef029a0a341008e4b0e5e13b420d835101aa002c01080630e6a05a408a815d0e66139405bc0b702ef15043a0415d8e5e18b42ee89d515a607920a6c0ef092202544c3800b004205346148758829b1cbc04a841b016e1d045b68ca0816f116c1e540a386220b6c180817f1399010e1808311000a253c1888301060602dc02180f51005010e180804310ae0d043b84043860217bc00280d500a20b7402184390256028a021c8451a260b6c16e8351029a215402184d9045a2c3a02ec30100ba1ffa0a6ca4f10aa1364311822d157e00240ae40b7862205341a0877106220d5405b814d06020c0c1888341018e03bc4fc862f0e66131c3b9872d0cda037401b800b18e21eda0a6c301000a053205bc3010606001405b40a3908a05ec4e6405186821e8c3b4404381e2215c0518855108a168426c8afd0c4601c42aa8cef054e12cc200805104e214240478457008505b60bd800a8217042c311416b8a761d020a6c8571a36049207ac2ab13f102de4a780f5068227e43ac8341016e1dc2092c61d05b6042e0bf8abe81eb215c42a8d1b148503be06682c113f102de3178a428147218442b885b160e215202cc199051900be50a82d9042500b65288846802b145c1dd400783e636da002c001005e0054002841b0bde00b406a860106a2001c05184ad0cce016442e856f0bf2193c17d887b05d222bc0f382d304c21f1202cc00500020054003841b0bde0bfc333400780020054300835100b2376c42e83a90002001c002802f112e00b418d85d500b224b4049892308a20d4430080151bb62174505813c80b3000402c8d8b10f5016600a8005000e00042ff8461005e00b406a860106a2282c40d82ff05d22174457856f0aee33b44e982d301ea066c0f18341069e019c12889e2805f0054002841b0bde0004300835100b2199c05b8cfd00020ea40008059103602dc00a85ef000a106c33380070c020d443a480b5134a00bc2ff864f14ca31644c9845109d102de00a800102ed016602c8001002a00143e7860106a20bfc42e8ddb06a6028a054c85d00bf17ec67280a280b3000400a8281000216640008206800b000448b80a912760054002875b0005014e0ce82d28033336445740158002250451d8001800e005401680d50002116c00c82b500a631cc1c0831d19ae0b040c182e505f60be445780591c76299c42d40598bde335c298814d102d00660008015000e116c1608351003203bc61283bc8033006400082c106a20cbc1de837f10f9006600082c106a20a1c02c4015800e0064029831d183217bc62580010582180400a8ab5005a02dc18d805f01262484398810b10e5024e063809280bf17bc6608875037a0b9402f40b7800e0064029831d0bde000416080150f56218c05b889480a7014c17e81be80a70004160805282171d6401f89aa816f0fcc172814d115d017e6ec88ae8033180400a8ab5006200b4446890f0636031c02f80190456024e265812480bf042c00082fd05820b5a00ac2b5000300b400a8001000e017c1b0809301aa31cc1c08b968127000402f8007002a0d8423388a301260aac4118007005a035405b89aa812700b41278007002a017c1b0800108ce035404982ab167202dc45785eb02d6092462086f10f0e0b9469640b799ae02dc25d85d70bfe002c2a887750af502de0b6851902fe02dc62c80f882db0ee42ab80f881270c4418a8283115d) (ReplayFast.packedGroup 6 0x200c02587310e062d82044c0eb05f2029c31285f90bf6348400f84ab054230ac0a580890e0636ac422804b10a902260a585fb09560be405384890bf236ac0948cef0ad6216c72382788087003401a80890146010c45782c11c35010e31285fb091203540218099058231c443a8863100221cc05080ee8133189404c40a38c4a1c0c04cc2c101c621d4435880105fe210c6738c3910f1022600680350c4a17ec04184ab01121c0c1608125049e26ba044c00d006a18942fd84ab0bf234846d5800d006a0b0431285fb0956020c7038875049e21ac421887902960fd41218c4e806b362c01a404b818e08a201ac87b006a206c17f885d0836035452b4035801a21ec01a8389120606d400f841b01aa03ec51e8169009624b449d8897029602244918477018e02644fc88af04f62a545ee86d712d6133434c86f1150e03741ab8147014a030204cc0c7003e106c1218357023a1bc4014820706ee0f2a044c1b5001a21ec02580fb006a0d4406a808910ba27e40ce81051b32028c30b80990bea15bc6768487132a04b41ca834d045e033204cc87b033a0262051cd9910f606740da804b02d2028c6c18ced0bfe137c1408db5090e0e044ca8b67072a08c4066c2510395028e43d819d0ade02662ff827110f502260068a3d125a05a449d814b10f600d400f824306ae1bd434d8187039209842ff4035801a23ac01a881b03760bfc42e807d187224ea03ec62713ad00d600688eb040214f449d400d801a00bc006803480f7137c223400d80f62504155807b1282003449e801f113201f4457827b058220fc1248089124a2a544b586f10a8623b46388c41125d022649e883f0492226400f841b01da24bc0a58543183e23b449b845b13da0e0405e8a6b023901f644c893d11b6241c00f80d500fa24bc0a582c1107e09242a18c4111da1bc437a896b0e4a1a6c0ea853903ca24dc0df892480fb24f4160817a80f728ec15582eb115e0c04181800d014601ec03e81f70606007c04c88151032202440680891025026604c801f0eea03340a5849101ea092462086f10de61bd437c896b0e4a258434d873f178607545d181e50eb103d666a8098819b379c04cc301003e293c42a885b1096213c044c14b0922031c124809d0cca0da462084cd0132022203ec2eb115e01f451d40c1847a25fa03dc0a3001a0bac4578a3b05820c0418180cd03ee01ec181801f01aa030440a881904923104378896b037e14e440b40c180f6030422d801f0eea379c0a5849119aa092404e8c410de21bcc37a86f912d6258434d873f03aa28945d18c4707da10941b3872f07310306180801f01aa293c42d824918821bc44b581bf0a722162051c00d05d622bc51d8c7100f5022605286f112ca0a6a03dc8f900f90036006807b005f3854017407b801a00d2026ca33077500360068941055601ec00689410c5a0d8c41f801f11320224457827b009a1c0c4928415152a1b5c389895106ee33dc14f4089913224bc316883f0836028c49280c701820224050849306d1022644c87d3103a042c1a2834714923724492892f0fa608fc1be80950a6a24dc2c88a630c36022404084e5090a0432060c0d501e9003651d82ab06c628ec31682eb115e0c04181807b018203fc2ef80cd001a05ac2c88acf19ee321c30d839309ca16fc6bf83b1077209542be416b89220bac4578301060607dc0b5830d02963714063866506d2131c04a8bd112d20a320b5c53510b103fe06a8a3b0c5a106c07ac4750bbd03061b18a3b014718b438180ff1ab501ee1b180a300f62502051c35106060c0417588af147603d463e80a3035e03041c6877502d603321c6c84d0a7620821bfc0a1092603ba1bec0c70296007c11b436998922b721b1c2c11cad0d560f28939124e116c64143538bf6049c2b784a319c50d3e0388a4912a90cbe44a81d712410ca60028891123a24bc54581d681df03bc611431b8d2a258416cc0a1193d075e05080c703ae0b6434a43198812170218bc55119d90c56515839c85b3258461f42d7895630aa150c3430455010e1a18042850f00246494283898e2f72140c4df07e109de1dd856b125509c6146806d13a5099e2a883ba8393106c49d80d503e614c449a8c2d079e0f4c1d18c8d0739061e01481c9030d09866c1853115d9081e2ed80c48403189c1308e0116a507e63148a2d03f2206416087fd0a862ac440541f98c5228b415580a38582028c3fe41eb8c5a177c2c88ccf0a5d06be31781f919ee164456789f10a5e25740d78a49190e0d320f2c0c7152a253414981eb1bfd06fe22d87030702112405e899505260b740d186150a5d013631681b50836035402685df01fe11d20bdcc711631013602688ec814706d40fc8c7d19ee028a07fc62d0bbe16446678c7681db18bc222401f81da001400f831101fe0aac3ea831111360c4c4cc88b2825700a43f540ff90fe0be417288611c4a22ca076c01f000a250a03ac2e705d22aca021c6250c3e2fe43128c1b145e0ad403a401f803e0c440488042803f362c00f40438086007c18883511b1d01d629681be803f03fc00f8075062202440bd81bb082a10e406a881b05d20bfc05088af10ba0b7409580ed054e28bc6f7852d0c46131c58b40ed88360d4406a80ec8377206c49682ff0c5229c20bdc01f062202440b4893b02f622bc1898207112d))) (q (q (ReplayFast.packedGroup 6 0x49629a88c30e4e032c44181b5025a01ec462859119ee0ddc63d8ccf117d032e20d84ed00f6231415588670196164466881248297220c0638acb0ee60ddc2658c771195051e40384bd0bf504f62e786d9053100a603d88c50f6204f442488c5113a00a417985f90bf6201c2b584bc828316446fd413d94920d3c30f812f05b904b603d85de825702140338409194504a639d8990812301ec04885de824b01ec0944091812222dc2338471024a02ea094c89d05e210ac4644125812222dc22d88bf08e21f8c462807b0556220c23388bd082a11b44608095024a1c6c392877312a2132c46582c1105214d41bb8cf71185049620a8aa315ba30ec4644091824a0244433412580f6044e2158bcd0217135c65c807b08562fd207fc7e3110620a42ef8c310a822cfc45f40cb8786232a062c31b01d901ee2ee88b511721ebc65a8ca5194e32cc462862d018a1f8c089888300f622f405288bf0786219c06780ff05820e0406540ff916e02461608cc480f732cc462862d018a1f8c089807b194e329465a80ff10ce024444e810b117e31cc1608829024a02d4666412588a610d41c08dfa8123270431680c50bba367c44187e30f6202441a084e7132a0c442238093117d047669789c081ff01ec462863901fe2f32089c07b118a32d431c8a290556219c07fccb909ad01ee65988c5194e32d4652884902260c2c40382c100f60aac441407b823a20a431680c50fc60a3c42485e10f5e22e445a88bd0922029445f807b01fe22dc22d85351906230a052c4910baa17842658415012619943b9832d06560524393867f12c22a8c05281ec823b02d416085dd105214d421984b91185044e462863917ea219a062c2c30189042e5ed88828213178c2ae85f2820f10242df41058fb60aa43eb40ff8ad2092a07ac9e11a2103be5ef81e1021103b60508c2281d7001448d800d0ff50396229838281c70ec41dc857a81bb0ec41dc857c819b1824307821718b50316090808710cd0306002885d0c7a212203dc849031620a2016c17912f500a601688c910920bd444e401f8556274a00cc00d003e0064014807b1066189469085f90bf615bc04ec4a7173101ee00f8019005201ec3128e3e80f7003431289c710220b040cf4029805220fc03d8048813718b467f407b805220fc00f8c130cc500a60148351179a00a41a884d7003e3694014405f89be0fbc03d40298032039400c8c810032007c160831e8033007c00c887b1356261c3a74019907a007c1a880d5054e006404a80528033007c72b883d054e225c00c805f0c5224b40a586271276240c3e680291246176c06380d9046e1a4c11e824d12d61c940628a950526253413e80610d5e149c0d64029803e003448b8e57107a035404d88af05d200a204dc2a70f9e29b4048809d132a120c04d40a38aee365a04ec9d31422145c3434029805220f204dc07b050211441c24091932e0b8202fc01f1cae003402f891680330c44189801880530dcc48b401f803e00a450287fc805300a400f82c11be901d66448d808053007c09e885c803f003400f80290c4a01d4041c9a510a501d6006801f0052189403a82f9134a21c203ac5fb09760b044194029801a20f448b885d05f2073443d401f9b9e285400f82c11041007e180838a801b0034002801f1c8221fa00fc005001a250c1558005001a00a445982eb128a0ba440f82c1108201d4545814b003e026c65f8249013900a60068005128600340028083103e0244498849305fe218418189450142050400f8ce7058224fc4208543049223bc1ab81730de61bd437c89610d361cfc21680df09fa0d9c01483ed01460aac44d40a3800a00340638539124e0e6c49c4091800a0034041881f0606251417f8861012218ec4a1409186a617e2041c005001a250c04882c10106026c1558005001a24c40a58841127e092400f809d86ae1bd434d81d50de21c944b5854311de237448580d5113614e41aa409b8c72026664785fb1b5217e2048c00d000a251418085c280972ca41818194808712cc2528734806b25f4038400d8122012c0068043006a22bc58a82e919ce35a43fe40918096003402186250bf6348401a841b06a20354048809b09822c041a182cc8123012c00680430c4a17e42ac85fb0912348401a85ef003e106c04883450686026404e80a316ca13041dc84810906186c170857f02fe07bc673820316ce0a3429580950182033419780dd049234c41ab83ed0de61bd44b0869b085a04ac06f40dd904a075c41a40cd809600d43fe88031032204c124837c81830ca440a40a38c4a17e42fd8d2118fa05c204ec6250e05026600680430122012c01a841b06a2035404c809d08ea287204ec0d506a2106c00680350086012c0488099068618940fc81070226075c6d14099868a18942fc85fb1a4210e4612816709820ee4240848305c20a1c0bf8a4903de339c10281ff081a3472044cbb514c215ac42d404b801a010c31285fb095617e46908266808700d4006801f107a010c40d814105d2028417f88af10ba01f40dd893b0926092404e817306ae02f437886f30dea25ac4b0869b03aa012c1a187cf02d9012e41e8903112e311c2134043801a00d441e8169169500d6006801f083600d469086250bf6010c14280a705f60be417280eb115e02243ff8b650982339c58088190686) (ReplayFast.packedGroup 6 0x94a035c009069101a60048a4880c70024513404d80120d2a021c00904a9009e0048a68804b00244f04023801201c2010c3071279005e44180138206200a005c00b001305c400b87cf00c6009c0108009002600943a08467004600144e08c4b0c8e0e7a011c0130f9e00240128741189600243e780250e82005c3aa86310c5a05cc4e040138f9e009c010800900461db400989e90e81004e00480230eda1f3c16189cf00260b24043801702421d4c14780270a7e275429981ca8047002401187590ea61f3c0138021016d008e004806300d601a44e1800d1382005c3b880130ea61f3c15e8c31139d005e3e78009004611b43a080170a821d4a00bc7cf0012008c237876d00c601ac0348463138611b43a084590eb2105400987b9002e03b44e7800f10dd008e3e78009004606d402189c102f60b2c3b64043824e008e004875302ee1f3c02186490592008c0138c4b0325010e00487530f9e009c01089c1000a1d5431780430e82312c1e540438012270411483890046018c20880050eaa1f3c317853b035a1cd426a8507008601343b7422980122704002875514061f3a095c5250255079e29281e68007184c0014147828e000a0f5c1eb0005087e292823a842f29b400142078a4a356a101c2af000508066bf800283f30a7400141f78cd2000a0f7cc95000507b62928c6283cb298c00141d798ee000a0eac9f1000507366438002839733dc00141c995ea000a0e0cae3000506fe4f6800283770e0400141b98b26000a0dbc515000506ce29281b2836314942cd41af8b22000a0d6c5130005067e2928386831714942cf41878a4a0e120bdc009000a00643aa41738f9e018c013802100120e7c23381728047008c3cf87cf0012049c4e080050eaa0b2c00c876c81db0b043e7402380461f3c009802700421ecc3dc8017001216840b8879f0a821edc1ff80ed08b611c41ce846708da1f0c3b683d10ece1dc4006817b19621f5405285fb0fa505c6004812702e2270400287d482f705c43cf8013004e1f3c1478cf70a6a000a0b9c76708e200343b641718f9e00240da8127138200641658796824f0b1c3e740ed804e00841d0404d894612c439a40258a821e7a011c53f0f95007e0a486508027004c3d582b10f9d004e00489c100260b543d5801f137d004e3d5806b00d2018c5628023004a28bc3ea800905460cc400289c08007004c43b8173000624a407688c30c8617ec001892901da230c0098877096a205c182804c81db049c0c38859002603b443b4127831622aa026c859000624a4321804c81db38bc1d2404d8006049c4944003802621dc0b980030fe624d40b884ed002621dc043804d0bf2311416480ed11860eec17d84ab102d000e001893481db004c43b88c319320be42b78858800705c4009887702f6205c00184bb01da24da001c913001a230c1638839000634aa0bdc0031266004c43b82fb11860b1c29f883882e305c449a85fb0c7a18940bd418b80260b9443b41878026353a076c2f1030e22aa026c63d0c4a048201ac33105b5000e00988770006230c01a864102e500d60098877006a22ac02682ef102d01360268e0d126d013600988771aee00d60c5883915b6000c46187c701da067c4f0803504b6013201ac00311861f1c0768035033f1f1c033826f02b610241a58ca2806b278401a40ed902e067c07687f2833f000c46182c9126903b60cf801310ee062c00188c301aa0c2449b85fb188a17e42b583bb094e120c4898a7311260b441b080ec833f239c0c585411071062e00188c3058e24d20c3c3071c61013668982db02ae08b40264179944e06c20b8c937002605c443b410197be03bc0f081010419000e2768351002621dc0438c9905f60be440b88590ae6263c4898003030d004e49a818b1186004c489800d05861fca009c179002624da0bcc18b1186001449c86250bf634842fc84a704cd004e0c588c3033e05e4009419f8316230c1808ad8833b17ec2fc8d21094e36aa0ccc5eb135906562c687630992133c11a83ad092a13f40a4866083170af449a40e1894e0382093c1270bf617e42518daa830f01f449c40ed89da247c5bc871d01d904a638f812882f724e400288c282f302d40578913001a1fca0b9c93702e30c1c18482f1036d05b631e863b14a604820b5c471140505a629f8028829706644bd411b8a7a01ee01488c680c30f541ba400f818e029c13a80870e361c8c4b587250d9e19b4699829915960a2406d80d90236087c63f800f00ee25fc03083790d5e01ea0a3c64719f505064a08a1310f504f609e875f0b8d04f643e82f7100104b60d18214802b10bc1b88014824b18f44d2407b8372300a014c07b0051044e0d4813c8217126c2f98783014225c421640298226219c155810b10520b0c3f180291709042e160886708562324160886705e2042c44e40ff813e308a065c56f0641024622083828053231444181b500f604b429a845b08ce11b446188bf165e22f4460814b0e5a19b4076812d08b6119c45e846d0a6a230c03d8513028e22fc46080910a6a230c03d88c50f5e22e445a88c9014a232c0a08029190e186c04680dd09c902462a088b7025a032c22d8961012222fc1558867166e07044644091836a0354048807b01fe0b3c43340cb8a6a230c0da807b118a1c9c06581251b3e052c45f8bcf0259)) (q (ReplayFast.packedGroup 6 0xaf417488bc875b0e8411082eb11490eae0d8861a875306ec56a432f861a0cba1d0c3a111790e9624683a487430af448b42d3863617ea110c91717ce0a341878811057a22f4110891519ce3752110c917058209fa0a2c15502c6008a095c5711b95042612982d280830a7c1d0812b008102be05782c70a6a20ca057c0af05aa0eb46c983fb015e0bb41d640af875a191c057891919ce08844298305102102be45283ad0c8e0c1c1848853102209940578977020203bc07983a8815f22941d682b1111a0ebc1d5891b060e214c0d682c90fda0b1c41983091022178404382850c8e16843de88cf062200941ad804f027202bc47984890906043404a8a9d0d8a1b34364896b0f0e1cfc3c082151576182c08481a702890ebe16386470bbe20cc11d8e5487570eac1d6c2bd10e10eae1d58ce710a6017417688a4875724646c98309009a20421d4c5750ada23ca1d3c2930c3d02de14d8619016e16fa1cac8bd000a246c6c68625117a363417c82fb10a6271c4084375847609341c142d386ea17ea0dcc26702c605540dc419582760e52000c2d3000220a208bc56f022d053e12585de80ef01dc0a74145828a0652052c1450149003e0a2800e819b051406643a5828a2dba08fc145023d0e8e0a28c5a829f05140a7439f828a158a1cdc14517650e660a289a8872b05145e04393828a1bf21c6c1450cfd07a60a28a9e838705144bf4165947e245a057cb0512ee013c012406d80da032403682c1118d01b60578123001a00143b687fb033605943fc806d14a61fda0b2c00d015e1db43ba81c282471f6c006884881ef0a840b1801081170c4c1a4800b0866022c24380b3016a048c07b8165004607a457b438b86260eea045c34901160cba1bcc28106f10e1e14085fc86fb32241be4145920605c40a2886d0a6a0b044174385847a0dda1c0c29f0b810df62fd8c4506f30c6c1dd437784b217ea0dcc023004e06e42df41138bb2044a049c5db0125017619b805c833317540cc413d85aa04f21bac2591ad90486320812086e713b4326436989da11ea1b1c4ed09850d5e27684c086ab13b425f435389da11d20b3c4ed02cd0d3e27684e48023143c008434d8a1200421a5c50d00210d262858010865f141c00843298a2200420b1c1630021054e0a9801082ab0554008432189a6004218fc4a500210c6e251801086271284008416182c20042186c45700210b5e2818010859f141400842af88020042154c40b00210a862038010853f1014008429d89b6004214dc4dd00210a6626a801085271364008428789fe0042140c4b1002109f61fe801084f318cc0084277895e0042138c4b50021099e325801084c31914008425b88ca004212cc4ad0021095e237801084ab18fc00842538c520042128c6490021093e31b8010849b1164008424b88c600420afc15f0021092631d8010847f18bc008423d8c860042076c461002101360268c0b01d90486313863f024108ee2368010828b051411d823d0a6a20ba11ec2c7120508ee17e88b8828b240c0a288f10a6a20bc16587e9001a0b1c45c41459206241c0a28c1900210516481890709da051411d860114be048211dc90314a6242a0a2c1450e8619b439b87251206241c276823b091212ec406823d1216177c235846708a61fa446f88f518a603fc00c8889056222e211ec903120e13b411d83e107c60f7c1ee80870c0226d409085c9087623d438182b10592061c6394145920e2e8c48184ed047626944068145028622e416487e8847718f43128120846f18b462540e5989603942ef412183f200144a1812105fa0be417282fb1ac632da117c5f9188a17ec2b78596824307e40028087024203ac17d881f134a0b8a01fc03f001507e646381e58052075e0058531036d00c60fc81d6802308bc018892d03ca004411b403184760c24018423790ea0bc4018405d8c6a302c11b805c845f08bc11dc875002224b211bc0ed009908be018830710ad004600885351b21086e24d83e505b100c6496803110ea08ec11b88c1000a086c2d0800d045e244210dc92d046e23040028a8b047e24bc4d28931047a215c5298d210bf2129c0b7821a848706d400c423f922224b411b88c1001a1fc401884f4847b24b411b88c1000a2a2c4978931006221d40f98a531a4217e461584a71222003411dc2c30fe108de4968031057a21d211ac5510bf108c60d7861a845f24ac497893117522d4c2fc8c45094e09da067c1bb019d085e3208ab883cb37ac40a408d835e01ae30e861b0b72023409a8069044e01ac1a64031806224b20dec02505b90676031861e8063021c497819d122206f45918031151506f60ce8911125e021c0f280311262085c0de88571b32294c16b85f8842f0be40f2c92f033a244446082c90fe2085c47280a703ca1c0c3668971122230fc48e421791820e241638c9c833b24bc0ce8005195e0014460821708d2297a114c2ed0265085e6728216833b24bc5458931033a085e42b89a5060a20520f2c8c1057a0b1c6ae8875153a20da0c9c1b5058e0b2c46287f5000a006449f417993aa0bc40bc88ac82f7078c3ba80f882f30c2418388190eea216a0bbca5f1275002600481788203002408040f5801203d2077c00901dd05ce0048a6682e3002410b41278012095a081c00903c903b60048bde816f002412c40718012) (ReplayFast.packedGroup 6 0xa040c140a5977609c4407401f809a21fc0028867042e1504026887f000a219c0e7804d10fe0014052887d023626ec062886b08ce21c411d8c3b0bce17a422d8873082a132c09287dd10d21e9406387730e5a1c9c392866d12c21cdc212836d0726024c00f839a8237029443e80c510d6119c438845b10e6105411d804d10fe132c0cb81250fba21a43d2824110c6031c3b9872d0e4e1c944c4866d12c21cdc3c68b571002381c43c809317422f9400f8223065a0e6c2c0839904be046a120c04d10fe00141588866814b0314435845b10e6119c43881250fba08ec026887f000a219c43487a5014a073e1588862824b21ac23880c4809b04943ee804d10f2031423886b0824b073c0268124842f0b1c41141cf90ce00341218871018a119c1c8404d809a280a0cec41504810136316804d0fba035c2388d2504fd01360268867001a21c4233886b0c5a219c00c819d001a0fec438404d858e208c10b862d05921f740e782b110c60c74435846708b621c40268872863b0b240da862d071214d40d780c100620d4c0488b3117a218845b48359146509fe43580310a76208a113c2650105073e43e81cf044e21c4125831d045635642b58df8844f073c0068867018a085e0da823b06ea21ac29d8146839f21f410b886b018a119c22d887110e6003443382b110c60dfc0e74217833a0e3a0e7ce0710010676163824310cd05b625b8216827306d41fd40c5818a219c002887f143a361a089c1390105040e2ca85bf044e1872062cc210249013643487a5018e105405280c510fe2004605804d10ca179413d811303aa0d64081413581ee0672092c879058e073a08dc48b0849036e2c7813517a101ae0e681af0b72009c035402d84fe00b406d8cdd00ea0f7206dc02d04fe046c09289a50976294c46588b708ce00a404385ef02da09243f1853f10520ad44418531019e22fc5ed8764805b09fc25d811b005a0fa40928ae910cd00b613f887b01b600b21f4c467024a22da13fc8bd04fe24543208dd284ff0fa413f411b82360fa441988bd122e02bc2a1891487d3245c16388bc8237046c092811b0a7a24ec25d8caa87cb0acc44b43d1847a17e21a7c499152504be097834e869b05141a4832905360f420dfc995037d05be11e85fc826b187409a834e8247131c1a6408381060f9442d812310ba0b041f84123908605bc42e82c701060f941f8885a810721741f780d507d2048c20083e907de0ff442183f70106217c06a812310ba1e84158884501ca2154381840287fb0fa442e83ef01aa0af409143e987d2214a1fdc53b01810fa61f488210806312c42e416f81062fd2072c00f166d03060728030810717bc0608083109200141f780d50246214c4d2885d10c2294c69085f9094e33bc2b5816f1629020e42e83fd10ba2df442e82c707f61ffc1f785ef01820fdc410840710aa30c404144079042100c2f780c10e0621721fdc3ef0bde030442e83f7013e0fec4108a9d0d9a1a6462980ff109a1c0c42a43fb858e21721fbc3fb07ed1016007886e87f70fec42e823b0a7a2132201c54110990fde42e83f704a2177a1fdc85d07ee09441fd8855049a177a1fdc85d07ee0fec200c2c710410fee42e83f707f60ff615e884287f7150442d83fb108a21741fb825107de1e84426823b053e14d462581b910a60ca40538415001e310a1fdc85d05620fde1f780d510ba2124091800510a621841f9c24b047e177a1f7c3f307dd0fc629f882087df1f6c42e83ef17ee21521f7c7db10ba0b0c42183f710920fbc1f8886107f610e417d87ff14a634842fc84ab19de153c60d861b026a0f4a1fbc3f70fb50fee3ed885d07de0fc443082c30592210c4248a5304e2378a1f8c3f10fb50fbe42e83ef0fb50fde164885c87e71f6c42e80c10bde0fbe16483ef10910fc642e800505922122060c85d10be030465b43e587ca21721f7c2c314290fa642e82c7059621243ed8005048621821f3c23b0bbd0f96316864710c2001442443e3857220f2159c83d055a0aca1f0c2f1128101d6090807487bf0bd445742b3918e0acc3fb80050032250a159c2b310790f76298893a87ab099c49d43d389020d3a1e8c2a100450f2e13885fa878f03b414f8328878b0bc43fc414b847a17ea04ec56b0139036e0a5800a80ef036403b80da812f25141c482490496025a1e1c5ef05e20c246b18ae4878300941af43bf845e23ba0dec04f03790ebe24880a7146a172c4c18aa0845f25141e085fb091208bc4308c4b12360af4158887f1136029c0c489e70d9a25c456e83be845f25141e0822f075e246a1e0c2c710810ebe1d782bd10fd0ebe4a285fb0bf215bc1d7881f188a338c241831b0a8223bc16487fb05de22cc539889b18620efe3818926877b2d0411743b19a5e002a1c6c087155d07a60f48c6f0719026604c863912850ebe2558dfc875b092c21943a18582250a12cc29f15ad025e12c8096845709642fb4221846207341a741f182a20cd41af41098212245a0d9c155053a00420bec349079a0042095c17d0365042616088330a6a042405788bd000a246c1108853011a0c0448c82ff02562d4c255881082130e84110885302120b9c4524109800a246c48b89150442214c7078811060224645298109045612ac1a381f10a7a186c4708703069d08861d68919138e204411088a5122e)))) (q (q (q (ReplayFast.packedGroup 6 0x280c238800908b6000c2d080290c5a0b04084800d0fb214d410080dd044100c631680850382168400480290a6a0194033803b007a060a001c05d0b4200240148063009a000c0da8081059a00c40458343135500c600181b50c5a280c1ba803081231f9c00688e081170024040862d00c6000c30f861d0b2a0a6c1d381b5059a034409582a28103095c50140038b42002401480190006286441640038a6616840048029003218b4501825700061f62031c063002a168400483010051018e031862d05860b042d08009005220fc3fc800d0212063406040638c5a0b0c2d08009005207540068109049608ac0458dec80bb08ec50140278f3a20d43ec80e5107d002615e804d0012089c02e8228801300240138975046e02bc15e804d1816018c16480270012168415882c7104a1e743ec80c5106a003c07280ab034a20fa031c62d04760d3409a8258804f009c29a81ae804f18b430e8063067a009c083800912ea002431689e50c3a018c19e8027020e221c0da853501220202004c0cb0c5a0b1c605800904de024415885411049032e16383890706081c0a340b3882a1012048c2c90c5a024427885b701230af402680910a8214cc31681af039202cc5988b99073615ac04dc307107d0246147809b015e029c31685a1018a2a7429a86c5028e06bc38181cb12d6068c501821501222f5a062c62d01731c0c41640b38c5a06bc5194081828e080c1c1406d8772036a024c1931075005615e801500920424028806d058602e2024c01500a20af404086250166246445e82c3093a204418780488167005416182bd08260142040c01505860af402884130759012e0948adc802b012c0658015016602d415e87090102201c0928291119102ce15e83f101650206040804b0c4a17e41f78d54802b01440408a530586012c0658095016a03e415e800b00520314464880705820aac0a184991052220c5f588b70ac2046461188bf002a033a08cc4990d261a544b5877d05ee17cc45785cb036e2b441a040f9816a025402580cb08ce0af401480c51192201c45b83f50582050c1a7882917d229fa040c04b01f2020415583bd05860b040b4800081f3020431e840f08d2297c04040b380962702040c04b01960af44e080290b420dcc2ef802908ce22dc29b81b68097012c002805f8eaa0e844208535036d012e025805187e2002a025c05f058605c420d80cb016a002c0cd8517055602cc0258015024a046c457404b80be002c05982c30582060c0bf8517016a05c4065804b046e0204181818c8097012c09782e1068a01441d540b38bf204645294081843e202a02fc1710c4a04740ac80b300160204155801588a631cc0c3805f002902060b880cb0c4a04740ac800b02fe066c05a862d009604bc07c806916160de4040820e82b31774219411987de11a2065c2bd023208fc161815906ee02dc11180ca831b14ec476408b8532022a0acc119047e056408483f3023105660ac82bd001a00a42d082c11052046411f837c82b3063416187f905860af43f1828d00da05620c6c2c303190ba620785fb06360a045cc42658ac2086a08cc119000a0ba416180eb04ca207c18183771289046615e82e90bbe00a411d811885d3098412881d705d1104e03680b8875b03ac45e426584ee02d41d6408384ca020a065c0cb0105095612a808284ff38fc04141f384fe020a0dec1bd01050496092808281c707cc071402d83e600b21dec3bd0105045e08b8082861f0c3c04144118dd2020a0bdc17b0105103e67280828203040404140dd83e60372077c0ef0105028e051808280fb01f4041440d83e62852205cce70105101e3ba808286830d04041440392ee020a200c419010501c6038808287fb33c404143fb83e62afa021c04301050fde5708082805700ac04143f1940e020a027c04f01050816102808283bf077c04141fd83fa020a0ffc1ff01050fbe2b7808287d307cc2be43dd83e615ea0f1c1e30105097612e808280af07cc02b43cf92de020a107c20f010508361068082876315dc041420b8416020a108c21101050e6e2b68082872715d404143918ae6020a0cdc19b0105098e13180828073231449d803912290e3e49d8915057a231401cc00d00710df61f388f886f3285c0414193832624ea0d8c23303610a4617b88ae84f31c0c49041e183c2020a0cbc4930996065a104c20901050996038835e819717e42fd831b0195079e0848870825f0b7416d81e714ba04bc31142558aee1904132829119e108d64eb808283ab07542fd81d5046a0de20eac253047a1fec00287e281af0be406b40b7849202dc1f387e6816f359c046c25506f9000e0ea8279046209e405b8299011a0f3c00142d385a60eea029c05301050dfe175830302090d8e0578914863b09440a7417382e6020a174c93f000a00a213fca1713a5097e3b5892283d70c6c1408cec837b057c18f80f3037a044209ac24f053204d208ec11d0105072e47481cb03d60e0a120c1a902e1088e0068108842f15040e7c8ed189620fc1a8853f1969065e63280aa817f029c20a8275001e2a2405f82888273001409c87fa824b002c0f1877f06c60f5c1ec820e823b0474092813307620bac469418380321f6208ec125023a04ca092c00b03c61dfc0bd411d857a232408e8ccc82370bac17488fc818b0b0c3f140a5814a) (ReplayFast.packedGroup 6 0xc1446588b30662253a02ec15f00310106189817a80670a04208402982e6006600c881a804f09441f340198006206411282cb058e1f5c4038243000a207a009c0030612206a004c9f30007000c2d0800900520014009881f00320bec00f4019800616840048029000a004c031881e8027168400480290006001404c800500ca2512004c009002600cc00c84bb07f90066013801900822d32013c009004e00ce15e801f060e0024009841b06a200b400c82c7042d0026009864700ba312c00982b10c8e0af400f800906120c1444c8b4307f90026009864719fe0af400f80130032191c019800900ce01a4182827e80cf027c54e86cd0d3203fc54088e280bb006472480418026191c625401380320af400f82b10c8e00cc00485a106c60104009805d17c61f5a02ec2bd003e191c02e806b058e020418380330b420ac415e801f00320d8c020801300ce029c323805d00d601e44f38a89187a0b1c0e24081844e101c0f88101010600940d0840080f306040c48401044e0094080835e80d716841b1803300ce0af400f82b1003201040098c310ab201ac1638647038a191c2b8856b1b5d01ae15e801f060e00cc2d0836300ce0af400f805d000600642e185e107d5019e02e82bd003e16841b186470066002400187fb00d61fe42f08491060e019c3f380790ab20e6c1c985f307761dec079878701de100c3818311064d01e611381010b82100c204802480cf150400c405d80120af400f88af00ce01741e2806b8c8e383202ec8af00ce000c02e806b01322512035c2bd003e22bc176805d0c8e0ac401985a106c60104035801300ce0b1c1928cdf00f235c46ca40798c8e103c68782550775019e15e801f00ce04f2035c35104ea005a020c2b1057a007c020806b06122262035c2bd003e0c242d083630066002415e801f008201a43e8806b124a003c055406b80820b1c3238d7080d30c243fc4041857a007c32383050469009e15e801f02e62d1200cc2bd003e0b1c158882500121f6400188410c8e00cc00c80af19fe20d4013883f06120c1c5ed8078804f0b1c00c8069015d006615e801f058e00243ec8027105a0ac44128275010e191c0538041107e006436686cb0d9e25c44b18a8319b612242e483fd032217f42ac808080330b1c020883f00121f6415e801f014e0ac441282750b420062020c2c7004e20b41b580090fb20af400f80a700660ac441282750006210432383070bc20c246848227137a01743fe87230ab204cc36781010512100c0c084010049009e3238c4b058e0af400f82b1104a002432380330b420d8c38187d9014e09d441a80271512006600c8288806709841f38033049a02da019c0850082005400f85a100d602441b180a70562021c047814d02ba00cc41280b3105900ce00180850082005400f806b056216840488363010e029c047814d02ba027420a83510a82063c46688870816279c13a80c7186e030436286cd015a0864019830912d61a640d3839f065a01da035c041002a007c130800900061684014800501d6312c47782fd012d01061308009000616840358041005200140758097189623ba020c06b011e098404580a50082067c1b08d70814b022c0478e090a6a022e05b824d00d60af400f85a101220d8c0458085014e021c158808f04c206b40a6815d01820c142fd831b0149030644c80b311d902de13085de811709841f3406b811601aa04ec89b11de02cc493409184c2053a045c2610012000c2d082bd0115023e130800900061684163808b8052053c075404184c200240018040810b168400180090ff6001401482bd003e02dc3fc83070012168400187fb000a00a415e801f016e1fe402e83090209010611d80408103076c2e7406d80ba22ba026c309009901ae183801e80d305b432385fb013a17e2033c2ed0815019617183010099018e17f801480130b2c004406187862512004c0030b420024164847100520014161801f05c604842ef40098592002202ec2f105ea013600a801e80330644098400980061684014800511de1504420400380120134161800280131684004802900c2018c00c85a1001200a402e8d6e80c70b2c001406185f2102a018c39503cd000e2d080090052000c018803d00bb0bf41808015009900ee1cd83ba8063000c2d08009005200c43fc818500621f642d08009005200c400c87e70c5a04e2018c62d000600642d080090052090c0608183031a00c4180801480631684004802900060064121818300c60632001c0030c5a294c2fc8d2101c1000e00180090b4200a400c85330121000e00c80030c5a2c4c035823106a615ac2b88d72803316840048029003200c4172804c8063006400485a100520b9c00a401980320ffc204862d026601a457d861d0c3e0eec2ca84e10045006601885a1001200a400c803a806308dc00c85a1001205ac00a804d00520bf401e401980fa00c4316810300462874238862d039a168400480290a6a006406b8182806308dc00180090c5a280c238845b00da00c402e80670ae20eec03281c103da0e74030808f1a1e059a032c62d0006280c22d805d00ce01942d9861b07a617ea033c62d00ba00c45018237040207b418a405d846e280c23880090b4200a401e805d002a018e17e804c80bb16840048029007700ec206403d8ff2003448c403b846e)) (q (ReplayFast.packedGroup 6 0x2b615f802e807b02b40d0882905fe00f2056c1a1015a20fc07c82e8815b0684056882882a70fbc5cc414f802a07d44a041338a7e0e3a056c303007902ae0998046807b00f4021c8290182022c411403d83e207e40e98043007a25040af814e8087010c18081f880b707543fc404383e207f41018031015602b4032809f011e10cc01b80ed059e054c02d8042840707e40998201802a2d2a0fec1f903ef00343fb8015026507d607c837683e307e40f880c103e9020e05b853f127a020c49d41f5813e0b0c0e9894082bb01f4099406b818217bc4e7806b0425039e075815d0045034e1a480e701ca034a0f8c1e5013e01f41618301118d07960f28d88813b02dc04e41e58182079207ac16901e903de07b81a483db04f416d41a782b60544075802281e303c40d3415780ca096c02f815683cf019415782a117e1077609e81db82da0d7c0b4807083a7062407c85fa822303cc0de8111004a081416f41b9827a05aa0d4c15906bd06960ac816c807706242fe4037811e00ec032843701da00da0c2c0eb02ba01c4011815b06bd05ee09485f88087010c2e0415d82ba05ea031c5f90bf631141f7806282ff04bc11a417b81e20b720b9c93b0a7a23aa0abc037034504d60c1808f155501660478059001500ee04781a4806f07d406e4013961605ea007c415001e2932008c3d700060c5c0018011013200ec01b8013013d04ce060809e802302340018941030a1204055803f002202f6184809e8077023400189410076027c05e8309030902f6001808d128200ec04f8307022d00ee0018011007605cc721403b806e099c00883d7011a0a7c2df8157044d00de15c800300dd00461eb854f0716153c1eb800319da16bc0e982b90b62000c41e8011026606e401d80cb016d00460c285af0212074c15d82b9000620f41528897090612040ed85b10b66153c008817f046608b416f82908023168408180a1000604d40a28011006e032c49180c705b21c6c4b58973076d00de0d485d911d6061c23c803702da113409e80bd115e09ec61a41db811a000c4a041d3811a000c4a081d30a9e0f5c0018ced00fa0c2c0c241d38a9e16bc1eb83bb0626042400185a102060034463415982b205340114173853e099c1354157835a0fa207ac13902d900ee133803b03a60ee40ab8d1101ea051419a82a902e6076c008403b811a00ec0018291128100ee1eb81850076023400181cc83b70b5c13381d30a9e34441ac85be83a70f5c04683bb09060b8400583e903c507361ef8940839722bc176809e83932dfc1ce41c78c820cfa0e2c003122e0dac0e282c502c907161c881910ab207744f341c194be07920dec04f022106c626380bd03ed06be02780dc834f04440fe82de834b019421941a380be019421841a18a6a05c20cfc51f1379063e29880ce831b00fc0d8816c831704d40b5410d826a008a07dc0fb06ad015607d80548033043400c411182220062087c10f0031054e0a98018831309c400c4185863e00620a8c1510031013e027801882b7056c00c418389760062079c0f3003103c6078801882ff18040c541738c0213aa01fc61b007d05b630f803e82d7187401f4169853600fa0b3c24f007d057e11f803e82bb0d1c01f4159867a00fa0a6c33b007d051e26f803e827f138c01f413d866e00fa09cc339007d04d62ca803e826706bc01f41318c6a00fa097c627007d04ae315803e8253189401f41258c6200fa03bcb7700ed014e00a80528243178413240d18bda034203ac00300e904761368318823700544fc41198636052a08bc003182d0006160800080fb005403e411586c600c601888bc82172d8c08b8386820f23ac00188e8820b1f3400187c882071fdc00187f48203236400188d681830be417d801905ca030207fc17f041103e6129803e81df0c1c04f401d85f2027a00dc01b003a0e343d440eb81d600fa018c91706a2001401f837b0c4a00c2075c1e114610396149803e81c30ecc1dc835480fb26e407082bb013200fc03e8b4a81c30aec07088af1282071c46340e192820aec17588c681bf0d0445740dd822a006206dc51b1a121c8c38f866d0e7604fc1d2834e81af050c050810b0a420d9c34a873901be332c1a740d18abe074a065c30d06420042062c019018305cc45740b791f202d60018d74816712ac00c40b189520062057c28708850026183830905e2002400c40ad800602346bc40ab8006168413380991a19004e001808d12820bc4457830705fa004c0de88c6814b0c84197409f803e21ea04ecb9b0091026600288c6812f20f4048c0030091023e05a8018811720f4042c2c300030aac15e80011052060c01f408384920f9a040c307128101e61e5801880cf14c426840639ac20062019c40f00660b4a030c8f90091017e0588018807f017c43f80611286000c49f853d1286000c49f88ef007e0b2c29f8840807f017c03388cb0bde018c147803f0599019e4a182c900ce1fea01fc943000624fc02f887f05ca0bec459803f003100b617c802c80d7101c00c4069934a0062016c305005a0062033c5ef0c7a08ba031c94300c6210415a889a80cb09dc00c406380ca018c033805f155a21fa033c05f10fe0be4032c94300c6006444d805f10fe01845a089a51286019446582b701d501962f782c90ff615041df40639136017c43f82fb05de) (ReplayFast.packedGroup 6 0x32d403440218042008e08a891680430004002807b0156008404f8023000632d416481031862014a011c001000a01ec006c00d1275008604f80210002001403d8019809200363208058800f046c4574001815a14fc003803100460034000807f002a274c17b80de8003001c0118031002a24ec09882270002245c0218023011e001c01880c3018202c408b40018062008c00a893b000e04c4113800d00020064021c04306bd006620d813100ee089c2f7815906b6013c06880b301820064241811681a305640278227002a0a2c07f89d28187001c018813100ee089c0ac814d009e0f3c2ab820c818305641ad81ae816705640a6835b009e0f3c07080dc815b001c01f8023813e0034184800d0062001c17888af13f2069c092802281530ac4159406b801224ea011c13d06be098c073400d8062003400a8941004600c40bf8200804700fc003400d801a008c00380c90181018e163883e804700c4003812b04fd00360038063001a21f401189190002124c00380ad1282034c41f854111da0ac4019c7f90fa2226400780c280470b244a0400d801a00c40038063000206840b8812b00d600cc15680228067245c001817b07620fbc2fd803301f5008e095802300d720f4001817b07de011c01985fa8047124c2988022806712040c6402384ba04ac048804902060e441fe8033004602a41b4818703022b5410883d901f5008e035812b023a008c0d2400d801a05c2021c15102b6010a031c0070002027c05680b300c6250448c80e505921fe42a08c310f59030e381892480c700c403140b3800e02b401880b30183034c41f40b3881e00e42fd82c7138902b6092812b128102ae4a080031279026e2f786670bf5020616289da806305c429a8007006200fe15c808a806314d404f803f013600fc41e8007024a000c07b8030807f001c01f82c70102027a01fc001000e003401f812b013e0644156802f0153027c2d08003067e041c05d81c500e6059448b89fd186500fe01f802e80e7027c1f2816513cd00fe04f800307ca01d413a85a1020604140808003025606440438165122e279c36286cd151225ac4b8892304e62e1c0358023007e05b42bf8311027a056414a8297115e01cc0d580c301a20e62035c12b029a062a02cc5f90bf602cc6f64043821a05aa010c08100060082006c00d000e0b24721403182d604f40e5402f8a620122006c2c5000f07e400682ff000d00760e181e8801b00bc0fc801d0086003402c803080870a140da82c103b100760fc801d000d008e0978147027e37b408e8022800f00bc00381d7032604bc11a8192800f07e400380c110fa00544a0400783f2010c006803101aa00bc18180070211010e0fc802f008602b43fc404383f200bc035837e805f00bc02140478762054a01cc5f9043a17ea017c047005e07e4060800d013e00c429f80f900720bfc00a80a8808f011c08782ff005e02ac29f803981f217ec2fc80b3030637b401c410f829e02aa07cc129025e24ea044c5f90bf602cc044402f808600bc064c94100062c6a017c0c9060600bc07c80c8821300a410940f98602003401880c1013e03ae0478050805f03ac3fc80c9005e0b0c4a040f381e633b2075c0c9060203040a7809e8177225c0018894807b02ec06e40338f9a248c04f8897001e245a000c033007a00040b380eb02d602342fd82810bf2153c1ee40f7982a17e462283dc80670004019803c81eb0a0c49140eb800200f4075813d115e0bcc019c167006503ae0b3807880df097402f403d800201bc01e80d3858e250203fc13d052101be037800100fe059c0b6408585e2027a03fc001007a01bc0b4812702ce0ae405e805e80df000409e88af007a06d403782f107c6027a037c13d00d9017e02e835e807b00f402f8941061600f402f894100020a440b3813d01d605140ed405f80020af4000816700be20fc2a083e711d9017e05e803c80af0b243ec405384f2018201ec00102ce017401e805f00ca014c04780dd079203b419482a104fa015a02fc03d0002014c02f883d0a6a07340b381ed037206dc1fd405f800604cc0424053807a027c040800300fe027c183803d800201740b3803d00de000402e803700a60b44032800100ba059c12d805f02ae068c194810f072e034a029c00100ba01940b3824b06920ca40b4807103ce06a201ec001007a03940298015054a225a072c94105622262037c13906be03d4038403d81f200040b3803d002a04244a08077115e09ec2f2815d00de03940b380f680df00f400a806e82bb0004491805d02ce067418881da80ef04f40c2403d81f2000402e816706a2027c043803d115e014c41f89411232150405388ed153a1c0c36286cd124a25ac34c80c7064629e403b4053813e000402e805281ef0c3407b40f981f2053e00a807d0fed03e6000805d01f21fe43fb803d00d903e604f800100ba0b244a0800100a72d1401ec16703b9001e1538052800300040fa80068003053c07c81f9007a06d4060809f000205d20a7c1f9007a06d40a780c1013e00541f2414f851e03e400381f903ca027c0a7830300a7023c02940f983f200f4165894106020572003c03d000e07e4018800d03aa0b2c0da80c103b1001e0fc8007006203e4006830100b5001e07c81f9000e00f207cc0f903f101ae18182bf00d503e60ae81f70061))) (q (q (ReplayFast.packedGroup 6 0x3401981b50022046c16840118fee000400281f90056017400688af064a09ec01a80390022045c01b829f0696032c07a4035803a00d40424039800200140fc800d044e0e0401bc0b7006500d6005838f0a7e00ce015800d140220f4000800503f20ae404f82f1003b000400281f900560074019825100f20392019c3e512820234041401d80b60034000800503f200dc053802b00ba0a3c00e8251058e00d42a08a9d0d8a1c9401f88ed006608ec3818489069230bc4924035807220fa00ec001000a07e400e802b801a00ac02680350056225c05e80418002001415281f8806b00ac006804d006900f60078278806b00ac05e87f7014200d4015803d000200140fc800d0082011402382670022045c024829f014a248c16c80c70e361c8c392866d0ee60364263813706950126022803d005600d402080b5008f1fdc00085d5093617842f7800b000a07e41c781210be6248c3bd87870a7a23ac186804f03f60b742bc833307ae05140244045807a00ac01a87f70082028400085d50936178400281f9008e01dc10d85f312461dec3c287870d4a14e429e804511d60c340dd804f05ba02bc024404f8a720a3c0df40498622009455d82a10245011e01e802b006a1fdc0208001000a07e40068047044e0e0405b8034808f028400085d5093617842f7800b000a07e4006838f024217cc491877b0f0a1e1c35285390a7a23ac1868045008e0ea426283cd02fa06cc263807112e62aea023c30d06920ca414e82a100e20f02022c001000a07e4006813702aa0514038833303c20b7410680e9008a03f2020c0010bde00140fc800d0ab215846a38077044e15041c088ea806b00ac006804d000200140fc883d06120162015c001000a07e4006803d008200ac12882b111320704207831b021500ae4a08897047a00ac1988035028a0d7c1fb81ff03d605ba020c00d000200140fc8041036a0a3c02380030105011e57380368083000400281f9001a010402482c7107e011c18d81c080930034000800503f2250408c80a28083000400281f900820b1c61e883e8083000400281f907a2250201ec8af05ee000400281f9001a2b2401bc09f002a00a64a0823d081e07ac2fd4013809e00f2005c00100d2002c01b809f001a0194037400b80de0a440058029001a01d404f80151276089c029801103e5002e0378291001a01d404f801500de168401480ed0bde0104006800b085e066c0f1837100260de4107826300a9004e006801280530034014809f002a23ac024853b02e1010602089d280ef09441ea402980de0bc44578075001a00a203ac30900df0e1418e8940806f017401b4069800a07e2032c029168901260eb804880a7014c1338227078e002c0a281630336077c104820b07260152024c09700020124048809880930124034809107c6027c032830900a5019604f8267001a041c299830900ca01bc02e82f1115e06b401281bd022603ca034c049012202344a0402f8002006c01685e1005e025c04588330fb21584034809e805f00bc0008005058e07e2034c0a7033e0eba017c001000a07e401780598572027a017c91700361fdc1f2802d02ca00042f08275005e26f4684851d130500be28f851b075d00b600d8001000a07e4006802d012e20f4045883f10661f6404f863d0072050c0cb8c39017220d2016c001000a07e41638cdd128200bc000800503f21904006823480370004002808103f100360068001000a07e400d802d0b420b1c04e402787c607e200dc02d000200140fc8027060a006a02bc30d019d006e0168001003600140fc82bd01dd00b666e85310019009e15e809e8037000400281f90036009c016403f84a201e2016c001000a07e400d801d8062250200dc001000a07e400e82bd000200140fc801d0036023c1528d19083600342d089410cce04d449182bb013617fc3fb80e301262f6c18888af1a220d7467683db01b9007600d8001071200140fc801d005a06d4625863d039d00b600d8001000a07e400e8c4b058e18f441f401d813e006c20d802d1281006e000800503f2003400d853f007d006e02b8001000a07e4006853f003a006c021c2c71065006e000800500ae003400e853f03f2006c16380a91049006e04f8057014e0004002800d0a62007429f80d5032207e42b2828f13ce1b1436686cb151225ac3c3869912e21cfc388801b04e60d940e582d500b2131c02182c71069010e0dd845b0885007600685310a7e000406a809f03220e24002856511b21f3448b816507ca01cc05f86c50d9a1b2c364892312d61e1c34c89710e7e258c38881bb04e6010c291836706de016400e80690b5a0fb427981c880b3021c02c80750b460fe4304860f0bce0cac196811e80eb2e1c2d684fb0b0a16040a4819480d315fc303812d03dd00762678239048a16944ee801d074607442a64059848a16ac2d284fb0276033202bc00d000200140fc80590a7e015c41e405980020014511405384ce017403283c680871e1c4b5819903621b1a006c00d008624ec0008005057a01ea021c04300062d22021c00d0002001403d800307c500c60c4814a801b027c182809f060e0032010c93b038e245a006c00d004202ec0008005056201ea006c001000a01ec00680aa804302ac04f8001000a01ec0188021031202340bb40318002001405580751276) (ReplayFast.packedGroup 4 0x4e04f8095001a0142007c00f0023106c017800a801f003403e809f00122d2a005c00f0016245c000800503f2010c005800f122e14fc08a400f800200140fc800f05920034000800503f2003c0b08011002e006c4a0807d013e01ac29f8012803708f40c4803b0222028a00bc00d001e01f404f8309001a0004002802903f1004e00d800e80230034007807d115e027c1f08001000a07e4018800d001e01f4564809e801f0004005800503f200340158011002a094415882c7003a004c244800f004a14fc00b40258002002c002801103f20944006802b05620b1c00a801d00261224007801f000614fc0828103007a0182007c00d002a007c41280910fb21e7400788350a7a02e2009c05d004e004c012402780ba00cc02f401d802201b400e4011800200140fc802b00ba003400883e5112e009c198853f00ee09a2019c0f100e1009e4578011112e007402080848023000400281f9002201dc29f800d00560004005800503f2009c01980110236027c3fb80a700ee0a3c01a86c50e3601cc28f89d912460c340c74035800200140fc801100ee14c4019800d00560004013811b013e09d400e85d5051e178402b825e8067000400281f90022099c0b94027803a22bc0428027000200140fc80110a7e01da013c001000a009a008c28f0056)) (q (ReplayFast.packedGroup 3 0x3400a853507c500160008069000a002c29f80088017003400180210c7a0222004c00503ae0062002c00500ce02aa002c009000a027c00680ea8013000c003c00b004614fc017400585e2003406240038836002c00181a10059000e0028011001a005400f80030a7e05e2002c001000a231c00787f70016000400380a10922050c025892311b2004454788eb003a1684008800b151e028400b8143092200042f085350376035c2ae80da800f006c00580110922225c00e8009013e0904003801d0012004a00ecb4b0021006e50982a5013d005e00580010bc2159c1b689bc800f001c12386d2800f003400083b5000d) (ReplayFast.packedGroup 2 0x6001c004809f000201a4006800b001e004400283090191003e0008069001a003c008c63d189a103c1dd800100d200341d884b714f9003e0008069000a0c24031400b82e20004034800b000614c4010400b828200260b8800100d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294978 : (runProg 6 (evenMask 217) (s2294978,get4 s2294978 0) p2294978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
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
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3962,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1108,Z2052,Z3211⟩,⟨⟨(R u71 Z363 71),Z4034,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1253 57),(R u101 Z2304 101),Z3385⟩,⟨⟨Z680,Z4125,Z680,Z680⟩,(R u30 Z1515 30),Z2469,Z3645⟩,⟨Z864,Z1799,Z2808,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1148 7),Z2126,(R Z3262 u123 123)⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,(R u92 Z1375 92),Z2356,Z3446⟩,⟨⟨(R u7 Z723 7),Z4143,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1564,(R u50 Z2560 50),Z3713⟩,⟨(R (R Z914 u66 66) u114 114),(R Z1869 u116 116),Z2859,Z3901⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3998,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1196,Z2201,Z3305⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R u92 Z1435 92),Z2377,Z3545⟩,⟨⟨Z770,(R Z4165 u60 60),Z770,Z770⟩,Z1591,(R u52 (R u50 Z2663 50) 52),Z3763⟩,⟨(R u52 Z986 52),(R u37 Z1907 37),(R Z2911 u116 116),Z3923⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4016,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1221,Z2260,Z3328⟩,⟨⟨(R u92 Z580 92),Z4105,(R u92 Z580 92),(R u92 Z580 92)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2424,Z3595⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),(R u50 Z2764 50),Z3824⟩,⟨Z1051,(R u37 (R u7 Z1973 7) 37),(R u57 Z3106 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1123 u94 94),Z2056,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4039,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1312 u28 28) u58 58),Z2329,Z3395⟩,⟨⟨Z693,Z4129,Z693,Z693⟩,(R u30 Z1519 30),Z2483,Z3663⟩,⟨Z875,Z1818,Z2821,Z3881⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R u71 Z1167 71),(R (R Z2141 u44 44) u58 58),Z3293⟩,⟨⟨Z458,Z4058,Z458,Z458⟩,(R u92 Z1423 92),Z2362,Z3486⟩,⟨⟨(R u71 Z740 71),Z4148,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1569,(R Z2620 u49 49),Z3719⟩,⟨Z926,(R u37 Z1876 37),Z2875,Z3905⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4002,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1200,(R (R Z2220 u105 105) u123 123),Z3309⟩,⟨⟨Z509,Z4077,Z509,Z509⟩,(R u92 Z1439 92),Z2385,Z3566⟩,⟨Z776,Z1597,(R u37 Z2710 37),Z3778⟩,⟨(R u92 Z1010 92),Z1931,(R u57 Z2924 57),Z3931⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4020,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1225,Z2264,Z3337⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,(R u30 Z1503 30),Z2433,Z3603⟩,⟨Z809,Z1723,(R u50 Z2771 50),Z3830⟩,⟨Z1060,(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1128 u94 94),Z2060,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4043,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1355,Z2341,Z3427⟩,⟨⟨(R Z702 u94 94),Z4133,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1553,Z2487,Z3672⟩,⟨(R u50 Z882 50),(R Z1840 u44 44),Z2837,Z3885⟩⟩,⟨⟨⟨Z155,Z3989,Z155,Z155⟩,(R u71 Z1174 71),(R Z2165 u105 105),Z3297⟩,⟨⟨Z479,Z4063,Z479,Z479⟩,(R u92 Z1427 92),Z2369,Z3506⟩,⟨⟨(R u71 Z748 71),Z4152,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1580,(R u52 (R u50 Z2648 50) 52),Z3746⟩,⟨Z964,(R u101 Z1891 101),Z2888,Z3910⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,Z1209,Z2251,Z3317⟩,⟨⟨(R Z541 u73 73),Z4087,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u92 Z1444 92),Z2408,Z3572⟩,⟨Z787,Z1606,(R u113 (R u101 Z2732 101) 113),Z3784⟩,⟨Z1030,(R u101 Z1936 101),(R u57 Z3010 57),Z3935⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4025,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1230,Z2269,Z3352⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,(R u30 Z1507 30),Z2439,Z3614⟩,⟨(R u1 Z817 1),Z1749,Z2793,Z3841⟩,⟨(R Z1075 u69 69),Z2025,(R u30 Z3178 30),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),(R u57 Z2074 57),Z3257⟩,⟨⟨Z444,Z4048,Z444,Z444⟩,(R Z1365 u28 28),Z2345,Z3437⟩,⟨⟨(R u7 Z710 7),Z4138,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1559,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3696⟩,⟨Z892,(R Z1865 u116 116),Z2850,Z3897⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,Z1186,Z2170,Z3301⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4068,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u92 Z1431 92),Z2373,Z3522⟩,⟨⟨Z764,Z4161,Z764,Z764⟩,Z1586,(R u52 Z2654 52),Z3759⟩,⟨Z973,(R u101 Z1901 101),(R Z2907 u116 116),Z3919⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4012,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1215,Z2255,Z3322⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4097 u60 60),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1487,Z2414,Z3579⟩,⟨Z797,(R u92 Z1637 92),Z2753,Z3806⟩,⟨(R Z1044 u5 5),(R u101 Z1940 101),(R u57 Z3014 57),Z3940⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4030,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1245 57),Z2273,Z3375⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4118,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1511 30),(R Z2459 u64 64),Z3618⟩,⟨(R u113 (R u65 Z847 65) 113),Z1773,(R Z2800 u114 114),Z3868⟩,⟨(R u30 Z1091 30),Z2031,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3963,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1109,Z2053,Z3225⟩,⟨⟨(R u71 Z365 71),Z4035,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1254 57),(R u101 Z2311 101),Z3386⟩,⟨⟨Z682,(R Z4126 u60 60),Z682,Z682⟩,(R u30 Z1516 30),Z2472,Z3651⟩,⟨Z866,(R Z1813 u97 97),Z2811,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3981,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1149 7),Z2135,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,(R (R Z1393 u89 89) u123 123),Z2358,Z3452⟩,⟨⟨(R u71 Z733 71),(R Z4144 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1565,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3715⟩,⟨Z917,(R Z1870 u116 116),(R u52 Z2865 52),Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1197,(R (R Z2217 u105 105) u123 123),Z3306⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,(R u92 Z1436 92),Z2379,Z3550⟩,⟨⟨Z771,(R Z4166 u60 60),Z771,Z771⟩,Z1592,(R u52 Z2666 52),Z3764⟩,⟨(R u52 Z989 52),(R u37 Z1908 37),(R u57 Z2919 57),Z3924⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4017,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1222,Z2261,Z3331⟩,⟨⟨(R u92 Z588 92),Z4106,(R u92 Z588 92),(R u92 Z588 92)⟩,(R (R Z1499 u89 89) u125 125),Z2427,Z3596⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R u50 Z2765 50),Z3825⟩,⟨Z1054,(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3968,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1124 u94 94),Z2057,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4040,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1328 92),Z2330,Z3397⟩,⟨⟨Z696,Z4130,Z696,Z696⟩,(R u30 Z1520 30),Z2484,Z3665⟩,⟨(R u50 Z877 50),Z1819,Z2824,Z3882⟩⟩,⟨⟨⟨Z152,Z3985,Z152,Z152⟩,(R u71 Z1169 71),(R Z2142 u58 58),Z3294⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R u92 Z1424 92),Z2365,Z3495⟩,⟨⟨(R u71 Z742 71),Z4149,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1571,(R u113 Z2632 113),Z3722⟩,⟨Z935,(R u37 Z1883 37),(R u52 Z2878 52),Z3906⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4003,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1201,(R Z2221 u123 123),Z3310⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,(R u92 Z1440 92),Z2388,Z3568⟩,⟨Z777,Z1598,(R u37 Z2716 37),Z3780⟩,⟨(R Z1019 u116 116),(R u101 Z1932 101),(R u57 Z2925 57),Z3932⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4022,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1226,Z2265,Z3338⟩,⟨⟨(R Z620 u5 5),(R Z4111 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1504 30),Z2434,Z3604⟩,⟨Z810,(R u50 Z1726 50),Z2781,Z3833⟩,⟨Z1064,(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2061,Z3245⟩,⟨⟨(R u1 Z398 1),Z4045,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1362 u28 28),Z2342,Z3432⟩,⟨⟨(R Z703 u94 94),Z4135,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1554,(R u121 (R u113 Z2525 113) 121),Z3675⟩,⟨(R u50 Z884 50),Z1849,Z2839,Z3886⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,(R u71 Z1175 71),(R (R Z2166 u105 105) u122 122),Z3298⟩,⟨⟨Z482,Z4064,Z482,Z482⟩,(R u92 Z1428 92),Z2370,Z3510⟩,⟨⟨(R u71 Z749 71),Z4158,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1581,(R u52 (R u50 Z2650 50) 52),Z3753⟩,⟨Z966,(R u101 Z1892 101),Z2889,Z3913⟩⟩,⟨⟨⟨Z293,Z4008,Z293,Z293⟩,Z1210,Z2252,Z3318⟩,⟨⟨(R Z545 u73 73),Z4089,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u92 Z1445 92),Z2409,Z3574⟩,⟨Z788,(R u30 Z1608 30),(R u101 Z2736 101),Z3801⟩,⟨Z1032,(R u101 Z1937 101),(R u57 Z3011 57),Z3936⟩⟩,⟨⟨⟨Z334,Z4026,Z334,Z334⟩,Z1234,Z2270,Z3353⟩,⟨⟨Z635,Z4115,Z635,Z635⟩,(R u30 Z1508 30),Z2444,Z3615⟩,⟨(R u1 Z823 1),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2794,Z3854⟩,⟨Z1076,Z2026,(R (R Z3179 u58 58) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3977 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1143 7),Z2117,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z450,Z4049,Z450,Z450⟩,(R Z1366 u28 28),Z2348,Z3439⟩,⟨⟨(R u7 Z713 7),Z4139,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1560,(R u52 (R u50 Z2553 50) 52),Z3707⟩,⟨Z895,Z1866,Z2855,Z3898⟩⟩,⟨⟨⟨Z185,Z3995,Z185,Z185⟩,Z1187,(R Z2191 u44 44),Z3302⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4069,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u92 Z1432 92),Z2374,Z3524⟩,⟨⟨Z765,(R Z4162 u60 60),Z765,Z765⟩,Z1588,(R u52 Z2657 52),Z3760⟩,⟨Z976,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2908 u116 116),Z3920⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4013,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1217,Z2257,Z3324⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4099,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2415,Z3589⟩,⟨Z798,(R u92 Z1638 92),(R u50 Z2754 50),Z3820⟩,⟨(R Z1046 u5 5),(R u101 Z1941 101),(R u57 Z3015 57),Z3941⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4031 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1248 57),Z2275,Z3380⟩,⟨⟨Z652,Z4119,Z652,Z652⟩,(R u30 Z1512 30),(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨(R u65 Z849 65),Z1787,(R Z2802 u114 114),Z3873⟩,⟨Z1099,Z2034,(R (R (R Z3207 u94 94) u122 122) u125 125),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3964,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1112,Z2054,Z3230⟩,⟨⟨(R u71 Z366 71),Z4036,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1288,(R u101 Z2317 101),Z3388⟩,⟨⟨Z685,(R Z4127 u60 60),Z685,Z685⟩,(R u30 Z1517 30),Z2479,Z3654⟩,⟨(R u50 Z871 50),(R Z1814 u97 97),Z2815,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1151,(R (R Z2138 u44 44) u58 58),Z3291⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R u92 Z1421 92),Z2359,Z3458⟩,⟨⟨(R u71 Z736 71),Z4145,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1566,Z2594,Z3716⟩,⟨Z919,(R u37 Z1873 37),(R u52 Z2866 52),Z3903⟩⟩,⟨⟨⟨Z247,Z4000,Z247,Z247⟩,Z1198,(R Z2218 u105 105),Z3307⟩,⟨⟨Z500,Z4075,Z500,Z500⟩,(R u92 Z1437 92),Z2380,Z3563⟩,⟨⟨Z774,Z4167,Z774,Z774⟩,Z1594,Z2700,Z3775⟩,⟨(R Z991 u28 28),(R u37 Z1909 37),(R u57 Z2921 57),Z3926⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1223,Z2262,Z3333⟩,⟨⟨(R u92 Z591 92),Z4107,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1501 30),Z2430,Z3599⟩,⟨Z805,(R u37 (R u1 Z1677 1) 37),(R u50 Z2766 50),Z3827⟩,⟨Z1056,(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1126 u94 94),Z2058,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4041,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2333,Z3424⟩,⟨⟨(R Z699 u94 94),Z4131,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1524 30),Z2485,Z3666⟩,⟨Z878,(R u52 Z1824 52),Z2829,Z3883⟩⟩,⟨⟨⟨Z153,Z3987,Z153,Z153⟩,(R u71 Z1171 71),(R (R Z2143 u44 44) u58 58),Z3295⟩,⟨⟨Z460,Z4061,Z460,Z460⟩,(R u92 Z1425 92),Z2367,Z3500⟩,⟨⟨(R u71 Z745 71),(R Z4150 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1572,(R u113 Z2633 113),Z3724⟩,⟨Z940,(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64),Z3908⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4005,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1202,(R (R Z2222 u105 105) u123 123),Z3314⟩,⟨⟨Z519,Z4079,Z519,Z519⟩,(R u92 Z1441 92),Z2389,Z3569⟩,⟨Z778,Z1600,(R Z2722 u49 49),Z3782⟩,⟨Z1023,(R u101 Z1933 101),(R u57 Z2928 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4023,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1227,Z2266,Z3339⟩,⟨⟨(R Z621 u5 5),Z4112,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1505 30),Z2435,Z3610⟩,⟨Z811,(R u50 Z1729 50),Z2783,Z3835⟩,⟨Z1067,Z2011,(R u57 Z3123 57),Z3951⟩⟩⟩,⟨⟨⟨⟨Z61,Z3973,Z61,Z61⟩,(R u7 Z1135 7),(R u57 Z2067 57),Z3246⟩,⟨⟨Z440,Z4046,Z440,Z440⟩,(R Z1363 u28 28),Z2343,Z3433⟩,⟨⟨(R Z704 u94 94),Z4136,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1557,(R u121 (R u113 Z2529 113) 121),Z3689⟩,⟨Z885,Z1853,Z2841,Z3895⟩⟩,⟨⟨⟨Z159,Z3991,Z159,Z159⟩,Z1182,(R (R Z2167 u105 105) u122 122),Z3299⟩,⟨⟨Z485,Z4065,Z485,Z485⟩,(R u92 Z1429 92),Z2371,Z3519⟩,⟨⟨(R u71 Z751 71),(R Z4159 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1582,(R u52 (R u50 Z2651 50) 52),Z3756⟩,⟨Z970,(R u101 Z1895 101),Z2899,Z3915⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4009,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1212,Z2253,Z3319⟩,⟨⟨Z546,Z4093,Z546,Z546⟩,Z1447,Z2411,Z3575⟩,⟨Z794,(R u30 Z1609 30),(R u101 Z2742 101),Z3803⟩,⟨Z1038,(R u101 Z1938 101),(R u57 Z3012 57),Z3938⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4027,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1239 57),Z2271,Z3359⟩,⟨⟨Z641,Z4116,Z641,Z641⟩,(R u30 Z1509 30),(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨(R Z833 u49 49),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2795,Z3861⟩,⟨(R u30 Z1087 30),Z2028,Z3198,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1145 7),Z2122,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z451,Z4050,Z451,Z451⟩,(R u92 Z1372 92),Z2353,Z3443⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1562,(R u52 (R u50 Z2554 50) 52),Z3708⟩,⟨Z901,(R Z1867 u116 116),Z2856,Z3899⟩⟩,⟨⟨⟨Z186,(R Z3996 u60 60),Z186,Z186⟩,Z1191,(R Z2193 u44 44),Z3303⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,(R u92 Z1433 92),Z2375,Z3528⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,Z1589,(R u52 (R u50 Z2659 50) 52),Z3761⟩,⟨(R u52 Z977 52),Z1905,Z2909,Z3921⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4014 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1219,Z2258,Z3325⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4101,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2418,Z3591⟩,⟨Z799,(R u92 Z1651 92),(R u50 Z2758 50),Z3821⟩,⟨(R Z1047 u5 5),(R u37 (R u7 Z1962 7) 37),(R u92 Z3097 92),Z3942⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4032,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1250 57),(R u37 Z2278 37),Z3382⟩,⟨⟨Z674,Z4123,Z674,Z674⟩,(R u30 Z1513 30),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨(R u113 (R u65 Z853 65) 113),Z1788,(R Z2804 u114 114),Z3874⟩,⟨Z1105,Z2048,(R (R Z3208 u94 94) u125 125),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3965,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1121,Z2055,Z3231⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1293 30),(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨⟨Z689,Z4128,Z689,Z689⟩,(R u30 Z1518 30),Z2482,Z3661⟩,⟨(R u50 Z873 50),(R Z1817 u97 97),Z2817,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1163 71),(R (R Z2140 u44 44) u58 58),Z3292⟩,⟨⟨Z456,Z4057,Z456,Z456⟩,(R u92 Z1422 92),Z2361,Z3469⟩,⟨⟨(R u71 Z739 71),Z4146,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1568,(R u52 Z2604 52),Z3718⟩,⟨Z922,(R u37 Z1874 37),Z2869,Z3904⟩⟩,⟨⟨⟨Z258,Z4001,Z258,Z258⟩,Z1199,(R (R Z2219 u105 105) u123 123),Z3308⟩,⟨⟨Z503,(R Z4076 u60 60),Z503,Z503⟩,(R u92 Z1438 92),Z2382,Z3564⟩,⟨Z775,Z1595,(R u37 Z2703 37),Z3776⟩,⟨(R u92 Z1004 92),(R u37 Z1910 37),(R u57 Z2922 57),Z3930⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1224,Z2263,Z3335⟩,⟨⟨Z594,Z4109,Z594,Z594⟩,(R u30 Z1502 30),Z2432,Z3602⟩,⟨Z807,Z1712,(R u50 Z2770 50),Z3829⟩,⟨Z1058,(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1127 u94 94),Z2059,(R Z3235 u64 64)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,Z1341,Z2340,Z3425⟩,⟨⟨(R Z701 u94 94),Z4132,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1525 30),Z2486,Z3670⟩,⟨(R u50 Z879 50),Z1831,Z2834,Z3884⟩⟩,⟨⟨⟨Z154,Z3988,Z154,Z154⟩,(R u71 Z1172 71),(R (R Z2164 u105 105) u122 122),Z3296⟩,⟨⟨Z478,(R Z4062 u60 60),Z478,Z478⟩,(R u92 Z1426 92),Z2368,Z3505⟩,⟨⟨(R u71 Z746 71),Z4151,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1574,(R (R Z2645 u116 116) u123 123),Z3735⟩,⟨Z950,(R u101 Z1889 101),Z2887,Z3909⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,Z1205,Z2250,Z3315⟩,⟨⟨(R Z540 u73 73),Z4085,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u92 Z1442 92),Z2392,Z3570⟩,⟨Z782,Z1604,(R u101 Z2729 101),Z3783⟩,⟨Z1024,(R u101 Z1934 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4024,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1228,Z2268,Z3351⟩,⟨⟨(R Z625 u5 5),Z4113,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1506 30),Z2437,Z3613⟩,⟨(R u1 Z814 1),(R u50 Z1732 50),Z2788,Z3837⟩,⟨(R Z1072 u69 69),Z2022,Z3158,Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,(R u7 Z1137 7),(R u57 Z2070 57),Z3247⟩,⟨⟨Z443,(R Z4047 u60 60),Z443,Z443⟩,(R Z1364 u28 28),Z2344,Z3434⟩,⟨⟨Z705,(R Z4137 u60 60),Z705,Z705⟩,Z1558,(R u121 (R u113 Z2532 113) 121),Z3690⟩,⟨Z891,Z1857,Z2843,Z3896⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,Z1184,(R (R Z2168 u105 105) u122 122),Z3300⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4067,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u92 Z1430 92),Z2372,Z3521⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,Z1583,(R u52 Z2653 52),Z3758⟩,⟨Z971,(R u101 Z1896 101),(R Z2906 u116 116),Z3916⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4010,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1213,Z2254,Z3321⟩,⟨⟨Z548,Z4095,Z548,Z548⟩,Z1473,Z2412,Z3578⟩,⟨Z796,(R (R Z1631 u28 28) u64 64),(R u113 (R u101 Z2745 101) 113),Z3805⟩,⟨Z1041,(R u101 Z1939 101),(R u57 Z3013 57),Z3939⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4029,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1244 57),Z2272,Z3372⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4117,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u30 Z1510 30),(R (R Z2458 u44 44) u64 64),Z3617⟩,⟨(R u65 Z843 65),Z1765,Z2799,Z3866⟩,⟨(R u30 Z1090 30),Z2029,(R (R Z3205 u122 122) u125 125),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1146 7),Z2124,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R u92 Z1373 92),Z2354,Z3445⟩,⟨⟨(R u7 Z722 7),Z4142,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1563,(R u52 (R u50 Z2557 50) 52),Z3710⟩,⟨(R (R Z913 u66 66) u114 114),(R Z1868 u116 116),Z2858,Z3900⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,Z1193,(R Z2194 u44 44),Z3304⟩,⟨⟨Z494,Z4071,Z494,Z494⟩,(R u92 Z1434 92),Z2376,Z3540⟩,⟨⟨Z769,Z4164,Z769,Z769⟩,Z1590,(R u52 (R u50 Z2660 50) 52),Z3762⟩,⟨Z982,(R u37 Z1906 37),(R Z2910 u116 116),Z3922⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4015,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1220,Z2259,Z3327⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4103,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1497 u94 94) u125 125),Z2420,Z3593⟩,⟨Z800,(R Z1656 u94 94),(R u50 Z2760 50),Z3823⟩,⟨Z1050,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3943⟩⟩,⟨⟨⟨Z360,Z4033,Z360,Z360⟩,(R u57 Z1251 57),Z2299,Z3384⟩,⟨⟨Z679,Z4124,Z679,Z679⟩,(R u30 Z1514 30),Z2464,Z3644⟩,⟨(R u113 (R u65 Z856 65) 113),Z1791,Z2806,Z3875⟩,⟨Z1106,Z2049,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294978 ok2294978)
