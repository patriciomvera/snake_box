import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1453877 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (lf 8412526040113556504708) (lf 53331750363153) (lf 132507057873069)) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 48933972287513) (lf 974931)) (node (lf 119307817394327) (lf 139100906021045) (lf 8523603999) (lf 1720444884832141422)) (node (lf 35736342749209) (lf 1026932878649892996) (lf 1892455) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (lf 127555161342116) (lf 1080987069898653840) (lf 8855504637150434525356)) (node (node (lf 10109185075051814371347) (lf 139650057355316) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106114751783085) (lf 14832853147) (lf 16980549861)) (node (lf 120407194837147) (lf 9298023808194401697948) (lf 12986944728738600452128) (lf 141304224686305)) (node (lf 123705863954585) (lf 99135754491495030974873608) (lf 62129454243913) (lf 3260711))) (node (node (node (lf 10268778629) (lf 3506535) (lf 10268778629) (lf 10268778629)) (lf 129205167038635) (lf 1531274456747122756) (lf 140203907735783)) (node (node (lf 99516071190661) (lf 2064508) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 68725987057693) (lf 8523833435)) (node (lf 1279072873855819788) (lf 35737953509409) (lf 7181475939) (lf 3350935)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 7315742763) (lf 3211577))) (node (node (node (lf 95117487743109) (lf 3539313) (lf 95117487743109) (lf 95117487743109)) (lf 130304812884133) (lf 6375923735) (lf 13577312605488510795824)) (node (lf 10268893331) (lf 1368215) (lf 123709890928797) (lf 208915598884956)) (node (lf 2214846491) (lf 46734143692805) (lf 13134568226422340206628) (lf 3211535)) (node (lf 11611185315) (lf 100344827939109294114897932) (lf 62129722712109) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (lf 1368227) (lf 12396716465226405969936) (lf 139104396091621)) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (lf 1433767) (lf 119311307448473) (lf 1007667)) (node (lf 972861642219094152) (lf 106115557138605) (lf 140202699612319) (lf 14093884496544902529118)) (node (lf 35736342732817) (lf 1638599) (lf 108203214782563847118798918) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 127555161325704) (lf 5704933395) (lf 62129856929895)) (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 9224371956933029675162) (lf 16443547829)) (node (lf 120409073901723) (lf 12953542831) (lf 141302345490593) (lf 1157564759124345056)) (node (lf 106113677893777) (lf 119310502125765) (lf 15638257893) (lf 3522861))) (node (node (node (lf 110511187435657) (lf 3457387) (lf 110511187435657) (lf 110511187435657)) (lf 26941055131661) (lf 121510330785941) (lf 1080995317913796782)) (node (lf 117108525670533) (lf 31339638579237) (lf 68725718491165) (lf 17114833147)) (node (lf 103914654638229) (lf 175926222913568) (lf 15504023779) (lf 3490053)) (node (lf 15235063971) (lf 1925325) (lf 16040960235) (lf 3391803))) (node (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486540) (lf 12618104419557378146326) (lf 132507192107217)) (node (lf 1253401) (lf 1531963) (lf 139103053717709) (lf 139105067049149)) (node (lf 6375596055) (lf 11953940561512800755716) (lf 130307766132963) (lf 3326223)) (node (lf 125905692565667) (lf 14832738501) (lf 68727060930661) (lf 3457353)))) (node (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (lf 15503515811) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 11879456905) (lf 109961363914776) (lf 11879456905) (lf 11879456905)) (lf 35737416622125) (lf 119311240331416) (lf 13651140118577370775602)) (node (lf 17044376608787) (lf 139101174472877) (lf 1843297) (lf 17114816751)) (node (lf 53328528744465) (lf 44535120453701) (lf 108203214782563297027211302) (lf 3178785))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 14295916691) (lf 69826572574767)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607917) (lf 53332555816989) (lf 1040503)) (node (lf 981886983952621714) (lf 2089153) (lf 9445746397716005191888) (lf 3162371)) (node (lf 123708011454609) (lf 128107132035269) (lf 132506789388489) (lf 3178801))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 59926403915789) (lf 8117540287063797563540) (lf 1974385)) (node (lf 7822122132367603810436) (lf 169328347856932) (lf 123709890978005) (lf 17114816747)) (node (lf 121508719730837) (lf 17248559293) (lf 15504007331) (lf 3178761)) (node (lf 29140078338083) (lf 5436448837) (lf 16040943843) (lf 3375425))) (node (node (node (lf 148437157003280) (lf 3187075) (lf 148437157003280) (lf 148437157003280)) (lf 3288719403) (lf 6510288981) (lf 9445818464107210014928)) (node (lf 10330573015638421454856) (lf 12685107371) (lf 8265136760400524181660) (lf 9445872513900345131196)) (node (lf 14966595743) (lf 117111478853765) (lf 128108474179749) (lf 3211543)) (node (lf 15369347237) (lf 14832738445) (lf 62129722466349) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (lf 15637733541) (lf 123709085524113) (lf 130307497500845)) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (lf 62126769446929) (lf 6241869851) (lf 2056419)) (node (lf 50031738707987) (lf 139100905971869) (lf 53332287299617) (lf 141304359002337)) (node (lf 88521357631641) (lf 44535120437257) (lf 1071983720075411622) (lf 3227941))) (node (node (node (lf 1188963496839159812) (lf 3359079) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 10994520702001000833058) (lf 12544200349672429731908) (lf 13503584177088541573166)) (node (node (lf 117110136283283) (lf 1867876) (lf 117110136283283) (lf 117110136283283)) (lf 16174686353) (lf 53332555767885) (lf 8389615723)) (node (lf 51129237069837) (lf 2089135) (lf 9445746397715736690848) (lf 3252619)) (node (lf 8265006124671490523280) (lf 7969930299079227113608) (lf 1080992019110461640) (lf 3424565))) (node (node (node (lf 9887652997286160605188) (lf 3408241) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 130304007577771) (lf 9003002018649834291348) (lf 62129856716849)) (node (lf 1677910035) (lf 103366241058964) (lf 121510733455517) (lf 16846119099)) (node (lf 8117414157133615939732) (lf 1613893) (lf 59930162520101) (lf 3178765)) (node (lf 55528894341157) (lf 7315497029) (lf 9224444023324234498218) (lf 3506497))) (node (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 6510288921) (lf 9445818464106941382832)) (node (lf 88520954929301) (lf 106115557187741) (lf 8523620447) (lf 9445872510601273245884)) (node (lf 1826975) (lf 125907840311429) (lf 8707908163813707907236) (lf 3408153)) (node (lf 99517413499013) (lf 53331750395977) (lf 68726792233005) (lf 3440973))))) (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (lf 1368103) (lf 62127843385361) (lf 139104127639781)) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 53332287234073) (lf 974899)) (node (lf 119307280507017) (lf 103916399599773) (lf 140202833862875) (lf 1720444884832141406)) (node (lf 53330676293663) (lf 1026937276964839556) (lf 61029942616163) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (lf 1044931881714614408) (lf 1728595) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 1523770) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 16846151899) (lf 16980549845)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 12986944728738332016672) (lf 141304224686273)) (node (lf 123708011454623) (lf 99135754527523827993837576) (lf 62129454227529) (lf 3195179))) (node (node (node (lf 110511187370117) (lf 3539303) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064430763) (lf 121510599237843) (lf 132507192058031)) (node (node (lf 117108257235077) (lf 2080894) (lf 117108257235077) (lf 117108257235077)) (lf 3959840803) (lf 68725718556749) (lf 8523833403)) (node (lf 103914654638235) (lf 1441187618644951072) (lf 6778806307) (lf 3416479)) (node (lf 87650737709102135901454371) (lf 876621) (lf 7449960547) (lf 3277113))) (node (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (lf 6936768500368374268044) (lf 12618104422856315781190) (lf 13577312605488242360368)) (node (lf 10671562903) (lf 1360022) (lf 139103322218701) (lf 1711436586065690716)) (node (lf 6375612447) (lf 55530236715013) (lf 13134550210374361710628) (lf 3244303)) (node (lf 12148056227) (lf 14027432133) (lf 68726792478821) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (lf 15503515811) (lf 12396716473473078755344) (lf 132507057823949)) (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 123709622395033) (lf 811091)) (node (lf 972865490711134344) (lf 106115557138589) (lf 123160269373598) (lf 141304358985967)) (node (lf 53328528777233) (lf 15436677319) (lf 108203214782563847118798886) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 745555) (lf 69826572574827)) (node (node (lf 14161207443) (lf 131954818023496) (lf 14161207443) (lf 14161207443)) (lf 11879686289) (lf 1810525) (lf 16443416757)) (node (lf 120409073868947) (lf 12953542815) (lf 123709890961617) (lf 1157564759124213952)) (node (lf 123705863938193) (lf 110514274869385) (lf 132506789404873) (lf 3457327))) (node (node (node (lf 13490069641) (lf 3506539) (lf 13490069641) (lf 13490069641)) (lf 59926403964965) (lf 117112149942421) (lf 1144046262788374702)) (node (lf 117110136348821) (lf 1387139475112869924) (lf 105180088500219139439820828) (lf 16980599019)) (node (lf 121508719763613) (lf 1441187618644951072) (lf 15772459235) (lf 3514795)) (node (lf 11476983971) (lf 1925339) (lf 15906726115) (lf 3440955))) (node (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 12618104422856315682838) (lf 141303419347177)) (node (lf 31338296188937) (lf 1414197357163462698) (lf 121510330736797) (lf 141304224522429)) (node (lf 10551960966121102983190) (lf 117111747322053) (lf 130307497681061) (lf 3358995)) (node (lf 125906229436579) (lf 15906480325) (lf 62129722662957) (lf 3490121)))) (node (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (lf 15503581351) (lf 123709085556881) (lf 132507057627309)) (node (node (lf 14026940553) (lf 1245208) (lf 14026940553) (lf 14026940553)) (lf 62126769446959) (lf 123159866572952) (lf 2056437)) (node (lf 32437673631771) (lf 139101174472861) (lf 53332690051153) (lf 17114718431)) (node (lf 53330676293657) (lf 40136939708425) (lf 1071984270166999206) (lf 3211553))) (node (node (node (lf 40133315338245) (lf 3457381) (lf 40133315338245) (lf 40133315338245)) (lf 32438747488291) (lf 14698569875) (lf 69826438324327)) (node (node (lf 117108257235091) (lf 1835104) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833297) (lf 68725718605909) (lf 974951)) (node (lf 1286173) (lf 1532079) (lf 8302034753247350751392) (lf 3187075)) (node (lf 7084274890716363292816) (lf 128107668906181) (lf 16175145189) (lf 3309873))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 11068532859376786292772) (lf 9003002018649834406036) (lf 62129856946257)) (node (lf 7822230218758660702340) (lf 169328549208100) (lf 139103322218715) (lf 17114816731)) (node (lf 121508719730829) (lf 17248559281) (lf 15772442787) (lf 3211529)) (node (lf 55528357404707) (lf 6241787981) (lf 16846282987) (lf 3408193))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 5973385289) (lf 9445818464107210014896)) (node (lf 10330573028833030774806) (lf 12550758555) (lf 1826911) (lf 9445872513900345000124)) (node (lf 10671579287) (lf 125907571875973) (lf 130307497435301) (lf 3277079)) (node (lf 12148056197) (lf 15906480269) (lf 68726792429645) (lf 3260747)))) (node (node (node (node (lf 9592613182895642705925) (lf 3195229) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 15637815461) (lf 132505178546321) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 125355869110316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215908654132681342992) (lf 6376087579) (lf 2056403)) (node (lf 10404368998033204142098) (lf 139100905906333) (lf 12986944728738600517712) (lf 141304359002305)) (node (lf 106113677910173) (lf 57729259970569) (lf 1908841) (lf 3326245))) (node (node (node (lf 1188989885118226436) (lf 3408231) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 10994736874783114616866) (lf 1531274456747122770) (lf 13503584176538450182190)) (node (node (lf 86321931657349) (lf 1884262) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320592) (lf 68725987057749) (lf 8389615707)) (node (lf 1279039888305635340) (lf 2089119) (lf 9445746396616225063072) (lf 3260675)) (node (lf 1335331) (lf 8560226109437932765320) (lf 1925227) (lf 3473717))) (node (node (node (lf 9887797112474236461060) (lf 3441009) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130303739125901) (lf 5973368903) (lf 13577312605488510992464)) (node (lf 2080579607) (lf 134153036538020) (lf 139103053766813) (lf 2072701)) (node (lf 8117414157133615939724) (lf 46734412161093) (lf 55531981545509) (lf 3195149)) (node (lf 55528357404677) (lf 5167947789) (lf 1941613) (lf 3522881))) (node (node (node (lf 3288473613) (lf 3441021) (lf 3288473613) (lf 3288473613)) (lf 11142328842871013457958) (lf 5973286937) (lf 9445818463007429755056)) (node (lf 84122774184073) (lf 139101174472891) (lf 6510338079) (lf 2089087)) (node (lf 1318945) (lf 125908377182341) (lf 9003056068993060733092) (lf 3424537)) (node (lf 125906229502117) (lf 62127843418185) (lf 110016382146554406048989228) (lf 3490125))))) (node (node (node (node (node (lf 141839281831940) (lf 3391829) (lf 141839281831940) (lf 141839281831940)) (lf 56628003266595) (lf 62128917192721) (lf 130307900350637)) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (lf 1433771) (lf 123709622493385) (lf 1007715)) (node (lf 720660063086346376) (lf 139100906021037) (lf 123710025195679) (lf 1720444884832075870)) (node (lf 35736342732825) (lf 1630279) (lf 61029942616135) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (lf 127554490237064) (lf 696403) (lf 9298240007367613317292)) (node (node (lf 10403094675) (lf 1572928) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 14698569883) (lf 16980549813)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 12986944727638820388896) (lf 141304224555201)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 132506789404901) (lf 3391789))) (node (node (node (lf 13490004101) (lf 3359083) (lf 13490004101) (lf 13490004101)) (lf 1053944579064422562) (lf 119311307530437) (lf 140203907735727)) (node (lf 117110136316053) (lf 3959840787) (lf 51132995575837) (lf 8255266875)) (node (lf 103914386186381) (lf 175926222979120) (lf 7181492323) (lf 3449251)) (node (lf 11208532131) (lf 181426532859980) (lf 7449960491) (lf 3309881))) (node (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486564) (lf 12617996333166321254422) (lf 13577312604388730732592)) (node (lf 10671546515) (lf 35737953542169) (lf 123709890863261) (lf 208915598770268)) (node (lf 2080595991) (lf 55531042086981) (lf 13134568224772871192612) (lf 3260687)) (node (lf 15369281699) (lf 14832771277) (lf 59930565189677) (lf 3408201)))) (node (node (node (node (lf 10872832132) (lf 3539285) (lf 10872832132) (lf 10872832132)) (lf 1433767) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (lf 1958063) (lf 123159866671304) (lf 811059)) (node (lf 972865490711117960) (lf 139101174472885) (lf 139653010940062) (lf 17249067247)) (node (lf 53330676293661) (lf 1884359) (lf 108203214755541699262988326) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 679955) (lf 69826572574823)) (node (node (lf 945840594210685075) (lf 1638472) (lf 945840594210685075) (lf 945840594210685075)) (lf 16174686381) (lf 53332555817045) (lf 1135041811574325428)) (node (lf 837756402579759250) (lf 1581231) (lf 141302345441489) (lf 1157564758318907584)) (node (lf 106113677861009) (lf 128107668906183) (lf 16175145191) (lf 3506479))) (node (node (node (lf 13490135177) (lf 3309933) (lf 13490135177) (lf 13490135177)) (lf 59926672416805) (lf 121510599237829) (lf 1144046262788341934)) (node (lf 117110136283269) (lf 169328549208114) (lf 105181121531399715726983196) (lf 16980599003)) (node (lf 103914386137229) (lf 1441187618644951072) (lf 15369789603) (lf 3522821)) (node (lf 1017906985415508131) (lf 15705260236) (lf 16846266603) (lf 3522875))) (node (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 12618104422855913029654) (lf 141303419347121)) (node (lf 48932092911641) (lf 1414197357163462682) (lf 139103053717661) (lf 139104127525053)) (node (lf 10805829783) (lf 125907840344261) (lf 125909316706469) (lf 3391763)) (node (lf 12148121765) (lf 13758931085) (lf 68727060930637) (lf 3162443)))) (node (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (lf 11879637157) (lf 132505178579089) (lf 139104127590605)) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (lf 35737416605713) (lf 6376104027) (lf 2007267)) (node (lf 32437539397651) (lf 103915996946589) (lf 53332690018385) (lf 1153061709118554334)) (node (lf 53330676293649) (lf 44535120453641) (lf 1044962122311188646) (lf 3359011))) (node (node (node (lf 40133852209157) (lf 3506533) (lf 40133852209157) (lf 40133852209157)) (lf 58827831894059) (lf 119860996235410) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 126459138850916) (lf 99516339626131) (lf 99516339626131)) (lf 12953460881) (lf 51133398294557) (lf 2056315)) (node (lf 18143888236557) (lf 1532063) (lf 9445746397716005191840) (lf 3195139)) (node (lf 8265006124671624773784) (lf 119310502109321) (lf 15638241481) (lf 3375413))) (node (node (node (lf 24740957888517) (lf 3342703) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786292748) (lf 9002984002601856041108) (lf 62129856946225)) (node (lf 7822230220957683957892) (lf 103915996881045) (lf 123709890977949) (lf 17114816699)) (node (lf 6936696433977169445004) (lf 17248559265) (lf 1053968771944571042) (lf 3227913)) (node (lf 55528894275619) (lf 7315529805) (lf 16040943787) (lf 3440961))) (node (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 5973385241) (lf 8892402629997261095088)) (node (lf 10330573028832560988168) (lf 1126003273486385306) (lf 6510338139) (lf 9445872513899808129212)) (node (lf 1302683) (lf 125908377247941) (lf 9003074085041039229124) (lf 3326231)) (node (lf 15369412773) (lf 8707854109071898083468) (lf 68726792429613) (lf 3293515)))) (node (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (lf 15637717129) (lf 132506252353681) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 1409068) (lf 1204243) (lf 1204243)) (lf 11216124826914795126800) (lf 14967087323) (lf 1859795)) (node (lf 10404369013426501148690) (lf 7084401006900703232156) (lf 106389051217826615441096736) (lf 141304358904033)) (node (lf 123705863954589) (lf 57729796874249) (lf 62129454243941) (lf 3211559))) (node (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (lf 96218878664867) (lf 1531272257522516036) (lf 132507192090855)) (node (node (lf 99516339658901) (lf 139653412798566) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 53332555767837) (lf 8389615675)) (node (lf 1279072873855819802) (lf 1144019870952046750) (lf 1859683) (lf 3285391)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 7449976939) (lf 3506485))) (node (node (node (lf 9887797121270329483268) (lf 3457393) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130304812916909) (lf 6376071239) (lf 13577312605488510992432)) (node (lf 1252017190694215698) (lf 134153036538004) (lf 123709890928845) (lf 1711436586065690716)) (node (lf 8117414157133615890572) (lf 55530505183301) (lf 59930162274341) (lf 3244301)) (node (lf 55528894275589) (lf 7315628109) (lf 62129722712165) (lf 3547567))) (node (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 53332287332425) (lf 1007735)) (node (lf 119307280507029) (lf 103916399665325) (lf 69825498701855) (lf 69827243663455)) (node (lf 18144022470681) (lf 1026937276964864197) (lf 9003074083391570215076) (lf 3490073)) (node (lf 125905692565637) (lf 62128917192781) (lf 132507057873125) (lf 3178833))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (lf 161631296610338) (lf 12396644407632368042000) (lf 139104127639725)) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 123709622493337) (lf 1007699)) (node (lf 972865490711134356) (lf 139100906021021) (lf 140202833862815) (lf 1720444884563640414)) (node (lf 53328528777241) (lf 6912811079) (lf 61029808365639) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (lf 127555161342088) (lf 6107603027) (lf 1957999)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 16174686383) (lf 16846119067) (lf 16443547861)) (node (lf 102815008776339) (lf 1581243) (lf 141302345490649) (lf 141303419248833)) (node (lf 123705863938201) (lf 99135754527527676485861384) (lf 128108608659657) (lf 3457325))) (node (node (node (lf 10268844169) (lf 3391851) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 121510330785989) (lf 140203773485287)) (node (lf 99516339626117) (lf 1482805) (lf 68725718556701) (lf 8255135803)) (node (lf 121508719730843) (lf 175926222979104) (lf 6913024035) (lf 3457285)) (node (lf 11476967587) (lf 1794253) (lf 109412288176133265261609002) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (lf 8707655931444491223180) (lf 12618104422856315781142) (lf 132507192107241)) (node (lf 86871620378770) (lf 171527639564312) (lf 139103322218653) (lf 141304224768237)) (node (lf 6375596059) (lf 55531042021381) (lf 13134568226422339960868) (lf 3293455)) (node (lf 99517413499043) (lf 15906513101) (lf 68726792478765) (lf 3424585)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (lf 1892519) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 123159866671256) (lf 679987)) (node (lf 1269787) (lf 106115557073053) (lf 139652943790238) (lf 140204578824415)) (node (lf 35736342700049) (lf 1646665) (lf 108203214782563847118569510) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 14698586323) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 1736788) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 68725987057755) (lf 8523800679)) (node (lf 981886983952629915) (lf 1581215) (lf 141302345441441) (lf 1157563658807279808)) (node (lf 123705863905425) (lf 119311039013061) (lf 15638257865) (lf 3522863))) (node (node (node (lf 900803498022609028) (lf 3211631) (lf 900803498022609028) (lf 900803498022609028)) (lf 59926672416781) (lf 9003002018649834406084) (lf 1144045712696983726)) (node (lf 6641530511650192507012) (lf 1387139475112869924) (lf 105181121531399715726917660) (lf 16980598971)) (node (lf 121506572181645) (lf 12953559217) (lf 15772475619) (lf 3547567)) (node (lf 1351717) (lf 1679437) (lf 15906726059) (lf 3350935))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (lf 1433647) (lf 1777753) (lf 132507057660081)) (node (lf 10330428900450345598984) (lf 1414197357163397146) (lf 139103053652125) (lf 9445872513900345131228)) (node (lf 1319071) (lf 125908377215173) (lf 130307766132901) (lf 3522835)) (node (lf 11611185285) (lf 15906611405) (lf 68727060930605) (lf 3195211)))) (node (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (lf 11208532105) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 14027071633) (lf 1277980) (lf 14027071633) (lf 14027071633)) (lf 62126769446957) (lf 8255152219) (lf 2007251)) (node (lf 50031738724379) (lf 139100905971885) (lf 53332689952801) (lf 141304359002353)) (node (lf 87046200935750735069642768) (lf 57729259986953) (lf 1071984270166769830) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3539301) (lf 40133852274697) (lf 40133852274697)) (lf 58827831861283) (lf 1744981) (lf 13503521126143666995246)) (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (lf 16174817457) (lf 68725718605853) (lf 8523849851)) (node (lf 51129505521691) (lf 2089147) (lf 9445746397716005126304) (lf 3227907)) (node (lf 8265006124671624741008) (lf 128107668971721) (lf 16175145161) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (lf 11068532859376786243596) (lf 9003002017000365523092) (lf 62129856913457)) (node (lf 1237015) (lf 134702322458773) (lf 139103053766869) (lf 16846250171)) (node (lf 8117288054694580748428) (lf 1153027620096835744) (lf 1876069) (lf 3326217)) (node (lf 29140078338053) (lf 6241755205) (lf 15772442795) (lf 3473729))) (node (node (node (lf 11678236816) (lf 3391869) (lf 11678236816) (lf 11678236816)) (lf 7449468971) (lf 6510288969) (lf 9445818464107209818288)) (node (lf 10330573028833030774792) (lf 106115557187765) (lf 69825498701915) (lf 9335178535360133824700)) (node (lf 1302679) (lf 117111747289221) (lf 9003074085041039229092) (lf 3375385)) (node (lf 15369281669) (lf 1712209) (lf 59930162339885) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 96768164659336) (lf 1080987069898653896) (lf 9298240007368016167084)) (node (node (lf 1812127763) (lf 1474612) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 14832853203) (lf 137455329886418)) (node (lf 87421711769747) (lf 9298023808194401697964) (lf 12986944728738600517664) (lf 141304358772929)) (node (lf 106113677910169) (lf 99135754527527676485877828) (lf 57731273498697) (lf 3227943))) (node (node (node (lf 9731907717) (lf 3457383) (lf 9731907717) (lf 9731907717)) (lf 102815948431523) (lf 1531274456545771588) (lf 140203907735787)) (node (node (lf 117108525703317) (lf 1966192) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 53332555702301) (lf 8523833451)) (node (lf 10478164982626875817996) (lf 1581121) (lf 6913040483) (lf 3326211)) (node (lf 6644080675) (lf 8560262142083443769480) (lf 7315742819) (lf 3522869))) (node (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (lf 103915460010125) (lf 6376022039) (lf 111225344864161882050265136)) (node (lf 87421443301523) (lf 134152566636692) (lf 139103322218709) (lf 208915598884972)) (node (lf 1302559) (lf 55531042054213) (lf 13134568226422340206660) (lf 3162383)) (node (lf 10773348923200854310916) (lf 7315496973) (lf 68727060930667) (lf 3178821))) (node (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (lf 1450159) (lf 53332287332377) (lf 974947)) (node (lf 88520954929289) (lf 103916399665309) (lf 8523604059) (lf 14093884496544902529118)) (node (lf 35736342749213) (lf 954875284611965060) (lf 9003074085041038983332) (lf 3522841)) (node (lf 125906229436549) (lf 62128917192777) (lf 139104396091627) (lf 3211601))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a462c2970689 0x13d428f48c786de 0x12fc29248c98962 0x13bc1e648cb87fa) (w 0x2c400648cd89b6 0x233e16d82dd03e6 0x23462d6820f044d 0x234e0f181f30019)) (q (w 0x6760d5819d00ed 0x1ec63af88710f61 0x19e246ac8790f6d 0x1b7a46bc41d0572) (w 0x1d143dc48d98d7a 0x236e26f86ee8e8b 0xf1439b886d0fe1 0x138c1e648dd800a))) (q (q (w 0x21e440248df89a6 0xc72471c7d311c3 0xf32472c331066e 0x23a626b88e789d2) (w 0x20ca3edc74f0fb5 0x23b63dd88eb90be 0x1cde00287390e6d 0x4f402e81150eba)) (q (w 0x21cc3b047398282 0x23be00280710e6a 0x1552478c86f0fa9 0x24c33d48f38392) (w 0x23d62d982b90452 0x20b441cc8851071 0x23e620e853691ef 0x21da47ac1f511e9)))) (q (q (q (w 0x23f63e988fb90f2 0x1f4a47fc3470dc2 0x23f41a3490190f2 0x23fe0c988fe9207) (w 0x9b413481c70489 0x241e15e82cc920b 0x21ea3a5c74b1015 0x11c11349098e8a)) (q (w 0x238c21d490b8572 0x24361ac843c91c7 0xb2a448c0471121 0x19404d490f83b2) (w 0x244e260851e9223 0x1da603887410ed1 0x1d4248ac06504d9 0x1c401d875f10e2))) (q (q (w 0x24664318690922f 0x1b8248dc1af00ed 0x10c4229491d898e 0x1d2c3de491f8166) (w 0x248e2ed86de9243 0x1edc492c8790ef1 0x1efe3a787be8f6f 0x204a493c8850fa1)) (q (w 0x24a6444881390de 0xa34325492b88ce 0x16542cb854f125b 0x7fc006492f841e) (w 0x16a42c941ff83d6 0x10c434f49318a92 0x20f443788889267 0x24de4428882926b))))) (q (q (q (q (w 0x24e625e818d0a3d 0x220a41ec86f1079 0x24ee3808927924e 0x215a49ec0b905b9) (w 0x23ec42c493f926e 0x250e3e9834c9283 0x21dc4a2c8791045 0x20a441348778a3e)) (q (w 0x1bca4a3c7d9104f 0x1384229494989da 0xb8c0bb80e69297 0x1d8443987ee929b) (w 0x1a7a4a7c071078a 0x24dc41049518ad2 0xd224aac6ff12a7 0x24ec1a24957924e))) (q (q (w 0x1e8642887a09277 0x2b2418c86f1061 0x2cc00649598862 0x257620b853a92b7) (w 0x22ca4afc489115d 0x105c1df49618916 0x2596212869092c7 0x1e8a282c5050951)) (q (w 0x7c410f496790e6 0x1224059810892d3 0x25b646a87d292d7 0x25be35086170de1) (w 0x2012480c901105d 0x25624a2c525128a 0x21e43d249718172 0x1e024b9c7d30f4b)))) (q (q (q (w 0x25de3b8897590e6 0x11524bcc4250879 0x1a9c34e854d12b6 0x25ee260814092b7) (w 0xe0a4bec6cb11d1 0x25fe1df83bd07c6 0x8024c0c1e305b5 0x260e1148227038a)) (q (w 0x2164417c879105d 0xa961528076930b 0x1e2a3d3c85f0f4d 0x5bc03b478b8e9e) (w 0x21fa4c4c27f130f 0x217c404498b9052 0xcac03b498d9066 0x263e47685628657))) (q (q (w 0x15ea4c8c20905c5 0x21f24c9c6a706de 0x1a1c370499590be 0x266635e86e0932f) (w 0x1b7a4cdc8f70b19 0x10f24cec6b70bea 0x1b24377499f8e96 0x268e18b82da9343)) (q (w 0x83c11249a58d4a 0xfac1f486ee934f 0x7b415682289353 0x14ec0b881b29357) (w 0x184433d41b38a62 0x18242bb49ad855a 0x26c62ed8674935f 0xd344d9c96d05a5)))))) (q (q (q (q (q (w 0x1e2643c8788936b 0x79e35281e71345 0xd324d1c6170aed 0x79411249b792da) (w 0x26ee14280769373 0x26f615681f10451 0x8a24dfc9210879 0x21d24e0c227038a)) (q (w 0x122c29d49c3926e 0x1b341e649c5882e 0x114a4e4c6cb138f 0xc1c37949cb8d3a) (w 0x273e35288c0939b 0x26ea4e8c29f00ed 0x13e4381416f82de 0xca6194832a9377))) (q (q (w 0x1dd41e287410fed 0x1d0611f82f48657 0xb423bac1e1043d 0x201421e49d38f7e) (w 0x7d416f47438e86 0x275e3f783c493ab 0x15da4ecc9850cc9 0x1a6437b49db8a9a)) (q (w 0x277e316865a93bb 0x1da4f0c36f0ae9 0x1b824f1c333066a 0x1a4c37c49e58d12) (w 0x21bc40346f58dea 0x89a403c87b0df3 0x19e2145c28b0502 0x278a322c645054e)))) (q (q (q (w 0x1a2438149e780ca 0x1b0c17549e98d06 0x1c1c33e870493d7 0x14fc357858a8e0b) (w 0x1c1e101820f1176 0xb344f6c68f0879 0x1fc1cf49ef8902 0x109423349f18746)) (q (w 0x6d403981b893e7 0x17fc30789c6836b 0x24b20dcc6f50de6 0x5d4096492d8b92) (w 0x271e437887a825b 0xb444fac9090dbd 0x1b7a4fcc2bd13ef 0x16bc1c449fb8d6e))) (q (q (w 0xaf416549fd871a 0x18b427c870493ff 0x1ccc3f683c49403 0x25414080768e67) (w 0x280e20d80768fdb 0xef2502c36b089d 0x1652503c04306e2 0x152c2ba4a09841e)) (q (w 0xa9e15380769417 0x220e44188850f69 0x1da506c42f089d 0xdec2bd4a0f81c6) (w 0xf32508c6a703ee 0x1b2c3668a1386ea 0x15ea50bc44f142b 0x28662a4836f0b4e))))) (q (q (q (q (w 0x285a50dc42f08ad 0x25403b4a178d36 0x7dc1124a1d82e2 0x203e442880e943f) (w 0x24ea50dc4d71435 0x1b7a49dc6890d06 0xdfa510c5610d0a 0x23f41a24a238896)) (q (w 0x289e2d48220944b 0xdfa48dc1a11235 0x15dc2bd83eb0042 0x8650881f7044a) (w 0x28a6182824104d5 0xd0c478c8f10ef5 0xb8c06b8a2b81e6 0x152c46f86ee945b))) (q (q (w 0x1df2517c6a10d32 0x5cc098477d9052 0xa0c0e582449463 0xf1439e87f28397) (w 0x15f239ec81d0507 0x16dc33d437586ea 0x28ce2d485768fe7 0x1a6434985b50aed)) (q (w 0x28de1af8440946b 0x28da51cc35f12f1 0x28c251bc4bd08fa 0x168c2b34a318152) (w 0x22144314a3b86be 0x1acc21e89651006 0x230a431c53f084a 0x14fc2af49658d92)))) (q (q (q (w 0x20164928804947b 0xf12492c185068d 0xffc29247f18fe2 0x29062d28576947f) (w 0xb6a521c3ed0af9 0x83c5164a4583ea 0x9f613e8242945b 0x291e40687db0691)) (q (w 0x1a4c29d83e3089d 0x32c16e4a498d36 0x293647682d09497 0xe1c527c53f0b11) (w 0x294e3db80f694a3 0x1dfa3b0c76100e1 0x21bc3bd474f8e9e 0x1dfe2f486de8ef7))) (q (q (w 0x1492419c9951065 0x1ec40384995830e 0x1da14dc29b0f63 0x1632150c2af0542) (w 0x8244a64a55870e 0x1b7c4a0866494af 0x296e403843a94b3 0x1a3c21d4a5d8dc6)) (q (w 0x28f61af8a3c94bf 0xb8a530c2e505a5 0x1aa45224a638406 0x2996343843a948b) (w 0x2372533c4bb0875 0x157a534c5450a8e 0x11cc1af843d131a 0x20cc2b04a6b884a))))))) (q (q (q (q (q (q (w 0x114434b845894db 0x116618582d888a3 0x201e53388070dc1 0xa261718289130d) (w 0xb324c3c4d70951 0xf123dbc0f70f6e 0x130437047f78fee 0x1142538c6bd14df)) (q (w 0x29d62768a738926 0xb3453bc9210875 0x29ee41c887494f3 0x1d5253ec5510d3d) (w 0x35c234475590da 0x2a06026822694ff 0x2a0e107870d0b25 0x1cc643887310009))) (q (q (w 0x2a1603281a502b9 0x1b72543c6b70e05 0x13d42314a8990f6 0x16ac2c94a8b8856) (w 0x2822546c6950c82 0xaf41684a098d2a 0x2a461708226951f 0xae4549c04b044d)) (q (w 0x2a5e11f81cc952b 0x2a660f0823f04c5 0x2a6e35081f70aed 0x2a762a4854b0c9d) (w 0x1ee63dc89c70dc1 0xb324e3c6410e29 0x1a0453c47b98f72 0x11450f4a9f8d06)))) (q (q (q (w 0x2a862d88574943f 0x15e2551c42508d1 0x1b922bfc57f0d2a 0x26a405c80b1316) (w 0xcec03b498b808e 0xad41524aa58672 0xcbc1968076854b 0x2aa63138700954f)) (q (w 0x10ea555c02901a9 0x8c41754aad884a 0x7c42a48578955f 0x2ac630086768af3) (w 0x190433c4ab38c7e 0xe0c1e04ab58b56 0x2ae63098676956f 0xac40d4841b1221))) (q (q (w 0x1d9642887648563 0x1e42488c6b70dc1 0x118a3c8c75f10e2 0x1c21c8c51b0722) (w 0x80c11347918f22 0x140427f894e9577 0x2afe306857e957b 0x2b061f283ef0ced)) (q (w 0x1b82561c04d0219 0xfc41344ac594b6 0x297c1664ac787de 0x46c001823a94bf) (w 0x1e0643987810f46 0x4341f8802300d9 0x14ca3d1c0471316 0x213a564c48b082e))))) (q (q (q (q (w 0xf1431b87ef10e6 0xacc15180768fdf 0x213e44289188547 0x73248cc6990b25) (w 0x2940ae4acb8a9a 0x2544c44acd82b6 0x1f1e44287c69313 0x1f32567c2ed0f6a)) (q (w 0x2b4617687cd8fba 0x21e44434ad39102 0xfc10f4ad58f92 0x1cd639a800495af) (w 0x1c23dcc4c70f71 0x299437047658eca 0x2b6e20c807695b3 0x286a49ec6ab1279))) (q (q (w 0x1a9c50c4a1b8d46 0x26f62d989bc9433 0x281a514c6071451 0x10bc4c34a078912) (w 0x15e62d48578930f 0x292254ac5b71529 0x11dc1c84a4989ba 0x1cfe39f80048723)) (q (w 0x6a002c73b0009 0x1d1c00d473b8e92 0x6e3a6801a8e8f 0x1c23a4c76300e1) (w 0x1d9c038474d8ebe 0x1d7e3b680a080e3 0x2823b1c76b0141 0x1e340b540a18ede)))) (q (q (q (w 0x5ae3c7816a8ecf 0x9ea0e1c7950385 0x1eb413d476b8f56 0x9ee3d7827a8edb) (w 0xf821e2c7f50789 0x1fe41f0476f8ff6 0x1e3642385c687c3 0x171a3c7c8490b8d)) (q (w 0x212c2e34795908a 0x1eae43286908b8f 0x1a423d6c8670d21 0x21a434847af90d6) (w 0x1d8e44287628d23 0x1e520e1c8850385 0x217c3f44795910a 0x1fd642f883e8fd3))) (q (q (w 0x1d1a3fcc85f10b9 0x217c3b5474790be 0x1e3e42f878e8ed7 0x205a3f5c8290fd5) (w 0x20a439d47fb9052 0x1dbe414876e8e77 0x1d7a3e4c8790f91 0x21e43c6475f90f2)) (q (w 0x1eae43c87aa8f1b 0x1eb23f3c86f0fcd 0x1f743d447ad90de 0x6e3ee801a8f53) (w 0x5aa050c7dd0141 0x1f7413d416b8fba 0x1d36438874c84f7 0x1f823adc8730eb5)))))) (q (q (q (q (q (w 0x21cc40d47dd90e6 0x1cd643987348fc3 0x1e6240bc87313ad 0x21b43cf479990da) (w 0x1642880048f3f 0xf12038c81f00e1 0x1f3c3ab43c5903e 0x1e163e787848eaf)) (q (w 0x1cfa3cdc7cf0f35 0xac511473f8f9e 0x206e36689868f9f 0x77a40fc6bd13f1) (w 0x1cdc3cb87f10be6 0x1ae43f847978e62 0x1b9436f84b70992 0x37c09380ac9053))) (q (q (w 0x150c42741278862 0x4a42688504907f 0x26a094c42f0db2 0xfac22b4505807e) (w 0xfb422b484587de 0x211e4228ac704d2 0x212615f82c10e6d 0x26a425c6a7118d)) (q (w 0x1a7a428c0490836 0x12a242ec6a70a96 0x11c03b485f8db2 0x38409381050666) (w 0xaac10f41278166 0x38c1998077008e 0x21960f0820905c6 0x272a433c2ab13a1)))) (q (q (q (w 0xc0c48a48698d2a 0x107438e867a90d7 0xa4c2ef894e90db 0x107438e853a90df) (w 0x1a4c34d845290e3 0xc0c032826290e7 0x221647880f690f3 0x15ec2bb83eb06fd)) (q (w 0x23c614b8664918f 0xf324c3c22d11dd 0x1b2c36689cb8c36 0x253a4ebc6f30dea) (w 0x2d416e49f987fa 0x2b1e2f58a3a9447 0x31e06380b50019 0x199256ec0250019))) (q (q (w 0x10a421d4adf927e 0x8bc2a381c295c3 0x13dc27e894e8387 0xc4430886f495c7) (w 0x2b9e35088b895cb 0x1632574c1c90d3d 0x18b43804aeb8a7e 0x1ac44dd4aed8d5e)) (q (w 0xd144938aec9377 0x24a42314aef8d86 0x1b0c5764af18dfe 0x2bd636189ba95e7) (w 0x2bde23f84bd0875 0x1dda57cc9850cb9 0x28c0734777901e 0x192257dc2e302ee))))) (q (q (q (q (w 0x180c1e64afd8b92 0x23ac2b04aff8c2a 0x2c0e41b85629603 0x2c1640488eb0ac5) (w 0x64c583c96d068d 0x241a585c9071613 0x2c1c48349b7936e 0xd5c19782a0960f)) (q (w 0x2c3638c88b28543 0x2c3e36586030ded 0x2bcc49fc93f0cb9 0x14f42b04b118c5a) (w 0xdb45504b13905e 0x17742a085609543 0x18b435786fe8bbb 0x2c5e18882a0962b))) (q (q (w 0x22220fcc1f905b1 0x1fd42c44b198f5a 0x27742be4b1b9116 0x1b0c318870093bb) (w 0x109c24a843a963b 0x6040b480f2963f 0x2c8e35086f69643 0x6041a34b258c2e)) (q (w 0xa0c40e84ce964f 0x10ec1eb843c8507 0xb0c41f836887af 0x1fdc399873f0fbe) (w 0xf4c1e88440899f 0x12b6256851e8fbf 0x10ec141c3d70505 0x6341a3481d963e)))) (q (q (q (w 0x2ca642487f0907f 0xf32595c4170a6d 0x18243774b2d8c2a 0x64c1a34b2f8d42) (w 0x2cce16287369663 0xfd259ac4290879 0x171411d4b3780d6 0x2ce61eb87f68477)) (q (w 0x2cee34386c50d8e 0x15f259ec2c3109d 0x63c3a44b3f8a9a 0x2cce1618b329683) (w 0x15da5a1c915154d 0x1b725a2c5490b4e 0xbb25a3c4c30bda 0x1cf42654b4982ca))) (q (q (w 0x17ec1e2884c8997 0x154410885928bf7 0x1fc42a187368e7b 0x18fc3688714909b) (w 0x2d36345858c9697 0x1fba5a7c6330b11 0x58417647ef84ea 0x2d4635e891c82c3)) (q (w 0x2d4e16185430f55 0x320b0c161068d 0xabc48a4b558052 0x21ec37c8438855f) (w 0x21ec37c8440922b 0x2d6634b857496af 0x23fa5adc8fb0dc1 0x11fc53348ff8976)))))))) (q (q (q (q (q (q (q (w 0x44c0be813c94cf 0x2d7e23a8aac96bb 0x146a4bcc47512f1 0x2454370495592aa) (w 0x1fda5b0c4270966 0xbb42e0811b0f0a 0x1e16176809f05d6 0x2d8e2af868b0871)) (q (w 0x2d5e2638b5716a1 0x2d9635884f90dfd 0x2d9e475887d0dbd 0x11524a0c9410cb9) (w 0xdbc2bd86950d3a 0x105455c4b698d4e 0x1a3c23144158566 0x36c06c88ee9573))) (q (q (w 0x10ac21688dc91df 0x14ec2838ada96d7 0xac1c04adb8a6a 0x2dbe227845316db) (w 0x2bda5b8c4170781 0x101c32f4af78d02 0x235447089ee880f 0x7b417e82da93df)) (q (w 0x1624329839e96e7 0x200c40488390fd2 0x1acc1c38a6b12f2 0x2dd61af853f0902) (w 0xb3a153c2b9054d 0x4c44242cf83ba 0xfd2009c9b5069a 0x25b4483440f881e)))) (q (q (q (w 0x2dde1728b06910b 0x17bc1a488fd0dbd 0x296c5a84b79852e 0x1fe43eb4a5b898e) (w 0xb325bdc3490cca 0x16cc4d74b7d9242 0x115c2b986f6935f 0x2e064b28b2e96ff)) (q (w 0x325c1c5490b29 0x1fec4204b8583c6 0x2e261868a44970f 0x1dde233877701e5) (w 0x2e2e05c80cd0019 0x3ca5c6c84f0f69 0x20160c2843b100a 0x20425c7c98d0871))) (q (q (w 0x10ec2318b9191c2 0x145c2354b93884a 0x2e5636586f08a2f 0x2e5e0d482b506ad) (w 0x118c5ccc68716c9 0x210441e87fb1112 0xce43244b9b8b12 0x2e7e470843a973b)) (q (w 0xdfa5d0c96d0599 0x1a1c4dd4ba3805a 0xa043274ba588ce 0x16225d3c67b0ce2) (w 0x20b429f8ba99072 0x2eb634585649757 0x114a202c40513f1 0x153c34f49f989ae))))) (q (q (q (q (w 0x2ec63458588975f 0x42a5d9c6c1129d 0x10942314bb581ae 0x2ece35f8bb2976f) (w 0x1d663a6875900b5 0x1c125d1cba30ae9 0x24ae17180d71256 0x148a4d2c1ed1349)) (q (w 0x1afc3804bb9928e 0x1622202c659080a 0x2cc25ddcaed0d0a 0xffc2914ba19742) (w 0x10fc2ae86e2977b 0x1efc401887505a2 0x11aa2aec7af109e 0x23545304bbf970e))) (q (q (w 0x1ac43168a509783 0x1abc3168a4e9787 0xe4421c4a4f8b3a 0xe1c1d24391904e) (w 0x29ec4fd4bc58b42 0x163a53dc5e91786 0x2f265768bc7926a 0x29625e5c8fb13f5)) (q (w 0x208a52cc5e90b46 0xa3419e4b9f973e 0xd225e7c70d179b 0x61c48949019202) (w 0x7401482249227 0x2f4e49b8a8697a3 0x201a43bc8770dc1 0x253a403c4250976)))) (q (q (q (w 0x15fa5eac6310c56 0x1ae436f4bd786de 0xa4c437894f17b3 0x2f662ef8bd897b7) (w 0x1ac4316838715e1 0xb4a5eec42b09fe 0x15d40e78359137e 0xee25a2c549168a)) (q (w 0x1a1c53b4bdf812e 0x2f864f286e1059a 0x21ec3df86f914bd 0x2a9a5f0cbe11102) (w 0x21241664be38352 0x29825f3c74917cb 0x2fa6172818514a6 0x20225f5c0d705c5))) (q (q (w 0x13d44a74bed8fea 0x23ec4084bef89f6 0x2f263168bc897e3 0x1b7c1ee84af0fe1) (w 0x1aec37044af8dc2 0x2a2c5f886e097e7 0x2fc2284bf18d76 0x2bb4316893e97eb)) (q (w 0x24fe49f870097ef 0x147a5fcc0cb1295 0x10f24a9c70312a6 0x17b44374bfb86c2) (w 0x249c598486f8532 0x2ffe03a804e97fb 0x238425d899714cd 0x20cc4fd499791f6)))))) (q (q (q (q (q (w 0x30062f489fa94cf 0x1b7a601c1930699 0x892602c6b90bce 0x270c3804c078406) (w 0x302e1fb86789813 0x1c52090c1210951 0x2782606c64102f2 0x303450149e18d4e)) (q (w 0x66c03b4a03956a 0x18f42a785928337 0x66e0d4819a8c7b 0x9b413186010489) (w 0x303e35085748c03 0x1cda2d2c5a50a92 0x7745f24c1183aa 0x305639089ac9827))) (q (q (w 0xb4a46dc6a311b5 0x263e2278359131e 0x434084816d054d 0x42260bc20f044e) (w 0x42a0b6c10d02da 0x12dc5f94c1981c6 0x29b6536899c896f 0x2a9a5f9c0e112d5)) (q (w 0x15044264c1b856a 0x3076101821e909b 0x307e25884f70a3d 0x308621e868b0abd) (w 0x1ae635c85e30dbd 0x12a24aec48512b9 0x290a219c433014a 0x17fc1e64a4387e6)))) (q (q (q (w 0x1a2c5784c238c1e 0x13e45cd8685184b 0x2e6e1c386b108ee 0x118c613c6870dfd) (w 0x222442087fb0d62 0x2af43814c29907a 0x21d41fd8403126e 0x18ac31886df14b2)) (q (w 0x1ac42f485a3127e 0x7940064c2b8d6e 0xd1a617c1f7185b 0x1adc5374c3185ca) (w 0x30ce260887694df 0x30d611080910449 0x2d7a61bc50f0a65 0x21ec56c4c39898e))) (q (q (w 0x30ee3de87450e96 0x1abc3168c0913f5 0x42a61fc6b7187b 0xb8a620c107003a) (w 0x145437f4c438422 0x24dc2ce862d13be 0x145643e87f910ea 0x8d63f882350e91)) (q (w 0x16624efc03501ed 0x39a1d6c593075a 0x1b14176417382e6 0x1d943c1894f0236) (w 0x311602582288f07 0x162a623c04d0451 0x119a624c53f0b3a 0x20f43fd88891732))))) (q (q (q (q (w 0x13e43168c491082 0x21d441c8c489733 0x23ec4ce4c4b8c5a 0x13040c38876989b) (w 0x31462e4864e989f 0x312a629c31505b1 0x1adc36e8c4b8d5e 0x176c33d4c558bd2)) (q (w 0x2e7e5cf851e98af 0x316629f859d0ac1 0x2e40064c5b8bd2 0x30ec1684c5d88a6) (w 0x20f44448a009877 0x317e31686b11892 0x316a630c68f1875 0xb72533c5e914ce))) (q (q (w 0x80c4954c638616 0x1acc27c8c5f0c5a 0x189c2cb4c5f884a 0x319e1f5838298cb) (w 0x23845af4c698776 0x21ec418856498d7 0x31be1ac897898db 0x10ea638c4c71589)) (q (w 0xb72405c4c71016 0x26142b04c7385fe 0x146c3298b6498eb 0x21ec41288890dba) (w 0x11c425d84f90d6e 0x63425e8b9e8ca7 0x31de1f38420973f 0x11463cc1f70451)))) (q (q (q (w 0x1abc31a870098f7 0x31fe0e0820698fb 0x18cc3ca879f0b22 0x1adc4a787490bc6) (w 0x320629f86af1072 0x164c1718177179d 0x12c5534c83841e 0x12ec61d4c85844e)) (q (w 0x2a605481729877 0x5ce1fb80310775 0x30ea643c5ef13f5 0x2b1261dc47f057a) (w 0x83c1714c6198c2 0x1141b983ba9913 0x2d365a684689917 0x323621880a308ad))) (q (q (w 0x2844064869d08ad 0x32460f78228991f 0x89a649c2ab007e 0x316a64ac221003e) (w 0xb7a5b3c5e916ce 0x30d415d4c97839e 0xfa41c042bb8442 0xf3264cc45508a6)) (q (w 0x323c2a584eb09b2 0xb7a508ca1106f6 0x326e2188c8f91a6 0x327637c88311841) (w 0x2d8a64fc1d905a1 0x1b8c43d86f91062 0x7645268c5896c7 0xffc5bd4ca18bd6))))))) (q (q (q (q (q (q (w 0x1fec41a4b7b8326 0x1bc418c84f09947 0xf241e585c90dde 0x1b2438a828d0c92) (w 0x10942638a5c994b 0x32a64708978994f 0x5dc1714cab9076 0x14fc655858c82ef)) (q (w 0x32ae1c3835f0b3e 0x13e44dd868708c5 0x32be1af8562995b 0x32c61ae836311b9) (w 0x29562cf853f14a9 0x118a200c4010a45 0x2c52b4cb3901e 0x2bae2cf8aea94af))) (q (q (w 0x1e0a626cc4d110d 0x270c5794cb5845a 0x16843168b9a996f 0xad401f82289973) (w 0x7642f58c589977 0xac051800c997b 0x3265fc44f08a6 0x13c1124cc18aa2)) (q (w 0x16a45c14cc3986a 0x2e5e5cb8aa69707 0x324662c0b70019 0xdbc2da8a0a998f) (w 0x33262da85749417 0x3212665c3510ddd 0x287a642c20f0b5e 0x7840064a1f8b6a)))) (q (q (q (w 0x3212666cc950442 0x333e45d8c859836 0x2a9c02582b5044d 0x334e49b870499a3) (w 0x1b0c66ac3271145 0x1c1c41e88890dfe 0x1bfe357862d0b3a 0xc4444b89131181)) (q (w 0x61c0a04913861e 0x19437b88970956 0x316c13488c100a2 0x15540e785cb0bae) (w 0x2a9c025869f043e 0x244c52b82a90aae 0x22ec65e889d08f2 0x300446045d781d2))) (q (q (w 0x22bc2eb86a31227 0x221c3d58423084a 0x228c36182bd16ca 0x21d43c3853f064e) (w 0x1abc669882d1042 0x175e64288bb0c5a 0x206c36588e71919 0x316c2b188c106b2)) (q (w 0x22bc025821f039e 0x253462f8aa70a1a 0x2a42eb869302ee 0xaa429f85110df6) (w 0x20b465e889d08f2 0x18b42ce80e919a6 0x1bfc1718c851176 0x22b427c8c851176))))) (q (q (q (q (w 0x2b5a2ebc2e5114a 0x322445d46ff83de 0x239e4e9888e8f0f 0x228a56bc35f0879) (w 0xb94452832715ea 0x239c0ec889c98b7 0x225c17288a5061e 0x22344138bbd030e)) (q (w 0x32400648e78906 0x1ca453a80b714ae 0x228c15e88e7172e 0x144432880e9064e) (w 0x225c1c782e5114a 0xd7c4578359030e 0x209c5de80eb074e 0x168c44687eb07fe))) (q (q (w 0x175c37d8c5b0906 0x185c13640c989f2 0x223c3e689ea81d7 0x1fae15a8c448baf) (w 0x2e0a473c5b5154e 0x316e45d8a75841e 0x334e45683891972 0xdcc6458c770afd)) (q (w 0x25e44574c778b6a 0x229266bc35906de 0x225a66cc2e5154e 0x12ac0c38457016e) (w 0x1a9c21889550a46 0xef41dd848f07ee 0x3466b8cd90096 0x209c47381e503ee)))) (q (q (q (w 0x2c54443888d11c2 0x321445d838d0c5a 0x1ac423c8cd30b6a 0x144407486c309f2) (w 0x32445c82e5114a 0xb944528cd5113e 0x2ec423440c9913e 0x2d0a5d8c80f1072)) (q (w 0x167c2b04b43861e 0x12ec5f04c858a7e 0x32e44544cd388fe 0xd8c0ee85629153) (w 0x134426e83cc99af 0xffc2d0839e99b3 0x337630386f099b7 0x158a66fc24105e9))) (q (q (w 0x7cc16f4ce1905a 0xb42672c0c119c7 0x20d253bc4bd14ee 0x167c1af8563133e) (w 0x339e23984250a7e 0x16345f6cbed0879 0x10941c3847306be 0x131c4024ce98a7e)) (q (w 0x33ae2458b70900b 0x2b92676c1230019 0x181c4e54ae58e46 0x2c3e3508b0e9397) (w 0xaba2d2c6090b49 0x182c55042af861e 0x26be35089ae9543 0x31ea520c5491481)))))) (q (q (q (q (q (w 0x16d46454c7b8b6a 0x28f62cf8a3c9917 0x1bfa505c6a71415 0xb0c0e146ff8556) (w 0x277635089dc8387 0x2f0a5b0c6bb16c1 0x1a9c5084bc38b3a 0x8650f80209423)) (q (w 0x2f7250fc5a116e9 0x11c44034b758d82 0x2f763558c5c900f 0x31da62ec69d197d) (w 0x1acc5d84c7783ee 0x2bc63588af09763 0x2dfa009c2e50025 0x1ac46564b7f8d42))) (q (q (w 0x305e2d68c16995b 0x329265fc2e51741 0x1acc5cc4ca58d4a 0x24ae358892a9733) (w 0x2f6a2d3c5a71689 0xf243124b458532 0x24dc4dd461f8c3e 0x12ec35b86e110ea)) (q (w 0x2f6e17289068c4b 0x32aa62ec69518b9 0x1abc28a4cab8d66 0x317e2388c5e8a2b) (w 0x1bba677c0470209 0x33c64b286a309ae 0x217a5acc69d16b1 0x78454b485f824a)))) (q (q (q (w 0x1e440cb4a978aa2 0x31ce05e8c728f23 0x5dc0e682850679 0x10942398ac499e7) (w 0x2f4c3e84cf5898e 0x17fc3784bd39662 0x2a3c48486e299ef 0x17f42bb49098d7a)) (q (w 0x17d40ec890899f3 0x17d41af8b6299f7 0x214e038885299fb 0x19da67fc22f0e6d) (w 0xaf464f4d01851a 0x340e31f8676993f 0x75c42445fd8bfa 0x341e2d88b589a0b))) (q (q (w 0x29ce353845714e6 0x342627389650de5 0x1d02685c62d15f1 0x1b6618181250db2) (w 0xc6c30b86cd0ded 0x23ec4f282cc8e83 0x1c7445f4d0d91aa 0x1b7a687c8c31166)) (q (w 0xfbc3794d118cfa 0x6144da4d138de2 0x345e2f485669a2b 0x26ea68cc6070799) (w 0x18641ba4d1b8d6e 0x24dc68d437583d2 0x347e27085329a3b 0x348636786a31291))))) (q (q (q (q (w 0x22e445f85e91181 0x34960e785609a47 0x2a5a54cc8671531 0x1cc43a8420b8416) (w 0x2a5e140864a8e63 0x8fc4f381e104d5 0x272c460423f8606 0x158211fc6d9047e)) (q (w 0x9ae43d868d1062 0x288236cc8870e01 0x1eec3a288eb10f6 0x288605e82d89397) (w 0x2a62685cd0b18b1 0x2a6618189e7066a 0x349e1a288fd1339 0x5dc694c33300ed))) (q (q (w 0x32f42ce8af89a57 0x22a44584af98bd6 0xa5c57c48a9916a 0x168c1ff89d89163) (w 0x7940f08620916b 0x2be614a894e93b3 0x14fc1c3899b1479 0x32c3558c629337)) (q (w 0x34b60f682d898c7 0x15c401683b30701 0xb722b8c45708a6 0x3841714d2f8602) (w 0x292e3558a4a9a63 0x2e7a699c6330bf5 0x3269ac42509f2 0x255c5794d378862)))) (q (q (q (w 0x34e63438b1492af 0x1a9469dc0bd05b9 0x34fe2f786de9a7b 0x35062f684c90dc9) (w 0x1b9269dc3151a75 0x27bc4434d438bda 0x351e24c886e9a8b 0xd326a4c38708c5)) (q (w 0xc6469e4d4b8532 0x353618286f69a7b 0x1a8c36786110ded 0x22bc460889d117e) (w 0x147c1e985229a9f 0x225c27688c087a7 0x1f6c1a54d51915e 0x326a9c43b101a))) (q (q (w 0xac1dc4d5586e6 0x35660c287b69aaf 0xf346adc6cb19b9 0x35764eb84e309a6) (w 0x357e0498099044d 0x152461780211985 0x114c4d48b6c8043 0xac2294b6d889e)) (q (w 0xc1c6904d61889e 0x862d480209ac7 0x289a6b2c5ad1a45 0x1bfc0064d67985e) (w 0x7f41bc857e9ad3 0x75c5f343798c32 0x64c5dc83469ad7 0xe6e1cd85609773))))))))) (q (q (q (q (q (q (q (q (w 0x35622e0c5c10bf5 0x120456b4d598d06 0x2e863418ba09adb 0x22f26b7c2971805) (w 0x176c58048bd8d66 0x24846b64b018f76 0x35ce4b289489ae3 0x1dfa6bac19d15b5)) (q (w 0x21741e64d778cfa 0x2cba6bcc4e909ae 0xdc42284d7b8e2e 0x35fe26983cc9afb) (w 0x14c24e5c9cb0595 0x135c1e6440d881a 0x344e35186f31a26 0x26826c0c63f0799))) (q (q (w 0x12ac4cc46158c2a 0x1a8427186149b07 0x361635888c28c2b 0x152450c8933185d) (w 0x361e2a4869e9267 0x2e864528ba11165 0xb326c4c7d5068d 0x35dc4408d8b8f7e)) (q (w 0x1b4436983cc9b1b 0x114c1d484569b1f 0x36461ee85fa8753 0x36126c9c6d110b9) (w 0x2e865d08d958662 0xf326cbc6b31175 0x180c2be4d998c16 0x36761898b969b37)))) (q (q (q (w 0x140c4d48d1911c9 0x2b6c29883c10356 0x12142d7804b0832 0x1c6435186f311b6) (w 0x2a9419c86c909be 0x191c2a785989a33 0x165c32088be9b3f 0x23926d0c59b0b46)) (q (w 0xf3430d8845198e 0x1c5434e85510a06 0x1a8c37988db0b32 0x367c36484df0e32) (w 0x18841f385369b47 0x87a1f3c31b033a 0x356412e82610062 0x1c4c1f3889711ca))) (q (q (w 0x2e0c6cf8da30c82 0x3464456838908f6 0x1a8c46d86f30672 0x1b2410782c709be) (w 0x1d6212ecba10e32 0x153c1d643e7845a 0x33fc44e4d198c8e 0x36c06c861b046a)) (q (w 0x22e423283cd06ce 0x1c542a484f30a06 0x1c643648681075a 0x88a1d6cd1908ea) (w 0x6ac4c488e504c2 0xe141d687130a6e 0x12c20c83bb0782 0x228c1ac820f0b5e))))) (q (q (q (q (w 0x1bbc5528079066e 0xeb636487190de6 0xe246b68b831171 0x227267fc681115a) (w 0xd0c1fa861b052e 0x12a40bd8089079a 0x164c45f87130a6e 0x1a5434b8a8d1a32)) (q (w 0x12c20c83ad0782 0x43c24c8cff0b5e 0x2a9445182eb05da 0xf5c21e8359066e) (w 0x1f1c407874b0faa 0x1ed43de87450956 0x22bc23a82cd153e 0x1a0433e868304ba))) (q (q (w 0x1c64364820f058e 0x9764528ba11b0a 0x303446b864500ed 0x22fc6878641082e) (w 0x22e21d6c5af0a22 0x24ce1d689331aee 0x1c2c38784dd0819 0x1b443698593079a)) (q (w 0x22e2206c4850d32 0xeb44998d770d4e 0xb343a2887b081a 0x2e8435886830b5e) (w 0x363445f440d841e 0x1a0c2cb86410e17 0x1c3e5c188b91182 0x1a0c38785ad0e15)))) (q (q (q (w 0x10341c48b831172 0x169a206c20f1182 0x169e340867d1246 0x22fc1d686411231) (w 0x16bc2d388b91aee 0x2e843588cff08ea 0x1d1443d87bd0e96 0xeb61078683059a)) (q (w 0x17bc44e8c6f0af1 0x190445f8d110bb6 0x1a5435685a90b26 0x1d143a5887b075a) (w 0x103445782cd0f7a 0x83c16386831182 0x165a12ecd8504ba 0x164a1d6c5ad0c82))) (q (q (w 0x1c52206c59913fa 0x2a922d3c6c90e32 0x9746cb46ad91ae 0xcc4461425d9b2a) (w 0x230c19888a48e17 0x976358825d05ca 0x2442387c6b11179 0xe1463248bd922a)) (q (w 0x248e47d89109233 0x130422980bf112d 0x250436f49338956 0x2a360d2810c9283) (w 0x2a3254fc04900ed 0xf408640498092 0x11c423b88a6807b 0x217642e8a12951b)))))) (q (q (q (q (q (w 0x2e860fb805f005d 0x16524dcc2091371 0x13445064c658422 0x15f430c8605079a) (w 0x1b4c50946058d4e 0x19c404c86728c33 0x28362768bf48ce7 0x22742a881ef0019)) (q (w 0xa3c14b840d043e 0x216c32d86650c4e 0x365c33f85611062 0xaac3ba800c97eb) (w 0x154454147758dfe 0x357c1e0802d001a 0x11c10785af134e 0x168c2f58bf49507))) (q (q (w 0xe241ff8b831172 0x2b3a5facd97115a 0x228c168867d0d06 0x55c0ae810f060e) (w 0x225a637c683119a 0x29de0458c6f14ee 0x257c68c80fd0202 0x16bc541822708de)) (q (w 0x11c3ba889d17ea 0x22fc64480e1154a 0x83c34086830e2e 0x2a0e12e88931b2e) (w 0xdc42258a7d0019 0x267a225c6c90d46 0xb4445787bd08e2 0xf0408683590896)))) (q (q (q (w 0x1341138d5f012a 0x38434086830b5e 0x365c10782e3154a 0x2832225c25d1126) (w 0x10bc1e688e51352 0x1a8c68988e916da 0x29342b1499f8d92 0x267c457835f18df)) (q (w 0x2e0c6cf88b91b42 0x11c3ba88ad0712 0xb8c0708aa50896 0x224c163867f0d06) (w 0x112e6cb820f04ba 0x89a67fcc891b2d 0x16bc4af8d1914ee 0x3f423786810d06))) (q (q (w 0x224c10781030202 0xa9c468468184ba 0x1a045fa88bf14ef 0x40c5528775113a) (w 0x112c67f80e301c2 0x224c6cb820f1506 0x76445c444b84ba 0x1dd461a889d0b52)) (q (w 0x83c0708aa5008e 0x1a0610782e3039e 0x2a0e1ac8c6d0dbd 0x30bc1e085ef1172) (w 0x2a544d38d5f117e 0x227433f867d0b5e 0x31b610780470eea 0x2fd4636880712bd))))) (q (q (q (q (w 0x1dd444e8a77117e 0x3844608aa5008e 0x19f467f844b01c6 0x224c6cb8681041e) (w 0x17ac535444b84ba 0x139c26f80d497eb 0x1c642d78adb17a2 0x267c56388ae81ab)) (q (w 0xe245c18d9f1172 0x1eec47580d5115a 0xb1c341810d05a2 0x22740d780750d02) (w 0x22fc10780e10eea 0x38c552804714ee 0x224c6cb871919fe 0x168c5fa40d584ba))) (q (q (w 0x22b41c48b831172 0x354243848b115e 0x1dd453b889d117e 0x38c0708aa5008e) (w 0x365c107867f19fe 0x112c459825d1126 0x112e4e9888081ab 0x227445f85ef13ed)) (q (w 0x2a94023877514ee 0x230467f80e301c2 0x365c107868101aa 0x974449867d0d06) (w 0x8cc11b894e81ab 0xf6c00b82350e6e 0x6be0d788b28467 0x2ec12ec0af0019)))) (q (q (q (w 0x69433fc1050cfb 0x361406a88a48d03 0x1a0e18286f081ab 0x268a4cfc1a500ed) (w 0x55a4d1c6a103e2 0x67c03b49f78116 0x11c553419f835a 0x361419880d495b7)) (q (w 0x83c60d822681ab 0x33fe0d68aa698db 0x228a688c9850cbd 0x106c55a42f985f2) (w 0x34661fb839e956b 0x35661cf89f10815 0x35de1d189f10071 0x228606a86b11141))) (q (q (w 0x363600f802d0775 0x2eba632c55118c9 0x2d5416d4d958d96 0x33ca5aac98105ba) (w 0x3686107855103c6 0x1aac16f81f31931 0x1e165a487849b47 0x2b125a4c1a50511)) (q (w 0x369635b87b90d1e 0x2ec621cc430019 0x10bc42f4da7815e 0x1bdc286c50d1846) (w 0x3484367872d066a 0x2e7a690c4ed0d46 0x30ca6d4c8af084a 0x249c57a4dab8d6e))))))) (q (q (q (q (q (q (w 0x2d226d7c83f1b5b 0x1fec1c84db18202 0x1094443888d11c2 0x36ce4b689fe8723) (w 0x2a5a6dac18d1b55 0x2a5e2ca85970a9e 0x574206854f1199 0x24ac04580fd0c4e)) (q (w 0xc1c69582e31b62 0x194c57a88c11146 0xe1423188131112 0x83c23788bf152e) (w 0x194e21288c309f2 0x38c0cc8da70209 0x16bc113865314ee 0x22cc107848d009a))) (q (q (w 0x209451f4653915e 0x13e46d44a978df2 0x22cc2378653112e 0x211431046539186) (w 0x275c37a869b0d96 0x4cc21b8d511292 0x2bd24a4c8c10d46 0x228c14b85eb15be)) (q (w 0x252418d8307113a 0x252645f88b91182 0x27ec56fcd1d10e9 0xffc2d189490bd2) (w 0x230c45288bf0e5a 0x29da4a4c8b91166 0x83c17181770206 0x252605f89489a3b)))) (q (q (q (w 0x24dc17180d71749 0x6345de8821101e 0x347445f8949112e 0xe2445684f91706) (w 0x229446186530912 0x194e237820f1166 0x252605880c10019 0x2902697c6a51a5d)) (q (w 0x1694304837f005a 0x369e308872c9483 0x2bd444c4db78dee 0x36e6034800c9133) (w 0x29026dbcdb70de5 0xb0406e4a4187d2 0x2ede27c8bb69b77 0x1d226dec3051649))) (q (q (w 0x10026dfc17f0312 0xc6c6b9418b8316 0x3846b444018d46 0x2ab26b9c2e31a56) (w 0xc044674aad897a 0x6346194dc18d4a 0x370e146840c9867 0xb8c07086a5191d)) (q (w 0x338c0064c8f841e 0x371e34a85511b8b 0x372630485b10aed 0x1cb26d3cda70de5) (w 0x1a8437b86f30c12 0x37363b980dc9b97 0x1232542ca8500ed 0x297a6e7c3071a42))))) (q (q (q (q (w 0xd1a52fc8d511c2 0x249e4518af5124e 0x146a341c6cf0d05 0x654413894f07f2) (w 0x21dc5f8887f0306 0x65635b84f91222 0x36921fccb8d13fd 0x1eac36c451b898e)) (q (w 0x158a5c6c5450c66 0x2e3e29f835f171e 0x325f8c0410019 0x37461718da58412) (w 0x12326e9c0af0176 0x18cc5714dd5886e 0x19fa571c70118fa 0x225c1718db10412))) (q (q (w 0x10dc23784f91b52 0x8a233fcdd5009a 0xa9c42889c115ba 0x22fa428c04d0b6e) (w 0x228c69488511402 0x27cc409888915ea 0x38c08088bb09f2 0x375433f80d701c2)) (q (w 0x267a080c65308de 0x694082467f8332 0x2b764f1899f808e 0x18cc1954d29817e) (w 0x46c4bb80dc9b63 0x11ac545809f02ca 0x22343e687fb05da 0x1b0c57a82bd111e)))) (q (q (q (w 0x3a40998d291146 0x1cda0b2c4f908de 0xa7416881d103ae 0x1fc43d9816b0222) (w 0x1afc31a83c5129e 0x1c0c4f487050692 0x62c1e987bf0fb6 0x20644078821183e)) (q (w 0x13e465c838708d6 0x298c2c64111831a 0x19d430488b882d7 0x5ae0b5859b0b3e) (w 0xd24291828f07ee 0x203c3ed87f51042 0x1a143138819102a 0xe1c3818705195a))) (q (q (w 0x63465c88bf09f2 0x3756139859092ef 0x1dcc40b87650c66 0x2aea6ebc0dd0ee2) (w 0xe1c5cd85910b36 0x2aec313816a9577 0x375c0af8077008e 0x22fc1c380e9051e)) (q (w 0x10b41fb83491972 0x62c29183d30d16 0x1fd42358a8b08c6 0x222c3ed87fb104e) (w 0xccc4bb888f111a 0x5ae0c684f9070e 0x44c04f868b1bad 0xbb423584630316)))))) (q (q (q (q (q (w 0x1fec41387f50692 0x12fc25887db0f9a 0x254c447888d1116 0xe1c3618af5057a) (w 0x228a0c5c18d09f2 0x59444b818b02d6 0x22b41c3846f01d2 0x22bc32988bb12be)) (q (w 0x25de27c8a8682cb 0x1a3c69487851145 0x11ac545846307ba 0x23ec3fd89fb1222) (w 0x223c443888d0f9a 0x1adc6da889712ee 0xe1c23781651182 0x194c45d895f115a))) (q (q (w 0x4420b2c8af09f2 0x13e423588131112 0x2a1c4604111870e 0x228c08888971b9e) (w 0x11ac409888915ea 0xe1c27c816501ae 0x227c45d895f115a 0x406329846f0202)) (q (w 0x267c082819900ed 0x1c0a0b2c0410176 0x66640784630d0e 0x2522080c1011149) (w 0xc043c2c2dd1302 0x31344bb49818d4a 0x7b444e8d3d1182 0x1aac16f81f51172)))) (q (q (q (w 0x13040ca4977818a 0x1fec55c82ec832b 0x1b0c447888d0f9a 0x230418088a315ea) (w 0x18d44bb8897032a 0x167c0878b9b0c66 0x7d446988b912b2 0x1aac06282dd05be)) (q (w 0x22b424684f9070e 0x23020cac8bb08de 0x2a2e69e89778c4a 0x2bd4451898112ed) (w 0x225c49c8821126e 0x6544af84f91516 0x656080865308de 0x2304329c625115d))) (q (q (w 0x234c16f86a50d56 0x4040ca80e101fa 0x24dc0cc4101914a 0x1cd43ce8206832b) (w 0x31dc1538c7a8333 0x22ca4bbc3731742 0x83410f41018202 0x22a645488b69303)) (q (w 0xe1c44687fb176d 0x2fb45e148b795ea 0x2a4255cc42506be 0x2aee071804d054e) (w 0x2ede0f08867043d 0xd1a080c1011185 0x1eb43e54bed9b66 0x12b627b84ac989b))))) (q (q (q (q (w 0x1a7a63bcda9112d 0x36da694c6cf0d46 0x13b444c88730636 0xc1c69048998d46) (w 0x108c1c3846c9a43 0x1a9c1b78933115a 0xc6c43986f688db 0xb6a499c6a309da)) (q (w 0x253a6d4c6a50602 0x10d26e7c3d31192 0x71c34f82f5094a 0x1b3c16d800b0aa2) (w 0x71e3528dc10602 0x228c0e38d1b1181 0x147c410893715ea 0x225c0c684bd08e2))) (q (q (w 0x71e27c88af1516 0x13b449988731b4d 0x24ce35180bf0636 0xb2a545c41b077d) (w 0x1f4c49b88d513d2 0x28026d3c3470fa2 0xe1c5df4a01926e 0x2dba5dfca5508ee)) (q (w 0x80c5df4b6f885e 0x9042a585d89b83 0xfe615e83f89baf 0x42c0fb80e10019) (w 0x11c0d289c10452 0xccc19a8077054e 0x32e44564dd98b66 0x377645d8ddb917e)))) (q (q (q (w 0x22dc4514ddf8b66 0x2a3445bc8ad115e 0x30b44d74de19176 0x284422988690862) (w 0x37646f080bf09da 0x22e40808ddf1bba 0x38405781089423 0xe340b68976985b)) (q (w 0x16d44dc800d0176 0x284445c804d185a 0x35c0b549778202 0x22b444b84770222) (w 0x11dc0c541119176 0x22ec45688a3112e 0x227c07481118222 0x42c04b828882d7))) (q (q (w 0xef41b9800d01c2 0x1342da89b9077e 0xe34508c8b90317 0x5ae080897702d6) (w 0x227403b861110d5 0x73c0ec8335054e 0x339c19988bf12ef 0x22b445788b71972)) (q (w 0x376644f8a8d1176 0x13e40ec819519c1 0x14fc23b859f070e 0x24cc45d88ad113a) (w 0x37640808a0d06b2 0x227c088816b113e 0x694428411181d2 0x317c19a88bf00ee)))))))) (q (q (q (q (q (q (q (w 0x2c6457a4dd98666 0x376445186c3057a 0x22ec457853f084a 0x2c6644f804d185a) (w 0x22641a48297117d 0x20b441b89370fb6 0x28341ac80bf0ace 0x17642cd85b70bb6)) (q (w 0xa1414681cf1306 0xccc1e68cf31312 0x5ec217800d041a 0x21a41b8836b00ee) (w 0x5b4086845310e6 0x13b450689330092 0x4046168b19017e 0x444026816b0aae))) (q (q (w 0x22bc2388c76850b 0x32499c4f91133 0x30c0064a0d9382 0x2644084896b1633) (w 0x16dc5454c2d809a 0x1dd465e889c9517 0x2e645008203105a 0xccc03b8a8b117e)) (q (w 0x8dc0ee873498ef 0x2144a782d10ec2 0x10b4291811304e2 0x209c1a482ed13d6) (w 0x1f6c3df87cd0f56 0x221c44684bf0962 0xaf457a8953111e 0x14fc63b88a30d86)))) (q (q (q (w 0x344a11bc18d09f2 0x227418286830c0e 0x28044168cbd0d07 0x1dc545872d117e) (w 0x2aea500c3330d9e 0x116c52788bf0b6e 0x221c44587ab0fea 0x228c36182bd15ea)) (q (w 0x38407182371402 0x225c29f8c2d01ae 0xa14499838d1176 0x4040b58111009a) (w 0x26e46aa4111913e 0x22e42da83bd02d7 0xdbc2da83bc846f 0xa9c5038a0c850b))) (q (q (w 0x18b4458445b8b6e 0x116e026845a9163 0x25da500cb490215 0x22b445b8ce70666) (w 0x22bc62f88bf08e2 0x16dc55d8a0092ef 0x317c45f8977009a 0x22bc35088b91176)) (q (w 0x1a8c44f89330d46 0x3302088c1010222 0x189c086840d0176 0x34ac4958047034a) (w 0x204c4448af51146 0x83c212847108ce 0x2f3420640bb89f2 0x2fc69088691257))))) (q (q (q (q (w 0x38c05d88af1aa2 0x4cc17180d701c2 0x404088820f0db6 0x16a461789a68177) (w 0x203c49b8ba49267 0x2ef4456497789f2 0x29dc11388bf0b5e 0x21a46e14a01841e)) (q (w 0x280402380fb00ee 0xb8c0718349051e 0x208428f84ab041e 0xb8c06b89770fa2) (w 0xb42410c4f9041e 0x1f4c49b88d513d2 0x73c14783490fa2 0x1342d789a7044e))) (q (q (w 0x22644108477115a 0x227c44b84f9031a 0x2ec0808111041e 0x267c14440bb914a) (w 0x22bc088c0bf020e 0x116c45648218c4a 0x11ac2368d23070e 0x223447d87fb13f6)) (q (w 0x11444518af5110e 0x21dc03b84ab0666 0x13e435b817b034a 0x35c31288af017e) (w 0x230441080e301c2 0x11ac4948d1a88db 0x43402688ad070e 0x22bc05f84f908da)))) (q (q (q (w 0x230441080d70c4a 0x22fc28a89fa88db 0xa1422d82371a46 0x11b423b88ad009a) (w 0x1adc41080e101c6 0xa164608625115e 0x22fc1fb85b7077d 0x22b458a8521009a)) (q (w 0x21fc23b8937104e 0x29bc2608db510ea 0x13e41428897031a 0x230435b88bb071a) (w 0x2e0c6b28594850b 0x89c3f6810c88b7 0x116c4fe83890756 0x2fc2288869081a))) (q (q (w 0x244453784ab112e 0x22bc44388fb13f6 0xb8c07186251376 0x230435b8285041e) (w 0x2ee45280bb0202 0x22ca142cd3908cd 0x370410f40bb8176 0x5b408482a701ae)) (q (w 0x87a1d5c0c103e6 0x2efc22dc20311a6 0x42415380d701c2 0xa9c22d446d82da) (w 0x374406b80e3177e 0x22b41d5846d0162 0x22ec2d988b909f2 0x38c1448c188757)))))) (q (q (q (q (q (w 0x42222dc2a70572 0x8a2236c0b101c2 0xeac28ac45b11a6 0xbc40e643ab88da) (w 0x8242a6852199e6 0xb6c060800d0fdb 0x20860fa86a905be 0x22aa44cccb9117d)) (q (w 0x22ec44c88a718be 0x11b41d588211152 0xeae45981010176 0x16cc16f80c1118d) (w 0x7cc114482183ea 0x62c2db845b12fe 0x226662f88be88b7 0x22ba453c8b9115e))) (q (q (w 0x229c45d48a988e2 0xe340c5845b1166 0xeae1d581010176 0x11b41de816b12fd) (w 0xb7c6728b8482d7 0x71c22dc0c50d56 0x116c1d588b308da 0x71e05d810108da)) (q (w 0x22dc00682091a55 0x11c0208a8d1176 0xeae0e388b3009a 0x2c40708289020d) (w 0x11c05d81010756 0x34dc64c43ab838e 0x1aac16f81e303ea 0x3160268041018a)))) (q (q (q (w 0x34ac0708da10019 0x3141d5820f05c6 0x4040e38041008e 0x116a05dc8a50176) (w 0x230a062c0c508da 0xb422a41018176 0xe4468d41c79932 0xe021c8c4f90976)) (q (w 0x284c22b4027804e 0x372c587869b0d9a 0x240c48843ab8d46 0x1fe03f852488b7) (w 0xef64bf802d0779 0x1c420287b30539 0x2d6c4434071810a 0xf32202c6b7150e))) (q (q (w 0x7e23d9c12319be 0x11f451f41f98182 0x2f545d9870088fb 0x22ae2a88d28914f) (w 0x17ac14b88b5158d 0x22de4a38348916b 0x1c2463c297147e 0xb3a038c52504ea)) (q (w 0x22fa167c367137e 0xa3c14b82290b6e 0x17ac1ff88f09207 0x7b451048f18b46) (w 0x10e24bbc897113e 0x26ee41886f9175a 0x304c16949bf90f6 0x7d46d14a018e92))))) (q (q (q (q (w 0x1aac64d4a0785be 0x1a8c21789f8941b 0x28862a58d9a93f3 0xb7a55dc53f109d) (w 0x362c4474b498162 0x24dc5dd4b5b95e6 0x28025c2c62d1072 0x2df459a4a0182fe)) (q (w 0x256e061895a96fb 0x19725d2c0bd18a5 0x2eb63b0829317aa 0x36dc1e6869710bd) (w 0x28a443588cd0c36 0x28a636780650556 0xb9452f87d31661 0x224c45988af08fe))) (q (q (w 0x1d4c01d4b318202 0x2c245304bb38e6a 0x27a2584c8b305ca 0x32fc27987d1126e) (w 0xb944f18a29068e 0x227418388b30326 0x22e458481cf03b2 0x12f444b83071b96)) (q (w 0x228c3678b310956 0x22cc457819316ee 0x24c2514c1011126 0x334c4604b09841e) (w 0x404459889305ca 0x1bda514c8af1452 0x208a598c4ef0c36 0xff42924bbb94be)))) (q (q (q (w 0x1ec414e43fd8972 0x181c1208264853b 0xb3468282d28483 0x1d143ea88c48973) (w 0x16923d8c2e517b6 0x196a2d2cb2f1482 0x12cc594465b98ea 0x290646a8d0d059a)) (q (w 0xace4f182b310d5 0x290222dc4c708b5 0x2be2435c8fb180a 0x1b3c4e64af9980a) (w 0x2ca651488a4939b 0x227a5dec1011125 0xf544dd4c139652 0x7d445c49bb87a2))) (q (q (w 0x288e5118b54985b 0x2332629cc130d4a 0x225a4ebc9d71ab6 0x2ef423f8c531a6a) (w 0x31d64d2889c98a7 0x1dec413807f01ed 0x87a03fc7d50fb2 0x254a63bc177054e)) (q (w 0x228c3618c9b89f2 0x64c23f8897097a 0x314c1808319177a 0xa0c5324c139826) (w 0x304e60988b28507 0x26ee2f989bb1511 0x178c1af89bf0db9 0x14944dd894f0812))))))) (q (q (q (q (q (q (w 0x200425d86b7095a 0x270c36e44ad8ed2 0x26ee54c80c69003 0xd224dfc5b31171) (w 0x1f6c413870100e2 0x21d4440887f126e 0x82467940719222 0x13dc27e80709387)) (q (w 0x230435b84bb12a6 0x1c65de847f0326 0xfdc25689bf0cf1 0x189c1478291052a) (w 0x209c38083490a4a 0x220443f89370fb6 0x244427e88bf10ea 0x1adc25d895316f2))) (q (q (w 0x2ef423f81931182 0x1c6609872b00e2 0x1c0436e86271361 0x1f443e9893711f6) (w 0x183433d44ad8d6e 0x176c400870089ef 0x1adc33c867b0c4e 0xbf40fd82da89fb)) (q (w 0xcfc21b80708dbb 0x1bec5de40718df6 0x16b445d4801867e 0x22fc27e8ae31363) (w 0xd2432c828f010a 0x14941fb87df0e02 0x1f4c41188870df2 0x1adc488899710f6)))) (q (q (q (w 0x12ec23f84050326 0x1b6c19f872b1002 0x26ec44b44058df6 0x31c44b44fd913a) (w 0x23046d488a28e57 0x326a544c1cf1377 0xb6c18c8897097a 0x23044dd86a50d86)) (q (w 0x101423f8193039e 0x2ca444f880100e2 0x1c637d833f086e 0x1d82202c1eb13b5) (w 0x1c44594801831e 0x2b8e2f78c3e93b7 0x163a5dec5eb1a15 0x11cc1c38aa3170e))) (q (q (w 0x227457188be970f 0x2b8e10f82a71176 0x26742fa88331909 0x22ec456889d1172) (w 0x22e45b388be9827 0x122c1de85b71176 0x7c0f781f71826 0x3200fc1cf0d6e)) (q (w 0x1dc05184191aae 0x13460c810d0216 0x33a25b3c91b0916 0x12cc3704c538b3e) (w 0x177c47d88171937 0x2bb461f88870bda 0x24643804cbf8d6e 0x21d440789371546))))) (q (q (q (q (w 0x342c3618a889233 0x2a2614b85eb17ee 0xa9c03b828d0cf1 0x28bc4d74cc182ee) (w 0x11cc6a44cdf8c12 0x34ec44b4ce9884a 0x7b45d24d05913a 0x30fa44ac8951136)) (q (w 0x1aa4682489b8bd2 0x2474643889b112a 0x1adc576888711f6 0x20c451e88b8912b) (w 0xf125d2c6df10f6 0x28f431985f309fe 0x24dc4188a870e02 0x341635b887510f6))) (q (q (w 0x22744bbc31512ed 0x341448e899d112e 0x224c45c82e70f8a 0x2082682c6b7058e) (w 0xb7c45f89490a9a 0x3414410c1f50d52 0x224c44a8437071e 0x16dc23685149a0b)) (q (w 0x22b445f848b009a 0x258e2db89628a2b 0x276c44a8d050a29 0x79c46748959126) (w 0x31f20f3c6a5062e 0x6ec4018207126e 0x11cc4a48a3918a6 0x20e45a78816919f)))) (q (q (q (w 0x2e3c41684c5096a 0x233c16f81cf0ac6 0x14fc2128473070e 0x233e45c835f0b3e) (w 0x2fdc2f085f10789 0x20842d0829716ea 0x228c3618473119e 0x225c44e87a10602)) (q (w 0x1f043e187c50f0a 0xb9c3528d3d134a 0xb1c44984371182 0xd22173c38f112a) (w 0x1bf42c443c5852a 0x1bc42698c228be3 0x1b0c45183010372 0x1bf639086a50d6a))) (q (q (w 0x166c45185eb1621 0x11b40b58301046e 0x33943c28297071a 0x122c44e8515009a) (w 0x230445686a503ce 0x6241e2416b8b02 0x2254173816a8313 0x5ae44989db086e)) (q (w 0xb9e26389151239 0x2f41e2ccf5112d 0xb6417f892a8f83 0xb9c3e088971b8e) (w 0x109437d833f0d6e 0x25223e0c8d308e6 0x23046478da91b42 0x5dc07088d30f82)))))) (q (q (q (q (q (w 0x22e4107835f05c6 0x316c19f86fb1176 0x323e0c38f0712 0x1f0e34a855119ca) (w 0x252410885510a41 0x38c54f452185b6 0x122c48d8107021a 0x1cdc16282ec8f8b)) (q (w 0x95c6df813500aa 0x1f6c3e687a90692 0x2c40ff8520912b 0x34c40ff45218d52) (w 0x1aa43e282df0426 0x7fe45d88ad0a42 0x22b446985af1869 0x1f0c206828d00ee))) (q (q (w 0x83c171817701c2 0x5ac290c7c11176 0xb24431416b9126 0x20c0cb486399ce) (w 0x24745a283490cc6 0x1f4442b88750a02 0x2e1457885ed0f26 0x168461f8b75197e)) (q (w 0x3f46e941978c5a 0x213c37c89ec8f27 0x36ea48ac87510f6 0x6544278aa30a02) (w 0x3562495c425101e 0x1dc43ff892b0fc6 0x2d842f185f3102e 0x226c2cf835f174a)))) (q (q (q (w 0x1adc28888b90a7e 0x276c1c3846f113e 0x14440cb4b1182d6 0xe1c21286b713b6) (w 0x1e4c56e88a2832f 0x33d404f889705da 0x1fc43b8884901ba 0x227c1b0835b102e)) (q (w 0x130c55e4add81ae 0x18cc56e89f10872 0x31f438084ff0a02 0x6543f386f91546) (w 0x21ec3e3880f126e 0x109423786b710ea 0x2d3e0b58893070e 0x384082821705c5))) (q (q (w 0x2dd600f81e5001a 0x1dc4006809d01b9 0x264408288170082 0x1c0428080d70c66) (w 0x203c49b81951546 0x200c21e4b8f9126 0x2dd42bf8359171e 0x130c25981a70f26)) (q (w 0x27ec37088970bb6 0xe3c1c58b4f123a 0x16cc1c384250d6e 0x276c4498197117e) (w 0x22ec588843708de 0x374261832a969f 0x213c48a82c113ca 0x1404319858315ba))))) (q (q (q (q (w 0x33a4551870109fe 0x1adc3e3880f126e 0xe1c212846f113e 0x15fa195c16b1126) (w 0x1e4c5ba8583921a 0x27ec44b85db034e 0xcac4018875123a 0x1adc1c7838b169e)) (q (w 0x65c45f85b3084a 0x10dc23789db1126 0x1f92195c8bb1622 0x109455e89f10e86) (w 0xc7e18f815c8e87 0x1e4e239835f10c5 0x7c0f2825d16e9 0x41c12e8896803f))) (q (q (w 0x83448d8cf51882 0x2a8c06b82e31322 0x11cc35b89db101e 0x69c00f425d870e) (w 0x27ec44b85db0b06 0x9744018875123a 0x1e4c45c85b3084a 0x11cc0cb88bf0d6e)) (q (w 0x224c1c7838b0656 0x10dc0b5889f13b6 0x298c575401f9176 0x10441bf41979072) (w 0x19c45178a9b0aea 0x22e435085b30c12 0x35c3138721032e 0x2e145518701117e)))) (q (q (q (w 0xe3c21b880f126e 0x35c531425d870e 0x1fec3fa8aa30b1e 0x18b4576888d1116) (w 0x182451785748657 0xe2e35087210b66 0xd641c5832b117d 0x2e9a195c43d070e)) (q (w 0x2a6c1bf83c90822 0x1c84304838b145e 0x167c2d088b9117e 0x160e45d838f0b36) (w 0x1a1441c85f10329 0x2eb4125827a832b 0x62410182970ec2 0x2074171800303be))) (q (q (w 0x2a8c06b80dd05a2 0x210461487fb0a02 0x1e6c31685891086 0x205c3fb88bf0ee2) (w 0xd641b0835b0716 0x109446089db0a22 0xe21e88b9070e 0xafc3b987a1040d)) (q (w 0x213c4958aeb18fa 0xe1c2128839126e 0x200c51c427b8a7e 0xcaa3b8c27b0be3) (w 0x10944ed825d1006 0x227c3b888b908e6 0xa12ec47302d6 0x215c51c8473084a)))))))))) (q (q (q (w 0x6543da87d11006 0x1a2434286bf0d82 0x160c239838704ba 0x227c45d801f1182) (w 0x5ac4ed86fb086e 0x42c106891a8007 0x226c45f401f85c6 0x3841c6823712c6)) (q (w 0x976026848b1176 0x227445187751a55 0x1fd465e82bd0e0e 0x221c445882f0f56) (w 0x1674316853f15da 0x2edc458889c8657 0x228c1998b670412 0x258c45f832b0d86))) (q (q (w 0x38c1c68237084a 0x22ec44f801f01c2 0x22b402689db0916 0xe0b588930006) (w 0x213c1648b0513d9 0x1c04313840d0a7a 0x17c445c42c9926e 0xcae1c7838914ea)) (q (w 0x16b453b8c6517e1 0x1dd45fa889c8be3 0x1b0c4518d2b008e 0x168c19582c90d0a) (w 0x22e41af85f1117e 0xe24212847314ea 0xe3c17180e101c6 0x164c89f041e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,69517920632307389408157720),(2,220454363217924),(9,26598766346968594762637317),(13,15975186632399147565061),(15,1013428673683046536),(16,73752998423688710441861266),(19,1026932878649893005),(30,7969714099905478402181),(36,7969898749689559416977),(56,8264713367052251471937),(63,794786825066937048360963743761),(80,15975249690491451785235),(84,10403119255),(93,9371954901324368175222),(98,118761551470745),(99,99516675235989),(100,6641399885817031630873),(106,974901),(117,76473007546184552854880396),(128,1144037463540572278),(136,972894628037730454),(144,75566055071195379098968221),(147,959369535705784467),(148,1013430326977323167),(150,102265051635858),(176,792376530320781444725915140127),(178,783712657094131845),(181,54708579342028182018007064),(182,972864940955304072),(183,11476934800),(185,8560194582591138570249),(187,1360031),(196,1441187617906597905),(197,1031443075414147225),(202,1022576860382927395613070524486),(203,124827125429913962811039814),(204,207187025617633284),(205,106114550341789),(206,123706736386205),(207,106114550341785),(215,88520954880096),(217,5192853998051396058752934149816464),(218,1008911880453062808),(220,9445872510601608790204),(225,124825391170226766032961571),(227,604183655912936430039031128212),(229,128655344099495),(243,139100369035417),(252,846776247359053957),(255,628942759262045740982831202376),(261,127006143783075),(281,222850063218666273810692571149),(282,119686976898087566174306320),(283,7969898772229077925988),(285,10994759392781251469346),(287,842268249014116476),(288,76473228907119484884852900),(302,69521536567981994719305853),(309,14056905430107817402404),(317,562167574122569583809318834623895816282136),(318,1053944579265757355),(321,56494705144215067146147939322302185500),(322,7748727257969558015385141793980438),(324,10805756048),(325,131407210209416),(333,2361403943108284235792),(334,4132291374184401190928),(336,1153027620096811168),(337,132503030833310),(338,12953460894),(339,16174686366),(343,8707732492637753811089),(344,72845197092188885391384712),(345,8892393595856011690141),(349,72544109330914749225156772),(356,571982705457004053900946907193),(359,250090487439994155861417541637),(371,37783433264874648796430365),(380,106115556941882),(399,41875144472762850141763870254815150220),(404,12953542800),(442,73752924623208766164541603),(444,1044961021390069893),(453,1139543212245655748),(456,38388006990260991934767177),(461,881445952695004046505510469641),(468,73752592523266994701131924),(469,5152358506206670995293271810867348),(470,1148550411634393254),(478,574473094970082794893888233608),(482,702630269534511177),(489,12986944728738331992096),(491,1531272257522516045),(496,126941195970631135958433804),(499,1541609220404164652870729489031172),(508,302093036513242584691908190244),(510,106389641527145573804253216),(512,9445872493554614640766),(514,9003074085041038860451),(515,500951473975629049350865408352281589841936),(518,130857387704486),(519,72846488485888830138253452),(522,9445818464105129156753),(537,9224371956933029175443),(549,209460522270756),(552,990910679573102740),(556,869294244891959444),(557,38388006841624609897578525),(566,972877035583201416),(574,106389641527147772827476000),(598,6511250239996493935266086142263388),(599,14611532742964030554209),(603,208915598630941),(604,1788098380615295021),(613,32040076413534074370097180),(615,4605269960899894192796785007406351595700633604),(635,77380144830940816776495277),(638,842272646120177692),(642,7674638256168252833925),(646,42208120912559538892810846148895162525),(650,1013409432229249096),(651,846786653761943451193435234326),(653,38388006855146403896139805),(656,6678410475251679535169),(686,20771662180295334282184937491929669682),(696,604185167217784900915444359316),(700,1062976521021980845),(703,1062977070777794724),(705,76776124633981873208238153),(722,5192923331761572853466408125366472),(723,1148557009174143198),(736,33853944789827131434958891),(739,129359564199774646644260906),(747,1724948480231096362),(750,13134590746069945851940),(760,8892371083904182067346),(765,33853944816854227697106988),(766,77380661380310577234706608),(768,4888526236156368524870305942093964),(770,567044850603520120252123160740),(778,9445881522747860590797),(780,9408970009756571443397),(783,1135039063399366828),(786,69827377766485),(798,1085496718383702182),(802,9445881516150992011439),(809,116556756394081),(813,279807698323500494243930701860),(825,9445818464107210014865),(830,89070979195029),(831,95668317429913),(832,5977452229146098933896),(833,77380587633871625771245612),(840,15790962431127678763058),(854,9445881516151394861281),(860,208915598762085),(876,1873567272162738286),(878,1099004215710621869),(890,1153060608667254972),(892,3449173),(894,9335137992514435276923),(895,95118897062021),(898,210015244632158),(899,13208620927740181020773),(901,1581182),(903,17047535735),(917,99516675170332),(920,145687572529156),(921,213862125879372),(922,216056316706820),(923,218255339962372),(924,47189460020232768692447889819967815684),(925,15827612679809471152133),(926,130857454854307),(927,224852409729028),(928,76473561133178541206511773),(929,172881056776386723561452542689712953393198),(930,3449141),(931,15680038727219794739205),(932,217706389553168),(933,3514709),(934,213858098855952),(935,3547417),(938,3252489),(939,3350793),(940,22971287808256118655918084),(941,3219725),(943,15384953880132746133523),(944,215507366297616),(945,15237379927543069720595),(946,220455168622608),(947,15495688377875262816278),(948,224853215133712),(949,15680227885003563155494),(950,15790908349445820465190),(951,129661279064764051601522700),(954,779214004799283336),(955,292182262275106971592597643286),(957,3449113),(958,3514649),(959,1711436586065731685),(960,7971249444725963217195511197171739),(961,52174024439606996133911289381980880912),(962,134153036538009),(963,1228902),(964,3416349),(965,3547421),(966,126035018195834416413818922),(967,128452869835063674763231274),(968,29015916919841163728584720),(970,124826092376219787239112746),(971,2535571103424877847793002120101892),(972,3252517),(975,3252519),(977,4482947375374627096552869110947985),(978,3416365),(979,3481901),(980,3547437),(981,15385134061506068627506),(982,15532708014095745040434),(983,15938536383717355175986),(984,4169256927073287905305),(985,619035913626977496358974627987),(987,26598434305576367502336008),(988,37783433251347905049411613),(991,3547445),(992,54709538613261758752170049),(993,1040456320640295058),(994,1013420428755148948),(995,3383611),(996,3416379),(998,3547451),(999,950371684984594581),(1005,3547457),(1006,3219781),(1007,1531272257522507853),(1008,3219805),(1011,3449161),(1012,3481929),(1013,1044945627421900945),(1014,9371977419324921249955),(1015,33854018603831622046941233),(1016,217710416576588),(1017,9445818463005819084976),(1018,3481959),(1019,224307486343244),(1020,3481969),(1021,3514711),(1024,14462540113055049826329),(1026,2535519103596072255525511036608534),(1027,68727664812117),(1029,4612172455571360464925),(1031,3383639),(1033,3449175),(1035,216061149134924),(1037,1139532766214004890),(1038,6896326306411387140990414600421404),(1039,563009331009069092),(1040,8449563658843287920752),(1043,3514721),(1044,1783634368037486621),(1047,3416421),(1048,3449189),(1049,3121509),(1052,3383655),(1054,3449191),(1055,1441205211435040797),(1058,9003078578194030895252),(1059,4949435369223912697051987509067924),(1060,218256615301124),(1061,8449599696438547857609),(1062,3726688208735562776580),(1063,15237560108916392214578),(1064,72845196943561851082522769),(1065,201763470950416),(1070,9224403481030506987717),(1071,8191345281055680061597),(1074,102815948365977),(1075,11879686302),(1076,1022438076189417620),(1077,1032479774832158903319765819396),(1078,77077913394053208400593041),(1079,37783101318059661837344798),(1080,77077913344507014825640081),(1081,1130524467246309524),(1083,37783433305411993916342304),(1084,56523776100114064710279313),(1089,3137845),(1090,176475576139829),(1096,900799649261617176),(1098,589389332424662325918541042288712573272093),(1100,8855009169164888449109),(1101,572025879736934501),(1104,17047126135),(1107,7748194941032397636695644373762064),(1108,14227873881),(1109,9335092949923038453923),(1112,38387564200851425974460461),(1114,279804977834492407918379769892),(1115,194068164771872),(1118,38388006873162453619458116),(1122,1441214007528063021),(1123,279803768724218863350991659040),(1124,12986944727089064181789),(1125,106389641527145573267013661),(1126,139103926198429),(1127,35901412508637963714190611197681139232483612106781),(1128,132506654736520),(1129,12148056210),(1130,3416373),(1131,9445818464106941522065),(1132,208915598770235),(1133,9445872513899808170197),(1134,3911115109376611991556),(1135,139103926231261),(1136,3416405),(1137,1445706063827083346),(1138,1148521820909306012),(1139,125907571843236),(1140,139103926198485),(1141,3481957),(1142,2924853),(1143,1697253590914048327684),(1144,111225344823623436009480237),(1145,1053968771944571045),(1146,9445818463007228207249),(1147,2941285),(1148,77380144799411771899379857),(1149,3416445),(1150,3121473),(1151,37783433305407044301815833),(1152,196267188027424),(1153,7416329782741281677357),(1154,584378427639960483573290868876),(1155,169328750559285),(1156,4612172457768638652452),(1157,1085495064686436497),(1158,1531332181107581010),(1159,11363649243757330972717),(1160,208915733127260),(1161,1711506405389639781),(1163,2656538328690782707716),(1164,63309189390263138891964359876153090070),(1165,123706736386201),(1166,1711436586065502237),(1167,9003002018649833939091),(1168,2793781),(1169,229256698241116),(1170,1441187618644795417),(1171,6862760805903305736224),(1172,3137879),(1174,139654084813037),(1175,1144046262318588102),(1176,130857387729062),(1177,127008962134152),(1178,3137895),(1179,3383679),(1180,106389051217824416216391709),(1181,4685968426419123281968),(1182,117110606307475),(1183,314473646569925404647941275696),(1184,37783433377478385121165360),(1185,1873533182872518688),(1186,12581116358017210253344),(1187,2892097),(1188,99516675203221),(1189,73752777004220180549836948),(1190,11141316754),(1191,3911115109377417396240),(1192,9224471045471620341970),(1193,314473646569853338256736452640),(1194,2576168112700718175857000131002448),(1195,38387564200831634362466336),(1196,959351393092796563),(1197,69219378967641615043338389),(1198,77380144799410671918325920),(1199,119310501748820),(1200,119310501748832),(1201,8892344072204908544136),(1202,16980598910),(1203,3219755),(1204,1031421083302281352),(1205,7859218283048077516936),(1206,2629941),(1207,9445872513899338105005),(1208,959366236768223379),(1209,2629933),(1210,3219739),(1211,6678500563740323643420),(1212,186922681532441),(1213,10478313637148908298252),(1214,139105067049173),(1215,574473094970082794893887996036),(1216,96768768639112),(1217,70126110063690805182267524),(1218,3023205),(1219,146090526637718666236546646020),(1220,1450145),(1221,7674638256168789745804),(1222,2924885),(1223,332152148266247925844697762570082240077860),(1224,1335446),(1225,8560320698775009566884),(1226,106389051208817216625811481),(1227,1878069770600488985),(1228,208915598639163),(1229,292186494105866033488158335014),(1230,1711437685778587693),(1231,707149264204234897),(1232,9445881522748867313884),(1233,1139538264443338925),(1234,16980025517),(1235,127558852313224),(1236,9445872513900344877253),(1237,1085495065693233288),(1238,9445872508951737270445),(1239,1139543212245663908),(1240,16175145062),(1241,176475374788644),(1242,2398328960301654114336),(1243,2398342472750139310112),(1244,127558718087304),(1245,99516809183290),(1246,132506520494216),(1247,16175145060),(1248,127555161317512),(1249,9371963908525837811875),(1250,77380144799410671112683673),(1251,9445881521099398504670),(1252,16980598988),(1253,309517654655852325396332036132),(1254,9445872510600199233693),(1255,16443154556),(1256,97318390186128),(1257,238047824592932),(1258,134155788001428),(1259,9445872510598051635357),(1260,8855504637148823593123),(1261,1008876143438897217),(1262,76473265985273360310304932),(1263,84628054328774576381829125),(1264,8707908163813708046537),(1265,1532048),(1267,102815948316813),(1268,210015244501043),(1269,1414200105942532138),(1271,126033652970117782038814745),(1272,99135754527523827993837585),(1273,12618104422856315805718),(1274,169882936098924),(1275,66497450946868960168149137),(1276,1139531116745236628),(1277,208915733127276),(1278,1908935),(1279,1387141124581662756),(1280,6247232241459760980181333810847760),(1281,633902378359572664730294550702),(1282,73752592536779443454714057),(1283,73752444949314404957462676),(1284,134705745551558),(1285,1062978720045375689),(1286,117112149811348),(1287,95667780509840),(1288,972888033719427172),(1289,1053968221517553861),(1290,1139548709803696325),(1291,76473819455154515420578005),(1292,1040457422299799716),(1293,1139531116543770772),(1294,122607426191521),(1295,4169428086951019880473),(1296,9335151508814097318052),(1297,134153036538013),(1298,209461327626288),(1299,1040457419816485028),(1300,628941247625155847090751414325),(1301,26598766360479393644748822),(1302,69818713002466573046513689),(1303,9445872506202757030113),(1304,119859250946199),(1305,9003074084491283415204),(1306,1130533264211648676),(1307,12544240887016878317597),(1308,1531279404549447753),(1309,107598567396306945705582628),(1310,13134568225872584286281),(1311,106389641527147773028802592),(1312,1032479775606962697807530991620),(1313,9003042556543501631629),(1314,15369470133),(1315,187471095005216),(1316,77380513734289947086135456),(1317,117110606307485),(1318,196266382737444),(1319,13208440776058035019846),(1320,108203214782563847118823497),(1321,11400484185108184768520),(1322,13208400238163696099366),(1323,1335448),(1324,37783433377473435439538224),(1325,4612082381929344098333),(1326,37783433354950490037330002),(1327,15384998937023700467765),(1328,1387144422915080217),(1330,1531291499445813333),(1331,4686036006804967432228),(1332,3800475185030400983044),(1333,3984965149814424248393),(1334,314474552895314696800511041572),(1335,1711437685778554909),(1336,1711436584387567645),(1337,4888645091397863576852611242066068),(1338,15504023750),(1339,132506654589064),(1340,27808540860944495961088050),(1341,38388006967746843095375945),(1342,1126034062765080739),(1343,12618253054838158540870),(1344,1044945626281066649),(1345,59544208851537449188081700),(1346,544750443219335355785240846484),(1347,1720444885033467998),(1348,3671430612511800673969432508768301),(1349,8892303531561723240584),(1350,116561655111769),(1351,169328750534692),(1352,127555161219208),(1353,1044945626281066641),(1354,132504641388689),(1355,103065095523207542798360608),(1356,102815948365981),(1357,9335115478367811158149),(1358,1144045712361414830),(1359,905319193217540233),(1360,9003096601389707141321),(1361,12618104419557579472918),(1362,2089104),(1363,1581200),(1364,1720506457818873974),(1365,7822230225905956069522),(1366,1531277205526192157),(1367,11585104776271969533997),(1368,77380144857965713075601581),(1369,77380661380310575825158317),(1370,77380661380308376332140689),(1371,4706083593994918287299230752112772),(1372,38387564200851427518226505),(1373,124826092412245835076223026),(1374,4685950428514630352912),(1375,8892375604548789969060),(1376,9445818464106203160752),(1377,972888031169290388),(1378,4612235508165368258642),(1379,107598567364772951415431204),(1380,72846082666534654119772313),(1381,1031417784297619619),(1382,8117414157133615882380),(1383,1391679359026610202),(1384,1950125712820551706),(1385,1715938532197285914),(1386,3137851),(1387,12544240882069076066377),(1388,14021056788618216669269),(1389,12953264265),(1391,209465488941153),(1392,1531274456747122707),(1393,569504408006576065189115846781),(1394,1139543211641413805),(1395,16980549732),(1396,1126034061355425955),(1398,1720444884832100455),(1399,38387564200831634362531888),(1400,38387896273766103391027270),(1401,1720444884228038715),(1402,210015244525627),(1403,12544321951810170626073),(1404,7707625161601091245357957453815838),(1405,11141316757),(1406,1080995318115123374),(1407,139104127590618),(1408,11401155247845573148708),(1409,15938455309578213556260),(1411,292766415130632224),(1412,15973802213),(1413,3578961116714783645721),(1414,141304359002208),(1415,1139539913710731452),(1417,15385606933969787199524),(1418,14093884496544566927454),(1419,1153060605781188768),(1420,959355791340642450),(1421,115759001155155279460712518),(1422,14093884494345543311407),(1423,1531276106215915605),(1424,84628312650750552139096089),(1425,9335178530961617551548),(1426,9335178527112722612397),(1427,1441187618644811801),(1428,76775054641742657115570229),(1429,77380144799411771899715744),(1430,1139541013557977306),(1431,9445872513900143747292),(1432,76473782561653171714105501),(1433,218257017954308),(1434,1531272257522401299),(1435,71334740861516989100040349),(1436,123322977864093342745927762),(1437,15054074455646171471931),(1438,124826092412243085021896739),(1439,9003074083389556687011),(1440,14610114065644726239257),(1441,8707732494287625289885),(1442,940872212958121492495670321182),(1443,14020088513050473832525),(1444,1098977825887821971),(1445,1153061708514549982),(1446,7261949424761318277199184030646294),(1448,1711436583582261277),(1449,126035018231859363464044579),(1450,134153036538002),(1451,4612082381928404574237),(1452,1062977070777917636),(1453,38387564200828335626297394),(1454,10478164997470417035289),(1455,186923151433753),(1456,562999987106652228),(1457,2535603290470878943056946906439748),(1458,1720444884832075873),(1460,70126147119328882098208916),(1461,477427195334377476),(1462,42540427933790804335931922703894331592),(1463,604183656060537407525879382216),(1464,72846340934460285912645768),(1465,134152969429165),(1467,292766414929133593),(1468,4612235519708696518688),(1469,279807093712985193746897698841),(1470,26599504284289937011261459),(1471,5132068668962636007108238560764052),(1472,9445872508951536042110),(1473,127008962560166),(1474,124826276879692069931376710),(1475,292187098568775832005847072790),(1476,139103590424757),(1477,117110136389781),(1478,38387896309802048242204722),(1480,2810197),(1481,4353854990343868162118),(1482,9445872510601273368764),(1483,140750441906333),(1484,314470925933374899177314893846),(1485,4685968447862754517065),(1486,1148549862415745254),(1487,29319919509904116838572061),(1488,69218235003760929485684869),(1489,4949492321115697447297210518143141),(1490,68913383953550825426165833),(1491,633902075796053851399440351440),(1492,124825944802264998271008838),(1493,107900983327660189825146950),(1495,1126034063033688274),(1496,124825649627337670391283734),(1497,2656484278898184495108),(1498,972865490711019543),(1499,779214005940240520),(1500,29319919509901366918578201),(1501,13023815695588877860917),(1502,314470925970277396720327696420),(1503,292184982837884025312572129302),(1504,1878036782298464281),(1505,13208440776058035019849),(1506,99136086636479396184662024),(1507,115759001155155279460483110),(1508,314473646569925401349070569510),(1509,229256698241132),(1510,1144045709878050974),(1511,1157556508760162462),(1512,127554490114181),(1513,314474553264218049226805280793),(1514,38387564236874176417480720),(1515,8707908163812835532964),(1516,208915598811243),(1517,1387144423317872665),(1518,66498890031626628634001540),(1519,65289410742128095838478472),(1520,4612100397977322324021),(1521,12953329821),(1522,1788098380615294980),(1523,93089354384378772953628676),(1524,26598766346961997491544072),(1525,1359895),(1526,2398342472750139211808),(1527,3911146645022182850576),(1528,89070710702217),(1529,959377231817367688),(1532,73752777004220180550033565),(1533,12544182333624451407877),(1534,1724931987959382041),(1535,900816142943199364),(1536,1711437685778686053),(1537,11806353092075854364697),(1538,208915598762029),(1539,127554355789863),(1540,1715941285204770926),(1541,9445818464106941120593),(1542,9445881521099398504607),(1543,9335115478367811158212),(1544,14647169687227289714692),(1545,69521647243953281099079716),(1546,9335137996365679427757),(1547,8892371093799451132040),(1548,972865491113812104),(1549,1581233),(1550,96768030212135),(1551,106390158035981287140098077),(1552,881516070650823149021779632196),(1553,139104396091610),(1554,314473646569911887800805556294),(1555,14093884494345342271571),(1557,4686036006804832985136),(1558,12148056164),(1559,15369281682),(1560,1441187618443493401),(1561,37783433305411993647718429),(1562,127554490237073),(1563,628941550151875798452017561758),(1564,1531292598487195673),(1565,37782510914145868839157785),(1566,4686036011753440903271),(1567,572025879736975463),(1569,127003660533892),(1570,1044945626281050257),(1571,1044945626281050265),(1572,108203214796077944535818278),(1573,14056991003448674394150),(1574,11621998270469320097842),(1575,37783433305411993647423513),(1576,1144045712898310318),(1577,4353895527688115396646),(1578,38388006967746293205270566),(1579,9445818460806795624557),(1580,13134590746619634556964),(1581,15369551974),(1582,8375812720143709257879),(1583,4685981958111746596949),(1584,37783433282890696774557732),(1585,117110941851805),(1586,127558852591779),(1587,1067478470241067140),(1588,4807505549160268381303404256886916),(1589,229254349103129),(1590,127558852550792),(1591,31435797993673398306619428),(1592,4612235505966143651869),(1593,1098981125563588761),(1594,16980025388),(1595,132502292562056),(1596,1044961019443609733),(1597,125907571703941),(1598,1720444884832018479),(1599,161631296643111),(1600,562167574183379673814226492259110721142800),(1601,9482671416009020670138),(1602,13134568225872584187940),(1603,1711437685778685997),(1604,1892502),(1605,1031438677367636101),(1606,9003002016999425630355),(1608,1044931882184147077),(1609,127554959843461),(1610,127555161342085),(1611,134152566505509),(1612,604183655912936430039030988932),(1613,1711436586065551445),(1614,127243427479589534390984772),(1615,1387164214527172653),(1616,4169428086948872208429),(1617,2924887),(1618,5192928284428276736202445264945333),(1619,4612235516961461280797),(1620,229253879201817),(1621,3800484189480675491865),(1622,14094852773212156788806),(1623,107598235323386772274618404),(1624,32040260867454665727688722),(1625,15237542081323072110662),(1626,427409608209260512328964447676935295877136),(1627,1715941284600668219),(1628,572019281996030025),(1629,1044941227429077125),(1630,13134590743870720876589),(1632,9445818460806795542672),(1633,8560190061397178253444),(1634,959355791609077892),(1635,117108861280405),(1636,9003074083391570256068),(1637,76473782561670216291983549),(1638,1044931882184392850),(1639,13490462822),(1640,127556839284902),(1641,4612122914324245553177),(1642,1581114),(1643,107598235323386771469148165),(1644,128657961754837),(1645,812122821726079750339444654148),(1646,77380587633871627247648941),(1647,9445872508951536083108),(1648,15200585546629831491620),(1649,134152566505605),(1650,134152566546565),(1651,463926292661215268),(1652,12618104427804520783945),(1653,72846340934452039239540872),(1654,842262201297494148),(1655,720660063086346385),(1656,9445872506202085826686),(1657,76775128338643663489106083),(1658,563017029335457821),(1659,77380587633871627650687164),(1660,73753367385609378811625636),(1661,4612140932571247058989),(1662,2535603289261842402443279603408941),(1663,12953329817),(1664,9445818463005818880175),(1665,77380661380311127393173680),(1667,8892393618948306313412),(1668,77380587606839580968591486),(1670,1878069770264707125),(1671,141295700803680),(1672,107900798860221651819823152),(1673,9445872513899673854140),(1674,19647110842791150504615961),(1675,107599010140684363212816420),(1676,99139628415845147576156228),(1677,210015244755041),(1678,132506655072409),(1679,68010268680586249578479773),(1681,138554573095021),(1682,13134824933800324931682),(1683,38388006913682203935637549),(1684,1139534964834582715),(1685,12550717584),(1686,103366241132692),(1687,139100771754132),(1688,11141324947),(1689,2576143351784275417462649838469164),(1694,139100368904345),(1695,1711436586065731629),(1696,1711436585461456925),(1697,1711436585461579853),(1698,115757783503393434053812249),(1699,309519165997558260570410696731),(1701,11806425149669892161553),(1702,76473782561670216291934381),(1703,66497856896817626956333100),(1704,121504357056540),(1705,227807566732857315861236940832),(1710,9445872510600534786221),(1711,127557375934609),(1712,9003002018649834406021),(1713,1153060607123480733),(1715,1040457419816485010),(1716,779214005873033361),(1717,762587991116830916283872821264),(1718,12544240880419607224345),(1719,96718234970215894076465177),(1720,11400542747849615024153),(1721,842268249215484057),(1722,633902377437140877206304964765),(1723,6653284013773808845578436851466244),(1724,9335178527112789926098),(1725,9408979025752724644060),(1726,8117540287063193190533),(1727,1139539363686490316),(1728,1148550412171428044),(1729,208922041360443),(1730,2080887),(1731,1126034062765236434),(1732,230901804367904),(1734,8560226109437932511365),(1735,17114816716),(1736,33853944816854227898548268),(1737,1148547112965415122),(1738,1139544861915799762),(1739,1884279),(1740,1085497818029531354),(1742,140754468479133),(1743,1148547113099509926),(1744,9371986426523974803619),(1746,11208376452),(1747,38386863053415099354349600),(1748,139100771754148),(1749,38388006895683750492110877),(1750,176480139878459),(1751,4685909879624168833053),(1752,10293855211312414146636),(1753,1445687919737479204),(1755,5152358512554269436051270160318637),(1756,779211806514233485),(1758,9335178527112722604205),(1759,1783461189653897245),(1762,1098977825753563282),(1764,76473561187226685007274148),(1765,628950013739467289273566757052),(1766,1801456345233416210),(1767,58488181990143066109791306326946848784),(1770,886400735498758529246915076143),(1771,75566645439072129210867885),(1773,1080973870255366241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453877,get4 s1453877 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453877 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf40868bd10019 0x1c041a4862702f6 0x21d444089370fb6 0xa3c35b85e913f6) (w 0x1f12195c20f044e 0x1cf40068bd104fe 0x13410785af044e 0x2f4420c8ab68ee3)) (q (w 0x192c3e280770792 0x30bc15387710516 0x269c11380e101c6 0x122c2d7804d05c6) (w 0xc10782c9115a 0x224c4ed86fb086e 0x11c086400382d6 0x21ec4188a3c82d7))) (q (q (w 0xb9a145c99d0bea 0x158a164c42508e6 0x337a125ca3d0496 0xfec5ea42e78e42) (w 0x199408b81670806 0x24dc3fc82ed0e06 0x24fc3e887d70f8e 0x37c03b47938d86)) (q (w 0x246c0868107008e 0xf346118b9481bf 0x1e6e0dc84e309a6 0x258a3d0c4a1025d) (w 0x122c3f2c04d071a 0x5dc07d8a769083 0x17c207dc20f05c6 0xb8c07080e30712)))) (q (q (q (w 0x138c37745f1841e 0x245661183cd10c7 0x1f24417824b05d5 0xb9a125c35f0a7e) (w 0x32dc48e492b83ea 0x1b7c64e887a93cb 0x330a4f6c5e906be 0x226c45c4a6397a2)) (q (w 0x279444b4ab79182 0x1b7418a89e59146 0xb6c61f85ef113a 0x227c55b86a903ea) (w 0xc46086b705ca 0x27b62d189ec956f 0x120446086b71172 0x28c16f4add8006))) (q (q (w 0x2b74354802103ea 0x2adc45d820f05c6 0xb9444f80e9071e 0x2f2c40840218006) (w 0x35c1c284751546 0x83c2d782e3125e 0x22e4691889b1176 0x22b432888c10df6)) (q (w 0x279255bc0030042 0x101444e80c70dba 0x1aa435b85db0bde 0x7d416f86b7187a) (w 0x1016172889f0d52 0x101445d820f15f5 0x1aa40fa85b505be 0x227c01088ad156e))))) (q (q (q (q (w 0xc07488c105ca 0x228c5ab88968043 0x80c6554405862a 0xc45c80e915f6) (w 0xb6417e84048dbb 0xa2c44e81ed0dba 0xb9444f848106be 0xc45d88b91182)) (q (w 0x225c52b80c6880b 0x1fdc39f842918e2 0x157c0e981db06ca 0x14fc35b80e90ac2) (w 0x59c64046dd8bea 0x6240a0813d00ae 0x1e2c3ed8185098e 0x21d449b8c7d1102))) (q (q (w 0x8824f2c6b7133a 0x8240f18177054e 0x16144f28897018e 0x1c0c3198b1f0dba) (w 0x16dc172889f0e02 0x1be401088bf115a 0x21d449b887b1062 0xc46086b7133a)) (q (w 0x16160018475113a 0x31f40a0807b0539 0x12b449b878b0692 0x131c0af88751102) (w 0x225c03b8185123a 0x8840258315041a 0x7b415689ab05b6 0xb9444f8585048e)))) (q (q (q (w 0x105c2db88c10d6e 0xc01088bf115a 0x1be45af44ad93b6 0x225c48e84c710f6) (w 0x88410486dd818e 0x12b416b8585055a 0x230435b82e5113e 0x8445f88ad0b6e)) (q (w 0x34ac45142d78006 0xeec2678079042e 0xe3421284ff157a 0x18cc1ac88ad0d6e) (w 0x22ec35b87010e06 0xd941b3809d126e 0x12b60e788d30aca 0x14fc172889f05be))) (q (q (w 0x31f443d88310bea 0x22ec4ce8875126e 0xd222c2c6b70006 0x1cdc4818749031e) (w 0x1da481c00f008a 0x27962db82a7188a 0x47e072811f0159 0xa9c4f2820d0441)) (q (w 0xb144814ab78b6e 0x47c451800d0586 0x1eb4638889705fe 0x57c16c842508ea) (w 0x12b455b81770412 0x20c463e85850d2e 0x220443d89370fb6 0x22742fa899d10ea)))))) (q (q (q (q (q (w 0x230435b82e5113e 0x22b420b85b70a7e 0xb5c4ed8021117e 0x2b20afc0031176) (w 0x82400680e502ea 0x2adc11080450d2e 0x7b415689ab05be 0x22b42db82d702be)) (q (w 0xb9444f88bb080a 0xc45c8021117e 0x267423a891881cb 0xa9c11081ed113a) (w 0x83c171817701ae 0x227c45c80e50b5a 0x22fc46086b705ca 0xf12010c0030042))) (q (q (w 0xe3c5318209018e 0x7d416f85b301d2 0x1fb436e40e58d52 0x1aa416f82db067e) (w 0x1adc010815f83ea 0xb9444f86fb1182 0x7410f40218006 0xc6419e80d104fe)) (q (w 0x28c4698b551b52 0x7635282e302ee 0x73c0fa8bbd1171 0x6144ab85831376) (w 0x83c06388bb112e 0xa5c36d86fb0412 0xb9444f89a5113a 0x225c0c2895682eb)))) (q (q (q (w 0x7d44dd82db0632 0xcfc0ba801c84ff 0x227c07486fb086e 0x2404563417585ca) (w 0x7d444b88b9030a 0xb7416f8319039e 0x2274352829702ea 0x5d6172889f134a)) (q (w 0x14fc0e981c319c1 0x1fdc319870685af 0x10a4125873f1076 0x10f426284b50d1e) (w 0xd7c10182d70882 0x12d408a88dc8497 0x17dc12881410276 0x1c1c51e85630c66))) (q (q (w 0x202441c878b11d6 0x14fc1258803101a 0x92e1af820305ae 0x76c01a801b1605) (w 0x92c00e401b80aa 0x22ec2c1853f0036 0x227407486fb086e 0x76e1af8481134a)) (q (w 0x10dc0ed820f0039 0x28e20edc0e90df6 0x14fc2b188350e96 0x1bec21b88bb0b06) (w 0xcf2125c35f0902 0x83c0bb8a7717fe 0xb7c0e781f30496 0x225c451818503b6))))) (q (q (q (q (w 0x1e6c45c83190602 0x22fc39086fd1256 0x1bec19f838f02ea 0x8435280e913b6) (w 0x5d600182e5113e 0x9fc45c859d1511 0x227414b86a50db6 0x76e172889f134a)) (q (w 0x20442f58b531129 0x9bc44b88b91032 0x73c0fa8aa30d86 0x11d4451833d0632) (w 0x34bc16e82df084a 0x5dc00e838501ae 0x83c2d7892f05c6 0x22fc14b81db1176))) (q (q (w 0x3a437d8437067e 0x844d2889d0d4a 0x5d445682e5113e 0xe341dd401d8006) (w 0x11620b85b7008a 0xf3434f85d10ce1 0x138c26986e90dda 0x29c14481791656)) (q (w 0x1cc20b87210146 0x116015804483b7 0x19e433d85ff0c9d 0x9464d483828497) (w 0x2adc02281db01a1 0x10dc2db80e905aa 0x1a94390879b0632 0x83410a824a808b)))) (q (q (q (w 0x76e54a8cc081a3 0x1bec02282df01a2 0x1a9439084170b6e 0x11410781da808b) (w 0x1c842db8417008b 0x840ba88ad003a 0x276c00182e5113e 0x8615e8b5a803b)) (q (w 0x116a0bac8fd1239 0x2f6452041db830a 0x17044fd426f91f6 0xf3213fc6b705d6) (w 0x135427287b30dae 0xb5e00c88488513 0x1efc11c82bf0599 0x21d444085450f2a))) (q (q (w 0x259c14b8b45102e 0x60443782990ec2 0x8e65a384b30526 0x566091828902b1) (w 0x18c40b182990f21 0x1c045438345068e 0x21d444089370fb6 0x6045a042898d6e)) (q (w 0x10160b18790878b 0x30c4319818f1579 0x1f6c6748c7d0e02 0x21d4440880f126e) (w 0x12b627389cc88b7 0x1616271861b0de9 0x2f0a2e0c7ff0815 0x81a36ecaed126a))))))) (q (q (q (q (q (q (w 0x11cc51c46e98f3e 0xa641498a008ddb 0x1f6c3df8345068e 0xd94262843e8e0f) (w 0xa64149817f129e 0x1d143ea8345068e 0x1a1c35f86c1059a 0x20344478aed0d12)) (q (w 0xf146a547958e0e 0x20023d9c84917ce 0x8e41a347ed8302 0x1f6c47d8d0d068a) (w 0x18b4576888f110e 0x220c48342398d6e 0x1adc11c8aed1003 0x21be3df8a608473))) (q (q (w 0xe1c4078a7f032d 0x7644378880832f 0x65c401486f933a 0xd1a0cbc4251472) (w 0x24dc3ea8c7d0fda 0x1fc425c87b50e8a 0x220e35b8c05102e 0x28aa44ac5cb0aa9)) (q (w 0xd646a248fd830a 0x63c5ea49038e02 0x24661a387010302 0x1b04141c6870505) (w 0x148444946c18d7e 0x21d449b8aed113e 0x227a497c6b7123a 0x227249ac89712ee)))) (q (q (q (w 0x224c1448935190e 0xa5c5128c8692ef 0x1c0432b83449353 0x21d444089370fb6) (w 0x144449789768caf 0x34b2497c01d13b6 0x225c17f889d09fa 0x227c49781db09fb)) (q (w 0x31a4bbc01d1352 0xb6c16c86951386 0x225c0f6831512ee 0x1bec19f889f113a) (w 0x7449781db1352 0x25de0c78d4a925f 0x26ae5908b1f129d 0x1ecc4ddc01912f1))) (q (q (w 0x1efc37c82cd05a6 0x1ece440887b0fb6 0x273645d86271611 0x1c1c57687011172) (w 0x21d44408289126e 0xcd454242898d6e 0xc0c500c67d0666 0x1adc48e889710ca)) (q (w 0x274248ec9110956 0x16a40bb8a27186a 0x228c01088bb041e 0x27ec69181f1123a) (w 0x24bc4ed85110512 0x224c00e89a9113a 0x58c31887b28513 0x1f6c5438701068e))))) (q (q (q (q (w 0x1adc43a8881126e 0x32a44434163803a 0x24c41ac86270e02 0x27ec2ed8d230af2) (w 0x227435b820f02c6 0xa2411c88bb1352 0x58e45f801d125e 0x230211cc18501e5)) (q (w 0x5c02e428982c6 0x15e616082cc80bb 0x79e44e81e7113d 0x24ec45c8aed1399) (w 0xb4c16681d90d12 0x1f443e9893711aa 0x22743d9c8c5052e 0xc04182889f125f))) (q (q (w 0x1e1635287849277 0x2736432820f1ae5 0x138c2698dd70799 0x1e5445c8b250c2e) (w 0xccc4e688bb0c9a 0x1e1444f87b3113a 0x193636786fb1276 0x276a3c2c047043d)) (q (w 0xa24449801d0c9a 0x1e562a489a28c9b 0x9a11fc23f1401 0xc24696402787da) (w 0x185638c86149277 0xdd24d1c6a11441 0x6b467743758a9a 0x27461728cd2939b)))) (q (q (q (w 0x295226dc4db0e81 0x1a846e447418d66 0x28860258a8a9403 0x902512c6b319d1) (w 0xc6c5984241860a 0x28ae3598c52944f 0x2df251cc03f1741 0xc6c4eb4a418582)) (q (w 0x1e6e390879a93af 0x266a0acc30302b1 0x1acc5df499b8b3e 0x2a163578b8494ab) (w 0x2db2544c6b3170d 0x11cc55c4a8b8d46 0xfe606a83f89573 0x281a56ec6af1719))) (q (q (w 0x64403f4a078d56 0x6463578bc880ff 0x6a53dc5a114f5 0x83c068401b86c6) (w 0x157606a855c81a3 0xdd2360c6b70d81 0x1a8426d43758d4e 0x2ab62388aac89b7)) (q (w 0x266a575c2e51a29 0x1a9c6c3499b8d66 0x1afe35f8adc9607 0x2be2068c21901a1) (w 0x2042024add8522 0x22e2202c347068a 0x2f54498876f06ca 0x4d431386550cb2)))))) (q (q (q (q (q (w 0xbb43808137022e 0x1ef410787c7126e 0x8416688bb0f6a 0x1b0c4d2889f057a) (w 0x5fc04088a3113a 0x741a28297068e 0x20632882890c9a 0x2bcc2908907113d)) (q (w 0x1f4c49b88d51146 0x7432680810fa2 0x582040c8930ca2 0x1b0c15e870315aa) (w 0x2c8a09ac791080a 0x32f432e88b90bb6 0x8fc49741378c5a 0x34f42738307113e))) (q (q (w 0x1da0b0c6db112e 0x740b0417f82d6 0x204328828913b6 0x24d444e41619126) (w 0x741a28297047f 0x1032290c0811126 0x228a326c20f0d32 0xa641498347026a)) (q (w 0x2044ed8511068a 0x4d600e852102c2 0x227a290c5a90f29 0xa243b7c8971a7a) (w 0x241c45147918ca2 0x1f4c46a8791003a 0x224c0408161026a 0xd244a3847c8103)))) (q (q (q (w 0x20209ac4bd031a 0x1bec6c240818d62 0xa26328828902c3 0x30b23c8c4bd1289) (w 0x228c2308da9149e 0x1c163168af30e0a 0x24dc3828a2d1175 0x23f41a587d11072)) (q (w 0x269444e8297030a 0xd2e04084750512 0x1a94382c3191445 0x225c00e834a8f2b) (w 0x1bec6c282890f2a 0x23f625e8a968697 0x20449ac2e5113d 0x35444f49458696))) (q (q (w 0x25144928080928f 0x11d427f8b38945b 0x148445c81dd0e7e 0x1c0444e88bb0c56) (w 0xafc3d989e915da 0xb342bc86890d1e 0x24dc46a88e105a6 0x35451687d10fa6)) (q (w 0xd2c1448945113e 0xa443c45798102 0x57409182f301a6 0x6ac03282ab02b6) (w 0x24bc273830713c6 0x10dc4ed889f112e 0xd2c144808101d2 0xd2c4a389450af2))))) (q (q (q (q (w 0xa261a5889e81a7 0x126c3f6862b0f01 0xbb458e87010e06 0x6043e3893713d6) (w 0x1ec415e87b5030a 0x228c5ed8b770d86 0xa2406a80d30102 0x34e41088b88103)) (q (w 0x109428a847318e1 0xbce04089db0513 0x276c35b80810511 0xa2c11f42899126) (w 0x1f1435488ad1172 0xa2444b80bd18e6 0x276c44f83331176 0x143c56440bd9126))) (q (q (w 0x3041c183c707d2 0x122c54f87c516e2 0x1f040ff88ad0b56 0xccc48d80bd0b02) (w 0x1bec21b833f066a 0x227c04088bf13b6 0xc043cd40bd9126 0x276c05e88c10d4a)) (q (w 0x2f644f8081117e 0x224a0ffc5f30abd 0xa2c069428985e6 0xa2428a823f1082) (w 0x20445f89db086e 0x228c3618893113e 0x34e45d88c1017a 0x84410989490f89)))) (q (q (q (w 0xb7c0168b708423 0x252400686950086 0xcf4146873d0b26 0x844171817701c2) (w 0x1f0445685ab0916 0x276c37d833f0b02 0x233a108c081117e 0xa446df87610f3e)) (q (w 0x741a283470312 0xf742f287428427 0x20bc6108c7d0872 0x1f443e9893711c2) (w 0x1b0c44985010426 0xd7c1c38473084a 0x24a451242139172 0x24ac2c182130e06))) (q (q (w 0x276c37d84370a2a 0x1b0c4498081117e 0x1dbc0f386a51176 0x2f4451821101a6) (w 0xf3205ec893113e 0x109462640d389aa 0x18dc2e285c313d6 0x361405e42118e02)) (q (w 0x361405d40bd8df6 0x224c45780c5090e 0xb1c05e86fb067e 0x308c43988da8177) (w 0x2f64fc84df0e42 0xe9a01ec0c30079 0x77401c83a108ba 0x1d241ae87551a2e)))))))) (q (q (q (q (q (q (q (w 0x18c432c8299114e 0x1c04615850109fe 0x84e35b80d5150e 0x10b466b81c10331) (w 0x20c4175874118fa 0x1f1c41c8937109e 0x14fc06a887510f6 0x31f463f41c1857a)) (q (w 0x20e449b82eb0e82 0x1ed4547423f8f8e 0x45456887ae8513 0xa240ea879716d6) (w 0x1e7c11f882d19ae 0x14fc06a84b70fe2 0x17cc35c899d057a 0x8fe35b81c113f6))) (q (q (w 0x1fc2179c02702ad 0x100c55e43a18dd2 0x198c58a85df0bda 0x20f442b88890cba) (w 0xe9e31686b71072 0xfe222ecbc70e01 0x205c2e045158d86 0x178c3f1839f13e2)) (q (w 0x9ec1c38b610be6 0x22b42cf835f174a 0x404288846f0916 0x20406a86fb067e) (w 0x1adc05d889f115e 0x1e5a2bcc8931172 0x7740ea8a4116c2 0xa2c2f18ce708e6)))) (q (q (q (w 0xc456835f174a 0x2ec44f88b901aa 0x4042bc87e50d6e 0x35437d833f1126) (w 0x20445f80bb113e 0x9ea2bcc581115e 0x6561c380d5032a 0x200c6bb8b350e61)) (q (w 0x6540ee81d50fc6 0xd7c6738473070e 0xcfc08088ad0b06 0x22bc44f80d50df6) (w 0x210444985810176 0x15e446088b90b02 0x1bec19f88930202 0x22fc05d889f01aa))) (q (q (w 0x1bd20cac8af0102 0x35fc37a427b860a 0xe24632800c8af3 0x305c083804101c2) (w 0x22ec2d680fb1a3a 0x305c07f82e28b07 0x22ec07d820f0b06 0x3ec68e8c17009a)) (q (w 0x65444980fb9176 0x3fe4578081117e 0xb4a0cac5f11175 0x146e645838f6a) (w 0x289415f82c10a02 0x160c407884f1546 0x109435b80d506c2 0xc2c14005870e))))) (q (q (q (q (w 0x22bc05d889f01aa 0x289463e84048b07 0x14046d880dc880b 0x24dc5128aa30e02) (w 0x22f42618583101e 0xe1c0028a4116c2 0x224c0ca842508e6 0x20445f80d50006)) (q (w 0x1adc05d889f115e 0x10140ca4005915a 0x1d1440789370faa 0x1a343dc82cb0f6a) (w 0x224c0808511000a 0x35400186fb067e 0x227c4578081117e 0x1645686b70176))) (q (q (w 0x203c49b87db0809 0x1f4a165c8751102 0x1fc41a288490f56 0x3540eb8c05049a) (w 0x1afc15e88a2880b 0x101444e85fb123a 0x12cc26182cb13f6 0x1094239851b158a)) (q (w 0x3fc2ab80030a22 0x140ca88ad0d6e 0x4044578081117e 0x227c06a86fb067e) (w 0x1cda2c1c8930176 0x1fc41ac81d71482 0xf74259857f0bf6 0xb2c4fd86e10bb6)))) (q (q (q (w 0x354001808108e6 0x15140e786b70aae 0x40428885b3032a 0x22fc37d833f1126) (w 0x6fc45680ff0102 0x160c34687b9000a 0x22bc06a80030d6e 0x33aa002c0bb113e)) (q (w 0x10e2d8804306e6 0x26e400680e1003d 0x10c2d8848b009a 0x20445f80ff000a) (w 0x1bec19f8101115e 0x224c05d889f01aa 0x258c4d3838c800b 0x2e0a00fc48b009a))) (q (q (w 0x19ec5d382150712 0x2a6c1bf83c90822 0x28bc2d982e70716 0x224c08087210c12) (w 0x227c06a86fb067e 0x22bc04088bf0176 0x10e00288c101fe 0x12ac2798c27087d)) (q (w 0x189c48d89c50a72 0x19ec33883590502 0x122c2d884170aea 0x1ef449b874b0086) (w 0x1a8400182d30f6a 0x4043908609145e 0x35437d833f1126 0x20445f80bb113e)))))) (q (q (q (q (q (w 0x1446080ff115e 0xc0e782e68007 0x22fc07f80051182 0x224c08088af0102) (w 0x227c06a86fb067e 0xb400640038176 0x18b42d08588800b 0x3fe2cf81c08087)) (q (w 0x10320dfc0c308a1 0x1dd40068c130aa2 0x42c08682e10186 0x246c03b8127008e) (w 0x121c46083350666 0x35437d833f0202 0x224c00180bb113e 0x22fc2cd82128383))) (q (q (w 0x22ec0ca820f0b2e 0x189c0e088a301fe 0x24dc3f388310e02 0x230435b887510f6) (w 0x3541c488b9115a 0x3fe44980bb113e 0x262c00680230219 0x1dc0938047083a)) (q (w 0xcd419988651236 0xab42cf823f1146 0x2674691889d032a 0x22b446080ff13f6) (w 0xcfc08084871172 0x2ec44f80d50df6 0x432011c8930006 0x37e48d80df17e2)))) (q (q (q (w 0x2af4547896d0311 0x2bb463e85c504fe 0x24dc1758a870e02 0xaf435b80d50f8e) (w 0xa244cc84c9096e 0x11c548810a81ff 0xccc153891b00ee 0x2a3c45141c1866a)) (q (w 0x2bb445f85b30382 0x21d444089370f7e 0xcfc0808003090e 0x2ec44f80d50df6) (w 0x2b8a0e0c8930d6e 0x30c3ba800d03ca 0x11c085810d05c2 0xcd4199891b00ee))) (q (q (w 0xcfc0808003090e 0x227c46080d50df6 0x228a13fc8930176 0x12ac48f827f01fe) (w 0x230435b81c10dc2 0x29d445d86a70aae 0xcfc08084870712 0x2ec44f80d50df6)) (q (w 0x8e01188930006 0x7940f08027063d 0x11c0068d2b19e6 0x43407082e10082) (w 0x114443481a70222 0x4042708487017e 0x225c07fc89f01aa 0x1bec19f88930046))))) (q (q (q (q (w 0x227a011c0bb0006 0xcaa088c0bb0896 0x214412e88bf0b5e 0x246c03b81270216) (w 0xc24383350666 0x35437d833f0202 0x224c02680bb113e 0xab4468838c824f)) (q (w 0x2674691889d12c6 0x228c15e811113f6 0xc24388b9024e 0x35437d833f0202) (w 0x13405d889f1182 0x212a093c8930046 0x1b842ed84ab16b2 0x228c15e811113f6))) (q (q (w 0x16d41e0841913c6 0xc243812706de 0x35437d833f0202 0x230435b80bb113e) (w 0x8e4498023009a 0x2a2c46d842f1845 0x6fa088c4df0e42 0x1c84597412786f6)) (q (w 0x1b341ba83cc834f 0x69c05f831d0d96 0x49c00680bd0f36 0x137c24386a3123e) (w 0x7060618d7c837f 0x14cc34283f70cb5 0x3e4313850f127e 0x310c2cc8177085e)))) (q (q (q (w 0x22c445d85511156 0x219444e85eb052e 0x247c061800d0412 0x121c1c484df0d46) (w 0x35437d833f0202 0x2ec44f88930006 0x22b445c85a30046 0xccc48d817e81f3)) (q (w 0x40424380f9066a 0x227c06a86fb067e 0x3e644980030176 0x154419e828d0b31) (w 0xa3448d417f801a 0x30c62e810d0b32 0x38c0bf80090082 0x1b7445d820f05c6))) (q (q (w 0x247c07c88a30d86 0xe2445684df0d46 0x1bec19f8101090e 0xc05d889f01aa) (w 0x3e601188b91126 0xc7410481e119e5 0x30c34c86cf001a 0x2f43cd8111017e)) (q (w 0x137c24386a3123e 0x97644f80d50202 0xcfc12e80f9117d 0xc44980bb0df6) (w 0xbc409b40f98046 0x219444e8297026f 0x2a1442b882d0d9e 0x1684104854d039a))))))) (q (q (q (q (q (q (w 0xe2453a88bb070e 0x79417388bf115a 0x1a8c48f8127001a 0x3e400184df090e) (w 0x1bec19f88930202 0x8c05d889f01aa 0xaf42eb8af284bb 0x22fc115825d1146)) (q (w 0x7942a682e7039a 0x29d400688bb0412 0x247c1c480f9024e 0x8c26f84870d46) (w 0x35437d833f0202 0x224c00180bb113e 0x246c20c8c3681f3 0xccc0bb8d2b085e))) (q (q (w 0x227445888bb1156 0x704006820910ca 0x137c24386a3123e 0x35437d833f0202) (w 0x224c00180bb113e 0xa260d08c1884bb 0x22c445d8bcd0ee1 0xa245db889d04ba)) (q (w 0x247c0e0800d0412 0x40426f84870d46 0x227c06a86fb067e 0x224c02680030176) (w 0x16dc15389c084bb 0x22e42da89b88597 0xa2416588bf04ba 0x3e40e0804d001a)))) (q (q (q (w 0x137c24386a3123e 0x1bec19f81010046 0xc05d889f01aa 0x1b3c0df40239126) (w 0x1b3c6de40f9834e 0x1f9c4188212837f 0x27ec43a887b126e 0x168c32888c11a46)) (q (w 0x2ec44f88b9115a 0x181c5b783cc8383 0x3532109c6a30c36 0xa0420642898d9e) (w 0x1bfc62e821f00ee 0x38c0bf80090082 0x1b7445d820f05c6 0x1b0c45686fb0712))) (q (q (w 0x247c10982891146 0x22740e086a309be 0xc24388b903b2 0x35437d833f0202) (w 0x73c44980bb113e 0x247c006417f8046 0x9fa093c6a7024e 0x1a9c48f838914ea)) (q (w 0xcfc080848702fe 0x2ec44f80d50df6 0x2c0a0e0c8930006 0x22ec2d4857b088e) (w 0x152c36b893715da 0x137448883cd10ea 0x4040e084ab09a2 0x35437d833f1126))))) (q (q (q (q (w 0x5fc3538023039e 0x1adc05d889f0006 0xcfc4e141c19182 0x9fe01181cf0df6) (w 0x40424381270a9a 0x224c06a86fb067e 0x2ec44f800302fe 0x173458142cb8382)) (q (w 0x16a42bd8577088e 0x152c49b8af31176 0x137448883cd10ea 0x228c16584ab09a2) (w 0x224c08088c10382 0x227c06a86fb067e 0x1a9c01181cf0176 0x4da0e0c00302fe))) (q (q (w 0xe1c542882d10ae 0x73453a88bb0b42 0x153445682090712 0x227424381270d9e) (w 0x227414b84df037e 0x137c01181cf037e 0x1bec19f81010382 0xc05d889f01aa)) (q (w 0x153413f817f1126 0x5fc0e084df024e 0xcfc0808003090e 0x2ec44f80d50df6) (w 0x256c5b441379126 0x5fe1b785b51326 0x226c45d85af134d 0x2304026817f1172)))) (q (q (q (w 0xcfc0808003090e 0x2ec44f80d50df6 0x4dc01181cf1126 0x5fc12e88b88383) (w 0xc24381370382 0x35437d833f0202 0x73c44980bb113e 0x2cc58c41378046)) (q (w 0x5fc19980de82ff 0x99a06fc48710ca 0x706013838107d6 0xcfc44980df0201) (w 0x227400180d50df6 0x227c01188b903b2 0x167c11f40df8176 0xc07f8195112e))) (q (q (w 0x2ec44f86fb067e 0x230409b88bf1126 0x37c45188b9115a 0x3fe2a58cf881bf) (w 0x19bc15381a10a75 0x15dc10482210cda 0x3fc66c81270a9a 0x121c06f86a70b66)) (q (w 0x1bec19f81010006 0x224c05d889f01aa 0x4dc45f8023039e 0x4042db801e81bf) (w 0x35437d833f1126 0x4dc45f8023039e 0x7e06f80bb113e 0x29240e0823d1235)))))) (q (q (q (q (q (w 0x227422783cd055a 0x76434d86cb0d9a 0x73c44f88b90222 0x30c39084df0d46) (w 0x37e24380bd02fe 0x305207cc4df01f1 0x76420b889d0b6e 0x7c07c88b901be)) (q (w 0xc0118137117e 0x227c44980d50202 0xe37d833f0176 0x2cda00fc5f514d9) (w 0x118a011c4110c26 0x2f4a05dc4950856 0x13e461940df89f2 0x283450340f98d6e))) (q (q (w 0x32c5068bf881ff 0x44617f8a4a8203 0x252c093cd611989 0x35845ee413789c2) (w 0x6144d98346832b 0x35406f41c185ca 0x9ac4e540df85ca 0x8f62f485a313f6)) (q (w 0x8fe14c840314b1 0x1c0c318850117cd 0x220449b87bf0e02 0x17a411f89fb10ea) (w 0x8fe35b82e501aa 0x1ae425b82c10f2d 0x235447d82cd13f6 0xb940c283470fa6)))) (q (q (q (w 0x9760ea81dd03b2 0x2212093c12708a5 0x614583426b85ca 0x15142c4427f85ca) (w 0xb2e30585748533 0xbc63a687fd0815 0xd7c14582c909f9 0x282451142c98d6e)) (q (w 0x225c45d82ff0b5a 0x740ed81630592 0xe82164c8c10006 0x18cc2af81d306ba) (w 0x167c63e8741190a 0x14f4692431f8a7e 0x165c2cc82df0b36 0xc7c45d820f15f6))) (q (q (w 0x2a1c38084ff0c4e 0x21ec41c89371062 0x22742fa899d10ea 0xb2445786ab16e6) (w 0x3a437d8d850712 0x230435b88ad0006 0xc7e0ec801e8593 0x1f4a12ec25d0381)) (q (w 0x56a195cc311782 0x1074032850519da 0xab419a833300ee 0x6720adca990606) (w 0x8fa1b9c15b0666 0x30c211ec23d03ba 0x12ac3e9815b02f6 0x12041af8be113de))))) (q (q (q (q (w 0x21bc44e415b85ca 0x225c06a816302b6 0x56e00188c104ba 0xccc0ce8cc702b9) (w 0x8fe1818a9913ce 0x22bc270886f113a 0x227c12e889702b6 0x230445680030592)) (q (w 0x361400e415b9172 0x32a43e942c98df6 0x18d4139845c86eb 0x167c1458387053a) (w 0x55a139c0810d6e 0x2bec64a804f010e 0x83c2d688d10152 0xa3c13988bb1912))) (q (q (w 0xd1c1a2817b031e 0x22f42558375164e 0x3a437d8d85084a 0x2d5c44b8081117e) (w 0x22b4001848106be 0x32139c2c91182 0xa2e06680b914ae 0xdd635581ed05be)) (q (w 0xe86355893d16a9 0x13fc1e785410fdd 0xd641c08565190a 0x2a1c38083490817) (w 0x20c422b81cf03e6 0x283416f89370fb6 0x32c43a888110f6 0x17d44ce8b7909c2)))) (q (q (q (w 0xcfc1ba889d0646 0x230435b88ad01d2 0xb9444f83a10d56 0x228c13988af0006) (w 0x32d221fc8b902b6 0xd04543825309fe 0x10fc0c28181031e 0x1ea443a89370f8e)) (q (w 0xf3c469809d1102 0x159434681f30702 0x115c1ac82df039e 0x138406586ab141a) (w 0x21ec41883a10646 0xdd444e85f5133a 0x9cc45782e5113e 0xc074815b1146))) (q (q (w 0x361446088b9067e 0x102c38043418df6 0x115c0e781f3150e 0x283416f89371062) (w 0x1384065887510f6 0x17d44ce89a91a4e 0xdd41d0889d0646 0xc074833f0d56)) (q (w 0x22bc46086b7115a 0x22e40ad88a304e6 0x9ce37d8d850682 0x9d413885d70e01) (w 0x63c11e8275853a 0x21bc1a38b27068a 0x9cc44f826b057a 0x22b400186fb1b0a))))))))) (q (q (q (q (q (q (q (q (w 0x56c45188b90d6e 0xb7a0adc3411182 0x37c44f423d8d56 0x22bc06580fe84e7) (w 0x37c1c88897113e 0x1bec6c2849301f2 0x56c459848301d2 0x3e64608003115a)) (q (w 0x1adc00182c911fd 0x12cc2138ac481ff 0x17e42f387f682b7 0x5740ac8db88683) (w 0x132a0acca990606 0x27ec4888c0507ba 0x39607288c08607 0x220448880bb0605))) (q (q (w 0x240c55f43039032 0x22742fd81f10b7a 0x130c22d89fb1106 0x16cc44f8be10966) (w 0x204164816301ca 0x11ec2ab88c10d6e 0xdd444e40e58006 0x2a143e88349052e)) (q (w 0x298c2cd85b3117e 0x3444b8209030a 0xb7c06680b90196 0xe1c00180e903ea) (w 0x22ec07288af0d4e 0x1bec6c2838914ea 0x10120b1c0f9115a 0x1324079845f0d1a)))) (q (q (q (w 0x2a1c16689fb096e 0x235447d8d0d0ef6 0x1f443e987d5126e 0x1adc0c281c11862) (w 0x35ac530437585ca 0xd140c0818f0522 0xc0c3ed87bf1862 0xc0e06f82e506ea)) (q (w 0x27ec25b84c91a65 0x23ec686870115da 0x30c43e887d3126e 0xdd617286b7030a) (w 0x244427f86331b21 0x2a1c3808aed13f6 0x1f443e9893711f6 0x31f414e43918d6e))) (q (q (w 0x375414e440595da 0x132c5a285bf0b7a 0x27ec48883dd0176 0x222c47d87fb0fea) (w 0x63c2028887111a 0xe4461883450302 0xb9406f830306ea 0x1adc0728163113e)) (q (w 0x1bec6c285571182 0x22ec1c3800308f6 0x22b407c838914ea 0x37e52982d28177) (w 0x21341ce83990ac5 0xf4c60f852301b2 0x1df441388eb01e6 0xb4c01a87bd0f76))))) (q (q (q (q (w 0x2baa072c4f901be 0x2bd207cc29703b2 0x24dc656416397fa 0x22ba181c7d1101e) (w 0x1e6c45f834b0742 0x2ec35283010697 0x20343ed892486eb 0x1e6c18c88970dda)) (q (w 0x22bc040801d117e 0x22b400186fb1b0a 0xe4605d86a51172 0x20bc2b08afb192d) (w 0x1e4c3e9868d041e 0xa5c2f581850692 0xc5c18c889d112e 0x1bec6c2800301d2))) (q (q (w 0x22ec2d180bb0d4a 0x22b436188b90dba 0x228c45f83a10733 0xcf21cec39106ea) (w 0x3440bb82a71a02 0x7cc1c0860f0822 0xa2c50682df08ae 0xe7439084df0d4a)) (q (w 0x1bec19f83750722 0xa2e05d800301d2 0x11ac31980db1b9d 0x11ec2cf83871736) (w 0x31742ca433d89f2 0x16b4644820f1b42 0xd24148833d1176 0x1f6c3fd88270312)))) (q (q (q (w 0x223c44688bf0956 0x1b0c57a839912a6 0xc64451889d112e 0x22bc1d08301062e) (w 0x124c038819309f2 0x3a419f828b1166 0xe2437d8d850176 0x22e4456800308f6)) (q (w 0x161412085788517 0x22741568611060a 0x1efc16981cf03b2 0x22fc6b68721101a) (w 0x22b405d8081084a 0x159219ec00305ca 0x10bc694853d0736 0x1c8446d85db1846))) (q (q (w 0x1eec47580f9117e 0x225c0ec8be905a6 0x11ec1828307113a 0x1b3c00182e5115a) (w 0x2c4c2cc43918176 0x231445d87d3041e 0xc17281d91162 0x3402885048733)) (q (w 0x1e2445d813b0416 0x30c442187d31786 0x225c15581850e0e 0x4ac087812500ee) (w 0x149c1e6881b0252 0x186c199852f0a5a 0xe6444e82130c0e 0xb941c486fb125a)))))) (q (q (q (q (q (w 0x1bdc2ed86f30006 0x22fc2d186cf09be 0x22bc35183910f36 0x2ec145889f067a) (w 0x562092c8ad1172 0x36cc462412b998e 0xc6c44e813b83b2 0xb9405d827f112e)) (q (w 0x35c45ed41598006 0x17dc5b5420b884a 0x167c64283f919ae 0x27fc3dd88eb0a7e) (w 0x674179421383b2 0x331c321869d08ae 0x83c63285970b2a 0x43c10988bb0b5a))) (q (q (w 0xbac1768231045e 0x7644ff87b50f8e 0xe2419f889d063a 0x82c45782bd05ca) (w 0x22b445c889f1146 0x22ec3138a508427 0x19dc41c859b0b5a 0x241c20887b5135a)) (q (w 0x236c36586cd079a 0x1c8410982ad0c22 0x1bec6c28159117e 0x137c35186c305ca) (w 0x494451820b115e 0x22b445c828b113e 0x159a0acc0bb0006 0x195427f87f706ba)))) (q (q (q (w 0x23ac38087030bba 0x27fc3da87bb126e 0xf82109c5a30d86 0x13342ac855b072a) (w 0x3d442784691232 0x46440789370efa 0x1ef43a2842d0ec6 0x23bc39a80590f6a)) (q (w 0x84c0ee81d517ce 0x1d843b4875b0fc2 0x25dc59383450526 0x82c15e86c308f6) (w 0x2214172813b04fe 0x1a8c0ac879b117e 0x494451820b115e 0x22b405d86db0a22))) (q (q (w 0xc17286fb1b0a 0x16645c828b113e 0x227444b81d901c9 0x3d623d8305060e) (w 0x22cc17283ff1771 0x4960ec8da68233 0x354412081cf01c9 0x22746a782ad11d2)) (q (w 0x3d408c88bf024a 0x22b423d80bb0db6 0x227c59482e51172 0x3614038833f0516) (w 0x13e400181930df6 0x64c49380591166 0x227c17280591166 0xe8202cc0030516))))) (q (q (q (q (w 0x7444f88af0602 0x39605d800305ca 0x22fa07acaed1175 0x7040e782e70f66) (w 0xc44e80590176 0xc1c44b8119913e 0x361407280bb060a 0xb320acc3750df6)) (q (w 0x24dc46a84f313d2 0x225c3e887d310be 0x2bfc2178119118a 0x137c0df86f7113a) (w 0x1e6c45f8081115e 0x1a841ba889f02b2 0x39405d86cf00b2 0x20fa08cc6fb1b0a))) (q (q (w 0x29d445d83870606 0xe2405d8307112e 0x39402c88ad08f6 0x22cc00186fb1b0a) (w 0x1f6c41f41598232 0x12ac6a8851f1056 0x64c27c81591b96 0x39408c88b300e2)) (q (w 0x2ec36d833f0d9e 0xc23d86fb1b0a 0x255a072c059115a 0x15344d788bf052e) (w 0x33405c8185001a 0xb7c45d889d112e 0x7d453a89a50f2a 0xb9400e889f115e)))) (q (q (q (w 0xe2437d8d850006 0x228c05d80590d42 0x29d407a411981ca 0x1f4449b892b117e) (w 0x1b0c02c8389068e 0x61408c80e51146 0xc05d8319112e 0x2ec02c86a10696)) (q (w 0xc6406583aa81eb 0x36bc45788971aa2 0xcfc07a88b300e2 0x1bec6c280bb0db6) (w 0x46407288a300b2 0xe2c3a5890c80e3 0x10945ed88bf0f7a 0x11ec05d88af0102))) (q (q (w 0x228c02c88ad0006 0x3d6038889f01ca 0xe2414b8aef18b5 0x394451811900b2) (w 0x69c50a838a82b3 0x2ec07a8159117e 0x91c18e84e700b2 0x1c407280bb067e)) (q (w 0x6f401b88ee81eb 0x277c07b80f304ee 0x24dc3bd82eb0e02 0x24943e887d50f8e) (w 0xaf4361847b0382 0xc6c44b81bf830a 0x22b400180f5113a 0x228c05d86fb1b0a))))))) (q (q (q (q (q (q (w 0x1c444f811901ca 0x1ac29683f481eb 0x2c941e68a13142e 0x185c6ae84db161e) (w 0x6fc44e84df112e 0x22fc0408159115e 0x58c45980f50f36 0x228c08c8071113e)) (q (w 0x361402c86a101ca 0x22b405d80030df6 0xe8416488ae80b3 0x2ee58188ba80e3) (w 0x8ea072c1cf0381 0x272c4f5870103aa 0x21d432b87c7126e 0x1adc06a85e90efe))) (q (q (w 0x58c45140f5857a 0x1a742a881948233 0x1763ad805c82b3 0x94a0dfc36b0799) (w 0x2ce2109cc0312e6 0x109423a82ef0462 0x1afc26189aa8477 0x46c1628ae10422)) (q (w 0x1da44ba88550476 0xd1c59384ff0fda 0x1f6c3a786f9150e 0x21ec14a87c7126e) (w 0x349c14888751102 0xc54451889d133a 0x31c444b8a2305fe 0xc23a80810d6e)))) (q (q (q (w 0x1bec6c2801d084a 0x48c17080ac8423 0xb6403b88d3152a 0x2b619982ff066a) (w 0x46c45d82c51575 0x8ec33c89751906 0x13fc31387ed0ed2 0x2a1c3808347164e)) (q (w 0x1f1c49b87db0df2 0x220443d828f052a 0x2674693829110ea 0x16dc21286b7067e) (w 0x76c02c8081117e 0x1bec6c2801d0006 0xc5469641239146 0x31c0568123113a))) (q (q (w 0x1a5c52b81db112e 0xc07482110d2a 0x20445f8059082e 0x230437d8d85003a) (w 0x27aa00ec8af1172 0x1ed414e87c704e2 0xaf40c0818f068a 0x2b65bb826b120e)) (q (w 0x225c25583731146 0x22fc23a851b17c2 0x21bc44e82e50102 0x230400e889f0006) (w 0x22ca00ec8b9115e 0x22bc460801d01fe 0x1adc37d815e803b 0x1efc25c40c78006))))) (q (q (q (q (w 0xa4456e87491102 0x30c41a28181031e 0x48e4dd82d281ff 0x1f4c46a88e110d6) (w 0x56c5f084c301fe 0x57e00186b708ea 0x22740f8860d0565 0x22fc063889f02be)) (q (w 0xb240ed88970102 0x57c05641db8006 0x76c45180c7113e 0x22bc04080030592) (w 0x369200ec8c1003a 0xb7c11080cd0172 0x15c3fb40ad8d56 0x1d844ba811d027e))) (q (q (w 0x2a1c27f85010ed2 0x33642dd86fb1b0a 0x27421884530956 0x16dc05688d305aa) (w 0xd2445f828f0522 0x225c0c2818916f2 0x121435b82e90222 0x21d449b86ab00b2)) (q (w 0x2674440878b0fb6 0x2304001801d0742 0x4063558100818f 0xcfc12380c70645) (w 0x16424281010742 0xab405640c7803a 0x22ec44d88bf0b6e 0x33405c800d1b42)))) (q (q (q (w 0x22745b981ed05be 0x16437d833f018e 0x31e00e86ab1182 0x1c02080c2fd0741) (w 0x31c45c411d8d62 0x4fe270823e818f 0xa4c3f6896701e9 0x9ac1a28c3110de)) (q (w 0x63c13a800305ca 0xaf46188345164e 0x225c09f88a304d6 0x35400e86b704ba) (w 0x227c437889d05ca 0xc45c88c1018e 0x2da42a68b8a818f 0x1a9c2da81f50af6))) (q (q (w 0x341c42540f586de 0x27ec25588bf0bb6 0x23042428911190e 0x7402c80c706de) (w 0x152c66c884a82bf 0x3d20c4c4850d3a 0x31c02c801d090a 0x15ec0e78a6083b7)) (q (w 0x22fc44085b10f7e 0x1a9c46089a902be 0x74063818906de 0x57e00182e500b2) (w 0x7042188137112d 0x7f40f481cf001a 0xc0af889d0c0a 0x6241b786a7090a)))))) (q (q (q (q (q (w 0x31e02c801d018e 0x31e06381db113d 0x22cc0afcadf1339 0x22ea0edc8c1018e) (w 0x2d7403d8da1080a 0x1e2c0a0800d0692 0x33405c89370fb6 0xb7c26088751102)) (q (w 0x228c0f6889714e2 0xcfc1d08101062a 0x64c46086b70df6 0x1aac00180c71166) (w 0x9cc0ed889d003a 0x31c45988c11172 0x32c16f407b8006 0x254c260889703ea))) (q (q (w 0x1bec2378d8509f2 0x31c45981930d6e 0x1ec35388c10006 0x16403d80f5003a) (w 0x31c4598273003a 0x1e1a00ec8c10006 0x12d41b384cf0c66 0x25e406c88a307ae)) (q (w 0x1c04180842516be 0x1bec37e879b1b0a 0x24dc352846f071e 0x276a03dc0d711c2) (w 0x3cc03d88b315ee 0x1f4c3ea88e10ef6 0xc0c283470fa2 0x20445f801d00b2)))) (q (q (q (w 0x123a03dc46f0592 0x1ec44b83190f36 0x7400180e90d4a 0x22e44578081117e) (w 0x22742db89ac80f7 0x31e44f88b903b2 0x1c0c0bd84f31655 0x1d2c3ea86c11862)) (q (w 0x1ef43a284e7126e 0x70416988970f6a 0x14443908417018e 0x1ec44f80d51452) (w 0x16400186fb067e 0xb2404088bf003a 0x11203dc46f115e 0x105c00e80030b6e))) (q (q (w 0x11604088bf00b2 0x3d603e8291122d 0x3d444e861104f5 0x36c42685151146) (w 0x8e425a834301b2 0x1641c7818517d2 0x1df404088bf003a 0x12ac1eb87450faa)) (q (w 0x1d2c21e83670876 0x109400182d30f7a 0x22fc390804481eb 0x11600e88af0102) (w 0x22bc022816113b5 0x5866c289da8203 0x22e4001847501e9 0x1643908417018e))))) (q (q (q (q (w 0x745148081117e 0xb2406a833f0df6 0x3d64578101113e 0x189c38484750d81) (w 0xd0c14785b70cf2 0x14ec298817b09e6 0x1f5407a889709ce 0x1ef43a289370e96)) (q (w 0x105c06382d30f6a 0x35451485110e42 0xb2403d8101113e 0x16400186fb067e) (w 0x22bc04088bf003a 0x1144da889e80f7 0x19ec500828f039e 0x18243908417145e))) (q (q (w 0x22fc03d85b1003a 0x61416480590102 0x1bec0b088af0006 0x27240d34045915e) (w 0x1c8451784e71542 0x225c0b086090d42 0x1ec00e86fb008a 0x1644578081117e)) (q (w 0x1b3c18086f6808b 0x1a6c50289c880f7 0x20624284df0d46 0x103207ac29718e9) (w 0x22ec3138159041e 0x1b0c4ab8937023a 0xc041a488a30fa2 0x61435180f50742)))) (q (q (q (w 0x121400e84df0006 0x26a080c059008a 0x96c12c811d8096 0x29420c852905ea) (w 0x358406780770866 0xf3421789f90252 0xccc6ae86070c36 0x227445183050512)) (q (w 0x227c17280f9160e 0x22e435180e90202 0x137c00181850266 0x740228081090a) (w 0xb5455b40cf80b2 0x14f4694410180b2 0x29843dd88eb0aca 0x40444f80c7063a))) (q (q (w 0x5c4217844f06b2 0x14c42ed8c230c22 0x105c3cd88db12ba 0x33c45f80bd0e42) (w 0xcfc26f84850102 0x7402286a300b2 0x31e00181331172 0xc041a48dad1145)) (q (w 0xc0c280cf803a 0x22cc45f801d01ea 0x4a602283a10203 0x56611886330f1d) (w 0x205c45d85410bca 0x10241da87ff11a2 0x209c218852308ae 0xb5425584bf0962)))))))) (q (w 0x254c446888b11a6 0xa543618af5015a 0x33c2db88a3051e 0x1a8c1c783a10602) (w 0x19440018185003a 0x13e437d8d8508de 0xb0c04500b2 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8523358232),(2,108312969625746),(9,26598766346968594762637317),(13,257522057164194992526507319301),(14,16912474177),(15,38388006927212796845596708),(16,4685981958108927688757),(17,72846082657519208192385181),(19,125357748953229),(30,7969952794534355280005),(33,886403455877045606088843010118),(34,14228119617),(36,7969898749689559416977),(44,13422813249),(46,14499483153443491807245),(56,846776244271325241),(61,9335151509363249078453),(63,97019876106803838911193105),(64,1139548709535260873),(80,15975249690491451785235),(84,10403119255),(86,1044952223686459556),(93,1126025815219912806),(94,9335137992516784791700),(98,118761551470745),(99,1026944418621956125),(100,6641399885817031630873),(103,57128423270156394715021344),(104,77380624540868922469310629),(105,1053966022695551133),(106,974901),(111,26598434305568670920941576),(114,743129676201041945),(117,76473007546184552854880396),(122,1139510219110883377),(124,34155880939179279372230681),(125,16174489702),(127,6490680585381991019924971137114137),(128,72543814169502616260190237),(136,117110539198621),(140,6862760805903305736217),(142,7674750854956036792460),(143,945843343459516563),(144,75566055071195379098968221),(145,102770058244429643142864901),(146,314467298823712509834096386080),(147,73752592536779443454361757),(148,8855446061211441438749),(149,557139516457655171958430761117),(150,102265051635858),(154,34155733455309678701838365),(155,73752777004220180549877917),(157,34155880939182578645508141),(159,1013427026697494685),(172,8620338555198160893675308820422701),(173,563017029738233941),(175,572025878931578925),(176,4888598035165681692684179202220061),(177,4685909879624168833049),(178,783712657094131845),(181,972865490711117969),(182,972864940955304072),(183,11476934800),(185,8560194582591138570249),(186,1445724208050642973),(187,1360031),(191,117108861247637),(196,1031449124338835657),(197,1031443075414147225),(200,38387896287282400837812262),(202,73752592536779443454517410),(203,4353895527688316821577),(204,207187025617633284),(205,106114550341789),(206,123706736386205),(207,106114550341785),(211,9335178533710396661980),(215,88520954880096),(217,5192853998051396058752934149816464),(218,1008911880453062808),(220,9445872510601608790204),(223,1053962173867958469),(224,292763115253375001),(225,124825391170226766032961571),(227,604183655912936430039031128212),(229,128655344099495),(243,139098488995884),(252,846776247359053957),(255,107599010100150317097787460),(261,30528513220560428170911769),(265,2190740417209112589831137072021529),(281,222850063218666273810692571149),(282,119686976898087566174306320),(283,7969898772229077925988),(284,84628054292745779161538582),(286,117110136406164),(288,9335110950025614958756),(293,5192925808548235067940539735605422),(296,633901773896676366566060236932),(311,1032479775865217114839464714244),(318,1053944579265757355),(321,6896326311549690813738762124304412),(322,7748727257969558015385141793980438),(332,108203214782565496453390406),(333,2361403943108284235792),(334,4132291374184401190928),(336,1153027620096811168),(337,132503030833310),(338,12953460894),(339,16174686366),(343,8707732492637753811089),(344,72845197092188885391384712),(349,72544109330914749225156772),(357,73753367372096930460573892),(359,250090487439994155861417541637),(363,1787966988774432805),(376,33853465088905123471802384),(380,106115556941882),(399,38388006927212796845662253),(404,12953542800),(405,292763115253399577),(416,1837537374759501869),(444,1044961021390069893),(464,14295728309),(467,7281699522264029464335698652168238),(468,73752592523266994701131924),(470,1148550411634393254),(478,574473094970082794893888233608),(482,1783461189653897241),(491,1531272257522516045),(499,1541609220404164652870729489031172),(510,106389641527145573804253216),(512,9445872493554614640766),(515,500951473975629049350865408352281589841936),(518,130857387704486),(519,72846488485888830138253452),(522,9445818464105129156753),(556,869294244891959444),(566,972877035583201416),(574,106389641527147772827476000),(598,9445872510600534778013),(599,14611532742964030554209),(603,208915598630941),(635,77380144830940816776495277),(642,7674638256168252833925),(646,42208120912559538892810846148895162525),(651,846786653761943451193435234326),(656,139103724937389),(686,2535603288355037357266215996137522),(696,604185167217784900915444359316),(703,1062977070777794724),(722,5192923331761572853466408125366472),(723,1148557009174143198),(739,129359564199774646644260906),(765,33853944816854227697106988),(766,77380661380310577234706608),(768,4888526236156368524870305942093964),(778,1148557008570163405),(780,9408970009756571443397),(783,1135039063399366828),(786,69827377766485),(798,1085496718383702182),(802,9445881516150992011439),(806,16846274791),(809,116556756394081),(825,9445818464107210014865),(830,89070979195029),(831,95668317429913),(832,5977452229146098933896),(833,77380587633871625771245612),(840,15790962431127678763058),(854,9445881516151394861281),(876,1873567272162738286),(886,186923755413577),(890,1153060608667254972),(892,3449173),(895,95118897062021),(898,139104596959389),(901,1581182),(903,17047535735),(917,99516675170332),(921,213862125879372),(922,216056316706820),(923,218255339962372),(924,47189460020232768692447889819967815684),(925,15827612679809471152133),(928,1612345298226061350),(930,3449141),(931,15680038727219794739205),(932,217706389553168),(933,3514709),(935,3547417),(939,3350793),(940,22971287808256118655918084),(941,3219725),(943,15384953880132746133523),(944,215507366297616),(946,220455168622608),(947,15495688377875262816278),(948,224853215133712),(949,15680227885003563155494),(950,15790908349445820465190),(954,779214004799283336),(955,292182262275106971592597643286),(957,3449113),(958,3514649),(959,1711436586065731685),(961,52174024439606996133911289381980880912),(962,792724804889419921),(963,1228902),(964,3416349),(965,3547421),(966,126035018195834416413818922),(968,103064505186860938618470429),(970,16980025501),(971,2535571103424877847793002120101892),(972,3252517),(973,1139544862318403772),(976,995397782834741403),(977,4482947375374627096552869110947985),(978,3416365),(979,3481901),(980,3547437),(981,15385134061506068627506),(982,15532708014095745040434),(987,26598434305576367502336008),(991,3547445),(993,1040456320640295058),(995,3383611),(996,3416379),(998,3547451),(999,950371684984594581),(1005,3547457),(1006,3219781),(1007,1531272257522507853),(1012,3481929),(1013,1044945627421900945),(1014,1765446791144415257),(1016,217710416576588),(1017,9445818463005819084976),(1018,3481959),(1020,3481969),(1021,3514711),(1024,210560436600885),(1026,2535519103596072255525511036608534),(1027,68727664812117),(1029,4612172455571360464925),(1031,3383639),(1033,3449175),(1035,216061149134924),(1037,1139532766214004890),(1038,6896326306411387140990414600421404),(1039,563009331009069092),(1043,3514721),(1044,1783634368037486621),(1047,3416421),(1048,3449189),(1049,3121509),(1052,3383655),(1054,3449191),(1055,1441205211435040797),(1058,9003078578194030895252),(1059,4949435369223912697051987509067924),(1061,8449599696438547857609),(1063,15237560108916392214578),(1065,201763470950416),(1070,9224403481030506987717),(1071,8191345281055680061597),(1073,77380587633871627315060941),(1075,11879686302),(1078,77077913394053208400593041),(1080,77077913344507014825640081),(1083,37783433305411993916342304),(1096,900799649261617176),(1098,1067479570826682530),(1100,8855009169164888449109),(1104,17047126135),(1108,14227873881),(1109,9335092949923038453923),(1112,38387564200851425974460461),(1114,279804977834492407918379769892),(1115,194068164771872),(1123,279803768724218863350991659040),(1124,12986944727089064181789),(1125,106389641527145573267013661),(1126,139103926198429),(1128,132506654736520),(1129,12148056210),(1130,3416373),(1131,9445818464106941522065),(1132,208915598770235),(1133,9445872513899808170197),(1134,3911115109376611991556),(1135,139103926231261),(1136,3416405),(1137,1445706063827083346),(1138,1148521820909306012),(1139,125907571843236),(1140,139103926198485),(1141,3481957),(1142,2924853),(1143,1697253590914048327684),(1144,111225344823623436009480237),(1145,1053968771944571045),(1146,9445818463007228207249),(1147,2941285),(1148,77380144799411771899379857),(1149,3416445),(1150,844309262526098174556393177117),(1151,37783433305407044301815833),(1152,196267188027424),(1154,584378427639960483573290868876),(1155,169328750559285),(1156,4612172457768638652452),(1157,1085495064686436497),(1159,11363649243757330972717),(1161,1711506405389639781),(1162,633901773896676373714362441946),(1163,2656538328690782707716),(1168,2793781),(1169,229256698241116),(1176,130857387729062),(1177,127008962134152),(1178,98960409042969),(1179,3383679),(1180,106389051217824416216391709),(1181,106115020202132),(1184,37783433377478385121165360),(1185,1873533182872518688),(1188,99516675203221),(1190,11141316754),(1191,3911115109377417396240),(1192,9224471045471620341970),(1193,314473646569853338256736452640),(1194,2576168112700718175857000131002448),(1196,959351393092796563),(1198,77380144799410671918325920),(1199,119310501748820),(1200,119310501748832),(1202,16980598910),(1204,1031421083302281352),(1205,7859218283048077516936),(1207,9445872513899338105005),(1208,959366236768223379),(1210,3219739),(1212,186922681532441),(1213,10478313637148908298252),(1214,139105067049173),(1215,574473094970082794893887996036),(1216,96768768639112),(1217,70126110063690805182267524),(1218,3023205),(1219,146090526637718666236546646020),(1220,1450145),(1221,7674638256168789745804),(1222,2924885),(1223,332152148266247925844697762570082240077860),(1224,1335446),(1225,8560320698775009566884),(1226,106389051208817216625811481),(1227,1878069770600488985),(1228,208915598639163),(1229,3984960646213924364326),(1231,707149264204234897),(1232,9445881522748867313884),(1233,1139539913710534820),(1234,16980025517),(1235,127558852313224),(1239,1139543212245663908),(1240,16175145062),(1242,2398328960301654114336),(1243,2398342472750139310112),(1246,132506520494216),(1247,16175145060),(1248,127555161317512),(1251,9445881521099398504670),(1252,16980598988),(1254,869278850789572753),(1255,16443154556),(1256,4612122914324849532953),(1257,238047824592932),(1258,134155788001428),(1259,1153060609203740829),(1260,8855504637148823593123),(1262,76473265985273360310304932),(1263,84628054328774576381829125),(1264,8707908163813708046537),(1265,1532048),(1266,1085478022793167006),(1269,1414200105942532138),(1270,37783433377473435976507465),(1273,12618104422856315805718),(1274,169882936098924),(1275,66497450946868960168149137),(1276,1139531116745236628),(1277,208915733127276),(1278,1908935),(1279,1387141124581662756),(1281,633902378359572664730294550702),(1284,134705745551558),(1285,1062978720045375689),(1286,117112149811348),(1287,95667780509840),(1288,972888033719427172),(1289,1053968221517553861),(1292,1040457422299799716),(1293,1139531116543770772),(1294,122607426191521),(1295,4169428086951019880473),(1296,1085486270942593169),(1297,134153036538013),(1298,1540287703718469705),(1299,9335178535358053064861),(1301,463926292661215270),(1304,119859250946199),(1305,9003074084491283415204),(1306,1130533264211648676),(1307,12544240887016878317597),(1308,8449491577607535337605),(1309,107598567396306945705582628),(1310,13134568225872584286281),(1311,106389641527147773028802592),(1313,9003042556543501631629),(1314,15369470133),(1315,187471095005216),(1316,77380513734289947086135456),(1317,117110606307485),(1318,196266382737444),(1322,31133566534280436378812438),(1323,1335448),(1325,4612082381929344098333),(1326,37783433354950490037330002),(1327,15384998937023700467765),(1330,1531291499445813333),(1331,4686036006804967432228),(1332,3800475185030400983044),(1333,3984965149814424248393),(1335,1711437685778554909),(1336,1711436584387567645),(1337,4888645091397863576852611242066068),(1338,15504023750),(1339,132506654589064),(1340,27808540860944495961088050),(1341,4686036006804967432265),(1342,1126034062765080739),(1343,12618253054838158540870),(1344,1044945626281066649),(1345,59544208851537449188081700),(1347,1720444885033467998),(1348,33249297426087129653755926),(1349,5192923331760982463072209833967816),(1350,116561655111769),(1351,169328750534692),(1352,127555161219208),(1353,1044945626281066641),(1354,132504641388689),(1356,102815948365981),(1358,1144045712361414830),(1361,12618104419557579472918),(1362,2089104),(1363,1581200),(1364,1720506457818873974),(1365,7822230225905956069522),(1366,186923486978077),(1367,11585104776271969533997),(1368,77380144857965713075601581),(1369,77380661380310575825158317),(1370,77380661380308376332140689),(1371,132504641372318),(1372,4685981958111746498633),(1376,9445818464106203160752),(1377,972888031169290388),(1378,4612235508165368258642),(1379,107598567364772951415431204),(1381,1031417784297619619),(1382,8117414157133615882380),(1383,1391679359026610202),(1385,1715938532197285914),(1387,12544240882069076066377),(1388,14021056788618216669269),(1389,12953264265),(1392,1531274456747122707),(1394,1139543211641413805),(1395,16980549732),(1396,1126034061355425955),(1397,2398315446753187569689),(1400,38387896273766103391027270),(1401,1720444884228038715),(1402,210015244525627),(1405,11141316757),(1406,1080995318115123374),(1407,139104127590618),(1408,11401155247845573148708),(1411,292766415130632224),(1413,3578961116714783645721),(1414,141304359002208),(1418,14093884496544566927454),(1419,1153060605781188768),(1421,115759001155155279460712518),(1427,1441187618644811801),(1429,77380144799411771899715744),(1430,1139541013557977306),(1431,9445872513900143747292),(1433,218257017954308),(1434,1531272257522401299),(1437,15054074455646171471931),(1438,124826092412243085021896739),(1439,9003074083389556687011),(1441,8707732494287625289885),(1442,940872212958121492495670321182),(1444,1098977825887821971),(1445,1153061708514549982),(1446,7261949424761318277199184030646294),(1448,1711436583582261277),(1451,4612082381928404574237),(1454,10478164997470417035289),(1455,186923151433753),(1457,2535603290470878943056946906439748),(1458,1720444884832075873),(1461,477427195334377476),(1468,4612235519708696518688),(1469,279807093712985193746897698841),(1471,5132068668962636007108238560764052),(1472,9445872508951536042110),(1476,139103590424757),(1477,117110136389781),(1480,2810197),(1481,4353854990343868162118),(1483,140750441906333),(1484,314470925933374899177314893846),(1486,1148549862415745254),(1487,29319919509904116838572061),(1489,4949492321115697447297210518143141),(1492,124825944802264998271008838),(1493,107900983327660189825146950),(1495,1126034063033688274),(1496,124825649627337670391283734),(1497,2656484278898184495108),(1498,972865490711019543),(1499,779214005940240520),(1501,13023815695588877860917),(1506,99136086636479396184662024),(1511,1157556508760162462),(1515,8707908163812835532964),(1516,208915598811243),(1517,1387144423317872665),(1519,65289410742128095838478472),(1520,4612100397977322324021),(1521,12953329821),(1522,1788098380615294980),(1525,1359895),(1526,2398342472750139211808),(1527,3911146645022182850576),(1529,959377231817367688),(1533,12544182333624451407877),(1536,1711437685778686053),(1537,11806353092075854364697),(1539,127554355789863),(1540,1715941285204770926),(1541,9445818464106941120593),(1542,9445881521099398504607),(1543,9335115478367811158212),(1544,14647169687227289714692),(1549,1581233),(1550,96768030212135),(1552,881516070650823149021779632196),(1553,139104396091610),(1554,314473646569911887800805556294),(1559,15369281682),(1560,1441187618443493401),(1562,127554490237073),(1564,1531292598487195673),(1565,37782510914145868839157785),(1571,1044945626281050265),(1572,108203214796077944535818278),(1573,14056991003448674394150),(1575,37783433305411993647423513),(1576,1144045712898310318),(1578,38388006967746293205270566),(1579,9445818460806795624557),(1580,13134590746619634556964),(1581,15369551974),(1583,4685981958111746596949),(1584,37783433282890696774557732),(1585,117110941851805),(1587,1067478470241067140),(1588,4807505549160268381303404256886916),(1589,229254349103129),(1590,127558852550792),(1591,31435797993673398306619428),(1592,4612235505966143651869),(1594,16980025388),(1595,132502292562056),(1596,1044961019443609733),(1597,125907571703941),(1602,13134568225872584187940),(1604,1892502),(1605,1031438677367636101),(1606,9003002016999425630355),(1608,1044931882184147077),(1609,127554959843461),(1610,127555161342085),(1612,604183655912936430039030988932),(1613,1711436586065551445),(1615,1387164214527172653),(1616,4169428086948872208429),(1617,2924887),(1618,5192928284428276736202445264945333),(1619,4612235516961461280797),(1623,107598235323386772274618404),(1624,32040260867454665727688722),(1625,15237542081323072110662),(1627,1715941284600668219),(1628,572019281996030025),(1629,1044941227429077125),(1630,13134590743870720876589),(1635,117108861280405),(1636,9003074083391570256068),(1637,76473782561670216291983549),(1638,1044931882184392850),(1639,13490462822),(1640,127556839284902),(1641,4612122914324245553177),(1642,1581114),(1643,107598235323386771469148165),(1644,128657961754837),(1645,812122821726079750339444654148),(1646,77380587633871627247648941),(1649,134152566505605),(1650,134152566546565),(1651,463926292661215268),(1656,9445872506202085826686),(1658,563017029335457821),(1659,77380587633871627650687164),(1661,4612140932571247058989),(1662,2535603289261842402443279603408941),(1663,12953329817),(1665,77380661380311127393173680),(1668,77380587606839580968591486),(1670,1878069770264707125),(1671,141295700803680),(1672,107900798860221651819823152),(1673,9445872513899673854140),(1676,99139628415845147576156228),(1677,210015244755041),(1679,68010268680586249578479773),(1681,138554573095021),(1687,139100771754132),(1688,11141324947),(1695,1711436586065731629),(1696,1711436585461456925),(1697,1711436585461579853),(1699,309519165997558260570410696731),(1703,66497856896817626956333100),(1704,121504357056540),(1705,227807566732857315861236940832),(1711,127557375934609),(1712,9003002018649834406021),(1713,1153060607123480733),(1715,1040457419816485010),(1716,779214005873033361),(1719,96718234970215894076465177),(1722,633902377437140877206304964765),(1723,6653284013773808845578436851466244),(1724,9335178527112789926098),(1725,9408979025752724644060),(1728,1148550412171428044),(1729,208922041360443),(1730,2080887),(1732,230901804367904),(1734,8560226109437932511365),(1735,17114816716),(1737,1148547112965415122),(1738,1139544861915799762),(1739,1884279),(1740,1085497818029531354),(1742,140754468479133),(1743,1148547113099509926),(1749,38388006895683750492110877),(1755,5152358512554269436051270160318637),(1762,1098977825753563282),(1765,628950013739467289273566757052),(1773,1080973870255366241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453877 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c46984310329 0x254c14784ab015a 0x361423c84f9019e 0xc042db88a30d86) (w 0x16400186fb0742 0x58400e80450d46 0x4a44598003030a 0x1a0a056c01d18ea)) (q (w 0xcfc45f872d01f2 0x11435180030df6 0x702067c01d0d9e 0xc1444e812983b2) (w 0x24d458388a3003a 0x2b444f8003030a 0xa0b0c8b9018e 0x31c056889f0252))) (q (q (w 0x73c12041299172 0x23a419a81c10546 0x584094889d1a9e 0x2c1c45180cf0ca2) (w 0x31c056889f126a 0x7436d8003030a 0x2b645c8045086e 0x225c063c3190741)) (q (w 0x33e00e8045015a 0x2f4390814912b9 0x228c44e813b117e 0x121400e83070636) (w 0xc1728059008a 0x1a8c45581368253 0x278c20c8d1e826f 0x5ec09b842f0a1e)))) (q (q (q (w 0x22ec4518335136a 0xa5c0ec88b10276 0xc17284850df6 0x227c094879b117e) (w 0x354445c8897019e 0x1a8c36d8437015a 0x4de00e8059008a 0x1c0c08784f31035)) (q (w 0x1ed43e3893705da 0xf3436182bd120e 0x4fc51386071146 0x4a437b8137113a) (w 0x33c44f80d505ca 0x1a8c02c80030102 0x2b46a888971172 0x7436d8045086e))) (q (q (w 0x228c0ec8bec8103 0xc64183889f126a 0x22cc0018193003a 0x1ec286872c819f) (w 0x4643518d63066a 0xc37d833f00e2 0x1b6c02284371aa2 0x20406788b3003a)) (q (w 0x1c645c80ad112e 0x10bc42f84f30249 0x358c37b872d1846 0x7645f688a30d9e) (w 0x33c038889f126a 0x22e435186fb067e 0x10dc0568d51112e 0x64c00e86db008a))))) (q (q (q (q (w 0x1c604088b30006 0x27241b5806b081d 0x275c6db872d0dce 0x204038889d0636) (w 0xcfc05688971aa2 0x10dc36d80590df6 0x1ae00e80450d46 0x212c2178aff1991)) (q (w 0x1a8c26f84850312 0x23a4539407186de 0x15fc4f082d50a96 0x225c08086090b62) (w 0x1ac038836f0632 0x3a402c801d008a 0x1b3c08c407b8006 0x1c445986fb1b96))) (q (q (w 0x16400e804500d6 0xe82040c33f0006 0x5ca03dc04500f6 0x286407b8523071a) (w 0x1f640e7877b104e 0xa5c6b78aeb0faa 0x15fa056c19306de 0x2b445f860901ca)) (q (w 0x228c18388970b6a 0xdbc23c84f902c6 0x1ac03889351166 0xc02c801d008a) (w 0x282a067c07b113e 0x20426b88e915fe 0x1ac03d8935019e 0xc02c801d008a)))) (q (q (q (w 0x268c47489dc80f7 0x33e30b831703f6 0x24d445983050231 0x2274067800300e2) (w 0x7402c836f00f6 0x1cb2072c06b008a 0x152c4b789e10b62 0x20427488e91392)) (q (w 0x185c067893501ca 0xdbc038807b113a 0xc37d833f00d6 0xe022801d00b2) (w 0x7636684d3034d 0x15da022c4ab1245 0x8bc4f540599746 0xb5c169406b8586))) (q (q (w 0x20635d8c9a80f7 0x253a067c4c31a85 0x16a072c15b07ae 0x16e12a8253002a) (w 0x40626183db0871 0x234c52b872b05b1 0x1af411880e48233 0x954080805a81cb)) (q (w 0x63c3f6875b01ca 0x21ec37c88810f52 0x472080c6bd0dbe 0x2d416c411d854e) (w 0xc54099811903da 0x17242ea8266816b 0x67427288f88233 0x4a61518676824b)))))) (q (q (q (q (q (w 0x4de1e683cf129d 0x1be4166807b12f1 0x1ee440887b0f7e 0x4ee44f89d11165) (w 0x4fe3768b911449 0x22ea0a4c011122d 0x12f409e4161841e 0x5c638c8d0882c7)) (q (w 0x5ce2ea82870c91 0x69e30784ef1341 0x26820e0c5550d3d 0x230a0edc4e30c36) (w 0x61409e41e98006 0x7ee21188e2827b 0x1d820fec2bd14f1 0x265c459405d80ba))) (q (q (w 0xa5c68742119182 0x2045a2423b913a 0x11fc4594081819e 0x2cac2488534819f) (w 0x9062db88d6847f 0x2b1212aca23112d 0x394177811b0966 0x63c14887ed12ea)) (q (w 0x1be41a38345164e 0x220443d87c70fb6 0x17d435e86df10ea 0x234c0fa809d1172) (w 0x11d452b872b05be 0xc5444e80e9084a 0x39644b82ff1146 0x230208dc21d0135)))) (q (q (q (w 0x2a92072c25501ca 0x1ec1e2425590e2 0x60445f82930102 0x19ea03dc347068a) (w 0xf3401186130766 0x225c07f889d1566 0x105c29d8345051e 0x5ec38e8b2b0a06)) (q (w 0x12ac25984c3068e 0x228a011c47517c2 0x23545ed8081866e 0x9ba011c0230fa6) (w 0x1f4c46a88e10246 0x11d45f084c300f6 0x3fe44f807b917e 0x2a92091c49104a9))) (q (q (w 0x2f8425581230356 0x3a444b88ad0902 0x3fc44f8023086e 0x8e072813b01ca) (w 0x2302072c04b0775 0x225c38280238046 0x76451d40ff913e 0x9560c98c308247)) (q (w 0x2a9428181ab11f1 0x26842ff81a7079a 0x1b1c14141a789ce 0x69c45f42598d8a) (w 0x12644a741a78046 0xbac1768231045a 0x11d45af83d704b2 0xd0c0c0818f084a))))) (q (q (q (q (w 0x144436d889d052e 0x1d143e3874b0faa 0x2f6c15e87b50f7a 0x12b418d81a71146) (w 0x3fc001802302e2 0xcec2854171912e 0x1f5412a88b2834f 0xcdc4518bdb0e8a)) (q (w 0x5c60b880ff04ab 0x95212dc717117d 0x8c07f81710e32 0x21b41f983cc8047) (w 0x9042db811d0c7e 0xa9c20e88710922 0x8fc281850700ee 0xae408d88d681ff))) (q (q (w 0xf34552863f083a 0x139426a815305be 0x67452b80ff0e56 0x94a08dc8970672) (w 0xb7c08081cf045a 0x1ea452b872b084a 0x60407686df1102 0x2de42f7829701db)) (q (w 0x227435e811b117e 0x288c17f83151146 0x10dc074889f112e 0x1e0a08dc02305ca) (w 0x1f7c34782ed02ce 0x21d43e3815b158a 0x1af4370887b0df2 0x149414a829102e3)))) (q (q (q (w 0x1be4413834915c2 0x220443d887f0fb6 0x1af412ec8770dc2 0xbfc18a88a3113a) (w 0x22cc51181930976 0x46c09d80cf112e 0x227c3ca88968237 0xb9408d88c104d7)) (q (w 0x17bc076411b8046 0x1444687823b16f2 0xc18a889d0236 0x288c17f88a30d7a) (w 0x9ac460889f112e 0x3b6074802305ca 0x22cc0c984bb04b9 0x227435e80ed019e))) (q (q (w 0x230417f83151146 0x227c44b826b1446 0xd1a011c02305ca 0x26fc43640ed82ea) (w 0x218a08dc5db0bea 0x4439c41758c1e 0x9ae13882ea84bb 0xf7c39c8a691679)) (q (w 0x1af408b8a5d049e 0x365c45d83371146 0x109440280d91006 0x1f6c1a1807d027a) (w 0x11d43a780f70022 0x2d7c406878b0282 0x8c0c288c1098e 0x19dc2ed8a5c80fb))))))) (q (q (q (q (q (q (w 0x2a94451841d0d7a 0x109403e8641066e 0x1f6c1a1828f08ea 0x131c45f8b5f101a) (w 0x1f601181851182 0xeec1288d8d156d 0x19a404785310922 0x1c5419d8aa50cce)) (q (w 0x7428189a1047e 0xe3421b80e909a6 0xd0c63587d2803b 0x12ac33b828f047f) (w 0x2a94377863f083a 0x25940c28c23122a 0x72137c0230006 0x25941378503138e))) (q (q (w 0x1f600188bf00fa 0x89a137c59b10d9 0x202139c989011e 0x230407682758d7a) (w 0x7ec34f40ed830a 0x7ee44e82970686 0x3dc1b381d31765 0x20bc3bd897918b2)) (q (w 0x1f4c3ea80d911c2 0xa5c27983430eee 0x22e444e8715143e 0xf2430a81db0c92) (w 0x3b44b28651030a 0x22ec001802300fa 0x1e419c84251b2e 0x1fe4203427b954a)))) (q (q (q (w 0x205c3eb862f0ffe 0x12d42628343129e 0x287c44e81fb052e 0x16ec30385cb0b3a) (w 0x2bfc1e680db1172 0x61427985030eee 0xc4b285110046 0x176c5528079084a)) (q (w 0x7ec57e871483f7 0x19444d085db04f6 0x8c03e80ed12ca 0xce46cb88bb0006) (w 0x227c07a823e83f7 0x228c0fd84ab03fa 0x3b40c28425066e 0x1daa0fdc02300fa))) (q (q (w 0x7ea13dc22d040a 0x35c64441fb88ea 0xd0c3ea877b0472 0x82c2d788ac84ff) (w 0x83c01888b90446 0xaf43db82610a42 0xa3c07a889f063a 0x228c0c28133067e)) (q (w 0x1bcc4d0833704fe 0x3b4001896503f6 0x7ee011818500fa 0x7f444f80f51aa5) (w 0x7ec25583371146 0x1f40768185084a 0x20fa03ec4750046 0x3b645982110fa6))))) (q (q (q (q (w 0x93c12485c7129d 0xc5c534889d0522 0x227c08b8115002e 0x5045ae8a650882) (w 0x1e244708a5f02c6 0xc407b87790efa 0xf3c1f283f10136 0xa3c03c84bd030a)) (q (w 0x28f406d8148802f 0x23ac11c80f70282 0x2034404874f0f16 0x22745af8291052a) (w 0x2e042ed86111172 0x33c0c280031342 0x1f407688b3097a 0x12740d341498046))) (q (q (w 0x295c47a855483f7 0x227c1e6849f0d3e 0x189c45181fd002e 0x2d2c38a8337154a) (w 0x6d406786f103f6 0x12f419f813301d2 0x1f407689651166 0x52421280030046)) (q (w 0x22b200bc8bf1176 0x202451088eb147a 0x182445c8b5f154a 0x22cc25e80170bb6) (w 0x22ec45f802301da 0x1f421b80e9091e 0x12f40c2823f071a 0x5e011807d1166)))) (q (q (q (w 0x20942d68c0b0a39 0x169445c8a370df2 0x12f421b8a03115a 0x1c5427982a70c82) (w 0x5c3208c0d0672 0x22cc0678185117e 0x8c03e80ed12ca 0x322465240178006)) (q (w 0x8e449c80d709e6 0x297c3bd8827113e 0xd1c3e987d50fb2 0x12f407680170ca2) (w 0x33c0c284371166 0x13c200bc02300fa 0x1f6389849d1582 0x16cc456835f1171))) (q (q (w 0x228c4368b570b6e 0x23041478337154a 0x6f4102876c8293 0x45c4a780150f2e) (w 0x5045ae8563022a 0x178c3c588eb027a 0x20243a5811b0be6 0xd7c2208b63101a)) (q (w 0x189c45688b90a7e 0x19dc2cd85b70b66 0x1e420e886d0d7a 0xcdc55282a71146) (w 0x131c0c281490676 0x110200ac0231182 0xbac0a08b5d0466 0x10a43e3878b0df2)))))) (q (q (q (q (q (w 0x220443d868f084e 0x1af43718a5d10ea 0xcdc55288a300f2 0x230426380150bb6) (w 0x245200ac023030a 0x107415c8c231a06 0x544b28aa5003a 0x1ab200ac0031176)) (q (w 0x5600a86410b5a 0x2d7414983db00b9 0x1f6c3c583490282 0x2d445ab8b791102) (w 0x2a9445180790d7a 0x22fc0c284c7066e 0x1762558b5e803b 0x253c46e862f04f5))) (q (q (w 0x45408b805500ae 0x1e2c09e814116ba 0x1740c2880d1012 0x138c26983cd0b76) (w 0x3d445d86ef0956 0x228c4d2889d117e 0x25945528079066e 0x5400e88c10006)) (q (w 0x5c1728023113e 0xb8c10c83ba80af 0x29c055825105be 0x10d420c804b000e) (w 0x225450f869f115a 0xe3452b8aff1172 0x15c57e87150a06 0x744608965154a)))) (q (q (q (w 0xc21b80e91176 0xb9444f83390046 0x7600b8015117e 0x103202bc42514b5) (w 0x4da02ec6470a9e 0x4e4118822d0ece 0x204c3d4825704a6 0x29ac45640a79032)) (q (w 0x29a09cc59b0b5e 0x20444708b5f096a 0x165c279838508ca 0x14dc38984250e2a) (w 0xf1c209813904e6 0x1a7c45c86210a7a 0xb7c05581cf03ea 0x26842ed8afb129a))) (q (q (w 0x3d444e805d11be 0x15c4608965134a 0x2a9406b88a300f2 0x741078c89066e) (w 0xc0748015117e 0xb9444f8023030a 0x15c4514015802e 0x8c00ec8c1066e)) (q (w 0x29e20d87f280bb 0x365c40183871751 0x29c456859f146e 0x189c47a88b90a7e) (w 0x2a94153807d0e2a 0x4cc21b86ef0676 0x29aa03ec8bb1166 0xe3451088ad0b3e))))) (q (q (q (q (w 0x22e429f8aa5091e 0x3a403e85db0c12 0x147a03ec8bb086e 0x329414b84f3116e) (w 0x269444e807d117e 0xc21b805d12ca 0x12f4172889f030a 0x8c00b80151166)) (q (w 0xa9c6af867880bb 0xf0203ec6410b5a 0x11046af8359091e 0x22b4470804b0b5e) (w 0x3d41a481350fa6 0x1f445f80571182 0x5dc19b8aa51146 0x22cc25e805d041e))) (q (q (w 0x61421b80e9002a 0x5c172889f0046 0x1c74108401588ea 0x2d4404040178e2e) (w 0x1f4c47d87191182 0x70a02bc185068e 0x228c101836903a6 0xb8c44e87dd0e6a)) (q (w 0xec4d28753066e 0x50400887d11176 0x32241a387d30f12 0x297c51f8441113e) (w 0x1fc0b180d7013e 0x8e407b88cb097a 0x15c06788b301da 0x5c3bd8827117e)))) (q (q (q (w 0x1f543ec878911c2 0x460c283470fa6 0x8c00a87190039 0x92414e401788ea) (w 0xbac0a08b5d04e2 0x220434787c70f16 0x2d4435e8a5b10ea 0x14940428081003b)) (q (w 0x19443e988230692 0xcfc460872f0422 0x22cc25e80cf030a 0xf044fe83b880af) (w 0xfdc552804b091e 0x209c220852506b2 0x22b43e987d911c2 0x227407a88c70692))) (q (q (w 0x15c38b89a5117e 0x5c06788b3097a 0x3a400882e5113e 0x540118185086e) (w 0x49406988f88023 0x9d447f4015833a 0x2b9c46040179166 0x2a9438e82408047)) (q (w 0x22ec279813f115a 0x1c4c00886a91172 0x3dc12e814080af 0x213c3a7878b0586) (w 0x200c40685f50be6 0x131c61c86bd14ba 0xcdc44b88a3030a 0x1c7402b8b4b002a)))))))) (q (q (q (q (q (q (q (w 0x1d403c8475084a 0x22ec29f8d97154a 0x15e00886a91172 0x1c7402b86410d59) (w 0x5c44f80570b5a 0xa5c05a889c802f 0x1dfc44087db068a 0x225c19b88a30d7a)) (q (w 0x348c21284751016 0x3a435488bf1172 0x227c00b86db0022 0x15e4e7889e802f) (w 0x3fa00bc011002e 0x12ac26388970356 0x1d419b88a303fa 0x3a4552842508ea))) (q (q (w 0x4ec38e8017086e 0x5a02ec017058e 0x3da02ec05d00f6 0x9643ab81850076) (w 0x20744f9407b9676 0x126446e80d9022a 0x213c17685430a82 0x1df43a583d700f6)) (q (w 0x1ef416787c7101e 0xaf410581fd0f6a 0x2a94451807917b6 0x8c06a8511066e) (w 0x109402e8011002e 0x5e00b825508ea 0x31a202ec6a91171 0x12c05385b703e6)))) (q (q (q (w 0x1ee15c807313ca 0xe3403d81971159 0x11d421b85810d66 0x22ec107807c80f7) (w 0x2a94039841d00f6 0xce402e86a90e3a 0x1a3c135407b926a 0x21d43e3843b02e2)) (q (w 0x1af4370887b0df2 0xd245708525003a 0x21fc3ed86f9104e 0x21dc370888110f6) (w 0x194419b88a30d7a 0x22cc25d8193019e 0x1e4172805700f6 0x760088017154a))) (q (q (w 0x16c1758b330eb9 0x25e41eb822d06ce 0x1f1c3d486f90202 0x21d4440887b0302) (w 0x1e435e877f16f2 0xa5c19b8aa51146 0x202c44b80b5113a 0x174074842508ea)) (q (w 0xb9402b86db1a46 0x24d400e88bf0d52 0x143a008c0170022 0x4446140178946) (w 0x7bc01740118006 0x1424090401d807e 0x24140328076807f 0x1ee1b28bee80b7))))) (q (q (q (q (w 0x321203ec1dd1821 0x764487807f91da 0x22b445d88b90bea 0x2162db85ad0b66) (w 0x159204fcd9910d9 0x76464240b586b2 0x35ea069c5f5019f 0x2a0c22b40ed8d92)) (q (w 0xd1a07fc8b9039e 0x22cc44081930fb6 0x3fc25584e10dc6 0x44457869f0a7a) (w 0x83c388840c8203 0x13ac07f853f1176 0x1a6436986d1079a 0x7d445c85f50202))) (q (q (w 0x228c16f8a0d0d7a 0x22bc08886ab0196 0x1c4c47c40ff8022 0x2a942d981ab11ae) (w 0x22043df89068203 0x17bc090c6df0223 0x228c35e8101117e 0x230407f889f066e)) (q (w 0x482080c8b3113a 0x17bc19b88a30d7a 0x227c37d81011a1e 0x40644e88c101fe) (w 0x1b7c44087db1861 0x30c2090c1930d12 0x48416687450faa 0x93419541218326)))) (q (q (q (w 0x1aec25741258326 0x235447d8be50fe2 0x49460180130fa6 0x11e409085e70bf2) (w 0x230407f889f0326 0x40644e8101026b 0x22bc27081351165 0x40644e81010022)) (q (w 0x228c35e89f513fd 0x227c0ec85f5066e 0x22e444e88c101fe 0x2e742d340ff8202) (w 0x180c1c4850314ea 0x1c6446d807115fe 0x1c627680ed0d92 0x1984477862f1175))) (q (q (w 0xe241ff803714ea 0xa5c4db4101915a 0x22bc063889f0326 0xcdc45188b30022) (w 0x13b407688bf00e2 0x52038c011115e 0x308c2ff80750a06 0x1d6200ac719154a)) (q (w 0x159c32f83d106c6 0xce46ba40ed8b46 0x18ec07688ad090a 0x6040c7876910aa) (w 0x94c118822d0686 0x22fc14b8c5904ae 0x23ac3fc87d5002a 0x27fc3dd87450f4e)))))) (q (q (q (q (q (w 0x236c19b85db1146 0x1b2409986fb0e32 0x76400888af09da 0x3b62498a8a802b) (w 0xe3429f80b50775 0x280c025841b1176 0x10bc45c80ed0b6e 0x1a8c38b86ef1846)) (q (w 0xa9c19c8aa50d92 0x1bbc611842f007e 0x1f546b788bf0e2e 0x27fc3dd874511d6) (w 0x1b2407483371146 0x22cc0ec84ed0d46 0x227c03888b9002a 0x5600888af018e))) (q (q (w 0x176c2f5825b1341 0x13b403888b9002a 0x22bc44e80ff0d46 0x33dc68940158022) (w 0x794110403f8d46 0x2d619b832280e3 0x4444cc40c78742 0xfac137898e81db)) (q (w 0x217445c838103b2 0x3584281869f0a7a 0x2a9420e8531089e 0x228c67d88b881ff) (w 0x12ac66c83370bfa 0xdac6c082408223 0x14c422780ff0a06 0x2a9415c841d0222)))) (q (q (q (w 0x14c450e886c81ff 0xfac04281b30c8a 0xaf422784111492 0x1b444518cd9079a) (w 0x3fe07f86d50da6 0x321445d85ad1411 0xe32099c8ad0712 0x4cc09aca21156a)) (q (w 0x76416987bb11d6 0x2a9445c82b90bea 0x17f404f41338d4e 0x27e20e82b90b66) (w 0x118c1c983970acd 0x203c06a847b01be 0xb4c3dd88eb0f6a 0x37c09a88ac81bf))) (q (q (w 0x13cc04f88b903b2 0x107408d81110a62 0x108c2178aa50572 0x37e074813301fe) (w 0x48468681251285 0x241a07fc1850982 0x228c35e82bd159e 0x140c2548337021e)) (q (w 0xeb2090caa5013e 0x1fc1694125841e 0x48403fc8b903b2 0xae420e811b0222) (w 0x284c1654111954a 0x48406988b88243 0x241c04287bb11d6 0x1b4445183cd057a))))) (q (q (q (q (w 0x1a6434986d50da6 0x46c04f807e810b 0x2a9408882b9085e 0xe2409288bb010a) (w 0xcfc06f8485115a 0x225c0c28011115e 0x23ec5f2882880ff 0x2bac3e981d711aa)) (q (w 0xa5c042c5ef069a 0x3fc459807f117e 0x22bc19f80c7113e 0x225c0c2889d0022) (w 0x21203fc8c1002a 0x227c07f8d0f0476 0xcfc460807f018e 0x227400888af0df6))) (q (q (w 0x1fe00a8897030a 0x115c042c4850701 0x1a8c26f8175017a 0x23a40d38b4a813f) (w 0x27c22989f9017b 0x1a8c16f81f503e6 0x1b2452b8b8b141a 0xea40928894818f)) (q (w 0x2f206fc6a31342 0x31c24980df09ae 0x7d4506869f013e 0x295c5c582df03e6) (w 0x21204fc6a30d92 0x236c0ca8457108a 0x237205ec6a309be 0x232446580c780aa)))) (q (q (q (w 0x8c43d2882704ae 0x84c3e987d9045e 0x2f44598d6f08f2 0x27c45f82970bd6) (w 0x7d40f9809d1172 0x283416f81cf11a6 0xc0452b88a31716 0x1b240c280e90742)) (q (w 0x27e00888af0d46 0x1b2426f88e50de5 0x239401f40bd8d46 0x239468940df8d92) (w 0x232c06c88dd0b76 0x1dec41380f31192 0x4c3ea87d903a2 0x22fc14b8d6f15d6))) (q (q (w 0x2f4459847901be 0x44457809f113e 0x1b2444b8185113a 0x8bc11880c6813f) (w 0x22e42f5821304ae 0x73c46981f5013a 0x295c4518b8b05be 0x1a8c07483a10602)) (q (w 0x1e9414b8011115e 0x164205ecd6f0fa6 0x1bc29e8629040e 0xec4c988bb08c2) (w 0xe3c2da8a19015a 0x17843a9879d0202 0x74406c88dd0e6a 0x3cc07b88b9039e))))))) (q (q (q (q (q (q (w 0x35407c801315d6 0x232446580bd113e 0x20e43bd87f9104e 0x1f443ea87d70fb2) (w 0x22fc23c82971ade 0x27c38c87171166 0x227444b818500fe 0x4e00a8011115e)) (q (w 0x562da81891325 0xee2708a990255 0x3374689406f833a 0x1dec6c4407f8d46) (w 0x35c5db803101de 0x34104899102ee 0x225c06680b9030a 0x1aac0f6831505be))) (q (q (w 0x27e00888af0742 0xf32056cb0b1165 0x2acc3898503082a 0x2a940d5841d11f2) (w 0x228c05684e1055a 0x444578897066e 0x2f6009809f113e 0x614066cb070101)) (q (w 0x4c04f889f017a 0x27c066889e817b 0x351c36f40df8026 0x1f5443d82ed068a) (w 0x3b43da87450f8e 0x228c15e86bd120e 0x225c459803b8076 0x5ec0c281810326)))) (q (q (q (w 0x227c05e88bf01be 0x22bc00988c1013e 0x21450d40bd8022 0x4b400380a508a6) (w 0xf3421785031036 0x76c46d86170c0e 0x1bec20086a309be 0x2b4364807f060a)) (q (w 0x1fc44f83051146 0x4c05e86c9134a 0x1ba03fc011115e 0x12dc3cb406f8672) (w 0x1bc23d89df112e 0x1b7c6918015115a 0x1a2415f82c1039e 0x230412382cd05a6))) (q (q (w 0x235447d877b17b2 0x30c445187d30faa 0x227c00888af160e 0x1c744608013013e) (w 0x1bec03f85111a1e 0x60401d8896802b 0x343c00a817b030a 0x4445786fb0a22)) (q (w 0x4c03f809f113e 0x64c06640159182 0x227c00a88b30077 0x4a00ac013013e) (w 0x227a009c015134a 0x1c6445980130076 0x18e2009c07f002a 0x16cc114401590a6))))) (q (q (q (q (w 0x10bc098403b83ea 0x85c04d406f8862 0x28c41718aa5042a 0xf2c0e0407f82ae) (w 0x2a42042c50b0946 0x124c04a808f0766 0x344ac811f036e 0x7cc0f1845308ae)) (q (w 0x52c33f819d141a 0xb7419c82df0286 0x27e0658c630d56 0x32052c6d1175d) (w 0x54c08e40ad823e 0x1c54397841b1496 0x13b4631809f0a16 0x1b4434f85d109c2))) (q (q (w 0x115c27584d9079a 0x2f606586ab0862 0x51c4ac80e10925 0x1aac16e84e10196) (w 0x115c22a80bd0196 0x32c3558431154a 0x363c57440bd8676 0x1cbc2e88714819b)) (q (w 0x1a7c1c680851442 0xf3419c86d100ee 0x3340e3802d015a 0x136427084ed18c6) (w 0x1aac065845509d6 0x13646c983cc810b 0x154c6e240ad89d6 0x1aac1e686d10d3e)))) (q (q (q (w 0x2f4226808481bf 0x37c1e680a505be 0x136406586ab015a 0x2160658a0d09d6) (w 0x115c6c986190d3d 0xf8c04f807e814b 0x2140138381078e 0xb7c01682dd05fe)) (q (w 0x39a013c0cb0d56 0x2a9417184450092 0x2c0e280cd0676 0xdac06586ab05be) (w 0x89c05489f6805b 0xb844ac404985c6 0x12410a809b028a 0x1dc24483b5075e))) (q (q (w 0x283408f84530ae2 0xb40028339013e 0xb74042802706d6 0x9e06586ab05be) (w 0x15b400284310149 0xb7c042802703d6 0x115a013c0cb0d56 0x1aac0428027141a)) (q (w 0x16cc27b40278196 0x1261048bb6805b 0x1c0203fc98d0dd9 0x2a92042c2eb04ee) (w 0x26142b3409f952a 0x2b631482988153 0x1c0a05ec1150e6d 0x11aa065c2ed02ce)))))) (q (q (q (q (q (w 0x90c0e640cd89f2 0x238447d8ad881bf 0x3b62f786e481cf 0xb8a077c1871b55) (w 0xa12079c42314fe 0x3de358880f126e 0x17dc12b83db0acd 0x3fe0e2840c81f3)) (q (w 0xd8c3da8b6b1965 0x76463782d106ba 0x44658d87088203 0x46e3a088f71909) (w 0x10ac5b58cb103fd 0x23ec537411f885a 0x47a090cd1b110e 0x47e41787ab19ae))) (q (q (w 0x27ac0898115130d 0x442095c6c305da 0x6b41944111984a 0x25f401f412d86ae) (w 0x3b201fc6a30372 0x7dc65d40ed8982 0xaf4361884e8263 0x1524519413381aa)) (q (w 0x1342d78224826b 0x3844cf8aa48273 0x8243c28aa48277 0x4fe60d8356827b) (w 0x2b1a0a1c4bd1329 0xcc3a3414580fe 0x51e0c389528067 0x1c20a4c7171341)))) (q (q (q (w 0x10463c40718412 0x19e462880a68297 0x29e20d80750b6e 0x1fc20a9c6bb02b5) (w 0xa34327415b80fa 0x59e35e8d3e82c7 0x5120b8c8330efd 0x234445d417583b2)) (q (w 0x6262c085b88303 0xe320c7c5810c9d 0x153c45d41938b02 0x6762c088f2832f) (w 0x22ea0d3c5951175 0x16bc45d41ab8b2e 0x6d62d488ba8367 0x22ea0dbc5511175))) (q (q (w 0x282445d41b98c8e 0x70653e88ba837b 0x22ea0e9c9a71175 0x359c45d41db8c7a) (w 0x7ae20688ba83bb 0x22ea0fdcc6d1175 0x160438741fd9b3e 0x81653b88ba83ff)) (q (w 0x365a103c9311175 0x365445d420b8b02 0x84649988ba841f 0x2252109c7c31175) (w 0x193445d42238b02 0x8ce2c0824a845f 0x22ea092c1251175 0x4d445d41398272))))) (q (q (q (q (w 0x3fe07f88ba826b 0x29a0b9c58102e5 0x16040b140a78b02 0x16dc20d80e482c7) (w 0x3be27c80ee81cb 0x2d3211cc2b51315 0x44211dc80f1072 0x28f2088c6c30c6a)) (q (w 0xe1c3598aa31946 0x5965078164847f 0x432120c1610271 0x1124121ccff15b6) (w 0x1ac09542498886 0x2ec21881dc8497 0x131c67e41dd82c2 0x58454a8aa6849b))) (q (q (w 0x6cc02681fa849f 0x9664e68aa684ab 0x99a0b5c1ad02d5 0x16dc62341cb8396) (w 0x9760238aa484b7 0x12ac0878ad31331 0xaf435e815d02aa 0x9ae0f8826482ab)) (q (w 0x2d0a0c0cadb0301 0x11ec5e2426f8cd6 0x56e0ad85fa84e3 0x2a020f4c1e91149) (w 0xadc0964275856e 0x7a2096c2fb0e46 0x121445941e98e2e 0x9ee39288b284ef)))) (q (q (q (w 0x22ca13fc71f1165 0x121c459428389be 0xa1e39388b2850b 0x22ca144c4e71165) (w 0x1374459428b89c6 0xa4620888b2851b 0x22ca149c5031165 0x10644594295882e)) (q (w 0xa7629688b28533 0x22ca151c41d1165 0x14ac45942b38826 0xb1626888b28587) (w 0x22ca164c4d31165 0x68445941a38346 0x6c60d888b28343 0x22ca165c53b1165))) (q (q (w 0x14dc45942cd8a6a 0xb4e288850a859f 0x108216bc511083d 0x144439742e78a22) (w 0xbbe288849285d3 0x1232179c511091d 0x144439442f58a22 0x7a639181e885ff)) (q (w 0x9d211cc1ad0471 0x1abc02142758b6e 0x476039811c8087 0x332091c5eb0245) (w 0x1b0c06540cd8d62 0x21636180848197 0x1bd2088c6b30221 0x224411443018516))))))))) (q (q (q (q (q (q (q (q (w 0x1a7a181c2b50fd6 0xa82182c4a5094e 0xa641dc42a197c6 0xc563668afe860f) (w 0xb8a18bcaff181d 0x1a6c22b800d0146 0x1a8436586cd1426 0x79410c86cb11d2)) (q (w 0x2cb42be431983ee 0x284c34c86a10632 0x1a6418b86cb0d9a 0xc5e36586cd1426) (w 0xb6a11cc239154d 0x2e2445242db861a 0xc664b28003113e 0xc6e4b280031149))) (q (q (w 0xca64568cb904f5 0x12f40648bbb0285 0x50e24082c707fe 0x237411885e10f19) (w 0x75c0e8868b084e 0x23841688b35087a 0x120436c82bd11aa 0x35435a82391126)) (q (w 0x2274457862d115a 0xfa419486f50622 0xf3c521835907c6 0x22fc2be8a35026a) (w 0x26bc18d8aff1392 0x259436686990d42 0xc6436788a3062e 0xb1e13d8300826b)))) (q (q (q (w 0x2b32180c1f50269 0x50c55388970352 0x22fc45682391126 0xdb41f186f503d2) (w 0x1a6460783ed07d2 0x3418a82c712ca 0xc5c45781f703ca 0x50e180889f026a)) (q (w 0x6d42da85b31bb5 0xc544b282c70286 0x81e0b082068287 0x332211cc38918b5) (w 0xd8401942c786da 0x8c409b88dd00a6 0x1ac0898117045a 0x1eec3e382ed05d6))) (q (q (w 0x22b415e82d10f6a 0x22bc44e889f112e 0x3404e82c71146 0x1a6435081f703ca) (w 0x1b3436586cf0d6a 0xc5409a81cf12ca 0xc4418983cf062e 0xce18089c90286)) (q (w 0xc6a029c00312c9 0x11cc21d40338066 0x21c10f406b884a 0x19ec3868674826b) (w 0xb1e1518aa68287 0x2cba14ac295077d 0x6c403b43018066 0x2240b741a38346))))) (q (q (q (q (w 0x8820b7c26d04ca 0x7b40b089b1055a 0x45408b88dc84cb 0xc563e3824a84db) (w 0xc5e55381b1027d 0x84218cc2b9014d 0x1bba108c78701c2 0x96218dc6a30506)) (q (w 0xca6058825981c2 0x76e4d8816103b5 0x81216dc6a505b5 0x3212102c16102ee) (w 0x26c431383871756 0xe02195c67b0cee 0x2e40ca845704ee 0x2e635580070016))) (q (q (w 0xa9c4338c2f0575 0x7740bb84310502 0x58405d8207036a 0x19ec1f9806c8177) (w 0x76445a41958136 0x81e399875083bb 0xc5a140c287062d 0x161c5b2433384f6)) (q (w 0x13e434584630d0a 0x2b0a19ac937101e 0x5e4287433d92c2 0x5e61e38291059e) (w 0x2ec104838701e5 0x6bc0d0807681e7 0xf641ea839e8343 0x65c2e481ea8523)))) (q (q (q (w 0xd1656d821e8687 0x13e425e83ff12a9 0x22b445188af0d86 0x228454688c3112e) (w 0x306c0c088be868f 0xd3614288ae8697 0xf94159845705e9 0x230a1abc69d0d2a)) (q (w 0x1584418887b1802 0xd2c45c88c10bd2 0x1bbc0fd859b0422 0x188416b829d0586) (w 0x14f434a819706ae 0x58412a822f03d6 0x4341088c1b0302 0x51444e41fb835a))) (q (q (w 0x51645c88ad115e 0xb5c142822f917e 0x4340fd864b0792 0xa401281ef0a0a) (w 0x60412a8005001a 0x1d410881cf1836 0xb8c0708aa7035a 0x8ba0fdc1610662)) (q (w 0x8be60d818104aa 0x83c1248ccb0ded 0x348c40f42498d46 0x95644f88a31182) (w 0x84460d8181064e 0x17242e9822f0492 0x7840db80ff0c96 0x306c0c0833103f6)))))) (q (q (q (q (q (w 0x2a9c03a8211039e 0x3fc19488d281ff 0x58460d834515b6 0x230435e880681ff) (w 0x39a0c0c95f1146 0x5fc45740e7898e 0x6440238c1c83f7 0x168407f8aa706a6)) (q (w 0x22fc46083870d6e 0xa1c13d88ad1186 0xbd20c8c0ff04fe 0x82417089cd02fe) (w 0x2a9c1a98047043e 0x4cc66a41918322 0x225c5568803066a 0x230c4a4867d113e))) (q (q (w 0x109407f8331020a 0x18bc03d422f8412 0x119c62484390c52 0x21ec40788390df2) (w 0x230425e80ed10ea 0x18438d8897113a 0x2e6401788c300be 0x22fc03c88b90766)) (q (w 0xa9403b8c7b1976 0x38c07e800d13ca 0x82411780d701c2 0x33fc2378203041a) (w 0x3fc1058961009a 0x1ee0c8895f084a 0x13403d8353043d 0xd4c1a2407b8322)))) (q (q (q (w 0x5ac50781068323 0x18940fd4107833e 0x644104820d020e 0x3da0b5c8c100f6) (w 0x22b4401804d176a 0x22a444b8cb9155a 0x5fc0fd867d117e 0x3fc27c816b0e46)) (q (w 0x8241068107033e 0x22b207bc07b0322 0x131c67a8c551422 0x230445f88970d6e) (w 0xa1c13d81fb0cfa 0x41c07f819301ee 0x6441018209041a 0x1ee19888c300f6))) (q (q (w 0x42c45c8c5f12bd 0xc0c10f82e10b6a 0x13407481ad056a 0xcc44618cb9115a) (w 0x3207bcaa701fe 0xb84082410784b2 0x8240bf81070082 0xd3c1a2410799fe)) (q (w 0x5ae03d8cff027e 0x41c0b5419185c2 0x11c17a810a820f 0x64467f8107154e) (w 0xd3c05388be820f 0xcc407b8107154e 0x3fc03d8cff027e 0x1344b0810a814f))))) (q (q (q (q (w 0x41e51588ac81ef 0x151c2a2801904d9 0xb44176843d07ae 0x1efc3e688e10f56) (w 0x163c15e88431076 0xe1c44f88970d86 0x252434088a30c5a 0x80c21288c3115a)) (q (w 0xc9c55386b30412 0x3dc1a782290b36 0x414085846f014e 0x3fc198816b0322) (w 0x2b6c03d8cff027e 0x42c0538285115e 0x6656d8cff0322 0x64408580a70699))) (q (q (w 0x5e20d6cadb19fe 0x22e2117c06d07e2 0x22fc45685b31456 0xd3c1148019035a) (w 0x4fc07f80a701ee 0x2b6c0b5820300f6 0x5fa00cccff0322 0x4141c782f51322)) (q (w 0x1ee196819f15b6 0x262c12f814d045d 0xa41408287058e 0xcb40cf8adb020a) (w 0x29e55382b50032 0x1f1c3a58bfb0495 0x225c16887b50f7a 0x227c44e8681057a)))) (q (q (q (w 0x22e40fa81f103ca 0x228c05388bf1572 0x3fc553832700f2 0xcc4461846f039e) (w 0x22bc212801915b6 0x2b6c085807b050a 0x62203dc32d033e 0xe3c07f800d03ca)) (q (w 0x64014807b01c2 0xb2c0a887a2814f 0xa0414382a30eea 0x3841708227014e) (w 0x43403d80e3054a 0x4041608198814f 0x335c2c485bd0c6a 0x295441787f50ac2))) (q (q (w 0x166c40888150a7e 0x13e4066889d1172 0x6ec0f081e51382 0x344618387113e) (w 0x35c0e7847711a6 0x1ec07182a501c2 0x3fc0ff80190052 0x2a9c053810d0662)) (q (w 0x32ba053cadb19fe 0x2a8c651853f0b3e 0x1e41254101870e 0x225c4518aa7057a) (w 0x23043918d9d025a 0x20443e6882f01a6 0x32e406688bf1032 0xa14469889f070e))))))) (q (q (q (q (q (q (w 0x30bc45c8101115e 0x35c237820b01c2 0x29c07f81cf00f6 0x640f7889d001e) (w 0x4543af414d8e16 0x66444b88a30582 0x2dac3918d9d025a 0x16242f288c10c6a)) (q (w 0x15840698cd70522 0x205441787e90fea 0x13e40668a551022 0x22740c483311186) (w 0x340dd81e11382 0x4044578285029a 0x30bc45c853f0b3e 0x82c4698387113e))) (q (q (w 0xa94053846f0206 0x1ec06b80e101c6 0xe3c00c81cf01fe 0x1efc5478cd480f7) (w 0x2bc44b8aad101a 0xcb40cf80f7020a 0x2fcc070889f115e 0x13400c81cf0652)) (q (w 0x90a053c07b115a 0x2be03d88ad0912 0x9d444e8ca1117d 0x2bc0fd81c503c2) (w 0x1ec45680ff086e 0x227c15e8c2f1172 0x1ee00c80a711a6 0x2a3c3da81330e15)))) (q (q (q (w 0x228c03d88af084a 0x3fc29f81cf064e 0x234c44f8c2f1172 0x230a00cc019014e) (w 0xcc41708a951132 0x200c556407b954e 0x2be3d182ca814f 0x3182066c2bd1941)) (q (w 0xb241e640d38d6e 0x1412071c6ef0516 0xa8c0c44025804a 0x38e13d80e281ef) (w 0xa9a07fcb911559 0x40e104807102ee 0x338a08ac0411921 0xa7c4c0412d8d56))) (q (q (w 0x3043548ce28267 0x31ec04c8c8a829b 0x5ae2b9814282a3 0x64647889851979) (w 0x66606080610039 0x17a435e81710abd 0x72a0b8c59d0a7e 0x19e1e483eb00ce)) (q (w 0x1c1c08bf30705 0x6b63528ce4833f 0x42a0ddc06706f9 0xbb20e2c047035e) (w 0x5aa0e5c68d0d0a 0x3944f2841b054e 0xdec0fb802e82d7 0x79461a8aa48487))))) (q (q (q (q (w 0x87c0458aa483cb 0x10406181f70486 0x1344b082948187 0x73463b817283ef) (w 0xa6407b41738412 0x2bc0a782ca81ef 0x6bc023809b021a 0x18407b809a815f)) (q (w 0x73c60e414f9926 0x53a124cce71456 0x124006814f8556 0x9660e280e100e6) (w 0x12412c81611ad1 0x9660e280e100e6 0xf5c01c84b5040d 0x1f8c40183a500d6))) (q (q (w 0x18a404d823b07ee 0x18444b838708e6 0x22fc2128a89001e 0x22bc006867d115a) (w 0x80c2cd85b502fe 0x7c4108821f0452 0x35c0708259137a 0x35407481c5021a)) (q (w 0x1241558079113e 0xd6468c403980e6 0x34030801d0136 0x12415580e101fa) (w 0x282103c46f00e6 0xd8425a8a6904da 0x225c21e806b07ae 0x81c19b86811146)))) (q (q (q (w 0x1fd42c6868d0a8e 0x205431487e31006 0x2a8c544823b1032 0x109423780730092) (w 0x26f445f85a1070e 0xaac0f8821f0406 0x185c58686ee8143 0x131c460802300a6)) (q (w 0x155c00188c30956 0x37400081de80a7 0x1d943a487730f32 0x163c54785470c5e) (w 0x203441c87bf0b1a 0x2e4c03581691006 0x1a04451889700a6 0x80c05080d7066e))) (q (q (w 0x7c445f821f0b42 0x3540748557137a 0x1241558079048e 0xa14457846f00e6) (w 0x22b41c380031186 0x80c515400192c2 0x53c45c800d1a62 0x22bc03980490002)) (q (w 0x64b088ad050a 0x40b08d310ee9 0x230a000c89f0072 0x401cc003154a) (w 0x40d780388003 0xe145f58aa28003 0xa4c16482ce8073 0x8243ba8aa48093)))))) (q (q (q (q (q (w 0x1e4455640538016 0x7401e81fb1152 0xfdc1d883b7031a 0x324c0a8898b029e) (w 0x6445282ab00c2 0x7bc12081930082 0x229400188c3154a 0x8ec3f140a18032)) (q (w 0x5fc08280d7040e 0x324c2cd8041007a 0x225a06ec3870416 0x35c33e823b014e) (w 0x22bc17a810b021a 0x104000847701ba 0x230c5528c930b36 0x82c00c88a50006))) (q (q (w 0x6ea053c8ad070e 0x5340cc82fd025a 0x58405381f91292 0x2a943ba82ab0406) (w 0x6445280031186 0x29e00681ef0082 0x43400e83b31925 0x225c33e806902ca)) (q (w 0x7bc09980a70142 0x14a00ec00d0082 0x229400188c304ba 0xedc4c540538032) (w 0x5040e780510452 0x20343df878b151e 0xbd4556818d097a 0x2cc0fd889f0002)))) (q (q (q (w 0x41408588970162 0x228c02382ab0d02 0x740708337154a 0x6445280031186) (w 0x864033401d80a6 0xee41df818b033e 0x5840c982ab008e 0x18bc4a740679a62)) (q (w 0x13d42c586c507fa 0x20e4427882509f6 0x2ab440186f9173e 0x602034c425057a) (w 0x22e429f806903ce 0x27942cd85b5117e 0xcec0bd82470452 0x82c15580790406))) (q (q (w 0x22a44518d3102c2 0x6bc023896b115e 0x38419c867f112e 0x2a9400e809700ce) (w 0x229400188c3066e 0x248454740678032 0x73c0f6889f155a 0x228c4b588af00ce)) (q (w 0x2a940d78047066e 0x230c19c867f112e 0x38400c88a50006 0x11f445f4067803a) (w 0x22e437c89bd104a 0x109425e82490876 0xaac023817b115e 0x11dc19c867f112e))))) (q (q (q (q (w 0x7455281af115a 0xc4618d3102c2 0x99a050c019114a 0x7c4353822912a2) (w 0x230447d8a70814f 0xe043a08a1b1076 0x1b4c12280a71172 0x256409783c70796)) (q (w 0x22b4050817f0862 0x6bc044889700ce 0x58433f80470556 0x2a9419d88a30406) (w 0x38419b8d310672 0x229400188c3000e 0x19e00e80530032 0x18445598cf10799))) (q (q (w 0x18041bb83210e2e 0x2a9404b8061005e 0x87c08a81610312 0x1040f781330cfe) (w 0xaac55240a1825a 0x230c0bf80a1014f 0x14c00c88a50006 0x230a050c557003a)) (q (w 0x644528003014e 0x80c5158160814f 0x29e45780a7043e 0x230c05383370141) (w 0x10400c88a50006 0x2a92050c8ad03de 0x230c0bf824300c2 0x6445280530006)))) (q (q (q (w 0x23f455640a78082 0x11dc05388af0163 0x5344de8001117e 0x229445680a11172) (w 0x19fc44b817b0032 0x7402081ef0266 0x25841bc82e68003 0x16d40a88c8b137a)) (q (w 0x64c02088b9046e 0x340f780010482 0x1a404040a180a6 0x14fc10580031186) (w 0x5c445140698b3a 0x66446082fd06b2 0x1a444f89a503f2 0x2a9403c87750406))) (q (q (w 0x229400188c31152 0x19fc44b817b0032 0x90400e80410266 0x14c00681ef0002) (w 0x96a040c8af0142 0x18403b40a1855a 0x5fc1b8816d005e 0x28445f80810912)) (q (w 0x7bc09980010342 0x74033800d0082 0x2f7c01e400180a6 0xb6200ec48906e2) (w 0x227c4a481ad016a 0x225c10f820300d2 0x230c0bd81a5012a 0x229402080090006)))))))) (q (q (q (q (q (w 0x1992029c0790032 0x216c23384390a26 0x20c406b880f0e96 0x157c082882d106a) (w 0x18621283590056 0xbc04582e1043d 0x19e0298041020a 0x225c65e898d1559)) (q (w 0x19c060867d113e 0x22bc454805300c2 0x17ac29f859d003a 0x227414b81511172) (w 0x64c10580410012 0x2a9400c88a50482 0x6445280031186 0xc1c015810c803b))) (q (q (w 0x744b08aa5035e 0xc46182410326 0x760208019114a 0xb344d0829315fd) (w 0x131c4608023161a 0x2b5c03588b90956 0x35c551881111c2 0x6bc1c3820b038a)) (q (w 0x1bca015c473084a 0x131c46086c9161a 0x2f43a440538956 0x5a42a381cb0c5e) (w 0x20e411d858d0b1e 0x10ec5c988030f8e 0x8c0294061884a 0x80c0668061098e)))) (q (q (q (w 0xcdc17188a3063a 0x225c239802b01fa 0x30433e81fb113e 0x6445280031186) (w 0x1e40078009113a 0xae2d083870416 0x23403180490799 0x23040178b0d1346)) (q (w 0x1ac21e84c706b2 0x151c3484049884a 0x205c39a8497057e 0xe7c6bb83fb0ea6) (w 0x28e41ac8439166a 0x32f445c8049112e 0x16841c3820b001e 0x348c11f4049884a))) (q (q (w 0x14e0a681ad1172 0x2b40298049113d 0x238441787e90fea 0x2a8c40888150ff6) (w 0x11bc14280d7115e 0x3a4015810d020a 0x6445280031186 0x82c0208651113a)) (q (w 0x7445685a1070e 0xd22015c1af0002 0x35c0c6823b0fa2 0x22402f8105112e) (w 0x22e406182430406 0x7ec096889f0322 0xa5c00188c3115e 0xe1c10580410012))))) (q (w 0x12600c88a50b42 0x35c44b80ff1545 0x24086810b0cfa 0x2c444b40538082) (w 0xbd4029817b034a 0xac23b8049086e 0x22b444e820b070e 0x15c001003a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1417369),(1,1040449),(2,108312969625746),(8,5704785945),(9,140192095076377),(10,38085295888491165784457232),(11,139654822879390),(12,1581209),(13,257522057164194992526507319301),(14,7416365826937369698417),(15,38388006927212796845596708),(16,4685981958108927688757),(17,16442687588),(18,7674638258918038577285),(19,140202028212381),(21,6051221186643240034407),(22,9445818459157528182957),(25,16980599013),(28,12618469254010564706389),(29,1085493416425816200),(30,7969952794534355280005),(31,1153060609002741948),(33,108203546837467422681276486),(34,229263006490749),(43,16442687540),(44,604186074354943536047022768328),(45,4787228079226556281432398797979805),(46,16443154532),(55,959382731590189211),(56,127558718193827),(61,60755643558947743276474453),(62,1787984580960362514),(63,196269604249673),(66,115464000900497403604779055),(79,140203907424422),(82,631423172960167152813545767060),(84,13614183572338788302884),(87,633890589783012153489645248608),(90,9408974490263769940124),(92,564567156693471053442960220256),(93,1126025815219765350),(98,118761551470745),(99,262470491963549727315772719117),(100,6641399885817031630873),(101,115464000900497403604779039),(102,4169428086949274886189),(103,107598382906348209667743789),(104,77380624540868922469310629),(105,38388006873162453619220516),(106,974901),(111,579424249557338711525418107043),(113,76473782561670217231507552),(114,1085478024404041873),(115,1878069769996509213),(117,76473007546184552854880396),(118,14020088508101597437981),(119,4686035998007867187225),(121,56829567989246987562233163399161380937),(122,1139510219110883377),(123,8597209673972388257888),(124,881503981245039526144649830436),(125,16174489702),(128,292184982837843487968123453462),(129,132506722279587),(131,900776557101621286),(136,314468205850249236115270098991),(140,8818602109914232160396),(141,3984960646213118771236),(142,8892267502762154139788),(143,4649875535350215916769851032538277128729673762),(144,69827377766429),(145,107598567364772951415496749),(146,140203907399782),(147,73752592536779443454361757),(148,77380144857966262831390878),(149,6368991070150103716113089439072260),(150,117110136275077),(152,1044961020584534149),(154,792724804889354381),(155,70730203705302985696591888),(156,905314795573682278),(157,1148504226911125651),(158,1148514673009909913),(159,140750441906336),(161,9408924974860010651824),(162,8412670170695264509988),(163,2576168112700238546999185020002329),(164,9408979022454189818076),(165,1044961019443748997),(169,68725584363605),(170,465513817597031817392912031797),(172,8620338555198160893675308820422701),(173,2271899778577406276405672693506066),(175,572025878931578925),(176,1368166),(177,139654017663079),(179,1711436585461309485),(181,5172611206156258563165689994264721),(183,8707709976289488437409),(184,4612194981816908152891),(185,8818561570919844741223),(186,4169419070954866647085),(187,1360031),(188,77380624486814181867389024),(191,117108861247637),(196,1080992018976014439),(199,1144045712696524903),(200,279805582445030211018172047405),(201,1630311),(202,348489191426448071479779545414693718917252),(203,15772442726),(205,106114550341789),(206,1053967672365326439),(208,95668317397088),(209,106114550341728),(211,1044959371652808806),(213,1071984267951915110),(214,139100368871557),(215,88520954880096),(216,106113677795424),(217,15638012006),(218,15638241382),(219,15235047526),(220,140203773485158),(222,134705745281126),(223,1053962173867958469),(224,1126034061355409510),(225,124825391170226766032961571),(226,972861642219069536),(227,604183655912936430039031128212),(233,127554355789926),(237,16175161446),(238,279804977834492407918379835437),(242,1148545463697588387),(244,17249050865),(245,130857051668582),(251,8892375589155761234016),(253,89070710726740),(254,1148547110884655206),(255,17046626407),(258,16174350438),(261,974951),(263,1139544861915627622),(264,125904350150758),(265,1022416631484268646),(273,1067478471247413351),(279,5192925804918911634114620695806048),(281,5192925808548235067928442960199783),(282,119686976898087566174306320),(283,7969898772229077925988),(284,15369568358),(286,117110136406164),(292,6493866460126712078409),(293,777464730242932582533000462340),(294,2535603289261842384427231020949533),(295,132504641609830),(296,633901773896676366566060236932),(298,9298240002416992223268),(306,132503299268710),(309,8707894630471481794730),(310,32039338390617948640468996),(311,636374026570369272551293878429),(312,99136086636474997667995656),(313,127554490212497),(315,119311307448416),(317,141304224292960),(318,1053944579265757355),(319,141304358510688),(320,132504104697952),(321,139103053717600),(322,119311307055200),(323,141303418986592),(324,139103053258848),(326,121510330736736),(332,114912455172192),(333,2361403943108284235792),(336,1153027620096811165),(337,132505178087520),(339,16174686366),(343,8707732492637753811089),(344,72845197092188885391384712),(345,114912723607648),(349,72544109330914749225156772),(354,121510733455456),(355,132505178480736),(356,139103053766752),(357,9445723876418527690848),(359,9445732885816805687392),(361,122610177523809),(365,139101174407332),(372,1157563658807017569),(375,119310434631777),(376,33853465088905123471802384),(377,119311239938145),(378,119311240331361),(380,106115556941882),(383,1157564759124344929),(384,1153060609002873052),(386,134155586986139),(394,1022576858021437876963027058692),(395,140750441906272),(396,9445877012549283749991),(397,9445872513899808071776),(399,38388006927212796845662253),(405,348489191507577709892393744534751213592612),(409,139101174464608),(414,905311496300560480),(416,1837537374759501869),(417,130307899834470),(419,5152256986357335269179740161687649),(464,14295728309),(467,7281699522264029464335698652168238),(468,73752592523266994701131924),(478,574473094970082794893888233608),(499,1541609220404164652870729489031172),(556,869294244891959444),(566,972877035583201416),(603,208915598630941),(651,846786653761943451193435234326),(686,2535603288355037357266215996137522),(696,604185167217784900915444359316),(783,1135039063399366828),(786,69827377766485),(809,116556756394081),(825,9445818464107210014865),(832,5977452229146098933896),(886,186923755413577),(892,3449173),(895,95118897062021),(925,15827612679809471152133),(928,1612345298226061350),(930,3449141),(932,217706389553168),(933,3514709),(935,3547417),(948,224853215133712),(963,1228902),(965,3547421),(976,995397782834741403),(978,3416365),(980,3547437),(981,15385134061506068627506),(982,15532708014095745040434),(991,3547445),(995,3383611),(996,3416379),(998,3547451),(999,950371684984594581),(1005,3547457),(1012,3481929),(1013,1044945627421900945),(1018,3481959),(1020,3481969),(1021,3514711),(1024,210560436600885),(1027,68727664812117),(1031,3383639),(1033,3449175),(1037,1139532766214004890),(1039,563009331009069092),(1043,3514721),(1047,3416421),(1048,3449189),(1049,3121509),(1052,3383655),(1054,3449191),(1058,9003078578194030895252),(1059,4949435369223912697051987509067924),(1063,15237560108916392214578),(1075,11879686302),(1123,279803768724218863350991659040),(1124,12986944727089064181789),(1126,139103926198429),(1129,12148056210),(1132,208915598770235),(1136,3416405),(1138,1148521820909306012),(1139,125907571843236),(1140,139103926198485),(1141,3481957),(1144,111225344823623436009480237),(1149,3416445),(1152,196267188027424),(1156,4612172457768638652452),(1157,1085495064686436497),(1161,1711506405389639781),(1168,2793781),(1179,3383679),(1181,106115020202132),(1184,37783433377478385121165360),(1188,99516675203221),(1190,11141316754),(1191,3911115109377417396240),(1196,959351393092796563),(1199,119310501748820),(1204,1031421083302281352),(1208,959366236768223379),(1213,10478313637148908298252),(1215,574473094970082794893887996036),(1217,70126110063690805182267524),(1224,1335446),(1228,208915598639163),(1229,3984960646213924364326),(1234,16980025517),(1240,16175145062),(1257,238047824592932),(1258,134155788001428),(1260,8855504637148823593123),(1266,1085478022793167006),(1269,1414200105942532138),(1270,37783433377473435976507465),(1277,208915733127276),(1278,1908935),(1286,117112149811348),(1293,1139531116543770772),(1309,107598567396306945705582628),(1310,13134568225872584286281),(1314,15369470133),(1315,187471095005216),(1318,196266382737444),(1323,1335448),(1331,4686036006804967432228),(1335,1711437685778554909),(1341,4686036006804967432265),(1347,1720444885033467998),(1351,169328750534692),(1353,1044945626281066641),(1354,132504641388689),(1358,1144045712361414830),(1361,12618104419557579472918),(1362,2089104),(1363,1581200),(1364,1720506457818873974),(1365,7822230225905956069522),(1366,186923486978077),(1367,11585104776271969533997),(1368,77380144857965713075601581),(1371,132504641372318),(1378,4612235508165368258642),(1379,107598567364772951415431204),(1381,1031417784297619619),(1394,1139543211641413805),(1400,38387896273766103391027270),(1401,1720444884228038715),(1402,210015244525627),(1405,11141316757),(1407,139104127590618),(1408,11401155247845573148708),(1414,141304359002208),(1418,14093884496544566927454),(1419,1153060605781188768),(1439,9003074083389556687011),(1441,8707732494287625289885),(1444,1098977825887821971),(1448,1711436583582261277),(1451,4612082381928404574237),(1454,10478164997470417035289),(1457,2535603290470878943056946906439748),(1469,279807093712985193746897698841),(1471,5132068668962636007108238560764052),(1476,139103590424757),(1477,117110136389781),(1483,140750441906333),(1496,124825649627337670391283734),(1511,1157556508760162462),(1515,8707908163812835532964),(1516,208915598811243),(1529,959377231817367688),(1536,1711437685778686053),(1539,127554355789863),(1540,1715941285204770926),(1549,1581233),(1552,881516070650823149021779632196),(1559,15369281682),(1565,37782510914145868839157785),(1572,108203214796077944535818278),(1573,14056991003448674394150),(1575,37783433305411993647423513),(1578,38388006967746293205270566),(1579,9445818460806795624557),(1581,15369551974),(1585,117110941851805),(1587,1067478470241067140),(1591,31435797993673398306619428),(1592,4612235505966143651869),(1595,132502292562056),(1597,125907571703941),(1602,13134568225872584187940),(1606,9003002016999425630355),(1610,127555161342085),(1612,604183655912936430039030988932),(1615,1387164214527172653),(1619,4612235516961461280797),(1627,1715941284600668219),(1628,572019281996030025),(1635,117108861280405),(1638,1044931882184392850),(1639,13490462822),(1640,127556839284902),(1641,4612122914324245553177),(1642,1581114),(1645,812122821726079750339444654148),(1656,9445872506202085826686),(1661,4612140932571247058989),(1671,141295700803680),(1672,107900798860221651819823152),(1673,9445872513899673854140),(1677,210015244755041),(1681,138554573095021),(1687,139100771754132),(1688,11141324947),(1696,1711436585461456925),(1711,127557375934609),(1724,9335178527112789926098),(1729,208922041360443),(1730,2080887),(1734,8560226109437932511365),(1737,1148547112965415122),(1742,140754468479133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1453877 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x228c35e86271281 0x84c19b88c103d6 0x229400188c3035a 0x166c0b080070032) (w 0x23c2024c04103a6 0xa141ac81d90152 0x4b401e802f113e 0x6445288af03f6)) (q (w 0x262f580410012 0x240248175113d 0x166c04a808b0bd6 0x316c0e9821f1172) (w 0x229414b802b02c2 0x22b4020889d0032 0x26000801d0712 0x6242f58c071335))) (q (q (w 0x7645686511172 0xc46180091549 0x1bda004c019114a 0x230401180a50ad2) (w 0x64411484c11172 0x5ec04a88c70da6 0x4bc250846f050a 0x22b444b831d113e)) (q (w 0x8f44ac8109020a 0xcdc5f984310276 0x58400681fb01c2 0x11c039889d0412) (w 0x229400188c3154a 0x336a015c8af0032 0x15f440a83590fd2 0x1b446c985cf01e6)))) (q (q (q (w 0x1a9c105838704fa 0x87c108854d1596 0x2a940238477066e 0x6dc0fe80de805f) (w 0x4343e7857c807b 0xa141e48d930b9e 0x2b2c353802f04fa 0x194445681890a9a)) (q (w 0x27f401e821f012a 0xcdc5528047044a 0x229400188c30672 0x33444f402f8032) (w 0xbc4af8237018a 0x27f400688a3007a 0xac1128d31066e 0x11c19c889d115e))) (q (q (w 0x229400188c3154a 0xcdc461402b8032 0xbe00c88a50006 0x2d2416c86a50645) (w 0x230c00689490276 0xbc00c88a50006 0x1c541e582d28093 0x7340b982e904fa)) (q (w 0xcf434a86930d4a 0x824023807305be 0x14e552813d012a 0x1d2c58684710879) (w 0x15c41a86c904a2 0xd640b8855f1182 0x26402980fd0772 0x227c0248991027a))))) (q (q (q (q (w 0x14fc2ce801d019a 0x11c32885570bd6 0x10dc00188c3154a 0xbc451802b084a) (w 0x64c44e8019114a 0x8c47d8166803b 0xdfc5518b3f1022 0xf242e7838708e6)) (q (w 0x35c2da827d115a 0x264409e81e51596 0x229400188c30412 0xac21b889d0032) (w 0x22e4105802f1146 0x11bc0e24053803a 0x1af42638807158a 0xb2457f4057884a))) (q (q (w 0x1b2458686f30de2 0x6345238aac80bf 0x15c460802300be 0x3843408897063a) (w 0x22e4029800d0092 0x2a940238297003a 0x228c01580031186 0x227400c88a5005e)) (q (w 0xe2401e800c803b 0x740b081391a62 0x230c0048339005e 0x400c88a50006) (w 0xc7468981448013 0x1bbc15989d8803b 0x194400e8289059e 0x1af44a0402b839e)))) (q (q (q (w 0xfdc6888a3a807b 0xa2435182cf115e 0x229414b81af0056 0x22b42d1889d0bd6) (w 0xae0e7801d1172 0x95c037805102ad 0x2fc35187a90382 0x77447888af10c2)) (q (w 0x7401581a5119a 0x22b42d1803d1182 0x229445181cf052e 0x227445c85eb00e6) (w 0xb444908aac803b 0x344c4578aab067a 0xaf40e78897063a 0x146428b402b9146))) (q (q (w 0x1fe43ea86610692 0x1ed43dd8745101e 0xac46682cf05a2 0xaf406a81cf052e) (w 0x227445c85eb1146 0x9cc6af899101ae 0x740d981a7070a 0x1c3438881b90e26)) (q (w 0x30bc44f81eb0c4e 0xc4618209154a 0x760e48019114a 0x73c00e881f1181) (w 0x22e42f588a3113e 0x228c066889d185e 0x227461788b9113e 0x1f5c3fc88f0803b)))))) (q (q (q (q (q (w 0x9cc0d98349115a 0x5ec0d780cd02c2 0xc4618aa5052e 0xf9a015c019114a) (w 0x94c12b818d0306 0x1ea4417834901f2 0x23c443088590fb6 0xf62f582970b46)) (q (w 0xeec01c89d31031 0x22b40d9895f1abe 0x2a940238079007a 0x6445280031186) (w 0x58423782bd01aa 0xcf414281448073 0xac08680cd0072 0x34002800f0052))) (q (q (w 0x30bc44f88b9003a 0x228c00481cf11a6 0x2a940238001113a 0x6445280031186) (w 0x232431480c6800b 0x209c624825701f2 0x20e40e187a5105e 0xd243e887d30fb2)) (q (w 0x414237817b035e 0x1674100894908da 0x73c14b85570bd6 0x80c04e8007113a) (w 0x38434088971a62 0x2dfa003c20b0016 0x10c44ac86c90f42 0x3b445781fb1182)))) (q (q (q (w 0x1f4c47088fb155a 0xc461818d0692 0x3e44b800b052e 0x15c460802300bd) (w 0x3c0e28285115e 0x1c45c81f5063a 0x34c43408161112e 0x11c002800b01c2)) (q (w 0xc4618aa500e6 0x6445288a30012 0x230c19b8001113a 0x1600c88a50006) (w 0x2302003c41b1b19 0x12f42ed86091212 0x42404b81fb0286 0x2634088970216))) (q (q (w 0x25c182856b0285 0x25643538105025e 0x30bc00482f502fe 0x8a4340889f039e) (w 0x11c15c82e10076 0xc4618aa500e6 0x40c4518019114a 0x10463b40098b66)) (q (w 0x40c6988c2f001a 0x1cc0b5400b8b66 0x229400188c3154a 0x2c10685b30032) (w 0x1a04305806c801f 0xb840a581430136 0x2a9402382b90546 0x6445280031186))))) (q (q (q (q (w 0x8340d085b30206 0x2c00780090016 0xa1437688ae8013 0x2a9415c82a3015e) (w 0x230c3a0883b11c2 0x22e400c88a50006 0x16dc0fb400b8406 0x230c4858aa4801f)) (q (w 0x7600c88a50006 0x11bc1428101115d 0x35c63b80af039e 0xb8c02382b90546) (w 0x3c456800b154a 0x229400188c31a1e 0x2445c820b0032 0x2e45f802f0326))) (q (q (w 0x1a1c27d8aaf0029 0x2ec4234846b04f2 0x33c41687c7101e 0xaf42cf83870236) (w 0x239438b803e801f 0x2304351814909da 0x22bc00785db0bea 0x73c4698101113e)) (q (w 0x1e402380d718ee 0x22744518aa505c6 0xbc00488b90416 0x140058477117e) (w 0x230c69881930002 0x2e00c88a50006 0x210c007c7bf193d 0xf2c0ce40158e82)))) (q (q (q (w 0x2564364812f0d3e 0x8f4006832301c2 0x4b41d086ab141a 0x230c19d817f004e) (w 0xa600c88a50006 0xa40238249115d 0x227c19d82a700ee 0x80c1068209002a)) (q (w 0x228c00188c30016 0x22e444e8019114a 0x22fc01781930012 0x50a005c001000a) (w 0x7cc20d80e518ce 0x2adc01482a700ee 0x229400188c30676 0xbc0c980090032))) (q (q (w 0x74104820d0002 0x22fc00588ad0b6e 0x1c4c14015800a 0x16dc15389e500ee) (w 0x7410680150676 0x2c456804d0b6e 0xc46181930012 0x2294002802f117e)) (q (w 0x22fc07d80010032 0x4c4614001800a 0x802002c00305ca 0x325452b838918b6) (w 0x229412782b70442 0x4449889f000a 0x1e45f89b102c2 0x57c31183ef02f1))))))) (q (q (q (q (q (q (w 0xc341a888c10cf6 0x357c46181bd05ba 0x2a9c1988389011e 0x81444e81db049e) (w 0xa9c11081f51172 0x260b089b102ee 0x230c092809f0711 0x28c00488a50006)) (q (w 0x5dc153822111a6 0x26c40b080070f0e 0x98433d4007917e 0x2615682870502) (w 0x221c45788e10dd9 0x13e41778709038e 0x6f436186270012 0x22e405588c30356))) (q (q (w 0xcc46af8afb0712 0x22b4027823905c6 0x89c1108c951146 0x2294193824f199a) (w 0xab444f80d5000a 0x22fc4d8800704ca 0x1e0b080011126 0x69c0d581970c95)) (q (w 0xcc4196804b0712 0xaa40b08227154e 0x2e08c864a8013 0x225c6538845115d) (w 0xc4418788c10c3a 0x91413382630bb6 0x2c0f58695032e 0x6d4154821d010e)))) (q (q (q (w 0x228c46186c300ea 0x2e0d988ad08f6 0xe041e68a1b0c39 0x213c21288af108e) (w 0x176c1308561105a 0x2362009c1cf1172 0x230469185611066 0x51a00ac8b90ca2)) (q (w 0x1bdc27c88970956 0x5418880e300b6 0x1a640cb82450026 0x1b0c328853d0d2a) (w 0xaf4456847b1186 0xd1a009c1cf1146 0xc44134833300ca 0x236200ac2a90d46))) (q (q (w 0x544608d231812 0x17542e485d30d3e 0x4c0f586270c96 0x24ec44f800b043e) (w 0x3457d8d850156 0x166c154889314ae 0x194400481b50366 0x1b0c171807300ea)) (q (w 0x58437f83311186 0x2655383271146 0xaf40ec8a4d0245 0x21ec489400b915e) (w 0x30840e786f905b6 0xd7c2d185eb158e 0xcc4461889f00fe 0x227419388a30016))))) (q (q (q (q (w 0x22bc24080070012 0x952005c0011126 0x65c2ec40138ca2 0x126c40d81370d96) (w 0x8c4087862709e6 0x32c38087030456 0x24dc17582ed010a 0x227a00ac6c30f8e)) (q (w 0x543da4019951e 0x35415e80130032 0x230c5538079113e 0x5619388a30662) (w 0x14f449b8aa903d5 0x36144fd801f10ea 0x541d0830d1182 0x58419888c30d86))) (q (q (w 0x22742f583271146 0x2c00385a30012 0x41c782391172 0x76400a4019839e) (w 0xe3c11c88b9113e 0x8f200ac009113a 0x6400a801d95f6 0xe3c11c88b90016)) (q (w 0x56000800702c2 0xb8c00ccc8d1299 0x1a8c474862107d6 0x7e0b083430c3e) (w 0x8e400a88b90016 0x40048ccf115a 0xc6a004c0070ca2 0x168c5bd8b0d003e)))) (q (q (q (w 0x227405d88b90bd6 0x19444d280f50d92 0x4445780031186 0x72005c893114a) (w 0x9c005832303da 0xc4618161066e 0x229400888af0742 0x6cc549400b9126)) (q (w 0x2a940b0800b115a 0x2e45280031186 0x6fc5e7862119e1 0xea464681ab06d6) (w 0xb54055820f11d2 0xc0d982bb11a6 0x6200ac6ab114a 0xc6c1a1862107d6))) (q (q (w 0x168c5bd8b0d0506 0x22e42f58015115a 0x227419186c90176 0xcdc005828f10ce) (w 0xe8435581770672 0x22bc44f80270f0e 0xc00880051186 0x1c3288009114a)) (q (w 0x1e000889302c2 0x2ac18d88450171 0x234c16a8b0d0506 0x6242f582bb16f6) (w 0xce4355838f1172 0xb8c00385a10ca2 0xe8419186c9113a 0xcdc00888af004e)))))) (q (q (q (q (q (w 0x44498005113e 0x2645280031186 0x219c0048afb13a9 0x227c355828f02ee) (w 0x229400888af000a 0x8f2004c0011126 0x82410a800b9716 0x2415388be802b)) (q (w 0x22bc44f801502ee 0x224c4528011000a 0xaea004cc1b0002 0x159a00cc5b503ea) (w 0x64c1dd83591202 0x2bec16f81cf0436 0x6445c85eb0b3a 0x61444e80910132))) (q (q (w 0x225c45f886700ee 0x9c04f833902ee 0x22bc44f86ab002a 0xc00880051186) (w 0x244568c1b114a 0x1c0008893051e 0x1bac16987148013 0xf2c2e885710506)) (q (w 0x1b2434f819d0792 0x234c16a83230862 0x87c11381ed03ea 0xcdc0bb80770096) (w 0x9c3558009000e 0xce400888af0742 0x1444f80031186 0x560008893114a)))) (q (q (q (w 0xf2c09782e112e1 0x1b24697869f033a 0x2d421880270d56 0x1c0fa88d305aa) (w 0xe8400188c3004e 0x444578005113e 0x7b40008893114a 0x8245c582df0676)) (q (w 0x22bc35580031186 0x2294002889f0022 0xc6a00cc0011126 0xbbc34f8b0d0446) (w 0xc8c2188c990d92 0x234c16a81f303c6 0x1aac00381ed03ea 0x4445783a1004e))) (q (q (w 0x224c002889f066e 0x229400188c30002 0x6400e8019002a 0x4400288af113e) (w 0xe0008893114a 0x295a002c4810499 0x12c45640118002 0x17444b8005154e)) (q (w 0x24ec16f8459113a 0x4400588af15f6 0x87c2cd88c10d6e 0x4449822105b6) (w 0xc19888c30012 0x23041868332800b 0x1ec45f8a670023 0x35c08088ad152a))))) (q (q (q (q (w 0x7fc46182e3154e 0x22e40e780070662 0xc002847503ea 0xcaa00ac0011126) (w 0xb1c1f588ad0b3e 0x115c14380b904ee 0x1aac25584c108a6 0x230463188970862)) (q (w 0x6645c83a1061a 0x1584456859b19a1 0x21ec4188c85003b 0x299c45f80190dc6) (w 0x228c46086c30bea 0xe845c582f7061a 0x22e429f8015115e 0x7d446981e3113a))) (q (q (w 0x7fc00281cf03da 0x2400383311186 0x299c45f40058006 0x5613f82871186) (w 0x76429f80cf0039 0x3c41b4019913e 0x17d419388a30032 0x2bcc461400f913e)) (q (w 0x7649b80198662 0x19e433d85c902c5 0x59a00fc5b30546 0xa1c00f4027996e) (w 0x23ec6c18126803f 0x30bc44388970862 0x1c41778d1b0242 0x16cc54a801f0442)))) (q (q (q (w 0xcc44618027117e 0x22e435388a3154e 0x3ba007c327001e 0x2c54178402988f2) (w 0x3c404183d102fa 0xc408883a50746 0x73c110821f0b36 0x1d3c3f4888905a2)) (q (w 0x206440a88130f7e 0xaf406a838708d6 0x2bd2015c0290d7a 0x230c4cc8875126e) (w 0xa8c558402f9146 0x1c0445f8627050e 0x266443a89370032 0x35414682c5079a))) (q (q (w 0x1adc19388a3154e 0xbc25583311186 0xc9c198889d0956 0x33340f0826e8063) (w 0xbfc0ae80b7198e 0xc3c15081a900ca 0x1b6c01784c1112e 0x9ac691402f913a)) (q (w 0xbac36f822b0bb6 0x223c44387cd11f6 0xd4414388bf0032 0x1adc19388a30db6) (w 0x3da01cc3311186 0xee6af809312d2 0x22e40948a7b117d 0x2a3a01ec1f104c2)))))))) (q (q (q (q (q (q (q (w 0x14fc03e86771602 0x1062cd88b90312 0x2bc4021c68b0085 0xb445f862d074e) (w 0x4443a4829b0082 0x36c01e82210b36 0xe1c015818f01b2 0x9dc28788ad0796)) (q (w 0xb3c16584f308de 0xc5c18788970076 0xc401781b10072 0x230c45186b7057a) (w 0xcc4196832700f2 0x3c44e832f154e 0x2400380011126 0x1444f8003067e))) (q (q (w 0x1fd40218462801f 0x1c24446888b0ff6 0x33a015c3870c5a 0xc0445c81d9149a) (w 0xc6c2ed802b117e 0x22b423784f3002e 0x24c02582cb059e 0x5e14188c301aa)) (q (w 0xa8c04d8025045d 0xcc2b7831a8057 0xac45f80cd1172 0x227400b821f044e) (w 0x6c413d83130622 0x1b0c553832f0666 0x228c15e83311186 0x200400c402b864e)))) (q (q (q (w 0xcc446188bf0192 0x6644f83271146 0xb4400d83150f69 0xaf429f81d90b3e) (w 0x18246af867a805b 0xb445c802f8b66 0x22b444b8311113a 0x7a454a8d9d007e)) (q (w 0x230c451802b0032 0x2a9c198832700f2 0xba015c8c1113e 0x3c015402f83d2) (w 0x2400380011126 0x56a007c0050006 0x109c21485e30be6 0x19442ae8b6318de))) (q (q (w 0x62429f8cfb06be 0x1af4456859b1172 0xc60ec8c6e8057 0xa0401dc30f112d) (w 0x230401584bb098e 0xd7c018889d15ca 0x166c45c81890a7e 0x167c18f403d915a)) (q (w 0x87c0e780128083 0x2a5402585b5117e 0x4e1938aa719a2 0x1b7c44b85db055d) (w 0x22e447d80e703e2 0x2bcc4f6889d110e 0x230c36188bf004e 0x73c61d40439182))))) (q (q (q (q (w 0x11e2d9801f0442 0x88401e84ab0055 0x167c1af8c6f039e 0x10c02388b90a7e) (w 0x230400988ad0902 0x228c15e8331154e 0x5ba009c89f064e 0x2c5c1888611039e)) (q (w 0xd7c018889d18de 0x22e4456853f0b3e 0x2a9c01781e9152a 0xbe19388a3057a) (w 0x2bcc44384250f55 0x227c15e80d50a7e 0xf645f88c30d86 0x82021c31101d5))) (q (q (w 0x10943d640218192 0x12ac345843a808f 0x1c2427982cf008e 0x1f2c3e486f9110e) (w 0x9ec18988970496 0x22740eb80210666 0x23c04380930086 0x1e406a81cf043e)) (q (w 0x18b436182bd154e 0x228c01e88b91186 0x22fc2408331064e 0x44498013005e) (w 0x1444f800f115e 0x11e00380090006 0x1541b080350e75 0xc4c3e388970496)))) (q (q (q (w 0xb4419987b50f7a 0x227c15e88c30042 0x4d40214035917e 0x11c01a404383e2) (w 0x22e4021889d00f2 0xc9c451802f007a 0x2a9c44980130662 0x1400788af113e)) (q (w 0x240018001000e 0x22b42da8cd08087 0xbc01e88b90086 0xcc419388a30026) (w 0x1444f800f115e 0x2400380011126 0x8c409b40058006 0xf2408b8113045a))) (q (q (w 0x1b417689eb078e 0xc4c04d87c7112e 0xccc0d882990f6a 0x7c444e802105a2) (w 0x1e402587eb039e 0x230c36182bd117e 0xf445c85b518f6 0x230a007caa7113e)) (q (w 0x163a009c8ad1972 0x1f2c41e8021870e 0xd40eb81d10256 0xc4c1888897113a) (w 0x2a9c03c80130666 0x80c00788ad0b42 0x227c15e889301aa 0xcc445f88c30c5a)))))) (q (q (q (q (q (w 0x25c068400f99aa 0x2c5c1988aa702de 0x162009c3110c22 0x8cc33983e5153a) (w 0x8c2d983010c12 0xc64456802d1172 0x225c36d8aa700f2 0x7a419388a31b3a)) (q (w 0x4c44e83311186 0x834449800f03d2 0x2d8a007c437113e 0x167c15e802b18ae) (w 0x4e45c88ad06be 0xc4263803b1139 0x12042cf835f0026 0x22e445682bd0a7e))) (q (q (w 0x7c18c82a31146 0x1adc1408aa7064e 0x189446140139186 0x2304449889f0026) (w 0x18941434013801e 0x3c46088c30026 0x32466940138662 0x22fc46188c1113e)) (q (w 0x9c01c889c8047 0xc5c19388a3057a 0x168447388ac8057 0x1a2c45c81cf0b16) (w 0x31c462a80d31076 0x18b406a84c701ce 0x9c17c402d8d6e 0xb444b830f113a)))) (q (q (q (w 0x22e40f888e6804f 0x225c19284c718aa 0x73c473402d9182 0x17bc066881f1172) (w 0x228c016830f113a 0x9c24088ad064e 0xcc446180230056 0x3c4608013117e)) (q (w 0x3e44f82031126 0x22fa009cc4b1801 0x7c45a1401d803a 0x1b7c0b385db113a) (w 0x22e435b801d10ea 0x8e46188bf0026 0x253c201803704e1 0x1f3444480850196))) (q (q (w 0x1f8c0108843107a 0x22fc31685a1003a 0x16d45eb40219186 0x22740f88021115a) (w 0x2f646a084b70bb6 0x1adc45786df02ce 0x230c45f80131172 0x8400e88748043)) (q (w 0x228c15e8023112e 0xc9c44f80d51126 0x15a42b58228803b 0x1bbc57f842f0d3e) (w 0x33400b88b90066 0x2a9c45182bd0d86 0xa0c0d182fb065e 0x230c106833304f6))))) (q (q (q (q (w 0x224c44e80190d46 0x230445f88af113e 0x5e101800f003a 0x5c18880190665) (w 0x80c449801d1182 0x240018005001e 0xfa00bc001000e 0x48444b401983d2)) (q (w 0x764618281172e 0xc9c03281551145 0x225c0cd8cc7154e 0x22b4020889d0052) (w 0x802010c53f115e 0x12c20d80250562 0x66c1978aa7156e 0xd5420d811c8047))) (q (q (w 0x1e2c4bd8051154e 0x225c0c38a6f1102 0x230400e80210046 0x82410682810032) (w 0x227c45c88c3115e 0x2a9c1a883188033 0x17d40ec811a803b 0x47a010c30f113a)) (q (w 0x1f408982350786 0x27ac215842d03aa 0x1f343d58a8f05da 0x1d04421883b0f7e) (w 0x167c35b853f01aa 0x228c0108897057a 0x80c553832700f2 0x86461801d115a)))) (q (q (q (w 0x17941ec826d05d9 0x167c067801b0062 0x1ed43e382bd0a7e 0x76454787bb11d6) (w 0x6c00e88ac8037 0x1b0c54787b50386 0x225c44e88a303b2 0x2304189831105f6)) (q (w 0x80c45c80190042 0x39200cc8c3113e 0x22bc1b78aa70326 0x114093401b801e) (w 0xa45438897110e 0x13e435380d51182 0x35e4180401d9186 0x72010c1e90066))) (q (q (w 0x34218802105de 0x824553801f0262 0x6c2d988af113e 0x5c449800f0032) (w 0x1c0048003000a 0x3600183310002 0xa007c3310005 0x25fc0834017864e)) (q (w 0x7cc1d088af05e6 0xc3445c82170432 0x64c1018b8905b6 0x6e17983bc8033) (w 0x6c6318c4f112d 0x22e42fa811b115a 0x85c10c81f5113a 0x64c10181cf03da))))))) (q (q (q (w 0x64460889308f2 0x6c00586528037 0x13e400c88c10d6e 0x82400180070002) (w 0x3c461800d000a 0x28f455b88ac8033 0x6e00985f5117e 0x1da44a7834102b1)) (q (w 0x1a3c345835b010a 0x12046388b5702a6 0x6c45c88e7115a 0x24dc3c5883116ba) (w 0x220443d887d0f8e 0x225c2638b5110ea 0x7fc184830b113a 0x230c35b800b115e))) (q (q (w 0x2304553807300f2 0x4c45f400b85b6 0x2c52282811172 0xb6c46080171146) (w 0x80c00380011126 0x3c461800d0412 0x600180050032 0x2a9c18582a30329)) (q (w 0x54533813f117e 0x7d40f988b90022 0x73c0f682170432 0x230c00c81a30002) (w 0x14106800d001e 0x380090006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h20 h30 h58 h60 h64 h89 h91 h92 h95 h107 h123 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have good : Claims4 f s1453877 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,Z915,Z2029,Z2783⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),Z2238,(R u57 Z2921 57)⟩,⟨Z579,Z1533,(R u43 Z2401 43),(R (R Z3233 u31 31) u64 64)⟩,⟨Z764,(R Z1761 u97 97),Z2594,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1018 84) u92 92),(R Z2061 u103 103),Z2802⟩,⟨⟨(R Z410 u10 10),Z4033,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1210,(R u101 Z2311 101),(R u121 Z2977 121)⟩,⟨Z629,Z1549,(R Z2459 u64 64),Z3304⟩,⟨Z791,Z1841,Z2653,Z3503⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3791,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1058,(R (R Z2143 u10 10) u58 58),Z2837⟩,⟨⟨Z480,(R (R Z4165 u60 60) u124 124),Z480,Z480⟩,(R u57 Z1245 57),Z2345,(R u57 Z3117 57)⟩,⟨(R (R Z678 u10 10) u30 30),Z1623,(R u57 Z2493 57),Z3328⟩,⟨(R u1 Z823 1),Z1870,(R u37 Z2710 37),Z3582⟩⟩,⟨⟨⟨Z285,Z3832,Z285,Z285⟩,Z1120,(R u43 Z2188 43),(R Z2883 u64 64)⟩,⟨(R u91 Z522 91),(R u95 (R u91 Z1384 91) 95),Z2368,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z707 7),Z1727,(R Z2563 u58 58),Z3384⟩,⟨(R u84 Z891 84),Z1931,Z2757,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 (R u84 Z945 84) 91),(R Z2034 u39 39),Z2790⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u95 (R u71 Z1172 71) 95),Z2264,(R u57 Z2925 57)⟩,⟨(R Z596 u92 92),Z1537,Z2424,(R Z3237 u31 31)⟩,⟨Z772,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2615,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2074 57),Z2807⟩,⟨⟨(R u65 Z424 65),Z4108,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1219 84),Z2325,(R u121 Z2981 121)⟩,⟨Z641,(R u95 Z1581 95),Z2471,(R Z3311 u124 124)⟩,⟨Z798,Z1846,(R u84 Z2677 84),Z3534⟩⟩,⟨⟨⟨Z185,Z3806,Z185,Z185⟩,Z1079,Z2150,(R Z2855 u103 103)⟩,⟨Z484,Z1290,Z2349,(R u121 Z3132 121)⟩,⟨Z690,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u121 Z2516 121),Z3336⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R u101 Z2729 101),Z3591⟩⟩,⟨⟨⟨Z290,Z3840,Z290,Z290⟩,Z1126,(R u43 Z2194 43),Z2888⟩,⟨Z546,Z1447,Z2372,Z3194⟩,⟨(R u7 Z723 7),(R Z1735 u33 33),Z2568,Z3390⟩,⟨Z897,(R u101 Z1936 101),Z2764,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z958 91),Z2051,Z2794⟩,⟨⟨(R u71 Z366 71),Z3948,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1184,(R (R Z2273 u107 107) u124 124),(R (R u57 Z2929 57) u58 58)⟩,⟨Z600,Z1541,Z2435,(R u95 Z3252 95)⟩,⟨Z776,Z1819,Z2620,Z3469⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,Z1032,(R u121 Z2100 121),Z2815⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,Z1223,Z2333,(R u57 (R u43 Z3011 43) 57)⟩,⟨(R Z651 u69 69),(R u95 (R u91 Z1586 91) 95),Z2482,Z3317⟩,⟨Z804,Z1856,Z2685,Z3545⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,Z1095,Z2165,Z2859⟩,⟨Z488,(R (R (R Z1313 u10 10) u30 30) u58 58),Z2356,(R u121 Z3142 121)⟩,⟨Z697,(R u95 Z1636 95),(R u121 Z2529 121),Z3351⟩,⟨Z869,(R u37 Z1906 37),(R u101 Z2738 101),Z3614⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3866,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1132 7),(R u43 Z2224 43),Z2906⟩,⟨(R Z568 u10 10),(R u95 Z1475 95),Z2377,Z3206⟩,⟨(R u71 Z740 71),Z1753,Z2583,Z3424⟩,⟨(R u84 Z903 84),(R u101 Z1940 101),Z2769,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1000 84),Z2055,Z2798⟩,⟨⟨(R u71 Z370 71),Z4001,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1202,(R u37 Z2285 37),(R u121 Z2939 121)⟩,⟨Z618,Z1545,Z2453,Z3293⟩,⟨Z785,Z1831,(R Z2646 u123 123),Z3491⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3784,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1044 u5 5),(R Z2138 u58 58),(R Z2830 u39 39)⟩,⟨⟨Z476,(R (R Z4155 u60 60) u124 124),Z476,Z476⟩,(R u84 Z1227 84),Z2340,(R u57 Z3110 57)⟩,⟨Z661,(R u95 (R u91 Z1597 91) 95),Z2486,Z3322⟩,⟨Z810,Z1866,(R Z2694 u124 124),Z3566⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3827,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1106,Z2169,Z2869⟩,⟨(R u43 Z497 43),(R (R Z1335 u89 89) u92 92),Z2362,(R u121 Z3150 121)⟩,⟨Z701,Z1712,Z2548,Z3372⟩,⟨Z882,(R u37 Z1911 37),Z2748,Z3618⟩⟩,⟨⟨⟨Z334,Z3875,Z334,Z334⟩,(R u7 Z1148 7),(R u43 Z2230 43),Z2910⟩,⟨Z573,Z1529,(R u43 Z2388 43),Z3210⟩,⟨(R u95 (R u71 Z751 71) 95),Z1757,Z2590,Z3433⟩,⟨Z907,Z2022,Z2773,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,Z2030,Z2784⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),Z2241,(R u57 Z2922 57)⟩,⟨Z581,Z1534,Z2411,(R (R Z3234 u31 31) u64 64)⟩,⟨Z768,(R Z1763 u97 97),Z2595,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1019 84),Z2064,Z2804⟩,⟨⟨(R u65 Z415 65),(R (R Z4062 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1212,(R u101 Z2316 101),(R u121 Z2978 121)⟩,⟨Z631,Z1550,(R Z2460 u64 64),Z3305⟩,⟨Z794,Z1842,Z2659,Z3519⟩⟩,⟨⟨⟨Z182,Z3792,Z182,Z182⟩,(R Z1073 u69 69),Z2144,Z2839⟩,⟨⟨Z481,(R (R Z4166 u60 60) u124 124),Z481,Z481⟩,(R u57 Z1253 57),Z2346,(R u57 Z3118 57)⟩,⟨Z681,(R (R Z1627 u30 30) u31 31),(R u57 Z2497 57),Z3331⟩,⟨Z833,(R u37 Z1876 37),(R u37 Z2712 37),Z3585⟩⟩,⟨⟨⟨Z286,Z3833,Z286,Z286⟩,Z1123,(R u43 Z2191 43),(R Z2884 u64 64)⟩,⟨(R u91 Z525 91),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2369,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u7 Z714 7),Z1728,(R Z2565 u58 58),Z3385⟩,⟨(R u84 Z892 84),(R u101 Z1932 101),Z2758,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z947 84),(R Z2035 u39 39),Z2791⟩,⟨⟨(R u71 Z363 71),Z3884,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),Z2267,(R u57 Z2926 57)⟩,⟨(R Z597 u92 92),Z1538,(R (R Z2430 u103 103) u107 107),Z3239⟩,⟨Z773,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2616,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u57 (R u43 Z2076 43) 57),Z2808⟩,⟨⟨(R u65 Z428 65),Z4110,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1220 84),Z2329,(R u121 Z2982 121)⟩,⟨Z644,(R u95 Z1582 95),Z2472,(R Z3313 u124 124)⟩,⟨Z799,Z1848,Z2679,Z3540⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3808,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1083,Z2152,(R Z2856 u103 103)⟩,⟨Z485,(R (R Z1310 u30 30) u58 58),Z2351,(R u121 Z3136 121)⟩,⟨Z694,(R (R Z1631 u31 31) u64 64),(R u121 Z2519 121),Z3337⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u101 Z2732 101),Z3593⟩⟩,⟨⟨⟨Z293,Z3841,Z293,Z293⟩,Z1127,(R u43 Z2195 43),Z2896⟩,⟨Z563,(R (R Z1469 u30 30) u31 31),Z2373,Z3200⟩,⟨(R Z728 u31 31),Z1749,Z2574,Z3401⟩,⟨Z899,(R u101 Z1937 101),Z2766,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z961 91),Z2052,Z2795⟩,⟨⟨(R u71 Z367 71),(R (R Z3957 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1191,(R (R Z2274 u107 107) u124 124),(R u121 Z2931 121)⟩,⟨Z602,Z1542,Z2437,(R u95 Z3257 95)⟩,⟨Z777,Z1822,(R Z2642 u123 123),Z3470⟩⟩,⟨⟨⟨Z154,Z3780,Z154,Z154⟩,Z1034,(R u121 Z2109 121),Z2817⟩,⟨⟨Z470,(R (R Z4150 u60 60) u124 124),Z470,Z470⟩,Z1224,Z2335,(R u57 (R u43 Z3013 43) 57)⟩,⟨Z652,(R u95 (R u91 Z1590 91) 95),Z2483,Z3318⟩,⟨Z805,Z1858,(R u84 Z2686 84),Z3550⟩⟩,⟨⟨⟨Z261,Z3824,Z261,Z261⟩,(R Z1098 u30 30),Z2166,Z2862⟩,⟨Z490,(R (R (R Z1314 u10 10) u30 30) u58 58),Z2358,(R u121 Z3143 121)⟩,⟨Z698,(R u95 Z1641 95),(R u121 Z2532 121),Z3352⟩,⟨Z871,(R u37 Z1907 37),(R u101 Z2740 101),Z3615⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u43 Z2225 43),Z2907⟩,⟨(R Z569 u10 10),(R u95 Z1487 95),Z2382,Z3207⟩,⟨(R u71 Z742 71),Z1754,Z2586,Z3427⟩,⟨(R u84 Z904 84),(R u101 Z1941 101),Z2770,Z3666⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3743,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u84 Z1009 84),Z2056,Z2799⟩,⟨⟨Z386,Z4011,Z386,Z386⟩,(R Z1203 u20 20),(R u37 Z2291 37),(R u121 Z2940 121)⟩,⟨(R Z621 u5 5),Z1546,(R Z2456 u64 64),Z3294⟩,⟨Z787,Z1834,Z2647,Z3496⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3786,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1046 u5 5),(R (R Z2140 u10 10) u58 58),(R Z2832 u39 39)⟩,⟨⟨Z477,(R (R Z4159 u60 60) u124 124),Z477,Z477⟩,Z1232,Z2341,(R u57 Z3111 57)⟩,⟨(R (R Z673 u10 10) u30 30),(R u95 (R u91 Z1598 91) 95),Z2487,Z3323⟩,⟨Z811,Z1867,Z2700,Z3568⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3828,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1112,(R u43 Z2172 43),(R Z2880 u64 64)⟩,⟨(R u43 Z500 43),(R (R Z1336 u89 89) u92 92),Z2365,Z3158⟩,⟨Z702,Z1723,Z2551,Z3373⟩,⟨Z883,(R u37 Z1912 37),Z2753,Z3619⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3876,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1151 u31 31),(R u43 Z2232 43),Z2911⟩,⟨Z574,Z1530,(R u43 Z2389 43),Z3211⟩,⟨Z758,Z1758,Z2591,Z3434⟩,⟨Z908,Z2023,Z2776,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3708,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z930,Z2031,Z2786⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u95 (R u71 Z1169 71) 95),Z2260,(R u57 Z2923 57)⟩,⟨(R Z593 u92 92),Z1535,Z2412,(R (R Z3235 u31 31) u64 64)⟩,⟨Z770,Z1765,Z2600,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1020 84) u92 92),(R u57 (R u43 Z2067 43) 57),Z2805⟩,⟨⟨(R u65 Z418 65),(R (R Z4076 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1213 84),(R u101 Z2320 101),(R u121 Z2979 121)⟩,⟨Z635,Z1551,(R Z2461 u64 64),Z3306⟩,⟨Z795,Z1843,Z2674,Z3528⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3801,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1075 u69 69),Z2145,Z2841⟩,⟨Z482,(R u57 Z1254 57),Z2347,(R u57 Z3123 57)⟩,⟨Z686,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u57 Z2499 57),Z3333⟩,⟨(R u65 Z840 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2716 37),Z3586⟩⟩,⟨⟨⟨Z287,Z3835,Z287,Z287⟩,Z1124,(R u43 Z2192 43),(R Z2885 u64 64)⟩,⟨(R u91 Z531 91),Z1406,Z2370,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z716 7),Z1729,(R Z2566 u58 58),Z3386⟩,⟨(R u84 Z894 84),(R u101 Z1933 101),Z2760,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3715,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u91 (R u84 Z948 84) 91),Z2048,Z2792⟩,⟨⟨(R u71 Z364 71),Z3885,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u95 (R u71 Z1175 71) 95),(R (R Z2270 u107 107) u124 124),(R u57 Z2927 57)⟩,⟨(R Z598 u92 92),Z1539,(R (R Z2433 u103 103) u107 107),(R u95 Z3246 95)⟩,⟨Z774,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2618,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u57 (R u43 Z2080 43) 57),Z2811⟩,⟨⟨(R Z436 u89 89),(R (R Z4111 u60 60) u124 124),(R Z436 u89 89),(R Z436 u89 89)⟩,(R u84 Z1221 84),Z2330,(R Z2998 u124 124)⟩,⟨(R Z646 u69 69),(R u95 (R u91 Z1584 91) 95),Z2478,(R Z3315 u124 124)⟩,⟨Z801,Z1852,(R u84 Z2680 84),Z3542⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3816,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1089,Z2154,(R Z2857 u103 103)⟩,⟨Z486,(R (R (R Z1311 u10 10) u30 30) u58 58),Z2352,(R u121 Z3137 121)⟩,⟨Z695,(R (R Z1632 u30 30) u64 64),(R u121 Z2523 121),Z3338⟩,⟨(R Z859 u89 89),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2734 101),Z3596⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u43 Z2196 43),Z2900⟩,⟨Z565,(R (R Z1470 u30 30) u31 31),Z2374,Z3204⟩,⟨(R u71 Z736 71),Z1750,Z2577,Z3403⟩,⟨(R u84 Z901 84),(R u101 Z1938 101),Z2767,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z997 84),Z2053,Z2796⟩,⟨⟨(R u71 Z368 71),Z3974,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1196,(R u37 Z2278 37),(R u121 Z2932 121)⟩,⟨Z605,Z1543,Z2440,(R Z3258 u123 123)⟩,⟨Z778,Z1825,(R Z2644 u123 123),Z3477⟩⟩,⟨⟨⟨Z156,Z3782,Z156,Z156⟩,Z1038,(R (R Z2112 u97 97) u107 107),Z2824⟩,⟨⟨Z472,Z4153,Z472,Z472⟩,(R u84 Z1225 84),Z2336,Z3105⟩,⟨Z654,(R u95 (R u91 Z1591 91) 95),Z2484,Z3319⟩,⟨Z807,Z1859,(R u84 Z2689 84),Z3563⟩⟩,⟨⟨⟨Z264,Z3825,Z264,Z264⟩,(R Z1100 u30 30),Z2167,Z2863⟩,⟨Z491,Z1331,Z2359,(R u121 Z3144 121)⟩,⟨Z699,(R u95 Z1642 95),(R Z2537 u97 97),Z3353⟩,⟨Z873,(R u37 Z1908 37),(R u101 Z2742 101),Z3616⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3873,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R u43 Z2227 43),Z2908⟩,⟨(R Z570 u10 10),(R Z1498 u89 89),(R u43 Z2383 43),Z3208⟩,⟨(R u95 (R u71 Z745 71) 95),Z1755,Z2588,Z3430⟩,⟨(R u84 Z905 84),Z1957,Z2771,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1012 84),Z2057,Z2800⟩,⟨⟨Z387,(R (R Z4014 u60 60) u124 124),Z387,Z387⟩,(R Z1205 u20 20),(R u101 Z2304 101),(R u121 Z2942 121)⟩,⟨(R Z625 u5 5),Z1547,Z2457,Z3298⟩,⟨Z788,Z1837,Z2648,Z3500⟩⟩,⟨⟨⟨Z178,Z3787,Z178,Z178⟩,Z1050,(R (R Z2141 u10 10) u58 58),Z2833⟩,⟨⟨Z478,Z4161,Z478,Z478⟩,(R u57 Z1242 57),Z2342,(R u57 Z3112 57)⟩,⟨(R (R Z675 u10 10) u30 30),(R u95 Z1603 95),Z2488,Z3324⟩,⟨(R u1 Z817 1),Z1868,(R u37 Z2703 37),Z3569⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3829,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1117,(R u43 Z2175 43),(R Z2881 u64 64)⟩,⟨(R (R Z514 u3 3) u27 27),(R (R Z1337 u89 89) u92 92),Z2366,(R (R Z3179 u58 58) u64 64)⟩,⟨Z704,Z1724,Z2560,Z3375⟩,⟨Z884,(R u37 Z1913 37),Z2754,Z3620⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),Z2234,(R u57 Z2919 57)⟩,⟨Z576,Z1531,Z2392,Z3225⟩,⟨Z759,(R Z1759 u97 97),Z2592,Z3437⟩,⟨Z909,Z2025,Z2780,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z938 u3 3) u20 20) u27 27),(R Z2033 u39 39),Z2788⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),Z2262,(R u57 Z2924 57)⟩,⟨(R Z595 u92 92),Z1536,Z2418,(R (R Z3236 u31 31) u64 64)⟩,⟨Z771,(R u43 Z1773 43),Z2606,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1021 84) u92 92),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u65 Z422 65),Z4105,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1215 84),(R u101 Z2322 101),(R u121 Z2980 121)⟩,⟨Z637,(R u95 (R u91 Z1580 91) 95),Z2467,Z3310⟩,⟨Z797,Z1844,Z2676,Z3531⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3803,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1076,Z2148,Z2843⟩,⟨Z483,Z1288,Z2348,(R u57 Z3124 57)⟩,⟨Z688,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u57 Z2503 57),Z3334⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),Z2722,Z3589⟩⟩,⟨⟨⟨Z289,Z3837,Z289,Z289⟩,Z1125,(R u43 Z2193 43),Z2886⟩,⟨(R (R Z541 u67 67) u107 107),(R (R (R Z1418 u20 20) u27 27) u60 60),Z2371,Z3186⟩,⟨(R u7 Z720 7),Z1732,(R Z2567 u58 58),Z3388⟩,⟨Z895,(R u101 Z1934 101),Z2762,Z3654⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,(R u91 (R u84 Z952 84) 91),Z2049,Z2793⟩,⟨⟨(R u71 Z365 71),Z3886,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R (R Z2272 u107 107) u124 124),(R u57 Z2928 57)⟩,⟨Z599,Z1540,(R (R Z2434 u103 103) u107 107),Z3251⟩,⟨Z775,Z1818,Z2619,Z3467⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,Z1028,(R u121 Z2096 121),Z2813⟩,⟨⟨Z467,(R (R Z4137 u60 60) u124 124),Z467,Z467⟩,Z1222,Z2332,(R u57 Z3010 57)⟩,⟨(R Z649 u69 69),(R u95 (R u91 Z1585 91) 95),Z2480,(R Z3316 u124 124)⟩,⟨Z802,Z1855,(R u84 Z2683 84),Z3543⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3820,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1092,Z2164,(R Z2858 u103 103)⟩,⟨Z487,(R (R Z1312 u10 10) u58 58),Z2353,(R u121 Z3138 121)⟩,⟨Z696,(R u95 Z1634 95),(R u121 Z2525 121),Z3339⟩,⟨Z864,Z1905,(R u101 Z2736 101),Z3613⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1129,Z2223,Z2901⟩,⟨(R Z567 u10 10),(R (R Z1471 u30 30) u31 31),Z2375,Z3205⟩,⟨(R u95 (R u71 Z739 71) 95),Z1752,Z2580,Z3410⟩,⟨(R u84 Z902 84),(R u101 Z1939 101),Z2768,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z999 84),Z2054,Z2797⟩,⟨⟨(R u71 Z369 71),(R (R Z3977 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1197,(R u37 Z2284 37),(R u121 Z2933 121)⟩,⟨Z609,Z1544,Z2444,Z3292⟩,⟨Z780,Z1828,(R Z2645 u123 123),Z3488⟩⟩,⟨⟨⟨Z159,Z3783,Z159,Z159⟩,Z1041,Z2117,(R Z2829 u39 39)⟩,⟨⟨Z473,Z4154,Z473,Z473⟩,(R u84 Z1226 84),Z2339,(R u57 Z3106 57)⟩,⟨Z656,(R u95 (R u91 Z1592 91) 95),Z2485,Z3321⟩,⟨Z809,Z1861,(R u84 Z2692 84),Z3564⟩⟩,⟨⟨⟨Z267,Z3826,Z267,Z267⟩,(R Z1102 u30 30),Z2168,Z2866⟩,⟨Z493,Z1334,Z2361,(R u121 Z3149 121)⟩,⟨Z700,(R Z1658 u92 92),Z2541,Z3359⟩,⟨Z881,(R u37 Z1910 37),(R u101 Z2745 101),Z3617⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3874,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u7 Z1145 7),(R u43 Z2228 43),Z2909⟩,⟨(R Z572 u10 10),Z1527,Z2385,Z3209⟩,⟨(R u95 (R u71 Z748 71) 95),Z1756,Z2589,Z3432⟩,⟨(R u84 Z906 84),Z2011,Z2772,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1017 84) u92 92),(R Z2058 u103 103),Z2801⟩,⟨⟨(R u1 Z398 1),(R (R Z4031 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1209 84),(R u101 Z2307 101),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨Z626,Z1548,(R Z2458 u64 64),Z3300⟩,⟨Z790,Z1839,Z2650,Z3501⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3789,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1054,(R (R Z2142 u10 10) u58 58),Z2834⟩,⟨⟨Z479,(R (R Z4162 u60 60) u124 124),Z479,Z479⟩,(R u57 Z1244 57),Z2344,(R u57 Z3116 57)⟩,⟨(R Z676 u30 30),Z1606,(R u57 Z2490 57),Z3327⟩,⟨(R u1 Z821 1),Z1869,(R u37 Z2706 37),Z3570⟩⟩,⟨⟨⟨Z284,Z3830,Z284,Z284⟩,Z1119,(R u43 Z2183 43),Z2882⟩,⟨Z520,(R (R Z1338 u89 89) u92 92),Z2367,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z705,Z1726,(R Z2562 u58 58),Z3382⟩,⟨(R Z887 u20 20),(R u37 Z1915 37),Z2755,Z3632⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u95 (R u71 Z1163 71) 95),Z2236,(R u57 Z2920 57)⟩,⟨Z577,Z1532,(R u43 Z2394 43),(R Z3232 u64 64)⟩,⟨Z761,(R Z1760 u97 97),Z2593,Z3439⟩,⟨Z910,Z2028,Z2781,Z3690⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
