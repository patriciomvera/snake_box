import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2449577 : Store4 := (node (node (node (node (node (lf 155653) (lf 26940786663433) (lf 14430134419) (lf 549504032302579762)) (node (lf 10805715081) (lf 16174686383) (lf 140202833862875) (lf 9445881521099734106302)) (node (lf 7969822190145161576596) (lf 549473243426537498) (lf 128108608413863) (lf 3195205)) (node (lf 123708011454623) (lf 15436792007) (lf 15906726117) (lf 123157382692916))) (node (node (lf 10000375941) (lf 8560081976655523119240) (lf 123709622509721) (lf 8523800679)) (node (lf 14161191059) (lf 434227) (lf 53332488618016) (lf 1157564759124345024)) (node (lf 8117288054694580748428) (lf 4362592287) (lf 7047274569) (lf 3342675)) (node (lf 11208532131) (lf 181426532859980) (lf 62129856929839) (lf 1884262))) (node (node (lf 92919001325701) (lf 1433647) (lf 16846119067) (lf 1040507)) (node (lf 99516339626131) (lf 101716973625493) (lf 15504023779) (lf 3244303)) (node (lf 12819112095) (lf 35738356162593) (lf 132506789388457) (lf 3285391)) (node (lf 11342749859) (lf 15906480325) (lf 140203773485287) (lf 138554572243056))) (node (node (lf 253969) (lf 16040452267) (lf 123709890863261) (lf 140754468946156)) (node (lf 14429708439) (lf 1107989974287171734) (lf 130307497681093) (lf 3227941)) (node (lf 53328528777241) (lf 1153027619828400288) (lf 16846282987) (lf 98966515908636)) (node (lf 1368103) (lf 12396716473473078755344) (lf 141303419314353) (lf 1368103)))) (node (node (node (lf 1335429) (lf 468396903785332744) (lf 531476438915366982) (lf 2023603)) (node (lf 14027071633) (lf 12953460905) (lf 140202833862815) (lf 9408965512754617893054)) (node (lf 1269787) (lf 4362575901) (lf 8781695141208057757862) (lf 3227975)) (node (lf 123705863938193) (lf 468418346611146760) (lf 16175177957) (lf 139650057355316))) (node (node (lf 13221666949) (lf 1342130966160039970) (lf 119311374549144) (lf 17114783959)) (node (lf 7748434236364146507923) (lf 417811) (lf 8302034753247350751392) (lf 3187075)) (node (lf 990879889489035404) (lf 8523341871) (lf 7047258153) (lf 3277149)) (node (lf 15235080355) (lf 15705260236) (lf 69826438324327) (lf 123159664394326))) (node (node (lf 110511187435657) (lf 7449485359) (lf 53332555816989) (lf 16980599019)) (node (lf 99516339626117) (lf 99517749035156) (lf 15504007331) (lf 3178773)) (node (lf 14966579355) (lf 35738154827808) (lf 1080992019110232232) (lf 3187075)) (node (lf 15369281699) (lf 15906480269) (lf 1144046262788341934) (lf 15369281699))) (node (node (lf 1433745) (lf 35737416622121) (lf 1008927827197264028) (lf 2089087)) (node (lf 18143619751945) (lf 12416622745) (lf 1044961022799544484) (lf 3162411)) (node (lf 35736342700049) (lf 1459221259950268420) (lf 68727060930667) (lf 125354795368476)) (node (lf 1324083581899038754) (lf 132505178579089) (lf 9445818464107209818288) (lf 1324083581899038754)))) (node (node (node (lf 1409359877) (lf 92919941079177) (lf 118211661586583) (lf 1859795)) (node (lf 1543675923) (lf 16174817457) (lf 1144037465621479582) (lf 141304358904033)) (node (lf 119857371906203) (lf 8389107741) (lf 1908841) (lf 3244363)) (node (lf 123708011454617) (lf 128107668906181) (lf 139104127590605) (lf 139650862661696))) (node (node (lf 22541666164741) (lf 11476967565) (lf 6241869907) (lf 2023639)) (node (lf 15944596496389) (lf 1466531) (lf 9445746396616225063072) (lf 3285391)) (node (lf 2080595991) (lf 12953575583) (lf 7047028777) (lf 3309923)) (node (lf 55528088969251) (lf 7315529805) (lf 13503584177088541573166) (lf 138552827412566))) (node (node (lf 900812294115631236) (lf 7449468967) (lf 68725987057693) (lf 2072701)) (node (lf 1252047977422446610) (lf 12819259543) (lf 59930162520101) (lf 3277079)) (node (lf 1318945) (lf 141300197695665) (lf 7315742763) (lf 109961363914776)) (node (lf 15369314469) (lf 62127843418185) (lf 62129856946225) (lf 15369314469))) (node (node (lf 2214731785) (lf 62126769446953) (lf 69825498701915) (lf 572024230804963390)) (node (lf 17593863929864) (lf 106115288703145) (lf 61029808365607) (lf 3178801)) (node (lf 87045020344130017658339344) (lf 1630279) (lf 68727060930637) (lf 1376296)) (node (lf 127005338443943) (lf 132506252353681) (lf 974947) (lf 127005338443943)))) (node (node (node (lf 4630683653) (lf 128104984289445) (lf 9076770979996205891734) (lf 2023543)) (node (lf 5570224147) (lf 132503030800529) (lf 53332555735073) (lf 141304224686273)) (node (lf 88521223348365) (lf 68723570810909) (lf 57731273498665) (lf 3178833)) (node (lf 1335331) (lf 8560262138234951729288) (lf 9298240007368016167116) (lf 138551887888456))) (node (node (lf 9740205143287027277828) (lf 129754184630436) (lf 14832853147) (lf 8389615707)) (node (lf 10182728842672787832836) (lf 32988906012692) (lf 6778806307) (lf 3227913)) (node (lf 6375596055) (lf 17114325167) (lf 132506789404873) (lf 3309933)) (node (lf 55528088969221) (lf 14027432133) (lf 132507192090799) (lf 139653010145376))) (node (node (lf 10537279629) (lf 12819243183) (lf 139103322218715) (lf 68726725247036)) (node (lf 118208171548823) (lf 855785096216887446) (lf 468429893160960036) (lf 3326235)) (node (lf 53328528793625) (lf 1153027620231119024) (lf 4501501009324950700074) (lf 131951596797976)) (node (lf 12148056197) (lf 62127843385361) (lf 508967238012370992) (lf 12148056197))) (node (node (lf 5436088337) (lf 11216124826914795094032) (lf 69825364451415) (lf 141304358985919)) (node (lf 119309428007061) (lf 4228358187) (lf 4353900032388126785574) (lf 3195197)) (node (lf 106113677910173) (lf 179227241136199) (lf 132507057873125) (lf 105565196386356)) (node (lf 15503581351) (lf 1728595) (lf 1007667) (lf 15503581351))))) (node (node (node (node (lf 286739) (lf 26940786647049) (lf 1761367) (lf 2056439)) (node (lf 11879456905) (lf 106114751783081) (lf 123710025195679) (lf 9445881521099733975230)) (node (lf 7969822186296669536392) (lf 549472143243821082) (lf 131407143297191) (lf 3227973)) (node (lf 88521223381137) (lf 468418346611163204) (lf 16980484331) (lf 125356405981236))) (node (node (lf 11074117765) (lf 8560118005452542083208) (lf 119311441666201) (lf 8523800663)) (node (lf 10403111059) (lf 3557187619) (lf 123710025113761) (lf 1157564758318907584)) (node (lf 990879889489084564) (lf 8523358271) (lf 7047274537) (lf 3178845)) (node (lf 11476967587) (lf 1794253) (lf 69826572574823) (lf 1966192))) (node (node (lf 110511187370117) (lf 3288719403) (lf 9224371956933029675162) (lf 1007723)) (node (lf 86321931657349) (lf 101167217918116) (lf 15772459235) (lf 3260687)) (node (lf 14966595743) (lf 35738289143856) (lf 128108474212521) (lf 3309935)) (node (lf 99517145063587) (lf 13758931085) (lf 140203773452463) (lf 99517145063587))) (node (node (lf 385055) (lf 12819226791) (lf 139103322218653) (lf 140754468946140)) (node (lf 963857191877664914) (lf 1107989973884518550) (lf 130307766132933) (lf 3211559)) (node (lf 35736342732817) (lf 1613893) (lf 9224444023324234498218) (lf 105563585773596)) (node (lf 25841275035683) (lf 132505178579145) (lf 9445818464107210014928) (lf 25841275035683)))) (node (node (node (lf 1335443) (lf 468400752277372936) (lf 531476438915366934) (lf 2056419)) (node (lf 14027202705) (lf 11879653521) (lf 140202699612375) (lf 141304359002353)) (node (lf 6107127827) (lf 8389140541) (lf 9076843046387410583718) (lf 3342663)) (node (lf 123708011454621) (lf 114912455614661) (lf 139104396091597) (lf 1572928))) (node (node (lf 13221798021) (lf 11745452195) (lf 123159866572952) (lf 2089207)) (node (lf 1220629) (lf 1482931) (lf 9445746397716005191840) (lf 3195139)) (node (lf 2214846491) (lf 8523341855) (lf 7584161865) (lf 3244383)) (node (lf 8338730055520019054755) (lf 1679437) (lf 69826438324271) (lf 125358687682646))) (node (node (lf 110512261177481) (lf 4228243499) (lf 68725718605853) (lf 16980599003)) (node (lf 1237015) (lf 101167217803412) (lf 15772442787) (lf 3227925)) (node (lf 12819095703) (lf 141300197744825) (lf 1925227) (lf 3219847)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 1144045712696983726) (lf 125906229436579))) (node (node (lf 1433759) (lf 62125695688745) (lf 1135028616763637916) (lf 69826438225983)) (node (lf 17593863946260) (lf 12953526441) (lf 1062975421309026468) (lf 3195179)) (node (lf 53328528744465) (lf 125907840344261) (lf 68726792478821) (lf 138548935098396)) (node (lf 1324114368627269666) (lf 132506252353737) (lf 9445818464106941382832) (lf 1324114368627269666)))) (node (node (node (lf 2483101701) (lf 128104447402149) (lf 9076798002144061571270) (lf 1859763)) (node (lf 1812111379) (lf 16174686353) (lf 1843297) (lf 141304358904001)) (node (lf 119857371898002) (lf 35738221977629) (lf 62129454243941) (lf 3260747)) (node (lf 123708011454609) (lf 128106595131529) (lf 16980484325) (lf 1638472))) (node (node (lf 22541666230281) (lf 11879620749) (lf 6241869851) (lf 2056315)) (node (lf 29139004497941) (lf 1466515) (lf 1859683) (lf 3293443)) (node (lf 4228112411) (lf 17114341567) (lf 132506789404901) (lf 3342691)) (node (lf 55528894275619) (lf 6241755205) (lf 13503584176538450182190) (lf 139652339056726))) (node (node (lf 900812294652502148) (lf 7449600047) (lf 68725718491165) (lf 68727664902236)) (node (lf 10268893331) (lf 12013854871) (lf 59930162274341) (lf 3326231)) (node (lf 35736342749213) (lf 141300197695649) (lf 7449960547) (lf 1245208)) (node (lf 99517145063557) (lf 62128917192781) (lf 62129722499121) (lf 99517145063557))) (node (node (lf 3288473609) (lf 62125695639569) (lf 69825498701911) (lf 572024230268092478)) (node (lf 119307280507029) (lf 106115288703129) (lf 61029808136231) (lf 3244337)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 68726792429645) (lf 117659019165736)) (node (lf 15503532199) (lf 1080987069898653896) (lf 974899) (lf 15503532199)))) (node (node (node (lf 10000343173) (lf 128104447385737) (lf 9076798002144061472918) (lf 1040503)) (node (lf 5570256915) (lf 132504104607889) (lf 53332622934096) (lf 141304224555201)) (node (lf 121506840682637) (lf 11658900736126696718364) (lf 7584161895) (lf 3244369)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 1957999) (lf 1753174))) (node (node (lf 9740205152083120300036) (lf 129754184630412) (lf 14967070931) (lf 1024123)) (node (lf 10182836931262867980292) (lf 29140413874196) (lf 7181492323) (lf 3326221)) (node (lf 6375858207) (lf 17114325151) (lf 132506789404841) (lf 3162479)) (node (lf 55528894275589) (lf 14832771277) (lf 140203907735783) (lf 126459138850916))) (node (node (lf 10537246853) (lf 16040468655) (lf 123709890977949) (lf 141304224768221)) (node (lf 14429659287) (lf 1107989974287270054) (lf 486445941139210276) (lf 3178785)) (node (lf 53330676293663) (lf 1153027620231119008) (lf 16040960235) (lf 138548666662936)) (node (lf 15369412773) (lf 62128917192721) (lf 508966138500743216) (lf 15369412773))) (node (node (lf 5436219409) (lf 11216124835161333678096) (lf 69825364418591) (lf 141304358887647)) (node (lf 119309428072601) (lf 279256165601591322) (lf 4353927054535982366758) (lf 3309887)) (node (lf 123705863954589) (lf 127008023060679) (lf 139104396091627) (lf 109963242962996)) (node (lf 1035923583082487970) (lf 5839151123) (lf 811091) (lf 1035923583082487970))))) (node (node (node (node (lf 141839281831940) (lf 468400752277372964) (lf 52232641470487) (lf 2023651)) (node (lf 14026940553) (lf 132503030849705) (lf 140202833862871) (lf 9445881521099197104318)) (node (lf 7969822190145161576584) (lf 549473242755448858) (lf 9076870068535266394310) (lf 3342661)) (node (lf 106113677893785) (lf 468414498119122952) (lf 139104396091621) (lf 131953475846196))) (node (node (lf 13221601413) (lf 8560118009301034123400) (lf 123709622395033) (lf 7986798679)) (node (lf 14161207443) (lf 3557187603) (lf 123709622460577) (lf 1157563658807279808)) (node (lf 990879889489084556) (lf 69823350956079) (lf 7584161893) (lf 3195229)) (node (lf 15235063971) (lf 1925325) (lf 62129856897071) (lf 2064508))) (node (node (lf 110512261111941) (lf 3288719399) (lf 1810525) (lf 1007707)) (node (lf 99516339658901) (lf 101167217918100) (lf 15369789603) (lf 3293455)) (node (lf 10671579287) (lf 35738289143840) (lf 132506789159081) (lf 3342703)) (node (lf 125905424130211) (lf 15906611405) (lf 1080995317913796782) (lf 125905424130211))) (node (node (lf 148437157003280) (lf 16040452263) (lf 139103053652125) (lf 139105000063196)) (node (lf 1253401) (lf 12953526453) (lf 1062977070778040516) (lf 3227943)) (node (lf 53328528777233) (lf 55530236715013) (lf 1941613) (lf 1277980)) (node (lf 56627600613411) (lf 132506252353741) (lf 9445818464107210014896) (lf 56627600613411)))) (node (node (node (lf 10872832132) (lf 468400752277356552) (lf 531472590289027094) (lf 2056403)) (node (lf 7674638256168252833928) (lf 16174686377) (lf 140202699579551) (lf 141304359002337)) (node (lf 10404368998033204142098) (lf 4094074909) (lf 9076870068535266164902) (lf 3162443)) (node (lf 106113677861009) (lf 119310502125705) (lf 16980517101) (lf 117660629778496))) (node (node (lf 7231862348606289805445) (lf 15771984035) (lf 1794139) (lf 16577781975)) (node (lf 29138736029715) (lf 12148170915) (lf 9445746397716005126304) (lf 3227907)) (node (lf 4228128799) (lf 11732696719620923834398) (lf 7584161833) (lf 3277151)) (node (lf 1351717) (lf 5436448837) (lf 69826438291503) (lf 126458199326806))) (node (node (lf 110512261243017) (lf 7449468971) (lf 68725987057741) (lf 17114816747)) (node (lf 47830433718291) (lf 12819308711) (lf 1053968771944571042) (lf 3326229)) (node (lf 14966579351) (lf 141300197744817) (lf 7449976939) (lf 92369177608216)) (node (lf 12148088997) (lf 1712209) (lf 1974385) (lf 12148088997))) (node (node (lf 11678236816) (lf 62126769446959) (lf 1826911) (lf 572024230805094494)) (node (lf 13745371906056) (lf 12953526425) (lf 1062977070777794724) (lf 3244331)) (node (lf 53330676293657) (lf 125907571875973) (lf 68727060930661) (lf 98967321215016)) (node (lf 11342766243) (lf 123709085524113) (lf 9445818463007429755056) (lf 11342766243)))) (node (node (node (lf 4630585349) (lf 97318121824393) (lf 8191327264458147414166) (lf 1728691)) (node (lf 5570207763) (lf 106114751733905) (lf 53332690051105) (lf 141304358772929)) (node (lf 1286173) (lf 68723839311925) (lf 7047274597) (lf 3293515)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 15906676941) (lf 117661166649416))) (node (node (lf 40134926016521) (lf 15906152589) (lf 14967087323) (lf 8523849851)) (node (lf 29138736029701) (lf 1482805) (lf 6913040483) (lf 3326211)) (node (lf 6375596059) (lf 140200686117039) (lf 128108608659657) (lf 3178861)) (node (lf 29139809902597) (lf 7315497029) (lf 132507192090855) (lf 126458870415456))) (node (node (lf 1207006483456303108) (lf 11879702699) (lf 12839366271999406604316) (lf 68727664902204)) (node (lf 118207768879251) (lf 12819161239) (lf 486445941139456068) (lf 3195163)) (node (lf 53328528793629) (lf 141300197630113) (lf 8255299691) (lf 117657945423896)) (node (lf 125906229469349) (lf 62128917192777) (lf 508967238281003088) (lf 125906229469349))) (node (node (lf 5435957257) (lf 62126769446929) (lf 53332690001951) (lf 572022031244836926)) (node (lf 88520954929289) (lf 101716973658265) (lf 4353927054535982596166) (lf 3260721)) (node (lf 87046201075363972919820304) (lf 179226167279687) (lf 13429734148749317144652) (lf 123156577386536)) (node (lf 11745419427) (lf 1008921229187940496) (lf 1007715) (lf 11745419427)))) (node (node (node (lf 11074084997) (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 974951)) (node (lf 3025491222364862709779) (lf 8855301943827497287824) (lf 53332622934048) (lf 141303419248833)) (node (lf 121506572181645) (lf 1564735) (lf 62129454243913) (lf 3227987)) (node (lf 2885984291) (lf 745549) (lf 62129856929895) (lf 1835104))) (node (node (lf 84122371432581) (lf 129753781928076) (lf 16846151899) (lf 8523833451)) (node (lf 86321931657363) (lf 270245118056103956) (lf 6913024035) (lf 3162383)) (node (lf 10805829787) (lf 1144019871287591070) (lf 128108608430249) (lf 3211631)) (node (lf 10773348921001831055364) (lf 15906513101) (lf 132507192058031) (lf 131956697071716))) (node (node (lf 13758472325) (lf 11745452199) (lf 139103053766813) (lf 141304224653533)) (node (lf 10671546515) (lf 1107989974287270038) (lf 130307766132963) (lf 3277089)) (node (lf 18143888220177) (lf 1153027620231053472) (lf 15906726115) (lf 139648178307096)) (node (lf 15369281669) (lf 12396644407632368042000) (lf 141303419363505) (lf 15369281669))) (node (node (lf 2951695242168969035784) (lf 11879702697) (lf 12913153249393756520478) (lf 140203773386943)) (node (lf 6789122479188201341064) (lf 549473243426603050) (lf 4353927053985891008550) (lf 3350935)) (node (lf 106113677910169) (lf 14362935495) (lf 16175177963) (lf 1474612)) (node (lf 1384489) (lf 1522266157846519826) (lf 811059) (lf 1384489))))) (node (node (node (node (lf 1204357) (lf 3837138962656239321096) (lf 52232641372183) (lf 2023635)) (node (lf 11879587985) (lf 132504104607919) (lf 123710025162911) (lf 9445881518900173848766)) (node (lf 7969822190145161560200) (lf 4362575925) (lf 9076870068535266394278) (lf 3211591)) (node (lf 106113677893777) (lf 468418346611163144) (lf 132507057823949) (lf 138550545711156))) (node (node (lf 11074183301) (lf 8560118009301034107016) (lf 123159866687688) (lf 17114783975)) (node (lf 14161240211) (lf 417827) (lf 9445746397716005191888) (lf 3162371)) (node (lf 990878240020267148) (lf 69823350956063) (lf 62129454227497) (lf 3244381)) (node (lf 11476983971) (lf 1925339) (lf 69826572574767) (lf 2080894))) (node (node (lf 92919001391241) (lf 4228259887) (lf 68725987057755) (lf 17114833147)) (node (lf 99516071190661) (lf 828761849185206420) (lf 15772475619) (lf 3326223)) (node (lf 12819095707) (lf 35738289045536) (lf 1080992019110461640) (lf 3252619)) (node (lf 12148056227) (lf 14832738445) (lf 1144046262788374702) (lf 12148056227))) (node (node (lf 1302673) (lf 1450033) (lf 1135030266232520908) (lf 140754468831452)) (node (lf 18143619768329) (lf 12416622761) (lf 1062977070778040484) (lf 3326247)) (node (lf 53330676293661) (lf 1459208065542299652) (lf 62129722712165) (lf 123155772080156)) (node (lf 56628003282983) (lf 123709085556881) (lf 8892402629997261095088) (lf 56628003282983)))) (node (node (node (lf 1089541) (lf 97318121824421) (lf 531476438915268630) (lf 2056371)) (node (lf 1204243) (lf 12953460881) (lf 1008928926708973726) (lf 141304359002305)) (node (lf 87421711769747) (lf 8389107765) (lf 9076870067985174806694) (lf 3195211)) (node (lf 123705863905425) (lf 128107132035269) (lf 16175177933) (lf 123158187999296))) (node (node (lf 1122313) (lf 128654538793122) (lf 6376104027) (lf 2023655)) (node (lf 29139004465171) (lf 12148170899) (lf 9445746397715736690848) (lf 3252619)) (node (lf 6375612447) (lf 12953575599) (lf 62129453998121) (lf 3318163)) (node (lf 29139809902627) (lf 6241787981) (lf 13503521126143666995246) (lf 131955757547606))) (node (node (lf 900803498022609028) (lf 4228243495) (lf 53332555702301) (lf 17114816731)) (node (lf 47830836387863) (lf 12819259559) (lf 1876069) (lf 3211543)) (node (lf 14966841503) (lf 141300197744801) (lf 7315742819) (lf 98966247473176)) (node (lf 11342749829) (lf 53331750395977) (lf 62129856946257) (lf 11342749829))) (node (node (lf 1187857) (lf 35737416572945) (lf 53332690034775) (lf 572024230805094462)) (node (lf 17593863946248) (lf 12416524441) (lf 1892455) (lf 3309867)) (node (lf 53330676293649) (lf 112163609419908) (lf 62129722662989) (lf 109962437656616)) (node (lf 11745435815) (lf 132505178546321) (lf 1007735) (lf 11745435815)))) (node (node (node (lf 2483200005) (lf 97318121808009) (lf 9076798002144061571222) (lf 1126035161941164210)) (node (lf 1812127763) (lf 132504104607913) (lf 53332689952801) (lf 141304224686305)) (node (lf 18143888236565) (lf 68723839311901) (lf 57731273498697) (lf 3342667)) (node (lf 8265006124671624741008) (lf 8560226109437932765320) (lf 16980484301) (lf 131954818023496))) (node (node (lf 40134926082057) (lf 96768433094796) (lf 14832853203) (lf 8389615723)) (node (lf 29139004465157) (lf 32988906012708) (lf 7181475939) (lf 3350935)) (node (lf 4228112407) (lf 140200686117023) (lf 128108608659625) (lf 3195245)) (node (lf 55528894308389) (lf 7315628109) (lf 140203907735787) (lf 138553498501216))) (node (node (lf 86321394720901) (lf 11879702695) (lf 12839492372788972978204) (lf 68727664771132)) (node (lf 10671562903) (lf 16577454247) (lf 486445941139456036) (lf 3244315)) (node (lf 35736342749209) (lf 869299194036617376) (lf 7449960491) (lf 123155503644696)) (node (lf 125905424130181) (lf 53331750363153) (lf 508967238281003056) (lf 125905424130181))) (node (node (lf 3288604689) (lf 11215908654132681310224) (lf 69825498701855) (lf 141304358985967)) (node (lf 119307817394327) (lf 106115288604825) (lf 4353927054535982596134) (lf 3309873)) (node (lf 88521357631641) (lf 179227241021511) (lf 13429788193594314408012) (lf 138549740404776)) (node (lf 15503515811) (lf 1080987069898653840) (lf 1007699) (lf 15503515811)))) (node (node (node (lf 13221568645) (lf 8560118009301034123428) (lf 123709622509769) (lf 974935)) (node (lf 10403094675) (lf 1466419) (lf 53332622835744) (lf 1157564759124345056)) (node (lf 720662262378037388) (lf 4362592303) (lf 62129454243881) (lf 3277139)) (node (lf 6644080675) (lf 876635) (lf 69826572574827) (lf 1867876))) (node (node (lf 92918464454789) (lf 129754184581260) (lf 14967070875) (lf 8523833435)) (node (lf 99516071190675) (lf 32988905898004) (lf 13060772241828668530722) (lf 3211535)) (node (lf 10805829783) (lf 1581121) (lf 132506789388489) (lf 3244399)) (node (lf 10773348927598900822020) (lf 14832738501) (lf 140203907735727) (lf 138553766936676))) (node (node (lf 13758603405) (lf 12819226795) (lf 139103322218701) (lf 1153060609606910172)) (node (lf 14429642899) (lf 1107986675349635222) (lf 128108474425541) (lf 3178789)) (node (lf 35736342732825) (lf 9445602264933327044768) (lf 15906726059) (lf 92369446043676)) (node (lf 125906229436549) (lf 12396716465226405969936) (lf 141303419314385) (lf 125906229436549))) (node (node (lf 14026940557) (lf 12953460911) (lf 12913288357382577635358) (lf 9445881521099734106334)) (node (lf 7969714099905612644488) (lf 549473243426603034) (lf 131407277777063) (lf 3178821)) (node (lf 123705863954585) (lf 15436677319) (lf 139104127639781) (lf 117659824472116)) (node (lf 26940786663461) (lf 14698602707) (lf 679987) (lf 26940786663461))))))
set_option maxRecDepth 524288 in
private def p2449577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c37046cb8e8e1b2a384c7470e111c963a588508d571d2c35547218e961cda38fc74b0e491c063a587008df31d2c37c46bd8e921af238ec7490e751ba63a486e8897f1cc425f47158e6612fa1fec71d07f91b1639083fc8d831c7c1fe43a18e2a0e82032c6c500c91af635e80648d671b0403240058d66001235ac6b500092466177891890df14544374839855a20e2409c2eb1025202e29f880a90670ab441943ed87da01b24abc3330d260d7a4aac5a3096a13da436c62d06f61412361c6c300c91b3e002886d0d9d254e2ec859b0d11254615282a3036a1aba355c6ab0009253e23688fe929b0c3c15b494b807e08724a4c5a30cdd251e1168238928b18ec1878654928702ac4714819810e20624a0c4c5035524fe3058506904b17f426b47ef81be0b72353c005037a1a9c3a486de8e832094171473d85260a04036470f80921fba36bc22d03551ab608680050d5a1b5a37ac3a10b5e1c3c3a5873c8dbb1bd43a086dc927b18c407082dc9277183c3414939878a0f1c11d49378632195a2b0c5610d0607bc49ac60f05b524ce06d8414926318d4329492f87760f142f4492d8b1213b236dc6db00c905c603281710db71af43a486da8c0f16240e884ec883717043404415882a181c20d492b8c5a0dec20d46c38e821b0a494c40709f1249e14881870fdd24960d6823e8fdf0fbc3f749238b1e17a2490c5390b7617aa235c11508d5247e0db82ba923b1114413491b888a241248cc2dd05b6035c41f491783de0b6a48ac31d0b3619ba489c437086a104a1cac3bf07760e52488c331065e01b2408c2951021158631586850d06183c2b082db03e61712487c339067601b2486c0db02091a1e023808c8d0b1a1c301868492170f542ed49098a7e1392442c0451109241e2f982b8920b18d432b48fb898223ea481c04b0449240642c82b891ff18d433848fd8e921a9c00247038e8e1c0a35cc7470d7123ee31385bb0a092076175881c91f3106420d83ff092123de31d88f588a2195a479c2f105951c5e38b83a091e306dc293820c91df0a8418382b891b302cc46c48ed87ae0e1a40bc2df05ba098c40b48eb8c760c2c32b48e985b208441634827861e209a473c60305b5239625d84bd0fa5237601788dc91c70c3c3f148e1806e237e1ea838891bb078410548db86e613e2378c28f04fe01b213bc2770de2019246cc30d05711afe35f806491af12d427a48d58c8e1e9a469c1b710e105260a4811291a3017c11e48cf86121fda466c5971135232e17382c2919307cc16d48c782ce0d22462c3bd0776199a461c1d505e20b0a460c1db059122fe1e184ea917b076c16148bb8a66139a45cc3d5094122de06f82de91670c2445948b58c1e0b0a388c711074122ce0af8344916312d426a414581b61062051c0a3028922be06d82dc915b0c7416d48ab82c222a601b80f0914f14dc27348a580be04a2451c26706ad228607a821c913f165c333489d83da0b6a389c7290d630e8435887129137017c11f489984ba069c1174145828a044a44bc03701d922561b684e8912717d426b47f383ae088c27384e90782007c1b7417f82fe1fca448c52f07aa0e1a447c0db05bd2236260862d06f614d4285488b8c4618d44254889831a0a5417b835e910f15b432a488583ae088a441c1431103021c03646c9800a02e435387490d9121fe2bd85e290fb035c036487b82a20d12142c28500d921e62dd81f30a0d20a6323882890ef0a6c143806c90eb0fbc036470d810e096c03646a98d521c341d0487381b60dec20c487185420c1c15b486f896a135a436c74b0d5521ae13a83db0bb521a61c0853d06f9219e31a865490cb199c331857b0b16211233ac149087e1242339c6750bde19ca431c64105f921862f985f90ce1217e3d1885d8d2e1e72406c6971019216e2d4866c90b317e432b48578b46175242ac60b0cc9214e31882dc90a31c3c1d0484f8c560b72426c4850c521a0a15ec2a1061a0af2425c4730ce12126318877e908f1924422c64b0751210e19a833700d9210611281a1044d20fe0f7806c907b0714111483b8982139241cc1c7059120de0ed88358b26139a419c1c7058520c62c284e6905f0a342c685ec905b0f041df865e905707cc11148298b761a02413c63b0cad20962818688904707b415882de90430ccc3158680903f12d428a84d8903b07bc40ac815065e206e30482e09033096440bc14100d9205619782d890270a0c0f7822490230a0c03641c383860b0a407c2ad058520362c686609017162414883eb0d3a17b2404c629082d1b56367874b0da9201e1578805817e0b12401c5930cc11bae3a586ea9003183c33247ff80ca0e8435f874b0e1d1ff632386608ff7130429b85068ff311cc24e47f782be0d223fac589052608fc03f85ec8fe7063c03647f1888a194a363c70b0d6f019435b86c68fdf016404647ed85220d723f5c181032601b23f4c1ad056d1f9e2c481db09cd1f960db82b68fc70a8415c47e1847e08ec0d1822e8fbf05b41a247dd87e212b23edc7350aed1f660b383448faf001403286ab0e961afa357c0050d5b1abc35647d585420ada3e9c00507421ab43a387108fa318ec32a47cf8c760c2c32a47cd80ca09e4378c6bd0e921bc23e5c1cd05851f260c4817b00d91f1e0e181d300191f1629d81f304491f0e224846f0939) (ReplayFast.packedGroup 6 0x3b6452879e81cf0c443c5863b0ada039c3ce86950f4e186c42280ed0271080e18e82e505560d5c49e86f082eb1c4c22a41398c3626bc3c58139040623840ba420381d603c4065803100661afc37586ab05ca0aac11482a9012e0334182879b063a214a076c4b70b3e156417c866e81cf15b43c585cd0c761944249869f12f2194c226844701da039c0ac84990ffe09ac2ed40ed908a25e4334878b134212dc0dc84d501ce056424c85d50bb6134c2ab89cf0406019415480ed0df6025c19640e781d6032c073484f8666213a4b7c037070d25b6165823306ad25862b8865291c309cc03c85da914b0b9415588bc908b12e44ee47dd8b9a194419f86a50d42124c334809c837f130429a84e6813b0ad41858271067e173431d88871382233c1a4879f0eca05a44dc86550cae1acc35f85650ae215a43708725055610b4218809d03b60b244b780c10192130c0068199045a06fc0d581e113a51c7e04d87708e370c741a2409b81361e92322c361134a0d6a2d0c1690d6513c624287dd121e1a121eec031037208320f1c20d0336082a09cc61b027106c60f5820a821716842eb40e78c560aac172833305b90276322839f073a09c44bb8205041a00c401981b10bb20f7438d87190d7a0c7c0f1834713961abc07382a9021602720d8c25100ca1acc3a185b30c3a13c40f2860105521aba04dc75312ba026c29485310a4614b43cf87930f421e8c2c284c113362654422866481371c7c3d381b10efa026c3d1885f0d321e2c1bbc323060e1f7a04dc77d0f4e0a8404d83770f161a6c3ce86650c16192432583a9114a0aec0d681b70f3e238427548a5815602cc452876486ef0c8c160c271060e0d0a04dc7a70c3626bc2e682a10aca164c2cb85830f3e0ea40db809b085a0aec26b878b015a02d425c869b0d5e1e744d8897f04e61aca0d8c71f0f4e0ad41bb86650c92192c1d481b10f46217c34c878b064605b445983470eca099c02f889b02520764160896c836306c43d348e186c60dac470879283631994324864b07520eac301860f0c1625843c5869b0f3a06c43cf81db09d60b0c1e18351047d06c630d89af0c8206c44cf89a104ce09cc4bd8671139b0c741728356933f26bc320899f040a08340f0803312f619c417288ac92c3173419f832312de1d940af896092df0ea402f8129024a03040648113001a01ac033829d13a90dde1bb85930f3d0dde38f87a70c36159415a858d0b2e160c3d189af01361e2c34d879d13620ea4216897f04e61afc35b86eb0362268426b84db0e2e17f425c83b307a608a424d85d5094219ac4b78862836306b44ed409b8c3626bc320833f064609c44d386a3068e26d433885db133e124c0ab86bd0e32026c4bb84db075a0f7204dc6c30e5a1afc37586b30dca1c2432081b903621abc0f582290552082c182803701ce042c04d8377081a11f238fc6470d1e1a34345878b0f3a1e8c13889e102da27341848961063a0c7c332862b0aca165c2c1886b0bb6175c35f83d30b361c7c344846d093a115c21683a893cb161432f49e38066057407847bd8b1a1ef24f0c27113bf05b41a449dd8362135a4edc2ab05ca0b0a4ecc13701d525fe2ed897f07b61afa4ebc3090fb127560e3889b0751274e10280130415274606080c90019273e35586af0d7e168438849cd8642056c4b049cb841a03a41a349c9849219ba4e3c0370411271615582e50589270e15582c893830c840ab89608f7b164c3de43df8d7a1b0c38c872d07be11fc24f44d384d617642ed825109a608124dfc26b006e0f5410582510bb10cb61968304937b055c4ddc321068926e6134831f068526de2c98664827319044d9813901d526d61378169068d01f60b5807c8d9f1b3c068499d89e2082a09cc641027226724d9c12d025e19c20bac6db02e901f6019827307b601f24d8c64108ee26724bfc5db0bae0f4c4bf49af8c820ca42d3866e90ab215427549ad83b20b2a4d5c56f0e2126a61918670934f0c8c4c349a5866221da4d1c5a30c4219b24d0c567096e135a1a5c2df06960b8a4cfc59f0ace175a4cec32b0ce124261b5890893370dac29a84e49333069c171499780d6019c14e49958c9215fc33248b3864622ca4c9c36106b60cc437848f1806e23c24c8c3710b3614124c7c325064e1aca28cc4b50a32135a4c6c6410646212a4c5c0cb01d92626320884a930f19044a4498584b617124c1c323068526061eb83cf12f525fe2cf872492fb0dc41c1484b8c46212a4a4c621129125ee23884770ffd25e6019816b01e125de01b852f041925d6018820892e7165c4b8c583075125be0b0815902d60c6c37c86be92db1df4419800d12d70abc06082c492d30f4c3ff4967882e0ffc1d44965800a1bbc11449638c22104a4b0c271068d257e01b889092bb198c33386490c96165c1d4495b8e5a11f24acc6c706f10f0627484e707820dba47ec6270b821412428c26d0ad21ffa3a5c2890e930bdc1ab4747882a105c316837e8e7701241f7808c8e6f0a8c15286ae8e6700fc04646c188e211cc38b86b10d821ad4398c4b90c01142628486050a191cbe47e86af0dbe1c442b981bc8dfb00a41b746b58dfa1ad2373c6fd0dcd1b6637e86d88da71bf436946cd8dfa1b3235dc6fd0d750e8639783a080cb1cbc03240058e5e00121fec74707f91b963a386e48dc3)) (q (ReplayFast.packedGroup 6 0x28d250ac44b1429280618c82bf056e02bc05b85f90546216435786550896114c5004a37889211c424d48cf8c5e233a51ac5c3066a1a02415c2ef105528ce083813f020528c637286b2848b092412284f6945f0b7c30a880890531a2c3138828945306cc0dd8737145128b605782b8945706cc3574a29857202bc3554a278c8e1a2c3314a258a6620ea04ec533013908de11f82370afa08ba49dc18702f201b2490c4c10b12074427348759242287c43a407580e601d42ed470d866618ac1ad835912761c32511c01506d123ee29988fa94431214348867e943f16ec313867f029e1a0250ec28d0bc9286e0cd82b690a309d42b88850943305ac0774a17888e285631c86569427195c32a83b7088e1c42508c31d02a20d5a507c26f02de0d22506c15101f911be23a846f0ffd282e15f82b7141302d439b4a078d7e1acc3558737015a0ae2502c825056d24ee09f81431275280e0c3817913e724444f94a018ad61c42293c527036e08124ffc369071127ee28f89fa8b4f09b442887ff0c6e19522cfc5a70b3e1ffa4a8c2bf12a20ae24fec01b004e088a2afc1cf00b608fc11b855f045d27e60f084fa87b300d41ec89f893f716942ec49f98a3a0dcc1c349558a2625524fbc4450cad27d62fa8652927724ec16e49f38de20d624f8c3d5093d27be189834493db25242fa84f491f3105420c88f90c2a053c49e49cd939a13924f4c63d13d126ae2b389aa93d7168c4a486730c7a25ea4f4c63f0ffd279e017838693bb17ec27a49698c7e19b22e5c3db12d1096e2f685e304b6172a4e7c0b3115514660db8518939b00ac1b749cb86e613d24e1c3d50a5e17624c8c16d068d25de3258662924f07240ee800c9247130428548318a8220c2470c15b06891c26383837487970f8c1e5429983760aea142c299050903b60da80ec8d8f0dd4384871087db13dc27a81e70d8e0dd2058c4ab096212241f64031806202c407848cf85da2444405c2db05ba07e443e47f785560ba416f4739879a179a389c2b1019f0acc00640cd819e03343eb43e985260fa449146d98c4611cc33646b58c4610244c8866c8aa7076c49644f1898a1f9a269c2fd05fe154408686d90e2d115606082c887bf09c43fb40998aa61802002c0990a5a14c4294871f08aa1d4c3be879f0f261e8c002879d1016249a002c30f054218ec1ef87a70c36241415c8447000a02b405a82b70caa06bc2a6854f0d690f7e470878b0c760c3c150869307bd115604c832d8a5a148c29485110f3e1e8c04e87a0860302ac4e2409d89821f9a04cc753013a1c7c31d809906021df4150830f065a1e8c1efc00507be1952196c30f0c760cb40024301924e1df204ec09d0ea504ae190812b0689027604c830101390f7e31d855105fa0c743f6430185ca264a04ec0990e3e1e2c04e878b06161e8c4de86fb137218ec32a8657056a0c043cf878b137a1bec4dc80650e7215941db857503b60e7c2a6854f09a60f7c055871287bf1e8c37d89bd13721b0c39483df0f3a1154278815f119e03c4100803709ee1e4c398c1bf0f410f7e0b6834901e2080401b879307be06fc30f84f70f410c0603286ef0d661b2c1db830b0c7615ac3ff844b088e10c4219879d09e20a9c1148301060617f415480bb0032005c26c42a7854e1cc2180c22906020c0c15486af006225dc1ee44f18c36187c30e87a70f3613c43d0409d84e20c2c4f08983013927061288249040904ae09582fe8deb092437a49a5896e13524cfc5fb09f1042e135810a933316dc326867e932b1c4425c86ae89e316ec2784977868203c24b6c1090245092e13483250685080e12987fe81331d4c38f80990efa080c002c30f054218ec47182b7104e195405680b5035e0edc00286af0dde1c44219830305fe092c11449278f16238618782a1137226f437d88e3056e1afc05680b501cd080e18782a10c760e7c101878b065a1e8c34e86930f3a1e9c30d886711c60adc2a6854f015a02d40d786b58cda180435a84730d89080e187863b04061e7447087a30d221e9c269854d10cd238618788538c760cb62b4865484070a840b682b9069202b405a826f04d226f415b80ed8d7e039e0d786aa81331c7c31d80e70f46214c34e86930f3a1e9c30d809901da195c1db8451088e1d94470863b0a9a080a076c7a30c760c443b282910406273433880ed065a25e2076c7a3052215343b28565124e25ec2b980ec924f09441248205035a08fc17280590b55080e336866f08e6080c3cd40998c361e8c31d86550ca60c4422684470eca0264470c717065a0a444d889790d6e0ca4338849501e200bc01b8793124e0b942d5c91106ad02663b28099065b02ac19681288133186c2d589b1067e25e403286bd0d7e1bdc37f827b01da211425b84d507ba1aac1b382a9112e026430048538c761e2c18589b9137a1bec32a86570d6e0edc4298717088e10bc3ce86910f4e186c19188fe90a71e2c185863b0caa159432b854d0ad6134c3cf81db0f4e1a443ce845102da1d941a4834504ce0c744e182390156030406482ab0c5603ac00680cb13311f762ba83a10e711c4e0ed89c28b570ca42d5866e8df709bc0b4834889a7186c191866e81cf1c7c3ee878b01ce18ec32a856d01d9039e3c583110eca039c05581290eca02ac196c05905ca24444b6413984ce175a073c78b01ce) (ReplayFast.packedGroup 6 0x25620e2c5f1038923c62dd8a2081631dc4058878a8e73161433040b18e722c1405888f1062a2c343d18af112551f963f2879e95e31214348861d0f4216ec51086850c9a193c48783e9075124ae30f861d0be624ac5784b0d862a17bc3d1869107d62c2c242841f13ee129a578c7e50f5523c60588739160a23c43d2861d0c32191c585848515e12c2e30f879a95e319fc3d08ae38b761e8a495c37d0f5a23ec3d748f18d1a1a443e040b18c3a17cc138852d01620c54523834905721bec15b812d01d206bc160c20b049e07aa058c2710c3e1ce458280b1125623c4323868d0f36213418e82c091e31efc478879892571e943468aee81632b8c30f861d0e722c144958af10f361a34323884d083e124c19c8765160202c2578c5f30f7e0c1c3f2492b8f4a1e8434686470f36121420f884d12560b544464a8d8b7614e42f147398e721e724f0c31505711ce63c58771161a1ce454687a48e7305b430f861d160a0c1c4f08af10f4223ec2dd853316160dc43c98531006e0d2413385890e720e1a586cb05161a2c3e469879e961b19440b6830715ce1e8c3458aee96171e6c3d1837b11f52c263cd876506f6119422e84c7075128265048a2b14d12c1e298852d0f2d2c1630d87a69607243c3418681091a1f262df806c8e1b1c3441040b18f9202c2580c79d08c61d9257fc31d0d052a363b88a8d0f3d2bf609b80ee95f713040e884e895f3091c5034ae9835a2ba257bc1e115eb0c7416c4af38b76141a578c5cd13c12bbe3d28aed8c8e200a575c46d13e127863b889e10f452ba62b284e695cf09c41a44ae58bde23d24b8c45d12e110e608f81290872044a0e2c1b70ada135a041c537098207143f98082810b02140458224887b10f430b42bb81560aea48fc30f110d0d4e1a9834f05b91b562f9891e821b00941e4836e81a3025c08686d501a12b8e18983de8f7b1ef42c487c095c326dc3cf4adf8b261eaa1d7c49d075e127a56ec323060e0d1256dc1b3140d2b660b78ad784ea0d2256ac64105fd2b4e06582d895a30bfc1a1812b0cae10cc2d34acf8c0212f40de4a898ae22a22566c0c900b6049a565c57108a61962564c24f04092a960b0849c94632a9415f41eb946207aa563c0c515712b160a88ac383fa0012560c0cb081d2afe06982de95730aac55c48af8c6222ba55ec4630ccd1f6618987d895770c743ef4ab985d20b12425c47310962846508849c956f119422e83a8956b05441a34ab3818a0b2a558c26706852abe3b88aad8a521e7a103c2510492081a555c6230efd2aa62b684da878b19841e28662900320041644aa78bde1952476c03511d92a9605b87369547164c3258664954318fc238866d0b9e126a54fc35300092a760d682ca8fab06b43ea4a538c1e294a54dc5eb077a179254cc67104a619b254bc03301dd2a561b0835b0536210a549c14702252a462bd86608e5f06dc3974a8f81220342368c6c30da20342505c31514152a360db8a09036e0c542fc82b6951715cc544c44d0cb1282618a82bf056e28245344a87836a06bc3574a8585da0b72541c485084212aa36dc6db02e52a062df85e494ff14942ec4a1985ee011c07e49bf80662862439c63110e5169e13a85a692430c4c46348858a5e26fa1fbc1d707ed157e2998920801300242af409b83fa026a3f9c8850fe521ce2118872809f0bac02748f7862223da4fdc26b13f5236615088d892970a2c4a548138c12204a52dc54314b5295e2a18a5694a71a4c5294a5f8c56297a510c6291441051631881449177130445d4455855e11524cdc4c1133524262c38908916f18c445b4a6b8c6229aa512c585144923f634c8864898f131c47e4a7d86860d2418f816f0d6529ee0d381fa94f3031c0e9c1d3058d29de2c1866081cf0ae415b80b701cd29d61b281bb09b127762c186668a3b14741b989dd0819181630284e687ef150c1b68a5b07ee13b2539c1f30c5e248a526c295149929c62c9823e9297073c4a546c788e611c436348858a862212491c537124524f618e898890271854169841c809f204c0f78283009e007410f404f80d2013c4094223922224f403640838106013c1114a6f88ca199a536c615082522fe28e85a3117d29ae20080df08390f5e1eb816f0941236e1eb849e8a2f145c25a88da94d329045094a6787ae0e220a5c2df02960b6a532c2b301c5298e15780c1058d29860b084510941297e0f7833905b5297610f801d044900fe145803f039e089a44ec2b11139267e4cf840c94b701141b6839694b3188419285ad0cdd295e0228a5583ae089a1fbc3bd07ed0ab631a894883870ab40e14a53866a16fc34045138ada12d428984d692ab18844aa4a518566244403680dd05b9293e0268226949b012c11347d782de0d0417e819d04861f5a49bc63508a224da525c2b103ee0b7a028c0510209006e080801b0209020e10f8083044529260598752916f0acc45b41c583ae0714006438d871a0df2523c315103709c41a142d990360b6245fc3730c4611cc27a85f50cd91436316853d06f614320d5c25f04c606aa1e4c3c9117d203e0e5880e948b0abc1798804928f15f44a34a43836e0a9405682ba948318dc2b5865488931124238849c947f0f5424d4995896e265251ec0b3120d0b8617b82950506244403680d705c128ee2288a39863202cc4804a358c4e))) (q (q (ReplayFast.packedGroup 6 0x17cc3ce87a50f260ae415b8ae50caa195c0da81af0d92111c226809304060e5c3ee420395ce206c56c87ad10a6056c10141bf82fe0c1c00287570eb6001426085ef0be62084299812b1372195432b87590ad215c42238ad90ffd05fe42684c1099e2c143288307161600742f9861902fe108c1fa82b7035a06fc3de88bb0f4506fe2f982b7035a187c30e8ae7103604b43ce879315b2164c1ea87ad09d6094c1b18959070505fe183801d0be60adc0d68593037e10aa00ec78b131605fc404801c90330c7440d48098c322c14585848501b6202420a86150c1a23c43a0831d0f4a291c3d1417f803a262c58286190c8e1a3440c84850cfe17042e180db090a1a340bf8a8308be259a40cc01d060e187c44688190f552236582868d15d9007600e878a903306dc40c401d803a213618384c78be61f921facb070d162132160c1e305810e2e345838a803b1e2c4c58b050c3e18742f98b0b0f3a0c1c1fa87a501b61304582861f0c3a17cc00e8793098e208429987a287eb036c3ce8647003a1e4c26383f50f45131e13882b9069202ac0a8815b02de206c4e180ff04a600bc4ac8890803b0dec4398535111a131c0fb801c87eb16ec345858507e9262e0028752902b0bb448f81f91029071615981c492db011c48846f585de07cc37a871305bd258e17781f305b124fe0f982e08837193420d493b83e60b84112448b8c9e122c344493583ba13aa48fc18d02fa01b2483c53b14390fd62608533144a21b42f185e5105a022c1fa483583a220d244dc18300d921a60f987f300da184c387c5c310d10a4e14981830e1d213632385bb0a661614581883d8bc6022c2f2438b91f61614512837d07162a3240cc5f3056d202e0fb850a8fe7243c48c419583da20f202bc1d700ae00b2034c069032900f6061803d020d1fae487880a8faf056c3eb47e9809201b23d6c27113851bd602082ef03e60b6416f870713fa206407e43858a6e1fca058c0410036040c40c8027043900262a686f4800b1864002800901622c1434a83850f5a121419982eb0d061a14307864d0fd50e160588009160a1a5400280e50c321fa424283848fd31a5430c87e88fd7297c11185c50fd60a544ab47e983e60ccc175838505b20b6c2448a64870b07cc19982eb126a1a0a058c0b1067718743d040b182620cec582878b000a07cc00486191616121442687e90b761e94058800503e6186449183710f46001429b85f30f2614ac15c82b7154e06b42b284ed06c60e141c180e90ba60d223f4c619000a002458587fb0fd21e94058c79f0bde02c23f4c53b0fd121a628788690a0d142644387af0a7616ec28447e9927e288219dcb050fd20c7419d83390262002424985ef0be601b415c80ab01662c043b282ff031225b2426c41f0a7a0dec4b1850a8fd3187c004868d0c8e21343cd40098c3a00243d046d58d1e191c38640098daa0024582800501ca18640f9833305d60b6c30782b315e21fa430f85ef0f4a1e6c3d1889b110e020c3cf47e98c3200140f98b0500120ccc17582db0c1e0b6436a85f30d1e28d4341814d102201b41af80810fd2087236ac009160a001430c81f306660bac16d860f0e1a1a3c1bc467b861e1ec21bcc30f0f4900263ce861d0f4204c430f8b05000a17bc30c81f300121e2c0b687a50f36226c3c98379016a02b436a879f0a6e1304491850706e216ec3d1867b07aa0d240e8826713ce088244dc88d0a1a1e7c2dd80b08013002418e81310fbe1e2a004cb05105204c4004878a8cf71e8c30f879b0a4a14ac3cf888d0f2500260b687a3000a2c1433d8793001228f43b2467b82da2c1432385ef0be622e422282b906922b8405a827504da04ac56d82b68013045430f879b03e6191c30c853d06f61434584850b0cc6170c264867b14d60d240068267001122163c583150f491d8e183830d0ec504c6183878a81a304c406848758afe13aa3d6c61d0c3e1eb2410c5ef0be60adc57486548e0f07cc52e87128dab0c5450443e78a7616ec30f87b103e6191c34588290a12287c19c837d050a21d21cbc55106050de618a8906838b100430b40058ee20e5c48e80048163221c3d1400581622c1419980b1038a2c1434a8379072e03942f7861d1616121434280050f42247c0e280b1160a1a54585848515c61a12002c7bb0b8600121bcc0b1160a0ccc1cb891d016207145828b0b06f2193c326860f0c3a186434a84850d0a1e841d485c307ce1fac25640058fd600121bcc0b1038a0de458244e9931610721cbc1c501620e5c58243e787ce0ef41dc806d1076038427f82e2872f0de432387a486f31a5458583331099071605880e5160a0714323864d0c9e1e743d283a914761d9418785ef0be60adc1cb8655035a05e42b286f11135071658280b10f3a07143b28a3b01661e9436a868f10061e7a0e2c0b10c3a1e8457887a30a5a17c41bc879f036e071426b87a50aca1a3c3338a6f104211742e083a886f302c430e87a115e21e8c296861f0f3603942f78619099e2c443d284e90f2600dc1ea888512be0e2405a83790e0e1c041b483b5089a194a274c88d03f224ec1cbc91d000900761bd853509820ffc200800d07520db44cd83bd09d200741cb4b1186661a3c586c8210d060f142e0848b075124ae30f8af10f5d2216442892b12bd2bc634985bb104124ae4bc88a902b2) (ReplayFast.packedGroup 6 0x13241c083990f061eec3b480f30f550e6602682ef0a8606541cd839906da003438980d3020a022440b44c981be1e7c177804d01b6041403482ef009a036c08282dd05b2185438981ef082e220c52b40578346037c3c0805702fe1e0a040c2ef01b6020441184c880af0bbc02687c30a860654006878f01860e0451980568f87034c05e81028f1f142404041778a420dcc0bb478181be068c177837f075e1dce0bf87728d97130c2b14177958205da05cc6cb01710ebe06d88f8834717741d7878103461e3a1f3c13708150ebe3c587c307ce0eba3e1cab9075d0f9e17483e68f73202c40a470d836e1f72040c63101b623e404081030e1a0dfa079c31301e51c360218712810318c406d81030202020440b43af8efa04c438640f382ce11cc1a487d7068a127c1d787c301e51ed603d849e881b12d428a84f881bf037c3d343fb87f60244206433d8382050610e827d051601b2034c14100d20cf23d4c309060e1d823bac04101f609f40e785fb83de08721fbc7c70585037e06f879c80af0db402b83f7050a295a204c6ab0dc607a207cc7c70595037e06f80f9072f0bbc55c81c3105505de20485f70bf619c457b84f881bf037c3c540fb8082030c0c180fd02ee01b206fc0df01b60e5c23987a881bf037c21180fa81e70c9403d89e910b61ffa06fc775072e11cc23680f306fe03e406f87a98efe05fe150830705720adc00b830705420c8c32082ff15ba05fc1a140df85de18c420e88230c2a142406f47758efa1d9e3d487648307011c0c180fc8dab05dc44d4675815628322f9c83f05b117be5068344872f19044d440df81b618c417782df072e037c0f6884c81f303e42eec2e915720f9e05f80c7059b20cc00642638b1206a639e823e81f31e2c07c80f303521e043dc87b50eea1edc18a863514b2202211ac343068a09bc36d41f5926e1e920d4c77d01f21e9c442870c81f31e2c07c883483471dd40d181a881f303e43d341ab83ea08ac4a040f981f2036c07d40f981f220d20d4c767034f0c4c4058815049620820d1c77501ca04540d141a580e21b6a0d1c64105420c1c56e89b902561b6c1918077068503e63d380f901f726343cd40f981e618c4211837f01f203ec3078615056210741f381a305b207ec035849108ba1b520d1c46d063a048e320867081f70f9c31880f905be03cc16e826303f606a40d08a7b08460dfc19e814f083a18340d140f981e6108c1bf863101f203ec091861505660ac420e83e70cea224408f412387ce223407d80f901e6108c1bf8631034a048c17181a1034e06a40d141a58c1a19240d241a38c2e0ffc4b986650cc208e455b86a30bba158a091c0df0c620c7416688690bde068c0d5833d029e051c20e81230c221b5a0d5c25f04b206ac11c86110aba069620e86750245068e0d281a3046a199455b85f30ac5223644683e787ce1d92451c3bf0cc9223607c80f308460dfc06f80fb01f218c4446889180b60032446c86908720b8c03581fa90d310e40a3811e8eaf0c5c47a40f38eae21a40798ab890d30ba430c8ab9105702fc063800c8eaf1e2c3be8757060e20ac434842690570bbc0f9862f009a14f44158225035a099c15b8343053e22b2434c2ef03e618bc06d88b712c60b7c30c831d053e0d1415c81510156213607e8041001905960b288da8eaf1e2c3ab88358f021ee43ba830704962026404876710162054410c82106920d14137898e9043054c0b186b2902b2a1c3de480b854a28b2404c7b90eea092c0728115054219041918add02560d0c03b86da8faf0c9c47047bd94620ada3d4c16715b916161df85848dab1b54331470d8e1a1dc23abc7a70eae1df23b9c98d0efd1d5e3b883070e1b0a84320832315ba21c447782ff068606d40bf46d58cca1634351467b8922107230cc62f149517ce2cd86410cdd17be00586490c962a4c0914585944a16141b7802b11750e5e07b83968a1302f4264c0c300190f9e19189d682472adc09143978306205a06fc40101be02a433a8a6a867713244054203800a2aac3c44005800a0cea00ec0ab11dd00160028b050c320f9c0f98b0b090a262c06d82ef084228ba002c3e703e6001430c898b01b60bbc4b188b705be0ac4386400584060074582861f000a17bc30c87550f621dcc17781f3072e0ccc16d867b0c1e0e1449588870f550e5e30f801d0ee607cc10187b1000a1d5458285ef0c321e3418a86d506fa248c28487aa84072c144c581bf13162c1430c820301b60e5c1f382ef03e622dc16f82b10be51c3617781f3160a17ce00685f19296243a1c2c61303e60e14389439793160e5c10143e7803a1dc21cbc01d01b6258c3b842039316194400e8b050c3e17c42f785f30f1a1ea43b983e70f5e0e5c18e830707ea1eac29286d504061e5236ac04d0a7a20ac263c1ad10e10fd6260853710690e5e30f801d0ee607cc1778b050c32258c44e80d301ae00344a5886884070ae417f8343068a0adc53a817f81261f5a00ec98b003a2c1430c833305da05fc58580db150a0b6440a860f0c2a07845788873160e17cc15c80ab01fa00bc451820a82ff05fc1bc41bf85da1b520bfc17f160a007434786470c320ccc586417f960a007434786470c3e00143aa82ed0e190076002801d161605fc210875282ff1e2c18384c702fe0c1c585801d037e108c26780050bde)) (q (ReplayFast.packedGroup 6 0x283c076401385720a8c15f816d01d603c41a28349026e01cc0098af892830bcc4a0494d8c72111c329415d82ba2a5a04dc651013523d61b0835b06622042464c2e505560b0c522888290130bbc15881ed11ea1fca193c2ef01a60acc0c187f2849f0a844a6420d8af2161c1d441a586860814106812d049e06920afc15f0166232415c8349064e0c9415182bf101203c24f7c87b141527b634c8660938327043378247159127660b58033094201ec10649d7815a23c24e4c30f114f18ec1508005104e290432a83b702ea1344431c4310c01202e26088a689e7150c2794149887e05223c1c00505421e0a2abc53b0e0e223206ac40101aa1062028c01b00a10bfe4e4801710c60bfc3378557033a024c4b245a590a6285456587ff0b4e235a27dc0050c3e1dfa105c5a503ce13ea01ac03504e6082a3c8c80b0f21213631b884c87df0fbc2f5498d86460c2c004c6350c3623fc337834310ce1744004440f88e6103a4c5c12d03490cae32a8657076e26343ee413586560bfc09a86708b3b16744c549d3942a0d0c1a281530b4d06a62928aa8827b06a402d8acd027a04a24e6c005054218ec43888e311ee19540dd81b30d92134441a49c986520bf4126866e90f3189c57948698cda19cc12389e88e1f150443441f18c5614ec43c41df83e21c3a0e5c1df039600320e9c2ab05ce074a221c64f088526ee185863b15a126b630f83730a4213e24b8c2ab05ca0b6a4acc12d15f920d604a86008b03160441a47ef85661fba44dc56d0f3d22163888639142521ee0dd8a2a8fc31f8402c806c90eb27d426b40858b7614ec14280850bd520b6315806d121e170c340480d8d66259c3e6475f8f961d7a3ebc87b15851ede4fb8ac2878b198c1e289710cc11ed6416859110751dae1ed84a08dbb20841d4465b8ed611843db45a1825a27620adc0c902b513b606481df059113662b98658872f265426c4045808a00b20d4c05b03b206a2125c151115105ce1e18874825f2734273412386d613b2087c33f0ea6043c3b883970efa04c40978765135a05cc231849302461e8c42f8864824704bc4d683230926186c1a1826d024505ce0878771025e1d943a9833f02e622143da41738f4a18d4087812f064626b4249824b0c3605ca087c33f021e1684098877c8b4304bc3b28ac70ea5043e087812f0eca0c8c4d68493068609c43d1885f12b1043e30d89ad025e0c8c24987a50c6a043a097c753064604bc18487710f3e0e5c3be87d70c360d0c1a2816302a6196a1d7c0d30019092e30d889a825f1e7c19189ad04961e9409784930f46217c40685a1108d092e1d78635062e19545208345049628542b981530ffd05ce3378343068a092403b89b304f21b740b949ad8c3619a419f80570ea51da615582e9115d1c660af8768812f025c07544ed8b0e13b2004c867120a0edc217800887c31af438c83e092cf0c544b3498d8a9a262e25d84f492d702cc477496794162a1c056895084df09bc46b433b898214cc45d84e5067600ae015800c92b3163455e42c7818e077c163410f8616043a38fcab50e3d04be13883090685048e0918345068601dc09747d786261f5a49dc62f1275189631786248fe718ac3f947418c561d0249dc2eb127525060fe8a9e81bf188406f47c78c421f1a37ac62b1605189629b86f48a3b189428e493f8c5e24fa3f5c62f0fd524e63498a9481bb0acc06e45178c4a145a497c2f514f124ae29b8afa9247117455148f9831a2862245c6290915106e313841a867718bc19d48f5808e0872478c2a505712386296820a81c3038403648db84ea235e0b183489193057c4f748ad897a180244dc6350cde226c32a410f821e19c2447c631111d227e27385950b020ea23ebc343068a09d413687d68b43117c44f412f825e1b6a0f1c1570b4106c60f181b0913717441a1423580b60482087c24b068a04bc11a40dd81ba043c05448918c6a19ba335c1770a420dcc33584fa911b18bc464488383b2071c006411d823a117455b8973045a08f243ac02506dd098e0ee826290d316242f6485b806e14c4106484d8ad6194a130c939078e24bc13087e0907f0aac17382c48f970aac17387ca8cb719044e487cc8137196c04d458b8b16199a405c80b0f1520de12784f68b0b27942c28a24906b130c273482188ca20562cb8664901705fc3ce480980e6004c50348058c7e11c4338439987660e623ebc1530f751f1e2d189ec8f870abc05f82c68f7b130c43a47bb8d7e1acc51487bc8f6b03e43be45598b5215623c7c51511ad1e0e320860081f30bd4062896b01f11e060e886048ee711cc51f4769862e0d12279c36d09d9037e2d180de8993167c4f4866e881b031c4d6403993a600e21fbc60914d90ebe1378163068d0e6e29a84c1106d0e661db84da838701e436d41a380ee1ed20adc1d90591015e02b87a681e713cc2ec40ed937203b2040c15b1375015e0d1808100ae0aac177880500820bbc0e1800c81bf13dc2fa89a28103037c0d182ef00ae020415583f6810302fc069810280d307b419e40578f3a1e2c06f81a300ae1dcc0f9862f05de036c45b8963104602c4006405780ae18c43b940578ee6068c177808101b6037c3c0804d020a01a40f08057075e0dc420687a080d301a416c408183461e0402682ef01be1f0c040877280af068c06f80570f02) (q (ReplayFast.packedGroup 6 0x26c0a8879311521d4a220c8470c16164427583bf11aa139c014800d116a199c4a081fd0792192c307878b064608fc13385e108820d0c18487648d4711943b244a991b21d4a0bec17d145d120e24184a8898b0ea44ea805f132e044c092443d838e251c4ea443b887610f2115c119047e08ac11e4441898a265c220825707520f24468822b0249095e36b822d04ae08f402c829c88831104089422b932e021c115469f82a21eda115c22b00d91a76210893283ab07543e1445188a2228234dc64915211a5e22f86668d2b0fac2f64691890a24ca346c06d10ee16f42f5466b884a06442584317862e274a311c6210cd505de31081768a3b188428e41358c8204d2042c0670109155e17b87c48a5f0bdc2ab417d85da05f20a9c30902a5082e28f820a806b14bc01a440f8c46103a06ac42301a9167e176859e8cb30bac47a46078a82181a02bc69900ad124e249869e884f124c213442b892610aa0cbc493032d11a6249846888cf124c23345b189261a8a2d3c4930d490fce24983f28923124c248448f8926123a257c4af0f3912a6254879c895b12b43ce44ab89561e72253c4a70f3912c6258879c831f063c3ce419383261e720bdc17b0f3906060c0879c88b7116c3ce445988b21e720c8c1910f391086210879c883f107c3ce4425884a1e72252c4a50f390fc61f8879c8947128c3ce43eb87d61e72243c4870f391226244879c8907120c3ce448189021e72242c4850f390f961f2879c88c311843ce445f88be1e72285c6910f3906260c4879c88c7118c3ce44fd8d3a1e7223fc68d0f390d0634a879c8317062c3ce42798d361e72123c5b510fd015e345869700ad066e2c8899a80c318b41bd850a807714c44b7401382da0c541a480130cb2195c250872f0c720ec42e987dc802705b40028315002602d44eb83490fbe091c22684470076221435883a10fa62394505872d0dee1d0c0cd82790b62018403981a309fa03bc203847e80770c5456c8447089a05b41a487df002622141a085a7016a1ae401d8958879f111c226831513ae152c43886cf12890dde1e7844d0941015e3c887a70f3a0ddc3ce800500ae05fc3ae46cf92ae1f7213dc3e31449018e07786cf00c601844ac834504f529e60db824e94e70c2c5064a6d85e61032421c6931085228618886568f8b247c0f788a11039155e2ab87c4914f229c4384a4f8a8a293a52ec2b3157d28264e48870927302cc18b82b90bf2282432a48958a862252421c93906b2063442148f98daa03f2474c2ab05d2207447c891f122223a407e4a558a7a013449d48798a66130443c4a538c4e16ec340496d8982185a028c0d700a105f64b6817d10ed03561bd80d4858f0ba415582c6949716ec33f4a45836e28fe150830d056d28f625a800502a61eec18f8245068528de2cd819b033e13da0a9c32102a60d1251ac681107a243a4b6ca2f06b20cbc48f455792da155a518c91106bd22261998888945f0bb43224a039406264a516c2f7069a20444fcc0d705b114762d1851b06e627e428e4a2b85de22324c2c87d01f5245648a82da91030d6c12b813f110123ae31782e291371c4c06d82ed0035216644d87a28f8f11dc4d9849c8f431114475472f9482275c42c86570cb20adc14c863903661cba33dc631028a036c210867a8a3b0dcc29085a30a3a032c57a87c689df13bc4c241df83be1e82405c80b0f41155e2ab87a083e307c43d0487990f21e82042c0850f4120b641687a08f6b1ed43d0433b86761e82446c88d0f4128a653987a087eb0fd43d045858b0a1e821cdc39b0f41186630c87a0927f24fc3d047eb8fd61e823fdc7fb0f410e161c287a08e0f1c1c3d04907920e1e824b1c9630f411d063a087a08837106c3d04a25951a1e821c5c38b0f4124ae49587a0927724ec3d046258c4a1e82041c0830f4121ce43987a08a1b14343d0409d813a1e8212dc4ef04b5157e2af87a090db21b43d0483b90761e8245dc8bb0f4120a641487a0943f287c3d048fb91f61e8235ac6b50f41233e46787a09337266c3d041f983f21e82281c5030f41140628087a083ef07dc3d0437b86f61e822dec5bd0f4113fe27f87a08b87170c3d045c18b821e822dac5b50f4107ce0f987a08c4f189c3d0462d8c5a1e8229dc53b0f4114de29b87a08a7b14f43d0462f8c5e1e8229ac5350f4114e629c87a083f713bc0fd45c589de1712287c50f0f41141e28387a08a17142c3d045058a0a1e822ddc5bb0f41172627785c8899b13bc26644c189821e821c0c4ef0701151e277854686ff13bc1bf47c58f8a1e82299c5330f4115262778548944315e42f14299816a0a6250ec091081519d61a2867511dd057e189815e813f027c0a447d186221f420d2c1a50691283650a8853141928661408a80941b2b2c3dc8710941302cc2b5857313ae0ae415f82a303761f4c225890091bb23bc438886986460bfa2cfc04d01b6243440e891e889f0bb41ab82670de2035c07e88dd05b10bfe32082fe82cb0f6c13985da82ab0f5451b877308e6113c24f816502aa167c43485d893fb00141508827061e18ec127844d088e214c30083a1033e12fa1a0c26d068222e44f8844702761ffa07bc91f01ee20724fbc04d05ee089a4abc87b0e212436211890c91130bac14b869312ae18ac444891f14a61fca4fac04114a904de150830281db) (ReplayFast.packedGroup 6 0x1f2c3b840cd83120c2c31d83c30aca154c32b8445076e096c3b2824b0f3e15ac0e389d1027a003404789b90f2614841558ab905921d4c56181ad137a1bec01b8151103e0824077836503ca0334368424b8f260aac4608ac701561d4c1258ac284b70f0c185863b03121e4c290861d0cae0edc4dc85530b9a0aac47b815304de0f7c1f083e50d861ffc396854b148215341d4879f0656076c1b982c30f3611f417486310cda1d4c38c87a683130c2c155863b078615943e587711372195c1db855309e206243b288f702a609bc1ef87ff0a9629043cf81db0a7e139c14087f50c0a096c30583a9121e1204341418985561f2c3b883c3061618ec32b83b70aa613c42b284a70f3e15ac563817b888a0c2c4dc8753158626f437d81510ffe0d141a484470646099c0c4817b0f4e1f242f441c79372071c2c18753158626f437d81510ffe0d2421682670879160e1748ab28aa70c2c31d8657076e11143d18ae7096605443b28ac7158513c6185863b0cae26e41f588f7141e111c3b280810ffe29043cf84a7918214fc27889d087c30c2c31d8657076e11141ef8153137209bc36186bd07c21ffc39686ff148215342a7832b09ee0dcc3cd847d0cda1e9c24284ad094e054421083490ea6080401889fe89670c2c0a985a5063e0c5a1efc311142904362608731021a13aa1e3c5bb120d0f0e1e18765078e1d9c3d243c3878e1f443d24281874a076c2a984f1078608fc11e8281045d0f1e1ef866101361924325879f075223141e38511155e149441787a2878f0f7c33088d50cce192432583a908be11943b283c701361e7c22285dd0ea612cc3d18261052222cc3c544b38c3605844d889af094211242e5897f1342099c49243df8f6a1e942cb85830752192c1e287650cc610dc2c9879f0b1a1e8c29287cb0ee217743a984b3035a276c3c5830907bd12ce26b886f09661e823dac63b0ece1d9418886548ecf1f3c3a1878a8b330e8c1d385988e33193c47b871909022bfa3a1c2e514051bce30d88fe8d5b1cf42f444d38302064c0364063860e10b419f87a300c60c8c4b586ad0eca1e9422e874280c70c1c21687a30f4e193c12280630f3e0344240879f060e0a844de88d913ae2bbc31d8657128a0edc269831d0c561a0a068c30705420ae40568aef137a21c44a280ed01a10916327879114a62aec2404063860e0a8400287a30a2a12d43b3816d05720adc1a480ad016a06dc0d9824510f626f43e686f300e6068c20480ef1252018a3b3c76708b2116c3d289390ec91d9e18382a1056e236451389c90f491d0e3d2858d0cce1e9239fc96b0ef91cde459810e8d5b18d43c588670cae0edc31a861b068a0d0c03b866f1366153412487fe8b730f941f8806d075216e42bd85e4894b0fc42528a308afb163c2be83a88d2b1a14315890f0cfe26641f4864f075115461b9851703c2279c10e44058a8a1a52068c6690ee20a340d68315000a173435682a10c761c343a9816d14761f7c32b82b906920c7c1908447089a02b43e686cf034601cc07785510a9e04dc300840501a11c36315880905de089c0208047001a243c15989188d5b1dc418a85410a761e7c2b58013139904ce00b81af0e1a154409b82fd0266024c35645eb891219f414285ea854b001443d84d1054a180404a82b88b7b001438889510e6e12fa2c2c62f0e8512fe1d087d3097e20d2241c005062a16140878323090516d639f85ae8b0b0c5448284cf0c6a00144d483150c6a10bc32a8579876e16d2241c63506860d1403b824913662032123c78b0906039408785330646091a241c7530f16120c4c687a489071e2c42e886511662c02149c45908be0ea2123c29307d6120c123429385261e94241c7fb00110a4e04d885d0b09091e3d2809b10ba1ed412341a78f1607f428885230a5a14c455787a30f261304484876707d6091c3d287fb034e1d4c00486fb131e259c3e141a78f160c8c288852303fa2abc29687a3098214c43c989090ece0fac12387a50f161fec482844510ce1594212857907522ac42f385bd068a054424187e700da1df414981a70ec916d62a687dc8af314b43d1878b0a4607f45578511098214c43c989090ece0fac12387a50ff616d42bc85e704ce260a123c09b10ba279412387c588b20ea23b3c52303fa2abc29887930a5a1e8c3c587c50f4a026c1cd877d00ae0f143b347fb862a1f0a3e2c523131a1e2a3e1c09d0ef9014603380508f6f036c1768191020a226c0248911115d1a3627e819303021a3239cc09b0e710ec61d885768f430aac31786168f3b16d451047918c4e292a380c3670c071c0c38844c78e020d9a1e4c8ef0ef90aee3d087a50efa047615588c103b604744e841278b36141204dc1270f160aec263809a85770f243be412787921df42c98847013606b432586030c1e0a8415b830d0eca0aec2328a6f00be049a3aeca2903e622dc1be474383e61fea397c52b0edd1bde4888a848d2f09e434b43c983b6026e04d86490c16211c2c883c909d60efc33386030c1e08fc11e86f106a222640a546a58b2613aa093c1270252028c1a945e194921d9204dc78b01362354220c61b0efa0a8409888dc8137026c423860b0b2213ac1df88008137211c2c8860b0136235430787711062230c40587a3134e1e2a04dc60b108e164427583bf06d6110405f80ab0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x2240c0881106b108961758297044a13f41ac422589fa02220f1c6b112b507560dc8974832f1aa43ed419580ae16c2073c54f0a9a039a0b1c6311222245c111414989fa129206ec4fd0c89034654e8874819f02fc06988e8810b034c05e818301ba01b2038c2f503a9018e03f877d060e018c04287a301a21e9c067877104e20d244dc834310e20c840da81af00e205a4503407180fe1df40678771000a02143d1852d11a61e7c43881af036a09c4183834306420a844dc83c90692052446d807115de1b240d8863b10a6025437387150c0105263cf807f0efa1acc54387b9012a2bbc4fe86da819f189c03f877d02921d4c067831d03e60bbc5158963113a183c15980d7001a252c41640cf860e0d0c4388267035a07cc1778809043a011c02080cf0fe5052604287a300fe1df418389bd10e2275c0d68149063e058c3cf8aef128a1594405416390f6078c56b86b2829301fc3be830713ae21c4074863b06860d14577826d03c621ec3cf40e9860e0a8417e8343068a21c447789d7048606740f180170d5d03463be83070542001419183c905fe21c2042c07f0efa03440bf807f0efa0c1c0428753048a03a42be83c70ee10216042877101d316ec03f877d060e0a8434a80e90b122c3a074c62700fe1df4125825b0a661f92068c0e90f4e16ec34a84810292034432683e5075103462be80d10d2905262dd8a1f105a050e1f881178e7a15f42f4408583e207cc1778613010a1faa074c0e90f4a18ec2e6807f0efa001419184830cdd03a603f877d060e0cfc15080e9048e1e9a074c07f0efa189c2dd8647028619fc3b8848507161f92073c5211395034624486ac80c705242e6807f0efa0c1c19f82a101ce018c15c8441137221c446987a7035e1e7c577863b104e25141db8133073e10cc2ba81370e6a1ba4114406381ce052403f877d060e0a84002877101a21e7c28a84b5057221c400b81b300c61e4c074811710d21e9a08bc07f0efa1dc4068879f0a2a21c41508307057219a408b88a71482004a08bc07f0efa0c1c4de80ad002e12d43d281970c8e289c58083d702da08ec1a240e98eca01fc3be82a1000a1b2404a86010c6618ec1e287a480c701fc3be879f051a15140318753021e045c3d340638a8a01fc3be828d10e20a8418382b90b9a018c2be85ed080a0f341f1816d09420ea41e7819681a301fc3be828d01d2058c2c4840501a205fe0bf87a682c703a43b2828d0a821d4c02682ef032a27d4112800d0a1207bc06988f8822f21c40d6870c81d30a342a0807f0efa0c1c15087930a420ae443881ad01d21d4c08b870d0f4d045e18382a1000a21a2074c07f0efa0a8418382b90f2615042e680630b12181c38785e506c60f341dc8389075203a42db8add0f4d039e0a4807f0efa054c18382a111de058c1a1834500ee045c0738ad50f4d039e03f877d11de02bc5248871060e0a84073824305f508d618385151479058e03f877d11de02bc5248871035a054c18382a106460c7c3d380e700de058c13783490ee2099c03d82ef0fe61c34527860f0a2215043c986f50f3e15443cd40e7835a1eec35f879f01ce1dc42a0828d0e1905263d189a70f4e052411a8aef0f3d08ee03f877d000a0c7418f86bf0c561aac51b8680846b1e8c4d387a702921e9411a864700fe1df418388db038d08d603f877d0f46269c3d381490f4a191c28d8307147a071e1e28764832f01fc3be84450f4a0a8400289dd0cce15942cb84d507520ecc21684570e4e1ca443d86b1012a190c300414980fe1df415087a3060e0ae40028871002e18ec4138945110e04ac1db89bb063e0524138827510a21af421886df159d05263d1851b00fe1df41508005128a209c1db89bb063e0c742598445060e18ec0958853057221c400b89a70f4e0d240a489df02d205d45038431115905260a88765002e02ac3d1807f0efa0a84002875302921dc40d786c9012a024c300813704521bbc032807900e2064e4ce85d8829318ac17783270ac222740a482350019062623083a882f70c7c3ff417789ca0ee42f141438a76191c4148791143e12042f582850b7104f63188459086a0ffc489841d01b610aa066c45f0cbd02762398176811324440c9865880ff0f0c2b2807f0f4a199c33086490c96111404d88d507521e7c30d846508be1d9404487a30ace17743a98161136226bc55085cb0941022603f87a50786159433088d50cce192432583a908ca1d9404d826105221cdc3c5407f87860aac03f874305ca1d9445e899310b20a441ac891111ee064a03fc2ab0786159415a878b019a071c03f81db013a130408684ed04122304405845509d608fc4e8836f04ae08ac15d83a3098901fe3c581c7019a19441e1856510b206242dd813d143e294c39e882d0d5a0ce403f83e907e202243f0823b074e08b423389d1025104f61e185650f16033442c813d031216ec34a87710f3e15ac2b981c7061618ec327864d158e0ea41f48657088a05ec56183e50286065a12dc5bb143228d441e806d0c1612341be8504849716ec29c827b146a193c32683a88413076c39841c78eca03341e18565038e1e8c42c81db10161dc41858ae7103604b418f85a4838f033431d83c30aca06242dd86950eae120424486ad07e20f941d4890f083506264c687a6827b073417381f30a760a3410f40cd819a) (ReplayFast.packedGroup 6 0xadc48282a509a2218c38840998aaa02620e0c16f0ed500e601c88e0802b0d9c00c801501e106fe2e08688831f213432985730e2d049e2b284e309c2049c2ea417f89aa269425a85b2829f18dc31c871080f7175c03d85d4829314c44e34147813625b20a2c7e9121904fe4408358826b04fc036408583e614f4042407b80f609da088c9d712c903ee18c8a0c81ef1bec50340c793ae10241518a1a817f236450440b183fe175a054c4730d69027627e84d306bd02161758331122220444814069826a1aca02bc28d149d01360f9862f0036100c17787f3121e184c16c81df10f90076023806880370bbc072879b01b618c4411809d0152015c18e801b084600741bf81f30c4a22dc44787f7021e003414f8041009a1e243cd80db0c62006c211801d06fe07cc1778823116e00342f88056809b0ae405585ee803b1e6c026805705660bbc45b81ef010a02fc05580db0c62007420e846d063a02a404e877d01ee218415c404d8f36036c31882ef104600343cd80db016202a404e82ef0082044407d804d02a2059c07e80ab018e1f8c3b041118082015c05482ef01ca07bc19c8259043a075c08787a6820b1f643be404d81521e6c0268056803b1e6c30a84010c620bbc06d8823001a24bc44781ef01f601040588057063a02a404e834502a2059c07e801d0ec1006e02b801b0f360544054804d813a1c6a00dc0570f36036c1778105003601340238713111e07bc0f9814500d902c602b879b0c62036c177842101621c4c44781ef03e6044440b806d042a05160a7837f12650446023818f020902c63cd842100ae18c406d82ef003602c40c782cf102d015e3cd863101b60bbc457861500ae108438984170036121c0c785f280af1e6c17788af0c2a044406d89630a2a187425a82d903c202a43b484cf09f20dc40a2842301ca043c0f786310fde208c006877d0f4e03ec02b8764822304443cd82ef115e184c38982470f3d0446054879b01b6258c3b482ef05b207bc31887ef104600343be80fb0eca015c0bf40a980421e2a042c2ef01b6100404280a914d6051c21f8110813b0bbc31880db104602740df80210ef20bbc31880db104600840a48762837f0bbc31880db10460c2407c87a9029305243ba800c81f307f407c875e830714240c1414b846a09d446b823480d3252c034800c813b20ac41f400b80160ac40f6809d02960cf20d0c2ef1309022e52b808b14b5015e189879306fe0bbc334862b01ee1e6c06d882302aa231c0b3826700c6003443888f700821f640d687a5043a0c7402b88af0f462bac409415588421a4207bc2b301ee1fcc3d3414985660bbc447840103de0212083c9ad0a2e12f435340f78f4e011c00e80d305660bbc31582dd060e0c742f740f5818e074a067c27d0bf502760208047001a0ac43f9402383da070410f40218042008c10b82ef042203d407b402380460274083800d019e034c3be821b015602f43b28021035a0af2083c1cf0041027601082ef034221044088027866227e2011c0210046167c2a28543039e084c3cd87a30f3e009c01081ad02aa0bbc28987a5038200340df80d30f4e24f416c402785de008401181cf03220854069822680470084109821902aa0bbc3c982250496075c01380230a8e086c44480db0f4e1e6c04e81910476041c48881490d0d092e010822783820032112c15505de0acc06988b705b2213c3cd831d0f4e0274320822512921e8a10dc2ef103a247c07e421180420bbc108804712220b6210ac04d084a0412010c0210cb2092c2ab413d86e6148430e899e81ef011c2d54021804203dc0f7891f05de04f40828047042a16aa09ec0f703de247c17780d705aa20441ab40f785de28b410e80471222086a010c0f702aa0bbc0108421068213f4212813d06ae0c7411387930f4614743d342278f5e261c3d9413d804209e421284fd050205541778811069a035c141402185020bbc1428021052a058c213402184ae0554142837f01ee0a04177835712220cc419980470926087411381ed05aa0b5c2a380fd0136008400680a10c2e137426f8855084e04f433d40218052008439983f3077a0eec42a4257850a055407b828105de0a5c12b884312220cc4023821d044e07b416a82d70a82177c07e868700420dfc213800d014229ac33d83a7099a10ea142c2ef050a0a5c52742858b3e0a0415a8295145a1fcc0f0879b02aa0a1428d87a2850b0a143d342b58b3e01340aa80f705de0d5c4fb821d063a0ccc2a181e1056a26243d342b58f5e1ecc4aa87aa850b11cc06f87a2850722bc42782d903c21e9c3d287930f461e6c31a862312910a061778281051208742ab82cf06ad0a063048281042a0b82140c04712220bbc10dc55706ad055617781f3127e055410e8041008e080e38988ce82ab24fc1778155008e086c38388ce82ab07040f982ef02aa18bc16f80d3031b073c006415585620acc0aa818d05de080c16880fd004e0032101c155031a24fc3a44155927e18bc17788cf1222184c155896301ae036c03681df06ae036c49d8511127e14bc52a8191030a1e8c10187a70eca1e4c0aa879a84f70fac258426f8e9e0c3c3ad425b849e0bfc471425785ee0a5c1ab424b8506247a123c1d7112901e603c849c848b130427342438d321ce203cc079093508ee27e819106bd022617582790cb2)) (q (ReplayFast.packedGroup 6 0xfc399838f0a8d011e19f80090f4e0bbc31582b301a61fcc16e8047063a17743be81310ce9007604c875300121e9c31382ef03e6013452e8067003902663cf80090f4e02643d280f10d16018a078c7a30f4a03c42b3856f0aca00243d3833f071611fc0b686470cca111445c81c1093a128423685d30b9e277c1a38309063a0c8418f87650d6e11bc22e862b0e161b741ba8283037d03c600487a7067e0e2c23f80f10ee204cc292833f026228144eb887b044903c6292886b02da09c44c885db0bae242c190831f07a61af435b86ff0e8a00540bf4099813202fe42c87ce81331e7c05f82d100121e9c285830b0fbe0c2c3cf80bf0efa0b4400487a70a1605b4190831f13be290450b8a8b0ffe1bec039877101e202ac41f400980120262074c4950509026619f80e902621df404c85dd0ea503a619180e90fbe1d4c19f838b0cd21e94074819501e717743be40e9867e0e2c19187a510be026440d877101e6043a04cc3230c8202643b880e902671f2c3be40f3867e0e2c42f89a707e902663d28323067e0e2c07981fd01ca0c8c334833f07160c243b280990b9a09c42d882c30e3d026619f81310efa0c243b2866902661e9419186410c360e2c3d1885f0b1a05b44d4866f131226c440289b51322166c13382690d7a1adc35f87230e6a055c25083cd0bce0264299853f0b5226043c940998e8a1e943d1858d0f3e0264332882108ba0ea42a58725076216bc1d688b08133186c30786490c96056c4ea83a9001a0eac466808f12f606b4362854d104a02620abc44508ae19941d5884681e70d0c3ef827110bd002619186410616195c22280f301ca1f5c079833f071619a432886a10b9a0c2c1918345001205a40ab87cd068503ce19f838b0c820c2c32b86690ca21a842e683230c36043c26780f2845f142c3d340bf817e0c5417f41a7890a1e9a088c1a710e20c7c1cf82a10c760c540028657086610c411786010606067c088422f85420c5405a82b8834f18ec07440878c1e239a02ec2c9055e20e431386650ffa11fc043805b00ba11a41d38435045e170c12f8688810f08fc4cb8255053a08bc04383a5074e10e4234412982521d920c4c1e111d504ce0d3878b0a221e9c29885230a5a2ab419681330efa1e4c3d183eb09fa1e7412187650496116c0c4424b89fa0b141258ac28487057c3d2863509fa0fac16284c10632090c258824b095a107c524846d0f360ae42ff862f0d69090e0af891b0f4904ce556852d02661e9412187a282670cb4556852d0a5214c43be87930f4e04cc49b87650ca20de43d18589142e24144338445089a1f742a583a906d60dea099c7a7126e1944216837902650ece34c807e87471a640be43a188ba1d921bdc05f0795089e1138764867718d436c41a78f4e0cfc0d3420d8c5e0dec06a887307fe083419d416385d6058a0fcc1f90a0d0e361b689348587118c3d2429381661df20afc85d02be1164432413585b60b740fc813482bf217439c885d071a057c1d482930b15057e16187a710ba15ec3c5807f0efa043c0af8b010ccd0e361c6885d0d350e361d4845f11f90b0e161885d0b1a0a4c33342c38c8e0b0a1c5c0630f15089e08a8226820304041c680fc87132a642da438787421bba152c2f7054a1f1433140ed813626da01cc9b910e2206c09686db007203b21c2c76505ca271441989d08317062c3b242a588be20520e9c61b061e074a0a7c30f049e18ec32a82a5029d049e1b1897d024d0e0e18e82ac81e7219c31a866f0de610bc2bc40398d661ae404a80910a46187457382710db60fec2058373092e03cc01c40f790e206d40d789b9137a03da1b3c58911750d9630d89ae869b285c50787fe84330a2410c433d8b2e1a5a0e5c4c10136276c4e287a10142072a151c1af05460ada193c4fd04950c960ac87fe84030bb44c9891f065e09fc1ac40df8a2a18742d1895501be08440f38a7f10ae09cc10085670ade27ac4ac87fe8267238c04ec2a1128a18ec4138133049d013e14b854105d6013c04e4307942e0a8431d887111de209c099894485ff275c4f7814f94d22a2c0a7422d899608b42b142fd83b61a9217dc839100e103400642f78c9229da17ac8c90eb10b8647b87c085bf132c36b41ed877220ea025c631056222740f681630662012c19e42d78f621eac3c68adf013609e433042d583220bcc06e42d180fe1df2130c5970d320a4413088fc859f11144db426d88e619044d1422595b2020453e826d0d6502160428224858b0fac29c868c8587217453b4133889a04ca15ec53302ef161c0bb413f827e0b7215dc50b090a1e4215ac65715ce111456242958856104a004c63514b20c9400441d38542074a142c42f02e909262ed82490ba90a0e30e878e850315043c042198a8607444fb40df8a3e168c1ea83db07a6084413e80df0ce619b40f385f50bee18f44f484f50e4a0864384427d8a3e168c1ea83db07a611cc23b83ed097625ec363820a804b0774275802514e109661c38a230705095e23b88ed0d6d089e22d822684970fac33542358136200a113c3a908be196a112c3851119086e2c2862f03e60e1448a421988ea0f9a10bc44d12c101e654c80790d7d020e3ae81f3010508563d788b90f29084e3018368842311c44b441ff84a620da0efc2f111e60b14157888283a718d4433856b0ae6) (q (ReplayFast.packedGroup 6 0x23dc2e685890eca0c1c32b877d088a0aac0ed858315860b243a9811913be099c11f4009867e0e2c00e84cf00121e9c323868b001e04c41848ae10efa04743b2400f80161dc43d18271003a00243d38647005200d44ef87530bba1df44778349015605440b3816f0eca00e4438892310421e6c0d683a901b601343de854907260e4407f400b801e0104006800b0ea600740e880470eca004c1738a62802700740e8803502da0cfc1c581fd0052187400487a70efa011409882a1069212f4040834510e20c7c0ce803d0f26150c02687a50b4e18ec00988270b9a048c30081370a9611143e683a907f204240d1846d088501363238923104216041d4404780161d4c3e5873e8083002c3a981fd003a06640208045803a133c19f877d02620a8415c80b5015a1a9c438404185ce203a007c00f001600740eb88cb003a075c01a875302da0cfc1c5802900121e9c3be813105420d2415c80ab0bc2016c0408345063e00f43c9836d008900f60fe8521007a17342a0892d0f9a0d8c0398a66807b1e8c2d388b90c8e0b3a007c03500161d4c0b681fd0052187400e84cf00121e9c19f8613053e0aac15982b10efa0034098800f03ae091c15c879306fe10ac0568521068a21c418e831f0d4e031c0cf810709ee1e6c2cd83f7091611b444f89f10a821e8a005c035003a0cfc177801b0806002c309829f05560acc158877d001a04c40eb8041048e0ae421380ab020628cc1698140801700d417780090f4e18ac014801d0fe6011c18e803d0016003403880d3020a060c3b2403d803a00a401a80090f4e18ac3f98047063a0bbc52f801b08060e0407a808b020a109c3b286d50079011e00d840307020bbc16d889d05ba078406580d3001a04f40458792807f1d4c51d877c806b00a400e84cf00121e9c19f838b0a1611fc3d187a5061600d43be863b06161e8c32a85690ae200fc3b283df062e236c0a9817a807f0074185833f0c76195c22286550aca076c1558ac70f9623043b889d104562b0a01ac63b0a36187415088ef0caa15a42b889bb025621c4413831f002e16940ba8111086210cc3008303097a08a437686ef0dc201940de827515ce070c4c58192805300d43be8029003a00fc1cd87a4807f00d400e80290efa0c2c31d86550aca082201ac029003a21c40d687310aca164c4a287a4805300d400487a70c4e00743c98029009a1e8c29580470ee209c401f837d090a015c3d2830b0c76017c3be82a114e60d2432a8571137604ac4dc80f7063a070c4a9405f80121e9c00e8035005201343d180470ee2015c3d2830b007e0df424284c105561e8420888190e81017630c800c80af002402b87a6807f00243d38029007e1e9402bc47f00c500fe3c9802900121e9c00e8035009a1e8c023877100be1d4c02b805d007e13ea02fc52b06162b9c40d812d04e200dc37d82c080bb1e4c01480090f4e007401a804d0f4614ac023877106162b9c42982710ea6015c3cd803f0efa03ec15181a5036a017414f89e10d921f3c4138095012215c4074840a80bb1d4c01f877d008e1dc43c980090f4e007401a8029009a1e8c2958271061603ec0d281b515ce015c3cd82a310a61304313861707f21f3c41388ef0ae203a450e86c8807f00243d3801d006a00a402687a3008e1dc4185881b063a189c155803e80af1d4c00481550f4d013647d82bb06f9011e00e8793098200243d381f10b0a07cc3d1859b0a5614dc26081d11256202c1e0801f0aca04e411040298f2600243d38627003a00a43b880470f460f5429581d11256049c4054047803a00a42af877080531e4c00e84c1009a011c01485330b1204ba014c33f0f2614c402687a300ae169c138890b0aca0f5402381fd006a007426080090f4e017c3be81db05fa04341b7802900ba08f202fc03500121e9c313801d067e24843b28923136e0ea4222849b026211b41a1831d037d015e01a80090f4e189c00e82d100be1a02026c0090f4e166c2dd87ad0f45011e1d58531006a007426080090f4e189c0268057008e0b4415e86810f46017e18e8a4715dd015e298801d098200243d38627099e078443c850f0f460dc41ea87ad12160964128854d0dfe1c742d9404d803a099c13887a30b1214cc0f685e6808f00d400e84c1067e08140d680470b4e164445184ea808f161c45d4035803a130400487a7067e026c326864f07160ea433b80350b4e21e429989090b0e0784122883b0f2606b41dc85e704ce083c3b88531040900d600487a7003a193432783a9006a1e4c2ca899a806b0cfc00487a70716142c3d186770cf2007404d87a50616193432783a90c66183c31385850ee200d43be82b5007f0ba416382db05ba07dc1d7403584e20eac15088ef14e60d244dd80ab0eca0544096831f00be118407b81210db6028c0c48034803b1e7c04c801d007e1d943b8875311a62b1c3be403f803a1dc419f803f0f4609c400487a7008e0e2c18488c708fd011e01f80bf0f4900fe00e87710f3e00243d388d305a21a2c28587a50f9e0c2c2b9856b137202041a6401d8f3e02643a9801d007e1e8c00487a7008e0a3425a82ef0036002c0068041039e087402b81e1135a1e4a01fc79f01321d4c00e804700121e9c2e6800b007e03cc3b283130295002e31582ef001500fe177800d0a1201040e7805b019e00b40d086d50516) (ReplayFast.packedGroup 6 0x3743d280090f3e216427e81d305a1037601a8009018b09e4580895c81830e1c114408985e603743d1407f818a0aac0948059119d006614481df039a06240608911066201640898018806b1e7c01a807f148a1df203fc015001201fc13c87a50c6a13f43d181b30f3d00d604487a50f3e053c01a877c829f005404487a50c6a00243cf807f09fa06cc3d14089801202243b8414d869e2b0a0a4c14d0ea5050e2cd86ac8247064401082ed0eee09e44c9410b8c360ca42d6889081631e7c29480150b4621bc0588954820b00540e9879e81f3011c535831d129d03a63d187a500e2002202dc91300b6104a068c64100290186436819900c2099409140c989fa0bc414b8104816f1c041cb4097818a1d4a01ec1e1004d00a600a879f096e12e44ca86c10d5e0e241084015812e00f4064879f037a002405b8029002a14a42b6894d013203c4172897101a20b2c0f0844d035a07540d489a102921c0200ac0ab0556026407882e505ba032c44b80eb02b20052014c009016e00a406987a2819306f401e88f7001202dc074877103be030406482cc81d30bc43b84097837a00f447b81bd016e00243cf80970a5203a42b6875305e603140b78131035a224c0ad80590466061a074c0b700120bd40698028812f02dc3a980f90ee10056292856d0c76194c10b8165129a211400a81b9028603a4135810b0bae1f4c126825305520c140498096828705ac24c824901d31ffc35f84c7134902de0a7877c802b15b4292894d002a06ec4d0816b0285003e069829101e20d740a88135026601b40748175021e02fc05b846d0752127c2c7800e829f00f40de814f0f3d01ae0b3816900d605d40d5810e838703a42f241bd837a1e9400480cf005106fe1e98399094106f63d281bd037e0706254877c837b06f43d2412581ce0a4409241bf8012033c10041bd8012235406781c6837721d424c801482ff04d40bf41b580421dc20aac0f102a906ae30780bf115e123a0b6c28706bd05a6074816785da03c404c891f02ce035c0364155819e0d6a0a1c2490ffd00564a6887509b6135c22684b70c06005209ec0590e75045e084814102da0552020c2db14ca0b6201ec03d008102be0578168813f016400c809f0251010602087a481ab23640be40418012042409e87a3052201040da810f01d206aa020c009027a1e8c148810901aa0d74020810d0212134c25180e9022d0356020810d0212040c06a8142827b00243cf81b50ada1494084813c836b03c4004413d827a1f440be413d821204f20d9c311110d035e06b802703f60ac4542417d83160d72088c10901e20bb40be4107818e02dc0838110827b099c37885d7021a04f20d5c4d306b9044e0898599047d069605b85c483470bb40c140ff813203fa01ac319006903fe0f780fe806b068c50081b30376285452087d3006a23c20d1c45309b10606212827a82b71fc4094412581a614e40928a9b02b5038e078810905d6008404c818109a607bc40e82db010e0acc0a081a701c50686176823a833f06bc0cec09d10a61f4a0c4c28905d60d5a01ec8d5007a0a9208dc65d047e046c0c441998aba156c43641958082050200ec279003a0bdc19e83a8814704c409480fd023e0e84051419385e6031417d418980b216aa0c3c10306ad061656980ee8307264c09a813313e505fe099806c82fb0d641ad827f09a503fe07f82da82f7062c3f64179832213f4257417581e20264088415b818e040c09f815a82df0314165416d821a20420b4c1a70231021601b8084823b141408e837c82cf0a6c069835e82b7039c069811082af00843bb8a450f7e28fc0d6836682ab03c4084835e80530264078802882a717f453a414d91b21e1a08ec1a7015e0472082c18b06c1040e082810300d9052e27e817c828302640788118827f02fc05b83a882570a442f240718b1a01c432589ec80e301c434c869a80e301c41d441258a720fba00cc0590249004600c80110109016e20c814d025500b602d802c82731a8c09c413d8b36043a09cc3a10751045608a8468823f047c3b24125824a1d9209ac1790ec9016602c87648237046c3b2405b80b61d92061c0c30ec9032606487648267061c3b24131830a1d9205ec0bd0ec903060608764818b03143b2412d8cd2124a095c6690921049e33485c8824719a42e341218d121e9a08ec67f0f4d046634187a682231a043d3410f8d0a1e9a086c4890f4d04261a087a6820f17043d34105866e1e9a081c3350f4d03fe19c87a681ef12343d340f58b861e9a078c3330f4d03a62df87a681cf16ec3d340d58cfa1e9a069c6930f4d033e34787a6818f189c3d340bf8c9e1e9a05bc64d0f4d02be31487a6813318ac3d340798f8e01e2041c62104f9013e010804e804b164c012401b8036020a04ac61f01cd022e3178134810b14ac46f404b85d6012a040c1c9035501ce175808480e30e941304067884a1eda032c5330f39018e146870e808b1924022401d88b2007202fc5890501009e176802680af18b406a404d83ae13ca023c6310fdd0026004878a808b15fc365401b803628a4201837c808312043d3403d88fe1e9a01cc6410c36270201ac0b7015e1f4a014c2e5055604fc4b8401d84f225da009c2a1061e001412d400f879a1ab2005c8b90f2500260058771006a007419f838b00121e942d3830b0c76)))) (q (q (ReplayFast.packedGroup 6 0x18bc0be827f051e039c04f84290282043c070860f0c1a0b8c281841c80e701143be80150f261dc406c87a2800b046c09280730efa1dc43d1800501d3062c09440058efa01cc3b880050ea60de4150863b11c6285c1518a8910a602d4074411b8382002408e818b0efa1e9431a861b06f224142228ac302361dc2094c91d158504760ba861b00121e94056863502370bac09440ad8f4a1df41bc8a17015900fe01f87a4815b1e943be87710ea60de415082b70572241400b81af015a11340ce40cd8136165c06640c78012031c08a40b7816e0a4403ac03100e904563b880fb0f45041648e822681cf062c084809f0955031e05b8125018d027e0c58109021a027c378810302f9031e06380dd01ce08bc082813e818f031c06e80e7045e047207ec437022903ce04d866501ba03441df808e81b3209c22383790c7603ca022c0e7016e034c018812a806b08c4022401f8136198433280dd006a05cc1df836f0dfa046c00f835106aa1bc406c80fc80c3037405f806082ef1d3c3bd876d12be1e1203ac07502e608fa0bac1f50ef901a6150830d0f7201a20b7c12d126e068a0b5c1f7025e0b7c1d440cf819e04ca0b4c76d0e9e1dec0428784805f00bc3d140f3842e214c1518a1301e600444a841658f462c1c3974003871a000a022c0450005056e106800282a7072c001404f809e000a040c0810005053e0ee8002829b0744001407380e6000a0a3c2190005002e00582d6828b249c00141358b26000a099c2350005017e02f8002804b0094001412f8392000a076c0ed000504a610d8002823729c40014113828e000a085c00b0425026e04d8002820b05dc00140f9801615e2032c065000503ce00585bc81d3002c25f40df8336000a06ec4c10005034641d800281931cc400140bf8a6a000a05bc5330005013602680028163002c195406380c6000a04bc5810005023e09780028117098c00140898f7a000a043c605000501fe52b800280f7002c3ee4079914a000a03ac92d000501be29f8002808f0db4001403d80160da201cc4e7000500d627580028067130c00140318b12000a017c5410005006e2a180028033042405f8194802b000c03982eb0035002e267800380061e7c0058009036a2914079400b800612a400c80150f3e000c00487530efa0584172800b13b627143e583b3106606b40ec80ab0ee22abc3d1800d0062023c45581bf1342112405b400b80161e92014c63508a1002e00c88f70007002401786510016006400a879f0c36000c294802901be1e8c1d988fd0efa111409c81b70a3227642a5881f076a00e401a4029802a186c005879f0032000c294802f00e21e8c014884502ca26c41b281eb0d6607543578a43070a1df2014c02f00e21e8c3cf80030a52002c328833f0051000e00c80150c361e7c017833f00f21dc429287cb0efa26c41b28033096a25542d1826d0f06084403d89ab0dca0ff400181e8806700bc03c80150ee2186c3cf800b00320d944d882eb03060a24072862f00de15bc019803d0236227403a8047031901be3b881f3005e01e400a861b0f3e002c00c852506ca26c417580e5067e01ec037859b04ee25fc2ed839d07aa00f43c9850d00e900ce0f982eb0f3e15942b7803d010e1992014c79f0ace15bc00a861b00320d944d8864100661bac37c872504222a842e8843108660f7415380290d5608a418d82a9060501d6317828905d607cc020406f80de05ac03a8911030900f600c80150c360c744888805007901e632880e880830d5c09a8040805f00bc3d240398c7e11c42bb872100f100d63cf8519096a290c00c801501a21f1c0cb85a909ee1b640f381e507da1acc01a86ae80531e7c5218019002a26c415082a70f060a643558033005100be3cf807f0ee229e400a861b0016006403f8771155e18d43be82d105ca0aac0968291005e194c42585650f3600e4044847114222012044c79f002a186c00c86350ca615cc3e3884d031e1ffc36989bf151e25e201cc015048200e411181ad00b208fa017c77d05560b9416880150c36002c00c80e5088a111c2268ac3029a04d409989b100da022c120802f0ffe0c044bc407f802a1e7c3e580c8806b054c14c402f8f3e12d400a86350c3615ac52085a90ab20be4448400b801600bc3a9801502620bb40c983a30efa1e8c0da864112920c7401a8356805f1d4c09881a305da00540058621067e00643d2812d05220d5c18e891100de016439d8793021626c444888ff02e216a41bb897a80170cfc00c80150f3e00bc038875302620bb40c980210efa1dc43d18aaf000a06dc32089b1135e00d44d08357063a0cbc4888331131219c4037879b12f605c40a28399001500be00c80150f3e1d4c3d281b5034604c417686350c3614a4096829106ae0c741978911131201643cd873b01b61e4c30c8237035a23fc4028891020a1df404b8a6d00fe03f40068445005e03e40c7820706e2095a019c6e30d7e00cc13981b0807b01bc26440358f3e099c378803d0a4d0066089879f003200d4004818b002a03743d281d30efa0b540448859126202c4222807e82271e7c00c80350012062c00a81130f4a2b0c0e9844505a224c427e8858822700240c58b011585006600a80dd0f4a1e7c00c80c983a61df200cc771022603743d28009006a062c00a80c91262111400c4113802a) (ReplayFast.packedGroup 6 0xae42d089e301f217f41f6401591b21d42008c001002a008400840238632005e00286350b46187444889a3142a214c56580168043048c0c88771000a0e0c3a540118382000400a8771003a1e94002818b0c6a004200bc13b03c5005600a87708023252418e8188801b00543b64001801a033c00680170002008404c80f1001f001409882ed004d000600b800f000600040088023004a00fc07d875a80231e1c3bd874f07aa2982000c00f002e0004002801107aa00d43ad826f00521d345448853142e0a8c4fd80c0806b1dc43d2830f010a2a2401a401180061e643a8876f061e238c5448853142e275c15180b50fa50006002800f0006005c2e687870ef61d3c3b6817702d20f544fd83730c76085c0008037007a1c1438186bb0d9a015403e86b302b222a407780910175000600080111152225c4bc81590da100d600283d513f6214c50b80350022042a00bc017004323dc3d24017801e003400b800505d6008404c80f100060dfc144835702a205fc4f880ff03de11b430a8295008100fe4e7802280531d6c137863b11c6214c50981370022024c05c400f801e0034067400f801a003c01482e1000a03c4176802101a601aa014c13100521e8a01ac8a912f20c92007c03f001d00963cc8a3b0ea1003e006800f0f45008e3bb8a3b0e99005e0018792802b000c00a400d800a1884001833f002e1e4c3be800d01ca06d44d8813301da1a6422287a31172168c4e189af00ee01a40b8400d800a000c3c98521002e0dfc2158753008a17342d188bf07aa1e6c2ec80ed0c62099c222805b117218442008161004a003200bc0170f4a1df43b8893700460de450b88e302de173404e4023802e1e943be89370159005e0018017002b1e8c14b8014802f008417585cd025a005c0fa8182802f000c3c3877b0e9e0f545308182802b05343d1802f00e9000e00a801d002a033c0238017006a005409981350046036c31883530c26000c3894035806a001200bc015003a01e400a80cf002e001402187a3006b09b43cd40178ea6011c024801501da111401a88d9002e1db2024c5cd002a04d407683a10d46001c0018049001b001409a809b027200341588081024e08b2024c63101360712023c015008b04cc34c87a2808701c400a4035800a05845528083094100b646c8754802b00543d2401b81c60bac08b4015806a232401a8015003617340a3802c8037001402183810f46006c2128015064e0fac037839502f210d423540438036019a01ac079002a00ce3a9877d05260c643f1402d822a1df200dc7a511ee005200bc2eb00360a240a6804b00fe293400682b302c5005600b81930f4a001400a8017005a148c0c581a30212015c3be402d828e1dc200bc079002e1e92015c10901e205f413f86f1021a05040d2810e802f005400b80e90ef9005e00b87708053001407882ed0042059c069816c80470bb431880db121a108c024889b0ded00560028015028e04c417681a3004604b404c80f1004f0d5c13f80d70de1008e176813105220d5c09e8910803f21dc0e1806c802f006c144814d05d6087c52681ef122205fc0c4401580f21e943a9877d06f2093c4718827128a285c4eb81ad002e11342b28015033e1dc200ac01b05120bac0268087004608e4526821f001a0974528400780660ea2002c005000e054c0044007801200540028007004e00a40768445003a033c09a80710f261e8c3b982a1061a1e6c15b81ad003d00a60768445019e04d4079801d00e20bb431787850ef60f543b9877f01b6007c24d8619029e11b40068a6b0a022972003c015000a00a4176813102aa001c0768445026a031403887930f461dcc0a2801f0f3500a605f82ed01ba04d406880c90006080c097802b00b2012405e80a2802b00243a98015052600a400280710c5e1d4c09a80cf003a04cc07680f302c210ac22280eb019612743fc846d042a1d1c20a86150a020d2a014c015000a009e06f862f01ba04d400e80ed000603f43898112802b001401380c500e200543a980ed07421a8c0038029056205aa003c0ed0d460e8409a80f3026618bc00382b307520dbc0898089014a029c050834b06a6047c27f803480531e4c3b887a3001a0ea4042814f06c60222013c005017e031431780dd026a033c06880c9000604bc015871302260fe4200879b0c8202a2002c00500f20022002c009000a009c01487a50efa008402281148053009c00280290f4a1df4010814b022900a601680290f0d00b601687a500420452016c93702ad009e002804700860014016804701e204c417680210c5e0d5c14786f1119e009c028860f084e03dc09085031025011e01680050efa011c3d281310042068c27e816500af06d41bc82a100c1011e3be802d000a068c09680b706f21f52016c00500ae00b2021c109034500b605f807301e204c4176862f06ae0a3c4678a510562003402380430186053c01640578f4a00143be805700ba04c40da837905421e8c296806180260ae418e80ab089d017609884fd03020fac032810480af001405f82ed01ba027c0ad80db00ae0184001805c813f04c4176862f01ba1e6c19d859b0a0a222c1b8831d081e032c542810101861c4a002c009000a1e92039c62f01ba03d40fc4005823600143be803f002a031a002c11b01e200143be80730212041c082810901e2)) (q (ReplayFast.packedGroup 4 0xe2005c0010026003c00280110b461874001837f067e00743cc82ed0c821474336800b08da1a72008c01d0f820014148861d03421904010400f8026004400080050046003c156831d000a06442918943089d003e011863500061dec176800f0622001428e8016801f00140fe82ed00061dec4a4831d0a3a21240074023800a18d4291861d0006008c014831910ce285448280270f2e1ee407c80b10e5622443368373027611f2013c0050c6a18740134029800a18d430e8785004f0a4401081a08047001431a861d00461e8a009c001002600743d240258002000c0fe801d0f8213f41488025031605f4198891107e20164046808b00a5009600e81488027001400880030c6a004c01389a308f211ec01480fb004900a600285230c3a1dec3a7837307b200ec2ce820b0d7e0f443924027800a1df400180130022148c31a861d004a0c644338657142a0edc03d80b101f202542a788910cda1d440ff87b908f6101c0ae86b2804b1df4008800101d1008e27e8291004205f2009c0110002004c3be802301d1004e3be80110002004c3d180050c6a187427e8291004205f43a983190c6a02cc34f88a8804300c427e831d0662244433783f10285004e002877d0022148c30e800100061d443cb84fd0522004c18e817d063202cc51c844b10ce) (q (ReplayFast.packedGroup 3 0x142e688d900210016006800b000200943d1815f001e1dda001c0050002006408480030f0e026c0af80cd12e6006c0038549011d0036019800d0b9a002c000801180560012006c001001600343be8013000a000c04c80f102120dfc00a8753000a0c6405989d7006e0afc15c80110bf228544808655005a114c04a86ce802700140058003000200340fe80130f2e1d642a4800501e204240be82670de2216c08681ad021e025c277401381e204240bd4011834e02bc149860d09d1003e00180f1009d003600687a30002002c0848291001e1d3407880d4801f00c4084802f00c6017c0a683f10206007c08681190c16) (ReplayFast.packedGroup 0 0x900f2000400581110016000400687530006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449577 : (runProg 6 (evenMask 217) (s2449577,get4 s2449577 0) p2449577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h22 h27 h28 h29 h33 h42 h44 h58 h60 h64 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u86 := (R (R (R Z4008 u22 22) u42 42) u106 106)
  have u91 := (R (R (R Z4041 u27 27) u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449577 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z976,(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z365 71),(R u86 Z1212 86),Z2411,Z3259⟩,⟨Z595,(R (R u29 Z1471 29) u157 157),Z2630,Z3633⟩,⟨Z794,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u86 Z2786 86),Z4027⟩⟩,⟨⟨(R u65 Z66 65),Z1019,Z2256,(R u57 Z3010 57)⟩,⟨(R u65 Z422 65),(R u57 (R u29 Z1242 29) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3312 u124 124)⟩,⟨Z700,(R u29 Z1556 29),(R u60 Z2655 60),Z3706⟩,⟨(R u65 Z840 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2810,(R (R Z4135 u42 42) u106 106)⟩⟩,⟨⟨Z181,Z1129,(R u101 Z2322 101),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z472,Z1328,(R u121 Z2516 121),Z3385⟩,⟨(R u71 Z739 71),Z1614,Z2686,Z3823⟩,⟨(R u86 Z891 86),(R u101 Z1937 101),Z2843,Z4163⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1171 71),Z2370,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u91 Z538 91),(R u91 Z1392 91),Z2573,Z3491⟩,⟨Z771,(R Z1658 u94 94),(R u101 Z2740 101),Z3962⟩,⟨Z917,(R Z2035 u39 39),Z2903,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z994 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),(R u121 Z2938 121)⟩,⟨(R u71 Z369 71),(R u86 Z1219 86),Z2418,Z3263⟩,⟨Z599,(R u29 Z1503 29),Z2643,Z3645⟩,⟨Z799,(R (R Z1844 u44 44) u164 164),(R u86 Z2792 86),Z4033⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1046 u5 5) u22 22),(R (R Z2273 u106 106) u124 124),(R u121 Z3037 121)⟩,⟨Z436,(R u57 (R u29 Z1254 29) 57),Z2483,Z3318⟩,⟨(R Z704 u94 94),(R u29 Z1568 29),(R u60 Z2662 60),Z3746⟩,⟨(R u65 Z853 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2817,Z4140⟩⟩,⟨⟨Z185,(R u7 Z1139 7),Z2333,(R u121 Z3136 121)⟩,⟨Z483,(R (R Z1339 u94 94) u122 122),(R u121 Z2529 121),Z3412⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2698 u124 124),Z3866⟩,⟨(R u86 Z897 86),(R u101 Z1941 101),(R Z2857 u103 103),(R u86 Z897 86)⟩⟩,⟨⟨(R u71 Z321 71),Z1187,(R Z2377 u106 106),Z3211⟩,⟨Z557,(R u91 Z1423 91),(R Z2591 u122 122),Z3517⟩,⟨Z775,(R (R Z1737 u33 33) u42 42),Z2755,Z3974⟩,⟨(R (R Z938 u3 3) u27 27),Z2053,Z2909,(R (R Z938 u3 3) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z999,Z2211,(R u121 Z2942 121)⟩,⟨(R u1 Z389 1),(R u86 Z1223 86),(R Z2432 u103 103),Z3298⟩,⟨(R (R Z649 u69 69) u93 93),(R u29 Z1510 29),Z2647,Z3665⟩,⟨Z803,Z1858,Z2796,Z4078⟩⟩,⟨⟨Z155,(R u86 Z1108 86),(R u37 Z2281 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z451,(R u121 (R u91 Z1276 91) 121),Z2487,Z3324⟩,⟨(R u7 Z716 7),(R u91 Z1585 91),(R u60 Z2667 60),Z3773⟩,⟨Z868,(R u37 Z1908 37),(R Z2830 u39 39),Z4145⟩⟩,⟨⟨(R Z190 u67 67),(R u7 Z1148 7),Z2345,Z3158⟩,⟨(R (R Z519 u3 3) u27 27),(R u91 Z1379 91),Z2548,Z3427⟩,⟨Z758,Z1650,(R u37 Z2710 37),Z3948⟩,⟨(R u86 Z903 86),Z2023,Z2863,(R u86 Z903 86)⟩⟩,⟨⟨(R u7 Z339 7),Z1200,Z2385,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1431,Z2607,Z3545⟩,⟨Z779,Z1765,Z2767,(R (R Z3990 u42 42) u106 106)⟩,⟨Z950,Z2057,(R u57 Z2920 57),Z950⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1009,Z2220,Z2999⟩,⟨(R u1 Z402 1),Z1227,Z2450,Z3305⟩,⟨Z689,Z1519,Z2651,Z3689⟩,⟨Z811,Z1868,Z2800,Z4112⟩⟩,⟨⟨(R Z163 u3 3),(R (R u86 Z1124 86) u94 94),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨(R Z462 u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2497 57),Z3353⟩,⟨(R u7 Z723 7),(R u91 Z1597 91),Z2679,Z3816⟩,⟨Z880,(R u101 Z1932 101),Z2836,Z4152⟩⟩,⟨⟨(R u86 Z287 86),(R u71 Z1163 71),Z2358,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z526,(R u91 Z1388 91),(R (R Z2565 u58 58) u178 178),Z3449⟩,⟨Z765,(R Z1654 u94 94),(R Z2722 u181 181),Z3956⟩,⟨(R u86 Z907 86),Z2030,(R (R Z2884 u64 64) u184 184),(R u86 Z907 86)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1205 u22 22),Z2394,Z3241⟩,⟨Z588,(R u29 Z1449 29),(R Z2618 u179 179),Z3599⟩,⟨Z787,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2780,Z4019⟩,⟨(R u91 Z961 91),Z2064,(R u57 Z2925 57),(R u91 Z961 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z982,Z2170,(R u121 Z2935 121)⟩,⟨(R u71 Z366 71),Z1213,Z2412,Z3260⟩,⟨Z596,(R (R u29 Z1472 29) u157 157),Z2639,Z3635⟩,⟨Z795,(R (R Z1839 u44 44) u164 164),(R u86 Z2788 86),Z4028⟩⟩,⟨⟨(R u65 Z67 65),Z1020,Z2258,(R u57 Z3011 57)⟩,⟨(R u65 Z424 65),(R u57 Z1244 57),Z2470,(R Z3315 u124 124)⟩,⟨(R Z701 u94 94),(R u29 Z1557 29),(R u60 Z2656 60),Z3742⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),Z2811,(R (R Z4136 u42 42) u106 106)⟩⟩,⟨⟨Z182,(R u7 Z1132 7),Z2325,(R u57 (R u29 Z3123 29) 57)⟩,⟨Z477,(R (R Z1336 u94 94) u122 122),(R u121 Z2519 121),Z3386⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2689,Z3824⟩,⟨Z892,(R u101 Z1938 101),Z2850,Z892⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1172 71),Z2371,(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z541 u67 67),(R u91 Z1393 91),Z2579,Z3500⟩,⟨Z772,Z1712,Z2748,Z3965⟩,⟨Z918,Z2049,Z2906,Z918⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z995 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),(R u121 Z2939 121)⟩,⟨(R u71 Z370 71),(R u86 Z1220 86),Z2420,Z3292⟩,⟨(R u29 Z618 29),(R u29 Z1504 29),Z2644,Z3651⟩,⟨Z800,Z1845,Z2793,(R (R Z4070 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z71 65),(R u86 Z1050 86),(R (R Z2275 u106 106) u124 124),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z440,(R u121 (R u91 Z1265 91) 121),Z2484,Z3319⟩,⟨(R u7 Z707 7),(R u29 Z1569 29),(R u60 Z2664 60),Z3753⟩,⟨Z859,Z1905,Z2821,Z4141⟩⟩,⟨⟨Z186,(R u7 Z1143 7),Z2339,(R u121 Z3137 121)⟩,⟨Z493,(R (R Z1340 u94 94) u122 122),(R u121 Z2532 121),Z3415⟩,⟨(R u71 Z748 71),Z1639,Z2700,Z3868⟩,⟨Z899,Z1957,(R Z2858 u103 103),Z899⟩⟩,⟨⟨(R u71 Z330 71),Z1189,(R Z2380 u106 106),Z3231⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u91 Z1425 91),(R Z2592 u122 122),Z3519⟩,⟨Z776,Z1750,Z2758,Z3978⟩,⟨(R (R Z943 u3 3) u27 27),Z2054,Z2910,(R (R Z943 u3 3) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1000,Z2217,(R u121 Z2943 121)⟩,⟨(R u1 Z392 1),(R u86 Z1224 86),Z2435,Z3299⟩,⟨(R (R Z651 u69 69) u93 93),Z1512,Z2648,Z3666⟩,⟨Z804,Z1860,(R u86 Z2797 86),(R (R Z4105 u42 42) u106 106)⟩⟩,⟨⟨Z158,(R u86 Z1114 86),(R u37 Z2285 37),Z3105⟩,⟨Z452,(R u121 (R u91 Z1277 91) 121),Z2488,Z3325⟩,⟨(R u7 Z719 7),(R u91 Z1586 91),Z2674,Z3774⟩,⟨Z873,(R u37 Z1910 37),(R Z2832 u39 39),Z4146⟩⟩,⟨⟨(R Z191 u67 67),(R u7 Z1149 7),Z2349,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z522 91),(R u91 Z1381 91),Z2560,Z3430⟩,⟨Z761,Z1651,(R u37 Z2712 37),(R (R Z3951 u42 42) u106 106)⟩,⟨Z904,Z2025,Z2875,Z904⟩⟩,⟨⟨(R u7 Z340 7),Z1201,Z2388,(R (R Z3235 u64 64) u191 191)⟩,⟨Z576,Z1432,Z2613,Z3547⟩,⟨Z780,Z1773,Z2770,Z3991⟩,⟨(R u91 Z952 91),(R Z2058 u103 103),(R u57 Z2922 57),(R u91 Z952 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1012,Z2221,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u1 Z405 1),Z1228,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3306⟩,⟨Z693,(R Z1526 u22 22),(R u60 Z2652 60),Z3691⟩,⟨(R u1 Z814 1),Z1869,Z2806,(R (R Z4132 u42 42) u106 106)⟩⟩,⟨⟨(R Z164 u3 3),(R (R u86 Z1126 86) u94 94),(R u101 Z2313 101),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R Z465 u42 42),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2499 57),Z3380⟩,⟨(R u7 Z725 7),(R u91 Z1598 91),Z2680,Z3818⟩,⟨Z884,(R u101 Z1933 101),Z2837,Z4153⟩⟩,⟨⟨(R u86 Z290 86),(R u71 Z1165 71),Z2359,Z3187⟩,⟨(R u91 Z529 91),(R u91 Z1389 91),(R (R Z2567 u58 58) u178 178),Z3469⟩,⟨Z768,(R Z1655 u94 94),(R u101 Z2729 101),Z3958⟩,⟨(R u86 Z908 86),Z2031,(R (R Z2885 u64 64) u184 184),(R u86 Z908 86)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1206 u22 22),Z2401,Z3245⟩,⟨Z591,(R (R u29 Z1468 29) u157 157),(R Z2619 u179 179),Z3611⟩,⟨Z788,Z1799,Z2781,Z4022⟩,⟨(R Z966 u67 67),(R u57 Z2080 57),(R u57 Z2926 57),(R Z966 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z992 u28 28) u148 148),Z2183,(R u121 Z2936 121)⟩,⟨(R u71 Z367 71),Z1215,Z2414,Z3261⟩,⟨Z597,(R (R u29 Z1473 29) u157 157),Z2641,Z3641⟩,⟨Z796,(R (R Z1842 u44 44) u164 164),Z2790,Z4030⟩⟩,⟨⟨(R u65 Z68 65),Z1021,Z2267,(R u57 Z3013 57)⟩,⟨(R u65 Z428 65),(R u57 Z1245 57),Z2479,(R Z3316 u124 124)⟩,⟨(R Z702 u94 94),Z1562,(R u60 Z2658 60),Z3743⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),Z2813,(R (R Z4138 u42 42) u106 106)⟩⟩,⟨⟨Z183,(R u7 Z1135 7),Z2329,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z478,(R (R Z1337 u94 94) u122 122),(R u121 Z2523 121),Z3388⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2692,Z3825⟩,⟨Z894,(R u101 Z1939 101),(R Z2855 u103 103),Z894⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1174 71),Z2375,(R (R Z3209 u94 94) u122 122)⟩,⟨Z546,(R u91 Z1421 91),(R Z2588 u122 122),Z3501⟩,⟨Z773,Z1728,Z2753,(R (R Z3971 u42 42) u106 106)⟩,⟨Z921,Z2051,Z2907,Z921⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z996 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),(R u121 Z2940 121)⟩,⟨Z386,(R u86 Z1221 86),Z2427,Z3293⟩,⟨(R Z621 u5 5),(R u29 Z1506 29),Z2645,Z3661⟩,⟨Z801,Z1853,(R u86 Z2794 86),Z4071⟩⟩,⟨⟨Z87,(R u86 Z1056 86),Z2276,(R u121 Z3039 121)⟩,⟨Z443,(R u121 Z1270 121),Z2485,Z3321⟩,⟨(R u7 Z713 7),(R Z1578 u27 27),(R u60 Z2665 60),Z3754⟩,⟨Z864,(R u37 Z1906 37),Z2824,Z4142⟩⟩,⟨⟨Z187,(R u7 Z1145 7),Z2343,(R u121 Z3142 121)⟩,⟨Z497,(R u91 Z1372 91),(R Z2537 u97 97),Z3420⟩,⟨(R u71 Z749 71),Z1641,(R u37 Z2703 37),Z3940⟩,⟨(R u86 Z901 86),Z2011,Z2859,(R u86 Z901 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1191,Z2382,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u91 Z1426 91),(R Z2593 u122 122),Z3521⟩,⟨Z777,Z1754,Z2764,Z3981⟩,⟨(R u91 Z945 91),Z2055,Z2911,(R u91 Z945 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1002,Z2218,(R u121 Z2944 121)⟩,⟨(R u1 Z396 1),Z1225,Z2439,Z3300⟩,⟨Z652,Z1513,(R u60 Z2649 60),Z3668⟩,⟨Z808,Z1865,(R u86 Z2798 86),Z4106⟩⟩,⟨⟨Z160,(R u86 Z1121 86),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨Z454,Z1288,(R u57 Z2490 57),Z3327⟩,⟨(R u7 Z720 7),Z1588,Z2676,Z3810⟩,⟨Z878,(R u37 Z1911 37),Z2833,Z4148⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R u71 Z1158 71),(R Z2351 u42 42),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z523,(R u91 Z1384 91),(R (R Z2562 u58 58) u178 178),Z3443⟩,⟨Z762,Z1652,(R u37 Z2714 37),Z3952⟩,⟨Z905,Z2028,(R (R Z2880 u64 64) u184 184),Z905⟩⟩,⟨⟨(R u7 Z341 7),Z1202,Z2389,(R (R Z3236 u64 64) u191 191)⟩,⟨Z577,Z1434,(R Z2615 u179 179),Z3548⟩,⟨Z782,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2776 u22 22),Z3992⟩,⟨(R u91 Z954 91),(R Z2059 u103 103),(R u57 Z2923 57),(R u91 Z954 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1017,Z2222,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z410 u137 137),Z1233,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3310⟩,⟨Z696,Z1553,Z2653,Z3701⟩,⟨(R u1 Z817 1),(R u37 Z1875 37),Z2807,(R (R Z4133 u42 42) u106 106)⟩⟩,⟨⟨Z178,(R (R u86 Z1127 86) u94 94),(R u101 Z2316 101),(R u57 Z3116 57)⟩,⟨Z467,(R (R Z1313 u58 58) u154 154),(R u57 Z2503 57),Z3382⟩,⟨(R u71 Z733 71),(R Z1603 u93 93),Z2683,Z3820⟩,⟨(R Z887 u22 22),(R u101 Z1934 101),Z2839,Z4154⟩⟩,⟨⟨(R u86 Z292 86),(R u71 Z1167 71),Z2365,Z3198⟩,⟨(R u91 Z531 91),(R u91 Z1390 91),Z2568,Z3472⟩,⟨Z769,(R Z1656 u94 94),(R u101 Z2732 101),Z3959⟩,⟨(R u86 Z909 86),(R Z2033 u39 39),Z2894,(R u86 Z909 86)⟩⟩,⟨⟨(R Z360 u136 136),(R u86 Z1209 86),(R Z2404 u39 39),Z3257⟩,⟨Z593,(R (R u29 Z1469 29) u157 157),(R Z2620 u179 179),Z3613⟩,⟨Z790,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u86 Z2783 86),(R (R Z4025 u42 42) u106 106)⟩,⟨Z970,(R (R Z2086 u33 33) u42 42),(R u57 Z2927 57),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z993 u148 148),Z2188,(R u121 Z2937 121)⟩,⟨(R u71 Z368 71),Z1217,Z2415,Z3262⟩,⟨Z598,(R u29 Z1501 29),Z2642,Z3644⟩,⟨Z798,(R (R Z1843 u44 44) u164 164),Z2791,Z4032⟩⟩,⟨⟨(R u65 Z69 65),Z1022,(R (R Z2270 u106 106) u124 124),(R u121 Z3036 121)⟩,⟨(R u65 Z431 65),(R u57 (R u29 Z1253 29) 57),Z2482,Z3317⟩,⟨(R Z703 u94 94),Z1563,Z2660,Z3745⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),Z2815,(R (R Z4139 u42 42) u106 106)⟩⟩,⟨⟨Z184,(R u7 Z1137 7),Z2332,(R u121 Z3132 121)⟩,⟨Z480,(R Z1338 u122 122),(R u121 Z2525 121),Z3390⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2694 u124 124),Z3854⟩,⟨(R u86 Z895 86),(R u101 Z1940 101),(R Z2856 u103 103),(R u86 Z895 86)⟩⟩,⟨⟨(R u71 Z320 71),Z1182,(R Z2376 u106 106),(R (R Z3210 u94 94) u122 122)⟩,⟨Z551,(R u91 Z1422 91),(R Z2589 u122 122),Z3506⟩,⟨Z774,(R (R Z1734 u33 33) u42 42),Z2754,Z3973⟩,⟨Z924,Z2052,Z2908,Z924⟩⟩⟩,⟨⟨⟨Z35,Z997,(R (R Z2195 u44 44) u171 171),(R u121 Z2941 121)⟩,⟨Z387,(R u86 Z1222 86),(R Z2430 u103 103),Z3294⟩,⟨Z626,(R u29 Z1507 29),Z2646,Z3663⟩,⟨Z802,Z1856,(R u86 Z2795 86),Z4072⟩⟩,⟨⟨Z141,(R (R Z1075 u69 69) u93 93),(R u37 Z2278 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z446,(R u121 Z1271 121),Z2486,Z3322⟩,⟨(R u7 Z714 7),(R u91 Z1584 91),Z2666,Z3756⟩,⟨Z866,(R u37 Z1907 37),(R Z2829 u39 39),Z4143⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1146 7),Z2344,(R u121 Z3143 121)⟩,⟨Z500,(R u91 Z1378 91),Z2541,Z3424⟩,⟨(R u71 Z751 71),Z1642,(R u37 Z2706 37),Z3942⟩,⟨(R u86 Z902 86),Z2022,Z2862,(R u86 Z902 86)⟩⟩,⟨⟨Z334,Z1199,Z2383,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u91 Z1428 91),Z2594,Z3524⟩,⟨Z778,(R (R Z1760 u97 97) u106 106),Z2765,Z3987⟩,⟨(R u91 Z948 91),Z2056,(R u57 Z2919 57),(R u91 Z948 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1008,Z2219,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z398 1),Z1226,Z2444,Z3304⟩,⟨Z653,Z1516,Z2650,Z3670⟩,⟨Z809,Z1867,(R u86 Z2799 86),Z4110⟩⟩,⟨⟨Z161,(R (R u86 Z1123 86) u94 94),(R u101 Z2307 101),(R u57 Z3110 57)⟩,⟨Z457,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2493 57),Z3328⟩,⟨(R u7 Z722 7),Z1589,Z2677,Z3811⟩,⟨Z879,(R u37 Z1913 37),Z2834,Z4151⟩⟩,⟨⟨Z284,(R u71 Z1161 71),(R Z2354 u42 42),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z525 91),(R u91 Z1385 91),(R (R Z2563 u58 58) u178 178),Z3445⟩,⟨Z764,(R Z1653 u94 94),(R u37 Z2716 37),Z3953⟩,⟨Z906,Z2029,(R (R Z2881 u64 64) u184 184),Z906⟩⟩,⟨⟨(R u7 Z342 7),(R Z1203 u22 22),Z2392,Z3239⟩,⟨Z579,Z1437,(R Z2616 u179 179),Z3550⟩,⟨Z785,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2777 u22 22),Z3997⟩,⟨(R u91 Z958 91),(R Z2061 u103 103),(R u57 Z2924 57),(R u91 Z958 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1018,Z2254,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z418 65),Z1235,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3311 u124 124)⟩,⟨(R Z699 u94 94),(R u29 Z1555 29),Z2654,Z3703⟩,⟨(R u1 Z821 1),(R u37 Z1885 37),Z2808,(R (R Z4134 u42 42) u106 106)⟩⟩,⟨⟨Z179,(R (R u86 Z1128 86) u94 94),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨Z469,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2511 u33 33),Z3384⟩,⟨(R u71 Z736 71),Z1606,Z2685,Z3821⟩,⟨(R Z889 u22 22),(R u101 Z1936 101),Z2841,Z4156⟩⟩,⟨⟨(R u86 Z293 86),(R u71 Z1169 71),Z2369,(R Z3205 u122 122)⟩,⟨(R u91 Z535 91),(R u91 Z1391 91),Z2570,Z3488⟩,⟨Z770,Z1657,(R u101 Z2736 101),Z3960⟩,⟨Z910,(R Z2034 u39 39),Z2902,Z910⟩⟩,⟨⟨(R u71 Z364 71),(R u86 Z1210 86),(R Z2408 u39 39),Z3258⟩,⟨Z594,(R (R u29 Z1470 29) u157 157),Z2627,Z3632⟩,⟨Z791,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2784,Z4026⟩,⟨Z971,(R u121 Z2102 121),(R u57 Z2928 57),Z971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449577 ok2449577)
