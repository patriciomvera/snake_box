import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2448870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981379) (lf 57349) (lf 57349)) (lf 130303739125901) (lf 50583239802948) (lf 9408965512754617893054)) (node (lf 1187975) (lf 101717107859607) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 1270064576834289691) (lf 106115691372703) (lf 15638257833) (lf 15033491552)) (node (lf 11611218085) (lf 7969930299079227113608) (lf 67076786634802) (lf 11543273516))) (node (node (node (lf 4630585349) (lf 16644694136) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 9076798002144061472918) (lf 3187075)) (node (lf 7674638256168252833928) (lf 16711622825) (lf 6913024035) (lf 3244369)) (node (lf 1302559) (lf 12953526433) (lf 4501501009324950700074) (lf 10201096216)) (node (lf 100617059377319) (lf 1794243) (lf 17114783959) (lf 13087719478))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 11879702697) (lf 16846119067) (lf 3326223)) (node (lf 1286277) (lf 1126002723126591642) (lf 1062975421309026468) (lf 3285391)) (node (lf 1318945) (lf 55531042021381) (lf 15906726117) (lf 1597596)) (node (lf 468400752277372936) (lf 8707854109071898083468) (lf 8523833403) (lf 116560715481146))) (node (node (lf 6198790635083801870468) (lf 1532083) (lf 139103053766813) (lf 3195179)) (node (lf 118208171548823) (lf 69823350956087) (lf 9076870067985174806694) (lf 12482723847)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 69826438291503) (lf 11274838056)) (node (lf 129205167055019) (lf 14027399313) (lf 68727664902236) (lf 136352327729216)))) (node (node (node (node (lf 286727) (lf 17046683715) (lf 286727) (lf 286727)) (lf 1062946280693907620) (lf 6174711876) (lf 17114800353)) (node (lf 927837191354318982) (lf 9076626847213796245654) (lf 1843297) (lf 3342661)) (node (lf 120409073885339) (lf 140200551866551) (lf 15638241449) (lf 16643981319)) (node (lf 11611185285) (lf 8560262142083443753096) (lf 2023603) (lf 13892943916))) (node (node (node (lf 11074084997) (lf 17047347326) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 136903762043081) (lf 3285391)) (node (lf 369322658980085779) (lf 1531963) (lf 15772475619) (lf 3277149)) (node (lf 4228112407) (lf 581699) (lf 9224444023324234498218) (lf 117657945423896)) (node (lf 819750800968704134) (lf 1679437) (lf 16577650871) (lf 116560447045686))) (node (node (node (lf 13745036271621) (lf 136354743648356) (lf 13745036271621) (lf 13745036271621)) (lf 12953460909) (lf 68725987057755) (lf 3162395)) (node (lf 1237015) (lf 68723839311917) (lf 61029942616103) (lf 3187075)) (node (lf 35736342700049) (lf 125907840344261) (lf 16980484325) (lf 14228357204)) (node (lf 8560118009301034123400) (lf 909391) (lf 16980599019) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 12550824083) (lf 9298167940976811344076) (lf 3309873)) (node (lf 7895918115861830975622) (lf 69823216705591) (lf 66527500755017) (lf 548871)) (node (lf 2885984291) (lf 8486466157489704943750) (lf 16040911023) (lf 13892911144)) (node (lf 33538393350181) (lf 6107603027) (lf 16980599005) (lf 13423370312)))) (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 51682885648454) (lf 2072825)) (node (lf 5435957261) (lf 12416639145) (lf 53332622835744) (lf 3162443)) (node (lf 10805813403) (lf 35738356260913) (lf 16712016041) (lf 17046683655)) (node (lf 30239321546787) (lf 876611) (lf 1859795) (lf 125355869110316))) (node (node (node (lf 1613957) (lf 136353669906516) (lf 1613957) (lf 1613957)) (lf 35737416622121) (lf 136903761928345) (lf 3326217)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 59930162274341) (lf 3318163)) (node (lf 12819112095) (lf 1630403) (lf 68726792478765) (lf 138548666662936)) (node (lf 26940786663433) (lf 6241755205) (lf 1121531562716496056) (lf 138550679928886))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 12953460881) (lf 68725987057741) (lf 3326235)) (node (lf 30238650343447) (lf 1423205656265465900) (lf 495453140528414758) (lf 1277959)) (node (lf 10625612834976808763408) (lf 125908377247941) (lf 16980484269) (lf 15436316774)) (node (lf 32438613270563) (lf 1712209) (lf 17114816731) (lf 13087801408))) (node (node (lf 112711552966797) (lf 34638307680279) (lf 1826911) (lf 3178813)) (node (lf 2147688470) (lf 69823216672799) (lf 66527500738601) (lf 13422878792)) (node (lf 3615787041520735256611) (lf 44535120437257) (lf 1908913) (lf 125355600674856)) (node (lf 2213825486369090469900) (lf 14430150867) (lf 69827243663455) (lf 14228676692)))) (node (node (node (node (lf 106662426886276) (lf 139651399532616) (lf 106662426886276) (lf 106662426886276)) (lf 7449468967) (lf 9076798002144061571270) (lf 2040033)) (node (lf 3288604689) (lf 12953526441) (lf 6913040483) (lf 3293515)) (node (lf 121506572230797) (lf 35738289143856) (lf 7315742819) (lf 94568200896536)) (node (lf 56628540153895) (lf 1679555) (lf 16712130791) (lf 139649520484396))) (node (node (node (lf 188423) (lf 136353804124246) (lf 188423) (lf 188423)) (lf 35737416572945) (lf 4501428942933745877018) (lf 3211535)) (node (lf 1745043) (lf 855786745484361882) (lf 486444291670442020) (lf 3260781)) (node (lf 12819095703) (lf 55531042054213) (lf 68726792233005) (lf 12215091254)) (node (lf 57727649128457) (lf 14832738501) (lf 8389615707) (lf 13087752250))) (node (node (node (lf 79791760605864921497911300) (lf 139654889193596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959840803) (lf 12839492372788973043788) (lf 3195173)) (node (lf 47832447049751) (lf 35738356244511) (lf 9076870068535266394278) (lf 11543085063)) (node (lf 106113677910169) (lf 8412670172895966150788) (lf 139104127393965) (lf 94569274638376)) (node (lf 10994736881380318609451) (lf 12396576851988690042896) (lf 9372081034554964132026) (lf 117660629778496))) (node (node (lf 385041) (lf 34088551858198) (lf 53332690001951) (lf 3309885)) (node (lf 14564139161) (lf 106115691405487) (lf 136904835916005) (lf 14228185172)) (node (lf 24741763391493) (lf 114912455614661) (lf 1007667) (lf 139649252048936)) (node (lf 3984766962290204639244) (lf 14698569875) (lf 69827176546366) (lf 15033983072))))) (node (node (node (node (node (lf 155653) (lf 16644595832) (lf 155653) (lf 155653)) (lf 97318390243469) (lf 6174711890) (lf 2089213)) (node (lf 1302673) (lf 7010591510958326464662) (lf 105785658228184424664121374) (lf 3178821)) (node (lf 1270064576834265106) (lf 140200686117047) (lf 136904835915977) (lf 15301640199)) (node (lf 95119098552453) (lf 8560226109437932765320) (lf 2056439) (lf 13087637548))) (node (node (node (lf 4630618117) (lf 16912449615) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 9076798001593970114710) (lf 3195139)) (node (lf 1204243) (lf 16711622809) (lf 106993846205060452603936802) (lf 3342673)) (node (lf 4228128799) (lf 869299194036617376) (lf 15906726059) (lf 13087473688)) (node (lf 127005338443943) (lf 1925315) (lf 17114783927) (lf 109963377180726))) (node (node (node (lf 1368199) (lf 136354475212896) (lf 1368199) (lf 1368199)) (lf 12953460911) (lf 9224371956933029675162) (lf 3211543)) (node (lf 1745053) (lf 35738222026797) (lf 1062977070777794724) (lf 3309935)) (node (lf 35736342749209) (lf 97926681079912863791333380) (lf 16980484331) (lf 13423050824)) (node (lf 468400752277356552) (lf 663631) (lf 8255266875) (lf 117660227125306))) (node (node (lf 7379454317793297612932) (lf 1466515) (lf 123709890863261) (lf 3309867)) (node (lf 118209782145171) (lf 69823350956079) (lf 1908841) (lf 12483354682)) (node (lf 8265006124671624773784) (lf 127008023060679) (lf 13503516619794991923246) (lf 13087604776)) (node (lf 128654538801323) (lf 15101206673) (lf 68727664902204) (lf 138551351017536)))) (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 1062946280693907596) (lf 990910679573217476) (lf 2089185)) (node (lf 1187857) (lf 9076653869361651826838) (lf 53332690051105) (lf 3211591)) (node (lf 102815008776339) (lf 9371810785588751483038) (lf 136904835899561) (lf 16644104312)) (node (lf 15369347237) (lf 745549) (lf 2056419) (lf 116559775957036))) (node (node (node (lf 1155205) (lf 117661971955796) (lf 1155205) (lf 1155205)) (lf 1450033) (lf 119311441666201) (lf 3326211)) (node (lf 1237139) (lf 34638710399003) (lf 1053968771944571074) (lf 3342685)) (node (lf 6375596055) (lf 680003) (lf 1941613) (lf 123155503644696)) (node (lf 1035923583082487942) (lf 5436448837) (lf 9372063017957162926262) (lf 117659958689846))) (node (node (node (lf 22541666164741) (lf 138553766936676) (lf 22541666164741) (lf 22541666164741)) (lf 11879686289) (lf 68725718605909) (lf 3195163)) (node (lf 17044108140563) (lf 1423172670715281452) (lf 61029808365639) (lf 3219847)) (node (lf 53328528744465) (lf 112713432342661) (lf 15906676941) (lf 14362574934)) (node (lf 8560118009301034107016) (lf 1695943) (lf 16980599003) (lf 138550948364346))) (node (node (lf 112711552868493) (lf 1515685) (lf 8265136760400524181660) (lf 3195187)) (node (lf 1253401) (lf 69823216705583) (lf 66527500754985) (lf 1597447)) (node (lf 3422855203) (lf 1646665) (lf 9372022478413690945710) (lf 116559507521576)) (node (lf 59926672416805) (lf 5704933395) (lf 16980484317) (lf 1597519)))) (node (node (node (node (lf 1597573) (lf 125357748158536) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 51682885648406) (lf 16980582593)) (node (lf 2214731785) (lf 12416639129) (lf 53332488618016) (lf 3195211)) (node (lf 121506840682651) (lf 35738356260897) (lf 15638012073) (lf 17046757502)) (node (lf 56627600613411) (lf 876635) (lf 1859763) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 35737416605737) (lf 9150593986187843240088) (lf 3178765)) (node (lf 14161240211) (lf 4501275802401721630746) (lf 486445941139456068) (lf 3195235)) (node (lf 14966595743) (lf 1728707) (lf 68726792429645) (lf 139648178307096)) (node (lf 57727649128487) (lf 7315497029) (lf 2056315) (lf 139650191573046))) (node (node (node (lf 40134926016521) (lf 139653412798566) (lf 40134926016521) (lf 40134926016521)) (lf 3959873587) (lf 68725718556749) (lf 3178785)) (node (lf 47830836387863) (lf 1564735) (lf 468430992672604198) (lf 1278087)) (node (lf 10625756967207516225552) (lf 125908377182341) (lf 15906480301) (lf 16644276344)) (node (lf 32438747488291) (lf 53331750395977) (lf 17114816699) (lf 109964048269376))) (node (node (lf 918820095555379332) (lf 30239992635415) (lf 53332690034775) (lf 3195197)) (node (lf 1677901832) (lf 96114251527134608856825886) (lf 57731139051561) (lf 1105999)) (node (lf 1351717) (lf 468414498119122952) (lf 1071986469257216176) (lf 126455112319016)) (node (lf 3984712917445207425036) (lf 14698586323) (lf 69827243663423) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 14228774996) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 8191327264458147414166) (lf 2040001)) (node (lf 5436088337) (lf 12953526425) (lf 7181475939) (lf 3342667)) (node (lf 10805813389) (lf 35738289143840) (lf 7315742763) (lf 100065759117336)) (node (lf 30239724199971) (lf 1794253) (lf 16712130775) (lf 102266795671606))) (node (node (node (lf 319495) (lf 138552827412566) (lf 319495) (lf 319495)) (lf 11215841098488869093392) (lf 14967087323) (lf 3244303)) (node (lf 1286297) (lf 1126004372998078634) (lf 1062977070778040516) (lf 3309933)) (node (lf 14966579351) (lf 46734143692805) (lf 13429788191944845590604) (lf 12483526714)) (node (lf 216195324652584968) (lf 15906480325) (lf 8389615675) (lf 109963645616186))) (node (node (lf 92918464454789) (lf 3959840787) (lf 123709890977949) (lf 3211559)) (node (lf 84023517546408279781031942) (lf 69823350956091) (lf 8781695141208057757862) (lf 11543830572)) (node (lf 106113677893785) (lf 1630279) (lf 1957999) (lf 100066832859176)) (node (lf 10994736881380318601250) (lf 14027432137) (lf 2072701) (lf 123158187999296))) (node (node (lf 385031) (lf 30239925518358) (lf 69825498701855) (lf 3326269)) (node (lf 1269787) (lf 106115691405471) (lf 128108608659657) (lf 14362001415)) (node (lf 55528357437477) (lf 119310502125705) (lf 811091) (lf 100067101294636)) (node (lf 97318390292645) (lf 8043744303020015894674) (lf 69827176415294) (lf 15301640259))))) (node (node (node (node (node (lf 286725) (lf 16912449603) (lf 286725) (lf 286725)) (lf 130303739076749) (lf 5704925252) (lf 17114833089)) (node (lf 1302663) (lf 9076653869361651925158) (lf 105785658223678075989245982) (lf 3195205)) (node (lf 102815008792731) (lf 105015911309487) (lf 16712016101) (lf 15301927012)) (node (lf 11342749829) (lf 8560262138234951729288) (lf 2023651) (lf 109962706092076))) (node (node (node (lf 4630814725) (lf 16913129596) (lf 4630814725) (lf 4630814725)) (lf 16040452267) (lf 119311441764553) (lf 3227907)) (node (lf 1812127763) (lf 106115288604825) (lf 15504023779) (lf 3178845)) (node (lf 6375612447) (lf 1597507) (lf 16040943787) (lf 109961363914776)) (node (lf 127005875314855) (lf 1925339) (lf 16577781975) (lf 12214460470))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 106114751766697) (lf 1810525) (lf 3227927)) (node (lf 1745029) (lf 68723839311931) (lf 1892455) (lf 3342703)) (node (lf 53328528793625) (lf 97926681115943859833552900) (lf 15906726061) (lf 1278031)) (node (lf 6789194545579406164104) (lf 647239) (lf 8255135803) (lf 123157785346106))) (node (node (lf 1207006482650996740) (lf 12550856883) (lf 139103322218653) (lf 3178801)) (node (lf 118209782210711) (lf 69823350956063) (lf 66527500755045) (lf 12885426183)) (node (lf 8265006124671490523280) (lf 7896134315035445444742) (lf 16040943847) (lf 109962437656616)) (node (lf 1417261) (lf 1728595) (lf 68727664771132) (lf 139650862661696)))) (node (node (node (node (lf 9518817198302440767492) (lf 116561655005256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062944631225090188) (lf 1761367) (lf 2089153)) (node (lf 1140957193) (lf 9076653868811560468630) (lf 53332622934096) (lf 3227975)) (node (lf 120409073901723) (lf 9371810785588483047582) (lf 128108474212521) (lf 16912449543)) (node (lf 15369281669) (lf 876621) (lf 2056403) (lf 117659287601196))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 26941189365801) (lf 136903762043033) (lf 3350935)) (node (lf 1269907) (lf 33539064487979) (lf 1876069) (lf 3211615)) (node (lf 6375858207) (lf 811075) (lf 68726792478821) (lf 125354526933016)) (node (lf 1035927981531652230) (lf 6241787981) (lf 2039929) (lf 123157516910646))) (node (node (node (lf 40134925950981) (lf 139653278580836) (lf 40134925950981) (lf 40134925950981)) (lf 12953460905) (lf 53332555767885) (lf 3244315)) (node (lf 30238247673875) (lf 1423205656265465914) (lf 61029808136231) (lf 10200743943)) (node (lf 53330676293657) (lf 125908377215173) (lf 15906676909) (lf 15033663584)) (node (lf 1400875) (lf 1827023) (lf 16980598971) (lf 139650460008506))) (node (node (lf 95118293049477) (lf 12349489316) (lf 9298167940976811344028) (lf 3227955)) (node (lf 18143619768329) (lf 69823216705567) (lf 57731273269289) (lf 1105987)) (node (lf 2886000675) (lf 44535120453701) (lf 1958125) (lf 117659019165736)) (node (lf 59927477755949) (lf 6107619411) (lf 139105000063196) (lf 1695939)))) (node (node (node (node (lf 1204359) (lf 136352864600136) (lf 1204359) (lf 1204359)) (lf 7449468971) (lf 47834259308566) (lf 2072801)) (node (lf 3288473609) (lf 16711622839) (lf 15101272225) (lf 3244363)) (node (lf 10537361549) (lf 35738356162593) (lf 1925227) (lf 10470227992)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 1126035161941164210) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 9150593986187708924056) (lf 3195149)) (node (lf 1253523) (lf 4501284809600976371738) (lf 486445941139456036) (lf 3178861)) (node (lf 10671579287) (lf 1859779) (lf 68726792429613) (lf 11275567144)) (node (lf 57727112241161) (lf 5167947789) (lf 8523849851) (lf 105565599039546))) (node (node (node (lf 40134926082057) (lf 138555109113976) (lf 40134926082057) (lf 40134926082057)) (lf 3691405347) (lf 12839366271999406669900) (lf 3293473)) (node (lf 47832447000599) (lf 35738356244535) (lf 495453140528185382) (lf 11274616839)) (node (lf 106113677910173) (lf 7822338331541218279556) (lf 139104127590605) (lf 16912711804)) (node (lf 58827831861283) (lf 53331750395921) (lf 16846250171) (lf 13893107776))) (node (node (lf 918828891648401540) (lf 34638307581975) (lf 69825498701915) (lf 3244349)) (node (lf 17593863946248) (lf 96114251522628260181950494) (lf 66527500509225) (lf 1695879)) (node (lf 24741763391523) (lf 468418346611163144) (lf 1007715) (lf 136350717116456)) (node (lf 3984766962290204688396) (lf 14698602707) (lf 69826438225983) (lf 14362894422)))) (node (node (node (node (lf 872488965) (lf 15033172047) (lf 872488965) (lf 872488965)) (lf 4058562945784431853606) (lf 9076798002144061571222) (lf 1843393)) (node (lf 5436219409) (lf 16711688377) (lf 6778806307) (lf 3178833)) (node (lf 14832345229) (lf 35738289045536) (lf 7449960547) (lf 102264782405656)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 16712130743) (lf 105565330604086))) (node (node (node (lf 581639) (lf 139652339056726) (lf 581639) (lf 581639)) (lf 11215908654132681342992) (lf 14967070875) (lf 3260687)) (node (lf 1253509) (lf 1126004372998078618) (lf 1062977070778040484) (lf 3211631)) (node (lf 14966841503) (lf 55531042086981) (lf 13429720636300764741676) (lf 12886179904)) (node (lf 468400752277372964) (lf 13758931085) (lf 8523833451) (lf 12482895930))) (node (node (lf 110511187370117) (lf 11289668611578869858322) (lf 139103053766869) (lf 3309863)) (node (lf 100615582834835) (lf 35738356211759) (lf 9076843046387410583718) (lf 12214255623)) (node (lf 106113677893777) (lf 56630687899719) (lf 69826438324327) (lf 102265856147496)) (node (lf 102816082665643) (lf 15101206733) (lf 68727732019293) (lf 125357211287616))) (node (node (lf 647199) (lf 34088551759894) (lf 69825364451415) (lf 3211583)) (node (lf 1270046982769172498) (lf 140200686117051) (lf 128108608659625) (lf 14362402902)) (node (lf 55528088969221) (lf 128107668906121) (lf 811059) (lf 102266124582956)) (node (lf 95119232770189) (lf 1744981) (lf 69826371108926) (lf 15302418532))))) (node (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (lf 792728653582860428) (lf 50583239802948) (lf 2089209)) (node (lf 1433735) (lf 9076653869361651925142) (lf 9371954918371161129118) (lf 3227973)) (node (lf 102814874558611) (lf 105015911309471) (lf 15638241481) (lf 15436144742)) (node (lf 15369314469) (lf 8560262142083443769480) (lf 2023635) (lf 11543371820))) (node (node (node (lf 1122437) (lf 17046683727) (lf 1122437) (lf 1122437)) (lf 12819226791) (lf 123709622509769) (lf 3252619)) (node (lf 3422740499) (lf 9150449853405433495704) (lf 15772459235) (lf 3195229)) (node (lf 2080595991) (lf 565315) (lf 15772442795) (lf 116558433779736)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 16577781943) (lf 13893025846))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 53332555817045) (lf 3277079)) (node (lf 954848893111255172) (lf 68723570860077) (lf 61029942616135) (lf 3252619)) (node (lf 53330676293663) (lf 117111747322053) (lf 139104127639781) (lf 1695900)) (node (lf 8560118009301034123428) (lf 778319) (lf 17114833147) (lf 125356808634426))) (node (node (lf 95117487743109) (lf 12282388627) (lf 139103053652125) (lf 3211569)) (node (lf 6715326495144419672198) (lf 34638576148527) (lf 57731273498665) (lf 12886007872)) (node (lf 2617548835) (lf 8486430125394151096454) (lf 17114718439) (lf 11274936360)) (node (lf 59926403964965) (lf 5839167571) (lf 68726725247036) (lf 13422362691)))) (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 1062946280693858444) (lf 47834326425623) (lf 17114603713)) (node (lf 2214731789) (lf 12953526455) (lf 53332622934048) (lf 3342663)) (node (lf 120409073868947) (lf 1581121) (lf 16712016073) (lf 16912539772)) (node (lf 1368103) (lf 876623) (lf 2056371) (lf 123156845821996))) (node (node (node (lf 1351813) (lf 125358553464916) (lf 1351813) (lf 1351813)) (lf 35737416622125) (lf 123709622493385) (lf 3178761)) (node (lf 1728659) (lf 4501284810151336230954) (lf 55531981545509) (lf 3277151)) (node (lf 3468267126628559306774) (lf 1614019) (lf 59930565189677) (lf 126454038577176)) (node (lf 1384489) (lf 7315529805) (lf 16712016057) (lf 125356540198966))) (node (node (node (lf 22541666230281) (lf 136354877866086) (lf 22541666230281) (lf 22541666230281)) (lf 11879653521) (lf 68725987057749) (lf 3277083)) (node (lf 47830433718291) (lf 1423205656064114732) (lf 495453140528414790) (lf 10201653272)) (node (lf 53330676293649) (lf 125907571875973) (lf 16980484301) (lf 15302099044)) (node (lf 32438747504683) (lf 1958095) (lf 17114816747) (lf 12885450816))) (node (node (lf 112711552835717) (lf 1499191) (lf 9298167940976408625308) (lf 3309875)) (node (lf 17593863946248) (lf 69823216672815) (lf 66527500738633) (lf 1597575)) (node (lf 3422871587) (lf 44535120453641) (lf 1958065) (lf 123156577386536)) (node (lf 59927477723173) (lf 5839151123) (lf 2089087) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 138551887888456) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 51682885550102) (lf 2072769)) (node (lf 5435957257) (lf 106115288719529) (lf 8302034753247350751392) (lf 3260747)) (node (lf 14832345243) (lf 35738221944865) (lf 7449976939) (lf 92369177608216)) (node (lf 56628003282983) (lf 1695949) (lf 17114800375) (lf 138550008840236))) (node (node (node (lf 73735) (lf 125358687682646) (lf 73735) (lf 73735)) (lf 35737416605713) (lf 6376104027) (lf 3162383)) (node (lf 1286291) (lf 138001528610987) (lf 468429893160960036) (lf 3195245)) (node (lf 14966579355) (lf 1613893) (lf 59930162339885) (lf 11544002604)) (node (lf 26940786647049) (lf 7315628109) (lf 8389615723) (lf 12482797626))) (node (node (node (lf 79790579942186610048679940) (lf 139654620758136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3691405331) (lf 12839492374438441861196) (lf 3326241)) (node (lf 47832446984211) (lf 35738356244527) (lf 9076870068535266394310) (lf 11275395112)) (node (lf 123705863954589) (lf 8412670170696942895236) (lf 139104127590573) (lf 17046929534)) (node (lf 10994736874783114616866) (lf 53331750363153) (lf 16846119099) (lf 116561118134336))) (node (node (lf 139271) (lf 34088551858214) (lf 69825498701911) (lf 3277117)) (node (lf 2147688456) (lf 106115691405495) (lf 15638257893) (lf 14227767303)) (node (lf 55528088969251) (lf 468418346611146760) (lf 1007699) (lf 138549740404776)) (node (lf 3984766960640735870988) (lf 14430134419) (lf 69827176546398) (lf 15033172035)))) (node (node (node (node (lf 2483101701) (lf 15301640271) (lf 2483101701) (lf 2483101701)) (lf 11879702699) (lf 9076770979996205891734) (lf 1144052860462039232)) (node (lf 14026940553) (lf 12416524441) (lf 7181492323) (lf 3211601)) (node (lf 990879889489084556) (lf 35738154827808) (lf 7449960491) (lf 105563317338136)) (node (lf 88859811120685952352403462) (lf 1925327) (lf 17114783975) (lf 12214362166))) (node (node (node (lf 1122439) (lf 125359358771296) (lf 1122439) (lf 1122439)) (lf 11879702701) (lf 14698569883) (lf 3293455)) (node (lf 1745049) (lf 1126004372998013082) (lf 1044961022799544484) (lf 3244399)) (node (lf 8191210140627843104918) (lf 46734412128261) (lf 13429788191944845393964) (lf 1278019)) (node (lf 468396903785332744) (lf 15906480269) (lf 8523833435) (lf 13893058618))) (node (node (lf 110512261177481) (lf 1499315) (lf 121510733455517) (lf 3326247)) (node (lf 118207768879251) (lf 35738356211743) (lf 9076870068535266164902) (lf 12214919222)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 69826438324271) (lf 105564391079976)) (node (lf 129205167038635) (lf 15101206729) (lf 68726792364093) (lf 126456722931776))) (node (node (lf 9961593105864873607174) (lf 105015777091751) (lf 69825364418591) (lf 3277119)) (node (lf 1270064574955216914) (lf 106115691372719) (lf 15638257865) (lf 15033171975)) (node (lf 10773348923200854310916) (lf 8560262142083443769540) (lf 679987) (lf 105564659515436)) (node (lf 130303739125925) (lf 51132995625029) (lf 572024230268092478) (lf 15436636262))))))
set_option maxRecDepth 524288 in
private def p2448870 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a02198c04506610c963768324835b010c0d6436987960da21b2c3cb06c90d9e1e583668d671bd43594361878a0d821afc3c506bd0d86194836086bf0ca41af43a78dde0e9a009c013074d005e00b83a680331fe400c47d1900e0062391c72300311e8640180188f071e8400c47638fa200623a0c7f500311bae3ff80188d971d0400c46c98ffa0062363c80b00311b063b180188d731e0c00c46b78fd20062359c7ed00311ac63f580188d031bac00c43a187420062198c33100310c96192801886670ccc00c439987320062197c32f00310cd619a80188cf71a0433d465f8d02197a32bc6810cad194634086508c631a0431843958d620e5203fc6b100fd195635886548d4f1b0435c466b8d8e19aa322c6c70c891a36363868c8c7f1b2c31f44a38d96128a34cc6cb11510036365800c8d0b1b2c35b46738d961a9a337c6cb0d0919b636586728c6b1b2c31a46378d9218da324c6c90c91128e35984a2872b1a641ca425d8cde0972335c66d04b918fe335825c80ff18fc03f46378c6e01fa31dc63b00fd21b600b886c916b00e448648b384ca22ca349c3c90d2521de01b887682cb16940b248a78a26247a281c4290a05188e27288be8ad70994453456384a622d20cfc03b033d067601d819c89470cb425143d987860f621a1c327068514961e48562890b0f1c2424481878e1202241c3c709050d16193834480b300dc02c4057806e015a1b0c03d06c10d7e01e835e81b700e406d43cf879e15aa243c3090c450d56197835480c300fc03040e9808203a2073c04101cd06b611081ac8357010c0d541a9808606a21e6c3cd090d0fee19983fa86af0cbc1ab44ab866a12aa1b4c33106d10d96198836486cf0cc41b34063807e018a112c2250a4904de1e6813690fb010443e4945921e17924a1c5a506c6135a4a0c3e7127f035420942bf857e01fa311c5a30ba61802006c623001924f60cc81be9277113c2f04939815a047a49bc24b047e022249ac5d5057524ce19b84008d270e542b186930d961af2498c5a901ca0a1a497c6e301120994020804305051b8e3df86e2925b0994495c5d503be0aea463c5b50bc1130e2a684c288fb11fc23e88808843108403f436d891a0db4208465380fe0544210c6370d92194a20dc41b0b0e108232cc6cb0cb11e4e0c7819911a21e4a31ec2f3118e01fa15fc6c10c790ae615f858f057124a61ad838286b30cbc1ac430187ce100217fc30105fe0222493c5e5124b15dc200492387ce1052237c507097511b6237839b08d924862da85e48dc71b8c044456b894a129c2b545258a4a078a48fc24f00be072248ec4ff09b1246e1f68473082124662da85fa8d0f1b1c343469b8d360e52287c50f0b61245e1eb837486f710741bd8422922b08cc18f49138b1209b2488c44f0805243e2bb8402921b03440668626921711c421149098326134a483c0d504f118e631c807e920b12642674903866e0dca480c0c30ead23fe405871312021d5a2e3c8ff0b8e202c3898901816e030400c48ff8b8e1d5a47ec1a5050921b62c78583015621b41448227050d23ee2c788f9830e0a6413648f7877a130247ac4f7097923ce222840891e30ce447346958d2a0e52477c4310b6123b624580f091d7011c0e148e9829a03c2473c4b711cb15ec20248e386722222470c3390811237e19b840891bb015407b44fd89fa12f246dc555097923660bc81c28d2f0b0c18c4629872a18a434b48d780e2083a1a3c58d068e109420548d58c2a211a469c05501e5234625285a506c613ec26e45038b32140c0b248cf833209da466c26505ee0af2465c26104d9232603f82f5118f18f4360867e918b12941a684fb097d230e05f874891830b8418c424184820222348c541094e12ea121c25104860222310c6210d220e5245fc4990969224e2da85e282cb0d8c449859109b9058e0b1808302c922f604a8093063910f628b851d096504de09b843d090d22ee1f38412917315fc20248b7893213422bcc5790bf520b630a882c916b0ba413c48b3914e022408283070579229e0ee88a6848b0a6412248b1869a12ea203c3e90896101a457c5a9050d22b61b1842291571c9c024c0c30e29006e02488a500361b3c3918715016e0062454c6930729229e18282ba914b02ec42d48a385861f2a42dc6d30e82216a17dc2f905f5228623b85fa913f07c40fc851b03b5227616982bc9137129425d48998316155c25e48978a9212f244ac18704d9224e1b185a5083d22462da85350bc5223e2bb85e4911b160c15e4245848a06040e5488b8932139425b42fb85f60222145c589051522261f384048c971b2c32541c5848a060414c81c4910f091c126877e8cc31b2c33047f18fe20062442c6f9103602223dcc7b90dc60062441c2e90bf5220603f83950c721b2c349487f87e2107a43ec1350162039a43dc19909a121e60a6831c90ef01fc02c86370d9218ba320c4d10afa09ea316c07f0c5a190243ac337080921ce2a6818b097921c607b8047014121be0a6831a90db00640d580ab0511189e006807f0c461b2c31c4625801a189c312486b801a0e5431286c70d2921a61f3840290cf16ec2f1462b801a18b4315423b80fe08ec31b86c90cc921960c0826c90c7057c0ab808887470e8c00c48618332134442fc57d04ed2176209857f04f1216e05a80bd0031) (ReplayFast.packedGroup 6 0x7442f685830b660a34168818f014e19ac0b581bc83a31ef43db852b0aa215243be87c702f6239c19e81d1096925e6027814901ed25ce30187cc80fb01f446a495d8c2e1c7a46ac88d0e29115e3248456915306f400f81c0911b02dc06086f88fb71e3c0c5883e8d530b6c34b46a5842617e2350c055037d1a0e223848e8c9b12842694169807200dc07a407d8a0605a403e89570c4101f603e86218c06235212cc3ad03ab0eac204412b86660cd42ca407d92fe267c49c864d00fa051446e80f101ee04a409580cb024e012c248848f089a0f64350869f0c4a1a6412c85c303aa0ad226fc69b0c4218ac341825909be0d0a326c997029a193411882d7063919360a6867101ee012c46e88e912721932338c3c3078e1242326c14d12fe267c31b8639057e18ec341869d0d5e191c33886490c9a170c34c46718afe0f9c1f580db05aa2232326c97f133e1014324869907b20d0c248849b090a1604067864b84b218922abc3b308110856324869882d317044c4893905da267c0b482db0bf617e44c8898d042a122c2b0855f0aae1204356864b0d3219242bf83eb1325192620183b10809155e4cf83e71112100c1d884578c521aa422b448b931a18dc15f86a50d5e12041f3888908060ec422b421585b626444cf82ed127217044c4814d12e603dc02588a882d305a44ab8214867f196c35689a3033d05a60b482158c2e18543ed4169933e0bb449c85c1131225fc0b488dd01e203dc02588a9067e0bac2fc896b042a157c24582b50afe096412d84030c562572245c97f014a036c32183b58c9603fa19fc99f0b82262431c89a505a3262431d868d057e191c4bf82d101b60f9c23b84110b0217dc265836085a318e44cf800b07d6262c2028581067a074624d869882d325fc4cf82ed127217044c4816905d617ec2fc848b0ac208542af82130812100c2bf83eb12920abc07f864d0c9e19243148671067e0ed41d982d10c4a05d40f9416992fe267c17689390b82262431c863b0d1a05a42bf825304b2096c2018405001a1134245833b06821a644cd85f70aba25e20b4c2ed0b82262449c82bf0c8e18e432586370ce219944bf899f134e15ec1f383eb01fe26a406d88d301e6012c00681690c2e1f4c39e87d91356138c27881b50fba05c42ab81d10efd26ae0b4899f13560acc0b882d1031e064c3ef88d10fba239c19e84b50a5e1a624d5c1d102da08f40de49a98b82262417488cf1291269e4bf899f1312100c2c0844d09161a6428e85f6934b096412d800c9347170417489070bf626864c68480933f0cac1938404933b050c16c831a933724e431b82bf0d06191c1a180030096036c079499984620b5c18c49978c2e180c3f249958d5a12024c9c0ff12910bb62e0812505da03c24c8c23902920c724c7c143025603c24c6c3e9086e100a4b9c2db0b8226240a6897311d2237407b831d009608c415f864701b6002c12d83eb014a262c2c08499129110e61f4844708ea10e20b4c25902ea05a416882b285db170409582ec931718dc31c8683001a0fac201840507620d0a092c123024a17ea210c42102a526261e483c70bed26062e0847b05d912be0bb817d001a0fac2c084af0809140e28187770c221dd23b4c7691301261e2ad84d8930b030435c49818026005c35c45038a0626043d887310f96215430d87e3130a181c30c8859108a0b6c4374985858625a43cb8755130706244a349818c2225324bfc3e9088e100a176c2ed0bf511be1a4846e92fb0d2427d84ba92f717242a385ec929f063c064828c8fab1f544a748078026201a49cc039006e03ca2abc7d50aae17b42c585c90b9612ec25e80330dde005c038893892f30d84208497785c60b9431d497587b2188434e49738b820b6c450497182f612d24b7c14d0e991e9e3d38013002e1bc24b6c227035525ae2e088a092d30a544b3c25f04d925960c5826c92c7111c4aec44d0d35256e1eb83d312b1140e281895b12b9258631d868d06c1257e0cc84e70932134a478c4f311e1257642a861b0fc521b6009886c92b7140c308895a9017004c405495b8c2e1f824acc47508f622024abc04f029603da4aac04b037d254e1f580cd015122fe00988be92a30fac201494f802e004c37745038a0625363a980c1016e1bd2281c6110a061f2a4a5c0d511a525262e085f9056a085428f807f0d861492281c73112960b5412988cf10a2241c41d856304ee03240c78503102e24344a4494b8c0e21624a4c6191089251e05b8722923f02dc375490d829a237245fc0170d6d1a5e119869691530ba41298563111b1ff413b486d802e1ee2403c0170d911ff60ca880685cf0b9c3fe480b802e1bd2403c1911169200e0c88175037d1ffe39b82c30e750eee25f84bd07760d523fec253032a09da3b7c83f09e21dba3fcc3250d02189a3fac5a703551fc62eb84428fdb106c20e85a506cd1e862eb87a105791fae082830705711fa602d80a08fa3162444644df893a160226dc4db0b0a137a3d0c10f07411e0e00980170dd51d8e0ee86b301111d0600a886c80331c0400c47238e1e1f4237cc6cf0e451bd638587a08de31b7c3c146ef8dce1d8a375c6f90fe11b4e37e87408d971c1c37546c98da61b2a363c7050d911b0638986c68d731b5c36046b78db61ae2358c6f10d6d0e9e37a83a68d031bcc35843cb806a)) (q (ReplayFast.packedGroup 6 0x1ec24f5c2df028e0c6a4f4c2c508412796006868b06bd277611081e2849f09a408382bc8483093c12049c38302232a48fc35f0d1a1a521c4c3df071114be297891e9347097c14982889337034c067862692e3095412b800c92d70b842fd48e588ee17da420c53512e108a62cc84dd09ae08a40d4481f8316130a157c2b1014a0abc158851b01fe194434d4811889617923efc7510182268a3edc73901821bc23c9c0c10d611dbe28e85808e5f0f9c488472b85d225aa38cc8e5096501e603c842083a718b429c853108961a6a03cc1e7138201e427584f109c61f7c0e9872d0e5e12944398719058e183430e87330a421caa0e9c4f109ea13ac306861d03a627542dd844f0ede179416387850f32274c3bd825305d2241c13b87930f191dbe3c8884d058e24820e9c61d09c607940e9876f102221043ed854d1385074e12481d3031621cc2a684c3041e129401689a283a7113c12481e50c1a207c3fd884d1242231c0e9899b0a2e155c15a499b8b7617e416982e90d760a3c19147df80f213ac27a84f109c627044cd87df0e5a1cbc25288730e321c7c2dd89dd0d521cca4eec60b137a1caa4d4c5311101266640e89e48fbf270403c84f109ea13ac4d489dd0a56138c4cc86e70fa61f7c39e84a5138612ec0c680b7065d27764cc87dc93b316ec4dec44f0bc926a627884f509d6266c43349a38ea202dc365499d894a21ca4cdc2c5058e1f743e987df0efe15340c589c2923f126c4b8483f854e09b2135c26b041d1fde02580f28d771ce406080b70de11a0612d866f87d61602334c219042606f232dc2130d25195e2bd84d28b8b02dc06086808abf1a5424e86248a43113c4904485921e1782240c23105c60c6203cc079084319ac39d43db8cc218e21dac26d04c60f6a03cc07911a90e561a0817d11cd01e64e0807903cf1d240a9c0b701821baa03cc5bb0a42054c03c85e5089e0edc2258395061e187430686ff103a1fdc0f38846872b16ec29885170a5a1874306883f108e274c2fc82e90f59067e17485f880f3054c2dd82c70bbe067c03c438f8cd208f215ac53d05570e5435d41d38b7611d421c82ab123101e64e48939080610242bf83e907d60ecc03c83c312ae1a6c1ca86510d7614f42428341130218ac44080ff05d6074c15a419f82a6177c16385bb0a2e1464296819f067f18744ea419f871a0e3c49c8403081221a44ab83eb066e18340cf89810abe26a431d899b0c8a036c469419f909a1e644e9818b09861ecc27b887b10a5054e2dd85e30bc20b1c227844b08a6067c03cc61d133e24e4187881d0d321a5430686ad108e0bb40a98079009e03dc04c89b10382120441f89d313461eb20cfc61d12720e441c7830f0f1e1834124884705da10842af804f01ee03cc04c89b10382070c0cf8173107e15344e982090f5a073412982e9019a066415a83b5067d14864cc82ac83cf0e5435d86950d321a6c176815300f2013c07b80f3013226c40e081c3090214f40f381790c56096c48f44df813203da242c97f10d2255c47086990d3e1ab41ec8493091a051424244818b8a189412d83eb0b02126419f41538d321ab434d865705da1e1c0a982eb11ba03c407b85fb009612041f38889019e137a156c73d016e0304377419f8936171425983ff0b02094c12d82ad001a148432d855d033d1086176855f135210822afc2eb095f157c2fc4421884218e431d88dd01e203dc3378645009612bc4c58343001626f2257c49b095e12d24ccc5bb058a26642f185e5089e0edc22589dd133a27644f1878693cf1c44404888093cb1bfc3fb888093c708e44f0c149063d27661e4881d13b2277e305882693bb16ec28b89d913aa182c47f49db81821b024ecc2db0bf1275e09382b093ab1d3405b80c10031274e147825f13a309b44e7c18d0316273635b80b70e6d0f0e1e183c70919272e13186f093930cac19384009347094c4d149c787d2100a4c9c49d1325271629585df11be13024e1c4a509f612f23c3c939133e220236cc7870db21e044404703903e1fec3818880938301f44c249bf8c2e1d7a4c2c735016e2612456c5a5115926f644480da9353094c1748277032a17042fd898d0ac603344d483b50c7126ee4dc862511b3012c46c49b982ea06440de49b784ee1ff413c49b5829218ea4a7c94f01e926ce43980b701820cd22e2c04b02fa070a2e1c5770b861714324869a9363070c0b381c080fb01f44a3c755104b03044a344af82ee209425749af80e20f024a7c94f0381247e05282b28197032c078482584b6189240dc8250026005c391407d80fa206c393482d88e217ea40dc7c10c0620d440d85ed0b92172c3c1882d0c2e1f5c16d814d0d520c743c587490456235c0c4891e9037180c41a85510f161aa430b87d68f07206c3c149ad8b92172c3ea49ab846a070a281c5490f2107460a6831e80fb140c03e81d0934f0bc4177863883a307444d2c6170f69264e0bb84b492e709ac46b47b984be0a3c136466b816e0f6e06087b885a304a407841d18e3a25cc3df86150f8a053446e87bb03a213c427587c70f9215244bd84a512fa17b42e5886c83a3053446e87bb01ee012c47489790f7e074411981b70efa15442f6858b0b92172c43683db08de1f1c4738337078201c439d41d1819225fc3de86e1063a0b4c17082e305ca25dc3cd863904be) (ReplayFast.packedGroup 6 0x12da2f9c5810be6134255fc18d0d712af617082db0f350f860208043010a021c548828906150c161828088870f0f841c34abb812607021fdc43f07f52ae604e849087b709941ed468388ea1a0a558c4771561072e12081ca956f17e451a855d12b1230e05d88c2956b02ec3aa496d92da268a558c521089e2ac2559c937041d25b64b6828695632464189848e86570ca419587f308ee1042557c5490bd92ab63a8835d0e852aae01c803d082d1aae2c18aa488b3152428384bc87b70a3415d81ab844206aa159c0b5017a1bba158c2c513b1075e2c082b10566126c16b83db03ad0e4e35586c508b20e4c2924961891e0eb42238698878b0f144b04aa9801e1b4a37dc039007a248c37d4aa782ee1892552c5510bd92a8e0a3848e95430be434985f687e70fcc50d49d7938a17b2157c9d7055d05860b0826c926700c425f46f5888a24ca0b0c02f0de905660b0815901112a7e541839f0d8d2a7628b865a84cf145444040298b26069426e802904cd2a6e1fb859484cf099c1984a9995060e7c3694a9789ea13c4409435387b212321a8c35306a20e9c1cf832e952b0d344144a938082011420f4419802e1062548c04100860a0a232c84708ca1d5a547c12901e90e5e2b384d884830e5c12042ff872e0bfa497c397125d24de1cb893684870e5c12148b3872e22ca17dc39705f502261cb808890c70e5c4314529894a153445844a989521754294480b8b92172c4054a8d87ea286a545c5cd0bd92a260d880f4875b123c1d684908a07173428185ec85130994144419f8b82067a543c29111292a161ae841095070304145415b82b60c8a359c52b03e512761298276873f02dc145439d893a05c21cbc39d073e0e5c14580b70d652a060a7862c94a3066413e41838306294253fc1830056083a53ec44f11c129ee20784d2941311dc4508a09091d29e60bd862294ef0a444e14a75846e2202539c509030e2862538c699045e08dc31c4a6f84ae033413d4a6184a62982536c2c914d7113c2f34a6984fa03b40e04a6780aa0702417c76b105e13c441848eb91d60282218c20b040e14ac0b984b4885b10b421883648dff1c4430486fe94cb215c305884294c7181c426491780a6245a530c2e904ed02a606780a894bf0c8403c4a5d8682239a52dc91f099d09ae08a826a94b313bc5234a578212047a52ac44f08112946036820e85f317ec10d85f681df052c07741e185f2078415d49358a8212f2403c5d70f5f042415e45238a4624d21a3c2e105b61e6c2e687b10f5e0d1c23b814d091d1ebe2278806868f0b8416d879b0baa175c3d3858b068e11bc3d7434785c20b6c3cd85d50bae1e9c2e687b10bde29441a3814d07521b743cf82e3118e14b4247849312b2294e04b80f6868f111422783470f51191e15f864701b5294641e82e10f55290e42682e10f5d289e2a585411035288e0c48722930f063c4c34a1f8aa6151440d452983be15142b28528943704243f8491f8652247a1d2c0150749279e021804509b5262e4cf898a89170f1c245495b878e256a313c03b0c4d266e01c899a88fb0f1c23e47f987961fe24acc3c712b1247e1e3891e92fb209c4f3407d835e01f24a9c553143523de2dc88108e83095c4a9401180221d021d2c5d7074923d625288f4887316fc21c48bf894a25f2237c54b08dd22362d48a4290db13fc50f48298a92288a0a9c0c302a5208605d888c8a07154428147898f1222fa3dfc7bf10d9202e410880a86d3175447b4367808a0da200bc04506cd004e4148013002d1e860ef82c0813f027c03040179052005c36043a5821e09a400883a50f42289c16045858b0a12f2527c2f704ca0a1248fc47708ea247a526c5b30bd9292e22288e086cb01141b24a498a5624ea0d0c26503420c141424a4786721c62522c4ab0b29290e1fb80e3084529061eb814f092528fe2da85f6947b1d3c0608a2c9477031436446b381821aca51cc0c50df128de0208043051100a60e38029039103a605880e8946b0b8c2b085f89467232c4f44a31830a1b02517c0c30d9128b636380b70e9d28ae2e68746912f061c44b489185922242514c61b0ddd289e11181e2900f1ea40618738826b017c0e540e9826a03a23a3c26105790a2e3a3880685070a2c14147f58fea06a24e2c8210a9e150c405482d889e24442428577138a26f2221c3e50aee20b422148f78b9a175c40d43bf877e23da512c5b70a5a178a2afc49b0abd288e27b889a933b13dc4ce4a2188ce153c2f64a1f8aca12a44a14a19849a286250ec565095213623ffc66b0ffd286e12388d68f8723443e14a198532071a1dac1870769024e04b80930921195e32b8410911f16dc29885e28d5b113c447891089071ab42414627832a0644313429d853a09b250bc14d142b113c2474a138afe1052508c52d02ee21aa507c27501e503be02780ee941b0eac4404a0b889216e42f24a0985a605041914a0786320c7c4f582dd029e22022d8c59909f216c2502c239029e0c7a501c2e305ca2202500c42313ff0f9420148ef854623ba4fec5750bc127ee164831893f317b42c584bc8277107c20c813b0156039a319c6370c6601924fac5bd13e927de1f3841088170fc420549f58b7e22024f9c0d5120e15fc20949f1836e03da2a3c7bf0a8e155443647ed819211c43f649ef8a12225a4f6c79b0b76))) (q (q (ReplayFast.packedGroup 6 0x2b5423b849b11ce036c1ff8103814e160204bcad9029a05a403a85db012d03fe1488864812f053424784770926254417282db05c2034c04b809d01ea0c7c06d82cf0cda190a069c14d091e11dc338895105ca0b844bb8645028d032e31686a3047601541ec407580ea1d4c56c814d0d060c745608169063601d406581ed045e08dc119873f0e6a034c22289f90e9e293407f85bd093617ec25a847b09de0a2207fc44d12b22b22069c7350e7e2b040a68aa3091e124c12c88e107a61d3c4fa8897156e1d42065cad9029a05a418d88a500ea058c2ed80cb088a1cdc55285cd025e2702065c14d09262a8c0a7868315820c6c06585f90a6e23740ea40cb939215dc562853e80eb03fc15584450196034c03a8795089a2b640a68169020620542fd88a1026220e20a3c0db11d104c6238886f0be20b0c1c88147084101d62d985c1144217b421089c504c20e94084816114560b04148822301820c34098808300ea295a081c795088a27e44248339020617ec4508471107221bc16184210b9a051e54689d6820727e442485b30aea17b429584b881a7060455289531015032e07f82ab088a27e42268ad9029a05a40d7831b15820c74065812f0be20b0c0f6822f01a611c423d8477020617e4193814712b10c9e28a851d08320a2625c834110ee03da069c5fb095e15d4069412f829a0c745608445089a05a40d7869e81972b640a6831d15820c6c07f82ab088a27e4223844d02d206bc35581e50be20b0c0f6822f019611ec081812f028f0cb4069412f8bf211dc23d84711582220428a851d08320ce427784b2820715d406989f481972b0422289f9088e11342fe85fb0b6615d42de8a210bda150c06986930196051c3e340d3864e12e43fd40cb84c217ec2de85b30bfa2b04223844d029a1a4c4408963028e04843288a9f0196040c084812f14560b0406480d304460c344ee8837052216a414446ab829a0c74560831b089a11140b4869f8d3a17ec2fc847b042608ec45e80f68d3b176c2d9853f154a1e02155cad9055605340b48259829e05342498aa30d06075656089c904b20752155cad9029a05a407f849307a60f44247847708e229045518ac1035e176c18d88e1063a272411586a5058608bc4ad89f50a2a17e42ad82ab083320dc3e385cd151a288454f42ab8a9214242b940ff95b205342ed88a501fe1dd43b386d50ec20c6c18e86830d3a1d943558445089a1ad4238847b08ee1db434f85f1117a1d6420c80f5154a1dc4064858d055622b43b9469f8ec21b543b385db0d3e1a9629f86a504751aae3b2831d04561a0c3b086d50ece2a8c249814f07a207541d583af080215dc2bd85f90972156c3b885490a0e15ca34ecad9029a03fc341831d06361d8436a8767114a0dac21a869d088a113435a847108f611dc3b686ab0be21a7e161822f0eba1a7c44046ab863a1d8436a87670bb61d6429f8aa50d5617e42c68213083a08ec06488bd01e91ad622684450eea1d8436a87670bfa17ec10985b30b7a1a4c55781470ee11a7618e87610daa1d9c2ed848f092611c423b83d30eda1a74161822f0eba256c34fc5cd151a145451087688d3b2a8c29b85f90a7f17042de85bf059e19ec34d439188ee20e4400858b0b6617e455b855b0722213a257c671092217ec1ec85bd12c21a7a0eac3d90d3e1a7434c86370b7a12ba07fcad9029a19c40b485db114a21bc18e8233046208e40ea8445089a24344c0847108f611dc15f862d0cee188c167841908ee05340b485db0bf2156c3c480ff10021e5441c8ab7154a213c2c5839189fe250a07fc5f9029a19c423d807f0d8618dc35a80ff072214fa07fc5f9029a19c423d82bf0c9e18ec32284770d06256455b851d0d0203fc4a4825315b51e2640a87e7152e204c4ac85170a3a12d220ccaaf12f6162c2c685830b961064283846f10e61e2220cc4350f0a203c4ce8418930319c42ed849107b21a7c34e866d0c6e2604167490d921a2b62311c4450b6616f4552878112c507560a6831d047208c433881691546124c31b869d121a07541ec453f8ff6149429f862295b7036c0784a8d88c22a322f4c5e900f929362ed8623055614ac52685fa93f315240c3850913f12b6645288d486a718b44ac86a306a518c62aa85ec86e3102424980f7012e09641b883d900b218c43514a75911e29d256bc09301e92b564c5800b01b611dc44483ad06852b4e02580f694af118452b4ad18b9a2a92566c5370bf1281e2df84750bf527ae4f58a0694e308e45664a0794e2281a567c9eb111e29d45034acd846225f2029c0530c4d225e2808896959702ec3644897894a225a482c4e512092a8e23d8aa28a6f0c7424982130a6d2b2622686930bf9053e0a7831d013a124a44ac0b50d910a7e14f889495830f241e385fc8caf13b41ae86568fdb1fb42fd43d58a4a1a4c36283d50c591df63cb82c50ef9296e13481070f420e7a45bc199116d222e0cc8a608a6f027411d42ab8932139423a888b06720cf429b85f9156e157415585f1829e08dc18e45378b7a17c452d41478bb6188c155852b0a6e17b434d8445028e123a540c17d15810aae311888b067a0aac29f489989f6129444c4147828e2a0227cc039007609f2114c4f904512b1e0c981bc826304c41864ac587561002561c23313f508a625282289573026455c4ac18682) (ReplayFast.packedGroup 6 0x1fb42b145f181861d522d7ca13120d167605c8a3a8b370fb4209441d883a031606280b9145d157e21b83ed0821150e1ee8553135d107620e81e6894f129c49a4305860e0c12293c033065d014e0268052830b0614391403d807a00ec26941278a6612ca052c127014a0022069c2910a7e16a41368a9101c6034a255c527095514fe14888ae87f702cc1fd43bb92660eea29bc7c90f8e1f0c3dd43c3845e14da046c03701190d4e1e183528a6f0b2453a43d585922b3a097c5b5025d0f261e483d481b7097c06d40cb835e297a046c08d019514a6196855e80f306bc03c44e789ce22da014c58900510f1601e83c48a2b13dc29445118aa2287a287c549144d088611081a88a0b097c4e540e580820394044450392e209e2267c98f131a1e1a25cc31f0292280a257c261035e12061488006876b1f1c14883b48263122c098445783721784225865b093627c425a444d956a1cc20dcc4530371106620c874282c3050c0b0416f82f205d4312416b93c6120431c863f02d605bc0df44298e961e344d980b71551107630c8000883302dc3c943e1828626d21ecc1dd10c6047a1b4c3690f5e206a1e7c45b08c6296c2ea839e848309844b241358a26090409a808886ab0f741aa43c787a20e021d7c4530d310e46194832d099d0d2e1f38a84868f02ac0634327817a1c8a167c735030a1b220fbc187157d072e2d388fc82c7058c0c081850d6d058e3ac81890d7105860a48638814f29844c385f880372a2413e400193aa00040b0801b15b2058c0a68169029a0c6c56081cb133e029a0e5c14d10de07a418e414f823a083a053c14d063a03dc45e814f089a14fc2fd847b014d053e487814e82c7000400d81cb15b1006e0b08001114a0b6c00d81f70e3a2af4370829102c61d720fbc00102c2006c17082d304c22b640fb82a1145602b416782910fb50b3e2e6814d05a6000407b801f059e11142f687350a9e148c0848768859f05341b842a18f620a443bb41f78002058456c814d02d2058e0a68671029a2b4c17282e305c20b6c46e88e912ae03dc4bb8639036e1a1c322866d063e2b540bd82ce803705cc00d8967157900b6016835482c3113c2da800115b205340b4816302c2053c0e5c14d0395058e0b18ad905c207dc14ac98505221aea0fbc2e505c60b8422785b51562255c4748951131200220e5c1cb01ed058e000817302c5072e0db8878834317143a24163889e28cc490401b82e6232a000c5ef061e0ff400d8001128d016e4c1826c801300e43234007859227a41368985005e001a000cad90bde0c3c1fe81630002113c00d88a5029a0a542498a53089e16d41938a1708ee0b6c210826105c20b4c00481f70eb21e343bd859b126228dc14381a101c624bc35b818500b614440e541f784c2270c136876d0eb600bc2cd828701c61ae2004ca1708ee053416d842104c20b8416980090f1a1dec2cd8287019207dc3c2805501e907de2cd84290a1d002604b82db08420984136818b005e053433882e505c60b4c004859d050e02ac1e581f70d8d0a561708295029a0b6c21082d3089e16d41fe8a17092611c423b83d10f56166c004808b14821e8c214834705421dec193c2c90bc90a8636f82610e8e0aec43e81dd03be107420d8089016610fc08283310f4e11b4037855306960f02004c44f029a124c34182e10f4a1e7c36e82e505c600243bd82db08420b8450b84770f56166c36f87a50f3e1b740a6826105ca0b8c16985ef03ee290c2828873103e162c018812b015a1d1a004ca6d075e26a2000cad910de0584162842104c20a84136802f139e28b400380011309001e4e189cc800305342da8097005e17ec23d83c712ae21e411881f70002001c00486d1016e1fe2150c5ef061e0ff40b182a1130a025c227814d092617bc18783fd02c605a42da886f058a10842fd847b078e058443c822b047208c40fb85af07a20aac51e825983160962155c73701820a2605b86b68237062c08d820e84b315344398573041207741e7414f8bf60f1c0a7422380aa13d40e141f7889e16d434181b91102075629685e0837314cc2f041638036187a0b0c2c910dd053e5518acc828f119c31841318bf604be2bb85bd0b7e115c487401b8036275206dc0ad0b3a0a544b483e101a700bc095401b8c22006a053cac10d49025e39f80b701820c9203ac2130475006e03a8ad9029a05a400d8097089a111417182e505b60b4c0a68671014e0c4411b80f7019610842e68261057617b40e6852b03ed029e22281e505b60b4c0a6831f01a603dc04680a681a7053418f8671089a11140f282e305ca0b6c16980f70196029e05387fe8197007431940a78b9a098415d85ed039a1aca04bcad900ea05340b4849314a6034a028c2610575006e03a82db012e111400d842115a21e5200dc07505b62b640a6816905c60b942ed8671019604bc00d809501ed006e2ed8ad9029a01d416d82e505c605a404b84450ce2032c097844d05c20c7c167869d0cea19ec3438645133e03c407b896300a2024c00d847701b6029c1f58581080a126c1a1412f857e08ec33b82cf063d032e03a82db012e111456c80cb0472013c0e1842109e2140a065cad9029a025c2ed807505b605a417282e30ce20afc33b82cf063e18b431189770c8a1a1c223844d05c203c407b878711ba032c0dc804b0922)) (q (ReplayFast.packedGroup 6 0x16d40dc86d10e7e1d1400083fd01d6018c1ee806d018e028c03080af066e0f0422285e10a5a12c4083891903fa17e2057c4070a5212dc50884b280c303ac1fe874501ca1d3c39f86d100c601b406380a3002a107400083dd09e20e540d785b503720ef40358061015e02ac08389190bf20964238855b06aa1d4419c874309fe22b42b9838907061d2c49b849506b604fc18385110e71041e20e897909e20e5417082e505c60c4c078815f001101b600083dd0b6a06e4244800f031201bc1078937024200c44bc83c1088a178443484030a5a0fa4501806984b21a92031c26100d21074072874f09e20e542da81b90da21cfc3a283fd01d60a2c2eb874705a624642fc847100c6031c05183f906aa1fc422285e10a5a080a031c41d035e16b418780eb00c501a62ea87a080c7098400781890056083c106893703be0a2c2eb8747060e20fa02fc1e5083a039400080630a5615142a98825022601a40848105020e2a0c54f83a70ed224dc0b18115040e07743b1886307c6028402f8a590d6101a629588c7088a16d44c481e504c2000406080b700da0f2c16989190bf201a408f8141063a03dc4c7821301cf025411d40698002098429588c7088a01b4169891908e216d42fc80b701820c9407286c706620f2c35c8989040201a4160858b0b1a160c2eb8007052a0a44073813908462a64444890701aa0d044b880f104fa08640b040e7874e156c169833101d6022407382270846138454c86cb0a22035434e4113835e154c2a2852b01ca107400084890b6a231c2258453022603ec0848105020e2a0c54f83a7064a0f2c19884f1072a0cd449b814f123217e42ad811504b2263c52386cb01521ac427f843109b6135c0ee87f4829f04142a2855302120e9c49b810715060f2c19280e5153e03ec000848905ca0c4c08a80a9086207743b1886307c621c2054c9890afa15ec24d84990a5202a43524113883a14ac46384450b6a06bc13080e5000216b418780eb018202dc1e586c7064a13c403682d30bf2044c08f814102330c7412c845682270984102820100d20b042eb826d074e0c14153406d900e0ae41d3820107b1018e000806308b6118c1e7806d0226030400083cf03ca058c35c8247029d01b640d8a230e46077c036820c822710742228951139200041e7826101ca16d4463898902ae044c08c810506760f2c36384f1072a06e4296823f00020f3c231845b05a60c44355892d074e24dc105820f0ec605cc1f188ea82af030420e85b5131211144638951139200041e7846301ca0ff41ac83cb0d8e13c41ca81b90a5a055c11fc9190bf20d54101c4b103fb19a411f4157883a039436384f1072a0cc4222895104c2000416982e505c60c4418986ab0fa2253c0238055009e1ac43fc83df070605dc27f81bd03261b2a031c0e5104a018c2da841d000203040ab85f90ab602dc35c86c7048e1b7435884ef03570ce436a8a4682af09841708985016e12043ed406380c60b4c17082e505c60c4c20e8ad30b6a26240d780e5000225e407880f711ba032402380b702ae041419d83310d8e1ac41ef815f0da6002421383eb10ea0e020afc4f1133e21a44cd85df1325055e05b826101821f4415c83310de21ac414683df008606ac19784ff0705018e2da80e5083a00042d6830f01d624642fc84710ab624e412c80630182055c50d85910b0e0fe419987df0662010c2704157816e03041fe86c70d9612a41ab80c1035e098419a815703fa057c101893704da1fac15341fd80d20cd419881dd0ec607f4431828111660a9c0d4891309c10a061308583056e09b4270813f05020a9a0afc331058208242c1817309ae23c427f86b082af047c0af81570ec624dc10540638b6a17e42ad800107fa0424082810706761b2c254806306af0e9c4f3854309fe0d5a031c1050676041c2da85f90ab6246423881af126e044408a820b0ec60f8c0508573092e0df40314355880e10f42948695154e12da19dc00f00da062455942598b6a17e448c8a350aba08fe2da8989000212244bc898f057e133c357845310d22682072c6a301ca08fc125c9e9128d08fe00085ef07fa251c11f854d0316261428482470986096453f83df06a908fe16482aa81cb1a8c07282c9128d039607282aa82ff030435b40e58eb206bc20e80010b5a17bc18780eb03ca15344ce818b04820a9c0bf83df0a0e09642c284c3097a092c11f83370b1616444448429084e0394549865107b505fe20e893903ca1a8c4ce87df09d612b419d87550e8a05fc3a1433b883a24e40f286a3133a1f7c27584ad016e03044a385c50d6205fe2da805511ba28d4189831702c217e411181c113621964266817f06760dca3acc6a30eb21d963be82c911451d66351899d12f2108449c800109120b6c2e082c50bf621444c78a3509151c760a088dc805b0ef401646e98dd21a6236ec3df0a2615ca36ac5df08111ad60c089528d67005400786f88d572af422282e105a6248439c82c908b6118c3bd892b0f4d1a964c48699132a2a82351c61500011a7e1af89088d3b133413e465b88ee27ca328c307126d10de4498921076e10dc54e46478892190a322c265150d190e29c85310d3518fe51a823a883b10744a645f18be220ca319c54b097516be2eb83508a2303542d74369900e0da428888d68c6316d44c446238b82) (ReplayFast.packedGroup 6 0x15b42b7820e80c3008c1698061049e01942278313142a11c404185a10153030443486d28107098415d81df057a18042b3856d0ade0984135840304820f94522406185a6008c127806080cb008c16482d3000201942e980a90e26211c3cc875710c6077408882b880cb0b4c000806700e9008e1698001004605040a680650152033a032c06500460c540a481430552000406d858b0b66174c2ea85d70e22202400983a901ca232410b80830bc614d4426846f103213d453340e585ba18e447b888f0d31036e1698001019f01d4011814d00cf182c4ea40658002008c0a0814d00ca02a416980668153174c2ea85d7108e1e643ab801308c601c408f80ad13b5019e03380758eae093c4ed4067929a18244ea4065804605341698001061e028403a802305ba00040a681490286019403381608143174c47f406780ca18b403380a111ee190a050c8f7111e0ebc2f3408d88a601ca03ac261057a01d43038a6480eb1ecc06d885680e714e42f3406f8c32215a011c06f063e008c000823700e60aa447b888f011a179c29c8074811b223c47b82a908a601d61688074810716cc2e985e30ef21ecc29a8645109901d617a88c90dd219f2039c2df02d223dc4478073124e27242f383b3078501ce11b8001089e114c4cc860b12f9008e011806f84220c7a036c89b0fbd008e01186ad129a18644ea406b91ee289444084530a66179a011c2d105520004035897902d22324356806b035e16b41548001061e03ac137831f054e08e40b480f101ee2b4c4cf807f04ea09c40db88b50cc6008c1208a3d144a07641ce406b863e05a4034c0e701ed019e40086071011019637f870880bf23dc2f285e7124e27242db83b30c51008e3cc860b0f1d001e3ab860b0e990006033800700ca0c6c0a183190132008c351800109121c343e585c10bf2084c02f4067800e019c032c0230d46019400382db0dc21edc3e589210896114c03482e5111e0f0c25c40698d46008c16d87cb083a001c49084530896111439d87b70dc22af417182e500ca0ff407580690282052403c88810eba28941da40238d46251c003802300cf0c6c0a1831901321a8c03285b51242224c2fc844b08a6084c28b878680471a8c4a380670d46019401182e305ca0b840038921111e2244225845300d605243c3406b911e0c7c0b4823707861c0c322879e80cf1a8c032802305c60b94170800700ce05244a389210896114c0358a770d7501ae3bd86d90c8a28943c84065931216d4411402380d601b40a482e305ca001c0118921111e112c2298786804701ac036831502920b8c17282e10552107435180070002122438688050eee0f840b0868d00fe1b0c33086850c6a04bc24585f700460e3432485250af60fac1f384eb00122364469869f0019008e0378065011a000c01180f311120022037c06f0a2e14ec278817b03e206f40b6889e80df07e40fa81750a3e076a036c2e305ca1a8c003831f02d2245411b87770ece1d8449081d3112501ae35189470b6a262400086a30552019c4a380071242114c22588930b6a01ac17182e5091224e43c382bf00fe289428c85170d5e17dc4d083e7111216044c282e312720f84343806d11a603cc010834280db0b8c1f0868705ca0b8420e80ed019e05ac12e84f5000a0d0a035c9e31309019e003831f04560b8416986a300ce18c4034c0071242114c449831f01ee02544cf816905c60b940008489025e08ec4bb8ad311ba06dc0d8868710221e1c51285190a36262c1a188b902e1019e13087550f621e5c05b892d14460da202fcac1133e04c2003c001000e017c39d82c50c2a1d5202fc0010c2a251c162866b000f1a8c003805f0eaa0b2439b4061859205fa02fc94701820b24144800780020ff407581e500be1d543a286d10b6a001c2a2855305160184087810d018e003c0c4893700ce1cd4015820703ba022404583e30fd2050403489190bf20c744c7807480d31cd417084af0e71019e2a285530516018408680eb07fa043c063800f126e062407d841d0a56231c22585b50da21cfc072874f0e8a0004278802b040e077404483e3004e1c6405083ff028203c403381190bf1019e20e84f1072a16d40dc800109120b9408380a9020501862a285530516175c29588c7088a03943a7826100020ff4075874705820b4c0ff891908e21fc42c8858707f20fd413680c70e9600c401388e30e860f7c0308735052a144c494851080c310742da82d30bf2156c36885ad061e03ac0d78259054e1d4413f891c800f017c3aa83fd01d6018439a8181048e083c10481dd03be001c03180c7002a042c087808900d60a2a031c00f00ce01bc044810d0515001e39a8247030208240ef81dd041e16d4072874f00020ff418780eb00c6031c00a806907ba01ac04480ab000e0b4c2fc855b0dba15cc3a184e30355001e0908735048e16d4368874503ca0984003829505c225ac2fc84710ab604fc2b981410a020c7407b8751012a18fa034c015030217bc039828b0106175c1fc874705a60c3448c829108e204d43f88a4b0e85018e39a824714fd018602f875507fa03ac0308063015a031a031c06101ca1d3c2da81b90da21cfc3a280010912003c0c4802b041a083c0ef89370242043414583dd00620f0422289510bc221a420181070a5a0fa40344061883a03943a784f1072a)))) (q (q (q (ReplayFast.packedGroup 6 0x44417b86ef001e005436480bb00061aca088c6df15220a3c0888087010a020400780150dde000408ac8850227030c00780150d91044654882930d9d043e14786de820f0b4c13c41038a0e22c207fc5b90892178207bc5c1110503d629286c508ea11ec1e4869308a2124c0a5862c816314d40bd80b081e3098447c40e98a6a24ea073c5db0bd103960fd821f03c5038e334869281bf032446940dd8526097c06e896c81b715042a58a8281a70f5c24640cf8bca191c2f1409d83da07bc11140838296013c249809d0385008627a819906ba195c010891b09aa11e42be84a1093e217c13d821b01ae020a058c9fd096902a625284fc8053140401481ca814b0fdc06f841e8107245c440863907a60034026837480fb0ba4311407589da299a037c5d50b5d01ae2db81d480d316d448c85f9086e0c62032c477082d018e20e883500021cca02dc59f072d011e209841101b20f12011c8c5031a0cc2010c35d09d2134a00dc25f051e0a12005c123151d002616e822f13f5001e1a886328007054c000c0230c06017c004800307fa03ac000858f0ba617442e787650042206c3aa800704de002c00d8141029a019403e401b8b1e016c2e885cf0036206a003c755000e016a010c0090002174c4f4401b863a08ac2a98972800f16b418780eb008d0006004806900021d54162873a800301a43aa800900060b2439b80010b460c242b5892d0e8e29dc305896f0e9a0c7450b822b08e2121c2b3856d07b6018c05886c88003017c00482c90e6e001c0d7800112de00843a640078e721d1439f85ad0012000c18780eb054e1cd412089910e9e13c41ca806b04ae09540038143062e189c534400793220c7411888b5003500062448001000d01a6034824b001101ae0018991136d0086227840901ee00841b840698c1601a42d080c1016e0064391844f015101a613080c1016e04ac00c83310e4601040a6844f080602a450a83e51215017e303894c80130024011c00111fd002e1508777016e061413640098c162754437800380ea01a4000875710ae000c004840d004621642e380eb00de002c3e682c30f32017c2f58aa480bf171c02f400b8eae020c3bc825f05a6201c005852b00d6148c2d3801310a6051c2ac884d14f21e62005c757001617b2037c001004601a442c85c7014a01bc2f6406b900e0af415d852301d2004c146855913b9017e2f6844510d1002603480010046216416983fd01d61d5c02f85eb019e0024041877913820504035408384be0a4405b8a3104d9002612f800880bf000c03480010eae017c01188590b8e20244138711010617b40a6844508ce118418f8301091e124c009821108e602741d5826680070004034875701a60004011806910b2000c2f585c7014a097c06d87cd05862a943cc40db80d20004011885905a60022052c0690002008c052885880eb0004011807481a701a4000802310b2000c41e85c705a6033c12f80d30ef201ac0a68620819f1d5c052c2d30f660b543e682610013201c291854f0025000e0008069004621642e38003010617b4000806905a620f401188590b8e01bc12f80d30ef209bc2228313104e1d5c00587cd05ae0b644a880f112ae0022005c2d3001501be03480010046216416987b305aa1f340378a2a80eb01a430888588017045c515400380d200043ab8069014a01d4000802310b2171c51085ed08c2004c000806905a620f401188590b8e097c0698779029a002c00187cc801724b400540a580d2000401188590b8e020e23285ec80eb01a4000802310b20b4c3d982d50f9a28ac545806f822e1d5a035c551001724543cc400385b20b5c0a6825f04de01a4000883d1012209c38882d3063e23a407b80c9012a14fc3168009014a1de42e1800b00060fac12d823311ba075c4c540698c06008c4a3406588c62112030c6031095017e094812d1175011e35a82a68047008c1698001008e017c3e682d705b20b543d9825f00021f342dd82c51012209c38883fd01d623dc2f285e3088a114c030879900ca20f41f38069028201e407f877880d3000440488270e220c7c034877904722b4c538863b0a321604340864a80d306bc03440658f9a16ec16285e30a561794222875707fa01ac18f814100f21de4123806480d71f343ab85bb058a178c29585e5088a2024413871107fa08ac0328779047201e4035811b1099019612f853f0306038c360405f80be182c2dd82c50bca113c4ea405f80ca09bc01185db0f7a182c3e2824b029a0744108805f025a285202fc44f00020bd402f867e80cb182c03282d505621eb2032c60b0046176c37087bd0f6e1e6c3e282dd05be092c0a6844f0926074447b85e5124e02742db8a0c80c3223c1e189e11101011e0118047000210842dd82c500c226f44234061800201ba023c0230c0e10842dd82c5008e26f442140478002122453240238046011c40e814d0ce1011e00089de8047000405082d3000201d413082d300460aec15e806505920c4c030873703be07740238739142a11c4243856d0ade018c05686c880c70624031820e808f0184032844f0912008c18983fd01d6020c2d085970b3e1d2c219836707ce03541808337082a03d42498aad008e0f1a041c26105a6008c0308065057a02b413082d305760b2439b81dd03be0af418986c90312018c50a84710c02) (ReplayFast.packedGroup 6 0xee400785cd0bb600d400188fb05360c844e040038b160124001811b13de1d7a024c58b0006003c4f7876a8007171c007801d0aaa162c260834907720cdc2e6858d006a032c024888902361f4c3da87d900061c7c38e80e680070a4c07c80030f39012600e858b0aaa13041dc85c7001e12f401a85cd01960efc3e087d705b61a5c3c58571041d00d62c7826c803b171c2e585c90b9a0e7c54180350f7d003e2e385cb0b9217342c1858b06a2053c0fc84c10aaa151c1cf8a830ed200743ea80bf00921ee400786f083f300bc0fc85c90b9600bc1cf801d0c2e1bba0fcc0b9021d075e3ea839f150600720a7c5c90b960d442c58187098215541cf8a83003a23ec3774119887e11042ca409f8232075c0e4834d029e0e141bf8187031a02fc04f401f89da007a003c39b000d071621581c483eb117c1f941f18912187a0f4c48908d5078e244846883bf122423641dd87be27520edc61513a9076630789d483af10bc4ea41d58aaa055a0e9c12f028603ca053c2e9014d04ee0978143027507464dd81c1009e18ea0e5c5b504a60b1c1748563112623dc04682ae805304dc14b824d114e03240144183808a016402d415f82be10b40c141c98172008a065c29b019507160a180a4836f15240b24087810e0af20d8c35b120506b60df81e9038101f61f8812f0b29000e001807c8357000c2934135800604d20acc00302b104ae001812a834f000c19741a580060cd2092c0030741044e00183a2821f000c1cc40c980060bfa044c0030485021e00182fa810b000c044408186be1932020c47b024a123a01ac5830b1e007437787b904da1bc414c829b0d72003c37c401d8082007200ac6c90df2000406186ea801f000c2e082e904a60ccc19a833114c2158c4678907031e032408786d30846156c23885fe8007044c0438085010222140018015001e00d2001c61b00061c2a06ec4c501b9068e26284aa815302a43ef402980521f7a011c0230fbd016e02d87de814f029c3ef418591321f7a0c1c2290fbd05fe54a87de82f714543ef416d933a1f7a0b5c86d0fbd05a650e87de82cb23d43ef416390521f7a0afc5b10fbd055e45f87de80231314008414f918a1f7a0a6c1650fbd052e46887de828f069c3ef414583461f7a0a1c3630fbd04fe2b487de827315943ef4137834a1f7a098c59f0fbd04be2d287de825316643ef41238a021f7a090c5a70fbd046627d87de822b13fc3ef4111898a06b2087c4e10fbd03f626d87de81f713643ef40f389ba1f7a076c4d70fbd02562b387de80b312943ef4017898a005a022c4f70fbd010e26285aa8083000408c403f8896271a001c081010e021408a8015001e000c01ac6ef0002007641086c88007187400780150d9202ec0014019837a02540df4003810a0204043800f002a044400780150032000c2bf86b300021b9c48881228007003c00a801902261bac2d6810f086a007409086fd008a010401a870f089e2854249847100061b042d08a0080070f44238844f008a00fc020840307ca22b43ef800311be0e0a001c0030a26141c36b8705119e17d42734035801e005435981130dd6000430b86e6803f015449e401d821e003c00a85ad0d9200740618434803b1acc00e80ed0006033400780150032053437381450296048437e810f00861bb4379836b084a1bac4bf80590dae007c07980350e0e2344382839502ee189c4db88b50422070201ac0030dda1bcc01a88cf03320704108862d0c721a3c1af84d30af6127c10a401f808613c4275801e81e7000c02186ed0de606fc0cc87fd0e0e0e54468870480b3010c01f8299049a144c0e4401f8e0a2344383401d8006043c2d6827904f600740898434803b1bcc007801500321acc0a58035028a085c15f867705a60534373814102421bf4001810f010e0214040836b084a1bac07e870f02521b8c1668a2b01f61d0407986f3006a01fc33186370c5e000c376801d0096189a00ec043007e1b5c02c81c50532001400f801d0db60c8c115889e8253005400780030ac6181436040fd82961bcc0a2814d0dce000c021803f0dda003c00a844f12a203f44ec82c70d6e071436b87f70c4d03f62278951028a1bcc0a58035042e0afc33b864f0c5a0534376863d01fa231c29084390c860b2a090c10f001e00542d6840d145e10ca08bc14b15ad043e08b810f001e00540428045008204a437e841b08e204bc36485a102a61c4c09b83cd080610ec090412f800609bc022800f0082005443f813b13fe1baa094c00f002a21a408c411f8296124a08bc10f0d66003c00a8019023e045c37e411f888a003c00a8019023e1bac000844f0dce048e30b870e823f0114020841b08e2000c0438085010221fc20585a50b420cdc3ef8713026e03dc371811f123215e42fd85fd0e1e09dc2ba8a8b099214ac2a484b30e0904860428081010e000c07b86e30b06110c08fc2d30fa1045e001800f002a045c08cc1530d91045e4a080d511d9043e00a800f1595000e36f808700060aa408b85a3010a043c1858a91002a003c377808105260462087c6df022e000c2d187130b820104021810f05060b4c2d486fd1142187438041178dbe021c04280810086003c02080150a0a268c51b86b3051e045c377411b80022b6208cc6b3022f0004088ca2f1109000e36f80850102021c371800f002a)) (q (ReplayFast.packedGroup 6 0x1a3c33681fb0cbe147c28b85e3059607cc0b3819d02f20032012c47701220bbc17883c500ae131c266804c8043010c00282e901b2011c01287550e76008407c826111f21d3c0c2874901720b3c46540258186010c23b80bb1066250401240bb88ee2aac206832b01ae02ec2278152808f0364021800505de11dc14d829901f2030c073894106961cc4227804681f3008439a40e78ed6252c39340d9808617bc2d681f081af001417482e100860b4c23b88e5147e16cc2bb87e30f961d5413082bd020a022406b893f0e61035e14d815a8177001417782f105c211dc463848f0136123428b820707a603542cd8200816701ac463809b0a660d4a021c00505c2010c4ae86170565011e04d83e708020db4023409b8136123a049c0590979010e021800505de0bc423b80d5082e045c1e288d308ee035420b835b000a024413d818f0086104c2bb88e50ab603f417782f11556045c03f86c30cba15ec0ce816709c6149428b84b5008a048c3b84043800a11dc02180d50122104c20b827b0aee13344724043800a11dc021819909d6015c02680918afe09c4209404d809a09ea02bc4770af6014c208404d94f617ca021c5ef0b5a09bc2068043000a0ba417082d3134a09844df804d053e23e438f40538aea132c472404d8b9a098451582bb0346165405983fb017e28e2012c0bb0e61001632d8477081a13e4195885d114217f42bc80d901ae15dc2df85bd0ab609dc208818f04320d6c26680fd0792138c246802501ce01fc023820b0c5e19741d8837700a6015c002819c804b11dc45085bf09f2103419585fd0b7a217406c857904ee08642bb8411099a0f24246818f0ab60d6c07e84e3004a024c026408f811e0244248409b81361232069c55b01f9009623b88a10bfa15dc2de841106c21a3435f8524804311dc368873f09ea008401288a110ba17f42bc85bf0b7a036406b82770432014c1e4848d009b0ddc1d88692804b10341b583650da21cfc01084f50e5611dc17082f105de013420988bb0afe15dc2bd83ef07da09ec472818f0322014c2ad80fd01f20f5c0c580d306ee070c1d88025042a189431585170cea1a241c983450bc6210416540f98e7e014c36880e700fe081433286c30a4a03e4022852f0e9d03e611e8045038605f43a7404d85c21cf417782f10da21cfc01084f50e5611dc06a80d704e209d438a81d1040e03e4073807f029e012424783ad0cee1994361820b11ca05bc292857b07ce145c28f83930bc606c4026862502e205d416541b1838206b411e416f91420bc416988e508ee0be4368873f06d610341b280eb061e2a14208841301ae09d40d8873509ea074410380e700921244332836f038206fc0b7823c83a311dc0c58aba8363156c152824d024603f40a281590645062e23b8ab8830b16d4187893b089e14d44438a0882d7098c54d408181aa034402480350d1a0202085c9710a0609dc06681910019021e1348087021602120b0c17d12a9057e02c80fa81bb03744cb800101761cca034c1af106220bc0348183106905261638866828f066402a801f00ea200c0bc822d046a00d2067c3b70a2e07fa034c4eb0b5a06bc417805909ea203423780690f061f5c27180cf03b620cc0a388930a5612f425d814905c20b6c3d487c1024209942eb859507f206aa0a4c4e309d616b40d7882f00b2033c0ed88330fae2b0c439878a80d31f5c27585ad035e20bc27184f5101a033c0ee81db1066051c37b87ef02d604e42a0882b0ae608ac0af80690e4e1a4425380b5035501a6034831f05c60b940b08149112619cc1e283b70abe11520afc7d709d616b40d7882f019e076c41981471241033e27585ad035e20bc02c84f5101a11bc27187d7019e20cc2a4845900da06143c581ab02be1aa43e0415f95160e940a981e8819f16b40d7882f09d61f5c0678147859205b43c540cf89d616b40d7882f0fae1bdc3f7816d0f1616d403482e305ca28140a780ce81bf0b24214401b828e006a06ec0c31069005e151815e801f097c09085948007000c2d685c7083a0ab43098003801e0634001400f801e185c2e485cb03ae005c3f0810f01ba1d7c06f80b50e3d037e2a485c90b96075c0ab87d309ea000c0b985830b1601540df818f008a058c0d880f281bb061c00140178c2e003c0018017030e1d7a00bc617001e17242e581d7021e185c3f085cd0f6a17242e585c703ae000c0b985b30b06163c2c5818b0efe06bc1d4888b0f3a037438f846f11161e7427580170fa6088c02a822d046a06fc0c781d105a6037c14641d18f9e1b942fd85f908e21574446847d0fb1003e001800f03a2061c08d876a83a3000c0c585c7001e173408d87c10d521e2a0d0c1a103a1072e0d081ca819f068406740f5834203d2010c1a10041085e0d08974815f06840574215834221aa029c1a100a505860d08160842706844f5420d83420f52105c1a113e9081e0d08652840b068431342038342269a100c1a1110107fe0d082b483fb068431441fb83421a620fcc1a10d35053e0d0862c81f3068415f407f834201fa073c1a10c6d032e0d086948093068431d4035834222d200ec18f0035000e2e38003083a172c2e4858f0b16007447c87e10faa142c46d401d8006003c2e6858f003a09b414e829b0eea0c84073401d8006171c20e82ac800700742c585550982) (ReplayFast.packedGroup 6 0x19f434580010afa094c269835f128217d409682f28017066402a801f028e01d4401817914a208d411686250016012201cc055012207040d681eb0bc500ce194832d09a5009605a8617064d008656c8021033213ac06a864080432b640cc84eb14de19041c880d709aa218425084eb033200e4010821101a200941af868b0d1e00340a7804b09bd009610880d1007213ac0a38033011e0092019c09911b9009603f838e804301d445489e4802f07bc0f681bc80270cf449281b8801315341554007802e13c400380090026213401080250fb9008600b800709e20024009884d035e16b401080c3008d008608d882e8027005c00484f100c2063c2718199012a03f41ad805b0b1604c40038013082e1054238857f020e0362009c01709e200240d785ad002620bc00380d5017e1cb2009c00707ce24440334009802e00cc0cc8059000e16b4271818f0076016c0218013004201a404f817b000a0ab415588090011008e0b682aa8043005c00383e70026010c019819900b213c427a84e3032206540c780230b6a00842b1892311760d6c238847f01fa03cc1e2855b027e04e42b68587011617e4036846f010a0b8419b87d50f6a0c0408684450fe1008e00b80070b5a066402c818f09c6016c01985db002607c440487e510e60aac1648ac3011a223c47b82df04ea015c45d40138086066402c818f09c6016c00b8033000e0cfc00280130e5e20d2009c05900b6040c0bd846f0a5615042b682ab0026052407e87cd074a008a010c5b504ea09cc2fc85810042149425186bc8087066402c818f09c6016c0198007081a005c27a836501fa2064002855b00860cfc3e940438b6a0b842fc403383320164003801709ea138c0c78033102e016c02188188067066402c8007002e16b4271818f00b6014c0198859000a0cfc04f806900021f8a029c44d0067066402c818f09c6016c003801703b6001406e8756800f005c27a84e30332063c003805d00a600cc394880f1076058c0ea834f0c2e018c0eb80b50225018e0018aaf08c21d2a019c059025e052c0798817000606dc0b1803302d60cc202ec4f109c62a5c396883700c610ac09780fd014a053409f86c701c201741c3808480a7005c0c7819909ea13c40c581850366138c03e805301be230203ec199002e13d40c784f1031606142da800709c601f43ec8729017e20ac19f893b0a56024a03ec01709ea001c0cc818f02961c942718059025e03ec037c56d0125001e0c78199002e13d4137800700de01f404387d302961f62043c199002e13d40c7826f000e01bc278818b00fa0614271805305c22b0c214407d89ea13c40c581850b6a138c3ee80631486034a037c0eb09e216b40d7806f152e1f7441b8001105e109407c406f89ea16b4271806f025e052c0b487d3102e0004001816300d20d4422e8aae80df1f64407883b000205fc034406389e22a5c0a18836800f005c278800700c6185c4254063831e138c0cc8017000e2a5c2788837028603f42ad81d30b2616442c5812f01d613d40c5818504de16d40cf85f90bee14dc1698471024e0af2003c18f0332005c27a84f1031606140da84e300b2185c03180fb0ab6001c40b85b5141e17e2003c4e3033201640c7806301f6156c00b84f502d2185c0038873055613c40c5818503a611bc3f9883b1532072c2da853704c2175c08c889d0bf1018e00b84e3033213d40c78617000e016443982ab09e2062c0c285890b0604bc40787f3107611bc0e5853700c6161403681ab074a2a6409c81e101fa021c1bc82510ae5018e2da852b00bf24ec19f400789c6066400b84f5031e016443982ab09e2062c0c28007025e203c415883b08de040c295854102922a643a581c30a6d001e0cc801709ea063c02c84f10316061427180f302d2017c406880f102e001c2da80a70a6e098403e806f0bae01b406d81a280bf016407981d3039220aa00bc1d1002e017c15680eb00c6107448040178332253402f826f03a20ab420e87330252138c0d788ef1032005c2798a6283a3186c4a640d381a617e20e1c1f5021211c448c8a3f05a6156c3e880fa812702d403681ab0125068e1cf833080a716d417080530bf1067643982aa831713d42718183102620dc0a1809501f9061641e884d02962062087c10f024a078a039c2c914d614e42988a0b042500261648a0b0012083422880728167113c073847505f202ca0bec4f306720e540be40af872a02ba0bec0af080105c612482aa82df026c17c835282cf020c10b415f888e10020adc0050e5104ee41580050f51049e43e8422822f1704053410b89e20664273895f14de0d7c345810b001a25c410d817704f6006404040f987e204ea073c06b0bc214cc0fc40d9812a1802057c57b07d6049c05740bb88a612642598a810bba02ec05740d789d621ea05dc2570cdd02e62298556812313d4350408f862a2372032c4750b7e1a0c17c809b0082081a02bc1fb0905014e0c784e30ab61324097815e808f229438a8047000201362ce8748808f009439e4043800a076a012c005067d00862de876e800b11dc0108941008627dc002844c8043010c2f888c311560354032800588ee28fc0028091081a0cac2da802105de0ba417080250136023c0c584510892011c207858100a614741b0868d0195011e555841304f60fbc26683610d16))) (q (q (ReplayFast.packedGroup 6 0x113c51e800513921b342da84f1118e14cc2968a7d014611dc39480130b52295425880410022179403780ad059601ac00c83528027004c002c005016d004e05b809f147a16d422780411392179446385330a5a01bc05686bb00220b2c44580b0802302dc227809f00de19dc33c81fd0caa11d4341809b02a1003627884b1015e1012002c985001a113c51e88e1009a003402988a5015a001400980110f45004e05681710a26004c01380290d75009e227809f0b6a28f424c84e5127614ac2968533007a2724051891f120a156c2b0857312b20f4408f40138e36004602187b8800b10640568171089e027c51e8513000a231c009852b0a5a27244a88a55068212c40218a1900ae24e44bf8911031e073410a857f07390016289809f000a09bc05681710e52010c14c8061004e286400886f9025e05141fb80ab017d004604f85b5015a0444008893a80a70034026809f0b5a176c047400d80de00344df8776801b02e405688870fc6014c021805500b626b400685ec817f04d41bd8133027a0c8a056c0ad016f0cfc02e40ad806a027c05680b68177185c2f840b98c2e251a05bc9470c2e0172059c1fd042a193c080874081630ba4173819f140e1a4a056c5b501d228f2050c6170141029614c8984814301b442a409f810e017204cc01f0131005600f801480bb2b6404f82ac80a3028402840158042005202dc05b00b901f6065807d045a065453789ba80fb01f446c89b90149029e2da844908ea028a052c201042a0334077407d846a01f4100403f889e295401f8951090a25141d981ed0a62236410a40a3808205ba04fc00100690266010811280c701a403180fa80bb017402a400d823a003204ac15d0019017602e800c812704240064091820a0032047c5ef03e102362f785d88117076447f4081860623fa03fc13111fd004e229801280eb0fa40af406f823600d2035c5c10cd20bac2fc4067812a23fa032c60311fd017e22985390bc10136036894c801f0164007404982aa0032023c83b000a1ec201ac153001900c600f81aa805f01d43f1402b858e2762010c0c10019007e05b800c803b00143b640118a56015a006c04d0022023400f80210e7200743aa85b5001a1cfc368833f127600ac39d8a61033e03dc10c851701e900ae0158735053200743aa80f10e9e14d4033402180561cd4126800d024604dc01482970e86071c19f801d0eaa113c470802080570044017874f011a06bc018800d008a01640368753003a1d541fe85b5006a1ce401580a7008e1cec3a58049029603ec3a183bb0ab601bc0b985f90e2a024413a88d28093098402281af00da1d4c0c7822105720aec22085d50516152c0ab816501261d0c0b980910e2900d60068023003a1d541fe812104be0a3c14380490e76232c42d818d068d00c60068023008a00743aa80310eae00d439c82f70e76012616389d9067d00d600e87550b6a0b4c2fc855b001a0164137802b01f6089c0d4403185a6060c17e8303031e1cec24e8738805f004419f806d0ea613c400e8755089e02c40368753002200bc3a1801d0eaa113c035801309e20c3c006873f0da218343ab85b51242231c02080b30cf60b2c154803501d600c40328a5505a612c407185f8806b00743aa844f00d601b43a9801307fa077c278873f0da21c5403c839512a2050431584930d060202018c01d0eaa16d40b8800d022a113c14d80bd14120c8c3a58159025e050c0e2813f034a03b2017c01d14fa1d52015c06d0ea604c40978757008e1d2a00ec11b0c2e1cf200cc08b0032032400e4021830e1d3a00fc85b0e290036006801182361cf2006c06d0ea61cfc368830f0c2e1d5404685b500220a64147829b0e6a1ce438a84eb0042011c005888b0aba007c01585e511ee033c006807e80571cfc0368753061e185c3aa808d00220a3c39c829b0e2a0a6439a86d10016222c010855d003e011c16586770d4e00ac1c584070a7a0ce403f402b8e7e02e40fe401f8b6a231c2f1845308960b2c33d81f88023004430b8755011a16d402f40118a56185c3aa885b003e1d3c01585390a6201b43a987150c2e1d5404683fd0e7e1b4401780c704c602b447c826d0e6a05cc275800b0e720044466873b006a00fc1768201045a073c2b0819705d60872017c02f006209b42c984c0805705c44e889cf04c6015401586c8803f216c29586170eaa14d4296853300da1d4c30b875509ca126418783fd0e7e1b4401f808f02e6010c0248a5d0e6a031c051801e811f05c41fe80550056031c131826c811b18343ab40878c1a23fa040c44f09e205f40bb816680ff13c4085819902c101f650581ed01fd01d63988001106501c652484c080db01c40368821112a2352038c06d018202f438a406d80e2031403a806d01821d2203ac0c5016e1d24038c0010c360ab2036c0eb002a28a2034c1e513b9019e4e182aa80c707941124061848a0aaa02ec0710555016e2ac82aa80af08241554055841e0aaa029c551055501260c482aa808706041554035809e26aa00fc4eb03f60854333819309a200640de8669047900360be83390175002e0cc84eb14de0084005800d037e0064334804b0102294413d8971003d00360cc8a6f02f205d4006868b006a217c13e84d301aa0d7a01ac175033229bc0bc800d0436007c13d80d1006a08d40d0401f8436) (ReplayFast.packedGroup 5 0x7c03a826d018a00842c981e7034e01c2008c0030831003e01680228007185c0368003067d001e00387b880072294001400d800213ac4908017118d000e01a894d128e00042278003001a1ee400f8173007a025c03a86f9079613ac356848503da2b1c01f400d8002000c00680110e361c5c0cc800109d6113c01d800f02e606f4043852103da231a008c44f1392000c01d86bb001e007c000803d00ea0f2c005400f800a006a006c0130032014c2c9801a800b007c01081a48007007c0478021034a0182000c06d129a00040068035000600141f2800300b61bd4041400d914a0004008800f018a0a3c00680810f720c8c01e801f0132022c0728075021e014403c40118002017412f8121051e015c006801f00420264092812b011a0bdc527832300d20ae40488088801f00541564001800202da003c01f00e900064a6800700ca003c00e8035000e0ab400880010f621d6c164823306320b4c014822100a2009a000c011003a0ab406288a5000100a603f805900ce011407d4001806a000401787210d9a01ca007c01d0246006400780c5006a016400d802e804f27b44de401d800e021a00dc043004e0cdc295844f124a24ea003c035000e000c02d8083066e23ca007c12300b202d400c8043017a069a003c01b114a031409d8047089e231c2958031003a16d402086fb06561484007809b0e5e017c01581ef03da14c404e87ab014e01f400381bb009e012c02a401b805200dc3d8812f00b2011400d806b0092045c3e585d704c2024c03182c0806f00a4295812f018a01642da893b008a006c01b804902921e0c3e083f50bae09842ca4031803201ea014c059008a01dc018802881370164047806080ab07ec10080b3040609540cd8276805b00b402a401d803a1d6a007c15b0e3500160078004812b03c4002407180e20012047c9cf000902164e880048007000c0024083955e001203dc0a90009016602c8004808b0114002407782ca001203ac1f7000901be539800480d7143c0024061905a001202dc1630009015e4e9800480a723e400240498a820012021c4bf000900f60c680048077141c00240378a960012014c4bb0009009e25e800480471304002401b833a0012004c009000900660c3800480271434002401180460012006c12100920254064801b0109001606281e700de0ab430b894700de0ab4452804d016e113c51e809f000a272427888c70a6614b42da85e500de00440068037007601dc03d81bf036212c4333807503f5003600280b7089e28f404f89c909e2231c299852d0b6a179403780ad14fa003405380a30106039c4ac867b00d60b2a008c09f016e)) (q (ReplayFast.packedGroup 2 0x21c00480250012001400080a0800b185c3d8400180120014000800d0332003c27480330002185c3868731001602ea007c0030c2e205a006c6170eee025403787cb031e2982004c33f114a013400080130d7600140cc801109da16d4006844f007222aa002c005011e000c062800902e2003a009c5b5014a) (ReplayFast.packedGroup 1 0xba0cfc04388a500da253405c85b50002097c147808500060314003801f0f7200f40f386f90d621ab404e893a8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448870 : (runProg 6 (evenMask 217) (s2448870,get4 s2448870 0) p2448870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h64 h74 h81 h90 h94 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4097,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1112,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3263⟩,⟨(R u71 Z319 71),Z1375,Z2404,Z3613⟩,⟨(R (R Z623 u5 5) u14 14),Z1585,(R u120 Z2680 120),Z3926⟩,⟨(R u90 Z901 90),Z1866,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4003⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4127,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2221,Z3318⟩,⟨Z386,(R u90 Z1435 90),(R u57 Z2503 57),Z3691⟩,⟨Z705,(R u128 Z1651 128),(R Z2722 u181 181),Z3946⟩,⟨Z948,(R u101 Z1898 101),(R u121 Z3037 121),Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u120 Z1215 120),(R u101 Z2322 101),Z3390⟩,⟨(R u90 (R u74 Z483 74) 90),(R Z1498 u94 94),(R Z2592 u122 122),Z3823⟩,⟨Z758,Z1732,(R u120 Z2780 120),(R Z3967 u14 14)⟩,⟨(R (R Z995 u28 28) u148 148),Z1957,(R u57 Z3118 57),Z4056⟩⟩,⟨⟨Z188,(R u121 (R u90 Z1268 90) 121),Z2365,Z3519⟩,⟨Z526,Z1560,Z2646,Z3907⟩,⟨Z801,Z1788,Z2824,Z3985⟩,⟨Z1064,(R u120 Z2056 120),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4101,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1124 u94 94),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u128 Z3296 128)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1391,Z2435,Z3641⟩,⟨Z635,Z1592,(R u120 Z2686 120),Z3933⟩,⟨(R u90 Z907 90),Z1870,(R u121 Z2938 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1174 71),Z2257,Z3324⟩,⟨(R (R Z410 u10 10) u137 137),Z1447,(R u121 Z2525 121),Z3746⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1672 1) 37),Z2748,Z3952⟩,⟨(R Z964 u81 81),Z1905,(R u121 Z3041 121),Z4041⟩⟩,⟨⟨⟨Z152,Z4155,Z152,Z152⟩,(R u120 Z1223 120),Z2332,Z3441⟩,⟨Z493,Z1515,Z2601,Z3866⟩,⟨Z775,Z1750,(R u120 Z2790 120),(R Z3971 u14 14)⟩,⟨Z1021,(R u37 (R u7 Z1974 7) 37),(R u121 Z3136 121),Z4060⟩⟩,⟨⟨Z287,(R u121 Z1280 121),Z2376,Z3550⟩,⟨Z541,Z1566,Z2655,Z3911⟩,⟨(R u1 Z817 1),Z1817,(R u120 Z2839 120),Z3989⟩,⟨Z1087,(R u57 Z2070 57),(R u128 Z3187 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1137 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u7 Z338 7),(R u90 Z1422 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u74 Z679 74),Z1608,(R u120 Z2691 120),Z3937⟩,⟨Z919,(R u37 Z1883 37),(R u121 Z2942 121),Z4011⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4137,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1187,Z2269,Z3359⟩,⟨(R u65 Z424 65),(R Z1470 u157 157),Z2560,Z3756⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1698 65) 101),Z2762,Z3958⟩,⟨Z976,(R u37 Z1910 37),(R Z3102 u122 122),Z4048⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,(R u120 Z1228 120),Z2343,Z3449⟩,⟨Z499,(R (R Z1526 u14 14) u26 26),(R (R Z2616 u59 59) u179 179),(R Z3897 u14 14)⟩,⟨(R Z779 u14 14),Z1755,(R u120 Z2794 120),(R Z3975 u14 14)⟩,⟨Z1028,Z2011,(R u121 Z3143 121),Z4066⟩⟩,⟨⟨Z293,Z1353,Z2382,Z3598⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1572,Z2662,Z3916⟩,⟨(R Z833 u145 145),Z1831,(R u128 (R u120 Z2903 120) 128),Z3993⟩,⟨(R Z1097 u150 150),(R u121 Z2093 121),Z3225,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4113,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u7 Z1148 7),Z2217,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u7 Z342 7),(R u90 Z1431 90),(R u57 Z2490 57),Z3668⟩,⟨Z687,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 Z2706 37),Z3941⟩,⟨Z926,(R u101 Z1890 101),(R u121 Z3027 121),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4144,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1199,(R Z2299 u173 173),Z3384⟩,⟨(R u90 (R u74 Z476 74) 90),(R Z1494 u94 94),(R (R Z2566 u58 58) u178 178),Z3814⟩,⟨(R u71 Z748 71),Z1726,Z2773,(R Z3963 u14 14)⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z3111 57),Z4052⟩⟩,⟨⟨⟨Z164,Z4167,Z164,Z164⟩,(R u57 Z1253 57),(R Z2354 u14 14),Z3489⟩,⟨Z512,Z1556,Z2642,Z3901⟩,⟨Z790,Z1763,Z2799,Z3980⟩,⟨(R Z1047 u5 5),(R Z2034 u56 56),Z3155,Z4071⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2389,Z3603⟩,⟨(R u74 Z588 74),Z1581,Z2675,Z3922⟩,⟨Z876,Z1845,(R u57 Z2925 57),Z3998⟩,⟨(R Z1102 u150 150),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4098,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1114,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u71 Z320 71),Z1388,Z2406,Z3632⟩,⟨(R (R Z624 u5 5) u14 14),Z1586,Z2681,Z3927⟩,⟨Z902,Z1867,(R u121 Z2935 121),Z4004⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4128,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),Z2222,Z3319⟩,⟨Z387,(R u90 Z1436 90),Z2511,Z3696⟩,⟨(R u7 Z713 7),(R Z1653 u94 94),(R u101 Z2736 101),Z3947⟩,⟨Z950,(R u101 Z1899 101),(R u121 Z3038 121),Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4150,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u120 Z1217 120),Z2325,Z3424⟩,⟨(R u90 (R u74 Z485 74) 90),Z1502,(R Z2593 u122 122),Z3824⟩,⟨Z764,Z1735,(R u120 Z2781 120),(R Z3968 u14 14)⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u57 Z3123 57),Z4057⟩⟩,⟨⟨Z191,(R u121 (R u90 Z1271 90) 121),Z2370,Z3524⟩,⟨Z535,Z1562,Z2647,Z3908⟩,⟨Z807,Z1799,(R Z2829 u56 56),Z3986⟩,⟨(R (R Z1072 u69 69) u81 81),(R u120 Z2057 120),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1126 u94 94),(R Z2164 u122 122),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z334,Z1392,Z2439,Z3644⟩,⟨Z637,Z1603,Z2688,Z3934⟩,⟨(R u90 Z908 90),(R u37 Z1875 37),(R u121 Z2939 121),Z4008⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4132,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1182,Z2258,Z3327⟩,⟨(R u74 (R u65 Z415 65) 74),Z1450,(R Z2537 u81 81),Z3749⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1677 1) 37),Z2753,Z3953⟩,⟨(R Z966 u81 81),(R u37 Z1906 37),Z3050,Z4042⟩⟩,⟨⟨⟨Z155,Z4156,Z155,Z155⟩,(R u120 Z1224 120),Z2335,Z3443⟩,⟨Z494,(R (R Z1521 u14 14) u26 26),Z2606,Z3868⟩,⟨Z776,Z1751,(R u120 Z2791 120),(R Z3972 u14 14)⟩,⟨Z1022,(R u101 (R u71 Z1997 71) 101),(R u121 Z3137 121),Z4063⟩⟩,⟨⟨Z289,(R u90 (R u74 Z1328 74) 90),Z2377,Z3555⟩,⟨Z546,Z1568,Z2656,Z3912⟩,⟨(R u1 Z819 1),Z1818,Z2858,Z3990⟩,⟨Z1089,(R u57 Z2074 57),(R u128 Z3198 128),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1139 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3303 128)⟩,⟨(R u7 Z339 7),(R u90 Z1423 90),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨Z682,Z1609,(R u120 Z2692 120),Z3938⟩,⟨Z921,(R u37 Z1885 37),(R u121 Z2943 121),Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,Z2272,Z3372⟩,⟨(R u65 Z431 65),(R Z1472 u157 157),(R (R Z2562 u58 58) u178 178),Z3767⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1703 65) 101),Z2770,Z3959⟩,⟨Z977,(R u37 Z1911 37),Z3105,Z4049⟩⟩,⟨⟨⟨Z160,Z4161,Z160,Z160⟩,(R u57 Z1248 57),Z2346,Z3469⟩,⟨Z500,Z1553,(R (R Z2618 u59 59) u179 179),(R Z3898 u14 14)⟩,⟨(R Z782 u14 14),Z1758,(R u120 Z2795 120),(R Z3977 u14 14)⟩,⟨Z1034,Z2022,(R u121 Z3144 121),Z4067⟩⟩,⟨⟨(R Z295 u69 69),Z1355,Z2383,Z3599⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1577,Z2663,Z3919⟩,⟨Z864,(R (R Z1842 u44 44) u164 164),(R u120 Z2908 120),Z3994⟩,⟨(R Z1099 u150 150),(R u121 Z2096 121),Z3226,Z4087⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u7 Z1149 7),Z2218,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u7 Z343 7),(R u90 Z1432 90),(R u57 Z2493 57),Z3670⟩,⟨(R u74 Z689 74),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 Z2710 37),Z3943⟩,⟨Z928,(R u101 Z1891 101),(R u121 Z3028 121),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4145,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1205 u56 56),(R u101 Z2304 101),Z3385⟩,⟨(R u90 (R u74 Z478 74) 90),(R Z1495 u94 94),(R Z2588 u122 122),Z3816⟩,⟨(R u71 Z749 71),Z1727,(R Z2774 u56 56),(R Z3964 u14 14)⟩,⟨(R (R Z991 u28 28) u148 148),(R u101 Z1937 101),(R u57 Z3112 57),Z4053⟩⟩,⟨⟨Z179,(R u57 Z1254 57),Z2359,Z3500⟩,⟨Z519,Z1557,Z2643,Z3902⟩,⟨Z796,Z1765,Z2806,Z3982⟩,⟨(R Z1049 u5 5),(R u120 Z2049 120),Z3158,Z4072⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2392,Z3604⟩,⟨Z599,Z1582,Z2676,Z3923⟩,⟨Z877,Z1853,(R u57 Z2926 57),Z4000⟩,⟨Z1103,Z2112,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1121,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u128 Z3294 128)⟩,⟨(R u71 Z327 71),Z1389,Z2408,Z3633⟩,⟨Z628,Z1590,(R u120 Z2684 120),Z3928⟩,⟨(R u90 Z904 90),Z1868,(R u121 Z2936 121),Z4005⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1171 71),Z2251,Z3321⟩,⟨(R u1 Z398 1),Z1437,(R u121 Z2516 121),Z3742⟩,⟨(R u7 Z714 7),Z1659,(R u101 Z2742 101),Z3948⟩,⟨Z952,(R u101 Z1901 101),(R u121 Z3039 121),Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4151,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1219,Z2329,Z3425⟩,⟨(R u90 (R u74 Z486 74) 90),Z1504,Z2594,Z3825⟩,⟨Z765,Z1737,(R u120 Z2783 120),(R Z3969 u14 14)⟩,⟨Z1017,(R u37 (R u7 Z1971 7) 37),(R u57 Z3124 57),Z4058⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u121 Z1274 121),Z2371,Z3545⟩,⟨Z538,Z1563,Z2649,Z3909⟩,⟨Z810,Z1813,(R u120 Z2833 120),Z3987⟩,⟨Z1076,Z2064,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4105,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1127 u94 94),Z2170,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u7 Z335 7),Z1393,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨Z641,Z1604,Z2689,Z3935⟩,⟨(R u90 Z910 90),(R u37 Z1876 37),(R u121 Z2940 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1183,Z2259,Z3328⟩,⟨(R u74 (R u65 Z418 65) 74),Z1452,Z2541,Z3752⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1678 1) 37),Z2758,Z3954⟩,⟨(R Z969 u81 81),(R u37 Z1907 37),Z3052,Z4043⟩⟩,⟨⟨⟨Z157,Z4157,Z157,Z157⟩,(R u120 Z1226 120),Z2340,Z3445⟩,⟨Z496,(R (R Z1523 u14 14) u26 26),Z2613,Z3895⟩,⟨Z777,Z1752,(R u120 Z2792 120),(R Z3973 u14 14)⟩,⟨Z1023,(R u101 (R u71 Z1999 71) 101),(R u121 Z3138 121),Z4064⟩⟩,⟨⟨Z290,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2378,Z3557⟩,⟨Z551,Z1569,Z2657,Z3913⟩,⟨(R u1 Z823 1),Z1819,(R u128 (R u120 Z2887 120) 128),Z3991⟩,⟨Z1091,(R u57 Z2076 57),(R (R Z3209 u94 94) u122 122),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1145 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u7 Z340 7),(R u90 Z1424 90),(R u128 Z2480 128),Z3665⟩,⟨(R u74 Z683 74),Z1614,Z2700,(R Z3939 u14 14)⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R (R u121 Z2945 121) u122 122),Z4014⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z1194,Z2275,Z3373⟩,⟨(R u90 (R u74 Z469 74) 90),(R Z1473 u157 157),(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1704 65) 101),Z2771,(R Z3960 u14 14)⟩,⟨Z980,(R u37 Z1912 37),(R u57 Z3106 57),Z4050⟩⟩,⟨⟨⟨Z161,Z4165,Z161,Z161⟩,(R u57 Z1250 57),(R Z2351 u14 14),Z3473⟩,⟨Z503,Z1554,(R (R Z2619 u59 59) u179 179),Z3899⟩,⟨Z787,Z1760,Z2796,(R Z3978 u14 14)⟩,⟨Z1041,Z2026,(R u121 Z3149 121),Z4069⟩⟩,⟨⟨(R Z296 u69 69),Z1358,Z2385,Z3601⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1579,Z2667,Z3920⟩,⟨Z865,(R (R Z1843 u44 44) u164 164),(R u57 Z2923 57),Z3996⟩,⟨(R Z1100 u150 150),(R u121 Z2102 121),Z3231,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4118,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1151 u151 151),Z2219,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u7 Z344 7),(R u90 Z1433 90),(R u57 Z2497 57),Z3689⟩,⟨(R u74 Z696 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2712 37),Z3944⟩,⟨Z940,(R u101 Z1895 101),(R u121 Z3029 121),Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4146,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1206 u56 56),(R u101 Z2317 101),Z3386⟩,⟨(R u90 (R u74 Z480 74) 90),(R Z1496 u94 94),(R Z2589 u122 122),Z3820⟩,⟨(R u71 Z751 71),Z1729,(R Z2776 u56 56),(R Z3965 u14 14)⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1938 101),(R u57 Z3116 57),Z4054⟩⟩,⟨⟨Z182,(R Z1256 u26 26),Z2361,Z3505⟩,⟨Z522,Z1558,Z2644,Z3905⟩,⟨Z798,Z1773,Z2817,Z3983⟩,⟨Z1051,(R u120 Z2051 120),Z3166,Z4073⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2394,Z3608⟩,⟨(R (R Z620 u5 5) u14 14),Z1583,Z2677,Z3924⟩,⟨Z880,Z1864,(R u57 Z2927 57),Z4001⟩,⟨Z1108,Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4100,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1123 u94 94),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u71 Z328 71),Z1390,Z2432,Z3635⟩,⟨Z631,Z1591,(R u120 Z2685 120),Z3930⟩,⟨(R u90 Z905 90),Z1869,(R u121 Z2937 121),Z4006⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4130,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u71 Z1172 71),Z2254,Z3322⟩,⟨(R u1 Z401 1),Z1445,(R u121 Z2519 121),Z3743⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),(R u101 Z2745 101),Z3951⟩,⟨Z961,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z4040⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u120 Z1221 120),Z2330,Z3427⟩,⟨(R u74 Z488 74),Z1509,Z2600,Z3854⟩,⟨Z768,Z1749,Z2784,(R Z3970 u14 14)⟩,⟨Z1018,(R u37 (R u7 Z1973 7) 37),(R u121 Z3132 121),Z4059⟩⟩,⟨⟨Z285,(R u121 Z1277 121),Z2375,Z3546⟩,⟨Z540,Z1564,Z2651,Z3910⟩,⟨(R u1 Z814 1),Z1814,(R u120 Z2837 120),Z3988⟩,⟨Z1083,(R u57 Z2067 57),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1128 u94 94),Z2185,(R u128 Z3300 128)⟩,⟨(R u7 Z336 7),(R u90 Z1421 90),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨Z644,Z1606,(R u120 Z2690 120),Z3936⟩,⟨Z917,(R u37 Z1880 37),(R u121 Z2941 121),Z4010⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4134,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1184,Z2260,Z3351⟩,⟨(R u74 (R u65 Z422 65) 74),(R Z1469 u157 157),Z2551,Z3754⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1692 65) 101),Z2760,Z3955⟩,⟨Z970,(R u37 Z1908 37),(R u128 Z3096 128),Z4044⟩⟩,⟨⟨⟨Z158,Z4159,Z158,Z158⟩,(R u120 Z1227 120),Z2341,Z3446⟩,⟨Z497,(R (R Z1525 u14 14) u26 26),(R (R Z2615 u59 59) u179 179),Z3896⟩,⟨Z778,Z1754,(R u120 Z2793 120),(R Z3974 u14 14)⟩,⟨Z1025,(R u101 (R u71 Z2000 71) 101),(R u121 Z3142 121),Z4065⟩⟩,⟨⟨Z292,Z1341,Z2381,Z3560⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1571,Z2661,Z3914⟩,⟨(R u1 Z825 1),Z1825,(R u128 (R u120 Z2894 120) 128),Z3992⟩,⟨Z1094,(R u57 Z2080 57),Z3211,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4112,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1146 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u7 Z341 7),Z1425,Z2483,Z3666⟩,⟨(R u74 Z685 74),Z1620,(R u37 Z2703 37),Z3940⟩,⟨Z924,(R u101 Z1889 101),(R u121 Z3026 121),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4141,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1196,(R u37 Z2278 37),Z3382⟩,⟨(R u90 (R u74 Z472 74) 90),Z1488,(R (R Z2565 u58 58) u178 178),Z3811⟩,⟨(R u71 Z746 71),Z1712,Z2772,(R Z3961 u14 14)⟩,⟨Z982,(R u37 Z1913 37),(R u57 Z3110 57),Z4051⟩⟩,⟨⟨⟨Z162,Z4166,Z162,Z162⟩,(R u57 Z1251 57),(R Z2353 u14 14),Z3475⟩,⟨Z509,Z1555,Z2641,Z3900⟩,⟨Z788,Z1762,Z2797,(R Z3979 u14 14)⟩,⟨(R Z1046 u5 5),Z2029,(R u121 Z3150 121),Z4070⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3602⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1580,(R u120 Z2674 120),Z3921⟩,⟨Z868,(R (R Z1844 u44 44) u164 164),(R u57 Z2924 57),Z3997⟩,⟨(R Z1101 u150 150),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1158 71),Z2220,(R u128 Z3313 128)⟩,⟨(R u71 Z367 71),(R u90 Z1434 90),(R u57 Z2499 57),Z3690⟩,⟨(R Z702 u94 94),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2716 37),Z3945⟩,⟨Z943,(R u101 Z1896 101),(R u121 Z3036 121),Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4147,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u120 Z1212 120),(R u101 Z2320 101),Z3388⟩,⟨(R u90 (R u74 Z482 74) 90),(R Z1497 u94 94),(R Z2591 u122 122),Z3821⟩,⟨Z754,Z1730,(R Z2777 u56 56),(R Z3966 u14 14)⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z1941 101),(R u57 Z3117 57),Z4055⟩⟩,⟨⟨Z186,(R u121 (R u90 Z1265 90) 121),Z2362,Z3506⟩,⟨Z523,Z1559,Z2645,Z3906⟩,⟨Z799,Z1787,Z2821,Z3984⟩,⟨Z1058,(R u120 Z2054 120),Z3178,Z4074⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1372,Z2401,Z3610⟩,⟨(R (R Z621 u5 5) u14 14),Z1584,(R u120 Z2679 120),Z3925⟩,⟨(R Z889 u26 26),Z1865,(R u57 Z2928 57),Z4002⟩,⟨Z1109,Z2122,(R (R Z3237 u59 59) u191 191),Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448870 ok2448870)
