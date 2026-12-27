import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (lf 29140078370853) (lf 1827023) (lf 17248952545)) (node (node (lf 24740957888517) (lf 1032244) (lf 24740957888517) (lf 24740957888517)) (lf 103915460010125) (lf 123709622395033) (lf 3227941)) (node (node (lf 46732801122309) (lf 15033172047) (lf 46732801122309) (lf 46732801122309)) (lf 1396146124410372118) (lf 129757741613220) (lf 3342673)) (node (lf 8117288054694580748428) (lf 125908377182341) (lf 15906676941) (lf 3408255))) (node (node (node (lf 1409359877) (lf 10470015004) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 8265082710607389065360) (lf 3326211)) (node (node (lf 1302673) (lf 13087801408) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 53332555767837) (lf 3457325)) (node (node (lf 47830836387863) (lf 131955623329876) (lf 47830836387863) (lf 47830836387863)) (lf 136352328237224) (lf 130857387475110) (lf 3211615)) (node (lf 14966579355) (lf 44535120437257) (lf 131407076245678) (lf 12214919222))) (node (node (node (lf 13221798021) (lf 136350717116456) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 120960776315076) (lf 3162383)) (node (node (lf 5436219409) (lf 1597519) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 69825498701911) (lf 3359035)) (node (node (lf 18143619768341) (lf 16644866168) (lf 18143619768341) (lf 18143619768341)) (lf 21475369008) (lf 136905372803303) (lf 3424615)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 811091) (lf 15033171975))) (node (node (node (lf 40134925950981) (lf 136350985551916) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 123709622509781) (lf 3326231)) (node (node (lf 10403111059) (lf 1032259) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 1585320401457250336) (lf 3227975)) (node (lf 14563877001) (lf 1614019) (lf 9150634525732254580904) (lf 3359091)) (node (lf 7084274890716363292816) (lf 14832771277) (lf 2105565) (lf 100065759117336)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 10773096719422698307588) (lf 62127843418185) (lf 141303956250817)) (node (node (lf 9887797121270329483268) (lf 109963377180726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709974640019669132) (lf 9150593986187843240088) (lf 3260711)) (node (node (lf 117108525703317) (lf 15435874383) (lf 117108525703317) (lf 117108525703317)) (lf 104465886920854) (lf 56631493189671) (lf 3473749)) (node (lf 8117414157133615890572) (lf 1630279) (lf 1080994217999302828) (lf 3539327))) (node (node (node (lf 4630618117) (lf 105564391079976) (lf 4630618117) (lf 4630618117)) (lf 56628540137507) (lf 5839167571) (lf 3424517)) (node (node (lf 1433759) (lf 116561118134336) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 123709890928845) (lf 3375413)) (node (node (lf 84022336846697872777953286) (lf 15302574166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 21072592922) (lf 62129454243881) (lf 3318163)) (node (lf 1318945) (lf 12101532530700077023240) (lf 62129856716849) (lf 1105987))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (lf 57727112224777) (lf 120960574849172) (lf 3293455)) (node (node (lf 14026940553) (lf 14362001475) (lf 14026940553) (lf 14026940553)) (lf 132503030849709) (lf 69825364418591) (lf 3350935)) (node (node (lf 10330320810210796666888) (lf 15436071014) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 17248559295) (lf 136904835915945) (lf 3195245)) (node (lf 53330676293649) (lf 1679555) (lf 2039929) (lf 15435874311))) (node (node (node (lf 40134926082057) (lf 548916) (lf 40134926082057) (lf 40134926082057)) (lf 7181017131) (lf 136904298930391) (lf 3473689)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 9445746397716005191840) (lf 3408201)) (node (lf 1946378259) (lf 46734143692805) (lf 7449960547) (lf 3375481)) (node (lf 2885984291) (lf 13758931085) (lf 1810621) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 13892812828) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 62127843385361) (lf 3162371)) (node (node (lf 112710479093893) (lf 117659958689846) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 6376104027) (lf 3408169)) (node (node (lf 954848893111279762) (lf 16643981391) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282306713) (lf 13208337187768711561254) (lf 3424599)) (node (lf 2080595991) (lf 98531217821735768159698950) (lf 62129856897071) (lf 10470088732))) (node (node (node (lf 78582687194285503361908741) (lf 11274936360) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88859811120685952352403462) (lf 46734814781461) (lf 3490053)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 15101304989) (lf 3506485)) (node (node (lf 118207768879251) (lf 14362329174) (lf 118207768879251) (lf 118207768879251)) (lf 106115557073053) (lf 66528037642313) (lf 3440993)) (node (lf 35736342749209) (lf 128107668906183) (lf 13577312605488242360368) (lf 647175))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 10920940892388331929608) (lf 1540282755446358038) (lf 3490065)) (node (node (lf 1204243) (lf 1867843) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 122609909481630) (lf 3473729)) (node (lf 1261025489527668744) (lf 17248559265) (lf 132506789388457) (lf 3285391)) (node (lf 106113677910173) (lf 6241787981) (lf 25233924200) (lf 16643981319))) (node (node (node (lf 110512261177481) (lf 1695796) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 136903762043033) (lf 3244315)) (node (node (lf 29139004497941) (lf 126457259802696) (lf 29139004497941) (lf 29139004497941)) (lf 169328347856932) (lf 7181492323) (lf 3539273)) (node (lf 10604470418) (lf 117111747322053) (lf 62129722712109) (lf 3473785)) (node (lf 6644129827) (lf 8707854109071898083468) (lf 210015244632158) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 15302098972) (lf 1597603) (lf 1597603)) (lf 1026913085091496068) (lf 132505178579145) (lf 3260675)) (node (node (lf 385041) (lf 131953610063926) (lf 385041) (lf 385041)) (lf 7449468967) (lf 1810525) (lf 3195179)) (node (node (lf 17044108140563) (lf 117661971955796) (lf 17044108140563) (lf 17044108140563)) (lf 16711688361) (lf 130857454854310) (lf 3359067)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 69826438291503) (lf 11543830572))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 127005875298467) (lf 1531270608053633044) (lf 3383707)) (node (node (lf 3288473609) (lf 13422362691) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 14832738461) (lf 3424567)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 105565801250972) (lf 132506789404901) (lf 3539297)) (node (lf 35736342732825) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 14227767303))) (node (node (node (lf 22541129293829) (lf 123156845821996) (lf 22541129293829) (lf 22541129293829)) (lf 11879653541) (lf 122060287959190) (lf 3211543)) (node (node (lf 3422740499) (lf 16107044931) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 53332689952801) (lf 3178821)) (node (lf 10805780629) (lf 565315) (lf 136905372803273) (lf 3441009)) (node (lf 123705863938201) (lf 7315628109) (lf 17249018073) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 1867828) (lf 1155085) (lf 1155085)) (lf 59926403915789) (lf 136903762026697) (lf 3440925)) (node (node (lf 46732801155093) (lf 14227767375) (lf 46732801155093) (lf 46732801155093)) (lf 169328347742228) (lf 128108474179749) (lf 3342667)) (node (lf 10478164982626875768844) (lf 117111478853765) (lf 132507057823949) (lf 3219847)) (node (lf 1351717) (lf 778319) (lf 210015244632158) (lf 131951596797976))))) (node (node (node (node (node (lf 286725) (lf 10469408796) (lf 286725) (lf 286725)) (lf 24741763391493) (lf 1958095) (lf 17248952513)) (node (node (lf 42333143932933) (lf 105565330604086) (lf 42333143932933) (lf 42333143932933)) (lf 8707709976289488486564) (lf 136904298930329) (lf 3260709)) (node (node (lf 83418980732527781374738436) (lf 15034081376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170427993604118) (lf 1062977070777794724) (lf 3375445)) (node (lf 8117414157133615939732) (lf 7822338331541218279556) (lf 15906676909) (lf 3441023))) (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 8855378520966094717072) (lf 3350935)) (node (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 53332555702301) (lf 3178801)) (node (node (lf 47832447000599) (lf 136353669906516) (lf 47832447000599) (lf 47832447000599)) (lf 136351657033880) (lf 1908841) (lf 3244383)) (node (lf 12819095703) (lf 12101532530700077023300) (lf 1974385) (lf 12885426183))) (node (node (node (lf 1105927) (lf 11275321384) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 990910679573102740) (lf 3211535)) (node (node (lf 82209907429036952849055752) (lf 1695939) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 53332690001951) (lf 3391803)) (node (node (lf 13745439023113) (lf 1867902) (lf 13745439023113) (lf 13745439023113)) (lf 21475368992) (lf 132506789404873) (lf 3457383)) (node (lf 35736342700049) (lf 647245) (lf 811059) (lf 15033491552))) (node (node (node (lf 22541666230281) (lf 11543756844) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 119311441764553) (lf 3375385)) (node (node (lf 84672462880915) (lf 1597566) (lf 84672462880915) (lf 84672462880915)) (lf 3557187603) (lf 1585320401323032608) (lf 3260743)) (node (lf 7969714099905612644488) (lf 1630403) (lf 9150666052579047833768) (lf 3391859)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 2105533) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 62128917192781) (lf 141303956119745)) (node (node (lf 95118293082253) (lf 12214460470) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 9150562459341049888920) (lf 3309863)) (node (node (lf 117108257235077) (lf 15436734566) (lf 117108257235077) (lf 117108257235077)) (lf 12953510057) (lf 61029808136231) (lf 3490133)) (node (lf 2214846491) (lf 56630687899719) (lf 1957999) (lf 10200743943))) (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 6107603027) (lf 3449251)) (node (node (lf 1695903) (lf 117660629778496) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 15101305045) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 126458199326806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 21072527386) (lf 66527500755017) (lf 3342687)) (node (lf 18144022470681) (lf 12101532530700077006856) (lf 13577312605488510992464) (lf 1597575))) (node (node (node (lf 581639) (lf 11543273516) (lf 581639) (lf 581639)) (lf 10920688686960707141640) (lf 990910679573102740) (lf 3326223)) (node (node (lf 11879587985) (lf 14362894422) (lf 11879587985) (lf 11879587985)) (lf 132503030849705) (lf 105784551419033653416149022) (lf 3375425)) (node (node (lf 1261025489527685140) (lf 136355548954736) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953559217) (lf 128108608430249) (lf 3211631)) (node (lf 87045020344130017658339344) (lf 13826097346) (lf 25233924200) (lf 15436144742))) (node (node (node (lf 79791760605864921497911300) (lf 1597492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736874783114616866) (lf 123709622509721) (lf 3490073)) (node (node (lf 29139004465171) (lf 117661166649416) (lf 29139004465171) (lf 29139004465171)) (lf 417827) (lf 9445746397716005126304) (lf 3424585)) (node (lf 6107144219) (lf 46734412128261) (lf 7449960491) (lf 3408249)) (node (lf 6644080675) (lf 15906611405) (lf 17248919773) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 62128917192721) (lf 3195139)) (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 6241869851) (lf 3424553)) (node (node (lf 954846693886673028) (lf 16644694136) (lf 954846693886673028) (lf 954846693886673028)) (lf 16711606441) (lf 13208364209916567142438) (lf 3473751)) (node (lf 6375596059) (lf 127008023060679) (lf 69826572574767) (lf 11274616839))) (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 51132995510293) (lf 3514795)) (node (node (lf 1140957193) (lf 131954281152576) (lf 1140957193) (lf 1140957193)) (lf 35737416605737) (lf 14832804045) (lf 3522869)) (node (node (lf 100615985504407) (lf 15302656096) (lf 100615985504407) (lf 100615985504407)) (lf 12953559213) (lf 66528037642281) (lf 3473761)) (node (lf 53328528793625) (lf 119311039013061) (lf 13577312604388730732592) (lf 1695751))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 10920940892388331913224) (lf 1540278906820018198) (lf 3358995)) (node (node (lf 1543675923) (lf 1867971) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 1843297) (lf 3506497)) (node (lf 10268893333) (lf 141300197630113) (lf 136904835899593) (lf 3309935)) (node (lf 123705863954585) (lf 5436448781) (lf 25233924200) (lf 16644104312))) (node (node (node (lf 110512261243017) (lf 14227767348) (lf 110512261243017) (lf 110512261243017)) (lf 26941055131685) (lf 123709622493385) (lf 3277083)) (node (node (lf 46731190542357) (lf 131954818023496) (lf 46731190542357) (lf 46731190542357)) (lf 169328347856916) (lf 6913024035) (lf 3195211)) (node (lf 1286173) (lf 125907840344261) (lf 62129722466349) (lf 3506553)) (node (lf 11208532131) (lf 1695823) (lf 25636626542) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 132506252353741) (lf 3285391)) (node (node (lf 385055) (lf 136351656640566) (lf 385055) (lf 385055)) (lf 11879702699) (lf 53332555817045) (lf 3244331)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 16711688345) (lf 1071984270166769830) (lf 3178845)) (node (lf 14966595743) (lf 1646665) (lf 110620845065368920025317422) (lf 425991))) (node (node (node (lf 13221601413) (lf 15302197288) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 12544200348022960848916) (lf 3178761)) (node (node (lf 5435957257) (lf 13423370312) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 1826911) (lf 3473719)) (node (node (lf 118209782210711) (lf 15033417824) (lf 118209782210711) (lf 118209782210711)) (lf 105565935485086) (lf 136904835916005) (lf 3195235)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 14228185172))) (node (node (node (lf 40133315338245) (lf 15302230060) (lf 40133315338245) (lf 40133315338245)) (lf 11342749833) (lf 118761685827734) (lf 3227927)) (node (node (lf 82814444134824463330082835) (lf 16107724912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827497287824) (lf 53332555735073) (lf 3195205)) (node (lf 14563877013) (lf 581699) (lf 136905372803241) (lf 3457393)) (node (lf 123708011454621) (lf 7315496973) (lf 16712016089) (lf 92369177608216))) (node (node (node (lf 24740152582149) (lf 15435874356) (lf 24740152582149) (lf 24740152582149)) (lf 11068532859376786292772) (lf 119311307448473) (lf 3490077)) (node (node (lf 29139004465157) (lf 14228774996) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 129757943210180) (lf 3440973)) (node (lf 103914654638229) (lf 125908377247941) (lf 132507057823917) (lf 3416479)) (node (lf 24741763391523) (lf 909391) (lf 17249018097) (lf 136349643374616))))) (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 1712209) (lf 17248821441)) (node (node (lf 42334217674757) (lf 12214362166) (lf 42334217674757) (lf 42334217674757)) (lf 8707655931444491223180) (lf 136903761928345) (lf 3211559)) (node (node (lf 117108257235091) (lf 1867855) (lf 117108257235091) (lf 117108257235091)) (lf 1396146124410372118) (lf 1892455) (lf 3391829)) (node (lf 8117414157133615939724) (lf 8412634141899923931268) (lf 130307497500845) (lf 3473791))) (node (node (node (lf 4630585349) (lf 11274715176) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 8855446076609906966672) (lf 3391749)) (node (node (lf 1302663) (lf 12885549120) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 51132995575837) (lf 3260721)) (node (node (lf 47832446984211) (lf 14228111444) (lf 47832446984211) (lf 47832446984211)) (lf 136352328122520) (lf 66528037642343) (lf 3277151)) (node (lf 14966579351) (lf 12101424440460528091144) (lf 62129856946281) (lf 12886007872))) (node (node (node (lf 73735) (lf 11543150636) (lf 73735) (lf 73735)) (lf 57727112241189) (lf 120960776315028) (lf 3244303)) (node (node (lf 10805715081) (lf 14227767363) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 69825498701855) (lf 3440955)) (node (node (lf 18143619768329) (lf 131956831289446) (lf 18143619768329) (lf 18143619768329)) (lf 175926222913568) (lf 132506789404841) (lf 3506535)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 679987) (lf 1867783))) (node (node (node (lf 40133852274697) (lf 12214255668) (lf 40133852274697) (lf 40133852274697)) (lf 3154485291) (lf 136903762043093) (lf 3408153)) (node (node (lf 1220629) (lf 13422420040) (lf 1220629) (lf 1220629)) (lf 450611) (lf 141302345441489) (lf 3342663)) (node (lf 1269787) (lf 1613893) (lf 7449976939) (lf 3539315)) (node (lf 1335331) (lf 14832738501) (lf 1941725) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 62128917192777) (lf 141303419248833)) (node (node (lf 112710479126669) (lf 13893025846) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 9150593986187843141784) (lf 3326247)) (node (node (lf 117108525670533) (lf 16107044943) (lf 117108525670533) (lf 117108525670533)) (lf 12953510041) (lf 13208364209916567371846) (lf 3539285)) (node (lf 2214846487) (lf 98530627489893313900199942) (lf 69826572574827) (lf 10201653272))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 5704933395) (lf 3457285)) (node (node (lf 1695919) (lf 123158187999296) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 123709890928797) (lf 3424565)) (node (node (lf 84023517546408279781031942) (lf 131955757547606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 172626681348122) (lf 66527500754985) (lf 3375457)) (node (lf 35736342749213) (lf 128106595147973) (lf 13577312605488510992432) (lf 13422362631))) (node (node (node (lf 1122439) (lf 13087637548) (lf 1122439) (lf 1122439)) (lf 10920940892388331929636) (lf 1761367) (lf 3375377)) (node (node (lf 14027071633) (lf 15033172035) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 123710025162911) (lf 3408193)) (node (node (lf 1261021641035644936) (lf 16107159664) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953559201) (lf 136905372803301) (lf 3244399)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 25233924200) (lf 16107044871))) (node (node (node (lf 110511187370117) (lf 13422362676) (lf 110511187370117) (lf 110511187370117)) (lf 96218878664867) (lf 136903762043081) (lf 3522841)) (node (node (lf 46732801122323) (lf 123158724870216) (lf 46732801122323) (lf 46732801122323)) (lf 417811) (lf 9445746397715736690848) (lf 3457353)) (node (lf 10404368998033204142098) (lf 11953832472922519257092) (lf 7181459499) (lf 3424633)) (node (lf 2886000675) (lf 14832738445) (lf 17248788669) (lf 13892780056)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 101553901283135817486237712) (lf 3227907)) (node (node (lf 774704907479523460) (lf 15302311990) (lf 774704907479523460) (lf 774704907479523460)) (lf 3154468903) (lf 6376087579) (lf 3457321)) (node (node (lf 954848893111279748) (lf 1032271) (lf 954848893111279748) (lf 954848893111279748)) (lf 16711606425) (lf 131407143297191) (lf 3490135)) (node (lf 6375596055) (lf 7896134315035445444742) (lf 69826438324327) (lf 11275395112))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 1531274456545771588) (lf 3522821)) (node (node (lf 5435957261) (lf 136352327729216) (lf 5435957261) (lf 5435957261)) (lf 26941055115281) (lf 121510330736797) (lf 3359031)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 12953559197) (lf 62129453998121) (lf 3490145)) (node (lf 53330676293663) (lf 128107668906181) (lf 9445818464107210014928) (lf 1105999))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 1540282755446259734) (lf 3490067)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 53332690051153) (lf 3522881)) (node (lf 119307280507029) (lf 9445602264933595480224) (lf 136904835899561) (lf 3342703)) (node (lf 88521223381137) (lf 6241755205) (lf 141303956185305) (lf 1032199))) (node (node (node (lf 6198790635083801870468) (lf 14362001460) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 59926672416811) (lf 136904298930389) (lf 3326235)) (node (node (lf 29138736029701) (lf 136352864600136) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 13060772241828601151522) (lf 3244363)) (node (lf 18143888236565) (lf 112713432342661) (lf 1639370194860736556) (lf 3539321)) (node (lf 11476967587) (lf 663631) (lf 25636626526) (lf 15302066200)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 132506252353737) (lf 3293443)) (node (node (lf 9961593105864873607174) (lf 12214845494) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 51133398294557) (lf 3260715)) (node (node (lf 47830433718291) (lf 15302557780) (lf 47830433718291) (lf 47830433718291)) (lf 16711491737) (lf 127558852591782) (lf 3277149)) (node (lf 10671579287) (lf 44535120453701) (lf 132507192058031) (lf 1105972))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 1531274456545656852) (lf 3326217)) (node (node (lf 3288604689) (lf 647235) (lf 3288604689) (lf 3288604689)) (lf 62125695672337) (lf 53332690034775) (lf 3506487)) (node (node (lf 6715326495144419672198) (lf 15436906598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1581121) (lf 128108608659657) (lf 3228003)) (node (lf 35736342732817) (lf 8560262138234951729288) (lf 9445818464106941382832) (lf 14362001415))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (lf 15637749925) (lf 999917878962077846) (lf 3277079)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 1585320401457348688) (lf 3227973)) (node (lf 10805780617) (lf 680003) (lf 132506789159081) (lf 3482023)) (node (lf 123705863905425) (lf 100344827939109294114897932) (lf 140754200363224) (lf 94568200896536))) (node (node (node (lf 24740957921293) (lf 16107044916) (lf 24740957921293) (lf 24740957921293)) (lf 11068532859376786243596) (lf 136903762026649) (lf 3178785)) (node (node (lf 46731190509573) (lf 14362001487) (lf 46731190509573) (lf 46731190509573)) (lf 170427993702438) (lf 129757943210148) (lf 3178833)) (node (lf 103914386137229) (lf 117111747289221) (lf 16175177933) (lf 3359103)) (node (lf 29139809902627) (lf 1712335) (lf 17249018081) (lf 10201579544))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338053) (lf 53331750395977) (lf 141303956250849)) (node (node (lf 42334217805837) (lf 13087719478) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488486540) (lf 9150593986187843240136) (lf 3227943)) (node (node (lf 117108525670547) (lf 1867983) (lf 117108525670547) (lf 117108525670547)) (lf 12282290327) (lf 61029942616103) (lf 3424597)) (node (lf 8117414155484147122316) (lf 8412670172895966150788) (lf 15906480301) (lf 3506559))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 30239724199971) (lf 8855446076609906933904) (lf 3416479)) (node (node (lf 1433735) (lf 13893107776) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 12839366271999406604316) (lf 3309873)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 21072592938) (lf 62129454243913) (lf 3293535)) (node (lf 14966841503) (lf 12101532526851584983048) (lf 62129856913457) (lf 1597447))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 118761551593620) (lf 3260687)) (node (node (lf 11879456905) (lf 14228676692) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 69825364451415) (lf 3522875)) (node (node (lf 18143619751945) (lf 136354877866086) (lf 18143619751945) (lf 18143619751945)) (lf 175926222913568) (lf 136904835915977) (lf 3539303)) (node (lf 53330676293657) (lf 1695949) (lf 203416228479026) (lf 1867911))) (node (node (node (lf 40134926016521) (lf 12885426228) (lf 40134926016521) (lf 40134926016521)) (lf 3020251171) (lf 119311441764505) (lf 3424537)) (node (node (lf 29138736029715) (lf 13893173320) (lf 29138736029715) (lf 29138736029715)) (lf 3691405347) (lf 9445746397716005191888) (lf 3375433)) (node (lf 2080612379) (lf 46734412161093) (lf 7315742763) (lf 3252619)) (node (lf 2617548835) (lf 15906480325) (lf 1941693) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 10469629980) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 53331750363153) (lf 1157561459784024256)) (node (node (lf 95118293049477) (lf 116560447045686) (lf 95118293049477) (lf 95118293049477)) (lf 3288719403) (lf 9150593986187708924056) (lf 3375401)) (node (node (lf 702645114753925252) (lf 16107823216) (lf 702645114753925252) (lf 702645114753925252)) (lf 16711688375) (lf 13208364209916567371814) (lf 3359063)) (node (lf 6375612447) (lf 98531217785703672605851654) (lf 69826572574823) (lf 10469212167))) (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 1744981) (lf 3482023)) (node (node (lf 927837191354318982) (lf 15302393920) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 15101305037) (lf 3473717)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 172626681348122) (lf 57731273269289) (lf 3408225)) (node (lf 53328528793629) (lf 110514274869385) (lf 13577312605488510795824) (lf 13422878792))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (lf 10920940888539839889416) (lf 1540282755446358086) (lf 3457297)) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (lf 132503030833321) (lf 123160269275294) (lf 3440961)) (node (node (lf 1261025489527685128) (lf 16644030584) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 17248559281) (lf 132506789388489) (lf 3260783)) (node (lf 87046201075363972919820304) (lf 5436448837) (lf 3080313) (lf 16107233392))) (node (node (node (lf 110511187435657) (lf 647220) (lf 110511187435657) (lf 110511187435657)) (lf 11678343330) (lf 119311441666201) (lf 3195163)) (node (node (lf 15944596496389) (lf 15302459464) (lf 15944596496389) (lf 15944596496389)) (lf 1387137825643986964) (lf 9445746396616225063072) (lf 3490121)) (node (lf 87421711769747) (lf 11953868503918561476612) (lf 1941613) (lf 3449251)) (node (lf 6644097059) (lf 15906480269) (lf 140753327849660) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 774711505958748292) (lf 123709085556937) (lf 3252619)) (node (node (lf 253969) (lf 126456051843126) (lf 253969) (lf 253969)) (lf 7449468971) (lf 12765570287955625000986) (lf 3522857)) (node (node (lf 1237015) (lf 1695870) (lf 1237015) (lf 1237015)) (lf 12953395353) (lf 130857454854342) (lf 3539287)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 69826438324271) (lf 11543085063))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 1531274456545771540) (lf 3547567)) (node (node (lf 2214731785) (lf 12885934144) (lf 2214731785) (lf 2214731785)) (lf 62125695672361) (lf 14832803997) (lf 3408183)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 12684992669) (lf 66527500509225) (lf 3514795)) (node (lf 18143888220177) (lf 128107668971721) (lf 9445818464107210014896) (lf 1695879))) (node (node (node (lf 13745036271621) (lf 117659287601196) (lf 13745036271621) (lf 13745036271621)) (lf 11342766245) (lf 122060287959238) (lf 3178773)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 7084346957107568115856) (lf 53332690051105) (lf 3547567)) (node (lf 119307817394327) (lf 1597507) (lf 128108474212521) (lf 3375473)) (node (lf 106113677893785) (lf 7315497029) (lf 17249018089) (lf 1106046))) (node (node (node (lf 7379454313395251101828) (lf 15033172020) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 59926403964965) (lf 123709622493337) (lf 3391773)) (node (node (lf 46730922074117) (lf 13422805064) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 130307766132901) (lf 3260747)) (node (lf 10478164982626875818004) (lf 125908377215173) (lf 16175177957) (lf 3187075)) (node (lf 93469629776035) (lf 647239) (lf 210015244632158) (lf 126454038577176)))) (node (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (lf 56627600613411) (lf 132505178546321) (lf 3318163)) (node (node (lf 1187975) (lf 12885450816) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 53332555767885) (lf 3309867)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 105565331456152) (lf 1071984270166769830) (lf 3342685)) (node (lf 12819095707) (lf 57729796874309) (lf 131957436039342) (lf 12214255623))) (node (node (node (lf 13221666949) (lf 131952670539816) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 119311307415701) (lf 3326221)) (node (node (lf 5436088337) (lf 1695811) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 69825498701915) (lf 3522871)) (node (node (lf 1253401) (lf 16107995248) (lf 1253401) (lf 1253401)) (lf 175926222913568) (lf 128108608659625) (lf 3359079)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 9445818463007429755056) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 131952938975276) (lf 40133852209157) (lf 40133852209157)) (lf 15637815465) (lf 122060220711062) (lf 3293463)) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (lf 434227) (lf 1585320401457348640) (lf 3342661)) (node (lf 14563942553) (lf 811075) (lf 136904835670185) (lf 3539313)) (node (lf 123708011454617) (lf 14027432133) (lf 2105581) (lf 10200973336))) (node (node (node (lf 42334217707533) (lf 16643981364) (lf 42334217707533) (lf 42334217707533)) (lf 103915728511141) (lf 136904298930377) (lf 3277089)) (node (node (lf 46732801187861) (lf 14362992726) (lf 46732801187861) (lf 46732801187861)) (lf 170427993702422) (lf 127558718357668) (lf 3211601)) (node (lf 6936696433977169445004) (lf 125907840311429) (lf 16175177901) (lf 3383707)) (node (lf 29140078338083) (lf 1695943) (lf 17249018049) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61c144816504c60cb2561c2df15ca22dc56a85cf01f21dac3fe862703ae1aac5614ae58b920cf42e7860f15aa1dac07c86270ffa1aac0ec8ac385e206240fc8ac295b70b7c471891707962b6c07280ff01f220843fe895f15be22dc57085ef066e218c572894d0b9e0aec55b4ae594862b8e4cc82f1108607e44a1855109f92b86471891712be0f2c2be85e707de161c4a6818910c60aec0d48a2c95bf0cd40eb85ef07de062256dc8e3122e0f2c56d8add8b02250a56dc2df15a92b6620c8ad785a616fa56ac2f30d561ac431386330ed61c2c2e88a2f0a462b4e1b284fb12852b462c385ee954f2a9c2e74a8991c6245c54483ca959f160427e4ac191c6245c4af85ef0bfe253c5608881159b0b7c565c0e515932a9c2e946f786f6140230dc3c50c361bda563c09305152b1611082fc95870fa428089429583148c27e8942833b06740b84abd80d2174c55e814c957f174c0a58abd8ee62aee39b866a9573174c55bc76d0c561b3c1a04ab5867e2ace4be866695630b7c4cc4a938a7e2a4a4d0c1d313412abe29a840d07512ab64b685ee95570e4c29e851c9553089417e4aa792ce0bca552c04700920c02551c58b0b1e206c29d8518930f0b744c34aa1844a14bc1274a9f94fa0f941e54a9d92ce0bc2225c4ab08ea112a387c0f905f1195e3bf870e8c23032c0574103800e040c30887770cad2a6e10a820f00352a6629e8a20937726ec2204a9784260e0427f4a958a2e1474152859e9527083427e477d8efa1dfc3544a9190222a3e40583ca951b042c2234a8b80da0de41de4a8992e20dc422042cd85aa0b340574a878b1e2a1626085f695070b7c1784a818ef2184a53fc3990a960e5253ec5ef0afa0f2a534c1a1099d298e2148450948b0e9c05d83a2941b03e417980b98b8a10e202cc5370ba5015e4908601123500865068a6900b2209402b87db017202dc011802114c60c34522882694c7298c4124a0d80b2015c53487db017202dc0118021108220945288a0c94eb163c2d54a6980ae29a4010802314ea29f43fd87df05be290c17a4a7d86321f8a53dc6f3078929d65348057004202dc01180b914e919ee319867a94eb29443ef4a6994ea29a45094a79935a0bda534ca69004600841888317148a220a53bc8af0aee22ca53aca69016e02e45164a738d9629c631c86c1065129be0ec816294db19841e286238c461be2535c4c10be929a650480b9016e008c010831d14a221fa533c6390efa17d2532c5590bb9298e528882894c3107424084ee94bf207c52ec10914b712dc22246778ef619da52cca2305f1295e2bf85ee83c3139c277819b03c129562fe85dc94a7160c3ee4a5185f2292e52586aa8dc719743a886e2949f18bc3b84a4d8726116a525c6270d9a0d1a524c51910f5291e2bb84fc948b28ec521c6ab1483189c3b585ce947f0b7451ec99705e928ee16e82f49473006c1b08363077928de16e82fc946b18cc3584a258bfa22b2383c62f0d5d1ab61fe83ff077d19e625081790cf218ac356870705ee171421d46a18eba1a8232fca25143d187e30f865e946718ac3984a3192e217ba517c429087128b61a289958d9e18ac3b685ce8dab0d144ca86d49457084450d4a298cb2289e3bc866e944b28542e84a2392ca1b32510c37709fd287e250843c943b1de434c4a1b8b0613f250cc21109fd285e1b98500942b25bc3b54a13862e219a463c8c70035284620e83be941f0c7443f4a0d863620a2505c48508f6248a504c31d062e22d2503c5250b9928161bb84fa94071eec47d80ae9403107427749ff8aae13ea34ec6730ea21a724fec60509dd141e28385f293f721e42a7887c93f320bc477855111e527de43385ff10fd27d6242846f125d1a263a8868893af275c1a049f38a7617724f8c9cb0e5927be2c0850107ca17ba4f6c9830d1d27ae0a589e98d6a1dfc33149e7813a0f1432187790de527961a1898505fd278e2a685dc93c311d44efc4ab0889261e4c3834093bb1b4c39ac7370e69276e2d685f113961d5a4ecc3eb0795275e2f989b193621df24e0c6d5138217d23a0c76f0e811afe31b86be93ab07041a149d38b0608444e8c55509f9273e25081c109bd27360b2832893971dfc3be49c98ede1db24e3c53f0a3127160dc8346938712ec2f849c18c6e1e224dfc7830d731dbc35c49bd8bbe13ec4ddc37b079526e63c189b78ede1c424dac57706f613ea4d9c1c7068926c63bf86ca935f0bcc4d6c6370d6526ae0a689a98d56269e3bd8664934b263c35849a3820a11124d0c1dd015d1d863b085c6933f07e427e499d813a01ac32087770c75266e372864b813a188c325499984020bc24cbc6b3132b174431b877493270d9421c4991838e0d0a4c7c6330e15263616f82f283eb0a2c14381f504dd262e4c187688e7f1dfc39f4989844a0cfc4c3c2fd130b1b2c4c1c77f0d6926061a1897f8eda25f63b786ce92f705e40bb808102d2059c4bcc007013a184c3bc86428c2f001c30ac6170c2925de153826092eb0b7417949738c6e1b524b8c4b3079525be3bd870492db12bc1e5496b800e0f1430a87670de925a631586ac92cf1dac4b2c77b0d551a8e32087770d45258e112850f12c3170c17e495f89720f2a4aec1270986256e22885c505fd256620584a309c5255e1bb844092ab21844a5895385760d024a8c5cb1169) (ReplayFast.packedGroup 6 0xcf44a1891711c604d4492897107961f5c2c0837b146211242808109020a2a6c19c4b1f95961122544c135124a11ec5444a9d953a174258bc365074d1c2e09a892511c6245c1e58b1b0e15069e0d4891711c604d449289710796069c4218627129e0c7418c87fd116e071c58b893a8c4f238c48b83cb026a249458d891711c604d449289710c4e112258ec88115bb0b7c564470b91c6245c1e585230a6225344a1857d09f5189e0728ae71101069e48b88e3026a24944b883cb034e227458e87fd163e0c3c440894f05be2c84220844901ca0bcc35586270ed62c8c49d81bb10422b743854b2388e6016447b4b21922e238c09a892516360f2a58fc8e3122e0f2c09a892512e206a458e87fd047e22dc0e3893b14fa11d419241a7847e245c4718135124a25c41e582fb034e1ff458ec2d916370dec4a14b198ba20c8e4b38ab085b311040ad8448834f06a448b88e3026a24944b883cb027e069c2f382d9104206ec49d8323162f11d453ec4ef07be110216cc70b063d069e09f81a9122e238c09a892512e20f2c5188b0314fa0fbc2c383e7088211240d38821020e061418f8171014202a40cf82d8834f06a448b81b9037622dc49d846109d6134405080a9034e0b6616c8354962b06840b84b138a8e1772588c0930511293e5278694961f0b9417e462f8c5e1a52586c52315712c2e3b485ce9613262c2e84b078ed21742582c1c10da92c0e1f183e10bdd285621485d1142a10da349c76f0d252c06367895295ff0fa42804afd8a7213f257cc2b315712bbe0798afa95db27742714ae58bfa24ea4bec253068a25f43494ae3881a071c1d5834515a725f43754aad881a138a37ac6f5078927360dc8342934f269c3824427826e116a09ac427026925b626b814a826b04d44a1495f81f206760e3814a81c303840ce427584ea0c9a385c95f0c670cd42f7432d8bfe22da09ac32d026a253c44082df11c6245c1e582f10d521aac31c86270d821b344b6882112be18cc07280f90ffa273438588b6939b17fc56f470b8e160c74421470b8e16153454a894c8e17238c48b83cb09f60fa438581a906851c2e471891712be27340c0463391020b7c19682f10d56189c3668135129e18cc2ff85fb116e25343858843152b0b041a0470b826a253c31985fb129a17fc45b888105be0cb417886ab0c4e1b342aa8a2b12a6218a319ca951276238c48b896d1042257c44082df065a0bc435586270d9a04d44a783cb0bde0cd419b88b710c618cc421831d13221ff2319c6ab0c4e1a441598aad0bba13ec319837311ed18ce35886330e161aac313866515a610e4214893108e21ff4570c1c715852ab6291853b15de09344a481c715c52a564b6882111020b7c19682f1026a253c48b88e30bfa2ab45768335116d25b644082df065a0bc435886330e161aac3138691026a253c48b88e301fe2a5445b85ff15f224ec4b68ac10eda23dc4318ae10a46153429d8555129a252442182b715c92be635886330e161aac313866509422be42a9855511ee210c57d831b0ff92bee0dd8ac2952b220407f82df065a0bc435586270d9a04d44a78afb0bf617f454a894d12760b0415d81c11086218c577821109f92bee07f86b10c661c2c576893b094207045778af989f62bde1b2843c95df15342aa894d10860b045284aed8d6218cc38586ab0c4e1a4456088f715c2148c2a6853b0aaa25344a4884305822b96129824d00d22b8e11287fd062a2272570c5dd15a611a421c842912612b0623f8a178aa61772196c135129e220416f88e3122e0f2c0fc84fd0a0215342aa83e907be0f944a688430402218c3b688b70582285c17986a90d5618e431386c10d9a0cb44108a9515820d1a561c06902a12b060d481b903821ff449d848309dd2a562fe8347038224ea50bc0e501fe03e441087fd066e0a2414581890536075416d476d866617fc2f741359102238c48b83cb026a173c3b586270d56109c54181f9142e250a315c0930863075c0c443538a461742196c33701260a241458263054e0cb41a38165035206120e8c55709f904d6471891715da257c4408ac31262172416f842f07961f5c47b81d112920e5c57587690ed61db431c86270c561b0435586cf084e04d445b8a8305e607e40728ae510c62b8c4a9894c83a3238c48b83cb15ba23dc4408aed158624c4471891712be2b8445b833515de253429885d10ee218bc376876b0c4e1c1435585c905be10bc1e585ef0c0a24ec2068a95026a0e241d18365128614041a981f908620bd209ac8e3122e257c19a85ef0c0a220416f8af703a204d45348183158203940fc82f4826b115c22f8135091d2bde267845708be123c0aa8157026205c40c14a95922e2b4c1d1838915292b862e788e3122e257c16f83cb0ed21dac31c86270d821aac54182f303f203945708ae510c62664421894315eb14fc27e4ae5866e2b92579c09303112bc607c843895df180c53e442791c6245c56e83ca86a7245c29f88431562218c049842707e20d9427c8439051603941a98188884f109c05180cf03e92bb64408ae910412bae29585d095d303fc573c2df154d2b6e1b984fa95870b7c561882115ab03fc5534ac395b6177c16f8ac301ca2b52561cadb0bc2178c2ef82df11c6245c1e58ac30b9e1da43b586390c4e1b0435582f115c607e44318ae58126)) (q (ReplayFast.packedGroup 6 0x1ede16e82fe8f57005c3bd47a786c211223c8c0170ec51dfe29b8abc80371f3c00d47778f861dda3b7c78d0edd1d9e3e987668ecb1e843b247638f4a1d8a3aec79d0eb91dee3dd88c68eb71efc3ad47518f961d423a7c7910e9d1d263e387488e871f5c3a1473d8f2a1cf239dc7990e751cde3d787368ef30ffc53f43cb8f6e0f2a393c7b50e4d1b2602186c886c7014c1b143578f520d5a1ccc3ff07310e561ff8394872f0ffc1cb47298f6e1ca21c8c3f707210e3e1fb838e871b0fdc1c6439186b60e421c7c35b071d0e361ad838c87971eac1e5401980320f2a007c00f0795005e00b83ca8037236c00d4777919e006a3b7c7e700351d9e46f801a8ecb221c00d47639142006a3aec86b00351d6e465801a8ea3235c00d474f9016006a3a4c8d300351d0e471801a8e7b20b400d473b909a006a39bc8bb00351ca6461801a8e4f230400d46c98f4e006a1b1c36300350d5e1ab801a87930f2400d436186c2006a310c6c90c411a36364868c8ceb1b2433a46618d92198231fc6c90c7d18f6364863c813b1ca404e40078e52001a38cc7290e4d18663a886188e2b1d443a746838ea21a0a27ac76709e91a1e3b386868d031d9c340465b8ece196a370c7670dc119363bc864c8df71de453d46138ef2184a36dc7790e911b5e3bc86da8c6b1ddc31a40318dae00c234bc6d70d2d18a63b786288dd71dbc375464f8ef6193a30ec77b0c391b0e3bd86c28c931cdc32446458e6e1912312c7370c491bbe39b87148ddb1cdc37740c38eba030a316c75d0c5919563ae875a8ca71d743a146518eba1bb224bc77f092d036e3bf80da8b8f1d942e3464f8ec6171a27ac73d09e9193639d84f4892f1c6424b43dd8df60f7206dc65301b5192632a80da8187193c06146458ca2030a320c64d01850276324809c8c6b190404e46318c8a0272018c635006118a631480308c5b18b401846258c6200c230ec6250061001e30e80068c33186400346218c42001a5a3cb5116c527665a389d8963b011c58e467981fe19e2352c3fb0d4913ce1af84f2953f0d8454f499d808a267253ec4a914f92b7e25c8ade972311b45264a8b88f62a2a53fc36314fd2e3e17282fe84630124118422d809208b2094c047025108be024822e89eb0d7c27a441587ea10521b6c35906d9166e1fd859a89970fe4265436f86b20dba035c04500d50e460258390871f012c1c7438d80960e32096c047025904ae023812a96db0ff45b6438386c20e0a03bc04d00ed01d6026807488470ff4211442187fa1082212c3fd084904f6027813c847b014411e423b80a208ea267c401099d0e161b083848b3f100c2cf44d1880213421ccc36307310e561b183948b43100c2d0439786c60e5a534c40114d12e3622f88fe97170e4c28b44518852048c2284b898aca17c25c3c65d0c8f191c04e4b8582562a060038a810cb1184e309800697071b0c3bd8780970303940c14b7f844a093a5bec533127d2dee08b845a96f316ac2d9858d0586279a363c7750652188e36b86c6878b0f14311868c8ec30ca43a5c6a90d831dfc3604705830a037c0c446f38976299a338c77f0ec118560b680070c2a19c2352c3c50b361bcc3bc874a8d33272c3b4467f8d4a1d4433f466f8ef219bc34c816d000a09aa359c7750ed61b5c3bd86b30e0a26f64de82f296ef0fac1f6828696eb11ac22c428384c607e41414a4187c20fac2dd46ab81f22904355467d8af6140a26ec67d01390e7626e839d089d2dce2c58520839702740e5867d8c821ddc33e4b7188020ff42764b6f84360bf222ec39308b9191e3a8864696db0f842124b6b88260b0c2d84b6983f209825b3c2dd15512d2e1b2840507120eea4eccb4b13b10e1e1b0838696cb0e4c22b4b638b721464164823a96c30bd434a824c96bf04c422c4b5d826e11625adc429086d27664ec85be96b3162c2f94b5787ca0f841dc4b558b16270a5a9c20110752d4602880530a3d2d3e16685ba969b0b744cc4b49969214dc295883c96970d841b183b8969320bc29688f0968f100c1fe85bc968b10a42294b438a6617325a0c54f09f52cfe08b8b3d89761162519c21309f9075604581d503111b763b386dc8e23048c0dd845109be28cc3884b3b88d2116259cc2f3134a10da59bc27106712cd62e7876b0ef61c1407f89bd154d2cce13782848df31be41e24b3181f22cbe0a889a905e52cb609a89249657118c2224b29881e0ea2593c9810b9d2c9625b844896471cc42714b2181f20542279c4f109e625aa58ec11f023625e258dc069159b10341d546ab8d561c1451ac2f5137b171421b47078976117a34ac7070d2926ee09182fe8d471a8c04e49718376138a333c76f0ccd1c2e49d8605116d1ad64a1866d834e245c4718135124a25c41e589bd06f626ec29184490baa039458e894e8cd70b7c54e46378eea0544313c6370cd9069e313894f034e210c35a85551285190e321809c834f04d449288e3122e0f2c58d88e3122e04d44928627129e1c2c3fe81a712e21104224847911ee01a433549e593520542335c0e502a2220433582df146a0bca35ac627129e04d449285dd08ca24c438587fd034e0c4c18c889d116e0b9409189e48c731ad431c86cb068528c61ef85be8e17245c4718135124a25c41e58a8911ee220451888b70636253c385894306f62a6e56684489463) (ReplayFast.packedGroup 6 0xe7e03487a30d761ae45c586510f06071455785f30b1e234a018cbb110ce22044228873028a0b9455e887716a221f45e6833510060e7c277841d00612d465a889bb155221d45f1887a96a3211415b86bb0d7219543c185f5097613a4275839f08fe101419a8bbd10d92af6422887310de21a43cd814516a221f45e6833510060e7c55e80f3037612842ac8b9b172e05425e6c8710bde15f45f24b5190e6211443788690f36051417282b710d62d444dd8aa9171e0bf443a887b022e046c08f821d172221b403488d70a6a103440183350bde15bc2d987590caa1bac5eb8aaf038a234a5a8c8730d761af435c865115761cd43c185f50be6131425f84c10b1a21d45f38433179a2d425f3c87110de21a43cd81c50c861bec1e68be58032005c007875c97c711a44f98878977b2ef42f748a188da228a13cc019002e003c3b1414585ca17fc51285fb11521e8c44f88a5109222cc45b82b710d605145c589bb15522e3c17e88ab1162045c08d821d1722228c0348535081a22845eb862f0caa030c12982790b652f5e20687330cd21e142718ac30be6126c24f80f70b1a25aa5c5c6bb0d7a1ae43288abb0e6a1e0c21985f50be6228c260858b0b1e22ac45883930a8e145a0a2c2e510d60adc452889f0f4606cc0e2864b171626ec5548b8f14fe22ac46988b1022e05141018b91114614d455782530d2e1bc25c5c2b7114a227c35d86b90caa1e0c2fa85f3097e130426c858b0b1e163445588b10df215cc2d985230a6a2e2c4514bb190ce27dc43883330eda2f2c2c38019002e1d725b1c5ef0b0e229c5e580190f2122860348b8f023e29fc46980f7114125ee2f9858f116122860a88bd7155d21ae110859305fa06fe4df85f2835f1f8c3ef85ff17621f7417287ef13321abc31786b1131e1aa436089830fda1fac3c587e50f1a2aa443587f7006e1f6407f81af12f612843f98b6304021fac3c587e5056e2284234847f0fe21fa421485350fce28dc21c8253024e06fa4bdc6b10cf61aa4360817900fa230c4bd41af8bfe2ec43ee82e513321aa44c186af15521fdc07f86c110d618bc358898f0f1a06bc3f98be316c71fe4460846908fe0e5451b821b16c61ff25f1c2010fd61e2c3f282b7114211a423f87f10fd210a429a87e7146e10e4129818d037f049410e836900ce25e20d7c6a913061b042ff8bb10fba21ac4e587eb0f1606fc0d786470cba1ff41728b8f0bea0ca42608169025500de19a85ef065205940c18185006e0fbc00b811297631fb41998bb097c31f745efcbb70d9a25944cc4bdd81f20bca34ec16d0d3a09aa5c0c16517012f6e2a38bd988da1772571c069058214d457147538be60cbc14b856b013a1d4c2cd4bd78ca219a25d8cbcb17612f5620589e697a72f2c5e94b8d971e26ec08b8b8c97a7005c00c874897a315ac5e7c0070d3e09aa5e6c46d10d92f2e2f78587001d2f26134896a974320245d04bc7838e10ca5e2c01700321cea5e1c85f0a8214625e0c16d145204aa5dfc58b171510ce0348535081a2b0c1d5843309c52ef629a856f0b6529ce1598a7306812eee19e8bb985f60c7a5dbc2b30681235e0dd84a111ae2bba5dac5ef0b0e2e725d9caa913da093253fc2e514fe2e3a5d8c5ef0b0e2ebe00c80170edd2eb60798151029601740318bad0942138c21e83f506b229fa5d6c8cd120229fe53f82fc97572cfc26f4ba9867a0c7a5d3c069155d2e962f785870f5700643d5461d81fa02041b48061040618725b1c9cb16e617ca53fc22116c529ee2c089408e230b9436089cb10d60ca42fa864702d61c94265439f90060e7c23f846d10ea10a443b84a10e22130409a439f81e629ec43a846910ee29fc0dd84a101e6054433186650cd2199c360867712de18bc3988179087a137c271807d06b20fe4436879b073e236c435897a974705445c9814a97430b9419383290bea099c5cfc4950c292e7600c80170ecd28962ff8a2496a32d444364b9b85ca198c33289830d8219dc17e886b02f2087403e897a973309944bc4b9780aa2e544c18b93171d2e56381872d087a138c1b2840507812e4e031805d05ca260c36082fd10d62d8e10e8b1c96a3285c43c4b2386d210f255ec803006303cc471803114f7048c53d8663029a29fe034886c94f7048c42648e381e617fc2fe85fb114622b445984a103762bec46bc40d0cce2c8a018c0f30bba21b403488d7037606ac0db887709de00c446fc14d0cc621364c18b8e80631014291803100d21a3c37388db07520eac1ad83f706d22c7411082a904a100c6023806905ca03cc4c186c110d62aa446983a90de21a5c46d884d01020da41018030909b21a4437884c91af21b403485dd0a4603cc0a886630cca19a433389830d8225bc317873111ae21dc25084e3087a103c1b488db171e03cc250843d06b2138c1fa884c91b708740fd824e91af03cc03481510cd2198c36089830a4613bc2028b8f00d2011c08f82e510d62aa432883a911a60ad403e80c291a70fdc4cd8390919f154c49e48cb81e61284271843d07ea0d6458e48c78a7613fc27e83e70705230e1338326909b0b944268b1c918317ec45dc5410bb922862fe89f30fe9221e08b8b9090d70b94426c265064d20b6418882b12f1202e46689010f8225e23f3c2dd0f6e0bcc3e7c9650d6d1f0e17082e30c2d1eee1f583e70891))) (q (q (ReplayFast.packedGroup 6 0x26c45d64bb5858217f443b8bad177221b42a38bb497731b4c39a86cf0dd6199c5e34bb588da2ec61c9851d060e116a5d6c5fd068a071c43b4b9388da2aac1838a4c88670b042fe8893113a071c1a286cb0d9e1b4c4e586670dd61cd434f8433112e22245c98ba194d622425c9c5470bf60e4c529c51714a61472557c3931556145c529c2a50b3d25b63f087df12da2abc3fa87f108520b7c5c987f90a9a15dc2f7830f0fc6294c27d8a8306ca2f843588337131e1f6407f843897272e4c5d04ba58be226e42274b9385822e4c160853b1736294e0fc820114a613f2557caaf17430c3c3f14aaf92da2abc3fc8ba10fe92e8e24d849f0df12e8616f85770a9a0f742f784fd09f601045f08383173b09fc5184aaf92da2abc3fa4b9b95062e5e4b286cd06812e462b78b90955f0b045578b938fee2d443fe4b918b1616b25a8c34115ef26c434f4aaf858227cc29d846908da1fcc3f48535081a1ba453dc6d1068125b616f85ff0bf61f8c3fe87f905820d045f086cb0d9a272c4b2869f15061fdc0fc87f50eaf14ec50d4407881e101c0a147338b1a1bea38ac5df09f51ba632886550b6616c42b7858b09f6145c1b2838907451a7e2c785f28cf318c4370838e8c53048c21486a90d62195c55d898f0c51190607c82f50d5e18bc0348aa101f20bd435886af15761bb4317808500d214d4561824f155e06cc11088d28c5311444b6843687bb11b450b42ef8a9a16da041caaf0dd61e0a018c5470a31009e5dd8031116a009c4a787fb1246020c4a5824510c221fc55886a90d62260c36089cb1576263c39a85f50e2a17ca124c9130bde15f406142458666295a041c7fb1222248c46e82e50106218415b887f01f2080455887e70d521abc091898313962e4c317892f155217cc12989470b160bba0a2c5ef14f6030e0078b9c81070ccc03dc91300f501fe4898861066601ee5e58bb4804f1fec48887d11246237445a82e50c0a180c4a78939129621ac43f80f9004e01fc558881f0d521ac419a807b13962aec2b885730bea02140a1402781f20b9443589110fa22374430814513061b044e58b8f146e17d42f9811b043a12fc2c6808300c60b0c0e28413010a0914332866912ca030c17a83db004e25aa041c4bf146e08745c7811f02360b9453f8143035e0814041836b037619e2122c2c308260214332866912ca195417a82450b6506be04e86470d3e19cc135816d065d051607c891111ba0b9433186a90e06021417a81f903fa08144a08a7f028a160c35c87830bea140426b8af6828712fc26289e6810b018c0e2815080ff0b9407981bb094206bc5cd8ba280f70adc172886b12221f4446e82491306272c5c782fd0bea17cc08d821d097e163403d80e501ee05040a1818914fe188403c84130df2030c24f873309c501ee5c7811b00f629fc101808480f70adc03181c50826054433480c300fe01ec4b54085971e047c53f864b00ba1be4205849f010a0dac31483dc84930adc172886b12221f4446e824901ca03a407b8189030601e40b286410d6e1b0c197826704d2188430b86e88c832e3c53f81410286104c32046e98d761ae43c185f5097e131437c86310816018c0e280c284931d5c33182b705ca21ac48888dd0dd2080c0fd8145038a29fc58e86b911be1e0c12485f509b216ca374c68f05ca21ac4a086e90f121afc4dd8aa905fa24bc4a3821b155623d459dc0690a6a094a374c7570d1e198c48888dd0bea17cc260858b0b1e24bc4a382ef049a094c2d9821d00ba13640a242ef8a4614d428b839311e906be25081bb10d6198c381872d1716256426f84e30d7212fc3c185f30b1a131420989e6828b05440a58063163900c65dd81af028a00c206dc42d0236036a0a2c14517720bbc0d345a5856a01f413e42ef85ca1694551885504020bbc35b86e90f0226ec5548b8f146e17d42f98919123e045c10d84bb0b162e444748069172223a459d845f0a32246c1c48541155e2482177c8fb12ca1b0c177803701e2204a551c8fb0666221e5e58ba48b4b0b944438bdd0d521ac44c186c113962aec4c78735155228dc2fa85f30436162c2d287151786217238aca3704422e3c08f811b05ca2aa44dd8327065209a42cd8715092a1c9433984cb171605b2388c85310be15f455e45a585ca221c5ee86a9139617d41fc8983146e08745c7811f023617cc55289bb0d5e1a8431786b10e6a263c55d86c110d616343888335064e0ca424a8aa309961c843928a27143a191c0b6826b056a018c03e820104a6169413e4aa38bea0b94194849507f22e3c08f811b154a2e2c400816d174219cc02e8647038a2cc2388c2e517ba1aa44e585f507f212ec4c18a3704362e3c08f8117155226ec2f98aa50d5e1a843588735131e1bb455d86c10bde15bc5a88201056e0ca413e816500f20614551807d17161c42551caa310312e2e26981bb17592d4642b885d08be2e4459d8389109e2e9c42c4abd801e2f12443c3330eda161c2c1890717a50e7e00b8748828b0b942ff8a250bf6051419688a9116621ac1cf88a3157a26ec5548b8f1156221c4584abd81f2229444f87a30d6e1ae45c5896512de1e0c0d981c505ea17d432181fd040a135c309877d885a10da1cfc2e510d603e403488df023e048c1cf8aa9146e22c410d88af0b0614ec27e851903f2162c17a877d0be5) (ReplayFast.packedGroup 6 0x1cd408982a7056e218406f881f0376128440840df958e024c10a820f0312061406f87668227248c3fd887f16c625b407c811306912d8e0fc82010a0221841f48b41869e0a2a1a4c2f516c21ac410d8abb0691044e3fd892310fe03e40dd881f168207e428083e906fe06240c280df02252d0617a86af17da18bc4a38b3b12f623d21a4c14b022e0d22547c4e10b5217da53dc42b093610da1a4c349061129ce48985810185276e1b98b40828b244c0a2497b86e614f427d496d8a4614d427d837311e9221e294858f13b5021e0438415025a1984380481182f210f4271807906ca10141f845a58436146213dc05502a1020e01380830fde223c43985a504f60c3c4544649866a204a13dc7ef04f62484324891c8f57288c17846a1801e1eaa324c33d10e60b7c47d854d0aee17bc27e84fb0082192442a8339042e29cc00a801902ca044c1f481808c93010447d827f041e16fc3bd83df002d09ee439891d058209ec4f9864884f70b043508855040209ec59d88e907ba11fc48c891b038e0d1c36589cb14d6069a350c8fb110e0cdc40980f1037225ea324c1a716a2247a2d2c5ff0bfa17ec454891b124a248416081c716a20d1c48f86cd12ca2a0c0fc820110aa10ce3ab891c84f718bc53d4083804e25b421980831022192413d85a517fa15345f945a5916609f62a688ae84f72a3c5b18bfa8233080438786af0d421ac42d2827d04f6021c040811896c72fa4187889917c215dc27d8b6317ff0d2c5184be9916615dc2f7833909fa13ec5b1804107d20f7c10b85b50b7e005414f82d7022602840b88180951f2a3c5f488af048a2fce187889897d315342c1876d116519264b688110c922fea5e2c93517e624aa5a5c30f112d19265a58649056e2fa2324c64904022fa2324c6490aa60b7c5ee8bc50d5d19263248bfa97fb0c3c44a4bfb912a0c3c457464997d20adc10086490e1e13ec5b186af06e62f163178b3b178919262c08b62823303e416f826704ca09a437a86f90c2e192c2168169023219225f4c849061e211a5e2c8a3172f0c3c4444b63977a0c3c13cc8a704f12d2e0418a8f1696148c07c85530a76160c2f7876d066e069c3d188a50f4a201c45188b1072e0b7c03488d717ba22b435889ad15762f4c0a688ab022e11a422d4a8f951e2d2e5a58333115d2d2e2f78b630b0e0c3c5de4a8f81f2160c2f7876d066e201c27d85dd05be0d945ee86b1131e10f457884a1085222b423488aa9023020c07c8be910222a3c5a58b970566216a5cbc0f916962fd45cb870e9697148c2a6855310be23cc4c682b3040201a45e24a8f81f22d2c547870497e31c3c4d48ac2969703e42a685530b0623cc2f782df00d20cdc5a58b2e951f06e45474b4b83722072408c08317e22d2c15382b31022216a5fcca6b026920464088bf781f21c16382898c97e710a45d64a8f97e617bc19b8818902306e45f985ef066e2f0c40e88110b7e106c5474bf397e615fc2c3890f1796005c00c801a97eb080442d4bf3866e15fc40e4bf196960a9c1598bf30b0613f40fc870f12ca1b345f84bf390be214c2bb85bf09f60f7c55e4bf18b0617bc19b84fd042a083c1a189cd0e9e2f0c40e8811002e106c2df4bef808e01140a64bc58d2a094a5a5c0f91789292e1008b3a92f7292c4c6408381f217fc2fe85fb010622cc49b88e3931a071c382ca230685020e2ff8be911061c1445785d5144a17fc3d2832d0bfa154c29d88a311620e5c034858f027622ac260838b010617c209dc13b08b51c162ff897b056e212416f88af144a17fc3828bf1100e10a40dd88e3115525ee2eb85ff115e0b7c512832d0bfe25ec455842909822fbc5f8884915622cc435486b100aa01a432b898f0e6a228c2278af1169613825f8ca250bfe1c144038bdd134a2eb25f7ca25065a130421485ff0376201c382884915621aa45f68657139622c42278bab8be20e245c9c58b0a2d1c1619b870492f70b7c19685ff01f22fbc471884915622cc435480691396228c5c9897a91c728942ff80f90e0a0cdc5ee88070d62238c2508abb0e6a11b43c8cbab02951c162c185ff114e1c1440388e309f613f40208373041e1e425f7c2df065a28942ff82f30d5e2fb44588b93114614d420686e897db1abc32a86a9139614a42c78beb8b6213642f84705914e160c27d84fd0082083c3b1801701261c125f4c0f917cf0b045e24be58d96272c2fb4bd793961a7a5e2cb97131910ce0138433178a21945eb887d17ce2f9443e4be78a9a21e25f2c8790aee069c27d8bc707be16d42df858b054e275a5f0c5ef0afa2ef25e2c433004e2f144328bd7861e219a5e9c58f071610a437887170e8e0ea41d3844f08a614342048369098e04742794bc592da0b045e2879d152a1b2c36789cb0d262f4c43b8bd708fe21b41ca80690a6a09445f0888097c716045e34be184362d4443d85f30b16147c29d887897af13a425d85f5034d2f4e54a86cb13962f1443a8a6b11012f1e4388be4978b22041608b5110f62f6c4368bb917c621da5e1c1c70372205a5dec88d0032003c00b876497730b040e38bb9068910ce2fd843310f92ed6250873509bd10ce013843313ed04ee09d84cf08ad2eb607984a1086d10ce4b682c108662ed45d64bbb8a7613f25d6c5fd10ee220443a84c113822eb25dacbb50582220443d858f0be6)) (q (ReplayFast.packedGroup 6 0x1814301833510ee21f40c480790ae5000e2e7876b12de1dd44d686270ed2272c5f785710006018c042814d02a2070c0ce811b0bea12440d788670c0a21da0d7c98305be0bd41af81fd040a26ec30987210995067644186051125000e2e7876913961dd4313857117de1b5c3b5896f12e61b044c18003139a06745db85f50be60b945c78aa905fa124408d8221043a06bc321858d144e05b43a945718e96238c0a540038b9e1dd43138bef0ed2272c36b87710caa1dcc39a876b12de26b43608983131a2194434886705ca2e3c53f86050c0617d42f982fd0236000c43b887d092216341108b8b0a6606bc2b88642828f009c2e78775135a25cc17d8147139a2edc06f8803108a0cdc0ce80e50312024c5e3419d8b9e1dd44b98a810ed2272c2fa862714da0672540c2bf03860d12536c1b1032a052a0cec5cf0ed625bc3b489cb0bea12443ba89ad01be21a43cd85f30dae189c4b9819d10ee180443e85331022163432186470df61c942658a1507aa28ba248c42b092210da0cec9cb0dae071c535819d158605441a2805d055a191c32e812d000a232a0a3c2fb004e173c3b489cb0dae1dc432a8773028e1a243cd88670c0a180c43b887d036614cc4088a8101ca03cc4018335031201e4536864316c707142b94a6d90ee039419a818302ca2d5443489cb0dae15c4536884496ab10ac24d84bf092d2a062e78769139620442998877036621a43cd86d70ee219543b5896f0eea189c53d80850c8615c44228a6d10062bbc0dd84a1142a01fa536c87710d21b5c19a8bc7079a024c37d81850b1a29a407085f108b2130443a4a67885210b44b6ca810259238e0ca85f4919718d432186d90c2610b421b843907aa0db23a5c18f0be9073e26e81ce8e6713c437d46d787f60fe42f8435f86ba0d7c338414785f6173c3b5896f0eea189c34b876913961dcc2e481470d121e6c434886f10ce18143018877091e122443e81b307361134299881100fe039407980e901ee200c19a818900f215cc321861310f21d2c42282b703f6093410d821f155621ea2b9c0630586104c322407f82960544042805d0c86191c36b865d00fe04b20d9c4c50be9051e2e787710caa1dac4b787750d2e1da44e585c90d121e6c434886f10ce18143018877091e21f40dd81b3038a14cc40188110c8615cc07480f7028e184c43c874b108a0adc0fd82528ae721bc4348a7b10f21d2c4228571856e16b42b885730df516b62d985ad08161cca408c5930be51d2e2c18bc706e6024c27d83b707e11a262e78775135a037e07c898c80ff10b421b8439006f127c1b64027804e210403f8ba9006d02d641980de806f01fc4138829108620d405a82e50fb6209407c80370ffe0bcc3f386a9022e048c4c186c1139620dc17e83270bea17cc14c81ed09761a2422c8123106e03e417986b10e6a263c234846d165e20e4417805f00ca232a344c1bb0d1213a441c40378fb620d441280f910660bcc3a580368d1306ec3f38839024611a441b40b58fb620ac3c988310bfe17f42fd88291072210c41f81c7016a044a1a4c58b0a310b362f9821b16e502d60e382e501e612844e686cb0d9a1b4c4c186c1139619dc39a82fd064e17d42f9817912b2138c14c856b016a050a089c2e506861b2c4c186c113962e3c17e832706521a7c2fa85f30236047c14c81ed092a05b411786890ce501fe03f8824810710e421e8429106e11a4250883880ff20d43ed80f9061e20a403f8083107e044c2ee854d1075044e41a87db01f22634358898f022620e42348837085210e41b2883b0a9a05162bb84fa82271f6c043883481bf003c00c80170e79020e07c830f105201fc4c686a90106021c41c80df09d212ec42180f9131a299c35440df8f2a176c23483951086272c34f85f3172620f2041c0f9061e20a403f898d0d52272c04185dd0a8e20f434f8842810f03e4471408381f2263435489cb08da11fc41b8bf9107101fe2fe88e31071009e0138083129e01fc4a580df10fe0b7c3fd892301f2044c153824905e625943668087116a0acc4e68861066e207a043c0f905be0bcc35489cb1296244c1228861010e24e44a085770186106c2758b550b75044e03f894b01be21fc16f87fb124603e412482f312ca1b3408983411169044e3fd892301f20b7c17986af0c5e252c3e98913048a21841008087127225042bb80c30836276c27584ef11ea122c03484cd04a60b3429185be810f0cd440f80f905e61ac439a898f0cf62aec089808515de2eb40dd84a109821314216814b02f2021c271407f8ff6248c43f80f900fe2f9c45a407f80fe253a089c0f9066a0bcc40f86b103762ed203fc0df0ff6248c089807f127221fc16f80f9028a0ccc17988610d521abc10089cb0c5e2cec47a894114e6244c061841712f613ac4a384bb0233163c2f8411381be044c03fc2b700fd044e49187fb10fe0b7c07c89110fa2237408c8333066a0bcc430881f02261ac208cc14501bf1fec491887f01f2037c4a586030c0222d4471893881bf21fc16f87fb124603e448887d111ba2f9c45a86051272037c199833505e6218440f86b1056e044e0dd84a1157619ec4c7873512b2052c0bb843714f6059c0b48429023204b42b88a6c81bf248c3fd889b10fe03e45f388b50c0a24e44a782df1226177c061894116c60bd4358867b131e) (ReplayFast.packedGroup 6 0x1a5459d4c638d2e2cea268c4e703361342630c6710d51317e0918c5d81f21f9a62dc5fd158131662a984fa98af1dd43138afa98ab071c1608069156a0542629c47f0bb931462fe8c22989f06ec0a54c4d939629aa3a2c38b0e89312e2bb8a9f09f531261608b3a988f119422b845b188b06942674a478aa2291a621c1b5068526964d282f2988319543684c3f88ca115a61ec9bb183a114261dc0ff0fcd30e630385dd0a8215641cb4a0d92ca25bc5064c37897606a427446e1871a1b8437a499b8a1e1434111899a986b1ac43c8cabb0e6a1e424cdc99b071930ce1128aa90a2630c632986ba985f1104222803f070912a6254841b09dd03be02e80ef02a130b607882f28243048408e89788e8f0b9c17486128e8b14bc3a285c30b822aa460e844e8e8b089428887470e8a1afc3778aa90b8a113a398c6670e6130ae297838b074e30a61b284fa984f266410086af0c5e2a8246dc43d14f60d9c4f342b580d214bc1128aa111b60c041288203056a2c72612c51d0a2e0a9411d4c2388d21772610c607083a11fc2774567864e0ca42b3816d0cea1be260fc0f303722b0a60ec6ef0d79271616089c49837059c0d5817698330b9453589bf937e26ea60bc86d0a8e21ea60ac2e51552304e4df869e9823162c2da4c0f8d32173a606c42d0871302e34c85f4981306340ca84de8317062c1a14c0785320a4c126418b83160ca2602c2930d492b161728ac498070b9408f82fe980317042884bfb82ca060a2cbc5970be52fe61ae835908692fa6552879e86db2b0c0a8843d00ba0db22d5c3f507f616aa5d7c53d09f92bce5f7807f13cd009e00180270fb62bcc41a4b8981f22a9a55bcab70b9d2d3e53588369637071c5934af38d122092577c2bb104529c62f985a7068126062c685f28e57070c31846a184a6079c128448b8ad609aa02bcbe90a31000e01380030fde015c24587ef0d42174c3ba89ad10e60b7c55882f310aa03c419b88128d431a842f7405780ae122e29b852d0a662474474891f124215dc4bd800480af122c395892100ae180c45485d3038e2602395c8730b9a1dd44b989ad152a2ac4454833310a9122e2e6877512e6122c49080570c062644454448b90e617343ba89ad156221543b986ed12e60b7c2458a951152181448d800514e20bd40fc891d0e561402538c0e501e22bcc409448b8b9a1dd44d68ab109162152395c36506e62c6c47446a1923a160400244cd9392174a245c587000b23ec3504003804e000c002848b0a6e14b429987f50fd21fdc3fc81470afa25ea245c48b0b9a1dd44d687df05be2ac417987dd01fe0cdc3ec448b8bde051c2c087f4828f1fb40078bae800b000c0138005026a173c3ba89ad0c4e25cc3b489cb0b9215c406f887d0f3a21c40a38803139a219c43c8491178e276c4368aef10ee106c27584ef0976122c2f884cd0b162d3a38dc063036e05422b8c5ef073f0e7c2bb858109b7243c00c800f17110e7e49f89070afa0064007839e892321f42bb8878806f15fc38d40058a66174c3ba8973026a001407280f901e6200c01b8147866a0cdc4338099976e211201bc5ef03120fbc5e340058a66174c3b489cb0dae20443b5896f0eea189c04c8bef0ae2190c325872b028e14cc2e987750c4e1da44e585710ed625bc3b8865517de204436b80990c8601fc01b84db0b8a29ec0dd8a27000a05b4538414780fe1b5c2fa85f30922132c2c68429028d2ed615b82c110912dae03181c302a1000e0138003176a1f8c30187f90a66172c3ba89ad16d603943ef8ab101fe1f743ec83330312023c0498baf8fda2eba5b5c7fd0fc618143f986030ff214cc2e58769139606cc40887710caa1dac4b78775135a1fac3c587e514f61f7c16f8ab105ea1f740fc87f503fa08142c1850106ca10e421e842d093e184c31086f90c8616345b54bed8b0614025f4c21b03f209322d6c5b30b5a104c3214bb5975a1fe430087f30b9e1da43ba86c112e626b45db87dd13aa1f6419b8bb501ca060c0b287df17cf0b7c1944bb5931a1f7a5d6c53305822ae25c5c24d004609425c4c01700352dce14985f2955f0d7c1728884942b126c26f4725808e01140a743d187a20f3c21e471b8b0624fa36ac53305821b520a3c3d50df50016002800105da051a1eac43707aa10e236dc61b0e3a129a1ecc4910c6a191c38d8725099610a4517843707aa129a04cc5cf0eea189c0318151017e02f40a6808501321dac4b7807f0ed2272c2b88bef0ee2195434b85330b6609442d882530aca163c0f383d90b8a0b941768439046200bc2bac6130d090f660f3807f1396260c5578a150db6184c0178203087a0f642ba4a158d0a1c8450a8230955f079c216811b0ce208c432686849503181430189368ea72aa43a94497885605ac24e8491092d28564dd85f50db31244265407f86ba0d6421c403782a201745618bef0c6a1b64299898314fe01fc50a8037145d1cce0b683288ae714f455744db94f61b5c21b8439093e136c26b835916f22e2437d4003800604d20d7c1b1068506761568340828f14cc2e7876b12de29ec3b4835f0eea189c5f787730dda190c31888cb0c261b84034877f081a0eac1d4842d023a0d9c1c887330ce1000e01385cf0ed21dd43b98983139625cc36b81470006039407c80f301ee21944348803171e29fc540814110ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2c3420183fd073e15342fd85b49b0b00d403a4d83996e190a6bcc20105f12c364898b0d073e243c1fe84030b7216d430188a7054e2ada586c9131af2360c1fe839f0806243c30085bb054e2c326c1c9131af2148c2e58775135a25cc3b489cb0d82240c48b8871117e1ecc1f982df03662a0c4c6832900560d041a180d519c935ee11283029af30e7c48783fd0806229c6bc883305a635ea6bccd791225360610d8225121635fe1ff84030a4135f62e6876913062c3a6bccd79114d35ee30185ba9af3148c48785d30eea26b4301890f07fa0e7c20185bb05a2214c55888709aef045c22f4d758956139a6b9c1df16e135c64d68a829adf01cc3564d6d87fe100c28b4d6b897200626b4c60503b612c42754d67841a082c2c44d6588fe11a41ca4d63923a03e43fa4a23944625d26b0c22516c1357e22988f2935326a40a54d5d9306272c3db8d5b967e17d26acc29f0b3d355e5fc80ed0c252fae367875917d60d126aac3911651354e43e86f7858220922c2c20f0b0a1bda6a8c839058224da6a7c2dd137535362c380189a8320e441788371a8220f26a5c87d0d3e21ea5d0cba11125352641d893d0a5224fa6a3c93f0a6a23ba6a2c371096a11023d5c2dd0f560d026a1c471090a0e52594c0671651350641f8115108534fe2598bbc9a7b03ec3e14d3b80ee058a69cc47912ad34de074877c9a6b17bc1a88026949f14cc2e98a4f167534ce34c8a6a9a5f04b46994be18c0634bc5f04d33838a018c0a74c0783f2301a698c5230b6d28d64b78a349a5f12e45de4d2d833e05c2695c6470cba04b2694c92119f62992693c20503fa185a26ec4dd03993496049818499cf1e0c2fa4c8988ae326c0d28c89001604f2643c2b916392f4e10d834896f3128407f84291671299e2938bd28af315e464346e186b61b82465c35d14cd036e07480da80ff01fc46545ab8b562de246dcce711b50f661fc83d88c830b743204c2785ba309a203c3f9080d32a61fd8ca897ab0fd45ea44bd87f212f2662c04919890486023812082870fe40a146e187f21b82533c04714cd000e11f8002905b1e4c4164cab855e32aa062c559018930e60298c38985b0b7c61640db85d2036a629c60718a5276e2bc89da91a7012c4694ccd8aee3332388c0370e2109163018244957b214c55e40c39226030a3bcc0530ef10e660298398872f014c1cb4d23839218c2690c5290582093268fc377088d313e0918c4e9a3b18e451b4453844a14bc2294d1b90da045443a4d19846a344268bc10d0ecd0ec622f83b108b11b8626084bf0dc134562598bc69a270434083875c9a2314fc28e4d0f809e014c22d4d0d939617ca1cac0530729342e2608c9c9a130cd425c85ee822b149c2c781149a0f08cc28c4d058272117a207c40f0392138a2dec5a10b79340e19b88489a0303742244cff8b1633722d7c5990be510962b785ae87c70f8c2124c6b838212846354cfd8b16146a67dc5fb124133e62fd893699ef22a415d885499eb17fc2fd88b299e7251430488b099e317fc4544cef8ec6182400d4ced8366190a635cc6b09bd33ae26084a1197933a615d87dc99cf0d741ac843a99cb072419381e9051e25e2399c6470ce61cca671c577153e140202fc0f500be0542670c46113bd0e1e01a83868433002c00a821899bf03fc07887ee99bb08d42a48518822b0e2c26081150b822e92605cc0b0b9d30be23084ab185d18460cb86108a3f152c1c9851e95ff0fbc57f4cdb802e003c0874cd9908e08044134cd785ba2a72500c4731401330e661830099ab03c45534cd389422cd2668c0b9154d333e07582f2999b14e427d4ccb8a5a1732600cc01089d332616e82f0998f119422249ab82460b7407c89ab17b93316110821d12f1330e121814c9863069409e49d985a215ec27d84fd0b7e08541ef838288a7048c1c589d908a617142e08301186214424ecc7170e261afc32983010b861442062c47f0c0e10741dc83bf006a01d406280c713b23082660c6270f1132fe2e28452997b17d44f884de9977048c1c58b449847181c6114cb9822e116265bc0e901ee184a659c2dd12e626b435f8cb3068106fe28e85170436162c0df8a36996b04242214cb385fa09041784cb18b1e0b044eb44bd898612f44f349e593ca0be2657c47914c932b632186310c261f0c07382f2995714a42c885b09953164c2c689e6994f0d0c559814e94eb10342938a7498d731ac3974ca581a604a2651c52707160ea21cec735073a10d2650c0e50889314e2ac8c52993f08e41844c9d881a13824f5c9eb0f6d326e22d8457034a037409e4c9993962d62637cc6f1321325e10d82bb130d311622d8c45187d16a62d485f2992b1ae4649c78314d532464ee84e098f331e427d4c8d8b063232647c429089d32361088bba99170ac41a24c89888e11142598384951b0de45464bd588262f525f8c0f917e1321e2a684fb07be32162df85b5053e1682641c55917b132060788afa98ff264463ecc4d0d9531ee28e81f3184931e6020838298ef0b7407c862917b931d64ee834498e7188436f4c71881a14d42d84c6f94460bca636c479162531ae4b7843698c704044bc488781e20be23a0c40d0b66318c3af450d8982221a08ac50d0e821e0c54241118222002c08a49e9860227a40a64c698a76308a633c47f1625319623a85dc8d2b) (ReplayFast.packedGroup 6 0x6cc11ccd271a4500e6238887f116a210449c8137007236bc3b3823903ee327c13182a102be0cec16f819f01560c9c40f86c10d962752055c0ab030536be238887f116a24e423389231b5e36d640f8db3838203fc3824daf88e221fc6d78861011e36d26d7c471116a24e42338923056608046dd84711ae636cc04880c2807311c443f88b5108224e4233892303f236bc3b380391b6e21841598db91b77207c0e080ff14a136e62388db49b6f08544a04db59ae636ce0af81889b5f07e46d7886117370acc5cd4db18d9a25945414daf841e25026d6c13901c629a46824dab99b633326d4c0ed0d8225cc4d6834106861ecc1784da781aa1eca6d2c4b3028d368e4cc8d029b4315bc2c18bb50b65367e2c080189b3b119c5964d9b91a60ea216ac2d50b7d3666267845e9b2f0ac41a04d95801e005c00c87489b1f0b0429a862f0caa09345e98d8e9b27162c6c74cb5896e32d26c8c2390a39363e1608c709b1b0c443fd4d898a92157c1cb4d878956360666d84409aff07043824cfd84360e2467e4d77866e2edc4304d7581da349a3bcc5210ef2146268bc1071a2d1ca60c887289ae712e40614d6f896634d26b6c93f1ad714c44774d698b0234f26a6c1f9150535162318d449a7b003c00b80190eb534d600b800f00321dda672c53711dd338e007821699b70e041bd8cc18796324600b801906c11d4600b8019001e1d42644c9db018508c634582309897006439b4c3d86f61122618c5370a6623ca611c57d083216d25fac39708ad2f2e15d89b2971b12cc13c4b6394fa02d2584c88d11592a7e0348b2e9453071c64883429343322422d499d96a62fd441149179862115a055c0ab1ad5244e0558d4c8c2302ac308490f8156338a485c0ab19b5241e0558c4a801f02ac00740178156005a481c0ab17950066055801891ff02ac54f448d81562682057c0ab015d0e46246839082e305c40bf403f888200fc22248fb8966030a473c5ff116122fe2a4853b1075229e2318956911b0c3c449487183f22eea419c07b0fdb12bc061472981ae05b4514812c8d5b153461144518726151c28e440386ca2bc2200c0e50e090ffe4958cc7123d0ff64a3892f11ea2aac4a043c7924612dc40f4289896e12cc54840ab8156244c48782890a4a242c1e38906851302ac48982890ba502ae1fe840107fe240c2fe80ab11f611d46ba40ab8d5a100c3f680ab0626223462f887088070c7405543ff81560ffc20187290d5a20cc45389170156243c1ff83fd022a239c2af88bf0fda071c22888fb08f20efc1898055111a048c0a78cc1150d114648789170d5a045447388bf0fda1144446831301551146260845113722a1a45fc0ab0abe12146b746ad87fe100447f86ad08e2115a356c6ad11fd214e62083448d5b1fb41ff8401187e23ec41988a70d5a214c48146ad87fe10043564853838e2fdc4384833863202aa394c90b0a92145a144c871121e1da44e580ab05122234394891687e703fc4c64289921e0fcc453877512e60d0415882c5135a1da44c18cc9051225d23d9c1b519c91ca634f890b046a35fa266c0231339123631086e487e70fcc446876913060ffc20082e5091a2e343f6448d862e02aa1f9c30b01550f1e05583ff080614fc28b40ab815620ca1dac38b089d0a2601588bf0f660fcc1a187b7146e034c0c6826f83ce25e20a4c9ad156102ae0a48913121e14cc0558b09111902ae61e88a7121e0524489853301560ccc4388b1910a502ae61e88a7061a02aa056c4cd0f0502ae0a48913122e243c61e88a70a6608fc2d180ab07fa10041e387ed0ba61da43ba876b0ee6272c4d6896f102221c461682df15622a444298d69120606cc1378171015a079414482f503f2241c2c1850109fa0d941da8d3506ee158c11c8d7e876b126425b843d11f50a2648788bf0f660fcc07280f901ea039c47d8617096e18c40c3807916c502b648b81491226243c29985d30ed2272c3ba89ad1562214c1e38c2d15221a5c1ff8403015a086c290869f121509be48181491226243c48b87ed0a66174c3ba8627135a1da44e583ff0802100c0688d0511fe2a142c7890b0a2e09bc07280f911f612dc2228449076a1232137c8bf0f660fcc69e82f4815b02b4137890f0292244c29980ab02e21ca4047828903f200f41268187054e17940fa42898512160c4834d3d9a4e02143184c6b9a7a0be261ec14912262eb44874ab98a662ae2584cb091b022c3a0a4cd8d02912fae4e5811896e3071c1608c7519392c3621484c118d5052648b890f111a052460a890a8baf1e0c5f541498292175c6b646ad88d2115a0a4c87107fe10040a4845707fe10040a48c3f11f63624453831b0fda03e448b846d11ce01a44838d8712161ab46bb814c8d5b243c5eb8662829305243f68d890636229a0a4c149120623fc48b890f0d5a239c08a8d728d5b23fc0a48903122e1ab46c6888c8d5b130448782dd137630f435c88fb0f0631b4543890a829323fc6c488a707fa10041e38b0d0fda0b7c6c6888d1376048c35e8abb16e2239c23f84ed0352076c54880f10292241c02a85530d592dc66c488a7161a1fb4034814f029a06a407c8b7108ea23ea6c6cd89061e229a6c5c1a9004d362648b8d731962243a620cc410b61361e29d8d6c9ae7242c6b6853b120d243e4878906961b120c6b9490f921e)) (q (ReplayFast.packedGroup 6 0x8f2393cd330ba50a363b489cb1a4508f62e9877512e6275440a416f8b9e1da4360877512e626b40b740d9815200e417d813f047a11ec5a485d30ed2195c0488dc9107a20944188793105e20dc1c584c101b21152048c47b066e024211ec0a9033e08e63718836833f00e42e78769139629ac2e7876b12de1dd44d689730ed2272c43a87bd11fa24644958a8303660d0c4c685f50b5e2d520bfc5cf0eea25cc5db40d98b9e1dd44b987691396310c06c865d188617dc1a185990392191a0adcbb710ad02ae2bb854f09f902a60af815b007211bc1cb84670152209441a8cd30ffe2fec0558467015220d4237815b00720e5c6d68c92815300e42378b490ba61dd44d689730ed21b04233816f0152057c0ad803908de2d242e98775135a25cc3b489cb0d820e5c233819f0157117c53480aa815300e42378b490ba61dd44d689730ed21b0423380a902df27544018c9f102502a60ad803908de0e5c6d6815f02b611bc5a485d30eea26b44b9876913961b04233819f015205fc047875d02de0d5c39386c90ef635541a180ed033a310c11c417f88ce0a343d98872815305fc0b88309015208f26aaca830eb9067e5fd83371b8a21ca0bfc171033e05fa603c2b3068d188625080ff16b502360ba832880730c4401c808d115a22dc31088a908ce1b8c45546218072023445688b70b9e1da44e586211ba6228a310c08d007222b445b882910ce10bc2e787730dda1dd434b89ad0ed2272c3d1889f114a1724282839b0a6e121c457844d05be06cc5588aa705e22124076810103fa160c6938621180e1b946aa86309ba711bc6e8ca6b1155301e40888b30be6301c57e408d80720234652c877120223343e088390b9e1dd44b989ad033a329440b80eb1aea373e1a18dcd835a06f43184d759a4e31aa075c2e301d62a9a652c5cf0eea25cc41c819d0ed21b043e08901027e05cc16f83430cf3062c1a080bd09b9023601c808d08de19e44408a6390ea1b8e69985ce8cf3023454480390b9e1dd44d689730ed21b0423d8af90072173c3ba897318861da432b846f0736141417d813f0cf220dc2608dcb14c60e3c37180d9994a04a406c8aa68cf311bc01c85cf0ed2195c3ba89ad12e60e6c282819d0686012c0da81c90cf2372c47e88c90c622a0c6ba898c9b971304647467987ee19e26e4c77512e61da44e583410566370a696c9cb14d62322025c04700962d143de4c6b98d60bc2046c08d007234b4412886d100625fe29b85d312fe2752696c5cf0ed21dd436089cb12e626b464f8d2d1b8f27544104d2d95f2119c4ea8d2394d6205264fccd30ffe20243c7880f193d2d3e31882ad06892be66918834811b023401c8d2d066e1ecc412886d108a14dc57c47b38b9e1da43ba86c1139625cc4d687b3169e210a3d9c7b31b8b348c2338ab11b8729ac42b4d2d811a34b404889249a5b023401c8d2d104a21b4439853708ce174c69988749a5b023401c85cf0ed2272c6968b4f906a119c5a74d2d8072173c3ba89ad12e61da4360808d0122348a070c0e1030502460af84b70212062404882d919b60fa41c24d2391f223143dc82df06862a0c4c68329068208146d3408d80722fec0464c9f85be1b161a18a83131a0d0410286c497f7173c3ba89ad066e0a3444088430f672ac4431428d8b9e1dd44b9828d01322092146c5cf0eea26b44b987690d820a3441182df15060c9c1398340851b173c3ba89ad051a173c3ba8973033a1dac4b789ad0ed2272c1a18a83176e06cc4c686d70bea07240fe879709ae1eca046c08d02692d560e484d7040a07f43d9cd570c851a962e78775135a25cc3b486c10d4a0d041a1883110561e4c16f8bfa8d4b173c3ba89ad0f660a36102810105f102360ad808c82df2b9c3ae408d8072057c2e4842f090e04dc0468c9f002a34b4055408d8072173c3b5896f0eea25cc3b489cb0d82057c2e4842f090e04dc2828d230022038c0b2816f16aa005c1e684b903120fbc04685ef015e183c14685a30bea17cc1a184d717f21a942b5832a9a4700e42e78775135a25cc3b489cb0d82057c6498dc301221b5c3ae83570d920b7c1a18d231505370e00e875d040a2a0a649c82505be324a3d9c2df0b9e1dd44d689730ed21b0455382f101da0d0c3e2890511a21ecc1a04091801e12e404881889b830da421a4dbf836a137a6d4cccd0aee0e0c0208afc99272094418882b0f261cf400e85cf154e1da46d4877498eb31d4556439d894213041ce8a6a80730c4401c49b7889e26dc6494039862a00e26decdb115290e7621487810f0e25bc377839c9b7714ec5294db994d61e244b989ad0c460d0c1a08bfb931a2a0c07681010f6500e601c8939116a253c420892f17f636e44978a6b0f1225cc6bb4bfb9272253c01c892f116a2fec6dcc81f18c731f44ea4bfb82b621fc45a894f127200e44978c63096e0b7c535878912e6188c1a1832903522fea631c87f116a21044a78939007224bc3e888dd1222248c0f5c42905be29ac3c4878112e626b4311864f033a0d0c4c682f1031607ac0e480ed18c500e6238846710fe24e445a8841124636dc0ad80389b6f36d419b8daf90c22e6e1008b9a9a4726341a086c581da1eca01cc47110fe22d4420894f12721f4446e8911026e00e406880e302ca0a8616f83290d8a1b0436189690d961e04178819d0686) (ReplayFast.packedGroup 6 0x1f4446e89110b0635cc06186c500f61e2430785f30a72333457e858b07be2d1a6e7ccb30ee915963b987350ac92d1e1078b469b931dc432a860f10fa10346d085ef1b8f12e45e34db79b6e21fa6e2cb49128e14bc47a4d7b827e0d6c2e7887f1957251c5b389830d721b2c3c187d111ba17d40618343079a07240b8435b8eea0d6c5fd4565881e302432186310aca196c000812a98672194612c89b183b1e7c442888b18c1023e01b808f115a2e2c23884851a86176c493887711da224c41c8c1d037e24d260ec2dd071614bc5b38c331306163c3658937176e176601c885883d72c3c0adcbd30be502fe05f84dc811f00dc5c58471090a350c2ec85db011e219c45588a9114620a4441815b1162231c457415b87162d9c60e8dca811f023c41a8157104e06fc4124157905e20dc0ab883c811f023c4478873123229ac6598788811f056c4638929195607ac434808f19661c5a0f5c879120a1f140f548c7984a147400681f3118d056e0ad8cab098235ec3a2886d0f5a22e447281ea9af71f2446a890903d621ea655c8650f3e221444581ea82b721d4495889105ba2aa44c186b90d961e0c494815b066e241c34f892c971700dc19049618b16256610d851a8b3315ac0a145658ed625bc5fc87691306184c3a3842d05fe034c21b45118b9e0fee296835b8eea1a5c3b489cb0e7e260c1128aa91af6258c4b0851105d217d402383fb0b320d6c262812b0cb219743a38647057e2e2a25ec02b03ce040a01bc315006d012e1c581c1058210341a386cf0da21b4c37586550e6a2ca463885b3195632744ac8565097900de02588b7129e370c01b88209b87036449d4037806e012c492804b026936e61078bec80970c440254db197ae1da26d7c6510ee136b650381198d3204626d3c3770aae0ef201bc03714b935de4978d7710e936764978d7791fa1ef44648c6096ab2d5442e4d75801e0e0a054ca830d5225a436086cf015105be16f816e80970c540254d5593820d0a68dc81b103a04544064b5590ae213c08a885e8097012c49c85cf10ee22b441c87c1119a240409f8b5496bb2e3422249b7915e29dc27d404b809626da544c3f3100d26de45a85cf0ed2272c6e88037136d012e02580371a362a2440f81c106861b2c4e58a6b0bea24bc25d8b5c9a6725cc4d68b04951310bc01b817302122a22692c20114b22eda68dc04b1246210443f87d111ba244401b81eb0d8a24bc3c489b7826e26da667c8250f2620ac4188c61833e173a025c5cf18c2012c07287690eea272c4d6898d193d32962c585f69927173c3ba8c9312e62752630c137006e173c379876897f72fec43d404b8b9e012c4128793105620c40cfc775135a067a025c5cf0eea25cc4ea8c930ed2272c6308c9f006e296c0254c9f94d621d2025c7690cae2854025808f0eea272c36b86c499271dd44d6880310121e3c407819f931a067c5414a15942a21ca630c769006e04dc3794bfb8f92235448486c496ab1da43ba86c112e626b40548b05960a2cf66ba82e3199d2c160ce8dce94d322cc4578a7714d12be62bb8a689513248c1e3844494d3153c50246f38de6116250ac775135a25cc3b486c115f1282e1448812937b334c40346c585be25cc4d686230d8926de59e85f4936307ac43f47b3897e2852383c5cf0cf335c43ba44c39b620d0a01bc311006d113e097872e851b346c43e4283822a006a136c343068202f415584dc846f079c405419f80560b7c3b487750d8225cc19483431b4e0d020b8c5f30b5e16540a1408b851a173a01bc08b006e0c5445a4037811600dc18a893882df31845414039866e17ec2bf85ef097234d201bc08b006e0c5443f4037811600dc4a7847d165900de0458039006e210441e8471090a11f441b882f106a055e2608429071626da01bc08b006e055c0af81c102e211c40b7815482e307044918467125e05be53589b10685057e40f847d1025055e18a8db4825f25944b789bc806f022c01b812f02aa0b7c535878912e626b43118343065206a40b2815708fa2be20abca0b02e6121c1e38d770212060a0aac92f08fa2462097c037011604bc24289f5122223743e882df1b7104ce4e08340825f10bc18a8486806f022c01c84711b5e11c42378467124636dc1cb8137006e038638385f4806f0b7c3c48973135a188c1a08a9505e20c9c1538037050502461a08343057e1372047c35b06ba2324260844e8117022c43388b7115a173c3b489cb011e374440388ad08ce334c454408f811622b445b85cf0eea26b43b489cb0072374409b846f072e023c424833702be117c13c8a6909723492047c8291562219a045cca5012204dc08b80390116023c44087d511c224544218949126220842968cd301d6173c58289250ed21dd415f82ad08f6195c4d688f71aea0e2c31884c308a9023e01c8091026e05bc045c09102ae0554099812f009e038444088430b9e1dd44d68ab110c60cdc0b88a83011e022c0fc8743015e08dc13681f681c3024409b8239012204dc33c8337033e02440ab8155096e038233cc5cf0ed2272c0bf8dc281230244652423d82e602a205bc0b709b902a616f8343033a19e2048c0a90b9e1dd44b98dc70152220411e88430b9e1dd44d68ab110c617240488a89090d08f60548d9c81b3070459340a981b202a401c816f82de11ec5a485d31a66))) (q (q (ReplayFast.packedGroup 6 0x1adc4c189650d96254c411883b117e160c6a684fc8c730e6c5fa4569904e12ec26086390ad220da3a3cca90be51d16413856999721eda284c5fb118217742ac8bf482af08e4412808b04721ffc01b8827011e055c41e88c1107a20fc2fa878912e6254c41186bf0a12086c51b4509866e20ec45f85830a3213ec05a8d590b3e0fa42b44157847220d401b882705ba022c3c98831011e04fc0ab883f0b1e17dc3c487810f0e25cc4d686bf0dde254c3db8a37045608a41a181b5039218c432d86810d8600046e585090c9d0006095800101da082451d46c3885210b409546a78f2620c4318865b08ba20b4095810116b51176076877c82af20d42fd85050bba15641cb815708b617d408b87890d7e1eda150c33714ad08e6045808f05421a9c36184bb098208e448c887313aa1b4432a86cb13061edc5b38a37022e247c10d891d08ba230429d88e91242364c28c42398d86130425d81c109420e743a2874710f621d43938d53068a1b2c36982390e6a2ab44364747844a26144ea474583820e7436185fb118221ec26088750bba15643a346c393822752353c2a1006e223c6d9886482e3163c160834510a61b2c209840b139605c22b9c2c10b1e2f941a242a18116023c2b982a10d4e200c25d84c1102a2d7c16e8bdf10021b0c40d88190b062eec10a820f0e9d1b0e2eb881d103213662fd89e287f70b34587435b93e621ea150c5730116023c150835b0f1217d453584bb12320fec4908d2911821d1c48f43fb87f62a521adc2e512e61afc554891f11822a5449042a1811615cc04780370d4e0a841ad82e509b2260c3658bb70d8a21f434ec5fb1b8e2f3226ccaa90e4d0d6e260887510f2305416084bb0d3a0d6c35d89830d960d1426c887b10da14ec3a2469d88e221ea2b4c2a3050d0a8635384c1098a12fc1fc8573027e0b7465987890be621c434e8049171e2c3c5628aa9043a15a42e3835d085a2f0415045698ad2166c27a874c8d3b0b745ef86b71306259436186cb131a33241948327033a03b40fe856b0d3921c616e8bdf152a36f4435858d0d9607f410289830d820d7c0248b8f06520c9c06b8bce8e8f12ec2828bf48e8b14d437445d785822d9c2c785290d72175a353c08b0ae6023c17285f50f121afc55486a719661c9e43d88c110f91b1619b88448d4f17d43c4897315291a961ca88c68b5728dc6e58cfd0bed16a655287bc8b4b2d9c2c786b90f0617da2b9c08b006e223c402803710ca222c442879f17361b144238789066e22542c1851111321a7c6de8871112d15962168b388a2317ec675408b811614440b987448a23022c4148807006e220c6d1886689ab089458740d9898a2dcc060809d0b521a9c16340998982273a045c0d901160264242c1c1124621fc1cec0ff0443288c1a140d981b2022a04cc03701b2226a045c099103e022c04c8819013204fc1ce87ff103e204c22685111036173c3b48983006e11c44068537090a13141108b0e890b302c40f43fb8d96260c1adccb9171d0b3635c8ce6848f356c5c742399396260c16642218ee61bb43b5896f0eea25cc110824717f208e2166c39308ba045c166423987f21dcc376877512e6088410e8239048f135c26a8345057e091c6cd42398ed2260c02487730e6a1dac4b7840f0aca190c17f87470b8a370204cc099047202641ad891111ba1f4449189b1125d0d6e6bb8099999e0e741ad833707f6173c3ba8973196602621fdc87f10c20b745ef435b873a0d6c1fd8940859b0b3418143fb8b9e28541ce835b0d4a21e21adc03706b621fc1fd847119550fee1ad8923089a2d1c6e28d7a86b7173c1ad8dcf10e50d6e09f844d0b9e0fec3ba803706b611c45fd435b889a173c3b489cb130615cc29b848506b612e42c085ef0c1e17cc29c858b0b4a2c3a2b9cdcf10d912162e7844d0a6e0d6c6d48dcf1b9111c61c9853d0ae631ec055439d806e30ca047c08f073a11f423d8485120223343e08839115a205c49c88ed0a6e174c2388774890b0e74233847b08fa121441488b511561c9c4514485873a11f42338485047308e44204485873a11f4233847b011e10bc24285ab18c625fc49745ab91ea1b8c475448582be1ffc40a872710190e760478037073a205c2d584851a8626f443b4985930a2c3a6dac93719f233ae2a68906937b20e4449891b01fe25d435489331306231c5b389348b570e7441c808f102e22b43e089390b9e1dd4466890108e334cc43b439d811e16ac45488070e8a11c424288ab073a228a3a2c867116a26f445445ab811e16ac41a87ff094207043a284711b6a20da3a2c0d9108116ae04780370b5611c43a28ceb1ba6318c48c4dd393aa1b3436989650e6a273c26088751ba303fc4ba4ceb8382223c67588908e8b350c2428471100a205440684c10e8a206c46388189b6b130465e45ab811e16aa024c04700920c0a2d5cc93124636d443f442189f60f7c2104321881a16aa047c08f006e0c826dbccdb08910c8623e8320807700ec1c247278a6e1c9a11ec13f115a1f0449c85cf0eea1da448089730d8208f2463c53b118d2a9664a8aa4999f333c4204da3916a173c3ba89ad05ba368c45a85cf115e1da44c18b67116228dc10d8775135a272c55888490b0617cc13c858b097214642f785390c1d35de3718d76968f21fc01b8db71282226c16e8bdf10c2) (ReplayFast.packedGroup 6 0x2504108845084130824243c6e31b3908260ad808f0002082424381f9090a207c4a084518b061142243c209089a056c0478001027e25043e889110b0608442438527146e33243588969131e1b3c4ea8c4306820d0c40f829103920cdc31881030cb6126422e812a8a4f1adc4b28cc8890f08442c18c3b103e114619b8d7302050826226815b011e000409f85cf0ed2260c51b87b70eea25cc13882dd047e11440f38aa718860404076812b04121a0c32e44518eea26b4664410389fa17bc2a8860e811f056c16e813f011e22a43dc88c5124621542e78aa70ed21dd44c18973135a1edc4ea8cc901a607fc1038102811f056c00085a5011e109424388ab115e22d42e787690cae372c2ab84c11396260c51b85f708a2142c4584425916a173c3b4898305ba1edc22688b50b9e1dd44d6876913961e8c44f813f154e0bc408080ed03fe186432e81b30255023e16e8425090e16a4039808f0b9e244446e89f50982142409381250bae260c32b89cb0b5a28dc6e585f70a96149a2ebc6a90d9625d46648341020207fc15c82ab12f116b626089830cae272c2288a371b9617dc293c50b128d023e16e85a90ed21dd42d58d2d12e61574047895312191096237842511ea1eb447288b9011e173a212c44d027e10944a082dd0b9e2c9c55387690eea06d408080ed130626b402487b7199204ac0ff865911a2184a212c13f02c2149c2d685d70b9e252c4a38953081a0aec29f86cd0da2261c4b28655043633244e381f90b16109427e45d78eea16ac4b9853f12a625122d6c5770aa216ac2e7894715fa07e412b8cc9138e326435445ab8ed21dd44c18973135a28dc1a08cc904360a9c5b44527889a16ac2d6894b12a6103429382bb0b1e31022d6c2dd0b9e2c9c55387690eea06d40e480ed130625cc02487b7146e254c095822b121a2e1a2d5c44d0aee15442d589110b5a267c66445ad8fa21aa44b489830d9e1edc51b8c430682086c11582a7057218c4130865b0426083409580d10ecd16ae2e7852b0ed21dd466b898312e607e451b8341043625da2d2c84910c221443cb884b18c1056e000831d006e219444d8c1d1105023e3ba897318861da44e5834106860aac15c86310c86023c26b85f4811f1dac4b78775135a1acc0808d570f8607fc1784001800224cc0ad8001006e023c2d28877115a20e444982dd17be21642c18c15126a2eec0fc8dbc8b4b24dc67c89e282b700040ad8876847b2cfc605415b8002240446687c1107222b449c85cf047a1dd46998816806b056c6654031888e0ddc1cb8c44800300d443385ad0b5600d401b8001011e22ac4148883006223045ae80e514d61e244d682f9115e07e42d2403191561304458822500622d9c35d86bd0ca61bbc2eb8a691145175e297838b180116b601a8829006e023c2d588671106175c0728d5d0d520be445781f9040221242c185ac8baf00d400085ab171a331a2d6cbbb09fa22c42a68c15116516ae01a8867000200d404788b5006e220c16e8b5d0ad30394553415b93162d9a01ac037006a209c000808f02b620dc6318a5d0ffd056e52e87ff02b6209201ac0350002023c2b48a5d10ea318c4014569806a2e2c000808f0ad22974659878914d6348c2f981c110e234744968225118224aa2d2ca99072a36ea2b4c0350002023c01b85688b130f9c2c445698ad20f6c4ea456994ba20121edc6cb13962e8201ac001011e297401b803510ca066c1d7c6cb048f260c4e58246833727544014035806e023c0008b8b07b629742b480351036230440e80a1996621c403bc7890be500d60e083430d961b344c189650f6e25d408b80e508b6116422384cf0142066c0b18035075e01da2b4c5d716ce1adc4c189650d9615a42fd85dd0a9a275440c4569903a1f3446c890d1609122e2a98a0487b71e7c4458a5d100a2214699875f03820d0c36686d312ca2cf42458897118222641608d55097612fc2628c3f072622246388535081a16342c985ad0dea18c41ed80670c89122e4428a5d100a1e7c1a186cd12ca2cf434d86cb0d82222c69987890a0a17d425d8c3f16be0e5c546876503ca0b7c5cd83270be616bc24542cd925e29ac3c489730686070452f4239903e056e0e0834302af3574365408b87122ca2018c58f150e14a43c487850d7e194c4b140018002219c0458001105200dc441808f02b608e4455803111662304458822507f500c644188a91052169445881571146151c2148031043628dc35e86b90dde1e0c5d58dca8063151c018851d0b160e245d24239806e023c045800102b6055c45182cd000200dc047808b02b6055c45188290472220a0abc157073620a444185a5081a22c4457853b118e0e242b486bb0f0a28dc5e985f682b720a444184bb098222ac0ab8c1502b622c45b288a282b70e6c4148883182a103445888af0a76231c1c485690d761e140ad45698a6a194432a83a31b4230a20adc53b1106056c51b4509992a1eda228c9830cae272c2d542cd916633d453242398b4a22c4228821b059a28da0abc8b319ea09f42ee4001806e08e44138835000207041ce8824800308e401b808b011e055c41284bb098220dc4138835027e14242b48639105e2d9441f883d1826135c0e484c1098a1e4c41887b7146e08ac11486310d4e196c340870d12e626b44a980008c73142441f86390e8a)) (q (ReplayFast.packedGroup 6 0x337c0608d250fc20c4c3ed407f92ca28d2011c02301f2018c03481fd00fd012e016804b0ff624e4043892283930b8c174404b805a012c3f986891235012e01685cf0eea1dac313896f0096072458d85cf005a1fac0cf41c986ba0d644628af10fc9012e02387b912be1e2a01bc02b0f6e034c11b402d805a220401b802d127609bc0e4831d08fa012c4a685fb13c6250a025c84308fa227445b82dd06f6218c52e88211286160c025848b11ed012e16081c1068e1b3c34986cb13061b4447087d5073614d417381f9177625241cb822500960c045bd893085cf0b9c4a4853b1b1d0dee42182c108fa2274100894306f620840e08a51068e039436786d10d260b9c4a4853b1b1e347c47b437b88fa336c65a42ff81da269404d42e7844a3482166c067198909be01688b7129e09bc6e1882084df00b41378925129e00dc44e88b71276297416e891511c21f5423385cf154e24c43b487751306195c4b989ad0f6e25746648125005608da137c02d026908de1a08343146e02f4148826e839300b459640fb9306272c2838a36805b00b443b8001063a00dc0168893115a0724000893901f601cc16685ab0ba224cc291807308f60ddc6d383c1046e24d454c84fb199a084c10683e30eee03346b781051a02058a11bc505073235bc45340fb805a24e401b8893115a072400088ed046e0b9c40b80fb0a4614ac2988935126624dc54b8577199a2a4c1bd80170eed0b9e52e81c881f70b742e88cd70ed21dd44c18973135a1edc51b834106860bcc06981e7052206b405e80fb101508de16e84670b9e249c3b48775130625cc4d687b7146e04940938aa706820d0c664802b052202f411b41558d3e2d443c482c5056225cc4d6862306860bcc0c58154859b148c2a5855d0ba224d46d889368393000418e81c8847b0aec5a842398d5225a436086cf031609b20e4c02d127200b443b802d115a246c01b88930b9e1da44c187c1120204fc16e87b7146e173c3ba897306820d0c5538291017a06340aac0ff09b900b60aa886700020c740aa802d11561b8c45a41b58a7e13fa016c001063a00dc0aa8883116a0b742b48155005a119c5ae415f871614fc4a3415580020c740aa415b9a3620520aac001005a055443f815b100607041a186cf1392057c436887906ee2f8c4ff415f8ba614c4295887910fa21ec666837b178d056e0168a5d005a055423388750dc621fa0aac001063a05540ad802d085e00dc09f815f036a0b320afca5d04720b742e78aa70ed21dd44c189cb12e626b451b87b717d21b5c62189d506860d0466480d31012072414881e7005625e20aac13f005a10bc0ad8467036a0554631815b005a10bc233813f036a057c1e381091b6e25020dac2dd0b52173c55387690eea260c6968973135a28dc3db89d51992034c25e415b806e3092081c675174503060e0839c812f22a419b8cf716a100b6016831d000100b601688a9124623e446287b918c221ca016c001005a284c016815b116a173c3b489cb14d622d42e7876913061edc51b876b12de1dd44d689cb0f46227c4528001027e030408181b5094203fc22e8a3b143e00bc04b41b59092201c2d288ae82070b740f382f081831094455402d82b604fc016887f0f36173c59386e30ed21dac0da81c91306272c4b782e51816135c081402d805a056c000813f01820cdc6498485103d030606084a105ce244446e87d110c2089e22880d9939629ac2b240c185ba0ba40608509024e1b8c2d6886081830304113886081830b745538101018100b60ad802d01b221fc37182e510ea173c3b48983047a0bfa081c2fd0c320bfa06cc15b00020364242881f020624bc2848125024e0ff42d6c4c10fa2237448885d71306195c4e585ad146e372c2fb850b128e14fc4a0456585ba260c36089cb0f6e0ca4243c1b30bea035c24a8bc088a31aa43658975188603b42eb410381b2056c242881f005a000409f810307fb114443042b9898a36fa081c941089a089c24c8d5d14e61aa408181f91991089e3e888dd12220b7417482270d96310c2eb422785ba0ba43e889111306272c3db8a3705721b34369812f0e6a040411342b98682310c15c82ab170e04aa113c21b0fa223744888c09012e089c114840f07f90ba60768564844f025c0958227170d0366243815b0b9e1da40168d5c8183173c3b489cb0dae260c51b87b700921dcc39a876b12de1dd44b98bf908ba302409580970cba089c323808f83920d1406084e2805b023c439808f0002284c0478001141e056c2e7876913961b5c4c180490ee61cd43ba8973005a09c40478001047e0ba440181c10942273c1a280d909c50ba6047802d000221e419b85830422371c0814209857631d2016c08f000200b45318a0e805b056c047800108de283c226813f041200b4173cb2709ae302a016c5cf0ed2272c36b898300921dcc39a876b12de2fe460486390c320bf42e282e705d210d421b802d012d18e63b987350eea25cc0e4840f068a0ae442746198dae18e421b86190d8518e636b80d30256186632e8647053217ca104c5cf109a1da2047c08f11521ee446288f918c2248a047c08f041222d42e78775135a000431c88ae813703b460640978c32184c32e812b0136025c67646399512169619b85830422040c293c4b904f10826047815b00020824242881f08a3) (ReplayFast.packedGroup 6 0x78e1a282c504dd053e0258877078203be0e38b2710fd023e1e0804b10ee071c11f808f029e078c6a980ef10f90db6436887d193e1a7c2f98d4b182e2efa0f1c1c70bf6078c40180f306da307c4368c83161a21d21b6c6670d9e0d0a0f1c5fb0d8a0acc5db86cb0d9e272c34985f3193e162c641886d00d2094c12585230a5e086c524414f811e0f04025887703c6200c25082ad0096053c43b42ad8a2221e20f1c08f0782012c43b81978d3a21f411f8d53038e03be434879b13662ee4365886d0cae03bc43d8c1714a60e241c98dcb10e9053e43e823f1aa6071c434879b13661b2c36989cb0e6a1ecc271840b08260362047c3c1009621dc0e3887f0b9e1dd44b98627029e200c0cb808f01ca2b0c43686d510fa2f1c4ed8878832f301c362414f8b9e1dcc39a876b12de1dd43138973038e21bc3cd80f309421c6c21e82b909c62d3c1e786dd06d9023e025880310ee0f040e3887f0b9e1dd44b9802d047e023c24c814f068a08fc15382b3108a15fc5e380270126061c0fa81970146078a047c5cf0ed625bc3ba8973047e071c69b808f029f354c1a2408f8b461dcc39a81c709be1304271840505721ecc3ba89730ed2272c360898310de1e6c4d9808f054e0acc1568b4f108a191c32d857f0ce605b42f9858b0b72053c09682e50ea5053e3ba8627038e053c03489fb10d90ff62f08002878300b402587de86f717ec0a384b905b715f42f74227982a1fda081cce90681033e65485f081831dd4043c9ad06f5012e02580c1010e040c45981f9115e29dc2a684fc817710f4271815101760f441d0841500d618f43804087805a012c45680c10fc622a407c85a30206021c24c84a1093e126c40380cf10520b7c06f86a90d62260c4e58abb0781033e1008d0305b5021e07c87a3113e229409786650e5e1e04067870d135a2f744ba82e10bea220c2f984c5044e164c4148205010d0b6e0fc823f040222bc424858304f2000c5888ac70536032c16d4103809600b445487e30d1222d2060c04b005a1f8c45688a9018203e444f88a50e1e1aa435886c11396263c53d83fd11661084414855b0626220c16e8c5d023e046c21284a106520c9c2f9816d0ad6040a212c43d06ca26da210cabb01f21e8c44f80850842127c16f83270bea17cc14b8598884303e455d8085131e29ec3d188a5086e34dc5ad85c5115617d42f984c508420ca4193816d052e289c3214421957606ec57d88a10f210ff601687e30e1e1aa44e588ad01820ff4414842105ba089c441442187fa20a4456802d0fc603e4060870f0d621cd435489cb131e033c24f8a7b1576260c1e0ca6b044e22ac4418b6f07810ff6456802d0fc603e4060870f0d621cd435489cb131e033c24f8a7b15761e8c44f808501b10f063d1889f0d3e17d42f980d91162135c2c5851f02a2019445140cf94f61e8c44f88a50bea17cc26285930b1a033c5ea88a309c6071446d437b85be0bd2113c5f30d3e162c66e88b081b317cc06c85f4819f2d6c45585f50d3e11b425d8b651161030607c87a3113e22d42e786ab0ed21dd43b589cb135a189c4b782f51476171417082e30bea29ac57884c509ae2c840a5802512d9021e0428cac8097012c01680870fde246c0e380c119f624841a186cb139629ac2f989190b1624742a6857707ba16d42db80cf08410306043891b005a0304113881281df03bc2b940c1818205cc043891b005a1fbc0e3804b06861b2c4e5869f0be6247c2c5837b106a044c66e888e86f7246c0e383430d96272c34f891f1b7a07e4219417182461422077c52902e1030601680870fde215448d8bcb0d9e1a4c36589cb19ee05cc0e3804b16a229ac2f989190b1603bc44780c1047e044a077c91f19ba2e6c41a40c1911e0b743f7883504023494624898911d2247c2388d62810f012c01680870fe623343e0837b018224dc67c83c1007215fc40b8bc301be0b7c35486b112d2260c36089cb15761b3c1938329067e059c0b58169054e03bc41c855b062616dc449858b18be0bf42fc892703da132c5ec872311da017c30b40ef851e1fcc06f86b1157603e43e088cd12020afc561863111da349c2ac8bd9124e052c0778429024207c40b743c18fe6030442c833919f224dc3f980f90f82233448081731266153406f82df0d521ac44b489830d822aec4c786cf064e0ca413382650782224c62e8c5f1806249c5ec88ed07fa070c58e864706d219cc1f18af087fb0cfc02f8c8687831f04480831310720acc5b5833f0362192c323871f0ce60f8c1e0843687c710ac216816c81830f8c19b80c087c721641e3c0df12d22c021bdc08700960dec6da893287830f5424984a6873b176440b437b8b4600b404387f30096037c354896913961b3c34f834112a624d46a88859191a24ca060c81717860e741a188930d961b344e589650e1e07e434f8935062620e410088590eae24ca043c08701810ba635182c685cf127c20584e284df0d143a384c5151d03662628ca88183030401680d9066e089c3ec40d98182012c01682270fb203643fc85fb0afe08dc2f7422799be35fa06cc17301b207e411387f50b062742113c1f90fb61fd4658858317761fda06cca831b7a1aa43ed89cb01b209bc3f040c1809600b43ee80c117361f6c3c587e50fd60c4c11387e084df1a7c2f98cff0fed08de25c81468183))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc0a2821304b610941cd8383083609642df425b90f61c9c6b282571a21055607780a106da155401285fd18a20c74189815504b60ab425e425b8bfa0ab443d41558bfa0ab43fb40ef86da0284012842f0a0a055430386ad0732291c0a2821301dd055612d80a106da15540128c51063a055407c8a2b085a25d462f8969125a2c0442b442d804a02841b685551456096c189831d02aa22641e3884684b71414050836d0aaa0094217842d0b46181c35683990922291c0a28a3301df15e41c1847f04b603ba216c0a106da15540128c51062621d4219887d085a21921b6c0a1004a114449e836d127e0c742ad83130fea314444a89290246314c24588ee88a30094050854918a221e418e831312521fd462f889486db21e4228889505ba00941b68c5f17ba24a435484691ab90db60128879120a1f141b64425804a028418e849b0bfa109423f8b13097b24ac62f8896893717f43fb8c670fd1055626987f90f161fac0aa448b9976121638b84718d7e2e3a228c313014110ce18e87de884b222462f88ea879f0f3c4ba4099836202620aec2dd17b90286012842f067a0574050806f018a089a037c54d0aee17f427e8511090630e4113841d00dd02860ae80a1004a10bc4128433027e2fdc0d481b9084910ce412883f10621e4c2fe84d30fb6120c4f98155107910b634f82e5137d109621687fe85470a8c117415d9076028601285fd01422b040ae406f877e16d42df806f04fe0a7c16b415d804a028423f842f084a031461c815c884b00942fe80a108fe2c4c49f8421996224f220ac87d1962305c2ee40a1804a17f421780a1082a089c1568420882b23bc050c0a1004a109407c806903d610bc11382df165e06a409f81b9085a20620f5c06901f204fc2fe842f03d60ab416f8b2f035206e420a842d8962009a0f5c13f085e24fc0f588190962009c0d48bf6884b00942fe842f10f2089c156887d1aa62d4443d442191e232c44794415903a32c440d43d1802e003c62541d5895e2b42050c025085e02842d181d5044e0f442418315118224f42fe889505ba2d9c35b8965199225d44cc899d01fe1c44207881887a310bc01280a10fea089e2fe85110a9a15dc356839509fa13ec0208383083615e42df86a504fe364410b41d5814200942fe87df0906278c43c40a1804a17f411381d5055a0f4418a80a11132251416e8b670d6e25944ba899901fe1c4442f881d081f12c41f6c3370bdd0286050802509a6222c3cf8155112d0f4601285fd055a1fe41e887f6855b0ab44f943d18fd61e2c1b6c4d302a907563fa893f0bfa0c5424182c1112a0b741a08bdf0d961b3442d898312ca1edc4ba811701ca03fc40c84b1066e07640ea89031a75089e01285fd085e0db443c838707a2089a1adc5fd10ca120c1ad8c1510f90f46432887d004a120c2fe8c1506b5089e3fc82270fc10e1e63486a482bb107423f855907720efc0ae838716ae30821e7cd5d0d51031623f8c390189063e0c784dc86db0c543ef432b83621caa173cbbb1722146215fc32703da08ba156cd651b75015e29d8057177509be0348250840700bc3e14037831a00da048c19d0686063c04841eb983e2acc4e2415585be05520cdc7ed0491065e2f48a60828b15440a2414f8d3e1a6450340ef8aba2842074c52b0a5e210206cc4290769009619e842f0096009443b40998386190a047cd8b068900a64c189cb03d5009619e802d085e012c3ef80ef067a00b4217804b0fbe023c04c8029055a21f4012826f100500960e3886f10d21e6c07984a101b2009204cc33d005a10bc025808f0fbe071c43788690f360264401814f0d8a080c0fd899110f21b2c36786d30d82272c333873514d617cc64f81b30f6603a4561886d06da17ec1ee40e981d232dc30a865906520cac1728297057d053e19e842f009600b43ef8099032e200a04cc17301e612840cd814f0131078e08d861480d725cc4c84025838e01ac04c8c8b0c6a18ec1a28cbd097e078c39687390e5e272c313896f0be60544012843c83c7071c035809919162ab417381e30f12189c266815087831fa41c483a8874327c464e42bf9a5e190a047c33d085e023a023c0471a550ae6034853704a50a8e38c868a84f72ddc1f68a4103eb0a8c0fa416d8b9e1dd44b989cc81331b4c39a81c701b202620a7c1c7010a0afc55a406b858a104c5768344804b0d6401282c119520d9c035409989c61ecc36586cd0d9e272c4b78667013103662628cbc81331c9436b8151087a0f441ac83a101b2026203dcd7300f5026620a86ff0dfa1bec2cb8634811f0f040258877011e053c13d8029904a071c0b68803005221f404c89dd068500a625080f3038e168c1a186cd0d9e1b4c33b896f0cce1cd40bc8029087905b641281c702e61b140b6887d05762f2c0898b510d96219443d89cb19fe17ca0b6c1c710de21a43cd85fb06860c4c36586d310ca260c36089cb0e6a0b946018b8f161e046c2f98c9f0f660ca41938299190605b4134886d0ce619d45d1840f0c8d09ee02588770782023c412814f055a21f41e7880301321ce44b9819a8177155450c4099894203cc0e387b301320ae427182e7155a21d4209886d08da157c05d866304f62e521e7c04b0782023c0a782ad04df21dc0b9887d104a071c089831310c902ee434879b13961d1a014c0290175) (ReplayFast.packedGroup 6 0x32c444c8b670d6e25940c5422f8bfa27ca0f7c33d005a209405d831502820d6a0dfc05700de0cf401685fd095602ec2228d9502b229f20c5c4ab194225d20c0c0610599054e01d8180820733840a9845a80df0cf402b80bb005a028418a888f017e17f44f9891f063a0cf441a806f182a248205fc0a1123902ee241802c80af1f7c02b87db017e0c4c3f087f503161fc405d87f7118212f44f987f90fba17f415d89530fe6261c36584c10436272c65289c68177062c3f881bf0fe602ec26c87f8817702843f78115150e1fa43c4837712e602ec08141bf8aaa29520c5c55501421fbc18987e118a2136462387f903160e5c25e87dd0323055c4a9418b9b4a229a0aacce118a2362464d40fd81ca0f3a05fc0570fb61f7c05087ef08ca11e41ca83130fc21fd42aa80bf0ff217ec0a381bf0af102fe05087ef06261f8423a87f308f211941ca80bf0fee12f46888c970fb9015e07e80a10fde36943fa80a10fde13643fc82c103161fcc65887f713e62a5402b853502a9015e36886550d9e1a4c0c8858b0bbe015a0c8cc7102a9062e2fe85dd0fea050429d87f919621fda0aacd390fd1050630389e281fb02843f7847508ca1fcc3f88c6314d61f643c48973152a2edc3fc87dd066e0dea077c1150fe102fe23284790fe204543f440a98a5623ba04ec2e513061b044e58b0f064e17cc14c856b057e166c3468754811f027404780f9017e05b405440bf811e028404e87d11222037c5fb83c705be1aa40dc81b10d82272c1938329102217cc2fa849501321634337408f813a04fc2d1842f0866173c012814f0ed21dd443d8983139625cc2f989cd0b16200c05484b1011e02fc0a08b8f10ca08d44e38878817f2c9c219408f9aa6023a05cc19101ae011a054c09d0b9e1dd43138bef013a173c3ba897302aa1da44e5876b12de189c01284d301dd027607e809d0d961b3436786c1139625944e485cf0142109443f409d81fa02a401284d3014208bc2588953031602740ec80bf03de096c05c82dd14e2365c16287890d52188c26b425b8142009426980fd03de02dc2e6825b05610b164e586d7130601241a08343058a1d2c26e425b8ed2260c16e89cb0dae01241af825a8563168c050802509a603f405b81ef013a02fc2e687691396260c5878b8f0bea17cc6a5821b022e12ec2c58b750ef107be050802509a602a407e80b70f3e222c0f740bf8142009426980fd0a0e02dc5858793106202fa05bc87f06860d046cb80bd07e5027628380a112a61fec3ed87dd013a14943fb84bd0fe9027605487e105ca02843fd8507004a134c07e87db0b9a1da43b587730ee2260c4e586ed0caa2c3c5c788110d3e086c47187f7013a0b1405b834483170cdc1a0834310a21e5c42382c505620b9426e818b08a108be407881f0f1e07be2e78769017f272c216409d93961fac3c5809d0c8e1a2c32e869f0d8608bc0f7864e816f1fac3c580bf016e16c42c585190a42152c1e0450785822ae428341ed8122173a07ec0fd132a07b212cc2e5171e204415f88e30d16187c19480d7025507b61a18d9704b207b407e8b0b0997260c36089cb00921b5c6e686870d3e0afe17282bf161d09665d680fc83db03f405485cf0ed21dd44e589730be60d0416082bb0b4e096443240fd8152028444d87d111ba2444172850709961b2c36689830d82272c33b8b0f171e0c9c19488110d3e17cc0f680d70ad605ac11786850d0e287430986fb1b9a09ac04084a501fa05e2265c50701420d041a184cb10fd141e05080a911360b041a086cb139617cc050887110fd0dae1b5843c8327064c2fa425981fe02a412c85cd0eea26b44ba8847104e225c25e8894899706b415880ff0152028444d87d112220b7461d89751b9a1aa44d6865b0d0e260c3618a3713961a7c11781ef0b8d02e605c8844884b109405087d111ba0b7c4c68a830bea0c9c194810103d2132a26bc98d17020ca2266c6d70f1e0d62228c6d70f2e0d621f9c3430fa2244426b40b98a461142054c0a9062202e2054c0a9132a0fcc01284d3099a0d041a18a95058a0ac4418879309af13740c782df0bea062e5c1818a899b1bdc1a040a987e6009426980a110821f4446e891110fe2a5405482df0d961b340fe82050d82272c4b283290bea1094265c193173d0fce05c831107e512f629f8a2a87e712f455b83f30d5225944e5876b0be6169c2e643f38b460fcc6a944bd8142210416083410d9a25941f98433814221fa05cc02509a602843fd80b90b9e1fac3c587690eea272c4b9842d90220d662fa818f86860d0405e818e8173028405c843308590c8629a832080470114011420386b2080a24dc463176102fe1fa80be85ff0acc4eb419b8c02066a03dc33700f50b8e17182fe892308fc6e2448b895635ba01dc3e90075114651588788867148c05087fb0fea173c3ba8a2b12e6040a216c7fb0a661f6a05cc0a10ff617343ba89730fd61e2c1a08343058a0ac40d6863101721f7a212c0ed06db0b8c17940b98f161f9407f85cd0eea1dac4d6896f05e602e4101cc6b04060bca077c5f514da03ba12dc7690eea260c4b989ad006f1edc1a18975006e332212ccdb10b9905560e182c5068903be2f985f50b260f62048c7690eea272c4b980910be902de02280b68143009421780a106da155407781550b46181c3568313148e)) (q (ReplayFast.packedGroup 6 0xb12066c02f014220d41818839038e0332017c395067a028413582e7005e36ac158899104a21b2c62688ea856317ec2bc8d3484a3094463f80690aee153415886cb0d9e272c3758c2b0be62e4c49a42b1939a2edc1ce425180d223243de8875124e0b7c0e38991194e1b2c36786c11396199c19485f503662b8402f849501ae03c430a8729043a3472017c18b005e23ac4768c7d1529062e4968c7f126d00be1288a95005e32c436586cf0da2272c349865514d6062c49a426b856209ac181c4751b0d09ae050826a8563089c0a0c475028109ae1ca82591b7604ce658891e819b20dc41c84c1105e0e5441f8d41193a14ec28b872d13963292017c2c10a6a01a446487bd124e071c206810b15c631544be8853005e039c0fe858f072100e602b88ef0142033401c8837106a0b142fd847509560ac405a4039819a09ac09981c7178621dc01c8b9b10b104ce1a186cb139604cc49442e7809621ca158c41b09a229f2135c069019a17ec2d180a1123a11d4255826b035206e427484bb0bea1e244b98bb71032216c38883ec819b033449f82e7056220da173c929152a1b2c4e5813394d624ca066c0a10bfa0334412883508ea12ac16681a909d212ec2fa8789135a04cc4c642cd88ea1c14099c0e513bd033603480bf127e12ac23a85fd058203340d484e9097604ca162cc7f10710ac641c8299898229ac0e383a0850b0b944dd426b868612ac23a86cf0cce32840a840cd895611d42fe83450d961b3c4e586670bea054425d80e509d2139c22583df019a108a12dc0a112350966050892084ab03c44f2425190ea21dc2608b70845f21d4685887684430e5c623420b8626223a0afcb5510b104961608bc3068e1b3c40c8667126603c4570407b824a057c092807b0716251a0fdc69f0b5e0ba20f8c1fb0d42092c2918959092107be36786d10d2619540c541bf837203c43824125824604920c5c2c10a7601a429a8c4904a207e410d82e6824b260c32b8124830312ec61f416f814221ca094c1b901e20882093c1b901e229641a14125997e26ea085c2c1174e2b4c4d9410390ea31fc43b40b783721ffa046c465134101ee09189831a1a25841814057867a015c3fd802d00f602344a581291281023602b87fb10fe0cf4016807b08ee040c092884103020b7c44d808d097a251c52e869f103e1e244b989ad0c460d0c194817512e9023602b807b10fe040c09288410ff60cf401684770956042c0c0889b03ca168c04687d111ba21844aa820705761b2c5a889830d82272c12c8b8f102202da092c0570ff601ec43f833d005a11dc08184ab0216079404687d111ba080452e881f05be2a5436586c113960c9c19488110be615ac13581691a4e1a6a085c12713461d9a05bc2bf024a15d2046c0570ff60cf4016807b08ee12ac046810b016e252c30089df02b22802046c16f00ae21fc0c5889b05ba1fec03d833d005a12ac23b89a3024e1d9c1068a47129606fc43084bd128e297434f881f0f1225cc4d686230686023417c41bf80ae05bc43f833d0ff600b403d84ab08ee268c0938767041a291c4a5818b11360aec3d5410b80ae05bc43f818b11360b743fd807b067a00b42558477134602dc4a589df033604240858cc90bce1d9c35484410672082c360803b059e0c9c1318284816f015c43f816f047e062c44d833d0ff600b42698a8309861aa44b489cb0d9e204426580b68317015c3fd831102dd060602b8d8c825312ac23b89a3024e04a43b3416f80ae1fec03d887f067a00b425584771346040c0938767108236f44a5812993be066c08483390b0a030a093c3810216110a06cc04106c101ee02b887f067a1fec01689110fa2248c047894b020615dc30080d903f2291c055850115fa21041b2894704020814430807b103e0b7c07f898d0d521ac44d689830d82272c4c78b670652226c0b58169024e171c21d84a509e5049e49184290315036602b81031246023c4a5887f067a1fec01686010aee1f4c54186a913960364240854f083a16fc2da829f0b1612344e184ec81b3015c0818923011e252c19e87fb005a18042bb80d90aa2291c0a28a330706106c2df85b5190a095409381291a21036602b887f0ff60cf40168923011e252c54186a91306040c30085771082036444d8b67128e14e46d48afd083616d463d8127025311ac1ca40d980ae23d443f87fb067a00b4491808f12962a0c35489cb0cae1b0408184d31222237417d816f0b8606fc0c080c3125e0f341948327092615b40f886f50c36196c27a871d01b20e2c25384c9168a05a409441bf91ea1aa44e5892303161704358898f0d52195c48887d1039210d41b2836706d233344a380d9098e13ca0b7c05710fe1fec19e802d1246023c4a58a830d52272c081816f031724bc0c0c46b026e18042bb842708b20e5c25d85391b5217e420d8c1082df015c491842900ae05bc43f41278c021f4c2ce848d0fda13ba081c057128101be2bf840e80af015c18e81bf00de0cf402b80bb005a062c18a8103045e20f2081c33d005a02ec0a0833d03de00b405d85fd18b627cc48488d5112e25141cb88f105820d0408185350d961b3c49589830d2628dc3db8125024e060412981f90402217411ac58319b614020c5c05700de06fc0f7833d005a02ec2fe83150282062c41f8bd70d960d0c0d48b628317) (ReplayFast.packedGroup 6 0x11b405082e7018a02dc02b893f13221b2c4e5869f0bea12ec22b8393127902de0328099014201ec05b891b020703f41ee40c58bf632ba04cc065013211e406285530bba03f62f68d38818b02dc02b8c7f125102de03d8932813b0cf4092409980f6096c02b8c7f0142246204bc547093501ee0328c5b00ca11fc2fe809700f6019402b813f018a24fa03dc0650bfa2b04032847f0bfa01ec04bc55f0bb901ee04b806508fe17f45898057013201ec19b8421016e0b3204bc06508fe17f458980990142015c19e891f012e06fc409409980ca0264629887c813305bc03285fd18b612ac23f8057027e026406583130266219204cc5a300ca0e6c20a882480f724f46588aef16a1019602b802f11ba1f4448888f510fe0b7c0328939038e264436586cd0d9e1b4c36089cb12ca199c39a8329064e06cc2f985f500be02642b58297097e101c271807b03d22a0a03dc6150c2e128c37a406580ca027403d406580ca00bc43f833d1246012c047819b1295019602b802f10fe23d43e888dd067a0b7c0328939038e264436586cf0d82272c3338329064e06cc2f985f500be15ac14b84bf013203f44308bcf066e07a4093881e81fb09c4133833902e6185204cc0e701ae052a032c07b013a015c017887f11ea24443e8833d1246012c04780f91296026442082df01be1aa435889690d82263c3678329064e03f44308337103e06e40b38b2f067e019414782e881fb134c43f892301f2244446e827104d20ce40b98941028a291c1b2804115e210f41c1842b079a1b6a04cc02f10fe015c49180f911ea01ec22689110fa2237403482df01be2cbc35486b10d5e06e40d881c313061b0455d862f103e0c9c194814d066e035c430826904ca099c04c8047056a289c32683e30ce1027625584611b020272074c2eb118501ee01788f51222237402b892f013a21fc63f893901d2066c4a5808f00f6248c07e88610956207c2c188330186336c6c0809309ca0fc2074c02f10fe24bc47a891111ba015c0748861066e207c07ec0f103720b7c09389cd0d961b3c36089cb0cce0c9c2f9805f02a2052c14b81e900ca048207dccdb07e205f422440e9813a00bc07480fb00f6252c66d814480f703a4017809d072a24bc47a805712a60aec5a886cb128e01ec68c889a81f700bc43f809d00ae24bc491808f0852037c07c894b0d6205144c7899281d300bc43f82df072a24bc47a87d111ba015c4208069176e0acc1008d2505fe1b2c36780e701ea162c4c186c10d2607c44dd832704a6092c003826501d208c206ec43f1b0102764a0802f80ae04fc017810b013a11940658313188e0e5c6c488c102f603ec25e8a9701fa040c0e389910d96272c6ae85f30bea222444c88470b1612ec1048d0708b212641b180dd198d040e67c88930322216207ec87710ca0ebc4c840fb80ae04fc017810b013a032c232831310f203ec4c886cb1aba225207dc89301f603f452d40fb912604a440b40cb88ca0c4c0aa409d821600bc02b809d0196044c6d583130206057c07d88ea82bf31fc15840fb91fa23243de8927112224ac0e389911a3a1b2c36782290456260c4e580fb0cce1bac5c785f30bea017c2ca850b080e2c7403283a882270e540c581e1022606040af829905be224c4dd89830d721b2c3c189530d3e2164646893482bf249c44881e3038e347410d8d1082270e5468c81e30226274c0af41e3924e24ac09dcaf71321044e4a986cb0da6272c39a8113038e13045438c9d11e1044e5eb8934819700bc04e8555021617f4632409d805e08fc02b813b0626044c2d1818103de0b7c06581731266071c4c886cb0d9e260c36089cb1a5a199c5f48329174206cc2fa805f092a347404e8b8f0452078a0f7c87510ee30644324113847e062c0f080cb02e624cc0e3899102260f6a0f0c86d10ee071c64f89f1045d032e0f081eb024605c4065881683d721d4094881483c322444498c6310090606444886d11d605c4476413b821600bc02b8313027505ee2a485dc827712ac23a813a828303944f0413b912a04ce2fe813305ca26ec494413393061ae436587830bea30dc1a1410b805e0cf408580a105ce31442aa891c821700bc02b833d072a0284173891910e617f405f8555041628ac16e89bb10aa260c365895304b20514523804104ae0e0c6888578819706e407889ea805f015c09f833d005e032c085882f014220d4232813309b220e441f81c7081a0c7c09d8397068628a429d86cb0976272c22c85f3060e0d22085c0cb005e015c09f833d02161194099831f02760e5c0a0886d11da0b7c0df8c6f101a039452d414189b201a40a08937038e0d0c65386cb022e1bca0a0c1ef152904ce2328d868217032c017833d02161ab4092410b867a042c092c0a105cd042e2fe82ad014204cc49040cb819620ea066c40114b5032e06580cd005e02fc23288c10441032e06685fb005e015c09f833d08d20284065891c819b015c01780cd127e050447784650216296c0728c551265042e5e182c1068a1b4c39a8125021632741c48180824b049443b4141927e023c48e40cd805e015c09f833d0bfa11a406680cb99c230bc255803f088229f41f3803b07be17bc0bd810f03c20ce400a82190146032c59940cd923a00e40f58878807323a404788f2805f015c01c802f106e028441a80cd0282))) (q (q (ReplayFast.packedGroup 6 0x20a443380e503f200043f1815505f2228c35886af157618bc094880702772bec18188ac800304d409d800081fb04d407e85fd00020cb207ec157115e04d4414886701ca07e43f182f90d621abc55d862f01fa228c094880715f6289207ec11301fa22ba0abc8b319ea22bc0a2cdab0289055623c8a16828b15e413c413b88ea134c512815914fa09e209ac135041a22ba09ac135042222ba09ac113007a1d8c08383388227044c4574133864e0a5c2f94129807a07e408481070fc61d8c59d820f1769049e48985ee824b03042e6411390ce03940fc8cdb04f20b7c25985811b0213ec2f785230baa28f445a410b88ca1102081c461088103ae02b88610bfe2122066c1950f6d032e20484110e8d03264c589ba817b117c1d88396807300e409a40b785be2ce2001c4990005027657588ec813312840bb407187f201c204bc8dd0fa2244406183cd13cd024607c815d024626a2038c3f7191e23f2037c0f706d500e602b85cf0ed625bc3ba89ad12e61da44e586c1004a134c047806f01be06bc36b8341068617cc3cd8869007202f4149807101d2360a038c3d90be901be0b6805680cb12c430082a0807301bc43e400780ae023c03880070072019446c87cd121a30c42e687751a6621f2032c05700e201242bb80650c0202442e787690eea272c4b985f30682162c15385bb08362f1a048c05701fe2634354896912ca272c367876b0be60d042e6858b054e34c203dcc7909f900e6003823f00f6023c0248065067a00e443e805715d201c201cc5770c0210742a789070b7e16d4055827f053e0b5c0ee8196800f01c4024808f0122025c01c887d00ae173c3b5896f0eea26b43b489cb0e7e023c41f890d0f9a236407f8b3501d6374404e80b719a22a9c252849d03f21bd41b283690b860b840da8007128a1a2c29585af0b2a08b4287409780e205cc02b804900ca0cf42bb8601012e173c3b48775139625cc2f983410b160a9c2dd841b0169025e30081450aa228ac19c88fe812301c4047804900ca02443e6890d107e025c42f84bd128a21f407f898d0e0a1aa44b481bd035a272c36781fb0681025e047887d011e24343e680570b9e2c9c55b87750ed606f40d682ab135a25bc05b8630812305cc19e85770c0210742a785bf120e13f413f833880e3015c047806509a601c404c80970f9a243461880910b99025e038805700ca134c04b85cf0ed21dd44e58973033a133430084d309620a842284097812e01c204cc07100ae023c03284d301321f3448681ec813301c403d8057011e01942e787690eea272c4b9809880e3015c047806509a6173c03880570b9e1dd44b987691396023c03284d306821b5c15580c90f9a0d62064c77512e60d04153876913961b5c1a1804900ca134c2bb86010e9617cc136858b0f2615442db40b781fe080c668407b811e1fe402b804900ca03243ed80b70eea01ec3ef40c98092023c3fc80650c020cf40a2855111fe28ac06481730671032602480650aa228ac3ee8a4703f21f7c3f5878b09a60b7c11c8a82816f173429b87e913b6051a024c91d00ca134c02b808f016e225449f80c91032180425882a10092216a064c0b7112a015c0628878812f05fc02b406f8c02200c037884480e31da43ba89cb12e601c2024c5cf0ed2260c4e580490dae1da43ba89cb12e6025a062c2dd15a902de03287f5016e0c4441d40b7811e24fc30080570b9e1dd44b980b7103212c41508bb710b502de48288d10f8a34cc43c409d81fe0be204cc34105661074240860106820d0c15381a909da12ec2fb858b0e2216ea04bc26d0e960d0a03dc9730c021fac3f2878b1a662edc3ec806f0fb901c62f9834106860a4c05e874b058e19fc0e6406b802200243b74065867a00b401287ee80af00c4032807100d6015c47d88a680af00c402b806500e201ac03d893918fe24ba03dc4ab08e6255a038c0650062248c047894b191201ae4a0803180ca015c09f806b00e211b404e80cb188e0e4c03d88a7006212cc25b890a80f70194038805708da21e404b80c902ae2642038c06500d6157c038809d18da01ec1bb84fb0bd634e203dc065013a02dc23c8057012e24cc60c81eb10ea0b7425b8ca118dd01c6032806b0abe01ec1cc809d08f202dc04c83770a22369c1dc807116da34e204cc065013a031404b809900ae040c0b880970132015c0e38065013a11e406681ea820721d443d887d024613045438c951372256a04bc09711290266032809d016e025c02b8927126a224c43b81230f6e1ae43c18065016e11e4035855f0bba1a7c67c4097862601ae02b813f175202740358065017e026402b8097020620e441e813b107d040e04e806b00ca040c1ee85e1114d040e02b809900ca01ac05f8933127e0b044d986cb13961a7c49e406b813201ac41c883718fe015a035c09d00ca01ac636854702060ddc38a410380ca0274062893f0192015c16089b30d96272c535892881930264499406b8132019404e80c500ae04fc1cc8033019220e441b883d107e2a1c0358788819324cc49f8057058226cc36589cb14d61a7c495403388f2154c01940bf8bf6320a04ec09d0133019404c80b788fe12ac01fc03f08820dc4660409980ca11fc2fe8a17017d00ce1bb83bd0772032403a8033144101ee032809900f60cf405082e70206019404c833d00f6) (ReplayFast.packedGroup 6 0x11d42ee8103089a0e6418c80331279040e0488935123e11d449583ff04fa040a067c091126a17f406781ad12560f7449e41ad861e225c3fb8c5f10f5033e5a58091126a23c443d87f7063220f4034839701f2033c495846912ea1ac455d8b7b0299033e3fb89ab10f502460678947012209b43fb40cf81221fdc269802d10f608c44a280cf107a14cc2e68775135a1da44e586c1130623543e481ad112e0b744ba899905e206f44a441ad81220c343fb412995622172067c0cf0456033c24c887b123e08b44a38b35025102460678231128a21ec0f681ad0122251c55382dd112e0c2c41e8533047106b643d80f101f206b2048c0cf012204a612b881a812307b418c883d019e1264118894510f606ec04888f1155a1cc46404091837621ec0f6830f112e033c24c80910432247c0948c3502b9086611580ce83db033c4588039123e12dc40d816d03d907c6115891e835b247c25b881a819f08a44a381f110f60a843fb826b0452251c067891f052e11e40f688b1035a206c07882df11e208641ff41ad844e06b2067c229128e0a843fb8231128a21ec46a87c9007203e445880df0d521ac44e58abb131e29ec12a842907aa0c6441e8085034e13040d980ce84ab21ec15087f701f208a44a380391162037c3588abb052e24ac23688f104aa20f457d893d044e206a12ac03904a90a5e114894705421fdc118894510f60a5c48f803901f222c42ff830f112e037c63b86a90d62260c55d86ed0bba300c18c883d010a2b144698ba7119e23c2150c22904da251a14fcadf0ea108a6114893c852f09ac222429384222fb2114c26b0452247c61e87508453134c114887b052e20f42e78775135a0a4c40d826b1562217419885830bde1d44049829986a2062214bc2970fee1a2443d429789a60c5c016429399a621ea13fc58d11b6127c654426b84d6099c4a3426f86e627fa135c26b123e09b43fb8111007222c4113893c84db134c18d802c84d7099c4a3826b10f60b7c07281ed116209b417986a90d621b044e58abb0dda09ba13ecc9b075a0e5a137c7f710f60b7c4a48133036609bc18c883c84df24ac0858231128a02144698ba711e20dc43a8426d84ce07b412488b084d7099c0f78267128e09ac3fb830f112e30644a4426b84ce092618d894684330924118894510f606ec17986b10e6a086464e4227866a17fc113426790f6096e16f856884b30cd425b822084af12e43a8422d845a095618c88b0812321ec23684791256024448f4231927a08b44588231103615dc3018d090ea1093625b85770c0618ca118c93d10f609344a3823119a6247a118c23115f223c2126c23111e208b445885a310f633cc18783dd112e24ac16e8b7902aa247a118c22d11620934118883d06320934118883d0aa208b445882d3128e15dc2db858b1292173c128cd0d0ed1093611686031161092618d87f684630e6c11688b110f608c44a384910ba21dd44d68249153a26640fc885d04970ccc0b8424985be21ea11ccadd10f508c611688b10a9a0c6c3fb81bb045a22c443d822f040221741998906845b08b40f6422f80d20952116c87b121223543e48c6081a7034c5c2422b89661d42114c8b1004a2522113c5ef0b021d42111c983158a18c430b80db82d2036a110c2db0ea1016e02d862c83ab07543a8412989a624ac5e289a7025108662608948841712844b84209800e247a101c5cf128d07ee6db893c83e3252402b88e683df22c40f6c057129107ae0dd825483c7234c112804683c3039c1b641cd8e06260c6a741c7866a05c2098c13108b5070e47d8248837f0ca4193816702d22e6206ac13300560c9c19485f30ad607a406a8bce837b04cc0158b8f161e0c9c2f980d303ce2f420dcc37906e232420dac377140a140429181b183f204920d7c3cb0032003c00b8361088106b619a84b7033b17bc22487bb001e0e120cac5910446144a0acc2010499031e67a80c682772dec4f440c790ce065441488b3115e15340638159115232bc23e846511461f8c09d88aa82b322bc0ca88b30a9a067418a81590fc506760ca88b3063e09f405d80c6832b22cc2e48a090ab60c4c43387e3018e220c0ca88a3033a314c23c88ab115a31dc4544195915e065445585c914121f8c43388b71166156c0638313110606bc4548475115a13040918dab035a22c20d7c8ab18be1f8a0cac8b30ab6031c0ca8866835b0e2c2428454833b22cc2ac846d018d066e2a7890681ef03dc5914197883232120a2c52f04dd04ee0348cf5027605120cac46908ca012a0c9c2dd05e21aa44c18aa8818f33d42ee40a3818e028c20f85bc8323023423288bb072d012e02588b68317130422a41818c1627cc1878475070d05fe0c9832882fb1f6c19987dd16321f7a0bdc201153905c6301890e82df012c0d3415f84f22e342c08449000214020a2c6f1116629dc2a68c2b1b5622c209dc155114604ec0a288b282771a5c31389ad02ae160c06f88a902be201c078813a82bf12dc1f64159905210bc07c87a3114a22dc02585fd18a2177456088ab1aca228c1138dbb00d222cc4588a67135a26320abc849176a292a09ac5fd00960cb2094c0f3189d03f602b892500721ff2000c8af01ca219c0fc81351052000445a82f912ca1dac5a188b312a214b429b88b111460ddc6664001916e03f40ab88af026a)) (q (ReplayFast.packedGroup 6 0xcc3bb81c50e7a06040f787370eba0b7407c87490c52154c17a81f90402286c39d40338302004c0048011006611a423a847f09061d6c39b81fb0edd00ce0098009002202340b18013002200240c081d506361dbc39e80330e6e01340cb8064809b004c00880090e9100ce004801300221d240e28009002600440c0804d03aa0c6c3b7860b014e029404f805307ba00cc2a9875b14060ef421483650eba07345784181806e1f4a051c505014501960c0806486632bd403240bd8a0a02f2014c02900c90cb645d806486132c4c032415b8a0a056a183cc7b00c90c0e352806485ff231c03242ef938e0192174c5051a910b9e2828d4a85c3141464242db94a6019216bcafd00c90b366368064858f333403242c58a0a15e2160c97b00c90aee5d78064856b2eec03242b397b60192158c6e900c90ab64608064855714145a442a19556019214fca4d00c90a5e4f98064850b145403242338466019213ec39300c909b62ce806484d714ec03242678a8a019212cc53f00c9095e2a5806484ab14142b042498a7a019211cc54300c908c62908064845b1474032422b8a2e0192114c5050731089e28285a0844314141cb42198a720192104c54100c9080e282856283f7004c00880090ef600e43d280370fa60c640f7c79503de1f1a028c7c70b0201420f7c39b006e1f4c0e282fb00a608fc22988c70f9507b60fd81d480a301440f7879480a300dc0098009002201440a0406b80260024008806a83ab004c0088009011b1d8c035c0370251014604680a700a601442cf806b03aa07b40fd878c83db00dc3e981c5014a014c02787c70aa61ebc22987bf0406065e0e2845303d901ae04680a70b3e071402980510026013c28d8065032e1ebc0fd806b08a61efc22d80370fa6071422987bf014a014c027820388d236620fdc03706361f4a0cbcadb0f8d0236029804d011a148c0f78795032e1ebc20c83bb06e61f1a0f7c0370026002400881630ec6015c3eb41978a46014c028852f0a3a1f2a046c5a3006e1f4c05380a5013e004c00480110fae015c67781ef140607ec0cb87af006e1f5c02b87a50fa60c6c01b87d700ae1e940b1879500ca1f4c00885a3002600246778579011907ee01b87d300a601440fd41ef806e1f4c029805103de1f2c0fdc5410a3907be00885a3006e1f4c00980090fae015c67787a5014e14142d0879d03de03e418d878c83df058c3ca81c5044a00dc3e981ef05de1f1a0cbc559032d07be0e282dd054e0b443cc820116c102361cd80370fa6071417d8053002601ac04684530f7d058e01b83190fa500de01b81630f4900de0e2879d0b9e1dd44d689730ed2260c3d487b5008600da0b1c013002200240b1877b038a1e742e78775135a1da44e586c113060b743d4804302ba2a9c178878d062e1e5455881bd0e85058e0e2879d0b9e1dd44d681ef02c603944ba41ef802607142e78769130607bc23b8461040601aa0b1c1ef0012004400981630e9e07142e787691306343c3df81fb009a013c5374163838a1e742e78775135a25cc16e81ef009a004c004804f002230b43c68aa708ee03940b181a903be0d0c3b14203850a1efa0fdc28500d507be05285cf13921e0c0f78013001200443bb801300120044535874283df07bc3df41f180d22dfa0f7c053009e36620f6cd0f0f7d075629087ca838b07143ce82df0f42004c004801103aa07b43e9830d00d633543a784b705be2a9c0728db70f8d07b60e2830f0f4107560e2879d05be1e84009800900221dec009830d061e01ac5c487d2838b1e8405380a500a2013c19d8308835b160c39d41418ec604a602b87428207004c00480110e85001e01c8006819f071427040918ff220fc4968d5f1131019606788b100ca092413380cf116201941248091126a033c458860500ca040c48f887b053e2ba440d410380ca024449a8129019e22c40ef84ab13fa040c048893509561104094c065012224d423b891f0906251c06788b110f6181416f8aa701ca03fc14f881a819f019409f8091126a252449e8751041212bc23b8d8080cb024449a887b11aa1f24067806511620504192406590f606b448f8065128a04a441e830b112e024449a84ab03da1dd44d6897501ca07ea032c091126a18340ea8065069a08820eac1ad03e101960d6891f019e251c3fb81d5125601941858897024611c43ba85d10a4624f44da875080cb06b4032891e83ab024449a81ad123e183423084a90ea106b60d687f701be21ea0d6c0cf1486251a032c93d107a01944b2876b012224d425580cf128e36042e884731691019604889350252251430087f710f6019445881ad04b2217440d816d8402221a032c091126a04a44a280cf128e1fdc0ea885d00ca05b440d41d5956221ea094c0cf128e14cc0ea877512e626b40948a95116104a643d81ad0251075606785cd128d06b604889350c0a0ccc0ea4141828218040f68949128a1da43ba86c1139625cc4d682df131a2a0c4a980d4828305040f68775135a06b20f6c0cf040506b643d8a8303f2291c49e4141819e251c4a285cf0ed21dd436089cb12e626b44a9887b11aa1f2416f898d150603540d3410387be1d42067c5c903de024449a80cf123e11d418c883d0fee06b44788069061e12ac2fe85dd0206225c091814111bd06b60678091126a247c18784ab0bfa) (ReplayFast.packedGroup 6 0xb6300802c80e31604160406584fa08b2025c06500962442032c5c902c6065c418816f0fd6057c187888b05ba039c47c80f9120a019437889ad05ea07e410082b50b062142032c15f032e0c3c038883102de1fac472890500ca009403483f707ea2e9c1d2890d06ca0b1a073c30f02ba057c07388fd08ca0a5c48240e782de1fac0cb883100e22394034888b05ba22f41e187b107f20fdc1fa812308aa1c5c38986270d7e19440a68301074a03e407380f5043a31cc1b74071911605740af82cd11f20acc038802515822412038c16f0fd603e416e8197106223f403881230c521c5c17a86270d7e330a0aec5c9030205720ccc47f004905be2e4816e832f172418c816283032444305816282df0c6c0b1c8a500ae24520afc04b122a24441fc8057114a0c3c44583fb044a0c64418415d8bfe00b2025c915181e1b5a016c02d0096056602b86b482ab015c0d3404b809622bc06eccdb02bd00b6016804b171a00b402588af1b6e03740af413d8b9e1dd44d68c2c805b009458d8025005a1f943c587eb18c1011e0a8814d031a011a098c015001a043a094c21b045903661128d7c8013002422440cd84fa04c2064c57705ad009601288768143118c14f4043891600fa012c0250086028466d89328143028449c40c181d206fa050c48b04b6112204ec48b048901be0788a9e808307e454e4025804a05bc0378839008624e4020891b01f2027449b85330b960304037883912360104094893a813b20e448d80f9019a030441c805902aa24ca037c0431272010448d8025014201bc185889280df027403740af827a068c0cc835480df03e405785cb0a4624ec16e82d30f82233448085b70b1624cc4838333066a057442c88170d521ac462f87e70d82272c4c7811f023603a419385f9092e09a436c87230e42185c37d84a500dd02be3ba89ad12e9028611f80430082246c49b80a111260b7449c80f91276173c3b48775130626b451d80c918060362050c33d015d027e14d809e80831fcc02083171071010601280431272028449b8041126502762be8d348083033411f891b0aee0b7c17886b112ca263c3b5809d120e0ccc19a881701fe056416b82c706ca01045178217124e07cc150805911d9056606682df05e225943b58aeb02ab23b44ed8d34813b08642a7809c819b07e4100893304962162050c93b0fe6246c066830d1125009648d804312720094456870b150202845a18775135a0b7c066889302b20bd407c815482b3033444988ad0252055618687f282530554021893916861dd44d68ab110b224cc2c1820503fa07e4066876b12de1da44e581590b1e04a428088e31196100a0acc043127209445a14155808624e45a18775135a2ac442c89330b0607e43b489cb0ee61bb4299821b04861a7c2f982bb0b1608c428088ed07122c5a066c04312722d0c3ba89ad15621da44e5881105be1b044c187c1119a2c3c2f985f5043a163406682f302830b7c08080ff01da2f3c5cf832e825314cc5a187750d2e040c42c80f90efe23b409481f91266160c15d412996861dd44d6870e82070adc0ac40a1804a20e40508893015f0c2c45640a1808624e441c80a10fe6246c2e787750c4e26b407c8025115a2a0438582dd147602bc02a814d023e048c06cc5cf0ed625bc3b489cb1306053c2f985f505fa164c36c81e7054502be0218939107202842e7876913060094057821b161d02be48d87f301f224e42e78775135a28ec0fc8839115a2a04385834f04c202bc12c8932815f053c49c40a1804a0c5c45640259236009449d404381b2246c0218a2501422b92021c0d900860cf40b7404381b224cc48d88ad06361fcc456810301f223b405784990bca0c6469a883907ca01a427d850104d607e4021888c82070f7418d830f124e1fcc62f8892815f22b469a81030b02342442c8817015e049e1b98c58815f22b4057831b0fe502be47682df115a0c6441c820101fe0bdc3588abb0d52260c35788cd120201a4057871b04d62c2427d8a7f06ca020431640d98b9224ec02b88ad144a122c081885912660c6c3f9815511da34d466d85811a1213ec40b80d904d5040e199812712061db43bb8587002d03662e48057015f03c44568319107208046bc80690d5e18bc5508b08814f11ec1014009801206e2052c00901b1027e0048610811b00241b0406b801228e2029c0090791014600480ae809f0a7411d404d85be12dc55380e51b6e24fa01bc335096e15c2019c2df040214dc54e401b910620145f088988027002419e80130ede00b41e4801b000e1dea009c009079200cc00980c2806717240944013867a004a00dc4d308ee122c0d740138eba1d8c01c877b15ce002407280f105121e9a008c91708b500260ea8163038a004c0088009003600dc3ad818100661ddc035876302060c6c60c876e806f0604029804f08ca116a00dc0090026004401b801b028217fc0c0401b80220024009801b03da1dba00dc013002200243a480110012004c0c0875d009a1d6c39e81c505f6014c02783dd05fe006c2ed845a8037004c00480110eb606041ee873700d201441c1809f014e029450180390ec6071400d8333184e1cea021caa100fe1a4200dc013001200443ad818107ba1cdc0198777038a010c483801b0c8207e410081ad0a05013600980110012027c05380a51406)))) (q (q (q (ReplayFast.packedGroup 6 0x336c224803d176e21146dc80531a26041440189cd0fbd03760178cdb009a12cc22480e5010e13dc0fc85230cda178c07d810f01ba174c3b48775139625cc4d682f9176e2eb41a185f306821b1443e858b054e200c2dd81c10389043e66d804d0966112401e8001066a0ccc10b82d9026103ee000866d10fe015c01a88b4805f0134259808700660e6c0008cdb0cda1724017854d04d6092c08580dd006a0a32026ccdb007a0004336801700320132056c2b7149d021e0008cdb054500ce0008cdb0546336c3368523006614040fc80ad10da0b7c04388a3153a015a056ccdb0a0200f4000842f0492153c2a980430232005400c84b31b02112423d83b7021e03ec056403d807a003c25984488233010c2a9854f0492336c2808001085e04642598d81076e0fc410b8281015b17bc0f68035015904663368001002e01360098763006a2f1a019c0010cda15bc2c0839f0b06179400b8019001e02d455e8d810e6e0adc124804308c614343ad4001800200cc2ab804d10d903ae13c80170032003c009404d99b60a4c00080330aae213c11f89f904b219b4043823d114500ce0008cdb09f613fc54b85810aee17946b380171b02112439b8be301ca11e415d400199b619b407584fb09fe2a5c2c085770bca359c00b844906c62f8c00982db0002013401940eb99b619b412c855104ba14042c085e5002e00640078449009a004c3b18be30067043c0b98032809b336c3368d8108920604233810505061d6a01ac03319b60a8c043811904a20982019ccdb009a0a8c0438119006a140411a858114e602d40198abc806b06d419a8cdb05121124084804d0546021c08c8523006a039433681f909ee17bc0d888410ff6345c6dc80eb056e1a5417c41b599b606d2026ccdb009a06d6548858105be140427d81f90a46046454e881e809b336c01a85a305121124072804d09f613fc2c08d6705be0c645538d16809b336c144844901ca148c08c804d05ae1402026c52301ca083456e8d16806b336c1448449073e140427d803d006a1544106881d09b6041c0294035873e336c27d81190a4600d409f804d049a06d2026c81d009a252a01accdb073e13ec1448449085e00d410c87f902122072130ccdb0546148c1308cdb05fa23ec16c42fd85be336c56e8a9d01ca07e422485e50a01098666d8da515361fea128c173027e0984128813d1081098666d848b01ce112448581310b0214042f7803d0666085a128c0f119b606ec15d850103f208ba0daccdb085e15dc28081f904c21124122803d0262085a08cc0870736336c217866d0a9a1554135824b006a046441f80b5022a12cc0858836810f19b4043854d0aaa154c13588f3105e30545cb408799b606d40b982510a0207e42918087089219ac47d408799b606d40b982510a0210bc29180e5007a021c08782fd027e083401a824915ba23d2043c0e519b606d40b982510a0207e4291801709663604043866b11e9021e66d81b502e6094428081f90cda09242a7804308c6021a17eccdb036a05cc1288501007a10bc0878737027e09242ab803484a3336c2c085e5002e00640078d8108921cdc23d810e836b336c291828904a2112407281b505af2b7453941b599b60a2422480e504a206d457388f4836b336c28081f905121124072866d0492153c02188a7010f06d44a5892f0b1e2a14043878885772b9c539425199b60a2422485ff0aa620340868107066a1cdc6cf85ee8233092c2ff8cdb0cda01a408c82510512042c0ad8037066a04546b485ee84a301a464081eb0cd207e410086550a02217c2b78a748497122c0af8d808233336c2c1876d0a020a24125848a81df03bc09f8005106a160408c854d0bfe154c4908d0911d2204c0348cdf02fa21543b683e503721404125c1f903d505f615b82010d2a35e208cc835000a03bc09f892304a2046410188e9048a00cc42a411992460b7c00285810a460dcc020850081df19b401a87ef063603bc2a7829c81df20d449182df0a46080c54e80a783f208041258854806b19b466d82a3006a15342a9831b0ff236943f48d81021603bc0af403599b60a8c08c802d02fa0aec05381c3061a12cc69f803501690aee66d85e905b105f666d82a30a4605f208cccdb0546148c08c817d8ff636940be80a68233336c1518203023211ec2f48956854713ec27f85810b060a8600c8ce28233336c29180a7040623ec23d82df1596111a053c1190b0215dc00281471b020c6c05341198cda148c2f785ff01ce180c101829d1b02229c23d87f10ff21fec26081190b950a763f7883512423054186888e84a3094425c8a0a815b19b4291833d178e21cc2598d810bde1754073860313ee21f4101858f114e21d40568a84853703cc62b85ca84c3282c128866b018509462598923027a1fba121c1b90bdd07ee0e685be8097012c43740fb896a03ea0f1c3f703c507c629781f0832b14a40ca40cd88de0332016c603005907ce269848e83df134c24441ed89a6183a0f3c4d3099d0096275802483bf13a401241dd89de00920edc1dd0049074e0e9802483b3077c01241d588d600920e6c41d0049071620d8024837312bc01241af882e00920d6c4ad0049068e0ec8024832f181c012418188ee00920b7c6010049058e234802482bf11d4012415d83b60092073c6050049010e01284730085) (ReplayFast.packedGroup 6 0x15442e580870ed10526019809f0cda13ec1b283e506e617bc436860310fa14c420685cb0ed21dcc4e586ed07460e2417382da828b173c00981f90cf1044e0198001002607e44128841106a0b7c08985ef1a120f943ff84fb01fe148c51e4113802607e4019802d107e19e450385cb058214c4417409f81ce090a047c09f1a11020e1728225176501de26a806193da07c2019c01309ee15dc2c08017001e00641b182db0cda0e7c0008005011e1d8c2c182170632053c53940138cda004c02b803305be01dc0308113010616041cf8583002e00640078279016a2af40468201056e13fc2a98737026a04de18d8146826b03e434a82f681070004336801300ae00cc03081310106140427e85ef0aa60f946ba41318bfe04d2089c08300c219b400980570002001467889ee8107018403b80330cda004c02b80010bce13f415a808301de22a2041c0610bce13f42a9854d0a460ad403b801300660b7c33680570106228c41788f3066a0ccc406884f01fe080415b8b61044a2e5a041c03300c2179c27e854d0a020d942f485e300ee004c16f866d00ae044c05a8829107e0f7c19a87ff06361f6c0708083069a0772041c0ff134a020a089c03300c2179c27e854d0a020d9415a85e90bc6004c16f866d00ae044c08c831b04f2201c087837f01ba0cdc0728849007a1aa45a64119823222cc3f18807141a0cdc348815682330cd419987d9100220745068201056e1a4459d41138226176c07f82df05e61aa435889831576135408c8333061e211c44c817d0fc1046607f82790fc60f7c6408ac303520772089c0ff021f03744ba81058f9e135206ec3150636220a023c04b01fe01a4517871b05c6011a069c30d0ff5026e186809e80c3004c0618a730a020dcc47a84fd0a460f941b28aff079a00cc0008077108219b402b88b50fa22374491806102e217bc4a5820301ce026c07280f901fe1fec05ec431103d026e02580bd01360b7c53d843d0872128421480d30dce1bac36089cb0eb205fc40885670641034e16f80d3135e1e2205ec7030e12272c3288a6b01a501860258057116a1f4446e82df066a0ccc40f886101fe080417b86a90d5e1b04194832701d205ac0b4826912d60204030862c80ef00cc00980010cda291c05e8319124629cc06188dd0fa2252c28084fd03a20cc41e68aff07ca148c2c780dd1a1217bc40f833301fe218403b80fb80960b7c4d6862305ee0ca419380e9040e05ac0b48bc881c303fc20684a1089e082a06ec8f50bc6039c206858f05be17cc3c487850c4619542d88a75054e0a2c13a8860817b19b40098057017900ce336801300ae02ac01940bd916a09e42aa8ace8157219c18c887e8067004c3368057000200cc4fb8be3178e219c43f88251a12140427e82b506e60f941bf854d10da1db443e8845056e0c6c4328825044a0b943ef8111028a00f4347409f86a20ff2019c66d0026015c433830f10fd004e0008033178e2f8c280837310da13f4291836515fe004c33685cb0ed21dcc4c189cb0dda02f410c825910fa209404f8865161e17cc10d858b04620e241ca83a3074e091c206806901b9027e43688730a46172c3b489cb104a1dcc3768365178e027c43a80d301ce342440180ab01c20e9c03480c881c30e2407040dd83aa1f7a069c811036610341d183ab00ce234a04fc8730a46172c3b5896f178e0f941b28a2f01ca034c04f880281a721cc07980c9861a1f7a05ec033178e2f8c280837310da0004439866d09fa148c2e5876b12de1da432b898307ca0f7c1b28013010e180c2a88171038e209440184d510ca02f443a8429145e0ed426080f309761f7c0ec8024817b148c2e58769139602ac05e84bb0be2162c1a585ba8157045c09b87df01e61dfa043c9cb05cd00ce3368033002e0064007808d09fe1404291839f0b062af40a785cd04b21dd40a480b48067160427e852315ba0b7c072858109fa148c280837f07ca2bfc00980010066021c04fc33505323422043c0e501560c4404340338b0214041bf84fd002600040198335013e02ae66f85cf12ce00d204fc0e50a460c34043c04d007a2c1a026c80501fe223a01ec6c113062e3c587811706520c9c10d816504c607dc0718052806700cc2c084fd0a4614041f28013000219b42f780e70b9a1da43ba89830d82272c1af89ad05e200ac1a88027027e0c345f48cd902fe06f45c780e914d6034a01ac81317ba1f62019c5810a020f9457f801306662d042f740138002004c01982791052219c454858115fe0b7c280837307ca228c02c8775135a2ac442482f301ca03fc4038337158e2c440c3809f031100ce00980010cda00bc06480ab055617343b487750d82272c4d6800710e61ee4462883505be2a0c4c68b9b01a900be0038835175a2482009ca470cda00bc13c858100260cc2017ca47000219b40038005124216040a783308027053c45940018cda336c000802f0a02160400b8019001e004c13c803517c500be0438523000207e401780fb006619ac4124033810e13dc02684b301ba17bc66d803d089203940198001021e00d4073811300a6344c08288030fbe315c02c411399b601342598001021e00d404384f701ba17bc301887d03f200cc6dc8845056e293c16c87de821f013425980870a46037466d84490226174c3ba89ad12e607e4541804d0966)) (q (ReplayFast.packedGroup 6 0x1e0038873106a2e6c42a40418cda00a40758033002607e4000837f09f6148c02080570b9a001c3ba8d7110e5010602088b4805f00bc01488b5002607e43838866808319ac433402f8cda00a40178001000e21ca017c66d00ae03ac1e680330026000402080fb047e00bc10b802d04320b1c5ce890681f707e416f8a83000e1aa44b488c5106a1b044e586cf04220c9c19485f50be60d0424a856b19ee3012025c04b044503b602581be81b3012c36d40d3809625aa065c04b06550326025818e8047012c01140c38096072a060c04b033d02f60258ba28173012c39940ad809632b204dc04b02410266025899a811f012c0e7408b8096279a043c04b15e501fe02586f880b7012c325404d809618c2020c66d00ae03ac019801303f200040208a83000e259441a876b04de173429588e88083015c0fc8679199500a600981f900020104014804d000a030c5e382df0a5a016c0a38ccb0ed2260c26a830d1779016e07c8a3c809b00a402d8041000200cc00981f90cda027c043804d011e01fc66f87d901f2204a03fc07f0a5a049203fc04b124623743fd881f05be128454181bb17e207ac5bc807f0d6223d4031805d0d6e19943c0867b13b629fc0a580991296204405c404d810e00cc02d866d0052010411f8001002607e409f830d05be022c29685cd0ed21dd44c189ad05ea0134684802d015a0a72026c4d50099022e0c9889a810f00a4020887f0a5a0364432830d0066016c04f887f000200a443980410a5a172c3b987350ed625bc3ef808f1006128414d80f30376197c5ad84df10da2afc1b288750976045c1d884fa8053016c0208001006600a4043809f0582022c43f886d017a026c40140bd800221cc29b829b0191022e01980870582016c04f80290082000400981f90e0e248c47a82df0116026c40f82f70d622aec64080d28137026c684408b81f2034a043c0290082000400981f9000a005c00c800f01862f1c05282df058e136c5a18775135a0bd407c830d0edd00a6020823f000200cc00981f90cda00a400280170032003c0618bc705422ef405286c906ae0b7c13884fb058e148c26d8b4310d628fc3b489830d82272c5878b8f0be617d410e88e30b1a0502014c05b008200cc33683cd013e0b04043887f10d21e6c432886d0a6e172c3b487731306272c01486ed171e06cc53585f50432045c43a84bb097e21f422f808b0e8d021e01982c100b60104000801303f219b404380ad11d2223c29b8cd6815b027c16f81f90b9e1da43ba898313962abc4d68be905ea039407c80ed01fe04040d98ab1015a201442387e1097218aa056cb0f171e29ac10e8b84810f0b7c04f892311ba1f4444d88f500ce207c6b98d09005a252c435808701ca03e43fd81d7017a060c049816510c21d844cc4087809614d417a86a90d62260c4e586ed131e2c3c2f981b314f6086c2c5827f011608c2033ca8301fe12845bc86a90d621f9c0e489830d822aec4c78b0f0652320421e821d02ce0da45c2405b808208fc0008033002607e419a833305420f34033892310c221fc40f82df01fe0bdc35486af13061b04043889b09aa0b0419488f502d2016a043c30d0002010411f85e9004d019e0098041047e0ccc15085e9000219b40a2806700e2276c43e8c1510ca0c34013c34d004d019e020804b002608fc199814510da14dc0008873066a200c422879b10d207e402c87690ed61dcc360861d0dda019c04380ad10ca036410c82c7060e03041b28389148902b61998145000221cc4228335100621b402c87750ed21b043b5861d010e032402586270f3621a4079871b0181021e025801303f20004439886d00b21dac30e87750d2e189c3cd886905ca0bac17688650c26196418687df00d203cc38d82b902a2053415481ab024204b2033c04b10da01643ba86970ed21b0429b879b10d221f405682b70fbe094c03380c105ca0c344324053838a0772020c0010066004c0fc8113010e0cd40298825108220d43ff82df01fe0bdc4b2876b00820dcc1a984fa8083209441785e300660104291853109f62ffc41f4097869616fa020c2df0082004a00ac00b002a085a029c113010e0ccc19a83cd000200cc00981f90426083402980d104de032c491886110fe207c47a82df01fe0bdc35486af0d82016e02587d111ba0ca419380e902ce05ac1328269012e25ac03e836900b5032e33685e302560ccc1e680fb108a21f443685310b961da43b886c113960c2c43280cb05ce0962065c87d0f3621a417285f50be605fc1738329092a32a406582bd056104ae019855105a628c427d40fb86660cd41e6801303f20004336830b01f623a4406888911e603fc51d8a3f029e1aa4291802881f7012c16f812b0a6214ac490885f11321f3446c881d01fe0bd407d86a90e1a260c3608497161e0c9c14a8269078a0afa095c2df0b96335c3ba804d14f1044e0198013002e006405a80a504ba13ea043c0130226021c12e887f0026084443082df11ba00044918213041a014c0688033013e0f340fc866d09f60fa41f283730bde00b44a5830b113605243fd80bd05ee1aa44e58a6b025502f607280ff017904ae02589830d82272c1948327036617d42f9869f092a09a42c582ef0df2086c330812b0609052643f8923027e2f7463b81f30d52357449740878cda05140a4852304b2) (ReplayFast.packedGroup 6 0x17bc3dd80e515ce298a05ec0a5014700cc01d84b7002223bc01fc479007d021e3718918807700ec019408185ba173c3b4877513061b044e589ad171e0ca407485f503660bc406b8495040e185203dc109096e02040d1818100f62c540a98cb4807700ec19a80a28077017c05184b70736021c05e80110076112205ec4b700220672043c0a3017a12dc1cd80c10bfe00442f780c900320f9c2be810b072a032c0438928819712dc2ff85ef00320f9c220857d0bb60b6a064c107021a1d22060c0e515ce029205ec0a301ce05740088d95096e17bc58187bb07de00940838b150309012601c8048817717bc2c484408157118c055403b80760a62032c25700c902ae13e829f08ae06940f340a78022216a041c199061102060d18181035a077a03ec08100fa0b9404140a580222502045c16b02ce022a051c011115d024616f87690eea1b044e58973018217d409980c881131dd44d689730ed21b041a18be702ea2632043c943022a24fa041c0e901d901460ed81d300a10196119806480f7060424589a280cf180c4834061898236b202fc01110f1011e0088818805b00b40f640418ab207ea015c2df0ed21dd43608973135a0c9c1a08343150626340f0828f03d2032c01586168067004448e403182d205ac069402f83ea0a1a002c30f0632223c41a8005020a21cc187888f063220d4002802f00620b7430485db05e207e41008855123a19f42bd83b305c100c601785db063220d4439860911d200c4100885513b22472018c00510e60c3c4478319106a0c6c01887ee805f18244f1891c804f07341dc83bf01463612002c2ad063200141878199004e0bfc48e400584121824017885505a215fc12285bf07c20012017c30f111e0c6441a831b0fde21cc304802f11d20acc48c8d4f0d6e2594558402f863220d418d87ef00d200bc48e403180c22d9a017c873063220d418d87ef014e14440f58648805315740fd40278332058c1ca401f81e205f200ac01f07a60222009c15f0bb900463368001002607e401980070b9200c400882110632155405580eb1152227c42484fb05be04c41e6836507ca0c4c18e85ef05e2220c3f183390d521ac462e80f902e61b044c7811f064e0ca4578843d04d210ac1f180d90cea02f2008c0070b9219b40188001002221cc41a88a9002a03bc1354015800200cc00385c90cda00c467888a9000a3424409802911d213ec1f283df06362a8c2f787ef19be21541a5817d0b7e2482008c0070b9219b40188033002607e40008011041e00bc00a80c701d620a443388a30b460b7c098802709f617741b283e501760c7c2f787e315060bec08c8135141a1ac41578665131e011a013c013042a001c2e4866d0062083c3b180d1018e00bc4518535000204c416f80eb006607e413584f9004e17bc140833707e2201c20280ff021e26343f186b10d5e01a409a8bf115761bb4317814d049e0a44161818d1946078c1d4402781d6172401880c70a4e06e440380e101fe043c3f1401580260044107802f000e00cc2ff876d0666144400a8027016a20bc41f8d0903721ffc070831b0fb500be00380330026154c01484fb002e0292013c0110066001c3b68001004e13ec1f2807a804f005400382df00220ccc28880330eda004c10a820f03f20004336852304d6088401380410106017c18d876f046e1e2c3f281110fb200bc03387e0810706e409b405f80be056c25c84db022a34f202fc2df01fe0bdc358898f0c420c6c3f8404186361fa2013c2df093203e417a86a90d621abc4c18abb131e18bc26a8027172d00be09c8d0501c606840f3402780d22b0c0a6824f086e03dc0c6821f11950056003801106661444019876d0bfe2f1c412887d005234240dc886d10060c6c46b87de8023001c2e4866d006200cc00981f900020a8400889f710ce211441280270a461534135887d056e1724018886701060c3c432401180260a840148015000e172433680310066017c05284fb002200bc41440118052001c13582210a9a148c00085c90cda00c40988033002607e4684808706360c3c2ed80110122036c020884f11120adc04140db83261f82020c0f905be0bd43588abb0d52260c02080fa810f09ac11082df0ffe0c6c07f82f70d52260c3ed830f0bb6209c0088d4f106d017e00080070b9219b4018813105be004c1508029079a00cc0fc81e501ba20a44118793105620bc68487ff01fe0bdc35486b113061b0455d898f06360c3c3ed88271806036c24b832704ca09a40698087036e017a06ec0130002001c2e4866d006204c416f82a1005200cc0fc80dd1092342440080ff05ee1aa43588983157603ee40080ff109e1724018884906361f7457d830f108e135414b8163060503760098001000e1724336803102620b7c1508029079a00cc0fc802f1a12037440680ff05ee1aa435889830d822aec4c7831b0fd20c3c4448ac518060c9c194826902d61c6c04340dd8066000400385c90cda00c4098801303f201041358027863613ec1f280270bdd010655886af0c5e1aa44c182c509aa0c6c5f982b716760c3c3f0402f8002001c2e4866d006204c416f801303f2031c5da88a3026a1f8c05d829703260372014c0070066049a003c013000219b401480eb008200bc106820f000e22d4424886710522ac44b2876b168622cc4ed80591145))) (q (q (ReplayFast.packedGroup 6 0xa24259802d0472001c0698017001e0064116822b054a00dc11d86e305a61d6c050805d015d00de301802d061a036409e80368097168c2b840379a2a2f32009c05f002200144a080110026004401b802b163100de0088079085e168c19e80371076001c03c804b027a1fd418888950dc6173c494806b0ed101ee1338ad680f3004402f891d000a180c00880070b4625041cf8d9500f22cd4033c04700ce17ba03cc4990942011c2f7403d85ca00f203bc1730129011e19a804680e7024c023406f896a011a033c4b9008d01962f783e5002e003c00c808c805f00bc0474063802202ea01cc4a100c500ce2988acc80030004048402d800a070a015cce5005900060158039000200ca031c0f3037605e2015c33d0f8a234435a80db0056173a02ec47b00c9014e2e587710caa1da43608335008e04f43fa8311112a032c66b827304ee16ca01dc0f101f200ec0234051963e2b2407f891c809306240234045883e0b52016cd47000a2502012c53302f5006e07980f110e5001e35a816f000a006c022807f009210bc2458043000e0a9c01281a900a203640298a2d0059014e0d482a70bde00140228047166e01cc5168867114620a416f806e80a3009400386b5003601fc0b78049091617bc021804b00f6014459b80ec804b006c0b78049091602f40e2802509761ad40028c0b0089001e0b786b5003601fc024848b017a071400380050b7e16ec133826d064a060402940498d6a006c0258048800f0014003805d0036010c02486b480bb1ad4002801b008a05bc075857d038a0b8412a85cf0ed2272c02e822704be16ea02ec6b502de15f40e282cb16b216ea024c049115d006e002801b1282012e00280068037004406e804b0036148c0b785a3073e20ec2f78ce5039a025a02bc52d1075012e2d1839f05a6006c291816f0b7e00440e28d948037001405280050036001c43c401b803603bc00880dc80372c6400d4029864e0ca4132808a80370014003887902de001400d81b9000e012c684804701de00a45a9866a80530c5c06c89971859006e05a8bc702de0b4c025802907a2015c18b80d915d61dd44d6801b066a30b4023401b8036365202bc019001e005c04682c71b29012e2d1839e808b015c45a404181c6365201ac5c90636004406d402b80560222017c8d3174e030a00dc55100cd004e0538d94800b17242d18005018e015c2fd81a6800b0014009842f067a028a009c011000a182440c8caf000a03ec187804100be004c00d87e11112041469f80ee8037001407d830f0c12006c020805f0fea24a447780f100d203da00dcc830321001602f830f01f6004c02085a3000a00bc16f801b006a011430485a30a22042a022c0fb00260c3c02f80410b46001401782df003600d42888818806b0cd43ec878f006a03e435486b10fce260c3608abb131e046c08f8ac5010a29ec05c401b867a006c19a8804805f03ec06c805f01f6337c2d18005002606ec250804100be182416f80df016e2cc409786a90d620114034805d00c6199433d814b02f2306c03c804b00ee032408380c1019a156401785b680ef1b04461404b86ba012c46540418022009e18c883a8027065c01380770192004c06680408027004402f801300ee0c3c07e8827017e058c2d1809d000a04240cb832d0442116c08b8c5c81fb02fc0b1810900be168c03b809d000a03e41878197112a23bc16e8069065a0884112813a817f004c41d810900be01dc18785a3013a001407c8929072a225447782dd08a6048c03489e9041204a204ec077004e027203bc5c90b4601da013c5c90b46009c03bc159018d009e00980fd00ee156401380bf045101de00888ef061e004444a810d01fa004c008805f16a601dc084410d8026004441d40fd821e058c08683950b4603f4002805f0212004c0088b530e1e1aa44c18209061e08b410d8b0f1129043e0cb832c821b065c04140fd832e057c1964013832e03ec2e485a30ab60c64063801301f9009e0cb80fb0332009a085c39f1a123652082c2010209042607d80d8820f029c1e84105837608ba07dc5fb0636168c07d80c6820324a463b87f481f717240aa40f78246237a070c3e707d61102053c0e1014d02ee13880ba805f00bc053409d813a029a077c245014d03b616480a6812b09c404a40938126029a071c587014d03362bf80a680e70b3c053406b88ce3572032c0cd04fa01cc12b8065151601aa029c05100a503862c383330c060b4413d82448167091c3b4409180ae173c044c089012101fe2be80ea802b06ec55d867b0e6a05440bc817709be138c059801507a6125403f40998e7e2fac294858f081a104c20584c1098a026427881430dc2065206ec1b91b290126024891c800b001449040db9286015c45740d980221fd206bc4c108522e92069c019001e005c1b140d18a621742065c2e5064d032616880a680ff18fc03f40c18666029a01bc8af127e247440c8603006d02f607581a6805b00ec01980bd005a0cd4451833510ce12dc12d8008805b00ec016801111dd01c616f86c70b9d00b601680bd006612dc00480e515ce2f1a016c0bd006601c4060804310ce172401640c1896e17bc3dd80e515ce219a038cd4500860dc4060860300e22c940728ae710ea21f4030888080e30dc425b80710892039457388788183351402184b7034e) (ReplayFast.packedGroup 5 0x119c0708d9480270014009830b1129005e01d8289165623ba009c01f0d6a002c003887911a21f140404007800e002c002833d10f20c5c18587f5112a0b745c4891d008623bc6b6803b1591002e00283191281001643c883b003e2d4c002800b0cd500164a08bfd002e007c4a08009002615bc00c8005107621e4174802b059a0acc080891c803320ec002893f056e21e43fa8b53004e24740108289007e0062010c005127e21e40b681050d5e23bc31780210599009e43c82dd000a24fc41d87f5020203e409a8b6111de0894159401792822ff441d801f1282001449f82b7002621e45a98009004e179c00b402790f20b74002893f10761fd448e8d63026a23bc04182e91ac1004e41d80130016007c58c887880430894081401f80820022005cb7d00ae002a00aca0701a20174477400990f236540338015123a12cc2f780c1001225040028035007e24fc3fa88ef003e009a004c879002a247416f8d95096617bc0608067004224fc0128aa7107603940788009088a1fd44778d6b03021034029402190f2005448e82df1b2a12cc2f780c100ce002c09e8aa70042173c3fa80e5153a01443b481f916a60df4188803d11290086291805715b202a200ecae910f100566ca806710f203fc16f801517fa00b44a040159b2a1ad443c8067003a17bc04f8499018a25040198005127e21e407f88d11ba21aa4358831b13961fd44c08014803b030443c806705be03fc1e688d10f8a00cc0dc8dd10d521ac43608327065201f40748269006200a400e82070162008403b862506ca0da41f881af11dd00ce43c80c5128223443e28dd10d521ac418d86c10cf61fd403e8038805b2a9c43c401b80de01cc02440198e8223ba00bc0050916057c0314013806a2502000c0010d69003e03480331b5e0162006c13302fe02b2000c7c511a2000443c400b8d6a004c005841900223652005c00b0bce180c0098239012e002e00982390c060034007800b0032005c20c857d184601142f7807b04da0f941dd8075061a08ec1164019801a003c00982390c06005c20c857d003616d2006c00d0026180c11c8019083215f4022806500f616d400d83b90776058403a401b8b1600b400986030336001c002838904fa013a007c02d0026180c0cd8239000e001401b801b0096003c20c857d0b6a162c1168389009f013c04380d71251013e49180d7125d012e0258419001d012e11c80070c060014007857d06ea01ec2df85b5009e0a1418681ef0771006e0098603033600140168239000e09f400784190afa019c1ba83bb00aa01b44a080d9003606ec31b85ce806f004c301819b0e9100b630180130096)) (q (ReplayFast.packedGroup 4 0xe00285ff1282180c49f80e70d6a0cf443c88d10f8a001c44a800300161fd42e787690eea1dcc36089cb135a1cd416f8ae705e203d400481ff125200342608413019d002e49f8879062220ec1918b428007001c44a8013000600142ff894110f2039c35a800b0b9e1da44e58603127e20440d982df0ee219543b986ed0eea189c4d6873f067a23443e28b7d002e0bd4042820503fa016c372800f003201842c78099071a16c4120851280331f14468833d000a1ad40738603127e17fc4a0800b10f2173c3ba86270ee61bb43b886550ed2272c0d988110006005c16f89ad05ea08140fe800f11de0214026861700b61b9448e8657071e02ac494811d0315003e042805b0dbe1dfc0078ac301360dbc01783d714e9005e002835101ca000c48e804700363652001c0050bfe250443c80e70d6a002c2e787691396180c49f881103660b7c3b5896f0eea189c4d68007112a23443e280f905ea000c009c30b1075000e07c842f027e021410281fd0046013459086170352000c22e400b800e225418687f4800f00142ff894101ce1ad419e88790dc624a40038ae7001304fc43c80e5002e358a003c0050d6a17fc4a080e70dc621e42e787691306272c5c7848700e1001600986b5001621e40038005027a1fd41888895018a247400486e31252) (q (ReplayFast.packedGroup 2 0xe43c80050c0617fc49f89410006001c09e87f50016225416e8025062e20ea003c003000a17fc4a08879027a000c00285ff1282180c49f80e70d6a1fd4003883b062222543718929003a247400a84670165001e00285ff1282180c49f86b510f223443e28b430ed21dd436089cb135a0b7c54180d505e5) (ReplayFast.packedGroup 0 0x440018001115d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h29 h30 h31 h44 h50 h58 h59 h64 h90 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3961,(R u1 Z5 1),(R u1 Z5 1)⟩,Z875,(R u101 (R u71 Z1999 71) 101),(R u126 Z3304 126)⟩,⟨⟨Z264,(R (R Z4033 u90 90) u127 127),Z264,Z264⟩,Z1119,Z2267,Z3491⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2592 u113 113) u122 122),Z3696⟩,⟨Z700,Z1758,(R u126 Z2796 126),Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3979 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z2059,Z3327⟩,⟨⟨(R u71 Z320 71),Z4066,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),Z2342,Z3531⟩,⟨⟨Z500,Z4136,Z500,Z500⟩,(R u92 (R Z1442 u90 90) 92),(R (R Z2646 u113 113) u123 123),Z3752⟩,⟨(R u71 Z746 71),Z1831,(R (R Z2858 u117 117) u127 127),Z3906⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R (R Z2164 u105 105) u122 122),Z3382⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,Z2388,Z3589⟩,⟨⟨Z547,(R Z4155 u50 50),Z547,Z547⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2678,Z3787⟩,⟨Z774,Z1870,(R u57 Z2926 57),Z3925⟩⟩,⟨⟨⟨Z157,Z4014,Z157,Z157⟩,Z1019,Z2250,Z3430⟩,⟨⟨(R u65 Z424 65),(R Z4101 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1244 57),(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨(R u92 Z592 92),(R u101 (R u65 Z1692 65) 101),Z2697,Z3833⟩,⟨Z805,(R u101 Z1933 101),(R u126 (R u125 Z3187 125) 126),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u50 50),Z2023,Z3308⟩,⟨⟨(R Z270 u5 5),Z4038,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1127,Z2272,Z3503⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,(R (R Z1393 u89 89) u123 123),Z2610,Z3712⟩,⟨Z704,Z1765,(R Z2802 u117 117),Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3984,(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,(R u57 Z2067 57),Z3332⟩,⟨⟨(R u71 Z330 71),Z4070,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1183,Z2366,Z3563⟩,⟨⟨Z514,(R Z4141 u50 50),Z514,Z514⟩,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z2654,Z3756⟩,⟨Z758,(R Z1843 u44 44),Z2869,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4002,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z986,(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨⟨(R u71 Z367 71),Z4087,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1212,Z2401,Z3613⟩,⟨⟨(R Z567 u28 28),(R Z4161 u127 127),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1639 92),Z2682,Z3811⟩,⟨Z778,(R u101 Z1890 101),Z3052,Z3929⟩⟩,⟨⟨⟨Z161,(R Z4020 u90 90),Z161,Z161⟩,(R u29 Z1032 29),Z2255,Z3436⟩,⟨⟨Z444,Z4105,Z444,Z444⟩,(R u57 Z1251 57),Z2484,Z3653⟩,⟨(R u29 Z605 29),Z1727,(R u37 Z2712 37),Z3858⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),(R u126 (R u125 Z3194 125) 126),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z2030,Z3317⟩,⟨⟨Z291,Z4042,Z291,Z291⟩,(R u7 Z1135 7),(R u37 Z2278 37),Z3509⟩,⟨⟨(R Z489 u90 90),Z4126,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u92 Z1428 92),(R Z2618 u59 59),Z3719⟩,⟨(R u7 Z716 7),Z1791,Z2813,Z3898⟩⟩,⟨⟨⟨Z61,Z3988,Z61,Z61⟩,Z943,Z2126,Z3336⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,Z1191,(R u126 Z2371 126),Z3569⟩,⟨⟨Z523,(R Z4146 u127 127),Z523,Z523⟩,Z1540,Z2664,Z3760⟩,⟨Z764,Z1852,(R Z2884 u64 64),Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z995 u28 28),(R (R Z2193 u44 44) u59 59),Z3397⟩,⟨⟨Z387,(R Z4091 u50 50),Z387,Z387⟩,Z1223,(R (R Z2434 u109 109) u127 127),Z3617⟩,⟨(R (R Z572 u28 28) u44 44),(R u92 Z1651 92),Z2686,Z3823⟩,⟨Z787,(R u37 Z1907 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3933⟩⟩,⟨⟨⟨Z186,(R Z4024 u90 90),Z186,Z186⟩,Z1076,Z2259,Z3445⟩,⟨⟨Z452,Z4109,Z452,Z452⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2499 57),Z3660⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1749,Z2757,Z3862⟩,⟨(R u1 Z830 1),Z1957,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3974 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z914 u90 90),Z2049,Z3323⟩,⟨⟨(R u7 Z305 7),Z4046,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),Z2329,Z3519⟩,⟨⟨Z494,Z4132,Z494,Z494⟩,(R u92 Z1438 92),(R (R Z2642 u113 113) u123 123),Z3733⟩,⟨(R u71 Z736 71),Z1817,Z2824,Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z958,(R (R Z2141 u44 44) u58 58),Z3341⟩,⟨⟨(R u7 Z340 7),Z4079,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R u126 Z2375 126),Z3575⟩,⟨⟨Z535,Z4150,Z535,Z535⟩,(R (R Z1547 u90 90) u93 93),Z2674,Z3764⟩,⟨Z770,Z1865,Z2908,Z3921⟩⟩,⟨⟨⟨Z153,Z4010,Z153,Z153⟩,(R u92 Z1007 92),(R (R Z2219 u105 105) u123 123),Z3424⟩,⟨⟨(R u1 Z401 1),Z4095,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1231,Z2444,Z3632⟩,⟨(R u92 Z584 92),(R u37 (R u1 Z1666 1) 37),Z2690,Z3828⟩,⟨Z797,(R u37 Z1913 37),(R u92 Z3097 92),Z3939⟩⟩,⟨⟨⟨Z247,(R (R Z4028 u50 50) u90 90),Z247,Z247⟩,Z1095,Z2263,Z3454⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2583,Z3670⟩,⟨(R Z678 u30 30),Z1753,Z2791,Z3868⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3237 u31 31) u59 59) u61 61),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3962 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,Z876,(R u101 (R u71 Z2000 71) 101),(R u126 Z3305 126)⟩,⟨⟨Z265,Z4035,Z265,Z265⟩,Z1124,Z2268,Z3493⟩,⟨⟨Z462,Z4119,Z462,Z462⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2593 u122 122),Z3707⟩,⟨Z701,Z1760,(R u126 Z2797 126),Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,Z2060,Z3328⟩,⟨⟨(R u71 Z321 71),Z4067,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2344,Z3545⟩,⟨⟨Z503,Z4137,Z503,Z503⟩,(R u92 (R Z1444 u90 90) 92),Z2647,Z3753⟩,⟨(R u71 Z748 71),(R Z1839 u44 44),Z2859,Z3909⟩⟩,⟨⟨⟨Z88,(R Z3998 u127 127),Z88,Z88⟩,Z973,(R Z2165 u105 105),Z3384⟩,⟨⟨Z360,Z4084,Z360,Z360⟩,Z1201,Z2389,Z3591⟩,⟨⟨Z548,(R (R Z4157 u50 50) u127 127),Z548,Z548⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2679,Z3789⟩,⟨Z775,(R u37 Z1873 37),(R u57 Z2927 57),Z3926⟩⟩,⟨⟨⟨Z158,(R Z4016 u127 127),Z158,Z158⟩,Z1023,Z2251,Z3432⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4102 u127 127),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1245 57),(R (R Z2461 u44 44) u64 64),Z3647⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),Z2698,Z3835⟩,⟨Z809,(R u101 Z1934 101),(R u126 (R u125 Z3188 125) 126),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,Z2025,Z3309⟩,⟨⟨Z287,Z4039,Z287,Z287⟩,Z1128,Z2273,Z3505⟩,⟨⟨Z481,Z4123,Z481,Z481⟩,(R u92 Z1425 92),Z2613,Z3713⟩,⟨(R u7 Z707 7),Z1773,Z2806,Z3895⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3985,(R u1 Z43 1),(R u1 Z43 1)⟩,Z935,(R u57 Z2070 57),Z3333⟩,⟨⟨(R u71 Z331 71),Z4071,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,(R u126 Z2367 126),Z3564⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z2655,Z3757⟩,⟨Z759,(R Z1844 u44 44),(R Z2880 u64 64),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4003,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z991 u28 28),(R Z2169 u122 122),Z3390⟩,⟨⟨(R u71 Z368 71),Z4088,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1215,Z2404,Z3614⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4162,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u92 Z1643 92),Z2683,Z3820⟩,⟨Z779,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3930⟩⟩,⟨⟨⟨Z164,(R Z4021 u90 90),Z164,Z164⟩,(R Z1046 u5 5),Z2256,Z3437⟩,⟨⟨Z446,Z4106,Z446,Z446⟩,(R u57 (R u29 Z1253 29) 57),Z2485,Z3654⟩,⟨(R u29 Z609 29),Z1730,(R u37 Z2716 37),Z3859⟩,⟨(R u1 Z821 1),(R u101 Z1939 101),(R u126 Z3198 126),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,Z2031,Z3319⟩,⟨⟨Z293,Z4043,Z293,Z293⟩,(R u7 Z1139 7),(R u37 Z2285 37),Z3510⟩,⟨⟨(R Z490 u90 90),Z4127,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u92 Z1429 92),(R Z2619 u59 59),Z3721⟩,⟨(R u7 Z720 7),Z1799,Z2815,Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,Z2135,Z3337⟩,⟨⟨(R u7 Z335 7),Z4075,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1193,(R u126 Z2372 126),Z3570⟩,⟨⟨Z525,(R Z4147 u50 50),Z525,Z525⟩,(R u126 Z1541 126),Z2665,Z3761⟩,⟨Z765,Z1855,(R Z2885 u64 64),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z996 u28 28),(R (R Z2194 u44 44) u59 59),Z3401⟩,⟨⟨(R u1 Z389 1),(R Z4092 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1226,Z2435,Z3618⟩,⟨(R u92 Z575 92),Z1652,Z2687,Z3824⟩,⟨Z791,(R u37 Z1909 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3934⟩⟩,⟨⟨⟨Z187,(R Z4025 u90 90),Z187,Z187⟩,Z1077,Z2260,Z3446⟩,⟨⟨Z453,Z4110,Z453,Z453⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3663⟩,⟨Z652,Z1750,Z2769,Z3863⟩,⟨(R u65 Z840 65),Z1958,(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,Z2051,Z3324⟩,⟨⟨(R u7 Z314 7),Z4047,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1158 71),Z2330,Z3521⟩,⟨⟨Z496,Z4133,Z496,Z496⟩,(R u92 Z1439 92),(R Z2643 u113 113),Z3742⟩,⟨(R u71 Z740 71),Z1818,Z2829,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3993 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,Z964,(R Z2142 u58 58),Z3351⟩,⟨⟨(R u7 Z341 7),Z4080,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,Z2382,Z3577⟩,⟨⟨Z538,(R Z4152 u127 127),Z538,Z538⟩,(R (R Z1603 u93 93) u127 127),Z2675,Z3767⟩,⟨Z771,Z1867,Z2909,Z3922⟩⟩,⟨⟨⟨Z154,(R Z4011 u50 50),Z154,Z154⟩,(R u92 Z1010 92),(R (R Z2220 u105 105) u123 123),Z3425⟩,⟨⟨Z410,Z4096,Z410,Z410⟩,Z1233,Z2450,Z3633⟩,⟨(R u92 Z588 92),(R u37 (R u1 Z1672 1) 37),Z2691,Z3829⟩,⟨Z800,(R u37 Z1915 37),(R u92 Z3098 92),Z3940⟩⟩,⟨⟨⟨Z259,(R Z4029 u90 90),Z259,Z259⟩,(R Z1098 u30 30),Z2264,Z3456⟩,⟨⟨Z457,Z4115,Z457,Z457⟩,Z1341,(R (R Z2588 u113 113) u122 122),Z3674⟩,⟨Z690,Z1755,Z2792,Z3875⟩,⟨Z865,(R u37 (R u7 Z1974 7) 37),(R u126 Z3301 126),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3963,(R u1 Z15 1),(R u1 Z15 1)⟩,Z878,Z2011,(R u126 Z3306 126)⟩,⟨⟨Z266,Z4036,Z266,Z266⟩,Z1125,Z2269,Z3500⟩,⟨⟨Z470,(R Z4120 u50 50),Z470,Z470⟩,(R (R Z1367 u31 31) u59 59),Z2594,Z3708⟩,⟨Z702,Z1761,Z2798,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3981 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z2061,Z3330⟩,⟨⟨(R u71 Z327 71),Z4068,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),Z2347,Z3548⟩,⟨⟨Z509,(R Z4139 u127 127),Z509,Z509⟩,(R u92 (R Z1446 u90 90) 92),Z2652,Z3754⟩,⟨(R u71 Z749 71),(R Z1840 u44 44),Z2860,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3999 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z974,(R (R Z2166 u105 105) u122 122),Z3385⟩,⟨⟨(R u71 Z365 71),Z4085,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,Z2392,Z3593⟩,⟨⟨Z551,Z4158,Z551,Z551⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2680,Z3791⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z159,(R Z4017 u90 90),Z159,Z159⟩,(R u29 Z1025 29),Z2252,Z3433⟩,⟨⟨Z440,Z4103,Z440,Z440⟩,(R u57 (R u29 Z1248 29) 57),Z2478,Z3651⟩,⟨Z599,Z1712,(R u37 Z2703 37),Z3841⟩,⟨Z811,(R u101 Z1936 101),(R u126 (R u125 Z3192 125) 126),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z2028,Z3310⟩,⟨⟨Z288,Z4040,Z288,Z288⟩,Z1129,Z2274,Z3506⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,(R u92 Z1426 92),(R Z2615 u59 59),Z3715⟩,⟨(R u7 Z710 7),Z1787,Z2808,Z3896⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,Z938,(R u57 Z2074 57),Z3334⟩,⟨⟨(R u71 Z332 71),Z4072,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,Z2368,Z3566⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),Z2656,Z3758⟩,⟨Z761,Z1847,(R Z2881 u64 64),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4004,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z992 u28 28),Z2170,Z3392⟩,⟨⟨(R u71 Z369 71),Z4089,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,Z2415,Z3615⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4164 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u92 Z1644 92),Z2684,Z3821⟩,⟨Z780,Z1905,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3931⟩⟩,⟨⟨⟨Z182,(R Z4022 u90 90),Z182,Z182⟩,Z1050,Z2257,Z3439⟩,⟨⟨Z450,Z4107,Z450,Z450⟩,(R u57 (R u29 Z1254 29) 57),Z2486,Z3656⟩,⟨(R Z621 u5 5),(R Z1735 u50 50),(R u37 Z2719 37),Z3860⟩,⟨(R u1 Z823 1),(R u101 Z1940 101),(R u126 Z3200 126),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,Z2034,Z3321⟩,⟨⟨(R Z294 u69 69),(R Z4044 u50 50),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u7 Z1141 7),(R u37 Z2291 37),Z3512⟩,⟨⟨(R Z492 u90 90),(R Z4130 u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u92 Z1430 92),Z2639,Z3722⟩,⟨(R u7 Z723 7),Z1813,Z2817,Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,Z952,(R (R Z2138 u44 44) u58 58),Z3338⟩,⟨⟨(R u7 Z338 7),Z4076,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1194,Z2373,Z3572⟩,⟨⟨Z526,Z4148,Z526,Z526⟩,(R u126 Z1542 126),Z2666,Z3762⟩,⟨Z768,Z1858,Z2906,Z3919⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,Z997,(R (R Z2195 u44 44) u59 59),Z3408⟩,⟨⟨(R u1 Z392 1),Z4093,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1228,Z2437,Z3619⟩,⟨Z576,Z1656,Z2688,Z3825⟩,⟨Z795,(R u37 Z1910 37),Z3095,(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z188,(R Z4026 u90 90),Z188,Z188⟩,Z1080,Z2261,Z3449⟩,⟨⟨Z454,Z4111,Z454,Z454⟩,(R (R Z1312 u28 28) u58 58),(R Z2511 u50 50),Z3665⟩,⟨Z653,Z1751,(R (R Z2778 u50 50) u62 62),Z3864⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),(R Z3954 u50 50)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,Z919,Z2054,Z3325⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4049 u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1161 71),Z2336,Z3522⟩,⟨⟨Z497,(R Z4134 u50 50),Z497,Z497⟩,(R u92 Z1440 92),(R (R Z2644 u113 113) u123 123),Z3746⟩,⟨(R u71 Z742 71),Z1819,Z2839,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z966,(R (R Z2143 u44 44) u58 58),Z3359⟩,⟨⟨(R u7 Z342 7),Z4081,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1198,Z2383,Z3578⟩,⟨⟨Z540,(R Z4153 u50 50),Z540,Z540⟩,Z1606,Z2676,Z3769⟩,⟨Z772,Z1868,Z2910,Z3923⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,(R u92 Z1011 92),(R Z2221 u123 123),Z3427⟩,⟨⟨(R u65 Z415 65),Z4097,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1239 57),(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨(R u92 Z589 92),(R u37 (R u1 Z1677 1) 37),Z2692,Z3830⟩,⟨Z802,Z1931,(R (R Z3099 u122 122) u123 123),Z3941⟩⟩,⟨⟨⟨Z261,(R Z4030 u90 90),Z261,Z261⟩,(R Z1102 u30 30),Z2265,Z3469⟩,⟨⟨Z458,Z4116,Z458,Z458⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2589 u113 113) u122 122),Z3689⟩,⟨Z695,Z1756,(R u126 Z2793 126),Z3880⟩,⟨Z866,(R u101 (R u71 Z1988 71) 101),(R u126 Z3302 126),(R Z3959 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3965,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z881,Z2022,Z3307⟩,⟨⟨Z267,Z4037,Z267,Z267⟩,Z1126,Z2270,Z3501⟩,⟨⟨Z473,(R Z4121 u50 50),Z473,Z473⟩,(R u92 Z1375 92),Z2601,Z3710⟩,⟨Z703,Z1763,(R u126 Z2799 126),Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,Z928,Z2062,Z3331⟩,⟨⟨(R u71 Z328 71),Z4069,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,(R Z2353 u62 62),Z3550⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z2653,Z3755⟩,⟨(R u71 Z751 71),(R Z1842 u44 44),Z2866,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z976,(R (R Z2167 u105 105) u122 122),Z3386⟩,⟨⟨(R u71 Z366 71),Z4086,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,Z2394,Z3596⟩,⟨⟨Z557,Z4159,Z557,Z557⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2681,Z3792⟩,⟨Z777,(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3928 u50 50)⟩⟩,⟨⟨⟨Z160,(R Z4019 u90 90),Z160,Z160⟩,(R u29 Z1028 29),Z2253,Z3434⟩,⟨⟨Z443,Z4104,Z443,Z443⟩,(R u57 Z1250 57),Z2482,Z3652⟩,⟨(R u29 Z602 29),Z1723,(R u37 Z2710 37),Z3854⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),(R u126 (R u125 Z3193 125) 126),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z2029,(R Z3315 u127 127)⟩,⟨⟨Z290,Z4041,Z290,Z290⟩,(R u7 Z1132 7),Z2275,Z3508⟩,⟨⟨(R Z487 u90 90),Z4125,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u92 Z1427 92),(R Z2616 u59 59),Z3716⟩,⟨(R u7 Z714 7),Z1788,Z2811,Z3897⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,Z940,Z2117,Z3335⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4073 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1189,(R u126 Z2369 126),Z3568⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2657,Z3759⟩,⟨Z762,Z1848,(R Z2883 u64 64),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4005,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z994 u28 28),(R (R Z2191 u44 44) u59 59),Z3395⟩,⟨⟨(R u71 Z370 71),Z4090,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1221,(R (R Z2432 u109 109) u127 127),Z3616⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4166 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u92 Z1650 92),Z2685,Z3822⟩,⟨Z782,(R u37 Z1906 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3932⟩⟩,⟨⟨⟨Z185,(R Z4023 u90 90),Z185,Z185⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2258,Z3443⟩,⟨⟨Z451,(R Z4108 u50 50),Z451,Z451⟩,(R (R Z1309 u28 28) u30 30),Z2487,Z3658⟩,⟨Z626,(R Z1737 u50 50),Z2753,Z3861⟩,⟨(R u1 Z827 1),(R u101 Z1941 101),(R u126 (R Z3210 u122 122) 126),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z911 u90 90),Z2048,Z3322⟩,⟨⟨(R u7 Z304 7),Z4045,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1145 7),(R Z2299 u61 61),Z3515⟩,⟨⟨Z493,(R Z4131 u127 127),Z493,Z493⟩,(R u92 Z1437 92),(R (R Z2641 u113 113) u123 123),Z3724⟩,⟨(R u71 Z733 71),Z1814,Z2821,Z3901⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R (R Z2140 u44 44) u58 58),Z3339⟩,⟨⟨(R u7 Z339 7),(R Z4078 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1195,(R u126 Z2374 126),Z3574⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,(R u126 Z1546 126),Z2667,Z3763⟩,⟨Z769,Z1861,Z2907,Z3920⟩⟩,⟨⟨⟨Z152,Z4009,Z152,Z152⟩,(R u92 Z998 92),(R (R Z2217 u105 105) u123 123),Z3412⟩,⟨⟨(R u1 Z398 1),Z4094,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1229,Z2439,Z3620⟩,⟨Z579,Z1659,Z2689,Z3826⟩,⟨Z796,(R u37 Z1911 37),(R u92 Z3096 92),(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z190,(R Z4027 u90 90),Z190,Z190⟩,Z1083,Z2262,Z3452⟩,⟨⟨Z455,(R Z4113 u127 127),Z455,Z455⟩,(R (R Z1313 u30 30) u58 58),Z2580,Z3666⟩,⟨(R Z675 u30 30),Z1752,(R u126 Z2790 126),Z3866⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3235 u31 31) u61 61) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3977,(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,Z2056,Z3326⟩,⟨⟨(R u71 Z319 71),Z4065,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),Z2340,Z3524⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R u92 (R Z1441 u90 90) 92),(R Z2645 u123 123),Z3749⟩,⟨(R u71 Z745 71),Z1830,(R (R Z2856 u117 117) u127 127),Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,Z2158,Z3380⟩,⟨⟨(R u7 Z343 7),Z4082,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,Z2385,Z3579⟩,⟨⟨Z546,(R Z4154 u50 50),Z546,Z546⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2677,Z3784⟩,⟨Z773,Z1869,Z2911,Z3924⟩⟩,⟨⟨⟨Z156,Z4013,Z156,Z156⟩,(R u92 Z1014 92),(R (R Z2222 u105 105) u123 123),Z3428⟩,⟨⟨(R u65 Z418 65),Z4098,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u29 Z1242 29) 57),(R (R Z2458 u44 44) u64 64),Z3641⟩,⟨(R u92 Z591 92),(R u37 (R u1 Z1678 1) 37),Z2693,Z3832⟩,⟨Z803,(R u101 Z1932 101),(R u126 (R u125 Z3186 125) 126),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z263,(R Z4031 u90 90),Z263,Z263⟩,Z1113,Z2266,Z3472⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2591 u113 113) u122 122),Z3690⟩,⟨Z699,Z1757,(R u126 Z2794 126),Z3881⟩,⟨Z869,(R u101 (R u71 Z1997 71) 101),(R u126 Z3303 126),Z3960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
