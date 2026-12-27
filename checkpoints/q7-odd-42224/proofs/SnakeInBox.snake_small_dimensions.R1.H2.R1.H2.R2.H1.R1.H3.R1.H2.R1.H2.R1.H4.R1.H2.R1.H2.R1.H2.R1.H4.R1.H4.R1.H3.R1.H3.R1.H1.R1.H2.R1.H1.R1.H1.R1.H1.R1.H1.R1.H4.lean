import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2480233 : Store4 := (node (node (node (node (node (lf 286739) (lf 30239321546787) (lf 132505178579089) (lf 17114783975)) (node (lf 14027071633) (lf 8781505959783715651750) (lf 14698569883) (lf 3350935)) (node (lf 118209782210711) (lf 9076653869361651826838) (lf 129757741859012) (lf 3342691)) (node (lf 35736342732825) (lf 55531042021381) (lf 16980484301) (lf 139650191573046))) (node (node (lf 13221601413) (lf 1035923583082487970) (lf 14698586323) (lf 17114816731)) (node (lf 46732801122323) (lf 16174686377) (lf 8389238813) (lf 3178785)) (node (lf 119307280507017) (lf 864792845361676440) (lf 7584145509) (lf 92369446043676)) (node (lf 123708011454623) (lf 179227241021511) (lf 1080995317913796782) (lf 126456722931776))) (node (node (lf 92919001391241) (lf 792726454291169416) (lf 531476438915366982) (lf 572024230268092478)) (node (lf 117110136283283) (lf 12148170899) (lf 123710025162911) (lf 3277119)) (node (lf 4093878293) (lf 11732696719070564040734) (lf 7449976939) (lf 1376296)) (node (lf 3615787041520735256611) (lf 7969930299079227113608) (lf 1153054011731607728) (lf 139652204838996))) (node (node (lf 1433745) (lf 129754184581260) (lf 123709622509721) (lf 141304224686305)) (node (lf 30238247673875) (lf 1499191) (lf 7181475939) (lf 3178833)) (node (lf 10805829787) (lf 35738289045536) (lf 13429734148749317144652) (lf 117659824472116)) (node (lf 99517145063587) (lf 15906513101) (lf 2056371) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 56628540203047) (lf 132506252353681) (lf 16577781943)) (node (lf 1543675923) (lf 35737416572945) (lf 8389402715) (lf 3162383)) (node (lf 1253401) (lf 101717107974297) (lf 129757741613220) (lf 3244399)) (node (lf 53330676293661) (lf 125907840344261) (lf 69826572574823) (lf 1753174))) (node (node (lf 7231862348606289805445) (lf 22542605918217) (lf 14698569875) (lf 141304224768237)) (node (lf 29138736029701) (lf 106114751733905) (lf 1826911) (lf 3309861)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 843849) (lf 105563585773596)) (node (lf 106113677893777) (lf 15436792007) (lf 62129856946225) (lf 117661166649416))) (node (node (lf 900803498022609028) (lf 11745452195) (lf 119311441748167) (lf 9445881521099734106334)) (node (lf 99516071190661) (lf 29140480991253) (lf 140202699579551) (lf 3260741)) (node (lf 87971467575436) (lf 140200686117039) (lf 16040960235) (lf 117659019165736)) (node (lf 11476983971) (lf 972891882211803272) (lf 974899) (lf 131955757547606))) (node (node (lf 2214731785) (lf 7449485359) (lf 119311307448473) (lf 1157564759124345056)) (node (lf 47832447000599) (lf 531458844581576726) (lf 15772459235) (lf 3227987)) (node (lf 10671579287) (lf 141300197744817) (lf 139104127639781) (lf 138550545711156)) (node (lf 125906229436579) (lf 1062963875027648652) (lf 1126035161941164210) (lf 139654889193596)))) (node (node (node (lf 2483200005) (lf 127004935774371) (lf 1080987069898653840) (lf 8389615723)) (node (lf 10403094675) (lf 11879702697) (lf 6510256205) (lf 3293455)) (node (lf 17593863946260) (lf 106115288703145) (lf 61029808136231) (lf 3252619)) (node (lf 53330676293649) (lf 125907571875973) (lf 13503521126143666995246) (lf 1966192))) (node (node (lf 22541666230281) (lf 3288670217) (lf 119311307415701) (lf 16980590828)) (node (lf 46732801187861) (lf 1466419) (lf 69825498701855) (lf 3178801)) (node (lf 7969822190145161576584) (lf 1564735) (lf 827465) (lf 123155772080156)) (node (lf 123705863905425) (lf 360328107062231048) (lf 141303419363537) (lf 131954818023496))) (node (node (lf 112710479126669) (lf 15906250923) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (lf 117108525670533) (lf 29140413874196) (lf 53332622835744) (lf 3260743)) (node (lf 4228128799) (lf 864796144030826654) (lf 16846250155) (lf 131952670539816)) (node (lf 29139809902627) (lf 1925325) (lf 679987) (lf 126458870415456))) (node (node (lf 5436088337) (lf 12819243183) (lf 1008925627905540248) (lf 3162371)) (node (lf 10256777031044749778962) (lf 101717107859607) (lf 15772442787) (lf 3195229)) (node (lf 14966579351) (lf 1153027620231119024) (lf 132507057823949) (lf 109963377180726)) (node (lf 99517145063557) (lf 62128917192777) (lf 974935) (lf 99517145063557)))) (node (node (node (lf 10000343173) (lf 100617059360931) (lf 6107619411) (lf 17114833147)) (node (lf 1220629) (lf 132503030849705) (lf 6510190621) (lf 3211543)) (node (lf 101715094462613) (lf 864792845495992488) (lf 1071983720075411622) (lf 1245208)) (node (lf 106113677910173) (lf 954875284611965060) (lf 132507192058031) (lf 116561118134336))) (node (node (lf 92918464454789) (lf 101716168335497) (lf 117112082825364) (lf 69826438225983)) (node (lf 99516071190675) (lf 3691405347) (lf 123710025195735) (lf 3244349)) (node (lf 120407060603027) (lf 69823350956079) (lf 925737) (lf 138548935098396)) (node (lf 8265006124671624741008) (lf 119311039013061) (lf 1153054011731837136) (lf 125358553464916))) (node (node (lf 918820095555379332) (lf 96768433094796) (lf 123709622509781) (lf 141304359002305)) (node (lf 7822122132367603810436) (lf 101167217918100) (lf 1153045214564909216) (lf 3244363)) (node (lf 4228112407) (lf 35738356260897) (lf 68726792478821) (lf 1474612)) (node (lf 55528894275589) (lf 663629) (lf 2023635) (lf 126459138850916))) (node (node (lf 10805715081) (lf 16040452267) (lf 745555) (lf 3252619)) (node (lf 100615985504407) (lf 7010591510958326464662) (lf 7315693605) (lf 3244383)) (node (lf 35736342749213) (lf 1153027619828400288) (lf 16175177933) (lf 125356540198966)) (node (lf 15369412773) (lf 123709085556937) (lf 8523800631) (lf 15369412773))))) (node (node (node (node (lf 141839281831940) (lf 30239724216359) (lf 132506252353737) (lf 17114783959)) (node (lf 14027202705) (lf 1450033) (lf 16846119067) (lf 3178761)) (node (lf 819742003801809042) (lf 9076653868811560468630) (lf 129757741858980) (lf 3244397)) (node (lf 53328528777241) (lf 11953868503918762827780) (lf 9298240007368016167116) (lf 1572928))) (node (node (lf 11074183301) (lf 1035927981531652258) (lf 14295916691) (lf 2072701)) (node (lf 15944596496389) (lf 12953460881) (lf 12839366270349736509468) (lf 3277089)) (node (lf 119307280490633) (lf 35738221977629) (lf 843877) (lf 98966515908636)) (node (lf 88521223381137) (lf 127008023060679) (lf 1144046262788374702) (lf 138551351017536))) (node (node (lf 110512261177481) (lf 828755251310133384) (lf 531476438915366934) (lf 572022031244836926)) (node (lf 86321931657349) (lf 12282388643) (lf 140202833862815) (lf 3350935)) (node (lf 88521223348365) (lf 106115691372719) (lf 7315742819) (lf 105564391079976)) (node (lf 11208532131) (lf 936859236700815496) (lf 1153054011597390000) (lf 123159664394326))) (node (node (lf 1433759) (lf 1433647) (lf 119311441666201) (lf 141304224686273)) (node (lf 47830433718291) (lf 34638307680279) (lf 6778806307) (lf 3211601)) (node (lf 10805829783) (lf 35738154827808) (lf 132507057873125) (lf 125356405981236)) (node (lf 125905424130211) (lf 14027432077) (lf 1859795) (lf 138553901154406)))) (node (node (node (lf 10872832132) (lf 10847144907794660253730) (lf 1080987069898653896) (lf 16577650871)) (node (lf 5570207763) (lf 62126769446953) (lf 6510305309) (lf 3211535)) (node (lf 18143619768341) (lf 106115288719529) (lf 1892455) (lf 3285391)) (node (lf 35736342700049) (lf 112713432342661) (lf 69826572574767) (lf 1835104))) (node (node (lf 1122313) (lf 26940786663433) (lf 1744981) (lf 140754468946156)) (node (lf 46730922074117) (lf 132504104607913) (lf 53332690034775) (lf 3227943)) (node (lf 7969714099905612644488) (lf 1423172670715232284) (lf 843817) (lf 109961632350236)) (node (lf 123705863938193) (lf 1646665) (lf 62129856716849) (lf 123158724870216))) (node (node (lf 900812294115631236) (lf 15772016811) (lf 119311441649815) (lf 9445881521099734106302)) (node (lf 117108257235077) (lf 33538661720085) (lf 1144037465621479582) (lf 3342661)) (node (lf 86321998758028) (lf 140200686117023) (lf 15906726059) (lf 123156577386536)) (node (lf 15235080355) (lf 876635) (lf 1007715) (lf 138552827412566))) (node (node (lf 3288473609) (lf 7449468967) (lf 123709622395033) (lf 1157564759124345024)) (node (lf 47832446984211) (lf 531454995955236886) (lf 15369789603) (lf 3277139)) (node (lf 12819095707) (lf 141300197744801) (lf 15906726117) (lf 139650057355316)) (node (lf 12148088997) (lf 1712209) (lf 2023543) (lf 12148088997)))) (node (node (node (lf 4630683653) (lf 100617059377319) (lf 1728595) (lf 8389615707)) (node (lf 14161191059) (lf 12953460911) (lf 8389402709) (lf 3326223)) (node (lf 13745371906056) (lf 106115288703129) (lf 131407143297191) (lf 3187075)) (node (lf 87045020344130017658339344) (lf 125908377247941) (lf 132507192090855) (lf 2064508))) (node (node (lf 40133852274697) (lf 97318121824421) (lf 118761551708356) (lf 17181941996)) (node (lf 46732801122309) (lf 3691421747) (lf 69825364418591) (lf 3244337)) (node (lf 7969822190145161560200) (lf 35738356211759) (lf 827433) (lf 125354795368476)) (node (lf 123708011454617) (lf 119310502125765) (lf 141303419363505) (lf 138551887888456))) (node (node (lf 10537246853) (lf 15906201765) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 117110136348821) (lf 32988905898004) (lf 141302345441441) (lf 3342663)) (node (lf 6375612447) (lf 1144019871287591070) (lf 9224444023324234498218) (lf 138549740404776)) (node (lf 55528894275619) (lf 1925339) (lf 549504032302579762) (lf 131956428636256))) (node (node (lf 5436219409) (lf 16040468655) (lf 1008925627771322520) (lf 3187075)) (node (lf 10256777044239291965458) (lf 105015642841255) (lf 1876069) (lf 3244381)) (node (lf 14966841503) (lf 1153027620231119008) (lf 16175177957) (lf 116560447045686)) (node (lf 125906229469349) (lf 53331750363153) (lf 974903) (lf 125906229469349)))) (node (node (node (lf 11074084997) (lf 127005875298467) (lf 5839151123) (lf 16980599019)) (node (lf 29138736029715) (lf 132504104607919) (lf 8389402653) (lf 3227927)) (node (lf 119307280507029) (lf 864792845495992472) (lf 1108012517094375590) (lf 116558433779736)) (node (lf 123705863954589) (lf 1026932878649892996) (lf 140203907735727) (lf 117660629778496))) (node (node (lf 92919001325701) (lf 97318121808009) (lf 118761551593620) (lf 572024230805094494)) (node (lf 117108257235091) (lf 3691405331) (lf 140202833862875) (lf 3277117)) (node (lf 119857371906203) (lf 69823350956063) (lf 7583899689) (lf 139648446742556)) (node (lf 1335331) (lf 114912455598217) (lf 1153054011731837104) (lf 126458065109076))) (node (node (lf 253969) (lf 129754184630436) (lf 119311441764553) (lf 141304358904033)) (node (lf 7822230218758660702340) (lf 828761849185206420) (lf 1153045214564843680) (lf 3260747)) (node (lf 6375596055) (lf 35738356162593) (lf 68727060930661) (lf 105565196386356)) (node (lf 10773132748219717271556) (lf 630853) (lf 2023603) (lf 131956697071716))) (node (node (lf 11879456905) (lf 12819226791) (lf 14967070931) (lf 3285391)) (node (lf 118209782161559) (lf 9076653869361651925158) (lf 59930162274341) (lf 3277151)) (node (lf 35736342749209) (lf 1613893) (lf 139104127590605) (lf 126456051843126)) (node (lf 15369281669) (lf 132505178579145) (lf 7986798679) (lf 15369281669))))) (node (node (node (node (lf 1204357) (lf 56628540153895) (lf 123709085524113) (lf 17114783927)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 1126021967331868826) (lf 3211529)) (node (lf 963857191877664914) (lf 106115288719541) (lf 125909249589412) (lf 3309933)) (node (lf 35736342732817) (lf 11953940561512800755716) (lf 1957999) (lf 1638472))) (node (node (lf 13221666949) (lf 1384489) (lf 14698602707) (lf 8389500989)) (node (lf 29139004497941) (lf 16174817457) (lf 12839492374438240419868) (lf 3178789)) (node (lf 119309428007061) (lf 68723839311925) (lf 6913040425) (lf 100066027552796)) (node (lf 106113677893785) (lf 14362935495) (lf 1144045712696983726) (lf 139650862661696))) (node (node (lf 110512261243017) (lf 828759099802173576) (lf 531472590289027094) (lf 140204578824383)) (node (lf 99516339658901) (lf 12282388627) (lf 140202699612375) (lf 3178821)) (node (lf 720662262378037388) (lf 106115691372703) (lf 7315742763) (lf 109962437656616)) (node (lf 11476967587) (lf 972888033719779464) (lf 1007735) (lf 125358687682646))) (node (node (lf 11678236816) (lf 3288719399) (lf 123709622493385) (lf 141304224555201)) (node (lf 30238650343447) (lf 279253416822489110) (lf 13060772241828668530722) (lf 3342673)) (node (lf 12819112095) (lf 106115691389089) (lf 139104396091627) (lf 126455917625396)) (node (lf 12148056227) (lf 15906480325) (lf 1859763) (lf 139653412798566)))) (node (node (node (lf 2483101701) (lf 96218610196643) (lf 1008921229187940496) (lf 2056315)) (node (lf 3422740499) (lf 62126769446929) (lf 8389353557) (lf 3244303)) (node (lf 13745439023113) (lf 106115288719513) (lf 7449927751) (lf 3309935)) (node (lf 53328528744465) (lf 125908377215173) (lf 69826438324327) (lf 1867876))) (node (node (lf 22541666164741) (lf 26940786647049) (lf 46734747664404) (lf 140754468946156)) (node (lf 46732801155093) (lf 132503030800529) (lf 69825498701911) (lf 3309863)) (node (lf 7969822190145161576596) (lf 1423205656265465884) (lf 6912811049) (lf 116558702215196)) (node (lf 123708011454621) (lf 40136939708425) (lf 508967238280806448) (lf 125357748158536))) (node (node (lf 86321394720901) (lf 15771984035) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 117110136316053) (lf 32988906012708) (lf 1843297) (lf 3211591)) (node (lf 87971467526284) (lf 140200551833775) (lf 16040943843) (lf 125355600674856)) (node (lf 8338730055520019054755) (lf 181426532859980) (lf 1007699) (lf 139652339056726))) (node (node (lf 5435957257) (lf 7449600047) (lf 1008925627905638600) (lf 1157564759124213952)) (node (lf 47832447049751) (lf 531458844581478422) (lf 15772475619) (lf 3342675)) (node (lf 14966579355) (lf 141300197695649) (lf 16980484331) (lf 1490998)) (node (lf 11342749829) (lf 62128917192781) (lf 1040503) (lf 11342749829)))) (node (node (node (lf 4630814725) (lf 127005338443943) (lf 5839167571) (lf 8523833451)) (node (lf 10403111059) (lf 16174686383) (lf 6510256157) (lf 3178773)) (node (lf 17593863946248) (lf 101716973658265) (lf 1108016365720846534) (lf 3219847)) (node (lf 87046200935750735069642768) (lf 125908377182341) (lf 140203907735787) (lf 2080894))) (node (node (lf 40134926082057) (lf 92919941079177) (lf 118761551708308) (lf 2089087)) (node (lf 83418980732527781374738436) (lf 3557187619) (lf 12913153249393756520478) (lf 3260721)) (node (lf 87421711769747) (lf 35738356211743) (lf 6778593321) (lf 126454307012636)) (node (lf 123708011454609) (lf 110514274869385) (lf 141303419347153) (lf 139651399532616))) (node (node (lf 112710479093893) (lf 15906201741) (lf 9076798002144061472918) (lf 141304359002353)) (node (lf 117110136283269) (lf 101716973625493) (lf 1153045214564909264) (lf 3162443)) (node (lf 2080595991) (lf 1144019320927797406) (lf 1941613) (lf 139649252048936)) (node (lf 29139809902597) (lf 15705260236) (lf 2056439) (lf 138553498501216))) (node (node (lf 10805715085) (lf 11745452199) (lf 1794139) (lf 3195139)) (node (lf 100615582834835) (lf 105015642742935) (lf 6778806309) (lf 3277149)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 139104396091597) (lf 117659958689846)) (node (lf 125905424130181) (lf 62128917192721) (lf 8523800679) (lf 125905424130181)))) (node (node (node (lf 13221568645) (lf 127005875364007) (lf 12470404365078758055954) (lf 16980599003)) (node (lf 46730922074131) (lf 12953460905) (lf 8389304397) (lf 3277079)) (node (lf 88520954929289) (lf 833265998702641304) (lf 1108016365720617126) (lf 125354526933016)) (node (lf 106113677910169) (lf 1630279) (lf 140203773485287) (lf 123158187999296))) (node (node (lf 110511187370117) (lf 6789194545579406164104) (lf 1761367) (lf 572024230805094462)) (node (lf 99516339626131) (lf 12282405043) (lf 123710025195679) (lf 3326269)) (node (lf 119857371898002) (lf 69823216672815) (lf 598057) (lf 98967321215016)) (node (lf 2617548835) (lf 119311039013001) (lf 1085498367919390896) (lf 131955623329876))) (node (node (lf 148437157003280) (lf 1062946280492531852) (lf 119311441764505) (lf 141304358904001)) (node (lf 7822230220957683957892) (lf 99517749035156) (lf 9445746397715736690848) (lf 3293515)) (node (lf 6375858207) (lf 35738289143856) (lf 68727060930637) (lf 109963242962996)) (node (lf 10773348921001831055364) (lf 893005) (lf 2056419) (lf 138553766936676))) (node (node (lf 14026940553) (lf 16040452263) (lf 16846151899) (lf 3293443)) (node (lf 100615985488019) (lf 9076653869361651925142) (lf 486444291670442020) (lf 3318163)) (node (lf 53328528793625) (lf 55531042054213) (lf 16980484325) (lf 131953610063926)) (node (lf 125906229436549) (lf 132506252353741) (lf 7986798647) (lf 125906229436549))))) (node (node (node (node (lf 1335429) (lf 56628540137507) (lf 132505178546321) (lf 16577781975)) (node (lf 1204243) (lf 62126769446959) (lf 6510305365) (lf 3227913)) (node (lf 963870386419851410) (lf 101717107974313) (lf 1062975421309026468) (lf 3211631)) (node (lf 53328528777233) (lf 117111747322053) (lf 69826572574827) (lf 1736788))) (node (node (lf 13221798021) (lf 26940786663461) (lf 14430134419) (lf 68727664902204)) (node (lf 46731190542357) (lf 16174686353) (lf 12839492371139302883356) (lf 3227941)) (node (lf 119309428072601) (lf 68723839311901) (lf 925799) (lf 1277980)) (node (lf 123705863938201) (lf 15436677319) (lf 1974385) (lf 116561655005256))) (node (node (lf 756688309946753156) (lf 828759099802157192) (lf 531476438915268630) (lf 140204578693311)) (node (lf 117108525703317) (lf 1482805) (lf 122610245099679) (lf 3227973)) (node (lf 87971467575444) (lf 140200686117047) (lf 7449960547) (lf 116559507521576)) (node (lf 12013838499) (lf 972891882211819656) (lf 974931) (lf 126458199326806))) (node (node (lf 1187857) (lf 4228259887) (lf 123709622493337) (lf 141303419248833)) (node (lf 47830836387863) (lf 531458844581576742) (lf 15504023779) (lf 3195219)) (node (lf 14966595743) (lf 141300197744825) (lf 16175177963) (lf 131953475846196)) (node (lf 15369281699) (lf 13758931085) (lf 1728691) (lf 138554572243056)))) (node (node (node (lf 4630585349) (lf 100616656707747) (lf 1080978823225868432) (lf 8523849851)) (node (lf 10134659219) (lf 11216124826914795094032) (lf 8389353501) (lf 3260687)) (node (lf 144128933447761928) (lf 101717107875993) (lf 61029808365639) (lf 3342703)) (node (lf 53330676293657) (lf 117111478853765) (lf 69826438291503) (lf 1884262))) (node (node (lf 40133852209157) (lf 3288670245) (lf 119311307530437) (lf 17181942010)) (node (lf 29139004465157) (lf 132504104607889) (lf 53332690001951) (lf 3326247)) (node (lf 7969822186296669536392) (lf 1423205656064065564) (lf 925797) (lf 117658213859356)) (node (lf 106113677861009) (lf 44535120437257) (lf 141303419363565) (lf 126457259802696))) (node (node (lf 10537279629) (lf 128654538793122) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (lf 99516339626117) (lf 32988906012692) (lf 6510338081) (lf 3227975)) (node (lf 2214846487) (lf 140200551833759) (lf 16040943787) (lf 126455112319016)) (node (lf 1351717) (lf 1794253) (lf 1007667) (lf 125359358771296))) (node (node (lf 3288604689) (lf 11879702695) (lf 977398781112287384) (lf 1157564758318907584)) (node (lf 10256632915856673923090) (lf 105015777091751) (lf 15504007331) (lf 3178845)) (node (lf 12819095703) (lf 869299194036617376) (lf 139104396091621) (lf 105565330604086)) (node (lf 15369314469) (lf 53331750395921) (lf 974951) (lf 15369314469)))) (node (node (node (lf 9463472261) (lf 127005875314855) (lf 5704933395) (lf 8523833435)) (node (lf 7748434236364146507923) (lf 106114751783081) (lf 8389402701) (lf 3326229)) (node (lf 17593863929864) (lf 106115288604825) (lf 1108016365720846502) (lf 92369177608216)) (node (lf 88521357631641) (lf 1026937276964864197) (lf 140203907735783) (lf 109964048269376))) (node (node (lf 9740205152083120300036) (lf 97318121824393) (lf 972894631594852500) (lf 69827243663423)) (node (lf 86321931657363) (lf 3557187603) (lf 12913288357932669026334) (lf 3195197)) (node (lf 120407194837147) (lf 69823350956087) (lf 925769) (lf 131951865233436)) (node (lf 8265006124671624773776) (lf 114912455614601) (lf 141303419117745) (lf 117661971955796))) (node (node (lf 13758603405) (lf 15906152589) (lf 9076798001593970114710) (lf 141304359002337)) (node (lf 6641530511650192507012) (lf 101167217918116) (lf 1013431976446263456) (lf 3195211)) (node (lf 6375596059) (lf 1581121) (lf 68727060930667) (lf 100067638165556)) (node (lf 55528894308389) (lf 1679437) (lf 2023651) (lf 139653010145376))) (node (node (lf 14026940557) (lf 12819226795) (lf 778331) (lf 3227907)) (node (lf 118207768879251) (lf 135802505322663) (lf 59930162520101) (lf 3211615)) (node (lf 1318945) (lf 9445602264933327044768) (lf 16980517101) (lf 123157516910646)) (node (lf 12148056197) (lf 12396716465226405969936) (lf 8523800663) (lf 12148056197)))) (node (node (node (lf 10000375941) (lf 819750800968704162) (lf 14430150867) (lf 17114816747)) (node (lf 29139004465171) (lf 11879653521) (lf 8389304349) (lf 3326231)) (node (lf 119307817394327) (lf 864792845495894168) (lf 9076870067985174806694) (lf 138548666662936)) (node (lf 123705863954585) (lf 56630687899719) (lf 140203773452463) (lf 125357211287616))) (node (node (lf 110512261111941) (lf 828759099802173604) (lf 47834326425623) (lf 572024230804963390)) (node (lf 117108525670547) (lf 12148170915) (lf 140202833862871) (lf 3244351)) (node (lf 1286173) (lf 69823216672799) (lf 1925227) (lf 100066832859176)) (node (lf 3422855203) (lf 972891882211819716) (lf 9445818464107209818288) (lf 138552693194836))) (node (node (lf 1302673) (lf 129754184630412) (lf 123709622509769) (lf 141304358772929)) (node (lf 1237015) (lf 101167217803412) (lf 1153045214162190496) (lf 3342667)) (node (lf 3468267126628559306774) (lf 35738289143840) (lf 68726792429645) (lf 116560312827956)) (node (lf 11342749859) (lf 14027432133) (lf 2056403) (lf 139653278580836))) (node (node (lf 11879587985) (lf 16040583343) (lf 14967070875) (lf 3326211)) (node (lf 118209782145171) (lf 9076626847213796245654) (lf 130307497435301) (lf 3342687)) (node (lf 53330676293663) (lf 46734143692805) (lf 15906676941) (lf 138550679928886)) (node (lf 1368103) (lf 123709085556881) (lf 7986667575) (lf 1368103))))))
set_option maxRecDepth 524288 in
private def p2480233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64c350c6890e261a8222ac57303de1422227c44f0bb211524dcc607074611521dbc3b70a3126de2f9876c8d1f1c2c34749b5815a1c62472c59711ca25ea3c0c5ed0f0126ce1598204936317c42f98774935f1e2c3ca89ad895a1e224d5c2b305cd26a61948726934f15e42df49a58662260c3ca49a38b2e17024d0c5950ace16fa4cfc0b11009267619482ce9337075c168499985fa0bec07c889c932f084c17d49958a4e14dc3d749238bda248a4c9c34506860192411c8230a7a14a43a7482390461d12434c2a910d126461a6834f00c9263e07d81308ca30104042464f8ca217543274445882a1112480c03f120126362e482ce9317139c4bd498981be12a42284987882a247a4c2c043048912ae20c84ab0881260e307863e9303013c0d1814c92ff1c4c33880028d8f1c44363497d808a0912343c7110d0d25ee30085970a2925e630084ef0bd121ae185886a92ef114c22a8425099525d621c843b083e11c24b9c31105bd25c619287a48dbf1b7c1e6496f814a0b3a4b6c2b305d525ae20f845b086921b617f82fd04f621b24b4c2f9046a0b6a4b3c4370bce0b724b2c5e30a3d258e198830292c3029408b495f815a045a4aec0c3016e002a4adc0450789256607280e11015255e0eb87de9083083c420495581d217fc174495385460a4c032495181d20442345c68b00b9253e06982d8929b024409e494b8872026416749478bbe251a4a4c5df0866049421c494789be0f7c219494582da04f24a1c3f700ba1b8438986889283160448b493f842e0bea49ec18906c524ee004824e92730c443fd493783e60c4416b493583f20b72499c1f905ad24c607f82fe8f0317cc3c046d98db20f32497c0fb08a505a60c78110812b02540b4492d81f60bf2495c33105f524a601a8116924f18643ca4925834a0532491c5ef0fc924860e782d0923f02b4216491d815a0b4248dc11d04790abe45685df055d246610782fa8deb0e4c28346db8dea19ee1e6867b0db5245e02b8260922b177c1c3845b0865244e13a81c9049d05a60b4813c9223037c088490f91ee07d412185030a0a0f9400e8398904b067c412490d81f60bfa485c4e70c0e0e8c28d42058bfa0812484c5f70c1e22ca483c0ad05a524160d782a9062e0dda360c05d06821a3c38586c09207156c313490183ea090a47fc16700fe019234ac003016a19c4389869491fb07ec0f3800a91f7108421c48f989ce21ea47bc1f5072a141247ac5650b7123ce2c984ed0a2912e625c8425089923c607c806491df05dc1af429985320192476c57303de140a475c56309d21402474c0cb086d239e01e838f078923962ee864a8dab0dec42f42af870e10ca14dc2af05360192339c6730daa0f32104c0fb0746114a103c589095a1902075c2e905ce03ac10482071015238e38a867491c3183c31348df8c6618bc2b28575115523761d188850bc6146a46dc06b00d20d8246cc16d08fe132a46bc4150885235616786438ba210b2320c6430b8a1902469c5c90b9e18fa468c59b0532170245fc29d117d233e2c6863a919b0e3428048cb8c160bf2464c3a308ad231e36b83cc918b181417e48c3897e180c32648c1858620c245fc1df047922f606388bb883e10d245cc69f079a1a0634086de916f12543c348b590061db2459c4ad0c7d22c616b80bd0fe922be1fc84de915b186c455c61d07a922a60d388a7880611ac26f48a58cae21fa451c34906960192450c2450386091a44fc20f05fd2276109806491370a840f782469133078c121489789ce140244ac32305a5224e0f282dc912307e4447c57d0a0522360f282d691170cdc31e488983d60a841234887842e090a368c69d0e161b42442c3a30c0e114a441c00b0176108c21b48818a26194a43fc6190c5d21f6188829d03d6091a43dc38d0a0908360ef8291041a090243cc20f05860bfa43bc3470c0a192a435c21310d60d0c43ac5db060121ce0058871841e0b0c17c486f84e221b60b2806490d70d0c17c4869852e0192433c1e3001521960f082d690c7108421a48618bc613ac425843690bf1054216485d8ae60a9420186670b85216e301845090b3030442448578582215605c82d890a715f4316485183de0902427c469017604ba426c5e10c61212e05d800a9093108c04b484788d606cc098484585561702421c05d079a1a2c38a86d690830bec17f816f020920fe2f1842f0a0920f620f845290770b0406082d89073139c28b4837858220d615f800a906706041b14831858a002a1a8c16b06a120be20f844c905b1554313482b817620a62118434904f0f941cc482583620192411c52b0f5d2086155819d06ed1a0e02e80370d121c4c341469380ba1a04349481f833a06bc032481d8392088a0d0c1a1036a0192102c20505cd206e2b981f90a0520660eb82cc902f10542e9481584c2097c0e2824e9027063c1af4811818a0b62407c40909b520360c4835e9017000c02e86750e2a1a2a33cc0030cf219da404c5770c59201e2128456900b0acc167480385660b42400c003079a19dc38886d88fff102415685c08ffb0c5c1bc46b180ba0a3c34487130d611fee0f582d68ff3187c31083d48fef06ac0cd80648feb07840f8800a8fe7085c12247f181da12bc19a84430ba20ba23f7c38d08651fb63f687d90a4e1f6a3f6c52f0a461f823f5c1e10015) (ReplayFast.packedGroup 6 0x27ee2be863093f312b40794123824603ca4fbc6890d161b1433a8417085a0f6c1c249f582a2054c31f49f38b1618f24f8c345053527be1c485008ad3186c2b4863093db0de41b9834512a527ae1ce85850a29278e25880f28dc30ce419d867c8ce70fdc33986e093bb037c08949db890e124436f48b38bee22ca2c0c67d0d9e0e822b6c5810ada0f524ddc05d0e1a16424d2c2c1017a0b621f6c3ed10852666228842507a9256e0a68149017a04f24a6c5e30899239e145836091c718bc319861b0c3a23762c083d4904f14144138502918f18042ce8514917f177c21a48a7850e155c421423983fe0bac06f812b047204b2449c98306be0d740a98477096a01bc37fc6930dfd223615986eb059e037c4dd486f853e0a440324847853a0c5c1b7471589d217a2389c2b5056e19e2388c3e508711c2e313848f0942184436c46fd8bbe10da378c5e708711bb639081d70e651bae15982e88a3314642eb851c8d8725fc33c86a50db2157c0ee45ff8ace0f52140c5ff050119fe361867e8d7b1b0c35e469f8d861a7a34bc6c30d2d0f3637e83cc80bb1bf402e40038dfa000a364c70b0d911076388841c8d4f1c44353469b8e221a6a367c7110d9d1a3638a868c8dd31c5446346758e2a19d2373c7150de11ade38a86b68d131c4c344441d8dd2107236ec6ed08391a46375841c8d1b1b9c20e43cd8dba0f3202ec69100b91a26344805c8cfb1a3402e40038cfa000a33fc67f000503ae2fd80ea90430c3c4cc47f18bfe1fc240ec60711b91c0618b88208d1f11a44734677857e224a2dac2bf111909d613a881c8127024c1e94377868e19741bb45838f1e14a43c243d3893e1c9a1dac60707461452140c41501d2110a126c3a312b505d6347805c8247000c471869881b717b43ca409381261e0c163842b0246036c1b7830b0d0205d4272424b856e0ad40ea867881b70d0c1a28993009e05240a6809101b604f4003802307a6160a0bac66706ea0d144c9804f101e05240a6847f1299056e056898c81271db434084cd02461e0c1638093063a0de41b7865f0662056a049c68102461e0c2da878306ea197c3ca86670f22048c21582c70e3202b440181cf0cee015c027805302ea16142c4878f012602b440181cf0d5e0836273850281271c64056880300a6013c0e7842b058e095429b87850402019435789d3097a024a100c215050105d630785f3085618ec25485370a4e14bc3c2878f0f1a024c1ea89d304b60804125824d028e0194005808f02e9024e2738719041a051c06d8093011e121438085d500ca141410a8241076a146a106c139026e002c032820d042200ac485811301d21e2233ac675000519de0a4814d04c20964048854b01b6001c00c824f04ea09022dac42b058e16d4451834b0692013c0a4814d012204f406d83d3000e07b42c145b5866213340adc7950c1e17cc31e82b302b6260c17382e90e3202b44aa80e10cee200a2c1c24f04b10d9e01c823c82471e0c3118123061a0de41b78331068e0d0c1a28993009e26040a480b7018604f41e783d30906120440a800b11820d9c333858309d616d449187950f221e3c30785890c7916d630485e886cf1e0c091830d06de264c027834302920d144c080b7027a0f4c40a834706f2188c33485b50ae619444f041238f06048c1ba836f062e1a0433384e484030d9c1008064902f14e43a04701897a05d20adc33f05d2056c4c144e593ca1d021dbc5330a721f6a1b3c137026a0f5400588fd049a096a100c24b04920f5409c800a82471e0c34089db1146048c4f188a713ba014c02b878106620424215876d0f2a1d043c882b30c1e0b9c1748205134a18f40ff820101be1e3c254815b0b0a161c1b388030166028445f800309e619fc33a86c30e2a1c0434c84e5102e03c21b3c1cf03ae096c3c6827709ce01940b5814710de0d9c4f5846b108e0edc26b49eb89ce0e6428348a78cce229c4f4c74113cf14f43c249e382461d044f189e58a721e424f1c57313c31d044efc5330f191a06249878a8247276c451831706f2124c3c586670d02048c04c814702d60d5413b825b03de22fe3c886af8a5e1e32091c9db11460c5c1bc84930f16199c340862313be014c02b878106622784032817302d6051c05b81230d5e002c0ff88be93c309dc12d81cf11691a0631189df00ae095c3408099028e05ac1aa827b047d1a063c083310d0201940b9816b028e048c11e81ff0d5f26ac3b64123808a048c20784d68d0308943c0833104c61db43ca87910566200c173860f0c7a06f42c38589091a127410583cd0d021aba4efc149029a27740b5809106aa04f413b83cf07a6096447e858293bb052412f816b04ee0d524edc06100be013c4c08355029202dc09e847f09261e2c32f886f86f2049426c407f80fe21ba4ecc4eb039922062ee85168daf03fc17e46718006077433887130d491aae44083028cef09ac0de848d093a12d437c86f70e221c5433b86ab0dae000c1e681d50b1a082a4ebc2a7052a01924eac24d0399274e2bf856b07a91c1e1e685910dae1c5438346b588d6100c26b46a38d6a1c2c35149d18c16040417e49cf8bc20bea4e6c0f501b9272e07d844e9393011409949c7815a0b3a4e2c0ad0221270e0eb87da938315cc28449bf863a0de24dec4eb0a0d1a86350805c93770264095419380ba)) (q (ReplayFast.packedGroup 6 0x73203ac0750f0608043a0852b0a661e3c3c684e715d5080603a8783064e1c9c5398aed03d60a845328307062a1db438c82010f1a148c129878e84eb183c445425383d6094c10882bf04820b7401580990226045c06f80e9031e1e243c5845f1039094e0f58a0705ba20dc2a5803f042a0902100c3270e4e29cc5758a5d159901d657682750f1a148c299878f0e820aac1ab807515de1e2c10083eb07f6101c1dd879504a61e2430383a3076a14642f184ed042a0f5403284c7089a115c22d83bd02c61e1c43e80930eb10eee300865d0ff2228c32542538c1e12b42d2817709a108061558aef0f1617042de865d0f2a290c307878709361c9c1dd8789135e22cc19885a506da06640d4806504020854129823e8b4b22cc198836f108e0c2c38c8add0ed90eee1da845b09de2a9203ac2ab06ae16142c985990b2e1e54307863b0c7a12a419883bb0b4a199c2d789af102a181c1d1807506de0c443ac80930f0e116c417407586da01d4032819902c626a422b87590bce1fea2d2c4a90b860dd42bc81a107aa1e2c4d784930c0e0e8c212844d08b61e1a1ddc4a90b2e16642c985b107f6100c203837507aa26bc03281630c0e0e8c403427595da21743c7852b0e820aac2b981ef04ea270412d854f04f21694127865d0392170c1dd885084eb0aac2b981ef0b7a270412d83bb0482226c185827490bb139c42e85730f162334578c4930f0d2bbe33384030b812bb63c285830a6214dc29e878d0f221d04476c4e711d92bae40d8a7295d306943fe4ae78a6e14141c8878481cf0e8c0734ae5897e196c324406d8b2e180432481730c9501a6036806909a125be159896e95c70e7c2204ae185660b3256ec0e915b92b7e15085ba95bb17e4221844714c217441ce858505d607fc56dc51115b314643c74ad785662552453c28d0aba229a56ac39f088d2b4e37b84b695a32afc1674acf839e1412566c5e5140e0b722fec5fd01d20e7c2224acb813a02ac33a4ac9891a210a563c3370bf226aa113c2b3044e0d72562c62707ba2b0e24486d8844f0b9c11382cc95830a240c88362957f026421a4abd85a60b3455dc0a90e252ae6345867d0cea1c4c04d82ce9537264c54d4ab78ab21b6255ac1cf05a52ace04c82d295630ce419d8842955b155c5564aaf850e229c4218aad8c22189a552c49b0e4e2a9421d843515570e3c554c4230015092e169824b059d2a9e00c80230485152e0f6805304c209642a5824e954b02fc068800a9547107c3f74aa1811203ba255c3a109552a7e0fb800a925f178c2eb892e953b0b0c304821b06052a6e4a98370953318c42ee850287e30fc4268417186fa1e32081c453089a05c40478102952f0c8c1af4a958192002a549c44f08a625dc2f3817313a12a2630a8a889523075c3c64a8f882a1102546c08d01dd2a2e20f84329513185c4214a8794161a2a542c4ed0bd100760658437003a04ba1fac38f11d10fb61fa83ec8d970e1433f86ca9507032c4254a81818229fe06a800a90830afc183884094fb139c28d4a7b8bce10d227fc43909fe18c253cc395001529de19a8a7582fe0d7a539c3250eb129c613d827d0c95269e0ec82d0855b17e44d34299855a0a624d3c2b3066e0ba2051c6cf0db100b601680a3022d23c62e7863c88030c344c982fb05fa087447840e78c1603ec41e40e381ce038c40542a7854e10044d34a6f871a29ac2824a6d897e20ba535c5e3086d29a63078a67866e17e431f4a65864a0c9c3ac8727146a298e0fb81e5001628fe5038a3e94c317dc256863a93d717dc22089eb0c75297e13e821e94bb13ac40d4a5b830224a252cc1f905bd295e502872494ab03fc213888494a702f416e4a2d851620ca117ca2d0a6614f429585390f0e1c643c687850f1e1e445108759015a294c3ca84930f1608bc42e8782845f0c9451982d3059e075411787130dc20d72529c6810806196c2cb8a190b7212ec2b8856307a910a621482c10bd12946198864e949f1e344858784949b09a43834a4b8f621f2448587e09493165430f864889c71b642718678945312fc5144a47854a024a4f9c6e9142227cc4214a458cbe1e2a521c6670d012906142833906b928fe16082d8947b196c3c54a3b801628e6029814c946f1824277821b0a2d28d616b82df05820afc502470583a219d21e6c561079a1c12519c2891463062c1b14a2f8fb61f3c32d87de8db71b6c25148c5868e2312499ca070e610c1618282bd126528b6512874094570cc41af4a2988be1362513c4250bd1232630388c8944b029c3c949f186f227c41b94a23831619f2510c4e71035029e3c380a711c518ae2b7862a943f0ff426d4a1d8aea0f52344c5770d11286e2f888d69433100c26d4a17851628560c78362942717cc3ab49e5924e18ba053c0a70f06198c4f24a11867e0cf43454a019402002a507c7130db128361c483d49413056408840a78e32282404c80a70e4e053429c87910aee18c430d861d00ae0f52505c6b7065d282629c87910cc21e2c0c789290f0a14cc295878d0f1e22ae2b7856909ce27bc45586308ddf1254393403180621bba503c0bd140b033c0054a0384d218f2500c2c105b91bee16e82df057a0c7a377c18b022d1a262be87da896b00b408b43db87b610b2252c4770d1205d437786fb096a217c1ed84a493ff07e43e749fd8fbe) (q (ReplayFast.packedGroup 6 0x2d2e02b825e96930e543784b4783d20b725a2c1eb12e52d0e029826084db18fc136863a8ac7158c2814b4183ca002a09ec16b02792cfe08a8117011203ca55ec32515792cf60eb870b03ae0c942e782cc95772b34470855f0912210a385c32505a60b3455d8b1c8cf307540e88678843f180428c85150bba13bc43b870b043d2cee18682fc8d431a840ca4b3983ca2a7a59bc8d3040929c653883028bff15e42ff4b358bc61402535ca6b0a012c9e18b8041025127ce2fc89f28413182c1044afb883e2bea557c28d155d2c6e2fb8b1a878707d41e1490f8bc62c9a420c00910812406480890e8413118c10448518af22142472c60111c90d9e14f8366962f181458b4ae58c062b92529c2c114a527be27389ee9263182c4984b218c162c82463c56f112d13b627688c693fb0c944fe87e8904f175c4134b33819207c416d4b3180f2012a597c38d086d1c1616782cd015e1c122d6c3df081d132e0b9847b099501c6038806f0b5910462eb850287870e441e184110a112cb610b860914f92bfe1548afe86cf07b41b34b2b817e002a594c99313a20192577caef0092090a593c433086a0094047800a964b001c00c8aa7004a091c282826f09ce088a591c4ef0422145a590c42701fe115a58fc3f309a12c765668ac4963712b445985cd088105be17f816f05f52c66307863a820b0b140824b13872a2c4a58bc213069a0bea58ac23f0036091248cc2c312312c4e47b80d10bc610e21e1c03f07220f0a588c5f50672163c31e4b0f807e2c360fa824688230f842084b0b8016219615f886496130e8c1e24b07886a2c16060800a96070b144c9806501fa0bf2580c045048d2bfe021824695fb063c4944afb88b210d257cc4bb0c42193257bc2c304360bfa57ac12d003204c2579c2c300152bbe11f807b04852bae19483230f4524c6162893090cf07d4433487585160d7217cc87505f1147630383a30a3909de13b827b0399289e3108603144d2b9e160831310a92b761c78966959b18442ac86268d231b6434886150ba52ade1228aa5842e1e3a54cc5df084229de2b68630821f027c3c9810f04b21e0a536c52f0f21290e108878e89c713842714301862e0aa414b899300ca03e41804a3f81ea213a41ec0fb0c16117441e488d835e264a385c6011119027e1948a6d03a6076452182cf013e19e451f870a94870ca42e78713148529b619482d3059a027c05785cf056a19e4521c627147f123c2508ab6939b173c31344018c121002455c32911c122362cf83490c95043e08788258a461e3a087c10f0f0e02c419188250e82075c1694825821e1e1c0588323104a1c640c082cf05620acc1af876d0662085c3048911060520964478045021e1e1c0588323027e0b1c24a878b08d60b3c15882b311561db418782170c120bfc55389cc821f223c1918a3f039e075c0e981d90e82148c3c7810f0e3211a40228a43110e1db415982cf0132027c33c88250f160624443876d14ee0d7c1b18331066e0ccc14187950cfa09043008067051a085411c80650f22059c2cb88bf0ca5209651f81d303b20c8c0e781d70e82148c3c7888f021e1c6402288870eda290c234882511de2232443c30f110d293e1d18a6c821f029419182cf147e075c3a085230f1e0c8c0c0835f06c60a0c19880a5039e0ac4159876d042e1824181824101be00ac0874825808a119454c876d061e2a9411e829110de20945274aa5861e084c1078825150604ca54cc04506460acc19a833706660b3c3ca8099013e19e433e818506c60a0c14687910806196c12088d1104a08e252ec0cb0015293e18780f90261290e23485f10be61e24073876c82c704cc0b1812e91570acc455876d061e085c122807f026528fe4478323059a0b4c15882b3014a1db438c85330a4614bc3a0878f0f220c3c10b80450c120bfc12280f90531261e5598434926f00ec00548ab85620acc3b682170c120c3c17d48a386fa2352447c5310f09222e3c8887d8f16217633088de903b027c16745b183a619e22ccc7950c3215d632a862e87f715d431842538352094a1dac59309da0ed21dec59309da145a03ac0750bd617bc2f885f30bda1e3c3c4876d0f2a08043c88597077a139c3c685310a661e143a083a3042e14621dec3b50a2e1e1410b853d0e81080629c8201042e1d0203ac0750f260ef42d8878d0a5e14c429185330e821e442bb878f0f0a1e4431986310caa1784306861d0c361e541ea83fb103a0a8402b85bd0b322052428c2a1122d2076393832305421d642de81eb05ae1614183863d100f0cdc3b645b180ea1e4c2d7c54b0e8214e4295853d0f221e3c45587848a9716bc3c885270a961e3a2d7c56f03de2a621dec0750f261e0c2d78741077a1e3c29382508b5f14e412843bd80ea1e4c1de85a58f1a152e0f784c789ce223a1dec78304b21e4a1ddca350fea078451f42598a5e09463c8824f8cc6238a100c5370a5e293a03ac0750f220804297878d0a4e1e3c57685390e821e0c0f788f90f0e0a74273820d15ce14142b5837b04a20854108824f04b20eec3ac8837126d0eee3c189a90126013c129c19900c909460f788f90f0e0a74428823f1216011418887890e32261c3ac42018a5e1e34293878f09ce14e43a08aed064e29cc39381f915ce140c5328837060e0c5416e876d0e32281c129821104a2) (ReplayFast.packedGroup 6 0x36c525861f0c42177c2ee8afa96b7187c3108bbd0bba25c42b9850095f72ef41ea843901a202fc37a800a95471f4424d8734949717bc3c780db0be614e43b6801b12ae1e4210fc01b043e0eda4bac099177a25d24abc65d0b2e21da47ac59d10ed237e1c688c7173a1f223edcb9700151e0627585e88c570e4c2bf8508843f19741d18597043d14d62cb8ae48037006c3a042a7883e2e9200dc7830b92006c1538325138d0a9e4ab85390be217bc3c085eb17660a9c46f84bf0c5614d43ed86190c92165c5c4462b97661e44315853d0f6518ae30c862a91bf2d9c5c542a78f02255c29c8bb30be617c42f782a711be255c22f8781097e23d450ec40309a923d6163801b0a7202b44e18b8c91bf2ecc46f87e315f61f9a46fc45f097e186446188df07561f843be8a4b05ea26e2153cbb30be217bc2f587cb0f8e1f2430c8597080623d43248b5b0976287200dc9570f02042429c8aa3064a006c5e18bc5097e196c19285f30bde293c3dd87730b2e2b94327861f0c42264415383d4978b17c42f785c916ce2f025e1c5f10f921ef4527c41f08b22e9200dc3250be217bc2f58a4f0cb6100c00d84bf08be135200dc5eb0bde17c4527865b0b92006c5e0c8190f89293e3e487bd149e1f82551c5390be617c42f789570f0204242f58bb3154621fc3df87cb0fba2e5620f84591729293e2328a4e95472ecc5518b67097e21fc3df877f0fc61f9c20f845909ce165c42d864f05ea145a5b3c3a50f8e262c3e44aa39766006c5518b670f752a8e22f8aa280371edc3e4846500352ece32b865b0fcd011e32b862e80370e3420183c9077e006c5ce83a8803723e44d1801b008d2d6e2cb85b892af255c3c54b3d864a0b3a4abc9570f022cf43cc874316b6124c3d14b5b815a18644fd899b0f3d2cf63a0895717662d6c59e87dd123a1efa5adcbb30be217bc4ab87810b922edc5ad89c70f762d9c29e87a697671e044fe8bb2977f17bc3dd8bb9923a1f625d9c9570f0e02b44cd878c96cf1edc3de8afb8746262a4abc9570e81261e38585b11639255e3c1895715f617244c387d50f9e0c9440c49878b8a17240c78987176e2ee44c680a916ce00d41b18289050a0d7c1668bb302292d9e5b387ac9773172440c87dc930f2edc4c3497b92f60eda4c3c5f10b8a261c5dc8bbb883e116c5d24bb996ce1f124c3c5f10fba1f2c0eb841f08b6261a4abcafb0f161e043c185ef031e2ee44ab853d0f5d255e0c78bb90be2139c4ab8bb7083e17cc2f5853d0f66126c5dd85e9144e187c4c6809908722ef61c983d497771dc439582c3058a002c1ca80d108712ee62f885ef17722e743e34bb989e6139c4668bb7176a0d8c1458b86976f0c943c94bb58b8a139c41688cc95f71d043c089fd0c3215d41db49fd8c3227ea4b8c53d0a721ec24abc3a50f52262c29d87c88faf14cc3e2478182120b1c19085ed0b921e943aa89fd0bda1f5c2f887cd083e11643c0897117491e062f685f10f9a116420f89230f0217ac57d8b970132249c46085e9171a139c4ab49fd8f8202b44fe8971059d27f62f68927015a17244cd89fd059d2bf61c383d48faf17b43eb8afd0a7a1ed25d9c1d102b22ae257ec5ed0be21f34491845b0f8202b44cd87df138b139c56747d78bda1e943eb818f0be21f344e287b5006a2bf44af809911761f024e2c5ed0f4a1f5c0c785f10f9a248c3c085eb07462a4c06f8bb3138a1f025d9c5ed0be21f3420f87ef0fbe2e560eb8b9489932644326864b09922ec62cd8064967b124c59e4ba38b922e8a29ac7530f6614d43ee415b82b61e9a59ec747167a1ee25d7c15902292eb60ae83f09757099c55c4ba1839e2e825d4c5c512052d6e2d384cd16b52e9e30f83d4974b17245684b5b96b61d4c249874696b717245d18a1716b52e8e4e387be974315542814b9f85160d8a5a7c555169d2e7620f8b909737139c2b988cc871700fc1c58b0896ab2d543bf4b998e7e1de448e877295d72364228472995d61ce4192872892e325c43f44169815a05a25cbc433004a10d2577c4e710ce2404577447d88fa17a25cac5c9086a2e4e04c82d086db0db41b582fc9723116c3f7499b8b92266a5c7c91d0fb92e362e482d0923b075c2e4891c97171ea429a87c497131f6429a87ae8fb71f6c29a87b0970f1a242b987e6970b0e3421d43d987b21342567c5c70b9202b448f82d106f62b3a5c1c37d123d0a361468a3097030644146836296ff0a7404948a78912229a405c1bd10152df6029814a96f71a7c4ed4017828a005c0254b79895a235a565c0cd16c102be05782d2894b2b2c2524b7781420b3a5bac225045d2dce33c86d896e307a40fe8aa892c3032416f4183830625825b7c2bd06120b6a5b0c2bd16c124b6305892c96db0cdc406c32310192dae039884296d31c4c1664b6783ae1c2a5b2c94d0a3d2d8e0668b6186120b625afc1910d252d0e0f68b4296bb0224175471d8f7202b438e4b5b8f7a124c3e94b5981661c4a176c0c505bd0b9617685c905c90466141835c80f7182410d8a9d02320bea023c07b008d26264c4863e96af183431e4b55864a1dba4e1c75113861d9a5a9c32511c11bd60f3857f0de92d461c780d1086d213642682dc969f17143134b4d86460d8c1af82d3059a0a2437080af815e1c4a531c06b022d295e09f89a514c60b7c16b82bf14ad)))) (q (q (ReplayFast.packedGroup 6 0x193c2f0861f034104162f985eb003601b406d80350212041432f84bf02b61db2082c65f0bd604144d841a1962e2ca42d081a105520dda082c217068e0c2c0ad82f905f6130c082415b842e0d1c18589cf0c9901b62e486ed00da17bc1f0806d006a248c0c184bf0bd6116441783a702b6196c50e415b80da00d449185ef114a1f8c0ad87d90dda2ea43f0415b80da17bc01a8923030612fc37685c90bd6056c1f0c9c70f75056e22c841f105e2e441d3406d8dda1724036815b0be6271c3b9415b80da1bb401a8a4f136101b637687df0dfa01b400d8217006a17ac1f084bf10a617142cb85c902b6271c3de415b8a6e056a2e2c5eb006a0f842e488390ffe2e8c38e85c50b920b3c48180ad0f791c76084871d059d0f862f887d080db1bf43ef86ed0036085c01a87770be217143e583e10f8a01b41d289030f92165c28c406d8be20f843e2806d0b2e2ea43e4406d8be20f843e285eb0a2e17745d487c90cb601b23ffc88115c901b6201806d0ffe234403247df8fbe1bf2429c45f0746253428d47d18b921f423efc8a500691f464e387b68dfb17b437685c90dfa17b42f887cd0eef293c01a46fd938e1f02376c253006a19162f687950b8f195c4f245758f06154619187268a3b125439240358bde00d43c743b38c32094e5db878280731e6419287be806b17cc3b6803500721e1c1d980db1322006c10b804304a500e62f9876d171200d43c383b30bd6006c10b83a30a361794181810101fe13bc06d851d0b3e002c032803904a70a7c12943b38b8e271448f81710f09094e056801b0b9224841204035806a094a0c1c5ef0be21f1a01ac5f3171200d406d81830ed90e2e2e285c9059a08be5d086268307006c08485eb042e0d1c1c5830b12620bec57785e112ae0ffa081c217162a230201ac7830206188c2f985f10bde036c00d85c50bd608bc3bd87d103061f1c20f83b3074e00d404c80a9013615d43ec8b130c8a002c10782c309d6078c0e685050bd2289c2a88bbc8c8b107c2f582c51642131421c8bbd0c3e1c521d9c5f10bde1f1c01a809912d508be08185f30036171411783b30eee00d4054809b0aea23b43bc4575864a261a1d9c0db045e165c00d83b3020617ac10b838b0a2e14642f284e70aea1eac29887ce8aeb107c19285eb031e2e941af844b12c508be08183250be6171411787770efa063c4818779176a1dc41b1849709122abc5d6835e845f036c1d981030bd6006c1c5832507fe006c10b841f0bd6139c53e822f0a2e178430f86210c8a26345de83030132112c37e438b842e107c22d8a550746113428d84ed098a13bc005838b07a90ece08183250be2036c00d85c50bd626c410b83e10f8a240c3e480350b2e026428c8517074a178c21a83b308710f862f58bb5074a29f2081c1030f0508be27388f707c1040e081801b01b617cc2f785eb0eda1e3c10b85970a2e17742ba8792820717bc5c4822f02061f845dd899487c323042f441038be604242f583e10efa040c29b87708207107c22d83a3020610d21f0c3e107fe006c10b841f0bd6116c1d188850a3613bc48743e18036085c06d81090bd6139c48588f70a2e23042ce898d144e25d2117c5ef0f1e1e2c06d8b89045e17cc20f801b0bd60f841ffc7910a6e14bc3d643e189ce2edc47b86190bd223043b6422f831e107c22d8253157e08ba129c5ef0f1d08be20f845b1222221201ac3251319006e3a0801b006a1f7c32f83ff045e0d1c1a485f3136212fc0d084d908b22e62117c01b006a1f7c1ff8253045e02b43c3422f8212006c01a83ff0fbe17bc129865f07c212fc327899b045e1f621f0c5f10f8a24743db42538cbe17ac57c83e1097e230c327861f04a60f521f0c5f10bde197c2f58af913621f1c3e2885307aa266c052872f035a0f841d2853911ca1f22129c5df097e197c22c82530dda167c0d048538c3e23d23efc3ff006a17b43ef88530bda0ffc3ef891d0f81214e2f685f1172a1f321ffc0350036036c32f8a4b0c3e1884429864706960d241ea806503420ffc26d4853803600d406d865f171212fc3278a4b0c42187c2f7810910a61e3c117c59f045d214e22c8bbd151508be0d0822e8ddb113426a83f9074d1966212848487c31194457425388b2251a10fc3e107be225a01ac5c9006a02b4129821f09262674398421f843e2a8c2f780350cb22ee432c8035015a21dc3768659843e006c42987d50cb221fa429c03504a6214c2f789a9892a1cd2429c9c50069094e01a8681006a087c12988530c322e3a429c03504a6214c2158bbe90a7094c01a80ad10a621de4cd87dc90a7094c376c21f0036196401a80ad0be617c42f5899b0f8a1de41a388770c9a167426288dd0c65094e01a82530bba2b3a129c21f0be6006c42982530dda1dfc3d989570a761f9a429c5ef0dda1f8a129c21f006a10ac2f985f100360424376877f0f96242c10e825314491bb632c8852843f00d405685ed043e266c3ef421f806a271449140358f0e036c52586190bde172410f8183006a2bec4d486ed09361e2a376c6ed05992bee06d8a4b154718643c9418395461f8a01ac0db1496187c3108bbd043e186401a89a9176a2d6a01ac5f10faa1f2c39c8183005600d43d9845b1611087e2f78afb043e14cc3ec421f95f6036c10f8b8b8a7a14cc3d6421f843e2e262f8878895f7) (ReplayFast.packedGroup 6 0x231e3778786915f06241af88a58aea1d6244fc125002e118c1d3838b024e049451d41fd80a6002a0f4c1e903fa002a44cc7cb16f21efa00bc0171132046c5b04899861211245b0888181722a5214fc0df143505be15e8810824318f4320860f095a1f2a00bc783002e04843ac857502dd04863ac8017024205be14f82170c1205bc1d28a7d10ff223c3c6482f895a085c30488b30c760cc42c282fb0bca145a14fc30f042e18240228887048a073c14182cd06ba0ac4495416f861e085c30480fb126221dc17f844906620ac41af82cf02ee02640adc9370251048600b815b02de1e1c23483a50d56238c090866e82df0c3c10b8609085611b40228887048a07b4148829f118205bc032415b861e085c07d893110ee112400581ed018600ec0ad823c8dcf1f5405786e704da19f2382c187163d1b9e3ea85cf0b9a0b3c38284430d322a82253c08d0d321a74373817504da183c30b84a683a3174420d82cf059a07540e88694802f1e0c00b878a8fd31fa41b1835f103b0a2437047e982f2061433e40af8cf202ba3eac2b7103910be30a89ba802f142c1708109002e0eac2318469085e1dac39e87610ebe12b420a86fd14360e8436686d30d9e1a7c368871d02fe064401a8a410b011c761ec84870dd11b4630a8a611166151c19d8a8d0ba510be00b842f0f2a11a43c387ab08c60eac28582e102121c743a484ad0dfa286c1d086d101191eae19d8a74811b2a84077808d059d1c7623183ab0a1629043d5836306be0a2419d871c8f5705fc0c8871d8b021e2437ec4ad151d10be00b879508d21e1c23183ab0a160b840848789135e105450d844107421b3436986cf0d3e00d41ec84870dd2185453088b30a8e0cec2e982b701dd00d620a817f06b22a84459848707b6185436c4017802e00d421786ed8ed2126c391442f8e5210bc39d849b0fd110be09e842f0ea6126c390442f8a162904217849b03122e7c5a681cf03ae1f745c3820c885f1cb4395873908ba183c5a9872f14c2122424b85410a761c1a09ec49509261ce2057c0af059900d600b87590dde1d042a887870e4e06245cf810f0f221e34463842f0069005e09e80170d56142c3ca878708ba1e4c30788e10912125c3c289af163215043a0853b0ad1005e09e8787018e1bb410e86090bc218742278017012a051a376c12700ab0874063814d0c36187402a8949177a0f9c1cd465f97161d0209ec42b08da03ec09e8125016e030c00584498c122bda09ec13d10950d1e39e83250ea504f632f8127085611b407d8347153a1124004c0090c3a04f40a34449858613bc23686090bd211240b643478cbe049c215846d01f6182437682c5084e0d1c04b813907aa015c0a646ed8cbe049c10e800b00ab187430d83d500aa053232fc65f10951aae53982530ed1197e215846d01f6005c322c5e1043b08742bb86308bd7231c2b78399004e083210ec66f0c5d005e304844f05fe0bf4094821d06a6017c0b5801682430c3c10b86090a36179417f816f02421c722e4c747092a1c822b4c26d0e0e18ea227c11f089d13fe061800a89db049c227c1a310d90e2e21380ff012e23645904367858a109c07f8aeb012d0d1e30d8a84806b231c2b78431041a13fc2b4803482db13bc32f416792ee113c0b6816702890826427812f0196230406dc89f0015006e2f7878f0be61db443f80db0bd62e2407d820900360c3c10b893105fe0b0c00583671321007607d845d003a002a153c5e5042e2404460401b80361d02104c87f1712006c07d88770e81006e4db80db00360d1c43f85f10bd61e2407d8b3b0bc221fc2f8801b01b60d1c3c485eb01f62cec2f3820912ae25c2012c0250a09006e00d82a717120e2c230871887172e24153887f08c60e2c29e87aa87170a9c1c5887f171211741d9c84b0f0d0e2e44c87d504a62e24153887f08c62e2c06d83b313f50a9e3c182a710fe17cc2e4864504a613b41c580db0dfa12fc11282c701f6216c2ef85350dda14e44e144ed8bd617cc06d887f0c8a0a9c37e82530d5613b429e877089db0e8c27684b913a513b625f83a3097211342768a0d16691aae2f580db0dfa12fc07d885b089e179c2ef85350d560cc440cc8750f211bf62f885c90f960c945e083250dfa073c5a7820c8c8b1914153cb89054e21fc2f9876d1716036c1d1892f12f51f562e48a9105990e2e40c8778854f0a9c273882f113222041c587d491032264425c4930f2520be06d83b313f6094a323c6550f210a9e43f80db0be617c42f582a70f361dbc3238798854f22043c3887f114a0a9a323c41f105e139c07d8451118217a43238435153a212a452c8bd0aa1220606d85f10bde1edc44088a516ce237c5da87ca914b17c406d888111321f2c5da853b0f5122664fe80da91030ecc19289fb0f9521fe00d871883070c3c10b818311820bfa43bc30f042e0be2429c8c1105f0e5447447ff842e0c023f9c217060209123efc39503f6141a3e8c621098a19223bbc333050e0d7238ec2990fe5020e04185ba8dfb0c94376c5c90599197e10d851a8b8b264441043e1841e22621bbc1f5009a00a20d0c061036d060e01d830f042e0be417f8103154e056e03f8128820b00ec57a812f00fe008c11e406d8a82293201ac61d1779006e2f5801b006a01b42f785f301b6197c08281830ef612fc1a3830b0c9a)) (q (ReplayFast.packedGroup 6 0x2342e48167018e032c05d88c1001601ec0e8c8af0e4d01ee198807b0f1d059e07d808d0132172400488c7018602dc005878f153a0cc43ac86e70c7e12a44dc848a811b1d045b0808d027e062445283630f562904144875900f219f2046c2e102121c9c0b38759011a1aac3c987ab1096125c4d7878903a22b042538442811b059c3ac85c9001204243d280358f0e0b843c78609006a1eac5208ac1135e1e240ba88d70d3a023201ac7870f1e26bc3c488d70dfa10541b383ab07421b3436986cf0d3e00d4263c6d10e390d9e20a865f09ce025430689ea82cf00240b3884b11761e1a0b3c009117a231c00480fb0b92182c1b3878f091622141d189b902ce132c0298a9d0015122e32f88fd098d04de33788e2815f04dc24540798faa02ba01ec60b01f62a4c03c812f007a0e9a1dfc38d077d113e191844e8f531254397403d807a230203cc60b01f604bc096807910d91e9645f821c8917126c3b4444f831212b41b187ab06be13441ec848b089d163630784ad092e12245888b190f561634421819106c61e7603984d08eab260c1af81890e711b9e2e7860d05a2075c339c9fb0f191916291878c8b9314ac3a045258e8214943c6400980121e521a9c1df10de08f20d0c20f061e077c11e829106a505960b281a106a50f0e005803b0b120a440f6821304790dde3fa82d6801300243c5401787220ddc1e18299161d002600b8009061e2d844328880802f005c3c145898076030c06d8129032e01922a9c2e10212106635585530f1e1d643c987ab11c22c6404683dd0912163445c429f853e1d943d7873503120c8c1b187ab06be1c141f883390d610a7e0ad829f0886111c2e68419039618fc31d8b1103120c8c19d858d06c613441ec8b6a853f1ea4397818906461c143d5835f06720a7a2b6c9af0aa71e3c03fc78515aa1e2200bc07f002e11a43c3444f867201cc54488cf10850e2e3e382f78a521ea214fc3d90e5e2a24349848b0c76163436f415b8a521d7200bc0170b05036e02081a3025101fe0ad80db08c604f412184ad053e01fa121c4930f9501fe2c48009008a0c3c1c582430252065c0d1858f05ee01fc1224243808a0c3c4ae820f04850e2e1878879089d036e004830f085611b430580fb10f2056c00b83a70d56036c1c58493092a154c39c438b858a0e2a06dc0fb061e036c3c9849b0e4d056e0ad856d08c6037c4d68a1b0f1115b613d856c8487077c121456d82b600242b686ef0b130b0c1628009008a0c3c2c484ff025116260048045061e068c0cb85890b1f227417c458985e60d4c13882448adb011418782ff041e1bbc227c44f12ba04a20adc01700121bbc215846d01f60c3c0ad80db816e030c579860b01b5056e215846d074e056a2a9c00b061e00ec09481770346065c032821314560be20adc0fb0c16056c2f382c50586115c00588d916f9056e07d860b061e0bfc227838b041e056a276c4cf06bd002600484af86120af41edc2d90172032413bc5b50015046e24987e28013005c084800902361d6c3d287430f3a1e843d1849b04a6124c3cc845d08d21e6c13b87968237046c3c5420786ba0d7c14486a08237002400b811b027a081c0fec72d09361efa08dc01702361d94295873c8237002400b82e10212046c3aa874f068e1d4c3d5860f09261d1c22e84690e921d142568a61073e16342238ac50d36023208dc017023614ac3f2411b802e002408d884b027e0b84084820703f909de25681d115c507f63dd87bf0f6e00e430784ad03a21eac53084970912110c2c681c98dd21a64046411b88ba1e1c425800980121e0a04ac6310c5e15bc33740098f16002407d80df002e025408d876b0eaa1f943e6873b064612543ea893d0f820a2414284690f6a02bc1cf867d095e111a08dc095001203ec06f801702361d3c3a485c9095a11a456a87448237002407d80df002e046c1708017001203ec04a88c708d207f40e4411b8eca1d84256844714360e7c3af84690eb90256004811f023608740a3861d01290026004878a84af0c8c3ea80af14821fa2004c7950c8a002400b88c7040f11a441141fd895a07f419d81090e4e0c8c49e82890dcd07f625688b31636190430a86170a7203bc0c481cb8e6a0e7c39541c98ec21cbc09bc18906461f5449e835f015e207202ac415095a081c45986410c2a185c2c781fd01dd012e39784950f6d002600480c708d2260413d84ed029a014c0258055025103be1b083d9028a0a141cf8706801300243a0846d0756005c170810904ee0cc419d89af0f121e1c50d827b09da0c0c17e812501de05344c081470432070c0e481cb00ae019409b856d07aa18cc12d861b04ad09ee2ea821c81df04240928127029a051c02980570016021c09c83d501de14fc5bd42778f1212b445986410f1e1e1c2e686150c2e16242c78a1b028a07f60bf8191151205d41ed869d154105161b083d909a20a2433940098c8a182c00482ff002e0bf413d82210396118c1d3835302e6115c2ef82768013005c23183a708ba182c09281270012179c16282c308ae231c46c81fd0289002622e88c7113e049c092801708c60e9c305855300120c0c0e582768aa7177c46842778bd2109453b42578cde16cc2a940098c160534004825704ee0d4c0b5814684ef09dc2f188d188ae23640a3425784ae18c244fc45d113e) (q (ReplayFast.packedGroup 6 0x1462077c787028a012c4d683370c7e2cdc46986410c2a185c173820313b6124407741458e82012c01a852b066e279c0bf878f09520e8c0a289b882ff0cdc469864105ce0ba42c2878f03fe037c30383a312ca22120a2c0df0c0e0b9417481ff0b9e234c31e84a90b0a2d92077c707028a239a025c0090ed900d63c58783009611a422e8035001205fc077873f0e921d1425683370312299c2e782e70fe20d8438283d904ca2a22077c00900961174234803502fe1db40c48789095a0cdc4738a670b9a185430b844101de19020bfc7250e421cbc3958337095a14b40e5404b8f161e0c0258740828b05fc5af404b806a068419b80090212012c21e84ad08da0eac0cb872d03120cdc4738a670c2a185c0a2404b806a012c45b84630a7a1caa0fec33703a10686004851d0ee500d63c58783006a117400481a103fa081639f87490ea612b453441fd8eda07f425683370a56072e3f888b31636234c32086150c2e072c17341fd88ba1e220e5c539036f080c0ad819101dd068e24b84430f56129a0d0c009006a11743b68789095a08743068a66804300841cd403d864a089a01ac78b0e821e0c0048807007a00d406282d905be01560fb8836806b002401a876f0eb61e644d980550756118c09e879a80ab14f43cb4035801200d428580550756118c0d087730ebe1edc2568a670a72185430b89ab0fe20514101819102b5068623183ab0a1604f43c44055806a11b430380090eda2e2c29e875d03fa139c4d581ff00aa19bc2f5851707f616145ab40558afa18ca01ac0090212208c1d58463006a065c02a87ba832f015409e4035806a1f1a01ec03d0f15059628d85150386297a01ec03d0f0502be037879c807b1d0401e850b00120424057843d095a11b41d58165066e0cec19c8773082a235c37e83a10b021b3436981910d3e131a0b2c0af087a11b401e80090756142c09e8773095a299c2e785cd05ce110432081ff073a161428c413d8dfa22cc1d086150c2e1b3424886e8815f002418c80af024e049451c8836815f002418c80af0279056e533842f0c8104f63eb84631715046e0fb82dc815f049449a403d801200f425680af0e9e1e843dd877b066e299c29c85cf0c2a185c248864105ce080c38340af8f06002401e8109015d01ee256873f0e8e0cdc03d40af895a201c02a873f0e8e01ee53385cf05ce1bf4288864080ab12b44598b1b11a61734102844300aa1dca01ec78f006b208c231852b0e91005e00881bd0d2900263ca80350012005c15e830f10aa00ec1878b0a8073033416d8b330fd500260048035061e005c01c82bd06ed00e605c80f5025d005e3c58783002e00d40048039039600f43c481650dd900f601e8609061e090c06f844f0f1100f618780af007a037c227403d842e182418783988073005c01a8009007a00e403d84ad023601142a9411b80f612b437687290eaa0ce419d813d061e089408d80df01f20a7c22183ab0ba217341678a61013204cc0bb81b706c613441ec80670b56250a08dc30f025e032c05d87290eaa0cc4439407b8f96126c39740398012056c2ec8163002e00f401a82e1021202bc2568039008a106201cc017007a02bc256811b01be00e450d875e807312b403d8a1b113200e42c6411b806a0c3c004811b026221c40cb81a082b7005c01e80350012056c12180df034601142b641a3848603e407a80c7061e04cc0d1806504260d4c148823d03da002a121c0c7061e04bc09680db00762304436415b82b61d7c249876882b702bc03d852903fa01140ad80df11320c942c641fd8f66124c3d3411b92ba04ba057c2430f6d00f601a830f0012182c07d803d015e046c43c83a7008a0d9c09ec13d03f9005e00b878286cf213c52e415b861e0d9c0ad444f895a110c2e6882e87c3219c4434165895a002401a830f042e15d441785cf0b9a0b3c221809901be05940964017801200d400b81cb042e18241878789095a20bc2e6844301be0e6643b887905fe041441841cb842e182418780fb126221dc43c81050015046e187803d016e046a00bc27b002d059e1cf878482c7031c21a40178eb2005c0e5816302ce043c39a41678f12113c3934163806a0c3c0e580fb0b06011400b887902c6148c0b3416582ca0be20e5c0350b060114187800906ce046c046830f008a0d9c3c484ad0f0e286c06f815b90f213fc09740c9821e1c9a00bc0350012005c064815b0752072c3b187d90e66113c3e241cb808a0c3c1f083c7078a0e4400588c101ea04c4040886c82b70114187800901f621e40ad873302c612543dc416381f6107c427801c82b70c3c02280fb02620594187804501f604c417e82f90bce2304109845111fe2c3a064c035061e00241d380af0f12056c064878c82b7056c3b240c9844a0c3c46380c90bce214a064c4ad053e037c17e8331163620340e54017806a002406480170f19046e18780fb007a21e427f4017861e01141b383e10016046c06183a902c6005a1b3c0f5016e04ba08dc95d0079032606487d90a521eb2064c035061e0024046857d019219bc31940c983de226c42889c100760e62057c0fb152500d601a878a811b031c3d240358f061d040468035017203241848276806b023401a80af10961c9c063878680f7046c3dd403580f602342e481090eb200d406382570e4d059e4d487ba80f7) (ReplayFast.packedGroup 6 0xeee30187d082db18240b6402187ce00821d7c2b7059d0806100878e85db04040324185830a0d8a156c181152d081e156835f100a081c57041cb83961e4a0e4c6390a82072446b427b8c1e18f404a84cd04f60d74134889284f7183c4c1863d06ba0d7c259827a83971e441d7832505da0ebc19283bb015a0b3c2e8849d120e10b4556801503950eee19b83af09ca1db41988b530ab6149c38c878f0f1a0c3c153828a875f0ebc03a82ec875f139424f88070eb21c9c1d6c30707750e6606f844485db183c176863c87030d5c355837781d61c9a176c2ed0c4d0d9e3c6830703e628d2148c757062a0a4209ac1350c7d0d4e5198ac8865f182c486432d818a04b2135c17b04d5054e0a986a0863305ec51142ed8b520d7214fc0150e25081e0a7804a826b29041af8153040d03f607e8135012d0a460f582ed093e1c92145c609127d09ee03782690d6109ae0c5868a812b02543c542578a8e1c1a121c77f060e1d4a04ac63506ae10ac04a423185ae0b644d280231681050e0a18260815702ac25a42278ae6170a105c42701fe114204ac0951095081613c881482eb0af4183886512660b6204ac0950f15027615e830705b10256102809511c619bc2d384950342063c19c833b0c4605a404e8175041601ac08b80990aee21340f58740841706840c7807506c505d60ba86b10d760cbc1b1409d813a01d4560409d8342063c0b484950c46025419d833902ea1aec1978363013a08c408b409d8342063c0b484950c46025419d833902ea1aec197836305161b8434d8337013a082c26884ad01e608c408a420b8d261b94248853d07ed04de15e83070ff502563778137040a02540d0818f027e05a41af818f06c2124411285a7041618fc31e84b104d21ac446d8117013208742f0821183d60b72105c623044d02562d381a1031e08140b4820b06be0d8424382430e8a124404a84a9096212b43a4825711b6084408a821d0e9a037c2ef852311921d3a12bc5a7027e188c1138a030d61090e0d0818f0416121c1b0835f0b4e04fc0b48009075611cc2488095095212c4256874906c2188c113821d04f618f42ef826908a21ac406f88db0229025624886410c7e09a430686150e0e0254291874c844f185430b832f0d7a1b7a105c1a1031e04fc311816910260d841428289092214f410584b1150d084604a85dd1035082e2d3862309a20fdc50586e2840b05a43ac42038d720cb20b4c1690f0501a6034811483fb1c4c20e85d283a300ac12041cb859e123450741b789d2140a0d1c4930e3d065e15b8b7682d31e2c03a81690f0d05fe035800d157105a624881a1031e257c40989c7120e05a41b18337045a05fc0cb41a180121c620cbc5d1056a0adc48f800f0cea25fc34c86c5070a0ebc1d684d10dfa278a0c8c6150dd105fe2e882b5056e2e0c48f83810cea1a1434c803700b627e4034404b80221bac044804a82e32584005413d871a04f447c415b871a259c09ecb71086d032e0658860801300243ca404b86ba0d7c02589aa8243077c108824080970994037880a801300243c54035858202e416d40178cfe1b72004c783001200d401e8016807303344148038807b033418a812107b5005e3ac803d009600242158109002d00f609e804b001215d445e803c827b012c004845d0079005e19b82b3059e2b1c156880d15c2022400b403d8f1212b419b8ac7032e1fc458d864103221444135815b0a6e1602004c035001200f409e87730f321efc24d872d03420c94075875e827b212c01ec787007a1e0a050c1bd041500f601e80ed006900f63ac804b158e00f43c48337095a065c09e87f10dfa19040c8839f04d605fc0ad403d80960cdc050827b043a177c306803c814300d407680a10eb104f619b84ad027a1bf432088d30a220b9a075c0c5062a03ac090c2df03e220da075c315102102863c38783006a028423683ab00960cdc159854b0242200c0db80ea82430cdc1d582b3016603ae3c48197027a1fc40c880ea8143118c02580350a9604840db8785158e08940d180a1082e05c421641b783b21e320d1c1bd000614c435481dc824301d457040ed862a1fec0f58961106d023633b82df10762a7a01ac0350f1500f64c486ea806b1e0c00480ed006a00f4102407b864e0d7a01ec03d0a561e2419b8120807b1dfc3ba8807121100d6076807b006a012c01e8749011a1c840c48197895a0cdc53385cf0b9a185430b82e70fe2110432084d104d614440b1c3ed0b221c1c38783ef0d2500f602580ed007a01ec01a852b02c603343d24163866e1d84090c4ad039503b6004807b006a1db419b88bd083e07440668434807b01ec01a8009032e07f41028163066e14ac01e87cb095a299c37585cd0c2a185c0768539158e11040db812082c710ac0848b550efe058c3ba8ac10936104c25681a283fb002403d803503fa1cfc19b808d101a1c820fec03500f607f419b8203101a1c9a101c035011a01ea0fec00904ae023439241a18c1e0cdc2768a6682c71dfc24d81630e49065e03d8009006a22f40cb873f16da1c820cbc03500f6002445e8197058e07f20cbc2570e4905fe320863f0b161244544403d866e00f20a2c56511b901ee03d878281df099413488f105cd01ee02583370012051407787470e9212b403d8a670e9e04f42e783ab0c820b9c1d2858503fe))))) (q (q (q (ReplayFast.packedGroup 6 0xc0e0378794808f011c3c5424385ba154c16c400380ea000c12186470cae1e2c0c78b9f052311cc3a0424380de2792118c2430461000e0018792809b16541ea4003809a0c9405682cf0b9e0ad415b849d120e2354313801509f6000c4bf86a90d8a0e1429e81dc85130544504404d809a1d6208dc48d1001013603787950d0201342f0833102360a2429385390ac9046e144804d0bbe17841ab81090eda0ccc19a821706b20c9c5328727063e046c0f58a5305ba002c04c81bb0222045c06f80e90f1212fc42d845f0f0a00cc017895885131a041488791009a0cc4116c65b0bc2187c2ea87f905121e2424f8727045612a42618a1b01be0c0c489822c85131fe414483d285231e4402683310cb61db43fc849f0e4e0a243c48281095208aa144c65b097e08ae1fe822a845b15e44eb8b4a8457193c26d859b0fed08063fb880e809b01bc026879482871cc415e842b050608043a5828916ea02ac3e789ff028624d2100c731057a0c1c48c848b168603fc005404d8d0208b4198804d0456099c03a84cd0c0a0af4037842b02120a443c882010f120d8c0bb848d155a127437486f7096e286c06f82fd060e0a7e5ba87408403149c10042918856042432d8269118619343258af900be10243c484a90b2e165441982070f1e0f541b18727073e01440bb878516ea072c3a0404d845a1814198815102b2057424f8a1b0e4e1e2446184bf0cb6194c03a87910c0a0af45cf8741094e0c1c48c848b162e03fc17685a10fea002c1b185490a9e0134141825c845708b4302833100de0b84360806704d208ac3c8427b8c0a193425484c31436019406f8a7084d3196c326864b09862ec2116c68104d20cc43b68789093e08b439382810952196c326864f0c02166c3c785fd0f0a1fdc50c42698662230c32d822d8f2208b43b64217893a085a116c333066a08ae24e8075042f12345568aaf1462210a0e5c2990395081e2f88a8e8237033c08d40ab891a2b3424e8842812b298c1b1406f80de02543c9406f80ea17b4055835f02f605dc1ae806f02ae10ac084860f0c7a09a45ba86b08157025403a83390f26081c3ac80ad138e235405581c10631081e04a879300ea1274246849f0e4e201c19c833b0856042410380ab02ee062c5ba88430e822b341b34207812a1e4c40382bd00ea127419c833b0662026449a878d159a0d4c3a084a71049070614f8906815701d424e88e106c6045c03583390676055c35886e1015624a4116822b0d8e12344218acd0a8615144fb83850c86070204ac5ed0b1a02520e5c0430109072615f8210832b281c393416f82ae1e44075816f032a160a0b7c79302de07244f3416f82de1d020e4c5830bda1c640e581c90bda260c1af84a902ee1ad20e4c7190392201c25a87588393127c38c858301d617b4235860f02ae13cc246849d11c207244038789079a03ec30585550a7e150431d84a908a226641c48b34839317b419d833702de072c38c8583040e10542f6833b066e1c640ab80eb09e6160c1e681c90a8618ec2e984a90d6a05dc1b182890dc22d6412542078bda1c840e481a70c7612a435a416f8f26081c307849f044a055c2c184cd02dd081e2f681cb01d61c6419883370eda0c3c2b9889b040e00ec4604207861e07bc44d8411008220820cac56f0cc218ca0b7c5ed032904d618a856c81d71e1c3c681570b06162c09a82170a661c642c184b302de081c3a9873901d60f6a103c16f07021d020b7c16f0ea617b439c820701d61da20b7c4cd0c1e17b44c1863d02de0d7209ac217026a14cc38c81570b061df42e4872504f61694298877084f71dfc39f81570bda0d5c13d8b550521172624f877f02ae21743be4135826a16342c145c5816222522d5c1570f2104d610b8583099a171409a87dd0b5604d438c84b50ec504d62e28719042e160c26681350a6617243c9416f84d2054a09ac583099a05bc3b483db026917262f681570c1e0c940cac63d06ba0d7c134806f13ea0a3c35181948b8b1c642e2849f0fb9171608785c502df0c240b745c5893e1da22d5c325026b183c2f68157026a09ea10bc78702ae085c2c585828b4b1984454458d82ae162e42e87908b0717b431a83570012025438d42178f1a21fc38c8787100e17b40e585230a661e3c3a08217061e0a844be456d808a222225ac309096915963c784a70e81158e2a083cc8aa707ac18f407b830201ea2a5c5e309de13b2036c8e107ba11dc036452d804210e228ec5710a011466192851882d3006c0b44519957a19e404d824a8997132c21a451781a2053227fc021087513b65cb8b0689972e5c59544c989d2158a065c38d10f6032c537416d89ce0834280816d098f009c00544b58f26127c15e82310e4d05be38c84b302de1c9a259c49f0f25129e183828a89170c1c46543f78bda072a0abc5ed091503b61fb871901da1d020aac15702aa234c174448b902e169c0e584738a4e14bc2d2878e889f04dc3ac415386be0d74037815280970b2c025442f8c1210ba0c1c609030510de30285c487ef0d5c1fb442f86161fca1c0c327070100e618a8038803b107c00e441d8c0a132220cc1f51649105e30487fe849b118c12643fb803625b207ec2c501f90fd623483f487ef04fc45240e788b6039a1f7c1af164d0fb627586f487cf006c375420b8c16082a1edc3570d55) (ReplayFast.packedGroup 6 0x39c3c7444988921e3a20bc4170f1d145641c878e854f0a9c3c7410382061e3a289c8770f1d0936126878e885f10bc3c7418383061e3a27dcb9b0f1d13be577878e89cf29f43c744b994421e3a25ac8ed0f1d12ce44b878e876b0ed43c743bd877a1e3a253c98b0f1d1006200878e894b27bc3c7420d841a1e3a251ca370f1d122e285882288f3268c3c7446f91f21e3a22fc8850f1d085610a878e88a7144c3c7421b84361e3a212c59f0f1d10762ce878e8823164c3c7440f89de1e3a1f1c6010f1d0f5e303878e87a718243c742218a160882111c50b04450f2e28f878e8777146c3c743b98a2a1e3a1d7c50b0fd90eb62cb878e8753139c3c743a78a160ea21d1c50b074d053e0a7835e872f0f8c207438b86262962034c18d00d10e2605489a6811302242214385864605fa048c09104c10d9e02280fb06ce21ac40f438190c629da1adc28706b60fc4244815d1085047e40f811f10d5005605988d5002a0b4a1bec045062e091a1b3c463131d032e23480ca86b300ec5864353883e0d4622e843483fb006c0fe434f859e0ad4169818f0222045c1af836302b201ac0068baa82f30c9c0bc433585822162199ca7f05bd0c0e57385b502e32ce40b842fb86f20dcc1a2886885df21ec41142ed83122e7a172c30f01ea0b1406d843685af014c28b416f814a0ca44024003800605ba15cc8fb0872177c53b428593a626f20bfc181014a0ab4167836306760ce415a82d302fe045a13ec4a30796158206cc0d9157909ee3078b1d01b21c2a135c43508720ee42e1426981360eba08dc1970235099623c85d28413011422e830f0c1603ec10442638036109422684b9098a0022130c47f12890616081828a81ef109c07b845281e30bac173815901e105e63bb84a1030a0cd40bc4185955a123c2508843155e0612114c38d156a141a050c229014101b630785ed130618f41ae88e10b5201b212dc607083e17a415f84ec84632aac21d422d895a111a0bcc48f06ba0d7c0bc8aae8457009c16e41dd8842077210fc1e911f1085e2118a9e840303f400541dd8c4212120e3c1c3038e0bea0e0c1b1103e00220a8c151175d06de21083d482eb15ac0db4167858a1b5a0a1cbbd0a39046636c8613158903660ec85b0815704dc3a0406f87461e3a026c07500070c0c001818106cd007e159876c8007007c00188130f15007e03785c70f261a041c2801f0006013405580ad138e0d742e782b5056e0d7c48388d50c4e00540e084fb12fe1a940ee82850631013602680d9015a271c2e7890711aa189c0e784fb0aaa08343c640d98cb6000c06c84030232268a06cc00306be1d7432d842b021205dc06c846f074a1d844c5876306fa217c26c810b0952286a06cc5970cb612fc29a83bb143e2e9a026c04d0eb202b41d5849d138e173c15a82b7120e2354313801509f61b2a026c04d00060d7c1ae817b01b20d4c29487e081b3000c1af817b06ba050c3d840ab80060e043b3404d8eb210ac084804d087a11bc32d800306be05dc26c84a9040e059c3c7404d8716000c1af817b00060d7c0c5817706ba12fc32d85a7074e181440784db07fa00a413182ed08ae177c212804d15c900a633e85190d61007e132801f0e72000c08482e1057a08c42158268803f0994001810906b2007c1af81770156036401440ab80060d7c0bb8109015603662158b748157000c1af817b06ba03640ba865b015505d613e8143850e085a06cc1370e4102ae001835d05060d7c0bb80ab069e0b944c882b9097610244d083d48157000c1af8177045a181457c82bd04f6192c02f826b0099007e1ac8605000601bc084801f0f861cc401488750fa603641af835d146605ec1418285015628bc4ff857304c2013c4c8814281b31cc4001835f06ba28cc0bd8283050a02ac3e789ff0ae6098448b804f0ff21072014c1750e95007e15e800308560424014872f097e0d7c1ae817702f6062c14183530e6e196c09b8721050a02ac399857303f224d450f825b04c2007c02c807701b201844d0893a805300a432d800310320af4199874080531814001842b02120804115821f069a0d3c4c887f700520ae43fc40298c0a12fc324834d069e0af44c887f705720b5c1ea85a1084a196451389791452136c09c84e7001601dc03e8b39072e033c01442d7857a153c2a685e9084e2ce416b82dd05de073450242b9879e09aa13ec3ad0ea1087e001842b0212087c134c8ef16e9087e461861f0c1a12fc327860515f20af413485a10fee129c1ea875109b6240c10f874c84d30af4302827d05f60c1c3a0422b84d21f2443a8748840308ac1a682b904010b961a682018402264215cc4bf0f1109a6183809d10822694502422b8c0a2be4134864f04560132134c60515f2130c116864b04d216540d583d504d701444ad426586a20e143bf80e90006286c4aa82e506be0d7415c826502f6062c0c784a504d50e161a8800300de0d7c1ae848d02f6062c0c7876d01d20a0417284b704ca1bfa1c0c35f06ba05ec1a9436780060d7a1a8c00306a22a8c3fc88130f120f5c3c584bf06be0d74246817702f62abc3c8865b143d0d4600183570f261e241ac878b06be0d740bb817b06a61e4432d8ae506ce230c13f835086cf180c25f86490b2a287c32c83d486b3000c4094353893a12345574333813a0c1c45840038006)) (q (ReplayFast.packedGroup 6 0x11cc3c84163862e198c1558701120a147a038c24f0a1e142c229833d067e0cdc25685f302c629842e686170c2a11040c3819307421b3437483d907ba126403884dc83271c1429b84dc830f064c54441638a1617cc2298337067e0cf4287824f076e0a4425685910e1e1a4c0b184d1030e13720b1c70f0d261c24367816307e612aa1dbc453066e093c2f984ad0b0e18dc17185470ba6105428784dd08be200c0a082cc849f114c19b85330a721a2412780510c61093e29983b7049e1e7a0c9c3d90932064a28ec5410b21143e2858453095a17cc07482e30886111c17585cd073a07fc530858515b10b8e2e882e30885142e2938453066e09443c144df8b96143c53044dd8e821c643c187910e4e0aac3318ae888bf1d643a087870e320c54066883b08bd120e02284690265117e3a087830fea25ca229c4ad0be622cc32088d30b9a16141738441089b07fc1ce8ada815f12b4057442d866e012a0dac30b055606d40e28370836b07140da44038eae295c39243e18ae62b7a1efc00909810f2622985bc878f182c4c9899716510cce188826f907621943fa8332844709bc11143bd87f20f22184caa5077903f605c80f50611036e07a80b701b603f40324035862a00d21bfc18301ea0f821b6c64b0806264217fc59514920eec17f41ab835601921aec50107be16e2101c321040506d64c981b505f5097e0f58307154a0a8411f4205840a097a1a1c5ed13050bfe4eb85be85a30fe41e3425b87ba158a110c4210fdd080e1f1845e838f0f5c20f844c8387033433b40b1947a0a0c4eb835d07762942056c51d04b5014602887830162249c23e84dd014f002447140518c3a186c1ea854d08fa15f424180b100a2073c2ea85e10c66029c0bb80ad0386037c1b688b48387044438c40ad936a1e1a028c0b108fa120c11080510a9a089424185d50bc20c3405680fb01ea15f426f892700a21e2425689270bea15f4241860d0baa177431f8331038e131c28040b18a161d62056c30d05fe2cec1a181c280a3142c3ac857d115a12942a9847d0906073c2f0878709be0d5c311878500a20b44169842d092a0dfc389820280a302b40588719080201442a245538c3a186c1ea850b0eb211f424182218f0e007c0e782d1015a02c402b85448387070c110454f8a2e2a9449883a48a9b1d040f784828a8b026405889250e31150e29b87448a1707e424144df82fe18ca216c5d1085a1e1a058c78701621c9a26ec5ab0f0d120e2ee88ad0af6140a23ec61b0c3a2ef423e40d7827e035a23ec5dd0afa14020cec19d0a8911ee23d847c8903120424185e889b7013438c403583e600d226cc1b3025904f60b4813c88cf0ea4466444d80de1132040c46b0102119a26bc3f90b850f161e383c507be0f52232c4050366119226ac357148d0f3e1ab8b7e82870f3c0a141558bf205521f7c31707dd0676186819c89a717ec571422d8bee08b20e5c05f039503de23180f6835f06bc2854367861a0d9a17dc30b05f50abe0b482ae838301840e040098cc60022266c4cd0cd1130e266866c88db133423641b9899a06e2238c4cd08e11306266866e881b1334206440b899a102a25fc4dd0f1512f626b878a8977136c3c5446b89b21e2a233c4d50f15119626f878a836306c43c541b5836a1e2a0cdc19b0f15067e0cf878a836706cc3c5445988b21e2a230c4d30f151026230878a880b11ac3c5440388121e2a1fec4050f150fe6201878a87d313043c543bb89861e2a1adc4bd0f150c8625d878a85af12fc3c5427b87fa1e2a10ec3f90f15069e0d3878a835706ac3c541c58cce1e2a0d6c4670f1506860d6878a82ff19943c5416988ca1e2a004c6550cc200220a8c3d700de0eea091c1ef0419046631282cc80c7125c5614037864a2e042448497031e0d8c409834f02320d6c55780a90d0e00dc0a840098f061e2c0d0800900c61cec19180a5069d018e0048575034200240bf87268013048c3c98795038a05a43c5801b001206840c782c711c6087433785dd0bc2175430d861d0c520f5402b806305060a844eb85b30b6e0d8419083b907d20cc440389d1070e0e920e2c16911c6087433785dd0c3618741ea81430c89018e02b894104be20540e2806100c606e416b8b2b0299068600d81a08247006c00487190f161e0c0c7801b064a09a41b1881304ce01341a780a90a9a1e54307833706762d4c13d8489092e00a41e680af00d6150c2568115024603cc15a86990d1a174a2a6c78b0f061e540c7832506c6204c19d88a716a515261c6846910c1092e192819715c2123424e8aad16e502ce125867901662da21f7c81f0426246c43542e980ee01f412e89130481012e159801b15c20b3c02582e886130af4184886b07de207c4c9896902510a6e1c68a6f107e10e210fc3a90bd104f610f80c1027906762a4819d053503de03780f688bf0eb4324445b88b6117a2a5c40f07a60b0c2f4420984120e8c41e402b954a0f4c0818ab705fe00ac4ee45498a8a22341b84545861a27c229ac31706d221a40a7c0f905f1012e0a7804a8a3f08fc10a80648a170aa4328444d88b61132177c50b05dd096e12d878e830b06143c7421f843e1e3a28ec54b0f1d146e479878e82db05b43c7451996461e3a145c28b0f1d145e596878e827b04f43c7412182421e3a1f0c3e10f1d05960b2878e81cf) (q (ReplayFast.packedGroup 6 0xcc406d80b700fa03f400a88d3059d03f63af80030ed501f601d878901f20b1418789310426032405c8aa500fa010422e846301b618d400a8787023a1c8a01dc78901f6182c187887900161e2407d80fd01b60c3c01d8589020a040a01dc7890076010422e80f901b60c3c0848213069a09c411e81f501d61e52081c0db0f12040c07c411d892a03f2083c7890bce109c305830f01f621e4005832f0426162407e80f90662036c05b835f020b0624393404181f201043c4817701b6040e05b8a2a808303e43c480fb061e04c457a8045008223041978213154a041403240fd81f21e2430580fb061e102407e88c1065e084c552810310da0194083810582e60e8c4e54103808206c409840fd8f12102407c860b01f60c3c57a810503620bcc43640f98f12182c07d830f125a179c07c84091182114457a83e90362163a07cc78901f6144c104830f05f2084c305816710f203e40058589116e1cb207cc6ef0b12002a06dc0250f05032618780fb084e036c04b8b2102d611fc09d40b7861e182c07d8879016e03e4012875b061e182c07d8879004a03242ba40f9844a02ac187860b01f621e43ac8551019301f41e140b79102027200ac2c5002a10dc3ca407d858a0c3c19784270426036a00ac7850bde010407a8087061e089403e81c10252026405d80b70f821cec19185c5059e005445182b50ce101f60208087044a032404c80bb016e01f42a884f30f0e0b4c16782b5002a19c2064c0f5058a0c3c30282fd06620b94094855111dd01f605b80c90f190096012807d04760c3c08f811d01f101f603e830f029e21a4122407d804a0c3c1098233103e040c109881f0322058c17d80fd004a07bc109881f004a08cc1ab80930f2601f433183ae81fb0094011820f0eb203f4005414f868a053a0c8c7870322064c00581df0049064e07a80bb02c506460f6802482c70c3c435881f0251047e012830f046a01044c982f8820f01142028130804b009417d816307dd040e17a836e81f301040834025804a040c109881f061e03e40988041046e041e4c9836e81f3040c109881f061e03e417a886906dd040e1878535047a01044c98102804b047c1878247045a05fc0d68405038a102408f810700fa0c3c43482a90a6a0da407c8821046e04a40c985d703220094413419180fa06440cf81a5093e068a116c11f020e0c3c116825710d20aa429a80f9078e083c11b8129150611b212bc11f061e091e1b789930082091a116c30f045a0aac580422d86ce11a4022811f020e0c3c1be8869055214d41b480f91042083c09485d7045a1edc4ae87a8845b026403e8527075e1ef436a8504834b1f2429087c4834701f42f7830f073e149c222873701be21ac17e88710b12176406d800a833f1ec429087ac8327231426681ad0a521e9a083c30f020e0a7411e83ef05e60dba0c8c5270fcd041e2ed8107046e0c02083c04113260c3c081c3ef06dd01f620b830f085e0104081840080bf10ec2d6805f00fa04cc095882b06a60c34083418785121b020a8caa90995032e0d8819f00c902d60f780ca81470134215892700a203aa050c32312dd02262078a4302a101c620289c880d30fe42dc4055834a1c9a017c02f0be612b402a82b3021201a421580711632126c24b848900ea0222045c5730419022616682cf11c200442a086df0d2e02d4045808880e301c43c94069805e015415985f300e2114c19b8af10f461efc24a8739034a028c20a84ad040e0cc431a8491090e01a40c387e7014214f43a941878b4e14ec2668753062e0dca034c069074229840c886cc814700bc0388453066e2bc43d187bf092a1ce40d283310a4e14ac3f3875301430c5c14840698c6e028a017c0550be612b40508b190b0a00bc034871b01d20fec226844680d301c425681a2805f1c6401785f3095a028458c8453087a03a40c984430756104c2388434805f015405085f3095a2c64229809910061c64074802f037a0fea017c4ad0886106c0348193022628440178674814301542f9807108a60cf419f84ad087a1c7c074828100d20fec22184470f7e017420985cd0d5a29840c98511075611c421a8099100602840894055895a01540388207030e1e4a02ac2570eb201540388793052e0b8c38c80e9030e08b2171c7270f0e1e144a784690bce2d4441b4297895a114c19b80710eb201543c985f31632064c3c183130e31061e2f984ad1632114c171860f04ae1d6402a8337092e12240c3843f0147174c26f854701460e820c3c2eb0a220e8436686b7030e1ba20c9c4ad01d201a40c9844684af01c4127c49b0f25064e19e833f0a1a160202ac0710f26126c3938193049e253c02a8a34849f0eac21e846d03260a5c03884ad15e21efc1408a1b0e3e037c0d2832c83270a5c03884ad06260c4412b8193049e068e14081a284af14f4390424f8a7a1d1a0c9c3ab087a0a5c18984710326093c2d3807101a61e4c2f984ad08a60b8c31b833d0912125c21a841309a6095c2e9429788a60cdc3c1429185560dba127c071095a17cc58c8792832701c425681930a6e17cc58c87e6832718d403884cd0f22114c31b8587095a0fc40bb807108a60cfc19b83310f061e4c1b983130912125c38c818d13e5061e2a0832b0c4d058e14b881e80e3093c287850b08a60cdc1988071039e1d0438c878302c6) (ReplayFast.packedGroup 6 0x16e019852b014e00a4134818f09120d3c0548a151026099c02584f3157a2b8416686b30d7e173c15a828f0c4e19d402d806b04b61a641a08115050203ca019c04b014e00a41a787910ae6026424d8727009a1e1c08484fb096a022c1d484b3039e07ec0f384c7157a0b345548063056214fc0a88bbd08e204e41eb809701fe112c0b24029809a1e1c02580a7020a050c01481050066029c026804b0246028416681cf13a60252014c10500661c9c053804d04d2012c2798475021a06ec014853901420b3c16680a90ce1028655685cf0276189a014c04b020a00cc393810d09d601343c380a700522cf416985cf045d00ce05380a503020ab41b180a1006504360268787020a029c025810d02871e4401482d3039e14a4045410d827e11d4556810d0277157436d410d8842238431387950b9e0c840ee894b027229e2082c1050f09042e1908794820b029c0268787009605a43f78b850bc602641148b3d0aaa2732080c60b02020fa4228404b8f1a012c08581050f25042e3c6804b0f261e34025810b009a1e1c051887d055e0ffa085c3570f260f7c47141058c32028a050c0a7014206040528363051a0e141568287030d028e31885770145029e5db80a70f2216bc35740d989b61e1a023c0470f2902c61e88142814729b4339407395e201cc3c9407f814e1e42039c75900e61e443c380a30a5e19ca039c0090f0e028c4044049947a1e52014c0a50f22088413183a50052062c085804900e60884058878480e705ec00d804b064a013437c8319034601cc31385cd0c2612dc22182f680e71c0c37983dd04f90126192808b094e073c3ca8abd0dc201b2014c01b0f22088413183a5064a0d8c1af8267009204540358029067605743ca807f094d0126192835f02120d5c16387910442098c1b1826705060294393809902b204340148067146601cc2b980d906f60e540248105027607bc44d82410a060c6c109820f0bc60804032413b8e921d141cf83b0820b12d43a040d988aa1d02058c573157a073c04ac5290419012e02583250275012e0258b3d020a08ca025c325159a01342e789030c4e1e442aa855f00960b4c05286db08ea11dc04a87950a4628f41f183ad016216fc13d87f907aa05cc00f409580360c9431389030c760c940d1826901b21c24291851c80970c942e78627056a2b3413481d703b20b2406c86c308ea11dc025879503460d0c04a86e080970c942e786270aaa240c3c88a3d0a460f8c1d6804b016216fc13d83d4820b0c9400d813f009a0b34132860f0f2a14bc298852304621e4405881050f09099656686270abe13dc13286da82470c9430989030f1a189c2aa88170a4e048a124c2ab038a0922041c0830b71085e2f38216850b10d453d8216829b05343934147828e1c9a105c56b0fbd03fe07f841f090211ec04b84310415015e02b87268503183c530427190fa1eca131c09902bd095e24f8772849b1e1c0758782849306cc3fe42478e8601343a342458036284a069c0d30e4d04b607a812c83d30e340aa81e8820b0fe4082420384061e52037c463008a0ed41eb806f04c60f120d3c1a70e4d08f624d823b8876031e0638726846f0e44126423590c60f52044c3d7011108ce05287268433086412489d88323090c18f81908343068439342318a4614bc1d68790845b0afc3c040958632025202ec60f0bda068c19d8ab100ba11dc38685910c7508ae20f845a83370a740cd4089811203dc00540b3832e123424e8aad01661b620c9c1c50325089615285ba80570aac185802a8067099c4948117051200cc358422182d20fe41c683bf02aa2e7447583d5074e15c4252413b84d2036458e84970275008e2b989c10a0229ac011886081c70a840f7862b0ae6089c174840c805b00b4071404b864a165430f864b02e60cc4025876c82e319dc42b8170843f1bc410b843881ab03540fb8adc842f19dc10b82dc84130b0454f417f82fe238a0fac30704dd0276066809c82a713c44ea404182a6057402041ed88ba107c41587da83d3079c142413387ae03dc03780890d1e002a098c2d70f29023e098808f0265077e4e981de83c7178c1fa854883bf141c3ef81e71105072e301879483830c4c18140c18582030449a41b1857e2d1a0d5c7df11fa2aa416285e8832316d454040c9819206420d2c57106b9068e3078b11067201b20cfc1690fdd032e1fc80ca833707bc1be419387f211920c8c2a70515032e06584be83071d8c298875c82fb153c55284ee82e716541b6856705fd04be0cd81aa8107020c206412d825a2cc4097416b8bc6108c0f4850282cf177c30d861d15fa10e207ec1e301f9004e0be833f0025057e20f8459086905560b4822081cb06241af88db0282045a009c0e502aa12c40af400f8706004c007811681d7013407541638bbe0abc028852c829f10e4388822b073504ee30886130db104a615d8b5c823f014410f40c9954a032208ec1c509ad01e62508329091e01e455686d8820f00243164105947a11e2081c169046213b207ec4eb10f503e60d684d881b7101c0e540c986160d144c98869130902e62408484816f0a84580407d874a0f2a020c6e915a500ee022840505a100563c480fb0082118c00a83a3030500563c4804108ba00ec07c82c5061e24c410980c90172026455280fb0c16041c22b84a908c6)))) (q (q (ReplayFast.packedGroup 6 0x62c0c3836500ca045409e84a909a20fac09f830b0e8104fe0c3818b00ca04540828109027e0c7206dc2a5020a0dd40918741009e036c447412d832a0a8c0e1895281d30414152819480af1e34299810f0036058409681bb01d2041438c87870e82015442380c702e2048c02b840b009e06ba0ddc71900360c5c3a0412d8376021a074c0e9032a0a7438b408d81a60232074c19500aa04b2043c0870f25037e06f80e904561d82095c18b0255070e091818b06e506561b88379030e048a0b8c0c7090504a63788210816f070c3cb401b8036021e357819480371e4c3c18161003601343c380e5005204244f0849b02e1006e3c9878313c205843c686af07661c6424d879106ee1d6429885230542006c27c804b0eda0c3c0e887848037029c00d86270b9e0b340e780b68037029c00d842b0542012c0e781d903a6201434a80ff021a1464043812903fe24dc12040b78eda1e1418780b68393072450041d188d201145808a3f047a228426341c380de1e6a0cac5990f21049e18f85b5032a1bec104824281db126c0b0407d8bc6107c03e40ab8386033410b8285087211a401080ab029a082409380ec815703341428469042e02aa0ddc49302c106e614e81428123013c0eb8091029906ae24f8786828706841ba412f81fe03cc0978142829704e40d983130295068e1fe846483230a944df4189861a04c20b8c759026f04dc0b1c0d3048505863c689e102c2012453641618a5e1e4429181610ace15e41004161821a2b7a0a8c0e50321043e3c6810f0eb1053e445879281970a544eb813b0195052e1bc812d86e604b44a94145853a0c2c1b7407f835a031c03f4047924e011a0a0c313018a05c202bc057029904c64f6818b030e2a6a095c18700c9025e3c1878d0a66029c3a0842d012e1db2081c4e903ce06aa076c0c505bd0396016804d0f0e0afc160800b15022d243c686f1071e223a06ac3b902620e92061c05301860532003c007154e088c1ac40ad81320e741cc812a811308dc0444095814e0acc2f982cf013208e201fc4ff0299009e3c98027007d01fe0d1823a807f1d6404a807f06ae169c01f409580521c6403b878d021e06b401b85df033100de063838080631c64016c0290eb1009e3c9802d006200dc03b802701a602b406a862f042e10e421a8021012903562f085df029d02b63188633117e058c04ac4610299009e03b80d3012a1c6401386310bc2177c45f80ab85b210e409381a2804f01dc1ab80270bbe1084317814502f9009e0698439086a1c44010839b029a009c09382de812b063c084807701a60d5c1b08283043e00840a6814b02c206e403080950aee00fa04ac6310c36205201bc031005a1e4c03b80370f0a00f410b809503120d7c055871916c21db401783510f1102ae0c481411251025643e8435035a1c640c088e70f2100de1ff85a710fa06242f6835f06c202ac076876d01ca004c01b86b0807f05f44714031805a00c44f4403d819a054438c4031826e201a016c793005a19140188077026e00fc01e8718807f201c0c78361050609bc01f809915020b5408b8a4303a100fe0c78361050604242f68357007e072400582c1048500fe01f81f104820b740ff82b105ce1db2018c07701aa00c443e8791055e05a404a8099019a2a0438c886503020c1c3bc852700ee02b44a887c4812b05a404a40d582d2034c04ac10314f6078416e403190fa29b2016c793005a01dc1578169012a0d5c14280d515022a6441b81910a4a152a016c793012a1c6403b8357031e088425682190bda18340b3826d0e82026454080d3022200c40dd802c844301dc110861b0c3a0f5448a878884430d5c10cc8e30c6215dc0be409580ee11a4066867716c20354081800b0eda00bc32280950f11072e069828482a3026452d80d2826304c40e58150841f0c9c3c1420b83420de2091c12d02460192101c3f9038a2112100c1dd04060f520cec1c50339077607b80f307a9061618582ab0309075e02781488353013c0a641a3804205320ccc1ad018e10d2068c0d11551021605f80d10015010e02183fd009e0212031c063029904fe14c85c081bb04fc06e4059827e01620a4c1490e4d052e0a5872683170664393404f809e1c9a029c0530e4d030e061872681a3034439340cf819e1c9a0c3c1a90e4d02fe05f8726817b02f439340c5818a1c9a0bec635098105ee31a84cc82e718d426141658c6a0d520aec6350cd5056631a85a282a319243ca41438c961e5209ec64f0f2904ee1dd8794827329143ca412f883a1e52096c34b0f29048e1a48794823b10943ca41158b361e52086c3ad0f29041632e879481ff0f8c3ca40f78c421e52079c61f0f2903be16280fe806f0cf40774005800a00da075c01502f9032e20280ca81c70bbc29240c983ce0862054c30b01910296155811c81470a8411340a189d2082a04bc3d3061102561eb80f680ef03ac3c3406380ee0e5a001c0030f0d016e1d4813d00f9012e0538ae0802b005428b843d074900de05d812c806704bc3934029806600a43c94033809601343c3847d014500a6053802900662ab450b80368067029c0148269069e02a404c849b0e4e188c0268787009613cc08483570f2215cc019852b00b6073c33885090992140c0dd838d072a2ef42ee85e30016122c431813901c611c424284c50985) (q (ReplayFast.packedGroup 6 0x1ee20c800080ef23f4000400980120f32037c305000101ae38a800080cf15ac000405f8a0a000202ec57f0001013e1c98000807f140400040398a0e000201bc4eb000100d62b98000805f0e34000402b82a605641e5401780020f4c1d480b109f615cc1d287df02da230428d80bb01ea212424083d480270004054830b01d5003600680130ed21c7c0668016804f12e4000401380021d6400680270e3200ac25c8013035a1db400084b903961e0c0bc879080271d04009820f0f060bb43c8402b800207e406683a911ee0c5401a883505b5009e3ac800d00021c64066838a804306cc0d680c7028e20ac130805f097900360068792803703dc08584210171003600687590036007400084b90042009c107878303022e7c3c84027821205443a14021800207e407f83a911ee18ac0ba83d501ee1084214822d0015007606981090042007200dc00d00361d62010c001075223dc0f981c8803b00040fc80d30df5006e03d8012801b00343ac8539000212e43c840138002034c00940178002004e0d880c1126a2d24005400f800207e4237400d801a1d62004c4f30003002401c801b0002126c0134005804a0c3422e80e701f60014224801c801301dc3c3878313be0024006c3330e8100260878001801a006c0008623013d0006006801b004200240008b53001d00063c68533000201dc3c3874103ea1d62004c00d0042000403b87870f1a002400780290e32148c3c684f907a61e3429980a70abe15642ad801b00da0cc402e82cd00ce0ac4410801680130034010800f0056000403b8787002600340108009001e006c307800105c21c64588802e806307d43a0402f8f1a00e400d818f0abe156424486250db228543d58abb0d3601ac0578b3e8013003c0068021001200ae312801b0f1a00e45208ac10f562aea009c741013a1d62004c00d00421e342ad879100021d6412f8740800301dc00687870072006c0008623004e238c0be80090aee1d6c31880ab0bc2058a000c78d0a460002007c00d0f0500063c68533001e00340008719002600843c18b530035004e00d803900ee1e1c3a083770eae00bc3b0813303050006007800d004201dc3c38109002600040728163021200c2000c00d002600043b7400f801a008400d803902e61e342aa855b0f22003c38c802b00421e342ad87910aaa14c427c80370e86012c39f40378042006c01c817315be161414080b700961dc4037877480570034010801b007205cc2f6874115be0ddc2c2875b04ea1d5a010c01b004e1e8a007c00d002601fc00740138052004c3b7400f8aaa1d0400d85ed00ee1e1c01c811505422b7c2c28281163212a400780d3042e04a41358021040900363c6825913be0032007c761038e1d72006c645006e00340078740802f00e424b84890036183c2f6878d0ab6156429885690e8a00e400d84a9095a071c3a4400f803600e4185813102f60614015899306d602640d4400d811a1e4c4ef8017001a100c39f83110ead00363228357006e277c00b86af003600e43c6860f0bda122424b8531000215642b484cf001a0264069811101be1d72006c759168a1d02000c78d0a6200e42448497003600bc307807711c20cac35c86bb0d6e1af436386a70cf61384000803f001e003427e403f8072006c0c684cf01d1000600d85ed0f1a01dc1c184fd03b600040df86dd0ba500360068011022d005e01b876d00270acc01c878d0912125c00984f90231004e3c68531003600e41598389002600bc30785ed00ee238402781d3059613d42e9803f002d013e3c6801b00720acc1c4802f0bda01dc401809b09c607f427e86910d920e0a01fc0e102220f9c089818d010d00de01b8719007e00e400d818900aa0c34027808c807f1c6404689df0eda006c01c8055018e00bc01f80db0e81013e063817b054a013c1b74037811a1c6402a80c7029a00dc01082b8806f031c2348167006d00fe3c4845d007d02363c38077803610ac03b8783011a1abc128408d8f26124c01cc039011a1e1a04bc1f7019e0b72046c9df003600e403b8783014a025c0d0808d0d5e1e4426a8758814b1abc3c8887d0ea6025c0e282a503420bec1ba801b0f1a14c407c83f90406029425d827f0bfe0d6c0b2408d8242025c3578791011a1d0204bc0390f0e127c04b8121803600e4126403180621d6a027c14d009e264a07cc2710f6100e63c68533007103b605d80f501f1027e0138782812f05fc3c940398d5e00e203fc5310f1900e63a0879100361e3415080ed026e06b401c8045077a0e1c1c785230242002c05d807f012e08d203fc13700721e4409a8758807304dc0d6814f00721d643c6809f034e01fa09bc01b01da1c640a7813f027a1e0c072813700f71e0c403807a827f03b409f413d827a1d6209fc44f027b1c64014878281db1e4412480ec822b159c2088ade81db03b4199875881db053c3c8871901da06d43b640ed803617b40e2816f03720684198898315ae12a423584590f1100e601c80cd14f5036e18b80da81d317e4508898281b701540b8408d838a0c44155820a810f0cf4341401b93be006a02bc5370f09006e04381610936058400d808700ae036c249808d0e8e2d1405e80cf04ed036e188874080af015c076808680af1e3400d805701d229b202bc78d02c2015c00d852f0a661e4408280db02ee) (ReplayFast.packedGroup 6 0x1d0200fc0050ed22bc40088791001e14e439e4015801a00ea007c015008a02ea006c00d0012001c12787930eb20094002819d093e0072006c009000e1d643c98055001a030c186835707a6024c14982a308022c0c5794009801200a43c94009800a03643c1800903421d643c98005001a0f3c14f4007804e001c0238027001e001a00bc08f01b9003e43e800502fe1e1c3c881570f05001e3c98027000e005c007814b003e00443c880210ed9007e0138007001e006e062811f106e069c061400f8052009c003800f024e00a400f4013858202f408f400f804e001c00b8029001e00cc00980b703d6017c1f280ff013a0f5407b84290062002c067801a8063004c0f580b7057e290c02940178f26005c014c49f0019005e0038029004e005c0d0800502820a7a014c0070056005a003c759000e1e4c014800504ad00a6194899f001900763a380790f7900460148040800f009c00e803d0eb2001c0088041006100463c9800500521e443c3801100862d540594043800a1e1c125878280230014014879107561e1c12282470e861cfc1a38010800f00f400e800680530434024803500d1001e01381a1027200a4096831d000e010c23584bb024a018a021c1a1027204ec04889530246050a003c4050272068c23584650246042c10e8006807b0014021801d004e00f4026800d0f26068426a8030809b007401e875d0a7a1cf2025c1c5032100f6002803d0087013400280030eb500f600e802709ca07141fc82a5006a170a00fc1a1000a0a7a00ec027003e00f400e4041808202dc086804901c20772020c0ff016e043402480d4803b0074086804901bd004615987770096065c402849d091a2ab402080110db2046c367869b037a0e8410380f0807b00f401dc0050f06000e1ed8002803f0914013803b01fe003c01980430eb2013c20280450112094c00f876d000a1e1c3c18789012a0b3c05680aa809f094c00f80050f0e271c38c4043804e00ec007803302720a740dc8043024500ee0028027007a00ec026c783014e000a01dc0050f0e1d6c026871907ee04c401a804507f200ec15083c9048100f601381a1007a1d6201fc1c507f2027a01ec00d079e1e4a01cc0730f0500ae1888939168a16d4160807b001500a60868105006a0892007c0ff023a003a013c0fd0011005e0028787004e0fdc3c1401383d602ba006c0050f0d002600283b2800f04bc1ea400581fa00340028009002e1e4400380130055005e07f80b7021a02c401a808b09460ee40ee8113020600f4005400f842a02e2003c029016a0052002c793005200240038005016e003c0d68253002e1e4401f80150f062d4c2aa855d0aae044c4608039086a06645688099091e0ad415b82d30e820754400403f81d21e0c2aa8b52802f00a400b808b021e07b2007c0050012001c0b9800f0f221e0c5a980a70aba155c5c08489156201b2009c007005211a40548783039e043c09980a715522acc07d400f8052005c01a80a3009d00163c980130aaa00240148005002e001c01f88ab001d004e0048029000a005c07483a5016e044c18688c1007e03b4009403f82f6126c0c4403988422aa403f821b021e054c1ea4029807200a4028803f00fe0b0c10d810f02a606dc2a5403f816e045c08983d31552002c16280f4807b0f4c05b80e9007e00f41d24053839a120412a814880531c640038029001a1e0a015c0530f09004e03b83d3016e002c064821b0055003601c800d0025014e29d8740809f0f4c05b80b10116020c01f810f0822131c01ec0ef0119004e00989e8801b1e4c0548133021e03a4033805d001900e607e8008804305e43c1400f835a031c05280208013001c004800f003900c63c889710a85007602b87908037014c0a6400f805e02a40e7810f02662aa421c801f17250036554802f07aa002c06d849b017e10e2004c0070116073c00f80750599001e0068759000e0024007801b022a00740668b6e803b04543a987b30f4600f437d40099596002200dc30701d500260048719057a0f4c05b8115003a126c00d803100ce03cc073806a806302341ea805d0071002615e8b63004e002410d81e50e32003c0ae82bd07a602dc00e807f0192054c24d815907aa016c03e847b08b20404040806480131c64013800f0c1e02dc00e849b0012044c107882c8013045415e8b0505b61c64018860f041e189c24785550942002c0af83a5009e14fc0048a2d0f05013e08a80b70072013c15e83d307aa120419a82f10796056413c806104e6016412e4007801a01bc3ac4001800e0002044c0890001040e0818000816302c400040a18142000202dc05b0001005600a8000816b02d400040238046000209ac1e9000103260648000826707ec000413183de0002094c19b000104860f18000823f24d400041199122000208bc57d000104560fc800082271f7c000411183be0002087c1e7000104260cf800081fb16bc00040fb965e0002075c0eb000103e607e800081eb047c00040e988ce0002073c16b0001022e045800080a3014400040e1834a000206fc3e10001036e0aa800081830a6c00040bb86fe000205cc515000102de1d48000815f083400040ab89ce0002054c46f000102965c28000814713ec000409f8146000204ec1750001026e0ad8000811b2ef40004087973a000203fc3ed0001))) (q (ReplayFast.packedGroup 4 0x14443e8073020e1d6a008c0070765003e3c38007800e0014294800d0f22003c3c2400d80120364009800d00222bb2009c0fd049e00340698009023e039438c401182d20042006c719005a00263c1800180022bb2003c5270009000607e8793002607040098017002a169c0038001004a0032000c0150b4e001c0068005001206cc2028007062e000200ac007002a127c3de40178012101401780db02420442000c04500e2000400b400d893e003200ac0090325004e00981ab000d004e004816900260046008809a8027001404383a70012001c0b480db005e0424052842301ae00641e0821d01420f52008c1351501003e234802f0045003600e875e80131e4c24d8007800a001c29581290e81001e0038009001e00340b480d30149003e00787408013001c0048011001b06845ba4009800e00340048740802300bc0b4813508760344219400d800a0684006803f0095002e00985e5006e025c005400f80de00aa004c29d02620c2c11f8aff0426264c0958144800f212c3c380070012001401b810f01c50026042802f001100362938790801310e42f184211552044c050805d07a9001e07c8131010a0302002c0fd000e00242578009000e001406c806f0f05002600a8007001200140068787003e00e400887910f061e4c00780a70166) (q (ReplayFast.packedGroup 1 0x400581190002004400d800c8007127c0074001800a149c00380010f2200d40098791002200240018aed001a012401a80cb09ad000e00380028027) (ReplayFast.packedGroup 0 0x7e87930006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480233 : (runProg 6 (evenMask 217) (s2480233,get4 s2480233 0) p2480233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h29 h44 h46 h52 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480233 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z919,Z2053,(R u121 Z3036 121)⟩,⟨(R u71 Z369 71),Z1177,(R u101 Z2320 101),Z3328⟩,⟨Z538,Z1392,(R (R Z2588 u116 116) u122 122),Z3774⟩,⟨Z770,Z1732,(R u86 Z2799 86),Z4049⟩⟩,⟨⟨(R u65 Z68 65),(R Z966 u67 67),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨Z450,(R u86 Z1221 86),(R u46 Z2349 46),Z3469⟩,⟨Z581,(R Z1446 u124 124),(R u52 Z2648 52),Z3960⟩,⟨Z794,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2855 u103 103),Z4074⟩⟩,⟨⟨Z184,(R Z1019 u116 116),(R (R Z2191 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨Z476,(R u121 Z1271 121),Z2415,Z3610⟩,⟨(R u46 Z671 46),(R Z1579 u29 29),(R u37 Z2703 37),(R (R Z3983 u29 29) u93 93)⟩,⟨(R Z833 u145 145),Z1866,(R Z2910 u116 116),Z4139⟩⟩,⟨⟨(R u71 Z321 71),(R (R u86 Z1128 86) u94 94),Z2256,Z3304⟩,⟨Z496,Z1341,(R u57 Z2493 57),Z3689⟩,⟨(R u71 Z733 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2776 u22 22),Z4026⟩,⟨Z892,(R u101 Z1934 101),(R u121 Z2941 121),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z935,Z2057,(R u121 Z3040 121)⟩,⟨(R u1 Z389 1),Z1199,(R u46 Z2332 46),Z3382⟩,⟨Z546,Z1423,(R (R Z2593 u116 116) u122 122),Z3821⟩,⟨Z774,Z1750,Z2811,(R (R Z4057 u29 29) u93 93)⟩⟩,⟨⟨Z87,Z973,(R u121 Z2109 121),Z3186⟩,⟨Z454,Z1225,Z2382,Z3495⟩,⟨Z593,Z1519,(R u60 (R u52 Z2655 52) 60),Z3965⟩,⟨Z798,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2863,Z4106⟩⟩,⟨⟨(R Z189 u67 67),(R u86 Z1050 86),Z2198,Z3258⟩,⟨Z480,Z1296,Z2427,Z3637⟩,⟨(R (R Z702 u94 94) u110 110),Z1588,(R u101 Z2729 101),Z3991⟩,⟨(R u65 Z849 65),(R Z1870 u116 116),(R u57 Z2922 57),Z4143⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1139 7),Z2264,(R Z3311 u124 124)⟩,⟨Z503,(R (R Z1364 u28 28) u155 155),(R u121 Z2519 121),Z3701⟩,⟨(R u71 Z742 71),Z1641,Z2784,Z4032⟩,⟨Z899,(R Z1957 u110 110),(R (R u121 Z2945 121) u122 122),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z947,(R Z2061 u103 103),(R u57 Z3110 57)⟩,⟨(R u65 Z418 65),(R u86 Z1209 86),(R u46 Z2340 46),Z3388⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1431,Z2613,Z3854⟩,⟨Z778,Z1754,(R Z2829 u39 39),(R (R Z4061 u29 29) u93 93)⟩⟩,⟨⟨Z158,(R u52 Z989 52),Z2158,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z459,Z1235,Z2392,Z3545⟩,⟨Z597,Z1553,(R u60 (R u52 Z2661 52) 60),Z3973⟩,⟨Z802,(R (R Z1840 u44 44) u164 164),Z2893,Z4110⟩⟩,⟨⟨Z288,(R u86 Z1106 86),Z2219,Z3262⟩,⟨Z484,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨(R u7 Z713 7),(R Z1600 u93 93),(R u101 Z2746 101),Z3995⟩,⟨Z866,(R u101 Z1892 101),(R u57 Z2928 57),Z4148⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1163 71),(R Z2274 u124 124),Z3317⟩,⟨(R Z515 u3 3),Z1375,(R u121 Z2532 121),Z3743⟩,⟨(R u71 Z749 71),(R Z1654 u94 94),Z2791,Z4038⟩,⟨Z904,Z2028,(R u60 (R u57 Z3002 57) 60),Z904⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z954,(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨Z440,Z1215,(R u46 Z2344 46),Z3424⟩,⟨Z575,(R Z1442 u124 124),(R Z2643 u116 116),(R (R Z3944 u29 29) u93 93)⟩,⟨Z787,(R Z1760 u97 97),Z2839,Z4070⟩⟩,⟨⟨Z179,Z1004,(R (R Z2168 u110 110) u122 122),Z3231⟩,⟨Z469,(R u57 Z1250 57),Z2409,Z3601⟩,⟨Z632,Z1562,(R u60 (R u52 Z2665 52) 60),Z3978⟩,⟨Z809,Z1855,(R Z2906 u116 116),Z4134⟩⟩,⟨⟨(R Z295 u69 69),(R (R u86 Z1123 86) u94 94),Z2250,Z3294⟩,⟨Z488,(R (R Z1337 u94 94) u122 122),(R Z2484 u110 110),Z3665⟩,⟨(R u7 Z722 7),Z1609,Z2758,(R (R Z4018 u29 29) u93 93)⟩,⟨Z884,(R u46 (R u37 Z1907 37) 46),(R u121 Z2937 121),Z4153⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1171 71),(R u46 (R u37 Z2281 37) 46),Z3322⟩,⟨Z525,Z1388,(R u52 Z2554 52),Z3753⟩,⟨Z761,(R Z1658 u94 94),(R u86 Z2795 86),Z4044⟩,⟨(R u86 Z908 86),Z2048,(R u57 Z3012 57),(R u86 Z908 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z922,Z2054,(R u121 Z3037 121)⟩,⟨(R u71 Z370 71),Z1182,(R u101 Z2322 101),Z3351⟩,⟨(R Z540 u67 67),Z1393,(R (R Z2589 u116 116) u122 122),Z3813⟩,⟨Z771,(R Z1734 u33 33),Z2800,(R (R Z4050 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z69 65),(R Z969 u67 67),(R u121 Z2100 121),Z3158⟩,⟨Z451,(R u86 Z1222 86),(R u46 Z2351 46),Z3472⟩,⟨Z587,Z1512,(R u60 (R u52 Z2649 52) 60),Z3962⟩,⟨Z795,Z1799,(R Z2856 u103 103),Z4077⟩⟩,⟨⟨Z186,(R Z1020 u116 116),(R (R Z2193 u44 44) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨Z477,(R u121 Z1276 121),Z2418,Z3613⟩,⟨Z689,Z1584,(R u37 Z2706 37),Z3984⟩,⟨(R u65 Z840 65),(R Z1867 u116 116),(R Z2911 u116 116),Z4140⟩⟩,⟨⟨(R u71 Z330 71),Z1129,Z2258,Z3305⟩,⟨Z497,Z1353,(R u57 Z2497 57),Z3690⟩,⟨(R u71 Z736 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2780,Z4028⟩,⟨Z894,(R u101 Z1935 101),(R u121 Z2942 121),Z4160⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z940 u3 3),(R Z2058 u103 103),(R u121 Z3041 121)⟩,⟨(R u1 Z396 1),Z1200,(R u46 Z2333 46),Z3384⟩,⟨Z547,Z1425,Z2594,Z3823⟩,⟨Z775,Z1751,Z2815,(R (R Z4058 u29 29) u93 93)⟩⟩,⟨⟨Z141,Z976,Z2117,(R (R Z3205 u110 110) u122 122)⟩,⟨Z455,Z1226,Z2383,Z3501⟩,⟨Z594,(R (R Z1521 u22 22) u29 29),(R u60 (R u52 Z2656 52) 60),Z3968⟩,⟨Z799,Z1818,Z2869,Z4107⟩⟩,⟨⟨(R Z190 u67 67),(R u86 Z1053 86),Z2205,Z3259⟩,⟨Z481,Z1305,(R Z2432 u103 103),Z3641⟩,⟨(R (R Z703 u94 94) u110 110),Z1589,(R u101 Z2736 101),Z3992⟩,⟨(R u65 Z853 65),(R u37 Z1885 37),(R u57 Z2923 57),Z4145⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1148 7),Z2267,(R Z3312 u124 124)⟩,⟨Z509,(R (R Z1365 u28 28) u155 155),(R u121 Z2523 121),Z3703⟩,⟨(R u71 Z745 71),Z1642,(R u86 Z2786 86),Z4033⟩,⟨(R u86 Z901 86),Z2011,Z2999,(R u86 Z901 86)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z948,Z2064,(R u57 Z3111 57)⟩,⟨(R u65 Z422 65),(R u86 Z1210 86),(R u46 Z2341 46),Z3390⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1432,Z2639,Z3866⟩,⟨Z779,Z1755,Z2833,(R (R Z4063 u29 29) u93 93)⟩⟩,⟨⟨Z159,Z997,(R (R Z2164 u110 110) u122 122),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z460,(R u57 Z1239 57),Z2401,Z3547⟩,⟨Z598,Z1558,(R u60 (R u52 Z2662 52) 60),Z3974⟩,⟨Z803,Z1846,Z2894,Z4112⟩⟩,⟨⟨(R u86 Z290 86),(R u86 Z1109 86),Z2220,Z3263⟩,⟨Z485,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2480,Z3651⟩,⟨(R u7 Z714 7),(R Z1603 u93 93),Z2748,Z3997⟩,⟨Z873,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4149⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1165 71),(R Z2275 u124 124),Z3318⟩,⟨(R Z519 u3 3),Z1378,Z2541,Z3745⟩,⟨(R u71 Z751 71),(R Z1655 u94 94),(R u86 Z2792 86),Z4041⟩,⟨Z905,Z2029,(R u60 (R u57 Z3003 57) 60),Z905⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z958,(R u57 Z2080 57),(R u121 Z3136 121)⟩,⟨Z443,Z1217,(R u46 Z2345 46),Z3425⟩,⟨Z576,(R Z1443 u124 124),(R Z2644 u116 116),Z3951⟩,⟨Z788,(R Z1761 u97 97),Z2841,Z4071⟩⟩,⟨⟨Z181,Z1008,(R (R Z2169 u110 110) u122 122),(R (R Z3232 u64 64) u191 191)⟩,⟨Z470,(R u57 Z1251 57),Z2411,Z3602⟩,⟨(R (R Z649 u69 69) u93 93),Z1563,(R u52 Z2666 52),Z3979⟩,⟨Z811,Z1857,(R Z2907 u116 116),Z4135⟩⟩,⟨⟨(R u7 Z304 7),(R (R u86 Z1124 86) u94 94),Z2251,Z3298⟩,⟨Z490,(R Z1338 u122 122),(R Z2485 u110 110),Z3666⟩,⟨(R u7 Z723 7),Z1614,Z2764,Z4019⟩,⟨(R Z885 u22 22),(R u46 (R u37 Z1910 37) 46),(R u121 Z2938 121),Z4154⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1172 71),(R u101 Z2313 101),Z3324⟩,⟨Z529,Z1389,Z2560,Z3754⟩,⟨Z764,Z1712,Z2796,Z4045⟩,⟨(R u86 Z909 86),Z2049,(R u57 Z3013 57),(R u86 Z909 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z926,Z2055,(R u121 Z3038 121)⟩,⟨Z386,Z1187,(R Z2325 u110 110),Z3352⟩,⟨(R Z541 u67 67),Z1421,(R (R Z2591 u116 116) u122 122),Z3816⟩,⟨Z772,(R Z1735 u33 33),Z2806,(R (R Z4053 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z70 65),Z970,(R u121 Z2102 121),(R u46 Z3178 46)⟩,⟨Z452,(R u86 Z1223 86),(R u46 Z2353 46),Z3488⟩,⟨Z588,Z1513,(R u52 Z2651 52),Z3963⟩,⟨Z796,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2858 u103 103),Z4078⟩⟩,⟨⟨Z187,(R Z1021 u116 116),(R (R Z2194 u44 44) u171 171),Z3252⟩,⟨Z478,(R u121 Z1277 121),Z2420,Z3632⟩,⟨(R Z699 u94 94),Z1585,(R u37 Z2710 37),Z3987⟩,⟨(R u65 Z843 65),(R Z1868 u116 116),(R u57 Z2919 57),Z4141⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1135 7),Z2260,Z3306⟩,⟨Z499,(R (R Z1362 u28 28) u155 155),(R Z2511 u33 33),Z3696⟩,⟨(R u71 Z739 71),Z1638,Z2781,Z4029⟩,⟨(R u86 Z895 86),(R u101 Z1937 101),(R u121 Z2943 121),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z944,(R Z2059 u103 103),Z3105⟩,⟨(R u1 Z401 1),Z1202,(R u46 Z2335 46),Z3385⟩,⟨Z548,Z1426,(R u52 Z2600 52),Z3824⟩,⟨Z776,Z1752,Z2817,(R (R Z4059 u29 29) u93 93)⟩⟩,⟨⟨Z155,Z982,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3206 u94 94) u122 122)⟩,⟨Z456,Z1227,Z2388,Z3505⟩,⟨Z595,(R (R Z1524 u22 22) u29 29),(R u52 Z2657 52),Z3971⟩,⟨Z800,Z1822,(R (R Z2883 u64 64) u184 184),Z4108⟩⟩,⟨⟨Z284,(R u86 Z1056 86),Z2217,Z3260⟩,⟨Z482,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2435,Z3644⟩,⟨(R (R Z704 u94 94) u110 110),Z1597,(R u101 Z2738 101),Z3993⟩,⟨Z859,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2924 57),Z4146⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1149 7),(R Z2270 u124 124),(R Z3313 u124 124)⟩,⟨Z512,(R (R Z1366 u28 28) u155 155),(R u121 Z2525 121),Z3706⟩,⟨(R u71 Z746 71),Z1651,(R u86 Z2788 86),(R (R Z4034 u29 29) u93 93)⟩,⟨(R u86 Z902 86),Z2025,(R u60 (R u57 Z3000 57) 60),(R u86 Z902 86)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z950,(R u57 Z2067 57),(R u57 Z3116 57)⟩,⟨(R u65 Z424 65),(R u86 Z1212 86),(R u46 Z2342 46),Z3412⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1434,(R Z2641 u116 116),Z3868⟩,⟨Z780,Z1758,Z2834,(R (R Z4064 u29 29) u93 93)⟩⟩,⟨⟨Z161,Z999,(R (R Z2166 u110 110) u122 122),Z3211⟩,⟨Z462,(R u57 Z1244 57),(R Z2404 u39 39),Z3548⟩,⟨Z626,Z1559,(R u52 Z2663 52),Z3975⟩,⟨Z804,Z1848,Z2899,Z4113⟩⟩,⟨⟨Z291,(R u86 Z1112 86),Z2221,Z3292⟩,⟨Z486,Z1328,(R Z2482 u110 110),Z3661⟩,⟨(R u7 Z716 7),(R Z1605 u93 93),Z2753,Z3998⟩,⟨Z878,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2935 121),Z4151⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1167 71),Z2276,Z3319⟩,⟨Z522,Z1384,(R u52 Z2545 52),Z3746⟩,⟨Z754,(R Z1656 u94 94),Z2793,Z4042⟩,⟨Z906,Z2031,(R u57 Z3010 57),Z906⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z961,(R Z2086 u33 33),(R u121 Z3137 121)⟩,⟨Z444,(R u86 Z1219 86),(R u46 Z2346 46),Z3427⟩,⟨Z577,(R Z1444 u124 124),(R Z2645 u116 116),Z3954⟩,⟨Z790,Z1765,Z2843,Z4072⟩⟩,⟨⟨Z182,Z1017,Z2170,(R (R Z3233 u64 64) u191 191)⟩,⟨Z472,(R u121 Z1265 121),Z2412,Z3604⟩,⟨(R (R Z651 u69 69) u93 93),Z1571,(R u60 (R u52 Z2667 52) 60),Z3981⟩,⟨(R u1 Z814 1),Z1862,(R Z2908 u116 116),Z4136⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u86 Z1125 86),Z2253,Z3299⟩,⟨Z491,(R (R Z1339 u94 94) u122 122),Z2486,Z3668⟩,⟨(R u7 Z725 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2767,Z4022⟩,⟨(R Z887 u22 22),(R u46 (R u37 Z1913 37) 46),(R u121 Z2939 121),Z4156⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1174 71),(R u101 Z2316 101),Z3325⟩,⟨Z531,Z1390,(R (R Z2566 u58 58) u178 178),Z3756⟩,⟨Z765,Z1726,(R u86 Z2797 86),Z4046⟩,⟨Z910,Z2051,(R u57 Z3014 57),Z910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z932,Z2056,(R u121 Z3039 121)⟩,⟨Z387,Z1191,(R u46 Z2330 46),Z3353⟩,⟨(R Z545 u67 67),Z1422,(R Z2592 u122 122),Z3820⟩,⟨Z773,Z1749,Z2808,(R (R Z4056 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z71 65),Z971,(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z453,(R u86 Z1224 86),(R u46 Z2354 46),Z3491⟩,⟨Z591,Z1516,(R u60 (R u52 Z2652 52) 60),(R (R Z3964 u29 29) u93 93)⟩,⟨Z797,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2859,Z4105⟩⟩,⟨⟨(R Z188 u67 67),(R Z1022 u116 116),(R (R Z2195 u44 44) u171 171),Z3253⟩,⟨Z479,Z1288,Z2421,Z3635⟩,⟨(R (R Z701 u94 94) u110 110),Z1586,(R u37 Z2712 37),Z3990⟩,⟨(R u65 Z845 65),(R Z1869 u116 116),(R u57 Z2921 57),Z4142⟩⟩,⟨⟨Z334,(R u7 Z1137 7),Z2262,Z3310⟩,⟨Z500,(R (R Z1363 u28 28) u155 155),(R u121 Z2516 121),Z3699⟩,⟨(R u71 Z740 71),Z1639,(R u86 Z2783 86),Z4030⟩,⟨(R u86 Z897 86),(R u101 Z1938 101),(R u121 Z2944 121),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z945,(R Z2060 u103 103),(R u57 Z3106 57)⟩,⟨(R u65 Z415 65),(R Z1205 u22 22),(R u46 Z2339 46),Z3386⟩,⟨(R (R Z567 u28 28) u140 140),Z1428,Z2606,Z3825⟩,⟨Z777,Z1753,Z2824,(R (R Z4060 u29 29) u93 93)⟩⟩,⟨⟨Z156,(R u52 Z983 52),Z2145,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z457,Z1228,Z2389,Z3506⟩,⟨Z596,(R (R Z1525 u22 22) u29 29),(R u60 (R u52 Z2658 52) 60),Z3972⟩,⟨Z801,Z1831,Z2887,Z4109⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1075 u69 69) u93 93),Z2218,Z3261⟩,⟨Z483,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 Z2439 46),Z3645⟩,⟨(R u7 Z710 7),Z1598,(R u101 Z2742 101),Z3994⟩,⟨Z864,(R u101 Z1891 101),(R u57 Z2925 57),Z4147⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1161 71),(R Z2273 u124 124),(R Z3315 u124 124)⟩,⟨(R Z514 u3 3),Z1372,(R u121 Z2529 121),Z3742⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),Z2790,Z4035⟩,⟨(R u86 Z903 86),Z2026,(R u60 (R u57 Z3001 57) 60),(R u86 Z903 86)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z952,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨Z436,Z1213,(R u46 Z2343 46),Z3420⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1437,(R Z2642 u116 116),Z3940⟩,⟨Z785,(R Z1759 u97 97),Z2837,Z4067⟩⟩,⟨⟨(R Z164 u3 3),Z1002,(R Z2167 u122 122),Z3226⟩,⟨Z467,(R u57 Z1245 57),(R Z2406 u39 39),Z3599⟩,⟨Z629,Z1560,(R u60 (R u52 Z2664 52) 60),Z3976⟩,⟨Z808,Z1851,Z2905,Z4132⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1121 86),Z2222,Z3293⟩,⟨Z487,(R (R Z1336 u94 94) u122 122),(R Z2483 u110 110),Z3663⟩,⟨(R u7 Z720 7),Z1606,Z2755,Z4017⟩,⟨Z879,Z1905,(R u121 Z2936 121),Z4152⟩⟩,⟨⟨(R u71 Z364 71),(R u71 Z1169 71),(R u46 (R u37 Z2278 37) 46),Z3321⟩,⟨Z523,Z1385,Z2548,Z3752⟩,⟨Z758,Z1657,(R u86 Z2794 86),Z4043⟩,⟨(R u86 Z907 86),(R Z2034 u39 39),(R u57 Z3011 57),(R u86 Z907 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z964 u67 67),(R u121 Z2093 121),(R u121 Z3142 121)⟩,⟨Z446,(R u86 Z1220 86),(R u46 Z2348 46),Z3430⟩,⟨Z579,(R Z1445 u124 124),Z2646,Z3958⟩,⟨Z791,Z1773,Z2850,Z4073⟩⟩,⟨⟨Z183,(R Z1018 u116 116),Z2185,(R (R Z3234 u64 64) u191 191)⟩,⟨Z473,(R u121 Z1270 121),Z2414,Z3609⟩,⟨Z652,Z1572,Z2700,Z3982⟩,⟨(R u1 Z819 1),(R Z1865 u116 116),Z2909,Z4138⟩⟩,⟨⟨(R u71 Z320 71),(R (R u86 Z1126 86) u94 94),Z2254,Z3300⟩,⟨Z493,(R (R Z1340 u94 94) u122 122),(R Z2487 u110 110),Z3670⟩,⟨(R Z728 u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2770,Z4025⟩,⟨(R u86 Z891 86),(R u101 Z1932 101),(R u121 Z2940 121),Z4157⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1175 71),(R u101 Z2317 101),Z3327⟩,⟨Z535,Z1391,Z2586,Z3757⟩,⟨Z768,Z1727,(R u86 Z2798 86),Z4048⟩,⟨Z917,Z2052,(R u57 Z3015 57),Z917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480233 ok2480233)
