import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2376157 : Store4 := (node (node (node (node (node (lf 286739) (lf 35738356244527) (lf 1925227) (lf 14228185172)) (node (lf 11879456905) (lf 8560262142083443769540) (lf 16712007896) (lf 548916)) (node (lf 2214846491) (lf 999917878962077846) (lf 3326223) (lf 125357748158536)) (node (lf 58827831877675) (lf 140202699579551) (lf 3178845) (lf 58827831877675))) (node (node (lf 10000375941) (lf 1441187619047669808) (lf 62129722466349) (lf 94568200896536)) (node (lf 46732801155093) (lf 5167947789) (lf 17114833137) (lf 1597498)) (node (lf 53330676293663) (lf 136903762026649) (lf 3178789) (lf 16643981391)) (node (lf 4228259887) (lf 59930162274341) (lf 3506533) (lf 4228259887))) (node (node (lf 40133852209157) (lf 55530505183301) (lf 69826572574823) (lf 138548666662936)) (node (lf 1253401) (lf 1827023) (lf 16712081601) (lf 12885549120)) (node (lf 123705863905425) (lf 1810525) (lf 3522875) (lf 126458199326806)) (node (lf 16174686383) (lf 130857454854342) (lf 3424633) (lf 16174686383))) (node (node (lf 86321394720901) (lf 1630279) (lf 13577312605488510992432) (lf 139648446742556)) (node (lf 972865490711134344) (lf 119311307415701) (lf 3350935) (lf 14362894422)) (node (lf 15503581351) (lf 139103053766813) (lf 3424585) (lf 131956831289446)) (node (lf 1564823) (lf 136904835916005) (lf 3441023) (lf 1564823)))) (node (node (node (lf 13020217476) (lf 69823350956063) (lf 15906726059) (lf 15301927012)) (node (lf 14027202705) (lf 8560262142083443769480) (lf 25502392412) (lf 1695796)) (node (lf 6375596055) (lf 136903762043093) (lf 3408153) (lf 138551887888456)) (node (lf 15704899755) (lf 1585320401457348688) (lf 3342687) (lf 15704899755))) (node (node (lf 13221666949) (lf 1441187618644951072) (lf 130307900350637) (lf 10201096216)) (node (lf 117108525703317) (lf 14832771277) (lf 17114800353) (lf 14227767354)) (node (lf 53330676293661) (lf 136903761928345) (lf 3244337) (lf 17046683727)) (node (lf 16040452267) (lf 1603340847750348836) (lf 3375473) (lf 16040452267))) (node (node (lf 84122371432581) (lf 55531042021381) (lf 140203907735787) (lf 105563585773596)) (node (lf 84626873552489231146975240) (lf 62128917192777) (lf 1144052859925168320) (lf 123158187999296)) (node (lf 2885984291) (lf 68725718605909) (lf 3375425) (lf 139652339056726)) (node (lf 106114751766673) (lf 130857387475110) (lf 3539321) (lf 106114751766673))) (node (node (lf 253969) (lf 7896134315035445444742) (lf 16175194349) (lf 109962706092076)) (node (lf 32437539397651) (lf 120960574849172) (lf 3514795) (lf 16107044931)) (node (lf 11879637129) (lf 121510330736797) (lf 3162443) (lf 136355548954736)) (node (lf 66524816023605) (lf 16175145191) (lf 10470088732) (lf 66524816023605)))) (node (node (node (lf 2483134469) (lf 17114341567) (lf 68727060930667) (lf 16107233392)) (node (lf 1220629) (lf 1794253) (lf 2089087) (lf 15301640244)) (node (lf 12819112095) (lf 136903762043081) (lf 3522841) (lf 14362001487)) (node (lf 11068532859376786292772) (lf 1585320401323032608) (lf 3473761) (lf 11068532859376786292772))) (node (node (lf 73735) (lf 869299194305052832) (lf 139104127590605) (lf 13892780056)) (node (lf 1237015) (lf 13758931085) (lf 17114603713) (lf 15435874362)) (node (lf 53330676293649) (lf 9150593986187708924056) (lf 3391797) (lf 125358553464916)) (node (lf 62126769446959) (lf 1062977070777794724) (lf 3482023) (lf 62126769446959))) (node (node (lf 13490004101) (lf 112713432342661) (lf 8855513644349823500462) (lf 13892812828)) (node (lf 10330428900450345582600) (lf 8855446076609906966672) (lf 3187075) (lf 136352327729216)) (node (lf 55528894275589) (lf 68725987057741) (lf 3506497) (lf 136354475212896)) (node (lf 8855301943827497320592) (lf 57731273498697) (lf 3391869) (lf 8855301943827497320592))) (node (node (lf 1433759) (lf 57729259970569) (lf 991319) (lf 125355869110316)) (node (lf 1286173) (lf 1540282755446259734) (lf 3326217) (lf 16912449603)) (node (lf 96768164659336) (lf 53332690034775) (lf 3342667) (lf 139654620758136)) (node (lf 172627486793754) (lf 16175145189) (lf 1105978) (lf 172627486793754)))) (node (node (node (lf 9463472261) (lf 1581121) (lf 62129722662989) (lf 16912539772)) (node (lf 29139004497941) (lf 1925339) (lf 17114718399) (lf 16912449588)) (node (lf 1318945) (lf 136904298930389) (lf 3440925) (lf 15435874383)) (node (lf 8707655931444491223180) (lf 8302034753247350751392) (lf 3375461) (lf 8707655931444491223180))) (node (node (lf 1237127) (lf 1614019) (lf 9298240007368016167116) (lf 125354526933016)) (node (lf 10671562903) (lf 778319) (lf 16980517089) (lf 17046683706)) (node (lf 88521223381137) (lf 6376087579) (lf 3522869) (lf 138552693194836)) (node (lf 11215908654132681342992) (lf 1892455) (lf 3252619) (lf 11215908654132681342992))) (node (node (lf 13490135177) (lf 125908377182341) (lf 62129856716849) (lf 126454307012636)) (node (lf 119307280507017) (lf 186923151433748) (lf 3260675) (lf 1597519)) (node (lf 15369281669) (lf 105180088500219139439820828) (lf 3227975) (lf 131956697071716)) (node (lf 1387139475112755220) (lf 62129454227529) (lf 3506557) (lf 1387139475112755220))) (node (node (lf 5435957257) (lf 12101532530700077023240) (lf 1684415537923014742) (lf 138550008840236)) (node (lf 6936696433977169445004) (lf 122609976533143) (lf 3162383) (lf 13422420040)) (node (lf 127555161342088) (lf 69825498701855) (lf 3490133) (lf 127555161342088)) (node (lf 139101174472861) (lf 16712081641) (lf 1105987) (lf 139101174472861))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738356244511) (lf 7315742763) (lf 14362001415)) (node (lf 14026940553) (lf 7969930299079227113608) (lf 2072701) (lf 1597492)) (node (lf 2080595991) (lf 122060220711062) (lf 3211543) (lf 126457259802696)) (node (lf 58827831894059) (lf 9371954918371161129118) (lf 3277149) (lf 58827831894059))) (node (node (lf 11074117765) (lf 1441187619047669792) (lf 68726792429645) (lf 10200973336)) (node (lf 46732801187861) (lf 7315628109) (lf 17114833121) (lf 13422362682)) (node (lf 35736342732825) (lf 136904298930377) (lf 3326251) (lf 16644694136)) (node (lf 7449485359) (lf 1603340847951945796) (lf 3359079) (lf 7449485359))) (node (node (lf 40133852274697) (lf 55531042054213) (lf 62129856897071) (lf 139648178307096)) (node (lf 18143619751945) (lf 1958095) (lf 16711950529) (lf 13893107776)) (node (lf 123708011454617) (lf 53332555817045) (lf 3277119) (lf 131955757547606)) (node (lf 12953460909) (lf 130857454854310) (lf 3449251) (lf 12953460909))) (node (node (lf 95117487743109) (lf 56630687899719) (lf 13577312605488510795824) (lf 11543150636)) (node (lf 972865490711117960) (lf 120960776315076) (lf 3416479) (lf 15033983072)) (node (lf 1892519) (lf 139103322218709) (lf 3457353) (lf 136354877866086)) (node (lf 1368215) (lf 128108608659657) (lf 3539327) (lf 1368215)))) (node (node (node (lf 1089541) (lf 11732696719070832476190) (lf 16040943787) (lf 15435874311)) (node (lf 7674638256168252833928) (lf 8560262142083443753096) (lf 208915598770268) (lf 14227767348)) (node (lf 6375858207) (lf 119311441764505) (lf 3424537) (lf 139651399532616)) (node (lf 24741897609229) (lf 1585320401457348640) (lf 3375457) (lf 24741897609229))) (node (node (lf 13221798021) (lf 12953575601) (lf 139104127639725) (lf 13087473688)) (node (lf 117108257235077) (lf 15906513101) (lf 17114800321) (lf 14362001466)) (node (lf 35736342700049) (lf 9150593986187843240136) (lf 3309873) (lf 17047347326)) (node (lf 16040452263) (lf 13134568226422339960868) (lf 3408241) (lf 16040452263))) (node (node (lf 9731907717) (lf 97926090784102505085681668) (lf 140203907735783) (lf 10469531676)) (node (lf 10330320810210796666888) (lf 53331750363153) (lf 1144050660901912768) (lf 125357211287616)) (node (lf 1351717) (lf 53332555767885) (lf 3408193) (lf 125359358771296)) (node (lf 12953460881) (lf 1908841) (lf 3187075) (lf 12953460881))) (node (node (lf 9961593105864873607174) (lf 8486430125394151096454) (lf 16175194289) (lf 116559775957036)) (node (lf 50031738724379) (lf 990910679573102740) (lf 3547567) (lf 16107724912)) (node (lf 15637815463) (lf 139103053717661) (lf 3195211) (lf 138554572243056)) (node (lf 66524279119897) (lf 136904835915977) (lf 425991) (lf 66524279119897)))) (node (node (node (lf 4630618117) (lf 17114325167) (lf 62129722712109) (lf 16643981319)) (node (lf 29138736029715) (lf 1925325) (lf 8523604031) (lf 15435874356)) (node (lf 10671579287) (lf 119311441666201) (lf 3195163) (lf 14362992726)) (node (lf 11068532859376786243596) (lf 15101321437) (lf 3490145) (lf 11068532859376786243596))) (node (node (lf 188423) (lf 1597507) (lf 139104127590573) (lf 116558433779736)) (node (lf 47830433718291) (lf 15906611405) (lf 16980582641) (lf 16107044922)) (node (lf 88521357631641) (lf 1794139) (lf 3424565) (lf 126458065109076)) (node (lf 62126769446957) (lf 127558718357668) (lf 3506545) (lf 62126769446957))) (node (node (lf 10268844169) (lf 125908377215173) (lf 9372026984762365821102) (lf 116558702215196)) (node (lf 119307280507029) (lf 1744981) (lf 3195139) (lf 138551351017536)) (node (lf 10773348923200854310916) (lf 53332555702301) (lf 3522881) (lf 138553498501216)) (node (lf 31339638464533) (lf 66528037642343) (lf 3416479) (lf 31339638464533))) (node (node (lf 927837191354318982) (lf 12101532530700077023300) (lf 1040487) (lf 126455380754476)) (node (lf 10478164982626875818004) (lf 122610110881991) (lf 3178765) (lf 16913031292)) (node (lf 127555161342116) (lf 69825498701915) (lf 3391829) (lf 139654889193596)) (node (lf 172627285327898) (lf 136904835899593) (lf 12885426183) (lf 172627285327898)))) (node (node (node (lf 10000343173) (lf 35738356228145) (lf 62129722662957) (lf 17046683655)) (node (lf 46731190542357) (lf 1053962173398220994) (lf 140203773386943) (lf 17046683700)) (node (lf 35736342749213) (lf 123709622493337) (lf 3473693) (lf 15436734566)) (node (lf 8707709974640019669132) (lf 1876069) (lf 3391845) (lf 8707709974640019669132))) (node (node (lf 1368199) (lf 1630403) (lf 1957999) (lf 126454038577176)) (node (lf 14429659287) (lf 909391) (lf 16980517057) (lf 12885450816)) (node (lf 106113677893785) (lf 1558297154291458074) (lf 3359035) (lf 139652204838996)) (node (lf 11216124826914795126800) (lf 7449927751) (lf 3277175) (lf 11216124826914795126800))) (node (node (lf 7379382255801213173892) (lf 7822338331541218279556) (lf 62129722499121) (lf 131951865233436)) (node (lf 88520954912905) (lf 186922681532436) (lf 3285391) (lf 14227767363)) (node (lf 125355869642884) (lf 105181121517887267174711324) (lf 3260743) (lf 136354743648356)) (node (lf 169328347742228) (lf 66527500738633) (lf 3539325) (lf 169328347742228))) (node (node (lf 5436219409) (lf 12101532530700077006856) (lf 2039929) (lf 139649520484396)) (node (lf 8117288054694580748428) (lf 122060287959238) (lf 3211535) (lf 116561655005256)) (node (lf 127555161325704) (lf 105785658223678075989245982) (lf 3539285) (lf 127555161325704)) (node (lf 139100905906333) (lf 16175145161) (lf 13422878792) (lf 139100905906333))))) (node (node (node (node (lf 1106053) (lf 69823350956091) (lf 1630363545496281130) (lf 14362402902)) (node (lf 11879587985) (lf 8560226109437932765320) (lf 208915598770268) (lf 13422362676)) (node (lf 4228112411) (lf 123709622509781) (lf 3227927) (lf 131954818023496)) (node (lf 58827831861283) (lf 1843297) (lf 3277151) (lf 58827831861283))) (node (node (lf 13221601413) (lf 1441187619047604256) (lf 68726792429613) (lf 10201022488)) (node (lf 46732801122309) (lf 7315496973) (lf 17114833089) (lf 647226)) (node (lf 53328528777241) (lf 123709622395033) (lf 3457325) (lf 16912449615)) (node (lf 12819243183) (lf 1603340847951945764) (lf 3359083) (lf 12819243183))) (node (node (lf 9739988966106397196292) (lf 55530236715013) (lf 69826572574767) (lf 94568469331996)) (node (lf 31338296188949) (lf 1712209) (lf 16175079617) (lf 116561118134336)) (node (lf 8265006124671624773776) (lf 68725987057755) (lf 3326271) (lf 136353804124246)) (node (lf 11879686289) (lf 127558852591782) (lf 3473785) (lf 11879686289))) (node (node (lf 95118293082253) (lf 98531217821735768159698950) (lf 13577312605488242360368) (lf 11543199788)) (node (lf 1269787) (lf 120960776315028) (lf 3449251) (lf 15435874371)) (node (lf 15503581351) (lf 123709890928797) (lf 3490121) (lf 138553901154406)) (node (lf 12752044182) (lf 15638257893) (lf 10200743943) (lf 12752044182)))) (node (node (node (lf 2483101701) (lf 12953575599) (lf 1941613) (lf 15436144742)) (node (lf 1812111379) (lf 12175328519692063703106) (lf 16980484285) (lf 14362001460)) (node (lf 10805829787) (lf 136904298930391) (lf 3473689) (lf 14227767375)) (node (lf 59926403964965) (lf 12986944728738600452128) (lf 3408225) (lf 59926403964965))) (node (node (lf 7231862348606289805445) (lf 12953575585) (lf 139104396091621) (lf 109961363914776)) (node (lf 117108525670533) (lf 14832738501) (lf 17114734817) (lf 15033172026)) (node (lf 53328528744465) (lf 8265118743802991411352) (lf 3326257) (lf 117661971955796)) (node (lf 16040583343) (lf 129757943210180) (lf 3441009) (lf 16040583343))) (node (node (lf 10268778629) (lf 97926681115943859833552900) (lf 140203773485287) (lf 13087506460)) (node (lf 10330428900450345598996) (lf 62128917192721) (lf 1135043461647171776) (lf 126456722931776)) (node (lf 55528894275619) (lf 68725987057749) (lf 3440961) (lf 126458870415456)) (node (lf 16174817457) (lf 62129454243941) (lf 3219847) (lf 16174817457))) (node (node (lf 1302673) (lf 8486466157489704943750) (lf 1040505) (lf 117659287601196)) (node (lf 10404368998033204142098) (lf 1761367) (lf 3178761) (lf 16643981379)) (node (lf 15637733513) (lf 139103053652125) (lf 3244363) (lf 139654083887216)) (node (lf 66524816023577) (lf 16712016103) (lf 1105972) (lf 66524816023577)))) (node (node (node (lf 2483200005) (lf 17114325151) (lf 68726792478821) (lf 16644104312)) (node (lf 46730922074131) (lf 1794243) (lf 69826438225983) (lf 16107044916)) (node (lf 14966579355) (lf 136903762043033) (lf 3277083) (lf 15034081376)) (node (lf 103915460010125) (lf 15101272273) (lf 3514795) (lf 103915460010125))) (node (node (lf 581639) (lf 565315) (lf 130307497500845) (lf 117657945423896)) (node (lf 47830836387863) (lf 663631) (lf 16980582625) (lf 16643981370)) (node (lf 106113677910173) (lf 6376104027) (lf 3473717) (lf 131955623329876)) (node (lf 62125695672337) (lf 129757741613220) (lf 3539313) (lf 62125695672337))) (node (node (lf 110511187435657) (lf 117111478853765) (lf 1974385) (lf 117658213859356)) (node (lf 88520954929289) (lf 51132995510293) (lf 3227907) (lf 139650862661696)) (node (lf 11611185285) (lf 68725987057693) (lf 3547567) (lf 139653010145376)) (node (lf 169328549208100) (lf 62129454243913) (lf 3441021) (lf 169328549208100))) (node (node (lf 1187857) (lf 12101424440460528091144) (lf 1040471) (lf 131952938975276)) (node (lf 10478164982626875817996) (lf 122610110881943) (lf 3195149) (lf 17046683715)) (node (lf 1044931881714614408) (lf 69825498701911) (lf 3424597) (lf 1044931881714614408)) (node (lf 106115557073053) (lf 16712016101) (lf 12886007872) (lf 106115557073053)))) (node (node (node (lf 11074084997) (lf 35738356162593) (lf 68727060930637) (lf 17046757502)) (node (lf 29138736029701) (lf 6241787981) (lf 140203706269886) (lf 12885426234)) (node (lf 35736342749209) (lf 136903762026697) (lf 3490077) (lf 16107044943)) (node (lf 8707709976289488437388) (lf 59930430971973) (lf 3424613) (lf 8707709976289488437388))) (node (node (lf 1630343) (lf 1613893) (lf 62129856929895) (lf 131951596797976)) (node (lf 14429708439) (lf 1712335) (lf 16980385985) (lf 13087801408)) (node (lf 106113677893777) (lf 14967087323) (lf 3440955) (lf 123159664394326)) (node (lf 11879702701) (lf 13208364209916567142438) (lf 3375481) (lf 11879702701))) (node (node (lf 9887797112474236461060) (lf 8412634141899923931268) (lf 62129454063665) (lf 136349911810076)) (node (lf 720660063086346376) (lf 1531274456545656852) (lf 3293443) (lf 14228676692)) (node (lf 1368103) (lf 139103053766869) (lf 3342663) (lf 138553766936676)) (node (lf 1387139475112755220) (lf 66528037642313) (lf 3359103) (lf 1387139475112755220))) (node (node (lf 11879456909) (lf 128107668906183) (lf 206716307046456) (lf 475188)) (node (lf 8117414155484147122316) (lf 122060287959190) (lf 3244303) (lf 117661166649416)) (node (lf 25841543503907) (lf 140202833862871) (lf 3359063) (lf 25841543503907)) (node (lf 138551150084252) (lf 16712016073) (lf 1105999) (lf 138551150084252))))) (node (node (node (node (lf 1597573) (lf 69823350956079) (lf 16040960235) (lf 15033491552)) (node (lf 14027071633) (lf 8560262138234951729288) (lf 25502392428) (lf 647220)) (node (lf 4228112407) (lf 119311441764553) (lf 3277079) (lf 136352864600136)) (node (lf 10994736874783114616866) (lf 53332690051105) (lf 3318163) (lf 10994736874783114616866))) (node (node (lf 11074183301) (lf 11806208975238511067168) (lf 139104127639781) (lf 105563317338136)) (node (lf 86321931657349) (lf 14027432133) (lf 17114800369) (lf 1695802)) (node (lf 35736342732817) (lf 136904298930329) (lf 3522861) (lf 16913129596)) (node (lf 16040468655) (lf 1603338648727093284) (lf 3285391) (lf 16040468655))) (node (node (lf 9740205138888510980100) (lf 55531042086981) (lf 132507192090855) (lf 10469408796)) (node (lf 31337759285257) (lf 62128917192781) (lf 1144052860462170336) (lf 117660629778496)) (node (lf 8265006124671624741008) (lf 53332555816989) (lf 3350935) (lf 138552827412566)) (node (lf 16174686381) (lf 1071984270166769830) (lf 3506553) (lf 16174686381))) (node (node (lf 95118293049477) (lf 127008023060679) (lf 13577312604388730732592) (lf 105564659515436)) (node (lf 32437673631771) (lf 118761551593620) (lf 3482023) (lf 15436636262)) (node (lf 11208532105) (lf 139103053717709) (lf 3539273) (lf 139653412798566)) (node (lf 35737953542169) (lf 136905372803303) (lf 10201653272) (lf 35737953542169)))) (node (node (node (lf 4630585349) (lf 12953575583) (lf 62129722712165) (lf 16107044871)) (node (lf 1812127763) (lf 1679555) (lf 139104060407996) (lf 15033172020)) (node (lf 10805829783) (lf 123709622509721) (lf 3490073) (lf 14228774996)) (node (lf 59926672416805) (lf 1585320401457250336) (lf 3440993) (lf 59926672416805))) (node (node (lf 1105927) (lf 12953559217) (lf 139104396091565) (lf 10201194520)) (node (lf 85772108734596) (lf 15906480325) (lf 17114734785) (lf 15301640250)) (node (lf 53330676293657) (lf 9150593986187843141784) (lf 3375413) (lf 123159530176596)) (node (lf 1450033) (lf 129757943210148) (lf 3457393) (lf 1450033))) (node (node (lf 110511187370117) (lf 117111747322053) (lf 140203773452463) (lf 109961632350236)) (node (lf 10330428900450345598984) (lf 8855446076609906966728) (lf 3162371) (lf 131954281152576)) (node (lf 55528894341157) (lf 53332555767837) (lf 3473729) (lf 131956428636256)) (node (lf 16174686353) (lf 66527500755045) (lf 3375485) (lf 16174686353))) (node (node (lf 1433745) (lf 1646665) (lf 991335) (lf 123156845821996)) (node (lf 14631026843) (lf 6376054807) (lf 3227913) (lf 16644595832)) (node (lf 15637717129) (lf 1826911) (lf 3260747) (lf 138555109113976)) (node (lf 172627486793770) (lf 15638257865) (lf 475143) (lf 172627486793770)))) (node (node (node (lf 4630814725) (lf 1144019871287591070) (lf 68727060930661) (lf 16912449543)) (node (lf 46732801122323) (lf 1925315) (lf 1720444884026638398) (lf 16643981364)) (node (lf 14966841503) (lf 123709622493385) (lf 3375389) (lf 15302516836)) (node (lf 6936768500368374268044) (lf 15101206689) (lf 3539297) (lf 6936768500368374268044))) (node (node (lf 1122439) (lf 581699) (lf 139104127393965) (lf 123155503644696)) (node (lf 10256777031044682629126) (lf 647239) (lf 16980582593) (lf 16912449594)) (node (lf 106113677910169) (lf 6241869851) (lf 3506485) (lf 136353669906516)) (node (lf 62126769446929) (lf 1062977070777794724) (lf 3228023) (lf 62126769446929))) (node (node (lf 13490069641) (lf 125907571875973) (lf 62129856913457) (lf 123155772080156)) (node (lf 119307817394327) (lf 186923151433796) (lf 3252619) (lf 13422362691)) (node (lf 15369347237) (lf 68725718556749) (lf 3227973) (lf 126459138850916)) (node (lf 169328549208084) (lf 66528037642341) (lf 3473789) (lf 169328549208084))) (node (node (lf 3288473609) (lf 12101532526851584983048) (lf 843863) (lf 136350985551916)) (node (lf 10478164982626875768844) (lf 119311441649815) (lf 3244301) (lf 17047249022)) (node (lf 127554490237064) (lf 53332690001951) (lf 3473749) (lf 127554490237064)) (node (lf 139101174472877) (lf 15638241481) (lf 1597447) (lf 139101174472877)))) (node (node (node (lf 13221568645) (lf 35737953509409) (lf 68727060930605) (lf 85772107743256)) (node (lf 46730922074117) (lf 6241755205) (lf 17114833145) (lf 548922)) (node (lf 53328528793625) (lf 119311307448473) (lf 3522845) (lf 16107823216)) (node (lf 3288719403) (lf 59930430971941) (lf 3457381) (lf 3288719403))) (node (node (lf 1122313) (lf 46734412161093) (lf 69826572574827) (lf 136349643374616)) (node (lf 963857191877664902) (lf 1695943) (lf 16712081633) (lf 109964048269376)) (node (lf 106113677861009) (lf 14967070875) (lf 3473723) (lf 125358687682646)) (node (lf 12953460911) (lf 128108608413863) (lf 3408249) (lf 12953460911))) (node (node (lf 9887797121270329483268) (lf 8412670172895966150788) (lf 13577312605488510992464) (lf 138548935098396)) (node (lf 972861642219094152) (lf 1531274456545656852) (lf 3326211) (lf 14362001475)) (node (lf 1433767) (lf 121510733455517) (lf 3408201) (lf 139653278580836)) (node (lf 1564839) (lf 132506789404901) (lf 3383707) (lf 1564839))) (node (node (lf 10805715081) (lf 119310502125705) (lf 16712016089) (lf 12885426228)) (node (lf 8117414157133615890572) (lf 118761685827734) (lf 3260687) (lf 123158724870216)) (node (lf 32438613270563) (lf 140202699612375) (lf 3539291) (lf 32438613270563)) (node (lf 1564735) (lf 9150666052579048063176) (lf 14227767303) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p2376157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7520a2c0870289099615c837a849b08d4126424b846a092a023c031008d01160188044806b00d413240b7806602da12dc23904b5016e01b805a857b0af416842cf857a0b3a05fc039017d1146161845087070b041c1425d84720972229c2c308a509b611d826c84d308ec134426b847609aa03fc03700fd045616081149197028c43b44ff89fe01aa464c2110939134e2698002918f0284462c34d1129230e025817091830dbc24e45418aaa150229dc5df0a7504460428110899f000c0a984cf0b96148245fc8350d7d22f602680e0917705540b848b981760c0244cc6a7113122de3bf86ca916b112c1e345d380a603722cdc5d30b360eaa459c341091113fe2d384fe91631ab435c83750d5522be11e83b6915b055c1d943b182ae0ec241fc2c3057e0f1a1e9c3d307ba1c0a156c46d107d0a0615682a90501083e0ff80b103c90836107820d00e51fae0e587ea91570df405d82fc9153084c10a8072914f02ec07048a580a6022a451c425083e1d62450c01d01b915d624585d50b8615d416b489f82c2113c1e1489d8baa122244dc0bb0ae120ae028882a913317c4039453383ae0cfe299833f0911225e058836f05f9222e0ac83ae80af073c02b81788fcb172c26780028aaf16e42ab44ef8b7213ba2e8c1e71115036e3f285d080ff01fc00d80db00b522560eb87ab8f560b62449c36b05d122461aa84888ae3058c0f2428d8ae20a32447c32309012236206848e91170284287c0d10a1e1654444c53703ad221e18e8480910b0c7440348838132075a440c365062e0baa3bfc3d7082e1dfc23e47e3869a15e443e45c1859211f43f185c08b3f167c1d2487f86520ff402c828690fb0d3416c41dd83ce077243dc243074521e6164827a90ef0b642bcc5790b2a1764244487581620dbc18148738622201a436c3f907ea21b43b64871890e21be3db846690db105c3af486b8b3e0e8a434c12507211fe6242859f8ff2167a288c417090d142e2e1850a89d713ac2884867836607b427244fb89f601aa432c4e70749218e2a9822490c304a4272c4e508f9217e237877090bb12d43aa4791859204bc13d82270f22158242dc2c9072121661d387f505b5215e1e5847c8adb15b414648558246088a429c4770e91214605d82fe909f090c1ec83aa909b04bc06648478146211a425c34f05b1212612182da908f0d3c422c24305bd210e09782229083055c1d744e3829e138a41fc46f0ecd14c605082da89c7075429884e30b7e11f206ac0d502e11e1e3c3847c8adf160c26dc28d09b615ba077c11301dd20f623e80cd0b8e20ee2ca850e9073095c1d94837904e05640bb83af07660abc00f825a906b099c1f183c490670f940b94831825e1f14243482f86ba0ba22bec5df0af9150e035820b09fe169c2a1477f8efe121a416c3f5105705640bb482984a60f8c1d9482782b209641d941c1838201ca412c2671047058c1e24821889615a60b183c289a313442b4828c903f02ec3fd481d84da0fbc134481b83b620663d18486867f170c2ea4115822a0cfc1c1407984ee01e413948178142075a40ac163102711cc3b1481188fa0f6c236875e8f170e9c3c581d4901f06ac0d381788f3712243cd8224901b170c2ba4145821e05122b5c44108bd14762b5828c89d313a428e480b86d60b92404c34d0721201e1fe8480900b1eac16d480382ae05ea400c433075d1ffe0b181768ffb07743dcc7b90a61156e2d3855a8ff7099c17f44e58b8213942a682288f73138c3dc4519884a121a1cbc5750b8614620a2c39702891fb60c987ed090d1fe62d885d689cf139c2cf47f7847208ec14347f58b3e16c42bb47f382be1fc610681e48223069408880728fdf06fc0af817889cf076c27385348a3f13ac28f47ed8bae14962d885248fd706fc03947e98b561f9e2e9859a8fcb138c2c6839084bf0a2414382a704bd1f8e1c884e50b1d1eee1aa80f68a27099c1e245038a06173428945738f7615ca0e3c7e30386071c36747e38cce073433a47e182ae0fdc0ba47df8efa152a3eec7830b7d1f6e0ab86628dbb1b74004431f86520c7c39b47d984a60eb22cec5c30b391a8635085f100111f5e25186c88fab13942ba82de8fa719fc34c84b70d2d1f46397873b09521cda3e7c443087a1f36035828d09f617342b547cb847a0b9a3e4c36505c91f1e1b182e48f8b1e6c11447c38aa2164e2ca85928f830c8424047bf87161ef62e887bb8ba616323dcc54b04511ede3cc85aa8b5317742d447b5869e04a41c545dd8bbe17723d9c5c30b811ec61f283c28f5f075c29cc4eb0a711eb620684868f571e8429b47a9807e033a3d3c06b008e13e42e584ec80cb01940ce45018aba138603584e10a011e960a781d48f471e042ea47a189d215e23cec12f0f391e7e3cd82228f3b088c244879b8a961e662e985d08f2f11dc37e4795829605ca2d1c5df0b451e4e11185c10f23170c2a6478f800601ac26985cd09f5135e07b80f300be03a427b84d58006135c26a478d874a1e2e29a87898b62167a3c3c5bf0f0b138c29881d68aa713ac2a947838ba615ca3c0c4e50a65137e00184e109bd1dfe2e885d30b7d1df62e985308ef70fa40b181788ef3090c16b4297852e00221a9c2c706a60e421a3c34706e20e2a3bbc25305c50f3e1e7875707a61d621e7c3d7079e1d823bac1b30441) (ReplayFast.packedGroup 6 0x81c2808665036611d435583150bc6189409782748a0310cc3c84275844e073c2314207881a104c36e81570cc9077635886af0d5a0b2413786b90bde1a7c352856d0a3a155410388b106ea0c5418480350c4a1aa409785e304ea181c22281b10d4e152c2a7877d0ac6118c20686dd029619f405081dc84eb04bc16481b70086089c2a685510a1615842c980d10a0209d22f1c1ff02c615a60f282f70789081e2f885ef0d4a081c27d8131036e0e3c2cb855302c6089c1e281ff04d20bdc0f24207840e11140d884970bc6154c11042b7924a11fc25a84b70d3a12cc24f86b90d661ab415b8569025e15ce3128315122108fe1a5823f11d615cc16b45698ad216ce16485918b661a8a2b4c591087611042b486b08b670c444884591871e165c2c885630b1e15842758465035e16cc01f85f70d460ca418e86250d520344493c0a10cf917de13d84950d520c2448845b382f2058c4904495847a090c24a86ae856f249423f84b5093e22c418883090d461aa415b823d04861abc1d981590d411256232845f036610341d88664856f12d435684b30d66127c35c892511620c4435183090d5212dc34e83150c4a04bc23f849508e61a9434f85ef0b660b241bc83750d6217dc2a7859107220d2c35382b70c0e09cc2b085ad08ca117c0d9840d081e1994357879182ae1b72353c2070362089a2fbc4fd0ac609cc23281b1056d16ce164837906ea1104222843f056e181c1a5823f07221a9c1394495859204bc0db80430b66119422084950d62089c3c8854f04861a0c35745b38b6a16b42d984eb0ac2164c2fb80d0924b127c24086b912470fb4490c4730d61247e1ba8607056e0904139491d807e09e248dc0ab05ce007c06f45f987fa09aa166c2cd0bf124660d7846484b700ac12d486390c6165a3efc7df03ad245e3c182d8922b1aa4489c3210c49244623a86aa921f1aac486c3ed121711dc35846a789fa164230cc6a7084e10c430c45d1825e1742484c467039f158c2a7401783ce088c3ef8816801f0c2417d400d813a003406885090efa1e0c0ec80170a610036006800f100907060e781c0900b20140ec48979076164c0668897071502d6014825c816702d4059878e8f8b1f1424545a98b52117a483c7890bae121a3dbc4870f6e117a3d1c4870f460752482c2df11b608fc3e642af8dba0abc1d94903869a12142ea880d05b211d4050869a83930d340e48484920313f42bb47cf859a04b4404446188ce118416682c70f9d1f561a682c9090a09ec2b085d48f3b0d343ce41c98faa1752032c1c900c923fe01a827891fb009c14b41018406088c08081f091f702dc067456f825608a21acc56f06b10d5e1ab841d090923e61f183ae91cb237447284190a3923de39380070b7100c60198031019d23d625284bd0ea91f5e3eb86d491e723cc3b684b90ea923ce25184a10e9d23c615a82bb08c923be132838e91db0ad415c838e91d70b1c1a58388853f0b6414f82da91d30474101822291cf10cc24748e591ba0eac123851c91c710ec1e148e181421bca467c243119e076a35ec125069e0b2435e43eb86460faa1f9c3f30622120246fc38f08b2125a46ec40f0749236e1a182d891b311d43a248d78fbe075246ac20510a913460c9819100ba060426884f291a7155c27b46f383ae081437948d18fbe08822bfc0070afd233e29b87a10a6123363dc81d6906f081437bc1d7025e1bce3ef82228dc71b8c17f46ef8fce157a300c6890c01114620384508dd704bc09186568dcf0e943f484608dc702f41c182fa8d7b1af423246e18136212a36ec3e1075d06ae1e083c50356114a36cc34306960a3235ec5b30b260e42341c4fd0ac6119c232840d08760eb41e0823d0c9b0984139462b86220fae1f584808c33001c3504611800e16c2303c37306f21f32302c4b7093e1b52300c0070b4d17f620d884e8a1b13f428645f9858e1f322fbc27b0a030b541c842b7856e140401a45e98366119a157c2af04b5177e22683c08b9b06c420887cc8b9713842c445c38466151c3c74521838608c2211c46d0ab1054e3f284d50a4215b421181528013184400445bb8c0e16ea2dcc6190b7116de2f385b68b6318542d845af8bea16ba2d3c5ed0b4d169630086dc8b2b18142d245878c1a16522bfc5e90b0d156630e857e86f70afc1bd45478bfa1562017c02f0a8d08ee01e823a846717e4119429b835a20da136c2bf04d909a615f826884d70afc1354035856e08dc01a4007800e0a6a004c6eb001116ee37180088b731bcc00445b78c5600222d8c6ef001116be35e80088b4f1a0c00445a58dc200222cac6e70011161e32680088aff1bdc00445598db200222a3c5f700110a5614a8008847708ec004423384660022147c28f001108e611c80088a8b151c2a2452d8a8e14b2291c5470a4513c62a384f08007161c00144d98b4e136223cc5b908f114162dc85048aab16e42ac451d8b9a1472269c5cd09a513d62e684f480d7172c03545278aaa149a2b0c5c30ac115962ca85648ac716c42d744fd8b62158a202c5df080911e62db847889f316ec23c44058b4a101219dc57f067501ae27c806a89bb13f4035400389ba000a26cc4d9000520de24c840708d2114a3fbc007106d17061ee85c084bf1fdc12f47a780621e9a02bc3fb00ad20761f283b086f708ec40e42d183d2)) (q (ReplayFast.packedGroup 6 0x156249dc6d503ce1a6a481c48106461322425c3fd035e05ec028882d89561f1a40dc0910fc5203e34481e70d851f1e2d381e70b5d0876098821d03de05240cf878e8227044c05f427d878609f41e44041813a010406841838ada060c26e46bd860a1f1a220c06d017e07941158440810305cc040817687d7058c1f6847b09021af449c893b03ca00e41e2823b04d224cc194888507d605dc0bc880f017e052c0aa846b00da074410c84b7095620b449e881b1096198c348868b0fa6188c34a868d0836240a425c94103b614dc3c087a10baa224442587389283028c04c8632903718dc33787530e961a3c3a780990836206a49dc3ed090224e40b181ad078a00f4499817702f211ac49d493f83ce088a49ec65508ea198235ec3ed090224e40b186bd02ee05e4407846b02c60f1417b81e5127708ac11d844102aa01b40e8493982c60fb41e1493782b21b8611d83c48d7b18ac1f68481061a0c541848163107e00fc01b893505ee07940ff83c3047610ec3fb801d009605cc10681af08d61b8435e861f0c92194c2e886468dc318dc364872f0d1e1bac00b46bd8d7a04a4112854b0efa1e0c37086230c6618b442386388dc31b8434581e711051af636786cb0c4e1afc36283d90d7924d60b183ed078924ce13f8268926311d43a346518efa07522bfc6510afd24be391842708621842496c3ef04ce0f1a20ac415090d24ae1eb87869253072c0df820d00e602e40f2492781760c2c17f492583ba11b435a485984862162491c1a107220e2c03d810b09b924860a684d4922f053c0dd491587be0eb2223c4470785244e06d848a92230c24172490f825e08a2486c309090117360bc8173003a21cc02d441d836e10742e646b983ae1ae4244490b82960eca482c12f069a0e2a480c09101a11bbe37783a291f30e8c377827291d70c5411f48b1869a1222437c34509112016244848705460d142b647bf87ce12023dec3e109010dc61bb83710f991ae6048834105c9134e27d84d30126075a35bc86f09151ab620f848a8d4b23e41d6814b047a201234fc4870d4a176a0eec1dd0d5a12a434f45738822121a16fc5cd090d077616f857303b91a76050887c8be31efc244420f8aa613ac111820f019d0c7614f82e9056f006c0138176853f007c015817683bb1a7424082b705be0bb414f862503ba1adc2f8867d118e1aa418e826908ee0f1435846af8af61a9629c88168d4700fc0bc469d921a0b7a15bc2b70d3a12ac34fc6b908ea0b7a30cc2c907aa15aa2f7c15500ce06740cb840903110ade14f82b70c4915ce0b1890a888312640d6821685bf0a7c31282df0d66130434e82b703ba1adc16f86b3094e1ae4260869d053e189425f86ad025e1aac22083090d5212561a6879d091217642c984930715110616f85730d650b7e35587bd0d52186416f88730d450b7e0ee86b7053e189424a869d09861ab425586b90f861abc137844105be0f5435881630fee1a8216fc1dd0d6e1f0c35782c9069a17bc34f86a5023e103420f86650386055c33e83b702f6028411e803f05be1f56480827a823f0b241a684850baa175c2ec880d0ac6164c22f87cf0722111421f80c5023e24123e1c41704860f640e480c70fa9110616481dd0d6e0f2c1fa83ed0d5e1ac420b84410f6d1ef635584950d3a12ac35c8309124612023c8c9170b1901961fa81c302ae05ec03283b7003e016a353c41707b221c230cc29f0c4a1aac24a869d03ba1adc26186ad069a19f40508894892b125430c85910d59186624a829f0c4a120409781dd0d6e0c4418486a30d520b242fcc34d1012178e2c685b38f3212222c8c30d0901125614f862508fe248c35c84a90d5a04bc1f683cb03ba1adc2f883fd07ea1a8c13586af082e125435482fb06de08242c687e70f320e8c245823d06820b8a24ac417059221ec40485930b410a7e14f83270b210a7e2c883150d560a7c34e84ab0b650a7e0ee86b70d5a164419086a9062a1aac2f8832904d211fc2f184a70d661a8c164834d091217542eb8561101a158c16b829f04e2125421d847707821ac214fc2c9053e17de1ea826304f1178e35585b388ea1ae22c8c4810b220fb42f885f910a1164648784808b1712143de83888ae70fe4240450187ea120222bc8b305c90d2e3e1838e83bb127c35c892103ba127c35c84b70d3a08fc2b982b783ce19f212dc6dd04b60eb213ac06b09e6017211fc3ed09010826164838e83bb127c35c84b30d6612dc34e84b50d5a249415b8275047e0774104837902420d2c2d9838e8697162c2cb85dd0aa6125c22b8226847f0adc492847f096a12dc34e84b3093e1acc35682c7047e22c418a83110612189435186a9025e0f641ea834b0d5e1ac41c885010b2e178c33285530366089a11fc4b50d5a12cc35982c7124a12dc34e823f11d60e3c354812f122508fe15b892508fe12cc35985f1047e1aa4184831d0d4609a41ea829f90461ac211fc58d0f06249425a84b30d661ab411f829f0d460ca4493862484eb0adc492847f096a12dc34e84b3093e1ae435986ad06660dcc2d982750b1a11d43c186ab06220c2435186a907b20d0c35782d70c3208f41d64275871e0e24097834312290776492849f0d7207742c84207836e08a20eec2b7124a11fc25a84b70d3a12cc24f86b90d661ab416483d907aa1abc35881dd087e) (ReplayFast.packedGroup 6 0x11dc38948098caa11dc32c47d588ee1b323e3c24305921f5442244e78836053c273895e8f370cdc0f8461f807200ec0f245e7829e076a245c243101a167416d81d3109d0c762f1839085c30d540948912844b0b2417040db82d2089431684a90c6e129c31e82c90956189c24f864101b618cc18e83cb07ea2594170431d8952089431b849f0c82036c319834d02d218b42558627094e18f416485e7063a058c30f827f091617643cd8593043e20223cdc48b0bae158c47184628c3f058c14f8238863b12a41128637093e190406d863302d218b42558627094e18f4164863b07aa0b84206841f082e1884420863885c30d3435b848b043e17642c9880881b708942558627095218dc253863d093e19040b4862d0bce0c7430f848106120b84134827f104618ec1ea80da8c3f05a411284ab0c4e0c742548637094e18f424f86410c5a0f2c1fa8639082e036e06d83550c3e02b42db40db85921adc245821f01b50ec61d88634863b129c31e849f0c82179c18e8481061218d4134882307610c761e5847f07ea18e420b87f8844b12a425384ab093e12440b48225079611fc1fa83ed030a0b1c2208961120a1e6c164831d082e259c41687c7015a1fe617382e5047a0d043fc83a28f8f24f43e38646927b079c3e38648920b250c34c482585921f1a2cfc59f090d1f1e0928355122507460b9808103a11e6e4aa8952863b105c1e6896310f50b1e35f81e70d0908962558169044a17d418e8269058e24f22fbc03f0bed17e60b9801d02f10c76255867f090212a40c2830912ce12ac248857912ed089624084ab09520614253849f02d2079c09786850d321a541648225061217e44b342c788ee208c4b042258956079c0b48685093e1a642538695095206143468481065a04bc11283410f8e0b1c18e445d84b208e2163c163058d104641385a6858f11dc349422585920e442c6858f0f321584245840d083e105c331869102ae1b741db8693047a0f541318272830b1a3c0f386c882d305a44128185096e127c49d4185904a05a40c281e7044a0b1c49d84c30ea90b1e25484ab0d910896442818502d22094112873b0af21dca112c169030a079c44284ab12ce15e43694185904a1a6434d84a90d1e129c4b58695110a1a2c1a688250d361a1c2f58681095619fc244845d069a05a4097879b0b9e176c2ea85d90aa620342c9887d120a1f3c4048095013e0b1c1b78169025e117424e843b06ee0774112820106e2137420884d5030a10123cdc1ff0f3520960b48825128d223e20683ac904b223c0b4897f096e25041fe847508e615e434988250d192646050887692ff2214439897e9317077c115817892f3107c243496988e61d924a6c4751299259e4b3868a92b3262c3a3488f87fa223c4ac49618d26079c366495987fa1204188889d88ea1cf2220c69103ce1b2a0b4c3fd02d2223c31b416992b22214319849f0c820d340b4859d113905a61fe8169088216dc44fc05102b205ea220c169110a18cc24f86410c46129c31e8639082e25e431d896912bd05a64428633093e19041a684a70912175440684ab093e190431e8623110a18cc1fe82d905ae074c11e89910c72258431d81630786227c43984810b6e11040e8816902aa05da4c8c99102b216da4c8c3fd07650ec623b863a84ff103420f84170c420ec431c416984fe05a41e24969869a074c4b4479182520d3c3c8498f8fd20e924c6c4770e65262e23b8764931317542ce83a8930f1d4c259874e930b00fc0bd49838ed6127c3b649818e7212cc39a497d8d8e06cc33649778c0a1b4a4abc679093e19ea4a7c6c5036619aa481c9310ee5212e4bf873a8d5b11d43a0469d8d9a06cc339445d910a255c425814b035e11740f3894f12ee1a7436280a112061b5425486ad0d91240e241845507fa1244481469d88ba06bc4a789770d3a11cc4be497f88ea1cb24bec1af098625fc4be89790e9925fe44289790e6525f60a5897b81421ab61a6833e8d3b130c25588850e761d5434e89790ecd1a761a6869d029615dc40687890baa25843af81570d5a19ea4bbc1e712ee181436984ab0ee525de4bb894692f30ff4240816302f209fc49a497787fa12dc239876502c605e400e85b8929f11740f3894f12eb25d426084b70ed525d636784b30da5254e4a986d5094e1b3a4a7c45d03ce253c4b9c4bf09861b3a4a7c88503ce253c4a88579869a15e434e49718d8e13043a1445d88ba1a5425384c1128e1a6a22ec45d0d32127c439896f8d3625b623a868c88bb2214345814b12da1a6c25484ab0d1e19fc1a6821f0366198c0ab8691082e122c2ea85d90b3a164c404845d074925b623a896b90e61a324b4c4850baa203443e433f867e076a01bc037007605e24b3c1e70d89259620b863892af255c3218965094e18f24b2c9570c86212c2558627036618840aa85b692c70d343fc4907882e241c4b0c41712bf0f341d2495d88ea18d23c8c7910715212e42583fd035e21cc31a817308ee058c31d495b8c6a11d432149598c86255e23a88730c6925560f3869492a712ac260876c92a31b24260874e929f1b142608734929b11cc3a0494b85421f324a4c4750e85251e439894588ea24f24a1c1e70da524f636381e70d19212e49e884a928321cc498493d87fa06bc0bd805110e611d42ca484b87fa06bc0bd80511096))) (q (q (ReplayFast.packedGroup 6 0x18e23d5c7350d2a18f4463874e834f069c22946f78eb61da420b876e87330d941cc42ab85560b3a127c24f06d20b8a370c09902461ff236ec31506520aba35ac677095219ea356c6d509521b22352c6370952190a308c7710ea218362568768812b025416c460784b20ba22fdc4ff0a0e02da278c4f10ab910be206842f074a053c33d406583ea0192096c043025917d60f588828b87079c40b42df836e0b7a2d4c3e30d491186478846086e323b449142cd83ce1bda15ac2b505990ae615c8370816700cc059459b805e170a2b5c2b90c0d159e0f388e0875f0ebc3fb455f8626207a28cc3e5126d14360e285fa89170f4443d444587ee227a21fc97312a110162168914870f23d43eb437b8e46184201ec03d12650dd601e837a84db00f4136426b807a09aa18ec1dd0d690b2e39580070ab10a7e051834f0f56076a096c2cb025a09e428680ce848b04bc0d987c4828b01640718289028a037a120c2c907aa09ca0fbc1af1309031e1228151074d005e05080c102d209bc0ee80c70daa04bc28788170f02153439480a1002e233447481a100ee1e9c0058558818f03040b484b7118e1dca025c0c70ad607ac02588d883970ebc2d841a982c60b1a025c0c70ad607ac025875b03ce06a436841b587ee20e42d841a98182124422a80cb102506660e588c28197058c22e83e5003a0f0c2d8893708a60a7c20383b6809707ac39086130dda079c36885f504de0b241ec804b06de0dd43a281a907721ad40c086770386032a0c0c41b029e0de41ec82c90302263c22f8467088a06d448f86070abe09042cd4181883610fc46e8181080a1662065c3750e8a09bc16483d906de06a42d881630c1202f405883d905921c8c30a81550bf605c4039803f003e006c00c81990792098417b827905ce159c39b84eb01421f1c1c380ca83530e6c30a84550ec609ac1ff831d0cee070c02d85cc818b053c33b404b8b5217d40f581e70da2031433b84730ec6058c0e183d905921c8c30a85b102aa05c401f804b003e006c00c84750e8a02f4039848b0792066621d81a9032e06640fb840d0f6e1dba245c26105ee09e4173855f0e6e1e0c1d5c0a1109103162fa841b029e0f641d58209018a21921d5c41b029e0f640f585970b1a163c29c87e70f32122c0ed83ab0a321cdc0488099047a1dbc449865c8b5317d41ec82c903d61c8c30a81e70da2183433b814f08360c743b1816303ca07fc10681cb0b62012c0b88027005616a421d83c904c223e41d282430b421cdc2c982e906820e222d4c5a9092d183640a860983861c8c30a81e5041a16c42fdc155118517d60f587071026117446c45e1838616c402888ba8b9b17e42d8456b818e11b434b445d82c611061f78512875f0fdc41542c787ca0f1210fc7db039300e401e82fe806f00e42fa8945006d06fe11585f8823f02f40f240c788e6031a02dc1e3060500763f7815f037e016c00e8172818f031c1d7811f058e09bc1c284910c1a25843ed8733043e1d5c1fa81c8843f1f0c0d6c4b70ec9031e1d7821f023e079c163826f09220ee41f68163107e24e40e48481078a10ec01e82f703ca06b411d80c71316012c10640c7921a0b2406084410d8a085c063806d0b5a24642e643af858e09bc4a682af12690c7620d89430fd215aa149c4170f6d09a609283550639087e08f82c704de0f2c1ea83d9043e11043ab860902c60a4c13483c4852712dc3ae816309022434398894712f5096e1e081ab0526101c12d432d865a09a41e081ab080e11741d6421f858e0f541e5811f04de072410f8163078a0abe01e8268843f0b1c13783cb023e0f540e486ac80b701bc02d87ee8393243410f816312c21ccc25b80a10eca0d3415783b3075e08f420681c8843f2434060821f12c21ccc25b80a10eca0d343fb84b70eca0abc19fc08100b605da157c14b067d087e486821e823f0b1c137896d023e0f2c1ea83d9121a1a4c3488163043f1fdc49b82ae823f11cc08f8691058e25b42f586810d0e0b2423d869307da24e4486843b0d161f0c063858f0b5a1784232845f0fa606c410d81b7043e103c20c860711bd047e4b6847b07ea2434345811f0fa60864163826f08e625840b187f70dc1047e2f586810d0e0b1c08f86dd08e61a4a163c0c102d20b1c34285fb096e1c224a1c14f0836257a2fdc0c102d217ec1c2849108ea1bf43ed86fb01420d344a183ed02c6120419f8947829624d40b982f7128b08ac0f24943818205a44a147db921a0c241fa83ed04d602d600786e305220cf448880b505c51b76206841f0fb61b72063c24305920f642b0880d04f6031c16d4941869a12242ea880d0ef111a648284c108d2036c4a2893a920b11a426083f9121a259c23484b30982241423484c101b6250449d494388e61c0a4a0c469097e13040c2834d08d213042398941127225824a0c47308d625844c883f902c61dec0b9801d0b4d11a625f84b307f2036c0b4862d0c86190431b89410baa20344a383750c6a24343198473128618ec234893892870d344a1495588e618ea4a3c9410b9e177406d86430982189c4a3843b08e624e431d4947892e08140ee494387f20b5c11e8243075a18e24a0c4bf0c6e036c32184b30c8212241a6863307f21204184895c927b10544024913859609ea407c80f0c61238e3b084770e8521164c6872c905b) (ReplayFast.packedGroup 6 0x12440608737031a176c29c82930cee0764025829d0ed107660ea87a5029607643ad429382c6070c2e683e9098d07664148180831b11d423687370e8a11cc3b181630ede12242438341031a0a4c37b418d865a0602076c46d003a184c376872103ce04bc0ec82050e1e027404985490a9614ec3be879903de07c40ea8489090e0524201818d066e054a065c46d003a032c07684bd0da103b6076801d08da11cc3b184750e8a117438380c102c606043ad82cd875615ec29c85c283030f9434f40cb81da0284236801d08e61d8c0b184750e8a03043a880cb0ed20fa418e81d90da2073422e81730e0e1a7c0a588cf0eb5032e23a846d003a1d14239876301da1d4424880c108aa012c0c086d101961d6c22e80370e0d060600e84550922086426540ed88da007423a87450e6e03b4182836303ee16c2076c46d08e611d4241801d0e6e1d8c0b187450ea20c7407686d1053a1da40c080910132197444985b1000a00ac00f811f02e10a760b1829387d207342e6418188da0074241875108ea0c7407686d10e8a11cc3b184910e6e1af406084550096032c3ad83d903ae14dc29a883b0b261e240c081250cba1c540fc848f0b62103405683a3047a224a0c0c04b0ec6058c30986ed0e42033410480b10302182433b40ed88da007430986ed03ce04bc10281d90e1e027404c80930a92152c2a8853b0efa164c0f781f103aa052419c87e509b20cdc2c0851506b603b41bc829c83ef0b8c01482e4823f0afc3f5822b023d07660f38836837f024404c880b0cb902261b3837a806f1abc1d5401d811211d4239801d0e820c2418687330e9a02843f1876508e6007404484750e820c343a683090e6611b425b85670d990076044801d064624d200ec1f70142058c1f681d9011211b424880c105260c4449c831d0d3e0b3401b801d08aa241421f88c512e900760b184c9003a114c1e282f703ca06fc14b4293814211d439e87e30e8d07de0b183ed03b2022406081f705260c2449c873508d617e42d2429382c60fb423a821f0e5907de0b183ed08ea087c39c872d0e5e0c4449c86fb08761a7c164873107b20a4a0ecc46d09060fb40b1821f03b226044c3856712e90766060808907da058c10f84b708ea11b41b980a10b6a0c4449c843b0d3e0c7416686c90d961afc02583d904860b241d5857b0aee14e427e856303b209ec232814b03ed0b3605081e7040a075c16685370dfe1d2c3d083aa8b6b11b423a808907da12dc0b1821f06e61cf43638567825e159c18e437387da058c06089670e5a1c342ff86db0d8a1cbc1888939025e1bec21d82c90d3e1cc41ec87930b2e16d4104846508be0dcc1bc81b1036e106420787cc8f27154c387831c8d3f14641d7833e843f1f5c1e241ad83661ee440b4089843e11cc11f87330e56022425f8761096a1d9420b84c308e6258434f408988e608fc10f873308ea1d04060874d01121d8448284b3118e1d92044c473047e1d34025821f0e66028439584750e82120443983cb0e0609ac12183ab05fe15ec2bb80b109d61e2442683a30d9a105c0d64083810602240bc46f3911a0e8a10fc21f08e611b411f82c109010cf644b8888843f087c23984750de612443c9826f047e09ac007833d07261b8a10fc47308ea1bcc4888091043e130c11f872b12c212d43b284171032075a10fc49108e611d4379879304de087a3c9c23f0eef2214381472b8a021d5a379c23f0e811af63b782d30e8a1c1c18386f306c61af4171432d860e1dda01dc3e10f7a24343eb8887065a00ec1e2472784ae0eb2281c08f01da140c05b4723847a223a35ec6bd005216c238fc25704711bce3b187450e6e1c1c3fd826700720bec371833d0c970b8c17280290471124e2f8848909261e7a19cc12f08ea11b437982050e1e024404985490a9a1544325853b0a16164c0f8803107160ce426c83790a2a03b238dc8d704511c5e33588e70e611c5639b865d06d61dba14ec38b053a0e3a325c6ed0dbe192c36d86f10612202a389c7390cbe0da41af88f68aff0dac1ae83670afd1c3e10282228d8716fc3c185c90a72028429881d90d1308f4485463187da0fa426542c18ec60fe43b042bf857e1c8c16084730e1d0afe15f872708da204c389872b079618c4252887b09461b0c0ff871503da04bc3c9847c85871fa422f42279092089a160c2bf0fde1c9a103c14d09a504c60988206857f1a2439582bf0d860b0416188c88e2711c438980bb11051a2634487f68d731e6435c46898d121c3e41f871a8d130afc361847309561caa15fc71f0d120afc38d870f0e2e20fc39181e90efd1c3e15f871b10720f9440f42bf8d12205440787fd057e0b0423b8713001e213c38788650c61203e344821903d2203c391884f105920fe0b183ed107d061e0c381f291070afc160830290f70b04161849c90cb127c2548727118e1c52427c2bf05820c5445c45758486105c2ba4849839e119241cc3e11091207e391881388de213c41f871a8fef11b4391471f8e3e207c39184a70e5620e4253872b10261fda40fc71f103e213e23781630e35212615f82c3078120e60b187f6905707b4110481f902611bc38d481588e61caa409c3e9107d1ff623787228fef11cc38d47ef893e1caa3ebc90d110e0aba191c323061a0aba3e3c84f07b216742d687c58592117a3e1c7310142)) (q (ReplayFast.packedGroup 6 0x7400b8771055a15560b183e5058e209c11d453385d2155411e8423806a09ca1f1c01d002e1dc42388749060a156412c853303ed0de6003859483570ab4238874906f20f8c13381ab0846109c393472b88e212bc3a146e3860e099c371835d03ee156238fc8c50edd1be625184ad0ed51af639b876304d611dc3a2837d060a0bea35ac7370e8a0c140ec46af8f0e16fc04e80930ca31e64328892112791ab617486a384b216c22e5c2530b161d8c23b8745060e0cb6196853385ce0d0404885328b170f8c41487d9029610343d1450983f6223219ec12f060e094c19682e70682024419e41c9860e0724129832d05ce0d9c1ae837b125e23f41da43798c3a1c7c202420f8ee61d7c39d876d041e1d5201bc75d0e7200dc38443738da6231c3624337829e0cda166c72f0d5e1cbc1d5874a8577079c37d86f90b861c1210fc1d70a6e20ec2c980cd05de0822107c2f70e1504263af84a90e95005e00b8483003a0424255820f12a61ab41bc84ab110a087c13586bf0b020b24184800f0a020dbc36584170b5e09e62c5834103ed083e08484a9094e030406d801708f6007415d87ab041e1f4440b85370f021e842ea8487081a107c20b866f0e96055c1fa82cc841f030408480db094e005c25482bb0f5604bc463870d0db617fc1078733108a21cc37d82c904f21ad439842798576030408480db002e231c25384a90f56083c42288730df61ccc25583f504f2103420f88410cd509e61ea82c9090e20c43db85d5035e253c1dd856102ae261413c420f825e030406d83ed02c60dcc3988417090e20c42ed81af0d46083a1b9c163075e169215dc017021212a425380c101b6221410f826b05761d3c471812f06120bfc1b985490a110aee0608109043e221400b84a901b60aec37f85150e9a0c241ea85010e960bae20b856685770aec1fa847f079604bc44280c10212087c135801701b60bac2e5877d059211dc09784bd0c061c4436f86b5882e241c353848702a205340db81b10bb617642a985390b2624fc269c4d30c0b042c10445cb84d615d438082ff082e15243fc85098162142404880cc85d71ddc39582c9082e121c2ed85d50bb214e42ce859303ae0e8c1c88091047a0baa15dc12f0182042410f8885002e036c48685750592172c25e83d9082e1a9c24387b7036e06c42ed85d50bb20aec2a9853909d616742c9893f03aa00c402083a30412053411a810b09a5172e2e58477121a209c2ca45cb843e10ce413858685730b2409785370f02164c2a685d50722082448781310ae60d440d882b88213005c00e81090daa130c3c684330af21cea219c61d110a1e4a1a5c8530ecd042600b847b003a079c084873b118e205c3aa85370f0212fc3d085d50eda121c206886d083e105c35a875f02ae0b36457853082130074084876d07f21f5c486874908ee208c3b34109803a2214385801703ce086424184550992087c18c87670a0212041ea875f10da159a00bc01d0e1e0d2c35e80c1002e036c253849f0956260c30b86d30e4a0b343b284770e8e21cc384812f014200742e881d7112a010c29b8781068620ec2c9854d01da0824487810904ca06c42e542cd803a0d2c35e80170956127c36980c101b6129c4c1870f025e06b44ab872501420fb43d7857b0a6208f4456875d0756170a00bc01d0e1e005c3b9870b096612dc3028983127604bc0d68957059a1d7c1fa843302ae0edc11e86af0a610d2e00e8797093e0d2c25586d2869700743cb849f094e087c3b284770e8e0c24442826b001e0bfc2dc800b0a021d74058836f0e12260c1ea870f05921c94378861708f6079c09782090b2e16342a9853909d61f9c06680cf0122010c173823d074e0c740a688e90696243c0d084d28f2f221438783850c3a1e4e3ed874908ee1d9c10fc3ed02c6087a3c6c4c309561d523bec00f06de15242c6820886e709ac471800f06e62442387c70f10ba1dca387c49f09521d4a35ec73b093e1ce235cc12f121e04c447682230362041c23c84dc8bcf06cc48745cd88960f0a2e1c8170f02153429b883b014204bc2e8884d001a088c09882290b6b041c0d087a68b031f5436342eb86820baa2bac7970e05159e24387f90bb602443d745498efa1ae228ac74d08ee1cf225ec73f08ee1d5a1a5c12f0696088a21fc391066a09921bcc01d0d5a1b4c2bc86c486e70d041b785f086c70d9419642bf857e1faa1acc2bf1251070615f81c0800f0afc003420d857e0832088c2bf02210ce615f88a880e70afc03943378f1a075217bc34d0ae90a761ec87c485271464419418d882a05340a940ed8142079c42640cb80360baa00ec46d003a11cc3b1816308ea1d1406080cb08ba1c1c0c0875b01da02841d582430af615dc29c8789102e179c0f386770da2070c2e683cb07d21bdc1d140ed88da0074239876302c6032c3b780c108ea1d14076845d03021d6c39b830503b20a4c368818d0bb6175429c859d03b6179c0a58677038617340b883cb07d21bdc3fc83a3003608f4057836505c50a4e236801d01da1cdc23a8745060a0764239876302c6032c3b780c108ba06043ad83850dda1c840f381d70a5e1e0429d854d0baa0c7446a8489090e105410282a30f360d620ecc09101321f2432e40ed88da0074065876f0ea215e4236801d01961dbc3a8831d01da1b44239876302c6) (q (ReplayFast.packedGroup 6 0x1394048809d0132024c2e483410d3a19642a982cb05d10cf62378307067a0f3c3c380910132202c32c410b82161d4c3a7816308821bfc1ee847d0f0e17242df8091013214e43f3865703aa0dac449823d0aaa1d2c0a783a30a1219ba165c1fb11ce08f405b8222821704bc2aa845d051a1e1c272847d0122027404c80930b92171c2a9853909d6164c11181d50062042c0d0812f11da1bc43b5875d0e1206dc0a684d282170a3423e85c70b2604bc085834106d60e4432d82c90c9d042e146847d0b7e1f9c00e82e9047a02dc3ac865b029e0e8c2848674816f0684097847d0b8e164c47685c909d600c42df87e708e206dc165810b09fe16142838265016e0cd4067885b0f4d0b2e104838f0e02116c1d1428d84161d641ed870484170f741eb87008393058c11d82c683770b4c2bf871281670224238846f0e7a1d043a3874302c604bc05982af0dfa0b1c1ee85c10e7e11f43c384e5068216fc048809912fa0ba43f3865503f608f437940b3825e11c4237874107de02cc04880990caa0dac0dd873f07ae17d423e866d0b7e07ec3f3848f081a10dc21583a306f208f441741bb84a61f64417842708620de2059c12f08e211bc3a081630f0e1f7c28783d70bce243c01f873f0cda06bc3f04089838e005c39086ed0c261b443a8812f011202cc17681c908aa082c3838107013a024c14681d505961d6c3d2814d0006136426a852b0a0e24f42ed855309d6243c11181a103750b2e1f882ca851b005c39086ed0c261d440e380b305da1c1c0838093012204bc29b8781107615342ea890f0446121c24481a105460d041a286ad0eb624f420a84250a0a0a3429681bb837601a402188fa820f04bc00e81d70a1e14bc29b8781008614ec41d854d0baa03344878223090e1224448810703420a8c1a285430f9a140c20181f28417115400b80b305da04bc30986ed0e42172c3ad80010122027404c80930cba061c3c081d50f4a053400184d50a5624f42ed85d90aa6164c487822303fe06840dd807b0415093e1c082fc84170c1c12782e506820d7c1c6837b06de112424e4187860e175422b40c982be01ca000c12f003a075c29785370f0214ec41d854d0baa243c11184870912224449e841503420a8c21283450a0a0a34291852d0a8a06ec03480770416032405b85030002061a161c5e310b50ae600b87690906075c3c085d5090e1bdc2e5870704d606fa10fc3e91041072600b808909061332059c0170e8a11dc3b18163016604161f485cc8167005c3a284770ec6058c09786130dda1c843b480b30e0e0abc164821f05720b1c04e809303aa1d6c0a686a70a2213540d881b70bb213742c98377041102ce00b876908ee1d8c0b18483025e1bb439085cb07de1d6c37b85111062176c0d781b1036e14e427581d703aa02740a5814d02ea02cc3d44089802e1b440e3876f0112144c00b82d30ede1d8c23b87450ea204bc082870704d60b241ea81bf0122026432e8715112608f4351875b0bea19dc32581fb0776123c20682c3074506fe0eb85371076164c06688750411041600b84770e8a1dbc097801d01820724183875b037e0f342fa81d70cee14dc29a878109d2164c3c4854d045204c411181b1020a0b8c17281f7047a0e8c206848f03f602ba082c76f0c261bb439082d306821c541b3835d01e60dec08284010a861384075858904ca0ad41c64089838e005c3b780890a2712843b44089802e1b4428982ed0772005c3b781c7003a13e42ad8035011218c43ad80170e0e0f643a882c9025e184c00e85f50cee192c0eb85370f0220ec2c9854d0d720332325c0170e0e1dbc16980910132197438a81fb1126123c11e840d11f118c61f282ca81131854183826707de0bec2ef837f0112192a289c0170ea21b4409782d301821d142898707065e087c04880990e2a0b92289c0170da2058c3a8812f07de111c3ad85f50cee005c368876f0ea2185416985130122026432e871503f6123c21b842b06f620bc30dc255047117d60a781b30e35144e097801703ae143c3c0803f0a9a08a42f381af0cee05d40aa85b0888f0fbc165c8270b61071e00b801d0ee20ab423881630e920b2c22e870b038e1cec0508447085e1db2223c3e9039a05cc149814b0ebe0f6c42c442f87ba1e1a0e3c01d002e1dc416582ad02c611c43a4845d0e160864060842d0ee606043af881107b61dfc2e484e30eda071c29c83e90f2a0752216c01d002e1dc42388749055a117438580c102c606043af83db102217242df85390fce1b0c2fa866106d6123c20683a3047a224c05685588597007400b87710eaa10b43af82cb0e7610bc38588110fba0eaa217c01d002e1dc41568755085a1d7c165873b085e1db41f4816308e2144c3a4442f8142007400b892b0ee10b2e00e8755002e1dc4216875f08e21d24156816305961dfc3b683e9085e144c385442f803a10b43af80170ee21ca437a861b10220f6c357424f860e093a165c01d0ee600743aa80170ee210b43af84710e920ab4371870b10220f6c2e485bf0a721f9c361801d002e1dc415684710e921b8c38583db02c6132c318842f088e123c1b3835d05951b0e00e80170ee21e1c0ea8099029e19840fd867a885b007400b877108e21d2415681630c3a0f9441a870b0e4e1cec46387730d8611f41ee876d085a101444582388e4f) (ReplayFast.packedGroup 6 0x17540c684470a221d6a0c6c3850c21061e18b81d882eb007c00b801d0ee21dcc0ba873b0142205c3c385370f020f2c3d085d50a62121c11e840d073a0eb43af4175803a005c3b884710e92058c000830508821c2c1f188110a9216fa00fc0010946007a096c3e5076605640e44107851a11f2076c0170e0e0abc1d580b3858e1d6a04ec44d04f9024e1e583d9078e112c3b44071889a0f2200fc01d002e1dc4000842d0e7602841c288f30f0e0f5c1ee875f03561c2a006c2ad0ee100060e38001003e11bc00680710e661d340508895069a12943b24071803e11c400080c100e21cf40b1845d0dfe06041664071803e00342388001038e03040b184af00e2024c0508895069a1d1c22e8181051a1e1a049c4710e721cb439a80ed0efe06043984071838e1294006c01f08e211bc00081c7001a1d3439e872f02c60284082874f0f0e0f5c1ee874b106a1bfa006c01f08de00040388733001a1b32038c01f08e200040e3816300e20dcc097800d0e721cb438686db0bfe03b437d8107013a024c0c6873107ca0b1c1e1826108961cd409680b3059219ac23e84e502ae171c0d78565123a05d2076c835125a1cc4225877f0e6901c60e384a1003e11c40b180710142003436386cf0f0e0f5c1ee88bf0d95003640b85370f4214c43c0854d0b2620ec050812f0ba203b43c38229001a23b4111827100ee16d2038c163038e128400f80010d8a04b433580b30f0e026432981fb00e102ce39a84710e5a0f5c059412d825e007c000873508e21cb443385f501670f743988835057501c600086a9003e1cd4238872d02c601c422082ba80e304bc00f80010bfe1b6c38685c107ba0d043c3847d10ce139438b809d0b7a17240db81b10a76154c29c8101040e075200fc001038e005c3a88737014202cc00b875100021cdc0e3801f102e14dc41d80ed016200c4060807104d60cc417f4071802e231c3b7872104de04b200fc017038e000439b80a10ea201c400b81c70ea2000439b801f0da1054e1b0836d06f5007e00b88c70ede007c3ad8721102e14dc3d083ab025b170c289401f802e028400f80b38da201c6252871e803f0f9400b812f118e1dbc40b85370f4214c411e8405115a1da40d686768003071c000801f00e211bc0598757094a1d943bf812c816701c400f846f0002071c059812d895e1d82059c01f00e211bc0e380010e9a12943b280170062063c38187190dca0bb41e982c908fa1e1c2df85c701221e642b284890ae60d04299880480e3005c00f80310002071c3a88763094a01c405984af016f1d8c3ad870707a21dbc3b486f707fe0b2448384870d4e1edc0a585d5035e0eec0bd8561123902ce2578307002e1d6c3b787690dee0f342b3408983ae02443fc40718002071c25780170ea2071c000801f006212943b785cb04221da401c865d0132049415c40398e0e1d4416486a30b62056405686ad06820d7c1b4848906f617642c983b50712101c4604031806211bc238874080631d1423b8762803f00040e3803100e200e4252801f0ea500e603880310002071c044801f8182058c108845d03ca00e405e8181057e12bc146847d0b9216fc29c87990f0e0754244809102960d040b882e9003e08e2044c1c7000200c4038855505da0ee40b1821108ba079401c80bd057e12bc14684a50de2185c2dc87090eba1dac00582c908fa1e1c2e485c7012614e42b281d5029605340b884df007e157447f407b82c60f142fc823a80e300c400081c7002e1d4400b84a50ede0bb41dc8219003a03040b1821108ba11e427c870703ca14a42ad8181016200d43ad84af0ed21bdc16483d910e2121c3db812d0bb6068c29c87a5037100c600081c7006211c42aa872b0e7e1294034c77f0e8d00c600b80c102c608440f285b1095e18c405f875b00e212943b786f7090e176c29c87a503ae19dc04c81c30cba07d42f74001811211bc23880b300021b0435d85f30d921b34363845d0d7e155436583db08fa138c2e485bf0a721f9c3cc80c70f0e07542438489082a024c0a6834502a5000e3bf86ce800302cc044847108de00c4305874d0dca1c6409780b70ec200043818107013a024c0c6875707e210ca000c12f016e11c423787410e321b94305801d031e1d5c0008091013a024c0c387810f66075423e814d073e000c26c84d5090e20c429585850bb617642a98593044606841b88917068a01a403d88ee816f11c423787410e321b94305877f0eae063c38183d3016d063e1838253065906361ed847d0ca216fa018c1c7043e00c205bc47d0b8213942e485bf0b8e0d441a285530f32164c16f8605044500c6044833d016600c43a7877f0aaa1d2a018c45d003a04bc2aa828d0f0e11f42728091013a024c2e485bf0b8e154c29c84eb0f32164c11181d50062121c24488ed031e0d041a282e9047a02dc3ac86e903190cf6059808908e2071c0b181bf0e7e1dfc0828742837f162c15782c68167071c05986d3037e128436741bf8166022423786cd08e21b1c36985550d961b242f986bb07ae1e1c23e8091013a026404985c90b8e192429c856506d6202c0ea82e9060e053411e86bf09be0b242ae84228167022423781c7016606fc165c4a10ec906fe10f81c6821711c4250874681670224237801d0166042c3b2874d0ec204bc19e826b0e060f4c0df847d0b82))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec0f285b1063a157c0268707016e0c2c39b80c30eb6043c1e583e90ed201dc187875080ef090c0ff82c900ee052c0b881a50222085c06e811701220c0c16d82610aee13f413940778592090c03b83a7087616841e485650c99043e026816303ca01ec15b811101b9030e1f283ae816f013445e80df0222028601381708127000404986270daa11cc23a86cd11d61b1a049c0930142030c19380b6820f21cc076c26b10a1030e193823f003902860498001002e256c1f685908127000404980a1017f0c5405bc0bb05fe1204057c3ed07fa09aa050c0010c86005c1f6893903ba0814050846b00f502860008017012602841f6831103ba058c34f86390c5a2434319893908760fac32186370bca18a4264863d00ee052c0a78173067e18840d3806703f610ac205819a80ef0b241ec82430f8e0e9c20c840f0b3216842ce853b0bba15942d681ef092e09ec232819f00ee15aa050c001047e005a049c01d07da058c4ad8063847e1b741e2403b86820d5417280a90cb900e61648243083623e200fc927123608ea00ec94d0695005e4aa8642801b0ca436e825a80071ef4190803a8003007400b800103d6079c3b886d10962005c00081eb0ea2000c3b181e70da200743b884af094a1da43b7800d0eb61bdc1e68907090e074c2e785db0baa168c28f880d0b3a21f41d180b7047a005c0018031000207ac39b81e70da200743b884a50ede12bc3b48763120e053c33b81d302960f342d8800b0c2a09bc02885e102ba057c00f838100e601d4031802d015a197409287bb0542017c469824a803f0c1c10882fb04c20ef421d849c801b005c00081eb03ce1b4400e8771094a1dbc3a8800d0af21cda006c751094a1dbc108801f0e0e12bc0068768803f16c40ac81b4801b0b2413480390cb9000e00e8017000207ac3b881e70da2000c2588750800700040f58017018200743b881e70da208440068163095e16c40f283b900060bb422e84f90e0e156c01a875b0ed20f6416484a50ede1bdc17b88250f6e23e439b865d087608f4056849d05ea0b9a006c16303960602001c00103d6005c0f386d1003a1dc40b184a50ede033421d84af0ed21d6c37b84870bb6175c29c856300060a743834003802e00040f581e70da200743b8821102c6079406080bf021e044c2d883ef00a201ec15b8177045e052c01181db01f2026432e40018002000c258800d0006000400e801e806f058c22e8180803f0ab40b184710e92187410c8385098a0e1c08f876d0ee60a4c3bf875e801b000c0008017003a12c43b840038002005c00e8003001a007c23780370eae024c39980a1102e14dc3c087a10baa14c425187650f0e0e7424340938006000400e8017001a12b40018001003a005c006803106fa0c1417d826b003e11bc2518765006e1d5c3b083cf0a22105c2ed85d50a7216740eb83a30122026411e88810cb100de001801f08de000400e8017001a00c41be80c1006e1d9404987330142205c3c385370f020f2c3d085d50a62121c11e840d076e055c339841f095a1d82049c30505f609ac129836307ee0b9c41380ae803f005c01b876f01261d6c000801d070a030c39b88170f02175400f40c3806e024c00b80030ec6000400e800d05a61af425680170ede1d6c00087690dee0f3428885db0baa14e42ce81d70746024404c823d11021972049c017000200741c28611002e0004001801d001a1b4401b876f01261cdc40b87810baa1534297853b0142184c376872106ae12241a4831d0202121c2b9841d119a088409582010f99024e16985cb0d7900de00b800300020074251800c803f1444308400382c6007c0ba809308e2000c01b86c50d8e028440b853708821e8435f83ab0d961ec4225842f0d9d00de0b180ed088200dc225810701860a340c340c382c60f94163826101861cd440b85370f021e842ea85310e46121a061c3e5031a0f7423e87870b9216fc2e385530a721e642b281d5090e052c20683b7047a09dc13980c308b608a20c6c6fb102e14dc3c087a10baa14c4243823d081a107c40e8668820f1c2439c876b014210ba01bc00101da11043d884ad006e041c0c3c1870f0e1dfc0508734830f03043e18786820f12b414640ed88e21d1c39680a1102e1e1c29b87810f4217542988487047a10341ce873f0f622074225866d083e1d0a066c3c906ea0f0a001c09302ea007c06686d30006112c3678555116d000e0b187b107861b2c1f48002819b058c00080ed060a117406685490b7e061c2258555020d061e00083050a9216fc0b1885707850336000837d060a0bec13082fd01621c240c381d70a6e20ec2b280cd0232048c32f836507320b8c162823d0df20f741394187860a024404c87c90cbd03b62388747037e1cfc07682af025b1dfc3a183e9116903b623881bf0e7e0c5c096844b01da1d0a096c3ef078503b61eb82ea812705d400f80170ede024c39b88170a6e1e840b1801701da117438383ab0a621d6c11e812c81db205c3c085d50a6e1e840508001002e007407681870eb614440c641878f5a16a2049c0170ede024c17682d30002005c35a81d70f021754318875b0a221832049c01702c61dbc0c38707055e0b1c3ad809300020f141f487690dee14442ed85d50a7216740eb83a30122026411e865d06ca0ba20c3c001002e00740c381d70f02) (ReplayFast.packedGroup 6 0x4425d87690592000431f84750e8a02ec3ad824307b20314116803f0b420e8c20d867702c6182201fc5650f4209ec16d803f01220372062c0030002031431f40bf88ea1d1405f80c588ea226c3a240bf81761854106822d0b62077c02483c301ba0a6c01483ac81670b5c16c823d012222841d940b186820d3c32e81f9014e03fc00c80dc8153000c00880010c7e1dc423a87450176185404e820d045a014c070409d8c2a07942d88165117a024e09f813700e5005e4a4876c8007004400084ab0006005c00e8315020d021e4b487728007000400884ab096e13042618219000608fc0498315061218f404386408127256c481800d06520c8410784750e5a25c439f82f70df9021e31c86370c6618ac17b862c801b22743aa4003800212ac26084c30f7a000c18a803680071ef41f0895b00060032042c157100101f621a842906f501de458834d0125015e49084dc807b04e40394013894e12a43a7401180ee000401e86150c7e1b4400980bb063a00e43b1805703ca01f419c830b06260c3c39b870700221d4202bc05702be000431f801300721d8c05d831d0c2a0c2c189830f0e6e1c1c1358751002201cc1c0805a8023000431f86150c261bb403a806d00a6020c32e812901460d3c16c87a10af6203429b85a10a3e163c0ed80f710b6052c0088769038205ec1f8875b0916053c0a682a509ad020e09c80dd00d7029c2d8405782be000431f80130176185402e805301c2015c0a0875080af1854000863f0026057c02e80bb00a6038409c865d01be024401c805704d6249c180873706de1e4202ec0bb049e01ca02bc0010c7e004c05d805901c2046406f815d00721d8c18e8075010e021409c865d00ae052c0bd83cb07ee0fec3ad87690b6205340a781510122000431f86130dda1c8405580290e6e0a0c1a7826100ba075c03584190742135c1cb82dc80d70d3c035824709ae145c28d851f0a76168c2b183bd0876020c0ff821b04061274230836f01d60cea041c1f103de03a407580e709aa060a035c3a30fea0b7202ec52f0a6e168c27487a1077a03cc07b82dd088610f407580e71295015e000863f0176016407081390cba021404380750232037c048815d03b614bc29b85350b4613a43c485b10122016430986ed0e4202ac0138029088a1cdc0bd82830eb60d3c1e583fb04c203cc3b483bd01d6039c22188e509f500e605d82ed0c2a12441dc816309f2079403e855b0b62085419c830b06260c3c01a804d0186043c28687370e0e1d4406b875b079619dc01c87688027000431f86150062058c04080130ea2015c3b7805d0172048402981410226035c33b8769083e121c2ed85d50a7216740ed809101c60c6c19287370e0e0abc2fe80b280bb02a401840578026128c3a84013800218fc018808102c61d1430a86130dda1c8404e8013016202e43b7812100ea014c089867701ae1da40d980bf083e1fb41f78057090e1ffc041831f0b9e176c2ea8519069a1f8c2be8527101a1d6c05280a3012e064416b823d048e0a1402e826109ee13cc17884d506ee05f4035405782c6014c089867707de015c3ff80830ed21464145841f0eb608f44c484868103058c30a808103ca16c419c80c30a1a03143ad40818296058c30a80b90242044c040867707ca053c3ad40d783821dea04ec03102c618540f285b106720334087850d08960fbc33b80bf0ed101f630a81e5016e16c2009c0010c7e00c40b1861509421da405480b9024201d402981130cee06cc05f83ef024a1ffc0bc831f013a034c06b851900fa1d6c20d8013053e1972009c6130dda1c84078815301f6039418e80ef0666004c0ed80a5012e05140f881f30402080c0bf878e828b14f429f859d0a4a0ea412384d0802714bc29a853b0a4a1e240f881930752080410182a1002609d205fc0310e0e0abc16482c70eb60f6420d80be824b014c0b183ef0ffe020c145802b0b6104860b18073023f113c06641138a1a16c205fc031074a16742d6845f08760332054c16303ca126406640618e6e018418582e7011302ac2d8403b869a1cdc185803a80c31a8c39b40558ae60d5c2b6403d80ee00f405f849f094e00f424880010c4e036c32086a50c7a01541e583fd07ea11fc31686390a22105c17b85db0c6614e404440558002015431d80db121a18cc1a684890bb614e40eb81d5014a025c030863905ee21cc3164061921a18cc1a684890baa20342e7853b0bca18a431783f30c5a0b241ea82c305ae08f413f86b7022e189202ac93902c60fb424c8569047d00f6254803d0a2a00041d88581094e127c471895900aa0ca4190847f0aea211417b834d097a12242ed85d50a72203416b823d01520eb41d9840d02b208941ea8586805b0564030802c8153242c0ea4055807a160424f8959094e238c28a80010762140425e8511082e17542ce805507960ff41d18575047a0b24121884505ce02a4170880880ab140425e88e30a2a09b43e0884505ee15d402c887f0512097c0148251028a015415e403d807a018e0b183ed00c500f600081130c720fb424f864101b6058c253863d0a22176c29c81d5029605dc1e2803d047d044e0b183ed058e0ebc11d405580aa044a08bc1210439044e09c80e28127176c2ea8539101a075434482d680ef000404987710dda184c30a863f08e611d43b1874502c6)) (q (ReplayFast.packedGroup 6 0x2942df85c70f32159424482d5069209dc03c805509de0112016c0150032000c23884ad0e8612c400184710d8e07a4000863502c600b40ff805d055e0b1c39f8069004300642518015805e008400c80030002058c00a821103ca02ec01b845d0c6e190431c862d00e212bc31e841705921edc21d80a8802b058c01780210032000c01d80bb0ae20854030855f003e01c400a86c90da616bc36586bf0d8a001402682f701ae1b3a01dc163005e008400c80030002190431381e9007618e43bf81050c7900ee00181e9004200043208637003220d43d8862d089618f41ee847d0b7e00ec3cc88b10c6500be0108019000611c400086350e8e058c01782110ae2187c05c8121002201842ca813f033201ec066872b0e7e008c1e5843b082e229416287b6805f000c238816300421d1c000863500321b1c0f4802d03fe017415782c7025a1cfa016c001000611c431a8019005a15c430f87430172048402980d68043006425280210032000c238846f00020124027821502c6157c030801f00e2005436286c90b5e1afc365800500160134121833901ae01d428686cf0cce0b2420d86ef006900560b18019042608540ff800303d2020400a808d005e001402680d70e3a1ba4307803f0d6500be119802f0a8e00fc350408d8b4a1cd4002804d01ad02060b180190e5e1bfc2dd874b000a090c19c878b0a1a053c3374071879617341464015800607a4105847d0b7a172429d85530a721dd4038810103e207540eb81ef044204c4046814b002a067c0a481af0b3601340b840718cca226428686a0803f02ec185801e80c3058c06181c8809f008444d80498042120c00c800308e21b1c30187110dbe1cf40f4810b0e8600b40ff82130d56013c39f83d700ba012437e405d82c607a402c83ef0ffe05e40a581af11a20b42027c16307ca021428c81d0805b000c2388163003215c430f80b90b2a048406680c30a1a10ec39f897d0cda0f5c20d814f0dcd008600c80010042129431340218002058c31b800308e218d42f286290c5e00640f4802d03fe18940278633004218e401f83db07ae18b431e844b125900fe00181e908fa1e1c2de85c9014a025c29d85530a720884111811703a900863d8803f0041013e000802d0c4a07fc00181e90c6e11c431a85e50c5218bc22e85550c5a18e41ed804988fa1e1c2de85c90b7e14ec2a985390fce07c4110822303aa031c0468116805b000c0f4800102c618dc23886350bca18a400c84a10c7a00b4319803f0c720f5c23e87870b92171c05280970aa614e42b2813103aa05343f284ed008a1174316824310f100fe1f28835010a18b431083dd059206cc23e86830b8900b600080030032128431e81e902c618dc238863508de11742aa862d051a18e423e8787059217242df85c70122154c3f385650262031c01f8035047a0ba44178367005900d6139827b006a13c4022403f889a01c424e826105e61f2c139403b8002000c23e87870b6e16fc04882590f3222cc174402d800e16da010c44b0c790066001847108da0004321861d0e9202ec00c8119005a1b540f481630ae20084088876d052615643af804d0bea05c40aa867a805b024c0b287f08033000c23680010c8611c43a480bb0c3a00640b180110ae2083402985d30142156200cc00308da11c43a480010c8600643b68021817618741f4810f0ab10066001846d08e21d24000864308f6115400c830f09950066001846d0002190c2388749017622f42ac401182c60d62001c001000618fc30a8011003200c43b184730ee212bc25280bb0ed21dbc2d880210eb6241c0a5814f0cee1fcc02681c302f60ffc18980e1027e0172010c003002200643b184730ee212943b780010c7e00c410880bb0b62079425887510c2a00ec03084890baa2034010813f026e0322010c87d016602440b680dc80330004001863f0c2a004400c84b1095e12943a887690ede0084016875b05ee1c1c02c83ef0073058c1ac8178805b000c008801909621d44252876f00420d34000863f005a04ec465865c805b000c0088019096212943b78021005a000400180390c7d00b616980030ea200fc195881b007e000c000863f0c2a012406c80b90b62095c3f180a30cba00b4090404981ba013c2d8403f8022000c10880010c7e185404e85b1007e206c071403f8172013c02482af00e6078c22783c88043000c0088019094a1dbc2578737007e1bdc04080030022000431f830b004102a61e482f90939020600180010c7e18540088081027e04dc090408180061d6c39b8769000218fc054831f0e0e0f64040859e815316c4055804d01c500fe001803f0e6d022e1bf849c807f000c3184021842202ec04e40198002000c31f861500221dc423a8745017600641878143013a0384029820c8033004400080030c7e1dc423a874501761d44054830b06261cdc38380190ede131c1a6848910ee1754051880d0cba1de409d875b07be02cc2d840198006000431f877108ea1d1405483130e0e0c2c39b87510176004430a84bb0ed20b2401f80bf00320834116822b0b62012406e80290042009c04582ab076900660018751000218fc3b884750e8a02ec008861503ca16c40b283bf06060dbc08a80930002000c31f84750e8a02ec00880b1071216343c182d90122028c06e865d003207e407c403f8006) (ReplayFast.packedGroup 6 0x6cc2f383d51211021e04b80330e72129c04b803304321cd44a784a910621cba023c0330922129c3e880470e69021609780330412216c19a84db0b060d6a02ec2c907aa119a023c41f008d015e000868a808f06cc418403b8002198a019c03b018200cc06d803303da015a019c001008e00cc24f84a309421a3c34a812f044615343d980850d2d011e023804980021a62023c049095212b400086870bd61a0434b8695010a00cc2e485bf0aa61e6402340498092005202ac0010d19011e1118221023a011a024c0330f39011e1ab805d05bd00ce019803b802e016a019c001006607b40248696806700cc050804a8067005c023867d0406080425186870bd61a04347812f013e028434b80870b9216fc2e3855309d61e0c3f385930262179c270866300ea16240468647007600cc1a083430db2239c13286910412103c02a83a2806717041c5809504ca00cc04d88da8143127c023409f89421a5204ec46f0d2d026e067809f0f4d023604d812f10c211f441e81b70b92023428f808e808f011c34c408f869e03ca023c017008e016e000869a8093030406d40478002011c02480c10d0e1a3c097834d011e080410187e30be2122404f85db0bb213ac2c9805b094e1a5442d87cf0f4e036c17780ce809711c434b40478002030402580490d1e0d3409785eb0d0e0b4c060805b094e1eac0478201040612242ed85d50bb2154c275880d0b26243c098809506e2216c01984ef008e2132047c1dd00b7012424182190d2e1334024868f069a04bc0ff85f108de0dbc349844b0939012600080c10092012e0f680db0d2d01260258471095a1a5402586810bd61a1c02480870b9216fc2a98799045201742b983570a3a016c100867c810f11f423783d707ba1a4c3488685003206a2024c69503420124101867c80931a042f586870092021623e846f07ae1a4c030869080f311c4346404b89521a5a024c1ed0b9216fc2a9879900ba15cc1ab87cd05be15ba00cc69304ce1a3200bc46d001b003404b401580021a3a006c04910e600342598016801b005402483fd110e012404280c102d221cc0064015813a0124248821912620c4400c8086801b027404284911096124400a800c8093025c025804880d306cc0a7807880970004025808e8093012404b405783ce1a5a024c0570092124403080868093015c03480a107ea124410c80490fae06a400e40a180d2015c18c850080d300040348057010a1a2c23980c10922086403084c901421d32034c05709220fd403485910039015e00086990d22015c0538491043211cc0528069061209ac25f8481001e1d841e58393082e0b8c243823d10d5029e2488002814b0c24052801904d5029618480b480af000404280c1013a1a2c34c868f069a04bc02b8492814311a400a409d897e11cc00b830d090208fc02582c0802f12440258016812f000434b402b805608e2042c001010a1a5a047c4b30d290216239804b0922188c34a80030d260c543df404b800211b4047808500961a5c23984750d2601a40b1803f07da24e43478061059210ec097869107b2089c0d785f90b4d023e1028924811b040c04780328097023404282190096079c0c284b50d2d023622a849104320004239846d0d2e1a4c03484c8810b1244239846d0102000434b869311d6000a040c0010c4501d633183cb07ae01d203cc1e70dc1001600280b680ef0014087402d800a00b2012c2b1004901d6042869080e306dc0938228808f027c02380ce80b7047402d406982c60fb411f8323078901761a4848880b704ac27d40578c46015c0f6869680af015c3114033806617ea02bc04b08d21a5202ac2d504921e9c068404f8f0a1632024c90d07f21322022c3d908360b242f4403f8d1a21cc342403d8366218c42d403b83f6198a012c02504b900de0b183e50a321ffa01ac23b10a100be0af8170805b013405380dd026600f2010c61f0192079200fc3830605006624083e7099100560978494800725bc000c015000611bc00c874d055a000431d847b00620c3c4554019800611ec00a803108de000431d80bb055a0064108861f0b0e007c39987f3009a024c25280dd10361d9200cc00308f60054018846f000218ec15680190e6600843ab802f0ec200b4189870312820b2a016c015000611bc010875708f600c4000863b00321ccc36681e9005a024444a8787069e0f2c1ed86590e06029c02c823b04bd00be001846f002a00843ab847b0062000431d80190e661b3435881e90e321b9430583d7007e1e1c23e82030402029404b85c90aa614e4098805703a90086001846f002a11ec01880010c76006439986cd055a07a4010876107e2128403b8764805b02ec06f805901d90086001846f002a11ec01880010c76006439986cd01761ac40f487190dca182c238802106260f4c1358703007e1e1c23e82c903fe02942e485c703ca154c2b2859300b604c41b7803505aa0e22010c00308de005423d8031000218ec05d86cd03d203b4366805907ee037c0708091023223340d788030d39006605d830b124e09ac02c80df015608ea00ac015003200b41be802101760c3c17e40218032005425884ad000218f400180010c4e07a4017863900421dfc320402f800600043138163002a00b400c84410c5a0f740f486290c5e0b1c13084a30c821554319878708fa))) (q (q (ReplayFast.packedGroup 6 0x11ec006834f00d216342d987d28007002400183090009009e01386850622000c004c011095611ec00440298d1600cc3114009801219fa002c47b005a0014311802b005219fa015c02b005e120c23d821900120472016c0f901da00b2017c47b0982129c016c67f001a1a6a015c69908f6127c3e9800d00b500a6255869b08e602ca013c8070d09007e252805a8023188c002c011000a11dc031401388e20012008c04b000b004400b80010d36015405d80050626004c04380a5047601dc0508011003e07fc013830b00021a54342868b0192084c286802d0c8e198c094834f0079004e02a8005062a004c01485b08027015405d8303002600a6008800100aa005c05d8303003e1a6c24d846f014a0252009c04d0016007c1b78055000a0c2c1898315004e07fc00880bb001a1c1c39b877101920c74041865d02521ed42c687830b2e1cdc30986ed0d2e211c051834f0a72150428f81db01ee023c07481ef0316004a002c01f00aa02ec0ef80050069009e02a810f006a0154087801f0176077c002401f80aa007c05d8029016d007e18a8873003d008e000869080230044020401f817602dc0438850803b06f40174011802211bc00f80bb0fe6007404980e1062a025a00fc01f0021007600e816700a603340f2401f803e11dc0088745095611cc3a4401f88de004200ec0110046007c0b8817b0132057c0f181df0462038406e847f004e00ac1fb83f1076a02fc00e846f01121cda00ec031021e03cc00e403185a6123408d8117011611bc035807d03f900ae23f8011023e11fc00884af011a011c018401f8022007c255802980020272013c02901b1007e0638137004602e406e809101b605ac0e181cd002201e401483b308e61db434d875f09ce19ea008c0a50022007c0b88023809a01e200fc011003e05bc03d401f807e04fc0368023017602dc06e8211004e08ec06b801e804700fc09f806f0022017405280b5004608440f0845301ba009c0684023814a02d4015803f027e01bc01c809f006e004402e8059016e08c401188a501a6038c01380d1019e114c08880f281a7034c084811702220aa4174403f819a02dc05c80bb00e600fc05b80bb000504b614482a7050d04ae14882990871048609087cc824f04842704125824213ea062c1210f4d02a605480c482430004343411f88e6217a08ec3850991046e1c284c6822f0e141954115870a051a089c385065d04461c282ce802b0c1400a410f861e0052085c325002904261ca8014820f0df400a410586ca0052081c4b900290406251801481f3130c00a40f389620052078c30d002903b6254801481cf0c5c00a40d5838a06f403940998126057c06a87f280b3026402c8038810b080c08d8222808f011c04240df808e186a015c0470055004602380108127011c0494039808e00e206dc04706b10366023823881af011c14a40d1808e0a5a067c047051d0336023820c8193011c19c4073808e01ca063c047057d031618382fa803f214405d830f003d01e600085a6807f00fc03c405d80ba01e2061c21f00f102fe1dc845080c7018c03c4037806e01e2008c01100f100c61dc803080c3018403c407b80f601e200ec3b9003902de2b8807880ef01dc03c4039807201e205ac0cd00f102ce11f80788163060403c40af88ba01e2055c5df00f102a61338078814f113c03c40a582c601e2050c3e900f1027e1f6807881330fbc03c4095879201e2046c3b907fd021e1dc826a810b016405d80850fe6024a042c313114d008e0ca802302b501e6000869280d30d3c434405d87d201ea027c00100f1011e00085ec8013030406d80088083000433f403f82c2047a007c06f0311002604b849f0002025c020800909522214253800f0d321a3434786850d2a04bc164803f0bda07fc19c8223038a152c2a687990ac21444348815707ea01840bd85f70d2500fe253869509521a3c4428685059204bc01f86910a22105c1ec85d90f6e164c21d88c1041100fe1fa8410801f129c25482ed0612243428080af001e0dbc34c803f0d1e1a5434885a70592105c13c4045810a1a12020c03300ad004e0a484ce8013002404b84a90dd6129c24f804709220fac4428069013e004c022805d07360102022c6790cde19a433183550132013c42d4041806606cc114854b0a9a15443cc850b0ac2164c0438045011a025447683530e8e1d94384869908260d1c13180410ada09042ab824c810f25e4387406987d62214254849f09220c24280809f0026021c02ec05d00d2042204fc4a70137000434a40878cf219c43378669010b105c412406980d21a3a02ec1b30bce153c2b180450eba106c02e40138026195a023c097093e002401986530cd6025c2488739094e1f4439a804586aa107c12240138066194c32f8645083e06cc2f3854f0ac6221432782c908ce118c1e583d508761f5c1e086588013025c24f803b012e004c00484a711461dac20d875c80130fd425384a9008a221441380f10b76002420f85e70826108439286f10e1215442c98084808b00cc02387388027025c043809b094e221400980010d0a1a5434885e7039e0112009c097010e026c25488850e96004c37f83d9066e1a3a04dc4a7095222141fa88270fae06a42dd808d8002023202ec70900ba1d9204ac237046a1b5c12086e4811b1a1434a86930592) (ReplayFast.packedGroup 5 0x11bc0018063012d003600f80038082000c005400780da001a004c0090045001e02080030102013400380110081002e0408013009900261eb809a800f013c05d8054800b11bc02340038002005404d80090cfa001400c85c50ac6171c2c985c90a3e154c2f58681004e00cc02b800f0246215446a8071010a080402c8229024a0d4c02e84f50b4e002c02f800306820d9c1ae839101ea001c22d845901d6100400640038002009c00a809b0cfa00642e48553001e21542d3800b040217ac0388085024e162400288d500b2048c2e3859309d600cc02b80c103ee000c1378255018a2404174400380061a1408982c905da00a2007c0010432002400284830066015c060806f006e123c00b803d00b2169c03b803900a601ec0868115001e00aa00ac005002e0192004c0010cfa001400c85c90aa6009c004809b020604bc111820500c90026000867d000a00642e48553004e011c0d985e71056081402c40058002169c0008699001200642e385650b7e1e642e485530bd61a04013803300ae19f410088e9090e12241a082a3002a224443780770c0e0ba4348823d04aa105434280050242010c48940158066000400c85bf0f32011c02b869909120d040fb8015009d002600080190b92154c2de853b004e00cc02b88550446210c03b81190096181c0fb82e90012009401d80e503e219f2029c0770376014a02ac01500aa0bf201dc0fb007501ee07e803a806f00dc01d4079826a00ea01cc039007501de056803a80eb04f401d406f86d600ea02dc49d00b501b6079805a80d7029c02d40698422016a033c4af00b50196250805a80c712ac02d405d80ea011a002c005008d0166080805a802300040084055820e016a029c0ff00750136000804780061a5a015c047005e00aa016c02d0075012e082803b8002191a00ec01d0075011e06a803a807f148401d403d885600ea01cc067007500de0fd803a806b070c01d4031833a00ea017c155007500b60fa803a8057065c01d4029887e0e3a00cc01900231a2c0198010803300a41e580030d2e11b434d846f08e2013c015868501520064183837f0156180406f85a70502032c096402b80061a5c1ee80c30d2900a6013800308fa1a5a013c0030d2e07b4008400d856a117a004c10b01ce00a2002c69107b61a12001c003005e1a52001c00300121a6c00280f112d9000e00880090d3611ec00687d300121a6c015864700061a2c060802704de11ec006867f069a0bdc348802d090a1e64001868b00121a6c23d800d0cfe009c13780c10056191c17b8691005a16ac30c80a5016100b6206841f00ca00ea015c0030d16002434d80270592)) (q (ReplayFast.packedGroup 2 0x1d403980210b4e00e4017802b00620074204812b00a201fc21c80ef056601ea007c0670d29003600680488013001c0268001001a1a640118425001e000c0088695001201a405281e50b4e121c2ea804f0b3a0e9405780bd02961a14063817103320bdc00d80730d161fe403582f500b500460338002801f) (q (ReplayFast.packedGroup 1 0x14030800308da0132001c00d000e000c00080470016008c0088695008a11bc057804e8007000c004800d0002003c22a802d090600d4034803f00f2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376157 : (runProg 6 (evenMask 217) (s2376157,get4 s2376157 0) p2376157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h30 h44 h58 h59 h64 h84 h89 h91 h92 h122 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1276 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2376157 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1555,Z2700,Z3922⟩,⟨(R u71 Z366 71),Z1865,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4020 u90 90)⟩,⟨(R u7 Z707 7),(R Z2221 u123 123),Z3390,Z4108⟩,⟨Z1032,Z2427,Z3742,Z1032⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1628 u30 30) u64 64),Z2769,Z3941⟩,⟨Z456,(R u37 Z1912 37),(R u128 Z3292 128),(R Z4052 u93 93)⟩,⟨Z768,Z2265,Z3488,Z4126⟩,⟨(R u7 Z1137 7),Z2560,Z3782,(R u7 Z1137 7)⟩⟩,⟨⟨Z156,Z1724,Z2811,Z3958⟩,⟨Z546,(R u101 (R u71 Z1999 71) 101),(R u128 Z3308 128),Z4068⟩,⟨Z802,Z2329,Z3596,Z4142⟩,⟨(R u84 Z1215 84),(R (R Z2641 u113 113) u123 123),Z3860,(R u84 Z1215 84)⟩⟩,⟨⟨Z284,Z1765,(R Z2881 u64 64),Z3979⟩,⟨(R Z597 u92 92),Z2158,Z3328,Z4088⟩,⟨(R u84 Z950 84),Z2365,Z3654,Z4158⟩,⟨(R u91 (R u89 Z1379 89) 91),Z2675,Z3883,(R u91 (R u89 Z1379 89) 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1563,(R u101 Z2736 101),Z3928⟩,⟨(R u71 Z370 71),Z1869,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R Z4024 u90 90)⟩,⟨(R u7 Z723 7),Z2252,Z3433,Z4112⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z2456 u44 44) u64 64),Z3757,(R (R (R Z1075 u69 69) u81 81) u93 93)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1632 u30 30) u64 64),Z2786,Z3946⟩,⟨Z479,(R u101 Z1933 101),(R u128 Z3296 128),(R Z4056 u93 93)⟩,⟨Z774,Z2269,Z3547,Z4130⟩,⟨(R u71 Z1171 71),(R (R Z2566 u49 49) u58 58),Z3826,(R u71 Z1171 71)⟩⟩,⟨⟨Z178,Z1732,Z2834,Z3965⟩,⟨Z567,Z2028,(R u128 Z3314 128),Z4072⟩,⟨(R u1 Z817 1),Z2335,Z3614,Z4146⟩,⟨Z1222,(R (R Z2646 u113 113) u123 123),Z3864,Z1222⟩⟩,⟨⟨(R u7 Z304 7),Z1813,(R u128 Z2887 128),Z4005⟩,⟨Z605,(R (R Z2168 u105 105) u122 122),Z3337,Z4095⟩,⟨(R u84 Z1002 84),Z2373,Z3661,Z4162⟩,⟨Z1407,(R u84 Z2680 84),Z3898,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u91 Z1586 91),Z2755,Z3932⟩,⟨Z440,(R u101 Z1891 101),Z3211,(R Z4028 u90 90)⟩,⟨(R u71 Z739 71),Z2257,Z3439,Z4116⟩,⟨(R Z1098 u30 30),(R (R Z2461 u44 44) u64 64),Z3761,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1653 u92 92),Z2796,Z3950⟩,⟨Z493,(R u101 Z1938 101),(R u128 Z3300 128),(R Z4060 u93 93)⟩,⟨Z778,Z2275,Z3564,Z4134⟩,⟨Z1191,(R Z2590 u113 113),Z3830,Z1191⟩⟩,⟨⟨(R u84 Z183 84),Z1751,Z2855,Z3970⟩,⟨(R Z572 u44 44),Z2061,Z3318,Z4076⟩,⟨Z884,Z2343,Z3618,Z4150⟩,⟨Z1232,Z2650,Z3874,Z1232⟩⟩,⟨⟨(R u71 Z330 71),Z1834,(R u59 (R u57 Z3002 57) 59),Z4011⟩,⟨Z652,(R (R Z2192 u41 41) u44 44),Z3359,Z4099⟩,⟨(R (R u84 Z1017 84) u92 92),Z2383,Z3670,Z4166⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u84 Z2686 84),(R Z3908 u93 93),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1606,Z2765,Z3936⟩,⟨Z452,(R u101 Z1901 101),(R u128 Z3246 128),(R Z4032 u90 90)⟩,⟨Z758,Z2261,Z3454,Z4122⟩,⟨Z1125,Z2483,Z3775,Z1125⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1692 65) 101),Z2800,Z3954⟩,⟨(R u91 Z525 91),(R u37 (R u7 Z1973 7) 37),(R u128 Z3304 128),(R Z4064 u93 93)⟩,⟨Z795,(R u37 Z2291 37),Z3570,Z4138⟩,⟨(R Z1203 u20 20),Z2594,Z3854,(R Z1203 u20 20)⟩⟩,⟨⟨(R u84 Z187 84),Z1758,Z2869,Z3975⟩,⟨Z581,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3323,Z4083⟩,⟨(R u84 Z906 84),Z2351,Z3645,Z4154⟩,⟨(R (R Z1312 u25 25) u58 58),Z2659,Z3878,(R (R Z1312 u25 25) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1843 u44 44),(R u59 (R Z3024 u27 27) 59),Z4015⟩,⟨Z699,Z2214,Z3382,Z4103⟩,⟨(R (R u84 Z1021 84) u92 92),Z2392,Z3713,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1542,(R u84 Z2691 84),Z3913,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1556,(R u37 Z2710 37),Z3923⟩,⟨(R u71 Z367 71),Z1866,Z3158,(R Z4021 u90 90)⟩,⟨(R u7 Z716 7),(R (R Z2222 u105 105) u123 123),Z3424,Z4109⟩,⟨Z1038,Z2432,Z3746,Z1038⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1629 u30 30) u64 64),Z2770,(R Z3942 u90 90)⟩,⟨Z459,(R u37 Z1913 37),(R u128 Z3293 128),(R Z4053 u93 93)⟩,⟨Z770,Z2266,Z3525,Z4127⟩,⟨(R u7 Z1139 7),(R (R Z2562 u49 49) u58 58),Z3784,(R u7 Z1139 7)⟩⟩,⟨⟨Z159,Z1726,Z2813,Z3959⟩,⟨Z557,(R u101 (R u71 Z2000 71) 101),(R u128 Z3309 128),Z4069⟩,⟨Z803,Z2330,Z3610,Z4143⟩,⟨(R u84 Z1219 84),(R (R Z2642 u113 113) u123 123),Z3861,(R u84 Z1219 84)⟩⟩,⟨⟨Z285,Z1773,(R Z2883 u64 64),(R Z3999 u90 90)⟩,⟨(R Z598 u92 92),(R (R Z2164 u105 105) u122 122),Z3331,Z4090⟩,⟨(R u91 (R u84 Z952 84) 91),Z2367,Z3656,Z4159⟩,⟨(R u91 (R u89 Z1381 89) 91),Z2676,Z3886,(R u91 (R u89 Z1381 89) 91)⟩⟩⟩,⟨⟨⟨Z35,(R Z1579 u27 27),(R u101 Z2742 101),Z3929⟩,⟨Z386,Z1870,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4025 u90 90)⟩,⟨(R u7 Z725 7),Z2253,Z3434,Z4113⟩,⟨Z1082,(R (R Z2458 u44 44) u64 64),Z3758,Z1082⟩⟩,⟨⟨(R u65 Z71 65),(R u128 Z1641 128),Z2788,Z3947⟩,⟨Z481,(R u101 Z1934 101),(R u128 Z3297 128),(R Z4057 u93 93)⟩,⟨Z775,Z2270,Z3550,Z4131⟩,⟨(R u71 Z1174 71),(R Z2567 u58 58),Z3827,(R u71 Z1174 71)⟩⟩,⟨⟨(R u84 Z179 84),Z1734,Z2837,Z3966⟩,⟨(R Z568 u44 44),Z2029,(R u128 Z3315 128),Z4073⟩,⟨Z864,Z2340,Z3615,Z4147⟩,⟨(R u84 Z1225 84),Z2647,Z3866,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1814,(R u128 Z2894 128),Z4008⟩,⟨Z609,(R Z2169 u122 122),Z3339,Z4096⟩,⟨(R u84 Z1003 84),Z2374,Z3663,Z4163⟩,⟨Z1410,Z2681,(R Z3903 u90 90),Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u91 Z1597 91),Z2757,Z3933⟩,⟨Z443,(R u101 Z1892 101),(R u59 Z3230 59),(R Z4029 u90 90)⟩,⟨(R u71 Z742 71),Z2258,Z3443,Z4117⟩,⟨(R Z1102 u30 30),(R u128 Z2464 128),Z3762,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1659,Z2797,Z3951⟩,⟨Z497,(R u101 Z1939 101),(R u128 Z3301 128),(R Z4061 u93 93)⟩,⟨Z785,Z2276,Z3566,Z4135⟩,⟨Z1197,(R (R Z2591 u113 113) u122 122),Z3831,Z1197⟩⟩,⟨⟨(R u84 Z184 84),Z1752,Z2856,Z3971⟩,⟨Z576,Z2117,Z3319,Z4077⟩,⟨(R Z887 u20 20),Z2344,Z3619,Z4151⟩,⟨Z1302,Z2652,Z3875,Z1302⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1839 u44 44),(R u59 (R u57 Z3010 57) 59),Z4012⟩,⟨(R Z675 u30 30),Z2201,Z3372,Z4100⟩,⟨(R (R u84 Z1018 84) u92 92),Z2385,Z3708,Z4167⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z2687,Z3909,(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1611,Z2766,Z3937⟩,⟨Z453,(R u101 (R Z1904 u69 69) 101),Z3257,(R Z4033 u90 90)⟩,⟨Z761,Z2262,Z3455,Z4123⟩,⟨Z1127,Z2541,Z3776,Z1127⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u65 Z1698 65) 101),Z2806,Z3955⟩,⟨(R u91 Z529 91),(R u37 (R u7 Z1974 7) 37),(R u128 Z3305 128),Z4065⟩,⟨Z796,(R (R Z2299 u41 41) u61 61),Z3589,Z4139⟩,⟨(R Z1205 u20 20),(R u59 Z2611 59),Z3855,(R Z1205 u20 20)⟩⟩,⟨⟨Z189,Z1760,Z2875,Z3976⟩,⟨Z583,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3324,Z4085⟩,⟨(R (R Z915 u81 81) u90 90),Z2354,Z3647,Z4155⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z2661,Z3879,(R (R (R Z1313 u25 25) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1844 u44 44),Z3052,Z4016⟩,⟨Z700,(R (R Z2217 u105 105) u123 123),Z3384,Z4105⟩,⟨(R (R u84 Z1022 84) u92 92),Z2408,Z3715,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1546,(R u84 Z2692 84),Z3916,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1557,(R (R Z2722 u49 49) u61 61),Z3924⟩,⟨(R u71 Z368 71),Z1867,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4022 u90 90)⟩,⟨(R u7 Z719 7),Z2250,Z3425,Z4110⟩,⟨Z1041,Z2435,Z3754,Z1041⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1630 u30 30) u64 64),Z2771,(R Z3944 u93 93)⟩,⟨Z460,(R u37 Z1915 37),(R u128 Z3294 128),(R Z4054 u93 93)⟩,⟨Z771,Z2267,Z3531,Z4128⟩,⟨(R u71 Z1163 71),(R (R Z2563 u49 49) u58 58),Z3801,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z162 u20 20),Z1728,Z2815,Z3961⟩,⟨Z558,Z2011,(R u128 Z3310 128),Z4070⟩,⟨Z808,Z2332,Z3612,Z4144⟩,⟨(R u84 Z1220 84),(R (R Z2644 u113 113) u123 123),Z3862,(R u84 Z1220 84)⟩⟩,⟨⟨Z287,Z1791,(R Z2884 u64 64),(R Z4001 u93 93)⟩,⟨Z599,(R (R Z2166 u105 105) u122 122),Z3333,Z4093⟩,⟨(R u91 Z961 91),Z2368,Z3658,Z4160⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R u84 Z2677 84),Z3895,(R (R (R u91 Z1392 91) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1584 91),Z2753,Z3930⟩,⟨(R u1 Z392 1),(R u37 (R Z1888 u5 5) 37),(R u128 Z3199 128),(R Z4026 u90 90)⟩,⟨(R u71 Z733 71),Z2255,Z3436,Z4114⟩,⟨Z1083,(R Z2459 u64 64),Z3759,Z1083⟩⟩,⟨⟨Z87,(R u128 Z1642 128),Z2790,Z3948⟩,⟨Z484,(R u101 Z1936 101),(R u128 Z3298 128),(R Z4058 u93 93)⟩,⟨Z776,Z2271,Z3551,Z4132⟩,⟨(R u71 Z1175 71),(R (R Z2588 u113 113) u122 122),Z3828,(R u71 Z1175 71)⟩⟩,⟨⟨(R u84 Z181 84),Z1737,Z2843,Z3967⟩,⟨(R Z569 u44 44),Z2031,(R u128 Z3316 128),Z4074⟩,⟨Z873,Z2341,Z3616,Z4148⟩,⟨(R u84 Z1226 84),Z2648,Z3868,(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1817,(R u59 (R u57 Z3000 57) 59),Z4009⟩,⟨(R Z621 u5 5),Z2170,Z3351,Z4097⟩,⟨(R u84 Z1006 84),Z2375,Z3665,Z4164⟩,⟨Z1413,(R u84 Z2682 84),(R Z3904 u90 90),Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 Z1598 91),Z2758,Z3934⟩,⟨Z444,(R u101 Z1898 101),Z3231,(R Z4030 u90 90)⟩,⟨(R u71 Z746 71),Z2259,Z3446,Z4119⟩,⟨Z1119,(R u128 Z2478 128),Z3763,Z1119⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1666 1) 37),Z2798,Z3952⟩,⟨Z500,(R u37 (R u7 Z1962 7) 37),(R u128 Z3302 128),(R Z4062 u93 93)⟩,⟨Z787,(R u37 Z2278 37),Z3568,Z4136⟩,⟨Z1198,(R (R Z2592 u113 113) u122 122),Z3832,Z1198⟩⟩,⟨⟨Z185,Z1753,Z2859,Z3972⟩,⟨Z577,Z2135,Z3321,Z4078⟩,⟨(R u84 Z902 84),Z2345,Z3620,Z4152⟩,⟨(R (R (R Z1310 u25 25) u30 30) u58 58),Z2653,Z3876,(R (R (R Z1310 u25 25) u30 30) u58 58)⟩⟩,⟨⟨Z334,(R Z1840 u44 44),(R u59 (R u57 Z3011 57) 59),Z4013⟩,⟨(R Z676 u30 30),Z2203,Z3373,Z4101⟩,⟨(R u84 Z1019 84),Z2388,Z3710,(R u84 Z1019 84)⟩,⟨Z1540,(R u84 Z2688 84),Z3910,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1614,Z2767,Z3938⟩,⟨Z454,(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125),(R Z4050 u93 93)⟩,⟨Z764,Z2263,Z3456,Z4124⟩,⟨Z1128,Z2553,Z3778,Z1128⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1712,Z2807,Z3956⟩,⟨(R u91 Z538 91),(R u101 (R u71 Z1988 71) 101),(R u128 Z3306 128),Z4066⟩,⟨Z798,(R u101 Z2304 101),Z3593,Z4140⟩,⟨(R u84 Z1209 84),(R Z2617 u49 49),Z3858,(R u84 Z1209 84)⟩⟩,⟨⟨(R Z269 u5 5),Z1761,Z2878,Z3977⟩,⟨(R Z593 u92 92),(R (R Z2142 u41 41) u58 58),Z3325,Z4086⟩,⟨Z917,Z2361,Z3651,Z4156⟩,⟨(R (R Z1314 u30 30) u58 58),Z2664,Z3880,(R (R Z1314 u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z1852,(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R Z4018 u90 90) u93 93)⟩,⟨Z703,(R (R Z2219 u105 105) u123 123),Z3385,Z4106⟩,⟨Z1024,Z2414,Z3716,Z1024⟩,⟨(R (R Z1551 u90 90) u93 93),(R u84 Z2693 84),Z3919,(R (R Z1551 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1562,(R u101 Z2729 101),Z3926⟩,⟨(R u71 Z369 71),Z1868,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R Z4023 u90 90)⟩,⟨(R u7 Z722 7),Z2251,Z3427,Z4111⟩,⟨(R Z1046 u5 5),Z2439,Z3756,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1631 u64 64),Z2784,Z3945⟩,⟨Z477,(R u101 Z1932 101),(R u128 Z3295 128),(R Z4055 u93 93)⟩,⟨Z772,Z2268,Z3534,Z4129⟩,⟨(R u71 Z1165 71),(R (R Z2565 u49 49) u58 58),Z3823,(R u71 Z1165 71)⟩⟩,⟨⟨(R Z164 u20 20),Z1729,Z2833,(R Z3962 u90 90)⟩,⟨Z560,Z2025,(R u128 Z3311 128),Z4071⟩,⟨Z809,Z2333,Z3613,Z4145⟩,⟨(R u84 Z1221 84),(R Z2645 u123 123),Z3863,(R u84 Z1221 84)⟩⟩,⟨⟨Z290,Z1799,(R Z2885 u64 64),Z4002⟩,⟨Z602,(R (R Z2167 u105 105) u122 122),Z3335,Z4094⟩,⟨(R u84 Z999 84),Z2372,Z3660,Z4161⟩,⟨Z1406,Z2678,Z3896,Z1406⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1585 91),Z2754,Z3931⟩,⟨(R u1 Z398 1),(R u101 Z1890 101),(R (R Z3209 u122 122) u125 125),(R Z4027 u90 90)⟩,⟨(R u71 Z736 71),Z2256,Z3437,Z4115⟩,⟨Z1089,(R (R Z2460 u44 44) u64 64),Z3760,Z1089⟩⟩,⟨⟨Z88,(R u128 Z1647 128),Z2794,Z3949⟩,⟨(R (R Z487 u73 73) u90 90),(R u101 Z1937 101),(R u128 Z3299 128),(R Z4059 u93 93)⟩,⟨Z777,Z2274,Z3563,Z4133⟩,⟨Z1182,(R (R Z2589 u113 113) u122 122),Z3829,Z1182⟩⟩,⟨⟨Z182,Z1749,Z2850,Z3968⟩,⟨(R Z571 u44 44),Z2058,Z3317,Z4075⟩,⟨Z882,Z2342,Z3617,Z4149⟩,⟨(R u84 Z1227 84),Z2649,Z3873,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1818,(R u59 (R u57 Z3001 57) 59),Z4010⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R u59 Z2189 59),Z3353,Z4098⟩,⟨(R u84 Z1012 84),Z2382,Z3666,Z4165⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u84 Z2683 84),(R Z3907 u93 93),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1603 u93 93),Z2764,Z3935⟩,⟨Z450,(R u101 Z1899 101),(R (R Z3235 u61 61) u64 64),(R Z4031 u90 90)⟩,⟨(R u71 Z751 71),Z2260,Z3451,Z4121⟩,⟨Z1123,(R u128 Z2481 128),Z3764,Z1123⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1672 1) 37),Z2799,Z3953⟩,⟨(R Z519 u27 27),(R u37 (R u7 Z1971 7) 37),(R u128 Z3303 128),(R Z4063 u93 93)⟩,⟨Z790,(R u37 Z2285 37),Z3569,Z4137⟩,⟨Z1202,(R Z2593 u122 122),Z3853,Z1202⟩⟩,⟨⟨(R u84 Z186 84),Z1754,Z2866,Z3973⟩,⟨Z579,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3322,Z4079⟩,⟨(R u84 Z903 84),Z2346,Z3635,Z4153⟩,⟨(R (R (R Z1311 u25 25) u30 30) u58 58),Z2658,Z3877,(R (R (R Z1311 u25 25) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1842 u44 44),(R u59 (R u57 Z3013 57) 59),Z4014⟩,⟨(R Z678 u30 30),Z2205,Z3375,Z4102⟩,⟨(R (R u84 Z1020 84) u92 92),Z2389,Z3712,(R (R u84 Z1020 84) u92 92)⟩,⟨Z1541,(R u84 Z2689 84),Z3912,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1623,Z2768,Z3939⟩,⟨Z455,(R u37 Z1910 37),(R u128 Z3291 128),(R Z4051 u93 93)⟩,⟨Z765,Z2264,Z3458,Z4125⟩,⟨(R u7 Z1132 7),Z2554,Z3780,(R u7 Z1132 7)⟩⟩,⟨⟨Z141,Z1723,Z2808,Z3957⟩,⟨(R Z541 u73 73),(R u101 (R u71 Z1997 71) 101),(R u128 Z3307 128),Z4067⟩,⟨Z801,(R u101 Z2317 101),Z3594,Z4141⟩,⟨(R u84 Z1213 84),Z2630,Z3859,(R u84 Z1213 84)⟩⟩,⟨⟨(R Z270 u5 5),Z1763,(R Z2880 u64 64),Z3978⟩,⟨(R Z596 u92 92),(R (R Z2143 u44 44) u58 58),Z3327,Z4087⟩,⟨(R u91 (R u84 Z948 84) 91),Z2362,Z3653,Z4157⟩,⟨(R u91 (R u89 Z1378 89) 91),Z2674,Z3881,(R u91 (R u89 Z1378 89) 91)⟩⟩,⟨⟨(R u71 Z365 71),Z1853,(R u128 Z3095 128),(R Z4019 u90 90)⟩,⟨Z704,(R (R Z2220 u105 105) u123 123),Z3386,Z4107⟩,⟨Z1028,Z2420,Z3741,Z1028⟩,⟨Z1553,Z2694,Z3921,Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376157 ok2376157)
