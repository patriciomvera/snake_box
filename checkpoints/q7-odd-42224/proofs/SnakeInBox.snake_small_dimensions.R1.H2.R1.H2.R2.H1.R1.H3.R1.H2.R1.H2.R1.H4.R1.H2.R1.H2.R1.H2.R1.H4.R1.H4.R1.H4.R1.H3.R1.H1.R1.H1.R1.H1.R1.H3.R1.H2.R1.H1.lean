import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2482507 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (lf 4362559533) (lf 139103053717661) (lf 14093884494345342271550)) (node (node (lf 3288604689) (lf 138551351017536) (lf 3288604689) (lf 3288604689)) (lf 112713432342661) (lf 129757943210180) (lf 3424567)) (node (node (lf 12819112095) (lf 136353804124246) (lf 12819112095) (lf 12819112095)) (lf 100344827939109294114897932) (lf 68726792478821) (lf 3375457)) (node (lf 58827831861283) (lf 118761685827734) (lf 132507192107241) (lf 11543085063))) (node (node (node (lf 73735) (lf 126455380754476) (lf 73735) (lf 73735)) (lf 35738356211759) (lf 105785658228184424664121374) (lf 3449251)) (node (node (lf 1745049) (lf 16107724912) (lf 1745049) (lf 1745049)) (lf 7896134315035445444742) (lf 127558852591782) (lf 3178821)) (node (node (lf 53330676293661) (lf 139653412798566) (lf 53330676293661) (lf 53330676293661)) (lf 1712209) (lf 130307900350637) (lf 3457383)) (node (lf 4228243495) (lf 119311307448473) (lf 1007699) (lf 14228185172))) (node (node (node (lf 110511187435657) (lf 15435874358) (lf 110511187435657) (lf 110511187435657)) (lf 139650795946142) (lf 1585320401457348640) (lf 3490065)) (node (node (lf 117657945956486) (lf 138551887888456) (lf 117657945956486) (lf 117657945956486)) (lf 114912455614601) (lf 128108608659657) (lf 3293515)) (node (lf 123708011454621) (lf 132506252353737) (lf 9298240007367613317292) (lf 3482023)) (node (lf 35737416605713) (lf 6376087579) (lf 206716307161144) (lf 94568200896536))) (node (node (node (lf 1187975) (lf 16107044922) (lf 1187975) (lf 1187975)) (lf 680003) (lf 7181475939) (lf 3359011)) (node (node (lf 10404369013426501156891) (lf 16912449615) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 876635) (lf 16712016073) (lf 3424599)) (node (lf 10846928735012479320070) (lf 186922681647172) (lf 140203907735727) (lf 3375485)) (node (lf 16174686353) (lf 51132995575837) (lf 2072701) (lf 138548666662936)))) (node (node (node (node (lf 1106053) (lf 11543167020) (lf 1106053) (lf 1106053)) (lf 8389091373) (lf 9298167940976811278492) (lf 140203706269886)) (node (node (lf 10805715085) (lf 1597519) (lf 10805715085) (lf 10805715085)) (lf 125908377247941) (lf 61029942616103) (lf 3359035)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 14832738501) (lf 62129722662957) (lf 3490145)) (node (lf 3020251173) (lf 119311441764553) (lf 132507057856689) (lf 475143))) (node (node (node (lf 1122439) (lf 139649520484396) (lf 1122439) (lf 1122439)) (lf 69823350956063) (lf 140202833862871) (lf 3383707)) (node (node (lf 116558702772356) (lf 16913031292) (lf 116558702772356) (lf 116558702772356)) (lf 44535120453701) (lf 62129454243941) (lf 3211591)) (node (node (lf 53330676293649) (lf 138555109113976) (lf 53330676293649) (lf 53330676293649)) (lf 53331750395921) (lf 132507057823917) (lf 3391851)) (node (lf 12819243183) (lf 136904298930329) (lf 8121147495) (lf 15301640199))) (node (node (node (lf 24740957888517) (lf 17046683702) (lf 24740957888517) (lf 24740957888517)) (lf 4362477601) (lf 123710025212113) (lf 3375385)) (node (node (lf 1261038684137005078) (lf 14362001487) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 119310502109321) (lf 16175145191) (lf 3211601)) (node (lf 123708011454609) (lf 8855378520966094717072) (lf 69826572574823) (lf 3424627)) (node (lf 11215908654132681342992) (lf 53332555817045) (lf 2040040) (lf 10201096216))) (node (node (node (lf 1302663) (lf 12885450816) (lf 1302663) (lf 1302663)) (lf 1613893) (lf 1876069) (lf 3162407)) (node (node (lf 14832378013) (lf 117661971955796) (lf 14832378013) (lf 14832378013)) (lf 1794253) (lf 7449960547) (lf 3359067)) (node (lf 11879637129) (lf 1761367) (lf 9372026984762365821102) (lf 3473789)) (node (lf 34638307581975) (lf 123709890978005) (lf 2072812) (lf 10469457948)))) (node (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (lf 8389140509) (lf 53332690034775) (lf 3195139)) (node (node (lf 14026940553) (lf 14362001475) (lf 14026940553) (lf 14026940553)) (lf 8412634141899923931268) (lf 108203214782563847118798918) (lf 3277119)) (node (node (lf 53328528793629) (lf 126459138850916) (lf 53328528793629) (lf 53328528793629)) (lf 663631) (lf 68726792429645) (lf 3391845)) (node (lf 7315234853) (lf 123709622509721) (lf 8892402629997261095088) (lf 1597447))) (node (node (node (lf 1122313) (lf 1597494) (lf 1122313) (lf 1122313)) (lf 69823216705583) (lf 140202699579551) (lf 3293449)) (node (node (lf 30238650343447) (lf 13893173320) (lf 30238650343447) (lf 30238650343447)) (lf 44535120437257) (lf 62129454243913) (lf 3375433)) (node (lf 106113677910173) (lf 62128917192721) (lf 139104127590605) (lf 3244399)) (node (lf 16040452267) (lf 9150562459341049888920) (lf 8523800663) (lf 16107233392))) (node (node (node (lf 918820095555379332) (lf 13422362682) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953567408) (lf 123709890961569) (lf 3490073)) (node (node (lf 10805780631) (lf 15301640271) (lf 10805780631) (lf 10805780631)) (lf 8560226109437932765320) (lf 132506789388489) (lf 3375445)) (node (lf 10699552938607316860963) (lf 5704933395) (lf 69826438324271) (lf 3408249)) (node (lf 16174686383) (lf 51133398294557) (lf 8523849851) (lf 13892780056))) (node (node (node (lf 1695919) (lf 13893107776) (lf 1695919) (lf 1695919)) (lf 46734143692805) (lf 13134568226422340206628) (lf 3326247)) (node (node (lf 4228128799) (lf 131955623329876) (lf 4228128799) (lf 4228128799)) (lf 1925315) (lf 109412288176133265261609002) (lf 3244381)) (node (lf 15570616456) (lf 12618104422856248672278) (lf 62129856946257) (lf 3441023)) (node (lf 11437512781245968597014) (lf 139103053766813) (lf 2089087) (lf 109961632350236)))) (node (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (lf 1423205655862673436) (lf 53332690001951) (lf 3293443)) (node (node (lf 5570224147) (lf 15301640259) (lf 5570224147) (lf 5570224147)) (lf 98530627489893313900199942) (lf 131407143297191) (lf 3440961)) (node (node (lf 18143888220177) (lf 139653278580836) (lf 18143888220177) (lf 18143888220177)) (lf 1712335) (lf 132507057873125) (lf 3539301)) (node (lf 129754184654988) (lf 123709622493385) (lf 1007735) (lf 13422878792))) (node (node (node (lf 9740205138888510980100) (lf 14227767350) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 96114251527134608856825886) (lf 1843297) (lf 3244303)) (node (node (lf 84023517438318590189256710) (lf 125357748158536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12101532530700077023240) (lf 66527500738633) (lf 3162443)) (node (lf 123708011454623) (lf 123709085556937) (lf 9298240007368016167084) (lf 3375473)) (node (lf 1450033) (lf 6241869907) (lf 7986667575) (lf 16912539772))) (node (node (node (lf 385055) (lf 14362001466) (lf 385055) (lf 385055)) (lf 12953452704) (lf 1013431976714698912) (lf 3277083)) (node (node (lf 972865490711134344) (lf 16107044943) (lf 972865490711134344) (lf 972865490711134344)) (lf 647245) (lf 15638241481) (lf 3490133)) (node (lf 1368103) (lf 1744981) (lf 132507192090855) (lf 3506553)) (node (lf 106114751766673) (lf 68725987057741) (lf 8523833435) (lf 125354526933016))) (node (node (node (lf 5435957261) (lf 125357211287616) (lf 5435957261) (lf 5435957261)) (lf 97926090784102505085681668) (lf 129757943210180) (lf 3309873)) (node (node (lf 6375596055) (lf 123159664394326) (lf 6375596055) (lf 6375596055)) (lf 6241787981) (lf 1941613) (lf 3244383)) (node (lf 58827026571307) (lf 119311441649815) (lf 13577312605488510992464) (lf 10200743943)) (node (lf 66524816023607) (lf 139103322218701) (lf 14093884496544902529118) (lf 117658213859356))))) (node (node (node (node (node (lf 286727) (lf 136349911810076) (lf 286727) (lf 286727)) (lf 4362559517) (lf 139103053652125) (lf 17114710238)) (node (node (lf 5436088337) (lf 139650862661696) (lf 5436088337) (lf 5436088337)) (lf 125908377215173) (lf 1892455) (lf 3473719)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 14027432133) (lf 59930565189677) (lf 3408225)) (node (lf 10994520702001000833058) (lf 999917878962077846) (lf 132507192107217) (lf 11543830572))) (node (node (node (lf 188423) (lf 131952938975276) (lf 188423) (lf 188423)) (lf 35738356211743) (lf 105785658223678075989245982) (lf 3514795)) (node (node (lf 1286277) (lf 16643981379) (lf 1286277) (lf 1286277)) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3195205)) (node (node (lf 35736342700049) (lf 136355548954736) (lf 35736342700049) (lf 35736342700049)) (lf 53331750395977) (lf 139104127639725) (lf 3506535)) (node (lf 7449468967) (lf 136903762026649) (lf 811091) (lf 14362402902))) (node (node (node (lf 13490069641) (lf 16107044918) (lf 13490069641) (lf 13490069641)) (lf 1581121) (lf 1585320401457250336) (lf 3358995)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 128107668906183) (lf 15638257893) (lf 3342667)) (node (lf 106113677861009) (lf 132505178546321) (lf 1957999) (lf 3506545)) (node (lf 62126769446957) (lf 104576584825608357357961242) (lf 1693419988264484920) (lf 10200989720))) (node (node (node (lf 1302673) (lf 16643981370) (lf 1302673) (lf 1302673)) (lf 811075) (lf 6778806307) (lf 3457315)) (node (node (lf 1286173) (lf 16913129596) (lf 1286173) (lf 1286173)) (lf 12175328519692063703106) (lf 9150666052579048063176) (lf 3473751)) (node (lf 10847144907794593103878) (lf 186923151433796) (lf 140203773485287) (lf 3391869)) (node (lf 132504104607889) (lf 68725718556701) (lf 8389501021) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 11543199788) (lf 1597573) (lf 1597573)) (lf 8389091357) (lf 9298154428528259072156) (lf 140203706269886)) (node (node (lf 14026940557) (lf 1695939) (lf 14026940557) (lf 14026940557)) (lf 125908377182341) (lf 61029808365639) (lf 3522875)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 15906480325) (lf 68727060930637) (lf 3514795)) (node (lf 3288703013) (lf 136903762043093) (lf 132507057660081) (lf 1105978))) (node (node (node (lf 1237127) (lf 475190) (lf 1237127) (lf 1237127)) (lf 34638576148527) (lf 123710025162911) (lf 3178761)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 57729259987013) (lf 66527500755045) (lf 3227975)) (node (node (lf 87045020344130017658339344) (lf 139654620758136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 62128917192777) (lf 139104396091597) (lf 3441003)) (node (lf 16040468655) (lf 136903761928345) (lf 8121147479) (lf 15301927012))) (node (node (node (lf 95117487743109) (lf 12885426234) (lf 95117487743109) (lf 95117487743109)) (lf 35737953509409) (lf 123710025212065) (lf 3408153)) (node (node (lf 1261038683667218440) (lf 14362992726) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 128107668971721) (lf 136904835915977) (lf 3342673)) (node (lf 8264866511433774596240) (lf 8855446076609906966672) (lf 62129856897071) (lf 3539315)) (node (lf 11216124826914795126800) (lf 68725987057755) (lf 2040024) (lf 13087473688))) (node (node (node (lf 1433735) (lf 13087801408) (lf 1433735) (lf 1433735)) (lf 46734412161093) (lf 59930430971973) (lf 3211559)) (node (node (lf 14832345229) (lf 123159530176596) (lf 14832345229) (lf 14832345229)) (lf 1925325) (lf 8255299691) (lf 3391835)) (node (lf 11812520072) (lf 47834326425623) (lf 9372022478413690945710) (lf 3359103)) (node (lf 11437260579666835849238) (lf 139103322218715) (lf 2072796) (lf 105563585773596)))) (node (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 8388976669) (lf 69825498701915) (lf 3227907)) (node (node (lf 11879587985) (lf 14362894422) (lf 11879587985) (lf 11879587985)) (lf 8412670172895966150788) (lf 108203214782563847118798886) (lf 3350935)) (node (node (lf 35736342749209) (lf 131956697071716) (lf 35736342749209) (lf 35736342749209)) (lf 647239) (lf 68726792429613) (lf 3424613)) (node (lf 90673421184014633310388236) (lf 136903762043081) (lf 1085498367919390896) (lf 1105987))) (node (node (node (lf 40133852209157) (lf 13422362678) (lf 40133852209157) (lf 40133852209157)) (lf 69823216705567) (lf 8265145767599913156766) (lf 3326217)) (node (node (lf 47832447000599) (lf 116561655005256) (lf 47832447000599) (lf 47832447000599)) (lf 12101532530700077023300) (lf 66527500755017) (lf 3408201)) (node (lf 123705863954589) (lf 101553310987325458780586000) (lf 139104127590573) (lf 3285391)) (node (lf 12819226791) (lf 9150593986187708924056) (lf 8523800631) (lf 16643981319))) (node (node (node (lf 918828891648401540) (lf 647226) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953567392) (lf 123709890896033) (lf 3522841)) (node (node (lf 10805780617) (lf 15302516836) (lf 10805780617) (lf 10805780617)) (lf 8560262138234951729288) (lf 16175145189) (lf 3391829)) (node (lf 55528357404707) (lf 6107619411) (lf 69826438291503) (lf 3424633)) (node (lf 132504104607919) (lf 53332555767885) (lf 8389615723) (lf 116558433779736))) (node (node (node (lf 927837191354318982) (lf 116561118134336) (lf 927837191354318982) (lf 927837191354318982)) (lf 55530236715013) (lf 13134550210374361710628) (lf 3309867)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (lf 1925339) (lf 16040960235) (lf 3277149)) (node (lf 127555161342088) (lf 12618104419007622332438) (lf 62129856716849) (lf 3473791)) (node (lf 93696104730989123407757334) (lf 123709890928845) (lf 69827243663455) (lf 10469629980)))) (node (node (node (node (lf 1155205) (lf 117659287601196) (lf 1155205) (lf 1155205)) (lf 1564735) (lf 69825498701855) (lf 3326211)) (node (node (lf 1234031379621265427) (lf 15302418532) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 98531217785703672605851654) (lf 130857454854342) (lf 3506497)) (node (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (lf 1695943) (lf 139104396091627) (lf 3359079)) (node (lf 3288719399) (lf 136904298930389) (lf 974947) (lf 1105999))) (node (node (node (lf 9731907717) (lf 14362001462) (lf 9731907717) (lf 9731907717)) (lf 140200686117039) (lf 53332690051105) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 126457259802696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12101532530700077006856) (lf 66528037642313) (lf 3195211)) (node (lf 106113677893785) (lf 132505178579145) (lf 8855504637150434525356) (lf 3408241)) (node (lf 35737416622125) (lf 8255152219) (lf 2039929) (lf 17046683655))) (node (node (node (lf 647199) (lf 15033172026) (lf 647199) (lf 647199)) (lf 1597507) (lf 1013431976446263456) (lf 3522847)) (node (node (lf 32437539397651) (lf 16107823216) (lf 32437539397651) (lf 32437539397651)) (lf 876621) (lf 136905372803273) (lf 3539285)) (node (lf 30239724199971) (lf 51132995625029) (lf 140203907735787) (lf 3539321)) (node (lf 132504104607917) (lf 53332555702301) (lf 8523833403) (lf 126454038577176))) (node (node (node (lf 2214731785) (lf 126456722931776) (lf 2214731785) (lf 2214731785)) (lf 97926681079912863791333380) (lf 15839592677) (lf 3326257)) (node (node (lf 6375858207) (lf 125358687682646) (lf 6375858207) (lf 6375858207)) (lf 7315529805) (lf 62129722712165) (lf 3277151)) (node (lf 32438613270563) (lf 122060287959238) (lf 13577312605488510992432) (lf 10201653272)) (node (lf 66524279136281) (lf 123709890863261) (lf 14093884496544902529086) (lf 123155772080156))))) (node (node (node (node (node (lf 286739) (lf 138548935098396) (lf 286739) (lf 286739)) (lf 8389140539) (lf 8265136760400524181660) (lf 17114710206)) (node (node (lf 5436219409) (lf 13422362691) (lf 5436219409) (lf 5436219409)) (lf 117111478853765) (lf 57731273482311) (lf 3506487)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 15906513101) (lf 68727060930661) (lf 3440993)) (node (lf 15704899755) (lf 122060220711062) (lf 132507192107185) (lf 442375))) (node (node (node (lf 319495) (lf 136350985551916) (lf 319495) (lf 319495)) (lf 69823350956087) (lf 123710025195735) (lf 3522821)) (node (node (lf 1745053) (lf 16644595832) (lf 1745053) (lf 1745053)) (lf 8486466157489704943750) (lf 130857387475110) (lf 3227973)) (node (node (lf 53328528744465) (lf 138554572243056) (lf 53328528744465) (lf 53328528744465)) (lf 62127843418185) (lf 139104396091621) (lf 3539303)) (node (lf 7449600047) (lf 136904298930377) (lf 1666398940256026706) (lf 15033171975))) (node (node (node (lf 13490135177) (lf 16643981366) (lf 13490135177) (lf 13490135177)) (lf 4362592313) (lf 1585320401323032608) (lf 3227927)) (node (node (lf 31338296188937) (lf 14227767375) (lf 31338296188937) (lf 31338296188937)) (lf 119311039013061) (lf 136905372803303) (lf 3391821)) (node (lf 123705863905425) (lf 132506252353681) (lf 62129856929895) (lf 3359091)) (node (lf 62125695672337) (lf 14967087323) (lf 206716307046456) (lf 10201022488))) (node (node (node (lf 1433745) (lf 16912449594) (lf 1433745) (lf 1433745)) (lf 1614019) (lf 7181492323) (lf 3227941)) (node (node (lf 2214830107) (lf 17046683727) (lf 2214830107) (lf 2214830107)) (lf 1695949) (lf 1925227) (lf 3490135)) (node (lf 15503581351) (lf 14832836821) (lf 140203773452463) (lf 3416479)) (node (lf 34638441930775) (lf 105181121531399715726917660) (lf 1711436586065690716) (lf 94568469331996)))) (node (node (node (node (lf 13020217476) (lf 105564659515436) (lf 13020217476) (lf 13020217476)) (lf 4362444829) (lf 9298167940976408625308) (lf 3162371)) (node (node (lf 10805715081) (lf 14227767363) (lf 10805715081) (lf 10805715081)) (lf 8412670172896167502018) (lf 56631493189671) (lf 3195197)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (lf 15906611405) (lf 68727060930605) (lf 3539297)) (node (lf 7315267629) (lf 123709622509769) (lf 1085498367919587536) (lf 12885426183))) (node (node (node (lf 1368199) (lf 12885426230) (lf 1368199) (lf 1368199)) (lf 34638576148511) (lf 140202833862815) (lf 3211529)) (node (node (lf 30238247673875) (lf 17047249022) (lf 30238247673875) (lf 30238247673875)) (lf 40136939708425) (lf 57731273498697) (lf 3293511)) (node (node (lf 87046200935750735069642768) (lf 139654889193596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 53331750363153) (lf 139104396091565) (lf 3309933)) (node (lf 11745452199) (lf 8265118743802991411352) (lf 8121147447) (lf 15435874311))) (node (node (node (lf 95118293082253) (lf 548922) (lf 95118293082253) (lf 95118293082253)) (lf 11806208975238511067168) (lf 123710025113761) (lf 3424537)) (node (node (lf 10330428900450345598984) (lf 15033172047) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8560262142083443769540) (lf 16712016103) (lf 3227987)) (node (lf 2617548835) (lf 5839167571) (lf 69826572574767) (lf 3252619)) (node (lf 106114751783085) (lf 53332555816989) (lf 16712007896) (lf 109961363914776))) (node (node (node (lf 1433759) (lf 109964048269376) (lf 1433759) (lf 1433759)) (lf 55530505183301) (lf 59930162274341) (lf 3227943)) (node (node (lf 990879889489084556) (lf 125358553464916) (lf 990879889489084556) (lf 990879889489084556)) (lf 1925327) (lf 7449960491) (lf 3178845)) (node (lf 15570698406) (lf 52232641372183) (lf 1974385) (lf 3383707)) (node (lf 11437512784544570728486) (lf 123709890977949) (lf 16980476124) (lf 10469531676)))) (node (node (node (node (lf 9592613182895642705925) (lf 11543371820) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1423172670513840156) (lf 53332690034719) (lf 3252619)) (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 1630279) (lf 108203214755541699262988326) (lf 3375425)) (node (node (lf 53328528793625) (lf 136354743648356) (lf 53328528793625) (lf 53328528793625)) (lf 778319) (lf 59930162339885) (lf 3457381)) (node (lf 96768634470540) (lf 119311441666201) (lf 1085498367650955440) (lf 1597575))) (node (node (node (lf 40133852274697) (lf 647222) (lf 40133852274697) (lf 40133852274697)) (lf 69823216672815) (lf 9371954918371161129118) (lf 3162383)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 12101424440460528091144) (lf 66528037642341) (lf 3457353)) (node (lf 106113677910169) (lf 101553901283135817486237712) (lf 130307497500845) (lf 3309935)) (node (lf 16040452263) (lf 1794139) (lf 7986798679) (lf 16644104312))) (node (node (node (lf 253969) (lf 1695802) (lf 253969) (lf 253969)) (lf 106115624206496) (lf 1013431976714764496) (lf 3195163)) (node (node (lf 14563942553) (lf 15435874383) (lf 14563942553) (lf 14563942553)) (lf 8560262142083443769480) (lf 136904835899593) (lf 3424597)) (node (lf 55528357404677) (lf 5839151123) (lf 110620845065368920025317422) (lf 3449251)) (node (lf 12953460909) (lf 68725987057749) (lf 8389615675) (lf 117657945423896))) (node (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 55531042086981) (lf 13134568224772871192612) (lf 3522861)) (node (node (lf 2080595991) (lf 138552693194836) (lf 2080595991) (lf 2080595991)) (lf 1053962173398220994) (lf 15906726059) (lf 3162463)) (node (lf 15570698376) (lf 12618104422856248573974) (lf 62129722695761) (lf 3506559)) (node (lf 11437512784544503480342) (lf 139103322218709) (lf 69827243663423) (lf 13892812828)))) (node (node (node (node (lf 1613957) (lf 123156845821996) (lf 1613957) (lf 1613957)) (lf 35738356244535) (lf 69825364418591) (lf 3350935)) (node (node (lf 1286297) (lf 15435874371) (lf 1286297) (lf 1286297)) (lf 98531217821735768159698950) (lf 130857454854310) (lf 3522881)) (node (node (lf 53328528777241) (lf 136354877866086) (lf 53328528777241) (lf 53328528777241)) (lf 1827023) (lf 132507057873069) (lf 3408231)) (node (lf 4228259887) (lf 123709622493337) (lf 974931) (lf 1695879))) (node (node (node (lf 10268778629) (lf 15033172022) (lf 10268778629) (lf 10268778629)) (lf 140200686117023) (lf 1585320401457348688) (lf 3293455)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 114912455614661) (lf 132506789404901) (lf 3244363)) (node (lf 106113677893777) (lf 132506252353741) (lf 9298240007368015970476) (lf 3441009)) (node (lf 62125695688749) (lf 6376087635) (lf 206716307161192) (lf 17046757502))) (node (node (node (lf 647215) (lf 15301640250) (lf 647215) (lf 647215)) (lf 565315) (lf 1013430876934635680) (lf 3178785)) (node (node (lf 50031738724379) (lf 16643981391) (lf 50031738724379) (lf 50031738724379)) (lf 745551) (lf 16712081641) (lf 3359063)) (node (lf 56628540137507) (lf 1531274456545771588) (lf 140203907735783) (lf 3187075)) (node (lf 12953460881) (lf 68725987057693) (lf 8255266875) (lf 131951596797976))) (node (node (node (lf 3288473609) (lf 131954281152576) (lf 3288473609) (lf 3288473609)) (lf 117111747322053) (lf 15571132612) (lf 3359031)) (node (node (lf 86441664369572614550798358) (lf 126458199326806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6241755205) (lf 68727060930667) (lf 3318163)) (node (lf 58826892337187) (lf 999917878962077846) (lf 13577312605488242360368) (lf 10469212167)) (node (lf 66524816023577) (lf 139103322218653) (lf 14093884496544902398014) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959791645) (lf 9298167940976811344028) (lf 17114579134)) (node (node (lf 82209907429036952849055752) (lf 13423370312) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 125907571875973) (lf 61029942616135) (lf 3522871)) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (lf 14027432077) (lf 62129722662989) (lf 3473761)) (node (lf 1417261) (lf 123709622509781) (lf 132507192074449) (lf 1105974))) (node (node (node (lf 581639) (lf 138550008840236) (lf 581639) (lf 581639)) (lf 69823350956079) (lf 140202833862875) (lf 3547567)) (node (node (lf 1745029) (lf 16912449603) (lf 1745029) (lf 1745029)) (lf 1646665) (lf 1908841) (lf 3162439)) (node (node (lf 53330676293657) (lf 139654083887216) (lf 53330676293657) (lf 53330676293657)) (lf 62128917192781) (lf 132507057823949) (lf 3359083)) (node (lf 11879702695) (lf 123709622395033) (lf 8523817079) (lf 15033491552))) (node (node (node (lf 7379382255801213173892) (lf 16912449590) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4362592289) (lf 123710025212121) (lf 3277079)) (node (node (lf 1261025489527685128) (lf 14228774996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 114912455598217) (lf 132506789404873) (lf 3178833)) (node (lf 123708011454617) (lf 8265082710607389065360) (lf 69826572574827) (lf 3391859)) (node (lf 62126769446929) (lf 1810525) (lf 16712007896) (lf 105563317338136))) (node (node (node (lf 1695889) (lf 17046683706) (lf 1695889) (lf 1695889)) (lf 1630403) (lf 6913024035) (lf 3309861)) (node (node (lf 6241394717) (lf 17047347326) (lf 6241394717) (lf 6241394717)) (lf 1679555) (lf 7449976939) (lf 3539287)) (node (lf 126455515504774) (lf 120960776315076) (lf 8855513644349823500462) (lf 3441021)) (node (lf 31339772698647) (lf 105181121517887267174711324) (lf 16980476124) (lf 10469425180)))) (node (node (node (node (lf 1089541) (lf 11543273516) (lf 1089541) (lf 1089541)) (lf 8389140525) (lf 1826911) (lf 3187075)) (node (node (lf 11879456905) (lf 14228676692) (lf 11879456905) (lf 11879456905)) (lf 7822338331541218279556) (lf 61029808136231) (lf 3326269)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 15906480269) (lf 62129722466349) (lf 3375461)) (node (lf 3020201997) (lf 136904298930391) (lf 1085498367919587504) (lf 12886007872))) (node (node (node (lf 1630343) (lf 548918) (lf 1630343) (lf 1630343)) (lf 69823216705591) (lf 140202699612375) (lf 3227913)) (node (node (lf 47830433718291) (lf 13422420040) (lf 47830433718291) (lf 47830433718291)) (lf 57729796874311) (lf 66528037642343) (lf 3342663)) (node (lf 87046201075363972919820304) (lf 62127843385361) (lf 132507057627309) (lf 3211631)) (node (lf 12819226795) (lf 9150593986187843240088) (lf 8523800679) (lf 15436144742))) (node (node (node (lf 95118293049477) (lf 1597498) (lf 95118293049477) (lf 95118293049477)) (lf 106115624206496) (lf 123709890961617) (lf 3473689)) (node (node (lf 1261038684137005064) (lf 15034081376) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 7969930299079227113608) (lf 15638257865) (lf 3277139)) (node (lf 6644097059) (lf 6107603027) (lf 69826438324327) (lf 3375481)) (node (lf 12953460911) (lf 68725718605909) (lf 16712007896) (lf 10201194520))) (node (node (node (lf 1695903) (lf 12885549120) (lf 1695903) (lf 1695903)) (lf 55531042054213) (lf 13134568226422340206660) (lf 3309863)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 1794243) (lf 7181459499) (lf 3195229)) (node (lf 127555161342088) (lf 12618104422856248672326) (lf 62129856946281) (lf 3408255)) (node (lf 11437512784544570728470) (lf 139103053766869) (lf 16980476124) (lf 13087506460)))) (node (node (node (node (lf 1122437) (lf 13892943916) (lf 1122437) (lf 1122437)) (lf 1423205656265441308) (lf 69825498701911) (lf 3285391)) (node (node (lf 1812127763) (lf 15033983072) (lf 1812127763) (lf 1812127763)) (lf 56630687899719) (lf 108203214782563847118569510) (lf 3408193)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 909391) (lf 110016824881924623630434348) (lf 3506533)) (node (lf 129754184655018) (lf 136903762043033) (lf 1085497268139327664) (lf 13422362631))) (node (node (node (lf 9739988966106397196292) (lf 1695798) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 69823216672799) (lf 9371950412022486253726) (lf 3211535)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 12101532526851584983048) (lf 62129454227529) (lf 3490121)) (node (lf 123705863954585) (lf 101553901350691461298487312) (lf 139104127393965) (lf 3342703)) (node (lf 16040583343) (lf 6376104027) (lf 7986798647) (lf 16912449543))) (node (node (node (lf 647185) (lf 14227767354) (lf 647185) (lf 647185)) (lf 106115624206496) (lf 1013431976714764448) (lf 3244315)) (node (node (lf 14563877001) (lf 15436734566) (lf 14563877001) (lf 14563877001)) (lf 8560262142083443753096) (lf 16712016101) (lf 3473749)) (node (lf 1315075282931302404) (lf 102157552558725185994768402) (lf 110621361578709332567638062) (lf 3473785)) (node (lf 16174686381) (lf 53332555767837) (lf 8523833451) (lf 123155503644696))) (node (node (node (lf 2214731789) (lf 123158187999296) (lf 2214731789) (lf 2214731789)) (lf 55531042021381) (lf 13134568226422339960868) (lf 3178801)) (node (node (lf 4228112407) (lf 139652204838996) (lf 4228112407) (lf 4228112407)) (lf 5436448837) (lf 16040943787) (lf 3211615)) (node (lf 1400875) (lf 122610110881943) (lf 62129722499121) (lf 3539327)) (node (lf 35737953558553) (lf 123709890928797) (lf 69826438225983) (lf 116558702215196)))) (node (node (node (node (lf 1105927) (lf 125355869110316) (lf 1105927) (lf 1105927)) (lf 69823350956091) (lf 105784551419033653416149022) (lf 3416479)) (node (node (lf 1253509) (lf 15436636262) (lf 1253509) (lf 1253509)) (lf 127008023060679) (lf 1071984270166769830) (lf 3547567)) (node (node (lf 53328528777233) (lf 138553901154406) (lf 53328528777233) (lf 53328528777233)) (lf 1958095) (lf 139104127639781) (lf 3424615)) (node (lf 7449485359) (lf 136903762026697) (lf 1007715) (lf 14227767303))) (node (node (node (lf 13490004101) (lf 15301640246) (lf 13490004101) (lf 13490004101)) (lf 105565935485086) (lf 12986944728738600452128) (lf 3326223)) (node (node (lf 86871620378758) (lf 136352864600136) (lf 86871620378758) (lf 86871620378758)) (lf 119311039013063) (lf 136904835916005) (lf 3260747)) (node (lf 123705863938193) (lf 132505178579089) (lf 9298226494919463764140) (lf 3457393)) (node (lf 62126769446959) (lf 8255168603) (lf 1693419988264484920) (lf 85772107743256))) (node (node (node (lf 9961593105864873607174) (lf 15435874362) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 581699) (lf 6913040483) (lf 3244321)) (node (node (lf 10404368998033204142098) (lf 16644694136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 876623) (lf 16175145161) (lf 3408215)) (node (lf 56628540203047) (lf 186923151433810) (lf 132507192058031) (lf 3219847)) (node (lf 16174817457) (lf 68725718556749) (lf 8255135803) (lf 136349643374616))) (node (node (node (lf 5435957257) (lf 136352327729216) (lf 5435957257) (lf 5435957257)) (lf 125907840344261) (lf 15839568068) (lf 3408183)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 7315628109) (lf 62129722712109) (lf 3342687)) (node (lf 58827831877675) (lf 122060287959190) (lf 13577312604388730732592) (lf 10470088732)) (node (lf 11585104751532957843482) (lf 139103053717709) (lf 14093884496544365527102) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p2482507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102e071840a95530d3455485c095970d341af4ac9895e16f2563c4cf09352b161298259020e278a561c1dd13c52b0636e874e957f134c55ec51908f52aee2d0835c95730d341b9440d89a211e2203c40d05d2101a55bc0ab06fd2ad63c5807295670784021817288230d4c208836e956317442fe460d8eba183400346a58e9a1a92557c5ab155b12d42de4aab808a05ca3a9c7530eaa1cf2317c74d0c5d0b5e1d584e1008a0b5a554c9bf06b92a9e2ae849a954b12c414b8aa385660dbc36e86b0954314ac2f34a9f924216dc4244a9d920a16e44244a9b83aa0942069c08d002e034c0234a9989ba173a361c6c305c52a5e27c85ec8ca3194438587590b811d8e19682b88c3f187c3b14a9589ee1642549c32b0b8a275e4eb875295230d34137836113e611ba547c04505a5119e232846712a12a361ea835e95170e942e74a898b420d7a4aec0b1015a2572532c26f14c92a1e19582ba950b09a427c847e9507103c1c24a81871e172a4ddc393137529fe0598a7d8b7207ba53dc297092907360ec81cd00e519de0e4867700bd1c5638a846e93ff0474222471593fe1c5253cc70514cd29de1cd85ca8c9b1d543264653899a171a313c6270ca518de31b805e94eb0a5c539c45f092129c602f86c70eba18d2537c74f0b8129b62d5834d0b8629ae4df835e94d312f423d4a67865611124e6c5ad10911af635e82e29307273452b46d393061b4a532c45f08dd10ee21d80c894c709bc25b847694c3049c0644a5f89c2230a52ec9cf08e5296e13789d494b30f5c52bc26f06c529561cb85ca94a709a41b14a518752172a527c5a9149b12cc2e14a4b83be165a35fc5370bdd185e17186170d7d29260d68184948f171406487590e161942522c28708f925e609b897894870a7c26084a09483008c01281f08dbb1db436e46918c761ccc3484a3f8206024c0394a3d8b4e170251dc1d100e528e62e085ad0fcd28de26f859683a7078c0e98072946b0d0c03946b98b4e16fa0d5c093035601ca307c60f0d720b8a519c45f08e128c60e38a2f866215fa516c07d00f60932515c4e709d211ba514c34d06e1180615b807f056517fe30085990bfd289e3b386d58eaa1b52512c5b3045e07ba511c1b302e528862a48578943f0a7c1c24a1d8d760b8a50dc20110c928662148606942f105c2fe4a1589c227923e5c77b0f960032509c5ab0b8128462d685c0941f094c506c23b047a01ca4d1c3d508891c6e4d1871a941707440b94a098a6611ea503c4f9078e179a502c1d702e9188639e86210ea616f2501c30b0612179a500c55d0c090d2e4f382d305aa09fc1a549d9853e0e0213ec27d13b1187e30f87510b8127fe3a0876893fb0964080825093f7081c3e2427d85aa0b4c13e834a93f3117c255847293ef051c1d480d893eb086c12746d9801a0c3e132826705a501460ca8197061e0142311c6d90b7a188c3ac49f38e2a1d0436b49f183aa05d24f7c4730e231c4430f89ed8ea216f24f5c997087d27a60d4810100e5279e18c831b05a927961d585ce910f221c3cc800c9297252c38849e3839e01ca4f0c73b13bf1d9438849cb9396270a4eec213040e21924edc52d0bd1276616a82d306060a4a4ebc4450c421c124eac34d06c1274e31087530b81274625a85be8cab1d7c32a49cf8b460d82450c7b1114200324e6c445132f265c36949cb937e170a4e4c9bf06c5271e4e381d503ae21f24e3c80d03be208a4bbc9770e21271629985e893870f5c1b149c183aa05aa4dfc9570ea126f61cf89bb89c2173a447c88f001926e61a082d4936f12bc2df49b58f42231c03947138eaa1c4a427c84f0f1600324d9c14701b126c631086d506c526be26c8170935b077c2ca49ab89ae173a4d4c4d70b91269e3b58700934b0e2c2e549a38eda1ce24d0c22f0bf919f633e876d0c91267e2a58545133b017c17186370ebe1aea4cdc4010bd5266625f85c88e131c2c38449978eca1c0a4cac76b0e711c7e3aa871e8d0f189c343499387ae0484220476b8eda1daa4c8c71f0eaa1dc24c7c7550ea526364b2874e9317105c22049898ee21a063aa8680930f1dc4370c7550dc1261627c85e893071d943254979828a01ca3a2c7450b49250e4a188c10c0625e43034981869a0f8c1af497f821a00c4066497d80be00e431a875d0c5525ee2db81f092f31e64458856112f221b411e807310a2078c1058259027a1fc231fc6af0c3b017c30e863e92f3081442849778c3e1d442df497587ba11024b9c139029201ca314c67d0c521d3c2df49718a5211ea4b7c6230db125b63b2876292d70e8c2e5496992c61d3a4b3c15902d9250e30185eb0ab622c444389430fe217a42968813040e21424b2c76d0e35258e3b6867c92c313742e4495f8ea61d5434c495d800e017c308875f0c6d185600386138c2a184a4adc7410e291a76313869c92b314942f449578eca1b4a4aac06312a7019411f4951800e0b8c309874d0d79253e0a182588c37001c30e861a929b1d8c4a5c7650ea1252602f81cb0cef18d43ae8676928f214442e885704de0d72178c2f100192516059837292870fc420182f49283057c2a58492927f02dc11181ee927b0c9c1ed844492772104257884292730a0c1b34937926a24442578912926b12d4255891a926720fc25a88429263218c1008824925f1e1c3c781f90f69) (q (ReplayFast.packedGroup 6 0x11025a1c023004203325a0c311062e15f259fc2f905ee0d8a59ec311062a110a59dc32707a610f2376c35f05fa0d821f2c6170de60f921e8c3c10c3218ec37686fb083e0d344ea835f05fa0f921e1c6110cd5039e073835e81bb0d3c06e83d107820f0a59cc3c1083d2cde130825d06c12cd629985ec9667044c07c80c887830d3c1db835e812f0f0404b42338bb603e41194b3181e203cc2fe46138cba04ba04bc0970c252cbe18b83150bf12cb613082630cad2cae2ed841b046522a62bf857b064e22a2118c5db04622ca62a685fa964f2c5c23b82750d992c962a1849c94c3289433e8a609647141c35e4b21843e2bb258fc32b13052c763808440963715242d785f89633110c2b985fe962f13ec2308470962b0d3c1e4835e9627151c27d857a846708cc2fe440d84fe1032588c9950af52c3e01880ce961b002c39f4b0b8a861812584c909161223f2408c87110212c261a68af8960f002c37a4b05804600840654b03844e08a41874b01866a183c3634aff93be1aca38cc71908e52bf6093811b0ff52bee41b800b0e4d2be61eb835e95ef176c44f4aed8bb6226a531c49b094206d42b449878bf2261c1b74a1d84de11ca50bc3c907a61b0a456c32d0646222a454c5470d99229614a82b2913f16c450b489b8b5e15242fd4897861e1aac14d48938016213a447c00b0e51222e209841b1339026e1a880ad0135222640b88230a5621ae00586e890630d441af481180161c823f7c68d0c6d1e7605187288f2b1424531479180be1cd42aa476d8cc2193a3b2c3271339131626285c88ebf1bec20f427184e20d8a31fc3130c7e0a723aec1c30afd1d563a587e504021fa23a6c47d08f60c2c147474b8406083440547498b6607b23a3c61d0dfd18d60ea824e8697104c20b86c30c2e18d430d84630cad09f61a5827c8e8316e4576400d8f4e0032395c7b90e551ca63da87288e4f1e1c39347218f1e1c8239fc7a1111d1c2e3d1870a8dfb1ebc37e46f58efe1bd2377c7ab0ddd1bae3de86ea8dd31e0c37442f58f3a0bd2367c79b0d9d1a4e00f869284cf00bc133425b8f26096a0b3c02d02cd0a9618d82a485430c6c15042a386360a8a372c79d0dc90a76189829c85370c4c14d429986260a6214ec25f05390a6e12f829a8533097c14c42f58f2a0bd2005c00b05e9003644b800c8e5722a40064729914a0032393c83100191c86435800c8e17224c00646fd913e003237ac7ef00191bbe44d800c8dd722b400646e990220032372c88b00191b3e444800c8d271e4400642ef85de0032133c2670019096e12d800c85cf0b9c006426584ca0032347c6930d1d19ee349867a8ce31a4c33846338d2618ca171c6fd05c5017e37e805e800f1bf400346318dfa18c2356c6fd0d590d5e3a683568cdb1d3433646658e9a1992322c74d0c891aae3a686aa8d9b1d7c50e46118ebe1842362c75f0ddd1a8e3af86a28d1b1d7c34646198eba1862334c75d0cd11a9e3ae86f48d3f1d7435340fd8d3e03f200ac69f002919d634f86748cb71d5432d46438eca190a31ec7650c7918e63b2863886031d9418040878e16021a360c70b0dc91ade38586b68c4b1d0431246b58e821cfa331c7410e4119863a086b48c831db432043c38eda0f0a0a8c76d02a1026e3b6809a8b4b1d2c2d2465b8e921692321c7470b4913c639584f08c831c9c278463d8e5213c21e1c6e9078518e637583c286af1b341ab46358d9e0d5a180c6c506010b8e36082e282a319840a846258cc6054207ec65b01f9026e321809a810f1904043405f8c7a017a30cc63500bd0c3e31c805e802b189400a40078c32001a13ec30f04f92b160158ac4954b16d4552495d8046257249fc5b9127d1aee18b86ba88cf098c2334a9389762a4a4bec02112f925062db89409567137c5594a33895628ca51fc4d3140926be02289ae82c300940b04163804a058a1abc26106ad155e18b8556866b0c4419a427b84ba09ea2aac3170aa9108e18a8422883f0c5420f4421862a108213cc25d04f100e60108038806f008401b429d804e0a7214dc02705350a66013829886670c44199433786220cda05dc023017502e601180b883570c7c0d54349863a28fa147c265051d011e0148046868f0c641a441ad86320d1a05fc02b017d059e0d681668acf0c7c2b34af5805a059a21ac31d08690a36132828c852309941484569863e15a221bc31d086d10ce18e8432854b099c15242a184ce0a822b5c31f0ad50a8e13382a2818300ac06040d38052034a579c54908be124a578c85f09662142577c29f09352bb61a680b306e12a3e14f8a8e8c7718ec02f4aeb898611f2308c611000d2ba60c2819495cf00ec0b5461f87aa187a4f4c75712b611da345c69f0d151a263b686888127024c4f447458ba2169c30fc61f0bc9195e3b687448c27037c00386130cad1aee17185550d761d7c3974ae58ed61d3a571c3c50c0d2ad642a8ab495c3174435c894d929a1792564c5a915912b7e25c85c295bb075412c4adb897616f256cc1db04b1197632e805e95af10f4154836e95ab1e8c207837c8257017c095865d8c6a1d7432e47338a521202031c06500c60902348c5630c090e0e14f8382847308e4348805e8c771ccc31d49cd8b4e2732569c5ab0b5a20ea568c85b10ce105c42c429384ca0a4a567c4c70aba1652566c10d04a9) (ReplayFast.packedGroup 6 0x258443085c912d62efc25384cd09ae215c5f7885f10ba27cc5324c1d8756219426e84d7183a21825f7c5c909ae2fbc2e54c3d899a137442f854910c12fbe1d58865072e0ea41d1885910b62fbc42b4c3b92ae0d72566c21b159926462a48990987309bc5514c378cc61b5a61ac40f176d2fbe1ea8bee934704344d14c33844e08a44ce4c318a9a151c4ce4c2f802e05c2616c32b09622882615c04f0332065427a8184985304744ba4bbf8756219427c8505177e2172613c4cd094530965dd884a973f2e7c15d49b18a0a09bc4d849a38a0a0cac53289a30e121c5a611cc211095264644d8991092d30861d58bbb10c9307e2588297057129ce25485af0a9229ca579c4a915e529d62d8854914e93076282885c983725342de4c1984d211ba5f1cbe306e9305e1c0837b021202fa60ac89b0b3e12423a1c5730eca175c2fd46818d0a1a0436087710e85304e04f884e932f0f5c57c899708813046195844296770f4c1358b3b132e0d72604c5d71811303e1a6836e981b0acc24889650d612c8e11381bf049913ee27d8b229817152444d85ff0bae222a604c5d91339301613682b297db1dd43b986b70d6a0aec2be803117d306e40b54be18b461242552c5d90bf11d961988764928f2594248474386e2168444f43ab8756258443043ab97c2216c60188510656301c2e485cb10be129c26b885d07561f144b5839710ae21641378297069a0acc55286b3128e2fb21d5c5c909ae217460188510756212c3a181c310162f8442d8b4f17d21fa45fe885697db301c2b68be110b6103c20b8bec8e87300c4288c0710be12c45f0885b06560eac425856d0b92135c42e8c050f8a049c604857d0e761d0c4ef87090886111420783c717da17c456889a510ae26145324bed90ce180c30385e709e62fb2604c3ab10962f8442d8c050f8a049c6018851180e217c258832b0a8615244338603081e110c38386b5130a15fa602cc0710be172426b885d08be172c601885109622f8442d832b12d60e5c42b885904de16d414b834d180a2a8c2a1840f0c062b42603c4cd0b91301638d857c980713842e44bf1881e180a5ebc5090af5278e1f785ea875717245f889e310b216d41d585e909f2258443085c9094e2f8442d84d709c22174428845f06560a5c60188670bd60fbc5eb84f30c06181411e843298071524510871b8e3612421d5c9e317c20eac2e48c0189c20eb42e54bff8476159a4a3c3c712ae251a1d5c9e310b2172c1d18857069a0eac42885c9094e2f8442d84d709ba133442e886110be117c137832b0b6a0a5c1598aa50d62103c5688965176d283e24887230e3e1b043b8836f0b422ed24f1c9e314aa1f124f1c5c9094e2f8442d88550f16135c26e84e1099a2174430885110be2694195845f10ae09bc5fe87e917f617a427c846f0e261cf45108867141e28344f14bfd8656260e08e83d71305278e09889e304a12fee09e8bf983ba09625fbc95717dd2fce1a6835f06de255c36f4be197c217225f6c1b70acd2f862f484f9094e2a0442c8a7710ae2f8442e84cd10be2fcc5f64bf588de27cc1ae4bf388be2a425f8c4cd10bd2fbe1a68359128d2fb6270885097d7029c4274be98bd217ac2918bd697cf25044ae4bd790aa0fbc5eb4be5823a03225f1c6c10e452f862f585e907d62f6a5efc3f50bd52f7627985e8976f2edc3014bdb90aa147c298889297b302ac207837e97af0ffc4494bbb840a2eea5eac96303d92f4e1c5837a97a306cc0da8604975329fc5d487409477078451d4bc7894e2f1c26e892509c2133426b88c1123e245c2b88a8112052f3e08380be8ae309bc22f85b5052e2a444ea86d10dae259433084910ae20aca5e6c20310c92f2e14c8bc98d561af25e3c90f023a0f5c26e84e109ae24944608b1f122d2f160ac89c0978703fc05f46838cc61a0a148c01d05212f061a9835512a11a8e13c86a30c592efe23f801d109d2ef63268704977708445dccb4f0fd12ede2a18490976b16c420b85f897670d8c58a826b13392ec61c785c6975f1b4c0654bad88de168c1ae4bab870a02fc083825297531b043424ba78ffe028c37e4ba58fce2e8e05187269743028c44349b187aa26c42f24b9f8cc21b5a5cec4e90cad267e2bf857b06620c9c4cf4b9b869a2a325ccc22f15ee262453f4b978daa1c4c5cac9cf08dd2e4e2938519112526c64d887669723094c12c81d914192e3e57285fc971b03bc07c84409717028c39f4b8988c6190a5c3c3510c852e16230846e970702c41164b818ab6180a5bfc6bd08c618525bec77d0fda2672594c6cd16a22ca44ce4b7b816203225bcc22f0bf52dde171872c8aa315442fd4b758a8e17ea5b9c7fb16e3028c0064b6f87be142c2f24b6d86220c5421e4b6b84c209741ae4b6994821e12529c311062e15e22f1c4f90bc6294c23f4b67960a2cdc4ce4b6591a222643d4899c964f1514248422d845a07ba538cb17164e141c36643338af615fc0d18a7106652d8e471800b0e552d8620785fc961b231c5864b5f8a4a179a5abcb5b16ad2d76408852b10f92d66296853716b12d6e292853116b3236c00588a096af244c469852b00161bba5aac5ab14512d4e1a0845896a308dc11a8636969f028c4274b4d823e1112454c57f11520cc431b4b4b87820d7c1f2c6ed07c92d2605187ca968f067c2fd4b458792))) (q (ReplayFast.packedGroup 6 0x10c60e78250849f15b46038bdd0b9617242538c730c0e18142078543188e230448f884708be2f8c481838b086223d40398bc703ba093c4024be38b6e0a5c0598be30921311e6398c9e97bb01ac3dc8605176f2f742b349a383aa1e0c36d471b8db6094462382588497300c3e689a90fb225843ee8c070fb61c6c3eb85c9094e1f443bd89a30fc217ac2f48c9f09f2092c3e349a398061f344d487d912c21f7460387db0e361f5c2e484a70fa21dec5dd87c715221b6c3e989a304b12a4605387ca8e37117c2e484a70b960e6c54087d30faa2a445db85050fc1092e22f84390656092c53287d3134a0fbc3ea85b5052e1c4c2a18c9c8e271c6c2bc424b86561c5c38987090e7a15fc2bc824b0a862fc46084bb7852e16d41a6826f08be2a441b084f90da2179c4b28447176d327e2e5896113521b6c2f485eb04b209441868451020228345fd8c9f13e614ea64fc30d05e613cc2028603134a10ca64ec6050c06042c2194c9b908e07dc4404c9990da07dc4194c97937620ea638c15918e1089e2d782270aa617ea64ac03f02e9265e0908996975f17442828bae99272eec3f04c9184161faa545c4e11515323e10583aa991b1fac645c0a30e4132261178af6990f0f1c2f54c8583ee210a127c78b049d320e4b685e4990308bc5764c7f84ca0d9a63ec88303ee212263dc23b0ac2181263cc5b316a218dc20d85fc945316c420b86dd0ed628a40f2889e98ef14cc2404af38b5e2bca63ac5b1016608bc0fa8989113d31ce18f831d0c0507d611781f498e3117c254849298df01140ba4641808605d22b9c7650ae61902636c019052531ae0b6808f02e12c1e3fa8b06941f0a5c2d88417141e167c2d18986971f169c0fc8a3d044a2e3a634c8df0a3e14c44474c6791be14ac28d888e8947133c14f84a280df01bc038824098cb00ac1c24c63951217921e6c3cd08261102630c32b08792dfe2308b7e946b0f34209843c9403315450081d3047628d2306c60d0d4209e22b2c56504761812553c4c9154d317e25e847898b3100c550478b827a1e2a4fac55915dd13de0ef816c850f0eac43182870b5a20aa143c3ab10c613dc43289f5050e217425a88610bd214b45a78754984b21541f88c58850f13dc4328959050e218260ec4ab10c2256442e49f593ea212a568c1df04a127d625383ab10c6213c00e801708fa05d442e81df096a218227bc4f710c20eac43184b510ba0a1e143884e8f1704c403944f7984a307462f84a70756218c27b885d0956217c0ef874f0ed621543c58ad118c2216c4d683210686318c43389f515de2162631ca0d0c0927d63ac87090e9e174420b89f5021a110a4fac76b13ea227a568c1df0a86157c2ae88670ba217e42fd821b18c6103c43383ab10c621543c5859704aa13e44b9874510b62b441ea829f06f60e2442b4c63881e15742af88550f160d041a1825515a201cc07f8a1e89ef307425381df0eda202c2948c63032e13dc0d8818498c7077c29485910e660b1c51f4c618682165260ec4a70756218c42884b90976217443089711839317e1d585c110c528d65678c551469317603e807f0afd316e09d825898b3100c4494bff878a2b8c5ff8602850f0eac43184a7097611f4143885098af0eac2e2886298ab1574301810b0c09314e03f807b08852e4e42a8b92989b137c2ca497792ee28ca611c04305a127ce2e484e1180e07545c8825101a608ec325caf502d50eae41589f30c9607dc42583ab1016075442780170036308a1d5c3ab0eda219261ec38b0b99192e1d588651776212c61e83ab10ca2eec4258c4d0be2192c018825104b204041208c51836605aa626c64b00620eac43288550f16219c5dd884b0db609641288a0d17f602243f482131016308e4e08c0702ce0652325cc23075621943258c3d83aa3076405876d84262ee236dc1dd039e283412983490c0d193e60385668c971b6c4f9882b0eda216c3258857134a216405985c912c226f412c84a7183a2184428810d0656193a5d7c4a9177d192e3b6885b0db627cc41583ab10ca21543c5825104b2086c0868101187a283404680cf0c92192c4b1895713be2a342ce81ed02b205cc26b8bae987b086c4338241036605b441585b3075621942e884a709ba307461e8b1110c11db636d89f30756219442a878b1842094412c87e9043604340a48a0d10ce1db442b83e3019e192c4ab89df159621641c789ab0b9e2ebe626885c8edb0eac43285d10736301c2e7885f094e137460e8bbf10c11b6e1d588650eda2ebc42c8a811376216c42883d50db60d8c52b826910ba313e26b847c8db727cc1d588651776212c0dc86db0c4e033c0868258975f1db41d588651776212c0dc89f3105602cc5d74c4d894e133460e84e110be29944284baf975e0d341d5886515962a341f1885b0fd230860a082588edb215c3b68a7710b51db60dc89f31056308442589a510b202cc4b089bd180e0964430885110be043419580cd0eda307a625c21b04a13126032804688431bdc2104c47847625ca327c0cd0afe1ad432746838b6e02cc14b8c4706e6168c0f886830929311e2db86e70d0e07c2622c3d50881310e3438a7e988317f44d38440987f0e2c60b4bef8b6e02cc14b8ab896232c442fd4bbf9136152458849f38f8a27cc50a885093e727cc3e24aff88de2bfc15949f3854e) (q (ReplayFast.packedGroup 6 0x239e42a88370e9e258c18d831d11ce1b943e881fb14fe07bc46d88ca8dcb027c37247f597e21fd2677c505096a32ea3fac7f504162152333cc0711ad001e003866702ad33b6023816a99d70a5c1b74ce9872e0df2473c31d063e086c11788e699cf168458d4ce584de14141ae8a27944e17920a8c46302a1338e101889299c3091c2fe48e78c12239a66fc1290c39337600d819899af0dac24a4c73882e227c566844093d309bc4f485c291b702ac1c2481787ea1152038c9df14c9019e46d8cd7102e01c40eb8319063e165426f806702d6005c023809d00a101c646d881703ae0c7c18c8595099201c457a4977895625da40bcc73102d336e26984f698e7236c42a8c73040221c2639c1df18e53366388847098e70944037cc7300dd335e03882ed030918a6314874899ab0c7c18e860311cd03de07b80c899a71dbc2fd4945869a2512668c59b03d9333e2828ae0999b174444f4ccb8bd20c342f54749845e1d22664c3ef07fe2bea663c5c5198b32a43a84cc387fa17aa660cbcb092132fe2ca83050b1d32f60d7819499770f5460d4cb9897232de1378b94996b0f541b14cb383be0952658c04f033132be2fe81a50bf132b602f87349957096412981e3141932a64ab896d18c5329e0ef8258994b17a462c83f10a362bea650c51b0bd130c648c8225107d1976293851916c504b632e812c8cfb028c39541f3819a19f40f94b2582b22c925ffc52f0a3a2d8a1a5cb2d06952ece2da8bb28e870c443a14b298b662ca2199c02506652d2e59b8b4a9797097c5e54aa98b562aa22a0c02d005e127a29cc53905d615021a5c31506952ece2588ca096532cbc5944573862215ca5a0cb6b17650cce5a0833287a30c541e8499f9682267a5a5c315169522b618a88ac936316c44d84a6185e62ffa3b2c3171861177e188876481bb177c06e49e783ee29824c3c5b1130d222e18a888a84fb279c13e4be18b6a2f825e5c315179531d62ed8c748c1b09743064bc184c22f022b8c4b10ae12df63f98b7c94eb12a453a476d84121db2532c4ad14c9325626c8c9483eb16cc0fa424f8186093a206c527081918fe013863e91132d6444449f5898e27d262fc52518bd328e0528b8a969302745a44b598a462d625adc51f16b521ae40b886a91272154449488f91be223a578caf110c50a9601782a4854700bc15148638756218a593c8e700161baa30dc34f06a2186c35786c305322c9a61dc6d315f1169653f86870b4930de61b83608d6730ec3594ca1852e1c3c38b86dd18fa1adc1b9854505660c945e04c9b8a4617a25f2c0b317c915de19584b1056515ce2bb85729933028c3754c85882e2ea263ec4b1052e2f8636e896517c20dca573c1dd15cd06c60d8819498e306e42bf4c1989f23062161c38505860dfa5e5c41708262f2a635c509037a15ea5f6c51f0bd11c7e38f877115d90a8601782a093d731ac0238170934708041d547a7880617ba01dc1dd007605d23bfc77317da198c63841cf84a2094c0e7878a849f25840628c03193231f43d38c070efe26a412789a319420cac50789eb134a326c4c18ba503ee321439049a389622a044f58a75134629dc64d49a384de268a507c4b10a92283a64fc01d08f9321605187e703ee1faa50ec4ad08be28725cfc32d02521112585c32d088529ee256845f14f5275622f84ad04de2fbc32584729363105c44f85a106dd268e38e895713a91c6e0da816c849717442fc40c592c21c6c06287b111b6249464f80c50f4e092a38dc0c504961c6c4b087a7990a21f238dc0c512c21ec446d89f30756082441140c5849626a438d80c5049d1e863fe80a30ddd031638d80c50b961724253824b18061e841c7838b0a0a326464d8ca107aa26c4137859f0b422fd23d0c0c50e361e8405280a70dea084439047a19806092c60385c9094e1c6c64c89eb193615c43bfc87b03ee210238dc0c50b9617242538c0718062e7c3bf839b15021e9c3d0871b11ae231c2b888ca8f431ebc3d085710f451e9e45887990e351dfe5cf877f11621e644f98b0b10251dfe3bf88cf0f4e27cc40e82130ff62fec4d14c8f8a8a05fc2784bf181461b923bfcb0b0efd268e50686db04a11dfe64783ab0baa26c43bf88c7014a1fd23bfcbf113461dfc623c25904a208ec3c54bf1805200b44e087828eff1dfc4f987e4973f26a43d588d313e6207c585c209075503164d480c50f56234c48b8c9f13520314125824f90f207dc41f40c58b9617242538c070496300c1278bf1193203144f58b9f10f620b45858877073615c464d4b0b90f6117c2b68439075a278c5db840f08662f8c0858b0a973f301c06289eb0b92129c2e581f71082117c2da82970ae220e41cd8ca106562e7c2a186050c06042c6234b9f930a1c4a4f5c87503ee20ea062c5cb0b92129c2b6838f07162edc2078c9b1942321c1958b9f018a27ac52b4ca1907a07dc43b4b9f84de0cac5cf8a56993720e40fb8872976f181c30181b7176d311e4f1843297e3093c64d824a8c971b0438b424f980e092c601824f047608f45f887b911c628340ee8259011a192a5f8c5cb0b92129c603856d135231cc64f85eb0bd200a401680610f321ebc1e384f9061a270429d82f309e6180c207844708661e9c1c5832b136a09bc5328b970e2e1c1435b843f018a0aea5eec54317e1093e1258c03049e) (ReplayFast.packedGroup 6 0x17a41f88d678a36341a6b2c4030d7d358e65585ea9ac3072c2fd4b4b8b42175c5a54d5f8bb2104c2fe47378e6e357604f86ea9aa71adc15c4c158a9225943b58c148e6f1cdc43b885b013a080c3fd4a2b897228aa6a3c1a318111cde05087368b9b17344dd8bd3070226ac084843505230ba41f7829106cd34ce04f86f49a1f027c3934d0b813e1c2a630c09f0e55188e25c862314b11cde39b8d588b9b33cc2e647378e6e34523aec4b70a120cac3ae4bc98fe226ec3fc473798c2089439b809f04ce027437a8d4d081e105c385839706f51cde6ac87371a292cee0a681628e6f31846aa82250186342451e874f12c607bc59d80ab07ae2f241b48d0f0e6d2f2604e8d330ff12cee1128a3d0e9e1dac4b18d3d0eb21c243a889570eb61a746ad879116751cde51e874f12c6089439b81ec967707b46a981ee8f23106c68541cb849a11140cf81ca8e6f089451e874f0ed635444b18d3d0dba105c39b8bc9127e34442ff8129052e068c59d8790942f0f4c2ff8d51142e1aec66f8d469ab704a412680850889356604f873e9aaf12e42de4d5583f234225e4ca3d0e9e1dac36e8963044a105c5e48d110bfe123c0f64d33813e34ca0c8c19108dd354e6a8835f0b4234fc2fd8647034618ea6a8c317062a17fa630c82d17b32e94101882a971f105c630463986a618e2509cbd90bf91cde20b81f9044a284c5c7874f0eb216842eb85d912c61b743b5870903da24fc1b785ff0886068c24783298bbe155435d8737065218726a7c827040a202a5bbc2fb16ed34ae2a48d2a9a9b0f5c0908c410b42265a359c4b704de1acc1594d4b8eca30242fd4d498bfe17f42ec8764967717fc2fe854d0b422cec6044d47963209326a2cc090c8534fe1a68351017127e6368835c8e87027c45046798a362c320e5c08500be1d0c33c81ca8be7117c25584130b821d444ef875b0d3a1d3c3b5896513f209bc13a85f30bf6226c113854f1a7e330609481c1049917ce2eb85f31981350e0d181ec9a8301fc2224d3f92ee27e413a8b7796ee145a621c3ef1885337e08b8cde9a7b008c01281ea9a7717445b787649a730bdc1ae4d3784ea2aa417f8476825b020c0964d358a46348e0058886863b1b5c2cf831c810302046914bc986d228f43a786dd0ed6343c688889f06260a6c2eb85d917921aa41e986cc9a671c9c42782670bb60e142078b8e8f232e3c2ff85d716d20c5c3c84c058c7e3012698c81f04de204a697c6430bea124a696c225043e20aa695c9650ed6124c2cf8b1a9a5312b445f4ce799ce0dc2693cd1d0b790b4e022828309b20b4a692c81b1026283c41148e787de239a691c08508852d162098b44986f0d341378c3714e9348604f800c9a3f184433581609a3b1c243ac4d1b96aa2b0656085c096c316845b08384844f17ec113854f1115039e073844099a711942a7864319a53466665890b0a360fc45ae489184be0984448841706dd345e011802706e901060148040960719145814d15813e1c82689c74f0b792c2e08f8b0a9a23105c60748978626225a687c76b0dba097c4d8889097931d64384874f0ed61b7420b889f13622aa421e85d70bb20a6c17b8bc89a1b255c52b4d0b822e1102534c52514d1342604f872894f31b5453c42b7856e180401b4d0780161f2a682c0910b211486290847e8c1710bc3054d03851611fa680c143026a01ca67fc8250a5e14744474cfd885e180a67dc00b0ddd33e640e852316b933de299847e99eb086c2a1840f0c1101060208072953f2a7c2d785b310812a7654e85b30b6220ea679c4cd09c20a8a3fac5eb199617a440387f5105125ce4b985af0b6223f2678c7e30b5e1f6a66ac3f108062bea655c3f10806223a623c51f08fd310e1ff8b5c917b310c48984b91179310e25d84b511712b0e561847c9723002c3854b5d80160032562c33508792b0e145828905ea099251dc00b0df9289e384843c863f0c7c2f54a0d8aba131c2c64a0190fa146c5ae431987aa0c624f9c02b005e0e024f0c8eb07fa1fda4bcc5eb0a460fc45864973924216d448248e787fe2042471c7f90b6a1ffa46fc6ff0845019e0338ac291af019c62348d380ce32aa0e7c067039d233e03389f28db7019c36d478b80ce1e2a465c0671401231e0338b909163019c51d400b80ce002a0e6c0670399024e033809290e3019c506485580ce2b120e9c06703a520de0338978902f019c4b9407380ce01ca3fac3f10a462c9a3bfc10b020e0dfa372c2f91049199e00e8366863f0fbc1ff888e863b256c2374319944e2a3204ac091012a05ca17cc5eb07f20fac64d888e85cb23cc4018401125101be22082f90885019e0338cd50b6620da033c8e700ce237c2e0883703f61b92033c7f511c60c6418e82e5119e019c463839b102d019e60388d700de019c2e4431b97de310c373406780ce135c27088d30ae222c2172c31b063e199c1724681882e1a02333c06f19aa019c5078c0311610bb653289e10af101be03788ca85cb235c266849a80df2a044678667137622c4033832b09620c6c18e8bd3118e33542a4806f10e226a4469826f0efe2c8442a406f80de1fd42f488e280df019c2b682ed05ca01bc54d89a90a75239e473885497e3281c22248e7906e019c47388df19aa301c46b85490bb61d3c3b58b78969b0cc45a647d183f629fa372c6e50fa1)))) (q (q (ReplayFast.packedGroup 6 0x1d5463b87a1163e11d41e483d303e5285e121824f0756090c2f8873713132d2410187be8cfb19f4402479d8f3a200a05dc95706c501f62f882430176262403e83ab13471cac10180a3100926262f8824300fa16ec386469b8a52165a03ec0bb00fa1a6c0fe879192521c3610288628d371cdc649407d8e6e02ec03e8bbb043f087c432407d80fa17ce1078a1a80fb324c093865100fa17441ea8205038228f443141c19882104c18a874f0eb61d443ac876b0d3a255c3848b6b0be501f60938651114e238449481c1147a0f5c1e983c90e9e1d6c3ac869b0ed61a7431387090bfa093458c841b056a01f406746c9840a1f1234dc5d1114e24a40e083d31ae117ce3c88d60817702ec2f986958406216a2f9c0bb16e50f962d08b4b03da1bb46a385fe83770f9454440bb8be602ec12780bb134606ea326c961114106ee05d81bb043e0eaa0ddc0bb0be6321c0dd44758bb60f5c09381c7049a1a5434c876b0c9a2bdc2fe840f019e032401a80ab08e90ad66a88b4683e7176c0f986950d2e1a643b589570c9a354459585fb0462151c5b341f38bb6049c12681b9174a072c0f98d690eee189c34380cf0e9200c40ac816a83e71fb4051825a8377049c0dd82b5145a07cc6ad42b58d321a6c32687091a82033a0ddc1270376072c3c241bb8756049c0dd824d0bb6310420d8413062a0ad4380870d0e061dac31389570bf6033c1b1819f061e18bc4a4825d00221d941358038856b0eac09381bb040609342ed8c41082e106c18a840f088a2e944f380ab08ea0cac15a44759792028c13388870e160e4c1be42b59292067c0cd85fb13121d220ddc5db1882106c34d8709037507ce5de80ce837711145a286950d2e1a643b589570c9a06ea0e5c023004200940f941bb96863544067836315122cfc12e81ca817717cc0dd82251aee321c05d4229856a0aec259829c817717cc0938651037608944228229044a049c2e0875b0ea21d6431389570e1220c459e8441088a105c06480cf017601fc58141cb856235a436441bb8376072c40182278406218a0ddc1cb0be6049c2f081fd0b8219443a7875b0eb21dac34e8709049a06ec11381c1041a070c4004227968a35441eb83d30fda2c6440041c1824e07f42e087590e122d143a7876b1aa21d444ab875b0d3a2dac2228cab064e2c620ddc5f3024e07f42e087590e122d143ad869d049a1d3c3b58d510ea2277c3138651039634e4106818d037607043f68227078e2d7c3fe8d79142e175c23085fd08e2106c25c8474942f0f4c4458a16844f1fb42b681fd0b821d3c3b58d510eb21c243ad869d0ea2049c3c88441088a35d468683230ffa302453482270ffd34e62b685f3024e07f432885e1190e32ae09381fd0b821d643848b450e9e1dac6a8875112ae1d6c313869d16d634e43c884451ab6270c59f80cf05621b220e5c5f3039635f449885eb193632aa6bec12703fa1944643812703fa17043ad869d049a038c2f08d39038608044304d3983fa17043ac8709024e11143c8875112ae2dac3ad869d168a1d3c3b58d511ac22dac2d08d391ae1072e2f981cb1af707dc6bbc1fd10892a56587816e88eb11d413b897d019d072e64381ca914728b406741cb8be6049c0e58777152a1dc20e5c5f3024e072c451870d0e0a2a5634e898f049a28f40dc89310a5a066402787289147049c2b68b450f22111454a86970d32255c326898f147a2cfc4518d51024e19443648d6380fe033a54ac1270ca215b46ba88bf09be317c12681b9088a0c84412852d032e2a546b14d759ab6049c2228791168a35442e0875112ae2dac59f86c88397072c381870512ae263c51e8d76839717cc0938651168a35d40e5869712ae35de49889c514ae24520e5c127114611141918d5101c6178462f81ca9aeb11141918321173e1e446a8856d01c617842e0875b0ea21a744ab8d0d049a2dac0dc8b47040206ec60485fb0a86217429284d30b212d1e6b88b471291072e3c881cb0bf635c62ed85d70bb2086434786c298bf080443146c9866a1b2436386cd0c32175c2a846518f6619445a14b19849a071c58c4c4f9386033c0088d70952b146c54a45f38e6e1f5c2f987df12c22d2460187dd0f7e1f3409083d714ce1c0c4ab836314b209a462787d88be717cc39b8ac583f21f0a2f9c737158a1f744b08737158a1f743eb87df1aea35dc2e087590e121d444ab875b0d3a1d3c3b589630ef21f243e785e11ab60d7c62f85a1069a1f642fe85fb0faa34342f985430f9a1f6c251815903da1f0a6bcc5c10ea2277c54b8a3298bf0d7c2d085fd06c609a43bc87c918be1f6c1138b3f088a04846a64ac58e6e1f5c6ba8ac51aef0f5c6a6cb490f7d2b1656287370fae1de43e487cf16921efc0908d4d0826106c20b87d513761f3453387010e1a1c0c3b5869d12ae09345918363038e09ac6a54ac58e6e1f5c6ba8c87158935d611287c2958b1f7c2e087590e121d444ab875b0d3a1d3c3b587790f92356c58a835f06c616841a685fb113635a43ea85430fb609ac3e684cf15dd1b2e30e888b0d962b120d0c1a1092535ce29b88109ae30d8c22280cf00fe2cfc1588335007218ce31986ca98ef135c63b440388060fc44084d698bf635a42fe4d6f98a603326b6c27506c535ae1e9832708892c66591824d1a96106c58c4d6988361d9262ccc590bd6) (q (ReplayFast.packedGroup 6 0x1caa1e8c66718fd0db61b685af07a2301c48f43d18b6608445d2436d856a2eec47a40ef81de0db41e880a111e50f461b6896b01de35641b6cb4916061efa10fc4b3095622e20a7c027004a1252077cb230b66211459185f1180e03bc67840b9843e02e4696814e823721342ed8b2c8173087c2d380b903fa17043a889570eb6189c34e874f0ed6046c1018b43166e214c69683e11055053e2d380b903fa17043a889570eb6189c5828b37017207f42d385c10eb61a7447f874f0ed635443a889570c4e01f421c814f0bc20f4210fc21f0467089c3ce421f817217c415a859d0b6216cc54f8a9d099a2e9464b8bb1023620cc41e8af907ae29e20f3cc9f0e99053e2b6821f0b4e16cc2f88a9f180e211205cc0b90b4e16cc42281e7017217c40a741e78172169c2f881e719e1053e60380ef94aa25ca020c041059d02e605e8b3301721a644c785c1056a1f7c04e880281732ccc096809d0ada087c15a8b33025a053c3ef87c1017212bc25a87db14121f6205cc7c50f860ad43ef80bd0ada087c696807d08722ccc096814f0f821de41fe86b90e9e1d444b1876b0e9228941188b2104661f6c50487d90172071c1268a9701dd053e100809d0f8904b669987be8173277c3b584b50f921f3c3bc805f0c3a18ec33786ff0c8e0db469f8163000a05340a780b91a6e3512077c6b90e9e1d5c4b186b501de04b42bf40ef81de07ba599c203164b304c3e240f592c603d40f74b23856a2c6258fc2750a0e2eb21b6c9630a920db444d4b199a121f7a504c4c314112c0e10187c48c370d3430d4a8f8bae2a3a4f4c4b913d1286e27f8a1a9407133c50146cb96da1b2a30dc59d0c352bde6a88d4a837717440dd401584e60052194c31706512b162ce8b60951f16bc66942ed89620bb253dc5b30c5119fe108867e825b0c440964a5b86222dda528c5af1a5517361c585cc84c7098c5bf4a2d8b6a31f250dc5dd191d285e2d88d1094070e5454749778b5225da0e0c5b50381225e013889693cf16d453d49b987ea310a32ec52d17fd0f96292865c87a306ec2fe8b3307a1087e15a8bbb125202f44d385c10ea2255c3ad86270d3a1d3c3b5892511c2229c3db821f108e0f941f0c0bd11fe01f421c811b13722c8c05980b10c761bec59c85fd1a920f8454443e5817a17043ad869d11fe189c03e843907ca044c5bd43e58b821d444ab874f0ed6258c1f283d09373046c06449a797761f844c4cbcd013a20121b6c5ff182a17640f7836d083d248e261847a91ff048c0e3824c8cff0814329c09d0fd106ee2eb85d903750f462fd85fd0a9a0f420ddc5a1037516961ef85110bc90ad64d482b48637135c32942b5856a301c48882b500fa02f42f88a81151623ec45c8a510fb220fc618831a856b01f415a85a5180e2a2c45d45a580fa169403e80bd180e2a0447e884101660eac512867f0d2b255c52d45a5980e29443ed42b5924626244b0807d150202f403e82b50d2a0d3422f8a8b106616942ed83aa8b4b08942d24695951622d215ac0bd00fa0ad434a80b317de1b9c3438a2507551a5661b8842856b23fc2a4869510361afc2f485eb0e16148c15a498980fa248c540898913b62d243aa498980fa248c545898913ce01f42568297134e08944dc8c150e1e27ae2f484f914c9279e52887cc937329443ee49a79a1e1f0a4c4cd0b0fa9261e5d087f092470eac101886b977619f234ac4b10d2914c6298886a907734d440948378eaa1afc2f588370bd11afe1fc86be906f148c1f58b068e7723241a68313062e0c544c3471992c629fa35dc1a30d750a4e12e826308dd01265018292802b01240aa8033002a1c62320c4df1162190403940bd817a35ec121824f0179194e61789ea856b0fac00540bd817a0ad43298d5517b1194e03e80bd056a0ea432942b58f8607e40f3cc070fbd02f612281e70e7602f442081f9123902f64d380bd056a25645dd8988817b269c15a8243125e01f441d80bd13710ad649181f9108502f602283a7056a0a9426f8045074e05c40ba81a7116220dc05e80d890770a9c1518d5500fa211441f84b30b7a117c415874f0ea2176c3b585fd081e279c41d839106f5279e1a68642937320cc0fc88be934f3554422882b1323176c326483b920207e441d4989925207e4423473b9312079a34ac6950a1201c439d498994a201f20f3c24500fa1f0c3ed81f90fbe172c60187cd12c21f74258838f0faa0a5c0f385db0f89079e44d89910eea079c3608ab88d2b070c5eb464d91362b9456442b589be26e20f9c25f04c612420e0c34d19d501f603e869516e504864b1876b0e922c942fd407d80fa2eec69681f3024235ec0938651038217043a7875b0ea21dac34e89571aa2193459b82b4838307040f9879c8c9b049c0c5824c8383048409381f31a5a35ec328820d07ae089c0e085c0856b049c3ac8709168a1d6c34e824d0c4e1d3c3b580cf145a07041eb83d31ae22c642fe841b056907063a889570381048612185f10e6e34b40f987df08ea353412185f10e6e17043a889570ef204841eb820d03832a240e04475958a1f7a0f9cd2d048617c439b83ab0bb6285c4c4812704062e9464289e7015607cc05182670e1619341c289bb081e221c2fe89a7182107ce50b82430be21cdc5dd8d2d0756262410189a3174a32140938359179202a44b0801d1002) (ReplayFast.packedGroup 6 0x6060c081bf038e086450985ca843301f40e582270fed072e6b289790bd1070e1c581c2838f2eec03e8ca30ae6218a0e1cc3d19e6305a0dfc1810f2201f44798c9b063d06c626f82830e6506060c087548337328418f418384be097444285771139060603e85f30bd610045c54113881e150c5f1407d80fa044c372415b8eb61d443ac862712ae1c246274113804e044c3aa886b0466276c0ad8afd048a01f40c182030fda1df43f98a3910021fec3ad869d049a23fc0c087e68307091442d88610fd21a5c0c1824c82b71d5435f88370bd617a410183eb0a46224a091c0a30dd1044e4358233048a330c0cd81130246049c124885b107a2cbc44a88cd0f4a08042d68a11103a1d3c3a88d6512c6255c4ef81ef03da02b40d883c707e20d7c1b18b5d069e09a42728c47120e12d458f8277133a056c4a841b18bda2cd427c8333120d066e03e886b1986038c2f08233048a066c2b681c30396071c3a7875b0ea21d644b1869d0c4e255c384824d11fe2d0c0dc81bf03620864444800c8363066c119824510d615b403e8cc30396071c3ad869d049a06fc3138b4311fe1d64384875112ae1d3c4b181c301c617840d88219967a08645d28b3d166e060210cc82b043216b40f780b10fdd060e12281c3030620aa0d8c86b0466330c0cd81cb1aca09140e1883d14221d3c3ad89630d3a1f4412688f9037200340d88cb10c1633e20e5c245038601f4404881d0f02203c40a880b14221d6c34e824d11fe06020e1c20103860a1c126895f18ad066e4358cc3046616ec12289cf165e16b40e585c113a61d3c3ad89630d3a189c126865110c208045c181ed0336228c4a446518bd617a41f8851b0e1a080461241c7942219cc2e24183838e06fc2dd807d0ca2274c508874f0eb61d443ac862712ae1c2406480b10166060a199c4b506652cbe2f58d190bd1273e4218ca50bd515ce1018804830328443ac87091ad616b43a7896303da066c5c1805f0cde0c3c3e8875112ae1d6c3138b150ae626740c084ed139d228e0938245114525a62e189690fa1273e35585ad0e9e258c0f780ad03da1f443a889570eb6189c4b2861502c6033c59984af00220a644e78490866728443ab86b50afe1d444ab874f12c616b42ad8b3f066522260278cbd185506c602781b118550cce19981ec907714242ad470d96b2222428d882284671c341198359018620ec59788630406172441b8c00965f17a466588630eaa080c4ed8523180e2c1c2178bb6907708cc601870d0bd60fc466185e909f20f1c6658b2f030e27142918b5919f220ec67d812714ce09bc25b8b970e092cbe0518c5f0dd1268e0ae80068e1b1c344d188628c4b12e42e1875112ae277c312498d931a170a590cb2117c91a66409853710751a5e34c898f0d2e255c59742c3870a0b0c1514b338b5a293c3a7875b12c6189c3fa80ce953f0f4c6b64a3196b62d5c28d89129277040411f4625897209bc65b8a0706c5119e233849309da18923fac03500660ad2122c24500fa1b965dd892d10ce080410187f48ab712e42e1894b196d0eae189831515810916122855b10d624ec51883ab10c61fa414386e5132f0f5c536493b90d6156c66189970436218c10e893a8dcb1b942d58a198b821d444ab85eb078e2b2a372c803121a083437247478c5e17aa2adc07d10d6091c5dd821b14322a7c518882b10c6216442d87e910a61e2411082230b5a17042ad82870e8d28c6101821d0fcd1d1e3a887590eae21844ab87090d6a2c544c98a310e8d2a7e0718b4f043a2e9249dc93b0c0928c61988bf11461286650c8cc30ff2080c42c47478e8e108a4cbc34d0436181c302840f132e28260598a9e932f20f449d89970fcd24ee2f585e909e63352499c34f06bd19ce49d8a09126518be50c8ccb15c610121fdc80507f6243a0c1c05f0ce618ec37d830f0c5e033c58a85730846060c608800100712cbe57c859d0b8115ce31d86fb162a033c59b8423088630444be801106c216842d185728ab721943038605085e156c665889293a7237446685ad024e274c59e46518f661e942d681270ca12c8e18a8b0281ef03c407b4b218da62b2a581c313181e23224e9c9d30e092b062d58ac1181d07de0518acb0e15009e0fe81f7004e211254fc5ab1a351d2e59785d111c101f605c807d153e080c3a589db10c12a7e4a3807d81de169c03e8a9f0fd2081441b8804953f03bc2d3807d198619f41028b4e953b146c583486b928e21aa2f9c5f31a9d2a5e10188608b9b17344d3cd590fa50db626f836c8b9b173449889a71666027441b4a798402194a4a3c211179924c62e68c931262330c3df493181721f7464989db0e951a0600487ca8b9b03bc2d385f104861cdc03e87d286db011450242e5928e1d3a15ac1ed03de057c0ae895c83d7123c0f540ef81de0ad41ac836d0bc2218c10182e50bd50ad615a80ef11e601f42d9884485f302cc3408a7e856b0db407782f9126103be15a836d0be22f7c2e680ee94270d942f540ef86da0ad4077886317be284c1018243049e2e945cc80a50ff1284e1018b72856b258443182b51716284a15ac0b9056a16bc603891a9427080c3fb4973814e1ca21b6c36d0f21213630c86c7066d199e2328490824316cc09040278486093a010c02700420ae2323c76b12c6176c5098a2486db2eec1b683e1814e))) (q (q (ReplayFast.packedGroup 6 0x1b3213dc96312f6123432b412f887600243a88957085e04bc37a41f788761d444ab842f00121bd41e3812f86d207da07bc43b00121d444ab842f0dea0274340878708761d3c36e8741081e0d342d680b306e607ec0ce80090dea05043a889570eb6189c121843901ee0d7c1b086ed0192032c1e382ab00f600443cc812f16a6197c3d886a5096a09ea21dc7870b5a1aec2de442f869a26041af8c870f7106763c385ad0012003421d873f033a0f5c35d85bd0e9e1d443b58957085e2b2c3d1442f8012038c427820b0f7200243c3802f00560e14207846b0dd617ac2f4842f061a101235dc02d00521aea0cec0090dea02740ce443b81420676004800d0d021e1c0fd85ad0b82067439f87ad0d7e1e8c3ac8709005e00ac21d87b91506311221dc009001a1a043c381fb0b5a17043d686bf0eb21c246438441081e1e8c0178c64833b1afc3d187870b5a1a040fd85c10eb21c2421d8009001a00bc0158385081e17ac3dc8c29033910ee1b2843a8f5b1eb42dd86810012003408e86f508761bf41d947ad8d021e1c004800d024e1e3c08a86bf0f4616b40fd85c10eae1ad43a8895708760e2439f802d005205ac014802d13821e0c58a81b903be1ec43d681710f26007c26784d9069e1eac284899e8f5b00b425a84af0f56290c3d746fd86b2328a35fc7870b5a1a040fd85c10eb6189c21d8009001a16ec1b483af06b22f9435f46d3824a35ba339c977002611ba21dc43b0f0e16b4339868103f617043a889570eb6189c004800d0da61e8c0178c168da71e1c0048be515961afa21dc7870b5a19cc34081fb0b82002400689f30f461d6c313874f0dba1e1c0fd800917ca10ec35fcca30de910ee3a080b308751a9e0fd80b1022a291a339c00901421cfc00687870b5a00b4014802b0ce60364086813b0dea0f5c35385bd0d77129c0b846a7805e00ac3a8875912ae1c245658ad5088119ce00480a10e7e00343c385ad0b7600bc0158721125e17043a8875912ae1c2404e86f513260f5c2078acb06fa1e8a307c9c10dd10e865518bdd1819067605286f482230cac51a8b8f082e0f6c2218b0b02221d940ce857c85a70e841694551807a05d21a7c34f10f6217c1018ba688d7176c4d0406d80ca01b40a540db81b6026a07bc0b10eb6189c3a7896301ee29f2087c0b1021e03221a7c34f1222183c2a8821b10821ebc37e8c9f1352005c25384d9123a0a8c2d681fb0b861d3c4b187d103de07b447e80ab02b20e140b5810b00cd0d3e1a7846b10410d3e5d3834f166a247a1a7c34f123a183c57e88ef174e038c06185510d4e1aec2f58ccb080a0f1433946bb921221043d788fd16121b4436e88cf16661d02339c5c9179e0b0a1a7c60f0aa2086c1a7891f08d620845d3867312121a9e35f85eb0bd20fac2918a3a8ce7047442081fb0b5a17043a7875b12c6189c0678031178a07b2235c46b174d18be3b28c6a88d7081c42f434f869e2bf4477434f8c5e210430781fb0b5a11a459a87ff069e24dc0ef8c2112120f54235434f966a1ffc307884103f616b42a885c30ea2255c4ef834f07aa24240a0867306b62e54289850510422b6448d4673879e0f7c0fd85ad0b861d444ab874f12c618bc10d88d5113a1eb432181ef08c61184056895104ee0d821a7c8410c1e2cd43ff855103f616b42e1875112ae1d3c4b1862f043622743d7835f06c60d3c13a81ed0ce624845fd88708ce71d444b6874f0ed61d142fd86730a0a1aea235c61f0b8211ac4e4462f8baa217a2a8c5510c1f28443ed45518c5e2e9c57e88ef04a6043442088d5113a1eb4435891d03f6205c48486d306d20ac61eb81fb0b5a17043a7875b0ea21d643b5862712ae1c2406780c913862c54544844113fe0ac403f80b100220bdc13d86a10d4e18643078423046a154240bc7af0862205a435c62f13522442317cafd11de094c3d78a110fb609440ef8067039e246c09c87ff121218bc48e86db12422c7c4dd8bfd117518be3d7825304a2073c3ff8afd11de019c09c890907ae28443ed81d51042077c48d8509108216b40fd89350da6170c3a88ca9123e17ac317886b12412cd6105885e8da710e447e8b090da62f92599c417124121ae48d884111aa22743d681fb0b821d3c3ad87510eb21dac31389570e122ccc1958331064e2e9c1eb811d13862a2458a80cf01920044058876510d617ea599cba713ff0f5c4ff4b2f83f6170258fc8fd12122c2408e83d711131b544444afd814e1bf2509c09f00920b3a508c09f0df9274e28c85270015273e38a887e81a303445e14285850a09924c5c8ff101925e617a800b18fd257e2d886dd0ed6339a323c22f0c8d25262ed8b78926325bc1b148ff8a4635ca451cc3b17c9100e3f5851b08052226382898a90d708d44be4837980621b23f7cc8711011e4668a824f0f8d1d5605986dd0e322f8467a83748e2b258443e470d882e0d343a086df0dcb255c546469b814e1c8234bc7150bc919ce2e985010bc9199e65187f68ca30d0c2ca460b882e0dd22f9c9310fa515de10087c48a8b1514333457381de23dc03e87e286670ba4179853a863f0e2c1b3428786e20dbc05b8896833b17e42ff819d18110a0e269869a84bf17cc440880d04930824425424589a605d2119c325065e2bda113c5a9131a279a10cc317195a155a0e3c25f04c20dca0dfc5270b2d) (ReplayFast.packedGroup 6 0x1ba41208a9a803f0df407b800903ee1f2c135800d09c2221c0dd82c5094e1e1c2db86eb018a007c015870b052e07ac3aa872b0c92266c5f286f4803f03dc1be800909ae1bbc0dd801f09f214142f4872a803f0024375801f01ee0df4270826b00c201ac03489b5001a221c0dd832b09ae1bbc17682c4803f002407b837d09c2221c26b86ef00c201ac03489b504de09ac0fb83ad018a00340dd832b058a117c25387870b6e007c2a18cfd05ea181410d839714ca2bfc387848f17a90e5e07b837d0012135c37781bb0a0a14243958c9b0dd107de004826b001a06ec07b837d09c2221c19582c509ae1bbc22f84a70f0e16dc035806900c207dc1cb83a30e1626d4507829704de0d341d086ea805703dc017802b07160e0207bc0f70f69183e2d380ee869f2a9c1a7448392460d3a161c4830585060e2418182824304841a7456b95d60d3a2b4ca69069d1316262834e8acf120c47145658d220d3a2b1ca0d069d157e501834e87070e0c1a7455d943e0d3a251c4a3069d15662b2834e8a83120c530453995de0d3a271ca63069d133e4fa834e899b301c1a744cb98aa0d3a264c8cb069d131e563834e8987120c57844c1959e0d3a25fc9d9069d05960b2834e893312641a7429f853e0d3a25ec55f069d12962b1834e894315641a7449f897e0d3a24ec4c9069d126e261834e891b13341a7443b899e0d3a1b0c4cb069d0c7e260834e863b131c1a741678906059a18dc4830acd0c162418af485d312941a742cf893e0d3a165c49d069d0aae250834e854b126c1a742a38aba0d3a13ec483054909ee241856a8453120c271419d89060a8a016c4bd069d00a64cc834e803f0674014802d01ee1ed400487b104520ea41cd838f0d021cfc00f87a284531ec4016827d0f4609ec114427d81ee2a043da4029805a09f4182830b01ee1ed40178029074a0b3a016c27d060a0c2c07b87b5005e00a4016879909c20b42016c009001a09f4185830d05d60ba407b87b500d601a4030802d136a0c7c3d18433033a301c1b082aa858b0b143d741eb83d61eac25b832b018603dc3da8009141e0a5c37580c5059507ae07b87b509ae0df2016c02d037706743d8402d84fa06ec18d81eb0ada01f43c7802d005217844e08538863706ec15380c301ee1ed4016831a837706ec3bd42d784de0f54672831d06b906ee13e8305061603dc3da82d70f3206743d882eb05d201ac017802d087606ec07b87b5033a0bac174806b091910ee00480f70f6a067417582e900d61c841be80ef099a10ec375427d85d60ba407b87b500d600240ce826b04fa1c8407786eb085e1dec246c37d099a10ee2b385cb072e3272217c0f7030109f607b87b504fa1e64270837d81ee17243da427d84d60ba4034827d08661e8c004800d033a0bac03582ab058a0d862b38602859703dc3da89a90f561414162834f0f0e16e401680290eaa1ce45f4857e85571ec407b87b500d600bc01687bd0ad2283c15541bb8ad206ec155cc270f5d09f607b87b504d60674162827d0f320aac3bd839703ed09f607b87b500c200bc014800909c20e4c13e42c581ee301c3da42ab833a1ec407b87b513521eac00489a50e7e00b4014834f05562994284860e85571e1c00480f70f6a0aac03582eb033a159c1a785b70f6226a43d584b7134a1cfc137826b001a0cac06180c50f261e6c387871712c61adc15d87f504361812155c0f70f6a0024135819d0f620bac174806b00d200bc016802b0f7a15a421a8381184e2f4c1cb8393069e1cfc34087990a920024135800d033a1ec419580f70f6a26a43d5898305da1bd428287a70f7109ae07b87b5150206743d887a304d609ee07b8a770f6909ae07b87b500121cfc11483a507521a0400fc07d0f1e1e1c059879901ee1ed401680290f261e6c00f8c07135227041a787ab0f062754137850902aa054c5d98a648453002439f80f70f6a2a2c2e78799099a135c1a785710f5507de07b85cb0f6907ae66587b883771ef407b87b500d200bc0148009005627dc0068435141e33a43d1419d81ee25843da412f879e24ca07bc06100d601a407b89b5033a04bc5ef87b8825f0184035806901ee26d405280090dea082c0fb40f7833a1e1c2d6806b00d20184017802b01ee1e8c09781f900fa17043bd874f07221dac1be840f08521ef42358ab4825f00240ce80f70f4600bc015812f0dd610a41c2412f8f1e04bc0ce80f70f4607ac340843b0eb21adc3a889570eb6189c3a7876b0d12258c035806900c22ad40ce84390f361e4c0dd878703f61e8c2d6802f003e00ac5c18a250e9211ac1178949167202b420783c103461be437b86fb06fa1aac32a863b071a037c3cc81ff006a13b406786cd010609ac114412f825e07de004884e83d700a40158391136504be01680290012081c30740f7825e1ee43c385ad0b7603dc4978a18825f002407b872100fa08445a486f481ef0d341b48359033a1e1c2d685bb001210ec3a787510eae1b744ab86b5085e1bd40a0809d0d0207ec059874106e6103c07b81f719861ee422b845907620b2c153812f0f0e1b743a083b7081e1e645a987b10166258c1a6800907be09ec375845708b20c8416282ab0af2150c2a08609069e086c0f542ab89f2141424087aa84f71e1c059806b005e00b43c9879b0be2174413d87af0536127c354856909ca)) (q (ReplayFast.packedGroup 6 0x109c21688c90f0622bc3eb87a28f1716d418a83130f151e8e09385b5062a0c4c3d1871d0e46277c3608c0f06de23142d1839907ea24e42f38367183223423ebc127094e12bc25588d914620b9c3d6c3410b2d1e8e09382df05ba0b6402e805b00ae1d8c22f87a316c91e0e09388c90b6a12cc3c18d128f4717a428f87fa8f1f049c2da82df05ba0b6402e805b00ae1e3c3c3c95916c91e0e2da83150dba25943c3877a8ad30c5418983110f45049e26688dd0fea049c4578569199617a42f584f907de1ed428d87828ad30b7c02b805d05b20b7402d8127115e23143d58b650ad217a23d5c31306221eaa2b4c4f90ad21e0e3d688d88e7b329c0a387cf03f620d2271c5690936327c13584e28e0f028436d45cd80fa1732093c70710de049c462807d0f9e171e04f86ce824f02843e787db0e0e21bc2e381fd024e1c144c787f50b81171e383886f11ba0d844f285c70f9e0e7c3c147078e0e23741b085c88e0f0b7c16e82d900ba016c02b87070fae1ffc46c856916c91c1e39e85eb062a0c441e3843d0e0e1ad4382898f0bd213e452985bd11b2169c17788e48fff0c5439e83110bd60f1c21e87010ed612d446c82ef03be2394128821b1aa11cf639e87fb8bd6332c1f587b48e7b17a427c851b11b21f5c529873d131e16f43fac5ad10691f6e1fa85ea8faf0b7c16e82d900ba016c02b84b516ca1a9635286ce8b73169c18a83170e9e1dac2fc85db10a5119e03981d3097a1652002c00508cd0ac608e82b0856b16dc15a42878b720a1a3dec0251a3d0be62dc82f881eb16cc07a47998f3212323bdc5b519d5182e2da8a4c844f12b411345b18b62182a399c4df0ef5183e2d9894888d716cc235445b89a61cca21cc3f513c102f630780bc876710e41d943af88720eba0a5c4390295102621c8408880b10e420243ad88720eb20d6c439035910d621c8434886710e421944078872101a006c45b0019116622c800c88af115c006445588aa003222ec45d001905160a2800c8293052400641338266003209bc137001904e609c800c884b109400643ed87da00321f5c3eb00190fa61f4800c88a311440064147828e00321c3c38700190e461c8800c871b0e3400643a7874e0032229c4530019113e227800c868b0d14006444d889a00321a0c3410019112e225800c88931124006442b88560032216c42d0019109e213800c885310a4006433d867a00321f9c3f300190fe61fc800c86730ce400643f787ee003209fc13f00190ff61fe800c888f111c006439d873a00321fac3f500190ea61d4800c871f0e3c006439b873600320a0c14100190e661cc800c8f73170468e8b6c8f6b002c36747b18ea615e23d7c7830f9d1eb625d862114a51eae25c826f05661e9e35b87590b791e961ea8b6c874b0e9400647a3869a30e23cdc21b15351e6618b83130622129c26e84d711b22344389c50508be1c4a3c9c31706260c4422f84ad04de30323c7c45f095a1d8a3c5c6dd12ca0dbc3c3c5a30ec51e0e03e88c48eff1dfc11e82528eff019c12c4127824e2cf23bdc1df15551d8e18983170921048611781208eab17dc220473983b6197a006cb710ff60034105885a8e6f12ec2df46db853e305a178c25905e206cc0b6816b09c2011a36cc4df18dd1afe2d487108d7716b459745998b32167c66c46a589b2291232fc37d04a2050c0f5413585461812006c00d121a172c006890d1806197c4758135078e0034486890f116e172426b848d120e09bc1b186978dae256c4f546918216094a32fc365026b17ac48740dd826a074a06dc2a30c050036690800c80db0e2425f400d80da21dc3eb807d001a23aa036cb7301c6348406d890b03be0964128806d020201cc6908b7301c60034054803b15ce0c1424e40db907a16b400688eb16e6038c2dd87d703f6036c48380a9193e129c24d84d90b8622dc1d9819d0e9e305c36e8bef11f1036e5b980e3001a036c27c8509103a075466e80a881b7243c41e85ad0fae07ec25a85c30ea2277c4ab874f001a23ac5b980e30f4a23345ca827504ee216c06e80a9002e006c06d826308e2197c0a9881d138207540cc86818a4629240ca465f91d61f5c3a780db0f4a22541038006801b029c006464b893a077c28d84a10b1d0f0e3a48a2502c602b41e140ff8546127430286030b1e042c0d4823e817f02fc08380ff04a919260ac82e88c832b944db44c98166289225bc2970b6a2ae43258a64885f00d43b14285878e1d12004c00905090f460048640874700241e843a1801234021cbc00911ad0df600488d2839f00240e743498012233a17ac0090db50bc6004878a85df002426442ed8012231a173c0091161073600481cc84cb002413242d780120bba162c0090db109ae00482f083ef002417340938012024a0f5c00910e106ae00481aa83a700240e941bb80120d22039c00900e5019e004806681ef002412c82530efe019a062c41b16621102035c38906f501a603080a10f9500be004824300c21f2c30785f10e6e0b9c17782f1005e1732030c00900fa0b9c17782f11946338c37a402f88720e744dc89788057137c1a18c22803f0f5425b826f0a0a0b5c2d085a30d2d002607b85cb01ee00240fb87cb085e1c84135800d03760df427088870656135c37782c500d601a4030802f003e17c42a48a0f0e1630fc4da82ed0a12) (ReplayFast.packedGroup 6 0x1be60a08ca6835f06bc03946e189be1eb2367c2e70b291b362e886418c82226a361c3eb07f200ba233c1490272119a35ecabd15851ac61f489388d5b1ab439a46a58416219a351c6a300710fce1f983e915f51a4614b832b0d6e1b0460f837306ea00cc1aa84190a971854187407b80f6152a088c3a90b9500a60148110856300a415844fb805213ea33bc0291601001601480048c7700a44a846378052213215ac029056918860148c328c3b00a460442638052098a30dc02919bd04ae014812a8c3300a430d4617805219da309c02918f1171e0148c0a8b1b00a45e04239805208e22b4c029168115960148be68ac700a4454454b8052184a2a2c02916a1133e014899c898300a453844a180522d9a171c02905c5125e0148616886f00a436643ab80521b0a1b0c0290c390c5e014863a862b00a431b405f8052017a189c0290c310c4601486bc861f00a4187430b80522572184c02912f90b7e090874e85bb07ec53642d986561524616818d0af90a36117864c805f2044005802e824f322c04e80a300fa1f2a07bc7c100fa203205dc54b037a15f202ec42300b700a437c86f70d561b3414c854480af2e8c3f3820b105500c668e84408053015c02d805d05b20b7416f802911ba0a342d480310d4a129c2558b65017609a423e403181ee21bc18983150052237414685a9086e231401888c9181e1b743a783ab15921cf446c40f78052237414685a906260c5421b88c50062232460786dd0e9e1a442e040318052237414685a9024e03dc215842911ca1d2c3b9866300620c244374031851a0b7c02b805d05b20b7402d802911ba16a43b18b650062019c4578c950d9d03de07b88af061621bc018c2df00ae017416c82dd00b610dc462802911ba0a342d4879316ca12cc18b831306220d8446c8cdb03be056412284970062354c391430b851a10dc46280f7033a01f43e7839106f503de01488dd05be0b7416c805d00b6015c41a80f710de07e4250830b16c9128601488dd051a16a43b184ab13190c2e07b886f051a10dc462807d0f9e011426c89af034f05d40d38304861310dc2e688c481ef0e3409388e110a6082c3f9814101ed0a3601488dd0ad2234414688d90fea1882146c56911a200a446e8437118a049c1898311061222bc25c826f05661ac43b5828d11ca169c3a5428d862200a446e856911a20c2445784b9086e2314137831305661ac436e84a1051a02ec19e82a30615128601488dd086e231418a88c90b562c0a185c42919fa2e043da4309851a10dc462812711c20c5418b833b06821e9438086dd0ed61e1c591824b099e1c4c472428d886e231409388e1051a12743c38309115e0c2c47285d10e961cec3ba85b90e121e92185c12711c21e3c26043098f0e15a4468802911ba10dc3d588c4851b09a405d849d051902ee09388e1086e23141ea87a501761c0a146c2690ad210dc4628309051a31b4250830b0b2a158c1d387cf00fa171a2b1c02911ba049c21b88c5062a0c4c16a829f119216ac1a68c0f0dbe1b844ab877106ba1d2c1e388e508aa117421380930aca1ed2185c437118a049c47082a309e60c2a250c437118a049c470858d0ac61284185c8e50f6a174439d8425053e0e341bd43098ad2234401488dd086e231409388e106120c2c2c68597054612f447285d10b4e1cec3d588af071a11740dd84548f0f00a43fa88dc8d4b00a446e812711c210dc4628d270f4916e614f838d059915a635284370936079a1b0c02911ba12ec3c34029824e23842e487990b92129c1b088af05be0b7416c805d00b6015c2dc85cb071e23242da856900522d922dcc59d024e238421b88c507aa2db4372870286c326ec46485c9094e136c26a836111b223442da85b88ad3049c4708437118a0c4c188856904de166c2da8aff098a141446c4621896a18843dc476389561d8a3dcc12711c20c5c1888505096a15e23d7c39b0b951e3e0ef81d710de083c40a41698b2a05a4167476388be1d8a3c3c31706260c442de87590eae1adc35a82b3150a15e2389c2a319fa1ed22e3c1df10dd16e609388e1062e0c4c1888712886f029c367406b853e01aa093c1270b8e1e1c21b87a311ba16e42d7878e8f470e3c2e5478b87f217ba3c3c5c7086e23942f484290ff613cc30145c78b8e1f3c093843706221e1c46e89bb1352269445788d1118a1e4c4c185b717491e1e36781270b52171c3e782df05ba0b6402e805b00ae029c0518835118a2df40fd83d70f7110de09388c90f0e10dc3c58701062a0c44643843c8f0f129c3c385c911b91e1e46481270b6a1e1c3c5874f0f1d1e1e09384af0f0d1e3e0938ac90b7a1e1e46c812705be0b7416c805d00b6015c3c34437824e23242da82df05ba0b6402e805b00ae0c5418984370f1e21bc3d188dd0fb6231460786dd0e9e1ebc46c873d0b861e1e25587868f5f2b2409347a39192049c2da82df05ba0b6402e805b00ae172c1d2839b115e23143c989a916c91e3e3c788dd0b960ea41cd87ae8f1f049c2da831506261f6c462807d069a1f3c1b786e30dba198c3a78ac911b21e3c45783410b7a0e9c22a800d07d604dc3eb47838e9e182a348c1f9106910de348878311ca232421b886f0fb6231405e83aa886f1e0c21b46918f062394077886f086f17ac1f5844b0d2210da3c1c78311ba172c22385ea8f07))))) (q (q (q (ReplayFast.packedGroup 6 0x335c69740b5800208bc2d680b7016a1d3c60e85bc816b02d405b834d000208bc20b85ad0dba25943b58b55142e07940f485c10ea20b4c60e8d2e85a7167c2458bb4816f000420b8ac9095e1d3c4af81e914a102d6000822f10ae02843e2400180020be201bc4af0956217425384c30f8a011416981750e7a21ca000c5ad000207ec1a68037082e0da405a86d10e021d3c2de8ac9096602dc3b787750d82224450b8485151e190c2ed85d901be0f5c1ae843d0882020c41040b7882e32242ff80df090e0f5c5f940b58b5a00040fd834d006e105c1b486dd0ed628a44488d1716aa285c64485ff016e037c2a9848707ae16f43a8875912ae1c241ae843d0882020c17b861c806f00dc1e480370bb60da405a82a105f20d342d6800103f207ec20b85f1023e138c06f83d709de22f453585bc89df077c12c810d08822fdc381403786d202d415082f90b5a00040fc81fb082e17c444f8a290eea1b44380874f0d8216f450b8acb006e047c27188bd03be0964086844308820abc1eb87cd18b61fc205ac2f9082e02d436e876b142e17fc14a84c78a86131a05ac00103f60be41a686d1016a0d7c01bc3d507ae00dc40243c98ba2176c43240b58da200040fd82f9069a02d42ed8af901bf194c3e240b58b5a00040fd82f90da20a9c1a6841706d217c444f87770ede1dd434586c111222d5450b80b7016a0a5414d864309c61aa432a835f07920f4c1eb843701be13bc23081ff0ca61f6217ec4bb1a4e2e3a17cc00103f601e208fcd150f8d01e64d3805581422a4201bc09d0fc100062d68a6f05f2105c1b485ad12c61b743b58d3d112229f444f85ff016e16842ec85d70a8607b42e0836f02b2068c3ac8295091e1adc38482cf0652129c21e80550626017c143861d0c5619bc17e82bb006e00040b14055882e16b43b5889f0b821d6438485d912c634f41b486dd112217fc2eb8a7d016e07b40d185a106de123c194843d088605642a18295059e129c35b8ccd19120154629811f02520aec17e83ab0d1e085a03bc07700f2110a42fc0830879015602a841706d217143a787590eae1b743b587090d6a224444f85ff010216842ec85d706de0ca414d843d0d521aac21b873105fe15fc2aa4081882e020242dc22b05d901ee064807b01951d7e2e88ab10bf607bc2a380f9092e1d7a424cb83045e11ac3078a7f1092107a426c6bb198a0f7c1e785b3045e1aec0fd874f0ea2258c3b589570fa22e0c558860f167221262a387bb892e1bea3cdc0a70de91a961a682970d6516e618580ca834f069c47b80a70dd5069e42481a71aba1f8c48c8c99100e26a449585b912ae1e6c352892c8f37246445587bb0bd217ac665851f078e2c9c56582b107d516e66ae87e3135224ac3a886ba834f069c42f892c834f21341378d5d0fc601f444181a70ea221bc4958a5f0b91069e6ae87e300fa220c2f583c70bd213e4426826f118609dc13a884911561eec4ab89df106224cc1af8acb04c6167448289bb125607ec437874f12c625940d384a709be10ec23889270c32054c0a688290f3607b20d3cd5d0fc601f4441884d04de230c2f583c71932201c4ab8acb120a26ec495886f0eb6189c42481fb199609a41ac85b90dd6005c0d38c2e8b730a7c42d838d0b7211241bd485b880a04741e288db019121366ae87e300fa220c42f892d109a1b5c4ad885b0ea217a427c886f125617242668a6514bd21be66585eb193221246ae87e303f627342e184b50956249c32581df164e096412883eb10d70404433c0630295217e64c86a5100d216e4ab884d9932201c1b183c707c62132429c9df12ae12d42828b94909b17ac496484182ca282a41ec95713be2eb20b8c03d0aa205c40e88304906b0fd42f342e58966182c14b82e4827f04fc03944cb884e036a219c0db099610ca410c2f70ced20760fd8838902f01d415a481582aa09cc23947ff816a0dca3fdca21132a2bb23fac4e1074a173a3f9c21b0f711f5e10488568397072c42b47cf847a07ac033814904b1072e0e588191716081c3fb47b984a2094c09c80668f5714ec17984048397072c27c87ab0bd223d23dac1d7146d1e9623f801d015108ae09c8149039a07ac12841cb90ae08ac47a81cb0f490e4e0cc8197011206ba0e5c22b11ea215c0e5820b0fee2a6c0ea8bfb032e09640d7c101035d08ae2f481cb90ae1e7c44687ab11ea14b429985370a4623c44768b0d076a17ac0e583c707d61fdc3da84a7072620e42d68d590fa607ec08e85bd15261d3c3ad87510eb2258c3b5862713be1c2449e844508820cc41158b17170a004c35180ce87271eac47a8d590fa614dc2918b0d0bd60fac1e2852d0e7e072c3fb811d11e617ac1e388f110ae20e400d85cb072623dc30387b9030221ca3dcc2ed0476024c57443938bb608bc2d98c41082e23a41c988b314ce1c043b58aed09991ed63d588f50a6e148c58681cb0fee17ac1f5853311da14b447888570f6a172447947b5907235643da422b8b5a07ec5c185df092e08c411586fb0fa2108a3dac5ad096a1f4c0fd811d0b861d6c313820310e62c3c4f847ad92c61d3c51e47ab90ae082c33347a5840a21ca3ccc5ad165e1f4a3c9c0d304b11e3e0fd8a3c8f0f0e3422a476382720524039474b95ca17e2018c0310b8919e629586788e7b077c478473b89be163a389c34105a9) (q (ReplayFast.packedGroup 6 0x11a416588090b5a204c69884b91395004e1658819101207ec2d68313103e17a427c801310262b7c210c75112ae156a009c0f7101a0c4c40f85e909f2004c40482cb08761ee410d8421090a12d441189c70682119c12c448583f616b42e1874f12c607ba210c809015602cc40d838d097d004e40482cb03f603dc40685ad101e1e04255845f0b861d3c3a887b912c6277c10d8a3308de004c0f781ed015a268a189c3130bd1107e3e0841b813e1ba2204c1fb023a2a4a1edc46b076e21221ecc56d138e1cea1e4c4ab096a0bbc411439987321ac21e0c4eb1739088621d853881fb25944b1894102be088466840f5816203d420d80fc81ef202c10187e5014a080c3f282431032027407b439780fa356c5c6830f0c8a34fc1af436f83f616b444582351a8617ea1b5c66d061d0aee0d184b9145622b415d82b3006a123c31f402d88fa11fc016853c85ef15ec17b857886cf26fc65a43579016082c09187e486a717e42fd8237083d0cd64df8a5685fb12742ca42f7810a185a17ac45f0a9229cc23782a90af10b6e248849503460582165c2cb1046258441242cb8596204c601882485970b6c406856d066a209c1658825054e0bf440f801f103226942668d2510520bd41cb82f685b7060416d4335904a0b2c17e881f02461f94266832310320cd46018812866b1a5c52c4323814e1ba217ec9a910490b2e16582fd104e17a440484f9104a0c8c1cd8819074a204c1c7881b05fa209c16d80b3096e207c189c31306530fac2f543238b962092189c51f0a610bf641285cb104a26a4412838f10360e6c40c83a510260bf416d881f0a0a202405984b709990bf6412882305fa206c1c78a9885fb208c41284dd0fea204c17e84cd104a173c1cd881905b62fbc40442fd904a137417e85cf0736206436f895713021be43f242fd85b6060440642fb8bd6332c3d585e885b70b6c3e042f987de0d9a16dc2db10490bde405820b0fc90b6e26689a9103e285440984ad08be25ac40c8d3112c229542e5882310360ea400f8297069a0cac41386b305a7281c57f42cb899a2092157c09901660d5a14dc20910c50a1e1c383a2844b137c112427d952e2002125c6ed078210dc2104225808a0e9c389421795921d4c3ae4215840e218a0f2c26b05ae07dc2048978832701141d380d8828b16f44a587948257051409b807281cb180c30381b7127502de0ac84a70a861224165408188b2115c1a083b080ef1eb43a440379a661efc05981fb14721d3c4b18a250fd100a60a38ca6800300a4000822f082e0a1c1a6803703ca2d5436f86e510c900de20b8287000208bc0148ac1006e2192037c1fb141100de2d684170b821d3c3b5824b00021b741b488910eb21c243a8875b0cea258c2e8803701ca08d41178225016e02d403b808107b20f2c037836b0c860b4c274829b01cf1aac188406f83e2123c14d86a90d5e1a3421b867109da139c10a8b3b032500de0148001045e00dc1ee8864806f039c2d685c10e9e1dac0148001045e105c1918001046e105c2d680e70b821d3c36e8d17046a1d6438480b506261b1c220811d087a04ac1b4889112ca1d44072822f044a02dc2d8836f082207a42d1806f066a0b6c194827d006e125205bc96512c608d411b889705f2121c24780b6825716b420b80010b821d3c36e8d1706d222443ac87090ea2255c3b58235046e0d341eb8ac102560d7405a843d05a60bdc30e864281cf00a4000822f042e039c432421783f600040f280e5005208d411b822f044a16b410b8beb11e9085e20b85d107ba085c38087030e0a1b743b5896d131e0dd412585e50b7a139c2b7848705361ab42aa421787ba174420b80b5087a085c36e876b165a345c1b8837504960c4c1a988970d8e01bc24383350b7a0bec4a642178ba21d3c3b085bd0bca15d417d83350d8e1e2418940e5800208d411b85ad042e0abc072828701cf0f742e88417069a28a4368870101cd0abe10b80290002089410d84170b5a220414383d705fa249415781e516aa32cc36e810d16390abe2e08ac115521d641548a2681cb105c2e0874f0dba345c1b4889101c90a1e14381ca81cb1d443ac876b0e120392143c001045e2faa072c0e50495085e000822f0fd21bf41ed8001050e0abc1e485f50052086c20b85ad1966077c09d82170b821d3c3ac86dd0e1231cc5c5874107aa1f8210bc02903f61f4c3f0834d1452085a1edc001045e089442542af850e000411782250436105c2d687750ee21b04384898f0b8216f40f28375055e110c0868cb310950f26000822f0052105c2d6832384962192143c001045e21842d684bb0b7a1d64384841718220434000822f044a086c129884a81cb174420b83dd12ea2c2c3a2843d01ca139c1918639099d085e3688a8c825702d41a6835d15ae0a1a014c029000208bc59240b590be1102037c5470eca177c037843d07b604aa014c417016616b43c7874f0dba0dd414a896303f600040f88159016a1dac1b885a1176a150c16784a7046a08dc68b87590e121d6c31386d300be1cd433785450d1a225c2d1836911221d5c35a875113be1784117822502c605341e48029042d0f26253855509ce11c424d849d122502d620b85ad016a07ec05985c10e9e258c36e876b06e20dd40f885a1091e2ed205bc0b703e10be63b586dd082e168c169836e816f) (ReplayFast.packedGroup 6 0x1ff4043880300c6201428285d503161fd43d184cd0fe21fe422f85670f361fdc532834d0cae1c3a0c5c08700c620142ea88030f361ff428287f707aa007c2f28bc90ece1b545cd406390061e6c0e585e91a661efc26687fd09f2018c3fa87a30fe21fe43f380b3096d018e2b685eb0f360c342028333199617ac69981d51536326c1a482590202018c583814b07d504ce14b84a908be09bc16986a4819b117c13782750c31021e3fe8087100a1f9c2ea8505096a1fb42d68d330f7e0824009879b0fee32ec426885b100d021e3fe87e7013228e43a7876b12c616b42b68087100e17ac2f48ccb0f361dfc0668251043607ac0f68149011a056420289c1066503360ea80670666101409c409983f604b2043c0870fce00dc3fc822f0be216b43f6877d0ada11ac576860f081e150c04c87bf03f628e43a787510eae258c35a81ed02b2128c3f881230fee062c27c85ef026603320c5c421147104ce2288646819b07ec51280ad0b5a2e0c4ab846b081e08c411785db096a09640dc81d5002614242bf8321064a0cbc119845907b60c3c1de843904e22e2430a4099828e0e4422b8253001a0fe4031834710aa0e0a043c7e7025a00dc3fc822f0bb616b43f6877d03f61e3c320874f0eb61d443ac89630ed603d44ef86b7144a07b4235860f015a05642a1854709461fc415d826f04e609b41a540838eb21adc3ad8627006a0ae404180cc80bf117c2d484b900be1c4404c405f88be16a425c89ef052e117c2d484b902a6021c02f86e30dba19843a7860b03f207f40994087852e021c22f84b90e3a1c8c4b289df0d6e1d3c23782b30c02182c564851503fa0cdc31982b680bf0a5c2d484b900be1e9c300405f93ce0a5c25c85a908be12440d18153010e017c0fc85c30ea2062c4ef850908dd017e14b85a90922068c0a782db062619bc13081c700be03e43bd418b852e117c2d484b90e9e1d443ac86dd12ca277c35b814f092211bc1598a2b0a2a16341778636822f0e1c1bd409989722052043c20d0b5212e42de808708be1d3c4b2813f12c60c8c5d2815f03d9021e0d0826d04de097422f84b90b5216f43a78965029e1d64384875113be1d6c34e809909220aa415681170cd6091c2228189041e0f9c37984970a0628cc0a9818b031e0d5c0438223062906260f48444822f16a425c85bd0eb21c2422f874f12ca053c0d0825d04de09b40c6809909220aa408b875113be263c32b8219086e140c27881891465045e3628217086e174c2eb83e7088a10f408b861b11bd08661de83b90879085e1df83bb087904a62098aa48133085c2d484b90b7a117c3a78965029e1dac04c82e10646093408b81290432104c2ec8ce0849b16a425c85bd0ea2277c3ad869d042e0b2c0c5824c86af0c8c12642cb8b5212e42de87590e120b2c170845f0e9e25940a78369043217dc2fa835708810da62d484b90b7a1d64384874f08be105422083bb06af0ee432b42cb973e0cb40f4c3b70885026610b85a9097216f43a881a104ba09b4107826f08be1d3c4b2814f0eb21c244ef875b0d3a062c1918099086e125c39782470de6155c12683e7059502660d0826f031a16a425c85bd0ea209b4107832313be062c139845f0e9e25940a787590e121d6c34e85030a9e28cc0a9818f013219ac37b8247049a088c18a842303d1088e07d822308860aa416d4247822e04a418a40998a9e09744b2814f12c61b1430883e7173e0d5c12381170c360c3c37f866d0846026421e43578882093407d836111bd0c8e0fc8ba481330aa416d81ef01320f020f4c32d18a6021a0c6c20f0b5212e42de875113be085c3a786dd0ed61d64384845f12ca053c0d0825d04de09b414b84910822279c0d1818d0a0628cc0a982730eb61a744b181e908320d5c191861086af068c18a8b9f07ce1bc4191861483d30a5c2d4877b06ea0d5430887bd03f224fc0f48cc10629063621b849707561cbc379861b0aae0f9c3aa89b0831706340c58a3286470d541e043138b520a5c24881a3029e0b6c3de866f06aa017c177c37301f233aa165cb9f0c41068622f84b90b5216f43a889df032211ca09fc1a5034104ce16d82b70c6219ba091c3870c8d0456099813e81ef071451740858fc600043ea40758a920a6435786ab00ea28842bd8085064e0d8411b85c680eb13fc2878bcb154a0c42009c0750246004a03ac809083e0b2a009c7e500ea2024165880f0f020c8c40c8357104e106c3e080f700261214158407580ea045207bc8091032004c1a6812311461f9203ac07510362024165841b06461f0440c801303f617ac09183c716421f9203ac12310120b2c24483950f8207ec1c48819071a0a9c40787e507ae047403a88290f1e1d3c3ad87510eb2258c07a862712ae1c2406480cf1386110422280ab0022103c03f855d061208d415a407589120e2440c83950f821f941ab882710120b2c0fd838d06d203dc40685ad101e17a42f587470626332c10d81eb08d20f2420280750b86272c199874f04ee0bbc4b182b489130454165832310320da409187e508361f041898489095620242d681fb0b861d6c31387e5059620240fd80130bd6332c08e840501920f1455b448988361b6a189c8090596203c3c0881f05620c4a20fc1fb083d121e1178990879303dc40683c9059504561ab882681eb045411b80f4890b))) (q (ReplayFast.packedGroup 6 0x84402881cb077701f409643b991122b2a1dbc82d107201f43e143ab84161f821d4c07d192107960f288ec8747258413e40cd84ee03321bcc27714b90d9619a88e680a3029c1bc8721069201440e1c3650b9501462f5835903b216ec43181c300a2328c4b5879b014e2a4408e83a30dd61cac393838b0bb60f742d9822f1882105c38541c386f2076408f85bb10c6220c68a8791105a2e640e1887486f325ac199c0a700c109c6005806180c21f2a0c6c34d08be09bc0c689f883b3172c1d487af03960ccc0ec827100fa004a0ecc5cb07521ebc19981cb024e16ec43185c903b20dda0f2c1e510f108ae11582ec86ef1f845e3867c86671fd43dc81d504b21d8c0698c5083b3081464840c1818203441bc83771755004e0ec801280a301440094187830e0cca016c187005908ae115801286930d2400943a58f6a004a1c9c39300250e8639c8012872f326c009438f99ee004a141c2830025097e0c3825e870f116c00941b18362004a1b6c36d00250e0e4ed80128703337400943738cba004a1b4ca9b00250bb6176801286bb18d40094357947e004a1a5c9f100250d1e5028012866f2704009404d809a004a19ac52300250cbe0c3853e864f061c29d404f809e004a0eac1d500250c9629a8012864714dc0094197832e004a0ccc19900250c7e28e8012863714bc00943138a5a004a180c5330025075e0eb801285f70cd456f42f18ba2306a170c347001909f613e824310c20b8440082070416004c4e389251142005c00d8cdd0d022702177c1b7063509ce2f5854104e509f643e827d05c3028c45042d38416218a165c4d703cd0aee4e28012855b1c7c579422982d605b40228228832b065400942818b4e16f43a889571629085e2d38549095e085a12dc5d716e907662f485eb07d623fa0e4c14703772b64009418587d6109c0dd4085813e099423f404985020122025c25b0bd61f141f783c505e617a411080850fbe1f640e4818f0fc6036c5718559066607ac0ec87cb030a012c0ca425b84c22d24548827283931f642f485eb07de0f1411081c90fba0b4c3f186030b0200ea0e4c7df0ada15040e487e2810b1f0c11087df0bd214943ee82ad0fc6021456485490e9e1dac30787c4810b09843e182210fbe0ab404285eb19962fb468383c50bd214943ee85ad09f21f2c12d87cd076612ec19585bd06fe1d5c05f86b518e10ab62f58ccb17da341c1e282610bd214943ee87c30b5a13e42a086030a861f2c12d87cd09760ab2110cccb0bd6172c2e482bb0596088424f8bed0a82341a110c5cb0b920aec11087dc85970b843e685cb0b920aec16542e18b96172415d87dd09aa088611087d885971f0c3f187c5045e09843ee85c9094e17a427c832b0ff6133215dc5e904c231642c484db0b0209cc1288259075a040467e8866844311a43e185e909f209842b68b4904421f8c3e2822f059509ce2f58ccb080908861a482fa839308cc3e3818f0f8901d622f85490b661d3c3ab89650ed61ad4539894102520a6403a86af0d5619ec27d85790af60cc40e4418f9522063c00987c3045e176c13085f1010a16ec2d987790f92276c3ee84b50c9a16f43a787590ed61adc2358231165617ec6af840f0a86151c2ef82210fa61f341d9826f114a0dea0c7c7c304c21de43e482730fa6063c16987dc831f08bc2d98509096a0aec2de83d304ea0c9c3a889df0602063c23b42d398b217c413081df04b221ac128427386b2328c13942cb899a172425487fb09c20cac3e642bb8a1212d42de874f0eae1dac35a82311656357c57b81c50ac50ade11987c6855b0cac3d88ada85531f3c3dc42618bd60ff413087bf193627ec0094273840e1efa0a2c4b5028909c613982710fb109ce2f585cb07361f4c1d287cd04de0e3c3ea834d078e0d744c286d712b6299426642718bd62fb4130c3eb07f2341a12ec31d0a71096e18f8a44849b25b44ab827515761692123c39703dd08ce36487e10be61f14101899b0f7d088e2908012843314a4009419f8afe067c2bc41a9868206a210bc74b0b7907f61e2800c83d3002c13341e580fa1f620edc971002507363ea807d11d102562ca8cbf035a0254032830481d325843ee405195ba0144074840708a2172a028c35919462b740e68251014e076c0a481af00a107360e681390262076e053836503c9073e0e783f907f5073e5b183fd160d071e2ef85788383119450d41bb868211520d4c12b001904be09787bb167106861ea85e4831b16d414b86dd12ca30d40e0418b852e1adc21785b50d0602cc0ae815f0d2102d60ed801280a706a43024043816a32bc365403b8efe03442f580e90316010c029803b185e005c0f58bd102ea06ec303405380a617ac2f4830d05ae02a4133826b07ea0d941c0853b086631ec18284f68317327c082c26508f9010e3bf8a9b13e2034c02181ea81db2e94043c0991005014e3bf83a1047610c2003c06301461bbc003872b0baa14140518bfb039e133410d81eb0952069c5df81b918b60bc2003c0a30dde17ac5d184cd17f6073c0f581a70bb6086c029889b0ee6198c579815d0d6a1dbc4ef89570ee216dc22f80a304b61a4c1e3840117162e1c32d834d0e1626ec4438271185a2874284800680a7028c0fb81410f722fec266877f04b2086c0d381b903aa019c5d78053020a1cac1fe80ec80c7) (q (ReplayFast.packedGroup 6 0x2a2020c2a900d21e2c03485e700d203fc65080e500be2044138800b04ca099c06d842d089201a402980411a460f1c41a8b0d08522e444b0888f096606344ac8cfa80a71584029859281b706141e380db19422584072888f00d220d4586800b04ce0994408827100be180c1bd8561045606a40958d23001a12cc0c6858708f233ea0c2c0690bcd039603483eb0bcd01a665080e500d20b52072c9610652319a034c52b194201a40fc832915f501a607285a9056a12ac295852509f2017c65085c30ea2277c0c282250016348c0348a650e7d08962138291039629944a1418599420614005827104ce089215ac52b0a4a32841948cfa81cb14ac65080db084e002c133834e80bf32844b0856d01ca10a4213844716be0ad429583131402002c5c8827104ce0e9c1ce8d230cf2017c1a742b581ca111c2f340e581ca113c2f5405f911e017c67d403380660ad20e7c7db0395039665085e105be03941f583f919c6073a072c0e508b10b7e65082d58bd60b0e1f583f9102109ce161886c80bf09bc02f41cd839a21d2115c3eb07f22e4205cc82d107202e4421420f81de21fa052c0a5006d0816196836e83d7054c30a4049859a0b540248c6c83b3132c0d341c7931617a20dec8c1141e240a09fc13f026b03ec17b40cb8612032a099c12518ba033a096c3230f1502661ca809882430fdc01b40b7828200da043c7e114fe240a01bc03706ed018e26f865080af11c4237815502a6183201dc0a1066500de3f380370266021a01bc03b00c604843f48135100a04cc4018a390ea225b42e88b6f0b4e1d3c3b589630fda1f9c01b822f0c1e1d243af80b7079e015c5704121900e1fa409087eb00760814402412182421fa409a822a80af00ec402806300ae04b209ac03b100a04cc401806314721d444b685d500ae0684096c4f90a0a120c3fe41218076071a076c4b513be255c65b409988760114162406380c61fac03e87bf0076201402b8801093a083c0eb85510de9018e02b8801093a077c03188070546165409a81eb012302440ba4063825a1f9c3f48133100600ec40286bb0e9e07ec02b85d110021274090403b826603b402b83bb0fd6018c40087e90076201c3f38133100628e43a789630e92056424e84f680c71fa41dd87eb00761f9c40380570266200c2ed809900c628e424d82de8077015c0de880100c6126c01d41bd81b617ac2f48ccb078a2a7202bc05707761faa042c1d70dc1015e6998085037a201402b85d10266200c2d487ed0f7e1f9c01b86bb03f61d3c3a8861f0e8a258c3b5895707be1fa45c1860f08d6153c09741c783b22012042c4f9037a201404288010a0a1ff40e386f4810b13e469980850ffa0d643d241c7803a11fa042cd3309f206f44028513016a0d640cc801b0151015e0de8805100e015c3df8085038e143413941c780ae1efc40381c704e720041be80dd0cbd071e0998803100e0aa40de880507aa3314564408580ae1efc0998803100e0aa40de880507aa0e8413e8ac90ea2255c4b68c6309f2141404287fc80af06f44028057037a20140e381d984121fa20e3c1bd100a04cc401880705521aec3a8896d12ae0f540ea8c6309f20e0437a41bd8fd20ea409988030b520d643f6877d12b20aec2f58bed0bd2332c40083c7160e13e425783b507d616f43a787590eae263c4b187090d6a07043f3809903b234cc4cf81b9037a096412881c704e615241d143a98266200c3f3809914721d444ef87fd075220040ef85e909f229943f884df09ee09441d5c1b306090b8e28b82e30e5906060db812a826713343cd89a90ffa0eac3f583ad0b7606043df87f7026628543f8413392c22004195801f100a295409987f8875b0eac3f585bb030204443df43ab9352258440083a980c61fa21bbc79b0fed0cf622e8459084a0ec207cc0f9084506fe19e81be86bf09641c98250869306cc12b42ed8fc201f447a42c38f9a01f44594173860a05ca116c5ad03f625a2110c5eb19962fb41f5881083b32e34116412788fa11fc25384f91975035604e86f501aa1cac04e81f705ae028420285ea81ab07dc13582d700a3082c44940078442027c0038a15110d001e110800701aa172a003c051039607641108127000e2d2404f86f507ae2954385834d06be1b5438282ed037635745c787428443049c0038b490f7e01442dd886304420eaa003cc03024e001c060c1d504b1001e1a485bb03b2014409380071742218c2ed81cb0fe20f5c2e480c30b960eb408680c1106616cc1178c41081e0b0c2464007824e17241d480c300a2072c0ec837714ae001c36b84c5016a06ec4ad8a6504a213e41c94377878e0f542f58376800f16ec0938863075211a40ec8051039609f45fe8006875325842dd886300a2072c4d488b903b2049c3d083d7122604741a48a670e021dac2e4848d15da086c1b443a3820232644334349824e0d240d3412780a2072c2dd81270746047c1dc88810752218a1dcc05103960e8c0ec8715023e0aec43c81270fd604741eb83bd17fa21b41dc89bb10e90ef61d181d90e2a01440e585eb024e332c20283c50bd20cd42b683bf11050e8e1d180510396049c1de83c1013e1cac04f805103b2332c2f582d708090f061de856d0b7601440e5807d0ae61f842f48ccb0bd60cd468383c5077f2b8c30181b70c9d0ef602881cb024e) (ReplayFast.packedGroup 6 0x36186802f12c2017c2c084f30b0a160c0b68175036a01a4006832f017a0364196812b01a7027406b81fd081500360ba802f12c200f406c831d0ec60af420583c5001a11f400c847d05921d3201ec1750db200f4050874c80d3017c2c08585061a05b40da8069060a001205ec763037501a64b084f30b021614017816d036a05d42c1827b041e119c0dd832f005a0064132405f805e0c3408480d3020a1b6402f81c9065e134c05085510e99017e069802f061a042408286d900be258403480bd07260f1419b888e817b0c3427c83c70b5e083c19681cb017a21b425982be820b00bc186810901a6017c0eb8589065e05c4082406980d200bc186810901a6017c0b481d703a21624173858b065e042c0b881a9001a0e743a6416982d2017c1d5816c82d3034c084805f061a13e41e3802f094e134c19782df0b520cb40b4833706770f140d3406981a6042402f830d09f20f1c017844b028e01a425384d3065e0b7c2d4832d02d2069a069c10900be0c34017896101b2077c19d876308a6165426980d3065e06cc1b4433b83be00bc12b81bb065e0eac66d431d87d20fcc44781fb1a0d0af605b8258854308f411d807282d30afc0e54109821209aa09bc4df068226b2084c961021204dc2c482f3061a00bc12c80b7014e102a09bc05f026e077c2ca816d08a60d24182413792c2042604f80d9804e11d43e34069826e114c367405f80be0cec24e84f902ca01a42c5845304b2009c15b855104d501a624e802f12c216540ef81d105ce009c15b812b00d20034084842b03260364150816880d3009c15b820f0b4e0f1c1ce83a7039601a416a888110da12e415e4165893a069c1ca844902161b3a02fc49d061a095419d802f061a0cbc0eb849d12c205b40b2805f004e0c7219fc2d5023d0cb61f4832d07e50cee1868519067e12740b6816504aa165419d844908a60d14227834104ae01cc08382a506fe0a8212ac1d904a90cfe28c830d03be0b9c19d837d034d0cee0138961063b083c18e833795f60cb60fc8810863b0fa40e580bd023d0be62ca8175068a011a167c213110109c61388810858312ac35f8a32857f02f42de88810ea2174464142bd995227b2069c4df19b60cbc069833684bb223c3a28b6284ab07a415241ff853624a20a5c02b000a069c0a583c50bd5052e0158005072a08f40e9823b00e607fc32581e9029507fe295833f0b25040e15e82bf05f102fe1c486da80d7169c024402b8bd200ac1cf81df04b20944080831d017e1654160832d00d502fe25e8499156601ca035c3430b1627f4039402b80560e7c0b283d103be2b4408082588093275c2e0402b805617ac1e285e900d60e7c4ac831d005e258416785850b06012439983af017e1572015c39f00563284005833b0a5607fa015c39f12c209ac13382650e5207dc1b1825d097a00ac0ef809900e602fc1c2810b020609521b1c3bb005d01ae1cf802f0336278c2f583ff0bd2146c0358b9100023322035c06d06c601aa1ddcb9100022bea1dcc207109d0e8e0ef839a873f077c12c825101a604041968240873704ec12c41ff893a292a045c08b0359025e2ed81ff012e17f21c5c40f0156157209ac5490ec21da44b2876b0d6a250458d813511350b2e10980a48227044c16581cb0e2a047c1d189ab073e0e2c1cd886d10ea0a84507849f055605644258c7510590e8e41b8879023e345408982cb03961c5415384cd033a30fc43a8a750e4a212c343882d0f221322089c5c9091a135c43c845f0b96129c16581cb073625ac3e389a510ea26f4436871510d21e3441680270226062c10d868514fd044e1d0811307290d962f583650bd10d8e08483a28597133460182ca85df069c17783a085970b2c43680070e2a21e4284826f14ca15c438b887512de1e8c1b1801f0fdd0b2e1ac82ca876b0a5414f894510e9071e2f5817f038d0ec61738c4c8297127415240e381c6052a1d6c0e3080902a607180a8806f0ff401b43a987da00da098c131006d0136026803681d703ac01b404f809e00da051c0a3006d04f609e8036827704ec01b409d813a00da120c5f104810e8e2f8843484f717c413d41a78c06069a1d0c607034d0e5630281a6872718240d3437d885a069a1bdc4a5034d08f611e81a6847708ec0d342a38ac2069a002c2a3034d000e0018004825f2cdc097424b966e092a03dcb0500f5048e2d9812286a716cc1a9437788be19ca040c961010109361ef824c86df16bc32042e58b6a0b920b4c49d02d10dae25d8a8683530e9c0d4401180221a8a0b8c4d302e10d3e2e885fa83c3169c556406383c2018a196c49d1081024e04983928507075c141419b92c2066a191c96119fd06162348184849f25846334027804e093a16fc0071a110b562e681ca856b0aa4440424f905a093c0fd887e855300bc13e4115822a00da123c427034d03a607487de843b0874123416386d6058a148c429034d089604f86ee83d707ec35d87190e9d06560ea8194831b12f40d982ce830b28c41f2892482ff0fc401b417b802e006c0a0c33703aa29240ca40ff814e1c2a072c2ed1101036e212878680a708bc3e840158cae11c400a835503d501060bd817f0c7500be1948041034e014c650802f0d862a82034c8790b9a23b2029cca100a617a202fc76304b1014e295800b0052077c12c81410fb6)))) (q (q (ReplayFast.packedGroup 6 0xc9a069c2250241002e00580d30f71041e1298251027206aa069c00b008b0524150400b808a00ec005404581a6011400581cb00fa0424130404581a6002c0e5807d04c201140838180808b002c0e580d300fa098468781210016072c069811900fa0984017827d1a162b4c25a85bd0e9e1b740f181fd074e011404f821f058a09ac177843a83c707e425a820e823301f416f8260821b001417e40d38016034c0e5807d0d92074a069c67f1311002e11987db0396002c017827d021a08fa005c1210016345408980d902ea20b42d681cb1102144c11f83e301a504360908d150f8e05d425a811301b220b42d685c30ea2255c005850913be2e5413b82750eb6189c087874f0dba00bc113886d023221d4059834d0e8229b4064840f04960f1c08684e50bce079422c4119905a0a441c68051074206dc08c893b08ad046614881750b5a12d42e1875b0c4e043c3a889570e9e25943c683c7058620c449981e309ca0dec13181191282128211fc0370467002c1248880844f05d411386251101089e56f875112ae144c2ad4225896a09f20c0c02f05220e440c0805107420fe40db893b12aa0b8210fc34d008a0e9c2078c0f06e20a540558193089a284a083c29100a20e840db893b047e041c0c942118e6e08443a8400b8016004e00988808017002c0ecc20b1095002e05281130016345406c408584de12e44e485bc8017072c64683e302ea04840ec887d138e087c43684df068202142ca800b063e0c6c00288110956091c5368455071a21d210fc17509720f8c137882d0b5a27242e141d9839632341f18175024212d40ec421192ae277c65c420f8b56170c34a875083fb17a42f583eb0d31079619c832683c71d6c3138ab7019107662828cc683030a44028845703020e820e9c2610fc10186051806082eb044c43f416586fa1162096c21b06b9048609087a1040e2172090c165122e04841948397025a33ea090c1210f41058619a817a8243048448a816112ae1d440ba41c983a6253a0bac83f044a1aec3ec41618242245444c87a902ea058447682250fb22b2c158883e82eb0f5c0ba41a983be0af2021c5d10796104c021407b80f62cc452341878ba20d8469d86ff06a506160fd8997056105d60b088ec829305245fc416983ba0a82090c121122e0596377885d0416028a090c12102c3029c37741218f4204840038961025717ac2f48ccb030e0eb201bc0370bd5048609088790f72086c1948961122617242e585eb0bd2332c42e84a708a213e467d825909e606e409585db177e1232095c1a7088e172a090c243007608940f240438e9e1dac3ac8709018a010a018c11d0061045e15080708213083404e410585220e82047c07d0076072a038c005072900661c48706801b00ec16a400b801a002c00c84f9050901a6119805f80fa072a005c05f067600b41a0800b00d2165403881e303a60a841be839280e30c7c017825e80d3137c016400b805e01a4016830d065e137c005826503d20d042ca82cd016a0e9c1384069805a0d04186851909a2274c0f4859504ca0b341688447074e023c1c982a104e100b60168519061a01a40178b63043208245c94069803201a402f802d043200341e3802f0752076402882131182240c2598a6c80d300b4017856d00d206141f488f480d30c340168519043201c45868213024100b602f8069005a23b40828019001a0f1c0288a6d11f5041600c821f02c901a600c8069043e00140b2406980320034016806900be014445a88b3078e29b2034c02d0032003427c83c700d2170c3a8810504de072a082c4f9078e20f40e540698b3616740e5826f17e9014614881a6805b04841f4830d005a0c7c0288372805b0484017802d0426245a016c02f061a0cbc27984e50242084c00c800d09f200bc2b687b7114e23040b2819d08be16a40148903044e182c14b82e512ee05343a781a30aae055436e87310cda18540b083550ffd00a614881168033258400c8323005e07fa00cc9610052083c016801880530f1402f81a6803300a400c805f001a13e41e3896100d2072c0848973020a087c5704109805e01a40e583e9024227741b9406980be01a4082c1df09a6091406bc01705f101a600c896100d2087c694891480d300642d7800d09f20f1c01780d70b860bc43a88069122d035e00c84f9078e258448a88bf14ca09bc49887168033127400c403d9252245c46084210b8500b602f81368033035c02f830d005e077c09b82bd0b2a102c22982f303760cbc01e8175005a006417c40d781ae03a6053826a81af0c341f4805f001a13e41e3802f12c2097424e825481a733142e0405f805e034c06b810501ca00bc06980d7061a13cc2c280e90752084c02f410589e600bc186805f065e042408284f3005e0c3402f832f01a6035c2c280e9075202a413d802d00320912084c1b519b50416279802f061a017c19782a3000a0c1466d40e984e2102c15e40d789e600bc186805f065e16041f486bc81a70c34279802f00be0cbc2c28581007901c61f481ca80d301c4460405f843216142798581001a0c3427c83c7005e017c0b68159036a02f413883e90752072c1db81e500d216b4069821105d9034e034854311021d14002845f09562634249406992c215b4074807d10fd017e2c285810e3604ac2c18581061a00bc1a380a101a5) (q (ReplayFast.packedGroup 6 0x32a02ec003001a0104103884a805701e4020821300ba010400180e101aa03740fd81010056211a080c05d01c2000c090804101ba07ec2d3862301aa12ac2de87590e1227fc41983210006137c0ef89ad0b2e094427981b704f50386020821301c103a604f888681c3035407080e380961f82070c041013e0ee206ac0030082035402e80c30b76036406ec11d07ae056c51e40d580060d6419f406181361d3a020c061000601042e881210a2601742d3861f013a033605187cb03f62e92020c06100060354020802b0cf9010633e805d024212ac00185a708be03342de874f12ca053c3a8809112ae1dac34489630eb6028c59b8b1501ba054c0aa8ba503f603d4020884e81bb261416040d580060034646409b8ed6258c235838b1449025e24b863b0cb2038404d40418bb608bc5c38a250082025a066c0cd0fc217ac66585e902fe359a066c3a300060034063cd15056d017613e805d12c217840ff405d818e000c00580ef139e0174065c1df04b20944080824100ca038a063c27d12c23422055c54f0c7902461e9851503c5023621b85448037066400d80a8800b082c5f54003800a000c044c1d506d209641508093011202340ca84f5028101f6238859b16d2098a036c00702f61ca2027c04f024a032a027c0c9015a0c2c30a81330662062427d4039878a0bba00ac21b102e0a82008c1d50735002e49489611249001609080cd000a09f406380d301aa0044005804f042614243db88a70fc2211c08e81fb0d7616b43a787510eb21d5c4b189df0e121ad449e80f7007223041958c110312067c4328b83062e0c3c26786fb08c2177400a8422807304740fd88a70f6e0a9c01c88f5148e02ac059806d120500e635d87570d6a1d64384875113be255c3ad86270e9e258c2d681fb023a0f5c16e883100fa2c5435380cf02a6055401c400580060044002849d03be1654048811681ab015c00140cd8022000c00585e90bd6052c186832700e203a4095407d8a1203dc4f4847106f2118c0658c6b0346069466840118006004402b821300fa2192063c00310c601f6103805780fa077403382a10262094a008c003199617a4090800b009e015c06383270b5212ac2f583c709f2117c13e807102562a4408e85bd0e9e1d443ac896513be1c240a7829314ce0042063c1df04b20944150823b011a0c140b5407d84b2094409e82a080af17ac00580af00ae04ac0e1897280af000c057800b024225840cd81df0396096412882a104760234182807d1566129c02b88be815f332c2f4805d064e01c6051826a8073184401c405d8bd217ac0bf824e809f000c02e89dd009d0176001805d00e2094406e825280ff084c4234073813e0b5a038c23d03920a8202ec5e90bd60c3404f826b064d013e09d825302d20e6a001c00b0242017406a800310da013c68a87c717fa1a6c0e5404f8016000c027827d000a127403881a702160b9c0868cbf12a606b2027c0d50242013c02e800310da002c0ba84b90426220403f805788be296413786d712b6064450e400381aa0174027800b0242000c02b8175022634543e38073039602fc43a8aaf0eb6189c41680d917c901ce0ba8d150f8e015c25a811301b2018e1eb811d02ea265c0188a47071621d202bc175054e21a43c6811f002316a422f84b50a12047456482c10e9e1d6c3a887590eae054c0aa89650c4e255c4ef87090d6a11bc49e80f700c6015c13c80110d42033c063869f0cd207ec0574063819a2be2001c0d50226017402781450f8e000c06c82cf04fa001426f807100c6069c10d810b081e0b9c03983b10b1e06cc0c68a01105a128c08188751752072a001c0d500ba013c16780d5000601fe09c81ca80070354090804f00ba0a9c0a2800b0f8e0f5c0ba85a90956047408988690f1a20b406c82dd0b86272c3a7875b0ea21d643ab827504ee259431389570e12033c0878831162a00e4308843702a6057400140398c5a1bdc01c842300fe10fa0a2cd1501ab0174106804e80fb288c0b9405d80ba018605281ca80bb017403e811901aa1f1c030804f001604840f2882d096a14242d681fb0d761d443ab89570d6a03dc0a2815302aa20ec0fcc509096a1aec3ab86b501ee1d6c313874f0dba07ec2d6886910da0ed40fc80cb8616032a0fcc4c718d507c618485b8828b1aec3ab86b50ea2277c4ab874f0dba258c0fd85ad096a1424434814508e20de4436846308760ed415582a502b2150c0f88c6b0615079625a85090f8e21a42dd845f15921d3c3ad87510eae259431389df0d6a11c4532815302aa03dc41680d912821594065c6a7019501f602780a5039601f410080de81ab345453c804e80c305d404e806080bb097c027c05d0016013c10180d5011e1f1206ac09f01a9013e027809d199617a42f5833502fe09c202ec04f00ba0e0c13e405d809e01741b281ca80bb05d409084b5001621a408f8027105a17142d6874f0eb61d443ac86dd12ca189c4ab8709191a04741eb8bfd17ca043c6b58031126621b4064887500ba103c1da88da815f0b6c057829883c709d441e404f83c6023c02787e11312078a027c1e30cfe1b22026c199032e0134027816719d9078e44081d9191906ae05081ca83030db4042886c827317a44f18a00823321f42f584030bd1041e0a482a104a6041c1c9844b0bd504262f48ccb09e6) (ReplayFast.packedGroup 6 0x355c3a8895700a6296433e40418056271c13e8041009e014c46084df0696005c395405380560e0a027c02b138e09f42dd800311020adc189819901b2037407585ec80833454020836d11810106189804e803f00ac003800305aa05d401581d500b2174402081210f6623cc42287df0e1a240402e8505003e014c0d088bf0ec20a7c3b5825918960c640688ac480bb000c02082d502ea00ac13e805d093a0d2c3ce80170151017600188f300821f7c02c88450e1a240402e82a7033a01861d98c1680bb09f400182d502ea00ac45f84df069600fc39440598056001c001892900560b540ba879d00da0bac1798335075a17b2029c12108be000c2e8802b0a0a12a409a81a0809f0da40608143035e065a020c2df005700ac165804e80570174029804f0fae000c015856d0242142402080d3009e01641218003009e174401580410ada034c2d381210a12084c1048ba505e216f41e783df0e9e1d6c3a8875712c61dac31389df12da1ad4149807910a609dc03781fb00f62c1405980b1015a061c03e81c502a60182037c04f04121f12030cb13012d017602782130412194a02cc5d10b4e32ec0e5405380ba013e027802b000601042b680d30b4e0484284805900c216f43a7875100a603b447a884710ca258c3f081fb045e048c04340618056000c020856d01a6169c02985bd0ea2013c02081210056142407681ce80a7014c027802b000601042b680d30b4e04846ab832b0eb21adc0108041024200ac284804f0006169c6ab875101da01bc030805480df0104090802b0a12013c00185a71aae1d4407689a700c30244090802b0a120cac2b6804101a6000c2d38d570eae1ad42bf81b90af2151c03c80f70ea2277c14987590e121adc3a7876b00de1d6c00081fb01ea30140844059824200ac28480410006169c0278d570ea203b40d54053800601042d3802b0ada034c00680591a2a074c2de806103961d3c2dd882d01b2014c42540798056000c020856d01a604ac090405392c6014c091887480df1d5c35a875113be1d3c4b2802b000601042b680d30242142417a4061800601042d38121005615b4069810b009d0166001800d1a2a000c15b800d008216ec015856d0242142402785a71aae1d5c35a8c2d01a60cac2bc8547033e03dc3ac86b70e9e1dac3c688690eb620b406c800101ea18fc159826d1096222c235404f809e2e94103882a809f013c0158003008215b406985a700b2230403788f510ca176c11780a103a607ec11685bf06de0184481406f80b22304453804f000600ac020856d01a6169c090850918c2074c0fd81e102061d3c3ab86dd0d6a01e448180b300de035407040798e9e01040e981fb0132000a02cc059009e00ac00180410b4e0484057809f03a607ec0f0874f12c6046c081807910a21d240ac82e904ce081c051407980561ee410d804103f6000c09081e10e9e258c21d807901c22164385874902b230ba070c1fb0e31027e0a48147013e21540c9888680b3000c006882d00060034440804f005601042b680d30b4e16ec02c81d301b216fc3a7896301c2072c1fa828710ea014c42540e18242010401580030b4e15b406985bb00b203642df87570d6a1d3c36e804f03a6003443688690a12040c1da809b10ea01bc05981eb01ab10742fb8ab9046a15ec0e2889681370e3460b40598006003468a404f809e0164048c839014e1c9a02cc785174a0104015856d01a6048428480030b4e16f43a889df05260a043ab86b501ee1d64384809112ae1d3c3b58af907ae16842d18351172a031423882770eca054c31d80d50c79013e001800d005601042b680d30242000402787b7114e230448180590fc21e3c0fd874f00ea026604d886480b3000c0208001120603840808864809f026408680030082000402c804f01fe23a2027c04f0f3e029c349404f8056000c020856d01a6169c090811f02a60554025878f03f61d3c3ad87590eae046c31387090d6a013c095c54d18d5047e015804102421424160802b000601042b680d30b4e0484284804b0f1e07ec3a7875b0ea21d5c4b1876b01ea277c35a847101ee118c08f88510032215a08fc7490462058a02cc003008200ac2b680d30b4e16f43a7896300b2008c012811783ea1e2202cc02b024214242b6804101a6000c2d385bd0eae1ad407b875113be0a4c3ac870901221d6c313874f0132043402c828102a6055402581fb01ea18bc02740998186000c0208001013e221c385809902022c92086c00300820004006802b0ada034c09088690f1a21b443a8d15056e1e3c03a8019039601640a9815503f1042e28485bd04de1d444ab89df172904264458d49159a110a081c0410056000c09081e10eae1ad43a889df0eb6189c3a7896512c615b406985a70a12152422f82c106ee25042bd8153038a15940f8823703dd0406001802b0a9201042b680d30b4e16ec09085090bb608bc1568b1102b206e411440e18abe007404c40598082048401585090ada034c00185a70b7a1d444ef829305021d5c35a80f701221d3c3b58599162e130459480590c2503560bc817d0a95032e0538886815f00ac2b68108808308540204079871a1b6a020c29b015e19f2015c27d0082084c01581a9008201762f0825e808309f40158003001a0ad401781df13ba0af2015c27d0056010402e80030186))) (q (q (ReplayFast.packedGroup 6 0x8c2eb80aa80470484255845f006e008c08e8003147a1d6438483cd0eb6189c3a7896512c6169c008802b062219940128157029a195c24985f503d900d60018037147a1d6c3138023023a137c54a4033800600dc416800110ea0adc01180bf10da00cc6438408806700dc015887d138e0c4c24e819900660c1c045403380560c4c00185910a8600ca00dc003147a1d3c3b585e10036139c019c60f1095006e01b8023023a000c51e87590e120f3401582e314b60bfc03540199522005c01b80030046004408e8a3d0e9e1d6c3ac875712c6189c35b87090d6a2d0c04880f50032010401b8023023a000c5f580cf045e00d40194019800600dc00880910002008c08e83cd0296034c13e893d00320cac00d40198196006407f4041824212ac00180370002014c03a827c803701042bc87650a8e006a020c023006e281c20440178022005c1f088f4802f004400b803d807a20743e9403d80aa029c0fd8726802f008c01b83dd000617442d381210022005c021879f0fa620e43cc811d0e9e1d6c3ac87450092258c3b586270e1214042888c29079a08146b186768037317400d4023814a008a012c2af0191008e0088666803f00ac027801f006d006e01b832b02420ae41b5829d04da039a00bc003024212d46674011806e0d6400b80410022030c001803d0b4e048401b84b50b7a1d444ab856d0b76005c1ac82d50056006c434878d01b2220405c8001038e2964436807500c5006e001803d0b4e048425a85bd0e9e258c02e801b0046009408b878480bb000c01e85a7024212d42de805982361d3a00dc0110186000c01e85a7024200dc25a85bd0eb21c243a889570e9e1dac1ac802b00b201741eb811d169a2a2449e80c500da07543938161003501b601b8003007a169c09084b50b7a1d3c3b582810eca17ec3ab86b506b20b540158b29046a185c589405d8022000c01e85a7024212d42de874f0ed62ee45d280a303f6183c03b82670a8615243244059806e00f409084b500060a0400885a70b7a1d5c35a875112ae1d6c313874f0ed6005c015884703f603d4049836909f2086c33e813304b62a7c1eb8a891651004600b800300221f8402582b68023000c01e85a7024212d42de874f12c6004401180250f0a07d45924011800600f42d38121006e12d42de87590e1200441eb8b4d0ea2255c5b587570d6a1d3c3b5835905aa00ac1408c1304622cac30b83151626158c28384368023000c1ac82d5018e000c01e80110242037c04e818e8023005c001835905aa00ac44080110fc100f601b835900b2005e00185d106b200dc090801f002e169c67740378006017416a803702ea00ac01e80b7018100f601b88630416000c02e82d5006e05d4015800712520e5c036403780ba072c001805d05aa00dc01e8c8c806f00f401b803f835209f201bc03d013a00f4066803d013a000c02e82d5006e048401e84b50a0a2b845d28121096a000c35c87510a0a00ac07680790ef21f143e681d5007e29ec21d896680f3048425a80030d721d443ad8627160a214c01f827706b62ee40908505096a000c35c875113be0a4c3a7876b12c617442d3823117120f0a01bc03d006e19f401ec05d039601e4015803d07c6021403e809e810b00f41f18003010e169c0908097010a1f3204bc097007a0f8c00185a7024207ec0428832812f00f41f18079000600ac3a284f9012500f6015808703a600f40fd8847065217ac1cb83f915f500f604380790056000c2d38121007a0bec04c8097005e0ca42f580d3072e0fe4536822b03d2026a04bc02b00f2048400185a7007a0bec04c809f005601e409080030b4e021c0e9803d05f6026425a81e10e9e1d6c3ab896312ca189c35a8096813323041948699012500f603c802b078e00f42f58099013f09f456880bd036e04da04cc08703a6000c09081e10eae1ad43ad86270e9e25944b184b5007a01e404bc097108e00ac0ea8b050006017416a810f00f610ec0b681590e92219204bc02b00f2075427c83810e55024e0ea835e807b0f1c03c802b0006169c2dd8121012e026425c827d055200f41b484f9012606ea04cc121010e01e401580030b4e017410884f903aa006a04bc5eb118101f600185a7024212d403e408780f200ac0a380c080fb1414178407980ba000c16a802b00f2004a03dc02b0006048422f854912820bda03cc00300ba0b540ec406f81de05d202ec0430fb60f82027c00712e5010e00280a4807f048400185a713a21d5c35a874f0ed6259425a85050ba200ac22f85490d9a04fc58d403b80761c8200bc04107aa007c00185a70242021400f80410086013c13e8017106600ac26f834b007e1c9a00bc003002e1f340fd80dd130d005e13e802b016a0f54001812109be005c35d81fb0e9e1d6c3a887450c4e255c12684f90a022dac4188cb504ee11b427b8197160a2c540ac817702a218ea00bc4df00560d2c00b87ca809f010400f800304fa169c090804f01d209bc1b38d56809f00ac1b6404380820f5400f800304fa169c090808500060b5402e82b70f1a21a4436882d07aa000c2d3812100561aec0fd874f0ea21d14027876b049a13e42808125008610dc1ec85450a860d3a02ec3d50006169c01581810241013e1ea80030b4e00ac3a2804909f20c841d240418396007c00182d504fa000c2d381210082) (ReplayFast.packedGroup 6 0x1415b8001004e000443e8085000201bc25786b90e9e1dac416802510950016000856d0036008c0028069000e092415a400780020014003809f01c9001e04b876d010a15b400d801f00ee075c03c858f060609ec01e806502de0b1c0d64005800a000404782b6800b0004003802f11020b2c00240078016001c10680a48017000400588810002025c473805480170b2c003c0850ada006c00f807900ee075c03a8037012e163c0d6806504f500162b6801b00ee075c0278075006a31240234001800a002c4228ba5000e01fc000800c80170004010800b000a000402e8929013e17a42f5803900d5002e04285b7000a002c431400580020084002809d0002003c00885eb199601cc05083ac80230224021809d002223043db8865010a0cac25785a9014235641eb85bd0ea21d643ab898f12ae1c2435a81c1169a10f422280bb01e615a2007c00500e20272002c00100320014423800d813e17ac0558ccb00722bea002c001001a041c04280010032003400e8005095e15b40e981fb002216a40ce88a7007e00a414885c30e9e258c022810505de005417584f3001e0a3c01540458002014201fc085095e07ec2d4801112060a5c059868302b208b410d803f0a86034c3c1403f8726103c1be837500ce1b9c0b582570c4e25fa010c0450f71007600881071181003600c80e3010a0074257800d000200842f583c70812015a010c085003a00442dd84af03f617143ac8019001a0cac35b80210306062c4818085002206741f08060801b004444287970f9a0354065800d116500760428001002209f400d806d03be02541518304803300043b68088801717541058018800b09f40ef807b00221e4a000c001000a030c02e8b18800b0004005801d010a030c2438b2480030004002805d108900160008005007e0174045403f810a000401f8863001600943b986b5185a13e42f4808500160014000803f096224a416c8006807f004402e88be8003000400ec085000a211c41780111066002c25785af0b7a20ac393874f0eb21d5c2ed801d0ed61adc38486b50c9a01f406687f28003021400584af000a00040e981fb0b8a1d3c3b58025010e0ca402c85e88003002c2dd8005000200fc0268087010a12bc2a485af009607ec2e2874f0eae258c4b2876b0d6a29040f9808c810f021425787e103f61714432874f0ed60092026c5bb0016000401f8087010a17ac1e380b10022075402684090095021e042800b000a00440ce83e100c206f201fc0850022067445a80cb00c1002e0218005010e00fc063800a810f210c04f8846807f001404285af002209f404f88c10fc212cc03681fb10ca05643144005800a021c0888d09010e00140a3803f0ba2084c04280cf0085021e01f82d3010e00fc002809b018a024204dc0850ba20a343e28beb03f60302043c005002209f400d809700da077c03d80d7007b00f4042403f800a026c043803e813701743ce4087816e03441048bb8807f00fc002c0850ba216bc002801900e3082c6094043810a09f400d809b04ca010a002c0850ba216bc00c8213010a02bc0388a0f0b5e174400c8011033a001c00283b30152072c60b801d017a2402038c0850b5e174400c827d0426021400f80b5032e059c0364019802202940518071010e199c0fb826505ae006405e888e815f035400880ae81ab00444c3408b811624a2069c085118228b448140d1810a04b42e8864c819f04b432640cd810a16bc2a48129065630b4010857d0176143c27f81c50b8e133c44580f11821011e0428077009e007c04b8035008e09ec682408d810a16bc2a48129065630b42be80bb0a1e13fc0e2808d0b8d00e604282f30071031e04f827c818b02141f184af0ba216bc326821715920bc407d875109fa142c4ab80c48183021425785d10b5e1ae4366874f0ea21dac4ab896d163603ec06083e316de2b8427e80c5930204ba060c839004a215a01ec1b504f500966408084802300440128042802f004401e801680a7255c1f180531951022e194806b0bd1018e021803304d213e41ea8abb0c3d00960318264802f005c01240858116018c1328084815f082c42840a7816202bc132807c8037006c13e403b814e00ea006c00d0309000e2068002817f088400140bd824e000a05cc1bf000502c61808002815f340c00140ad8446000a055cbed0005027e4ac8002813705c400140998732000a04bcabf0005024e15d80028117126c001408783ce000a042c56b000501f61c7800280f7091400140798506000a03bc387000501d60d8800280db336c001406b98d2000a031cc9f000501764d4800280b32f6c001405596be000a029c5e30005013e1ab800280931464001404388fa000a020c527000500f61928002806f0a2400140358516000a019c47b000500ae23f8002804b1204001402383b6000a00fc2190005006e26980028033135c001401784fe000a008c4d9000500362348003803e00440068017111a000c05087c88007003400b8003105e169c02c878e801b003400140178032005c0088d588033028400bc011007a005c00881ca802f0484001803700320adc51e87570d6a1d3c416875b01ea1dac4b280170f1a00cc255801b130a01ea00dc1210956117c0158003147a1d444ef882d10fa271c00d831312ee0ddc237819702ee059c01a886d04da)) (q (ReplayFast.packedGroup 4 0x1e0428001000a001c07285eb078e072c00185a900be074c2e0874f076e0e0c3ee84af01fa1d64384875112ae1d6c34e89630ef208743e240079776000a002c333000700043e380270002000c0058007001a0b3a001c001000e004c0008085022621fc2d48003095e00140e585c30ea2014c0054005810a0004089887f014e220400184af0016001c3e3800500120674436802910ea20b40008085052e044c43f85a90b7e1d3c36e878d01661a0c38c808306ea057c07d820b047100260008017001202640568810801b000405f400780020214089887f000612bc2d487c710d200142e2874f0eb61d443ac89650c4e255c38480070396002c08e8997127a0f5c5498b150192016c07c8030801700046464007800200ea001c0010f8e009c0008007001e0ad41098001010a21f4002800f0016072c3e3811310fe006c04b800304e6293c3a786dd00660104138800d00a220b45f781cc801b001401682a30b06045419e40038002003400183a904e100360008005068200342cb80b90b2a012413882a3048e036c08a8080801f000443e80070016072c0078213013e2202007c0850002044c43f85a90036046444085c10ea2255c031400d83a20b9c08a81648017001c0528001042604e44404007800221f400d8022800b000415b808f0002) (ReplayFast.packedGroup 1 0xc000820d0009000e0498005128e00060008d150005001604e80038006001c002805f00ba1f7a003c001000e16ec06c4007800e0014001805f0aed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482507 : (runProg 6 (evenMask 217) (s2482507,get4 s2482507 0) p2482507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h26 h30 h44 h58 h64 h82 h84 h90 h92 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u73 := (R u89 (R u74 (R u65 Z421 65) 74) 89)
  have u10 := (R u74 Z440 74)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have good : Claims4 f s2482507 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3976,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u30 Z1502 30),Z2374,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z342 7),Z4077,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1751,(R (R Z2593 u82 82) u122 122),Z3575⟩,⟨⟨(R u71 Z739 71),Z4144,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1931,Z2758,Z3758⟩,⟨Z1041,(R (R Z2220 u105 105) u123 123),Z2886,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1558,Z2406,Z3333⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4096,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1813,(R (R Z2644 u113 113) u123 123),Z3632⟩,⟨⟨Z774,Z4161,Z774,Z774⟩,Z2011,Z2786,Z3789⟩,⟨(R u7 Z1146 7),Z2264,(R u57 Z2924 57),Z3922⟩⟩,⟨⟨⟨Z185,(R Z4045 u91 91),Z185,Z185⟩,(R (R Z1605 u91 91) u93 93),(R (R Z2458 u44 44) u64 64),Z3397⟩,⟨⟨(R (R Z543 u73 73) u91 91),Z4112,(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,Z1851,Z2676,Z3668⟩,⟨Z800,Z2054,Z2805,Z3830⟩,⟨Z1196,(R u37 Z2291 37),(R (R (R Z3075 u44 44) u58 58) u64 64),Z3941⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4061 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3477⟩,⟨⟨(R Z623 u5 5),Z4128,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u37 Z1885 37),(R u84 Z2693 84),Z3719⟩,⟨(R Z938 u20 20),(R (R (R Z2141 u10 10) u44 44) u58 58),Z2841,Z3873⟩,⟨(R u84 Z1227 84),Z2347,Z3158,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4000 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u30 Z1509 30),Z2379,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4083,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1755,Z2601,Z3589⟩,⟨⟨(R u71 Z749 71),Z4148,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1936 101),Z2766,Z3762⟩,⟨(R u30 Z1081 30),Z2251,Z2898,(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1563,Z2414,Z3341⟩,⟨⟨(R u74 (R Z488 u73 73) 74),Z4100,(R u74 (R Z488 u73 73) 74),(R u74 (R Z488 u73 73) 74)⟩,Z1819,Z2648,Z3644⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,Z2026,Z2792,Z3803⟩,⟨(R u71 Z1163 71),Z2268,(R u57 Z3001 57),Z3927⟩⟩,⟨⟨⟨Z264,(R Z4049 u91 91),Z264,Z264⟩,(R u30 Z1620 30),Z2463,Z3432⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4116,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,Z1859,(R u84 Z2680 84),Z3690⟩,⟨Z804,Z2060,Z2811,Z3837⟩,⟨(R Z1203 u20 20),Z2330,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3946⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4065,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1712,Z2541,Z3498⟩,⟨⟨(R u74 Z691 74),Z4132,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u101 Z1891 101),(R u37 Z2712 37),Z3733⟩,⟨(R u84 Z1002 84),Z2170,Z2856,Z3877⟩,⟨Z1358,Z2356,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z3964 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1516 30),Z2383,Z3319⟩,⟨⟨(R u71 Z367 71),Z4087,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1761,Z2615,Z3610⟩,⟨⟨Z762,Z4153,Z762,Z762⟩,(R u37 (R u7 Z1962 7) 37),Z2770,Z3776⟩,⟨(R u30 Z1094 30),Z2256,Z2908,Z3912⟩⟩,⟨⟨⟨Z141,(R Z4037 u91 91),Z141,Z141⟩,Z1568,Z2427,Z3357⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,Z1831,Z2653,Z3652⟩,⟨Z787,Z2031,Z2796,Z3821⟩,⟨(R u71 Z1171 71),Z2273,(R u57 Z3011 57),Z3932⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4053 u93 93),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2474,Z3437⟩,⟨⟨(R u74 Z573 74),Z4120,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1867,Z2685,Z3707⟩,⟨(R Z833 u25 25),(R u57 Z2074 57),Z2821,Z3859⟩,⟨(R u84 Z1215 84),Z2336,(R u57 Z3106 57),Z3950⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4069,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1727,(R Z2563 u58 58),Z3506⟩,⟨⟨(R u7 Z713 7),Z4136,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 Z1899 101),Z2722,Z3745⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z2193 u44 44),Z2862,Z3883⟩,⟨(R Z1365 u25 25),Z2365,Z3211,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 (R Z1525 u26 26) 30),Z2389,Z3325⟩,⟨⟨(R u1 Z402 1),Z4091,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1787,Z2639,Z3616⟩,⟨⟨Z769,Z4157,Z769,Z769⟩,(R u101 (R u71 Z1988 71) 101),Z2780,Z3783⟩,⟨(R (R Z1128 u82 82) u94 94),Z2260,(R u57 Z2919 57),Z3916⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4041 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1577,Z2435,Z3385⟩,⟨⟨Z515,Z4108,Z515,Z515⟩,(R Z1843 u44 44),Z2661,Z3661⟩,⟨Z794,Z2048,Z2801,Z3826⟩,⟨Z1182,(R u37 Z2281 37),(R u57 Z3015 57),Z3936⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4057 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2485 u128 128),Z3446⟩,⟨⟨(R Z597 u92 92),Z4124,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u37 Z1873 37),(R u84 Z2689 84),Z3713⟩,⟨Z917,Z2117,Z2833,Z3863⟩,⟨Z1222,Z2343,(R u57 Z3117 57),Z3954⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4073,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1734,(R (R Z2588 u113 113) u122 122),Z3550⟩,⟨⟨(R u7 Z723 7),Z4140,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 Z1907 37),Z2753,Z3753⟩,⟨Z1027,Z2205,(R Z2880 u64 64),Z3895⟩,⟨Z1401,Z2369,(R Z3232 u64 64),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3977,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u30 Z1503 30),Z2375,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4078,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1752,Z2594,Z3577⟩,⟨⟨(R u71 Z740 71),Z4145,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 Z1932 101),Z2760,Z3759⟩,⟨(R Z1044 u5 5),(R Z2221 u123 123),Z2888,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4013,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1559,Z2408,Z3337⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4097,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1814,(R Z2645 u123 123),Z3633⟩,⟨⟨Z775,Z4162,Z775,Z775⟩,Z2022,Z2788,Z3791⟩,⟨(R u7 Z1148 7),Z2265,(R u57 Z2926 57),Z3924⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4046 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1606,(R (R Z2460 u44 44) u64 64),Z3401⟩,⟨⟨Z546,Z4113,Z546,Z546⟩,Z1852,(R u84 Z2677 84),Z3670⟩,⟨Z801,Z2056,Z2806,Z3831⟩,⟨Z1197,Z2299,(R (R Z3076 u44 44) u58 58),(R Z3943 u91 91)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4062 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3483⟩,⟨⟨Z652,Z4129,Z652,Z652⟩,(R u37 (R Z1888 u5 5) 37),Z2694,Z3721⟩,⟨(R Z940 u20 20),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2843,Z3874⟩,⟨Z1228,Z2348,(R u30 Z3178 30),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4001 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 Z1510 30),Z2380,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z364 71),Z4084,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1758,Z2606,Z3596⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 Z1937 101),Z2767,Z3763⟩,⟨(R u30 Z1087 30),Z2252,Z2901,(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4034 u91 91) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1564,Z2415,Z3351⟩,⟨⟨Z493,Z4101,Z493,Z493⟩,Z1821,Z2649,Z3645⟩,⟨⟨Z779,Z4166,Z779,Z779⟩,Z2028,Z2793,Z3805⟩,⟨(R u71 Z1165 71),Z2269,(R u57 Z3002 57),Z3928⟩⟩,⟨⟨⟨Z285,(R Z4050 u93 93),Z285,Z285⟩,Z1623,Z2465,Z3433⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z4117,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,Z1861,Z2681,Z3696⟩,⟨Z806,Z2061,Z2813,Z3841⟩,⟨(R Z1205 u20 20),Z2332,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3947⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4066,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1723,Z2553,Z3500⟩,⟨⟨(R u74 Z696 74),Z4133,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u101 Z1892 101),(R u37 Z2714 37),Z3735⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z2185,Z2858,Z3880⟩,⟨(R Z1362 u25 25),Z2358,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1520 30),Z2385,Z3321⟩,⟨⟨(R u71 Z368 71),Z4088,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1763,Z2616,Z3613⟩,⟨⟨Z764,Z4154,Z764,Z764⟩,(R u37 (R u7 Z1971 7) 37),Z2771,Z3778⟩,⟨Z1099,Z2257,(R Z2909 u128 128),Z3913⟩⟩,⟨⟨⟨Z156,(R Z4038 u91 91),Z156,Z156⟩,Z1569,Z2430,Z3359⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,(R Z1839 u44 44),Z2655,Z3653⟩,⟨Z788,Z2033,Z2797,Z3823⟩,⟨(R u71 Z1172 71),Z2275,(R u57 Z3012 57),Z3933⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4054 u93 93),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2476,Z3439⟩,⟨⟨(R u74 Z583 74),Z4121,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1868,(R u84 Z2686 84),Z3708⟩,⟨Z871,(R u57 Z2076 57),Z2824,Z3860⟩,⟨Z1217,Z2340,(R u57 Z3110 57),Z3951⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4070,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1728,(R Z2565 u58 58),Z3524⟩,⟨⟨(R u7 Z714 7),Z4137,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 Z1901 101),(R u101 Z2729 101),Z3746⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2194 u44 44),Z2869,Z3884⟩,⟨Z1366,Z2366,Z3225,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4009,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1553,Z2392,Z3327⟩,⟨⟨(R (R Z410 u10 10) u25 25),Z4092,(R (R Z410 u10 10) u25 25),(R (R Z410 u10 10) u25 25)⟩,Z1788,(R (R Z2641 u113 113) u123 123),Z3618⟩,⟨⟨Z770,Z4158,Z770,Z770⟩,(R u101 (R u71 Z1997 71) 101),Z2781,Z3784⟩,⟨(R u7 Z1135 7),Z2261,(R u57 Z2920 57),Z3919⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4042 u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1588,Z2439,Z3386⟩,⟨⟨Z519,Z4109,Z519,Z519⟩,(R Z1844 u44 44),Z2664,Z3663⟩,⟨Z796,Z2049,Z2802,Z3827⟩,⟨Z1184,(R u37 Z2284 37),Z3052,Z3937⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4058 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1659,(R Z2486 u128 128),Z3467⟩,⟨⟨Z605,Z4125,Z605,Z605⟩,(R u37 Z1876 37),Z2690,Z3715⟩,⟨Z928,Z2122,Z2834,Z3864⟩,⟨Z1223,Z2344,(R u57 Z3118 57),Z3955⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4074,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1735,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3551⟩,⟨⟨(R u7 Z725 7),Z4141,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 Z1908 37),Z2754,Z3754⟩,⟨Z1028,(R (R Z2217 u105 105) u123 123),(R Z2881 u64 64),Z3896⟩,⟨Z1404,Z2370,(R Z3233 u64 64),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3978,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u30 Z1504 30),Z2377,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4079,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1753,Z2597,Z3578⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 Z1934 101),Z2764,Z3760⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z2222 u105 105) u123 123),Z2889,(R Z3905 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4014,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1560,Z2409,Z3338⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4098,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1817,(R (R Z2646 u113 113) u123 123),Z3635⟩,⟨⟨Z776,Z4163,Z776,Z776⟩,Z2023,Z2790,Z3792⟩,⟨(R u7 Z1149 7),Z2266,(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3925⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4047 u91 91),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u30 Z1607 30),(R (R Z2461 u44 44) u64 64),Z3425⟩,⟨⟨Z563,Z4114,Z563,Z563⟩,Z1855,Z2678,Z3672⟩,⟨Z802,Z2057,Z2807,Z3833⟩,⟨Z1198,(R u101 Z2304 101),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4063 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3491⟩,⟨⟨(R u30 Z655 30),Z4130,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u101 Z1889 101),Z2700,Z3722⟩,⟨(R u84 Z950 84),(R u74 Z2156 74),Z2850,Z3875⟩,⟨Z1347,Z2353,(R (R Z3179 u58 58) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4002,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R u30 Z1514 30),Z2381,Z3317⟩,⟨⟨(R u71 Z365 71),Z4085,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1759,Z2610,Z3599⟩,⟨⟨Z758,Z4150,Z758,Z758⟩,(R u101 Z1939 101),Z2768,Z3764⟩,⟨(R u30 Z1091 30),Z2254,(R Z2906 u128 128),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4035 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1565,Z2418,Z3352⟩,⟨⟨Z496,Z4102,Z496,Z496⟩,Z1822,Z2650,Z3649⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,Z2029,Z2794,Z3816⟩,⟨(R u71 Z1167 71),Z2271,(R u57 Z3003 57),Z3929⟩⟩,⟨⟨⟨Z287,(R Z4051 u93 93),Z287,Z287⟩,(R Z1631 u64 64),Z2470,Z3434⟩,⟨⟨(R Z571 u44 44),Z4118,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1865,(R u84 Z2682 84),Z3701⟩,⟨(R u1 Z814 1),(R u57 Z2067 57),Z2815,Z3854⟩,⟨Z1210,Z2333,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3948⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4067,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1724,Z2560,Z3501⟩,⟨⟨(R Z702 u94 94),Z4134,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u101 Z1896 101),(R u37 Z2716 37),Z3742⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z2188,Z2859,Z3881⟩,⟨(R Z1363 u25 25),Z2359,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3966⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4006,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u30 (R Z1521 u26 26) 30),Z2386,Z3322⟩,⟨⟨(R u71 Z370 71),Z4089,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1765,Z2618,Z3614⟩,⟨⟨Z765,Z4155,Z765,Z765⟩,(R u37 (R u7 Z1973 7) 37),Z2772,Z3780⟩,⟨(R (R Z1123 u82 82) u94 94),Z2258,(R Z2910 u128 128),Z3914⟩⟩,⟨⟨⟨Z159,(R Z4039 u91 91),Z159,Z159⟩,Z1571,Z2432,Z3382⟩,⟨⟨Z509,Z4106,Z509,Z509⟩,(R Z1840 u44 44),Z2658,Z3656⟩,⟨Z790,Z2034,Z2798,Z3824⟩,⟨(R u71 Z1174 71),Z2276,(R u57 Z3013 57),Z3934⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4055 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1656 u94 94) u128 128),(R Z2482 u128 128),Z3443⟩,⟨⟨(R u74 Z585 74),Z4122,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1869,Z2687,Z3710⟩,⟨Z883,(R u57 Z2080 57),Z2829,Z3861⟩,⟨(R u84 Z1219 84),Z2341,(R u57 Z3112 57),Z3952⟩⟩,⟨⟨⟨Z334,Z4071,Z334,Z334⟩,Z1729,(R Z2566 u58 58),Z3534⟩,⟨⟨(R u7 Z716 7),Z4138,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101),Z3750⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),(R Z2195 u44 44),Z2871,Z3885⟩,⟨(R Z1367 u25 25),Z2367,Z3226,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4010,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1554,Z2401,Z3328⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4093,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1791,(R (R Z2642 u113 113) u123 123),Z3619⟩,⟨⟨Z771,Z4159,Z771,Z771⟩,(R u101 (R u71 Z1999 71) 101),Z2783,Z3786⟩,⟨(R u7 Z1137 7),Z2262,(R u57 Z2921 57),Z3920⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4043 u91 91),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1589,(R (R Z2456 u44 44) u64 64),Z3388⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,Z1845,Z2674,Z3665⟩,⟨Z798,Z2051,Z2803,Z3828⟩,⟨Z1186,(R u37 Z2287 37),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3938⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4059 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3469⟩,⟨⟨Z609,Z4126,Z609,Z609⟩,(R u37 Z1879 37),(R u84 Z2691 84),Z3716⟩,⟨Z932,(R (R Z2138 u44 44) u58 58),Z2837,Z3866⟩,⟨(R u84 Z1225 84),Z2345,(R u57 Z3123 57),Z3956⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4075,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1749,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3572⟩,⟨⟨Z728,Z4142,Z728,Z728⟩,(R u37 Z1910 37),Z2755,Z3756⟩,⟨Z1030,(R Z2218 u105 105),(R Z2884 u64 64),Z3897⟩,⟨Z1413,Z2371,(R Z3234 u64 64),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u30 Z1508 30),Z2378,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z360,Z4080,Z360,Z360⟩,Z1754,Z2600,Z3579⟩,⟨⟨(R u71 Z748 71),Z4147,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 Z1935 101),Z2765,Z3761⟩,⟨Z1076,Z2250,Z2891,(R Z3906 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1562,Z2411,Z3339⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4099,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1818,Z2647,Z3642⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,Z2025,Z2791,Z3801⟩,⟨(R u71 Z1161 71),Z2267,(R u57 Z3000 57),Z3926⟩⟩,⟨⟨⟨Z189,(R Z4048 u91 91),Z189,Z189⟩,(R u30 Z1609 30),Z2462,Z3427⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4115,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1857,Z2679,Z3689⟩,⟨Z803,Z2059,Z2808,Z3835⟩,⟨Z1202,Z2329,(R (R (R Z3099 u122 122) u123 123) u128 128),Z3945⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4064 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3495⟩,⟨⟨(R u30 Z668 30),Z4131,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u101 Z1890 101),(R u37 Z2703 37),Z3724⟩,⟨(R (R Z969 u81 81) u91 91),(R (R Z2164 u105 105) u122 122),Z2855,Z3876⟩,⟨Z1349,Z2354,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z3963 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u30 Z1515 30),Z2382,Z3318⟩,⟨⟨(R u71 Z366 71),Z4086,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1760,Z2613,Z3604⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,(R u101 Z1941 101),Z2769,Z3775⟩,⟨(R u30 Z1093 30),Z2255,(R Z2907 u128 128),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4036 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1566,Z2420,Z3353⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,Z1824,Z2652,Z3651⟩,⟨Z782,Z2030,Z2795,Z3820⟩,⟨(R u71 Z1169 71),Z2272,(R u57 Z3010 57),Z3930⟩⟩,⟨⟨⟨Z290,(R Z4052 u93 93),Z290,Z290⟩,(R (R Z1653 u92 92) u94 94),Z2472,Z3436⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z4119,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1866,(R u84 Z2683 84),Z3703⟩,⟨(R u1 Z827 1),(R u57 Z2070 57),Z2817,Z3858⟩,⟨(R u84 Z1213 84),Z2335,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3949⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4068,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1726,(R Z2562 u58 58),Z3505⟩,⟨⟨(R u7 Z710 7),Z4135,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 Z1898 101),(R u37 Z2719 37),Z3743⟩,⟨(R u84 (R Z1019 u82 82) 84),(R Z2191 u44 44),Z2860,Z3882⟩,⟨(R Z1364 u25 25),Z2361,(R (R (R Z3210 u94 94) u122 122) u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4007,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u30 (R Z1523 u26 26) 30),Z2388,Z3324⟩,⟨⟨(R u1 Z398 1),Z4090,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1773,Z2619,Z3615⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,(R u37 (R u7 Z1974 7) 37),Z2777,Z3782⟩,⟨(R (R Z1124 u82 82) u94 94),Z2259,(R Z2911 u128 128),Z3915⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4040 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1572,Z2434,Z3384⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R Z1842 u44 44),Z2659,Z3658⟩,⟨Z791,Z2035,Z2799,Z3825⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),(R u57 Z3014 57),Z3935⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4056 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1657 u92 92) u128 128),(R Z2484 u128 128),Z3445⟩,⟨⟨(R u74 Z587 74),Z4123,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1870,(R u84 Z2688 84),Z3712⟩,⟨(R (R Z885 u20 20) u26 26),Z2086,Z2830,Z3862⟩,⟨(R u84 Z1221 84),Z2342,(R u57 Z3116 57),Z3953⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4072,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1732,(R Z2567 u58 58),Z3545⟩,⟨⟨(R u7 Z722 7),Z4139,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 Z1906 37),(R u101 Z2742 101),Z3752⟩,⟨Z1023,Z2203,Z2875,Z3886⟩,⟨Z1400,Z2368,Z3231,Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,Z1557,Z2404,Z3331⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4094,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1799,(R Z2643 u113 113),Z3620⟩,⟨⟨Z773,Z4160,Z773,Z773⟩,(R u101 (R u71 Z2000 71) 101),Z2784,Z3787⟩,⟨(R u7 Z1139 7),Z2263,(R u57 Z2923 57),Z3921⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4044 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z1600 u91 91) u93 93),(R Z2457 u44 44),Z3390⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4111,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1849,Z2675,Z3666⟩,⟨Z799,Z2053,Z2804,Z3829⟩,⟨Z1191,(R u37 Z2290 37),(R (R Z3074 u58 58) u64 64),Z3939⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4060 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3471⟩,⟨⟨(R Z621 u5 5),Z4127,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 Z1880 37),(R u84 Z2692 84),Z3718⟩,⟨Z935,(R (R (R Z2140 u10 10) u44 44) u58 58),Z2839,Z3868⟩,⟨(R u84 Z1226 84),Z2346,(R u57 Z3124 57),Z3957⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4076,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1750,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3574⟩,⟨⟨(R u71 Z736 71),Z4143,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 Z1913 37),Z2757,Z3757⟩,⟨Z1032,(R (R Z2219 u105 105) u123 123),(R Z2885 u64 64),Z3898⟩,⟨(R Z1473 u25 25),Z2372,(R Z3235 u64 64),Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482507 ok2482507)
