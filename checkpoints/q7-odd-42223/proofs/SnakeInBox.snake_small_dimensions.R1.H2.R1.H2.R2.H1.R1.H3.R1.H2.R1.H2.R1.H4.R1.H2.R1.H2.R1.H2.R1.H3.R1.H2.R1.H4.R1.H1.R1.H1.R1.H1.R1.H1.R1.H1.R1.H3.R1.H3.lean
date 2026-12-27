import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 123157785346106) (lf 548869) (lf 548869)) (lf 12752191654) (lf 12839366271999406669900) (lf 141304358904001)) (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 46734412161093) (lf 1603340847750348836) (lf 3522857)) (node (lf 2080595991) (lf 5167947789) (lf 893005) (lf 3375457)) (node (lf 1333091880732508196) (lf 1761367) (lf 16779067602) (lf 12482723847))) (node (node (node (lf 40134925950981) (lf 136352327729216) (lf 40134925950981) (lf 40134925950981)) (lf 11585104751532957909034) (lf 52232909938719) (lf 3326211)) (node (node (lf 117108525703317) (lf 139654083887216) (lf 117108525703317) (lf 117108525703317)) (lf 125358554284229) (lf 13208400242012120989734) (lf 3440961)) (node (lf 53330676293663) (lf 909391) (lf 110621361578709332299202606) (lf 3457383)) (node (lf 1351139265060618252) (lf 119311441764553) (lf 140754200363192) (lf 10201096216))) (node (node (node (lf 139271) (lf 123158724870216) (lf 139271) (lf 139271)) (lf 69823350956091) (lf 53332555735073) (lf 3260687)) (node (lf 18143619768329) (lf 1477224663142154248) (lf 136904835915977) (lf 3539273)) (node (lf 123705863938201) (lf 132505178579145) (lf 1657386792662171696) (lf 3482023)) (node (lf 16040452267) (lf 123709622395033) (lf 8255283293) (lf 13423050824))) (node (node (node (lf 1187857) (lf 16107044943) (lf 1187857) (lf 1187857)) (lf 1581121) (lf 1859683) (lf 3244315)) (node (lf 10671595675) (lf 647245) (lf 16846282987) (lf 3490133)) (node (lf 6778331173) (lf 1794259) (lf 9445818464106941382832) (lf 3391869)) (node (lf 62126769446953) (lf 14832853203) (lf 141304358985919) (lf 1695784)))) (node (node (node (node (lf 4630585349) (lf 136351925076026) (lf 4630585349) (lf 4630585349)) (lf 12752044182) (lf 123709890928845) (lf 141303956119745)) (node (node (lf 1728667) (lf 126458870415456) (lf 1728667) (lf 1728667)) (lf 55530236715013) (lf 130307766132901) (lf 3457325)) (node (lf 6375596055) (lf 14832771277) (lf 130307833233612) (lf 3490145)) (node (lf 1333091880732491784) (lf 12618104419007622332438) (lf 8523800679) (lf 1695751))) (node (node (node (lf 40134926082057) (lf 14227767363) (lf 40134926082057) (lf 40134926082057)) (lf 94905178124557991190806554) (lf 105785658223678075989245982) (lf 3482023)) (node (lf 47830836387863) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3547567)) (node (lf 53330676293649) (lf 1958095) (lf 140203907735783) (lf 3457387)) (node (lf 3288719399) (lf 136904298930391) (lf 2056315) (lf 116558433779736))) (node (node (node (lf 253959) (lf 136352864600136) (lf 253959) (lf 253959)) (lf 69823216705567) (lf 1585320401457250336) (lf 3277077)) (node (lf 1261025489527685128) (lf 119310502125705) (lf 136905372803273) (lf 3260747)) (node (lf 123705863905425) (lf 132505178546321) (lf 1657386792527724592) (lf 3391859)) (node (lf 1450033) (lf 8265118743802991411352) (lf 208915397443676) (lf 14362574934))) (node (node (node (lf 5435957257) (lf 17046683727) (lf 5435957257) (lf 5435957257)) (lf 175926223028256) (lf 7181492323) (lf 3211553)) (node (lf 981886983952629915) (lf 1695949) (lf 7584194667) (lf 3424599)) (node (lf 1368103) (lf 51132995510293) (lf 974931) (lf 3506557)) (node (lf 132504104607889) (lf 16846151899) (lf 140204578824383) (lf 15301640232)))) (node (node (node (node (lf 4630683653) (lf 12885549120) (lf 4630683653) (lf 4630683653)) (lf 12953526425) (lf 1008927827197329612) (lf 1157561459784024256)) (node (node (lf 151734215417860) (lf 126459138850916) (lf 151734215417860) (lf 151734215417860)) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3391803)) (node (lf 14966595743) (lf 13758931085) (lf 62129856929839) (lf 3391845)) (node (lf 7181131819) (lf 119311441649815) (lf 25233924214) (lf 15301640199))) (node (node (node (lf 10201727113) (lf 15435874371) (lf 10201727113) (lf 10201727113)) (lf 1126004372998013082) (lf 140202833862815) (lf 3227913)) (node (lf 14429659287) (lf 126457663258823) (lf 1044962122311188646) (lf 3342661)) (node (lf 88521357631641) (lf 62128917192781) (lf 140203773452463) (lf 3244399)) (node (lf 7449468971) (lf 136903762043033) (lf 1007675) (lf 126454038577176))) (node (node (node (lf 9961593105864873607174) (lf 14362001487) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953575599) (lf 141302345474265) (lf 3326231)) (node (lf 119309428072601) (lf 119310502109321) (lf 7449976939) (lf 3211601)) (node (lf 3422871587) (lf 6107603027) (lf 132507192074417) (lf 3424633)) (node (lf 62125695688745) (lf 1794139) (lf 69826438225983) (lf 16107405424))) (node (node (node (lf 10805715085) (lf 125358553464916) (lf 10805715085) (lf 10805715085)) (lf 17248559295) (lf 15772475619) (lf 3211559)) (node (lf 10805813397) (lf 1925327) (lf 893035) (lf 3490139)) (node (lf 10847144907794660253702) (lf 1531274456545656852) (lf 1007667) (lf 3408255)) (node (lf 1515669) (lf 1810525) (lf 1153061709118554302) (lf 17046683688)))) (node (node (node (node (lf 319495) (lf 123158187999296) (lf 319495) (lf 319495)) (lf 16711688377) (lf 69825498701911) (lf 3227907)) (node (node (lf 1286293) (lf 131956831289446) (lf 1286293) (lf 1286293)) (lf 125908377215173) (lf 61029808136231) (lf 3309887)) (node (lf 14966841503) (lf 1695823) (lf 69826438324327) (lf 3539301)) (node (lf 7315267627) (lf 972895731106496662) (lf 3080313) (lf 10470227992))) (node (node (node (lf 1207006482650996740) (lf 13422420040) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12886425756) (lf 9371954918371161129118) (lf 3326221)) (node (lf 1761431) (lf 40136939708425) (lf 136904835916005) (lf 3408201)) (node (lf 123705863954585) (lf 62128917192721) (lf 62129856946257) (lf 3375473)) (node (lf 91277957943850287122169894) (lf 136903762026697) (lf 17114816731) (lf 1277992))) (node (node (node (lf 1433759) (lf 15301640271) (lf 1433759) (lf 1433759)) (lf 17114325179) (lf 9445746397716005191840) (lf 3473689)) (node (lf 7969822190145161576584) (lf 7969930299079227113608) (lf 16040960235) (lf 3375445)) (node (lf 2751766563) (lf 14698586323) (lf 9445818464107210014928) (lf 3539321)) (node (lf 7583703081) (lf 6376087635) (lf 14093884496544365527102) (lf 12885426216))) (node (node (node (lf 14026940553) (lf 139652204838996) (lf 14026940553) (lf 14026940553)) (lf 581699) (lf 1603340847750594628) (lf 3375401)) (node (lf 2214846491) (lf 5436448837) (lf 925805) (lf 3211615)) (node (lf 26940786663461) (lf 990910679573217428) (lf 13651140118577370775602) (lf 3539327)) (node (lf 12819308695) (lf 53332555767885) (lf 141304358969585) (lf 12482895930))))) (node (node (node (node (node (lf 1161964990027055108) (lf 125356808634426) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12752191638) (lf 123709890978005) (lf 141304358772929)) (node (node (lf 1237141) (lf 136353804124246) (lf 1237141) (lf 1237141)) (lf 55530505183301) (lf 128108474425509) (lf 3375405)) (node (lf 4228112411) (lf 7315628109) (lf 132507057873125) (lf 3408225)) (node (lf 10920688686960707141640) (lf 12618104422856248672326) (lf 8523817079) (lf 12885426183))) (node (node (node (lf 22541666230281) (lf 139650862661696) (lf 22541666230281) (lf 22541666230281)) (lf 11585104751532957909018) (lf 69825364418591) (lf 3350935)) (node (node (lf 14295441557) (lf 139654620758136) (lf 14295441557) (lf 14295441557)) (lf 125358554316997) (lf 131407277777063) (lf 3473729)) (node (lf 35736342700049) (lf 1712335) (lf 110621361574202983892762670) (lf 3506535)) (node (lf 1351139264657915916) (lf 136903762043093) (lf 140754200232120) (lf 109961363914776))) (node (node (node (lf 253969) (lf 125357748158536) (lf 253969) (lf 253969)) (lf 69823350956079) (lf 1585320401457348688) (lf 3293455)) (node (lf 18143619751945) (lf 1477224663142137864) (lf 136905372803301) (lf 3162443)) (node (lf 106113677893777) (lf 132506252353741) (lf 13577312605488510795824) (lf 3506545)) (node (lf 12819226791) (lf 136904298930329) (lf 208915397443676) (lf 1278031))) (node (node (node (lf 1140957193) (lf 16107823216) (lf 1140957193) (lf 1140957193)) (lf 35738356162593) (lf 6913040483) (lf 3277083)) (node (lf 12550643867) (lf 745551) (lf 16040943787) (lf 3539285)) (node (lf 55528088969221) (lf 1744981) (lf 9445818463007429755056) (lf 3416479)) (node (lf 62125695639569) (lf 16846135515) (lf 141304358887615) (lf 14227767336)))) (node (node (node (node (lf 1409392645) (lf 139650460008506) (lf 1409392645) (lf 1409392645)) (lf 1581241) (lf 123709890928797) (lf 141303419248833)) (node (node (lf 115459056910484) (lf 131956428636256) (lf 115459056910484) (lf 115459056910484)) (lf 55531042086981) (lf 128108474179749) (lf 3522861)) (node (lf 6375858207) (lf 15906513101) (lf 1957999) (lf 3514795)) (node (lf 3959808043) (lf 12618104422856248573974) (lf 8523800663) (lf 14227767303))) (node (node (node (lf 79791760533807327459983364) (lf 14362001475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819325083) (lf 140202833862875) (lf 3514795)) (node (lf 1252017190694215686) (lf 98531217821735768159698950) (lf 131407143297191) (lf 3178821)) (node (lf 10625612834976808763408) (lf 1712209) (lf 132507192058031) (lf 3539307)) (node (lf 4228259887) (lf 123709622509721) (lf 1040507) (lf 117657945423896))) (node (node (node (lf 385031) (lf 139651399532616) (lf 385031) (lf 385031)) (lf 11732417495893935505438) (lf 1585320401323032608) (lf 3211543)) (node (lf 1261025489527668744) (lf 128106595147913) (lf 1080992019110461640) (lf 3293515)) (node (lf 123708011454617) (lf 132506252353681) (lf 141303419363565) (lf 3252619)) (node (lf 3288719401) (lf 9150562459341049888920) (lf 25502253148) (lf 15033663584))) (node (node (node (lf 3288604689) (lf 17047347326) (lf 3288604689) (lf 3288604689)) (lf 1441187619047604256) (lf 6913024035) (lf 3277089)) (node (lf 10805813403) (lf 1794253) (lf 7584194667) (lf 3473751)) (node (lf 56627600613411) (lf 1531274456545771588) (lf 974899) (lf 3539325)) (node (lf 105564995960976) (lf 14698569883) (lf 140204578693311) (lf 15435874344)))) (node (node (node (node (lf 4630814725) (lf 13893107776) (lf 4630814725) (lf 4630814725)) (lf 16711688377) (lf 1826911) (lf 3162371)) (node (node (lf 151738241949700) (lf 131956697071716) (lf 151738241949700) (lf 151738241949700)) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3522875)) (node (lf 12819095707) (lf 15906611405) (lf 69826572574823) (lf 3424613)) (node (lf 58827831861283) (lf 118211661586583) (lf 25233924214) (lf 16107044871))) (node (node (node (lf 13422952585) (lf 16107044931) (lf 13422952585) (lf 13422952585)) (lf 1581243) (lf 140202699612375) (lf 3178765)) (node (lf 10671562903) (lf 126458200178887) (lf 1071984270166769830) (lf 3227975)) (node (lf 106113677910173) (lf 62128917192777) (lf 8855513644349823500462) (lf 3285391)) (node (lf 4228243495) (lf 123709622493385) (lf 8523833403) (lf 131951596797976))) (node (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 12953575583) (lf 141302345441441) (lf 3375385)) (node (lf 6789122479188201341064) (lf 119311039013001) (lf 7315742763) (lf 3244369)) (node (lf 6644129827) (lf 6107619411) (lf 141303419347177) (lf 3449251)) (node (lf 62126769446959) (lf 6376104027) (lf 14093884496544902529118) (lf 16644276344))) (node (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (lf 17248559281) (lf 128658297356515) (lf 3227943)) (node (lf 14832378013) (lf 1925339) (lf 7584194661) (lf 3195229)) (node (lf 10847144907794593103878) (lf 119311307530437) (lf 811091) (lf 3441023)) (node (lf 1351829) (lf 53332555817045) (lf 1153061709118423230) (lf 105565599039546)))) (node (node (node (node (lf 581639) (lf 125357211287616) (lf 581639) (lf 581639)) (lf 16711622809) (lf 53332690001951) (lf 3252619)) (node (node (lf 14295474325) (lf 136354877866086) (lf 14295474325) (lf 14295474325)) (lf 125908377247941) (lf 13208400242012121219142) (lf 3350935)) (node (lf 1318945) (lf 663631) (lf 69826438291503) (lf 3359079)) (node (lf 7315267621) (lf 999917878962077846) (lf 141303956185305) (lf 10200875032))) (node (node (node (lf 112710479126669) (lf 13893173320) (lf 112710479126669) (lf 112710479126669)) (lf 1564735) (lf 1843297) (lf 3162383)) (node (lf 14429708439) (lf 44535120437257) (lf 128108608659657) (lf 3424585)) (node (lf 123708011454623) (lf 101553310987325458780586000) (lf 62129856946225) (lf 3408241)) (node (lf 11879702695) (lf 119311307448473) (lf 17114816699) (lf 12483526714))) (node (node (node (lf 1695903) (lf 15302516836) (lf 1695903) (lf 1695903)) (lf 17114325167) (lf 9445746397716005126304) (lf 3490073)) (node (lf 7969822190145161560200) (lf 8560226109437932765320) (lf 15906726115) (lf 3391829)) (node (lf 55528088969251) (lf 1745107) (lf 9445818464107210014896) (lf 3187075)) (node (lf 4362477585) (lf 8255168603) (lf 14093884494345342271550) (lf 548904))) (node (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (lf 680003) (lf 1603340847750594596) (lf 3408169)) (node (lf 2214846487) (lf 6241787981) (lf 7315693645) (lf 3277151)) (node (lf 22542605918217) (lf 972894631594852500) (lf 2056419) (lf 10200743943)) (node (lf 12416508055) (lf 6510321749) (lf 141304358969569) (lf 13893058618))))) (node (node (node (node (node (lf 872488965) (lf 126456320278586) (lf 872488965) (lf 872488965)) (lf 12349390998) (lf 123709890977949) (lf 141303956250849)) (node (node (lf 1269911) (lf 139652339056726) (lf 1269911) (lf 1269911)) (lf 55531042054213) (lf 130307497681061) (lf 3391789)) (node (lf 6375596059) (lf 7315496973) (lf 132507057823949) (lf 3440993)) (node (lf 1333088032240467976) (lf 12617996332616565440534) (lf 8121147495) (lf 548871))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 11585104751532957843482) (lf 105784551419033653416149022) (lf 3416479)) (node (lf 14295474325) (lf 1630279) (lf 128108608413863) (lf 3506497)) (node (lf 53328528744465) (lf 1695943) (lf 132507192090855) (lf 3539303)) (node (lf 1351139265060569100) (lf 119311441764505) (lf 136904768684216) (lf 10201194520))) (node (node (node (lf 385041) (lf 126457259802696) (lf 385041) (lf 385041)) (lf 69823350956063) (lf 1585320401457348640) (lf 3326223)) (node (lf 1261025489527685140) (lf 119310502125765) (lf 132506789388489) (lf 3195211)) (node (lf 123705863938193) (lf 123709085556881) (lf 13577312605488510795824) (lf 3539313)) (node (lf 16040452263) (lf 136903761928345) (lf 25502367852) (lf 1695900))) (node (node (node (lf 5435957261) (lf 16643981391) (lf 5435957261) (lf 5435957261)) (lf 1441187619047604256) (lf 7181475939) (lf 3326235)) (node (lf 14698127515) (lf 876623) (lf 9224444023324234498218) (lf 3359063)) (node (lf 6778298373) (lf 51132995624981) (lf 1007735) (lf 3441021)) (node (lf 62126769446929) (lf 14832853147) (lf 141304358756543) (lf 14362001448)))) (node (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (lf 1515673) (lf 123709890863261) (lf 1157564758855778496)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 55531042021381) (lf 130307497435301) (lf 3359023)) (node (lf 10805829783) (lf 14832738501) (lf 62129856929895) (lf 3539297)) (node (lf 3959775267) (lf 122610110881991) (lf 7986798679) (lf 14362001415))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16845889723) (lf 140202833862871) (lf 3547567)) (node (lf 1252047977422446598) (lf 127008023060679) (lf 1071984270166999238) (lf 3195205)) (node (lf 10625756950164884619280) (lf 53331750395977) (lf 140203907735727) (lf 3162479)) (node (lf 7449485359) (lf 136903762043081) (lf 1007723) (lf 123155503644696))) (node (node (node (lf 647199) (lf 14227767375) (lf 647199) (lf 647199)) (lf 11732696719070832476190) (lf 123710025179297) (lf 3227927)) (node (lf 119307817394327) (lf 119311039013061) (lf 1117020816129425608) (lf 3342667)) (node (lf 123708011454609) (lf 1728595) (lf 132507192107185) (lf 3375481)) (node (lf 4362477615) (lf 9150593986187843141784) (lf 2089087) (lf 15302099044))) (node (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (lf 1441187619047604256) (lf 15504023779) (lf 3326241)) (node (lf 10537361549) (lf 1925325) (lf 7315742821) (lf 3490135)) (node (lf 56628003282983) (lf 1531274456545771540) (lf 1007715) (lf 3359103)) (node (lf 3959840803) (lf 16846119067) (lf 140203773386943) (lf 16107044904)))) (node (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (lf 16711622809) (lf 53332690034775) (lf 3187075)) (node (node (lf 1253525) (lf 136354743648356) (lf 1253525) (lf 1253525)) (lf 117111747322053) (lf 1062975421309026468) (lf 3211583)) (node (lf 12819095703) (lf 15906480269) (lf 62129856897071) (lf 3457381)) (node (lf 12483674283) (lf 999917878962176198) (lf 25233924214) (lf 16643981319))) (node (node (node (lf 13423018121) (lf 16643981379) (lf 13423018121) (lf 13423018121)) (lf 1532061) (lf 140202699579551) (lf 3195149)) (node (lf 14429659287) (lf 1646665) (lf 1071983720075411622) (lf 3342663)) (node (lf 123705863954589) (lf 53331750363153) (lf 9372026984762365821102) (lf 3309935)) (node (lf 7449468967) (lf 136904298930389) (lf 8255266875) (lf 136349643374616))) (node (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 17114341567) (lf 9445746397716005191888) (lf 3408153)) (node (lf 7969822190145161576596) (lf 128107668906121) (lf 7449960491) (lf 3195219)) (node (lf 87650737709102135901454371) (lf 12470404365078758056002) (lf 141303419314385) (lf 3473785)) (node (lf 4362477609) (lf 6241869907) (lf 14093884496544902529086) (lf 17046929534))) (node (node (node (lf 10805715081) (lf 131955623329876) (lf 10805715081) (lf 10805715081)) (lf 9445602264933327044768) (lf 1876069) (lf 3309863)) (node (lf 14832345237) (lf 128657491869900) (lf 7584194661) (lf 3244381)) (node (lf 15503581351) (lf 119311307415701) (lf 811059) (lf 3473791)) (node (lf 12349374612) (lf 6510321755) (lf 1153061708313116862) (lf 12482797626)))) (node (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 136902151184537) (lf 69825498701855) (lf 3260675)) (node (node (lf 1745045) (lf 139653412798566) (lf 1745045) (lf 1745045)) (lf 116561924391109) (lf 13208400242012121219110) (lf 3375425)) (node (lf 35736342749209) (lf 647239) (lf 110620845065368920025317422) (lf 3408231)) (node (lf 1351106279309082636) (lf 999917328870719638) (lf 141303956185273) (lf 102264782405656))) (node (node (node (lf 13691388045) (lf 116561655005256) (lf 13691388045) (lf 13691388045)) (lf 35738356244527) (lf 53332690051153) (lf 3211535)) (node (lf 1253401) (lf 1477224663142154308) (lf 136905372803303) (lf 3457353)) (node (lf 88521223381137) (lf 101553901283135817486237712) (lf 62129722499121) (lf 3441009)) (node (lf 12819243183) (lf 136903762026649) (lf 16846250171) (lf 12886179904))) (node (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 17114325151) (lf 9445746397715736690848) (lf 3522841)) (node (lf 1269787) (lf 8560262138234951729288) (lf 16846266603) (lf 3424597)) (node (lf 6778298403) (lf 14698602707) (lf 8892402629997261095088) (lf 3219847)) (node (lf 7583834161) (lf 104576584825608357357961242) (lf 141304358985967) (lf 13422362664))) (node (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 811075) (lf 1603336999258325028) (lf 3424553)) (node (lf 4228128799) (lf 6241755205) (lf 893029) (lf 3318163)) (node (lf 26940786647049) (lf 990909030104334484) (lf 2056403) (lf 1277959)) (node (lf 12819161239) (lf 6510321741) (lf 141304358969537) (lf 116560715481146))))) (node (node (node (node (node (lf 1409359877) (lf 131953878499386) (lf 1409359877) (lf 1409359877)) (lf 104465954029718) (lf 121510733455517) (lf 141303956250817)) (node (node (lf 1728663) (lf 125359358771296) (lf 1728663) (lf 1728663)) (lf 46734143692805) (lf 125909316706469) (lf 3440941)) (node (lf 4228112407) (lf 14027432133) (lf 131957302051020) (lf 3473761)) (node (lf 1333091880732508168) (lf 12618104422856248672278) (lf 8121147479) (lf 13422362631))) (node (node (node (lf 40134926016521) (lf 1695811) (lf 40134926016521) (lf 40134926016521)) (lf 11585104749883086422042) (lf 105785658228184424664121374) (lf 3449251)) (node (lf 1237015) (lf 56630687899719) (lf 131407143526567) (lf 3522881)) (node (lf 53330676293657) (lf 1827023) (lf 140203907735787) (lf 3359083)) (node (lf 1433647) (lf 123709622509769) (lf 1153058409375531192) (lf 13892780056))) (node (node (node (lf 647185) (lf 131954818023496) (lf 647185) (lf 647185)) (lf 69823216705583) (lf 12986944728738600452128) (lf 3178773)) (node (lf 1261021641035644936) (lf 128107668906183) (lf 136904835899593) (lf 3244363)) (node (lf 106113677861009) (lf 132506252353737) (lf 1657386792661942320) (lf 3359091)) (node (lf 16040583343) (lf 9150593986187843240136) (lf 25502367836) (lf 14228357204))) (node (node (node (lf 2214731785) (lf 16644694136) (lf 2214731785) (lf 2214731785)) (lf 175926223028272) (lf 6778806307) (lf 3178785)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 1941613) (lf 3408215)) (node (lf 1867941) (lf 46734814781461) (lf 974947) (lf 3473789)) (node (lf 132504104607919) (lf 14967070931) (lf 140204578824415) (lf 15033172008)))) (node (node (node (node (lf 4630618117) (lf 109964048269376) (lf 4630618117) (lf 4630618117)) (lf 2039993) (lf 121510330736797) (lf 1157564758318907584)) (node (node (lf 46730922074117) (lf 139653010145376) (lf 46730922074117) (lf 46730922074117)) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3359035)) (node (lf 12819112095) (lf 15906480325) (lf 69826572574827) (lf 3375461)) (node (lf 7181000739) (lf 122610110881943) (lf 2039929) (lf 15033171975))) (node (node (node (lf 110511187435657) (lf 15301640259) (lf 110511187435657) (lf 110511187435657)) (lf 16845856923) (lf 123710025162911) (lf 3178761)) (node (lf 1253527) (lf 117661570236615) (lf 1071984270166999206) (lf 3227973)) (node (lf 10625756967207516225552) (lf 62127843418185) (lf 140203773485287) (lf 3211631)) (node (lf 4228243499) (lf 119311441666201) (lf 1007707) (lf 125354526933016))) (node (node (node (lf 647215) (lf 14228774996) (lf 647215) (lf 647215)) (lf 12953575611) (lf 123710025113761) (lf 3277079)) (node (lf 119307280507017) (lf 128107668906181) (lf 1925227) (lf 3178833)) (node (lf 2617548835) (lf 5839167571) (lf 132507192074449) (lf 3408249)) (node (lf 35737416622121) (lf 9150593986187708924056) (lf 69826975096895) (lf 15436316774))) (node (node (node (lf 5436219409) (lf 123159530176596) (lf 5436219409) (lf 5436219409)) (lf 175926222913568) (lf 15772459235) (lf 3359011)) (node (lf 14832345243) (lf 1794255) (lf 7315742821) (lf 3539287)) (node (lf 10846892702916925472774) (lf 1531270608053633044) (lf 1007699) (lf 3383707)) (node (lf 1515685) (lf 9224371956933029675162) (lf 1153061709118554334) (lf 16643981352)))) (node (node (node (node (lf 188423) (lf 117660629778496) (lf 188423) (lf 188423)) (lf 12953526425) (lf 69825498701915) (lf 3195139)) (node (node (lf 14295441557) (lf 139653278580836) (lf 14295441557) (lf 14295441557)) (lf 125907840344261) (lf 1892455) (lf 3277119)) (node (lf 14966579351) (lf 8707854109071898083468) (lf 69826572574767) (lf 3506533)) (node (lf 15704899755) (lf 999917878962176150) (lf 25233924214) (lf 17046683655))) (node (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (lf 1581213) (lf 8265145767599913156766) (lf 3244301)) (node (lf 1302679) (lf 44535120453701) (lf 132506789404901) (lf 3375433)) (node (lf 106113677910169) (lf 62127843385361) (lf 1974385) (lf 3342703)) (node (lf 7449600047) (lf 123709622493337) (lf 17114816747) (lf 139648178307096))) (node (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 140200686117039) (lf 8302034753247350751392) (lf 3424537)) (node (lf 7969822186296669536392) (lf 8560262142083443769540) (lf 109412288176133265261609002) (lf 3293523)) (node (lf 1351717) (lf 14430150867) (lf 141303419314353) (lf 3506553)) (node (lf 3288670225) (lf 8255152219) (lf 14093884496544902398014) (lf 12482723880))) (node (node (node (lf 11879456905) (lf 136353669906516) (lf 11879456905) (lf 11879456905)) (lf 565315) (lf 59930162274341) (lf 3326247)) (node (lf 8117288054694580748428) (lf 1679437) (lf 7584194637) (lf 3277149)) (node (lf 15436464295) (lf 990910679573217476) (lf 679987) (lf 3506559)) (node (lf 12819308711) (lf 6241869909) (lf 1148555359906676926) (lf 109963645616186)))) (node (node (node (node (lf 22541666164741) (lf 131954281152576) (lf 22541666164741) (lf 22541666164741)) (lf 1531963) (lf 69825364451415) (lf 3285391)) (node (node (lf 10537345173) (lf 136355548954736) (lf 10537345173) (lf 10537345173)) (lf 125358017413317) (lf 13208400238163494748198) (lf 3408193)) (node (lf 53328528793625) (lf 778319) (lf 110621361578709332567638062) (lf 3424615)) (node (lf 1351139265060618276) (lf 123709622509781) (lf 140754200363224) (lf 105563317338136))) (node (node (node (lf 13691486349) (lf 117661166649416) (lf 13691486349) (lf 13691486349)) (lf 35738356244511) (lf 53332690051105) (lf 3244303)) (node (lf 18143619768341) (lf 1477220814650114056) (lf 132506789404873) (lf 3490121)) (node (lf 106113677893785) (lf 101553901350691461298487312) (lf 1657386792662171728) (lf 3457393)) (node (lf 11745452199) (lf 136904298930377) (lf 16846119099) (lf 1278019))) (node (node (node (lf 113261375897744) (lf 15436734566) (lf 113261375897744) (lf 113261375897744)) (lf 9371810785588751483038) (lf 9445746396616225063072) (lf 3195163)) (node (lf 155037179559963) (lf 8560262142083443769480) (lf 16040943843) (lf 3473749)) (node (lf 2751766533) (lf 1761491) (lf 9445818464107209818288) (lf 3375485)) (node (lf 35737416572945) (lf 14967087323) (lf 141304358985951) (lf 647208))) (node (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 1613893) (lf 13134568224772871192612) (lf 3457321)) (node (lf 6375612447) (lf 7315497029) (lf 7315693645) (lf 3342687)) (node (lf 10920688686960707141640) (lf 990910679573102740) (lf 1859795) (lf 327687)) (node (lf 104465954029718) (lf 6241820749) (lf 141304358904033) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa452c29906ed 0x1fdc40187fd050a 0x51409a805e914f 0x22ae3b1874e9153) (w 0x22be2c988ad8ec2 0x16c42e248b18b8a 0x18643a586c69167 0x1b6a45ac00305ce)) (q (w 0x18b435348b78ec6 0x22ee10785a09173 0x1c5245ec35d0739 0x186c30c48bf8e82) (w 0x18dc30dc0030c33 0x185c3ae863c8c6f 0x1a82460c00300a2 0x23163a888c38ea6))) (q (q (w 0x7d2463c59704d2 0x20c10248c982ce 0x23363b7871a9197 0x11cc2c048cf8e1e) (w 0x2346057820488e7 0xd2c22d48d3841a 0x235e1de85a291ab 0x1d8c3b048d9842a)) (q (w 0x171c46ec69f11b7 0x2386093826911bf 0x20fa315c62b0dc1 0x18b43ac48e38762) (w 0x144311864491cb 0x1242322c6b50c47 0x15442a6818102ae 0x1d1c2bc454d8392)))) (q (q (q (w 0x239e10d85a08d6b 0xde2474c14900bd 0x23b604b88eb86b6 0x171c3a3876f0ebd) (w 0xd5c1ca47478af2 0x103420282f491df 0x23ce3b7869c91e3 0x1ba247ac3590b01)) (q (w 0x23e63b988f78ea6 0x83c2d248fb870e 0x23fe1ad858091fb 0x1d32480c5130a81) (w 0x1d4c3a84903919a 0x1c7c3a98772920b 0x24263b7876c920f 0x2bc101490b8e1e))) (q (q (w 0x1c7e3a9871e921b 0x16023b6c8f30ed9 0x242439c48f3890e 0x24462a085d3121f) (w 0xe62489c8db0e75 0x1d8c381491586ae 0x111448cc761122f 0x86c1de85a49237)) (q (w 0x166c245837a923b 0x1c263858708923f 0x1682490c8dd04dd 0x130c2d049238972) (w 0x249e261859e924b 0x1b12494c40b06f1 0xb9c31e892b8eba 0x1454286892d80a2))))) (q (q (q (q (w 0x24c63b78738925f 0x1c02499c3a30b45 0x24de2e989359212 0x5da49cc09503e9) (w 0x814101893b8386 0x24fe25c859e927b 0x220a4a0c20f0b45 0x1fba4a1c3c5075e)) (q (w 0x17ec43b49458436 0x1c4a4a3c86f10f2 0xd6c04547138ea6 0x252e2bf83769293) (w 0x25361e283bb10ed 0x16924a7c8b70e9d 0x245c36d4951898e 0x254e04e8948922f))) (q (q (w 0x197a342c7630d09 0x23942c9465f8eba 0xf144a846a78d4e 0x25561a7836e91cb) (w 0x112c4abc6270e09 0x256e1e285a492b3 0x1cec4aec7630e21 0x25862a4848112bf)) (q (w 0x1a22455c8ab0e21 0xb7a344c7670e82 0x17a4b1c323064a 0x6f60de8965821e) (w 0x1b7a4b3c70b0ed1 0x17c24b4c7150e82 0x118c23e496b84aa 0x25be3a0876692db)))) (q (q (q (w 0x1a260d286890b89 0x171a4b8c56f0b8d 0x1a9c13749738b62 0x25de1ad837a92eb) (w 0x25e62d584fd0b89 0xe62462c8c504dd 0x16ec118497b855a 0x25fe314875492fb)) (q (w 0x14b402f49818b26 0x261612e82029307 0x35a4c3c46d091d 0x1c6a4c4c3bd0142) (w 0xfec225471b9262 0x262e484875e9263 0x167a4c6c5870b29 0x964101498f8992))) (q (q (w 0x264e20c85d69323 0x17ca4cac57d072d 0x1b141734997885a 0x266e4af85489333) (w 0x123a4cec5130a7d 0xfc41be499f8532 0x268e2b885c69343 0x1d9436ec7530db9)) (q (w 0x15ac2b885d6934b 0x269e2d982208ae3 0x17662ed85650bb1 0x17122edc34f070d) (w 0x118c23d49a98b56 0x144c20c85d89357 0x185436182e6935b 0x1b0c3ad86aa8c2b)))))) (q (q (q (q (q (w 0x160c2c946c38522 0x2c60588396935f 0x79e0f481e700bd 0x12b44d8c57b0be1) (w 0x11bc24749b384aa 0x2cc02f49b58a06 0x149423884ac936f 0x26ee04e837c9373)) (q (w 0x17a4dec29b06ed 0x17124dfc11100f6 0x1ccc34b49c1915a 0x14412689c38c82) (w 0x1b963b786e4938b 0x271e09389210b89 0x272626186070b41 0x272e23d856d0b89))) (q (q (w 0x8123b0c7110ec2 0xccc16049cd816a 0x4e609c88e8939f 0x1724474c56d08f5) (w 0x274e461865693a3 0x31c3ab870b0cb5 0x1b2232dc0290b32 0x1bdc30fc2e70c3e)) (q (w 0x1bde0af81888d93 0x168a4eac5850b2d 0x32a4ebc2150786 0x131c2cf49d98052) (w 0x27761d885a293b7 0xdc24efc0b50405 0xa144aa49e1850a 0x27960f0826e93c7)))) (q (q (q (w 0x279e23e857306dd 0x12024f4c1270189 0x118c23c49eb850a 0x27be1a7836a93db) (w 0x12044f8c95d0cf5 0x1b6c38889e693e7 0xdbc2b485908e23 0x27d62b3859693cf)) (q (w 0x1b7c314871508fa 0x1c44312874f13ce 0x1b1e36382e68c4b 0x812388c74f0b31) (w 0xccc22549e78172 0x27e6014818893ef 0x1662461c8c30cf9 0x12dc24848c5918a))) (q (q (w 0x27f60ea88c493f7 0x19f24ffc0af01a5 0x230c0c44a018ea6 0x6044c0867e9407) (w 0x27d64fa847a9303 0x19fc31487550b31 0x281e10c85a0940b 0x28262c888ab1355)) (q (w 0x18ea505c8b904d5 0x283602886cf0eb6 0x8ec507c1690401 0x19fa508c2670302) (w 0x8ec4ef4a138c52 0x285e1df85a2942b 0x6024bfc97f0cfd 0xefc4a04a05940a))))) (q (q (q (q (w 0x286e260859e9433 0x29c50ec20f0405 0x994064823b143f 0x189c31486a10cb2) (w 0x5840c4867d0cfe 0x18a631e80508c4f 0x197231ec1dd1189 0x2741bc462d8c5a)) (q (w 0x195e3a986568cbb 0x1c5233ec4f30b89 0x1c562e1867f92de 0x127a4b7c67f08f1) (w 0x244c2a44a21854e 0x168a512c5c51447 0x28a63048a278752 0x27b2515c9a506d9))) (q (q (w 0x5b44e249ed850a 0x9bc0c380fd0246 0x5a41024a2d84ce 0x28c62b7836c945f) (w 0x28ce26483bf0b4d 0x22d251ac3fb06d9 0x22d251bc46908d6 0x25643a84a398a1a)) (q (w 0x171a4acc3330b32 0x166251dca35134a 0x259251ec4f31382 0x259610282030386) (w 0x28fe20583b306fd 0x9ba3b0c7630ec1 0x822520c0c913a6 0x13243074a4382d2)))) (q (q (q (w 0xb9a522c5a50b46 0xd7421c46cd8d9a 0x1ba2523c3990736 0x1b9435b46e992ae) (w 0x292615e838312af 0x14a42564a4b854e 0x253e4a7836a949b 0x18c2527c2590be1)) (q (w 0x29c1c446318e96 0x1d443a9873c94a3 0x1abe3a586ae94a7 0xa52ac5730705) (w 0x175a309c75b0c26 0x10541c14a578b56 0x12fc2574a5986a6 0x2976271819694b7))) (q (q (w 0x171a52fc46d1499 0x16ac2c18a61915e 0x2996262848e94c7 0x1522533c46d0959) (w 0x13e44494a698666 0xd3c1c44a6b89fa 0x29be2b7836a94db 0x1d9436d8a718b8e)) (q (w 0x1d443a787530ec6 0x1b844b385ca8db7 0xca419185608dc3 0x259e45785ca8ea3) (w 0x17a539c6e50e99 0x1ee212ec25b04ba 0x15f42f74a7591e2 0x94c128805e94ef))))))) (q (q (q (q (q (q (w 0x8ec053820684a7 0xf841ef8394840f 0xc4c26c82f487c3 0xdb253cc5610ac6) (w 0xd9c23e4a7b869e 0x253c2ca43678ae6 0x26542f9494f869e 0x15824cac42d074e)) (q (w 0x1eea53ec4bf0a52 0x10643ff48f191e2 0x104253fc8011016 0x26c452644118626) (w 0x1ccc3204a818a52 0x270e4e180508c83 0x171a361c6c305cd 0x22b42e34a838b56))) (q (q (w 0xc9c191845c950b 0x2a2629785f0950f 0x2a2e31d875b0ccd 0xe0a095c0510256) (w 0x142546c443056e 0xa944e74a8b9516 0x2a461b3836a951f 0x2a4e211841f1259)) (q (w 0xc2618483130abd 0x16ac4d788ad0b85 0x2a5629385f0915b 0x171a54bc0b50735) (w 0x10b42fb4a2b9456 0x2a6e05d82029533 0x2a761e0834708ad 0x1474362875d0e5d)))) (q (q (q (w 0x1864330451d85ce 0x1ad230cc0df0006 0xe9c22a46618ede 0x2e410146b5868e) (w 0x2a7e45785c28d8b 0x1a3a0dec07b0379 0x1aa4349468f8ede 0x1d5445f84808d27)) (q (w 0x143c0f1892c9543 0xa551c53f0a92 0x24ac37c46178c2e 0x92a495c42505ce) (w 0x150408581e31386 0x17542a081d10ba6 0x270e2dd85f68497 0x1f2a320c64100a1))) (q (q (w 0xab42564aa58c16 0x2aa62168458954f 0x1272518ca310b8d 0x180413a4aab88c6) (w 0x70452e4aad84aa 0x10de19384368383 0x10e229ac3290a69 0xca42994439864e)) (q (w 0x26fe19389be8a67 0x270a519c6051465 0x5c05649c384b2 0xcfe18d833e815b) (w 0xaa219dc31b0675 0x6c15542a98036 0xae00a802a8557 0xa3a016c0150059))))) (q (q (q (q (w 0x9dc149428f84ee 0x109e18f84268527 0x10a2212c31f0849 0xc842914429863e) (w 0xa4613b82908a47 0x147a19ec31b0679 0x9ec1aa451f8642 0x5c600c817086ab)) (q (w 0x5ba055c0170155 0x640b9416f8032 0x1486190852082e7 0x29d2478c7fb11e1) (w 0x9f451b4a5d8fc2 0x1476190851c946f 0x29e2525c58d1495 0x152c29a4a758ea2))) (q (q (w 0xa53cc5e309b2 0x187400146218c42 0x187631f80508007 0x14231dc63b00a1) (w 0x19bc0aa40518c86 0x6e634681b882ab 0xd52173c6cb05cd 0x1b5c1aa463f8daa)) (q (w 0xf7637883dc86ab 0x135a321c72909ad 0x1c9c26b466f8e56 0x15e63a4857889af) (w 0x6e20aac76f02a9 0x1dbc26b41b98ede 0x1a363a086bc89af 0x1cfa35ec7410e41)))) (q (q (q (w 0x1d0432146cb8e82 0x1afe38586be8c87 0xf7236ac70b0dd9 0x1d8c34843dd8e16) (w 0x15e63b185788d23 0x1a2a35dc7530d75 0x1aa4340468b8d52 0x1aa63ad872c8d03)) (q (w 0x18d231dc75b0c75 0x1d7435646358eba 0x1b5e3ae86f28d5b 0x266230bc75d0c2d) (w 0x1d7431f46ed8eba 0x1ace3a586b28c7f 0x19ca326c74b0c99 0x1ccc00146738e96))) (q (q (w 0x14637e80508007 0xd52173c6fd05cd 0x1a6c31c43558dfa 0x194634d86508c73) (w 0x19b2332c69b0cc9 0x1a6c33b466d8d36 0x188634d86208cef 0xaaa154c2790551)) (q (w 0xc7415442ab84f2 0xaae18e82aa8553 0xaba158c3250561 0xc9415942af864a) (w 0x1a6e0e38a788567 0x1bc63f484f30fd9 0xdf2379c4670cc1 0x20237ec313061e)))))) (q (q (q (q (q (w 0x25f21a4c02f0692 0x11bc2c0470b84b2 0x1c9e2df83ee8e43 0x109403586230dfd) (w 0x99c2e380ff07a6 0x22e446d8a5704d2 0x1d343ac874f1212 0x13a449646ff8b56)) (q (w 0x17fc22f472983a6 0x15f41bc472b8696 0x1f7c3ed88c08e5b 0x1cfe29784ac8e67) (w 0x167a3a0c1610311 0xc3c14e4749897a 0x15223a5c4930922 0x1914155475383ba))) (q (q (w 0x7642a44645863a 0x1d7610c85a28eb7 0x273a3b1c1611355 0x754133476f8052) (w 0xb0c1b4844a92fb 0xda6014833313b2 0x12f42d04999824e 0x1aec384836894f3)) (q (w 0x2abe198892c86d3 0x17ba558c68d0cb1 0x13d44f54ab38af6 0x2ad640982f493d7) (w 0x55255bc90f0a91 0x24b255cc18d08d6 0x1dca55dc417083a 0x2afe4e78abd8d76)))) (q (q (q (w 0x1cf2560c463093d 0x1acc1544ac38d76 0x144c2ea4ac58c3a 0x13042d24ac78b12) (w 0x264a565c3ad1593 0xa9415e49938b16 0x142c24784ad04fe 0x1b2c2a4854709ce)) (q (w 0x1602566c46d0d1a 0x125c0bb4acf86be 0xcd41968aba95a3 0x99c3b68ac695a7) (w 0x2b5e2d9824115ab 0x76427a833312c1 0x174c47c838292c3 0x12c40e2853495b3))) (q (q (w 0x9044be4adb895a 0x25ee1af897a95bb 0x1a8435d86571331 0x25f24ccc6a50e12) (w 0x169256fc5d50eda 0x1f22570c4c7075a 0x20c4644ae38b16 0x11b425c849095cb)) (q (w 0x2ba60b0887c95cf 0x812575c5b31325 0x2e449e4aed9276 0x2ec21c839495df) (w 0x2bce05c8a1c95e3 0xda24afc95f0a81 0x1d1439e87430c5a 0x9b21b4c3330a8e))))) (q (q (q (q (w 0x2bd60f081271332 0x31a57bc1270f95 0x7d4102808d014e 0x6240c3815702d2) (w 0x2bee0b0847a95f3 0x2bf62d982411325 0x2bfe340862d15f1 0xbd2580c0290f81)) (q (w 0x257435c4b0390c6 0xcf430a86ce960b 0x90c122861c960f 0xa9428584ac9613) (w 0x2bc657883989617 0x31a55fcabf0ba5 0x822586c017002a 0x18ca587c169014e))) (q (q (w 0x67c01c81910c2a 0xa457c4b11834a 0x2c5620983869627 0x2c5e36680a90c45) (w 0x12ba58cc90f0a81 0x11ec0c0846102d2 0x2c762c588829637 0x244258fc32b062d)) (q (w 0x12ec24749118a26 0xa5c5324b21852e 0x2c8e12485d694cb 0x2c961a883f306d9) (w 0x802593c67302e5 0x8ec50e4b2984e2 0x2b261df8ac89657 0x9ba596c1610301)))) (q (q (q (w 0x26660f081271332 0x1db657e876d04d1 0x1912597c1d515fd 0x1af424d4645883a) (w 0x1f8417a4b318eea 0x91c28b85d49667 0xd9c3304b358b66 0x2b259bc15b08ce)) (q (w 0x174a327c6410c9e 0x4ba59cc321063e 0x3fc2eb4b3b9516 0x4245914b3d81fa) (w 0xf4c1b64b238b66 0x4240624b3f86a2 0x2c8c0624b41823a 0x99a591c5b3167a))) (q (q (w 0x9a25a1c1cf047a 0xdba5a2c11d047e 0x37a5a3c27b04ee 0x192e056864b0cbe) (w 0x2d261b682fd06dd 0x2d2e00f80130311 0x2d3618d831f0891 0x1aac0f686f30521)) (q (w 0x1bce36686150c42 0x16625a7c1e11189 0x2d4e3828b51920a 0x2d5617d82f906e1) (w 0x2d5e18d83210a8d 0x1a825acc12713f9 0x540644b5b96a2 0x2b40644b5d802e)))))))) (q (q (q (q (q (q (q (w 0xfce1f9844496bf 0x1b1a5b0c0290309 0x185c30d86290a22 0x1d6445c82668a23) (w 0x49c4624b638b26 0x8c09180ca96cb 0x290e11d8a4296cf 0x176a0adc15b08f5)) (q (w 0xd0c22d4b698b0e 0x2db60eb818896d7 0x2b725b7c84f05e9 0x49c1344b7196b6) (w 0x2836506833a96e7 0x82c5bac2550405 0x82c12a820096ef 0x148a5bdc16916f3))) (q (q (w 0x29c5bb4b7d8e5e 0x2e062c2849a96ff 0x67c0d0815f0071 0x2e1658781869707) (w 0x2c8a5c3c173030d 0x18b43a689090b06 0x53c0c34b898eb2 0x2e2e30d814f8312)) (q (w 0x2e3600f81630311 0x10b446a825d0be9 0x2e460f68660971f 0x67c0ce83050071) (w 0x1bda182c159031a 0x75413746f7803e 0x9ba5cac1271727 0x48c30e4b97824e)))) (q (q (q (w 0x2e6e37b861a9733 0x16025cec2550be9 0x1e444964b9f86ba 0x24b25d0c859105e) (w 0x17125d1cb0d168e 0x1d3c46d8ba589f2 0x16c45d4c599174f 0x56e233815a9757)) (q (w 0x2eb618d83210a7d 0x2ebe13d827706d5 0x2ec618d831f0885 0x2ece1ff84f70b85) (w 0x1f2a5dac0c3029d 0x4041114bb78132 0x15dc05681071773 0x1aac148836f12aa))) (q (q (w 0x2d1c36686150ca2 0x1b242004651803e 0x2eee01482be8d93 0x2ef62c182410ba9) (w 0x224c44385ff112d 0x2ef42ff8868977f 0x2f06190885510c2 0x77c5e1c12304dd)) (q (w 0x1e3c416892c978b 0x1e4c419892c978f 0x1e5c41b892c9793 0x1bfc13c83889797) (w 0x2f363a686e5125a 0x6c3c283891255 0x9a42eb80bf179a 0x17fc5e585830482))))) (q (q (q (q (w 0x2e8c1b28bc71792 0x13c45a28bc1178a 0x171c1fd830307ee 0x1b942d88b430b8a) (w 0x18b445c874d1212 0x1d3c46d88b70eb2 0xd3c37989549257 0x32c2eb801f084a)) (q (w 0x2e8c097824713b2 0x1d64316874d1212 0x2e242c1874f116e 0x1be4366866d0b32) (w 0xd441b542478dda 0x6240af86209713 0x32c0358bc1829e 0x18b434082470046))) (q (q (w 0x91e36685990eb2 0x89c110810301bd 0x18840f6866102a6 0x1994123808f06ca) (w 0x208c2c184f10d9a 0xc0c1fb88190bfe 0x1e0c2e285c707f6 0x24ac40f8811101a)) (q (w 0x236c3a6868f0b62 0x22ca0a9c5990e9e 0x91e2cc874f11b6 0xfec11b8aa50fa1) (w 0x1d3c46d81530b8e 0x17120a9c5b10b32 0x1d3c46d892b89e2 0x295a552c5b10b32)))) (q (q (q (w 0x17fc43c85830482 0x1b341fa83d310de 0x171c3118303154a 0x2d0c5a28bc50b8a) (w 0x20a43c585b1102a 0x22e43a68909109a 0x16643a788db0eb2 0x2f1e0af861a954b)) (q (w 0x2a945e4c2370f8d 0x54e5d5815310ea 0x24b2552c5b1174d 0x99c2688b3d03be) (w 0x160c1208bbd04d2 0x2a943d985ff0f6e 0xfec18183f70f5a 0x236c5a185c50b8e))) (q (q (w 0x1d643a789091172 0x1dec3d085b10e9a 0x2a962cc879f0f4a 0x115a5d3c2370f31) (w 0x2e43d54bab8826 0x1ea45d38aa4977b 0xa4148415382a6 0x6dc4964aa5829e)) (q (w 0x16b42d783ff023a 0x17142e5826f04ce 0x2f2e0f08541178a 0x22e43fc87f50f02) (w 0x1b2c3a788db0eb2 0x1fcc3ce85990eaa 0xfec2ff8800979b 0x201c4d485cb1016)))))) (q (q (q (q (q (w 0x16643a788db179a 0x99a5e6c1530ffa 0x9a25e7c1cf0486 0x2f3c496811d048a) (w 0x20042ff880b17a3 0x1fd43c083fb07ee 0x20025e9cbc50ff2 0x298c40585ff172a)) (q (w 0xc0c2788bd297ab 0x201c5ea84f9100e 0x22e43f98bcd09f2 0x1e743fe85990eb2) (w 0x180c4004bcd82a6 0x26a42e5880b07f6 0x13e42cc874f11b6 0x202c1fd8a6297a7))) (q (q (w 0x201c30586011002 0x54c3fe8bcd17a6 0x2f360f6822682a7 0x2f4e3be87bf1259) (w 0x9fc26282bd1071 0x2e0224ac4950922 0x9e413e81730a3e 0x14449686750e6a)) (q (w 0x30c0a781870032 0x2e0442e427d9746 0xc8418e846108da 0xc7418d849490bb) (w 0x7bc5078180892b 0x218442e849502ae 0x2e84137823b04fa 0x2d140ea8b7112fa)))) (q (q (q (w 0x1d344668bc51686 0x1d6431686811172 0x1d5c35f874f116e 0x2764328427d8b32) (w 0x186a24ac0cb018a 0x72c24a808f060a 0x18e43638623025e 0x1882328c6cd0cda)) (q (w 0x31c112801f031a 0x125407d80fd01f2 0x40c110466d8d9a 0x186c0f6818d044e) (w 0x40e363866d011e 0x194401181d71781 0x20343c186cd0206 0x13f4278827d1022))) (q (q (w 0x16c41fd83f707fe 0x1a04345874d0d1e 0x1d3c45b87590c5a 0x91c27c84e70b32) (w 0x149c2db85ee844f 0x16c411385c684fb 0x89e2cc874f11b6 0x2762336c573093d)) (q (w 0x11e242ec65b01f6 0x6b428e4b8188ca 0x4bc42e829097ab 0x185424a86690d56) (w 0x31a42ecb470dda 0x217400f812f01f6 0x2d1c3768669092a 0x3e607c822281f7))))) (q (q (q (q (w 0xdbc097857701fa 0x1bb424a80fb0cd2 0x4bc5ae40fb968e 0x13f4123412f8092) (w 0x53c5e3818890bb 0x125407d806b0046 0x1a043a6868f0d8e 0x2d1c3ac862d161a)) (q (w 0x3ee2cc874f116e 0x3ec24ac2370f85 0xfec1fb83ff09e2 0x217412382610b62) (w 0x1d3c46d85b10b8e 0x40c32840fb8b32 0x40e3768669025e 0x10401181d71715))) (q (q (w 0x1efa020c6c70206 0x12540204103846e 0xfdc1ff84f10206 0x1d3434785b107f6) (w 0x1d6431686810d16 0x16643a78261116e 0x217407d85c7011e 0x1d3c46d8227048e)) (q (w 0x1d92020c5b10b32 0x119c2bc40fb96a2 0xc1430b410383da 0x1a2c41481d50dee) (w 0x18ec31986290d02 0x1e2c4268bc51686 0x16643ac88b9168a 0x1045e48041102a)))) (q (q (q (w 0x8fc07c82688083 0x2e3c05d898281f3 0x8240538b690f56 0x1edc21381690f4e) (w 0x19c11d8241030e 0x1840ef826f04ce 0x1eb45a1877b125a 0x1e943d086ed0df2)) (q (w 0x4bc11f897c825f 0x1b9427c87b309e2 0x1d6434088b90e9a 0xffc1fb83fb0b8a) (w 0x16643a788db0b8e 0x2e9c3d4879f0b62 0x2bea020c1530082 0x2f145e8412f88ca))) (q (q (w 0x75e0ac862082a7 0x47449681b30302 0x231413386f70d9a 0xfdc1ff81d509e2) (w 0x1fd43c085c70b8a 0x1d3c46d86810ff2 0x1d6445c87f3178a 0x1043ce87fd0b32)) (q (w 0x24b40d781a0844f 0x99c37b811d0072 0x2312123c1d5118a 0x91a182c1d5176a) (w 0x172c1ff86150c66 0x1a2c3fc87f50f02 0x2f143a788db0d02 0x91e2cc87591172))))))) (q (q (q (q (q (q (w 0x4436683050c41 0x170436d836d05fe 0x15bc2d685af048e 0x1fd43c087f3044e) (w 0x22dc3ac86810ff2 0x1e743fe85990e9e 0x8dc3dd42278082 0x1060208227048f)) (q (w 0x2982113c1d5138d 0x1b741b5430587f6 0xfdc36644678eca 0x1256311850109e2) (w 0x15e62d881e1138d 0x49c0f089210b8d 0xfec47045c18b62 0xdac1fb88b48ca3))) (q (q (w 0x9e419781630ae6 0x2e0423c8bad0036 0xafc161815b0902 0x1aec36e87130d96) (w 0xa142e287650ece 0x127242ec02909e6 0x144c2c4854102f2 0xb0c35d876482f3)) (q (w 0x23861fd83330b86 0x19124c1c5fd0b41 0x110c0e881e30a26 0x1c244e785490a7e) (w 0x1d9c3b486bb0d96 0x191619985c30eca 0x28d41c380bf0889 0xfec1a7858b0832)))) (q (q (q (w 0xa414288e0961b 0xfec2e048e189e6 0xce4198892e8b83 0x24c2497c5490a82) (w 0x7d2498c339024a 0x2e44bd4b47841e 0x24de49b844292f7 0x23f2514c2131451)) (q (w 0x2e2e2638b81877e 0x2e3e27c81d91449 0x116c37284130705 0x2e3c2e2832b0ebe) (w 0xea45544ba789f2 0x119c2e34aa98bf6 0x1b325dac35107ee 0x88c26980df0cca))) (q (q (w 0xefc22f44d38442 0xdaa5e3c605068e 0xa145e8c4790ae6 0x2f6627e8afa97af) (w 0x1b3459b81630c41 0x13b42bb856906ce 0x2f5c5da836b09f6 0x1b743af828513c2)) (q (w 0xfec2e387650e26 0x5a40ab817e86cf 0x2cde0468205168e 0x83c06480cb014e) (w 0xe0c58585d297af 0x2c2e2c586e51212 0xe2a2bcc4f30af1 0x104c0b6850d162e))))) (q (q (q (q (w 0x1b94466849f0936 0x1d7c2b9835308b6 0x2e9c195832f066e 0xa9c27c8b8f0b8a) (w 0x244c29f4b178b1a 0x10642e94ba78b8a 0x2a3c2564bdb8b16 0x2e9c3b2850b0d76)) (q (w 0x1712547c3330b8a 0x13f45eec8bf0ece 0x142c24d4bdf97b2 0x200c27985ca97c3) (w 0x1fdc34f84c711b6 0xfec0f0899904de 0x2f963fe8be3824e 0x130436589011009))) (q (q (w 0x21744d487f70ece 0x2eaa480c5ab09e6 0x1de42a385d30656 0x144c2c48aff0e8a) (w 0x12e43fb88050052 0x16ac4808803098e 0x166c2ce85fb1016 0x1cec5e5490183c2)) (q (w 0x22fc4ae88b90ece 0xa142b684790e32 0x13cc50c87f710ba 0x24043fc87f50f02) (w 0x289c58b87fe90bb 0x1fe43fa8781041e 0x2a40b585109433 0x126c1438281066e)))) (q (q (q (w 0xafc1608a6d093e 0xa436086ef0e4a 0x1a045164511854e 0x2aa43ff85111172) (w 0x15b42d585af1016 0x20140148a190aca 0x200c26384b90fee 0x1fe43fa878110ba)) (q (w 0x1502288c90103c2 0x21764d487259226 0x1ff45f285111001 0x1b2c0bc847a8a23) (w 0x1d9c466871302f3 0x118c2e1875f0eca 0x1304401880509e6 0x1912480c5ab098e))) (q (q (w 0x162449b841909f2 0x200c25c88050a26 0x1fdc01488e10666 0x20042d583fb1202) (w 0x1e042fe86091016 0x174c487853e9203 0x28b649085ca9433 0xa64249857f06f5)) (q (w 0x230605488c09553 0x186c36384210c39 0xd4c45a4b178716 0x2f9610682049757) (w 0x26da097c4ef025d 0x94c100820302ea 0x9440bb44ef8422 0x28724dbca1d040a)))))) (q (q (q (q (q (w 0x5ac51c4aed95da 0x28e651b849f0936 0x167c25e84c90561 0x6fc0cb4be78c0a) (w 0x70c0e285f0837f 0x2fae1d188ee97d3 0x1a8a5f6c8dd0b89 0x46c5054bef8d96)) (q (w 0x1e742e580d90ed6 0x7841fd8be309e6 0x1f5c40088071006 0x4841344a0b8ffa) (w 0x2fc61dd837a97c7 0x1a8432b8a0117ad 0x280e501826e97e7 0x17ba5fac8c3030d))) (q (q (w 0xc3414f4be197c2 0x2fbc1374bf786f2 0x2fee0f089f897f3 0x2d1a5fec68d0e0d) (w 0x55c5a34bff82ce 0x24ee49d8a1c9803 0x1c8a601c0af17ca 0xefc2cf4c058daa)) (q (w 0x301e1da85a28b3f 0x229a604c4c31175 0x27e2605c34f06c6 0x25a41b54c0d8d02) (w 0xe0c45b86e692d3 0x2f6a607c34f06da 0x1dcc1c18c118ade 0x126c391871f0daa)))) (q (q (q (w 0xafc0bd849e9827 0x257434686bd08fa 0x126a0bdc6e70dd6 0x49c13646eb8e36) (w 0x18b43408bd68e37 0xccc01485490e8a 0x273a60ac12703c2 0xa42a381870932)) (q (w 0x12e43fb88050666 0x12644024c17898e 0x151c5668187139e 0x286a60cc3330052) (w 0xccc2a34a1b8772 0x307637585469837 0x5ea60fc2a70935 0x233424d417b88c6))) (q (q (w 0x308e2b9847e9843 0xa40ea86271005 0xee43eb84c30fee 0x200409385a30b42) (w 0x2abe19c8aae8c4f 0x1602612c1e10fad 0x15cc24d4c2788e2 0x1b5435e83831853)) (q (w 0x26b415387770eea 0x144c40087ff14fe 0xd5c1bb4c2b9016 0x30be094826e985b) (w 0xaf2618c0b50ffd 0x30942a34c3397fa 0x126c46686b6986b 0xd3c1c14c37857a))))) (q (q (q (q (w 0x30ee4f287d69873 0x123a48bc91706d5 0x18cc01c4c3d84fe 0xa7424746338c76) (w 0x29c47d85d8987f 0x176610082050476 0xe6c52381191535 0x2b1c2b6849a8233)) (q (w 0x291e199844891f7 0x14a42ff89b10969 0x36409f87ba9363 0x17f408c82b10596) (w 0x84c3fd875d1452 0x2af45ed413f8762 0xccc28985ab0582 0x17f400e88011016))) (q (q (w 0x84c3ae80d90c12 0x28e43eb4a29854e 0x28d41b582810022 0x1b9446688b714b2) (w 0x1fd43fc86b70d72 0x1fdc153858d0f02 0x28e63fe83fb069e 0x2346078b7514fd)) (q (w 0x28e4160801d01a6 0x20043fe833307f6 0x84c51483c3077a 0x1ffc3fb82a70b1a) (w 0x2592514c497027e 0x84c3fd8a29028e 0x257435e81789453 0x16ac2e987710eea)))) (q (q (q (w 0x17f44058a7f0a26 0x1d7423184f30c12 0x131c1e287d71006 0x4fc3ff858d1452) (w 0x16ac1254179892e 0x2c542f9475d8a26 0x17f42d14a29869e 0x1cf43ae880b1537)) (q (w 0x2f6438787131212 0xf143c087f90fe6 0x200c27984630fae 0x1d7610a858d098e) (w 0xe1c497810704d5 0x10f41eb84410ade 0x1a843b285cb0b8a 0x16343c087f50ff2))) (q (q (w 0x1c3c38986e50a92 0x2af60f0846317b2 0x202c58ac51310b9 0x7841078a170bf6) (w 0x167e264859e981f 0x31060ab809d168d 0xb7a621cae71005 0x169415982150062)) (q (w 0x109426383bf0702 0x18419b86f90fee 0xcac1e9892d0dda 0x151c2e98243048a) (w 0x20142c48513158e 0x13cc21d880315ce 0x171c273830309d2 0x17342d589a90c1e))))))))) (q (q (q (q (q (q (q (q (w 0x14dc3c087f50ff2 0x1a7448487f303c2 0x1a8c365869f11b6 0x1f5c0f08c1695cf) (w 0x1b2c35086bb1402 0x2545a34c178d46 0x2f6c47c838a988b 0x2d43ff8a7f054e)) (q (w 0x202c2c48513014e 0x23e621d85fd02f2 0x2712623c11b01b1 0x2d2a624c4190836) (w 0x32c32c8a1303aa 0x1fe409388c10022 0xaec19a87810fea 0x2f9232cc16b02da))) (q (q (w 0x1e740538b4b82d2 0x202410782049897 0xafc35f87570b2e 0x29c62580290cb2) (w 0x19660b482a70b1a 0x235c45d84c3114d 0x312e33f85ca914f 0x31365a3815708f6)) (q (w 0x2a7e2b3856d153d 0x174a4adc21b12b5 0x118c2898bd91216 0x313e1f885c69217) (w 0x2792507ca0f030d 0x2e448a4c51824e 0x5e43ae8c3098a7 0x5e63f984c1100a)))) (q (q (q (w 0x1d7610185e5072d 0x1d722f2c5e50405 0x303a3aec0b506ae 0x201440187d709e6) (w 0x812607cac9098e 0x30c615884a5894a 0x80c10281c304bd 0x10be618839b085e)) (q (w 0x2aa618c7ff016a 0x13ec36381070c9a 0x29641c5899309da 0x236c36a87731352) (w 0x16ac38e87230e3e 0x315605087ba8e3b 0x110a62bc3f106f2 0x1b94384838b0cb2))) (q (q (w 0x16342e3875f0ed2 0x5ea32cc2a70b56 0x2841c1837f04fe 0xfc462b87bb069a) (w 0x1ff438e849f0cb2 0x16ac153836708c6 0x29fc3fb87d71006 0x132426187f31016)) (q (w 0x1fd43fc86070bf2 0x169440080bd0f02 0x19663ff858d042a 0x80c06a807504b9) (w 0x1b941c480a71312 0xa9c15e860f0d6e 0x8543fd833311f2 0x9fc1a688070b1a))))) (q (q (q (q (w 0x20043dd80a106fe 0x244c55e471d87e2 0x200c3eb84f30b8a 0x311a0bcc179098e) (w 0xb0422580a7003a 0x1b9435d87090712 0x23e63af87650ed2 0x1c743fe49898b8e)) (q (w 0x8541a6898907f6 0x1fdc15383330b1a 0x1c76400880702f2 0x26261fd834f1311) (w 0xaf413f8c5506f5 0x315c2e387650d76 0xa9c38e89890ffa 0x20040bc87f70666))) (q (q (w 0x201c2c682150b4a 0x1c7647c85ca82f3 0x17dc311806104b9 0x104c20d850b0a2a) (w 0xdfc13f8a4b186e 0xff436687bb0142 0x1fe427c871d07e2 0x8543fd87810fea)) (q (w 0xa9c199880b0b1a 0x23e637483828e3b 0x24b4090841b088e 0x7840138c1d0a2a) (w 0xaf416082810fae 0x1c743fe8a3907f6 0x1fe415a8333054e 0x1fcc2c687810fea)))) (q (q (q (w 0x2f62223c80b0bfa 0x262639d871d92ba 0x200c3eb84f3157a 0x1fcc22387f7098e) (w 0x16b42d7880b0bfa 0x16a42b6856f0b56 0x8542d2880102f2 0x5e63ff8659100e)) (q (w 0x1fcc0f089890a91 0x15b42d5880b0bfa 0xfd4551444789e6 0x291c22180fd07fa) (w 0x17f44058a7f1326 0x242436587090fe6 0x1d9c3b481ad03c2 0x17145d38a250ebe))) (q (q (w 0x1ffc3c087f50ff2 0x110a32cc8010666 0x19624c4c5c31232 0x1f5c19984f3088e) (w 0x12e440387f71006 0x5e440284bd0982 0x5e610a85a51002 0x17f408c84a5027d)) (q (w 0x4fe05a82150ff6 0x13cc0f084471449 0x1fdc40187d70666 0x12f426084b9100e) (w 0x2d42f2839a888f 0x14dc5958a0a8737 0xe6c15884c70596 0x2d429b860f0eba)))))) (q (q (q (q (q (w 0x5e409f87f3088e 0xb2e10a88010b4a 0x17e426482b10231 0x1fcc22382cb100e) (w 0x16940bc80b5027e 0x4fe40082150ff6 0x1b743848a8d06d5 0x1d7c3b287690dca)) (q (w 0x29fc2d5858b0b8e 0xd3c40083fb1016 0xa9c16041798ffe 0x123c2738a8e8597) (w 0xccc165880508da 0x16345338804894b 0x30d4053850b14da 0x129400e82b901a6))) (q (q (w 0x112c046827f0236 0x1c246058a3506d6 0x1b9435d86dd0d96 0x1d7c3b287670ed2) (w 0xccc1a783fb0b8e 0x2b343b344a58fee 0x139c3eb85cb03c2 0x2aa2f2c46d091e)) (q (w 0xa9c1c183890836 0x1b1c32685e5100a 0x302c1b5827f0502 0x1fd43fc86dd11ee) (w 0x1fdc199834f07f6 0xa9c28a8c1c8157 0x12b42858c1a8bcb 0x1ca42f2880508da)))) (q (q (q (w 0x4a440186cd0c46 0x112c27984f70836 0x1c1439e85cb0886 0x16b42d780ab0eca) (w 0xccc25285650ada 0x1fe40bc85f9100e 0x85405e87810fea 0xf1415787f70b36)) (q (w 0x1ff41fd83b10ffe 0x2ae400813f077a 0x2014605846d1615 0x1c043818513116e) (w 0x162c1998443126e 0x202c53f88070b56 0x2ac3f985fd0c0e 0x1ffc3fe83fb069e))) (q (q (w 0xec42cd83bd0fee 0x2ae400813f078a 0x2ed42408c410ff9 0x24b41a98383056e) (w 0x1c4c5498a57048a 0xcdc19786e51212 0x1d7c3b285170a1e 0x7844d4885d144a)) (q (w 0x12e440187d709e6 0x16ac3c087f50ff2 0xf0c2d28c0f0fee 0x18243f98605100e) (w 0x17ec405858b042a 0x241c250413f8156 0x144c121816d158e 0xb2c5618546894b))))) (q (q (q (q (w 0x2cc2013c027066e 0x2a4c56c85d30ae6 0x13a425284f7004e 0x144c3eb81e110ba) (w 0x162c09f8805054e 0x16ac3c087f50ff2 0x303c3fb85fb1016 0x181440383c30b4a)) (q (w 0x85405586090fe6 0x201c2d28c0f1862 0x17ec30283c30fe6 0x9e10a80ab0c12) (w 0x303c05c8261085d 0x173413085370c1e 0x2fea055c59b0b3a 0x1a845738a0102ae))) (q (q (w 0x9c3ce81e104ce 0x118c5ec413f84c2 0x305c4ae8803085f 0x1f5c0f0826f0d3e) (w 0x20040938447100a 0x1e74055880b0bf6 0xea447e40ab804e 0x1ff44cc87d6894b)) (q (w 0x17961d683a30fee 0x23f232cc6cb1831 0x2ac013879d0bca 0x13a41fb81528bcb) (w 0x16ac4d485c71766 0x179425288008ebb 0x74455d40ab8156 0x200c14084e90cb2)))) (q (q (q (w 0x238422182c30c8a 0xeb43fb83330052 0x1fd43fc89010b4a 0x202c2d587ff0f02) (w 0x1a043b383fb0bfa 0x24c43b286bb0ed6 0x182440087690e12 0x17962798a24894b)) (q (w 0x1e742e384a50fad 0x202c2d58213004e 0x182440083fb0bfa 0x12963ff80ab0fe6) (w 0x1c4c484873d0495 0x144c2c48bd90e1e 0x1f5c40284f308c6 0x1fe457084c11006))) (q (q (w 0x16ac3f982130f02 0xde404d87ba8497 0x200c279864507e2 0xd5c40585ab0f02) (w 0x19163eb87f70ffe 0x1ddc13f86bf0585 0x104c1ef85d306ee 0x144c2c488ef15e2)) (q (w 0x191425c88050562 0x9c3ce87d70052 0x1fdc19983570b56 0x84c1d185a50496) (w 0x182440085fd1016 0x2ae3ff80ab0fe6 0x2ae05584a50ff9 0x1ffc1d684c911f9))))))) (q (q (q (q (q (q (w 0x24b2125c0ab100e 0x2f1428c8245065a 0x174c52b8449179e 0x2424350870507a2) (w 0x194c32b8af10826 0x1ff4064835711de 0x4640148367014e 0xac43eb88030b12)) (q (w 0x169422384c3100a 0x1fec3c087f50ff2 0x181440081270ffe 0x181c3f980270f3a) (w 0x201c2fc880b0b56 0x83c12587f70156 0x1f5c0148b5e894b 0x112c0378b090c9a))) (q (q (w 0x22e4316870904de 0x171c122876b0ed2 0xe8c3fe83fb0ca2 0x1ffc3c087f9094a) (w 0x1e743028801024e 0x16ac30387f3004e 0x2ac40385f91016 0x97a055c24b0fee)) (q (w 0x171a125c5e3038e 0x274c06444a59232 0x1966093864584d2 0x12c425984710a69) (w 0x201c2c58c2b100a 0x17f430382511016 0x8ec05386590fe6 0x2ac1c08201040a)))) (q (q (q (w 0x9c3ce80290876 0x144c55f42518fae 0x202c53f88070b56 0x196621d85fd0c0e) (w 0xee43fb82af04a1 0x94605583810b4a 0x18b413482070191 0x13b449642079172)) (q (w 0x295c4d48243048a 0x130c4058a7f1006 0xcd419688070bf2 0x1de416089cf14b2) (w 0x81c36086ef0ed6 0x1fd43fc8029054e 0x1f5c21d83810f02 0x1634013879d024e))) (q (q (w 0x81e0558447100a 0x7842798bf91579 0x132426388071006 0x111c40282070fee) (w 0x2ac013879d024e 0x242c40242078fae 0x16ac26384c11006 0xe041538658888f)) (q (w 0x19662fe880b0b16 0x8ec470c90914ad 0x11845ec82010e1e 0x13cc50c850b096a) (w 0x196440284b91006 0x1fdc15780290666 0x201c2d5858b088e 0x17f4303880b14fe))))) (q (q (q (q (w 0x9c3ce82070fe6 0x1f5c21d80ab0702 0x10ec594860e840f 0x49c0f08a2c888f) (w 0x1e7422389830fe6 0x1ff41fd87d7004e 0x13e4403820704a2 0x246c2e34447900e)) (q (w 0x29fc09385ab0cb3 0x181c2fc87f31016 0x2ac1c080270f3a 0xfec22388f78876) (w 0x81e10382510ffa 0x9464d484d102a5 0x23f2103c20f040d 0xfec51d44478772))) (q (q (w 0x143c4964901869e 0xee42d249078a2e 0x26e04d88ea9217 0x139c27981571885) (w 0x312248cc5410302 0x9bc222891b83a6 0x1e043fc812704d2 0x201c05580270f3a)) (q (w 0x246c137493791ee 0x16b42e2491b84d2 0x74c394892d1333 0x2666274899883a7) (w 0x29fc09385fd0fe5 0x1da438484430896 0x201c27b83310b96 0x9c3ce83fd11ee)))) (q (q (q (w 0x273e21d80ab0702 0x1c2413781e5126d 0x49c3b587691172 0x23dc40380270f3a) (w 0x201448c87d6926f 0x233450086cb093a 0x246c34e86a10d46 0x111419c85390a7a)) (q (w 0x2ac3c087f90896 0x1e74093820702d2 0x172c47b8807004e 0x24dc2e3856d0aca) (w 0x14e605483868673 0x9bc0f287291236 0x1c0438686e51172 0x15942b785af0672))) (q (q (w 0x201c49b85c70b96 0x1e043fa87f911ee 0x1e7409389cf0156 0x49c61d4339804e) (w 0x602394c0270f3a 0xfec3fe81691882 0x1a845008c250fae 0x1ca619c82070e52)) (q (w 0x22e446d825117b5 0x1c0438687031212 0x13c411342518b56 0x1a40c348f78b56) (w 0x90c122892d03be 0x1a844848a0114ae 0x112447b81530d3a 0x1e043fa87f904a2)))))) (q (q (q (q (q (w 0x1e74093820702d2 0x273c19c83f5004e 0x162c21d838114fe 0x1ca440385f91016) (w 0x9fc1be40698156 0x90c122892c82a7 0x1a603487d6840f 0x1a4128c2470fe5)) (q (w 0x144c1538ad880d3 0xce61a9841f0b16 0x1f5c0f0802915fd 0x200c27989a90ed6) (w 0x1fdc19c88050972 0x9c3ce85a5181e 0x1fcc30288070156 0x17ec40585ab0c12))) (q (q (w 0xed410780691002 0x1692055c0691002 0x18243f9820f181e 0x20041da8605100e) (w 0x13dc364433980d2 0x1dac4cc85c71352 0x1f5c0f0802915fe 0x9c3ce87f50ff2)) (q (w 0x18243f98605100e 0xd8c2fd880b0b56 0x1fdc05580691002 0x1d72055c20f0672) (w 0x8043b5816917ea 0x4fc11d820f15fe 0x1fd43fc81e10052 0x202c013879d0f02)))) (q (q (q (w 0x1fcc30288070bf6 0x1ff403488010c12 0x1fda013c7d70156 0x1a440080271702) (w 0x2ac2ce8c0e8157 0x1fcc40380270fee 0x1a440086090c0a 0xfec1d48800804f)) (q (w 0x1a64aa83710ffe 0x10da055ca230b95 0x261209fc5f50b72 0x79c2a885f5022e) (w 0x764055433984aa 0x1ff419983fb0fae 0x20041e287f711ae 0x9c10785a30786))) (q (q (w 0x3c4288455189f2 0x98411c80a501ea 0x1e743eb80271176 0x20c50e45118aa2) (w 0x2d1c28882508b3b 0x2f2c3fe4511900e 0xed43a2876b0d42 0x2fec4008aff1402)) (q (w 0x76412387f3182a 0x1fd43fc851102ae 0x9c10785a30f02 0x15443ce802909f2) (w 0x11e2123c8070fae 0x22fc5ec45118ada 0x31340468a7b0dbe 0x20143ff83fb08c6))))) (q (q (q (q (w 0xeb440087fd1006 0xefc1dc84c70982 0x1f5c27c82470fee 0x22ec10785a3100e) (w 0x83c5974247804e 0x22ec26487f70052 0x154601382470fae 0x1a423e808d1801)) (q (w 0x168c2a886e30e32 0xa1425e880508c6 0x200c45d84c90fee 0x9c1078247124a) (w 0x23342098be080d3 0x5e436c83830b52 0xfec453817b06ce 0x20041a782a70b1a))) (q (q (w 0x1e741d883c30ffe 0x1fd43fc828500d2 0x1fdc3eb85a30f02 0x12f440284630992) (w 0x91c49288031176 0x812034c027041e 0x189c3ce4179814e 0x1a43fe88d9076a)) (q (w 0x9c10782470b46 0x1054496402784a2 0x23e422140698836 0x154646d86e6848f) (w 0x2922313c9570715 0x130c2d34729850a 0x77c61745a78c0a 0x229e25c85a48ebb)))) (q (q (q (w 0x267246bc1291259 0x1b1a47bc5c31226 0x171c2e2830307ea 0x24662fd89d691f3) (w 0x16bc52c85510b8d 0x11e458282bc9237 0x255e2fc85a0926f 0x185a4cec8db0cf5)) (q (w 0x274e06389cf811e 0x24a2505cb190ba9 0xf7c21c4a19814a 0x175c49a84448873) (w 0x11741ef8a74926b 0xc403a8077178e 0xefc302834705be 0x288e1fd844485bf))) (q (q (w 0x22e43774a39824e 0x24a61ad89289477 0x54a525c2191535 0xff4376415387e2) (w 0x1be42134a7f87ea 0xfec4b88a34951f 0x200a4b8c8db116e 0x16b44954a9b89fa)) (q (w 0xd5c1d183789257 0x2af61d185a49547 0x22dc1b5856f0b91 0x14b42f84abf91b6) (w 0x261605989849587 0xe0a566c52712d5 0x12dc52f4ae78cda 0x2c16004829294bf)))))))) (q (q (q (q (q (q (q (w 0x2a9a099c13300bd 0x4ca58cc52508e2 0x6a424e41338286 0x19cc30e4143835a) (w 0x9c2cc88089653 0x2cbe20a8a8c9657 0x2cc61b7857308f1 0x2d7e2d684ed0b89)) (q (w 0xc9c1948a770739 0x16e45cf4a77864a 0x15b42b98ad89703 0xa9c2c584191826) (w 0x242454985d6973f 0x17943af832f066e 0x282c28785170b8a 0x282e2d5858b09e6))) (q (q (w 0xbd248bc9170885 0xb2415747c58f8a 0x2f2e1fd85c6978f 0x2f8621585b90be5) (w 0xb1e25782c70969 0x88a5fcc12713b1 0x198c49680df0b6a 0x2dc10145b58c82)) (q (w 0xc9415182d69817 0xe1a607c2e90646 0x1c7c36a87731822 0x10642898aab0e46) (w 0x304e46d89789823 0x305619483270bdd 0x302e1298c0b00bd 0x305e40c86071115)))) (q (q (q (w 0x228260cc08d1201 0x26aa60ec5fd0c0e 0x95c5614c2589e6 0x1814304881e9587) (w 0x208c2fc881e9857 0x8ec4d64c1d983a 0x1c7c05387730406 0x144c2c58aab1822)) (q (w 0x26b60ee88148e3f 0x1c7c28981690bb1 0x17661a7858d0832 0x217238fcc19168d) (w 0x16c40134aab89e6 0xe40c686369823 0x90c28d85d49833 0x244c2e14c2f8b12))) (q (q (w 0x30c627c89a89227 0xdf2336c66d0711 0x309261ac35b0106 0x7d261bc4f317ba) (w 0x11f40468c3b82ae 0xa1436e871313c2 0x2640fa4c4388c6 0x2fde5fb837a988f)) (q (w 0x29c2608cc110b89 0xe72538c8b711b6 0x27b2624c5f703fa 0x1a2625c3fb1896) (w 0x112c221850d00ce 0x1c2424d81430582 0x1d943b488cd0d76 0xccc05585cb0ebe))))) (q (q (q (q (w 0x14fa62ac2a70b1a 0x1c4c5e846eb8dd6 0x2f462e487650dba 0x304262bc6d50e2d) (w 0x16ec5274c11846a 0x31662a885c4949f 0x80262dc5ab0ba5 0x288262ec205022a)) (q (w 0x1ba41c54c5f88c6 0xcd4094844a8dd3 0xd7c05c839c98c3 0x3196089825e98c7) (w 0x2e7a633cc130ee1 0x136461f4b9f8a26 0x11b42568adb05da 0x2334614838898d3))) (q (q (w 0x1ac2a24c298dca 0xd5c441454580da 0x21ac17a4c6b90ee 0x31be19982bc98db) (w 0xc2638c29906f5 0x2ac40644c7380f2 0x2ac619a81250582 0x35a63ac6810301)) (q (w 0xdbc053801d011a 0x1afc3158389057e 0x11f438787170dca 0xa9c1a78463050a) (w 0x16c40c6822886df 0x202601388088453 0xbd263bc86705e9 0x11c439f4c798ff6)))) (q (q (q (w 0x2c6625f8b188e7f 0x299260bcc2b182d 0x11b45904a658a0a 0x167e302859e9643) (w 0x2b0a4fdc46d13f5 0x7b455c4ac38c02 0x2ed62d78bb49573 0x8a216fc4c905bd)) (q (w 0x1dfc399422983da 0x2f4e3e18bd28e67 0x30a25d5c27b1755 0xc7c55d4c298b1a) (w 0x2b662c58ad89577 0x2442549c31f1525 0x5c46049118b12 0x1a618f80689183))) (q (q (w 0x241a557c31b155d 0xc7c56949078642 0xdbe2c6836e95a7 0xce24dbc20f136d) (w 0xd4c59743398aae 0x24be5ab892e8aaf 0x1bca0e9c1e503a5 0x144c19e46f384ee)) (q (w 0xaa417c863b0d9e 0x110c036861d0d66 0x41c1908017088a 0x2a344c981b70bb6) (w 0x1b741b587690e12 0x162c20c83830eca 0x24245ed86e5069e 0xfec2d585c70ebe)))))) (q (q (q (q (q (w 0xc9419484b28553 0x16dc2dc8c78867b 0x161c4a74b2f8b76 0x2ac60128ab0929f) (w 0x123a4b0c16112c1 0x39c3934c7b8afe 0x1c9e35f82bc81cf 0x80a545ca8b0259)) (q (w 0x13244854c7d8422 0x13ec1fa892c98ff 0x16ac5af89a90b8e 0x320e1fe85ca9903) (w 0x23865b988e10d39 0x1972642c0a506f9 0xd7c0584c8786b6 0x2a562db8a948163))) (q (q (w 0x2f4627e828517a1 0x174a644c57b0be5 0x1642645c5d7036e 0x5843444c8d920a) (w 0xac41ce4c8f89fa 0x1584185855a9923 0x324e14289608617 0x27d24afc51312bd)) (q (w 0x27e24fac713120a 0x19ea64ac59912fe 0xa143a084fd157e 0x22342ff889e957f) (w 0x17ec40c4c979146 0x15942e24c999046 0xec41e282ae9937 0x327e2798480993b)))) (q (q (q (w 0x264a650c2af0969 0x7844454ca38b56 0xccc2f24ca58fce 0x22ae455896c994f) (w 0x2c22654c5131555 0x8544e64b27964e 0xa3464f4ca19942 0x3040c34cab82c6)) (q (w 0x257e4af89aa995b 0x25e2657c1070189 0x28b2658c26711ba 0xea41574cb387f6) (w 0x242c1574cb5877e 0xccc4cd4cb7957a 0x27064e089d49337 0x162465cc8af1351))) (q (q (w 0x8ec2fa886a9977 0x22e446d82671352 0xc9c19487590e9e 0x231e09388c6997b) (w 0x32fe192832914cd 0x217a660c1db1259 0x160c2c2886b14be 0x270c4354cc3864a)) (q (w 0x16c42d58c79198b 0xbc419382e90652 0xc44b14cc785de 0x281a018c0570772) (w 0x5dc10049638c0e 0xba423a85089993 0x83c6644ccb85e2 0x16c12f8cbf00ba))))) (q (q (q (q (w 0x8d43e2405b80ba 0xbbc17882e91993 0x7ac3a885f900b6 0x130c02e805712c6) (w 0x16e4318ccb10b6 0x2e723a8ca6710bd 0x331c4e04ccb8c02 0x33361928a5f10be)) (q (w 0x21ac2d589c10ea1 0x218c1928329199a 0x1d4602d886709ce 0x333617882e90a11) (w 0x3332667c5871161 0x161450447518ea2 0xc9c1948b9c99a3 0xa145508596973b))) (q (q (w 0x28260b08a089543 0x334e0b484610969 0x29466ac35b06f9 0x164c3b0874e99af) (w 0x15ec0fe84b499b3 0x214c2fa8c1514ee 0x16142c3886b10be 0xc9419383290b06)) (q (w 0x75465e859294ef 0x32ec4354c1594ee 0x217c60a8813173a 0x1d442a98ccd096e) (w 0x139c3f0805b10ce 0x8dc3e2405b90c6 0x154e17782f105d2 0x204a3a8cc6310a5)))) (q (q (q (w 0xe944774b9d8aa6 0x7aa60ac325064e 0x98465ec05d00ae 0xca42e6860d0abe) (w 0x98402d88630646 0x1b6a306c43b173a 0xa7a666c3fb050a 0xdf41bc848b059e)) (q (w 0x3376094862299b7 0x7d41068b950f4d 0xfc43e280a519b6 0x213c45c88db0b8e) (w 0x164c18287590e9e 0x331c17782f105d2 0x161c3a84cdb8afa 0xc941938cdb0ea3))) (q (q (w 0x49c3d34cdb90ce 0x213c45c8c1504d2 0x20ec2cc83670eb2 0x217c429885b097e) (w 0xc642c285871986 0x25f260ac8270f12 0x164c661c7591172 0x17dc11d8c1519bf)) (q (w 0x21ac3f08cc719b6 0x218c19383290c1a 0x99a306c867173a 0x336e0e48c158476) (w 0xca42ff855f0bea 0x16c4318323064e 0x9046648c7899c3 0xbbc17882e904ce))))))) (q (q (q (q (q (q (w 0x7542c987591172 0x1d6445c8ce110d6 0x21aa63cc8570b26 0x29de2c18a770bfe) (w 0x215c53b8c790fc1 0x219c3068b9d10c6 0x29de0b681868c1b 0x15642ae82731979)) (q (w 0xc8c02d88630c1a 0x8340fa42738652 0x156430381ea8c1b 0x9cc261855d00ba) (w 0x16c43183230652 0x331c5ef405780ae 0x216c3f0885f08c6 0x106432c4b9d80ae))) (q (q (w 0x21ac1fd8853024e 0x215c42783ad0f4e 0x242c607895b12ae 0x15c43184c91466) (w 0x2e5a607c273198e 0x24743d3802917ea 0x181442b8367109e 0x15742ac81690392)) (q (w 0x20ec5ce84bd067a 0xc641918329181e 0x16c43188270f12 0x9cc3f0805710b6) (w 0x29c1c54057998e 0x2e7219ec6e50633 0x9cc3038559097a 0x204c191805b0652)))) (q (q (q (w 0x9ca02bc86300ae 0x32fa02bc057041e 0x26942e1405b8972 0x9ce14284f306d6) (w 0x216a386caff0e19 0x213c42f85d9098e 0xeb41dc84c110a6 0x26745fd45d980ae)) (q (w 0x13e40ab85b10b86 0x3d411a81f50ff6 0x20ec3d3805707e2 0x2a1c22d83bf0786) (w 0x154c4098323064e 0x3c461d8a0281eb 0x15c014811b03c2 0x3c450b883a81e3))) (q (q (w 0x204c07a81410f4e 0x1c32078c20f0aa6 0x21ac2e88a47041e 0x49c11d83690bea) (w 0x20ec3d3802915ea 0x213c4a083ad0762 0xc94193832917d6 0x15c2a9881303c2)) (q (w 0x2d1c0ab8a0281eb 0x20ec1e48029014a 0x49c07a805703c2 0x215c2a988130f4e) (w 0x15e43fd40f581e2 0x131c435885b1386 0xca43d380f50bb2 0x154c4098057064e))))) (q (q (q (q (w 0x22ec10780f110ae 0xccc6638b8e81eb 0x215c07a83c51076 0x1f144a0805701e2) (w 0x3c617482ef05e2 0x13040c182bb1075 0x12d4256848102d2 0x1d9423086810e26)) (q (w 0x17145ef8b8f0ed6 0x7841928329198e 0x15c27a85531026 0x16e02d885b02c2) (w 0x3d619383291385 0x3d43fd85b117bd 0x7842318ca910d6 0x16c42f85531026))) (q (q (w 0x170442740f580ae 0x131c4ad80310f4e 0x204c5c783331076 0x3d442d80570aa6) (w 0x2b5c43540318b62 0x3c401888570bf6 0x217c2a9881303c2 0xc63fd805700b6)) (q (w 0x7d402dc35b123d 0x3c6051821b123a 0xbc41748cc90061 0x2ca40b9403185de) (w 0xba65ad826681eb 0x32343b942ef83c2 0xc32480928647 0x16ac2fb886a86d3)))) (q (q (q (w 0x8bc5d283270652 0x16643a788db0456 0x8ae018886700ae 0x1fec2a9c5b11749) (w 0x16643a788db0456 0x8ae02b803110ce 0x219c2e8c4f91161 0x17662d880570062)) (q (w 0xc9c19485831989 0x8c445c8c148653 0x22c42c985a90eb2 0x7640cb881309f2) (w 0x17417883290466 0x8ac02b803110ce 0xc9c3a885d880af 0xc443387fb064a))) (q (q (w 0x784133403180ae 0x17627b85ca80af 0xe0a018c0310fc1 0x13e442e4197854e) (w 0x13cc625422b83ba 0xfec2d588f685e3 0xae424d43258666 0x4a40f2826e864f)) (q (w 0x17661538c6e8653 0x2bea386c9f117f5 0x39a3a8c56709ea 0xe8445240e786ba) (w 0x1e9e26087dc8f13 0x11e23f0c4f3174d 0xc445447fb917e 0x17e018805e9027)))))) (q (q (q (q (w 0x79a09cc0310271 0xc44b241e78062 0x976018825c904f 0x94a0dec0310379) (w 0xc417a42538062 0x13be01884ee85eb 0xce2099c0310265 0xc408c43398062)) (q (w 0xc60188c0a8233 0x12ca3c4c3570f11 0x20ee540852903ee 0x1f92427c58d10f5) (w 0x1f3a429c7eb0b1a 0xdfa42bc7c90b1a 0x163440e485b87e2 0x14a4257485f902e))) (q (q (w 0x219e2c6886c90c7 0x2212435c1dd172d 0x8ec0ff48a98b1a 0x247e05388f782d2) (w 0x259630485fd111d 0x216a454c8a91139 0x41c064485b84fe 0x25964b28c98933b)) (q (w 0x17a4d2cbe902ed 0x17c421a89f18a5a 0x293250bc25d0be6 0xab452f4a4d897e) (w 0x7aa543c86d10ea 0x12fc2ac407b80f6 0x6f42fa4ad78a52 0x2a1e543887295eb)))) (q (q (q (w 0x31da57dc34715ad 0x12fc4d94b298a4e 0x2e7630082ad0a52 0x25aa5fac4e713f5) (w 0xbd2605c6010a52 0x9fc4c34c0f8536 0x312e183855e982b 0x31e6207840705e9)) (q (w 0xaf2646c2590411 0xb141be4c9985fa 0x16dc3904cbd86f2 0x220c2c6889a997f) (w 0x16142c3887e998b 0x4043254cc5998a 0x192e08589c48203 0x1ec2663c4330be5))) (q (w 0x21fa664c7b70b12 0x22a645485890b16 0x205a233c4671505 0x1eaa670c8230b16) (w 0x671c7b70b16 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741036036),(19,16711630906),(21,9740205143287027277828),(22,9740205152083120300036),(24,106115221536912),(32,66498742336049359281397801),(40,14942214005766452543494),(43,1441214007528112169),(45,77682671438253253385822356),(46,208914793332813),(47,11678236816),(52,2150175607069896720337866078683142),(61,105564995960993),(77,120960776315037),(85,508966137695436848),(86,152837887868951),(88,122060287959193),(115,8191345281056015605917),(120,1157562008801550489),(122,252563343764976175208785379334),(124,96725650673923516201844767),(125,3121273),(128,49483794833431),(129,126035018231859363464044579),(140,76775054659769704774041750),(149,193137990638882247014325813254),(151,195720251220009),(153,106114550341789),(156,123706736386201),(159,633902378396452638231413375134),(161,13208400238163494576175),(167,1333091880732483592),(169,959382179283705925),(170,124825206662251983023669283),(173,1603340847750127651),(183,1324083581899038754),(184,1324114368627277863),(185,1324114368627269666),(188,12349390871),(189,849262534061933683024857694249),(203,103367511472574634396368969),(220,124825649438156246720266278),(222,12819243169),(223,15704875175),(224,1958059),(233,63140621934921500530742048670135599110),(235,15089733912412291121156),(243,132504104607902),(259,21103644591356310488466182758950109190),(275,4501491996075562967065),(276,1414164371814506522),(277,69826572566593),(291,292183169190877664491053121606),(293,9482702919763586662558),(296,12482773050),(297,12953575568),(302,17114325136),(313,36876406917320993791426633),(318,1153061708514549982),(327,11953868503918762827780),(328,11953940561512800755716),(329,11953940565911115702276),(340,69825498636373),(341,179227241136199),(343,14362935495),(344,15436677319),(345,15436792007),(355,8781690634859047362726),(357,12101528030949210136584),(367,9187564039926101622936),(371,14942340130748496445506),(372,66524816064560),(375,544997681681383465),(376,4169428086951825285193),(378,15705260236),(386,549505682912321621),(388,9445818464106203160752),(389,9445818464106941358256),(396,12618253054838561235014),(401,25703686262),(402,38387564223370525770686537),(403,886400735498758529247116566537),(404,1441214009675620369),(412,9408924973208125767857),(413,12396644407632368042000),(414,15237690713305317564486),(415,12396716473473078755344),(420,72845197015620544632070284),(426,1824007332880351315),(435,2474704064853026862005289929220102),(436,3099350260651718131716),(439,4381456082568430915963916080717860),(461,77682892722613246647271577),(494,129661795582611912733114394),(496,995415928669397190),(505,12986944728738533384224),(520,1067476271821963476),(530,12913153249393756520478),(531,12913288357932669026334),(532,12913288357382577635358),(535,195719982784553),(539,1008928926708973726),(540,1144037465621504158),(547,136904768659657),(563,572007735915855940),(569,1126028565139980498),(586,2211012929337890813090616467128326),(594,23690428508),(617,427414925790639929659021419507839366742046),(619,124826092376219787239112746),(631,127006546272400),(648,1603349094557589572),(654,277332120402588647808542720046),(655,13503584177088541573166),(656,13503584177088541540398),(657,13503584176538450182190),(665,1080995317913796782),(666,1144046262788374702),(668,103367511432038389123375129),(674,13577312605488510410769),(678,732933349856152019952583647270),(680,3121495),(681,25502294075),(683,7140254967139149950700523096711237),(696,1720444882952634419),(700,34155881083301065457475609),(718,16711663765),(719,136905372737737),(723,9187564042126735638712),(730,3501339510782913956527587584244036030594940934),(736,34155733455305280252616729),(744,67078330433649),(748,99136086636484344456749124),(749,12618104422856248696854),(754,549501283724820528),(774,11007107220),(777,1751936541212590084),(778,14352044320389790793794),(779,1769950939722072068),(780,27203266064685767908704260),(781,1787965338231554052),(782,14610172612439680614406),(783,14794766178158820032578),(784,1842008533760000004),(785,15089787958356128956422),(786,4464566976133883789332),(787,12138489076939800231958),(788,14462598659850004201478),(789,3514709),(790,3547417),(792,3252489),(793,193141617416327572405648146436),(794,3219725),(795,1211504585928130564),(796,3350797),(797,14351918195407746891782),(798,66528037314592),(799,1769964137351905363),(800,14794640053176776130566),(801,128452869835063674763231274),(802,2398355970353002627080),(805,311989604766107510881617313798),(806,3252503),(807,25994783020972103023329286),(808,4501442449882592296985),(811,3449113),(812,549492487162134560),(813,4464440851152175808532),(814,120960776315090),(815,3219739),(816,15237560108916392214578),(818,3350811),(822,886468435639804847612737404950),(823,130568490019389275818967082),(825,3252519),(827,3350823),(830,208915397484645),(831,3121509),(832,3547433),(834,3416365),(836,549498531388620812),(837,3547437),(838,3481929),(839,3383611),(840,3416379),(841,3547451),(845,141303285129407),(851,21542936694),(852,3187055),(854,3219781),(855,3252549),(857,3252551),(858,77380144799411771899830473),(861,3449161),(862,3481959),(863,3514697),(865,2150183033198643116711202311913476),(866,14429962424),(867,14610298737421724516418),(868,262472305979671137239970709570),(869,3481969),(870,15053020595190753755202),(874,3514711),(875,3219805),(877,207264116547652),(878,3449173),(880,22885007452),(882,3383639),(884,13023932792477858709526),(885,292188005484523999757662289990),(886,14499618272979467206722),(888,131956697047080),(889,37726371519691933227391263385283329548183045980164),(891,1333091880732401669),(894,1067470223769706644),(895,62642445459566690936947542180277633030),(900,3514721),(901,140200283291802),(902,107900798693564821878898713),(904,3407993),(905,3449189),(906,196271013724252),(909,11806353092076257017881),(910,229254953189417),(911,9187217206122965033045),(912,137454725931218),(914,1715933587817988144),(915,1932088225506574404),(916,2393574425531799634104970014957638),(917,77077913344507014825640081),(918,1130524467246309524),(921,1697280617460084637700),(927,1148547113166889158),(928,1333121018260430856),(931,4501537032623404761138),(932,1153058409979633880),(933,8560320698774942449828),(936,1603346895869878313),(937,1657386792527724609),(941,1657386792527724585),(942,1441205211434917905),(944,229255422976036),(945,1603340847884836905),(950,38386973832963681820303392),(951,99136086609449551411879961),(964,1031445275377049801),(979,1121524415822626856),(994,128657491853468),(1008,549501284328972368),(1021,1914089222039158852),(1028,12483231802),(1033,123706736386205),(1043,101165875511440),(1053,77380661380308928101400761),(1063,1008923972261961824),(1065,126458199466024),(1067,126458199769207),(1069,972894627433259077),(1070,572019282465882160),(1071,1035945574925262912),(1073,9408924972660920434854),(1075,963886876476629076),(1077,1441214009675620377),(1106,8449599696438547857609),(1107,1121523316177961144),(1108,139653413519479),(1109,1697913691146059812),(1110,69827109421148),(1111,25569468534),(1112,67078330433644),(1113,25502253115),(1114,262470492037476332791580901380),(1115,3416405),(1116,3547457),(1117,17181909224),(1118,999919528229519510),(1119,3481957),(1120,1764762774112797123438590556241924),(1121,2629929),(1122,66524815949856),(1123,4464643543924417740825),(1124,15302328468),(1125,12349390997),(1126,3383655),(1127,2941285),(1128,12349391001),(1129,1360025),(1130,77380144799411771899379857),(1131,144295842289536806560234485344763241545734),(1132,140754200207513),(1133,3416445),(1134,3121473),(1135,21542944860),(1136,38387748641266717015130137),(1137,9187455939787927240776),(1138,1121522214787023001),(1139,140754200363161),(1140,1603349094557589540),(1141,120960776315028),(1142,120960776315033),(1143,999917878962200774),(1144,1053966022695403578),(1145,1126025815018479781),(1146,137454121869525),(1147,101165136601127),(1148,119697676216841742720811074),(1149,7748766872050815147557787460485182),(1150,16712007896),(1151,16779067605),(1152,549492486692315156),(1153,3088743),(1154,3449209),(1155,2576145827663652890332513010057222),(1156,3383679),(1157,1121523864859910328),(1158,12752191641),(1159,3137905),(1160,38387896287284599861264432),(1161,202868083490908),(1162,972895731307823254),(1163,29319919527918515348176964),(1164,140204444491929),(1165,4353868501142951616582),(1166,136904768659609),(1167,101159297933335),(1168,209461327560736),(1169,1153058409308528824),(1170,1153058409979617464),(1171,1153058409979617496),(1172,1013428677709635732),(1173,3113067),(1174,2150158270771006118235229424582662),(1175,61146779985817524696903957444972232710),(1176,12987016787981435609105),(1177,1153058408234655928),(1178,314473646569853338256736239648),(1179,32644723813294625893433412),(1180,12349374617),(1181,136904634065046),(1182,15436546198),(1183,1153058409308528856),(1184,17181909208),(1185,977391630326628438),(1186,101715094208552),(1187,9482581286284998475860),(1188,117108324352148),(1189,1022438076189417668),(1190,977391630326628436),(1191,544986138285875268),(1192,1121522215793795256),(1193,14295449750),(1194,1531271707766587412),(1195,1148554810352271544),(1196,4464621025928092917792),(1197,136904768561305),(1198,3416421),(1199,38387564223370526038818852),(1200,4169419077551936536617),(1201,136905372795073),(1202,1157562001888378944),(1203,66528373211228),(1204,1607835650211070020),(1205,1153061709118554305),(1206,1603338098971279396),(1207,1715930838434857028),(1208,229254684647444),(1209,25502122043),(1210,545000430460338208),(1211,118761551593620),(1212,25502408805),(1213,127008090284233),(1214,175926223028265),(1215,3088681),(1216,4464643516984772050980),(1217,1148554809747972280),(1218,140200081875097),(1219,1062977070912282820),(1220,4501491996077509541968),(1221,3137917),(1222,25233924183),(1223,1153058409979510985),(1224,140200283406486),(1225,14093884496543493054526),(1226,77380661308241986201305238),(1227,9445881521098324631742),(1228,25502294123),(1229,13171484234766650777648),(1230,10330460425648139870216),(1231,8707908163813708046537),(1232,959382182505381981),(1233,25502122035),(1234,1153061709118488743),(1235,11585127269531094761514),(1236,25502408812),(1237,1603340847884836900),(1238,954868681702801457),(1239,25233973369),(1240,77077913371531360161218726),(1241,77380661366798129219289281),(1242,1085496718383685828),(1243,136904634278038),(1244,1085496718383702214),(1245,120960574963908),(1246,8449599696438547857613),(1247,122607426191521),(1248,67078330351719),(1249,140203706269883),(1250,311984466277949301900057903110),(1251,4501491996075563024409),(1252,1121528813735911608),(1253,1711563578719117348),(1254,118209849376921),(1255,118780098020886115820675078),(1256,14021128836867009773604),(1257,7971680246349215079729945590693894),(1258,25233924199),(1259,140754200305817),(1260,10330505466592283009044),(1261,1153058409174204617),(1262,1153058408234418329),(1263,118210252177561),(1264,12544240884268099248148),(1265,12544240881519320178708),(1266,1441214007527940128),(1267,14429913254),(1268,10330613566177009647636),(1269,13134590742770135670820),(1270,13134568225872584286281),(1271,1531274456680013892),(1272,1148550412170936464),(1273,1337628469735489572),(1274,1896081970825044004),(1275,12987016787981905764384),(1276,10920801280799883427865),(1277,1085497268072390820),(1278,66524815892512),(1279,828750302635262088),(1280,3449129),(1281,2398292924906760044552),(1282,544961945942671396),(1283,140754200363201),(1284,4464643549974282149929),(1285,21103786595460937071350151395051700230),(1286,1947311891813782304172406491709446),(1287,10921328276723546267656),(1288,96724986870360038816686116),(1289,3481897),(1290,118209849270335),(1291,9445881521099398373520),(1292,1013428677710069917),(1293,1153058409308397769),(1294,16711663766),(1295,16711663639),(1296,108203214751035350118375462),(1297,1585320401457291296),(1298,549501284194582576),(1299,1153058408905760952),(1300,6937217986827230627908979180347414),(1301,549489737779003412),(1302,486439341653360672),(1303,12349259815),(1304,1711554781552222228),(1305,1121528813467541688),(1306,1531277205324840980),(1307,31133492715770148257054724),(1308,12986944728738130567193),(1309,2810177),(1310,67078330392677),(1311,8301994210404001357972),(1312,2398292919958219440136),(1313,10066845735),(1314,76775977033002737227792568),(1315,12987016787982039982112),(1316,292182262238213496642069905476),(1317,140204444418241),(1318,9408924972110828871878),(1319,140754603065531),(1320,12618253054838091432006),(1321,3088753),(1322,12618104425605497544774),(1323,1720444884563509310),(1324,12618104424505784590406),(1325,8892402627248079315110),(1326,128657961754664),(1327,1148550411634647238),(1328,67078330433628),(1329,8523817052),(1330,1085493419445952713),(1331,1071984270167023814),(1332,13577312604388260913200),(1333,16107995245),(1334,12618104419007823659030),(1335,1531291499445788740),(1336,229254349103172),(1337,3088727),(1338,77380144830936419401334960),(1339,10920936388789107236872),(1340,1153058409979633848),(1341,1531274456680013844),(1342,77380661380308376802107568),(1343,14499618276828764553282),(1344,77380661380308928101400766),(1345,25502408796),(1346,25301041244),(1347,631418638861041650076253601876),(1348,9445881521098995851454),(1349,237708063293524588112805756934),(1350,58492968690803916469930165103328043077),(1351,14462814860124271362078),(1352,881516070392514679996881862677),(1353,2576128491667288936085706539925510),(1354,1153061708514549950),(1355,999917878962077849),(1356,9408965508355698909374),(1357,125356808708154),(1358,72846082666534654119772313),(1359,66527702048860),(1360,36574359961388218787110948),(1361,1121517267924459668),(1362,53839737670142753740565284758248169476),(1363,8781695141208057897161),(1364,70126147119328882098208916),(1365,572019282465824816),(1366,9408924951217289167008),(1367,2292174757820739162940200003551238),(1368,3578997151557035933713),(1369,1153061708313157854),(1370,1053962173263904832),(1371,1724940786938282032),(1372,15237474508083852247075),(1373,2576128492272046993798200480104454),(1374,1121523864994226360),(1375,30528771529025052941295624),(1376,13208400238163696074790),(1377,1148555360107765935),(1378,252563344724350988826827685894),(1379,14093884496544566927422),(1380,1121523315909402808),(1381,1121523315238314168),(1382,9445881521099398537409),(1383,16779067607),(1384,11678310503),(1385,2576128492272047016320048250077190),(1386,38387896287281848531796016),(1387,77380661380311127124738249),(1388,38387896273766103323918406),(1389,76775645036654204836135110),(1390,1441221704109482025),(1391,38387896309803694959345705),(1392,1121522215726686392),(1393,117658214195319),(1394,15302328471),(1395,886468435639804851462169215014),(1396,1026938368556343333),(1397,14093884482798926413883),(1398,136904634204310),(1399,15436800184),(1400,76775054668777454925660358),(1401,16711868606),(1402,9445881514501053227169),(1403,1008892082800304153),(1404,89470841656852558744068104),(1405,77380661380311127124877513),(1406,14093884482798926438459),(1407,15975709056554938605576),(1408,900805690132733961),(1409,1080992568060772464),(1410,11953940565911115702281),(1411,2271892346101135253292025345753104),(1412,119688341966159519812812806),(1413,8377209640310172884628148725669970),(1414,871613163358842744930745098265),(1415,12751003671),(1416,408356786708679258467138396426025207726084),(1417,89470841656866303109308441),(1418,572019282331623472),(1419,255925562459823666745485889574633388269659750064504836),(1420,1085496718316462281),(1421,59156649995001022158925768255099707428),(1422,1117010363855863927),(1423,8707854107422026203217),(1424,1062976521022054601),(1425,945870819507408005981089767444),(1426,1531277205727518740),(1427,21103563432003405450316180622955118598),(1428,77078171670992086292332664),(1429,25234456634),(1430,1333121018260430886),(1431,140204578537530),(1432,107606942218116409841975316),(1433,128657491853352),(1434,14093884494345543311407),(1435,732935765678293518866658271240),(1436,1720444884832141391),(1437,237708063957665923211175526406),(1438,14093884496544901898271),(1439,1531276106215890964),(1440,10330604558978157584404),(1441,1441187618846269481),(1442,1441187618846138393),(1443,16711450772),(1444,1531270608053706772),(1445,10268885031),(1446,193520556695584),(1447,544997681681211424),(1448,3448953),(1449,2891897),(1450,1531270607986597908),(1451,202317723459632),(1452,544988885588189209),(1453,2629753),(1454,153933775577095),(1455,25502244965),(1456,10920801276951391404057),(1457,545000430460452912),(1458,544988885588246553),(1459,10330469437794794242065),(1460,12618117933655130808342),(1461,77380144799411771899748512),(1462,1333088032106094600),(1463,1053962173800874068),(1464,572023677492092969),(1465,1441205211435089945),(1466,140200686059670),(1467,17114341526),(1468,17114341542),(1469,17114341415),(1470,14462814868371346866222),(1471,17114341399),(1472,140202900938967),(1473,742845025585981364978221129744),(1474,10921328201956285669384),(1475,732949363068038787095003938824),(1476,1531274456948449348),(1477,136904567431369),(1478,10920927381589449711621),(1479,67077793251369),(1480,124826092412243085021896739),(1481,175926222856224),(1482,1441205211434917913),(1483,1441205211434975257),(1484,980472087565787576298069237766),(1485,983013854138429833882877763590),(1486,9408924972110090674369),(1487,4685981958111478079561),(1488,564532698138107373520033136656),(1489,3791507817615253956627998588333557120564887568),(1490,25502367857),(1491,549501284329029712),(1492,8188272753),(1493,262469585527588075253608267780),(1494,202317723697231),(1495,186923151433795),(1496,193520556802127),(1497,1711434936194080845),(1498,6107603012),(1499,15033606240),(1500,94905178124557991190716439),(1501,12101392913613734617113),(1502,83573017853976),(1503,9482653343878499565664),(1504,123623585825351435605311494),(1505,1441187618107891729),(1506,1441187617638129681),(1507,119311374540937),(1508,14228660308),(1509,208915397353557),(1510,11585104749882549493786),(1511,1441221704109383721),(1512,549494686051115081),(1513,47152018080079915230937104),(1514,277332120402588647808542720049),(1515,732945137251012890814117519368),(1516,195719848542249),(1517,14093884496544365551703),(1518,23958863980),(1519,67076988092457),(1520,1153061707440677054),(1521,1441205211435089951),(1522,11141324950),(1523,1121528813467664583),(1524,1153061709118038183),(1525,1121518367436087494),(1526,21542944876),(1527,3023169),(1528,7859258841836089974932),(1529,97025483718818022876717064),(1530,1085494519158571117),(1531,8412688192243150422164),(1532,84628386370172851560062996),(1533,89464679944441726964629529),(1534,2892105),(1535,16711975060),(1536,16711319589),(1537,16711991449),(1538,2941271),(1539,1153058408905744568),(1540,140754200436965),(1541,1148555360108077249),(1542,15975209156996300570649),(1543,1053968221517553861),(1544,208923920670828),(1545,27985436773),(1546,1062977070912282693),(1547,1157562000948854848),(1548,188186835424310907444719042564),(1549,13577312605487772540976),(1550,1157562001888510016),(1551,108203214782563297027350601),(1552,15237542090120171896902),(1553,13134568224771864559652),(1554,1603343596663906340),(1555,137454725947602),(1556,15237506057473788264470),(1557,1157562008532287552),(1558,990910679707459780),(1559,14093884496543895527471),(1560,25502408817),(1561,1589814653826416708),(1562,120960574849175),(1563,549501283859210276),(1564,12618104422856248696902),(1565,12349243429),(1566,1062977070778040389),(1567,71335183677961896250147016),(1568,16711852069),(1569,127246231380185138883895369),(1570,16711450777),(1571,12349374621),(1572,631424986680919950936589779111),(1573,77380144857966262630260912),(1574,9187145140832614236252),(1575,25503178874),(1576,11806425167262682259481),(1577,118761685950662),(1578,1260139122815288414973110112872806864877273094),(1579,2924887),(1580,23019339884),(1581,1720444884563640414),(1582,12349391007),(1583,108203214751036999385817126),(1584,12986944727637813633041),(1585,14899929286),(1586,9371810785588751483035),(1587,25703735397),(1588,628946084066479765022702108870),(1589,1117008714118381652),(1590,1144042962843959422),(1591,12101573072442572193860),(1592,8449581680390569533588),(1593,14026997897),(1594,1950085029682266148),(1595,1117021365079736440),(1596,128657693253789),(1597,1062977070777917636),(1598,106115624018070),(1599,1121528812662235320),(1600,63140905915896374989836485316216750086),(1601,208914457829453),(1602,990909030104334493),(1603,14765719765),(1604,1153061707574919358),(1605,14093884496544902397999),(1606,140200283259030),(1607,549494683097964556),(1608,8486502191235264479382),(1609,4169419077552741883945),(1610,4464440855001540362265),(1611,9482743415871583944800),(1612,12101482991104444407878),(1613,25502343276),(1614,136903761911961),(1615,1603343596529418276),(1616,75264413961645524031684761),(1617,1720444883154165822),(1618,1080987062314213425),(1619,4501514516274870820912),(1620,572019281996062768),(1621,13134590742770135408645),(1622,89462281723582112703127575),(1623,10330460425648139870228),(1624,572012682375839792),(1625,3984933615818724737056),(1626,136904298930375),(1627,1121523864859893944),(1628,69827109503084),(1629,69827109421159),(1630,8117526774615044055188),(1631,140203505000658),(1632,17614096554156082120668578286475132934),(1633,207262304419881),(1634,136354878636151),(1635,9445881521097921978558),(1636,1144040759390822424),(1637,1148550412104351937),(1638,1697912591366135881),(1639,67078330351703),(1640,544994935452770340),(1641,1071983718195552295),(1642,120960574849172),(1643,120960574849181),(1644,545000433346453540),(1645,175934679687233),(1646,1012664271464551554390421651462),(1647,545000430460452905),(1648,1144031965982154816),(1649,1144031963297800216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2022672c8db1505 0x13445ea4ce78482 0x99c521817e97ab 0x306e0f08c1a9487) (w 0x3052392c7250b89 0xbc02f4ce989ce 0x5d4059805e99d7 0x33b612e82010406)) (q (w 0x303a677c4130be9 0x16e46074cf18e42 0x156403f855a99e7 0x2f2e2b28bca80ff) (w 0x33d62fc85fb1115 0xaf2073c43301cd 0x10cc2f74cf78d72 0x140c63b4cf98b72))) (q (q (w 0x162c43d4cfb8a0a 0x162c4404cfd911e 0x4dc02f4cff9142 0x10cc2fb4137828e) (w 0x13e40554d018b72 0x2a262db8a889a07 0x2c42663c5b9198d 0x10d42fa4d0587ee)) (q (w 0x3d2683c27503ce 0x96c2fb40f58032 0x2a142cc4d098a62 0x342e1d7897a950b) (w 0x228a071c0e30115 0x2b8c3ea4b1d963a 0x212c2c5883e95c7 0x21e42c5886c9a1b)))) (q (q (q (w 0x19442e786589a1f 0x173e093856507f6 0x23f42d184bd0c1d 0x2ee42694d11841e) (w 0x344e09e88269773 0x33468940d181a2 0x31a625c8c689a2b 0x345e645851d0ba5)) (q (w 0x34663f282a90fc5 0x205c40c82a91029 0x7645054d1b9046 0x1e2c3f1887510e2) (w 0x3476154884d1052 0x347668e82a91079 0x20fc436836710f9 0x1e34428882b0fca))) (q (q (w 0x16cc1208d1d1a3f 0x225c64988a09a3b 0x34743f8884b10f2 0x32941208a0a9927) (w 0x1e3c42088871116 0x223c43d8855105a 0xca505cc691926 0x34c1258c9380a6)) (q (w 0x11b425680af143a 0x21c268ec8bb041a 0x236c36a85db12f2 0x106457e87710eee) (w 0x120268fc5b31a3e 0x34740b34d218cfe 0x2d1c0138a0b097a 0x27c11a8d151a36))))) (q (q (q (q (w 0x32741e283b1041a 0x16ac1b34a0b877a 0xaa43e44d1b90fa 0x1f541de83b10f8e) (w 0x60a505ca0b0f96 0x34763408169003a 0x2bc3b58be501a6 0x55c2d983fb0b8e)) (q (w 0x27c11a81f51012 0x784446820d1a2a 0x13e455b4d23913e 0x8d4441880915fa) (w 0x21dc42483a50666 0x227c0f08d23129a 0x324c12f4ab7911a 0x34c0ba8c93846a))) (q (q (w 0xf1c05a8be50406 0xd8c1068d15013e 0x252463282029a47 0x12dc2588175015e) (w 0x236c4bc889508da 0xabc4048afd0ee2 0x21dc1d282351106 0x2234451820d1a46)) (q (w 0x2532691c09f1042 0x2adc69189430552 0x1fbc4518821111a 0xcc0694ab79416) (w 0x1f4a087c053021e 0xc12505ca0b156e 0x2a444f04ab78b56 0x2786142895d116e)))) (q (q (q (w 0x345a548c90915f9 0x348e1fa83fd09f2 0x5c00d8a6d0f19 0x2b1618e8ac49a4b) (w 0x2f8a693c4191871 0x3340684d29848a 0x3463a68590819b 0x8341018c9301a5)) (q (w 0x83468a80af013e 0x21b2695c8d302ea 0x34b62d58ca3060a 0xd8456d8a6505e9) (w 0x261c04584ad09b2 0xb44089816708da 0x34c12f82c905aa 0x8d405781750406))) (q (q (w 0x345404f8d2b03ea 0x1ee268ac8d3041a 0x2d4101823b12fa 0x16443ac88b9041a) (w 0x330a695cd151416 0x330e10682030476 0x8ec6618ca30fc9 0x1d34484820d0406)) (q (w 0x282c2c880af1a56 0x34543e58d150faa 0x282c68a87bc9417 0x5c00d838a9417) (w 0x345615387c09987 0x19c5454d2b8f9e 0x24ac46b8b929a5f 0x9a40ef8a8a91af)))))) (q (q (q (q (q (w 0x1b40954d3184ce 0x322c2228443167a 0x220c1de886c8257 0x1f4c1de87c6888b) (w 0x5ee142817a9a67 0x118c142896908f9 0x24f6057893c92d3 0x282e5058d35841a)) (q (w 0x175461785191575 0x2aee53985948a33 0x5a40ff4b6996d2 0x175c47b849e9a6f) (w 0x23341c1856f0ae6 0x1c243ab48f78dca 0x23de48488f69a73 0x209a69dc72f0a3d))) (q (q (w 0x1d606b80d500ea 0x125c49e4d3d816a 0xb5a6a0c20d1a7f 0x3526a1c299098a) (w 0x9ac08d8d45815e 0xa644bb4d4783aa 0x35261068d3c92ef 0x2f4a6a5c2350f91)) (q (w 0x24ac1fa83fd0252 0x2f3c11a8a631726 0x236c3ac88b91a52 0x25d26a6c9af0e9e) (w 0x1ff26a7c1df0252 0xfc44758d2d0482 0x1d3c46d8ab71506 0x83469e874d1212)))) (q (q (q (w 0x34b64d78d4d1416 0x2a361a78a8d129d 0x1f5c6a6c2350f71 0x1d344848afd1aa3) (w 0x83469e87e50b2a 0x34b604a8a0b1a5a 0x27c1548d3d1105 0x25469e4d53841a)) (q (w 0x1f4a6abc20d1aab 0x1f4a6a9c8771aa6 0x22e46a34d59846a 0x20241208aeb0ef2) (w 0x220c6a980a31ab2 0x34b43f7820d1aae 0x24ac6914aeb9416 0x236c384812b1352))) (q (q (w 0x1d343a787571212 0x205c20c898d0b56 0x20343c188211aae 0x282c05e8aeb1022) (w 0x344c06a412b9a82 0x83404f80af15d7 0x4ae505812b0f96 0x85408cc0b50231)) (q (w 0x348e30785a29a27 0x1f02653c1e1194d 0x34b63e787d1173e 0xc66372831911ed) (w 0x23de3e38d2b1a4d 0x9c68f80a715d5 0x2bae10a809f046a 0x21443c6882b1a35))))) (q (q (q (q (w 0x20fc43687e51a37 0x34ac0bd88f69a3f 0x1f1c3e787cd0f82 0x23de5758d1f0f72) (w 0x16ac38f815706dd 0x207440d880f102e 0x1c7e10a88f7102a 0x2fda47bc46317bd)) (q (w 0x1c7c0518aeb86b6 0x130c26482b11a26 0x23f42d18d110c1e 0x1c7e09582151416) (w 0x222426188f7110d 0x16ac47e8d111a46 0x4ac10a871f0fce 0xc643a6412b9416))) (q (q (w 0x240c2c8471f8b22 0x344e69c85909207 0x1d5238fc2a70e3d 0x347e15f868d8d1a) (w 0xb6619582d91095 0xb625a5c0af1695 0xe2422582a5056e 0x35c06d80a70236)) (q (w 0x6cc46b40d784fe 0x106c0ea8267030e 0x1e5c54682810aae 0x1d343728869106e) (w 0x1d5c38488db0d02 0x22e43a783fb129e 0x1b0a16cc5950eb2 0x24ac27e85010b5e)))) (q (q (q (w 0x20dc16c85cb0b8e 0x253c00888db10d2 0x1d3c45b8a3507f6 0x35c00e834f0b2a) (w 0xfec51a894f011a 0x8346ab8885069e 0x1d5c37288b70e12 0x1fc42ca874d0e9e)) (q (w 0x228c44788231416 0x7744ba40d78256 0x130c1b7889685b3 0x348c0ab88851096) (w 0x27c5a38d3d148a 0x1f5447e889d042a 0x4ac505887901ae 0x21e406b8a0b1a22))) (q (q (w 0x29fc31440d78256 0x4845a1892b0b8e 0x1d3c4ba88b911b6 0x16c40ea8d4f0eb2) (w 0x1e5c11a880b0b2a 0x223c3ea8869106e 0x3c45228aea8aaf 0x28c2ab88a311b2)) (q (w 0x208c50587f1041a 0x38a06bc0d70256 0xa144b640e386be 0x275414288aa8257) (w 0x1b0e146847c8aaf 0x1b7e36f856d0ff5 0x2a2a3fdc15708f9 0xc0c24048ab80da))))))) (q (q (q (q (q (q (w 0xc324809091af 0x246607837c8007 0x1b0a324c12119b9 0x86c06a416382c6) (w 0x13044ad46c3813e 0x25b610d85a2929f 0x282e13f895d0901 0x10e253fc2a715cd)) (q (w 0xac45f58399022e 0x10e6551837b0532 0x1dd436a86bd14fd 0x266c4f546bd8eee) (w 0x112a3bac4f503ba 0xccc3a9499b80de 0x308c1b5475389ea 0x1d94546c7130dba))) (q (q (w 0x308e14f8c2c95cf 0x23ea616cd2d0f91 0x23ee28988cd1212 0x15f42df85bd0121) (w 0x235e17e88d68123 0x241a66ec41d0ae1 0xcc4225441d883a 0x7c06543f987f2)) (q (w 0x33064958cc0920f 0x10762ea841d0bad 0x99a691c1b30939 0x83c5704d278d3e) (w 0x34e6268851c9a5b 0x24ee041893b13cd 0x18ca6a3c1d50e81 0x70c6324005800a)))) (q (q (q (w 0x3040bf4c658116 0x356e55b87b49aa7 0x170a6aec5ab0ca1 0x2022573c28515ce) (w 0x35863e98d5f846a 0x7541fd89211505 0x2adc3f74d63824e 0x2ade06b8d5b1ac6)) (q (w 0xe5a4c5c98b0b85 0x25f26adc35f0172 0xfec54188db0d3e 0x28741548bbc9ac7) (w 0x35c3cd8d630476 0x23c4834bbd956e 0x9846ae8bbc920f 0x33943814d638b9a))) (q (q (w 0xeb45224ce587f6 0x359636287e4948b 0x14278818f0345 0x273c016832d15a6) (w 0x2b44f480c9011e 0x2c2431486310c9a 0x2e5c5ae8baf03aa 0x22e4316868b0dba)) (q (w 0x16ac2e3876b0eca 0x112c5a682450486 0x28e420c83fb024e 0x171c46e8bc4831f) (w 0x28e420c818f1aca 0xfec2d5820f19ca 0x98455b8d630476 0x17341308bbd0b9a))))) (q (q (q (q (w 0x5e00b864e831f 0x1dfc39981ed0b69 0xcb611a87988347 0x279c1af8c651439) (w 0x193e04c85b58172 0x14640d884d50a39 0x15dc14089a7083a 0x1b743478a3506e2)) (q (w 0x1da43848c610eca 0x16ac12085d5082e 0xfec541875f1212 0xcb4013824114ae) (w 0x24243d18b47011a 0x2a0c3d5875f148a 0x35c3bd87a10552 0x63c0ab85cd04c2))) (q (q (w 0x1bc00b437187f6 0x1a7c32a8b9713d2 0x112c046841912e2 0x33940fa8b4d1472) (w 0x49c1fd8243048a 0x55c1b8806f8ca2 0x1ed21b8c5ab031e 0x173406b841794c6)) (q (w 0xdc61b883fb04c2 0x1f4a037c5ab00dd 0x1bc1b8441d8132 0x83c037c18f02ae) (w 0x173413080d7082e 0x5c064437187f6 0x18b45e28b9702fa 0xaa4541876b1172)))) (q (q (q (w 0x21943f7812707f6 0x90c10783fb14c6 0xdc4037818f048a 0x1f2a037c3711aba) (w 0x904400817d846a 0x48c314418f80de 0x18840d8890706e3 0x134c06f81ed044a)) (q (w 0x9842da887b0846 0x20b43c788550b9a 0x7bc5db8665004e 0x1bb43668bb7168e) (w 0x2a0c495850107ee 0x195c52b85d51822 0x1a84347890911b6 0x99c11a869d0d3e))) (q (q (w 0x20b442a85ab0f96 0x35c3d6818f03aa 0x105e2e6826100de 0x75420b8b631119) (w 0x17120c7c06f031e 0x1a4446d89a70332 0x63c3f344178b56 0x13d44af418f80de)) (q (w 0x301425044d582c2 0x2c5228cc2a714da 0x317c3d7451d89f2 0x289c49287a30f56) (w 0x2b1c3d986051466 0x2492348c8cd1212 0x10bc3d987af0c0a 0x1c3c3af85c509f2)))))) (q (q (q (q (q (w 0x1a462d581690d22 0x1ebc153817b14d9 0x289c49287a30f56 0x22ea399c6051466) (w 0x171a4afc605097a 0xd3c0cb497187ee 0x50405786c2934f 0x27c6a246c38786)) (q (w 0x21243e983c10282 0x324c0bb81fe93cf 0x2bc069803300aa 0x27a63e98141013e) (w 0xa142798bdd193d 0x1f442d587cd1473 0x181462281570d86 0x1f4a361c18f13ae))) (q (q (w 0x5846904a45813e 0xa1455bc97909fa 0x1b0c3f78895158f 0x2d8e04f87ce95a7) (w 0x1f3c057814101a9 0x63c1e188a716c6 0x5d46ac825e96c7 0x2bc5f28203021e)) (q (w 0xad42e68261148a 0x2b4e5698b631136 0x1fbc3d383c30b49 0x36c0598cea8f4f) (w 0x36e1e0813901aa 0x229a09cc5510711 0x28bc56045518786 0x1c4c4f64a2f919a)))) (q (q (q (w 0x2b064bc84fd0eca 0x2cc25b1c4f90fd9 0x2d1c36e8713011a 0x28e42e281570eca) (w 0x1fb43f486f1050a 0x3840454b318fba 0x78428e40b7816e 0x2b52070c7b30f62)) (q (w 0x24f40704ad583c2 0x144c0ee885c81c3 0x21763f687eb16c6 0x8d43e640e181c2) (w 0x25461df8950927b 0x224a115c5130455 0x8d43e84b6391ee 0x28045898846977b))) (q (q (w 0x1a845c58b138cae 0x9040ea897d16c6 0x8ac2d58bbd004e 0x30c2070c0e1031e) (w 0x2f764be8b6391ba 0x1f3c11a80270482 0x2902070c0e11132 0x2172602c123004a)) (q (w 0x3fc69840e181c2 0x2d5a07fcbcf04d2 0x2832487cb39121e 0x382506c0230052) (w 0xa40c340e1841e 0x31142a8816698cb 0x63c01382350f32 0x324e107824101c2))))) (q (q (q (q (w 0x30c2672c16902fd 0x2d8c1334d2191b6 0x324e6498bdc96c7 0x86c3d385510d85) (w 0x324c3cd818f0b1e 0x2d5450646c381c2 0x2c9a061c0150186 0x289406181870032)) (q (w 0x1a04122824302b6 0x2f143b287130dba 0x17143b588b904de 0x1e9e27981e10b56) (w 0x229c4a88cb518d1 0xd8c49e820f164f 0x1e9c12080270b9a 0x3840c7843b092e))) (q (q (w 0x1522361cbdd0d86 0x1b7436581870186 0x1dac3b287670d02 0x78448786c28f4f) (w 0x2b2459846c38b56 0x17341b1820f164e 0x384361818f0b56 0x22e407f8a568d87)) (q (w 0x243e3af876b1212 0x2b244498ac7108d 0x17341b1820f164e 0x1b0c3f6818f16ab) (w 0x280457c40e181c2 0x1a8413346c38cae 0x53c5c34af98d86 0x2e6608e8b98970f)))) (q (q (q (w 0x28743d880a70e65 0x63c30289d7041e 0x2f760c7895f0476 0x169e1e1821b0b4d) (w 0x1ccc05386910409 0x18144eb820f0f62 0x257c0708bdd031e 0x22ea348c0e1031e)) (q (w 0x130c399c18f0c0a 0x34ac0bd838897bb 0x5ee1a787cf0f82 0x29c11a87cd0f92) (w 0x63c1078a1d144e 0x181412080270476 0x28bc35b4c93831e 0xa414282bf014e))) (q (q (w 0x1f043e68d2b02f6 0x23dc422417b8f9e 0x1a8265ac5ab158e 0x75457c4d2b8d86) (w 0x32d410788430052 0x324e34880e11926 0x53c31488c113a5 0x22e43168681178a)) (q (w 0x1a040ea86f713a7 0x3845ee8c92996b 0xefc5f382de97bb 0x63c0708bdd05bf) (w 0x1cca348c691017a 0x1a460708691097a 0x1fa2399c60513ad 0x22ec3f584c31582)))))))) (q (q (q (q (q (q (q (w 0x63c3ee860512be 0x63c348873305be 0xc7c56c40e181c2 0x21441a7831d0642) (w 0x255467489a88d23 0x2be24aac6e30ed6 0x4741b84ac183c2 0x1b945288a2e86e3)) (q (w 0x139c2ac4a2f854e 0x278c51786d894a3 0x1fec5a346d9869e 0x1b64517808d0e1e) (w 0x1b661a7828508c6 0x170a3fdc20d1429 0x201a4f1c3ff09f6 0x22e43e8823515ba))) (q (q (w 0x1fb444f89d50eb2 0x201a50ac0e10456 0x243256cc2350482 0x2f7611d8af9841a) (w 0x2f9e2c98d210e9d 0x3843da8bdd16c5 0x33a600a8d2e9927 0x324e0f08be71925)) (q (w 0x324c690cbe70fdd 0x53c0b94c9381c2 0x13e45c787a70186 0x1d9436e876b0d02) (w 0x2f141378b090ce6 0x914618876b1172 0x21943ca81e10486 0x63c21d8b630b56)))) (q (q (q (w 0x322584c1e101c2 0x2f9c5844b0f961e 0x322584cc93142a 0x2c24690402d805a) (w 0x3fc2eb4b0981c2 0x1d343ac89091172 0x201a5f3c59501ff 0x34e42ea4c93846a)) (q (w 0x26a41ff83f715b2 0x22e446d8a63179e 0x1d343ac874f1212 0x20cc44f85950fa2) (w 0x3842d58b090fda 0x7745b14a15942a 0x25d4091820695b3 0x2d0459f8ba2840f))) (q (q (w 0x108c0d68cc09613 0x22e452b85d504ce 0x16543a687591212 0x2a0c1fb83ff0b56) (w 0x99c0d686fe967f 0x22e40c7843b167e 0x17543a788db0eb2 0x1bfe2d5874d1212)) (q (w 0x61a05dc0bb00bd 0x5400c877f03c2 0xc46188829e967f 0x317a57dc5ff15f5) (w 0x6c5624b418b1a 0x269e2c689a6958b 0x12087c115021d 0x163435e400580c6))))) (q (q (q (q (w 0x4562c488fa80c7 0x22aa28cc58d0a31 0x180468346bd8636 0x23ee2c68a7e9157) (w 0x246a506c0151419 0x1f6c0d1491b87ea 0x1600a80048347 0x28224fac4f313e9)) (q (w 0x76426a4a098b0a 0x283618d8a0c89ab 0x68a53fc1cd1981 0xd441ee41a38fbe) (w 0x2d8e2368ace87bb 0x2e3a62fc3b11aa9 0x15443074cc18666 0xec469e4d079246))) (q (q (w 0x20241208ad89a43 0x2b8a698c5831a5f 0x8ec3624d39846a 0x173429b8a151a72) (w 0x28546988ad9041e 0x2e40714d318a6e 0x1f4c2e68b1d083a 0x34c429b8a150b06)) (q (w 0x14dc50a85831a5e 0xcb44ef8d4a81c7 0x3845ee87b4883b 0x1ed4107841c9a5f) (w 0x162c12088090476 0x34c4106841c9a63 0x904404858b0476 0x3846ac441d9a5e)))) (q (q (q (w 0x104c54e89e89a5f 0x50410685cd04c2 0x279a4f4c7b50fa6 0x175c3bb86d5134e) (w 0x243c2e383f113d2 0x227c0c7843b0fde 0x834432879501c6 0x16cc070889b0f6a)) (q (w 0x1076697841d1012 0x220c1d58a451a79 0x1ed4106818f083a 0x25406d441d81c2) (w 0x2124469820d02ea 0x3840c7849715a6 0x3843da841d041a 0x5b428d81b881b7))) (q (q (w 0x317c44041b98316 0xac408c441d8f66 0x25b447e86050992 0x46666488a90762) (w 0x28ac046832d0b69 0x98467187ad07f6 0x305228dc5690aca 0x1b74256836b0a96)) (q (w 0x2f2c43e876508da 0x1e34428836707f6 0x1f94686887b1056 0x146c4ad8c9d0762) (w 0x12f44af88fd1176 0x38c2e6841d0232 0x36c2c585690aca 0x8b45b1441d841e)))))) (q (q (q (q (q (w 0xd9a116c10f04be 0x225443288350f2a 0x1fbc04a8175045a 0x2f94101888d1092) (w 0x355c1d583af041a 0x1ed458e889b016a 0x36c2b28589083a 0x127a06dc5cd04c2)) (q (w 0x3fa00dc01b0032 0x33a450740ff8482 0x25f45c9823b048a 0x2f3c0c7843b03aa) (w 0x1d344848b390b06 0x160c3ac88b90d02 0x3534116c9d50b56 0x1bfc2ca441d81b6))) (q (q (w 0x1f6c3eb82410a37 0x10742c187df0efe 0x2f9a116c0db045a 0x8d43ce841d8482) (w 0x160c0c7843b0f32 0x1e6c2d587a50ef6 0x164c609874e8dff 0x8024f3c583121f)) (q (w 0x8ec1228ce919ca 0x7544be8b93179e 0x24f24f4c6811172 0x3fc3dd493d93ce) (w 0x1d344848b390efa 0x107440140ff8b56 0x24f44f388590f22 0x160c2d5818f0876)))) (q (q (q (w 0x55c5fa89a8883b 0x1d643a789e911b6 0x8d43e187cf0b32 0x7d40ab89e8927b) (w 0x3fc484809f1672 0x24f42ca874d0eb2 0x63c21d85ab083a 0x3fe37f8583142a)) (q (w 0xe2a20ec605180d 0x18c36a816902f2 0x264c15384190eee 0x1e8c3d685b50f56) (w 0x8ac3d98c7f083a 0x29411a879d0482 0x9843d487b50f32 0x16242d580db0b9a))) (q (q (w 0x2bc03a40639a7e 0x21dc0bcc0a3076e 0xadc54983828dff 0xd5c64f87ab19c6) (w 0x7d45fb8157069a 0x1d943728713013a 0x145c19783370ebe 0x2aac2f2867d0a1e)) (q (w 0xed43d188a70f5e 0x1dec2d585cd1592 0x1eba19bc1e10f42 0xee449187a3194e) (w 0xcdc68887ad0c1e 0x16ac2e682610f66 0x1e746338afc866f 0x134a28bc799046a))))) (q (q (q (q (w 0x15dc2e285c70606 0x29c13583870242 0x1b543ce808b0482 0xfb445c869311b6) (w 0xdd41e888f50b7e 0x1de43b8877706e6 0x14945ed848f181e 0x12b40ea850b0a96)) (q (w 0x106428b87af08da 0x32dc2d087ab19c6 0x12f468887ad157a 0x1ed43d8833712be) (w 0x9843d487a10f4a 0x18c2d580db0b9a 0x60c0b48ca0866f 0x327c23d82bb08c2))) (q (q (w 0x1d940ab86810e26 0x171441e8c450ed6 0x13cc564850b144a 0x21c443981e11556) (w 0x232215dc5ab10ea 0xaee15d83758146 0x36c15d837510ed 0x21ca15dc33700c6)) (q (w 0x1bfc4eb8d0701e2 0x36c2e682610576 0x1112031c33700c6 0x11162d182bb8762) (w 0x134e58e83a51aad 0x183c2c5844510ee 0x1734130806301ae 0x3442031c33701b6)))) (q (q (q (w 0x35c2c581190576 0x35a08cc5cd0e66 0x46443b817909a6 0x1734130833700c6) (w 0x3c4464406381b6 0x1e6a08cc0a311b2 0x3c40b3417980c6 0x18c08c87e28577)) (q (w 0x18c3f780db02f2 0x36e0ea8cb080c7 0x1ed208cc3d31259 0x18e031820f041a) (w 0x33fa0bcc605124d 0xcde2e68d0f01c6 0x2fec33d88db1351 0x1f8c43a844589e6))) (q (q (w 0x134e070883d10e2 0x1f8c279870d08f5 0x145e071883d10e2 0x1fb42f2cb551131) (w 0x159c2c4851710ea 0x5843f144d389a6 0x5843f6451790e2 0x134c28b80e31126)) (q (w 0x257c47b887289a7 0x21c407087e30b56 0x145e03184d301c2 0x83c4af8a271151) (w 0x173428b86938c0a 0x89a269c06309a6 0x21bc2d5822789fa 0x134c07088710fc6))))))) (q (q (q (q (q (q (w 0x89c420451780c6 0x221a37fc565158e 0x119a37fc6ff0b9e 0x1f743f3828507f6) (w 0x18c2b486ff0fd2 0x1f8c113886e88cf 0x18c23386ff90e2 0x119e26985170aca)) (q (w 0x134e1e983530705 0x308a28bc41911c1 0x2fac57882eb07be 0x612386c3a306ae) (w 0x8ec0b482691186 0x1cce1078a1d040a 0x8d4404824101b5 0x24a249ec7c91187))) (q (q (w 0x10743e88929814a 0x320220ec20f076a 0x324122865511b6 0x73c0ef80a711c2) (w 0x1f2c50187330832 0x1f0c2c5802915ee 0x111420e88c30efa 0x77e49e8c4100c6)) (q (w 0x119c0ef8277156d 0x195668882b083bf 0x1112386c3a30e1a 0x181450c87d102c2) (w 0x984107870d1266 0xd5c1d180630b9a 0x1f020efc1df08ce 0x1ee20efc1df1186)))) (q (q (q (w 0x1d7a222c3b51252 0x1f944bc8d511522 0x77c23384450fce 0xe8c50c87b8888b) (w 0x1734130870d06ae 0x77e0ef8467088a 0x11162248bfd0581 0x1074560823519cd)) (q (w 0xa43e68063041e 0x290220ec84300c6 0x2874461c0a703aa 0x49c20c88e10476) (w 0x21f42c5841d110e 0x1fa442180630052 0x28643e6441d88ce 0xd5c1d182610e1a))) (q (q (w 0x77c233841d0b9a 0xc6c18e844483bf 0x119e3028c08883b 0x384386c2350f8d) (w 0xcde1d48467066e 0x5e45de80e30e19 0x2c9c4394337866e 0x173443a820f15aa)) (q (w 0x16242f2493d8b56 0x179607180e10fda 0x119c2f2893d0fc5 0x77c19b88090482) (w 0x3842e7817c866f 0x287409388c288cf 0x20f443787e30052 0x5f2233c23b08ce))))) (q (q (q (q (w 0x25f2461c5ab0ca2 0xa409381d517e6 0x230c41e886f0fc6 0x2edc2da446788ce) (w 0x984328887b041e 0x3842c585ab0b9a 0x23410785b49187 0x195c6518bf910da)) (q (w 0x9a434e86a11212 0x20f443787e3024e 0x119c40482411186 0xcdc03185cd04c2) (w 0x119e11a87ce866f 0x1b0a2dacbbd0456 0x211435088c38052 0x16ac0f08ad504ce))) (q (q (w 0x229c2da493d841e 0x77c1da8179041e 0x2c4c35045b5866e 0x9040ea8add127a) (w 0x229c4048063041e 0x229c42e81df041e 0x77c0bc81df041e 0x5e62da8337076a)) (q (w 0x287c57b8b011481 0x8d411d87b903aa 0x2b8c28b87c88b6b 0x16d40be82350b9a) (w 0x11a424d45178746 0x21762df8c0e8b6b 0x83c0ea8d2b15b9 0x1cca49ec8410052)))) (q (q (q (w 0x19145a380a702ae 0x20fc5fc8029011a 0x238435084190cae 0x22a449e812716e6) (w 0x2b7a399c2410b9a 0x24f612085cd19fa 0x20fc01481d517ad 0x242432b8a0115fa)) (q (w 0x49c5b9869d0d42 0x12b42858241127a 0x16ac39984b908da 0x15dc20b4733855e) (w 0x92c10180a7070e 0x122c24689250aba 0x7243f6832b016e 0x9ac523844906fa))) (q (q (w 0x1b543848b4706b6 0x83c05283f11172 0x24d43bc87710eee 0x162c20c8afd0f72) (w 0x1f743f387e5024e 0x9042d582610e66 0xe8c28b880904d7 0x5e419b81df00c6)) (q (w 0x8d42618c2c8893 0x23d228bc17d11fa 0x14944c38c0f0b7e 0x24fc256860f0a96) (w 0xabc28b84b908da 0x245228bc5cd04c2 0xd5c15884390106 0x173413085171a22)))))) (q (q (q (q (q (w 0x9ac32a8c528873 0x202421c85cd04c2 0x77c03184490872 0x123a0bcc179066e) (w 0x1b3c19f41df8a0a 0x16ac47b426b8c76 0xcfe0bc8d58866f 0x202412080db1129)) (q (w 0x5e43f78179067e 0x2ee466e80ac8873 0xfdc1a88a2a815b 0x1a045c280c68893) (w 0x173c03745178c5a 0x13c4366406f911a 0x241c310454b8a02 0x1554533889a8cab))) (q (q (w 0xdc422c8457185e 0x53c37686550236 0x142c181854b07e2 0x2a0c4958413083e) (w 0x280452b85d51352 0x1a8448488db0cae 0x75456e869d0d3e 0x10e44328795106a)) (q (w 0x38c44f88490052 0x9043f78651111a 0x18c2d5833f1012 0x2c7415783cb02f2) (w 0x21dc05e85cd1106 0x8a221cc17900c6 0xa432286550202 0x62c2b882208203)))) (q (q (q (w 0x40408e8371084a 0xfdc36686ed0df2 0x26a4541892b0606 0x1a3c48488db0cae) (w 0x2b7434e869f0d42 0xe042d582410ca2 0x1e5441a88770872 0x18c3f7884910ca)) (q (w 0x10960bc833f1012 0x2a0c49583030d91 0x295c20f84399352 0x1a7c48488db15fa) (w 0x2c741208add0d3a 0x219441a85cd1106 0x5e419f88090fde 0x2b222bc42506c6))) (q (q (w 0x23e41fa86450c9a 0xde41cf888d024e 0x26a4541830307e2 0xa42d588351256) (w 0x1a3c1ab83810482 0x1a7c46d869d1212 0x219456e87d3014a 0x202442487ef00c6)) (q (w 0x109422b8179067e 0x5e61fa854a815b 0x2a0c18183d317a9 0x34ac136433f9352) (w 0x1096093876c84db 0xac222bc20f1265 0x9042124555914e 0x167c2f287c6884b))))) (q (q (q (q (w 0x17922b8c0ad046a 0x18c05e80ad05be 0x167c56c88748b3f 0x2b403180bd05be) (w 0x15c62b888090482 0x83c1158ac91121 0x23f2115c0ad12f2 0x77465487cf0982)) (q (w 0xefc11a87cd0fa2 0x18c05e80ad05be 0x17960b084808b3f 0x99c34f88db0455) (w 0x36c3f6422b83ba 0x2b416f822b1126 0x20241208063017a 0x7c44a8422b8b3e))) (q (q (w 0x167e26383bf1552 0x8ac2cf81ef12a1 0x19f2115c571015a 0x173c67e45718b56) (w 0x1bfc070c5cd01c2 0xeb411580630b56 0x132447e859f815a 0x2b42e682610c1e)) (q (w 0x167c4a045cf8456 0x1324223859f8b9e 0x173411582610c1e 0xee44a045cf815a) (w 0x167e2e7859f015a 0x10942e7c70d1011 0x18c070886d10de 0x167c0568d2d0456)))) (q (q (q (w 0x8ae26388fc81c3 0x3842cf80ad0772 0x10960ee87ec81c3 0x83c46581c30b39) (w 0x19722cec8cb02ee 0x31cc16b459f8afe 0x2f1449642dd85ba 0xb7614c82dc8c8b)) (q (w 0x24ea326c29505e9 0x131c16e4655841e 0x30452142dd8772 0x9bc5628a6d014e) (w 0x1b9445c8681178a 0x25e40b0875f0ed6 0x91412181d511ee 0x18c2d580ad056a))) (q (q (w 0x17340708b1d1106 0x1d1c0f689ce8d9f 0x1b3c06d46ff9456 0x1fba367c0e10fde) (w 0x22544bd889b066e 0xcde05683a701c2 0x1b3a06dc0db0fdd 0x38443b8895066e)) (q (w 0x38443b806300de 0x3841208d60866f 0x1cce0708d588d9f 0x2d9c58481b91135) (w 0x227c262886512aa 0x22e40ea80ad01c6 0x24ac3508657116e 0x1a7c46d8a8307fe))))))))) (q (q (q (q (q (q (q (q (w 0x2c7452b80631106 0x1a7448485cd01c2 0x8a431040e392fa 0x108c071808f01be) (w 0x17344418b1d14ae 0x242434780630f2a 0x26a42a586650d3a 0x1a7c46d8a8307ee)) (q (w 0x38441a886512fa 0x104c2c48a5681c7 0xe9c4bd8d5b1136 0x25f434e890901c6) (w 0x202436780e1015a 0x21dc07087ef0e66 0x21dc03780e1066e 0x36a037c0e100c6))) (q (q (w 0x1f4a06dc0e10d9e 0x1bc05683b31252 0x2744bb40e381c2 0x38406d88948373) (w 0x106436788e081b7 0x17341d08883163a 0x18c071888d015a 0xdea114c06f01c2)) (q (w 0x328c6358337813a 0x1b3c5b9869d1212 0x22341b180630452 0x36c14c80e101c6) (w 0x1d32031c06f015a 0x8344ef406f9842 0x36e6a587fe815b 0x160c070c4fd1161)))) (q (q (q (w 0x3fa071c5ab00c6 0x3fe031820d045a 0x38c3d788710fd2 0x35c0c787a881c7) (w 0x18c2c185cd04c2 0x90407f87d6831f 0x8b61fb8b888453 0x152c3d0877b1781)) (q (w 0x26a45418ce907ee 0x22e434088db1726 0x10ec2ca87590e9e 0x1e840318583031e) (w 0x75412182450f4a 0xa5c17a44238f36 0x160c211851a8ccb 0x1e943d0877b00c6))) (q (q (w 0x146e3c286ec8847 0x2cf40968a8b0cd2 0x9a449581db039a 0x242445c88db04ce) (w 0x1d643a783f707fe 0x160c2ca8a630e9a 0x3532334c5ab00c6 0x108c114842301fe)) (q (w 0x1d344848b3881ff 0x18c2c185950cd2 0x63c21d80ff0b56 0x298c24a89a881ff) (w 0x2e4c0ed87df0fb6 0x18b445c826f16ba 0x16543a788db0eb2 0x90c12280630b06))))) (q (q (q (q (w 0x8a611a8bd2831f 0x298c49583f707fe 0x160c2ca874f11b6 0x48c121824500c6) (w 0x16ac59c418f831e 0x6b42688228892b 0x26a42ea83f707fe 0x1d3c46d85ab14c6)) (q (w 0x99c035874d1212 0x22e40c78269023a 0x18c2c185950eb2 0x46c02087d6831f) (w 0x24ac53f82068453 0x160c2ca874f11b6 0xfdc1ff824500c6 0x9043c087f514c6))) (q (q (w 0x16543a68909092a 0x81e0c780630b06 0x2e8c04781a30fad 0xffc0d684d10082) (w 0x26a42ea83f107ee 0xd8c05e85ab14c6 0x236c45b862d0d1e 0x1d3448484950e9e)) (q (w 0x46c133806b031e 0x22e41038269023a 0x18c2c185950eb2 0x68e2d78970831f) (w 0x265a02ec3ff00b9 0xbfc30f42078bfe 0x172c5388baf0b5a 0x236c0d188b70b8e)))) (q (q (q (w 0x268c0aa88b48cd3 0x2d2449641558346 0xfdc1ee46cf8892 0x17ec4cb43dd8b5e) (w 0xffc27d85ca8e67 0x13ee0d18b5f125a 0x9344e2851b0d29 0x1f4410387ca8a37)) (q (w 0x87c11a80db0faa 0x20ac10388328d2b 0x1fc2103c82d106e 0x161c5b447478b76) (w 0x1e161fd86948edb 0x146c083810b0eda 0x68c10f823b07fe 0xc9a465c7471256))) (q (q (w 0x1abc14881710a3e 0x1c0aa86750e6a 0x32406282e70d8e 0x41c466862d04ee) (w 0x1d343ac86db0092 0x66c0cc85950a36 0x15942b6850109fa 0x24ac46585c70b96)) (q (w 0x75407d821f0346 0x1e0c781dd03b6 0x2312024c7470f09 0x75c0ce4007800e) (w 0x1a142a586390072 0x15942e285010346 0x241c34f88db12ea 0x55613786a10cae)))))) (q (q (q (q (q (w 0x55441b85bb040d 0x171c5e584f90092 0x15942c388db0b8a 0x6bc13789750d3e) (w 0x1c02580450356 0x172a003c23b031e 0x192c51140498a02 0x1da4316870916ba)) (q (w 0x7546a6404b8ed6 0x325c4cb888282ab 0xb7c5808bd682e3 0x2f43e887cb0fa6) (w 0xffc2808a2c8333 0x1c11a8198833b 0x9bc3508a010cae 0x2a920cccd4d02aa))) (q (q (w 0x152c31086c70d5e 0x32cc5d78a7109fa 0x2d74483819907f6 0x280432b88b71a9a) (w 0x236c49581a30d42 0x5540ce826f0d3e 0x1f2c39987d28333 0x87c11a80db0faa)) (q (w 0x223454c888281b7 0x8ec0c780da833b 0x17ec0538a2881b7 0x1f543e587d3143a) (w 0x17142d480db046a 0x66427c8cb31936 0x1a7434f86e511b6 0x63c003815504de)))) (q (q (q (w 0x138c0df40078476 0x5560e085f081b7 0x6840cf800d0071 0x66611a87d4801b) (w 0x18dc01c41bf8b76 0xffc180836a8073 0x57c0ac80390383 0x1a2c36e81a1033e)) (q (w 0xe61a7876b0eca 0x2142f880db0461 0x83c50e85fb0402 0x8d43ea8af70fa6) (w 0x1c11d818f037e 0x1261ff804881b7 0x75e415878d1259 0x12436686390019))) (q (q (w 0x1a2c46d81a31256 0x27143ac874f035e 0x1efc3be859909f2 0x8ec0c782350d2a) (w 0x49c091811d043e 0x76e06d800704c6 0x1f346468a5f02ed 0x13f405382a50fa2)) (q (w 0x343b68c3909f2 0x1b3437c8639084e 0x8d43ea87bf0dda 0x1244e281a7035e) (w 0x236c69281a31256 0x1d643a786e50d16 0xe042c385950e9a 0x47410f818f03b6))))) (q (q (q (q (w 0x1c13181270246 0x319442541db81b6 0x13f4450889714ca 0x236c3a385c509f2) (w 0x16643ac874f0d02 0x1e5c63689c50366 0x16a42dd85bd0b7e 0x87c0c781db0af6)) (q (w 0x1c1318123023a 0x30428b400781b6 0x2aec61c40db817e 0x326c2ca41db8b0e) (w 0x8c646d8905040f 0x1e00382350f85 0x6440c689cf0d9d 0x70400643278b62))) (q (q (w 0xdc431a83270342 0x1b743b5868b0246 0x6862d885c50eca 0x142c27c81dd0e49) (w 0x10ec1c0819d02e2 0x141414b831682e3 0xf2c3f788f7112a 0xd0c206803b08be)) (q (w 0x226c4098c7700be 0x14a429685270862 0x227c2f985f117c2 0x24820cec43b192e) (w 0x7740e0c5c50342 0xd3c0ce84e389f2 0xd8c05e81711106 0x1e5441a85b1031e)))) (q (q (q (w 0x23c4e9417190ca 0x1b7451280c30a2e 0x1dac45c826f0eca 0x2022061c1e10b8a) (w 0x2e543f7417182e2 0xfec2e3876b1172 0x16c40b8819d911a 0x7020b8c7d31012)) (q (w 0x128c0bb451789f2 0x83c45d8201038a 0x250228dc5fb0be2 0x16fe50e85f3071e) (w 0x10dc26482f30a65 0x2fa408b84a30792 0x17cc2f888bb1282 0x128e1078201143a))) (q (q (w 0xd8c25185f90fd9 0xfe43194621817a 0x1a2c38481a51262 0x2d1c3b5876902ae) (w 0x13e4046808f0b8e 0x240409383fb03ba 0x1f943f387df0efe 0x146c2d88af30c42)) (q (w 0x2e52310c1711012 0x16c444583fb11be 0x22e43d3826e8c6f 0x18e627c85c50ed6) (w 0x18dc2e081e110aa 0x16fc2fc864b8b62 0x1a56107820102d2 0x21ec27c834f0381))))))) (q (q (q (q (q (q (w 0x78442a882d0f1e 0x17e42d886370b82 0x146c31086950946 0x8ec1b180bd02e2) (w 0x1c404823f047a 0x103401d80f682e3 0x21404187d31026 0x63c3f841c180be)) (q (w 0x128c0f086388947 0x21a451386051142 0x152a251c43b031e 0x188c0d0876b0346) (w 0xa46028a41196a 0x1e5c4a083bf1096 0xd3c0c7883710d2 0x145c450451b83aa))) (q (q (w 0x1fc40ea851b0c0a 0x16c42518885069e 0x20dc43487971012 0x8040b48a1d014e) (w 0x145e0c788a3041e 0x1dac45c8b950fe1 0x146e44783fb0b8e 0x63c40485b10a2e)) (q (w 0x188636c88848a2f 0x8f411f81710a2d 0x5c6003823b1012 0x17449681d31785) (w 0x22e446d81a31332 0x24b20e9c7590e9e 0x145e4958a7f1786 0x17cc2f8843113e1)))) (q (q (q (w 0x2d3c3eb46398bfe 0x18e4367c8070d2b 0x5c44e280610246 0x1fe43c0823b031e) (w 0x17fc36746f9800e 0x42c3b687ff132e 0x1c11d80fd020e 0x8a44ba410782e2)) (q (w 0x1ffc293858711e2 0x2f42ff89970be2 0x31943eb46cf86c6 0x151c37686d10676) (w 0x1b2c0d1899900ba 0x1d3c3aa868111b6 0x1fd43fc8b2b0eb2 0x6ac21d86cf100e))) (q (q (w 0x1be402281b70366 0x8ec0b88007020e 0x1c0c4cd8b96820f 0x93434b86690d3e) (w 0xfec093818f138a 0x1a7c46d8bca8cd3 0x1a5e0938b9712ea 0x12c5118bcb1a25)) (q (w 0x6ac33480430216 0x2004093818f0d2e 0x1e043fc81070097 0x29fa083c171000e) (w 0x1f02334c0410fb6 0x269c18b87cd052e 0x1f243e787c509f6 0x19a40a280710f7e))))) (q (q (q (q (w 0xd2c0d1806106c6 0xc7461c885080e3 0x76c13c851689f7 0x46c02081a30fca) (w 0x139c27d807104de 0x171c2e283f107fe 0x1b9445c88db1a4a 0x16543a687590e9e)) (q (w 0x104c2948527198a 0x265c2f985f117c2 0xd8c05e85ff0c72 0x29fa038c5b10b1e) (w 0x1a5e0d186699066 0x18bc00b82bd0059 0x18ec13c800104ee 0x7940e98b4f0a7a))) (q (q (w 0x1d6431683810d2e 0x1d5c35f874f11b6 0x21845a787de8003 0x17141ff8b5d0002) (w 0x1d3c31688db0b8e 0x1c42d885990eb2 0x22045a787e48003 0x2184334402d8b0e)) (q (w 0xffc0ee81e58346 0x1b9446d8d250b8e 0xb42ca874d0e9e 0x603885b10002) (w 0x34243f688130081 0x4462402d9132 0x10142068b028003 0x17dc44c802d0a5e)))) (q (q (q (w 0xfc402087ec805b 0x1d3c46d85c70a7b 0x1f4401685850b2a 0x10b45d4802d86c6) (w 0x46c03885b1017a 0x14f453d462f8002 0x1db43a780bf116e 0xb42c384130b2a)) (q (w 0x46c1b180bd1102 0x1c4000862f1752 0x1e3c28b40018b62 0xfec1ff8855105a) (w 0x22e446d81a30b8e 0x16c42cc87590e9e 0x8f411f8001005b 0x5c4003823b020e))) (q (q (w 0x171c1ff85168003 0x1d3c45c88db0346 0x20dc43487970eb2 0x16640c7880b0b62) (w 0x202c11e823f00e3 0x1c0c781710002 0x15f44ca8c908003 0x103446a4107885a)) (q (w 0x2ec3e981719026 0x17d4294852d020e 0x16e463b889f192e 0x10b421d818f0b6e) (w 0x83c2fd8a268a7b 0x68c4cc86448c5f 0x19ec50088db0d42 0xe9c63288488c77)))))) (q (q (q (q (q (w 0x15f4104839702d2 0x78431d80b9085a 0x31dc3f7853d05ee 0x18bc41a879510ca) (w 0x42db85b90476 0x1c404823f047a 0x104c65685da872f 0x1a04137811b08b6)) (q (w 0x1d7c3b586e51172 0x188a29ec3431106 0x6ec02f854b00c2 0x20d421885e70abe) (w 0x31dc1a188650f2a 0x18ee27385b90b6e 0x17d422d852d1025 0x14f6662853c8c8b))) (q (q (w 0x14f456b84e70341 0x9bc08d845f0796 0xd8c05e876b1172 0xd0c4328795106a) (w 0x220c1a787d3081a 0x6862dc85b718ee 0x6840d1863b0b89 0x20242d4816903aa)) (q (w 0x331415289b08343 0x14f61a785db070a 0x68c2e286230a95 0x1b9c45c88db178a) (w 0x824053853d0dde 0x103432284130342 0x227c64b83430fa6 0x219463b88830fde)))) (q (q (q (w 0x16e42d488350f2a 0x68621d818f0b6e 0x214c3f586d90fd1 0x1f943ee895f124a) (w 0x5ea31dc20f0fda 0x2494572417b90ae 0x19a62fd820f143a 0x68c024892b0d99)) (q (w 0x32d4602876b0c46 0x2204423802903aa 0x19a43c9883310c2 0x29c4a083bf0c76) (w 0x6860d08a1d0bf6 0x220c3f784f90185 0x16a441a879510ca 0x8fc1cb81a10876))) (q (q (w 0x1c0008809047a 0x13e462c40c38476 0x214c3f582a70712 0x1f74598834f1246) (w 0x19a610785370fca 0x2e9234bca0d171d 0x78434b8aff0ed6 0xbd234bc20f05ee)) (q (w 0x1a5c367c5b70b72 0x29c4a083bf0cd2 0x6840618a1d0bf6 0x8f42d4843b072e) (w 0x8ec0038809047e 0x16a40ce40c38002 0x1f720cec0c30002 0x1fa43b287eb1886))))) (q (q (q (q (w 0x24942e384bd0992 0x1fb41fd85f912ae 0x2bcc1e441a18fce 0x17e44ab84c91282) (w 0x67410781a10c6e 0x16a411d8363017a 0x30c00388090002 0x22342e087ee833b)) (q (w 0x118c0468c4c8343 0x1fac3f486f1164a 0xe045658ae10852 0x2f321cbc3fb041e) (w 0x1a44e780df0326 0xe5c3f28901082a 0x18a43ee86fb0cc6 0x1c2449889f70c82))) (q (q (w 0x1d943b4868f0dba 0x196417b85c70ebe 0x1dfc599812707f6 0x63c3f387df0fb6) (w 0x8040b4864b0a6e 0x67429b81a1041e 0x16e42d4823b0186 0x8fc11e80010b6e)) (q (w 0x1332061c0071012 0x5d4185855f0a0a 0xf2c22f88130376 0x1c620c9c40d0686) (w 0x676217816118ea 0x6861ee89071621 0x1dac3b4862d0d16 0x67c345866e872f)))) (q (q (q (w 0xfdc49684650322 0x1cd429083970b92 0x18407b805101ba 0x264409805f062a) (w 0x67444d817515f6 0x299444a84fd02c2 0xd8c05e81690326 0x21943ca88351012)) (q (w 0x10343f782f7113e 0x40c52d8cc480a3 0x212430d8a65112a 0x32401180290c3a) (w 0x1bbc373862d120e 0x14410480a70a7a 0x191420984310bce 0x20242d4857b081a))) (q (q (w 0xd0c4328795106a 0x227c2dc85b718ee 0x146441834f0fde 0x40e1a1840d0c89) (w 0x1eec18ac5ff085a 0x46c5c94397965e 0x22e447887d70082 0x1ffc2c385950eb2)) (q (w 0x16dc1b180bd072e 0x14a405c8106872f 0x41e2ff842d0bea 0x1f943f4858701c1) (w 0x331427388b081c3 0x204c0dd81750abe 0x64c53280e10082 0x64e20683430b1e)))))))) (q (q (q (q (q (q (w 0x139c2af81c91189 0x10408d80fb0b8a 0x824053876d0fca 0x40c20985e70326) (w 0x15ec1b180bd081a 0x64e1a185ff0b52 0x1efc3be87c30a2d 0x1d3c45c88db0346)) (q (w 0xbdc0c985990eb2 0x8f411f82f5020e 0x16dc2dc8007072e 0x41e000823b0186) (w 0x46c07d81e51189 0xd8c05e840d0082 0x1f443f682f70f26 0x64e08d804081f7))) (q (q (w 0x201c11f80fb0d9d 0x30c0008007020e 0x1e043fc804a81f7 0x12e07d80c3000e) (w 0x12c11e823f0059 0x1a52016c0fb0186 0x30c59581d301fa 0x1fd43fc8781005a)) (q (w 0x8a4462404b800e 0xd8c05e804b0356 0x1c47880070186 0x74a025c0010b6e) (w 0x1a0459f87df0fb6 0x46c5a740fb8eb2 0xfc407d8041020f 0x2f43a788db0b8e)))) (q (q (q (w 0x8f411f859906c6 0x16a4003804b01f7 0x12e01680c30002 0x271459081a70a65) (w 0x104c08588030bea 0x288c49884e709e6 0x1d5c46d87090b86 0x256459587f70e9e)) (q (w 0x2cbc400812707f6 0x8ec0c787810ff2 0x42db85a9000e 0x30c2c7804b0c22) (w 0x3ec016853704c2 0x16a400380c3005a 0x188444b402d8002 0x2494425889d144e))) (q (q (w 0xb7c349895f0c0a 0x138a025c20f017a 0x22842518885069e 0x20dc43487970096) (w 0x8040b4818f1016 0x30e0c7851b041e 0x8fc06180711145 0x16a4016880b047a)) (q (w 0x8ec0c780070002 0x31dc17b892c8003 0x1e41a879510ca 0x32ba016c85103ad) (w 0xc5463b407181fa 0x16e444f88830fa6 0xc7c27d40c38b6e 0x5640b58ab881f7))))) (q (q (q (q (w 0x6ae1a8836c8217 0x29fa0e9c9a50411 0x1a9a0ebc0490346 0x49c32882690aca) (w 0xbd42068b6a83cb 0x1a82114c5ef0a4e 0x13e4133869f0462 0x16dc114423183ba)) (q (w 0x23540b8840518ee 0x5d416341719026 0x14f45c688c0858f 0x5a40b586e50d02) (w 0x10bc0ce870f0e32 0x69c163889b0702 0xe041e5883510ca 0x3312163c363017a))) (q (q (w 0x2a42ed853d02ea 0x104c1c081a700a2 0x2f842db8c770206 0xfc454242df913e) (w 0x8a42db8a5c862b 0x97440988d5080a 0x16dc599422984b6 0xdb65ad826886a3)) (q (w 0xdb20f2c00103c9 0x17fc0b8436d824e 0x37c1fb86fe82e3 0x884112856b0aea) (w 0x7341b8865f064e 0x9a41338b450246 0x1d9434788b90dba 0x42e2875f0ed6)))) (q (q (q (w 0x97406143278b62 0x40408d88d5142e 0x227c64b86b51092 0x171c36684f907e2) (w 0x68c49580490b8a 0x1a8434788db0cae 0x10b44be869d0d3e 0x20d4432818f1106)) (q (w 0x16c4328888d0f2a 0x48c02840c38002 0x17fc29b818f0086 0x223402a8639034e) (w 0x440485b10ca2 0xb1c53288948087 0xe041b180bd0796 0x16dc63b857b0a5a))) (q (q (w 0x17fc5f080550c72 0x99451d82de80a3 0x10c028845f0236 0x16dc63b840d0686) (w 0x7540c780550c72 0x17fc5f085370702 0x20242d88651111a 0x70463b40438002)) (q (w 0x17c4294852703a6 0x682028c5ff17c2 0x1a8435286850cae 0x75400082650d3e) (w 0x19ec6a983848203 0xfdc00341a18dce 0x67c2e481910316 0x4740d0868511b6)))))) (q (q (w 0x226c52682a50202 0x37427e8161033a 0x5a453280f7112a 0x80c10483cb03e2) (w 0x10340e0803b0e56 0x15ec2db8c7705ee 0x204c02f806100a2 0x2f420984310086)) (q (w 0x75441a886506c6 0x1fbc061834f0702 0x194444685ff17c2 0x1f4c11a88090b62) (w 0x3b8002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46733606772761),(1,2435123353312540278788),(2,2878034374361151021065),(3,5030617003534884688113593034719248),(6,90679324412351240842067984),(11,3173191286739758669840),(13,1612353544697692167),(19,16711630906),(21,9740205143287027277828),(22,529870376669163829950157144080),(24,106115221536912),(28,63306674014921071771958989855670796294),(29,5172628540036670242111086882463769),(32,66498742336049359281397801),(36,25502064717),(37,76775977109568873661374489),(43,1441214007528112169),(45,77682671438253253385822356),(46,208914793275469),(47,11678236816),(49,8523808833),(52,2150175607069896720337866078683142),(55,13909376516813084180550),(56,1261042532360593428),(58,972878684850667668),(61,105564995960993),(63,9445818464107210014865),(72,9261296970277437530260),(77,120960776315037),(85,508966137695436848),(86,14429962393),(88,122060287959193),(91,115459392512148),(93,118209178165392),(97,5172628503461609317984158741766169),(102,119307817427097),(104,27649843318),(107,1144037463540572278),(109,130873229952226942108508183),(112,1026938370972917800),(113,1026937271796375576),(115,9408830389920846012573),(120,1157562008801550489),(122,30830486299435568262791184),(124,96725650673923516201844767),(125,1540348728224424015),(127,954832945695694872),(129,633902378027459208861950918813),(131,725146068043964457),(133,1860043274912604195),(135,7379557918178389729428),(138,15237582624166085443646),(140,17614198003342906389431297007769747462),(149,13134545706773861965860),(151,195720251220009),(153,106114550341789),(155,106114550341785),(156,14056950456756967358486),(159,633902378396452638231413375134),(161,13208400238163494576175),(167,1333091880732483592),(169,959382179283705925),(170,1153061709118161067),(173,1603340847750127651),(177,13134536697925339521029),(183,1324083581899038754),(184,5172628540036744173232261442969720),(185,1324114368627269666),(188,15053034109838933213250),(189,38219929798104753821069030573358784537),(190,15033917536),(199,69824693149721),(201,66498742336044959153856545),(203,103367511472574634396368969),(204,17047183486),(206,463926290177925158),(208,566245478750164754806673011103479449788441),(209,25502113877),(213,1531274456948449300),(220,125908578640073),(222,12819243169),(223,16845856894),(233,9445881521098659971222),(235,940860122408545168604809904134),(237,544987237797503046),(239,8892375604550803497156),(242,544988886930563097),(243,132504104607902),(259,208932443201644),(275,4501460470878171373593),(276,633902378027459208861011124264),(277,136904567357641),(278,186923084324932),(280,66528037314622),(291,292183169190877664491053121606),(293,9482702919763586662558),(296,12482773050),(297,12953575568),(302,17114325136),(309,2271867584580155762065474714730502),(310,455581581789201139351200931848),(313,36876406917320993791426633),(318,1153061708514549982),(327,11953868503918762827780),(328,11953940561512800755716),(329,11953940565911115702276),(340,69825498636373),(341,179227241136199),(343,14362935495),(344,15436677319),(345,15436792007),(349,1157562007727415449),(357,12101528030949210136584),(364,545000433681702944),(366,9187509990133503410328),(371,14942340130748496445506),(372,66524816064560),(375,544997681681383465),(376,4169428086951825285193),(378,15705260236),(386,549505682912321621),(388,9445818464106203160752),(389,9445818464106941358256),(392,125357748953229),(394,14832058489),(396,1022594087723430856118126698566),(401,25703686262),(402,38387564223370525770686537),(403,2190710711786916211881746255519750),(404,1441214009675620369),(406,12550602776),(411,118761551708356),(412,9408924973208125767857),(413,12396644407632368042000),(414,15237690713305317564486),(415,940872817384232401550677917745),(420,72845197015620544632070284),(424,1148555908320165928),(426,1824007332880351315),(435,2474704064853026862005289929220102),(436,3099350260651718131716),(438,544988885588361241),(439,4381456082568430915963916080717860),(440,118477608307068424572575750),(442,125358621261977),(461,77682892722613246647271577),(496,995415928669397190),(505,12986944728738533384224),(508,12987016787981436035104),(520,1067476271821963476),(523,15385156548715262394417),(526,3579091732100234346504),(529,7822104104220903350296),(530,131945757810728),(531,12913288357932669026334),(535,195719982784553),(539,1008928926708973726),(540,114852638768779541711798338),(546,29319919473868721944264712),(547,136904768659657),(548,67076316897300),(555,140754200223957),(563,15436570726),(569,1126028565139980498),(586,210015244697679),(594,23690428508),(617,12618104422306761334854),(618,572019281996062761),(619,124826092376219787239112746),(631,127006546272400),(637,12618536781615085559887),(648,1603349094557589572),(652,33249260460541388196724758),(654,69826572509232),(655,13503584177088541573166),(656,13503584177088541540398),(657,13503584176538450182190),(665,1080995317913796782),(666,1144046262788374702),(668,103367511432038389123375129),(674,13577312605488510410769),(677,1837528577391312962),(678,732933349856152019952583647270),(680,9187519006130461671577),(681,25502294075),(682,9187509991782703751352),(683,4464575992130372706340),(696,208915733028965),(700,34155881083301065457475609),(718,136904634204309),(719,124809335472341),(723,1121528813736173721),(730,13208400242012389695558),(735,9445881521099935244478),(743,116556286296122),(744,67078330433649),(748,99136086636484344456749124),(749,12618104422856248696854),(754,1603340847750348841),(774,11007107220),(777,1751936541212590084),(778,14352044320389790793794),(779,1769950939722072068),(780,27203266064685767908704260),(781,1787965338231554052),(782,14610172612439680614406),(783,14794766178158820032578),(785,15089787958356128956422),(786,4464566976133883789332),(787,12138489076939800231958),(788,14462598659850004201478),(789,3514709),(790,3547417),(791,140204444491991),(792,3252489),(793,193141617416327572405648146436),(794,3219725),(797,633900564048384424862712242216),(798,66528037314592),(799,1769964137351905363),(800,14794640053176776130566),(801,128452869835063674763231274),(804,123616244075262640916799494),(806,1053962173867958469),(807,76775976992457145435226269),(808,4501442449882592296985),(810,136904634458261),(811,3449113),(812,549492487162134560),(813,4464440851152175808532),(814,120960776315090),(816,15237560108916392214578),(818,1053968221517455557),(822,886468435639804847612737404950),(825,3252519),(827,3350823),(830,208915397484645),(831,3121509),(832,3547433),(834,3416365),(836,549498531388620812),(837,3547437),(838,3088713),(839,3383611),(840,963840147433627727),(845,141303285129407),(851,21542936694),(852,3187055),(854,3219781),(855,3252549),(857,3252551),(861,3449161),(862,29017208250474767954673670),(863,3514697),(865,15532987198785909366792),(866,14429962424),(867,14610298737421724516418),(868,262472305979671137239970709570),(869,3481969),(870,15053020595190753755202),(871,17114816716),(874,3514711),(875,3219805),(877,207264116547652),(878,3449173),(879,1535795100147032132),(880,22885007452),(882,3383639),(884,13023932792477858709526),(885,292188005484523999757662289990),(886,14499618272979467206722),(889,37726371519691933227391263385283329548183045980164),(891,1333091880732401669),(894,1067470223769706644),(900,3514721),(901,140200283291802),(902,14228611156),(904,3407993),(905,3449189),(906,196271013724252),(909,11806353092076257017881),(910,229254953189417),(911,455600322316436252864073621577),(912,137454725931218),(914,549501284329029680),(915,1932088225506574404),(916,2393574425531799634104970014957638),(917,77077913344507014825640081),(918,1130524467246309524),(927,1148547113166889158),(928,1333121018260430856),(932,1153058409979633880),(933,8560320698774942449828),(936,1603346895869878313),(937,13577312600539970216001),(941,1657386792527724585),(942,1441205211434917905),(944,229255422976036),(945,1603340847884836905),(951,99136086609449551411879961),(954,34155881083312061513474084),(964,1031445275377049801),(994,128657491853468),(1008,549501284328972368),(1021,14429659199),(1028,12483231802),(1033,123706736386205),(1043,101165875511440),(1053,77380661380308928101400761),(1063,1008923972261961824),(1067,126458199769207),(1069,972894627433259077),(1070,9261319493223376789691),(1071,1035945574925262912),(1073,9408924972660920434854),(1075,963886876476629076),(1077,1441214009675620377),(1106,8449599696438547857609),(1107,1121523316177961144),(1108,139653413519479),(1109,631422266597794280727584899232),(1110,69827109421148),(1111,25569468534),(1112,67078330433644),(1113,25502253115),(1114,262470492037476332791580901380),(1115,3416405),(1116,3547457),(1117,17181909224),(1118,999919528229519510),(1119,3481957),(1120,1764762774112797123438590556241924),(1121,15532987212530274607129),(1122,66524815949856),(1123,4464643543924417740825),(1124,15302328468),(1126,3383655),(1127,2941285),(1128,12349391001),(1129,1360025),(1131,1603336998922854436),(1132,140754200207513),(1133,3416445),(1134,3121473),(1137,9187455939787927240776),(1138,1121522214787023001),(1139,140754200363161),(1140,1603349094557589540),(1141,120960776315028),(1142,120960776315033),(1143,999917878962200774),(1145,1126025815018479781),(1146,137454121869525),(1147,67077122334761),(1148,119697676216841742720811074),(1149,108211478892378172974243878),(1150,16712007896),(1151,16779067605),(1152,549492486692315156),(1153,24093073526),(1154,3449209),(1155,10330559509787811454981),(1156,3383679),(1157,1121523864859910328),(1158,12752191641),(1159,69827109503077),(1160,38387896287284599861264432),(1161,202868083490908),(1162,972895731307823254),(1163,29319919527918515348176964),(1164,140204444491929),(1165,531478088451285062),(1166,136904768659609),(1167,101159297933335),(1169,1153058409308528824),(1170,1153058409979617464),(1171,1153058409979617496),(1173,3113067),(1174,2150158270771006118235229424582662),(1175,61146779985817524696903957444972232710),(1176,12987016787981435609105),(1177,1153058408234655928),(1179,32644723813294625893433412),(1180,12349374617),(1184,17181909208),(1185,977391630326628438),(1186,101715094208552),(1187,9482581286284998475860),(1188,117108324352148),(1189,1022438076189417668),(1190,977391630326628436),(1191,136904701452441),(1193,14295449750),(1195,1148554810352271544),(1197,136904768561305),(1198,3416421),(1199,136905372786913),(1200,4169419077551936536617),(1201,136905372795073),(1202,1157562001888378944),(1203,66528373211228),(1204,31133566511757491043901476),(1205,1153061709118554305),(1206,140754200232089),(1207,1715930838434857028),(1209,25502122043),(1210,545000430460338208),(1211,1031443076219478164),(1212,25502408805),(1214,175926223028265),(1215,3088681),(1216,4464643516984772050980),(1217,1148554809747972280),(1218,140200081875097),(1219,1062977070912282820),(1220,4501491996077509541968),(1221,210564664885340),(1222,25233924183),(1223,1153058409979510985),(1224,140200283406486),(1227,9445881521098324631742),(1228,25502294123),(1230,10330460425648139870216),(1231,8707908163813708046537),(1232,959382182505381981),(1234,1153061709118488743),(1235,12618036868861838139465),(1236,25502408812),(1237,1603340847884836900),(1238,954868681702801457),(1239,25233973369),(1241,77380661366798129219289281),(1242,1085496718383685828),(1243,136904634278038),(1244,1085496718383702214),(1245,120960574963908),(1246,8449599696438547857613),(1247,122607426191521),(1248,67078330351719),(1249,140203706269883),(1250,311984466277949301900057903110),(1251,4501491996075563024409),(1252,1121528813735911608),(1253,1711563578719117348),(1254,118209849376921),(1256,14021128836867009773604),(1258,25233924199),(1259,140754200305817),(1260,10330505466592283009044),(1261,1153058409174204617),(1262,1153058408234418329),(1264,15385039471619370197028),(1265,1711434935388774477),(1266,1441214007527940128),(1267,8523817061),(1269,13134590742770135670820),(1270,13134568225872584286281),(1271,1531274456680013892),(1273,1337628469735489572),(1274,1896081971160588324),(1276,10920801280799883427865),(1277,1085497268072390820),(1278,66524815892512),(1279,828750302635262088),(1280,3449129),(1281,2398292924906760044552),(1282,544961945942671396),(1283,140754200363201),(1284,544994935452770345),(1285,1878109353757417508),(1288,96724986870360038816686116),(1289,3481897),(1290,1080933737476825153),(1292,1013428677710069917),(1293,1153058409308397769),(1294,16711663766),(1296,108203214751035350118375462),(1297,1585320401457291296),(1302,486439341653360672),(1303,1022594087391321907696962781257),(1304,1711554781552222228),(1305,1121528813467541688),(1306,1531277205324840980),(1307,31133492715770148257054724),(1308,4501514516274065514532),(1310,67078330392677),(1311,8301994210404001357972),(1312,2398292919958219440136),(1315,12987016787982039982112),(1316,292182262238213496642069905476),(1317,140204444418241),(1318,9408924972110828871878),(1319,140754603065531),(1320,9445818464106941382765),(1321,3088753),(1322,12618104425605497544774),(1323,1720444884563509310),(1324,12618104424505784590406),(1327,1148550411634647238),(1328,67078330433628),(1329,8523817052),(1330,1085493419445952713),(1332,13577312604388260913200),(1333,16107995245),(1334,12618104419007823659030),(1335,1531291499445788740),(1336,229254349103172),(1337,3088727),(1338,77380144830936419401334960),(1339,10920936388789107236872),(1340,1153058409979633848),(1341,1531274456680013844),(1342,77380661380308376802107568),(1343,7707538502171563814407222912598022),(1344,77380661380308928101400766),(1345,25502408796),(1346,8188272732),(1347,631418638861041650076253601876),(1348,1153061708111863998),(1349,237708063293524588112805756934),(1350,127243427466073787505082404),(1351,14462814860124271362078),(1354,1153061708514549950),(1355,999917878962077849),(1357,125356808708154),(1359,66527702048860),(1360,36574359961388218787110948),(1361,1121517267924459668),(1363,8781695141208057897161),(1366,9408924951217289167008),(1367,2292174757820739162940200003551238),(1368,3578997151557035933713),(1369,1153061708313157854),(1370,1053962173263904832),(1373,23019331702),(1374,1121523864994226360),(1375,30528771529025052941295624),(1376,55614756959201663786360840),(1377,1148555360107765935),(1378,3763460089245669244944),(1381,1121523315238314168),(1382,9445881521099398537409),(1383,16779067607),(1384,11678310503),(1387,77380661380311127124738249),(1389,76775645036654204836135110),(1390,1441221704109482025),(1392,1121522215726686392),(1395,36876222449880256695836708),(1396,1026938368556343333),(1397,1026939476592099476),(1398,136904634204310),(1399,15436800184),(1402,9445881514501053227169),(1403,1008892082800304153),(1404,1556633),(1406,14093884482798926438459),(1407,15975709056554938605576),(1410,11953940565911115702281),(1411,2271892346101135253292025345753104),(1413,8377209640310172884628148725669970),(1414,871613163358842744930745098265),(1415,10331032386649173729288),(1416,408356786708679258467138396426025207726084),(1418,572019282331623472),(1419,255925562459823666745485889574633388269659750064504836),(1420,1085496718316462281),(1421,59156649995001022158925768255099707428),(1423,8707854107422026203217),(1424,1062976521022054601),(1425,945870819507408005981089767444),(1426,1531277205727518740),(1428,77078171670992086292332664),(1430,1333121018260430886),(1434,14093884494345543311407),(1435,732935765678293518866658271240),(1437,237708063957665923211175526406),(1438,14093884496544901898271),(1440,13208332683068834390054),(1441,1441187618846269481),(1442,1441187618846138393),(1443,16711450772),(1445,1253415),(1446,193520556695584),(1447,544997681681211424),(1448,3448953),(1449,2891897),(1451,202317723459632),(1452,544988885588189209),(1453,2629753),(1454,153933775577095),(1455,25502244965),(1456,10920801276951391404057),(1457,137454457495767),(1458,544988885588246553),(1462,1333088032106094600),(1463,1053962173800874068),(1464,572023677492092969),(1466,140200686059670),(1467,17114341526),(1468,17114341542),(1469,17114341415),(1470,14462814868371346866222),(1471,17114341399),(1472,140202900938967),(1473,742845025585981364978221129744),(1475,89471357796391453502808072),(1477,136904567431369),(1478,10920927381589449711621),(1479,67077793251369),(1480,124826092412243085021896739),(1481,175926222856224),(1482,1441205211434917913),(1484,119686534126683053747281926),(1485,983013854138429833882877763590),(1486,9408924972110090674369),(1487,4685981958111478079561),(1488,564532698138107373520033136656),(1489,3791507817615253956627998588333557120564887568),(1490,25502367857),(1491,549501284329029712),(1493,262469585527588075253608267780),(1494,202317723697231),(1495,186923151433795),(1496,193520556802127),(1497,1711434936194080845),(1498,6107603012),(1501,12101392913613734617113),(1503,9482653343878499565664),(1506,1441187617638129681),(1507,119311374540937),(1508,14228660308),(1509,208915196026965),(1511,1441221704109383721),(1512,549494686051115081),(1513,47152018080079915230937104),(1516,195719848542249),(1517,14093884496544365551703),(1518,1253439),(1519,67076988092457),(1520,1153061707440677054),(1521,1441205211435089951),(1525,1121518367436087494),(1526,21542944876),(1527,3023169),(1528,7859258841836089974932),(1531,8412688192243150422164),(1532,84628386370172851560062996),(1533,89464679944441726964629529),(1535,16711975060),(1536,16711319589),(1537,16711991449),(1540,140754200436965),(1541,1148555360108077249),(1542,15975209156996300570649),(1543,1053968221517553861),(1544,208923920670828),(1547,1157562000948854848),(1548,188186835424310907444719042564),(1549,111225344864155832655814697),(1550,1157562001888510016),(1551,108203214782563297027350601),(1553,68916889258322026468835528),(1554,1603343596663906340),(1555,137454725947602),(1556,15237506057473788264470),(1557,1157562008532287552),(1559,14093884496543895527471),(1560,25502408817),(1561,1589814653826416708),(1562,120960574849175),(1563,549501283859210276),(1564,12618104422856248696902),(1565,12349243429),(1566,1062977070778040389),(1567,71335183677961896250147016),(1571,12349374621),(1572,631424986680919950936589779111),(1573,77380144857966262630260912),(1575,25503178874),(1576,11806425167262682259481),(1578,1260139122815288414973110112872806864877273094),(1579,2924887),(1581,1720444884563640414),(1582,12349391007),(1584,12986944727637813633041),(1585,14899929286),(1586,10920801280799883444249),(1588,628948804444721803117698023622),(1590,1144042962843959422),(1591,12101573072442572193860),(1592,8449581680390569533588),(1595,1117021365079736440),(1596,128657693253789),(1597,1062977070777917636),(1598,106115624018070),(1599,1121528812662235320),(1601,208914457829453),(1602,990909030104334493),(1603,14765719765),(1604,1153061707574919358),(1605,14093884496544902397999),(1607,549494683097964556),(1609,131951932342330),(1610,4464440855001540362265),(1611,9482743415871583944800),(1612,12101482991104444407878),(1613,25502343276),(1614,136903761911961),(1617,1720444883154165822),(1618,1080987062314213425),(1621,13134590742770135408645),(1625,3984933615818724737056),(1627,1121523864859893944),(1628,69827109503084),(1629,69827109421159),(1630,8117526774615044055188),(1631,140203505000658),(1632,549501283456327721),(1633,1540295950055694343),(1634,136354878636151),(1635,1153061707037991102),(1637,1148550412104351937),(1638,1697912591366135881),(1639,67078330351703),(1640,544994935452770340),(1641,1071983718195552295),(1642,120960574849172),(1643,120960574849181),(1644,545000433346453540),(1645,175934679687233),(1647,545000430460452905),(1648,1144031965982154816),(1652,29017097570010325697363977),(1653,905319193217540233),(1654,1148544910921769104),(1655,1153061708312854623),(1656,9224403481030506987717),(1657,9408970009756571443397),(1658,1157565308677783648),(1659,1873541430350757956),(1660,1153061708313092311),(1661,9150670558377631498360),(1662,1144037465016688736),(1664,1148548761561784510),(1665,62128581640240),(1666,3345258797216102965604149487548414678836314116),(1669,127008023060633),(1673,23690420342),(1674,900805694293991495),(1675,519972560624373217060128007931353023217730),(1676,963886877013450792),(1677,564565340131392679185633321001),(1678,15975632544290010636324),(1679,1697897196391268360),(1680,1121514517064523924),(1681,108203214782563297027153967),(1682,1540348728224423943),(1683,228702781161520),(1684,1441221706257014815),(1689,977366891315003476),(1690,1884313),(1691,104465953898535),(1693,14462814868921438257198),(1694,972895729361297556),(1696,1253479),(1697,72846230213461798211363014),(1699,1333121019401281544),(1700,118761685459092),(1703,4464643543924417568785),(1704,475176),(1706,118761685713049),(1707,14497276057),(1709,14899937495),(1711,10537074746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec2fa81031651 0x194444685ff17c2 0x1f4c11a88090b62 0x13142ac403b8002) (w 0x34142e440438a0a 0x1a1446d8657120e 0x4132869f0d42 0x8b2028c1d50b62)) (q (w 0x6940038633051a 0x1a2c36e81910316 0x21943b587650072 0x58427e8795106a) (w 0x1c4c2178520800f 0x2e0c341868709ae 0x18d439b84650322 0x16c41b88623125a))) (q (q (w 0x37608e84fd03aa 0x7b423f828d0c31 0x1c4c11082250aea 0x67c34186870d1e) (w 0x17241fb80dd0316 0x584028811d000e 0xf2c021889509fa 0xbb417b840d0e56)) (q (w 0x21940c78363017a 0x7543e98795106a 0x1842ff85370702 0x16c4328888d0696) (w 0x65427240078002 0x14206ec50308de 0x1a7c46d85c907fe 0x7542d8800104ca)))) (q (q (q (w 0xa41f88abe80a3 0x2f41e5884908be 0x5cc0d0410186c6 0x10bc5cc8ac50ce6) (w 0xe4389818d0316 0xd3c0ea876511b6 0x13f40b08051023a 0x1a3c06f82248073)) (q (w 0x198c0c5819f0d06 0xfdc1ff861f125a 0x40415a80390b92 0x13f40b08051023a) (w 0xbd426780dd112a 0x10ac2f585ed000e 0x1840b8834b0826 0xec12d825d1026))) (q (q (w 0x1e5441a88650bfe 0x42d88651111a 0x1fbc061838103aa 0x1e3e982351012) (w 0xe627c8bed12f9 0x16c43f78007113e 0x43e982351012 0x265c0818350800f)) (q (w 0x1f942ff8be1085a 0x8a421687e48077 0x7943f385ff0076 0x8c43f6403b800e) (w 0xee003803b0002 0x1463fa87f903ad 0x2e8c13c80bf14d9 0x349449581cd14fe))))) (q (q (q (q (w 0x3ec091811d0346 0x16c42e383ff0702 0x9a4133811d00a2 0x18b445b88db1a4a) (w 0x1d643a786e51172 0xe042c385950e9a 0x8d400380010076 0x1465ad897c8077)) (q (w 0xee003803b0002 0x9a4133811d03ad 0x1d643a788b911b6 0x1efc3be87c30b32) (w 0x1e00080070076 0x1f9201dc58719bd 0x16c432887e70c5e 0x163c00082351012))) (q (q (w 0x1f9c264863a8187 0x83c29b85f912ae 0x1fb427c832681bb 0xd3c3bf87db0fbe) (w 0x16c4000865101ba 0xe042c782351012 0x802061c0070186 0x30c3dc40dd84b2)) (q (w 0x10bc57f87188187 0x21fc43e80df83aa 0xa4107895f124a 0x4064a083bf107e) (w 0xa40808ac11101 0x25041df820f107e 0x29ec1f8845a8203 0xb0420980bf0656)))) (q (q (q (w 0x163415389a70712 0x1792081c11b069e 0x40c448828509fa 0x1b0437186ef0e32) (w 0x2e6208ec02915fe 0x5ac0b686811736 0x210c217819d0e32 0x209441c8787108a)) (q (w 0x210a08ec1d5023a 0x1b0c0148845085e 0x99434f86a112ba 0x257c49281d5023a) (w 0x4044a083bf041e 0x1bbc081411d8002 0x2bfc13286c10dc6 0x211c44c802903aa))) (q (q (w 0x211a081c00100ae 0x7543618029174a 0x40c34f86a111b6 0x4044a083bf041e) (w 0x1c6424041018002 0x29ac142816115fe 0x211c449802903aa 0xa44214103841e)) (q (w 0x1a8446d86c30cfa 0x40c0f080570d3e 0x16c408e81011246 0x25041df82351012) (w 0x163c000862f0bf6 0x9642df4101841e 0xa406f41038b76 0x194444388891082)))))) (q (q (q (q (q (w 0xf2408188090b62 0x249425e89410992 0xd8c05e85f912ae 0x37e107858f0002) (w 0x16c432880391115 0x40406f82351012 0x5ea01cc58f0002 0x1f24107895f124a)) (q (w 0x2b043e841018bf6 0xefc3e080290202 0x431785fb1282 0x28b2080c039041e) (w 0x1f440f0810389f2 0x1f2c57b80df07f6 0x1c06180390202 0xe6350897c800f))) (q (q (w 0x5da061c4c912ad 0x37e50e820504b6 0x12cc257838d1565 0x17e43a484bd0a52) (w 0x12f441d89568203 0x5c613e82f4823b 0x37a0b9c36d0fcd 0x13cc51640df841e)) (q (w 0xe340fb85f482f7 0x1d24080852912ae 0x4062fc84bd023a 0x12a0cac8dd0b95) (w 0xf22025c007031e 0x67645d89410992 0x6863ea82351015 0x223c00086510b62)))) (q (q (q (w 0x228c003818f0096 0x3042025c007031e 0x212c5c5889709e6 0x236c3ea820f1186) (w 0x402b869f0d42 0x22843f881e11146 0x706003818f0096 0x223c09383fb0205)) (q (w 0x22843f881e10382 0x12e003818f0096 0x402580510fe1 0x1b22000c007031e) (w 0x16bc47c400785f6 0x31bc412404b8d8e 0x21ea081c27904ee 0x21aa0c7c86f0746))) (q (q (w 0x141a0cac4f9032a 0x303c0ef41c18626 0x29c209838a83af 0x79600087e283bf) (w 0x1c2a0f6c5f9124d 0xe1a0aac5bb02aa 0x7c62b785af084e 0x152c1a983d3070d)) (q (w 0x1bec0f885c70b8a 0xe220f8c6410c46 0xe2a110c27904f6 0x7c60f8831d063e) (w 0x13e416c8565138d 0x2862112c12703ba 0x2672114c357073e 0x82c100422d81fa))))) (q (q (q (q (w 0x9962c38a208463 0x4de0a4813701ad 0x4fa134c9231349 0x5dc1348059038a) (w 0x8341e6413f9246 0xa7a0bbc1f5168e 0x9a617585b911e6 0x10dc1f482f308e5)) (q (w 0xb1e2dc83ee84f7 0x17da16cc0a51191 0x7e42db858109be 0xb1c16fc94905ea) (w 0xa5405b827b05e7 0x83c1068379079a 0x223213dc0a506fa 0x166441087b5172a))) (q (q (w 0x1c644ae88b90e9e 0xc9e535816108fe 0x225440d863d1125 0x8943f64327864e) (w 0x1e6c3ec87e70fde 0x7ec2598529064e 0xfa42c084611292 0x9ec1798111086e)) (q (w 0x9fc65e82cf052a 0x3cc1bc837d079a 0x46c052823701d6 0x3ce16c820d041e) (w 0x2702088c5b7184d 0x206c40e84fd0b62 0x16c466742258fe6 0x1fcc40d82d989fa)))) (q (q (q (w 0x1c8463c432b902e 0xd46052835b06fa 0x252416f80b9086d 0x101c20580a5016e) (w 0x2a6a077c0ef081e 0xb7e2e385cb0b62 0x3be05280ef1191 0x101c0778cbf05e9)) (q (w 0xb7a077c35b081e 0x1eaa1b6c74f11b6 0x21ec43e87e5044e 0x1eaa1c2c5650b0e) (w 0x4621c6c87b172a 0xe241108387063a 0x5a40d98209014e 0x60400a823b01fa))) (q (q (w 0x624133806711ae 0x560ea8b9302c2 0x4663d78b95110d 0x38200ac38d002a) (w 0x52110c7d70b62 0x1a044ae88db1256 0x1d3c1b686e51172 0x8842ca874d0eb2)) (q (w 0x56106832b070a 0xbd426f825d0bed 0x336c2fb436d886e 0xbd41b684df0102) (w 0x1b3c0728581086e 0x2cb440140ed81da 0x3f45628b430366 0xe2c193897d04c6))))))) (q (q (q (q (q (q (w 0xbcc25984130a52 0x125c05381fb00c2 0x3dc13d8949007a 0x22e4340838d01da) (w 0x16543a687590dca 0x9fc079832b0442 0xb441668cbd056a 0xb3c00a85730ad2)) (q (w 0x83c1bc83cd052a 0xd6c07780a506fa 0x2dc11a8237041a 0x46200ac0a506b6) (w 0x22e4340818102c2 0x271a01ec5990eb2 0x1e6c3f385b109fa 0xf601e87e90fae))) (q (q (w 0x1e7c40781611929 0xf4076c81b0fb2 0x3ce0ea8424807b 0x5d426682250aba) (w 0x724040805f038a 0x8240758169007a 0x83c11b80b91292 0x2dc10680350622)) (q (w 0xe8414f83070dfa 0x2941ab837d06f2 0x1440b9879a807b 0x3ac0e4808080a3) (w 0x144076825d1292 0xc1c01e823b03f2 0x83411b829f006a 0xdf41bc83a10622)))) (q (q (q (w 0xd5c11a80ef014a 0x334c5ec4015802a 0x1d3c340895d030a 0x14a415785970eb2) (w 0x282451e881d103e 0x58427e880f0052 0x1d3a01ac8170b0e 0xd42cb8a3f1416)) (q (w 0x16c40b088170b0e 0x206c3ec879f09fa 0x161c0f840358fe6 0x20bc43e812301b6) (w 0x8fc27e87af0f22 0x2d0c13385c50476 0x1d3c37288b911b6 0x1664462874d0eb2))) (q (q (w 0x17342d880e103aa 0xf6114843b041a 0x58427e858719b1 0xf440187ff0fae) (w 0x83405280350452 0x8d411b80150452 0x2e42158176802b 0x9a40728949058e)) (q (w 0xde465f8299181e 0x3bc052835b06fa 0x160200ac015006b 0xf61be8cbf19e6) (w 0x8d440485b1044d 0x1ed411b88210fde 0x544468895041a 0x1a043a04051841e))))) (q (q (q (q (w 0x212423f80290e32 0xde42c083b308c2 0x7540b084fd06b6 0x1ed43f780ef014a) (w 0x225410682371042 0x14413f820f002a 0xd407780a519aa 0x13f44f98740806b)) (q (w 0xa4028c1d502c2 0x9fc44a82951092 0x16dc1be803d18ee 0xd42bd857d0b72) (w 0x543f788210f6a 0x8dc052820f041a 0x294464801581de 0x121c1ad803c806b))) (q (q (w 0x2940fa80ef006a 0x2940778cd5002a 0x206c0b087d8802b 0xf627e89ca806b) (w 0x8240538abb0715 0x36e0ec8b2c8103 0x1c4c48287510b25 0x21e400087b681c3)) (q (w 0x83c2ce40eb80c6 0x3be263895a81db 0x1b1a08cc50d0b69 0x24ac0b9c5cb07fa) (w 0x7c627e8ae682ef 0x175a0fcca530b21 0x4161248223020a 0x1ea20fdc0fd19d1)))) (q (q (q (w 0x14ec19f42238846 0x295c2ea82671352 0x1d3c48488b911b6 0x18c2c1874d0eb2) (w 0x8a612082258b56 0x98e45b88db1461 0x170a134c6af0da5 0x172a13dc5ad09da)) (q (w 0x8d43de429589f2 0x17142d887f3058f 0x35c6908ce0859b 0x30044b442cf8436) (w 0x3072179c3fb069e 0x205c1d885a305e2 0x1f62178c21b05e6 0x86c2d18c1d12c2))) (q (q (w 0x12f44ab42f3850a 0x1d9416684f3103e 0x205c1a7836b0dba 0xbc440e82f30762) (w 0x206416785cd07f6 0xb3e40782850436 0x275c6158c3b1471 0x2464411821b0b56)) (q (w 0x206c4078095059e 0x208c26a881e859f 0x207410d89191466 0x162406b42f1929e) (w 0x1c4c5ec42f39046 0x207c27982cd0eca 0x118c17882f30186 0xb3c4a787d9103a)))))) (q (q (q (q (q (w 0x3bc166c21b1036 0x78c0e8892c859f 0x20341408d0303a3 0x33da0f1c7831022) (w 0x16b466042f194e2 0x91c20d891b03c6 0xa9c178858d069e 0x1f641fd8333102e)) (q (w 0x12b42f1890c83c7 0x30740f1881d08da 0x203c166821b0b42 0xaa441182cf055e) (w 0x11a40e841e3902e 0x13e419980ab18aa 0x91c178841b0502 0x217c19982a71236))) (q (q (w 0x12e440f87d9103a 0x205c1a781e30986 0xb343c18811101a 0x2064167880f07f6) (w 0x78e0ec8d028157 0x130c40f82818666 0x2ac1d885a50fb2 0x20641fd82cf101e)) (q (w 0x1c92055c2cd0436 0x144c0ec82cf89f2 0x207c178c5ab0fb2 0x15442d38823103a) (w 0xb3410d80ab1232 0x236415d8b468157 0x2ac40a82bb8146 0xb364b785c28157)))) (q (q (q (w 0xbce60b82a91839 0x1841fc80691445 0x46c22988271032 0x30f2188c783101a) (w 0xfc4228836b0822 0x62c0c8831101ee 0x1c24344819f006e 0x1da42d8868b0dba)) (q (w 0x30443f9876b0eca 0xd8427c87bd046a 0x55c10781d9010e 0xd342bf859b168e) (w 0x22640a82f30112 0x18cc46084210bb5 0x6c417c80651622 0x1204655875102b6))) (q (q (w 0x1c943448b8f033e 0x16c4372868b0e26 0x1fcc3af876b0eca 0x1ef411a8c1103b2) (w 0xbcc044881b09e6 0x1e0c408880d102a 0x2d1c0ab80ab0f3e 0x1f62044c35b0fb2)) (q (w 0x29c1c3857317b2 0x1c4c651823b0406 0x1d7c3b286e51212 0x160207bc419041e) (w 0x1bf42428ab507c6 0xd443de41b18a06 0xdf40d8848f0af6 0xc462de885c8363))))) (q (q (q (q (w 0xa9c15f83190d6d 0x105c124892c8633 0x60c46d892b0396 0xe1c2bb85c707fa) (w 0x29c34088db0daa 0x1de43b8877700c2 0xf445ed805f0406 0x142c295824b02d2)) (q (w 0x26e425684b1181e 0x8e405b8319103a 0x121c2c083110fe6 0x55c0d8802904fe) (w 0x2d1c04484190fb2 0x274407881719c2 0x203463f8cb7157a 0x2ac3cf87831022))) (q (q (w 0x30742d585f9182e 0x83c40f84c30b4a 0x83c2fc864e80c3 0x207c11c82f3102e) (w 0x205c67080f68113 0x26ac40e84bd157a 0x25e40ab87650e26 0x29440d8b4709fa)) (q (w 0x83c044881500c2 0x8e42fc8c1d182e 0x19fc2174061903e 0x18616380608113) (w 0x22ea05bc21513b9 0x257c2ce40f780c2 0x1ef20d8c81f041e 0x12f432a41cb814a)))) (q (q (q (w 0x92e030881f1176 0x18440f80ab0339 0x1860d881cb0496 0xb6a0cec4c91175) (w 0x130c0b341b180ee 0x3dc0308b47103e 0x3de2948a4e80c3 0x1524289833312c9)) (q (w 0xc0424041cb8a82 0x26aa125c4ff034a 0x1f4216dcb41119e 0x13f438a4319846e) (w 0x12f429489b2864f 0xc9c217432b8c0e 0xcfe0578c7c864f 0xd460ac815f1169))) (q (q (w 0x24ac02481a30d8d 0xe1654f847a86db 0xe3605283a51a91 0x205c2c3801501ad) (w 0x12021c6c43b071a 0xd427e838502a6 0x5441141539036 0x8b61168a57072f)) (q (w 0x8b41eec583072d 0x208c2d58c8a845b 0x8b44088017002a 0x110421e83350192) (w 0xf3413f83810586 0x171c1f8837906fa 0x1afc11a87f30b62 0x1d5c484862d11b6)))))))) (q (q (q (q (q (q (q (w 0xa43a687590e9e 0x10ec2c7880f0b32 0xf741c6879f014a 0x131440f401786b6) (w 0x8b627384f9133e 0x11bc11688ad072d 0xfc42078407156a 0x54c052829906fa)) (q (w 0x2574052835b002e 0x5e1ee85950e9e 0x171c2d882350fe5 0xfec2cc874f11b6) (w 0x274200bc017102a 0x11e20a9c95d11b6 0x58401e422d89e6 0x33a21c6c8db12ba))) (q (q (w 0x6040c480fd0366 0xe5e34088b904ce 0x5e62e381790b89 0x15242d78441000d) (w 0x13e44cc88b10b96 0x1d54365874f11b6 0x17f42f940078b26 0xfa612c8af887bb)) (q (w 0x1ec21fcc6a104dd 0xffe40e80011806 0x8dc44e80631039 0x10462c787cf002a) (w 0xffc20bc2370f9d 0x1c421ffc41110e6 0x34d43d84411871a 0x2012210c81d0002)))) (q (q (q (w 0x2074418822908ce 0xffc44d889d135e 0xffc00a87ce87ff 0xffc210887287ff) (w 0x1086057899087ff 0x196a211c09513fd 0x82c3624425814e 0xffe20b83fe884f)) (q (w 0x25b42d083c50995 0x10a61d685a2882f 0xe12228c3b91495 0x1bda1c2c4fd02c2) (w 0x13e43ad445383b2 0x16bc1fa85c288c3 0x119e07888d888cb 0xde2237c2630e9d))) (q (q (w 0x258a239c357074a 0x16bc224447f8986 0xff43768b7c8893 0x11944cc89a90b96) (w 0x128e1fd8972890b 0x12ce3b4871713a1 0x9ba266c0670581 0x164c3ac88b9072e)) (q (w 0x3fe00080fe899f 0x11e226bc4f30a7d 0x6aa009ccd10026 0x140c2ac41ab87ee) (w 0x9cc36f836a89bf 0xffa139c28507f6 0x12f41ff44e39246 0x12de25b83fe897b))))) (q (q (q (q (w 0xaca158c4970561 0x11b41ff42b3892e 0x11c623883fe88db 0xffa253c4a707fd) (w 0x14a41ff44a98952 0x12b625683fe89cb 0xffa258c4b107fd 0x12d41ff44af895e)) (q (w 0x13b624b8532896b 0xffa25fc4bf07fd 0x13041ff44bb8976 0x12e625c83fe8983) (w 0xffa265c4970995 0x14bc1ff44ff8a4a 0x146e29883fe8a2f 0xffa290c52b07fd))) (q (q (w 0x12ac1ff42ad855a 0x5d60ba83fe8957 0xffa292ca7d07fd 0x2c6c1ff45298e7e) (w 0x14be59083fe8a57 0x26da298c49715dd 0x13bc1ff4533892e 0x14ee58583fe89df)) (q (w 0xffa29eca5f07fd 0x286c1ff4551914e 0x15de4fd83fe8ad7 0xffa2cecb1907fd) (w 0x261c1ff45a79596 0x16f656d83fe8b6b 0xffa2dfca8107fd 0x302c1ff45c1954e)))) (q (q (q (w 0x17965ce83fe8baf 0xffa30cca4d07fd 0x2a241ff462195ae 0x18de24b88a88c5f) (w 0x331231cc49710ad 0x125c42f463b892e 0x190668583fe8c7b 0xffa322cced07fd)) (q (w 0x2d8c1ff464b98d2 0x19463a483fe8c9f 0xffa32ac9b907fd 0x4741ff41018202) (w 0x74e24b81d2823b 0xffa06fc49701bd 0x4441ff465f90c6 0xcae19583fe8223))) (q (q (w 0xffa076c49701d9 0x125c5764663929e 0x19be53c83fe8cd3 0x105a07bc0f707fd) (w 0x160c03143ff892e 0x15bc2b982cc882f 0xfec14284f304e6 0x14b412b85f484e7)) (q (w 0x206677808084af 0xb36303859b0b79 0x124a24bc3b906f5 0x168a33ec46d0972) (w 0xe6e10a83b10736 0x1bf233fc3fb12cd 0x23343364693813a 0x5a406486530dca)))))) (q (q (q (q (q (w 0x83c50e8201014e 0x194e05184728193 0x2ab2336c21509c5 0x1fc12e42118422) (w 0x13942f746958be2 0x1a9657b8b928d2f 0x28421d2c3a51a79 0x164c3ac88b90d02)) (q (w 0x11b42c046b583aa 0x1b3e0b089ea8d83 0xcda336cd410cd9 0x1b4e1ab86d18532) (w 0x25042ef8cf1066d 0x1b4c1588beb0866 0x2bdc1fc45df86ae 0xa410780150d86))) (q (q (w 0x177c15982dd1082 0x2f43f381ed194a 0x23f20f6ca4b1032 0x7b60f683f98972) (w 0x1f9c44581d90a39 0x154447e888f0986 0x223c03188190432 0x223a0f6c1ed0b1e)) (q (w 0x8c22efc88b162a 0x177c12a85fd027e 0x272444584f903b2 0x33d4492413f8fce) (w 0x8ec13681e1194a 0x223c00a8af70192 0xa409f881900c6 0xe8c427858f0fce)))) (q (q (q (w 0x63c1dc8841054e 0x326107836303da 0x223c16680631031 0x23fc2c785dd09c2) (w 0x11b4256820f09c6 0xee415780c90972 0x2322064c1ed0746 0x32610780c9013a)) (q (w 0x206409fc2370f95 0x326064886f0002 0x163c2d882331011 0x178c67e80d6831f) (w 0x12b40578a1d04e2 0x12e42368c9d0762 0x1eb410d855109c6 0x2bc33441ed8192))) (q (q (w 0x1eb40f6826d8436 0x86c49c81670192 0x17c2064c0c90f5a 0x11b432f41ed89ca) (w 0x2e0460745df896e 0xec42aa839a8cbf 0x1084400439b842a 0x8342b285b101ae)) (q (w 0x1fec4be4555827e 0x1dac2c388b910f6 0x22342aa85c51162 0x155609f88190192) (w 0x80c500823b0071 0x12440ab80af0302 0x222c443846d096e 0x155427384f909fa))))) (q (q (q (q (w 0x4fc40c81d5041a 0x8e201cc7e702d2 0x1ad40ab81f5013e 0x8343f380390b0a) (w 0x324446813f1032 0x337c3f3403987d2 0x2d411d887b0b0e 0x83401c82050402)) (q (w 0x324446813f1032 0x223c2c180d68073 0x324446813f0072 0x2d62d885d08073) (w 0x3843a78765040d 0x223a06bc4f9071a 0x9a419d40e1802a 0x802103c2f9051e))) (q (q (w 0x82c0fa426995a2 0xfa64bf81868677 0x16022aac9a114c5 0x2d6c44645d18b72) (w 0x2b7407040c98192 0x443780c90d4a 0xe43d6813f1032 0xe63f3817d1002)) (q (w 0x3262fe825504e9 0x23a2070c225135d 0xd04310413f92ba 0x236c6948a7e82fb) (w 0x1d3c1fa83fd1172 0x19a62ca8a630eb2 0x12b42de84d90b69 0x5ce5af81728b7b)))) (q (q (q (w 0x126a352c9ad10e9 0x2d3235ac31d0642 0x29cc1c146d3824e 0x1b5618f831d131a) (w 0x1ad236ccabb032d 0x1b9446683830ae6 0xa416086b70dbf 0x1b8e18f831d0636)) (q (w 0x1bc643480631021 0x1be643285fb0c12 0x2d5a375c4630dd5 0x1bee0f08c5117de) (w 0xe41fd834f048d 0xc6c1d883c310a2 0x125237fc31f063a 0x1c04385c8691212))) (q (q (w 0xfec4088bb10bfa 0x163c37c80390002 0x21a42fe88108e23 0x1ca2395c1270e2b) (w 0xefc01c4729869e 0x316c3958b4c877f 0x1adc35d89090e0a 0x1be401c831f0642)) (q (w 0x1a342cb46f98b1e 0x2ec2395c0290582 0x1a3415e473387f6 0x1b4a39bc5910d1b) (w 0xecc01c46d39a26 0x17ee2fd80388767 0xe21dac3b50071 0x180c01c43a98752))))))) (q (q (q (q (q (q (w 0x182630480388c07 0xe21e1c3c30071 0x181401c43b7876e 0x182e30580388c0b) (w 0xe20a2c1450071 0x102c01c41418282 0x17fe2ff80388817 0xe2206c40d0071)) (q (w 0xd0c01c44098812 0x10b621680388687 0xe2215c42b0071 0xd1c01c44318862) (w 0x113e2278038868f 0xe21a5c34b0071 0xf0401c4345868a 0xe9e1d380388783))) (q (q (w 0xe21d5c3ab0071 0x113401c439f873e 0x52e0a58038889b 0xe2201c4030071) (w 0x4ec01c4405880a 0x4d609a80388277 0xe20a6c14d0071 0x117c01c41498292)) (q (w 0x115622a803888bf 0xe222cc4590071 0x117401c445b88b6 0x10de21d84368073) (w 0xf2222ec43b0c21 0x10ec1e643c98876 0xf3e21d83ce879b 0x183a1e3c43b078d)))) (q (q (q (w 0x105c50a443b8876 0x15602a81368c1f 0x10a09bc60104ad 0x84c06440438682) (w 0x55612c81548193 0x47212bc58d0b2d 0x16340cb411d8bf2 0x75e17581d68c23)) (q (w 0x412175c58d0db1 0x17f416641058b66 0x12ce27984b2859b 0x1c7a1ffc21b07fd) (w 0x163451746d98b12 0xf040a5845e8e3f 0x79c29085608297 0xc740ed473f80be))) (q (q (w 0x2d4439e41db863e 0x1d260f087de8e8f 0xc7418d82850e6d 0x204400087a48eb7) (w 0x1dc61da89408edb 0xc7c18e831b0e51 0x1dde216802c8e53 0x163418f831d0dbd)) (q (w 0x164443246df81a2 0x1e061d485a28ef3 0x1a342cc47858432 0x2192346c31d0636) (w 0x102432e478d88ae 0x116403e84548f1f 0xcdc13f868c80fb 0xe7c1ab82ad1072))))) (q (q (q (q (w 0x13cc375468d8f1a 0x1bae190831d0636 0x161437586d11741 0x11c477868d0562) (w 0xb8c170804f009a 0x1e341cf835705ca 0x11b44cf468d90c2 0xecc0dc46d18976)) (q (w 0x1cf4482898c8373 0x2144190831b0a7e 0x1e3643084f30d1a 0x1e343cbc77110c9) (w 0x9fc19b478d90b2 0x1afc1c182bd069a 0x1e9e3a687570dca 0xc6c0dc88390b22))) (q (q (w 0x21442c3831f063a 0x1a343c6877110ca 0x1d263a48b568f1b 0x1eb616080290fbd) (w 0x20e43d8c7570d7e 0xedc1d985910f4a 0x1dc443285870f1a 0xc7418d868d10a2)) (q (w 0xc8e19184948d1b 0x1ec44c6478d90d2 0x219442887a51072 0xed41cf83b70766) (w 0x1e9a3d8c31d0636 0x164418f831d0636 0x1a3432888650f4f 0x102422a47cb8f62)))) (q (q (q (w 0x26bc43447cf8686 0x100c17a827d0fcf 0x1fae34687b10f9e 0xbd43a6827d0e15) (w 0xb461184030fd6 0x13c02680470f96 0x1f3c17282e305c2 0x1ec4346865110ca)) (q (w 0x33e417a470b9072 0xb413e87cb89ca 0x1c2c2c1858710d2 0x134023865110ca) (w 0xb9417182e1009e 0x1c2e34687b10f9e 0x21a42d5898b0929 0x15642fa858709ce))) (q (q (w 0x167427f81bd10a2 0xfc420182f514ea 0xd1c43284550072 0x1f3c385856b097e) (w 0x1ad22b5c68d0f62 0x15ac23185851206 0x2504432456b90b2 0x21922b5c7b10ad6)) (q (w 0x6e441c470b924e 0xd64201865c8fd7 0x1fe62c183228feb 0x1c2c13e880190d2) (w 0x9f63d8856b0d1a 0x1f3c13e87f505e9 0x21a213ec68d0f62 0x11c2c185870eee)))))) (q (q (q (q (q (w 0xb8c170804f009a 0xc6c395456b85ca 0x1b7c29e468d863a 0x21a42168851055e) (w 0x9f415a856b0646 0xf7c1f383768dbf 0x10244a58a6486ef 0x13144da837705ea)) (q (w 0x1c2a1bbc3b30532 0x20e436f8865076a 0x1f7a1bbc27d06ee 0x1e942b583e78d1a) (w 0x1b7e1da83b710ca 0x1cec1f888db0529 0x1a343d2846111da 0x1b7c18d856b0fbe))) (q (q (w 0xddc43087970fd6 0x7e429f429584fa 0x7e6190831b09e6 0x9f42b5829510b2) (w 0x29c5bb886886ef 0x1b94484838b092a 0x1ad236fc31f063a 0x58429546b588c6)) (q (w 0x13940e484e70fbe 0x1ad425f85250c42 0x21a4466868112ba 0xc8c3a687590e9e) (w 0xa5442c83470b26 0xddc430827d0ad6 0xa543d38838852b 0xa56428827d0ad6)))) (q (q (q (w 0xecc3d283e71071 0x9f42b58295076e 0xa54216878c852b 0x9f63cb827d0ad6) (w 0x219430485fb0de1 0xc8e13e87f9052b 0xdde190831b09ad 0x20443aa86cb0e91)) (q (w 0xc8c43485ff10c2 0x9f414a859304fa 0x444236865e87cf 0x1f8442c411186ae) (w 0xb41ab83370222 0xf9c2b285850b0e 0x21a42ff88610f62 0x11c190831b0646))) (q (q (w 0xb8c170804f009a 0x44613e829505ca 0xa5408886031001 0x1cdc41c411184fa) (w 0xc7418d827f0532 0xd5c1c1885084fb 0x1f0c052837d069a 0x1b94384844307e2)) (q (w 0xc6c2c8874d0eae 0xc8e088831f063a 0x543e1427d84fa 0xde41a686d487cf) (w 0x170416280a510a2 0x139425f86190f86 0x110c434883907e2 0x1c2435a8c5b057a))))) (q (q (q (q (w 0x1d5c46689090d7e 0xc7418d85910e9a 0x2164088831f0642 0xb16191827f04fa) (w 0xab42ce83e10c99 0xb140fc886087c3 0x167a162c27d10b2 0x1ad21f0c3a107c2)) (q (w 0x7e443083e11206 0xcdc162827d10b2 0x7e6162857f0742 0x2ec44a4833d0e01) (w 0x25c47683f107ca 0x44418f831d0776 0x1b4c36f8810812f 0x11c432680970f4a))) (q (q (w 0xc8c06888cd0d6a 0x216408881f910a2 0x1c9a04bc2c504fa 0x1644191875704fe) (w 0xc7418d80971072 0x21a400a8bd2812f 0x11c04b858301a3 0xb8c170804f009a)) (q (w 0x16242d3409785ca 0x2194228821910d2 0x130447e41f9812e 0xf9c434427d8b1a) (w 0xb40fc881100c6 0x13c026804704fa 0xee417282e305c2 0x169a0fcc09710ca)))) (q (q (q (w 0x9f604b8865041e 0x219414c809d092d 0x2182162c357012e 0x2164375820f18fe) (w 0x25c432827d058a 0x1bac430427d83f2 0x7e404b886518fe 0xb1626085a483f3)) (q (w 0x25c43283b903f2 0x25c107886483f3 0x154415982dc8647 0x9f419181f91742) (w 0x13c0268047017a 0xee417282e305c2 0x2e9a0fcc09710ca 0x218427986eb0aca))) (q (q (w 0x198c233885918fe 0xc6c0fc87a50436 0x7e604b88650642 0xc6c25e87e110c1) (w 0x21a213ec5650642 0xe042c582af023a 0x23f208ec09710ca 0x47416ec02d0746)) (q (w 0xb84027804d008e 0x25c43282e505c6 0xc8418d87e0823b 0x9f408e43378aca) (w 0xcdc430809710ca 0x115c016427d83f2 0x162443485f90b1a 0x11c19b886104fa))))))))) (q (q (q (q (q (q (q (q (w 0xb8c170804f009a 0x9f604b886505ca 0x130c08e858d05b9 0xb84027804d008e) (w 0x25c43282e505c6 0x11c2c480d0823b 0xb8c170804f009a 0x1bec40840d185ca)) (q (w 0x44455e82190fbe 0x160216ec09710ca 0x22ec1ad83378bba 0xabc2c584ad10d2) (w 0x11b425c82dd10a2 0x1e9408e886101a2 0x11c13e8ba108ce 0xb8c170804f009a))) (q (q (w 0x7e404b886505ca 0x204410c893281a3 0x107416081270df2 0x44418f831d0636) (w 0x7e441c809710ca 0x3440fc88390052 0x2ec208ec7a50fbe 0xdec1f8827f1866)) (q (w 0xc6c08e80a308e6 0x7e441c8111063a 0x25c43283a306ae 0x28c1de8bf6823b) (w 0x292442d824684fb 0x28c233827d069a 0xc7c18e831b077a 0x2144068809710ca)))) (q (q (q (w 0x4440fc8839023a 0x216439e84d68223 0x12f425c86bb10c2 0x1f7c01486e30582) (w 0x2194190831d0636 0x47442880d1012e 0x4443d281f91072 0x1be418d87ac823b)) (q (w 0x1e94191811d0b42 0x20e404b88650222 0x25e18e80d103f2 0x1b8c3d286ff12d9) (w 0x1db2068c097109a 0x25c42682190436 0x19bc27988608223 0xa142b3858d126e))) (q (q (w 0x213418e831b0e52 0x168208ec111012e 0x163437541f98222 0x131c260886110b2) (w 0x10a442881f90992 0x244c5d641f98222 0x216437584f30aca 0x132426384c110c2)) (q (w 0x163c0fc829507f6 0x1c52123c097109a 0x1e941d680010d22 0x21342b2895b0b4a) (w 0x91c0fc8111012e 0x1c444ad87a484fb 0x21340fc824704fa 0x12945d841f9812e))))) (q (q (q (q (w 0x159404b884d07f6 0x9f62718ba0848f 0xea4428858d023a 0x11c12382950b46) (w 0xb8c170804f009a 0x20e4088858f05ca 0x1e04016424783f2 0x13c0268047023a)) (q (w 0x44417282e305c2 0xb208ec1f91072 0x11c2d180d10752 0xb8c170804f009a) (w 0x7e441c811105ca 0x11c08e827d048e 0xb8c170804f009a 0x3463ef811105ca))) (q (q (w 0xb044ee80290f49 0x1c1437286bb01f6 0x3441fd8bb10e02 0x213418e831b0fbe) (w 0x7e441c8111012e 0x306c43040d1848e 0x21a42fe85f91022 0x1c1c48486cb092a)) (q (w 0xfec5d887df0e02 0x20e412380d1052a 0x2134190858f03f2 0x2d4c39940d1812e) (w 0x3444328097109a 0x21942ff878c8223 0x11843ef411d81a2 0x21842c887550d96)))) (q (q (q (w 0x344432831b023a 0xeac058411d8222 0x180c40880010f4a 0x161c2b58869005a) (w 0x11c088811d0b06 0xb8c170804f009a 0x219404b884d05ca 0x344c39940b181a2)) (q (w 0x3444328097109a 0x1d3406887788223 0x213408ecc390dca 0x161c18e831f012e) (w 0x344432864110a2 0x3440ed886483f3 0x19920edc097109a 0x139c1ca8c7b06ba))) (q (q (w 0x1ccc29f83a7085a 0x1d5c3aa87090d96 0x179429488610b32 0x204425d83210636) (w 0xab404b884d0002 0x7e43d281db005a 0xb8417180d110ca 0xb94023804f009a)) (q (w 0x76e06888651002 0x16643aa86cb08c1 0x7e606888650636 0x1f9a123c0970e95) (w 0x1afc2ac875709ca 0x123414e82bd060e 0x2c418e831b04fe 0x91c0688865012e)))))) (q (q (q (q (q (w 0x1f7c0fc8861096e 0x76e0ed883908da 0xd842c085b91001 0x26d4247850505ea) (w 0x7e443084b703b6 0x344432846d0fbe 0xab41d382d683b7 0x7e455d84fa83f3)) (q (w 0x219404b884d063e 0x4441a384bf01a2 0xd040d8830a83f3 0x33e42df82f504ba) (w 0xb427282ad0b3a 0x11c2c1858710d2 0xb8c170804f009a 0x2c4068886505ca))) (q (q (w 0x26fc22a402d897e 0x1d6c41c83a708be 0x21a42d585830d22 0x15642b184e50a42) (w 0x25c426830d061e 0x216405880d110ca 0x76c04b82a303b6 0x245c2b48110808f)) (q (w 0x213418f831b07f6 0x12fc150404d812e 0x25c13f804d008e 0x1d6c426404783b6) (w 0x13e0688865012e 0x139422d8af50abd 0xdac43484e707e2 0x15a42c1856b126e)))) (q (q (q (w 0x1ae445b804f0ace 0x20e414282bd009a 0x213418e831b097e 0x2c40688865012e) (w 0x24da0d8c1db10b2 0x20e4272828514a2 0x159c2c1802d10d2 0x25c426831d0636)) (q (w 0x216405880d110ca 0x6c60d8804703b6 0x6c40ed804f10b1 0x13c0fc8838809f) (w 0x21a2023c0470362 0x3ec62d859d0f96 0x9fc3728909005a 0xd1c399804d0e02))) (q (q (w 0x213418f83210682 0xb602380b1012e 0x2c42168cf902e1 0x21442c384fa809f) (w 0x219404b884d063e 0x139402740b181a2 0x2c4023804d0686 0xc7415e86b70dca)) (q (w 0x20e404b884d050a 0xc6c0ed8859005a 0x21a42c18494808f 0xaf435b8909008e) (w 0xc6c0168839050a 0x219404b884d063a 0xb60ed885901a2 0xb4430874706ed))))) (q (q (q (q (w 0x34443281db10b2 0x34443289d5005b 0x1361d38d5a808f 0x1a343d283ab152d) (w 0x13441c82b10fbe 0x344432802d0b0a 0x1dcc4828046809b 0x1342168869092a)) (q (w 0x344432802d0b0a 0x11c08e8850808f 0xc7418f8097109a 0x344432802d0b0a) (w 0x219401685850222 0x11bc2c8402d81a2 0xfb42c0404787f6 0x3b45a3404d87d6))) (q (q (w 0x25e1a1845e809f 0x28da058c02d1389 0xb430e40d1805a 0x44601686c681f7) (w 0x188a08ec02d0c51 0xb43664171805a 0x76e01686ec8363 0x18520fcc02d0c3d)) (q (w 0xb41734247805a 0x9f60168ba284bb 0x1bca14ac02d0d91 0xb4496429d805a) (w 0xa8e0168b3a8543 0x230216bc02d06cd 0xb458b42dd805a 0xb8e0168baa85c3)))) (q (q (q (w 0x2a2a172c02d0c65 0xb432442e7805a 0x160168004861f 0x2e6218dc02d19d1) (w 0xb41b8431d805a 0x9ae016826a863f 0x22d2190c02d0871 0xb42a54323805a)) (q (w 0xd060168350867b 0x7ea1a8c02d160d 0xb40e841fb805a 0xd76016836c83a3) (w 0x3d20bbc02d02ed 0xb426740f5805a 0x1e016800686cf 0xe5a1b6c02d0909))) (q (q (w 0xb40bc4371805a 0xdde016866882f3 0x5ca025c02d0095 0x2d2c4c0402d805a) (w 0xdee03382a282e7 0x1a21cbc3bf13b5 0xf0c4b643e182da 0x166443b894707cb)) (q (w 0x7844fc80e30f52 0xf9e3a7867b08ea 0x1a1f5c4f91159 0x13e43a788db1936) (w 0x1abc088400784de 0x137a147c28f083b 0x8dc3ea442989fe 0x97a228c8230873))))))) (q (q (q (q (q (q (w 0x81408781c30332 0x86c04a80af0406 0x114413080eb0cc6 0x119c2c78d411146) (w 0x1f5404f81f48333 0xfec0ab8a8c88ab 0x115e27e828508aa 0x247425e842f0fe1)) (q (w 0x1d94389845710f2 0x181427e85b10b8a 0x28e42d8880a88af 0x11543ea8157046a) (w 0x11541ba887888ab 0xdd642588971142 0x225c1ba84570341 0xdd60cc81a19096))) (q (q (w 0x26d4204840318d9 0x229222ac2990f12 0x1cfa22bc3590806 0x119e305814d0276) (w 0x355a01fc03f0691 0xd262c388850756 0x9143ae817102f1 0x89445c88db0486)) (q (w 0x11be2d587590e9e 0x2b1418184d30801 0xc7c09189a90dae 0x1b9446d8243048a) (w 0x1d343a7822512ea 0xcf2091c5830b32 0x22c445c8bc502e2 0xf442d585930eb2)))) (q (q (q (w 0x90c3c588290b06 0x48c436431f848a 0x29945b781d50b3a 0x164c3a788db1506) (w 0x11b43c588290b06 0x16d2091c31f056a 0x139c13582c304fe 0x2a144d48bc50606)) (q (w 0x22e446d86bf0b56 0x16643ac874f0eae 0x914091883d0052 0x12dc29b878b0486) (w 0x38641480e08247 0xa46a341238246 0x48c487887084d7 0x48e40a85830446))) (q (q (w 0x20540918bdd01c1 0xefc1d482ae81c3 0x140c2828b6e8247 0xcf621685f2863f) (w 0x1e144368b7b1681 0x1804217870f119a 0x132441e87e3097a 0x281a1e8c4c310e2)) (q (w 0x2dd21e8c3d10c02 0x16e42d18437071e 0x181c02c81371586 0xce455643d187a2) (w 0x84c1e887c70266 0x2f7a099c607140e 0x118c11987fd0b66 0x258c26187e310e2))))) (q (q (q (q (w 0x21e430382190cde 0x8ec46341338266 0x16e434b81ed0856 0x11ce10786c287a3) (w 0x4ee09d814d00bd 0x21da0a6c41714ad 0x10b41ca44859176 0x8fe11f8be2891b)) (q (w 0x2dba083c10708b5 0x5f434a85b90b6e 0xa820bec4e5097e 0x35c3f144958322) (w 0x154a06bc87510e2 0x20f43a9873b11b6 0x21d44b683c3129a 0x35c38687fd10ee))) (q (q (w 0xefc4a0449790e2 0x12941f3883c894b 0x1f8c0b08579071a 0x1c343fe84970f52) (w 0x35c43b887110ea 0xadc16e82e087cf 0x186c39842e180ca 0xa2417085430a46)) (q (w 0x1204097815b0316 0x67c0d2824b0ea2 0x1b94342895d0e7a 0x13d433c867b1402) (w 0x2dec0c1412f82c2 0x58401484cb025e 0x21d4438878b1052 0x260c3f1883d0b9a)))) (q (q (q (w 0x292c1e187a90432 0x35c43b878510da 0x1f8a097c3e7102a 0x4be43a812f03b2) (w 0x4bc1998b8f0fc5 0x20540c78875107a 0x4be06b887707ce 0x13043f18161186d)) (q (w 0x63c43a8871025e 0xf9c40a82191306 0x1ff206bc0d710ee 0xf9c40a80d70466) (w 0xf9c119881481af 0x3c08282e4825f 0x12042ba8065166a 0x2f7c64787510496))) (q (q (w 0x13d40b081d9171e 0x196484868f0b56 0x1d9434587130fc6 0x1ff42a9875f0ed6) (w 0x1e2c06b8879025e 0x19ba06bc87110ea 0x35a082c0d7041e 0x2574217412f833a)) (q (w 0xa46a3867b0317 0x1ea4082812f107a 0x4cc40a87e310e2 0x3743fe410581ae) (w 0x2f7c16d85b102d2 0x21b43f1816109fa 0x21c4337846313ba 0x41410d80c3107a)))))) (q (q (q (q (q (w 0x4cc40a806310f2 0x22ba06bc58f01ae 0x1c343fe41058b0a 0x4142e285b1025f) (w 0x6763538b92820b 0x92e43884110fc5 0xf4206bc0d710ee 0x2a1c2818b6f0b0e)) (q (w 0x11b429b817d14ca 0xfa42cc42db81ae 0x5a416d883d0052 0xb6e0ea80d70bbe) (w 0x3862cc846f01c1 0x20a413082db10f2 0x8cc02042db8f16 0xb965e4881485c3))) (q (q (w 0x30fa16dc7e305b6 0x5f42da8559060e 0x139406b846d096e 0x12dc16d848482fb) (w 0x141401f42db81ae 0x11b425b85770e96 0x158c2738cb8807f 0x160c05780d300f2)) (q (w 0x84401f887903e6 0x13bc11b81e9028e 0x35c0998877096e 0xfe16d87a9042e) (w 0xc7a099c42b0d2d 0x13940be82af19f2 0x1f8a0a3c0d70a7a 0x20543c5882901c2)))) (q (q (q (w 0x51c43c80e1807e 0x20540a3887900c6 0x38443b403f807e 0xb6c3d4803f0cc6) (w 0xc7c1b085d0807f 0x38606b846d02fa 0xfe070803f10f1 0x1c343fe8b7100c5)) (q (w 0x3865e487e3102a 0x51e2fa8c890a99 0x5f6261821b12ad 0x153c2d48c4f08b5) (w 0x25f411d85f50be6 0x1d3c08d88b911b6 0x7542c989750eb2 0x21e45e488150423))) (q (q (w 0x21dc2c287e301c2 0x85e01f80d70986 0x2e544be87fb0f51 0x21dc2cc87591172) (w 0x205406b87e30986 0x10b410b42db9792 0x85e070887905b6 0xb6e2e383f10081)) (q (w 0x17cc05685a90b76 0x22e446d897d0476 0x25d43ac874f0236 0x1f8c2c281d513aa) (w 0x20540708879007e 0x85c45d88771792 0x7545b287a886c3 0x1a542f687e3015a))))) (q (q (q (q (w 0xd84219831f085a 0x22ec43b80e110f2 0x2f2440a80d7042e 0x123c183855887a3) (w 0xf442bd85e707cf 0xd84219831f16de 0x35c10b835f197e 0x99210bc0e110f2)) (q (w 0x5a43a68573119a 0x21dc040859305d6 0x17ac2f383e70986 0xa9c18f88670826) (w 0x16e45b78a65107a 0x15ec07088790b6e 0x85c436803f01ae 0x21dc66f87e28103))) (q (q (w 0x17d41f3823b0986 0x85c4338bc9102a 0x16e45b7831f007e 0x15ec07088790b6e) (w 0xa82175c08101ae 0x246c6a78121047a 0x8444ba8cdf09e2 0x21dc3f189c103aa)) (q (w 0x20543c588290986 0x16ec3fe85a910ce 0x20f415382f71792 0x16dc2dc8b6f14ca) (w 0x35c2bd80e110f2 0x20410b886d007e 0x158c03d80408103 0xc1c18687e31a82)))) (q (q (q (w 0x20445d848f10ee 0xc7c5b782eb0a5a 0x15ec2dc85b70b76 0x38443c803f01ae) (w 0x10345b7407b9792 0x55421587c70082 0x8343d48085024e 0x8ec2f981d30402)) (q (w 0x1d6408d88b912fa 0x7544ea8ad112ea 0x85c43380e110f2 0x2f2440a807b007e) (w 0x1a5429685270fc6 0x21dc070887900f6 0x77c0e940819176 0x22e44be823b0be6))) (q (q (w 0x164c3a687590dca 0x21dc3f1883d054e 0x35c04084c3098a 0x2f2440a80e110f2) (w 0xfc10b886710da 0x41401f407b80f6 0x21da01fc07b09ce 0xfe06b803f1812)) (q (w 0x125203dc66d01ad 0x2d0c19782a709a6 0x172c0cf8bc5168a 0x13e4230886d10ce) (w 0x8d43fe886b0752 0x1bbc02781570f8e 0x1a843b2873d0d0e 0x1ea4014847315fe)))))))) (q (q (q (q (q (q (w 0x83c3c5882900f6 0x1f8c0ec89410972 0x131c41e803f10ea 0x1ee43b80d71176) (w 0x714064844d0be9 0xb92040c2550376 0x154c3fe407b80f6 0x1d3c46d87c7046a)) (q (w 0x1ec01f88750b32 0x21611d82ee80f7 0x1a064c14500bd 0x35e2c987591172) (w 0x1be12b82a700dd 0x30a408a891f0941 0x1522070c513119a 0x1b2c45f8481040e))) (q (q (w 0x4561d48394820b 0x209a0aac1db1a75 0x1f5202ac0d300aa 0x22bc45941bb8816) (w 0x77e27e85ca83a7 0xd1c0a083c108bd 0x102c1da809a840f 0x58c14583228137)) (q (w 0x56c2e1856d08f2 0x181c337415b84f6 0x3141bd80c682c7 0x31e2368490818b) (w 0x8461288233058d 0x1e7200bc0170f79 0xd1c2ac4217865a 0xecc1a3845e84a3)))) (q (q (q (w 0x11641a383ca84af 0xd5c24642c788b6 0x238c42442e5873e 0x315c09542eb9286) (w 0x147a186c2a714da 0x294c3a9431f836a 0x17ec4b6436193aa 0x52406c437b8786)) (q (w 0xe560ed8a8e81b3 0x6c60b786770361 0x209a1e5c50b0a31 0xec44243d180a6) (w 0x1a6c03d403b8fe2 0xec071848f01fe 0x44c045857f095a 0xeec1018d410476))) (q (q (w 0xb4416483af05aa 0xf4406980d50066 0x2cc02980bd012a 0x198a01dc20d130a) (w 0x254087405395a2 0x2cc50e805900a6 0xec03188a318ba 0x1d201dc20d130a)) (q (w 0x35043314053841a 0x66410681a080b3 0x2ce106893880eb 0x2b4425e87751141) (w 0x55c50e82050386 0x12f431b830c81c7 0x38c05387751142 0xf0c44280b302ae))))) (q (q (q (q (w 0x1d445d894113ba 0xaec43c80591096 0x1661068199112e 0x16643a783fb13c1) (w 0x52406940759146 0x5d40c2805f003a 0x1a04057820502d2 0x1d41a485970eb2)) (q (w 0x18940468557041a 0x1d6451828502ae 0x38e057809500a5 0x161c10680af00a9) (w 0x33c0ba82048227 0x83404a811319d6 0x44e42583af110a 0x22840ff81c70ab9))) (q (q (w 0x6140e481e102d2 0xb4c16a80cf0312 0x152067c01d19d6 0x33c057820d012a) (w 0x257408989ab09ce 0x161c3ac874f0d02 0x38c1d788850b32 0x8340ab80751096)) (q (w 0x16445187f10076 0x17c67580d880ab 0x2ca03ac1fd0386 0x34dc0bf405580aa) (w 0x34c133801d0476 0x1d6408d88b90d02 0x33e2c3898d12ea 0x11b42c0822f04bd)))) (q (q (q (w 0xd7c6a081c30116 0x33c44280ad139a 0x55c04a81d5015e 0xec10682610166) (w 0x225c02c88a30fe2 0xeac69e405580aa 0x2bc0ff408b841a 0x8ec106818102d2)) (q (w 0x1a0445c81d512fa 0x7d40ab85990eb2 0x228c02a88790146 0x15610687f100b2) (w 0x245204ac04d07dd 0x4ec13a40b3873e 0x10da06cc60b019f 0x9544b585f50b72))) (q (q (w 0x33e30180ce81c7 0x1d94345871300c9 0x1962b8875f0ed6 0x44e1a784190a75) (w 0x16dc27681c50401 0x52612a83dd0bea 0x18440ed80a9151d 0x61615384d30712)) (q (w 0x6662d6850d0e49 0x242a0d0c4b90b69 0xee416241c3898e 0x7d61dc8976838f) (w 0x1d20fec5ff03d9 0x6d40b740758782 0x7f20ffc49b093e 0x16dc56641fd8b76)))))) (q (q (q (q (q (w 0x79c2af422f8c02 0xaee30085e70862 0xa42086c10d00bd 0x6f401c42c9883a) (w 0x6f61d984568073 0xb461ab839f06f1 0x1d3c458895d0a21 0x2982169c59309e6)) (q (w 0x29d216ac5af07ea 0xd1c0de8789098a 0xdfc1ab83cc861b 0x4d4064434986fa) (w 0x11f40b087da8193 0x1d3c4ae846304ee 0x23121bcc5850b22 0x257423c847d0336))) (q (q (w 0x118c2c285910e9e 0x6de0db8d22875f 0x22e408e83bb84ce 0x1d34466801b0eb2) (w 0x4a409085850b22 0x66c1bc83af0c2e 0x11f423c816502ba 0x233400d874f12ba)) (q (w 0x118c2c285910e9a 0x57433981fe86f3 0x10bc27e89ab005a 0x257437282a714b2) (w 0x1d34466874f11b6 0x9dc23185850b22 0x24ac0aa402d86f2 0x55627e897908ca)))) (q (q (q (w 0x47609081290239 0xde413b828302a9 0x16142c8874f11b6 0xf5c221412986c2) (w 0x5440b7415587b6 0xf641ea844283ff 0x5542d681da86c3 0x19841b0863e82ab)) (q (w 0xae46a3849d03fe 0xadc0aa87590d02 0xa0c01681290936 0x23341bc8277050a) (w 0x1d5c38484630e9a 0xd520ffc5850b22 0x16443ab870906c2 0x54430b43558b0a))) (q (q (w 0x7fc33a83550cc2 0x6c3ab870902aa 0xa24141828504ee 0x126c15b849d005a) (w 0x1d3446684630252 0x6e2c2859106f2 0x13f44e5815d02dd 0xae46a3801b0ce2)) (q (w 0x1a04094849b093a 0x1d3c46d895d0eb2 0x16142c8874d119a 0xeea00dc37908c6) (w 0x734231874d119a 0x16443ac88b90036 0xe7c3d5401b8b0a 0xe7c477402d8f52))))) (q (q (q (w 0xd4c05482a08253 0x54615386110716 0x55613b841d0525 0x1f1c0b7c3b50b45) (w 0x7fe58687d4839b 0x16ac1fd816103e1 0x236c232815a83e3 0x263a0adc3fb12ba)) (q (w 0x11a41f042898bf2 0x11b425c84ac8527 0xae62798a68856f 0x4640a1806902a1) (w 0x291a0a1c58d054e 0x45c5ba43538dd2 0xd561fd85c2822f 0x1c821b0c46d0b79))) (w 0x11b416684ad09c2 0x166c3730b36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,2435123353312540278788),(2,342298862460968969),(3,933503508151366916387438600240),(6,90679324412351240842067984),(9,107598862544213225643982853),(10,17114505373),(11,864757655418699817),(13,4464575992131178012737),(19,16711630906),(21,9740205143287027277828),(22,8006571527915635900440),(24,106115221536912),(26,125357210992677),(28,77379443782596875762671712),(29,10671562817),(30,208931100860452),(31,140753663328340),(32,66498742336049359281397801),(33,9445818464106740031689),(35,545000432608124948),(36,25502064717),(37,14611532732516992122946),(38,15168397467),(39,16711450727),(40,454900950122176520),(41,118757524684948),(42,139648245416001),(43,1441214007528112169),(44,1144051204818452545),(45,77682671438253253385822356),(46,208914793275469),(47,11678236816),(48,136902083477568),(49,8523808833),(50,4685981957009415938054),(52,2150175607069896720337866078683142),(55,36574359970396518426009673),(56,1261042532360593428),(58,60755569920625424339247200),(61,17181605972),(62,9445732885817342435424),(63,9445818464107210014865),(64,633902378322571069299352723552),(66,860254056865079337),(68,209463878131753),(69,118207768854624),(72,9261296970277437530260),(74,9224389972431117967570),(75,77380144776890474221011040),(77,136903493132384),(85,136902083813440),(86,14429962393),(88,38083487868848175575072774),(89,968391031161798752),(90,66528373252155),(91,140754200223897),(93,118209178165392),(97,1148554810352017592),(98,5679312392854520861128593259003910),(99,1062977070777532518),(100,95668317429856),(102,119307817427097),(103,77076142299430157857177696),(104,3800475185030400884740),(107,36574359983896869799993392),(108,72844901930778955745706080),(109,1333127618886967334),(110,140200283406502),(111,140204443877479),(112,1022594087723430861616288817222),(113,77380661366788231064174689),(115,9408830389920846012573),(117,1144030863786180673),(118,16711327847),(119,136904567234713),(120,1157562008801550489),(121,16106659889),(122,3763342978062366261264),(123,1153061708514156646),(124,96725650673923516201844767),(125,1783450743219552262),(127,116556756066369),(128,1148554810352132198),(129,1477290636524396611),(130,578498801301786179924076699551612444737540),(131,5192846570410864806709503084470313),(133,1860043274912604195),(134,95668317380752),(135,7379557918178389729428),(136,1783483732595408962),(137,8377209638795363132254274714263637),(138,9187478466036227424352),(139,1148540513479491743),(140,13208400243661657137222),(142,14462684238689358585862),(145,136903761911904),(148,999917329072046176),(149,13134545706773861965860),(151,14227767354),(153,77380661420846271743967328),(154,88521357631584),(155,1148550411030372527),(156,14056950456756967358486),(157,106114550341728),(159,1878068671827189796),(160,88521223381088),(161,267918644973835445682101410525890890516797705836167174),(162,88521223315552),(163,49186628772322688390853802674765504550),(164,633902378322674668034908946535),(165,77379369959587935748825184),(166,1720444882952659006),(167,1333091880732483592),(168,31240913386211602475054680489399876459901076242438),(169,1878060425020145700),(170,32040223973972566092587012),(173,1032474637487815943040444735494),(177,1121528811319918694),(183,1153058408100200544),(184,1841997538375368710),(185,5645248686984442224676),(186,11745419366),(187,14611532733616503865410),(188,1837677563364515906),(189,4169419074802620432416),(190,1148554810352246937),(194,31241002605526448852814686713990772068520819179545),(197,229255087431721),(199,16711688315),(201,66498742336044959153856545),(202,508960090381361177),(203,103367511472574634396368969),(204,508966138702258224),(206,545000430460280864),(208,1121526064956866662),(209,25502113877),(213,186923084324884),(216,262470491963644309505755635746),(219,13208400238163494690863),(220,125908377215072),(221,1144035815682195552),(222,1031444725486919776),(223,16845856894),(224,131957302051037),(225,1121522215592468664),(227,1121513418694000742),(229,7464563110583809123090600611545136),(230,9445854463212045205588),(232,2292174755704602402217194485432326),(233,66528373211195),(235,72846414752968926645887181),(237,1769972933713297474),(239,25502195804),(241,62128581640233),(242,116552594948121),(243,132504104607902),(246,9445881521099398168678),(248,4685927911616609329193),(250,1121522215592468628),(252,1806001730732261442),(253,3542058614219740479497),(254,9408924949568222445664),(255,7140255034240325505185261778804761),(259,77380144776882224662519904),(264,524346),(267,10201022488),(272,1026938375267885096),(273,954846692409614360),(274,13909417044809200705598),(275,4501460470878171373593),(276,13909417044809200705595),(277,136904567357641),(278,1603343596529664068),(279,140203907702977),(280,12953567398),(287,1441205211435065375),(291,1751958535203815490),(293,125358553636948),(296,77380144857966264442232928),(297,12953575568),(299,77380144776888824685133920),(302,1824016129241743426),(305,229254349103124),(306,108203325431499792375685158),(308,104465954095207),(309,10920927395334955802649),(310,16711360615),(313,508962289740324937),(317,208914390753372),(318,462830544142487055252367311834356084015120),(320,508960090381426729),(324,1148554810352140489),(327,262470492258837264976979705860),(328,11953940561512800755716),(329,140212786335503451739454555226880094633990),(330,32040076413534074370097218),(334,4605269960899894192796785007406351595700535300),(336,262470491963644309505084358662),(337,29016581061176261829853190),(340,69825498636373),(341,179227241136199),(342,118210990497894),(343,14362935495),(344,13423403111),(345,14362927207),(347,1121527164468510822),(348,13577312600539970215984),(349,631425289023118373828836204640),(354,1121515067961442406),(355,42540326499453215983260148579295232096),(356,262473514794747230434431090692),(357,12101528030949210136584),(358,5213195831497053437572439044792422),(359,67077793497136),(360,990910129816895584),(361,545000433681997892),(362,66528373121115),(363,302087898541629252866631081990),(364,66527232188475),(365,940898509788238039200998301737),(366,215421515808933400127878594564),(367,208922511622236),(368,66498742367574556672991273),(369,32039744327097051387052036),(370,1148536116775272544),(371,29015916919841163460083718),(372,66524816064560),(373,977365239832690760),(375,544997681681383465),(376,864760955027644480),(377,9482747911772415107136),(378,15705260236),(386,549505682912321621),(388,9445818464106203160752),(389,9445818464106941358256),(390,633898146344323658946465628256),(391,15089873537195483340806),(392,1130529414847176891),(394,14832058489),(396,16107708528),(397,3541982045879048273929),(398,14610114065644726198278),(399,13503584177088541573159),(400,14020097505954533900354),(401,32039854976030798694629380),(402,38387564223370525770686537),(403,549495786166779945),(404,1441214009675620369),(405,9408961006403526860902),(406,12550602776),(411,1157565308007629010),(412,9408924973208125767857),(413,12953354388),(414,9445881521097653338208),(415,12953567385),(416,32039854976030799164645382),(417,132505178579040),(418,114912723607648),(419,132505178546272),(420,614084758264841224042658824289),(421,132505178087520),(424,277330608654923735874344075280),(425,2393604136999695111361822189682710),(426,1711434935858634837),(430,217728804364354),(432,76775645027645354099114086),(435,299617156360808280605285711896),(436,3099350260651718131716),(438,940868586106956751402399449134),(439,4381456082568430915963916080717860),(440,1072085090639102994069594578968),(442,77682855977735639654408318),(443,314473344338398419204467728390),(445,140204443902048),(450,1603347994576125993),(454,27985223721),(458,311992929976338370547667189790),(459,1153058409174081632),(461,9408960999807598002329),(463,119311441764448),(466,968391030222299284),(467,119311441666144),(468,136903762042976),(469,119311441272928),(473,119311307448416),(474,136903762026592),(475,119311307055200),(479,136903761928288),(480,119310501748832),(481,136903761535072),(483,9150562459341049888865),(484,8006850814871858249825),(485,72237118143113179080998934),(487,9150562458240732561505),(498,140754199715936),(499,633898146676459638312652259533),(501,69827109462108),(505,12986944728738533384224),(508,136904567357542),(511,9445854494003203088487),(513,121510733455456),(514,121510732996704),(516,121510330736736),(517,121510330343520),(518,121509793472608),(520,8120999977),(523,8523800641),(528,140200283406489),(529,101165808427144),(530,5571461685950122500116),(531,14429987006),(532,77380144844453266335596646),(533,140202699612256),(534,140202699579488),(535,195719982784553),(536,140202699120736),(540,17047232638),(541,1157564758318645345),(546,29319919473868721944264712),(547,136904768659657),(548,6107602964),(551,122609573568608),(552,17046683712),(553,1333127614860304389),(554,5152328796552606955800385675051104),(557,9445732885816805687392),(558,1157561459783762017),(559,9445723876418527690848),(560,202317723467817),(562,208914457829467),(563,72846340857886445178503264),(566,15369789542),(568,15772442726),(575,136905372770497),(593,208913719533627),(594,140754200109152),(595,131406874599526),(596,124807925784678),(597,131404995551334),(598,1071984269831225446),(599,1071984269830963302),(600,1044959371652808806),(601,1927602769700290596),(602,1071980969417031782),(603,132506789388390),(604,136904835899494),(605,128108474212454),(607,132506789159014),(608,136904835670118),(613,1080992018976014439),(614,12101424440460527804433),(617,12618104422306761334854),(618,572019281996062761),(625,1153058409173942374),(626,140203907735654),(631,106113140916326),(651,140203773485158),(653,140203772993638),(654,69826572509232),(655,13503584177088541573166),(656,132507191599206),(657,13503584176538450182190),(663,1062975419899781222),(664,14429913191),(665,136902150897767),(666,1144046262788374702),(668,103367511432038389123375129),(670,1148550411500175462),(674,13577312605488510410769),(680,1121522215793655910),(681,25502294075),(682,7859258839084089467001),(696,208915733028965),(699,1085497267937640550),(723,1121514518205628518),(730,1062977070777794662),(736,8781695138458540515430),(743,116556286296122),(747,1148555360107765862),(748,99136086636484344456749124),(749,12618104422856248696854),(751,1148550411499913318),(765,141304358969440),(767,141304358903904),(769,141304358510688),(770,141303956250720),(772,141303955857504),(773,141303418986592),(774,11007107220),(775,131949918855233),(777,1751936541212590084),(781,1787965338231554052),(787,12138489076939800231958),(789,3514709),(790,3547417),(791,1153061708111528038),(792,3252489),(794,3219725),(796,117658214129767),(797,136353804116071),(798,963875881360351296),(801,128452869835063674763231274),(802,1148519070318067814),(805,628948804444712786571789123686),(807,137454323163238),(808,1153058409979510886),(809,120960709206169),(810,1085496718383431782),(811,3449113),(812,549492487162134560),(813,4464440851152175808532),(814,120960776315090),(817,136902687793254),(823,1153058409979248742),(825,3252519),(830,1121522214451314790),(831,545000433346420821),(832,3547433),(834,3416365),(836,549498531388620812),(837,3547437),(839,3383611),(841,130306423800013),(843,9445881521099398430822),(850,1080980471687053361),(852,3187055),(854,3219781),(855,3252549),(857,3252551),(861,3449161),(862,29017208250474767954673670),(863,3514697),(864,137454323122278),(866,14429962424),(869,3481969),(871,13134590742770135670825),(872,1062975420436652134),(876,55615273720259850332201033),(877,207264116547652),(878,3449173),(880,22885007452),(882,3383639),(891,1333091880732401669),(894,1067470223769706644),(900,3514721),(905,3449189),(909,11806353092076257017881),(910,229254953189417),(911,124828379740955880198914121),(918,1130524467246309524),(928,1333121018260430856),(933,8560320698774942449828),(937,13577312600539970216001),(942,1441205211434917905),(944,229255422976036),(945,1603340847884836905),(951,99136086609449551411879961),(952,140754200207456),(962,1153058408234492000),(967,972894631594926176),(994,128657491853468),(1028,12483231802),(1077,1441214009675620377),(1106,8449599696438547857609),(1109,631422266597794280727584899232),(1110,69827109421148),(1113,25502253115),(1115,3416405),(1116,3547457),(1117,17181909224),(1118,999919528229519510),(1123,4464643543924417740825),(1126,3383655),(1128,12349391001),(1129,1360025),(1132,140754200207513),(1133,3416445),(1138,1121522214787023001),(1139,140754200363161),(1141,120960776315028),(1146,137454121869525),(1147,67077122334761),(1149,108211478892378172974243878),(1150,16712007896),(1151,16779067605),(1152,549492486692315156),(1154,3449209),(1155,10330559509787811454981),(1156,3383679),(1160,38387896287284599861264432),(1161,202868083490908),(1166,136904768659609),(1170,1153058409979617464),(1173,3113067),(1175,61146779985817524696903957444972232710),(1176,12987016787981435609105),(1177,1153058408234655928),(1180,12349374617),(1184,17181909208),(1186,101715094208552),(1187,9482581286284998475860),(1188,117108324352148),(1193,14295449750),(1195,1148554810352271544),(1197,136904768561305),(1198,3416421),(1202,1157562001888378944),(1203,66528373211228),(1204,31133566511757491043901476),(1206,140754200232089),(1210,545000430460338208),(1212,25502408805),(1214,175926223028265),(1217,1148554809747972280),(1220,4501491996077509541968),(1222,25233924183),(1224,140200283406486),(1228,25502294123),(1232,959382182505381981),(1235,12618036868861838139465),(1236,25502408812),(1239,25233973369),(1242,1085496718383685828),(1245,120960574963908),(1246,8449599696438547857613),(1248,67078330351719),(1249,140203706269883),(1251,4501491996075563024409),(1258,25233924199),(1260,10330505466592283009044),(1265,1711434935388774477),(1266,1441214007527940128),(1267,8523817061),(1270,13134568225872584286281),(1271,1531274456680013892),(1274,1896081971160588324),(1276,10920801280799883427865),(1278,66524815892512),(1280,3449129),(1281,2398292924906760044552),(1282,544961945942671396),(1283,140754200363201),(1284,544994935452770345),(1289,3481897),(1294,16711663766),(1306,1531277205324840980),(1312,2398292919958219440136),(1315,12987016787982039982112),(1317,140204444418241),(1319,140754603065531),(1321,3088753),(1322,12618104425605497544774),(1323,1720444884563509310),(1324,12618104424505784590406),(1328,67078330433628),(1329,8523817052),(1332,13577312604388260913200),(1333,16107995245),(1335,1531291499445788740),(1336,229254349103172),(1339,10920936388789107236872),(1345,25502408796),(1346,8188272732),(1347,631418638861041650076253601876),(1354,1153061708514549950),(1360,36574359961388218787110948),(1361,1121517267924459668),(1367,2292174757820739162940200003551238),(1368,3578997151557035933713),(1370,1053962173263904832),(1377,1148555360107765935),(1383,16779067607),(1384,11678310503),(1390,1441221704109482025),(1392,1121522215726686392),(1396,1026938368556343333),(1397,1026939476592099476),(1404,1556633),(1406,14093884482798926438459),(1410,11953940565911115702281),(1415,10331032386649173729288),(1423,8707854107422026203217),(1425,945870819507408005981089767444),(1426,1531277205727518740),(1435,732935765678293518866658271240),(1438,14093884496544901898271),(1441,1441187618846269481),(1443,16711450772),(1447,544997681681211424),(1452,544988885588189209),(1453,2629753),(1454,153933775577095),(1456,10920801276951391404057),(1458,544988885588246553),(1462,1333088032106094600),(1463,1053962173800874068),(1466,140200686059670),(1468,17114341542),(1469,17114341415),(1471,17114341399),(1475,89471357796391453502808072),(1478,10920927381589449711621),(1479,67077793251369),(1480,124826092412243085021896739),(1481,175926222856224),(1482,1441205211434917913),(1487,4685981958111478079561),(1495,186923151433795),(1497,1711434936194080845),(1498,6107603012),(1501,12101392913613734617113),(1503,9482653343878499565664),(1506,1441187617638129681),(1507,119311374540937),(1509,208915196026965),(1511,1441221704109383721),(1512,549494686051115081),(1516,195719848542249),(1518,1253439),(1525,1121518367436087494),(1527,3023169),(1528,7859258841836089974932),(1532,84628386370172851560062996),(1533,89464679944441726964629529),(1535,16711975060),(1540,140754200436965),(1542,15975209156996300570649),(1543,1053968221517553861),(1548,188186835424310907444719042564),(1549,111225344864155832655814697),(1551,108203214782563297027350601),(1554,1603343596663906340),(1556,15237506057473788264470),(1559,14093884496543895527471),(1560,25502408817),(1562,120960574849175),(1565,12349243429),(1567,71335183677961896250147016),(1571,12349374621),(1572,631424986680919950936589779111),(1573,77380144857966262630260912),(1576,11806425167262682259481),(1581,1720444884563640414),(1584,12986944727637813633041),(1585,14899929286),(1586,10920801280799883444249),(1590,1144042962843959422),(1592,8449581680390569533588),(1595,1117021365079736440),(1599,1121528812662235320),(1601,208914457829453),(1602,990909030104334493),(1603,14765719765),(1605,14093884496544902397999),(1609,131951932342330),(1611,9482743415871583944800),(1612,12101482991104444407878),(1613,25502343276),(1614,136903761911961),(1625,3984933615818724737056),(1627,1121523864859893944),(1629,69827109421159),(1633,1540295950055694343),(1635,1153061707037991102),(1637,1148550412104351937),(1638,1697912591366135881),(1642,120960574849172),(1643,120960574849181),(1653,905319193217540233),(1656,9224403481030506987717),(1661,9150670558377631498360),(1664,1148548761561784510),(1665,62128581640240),(1674,900805694293991495),(1675,519972560624373217060128007931353023217730),(1676,963886877013450792),(1677,564565340131392679185633321001),(1678,15975632544290010636324),(1679,1697897196391268360),(1683,228702781161520),(1689,977366891315003476),(1696,1253479),(1697,72846230213461798211363014),(1699,1333121019401281544),(1703,4464643543924417568785),(1704,475176),(1706,118761685713049),(1711,10537074746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb42036c06d0999 0x90453188c707e2 0x13e42a043738b06 0xe2e055879e86f3) (w 0xebe3d5800110d9 0x52a1ddc0010f5d 0x18c40d414b868e 0x18c03043cd912e)) (q (w 0x2c1415e43d19142 0x8dc3e643d98582 0xbfc00882c887b7 0x172c53882630b5a) (w 0xb2646d81a314c2 0x6b62a481ad0a7d 0xa4e25082930935 0xa52177c2ef0f35))) (q (q (w 0xecc45242ff87a6 0xb0c13f8c8487bb 0x29841f883dd0f46 0x1d5c35f85ab082e) (w 0x1e6411189790f5e 0x1dec0fd82450d7a 0x2f3c5c9874f11b6 0x26bc3ac88b912fa)) (q (w 0x88c3cd835b00c6 0x30bc121822483f7 0x88e3a689090b56 0xddc0bc830f04dd) (w 0x1d6445c85ab082e 0x26bc111874f11b6 0x1dec3d0817980c6 0x29bc4f141fb83f6)))) (q (q (q (w 0x88e46d88b70516 0x1e7c05c80850411 0x161c3d5879b16f2 0x36a042c5830f6e) (w 0x5a42cc87590d02 0x2b3a112c79b010a 0x12ec2e08c630bce 0x1edc11287af08da)) (q (w 0x161c3d582ad0b06 0x82c22e42258b0a 0x25240748a4f1322 0xe641e78015013a) (w 0x163c25484a70172 0x10b42bf82250a6e 0x161c3d58433086a 0x3a62c285830f6e))) (q (q (w 0x212121c23b05dd 0x129c62440e981d2 0x9162bf857b0952 0x212121c2430f3d) (w 0x1edc2c280e9048a 0x2162c387ab0b06 0x3a63aa86cb06f1 0x180c3cf859903c2)) (q (w 0x41e18a8106848b 0x82c06781c9059d 0x2ec1a281070f3e 0x15f42dc839d05ea) (w 0x1eac2b282450be6 0x146c285879b0b0e 0x160c3db85850a2e 0xcdc18a807c819f))))) (q (q (q (q (w 0x8241c980bb0722 0x1eac2b280cf0956 0x161428d80850b0e 0x306a03ec5830f6e) (w 0x1eaa042c59914a6 0x2143cf8587084e 0x8943d1850b00fa 0x109c22e407d8f36)) (q (w 0x14dc2c387ab0b1e 0x2d3c1f88192819f 0x64e1b18107950a 0x64c3d4802d0f1d) (w 0xbd406786030f3e 0x17d4680857d0b6e 0x1e6c03e89c30bee 0x1eac2c187b70aca))) (q (q (w 0x954121402d8b0e 0xb62c187b7005a 0x15941fd84f91311 0x543cc407d8666) (w 0x10b403e87a9019f 0x8943d1802d0826 0x161c3d585830f6e 0x160c06787b6805b)) (q (w 0x33e25f85c080fb 0x64e2ff842d0d2d 0x8261fd85651509 0x8962ff842d0be9) (w 0x2f2c112823b12f9 0x1d643a788b911b6 0x1edc272879b0b32 0x1eac01687b30b06)))) (q (q (q (w 0x1f43d485850b0e 0x46c1fd86588487 0x332c45582250826 0x90c3cf82550416) (w 0x1eac2b2807d0f52 0xb43d984e50b0e 0xb62c285830f6e 0x12dc03ec50507cd)) (q (w 0xcf41d38038844b 0x12fc2334039885a 0xea44a04243868e 0xab610784e2848b) (w 0x37452781c515a1 0xb3e0fd879e81bb 0x2b0c09b844f0575 0x13142b142bb8276))) (q (q (w 0x28c16842ef868e 0x61c0cd85c4861f 0x207a0cdc02916c2 0xc563e88001046e) (w 0x8c5b6433790ea 0x128c64987d08047 0xcf62cc874f11b6 0x47401581cf0311)) (q (w 0xa340ed86310896 0x68c025835108ee 0x33342e586db0eba 0x1c243ac86811172) (w 0x236c13d82230eae 0x1b6a015c3fb0e9e 0xd040c4404b87f6 0x91c333812d00ce)))))) (q (q (q (q (q (w 0x2e4c49581a301fa 0x207c079897d0092 0x22e434088db0632 0x1e4c2cc87590e9e) (w 0xcdc19e87ed1066 0xc641e8406790ea 0x1eca111c067113e 0x88c43a837b062a)) (q (w 0x80a111c067113e 0xabc27182b70bc6 0x23941cd826d015e 0x198c423426d8436) (w 0x9b444982d711ee 0x1f4411a88090b62 0x1e4c40f80010f66 0x88c43a87ed1066))) (q (q (w 0x211a136c067113e 0x1fb41938bd10982 0x22041e580e284f7 0x5244238117071e) (w 0x9ec44984e3098e 0x2de45ba8169014e 0x292c2fe818f07f6 0x227c13682191306)) (q (w 0x52643a822300ce 0x211c2e180890981 0xfec3f681f114d6 0xb5a044c8930b56) (w 0x16ac3f688330f26 0xeb4179888083e3 0x23f450381f1108e 0x227c03188930112)))) (q (q (q (w 0x9c429984e28113 0xaa444086c50172 0xf44044889f0432 0x21d411181491142) (w 0x24e2044c067113e 0xf0c07540b982ce 0x5262c7816f0b46 0x321a0f8c3bb1035)) (q (w 0x7840bd426d8772 0x166c2ee84ac82f7 0x271c09f869e84e3 0x21c209fc1e118a2) (w 0x18c02c427b83e2 0x45c2fa40598b1e 0x30a071c25501c6 0x14b413441178426))) (q (q (w 0x84c15780e30656 0x168a071c11704aa 0x45e1098ccb071e 0x17e408b852d15a1) (w 0x45e5bc821902c6 0x45c071808101b1 0x8645258a1d16f2 0x25a2040c2550bf2)) (q (w 0x269c1e182bd087a 0xa14153836f069e 0x1c5c35f870f0dca 0x202071c1610256) (w 0x20610c89570672 0x1ea08bc3bf0511 0x1843d180010ee2 0x17e41f285370102))))) (q (q (q (q (w 0x1c3c1a7871e8257 0x13f400089ed0f56 0x5bc13d83a9007e 0x83c492866f0b46) (w 0x1842fc83e50256 0x20f201fc5370102 0xfa095c7a30002 0x83c061403f822e)) (q (w 0xd3c370836a8187 0x1ea208bc7a907f6 0x83c06e42138946 0x3de2fc80f701bb) (w 0x20410cc0150471 0x4041e440f781ee 0x3dc06185f90ca2 0x302413d40c3807e))) (q (q (w 0x30c3b28713085e 0x18407b80010f36 0x30e2fc80810a6e 0x30c109832d004d) (w 0x18401f80f70002 0x3dc03d80810a6e 0x5f405c403f8bf2 0x225a01fc03f0436)) (q (w 0xfc10d80e30552 0x20468d88848103 0xaa41754081807e 0xec403d80811096) (w 0x163c4b688d9078a 0x1640304081807e 0x14dc04086070173 0x18c3f84081807e)))) (q (q (q (w 0x20401f853700c2 0x34643f840c38b1e 0x181c01f88d9016e 0x58a040c0810186) (w 0x14dc05c8081043a 0x18141f24081807e 0x2de23f80818102 0x239c10a88e506e9)) (q (w 0x130c05b806100c6 0xfc2c785370102 0x280459b89d88103 0x290435080a70cae) (w 0x1fc40148b9503aa 0x212c093858f00c6 0x249430280eb18fe 0x2042c780630f6e))) (q (q (w 0x9ac3f840b7807e 0x212c3db86a11402 0x18c04080eb18fe 0x163c13080b7079a) (w 0x18140a440b7807e 0x2043db8b95007e 0x2dc01f858f00c6 0xfc2c780630fe2)) (q (w 0x2040b180608103 0x10e403040b78a6e 0xfe01f85370102 0x204030847f07b5) (w 0x23dc3dc40b98a6e 0x2e405b803f0b56 0x14dc0408061046e 0x1414297403f841e))))))) (q (q (q (q (q (q (w 0x11544da8c6d0566 0x131414c8d43037a 0x208a040c3b3068e 0x1d6445c82371726) (w 0xfc45187f10b32 0x6ec43c40b78faa 0x208a05cc4510002 0x1f5400080c3846e)) (q (w 0x5a40ea818681c7 0xa9c25b846d0962 0x20442582d1110a 0x9fc15f80a5054a) (w 0x1afc66b80811096 0xa43ac87570d02 0x2e43ea87f10b32 0x38c43c80811096))) (q (q (w 0x1f54061803f1146 0x1fc420888968103 0x20601f88a30102 0x2e60b084fd02a5) (w 0x2dc040812708a1 0x2de2cc87d28103 0x4fa071c1dd1a05 0xd8207bc4f302c2)) (q (w 0x18245034101859a 0xf941398d3282c7 0x168c01f87d10b1e 0xae40e6417d841e) (w 0x28044ae873d0d9e 0x1f440ec820f0cf6 0x1f520ddc7b9007e 0x8cc5bc802700ca)))) (q (q (q (w 0x60c5fd81690f7a 0x5f43cc80290376 0x1df42d084c10f82 0xfc3e881d9041e) (w 0x19ea0bec7b902c2 0x7644fc8183871a 0x1ee40b0803f0fa2 0x17f431581fe8377)) (q (w 0x1ef425986e70e06 0x1f2400083fb02b6 0xb142d387c7077e 0x1df40dd87c1038e) (w 0x1f4427c820f0f7e 0x5f43dc8161007e 0x1f54032821082b7 0x1f443be82610bfa))) (q (q (w 0x1960be87b9007e 0xe342fd873b14d1 0x1943de80630faa 0x56c3cc86630f82) (w 0x13e40ec858f02fa 0x1963dc803f0fa2 0x1f442fd84d50fa9 0x132c45d87b9007e)) (q (w 0x11d40ec82b50572 0x19461287130e7a 0xfc3e887b902c2 0x5f62a9821082b7) (w 0xffc1df8799172a 0x22e423a820f0b46 0x309438987650e32 0x1940ad87c102c2))))) (q (q (q (q (w 0x56e01f87d10f72 0x31443dd84210f31 0x17f42fd87bd1166 0x1d9426a87d502b6) (w 0x309438c87131172 0x1ee4107816100ca 0x19601f87d109f2 0x1f041fd833301c5)) (q (w 0x3c447287bd0f8e 0x83c01f87d10bfa 0x1f1a0adc0650f9a 0x2b8407887c1064a) (w 0x16ac48884190f92 0x764107815b0faa 0xfc3e884f90f72 0x1f1a078c0650f9a))) (q (q (w 0x1f04158832517d6 0x104c20c87c915c2 0x76410785ab1222 0xfc3e884f90f72) (w 0x1f020adc0650f9a 0x1f1c3658a690386 0x1ef45ca80010d46 0x1e640ad87d50bfa)) (q (w 0x13e40ec820f01e2 0x1f443dc80650f9a 0x18c3de40f1807e 0x3c42fd86090faa) (w 0x345407040f18b1e 0x1ce43e48163098e 0x144c3de85410f0a 0x83c3ea81490b12)))) (q (q (q (w 0x1943e684f903b2 0x3c401f87d10f72 0x29c09c855281c3 0xa9c06e80df004e) (w 0x1f043e48639069e 0x5bc26383a90f8e 0x1f4407085a10b46 0x1943e6820f007e)) (q (w 0xd543e340dd81e2 0x1ef43e4818f1266 0xccc0148b950596 0x1cec46d87451172) (w 0x1f04534873d0d76 0x83c07885a1098e 0x13e406e80650f9a 0xfc3e887b903b2))) (q (q (w 0x22cc071821081bf 0x37c3cc8d3307f6 0x29a4199873b11b6 0x16842d184c70f82) (w 0x83c2c780f101ba 0x1943e684f903b2 0x37601f87d10f72 0xefc1da81230c95)) (q (w 0x40206fc03f0bf6 0x154425c803f196e 0x29a43e040e189c6 0x44c36587c915c2) (w 0x1f1c1aa875f0ece 0x1f5421d85ab01c2 0x1f4427c87b903b2 0x37c25c846d007e)))))) (q (q (q (q (q (w 0x374107855109c6 0x29a2070c0650f9a 0x198c3b387c10d96 0x41fd87990b96) (w 0x1f4427c87b903b2 0x1ef42a880df007e 0x37427180e10bfa 0x38e10780650f9a)) (q (w 0xd6c65b82710b01 0x138c07080e30f8e 0x37423684b90aa2 0x19610780650f9a) (w 0x4dc282842b0f89 0x180c13a80d90576 0x79c218814681bb 0x1ee421787cd01ba))) (q (q (w 0x8bc12a8b7902d2 0x1d6434086030416 0x1f4c2cc874f12ba 0x2d43dd40dd80ca) (w 0x3743e885850466 0x1eea06ec0650fa6 0x1d3c46d82330946 0x1f5406e85850b22)) (q (w 0x298206ec0650fa6 0x69c13e40e18b62 0x10459180230276 0x24243168681116e) (w 0x1d343ac874f07e2 0x16641a0804714c2 0x11242d5858506c6 0x3445c88322808f)))) (q (q (q (w 0x23c3a683f706ca 0x1e64023859914c2 0x16ac2c287bf0efa 0x350403287d301ba) (w 0x98410882330f72 0x372023c4f10a02 0x1943e980471976 0x3760848394808f)) (q (w 0x1ef40008d410f31 0x73c53b4047808e 0x3c6106842281c7 0xe52080c41507e5) (w 0x161c1c182c907f6 0x1f0406787c9069e 0x68c3a686e50f7e 0x1f4c2cc874f11b6))) (q (q (w 0x11c3ea84e500ca 0xad405682ae8213 0x1f5429e82a50212 0x12407f823b01fa) (w 0x11b4495897d1726 0x22e4023836308ea 0x16643a788db0eb2 0x43cc80650fa6)) (q (w 0xae000802a8213 0x1f44084838d0f99 0x1943e985990e9e 0xfec1c241098f7a) (w 0x1f4c2cc874f12ba 0x2e43a7411380ca 0x2e603287d30b32 0x58427e85671541))))) (q (q (q (q (w 0x16643a7895d17b2 0xb82091c0650fa6 0x48c3e082430296 0x11c1b180650fa6) (w 0x44c05c83f10c16 0x1f1205cc1090fa2 0x44e0f6862f0b72 0x128c273860b0ab5)) (q (w 0x94c3dd81e91166 0x160c2ea850b049e 0x8ec12a87d50b56 0x1d3c46d874d1212) (w 0x12dc03287d30b32 0x13bc0204123808e 0x4ec06c83f103d2 0xd8c10f84a31506))) (q (q (w 0x8c410581750422 0x11c13080650fa6 0x1f4c2cc874f11b6 0x44a06cc12300ca) (w 0x1f542728601044a 0x1f34236812301b2 0x1f4402381090172 0x183c10840b98f72)) (q (w 0x1d3c46d85530a6e 0x1943e980b90b32 0x42611987ba81b3 0x44e05c88db0aa6) (w 0x4b402285230a89 0x97407e866b0e6a 0x99c137867f03f2 0x326c0d1805d1332)))) (q (q (q (w 0x1ef202ec4f903ba 0x1efc06c805d0226 0x1d6445c80b9008e 0x1d54365874f11b6) (w 0x11e03287d30b32 0x154c02380010421 0x16643a788db0172 0x1a023c0650fa6)) (q (w 0x1e3ac88b903aa 0x5a40c0809d1875 0x1d6434080470f8e 0x75403287d30b32) (w 0x1f4a05cc7bd0f72 0x3660ea806505d2 0x36411d80b90401 0x1ee205cc7b90f7a))) (q (q (w 0x166402387bf000e 0x1ef43e880650fa6 0x139c2bb87cc8227 0x7f43ea89a912f2) (w 0x1d6445c8239172a 0x1f4c2cc874f11b6 0x1e6411d81ef00ca 0x1ef408980d9041a)) (q (w 0xb4205cc7b90172 0x65c3e040d9813a 0x11c3e387c90372 0x44e03287d30b0a) (w 0xfc41e983d501b2 0x2e43df8a830642 0x1d3437280470f8e 0x26ea06cc74f11b6)))))))) (q (q (q (q (q (q (q (w 0x16dc2e38c0f07e2 0x1f1c2be85a90b72 0xbec64c4123808e 0xe2209bc4d3052a) (w 0x16bc280811301ba 0x4dc2e385cb0ade 0x1f240dc87c11a2a 0x161402387c70f7e)) (q (w 0x1d5c35f874d0dca 0x1f4c3a788db1256 0x77406b40dd80ca 0xc3209dc5850273) (w 0xb9415883470072 0x1f5409185ff01ba 0x1d3c46d80470f8e 0x4ec3e880d90073))) (q (q (w 0x2e402387bf0b32 0x3663de80650fa6 0x3ec323809300e1 0x1c6c37b861b0c26) (w 0x5ac6a087990046 0x1df40ab818102da 0x22e406c80470f7e 0x16643ac86810c5a)) (q (w 0x75405c80650fa6 0x1e62011c7bd0f72 0x1ee4011860d172a 0x16643ac88b901b2) (w 0x27403287d30f7a 0x1f1a011c0470f8e 0x1f32038c047013a 0x2704049c02309fa)))) (q (q (q (w 0xf5c05c80650fa6 0x2de03280b681b3 0x59417e892b051d 0x257446d847b08f2) (w 0x1efc00d80b70e9e 0x2e423187bd008e 0x1943e980230f9a 0x100430d86f48037)) (q (w 0x11e4009815d05fa 0x2dc3a7895d08f6 0x118c02387bf0efa 0x1f4c01187cd0172) (w 0x364049801b00ca 0x1d3c46d81de8027 0x4c01187cd016e 0x1f4c2c18a568027))) (q (q (w 0xd6c5f8401b80ca 0x2982011c2990146 0x8442d8835b1342 0x1f1c009826100e2) (w 0xa6403287d3008e 0x307a049c0470f8e 0x23ea05bc29314aa 0x147c2fa81b50826)) (q (w 0xcd43dc80b70a16 0x180429e8d1507b2 0x1efc3be87d504aa 0x23343728013008e) (w 0x16643ab86bf0e9a 0x1f0423a80650fa6 0x2de3e88381055e 0x106468b820b0db1))))) (q (q (q (q (w 0x1abc39a80b70b56 0x13e4280811104ba 0x1d3448480130f7e 0x1d3c46d892b05aa) (w 0x1f0403287d30b32 0xc7c03740b78126 0x1be29b853d04ca 0x14fc1ec8d1506d9)) (q (w 0x1bc3e88333035a 0xff4357825d0e6a 0x172c0bb87d50ada 0xabc05b89a90b8a) (w 0x1efc1c080930f82 0x1afc3a688cd008e 0x11d43aa86cb0eae 0x1d3c46d892b05aa))) (q (q (w 0x2de03287d30b32 0x236c00988b30211 0x1943e985990e9e 0x4c2d881088173) (w 0x2b3c243833a81b3 0x1f1c1ab807106fa 0xfc40918013008e 0x1d3c46d80d914c2)) (q (w 0x1f2403287d30b32 0x126462d40d9816e 0xb0c15f843d0556 0x9fc3dc80290336) (w 0x194c3cc807106fa 0x1f542d58a6307e2 0x1d3448487c101b2 0x1d5c35f87590d02)))) (q (q (q (w 0x1f1c05b87c906ae 0x140408886b3008e 0x236c49587bf0172 0x1f4c16a85990e9e) (w 0x1602038c09300ca 0x11b43e483570246 0x160c2c285870faa 0x1f4c2cc874f11b6)) (q (w 0x24e02387c700ca 0x48c2a985d70fa1 0x1d3c46d82610422 0x4c03287d30b32) (w 0x8c40ba8030816f 0x8ec285807f03de 0x174c30584b70aee 0x13e41e987d10036))) (q (q (w 0x242400987bf0642 0x24c03880470e9a 0x26a42738a830b56 0x1d3c46d80b70faa) (w 0xc603287d30b32 0x1e6404680a70189 0xc3c168820b0406 0x322c089823b0492)) (q (w 0xa541e983d50036 0x1f4428083f10072 0x16c42a988b30b8e 0x1efc3be82111256) (w 0x2424372801304c2 0x236c3ac862d0e9a 0x11c3e385990e9e 0x24c03880650fa6)))))) (q (q (q (q (q (w 0x62c3a7401b8062 0x1ee400d87cd0b32 0x312a018c0650fa6 0x196c046837d0dfa) (w 0x79c18486530f32 0x33c2fa87c1086a 0x1f4c2bd803109ca 0x11c3e3835700ca)) (q (w 0x2a5466387c50f72 0x1272018c0130c02 0x118c285858516f6 0x1d3446681ed0be2) (w 0x1f4c00986010b32 0xe600d87cd00ca 0x4c01c8b7f0061 0x1f4a018c01304aa))) (q (q (w 0x6c3e6806505b2 0x1eea01cc0310f92 0x4c3008039149e 0x5a45bc80128073) (w 0x1f242c38463093a 0x1d34466850b0062 0x1f4c01c84e50b32 0xc600d87cd00ca)) (q (w 0x1f3401889790fa9 0x16643a788db0036 0x15c2018c0650fa6 0x1f342cc874f11b6) (w 0x1f4403287d30036 0x5a406d40398062 0x1d64340801316f2 0x1f3403287d30b32)))) (q (q (q (w 0x1f5401887d10036 0x8dc009c7b90072 0xc65f78a688037 0x7d442584f9172a) (w 0x1fc401f88a103b2 0x3dc44b4039814a 0x208c07580130072 0xfc45087f10036)) (q (w 0x4a01cc0bd1146 0xe422880eb0136 0x2aa01cc8a3017a 0x1edc023c01b00b2) (w 0x1a01cc8a30072 0x228411b88230002 0x166441b87b70102 0x1e00980390fe2))) (q (q (w 0x1c00980550185 0xe61fd8280800f 0x1560ec84f914d1 0x4a02cc2a7026d) (w 0x13dc64140658816 0x1fe050801280e3 0x1a040c1410025 0x2d43f640938266)) (q (w 0x1f6c0bc409b8a7a 0x5400940a18efe 0xedc0508007014f 0x2f1c2c3809a8143) (w 0x2a141fd808b0fca 0x166204dc5b11a82 0x88414283ab0096 0xbc3ee809b0fd2))))) (q (q (q (q (w 0x350407887d70c8a 0x4c04f80cd0842 0x3fc05087e3000e 0x172a017c0a10fc6) (w 0x3cc534409b87f6 0x1fbc01f87ed09f2 0x2ae00d87d88143 0x172c3b386cb0142)) (q (w 0xfc3f684f907f6 0x251449c40a18fde 0x131c3f48c2502ae 0x43cd895b0cc6) (w 0x2843ee801b0fb2 0xfec2e587650e26 0x1fbc01f87ed09f2 0x1c1bd879a8143))) (q (q (w 0x2ac3f780630002 0x2f1c06940a18142 0x3e41ca40b781aa 0x14f403789a70aea) (w 0x17fc10387dd055e 0x88453087ed07e2 0x354411a85b10aa6 0x1240ed872f0026)) (q (w 0x22e446d892b0346 0x1d3c34786e5119a 0x1f6c2ca874d0eb2 0x1e6c1b180ff000e) (w 0x161c1c080ab0002 0x128c6a8406f8142 0x1bc4c6874f11b6 0xbc6aa406f8142)))) (q (q (q (w 0x1f94000879b041a 0xbe055806f0142 0x1be01780a70fc5 0xdcc0bc808b0f35) (w 0x1dfc3ed806f000e 0x354401787e3014a 0x1be00982370fb2 0x9040a6841f0641)) (q (w 0x236c00a800715fa 0x16543a6874f1212 0x354401787e30fb6 0x161c00982370fb2) (w 0x31c200ac06f0fca 0x862037c3570742 0x1f640318007043e 0xbc3f180150036))) (q (q (w 0x29400940159aa2 0x2860318820805f 0x2084052c0170fb1 0x2ae02a881e814f) (w 0x2e60ea81d9103d 0x205a055c0ab101d 0x4ac40740c3875e 0x3360f287d8818b)) (q (w 0x432067c08b102d 0x34e100820302ea 0x325a06cc58312e9 0xfc29b860b0142) (w 0x3ae0ba84ae81bb 0x4a07bc4091379 0xfc454140f9880e 0x42628182f481f7))))))) (q (q (q (q (q (q (w 0x4360ea838d1a4d 0x208401481831a8d 0x44e28783788223 0x3da091c42d000d) (w 0x26d417a81d70afe 0x6f41d98299098a 0x4ae2ff800681ef 0x4ba099c43f05fd)) (q (w 0x16643ac88b915ba 0x1a097c0630fc6 0x198c41e414184b2 0x4fc39d87a90572) (w 0x9843528161071a 0xfc43a887109ea 0x4bc003807b0bf6 0x4fe3f1824b10ee))) (q (q (w 0x13d43a987610e75 0x23dc2d885ce828f 0x1f8c125813f10e2 0x1ea4077883c827f) (w 0x1a7c39d8b9500aa 0x1f8c01f8875027e 0x7c00580ca8293 0x67c0c681910646)) (q (w 0x20246238157034a 0x1a8432b820f046a 0x3bc3d4812718a2 0x4fc2c788290f16) (w 0x1a143f182610d4a 0x13e42e583f500e2 0x21d40a488db0026 0x644006400b807e)))) (q (q (q (w 0x2d0c08e82a10c6a 0x3613781210eba 0x163c414878b1abe 0x1c434282610d4a) (w 0x4c27c85cb07ea 0x1d1445c814911b6 0x21d4005883d00aa 0x1ea005c7e3007e)) (q (w 0x4bc2c7800b128e 0x1f8c57c81068017 0x17fc03385e10b52 0x4bc00385bb00f6) (w 0x1f8a00fc00b10ee 0xc1c2ae81c9140a 0x5a406385b502ae 0x11742ef84b70a0a))) (q (q (w 0x1ec5b785dd003e 0x1c13085b70b72 0x4fc0058877025e 0x11742828576803f) (w 0x2c130818102ae 0x1aa429140c7827e 0xf640da84d10d56 0xa94199808514d2)) (q (w 0x5a42ef84b500ce 0x11b4097800708ea 0x1b2c3ab86bf027e 0x2c43b85990eaa) (w 0x32c063807a8197 0x16643ac868103aa 0x31e17b800b10ee 0x142c272808500cd))))) (q (q (q (q (w 0x2c43b812f000e 0x98422e807a810b 0x39c00940cb8016 0x172c5b787fd07e2) (w 0x30fc27385031166 0x32c29e84b7055e 0x1d3c46d8085018e 0x11b409780070b32)) (q (w 0x20f40058877027e 0x64c15740858fc6 0x166443b40c78a7a 0x2f7402b40cb8016) (w 0x1f8c06587591172 0x7c04280c700ce 0x21dc0978007027e 0x4cc1c340e78016))) (q (q (w 0x39e07387a881df 0x61c0a781b301e9 0x1a040f08029178a 0x22e44f2805701fa) (w 0x1f8c07380cb0eb2 0x4fc00f80c700ce 0x2c43b812f000e 0x2e4a042c83d010a)) (q (w 0x1f8c1a68383087e 0x1d642c086e51172 0x16c42ca8a610e9a 0x17fc54382a50b0e) (w 0x4bc00385370a7a 0x4fc236800b10ee 0x1ff403d8085003e 0x16041af886c810b)))) (q (q (q (w 0x154c3b28905131a 0x1ff409f846d003e 0x2c43b808500ce 0x2160ea80d6803f) (w 0x7c063c2350025 0x19c414813a803f 0x17fc0058877003e 0x19e097800700f6)) (q (w 0x7545b28d410f51 0x21dc00f87e300ce 0x16140ce400b8016 0x143428a8aae803f) (w 0xa84275800c80cf 0x99c11e8329047e 0xbb40eb400d83ba 0x20d401f88328197))) (q (q (w 0x1ed401f87b281af 0x2fec5c6810481cf 0x2f1450981e118a2 0x416215800681eb) (w 0x211a064c0c90025 0x2052083c849007e 0x3fc005412f8016 0x11e1bd804681ff)) (q (w 0x10a209fc03f19f5 0x16ac2ea4149896e 0x1d60fb80748297 0xb1a06cc0d900c5) (w 0x13a40cc414d807e 0x5762c6818482b7 0x1a0a8ccc302a1 0x16e400341638b6e)))))) (q (q (q (q (q (w 0x5ae2ee800682cb 0x1a0b6c5e1000d 0x178c003416f8bd2 0x5e6272800682ef) (w 0x1a0c2c527000d 0x954003418b8a5a 0x64e28d8006831f 0x1a0cbc25b000d)) (q (w 0x17ec00341998a2e 0x69e2188006833b 0x1a0d6c5f5000d 0x17bc00341b98be2) (w 0x1e2fb80068377 0x97a0dec5cd0a69 0x39400941c38b9a 0x726207801281cb))) (q (q (w 0x4a04fc09f0025 0x4f400940998132 0x4c60988012827b 0x4a0e6c4050025) (w 0x51400941cf881a 0x4e09a8012828b 0x4d60a281cd08b5 0x111a0ebc1cf1569)) (q (w 0x20c5a341db8982 0x55c0b4820f040a 0x20e01489f9030e 0x104c09189a7102d) (w 0x233408c815c830f 0xab20f2c2a70dca 0x13e4d48965009e 0x203c3ec80b90105)))) (q (q (q (w 0xe2c3b58681007e 0xbc44b24083872e 0x23f2041c0610106 0x79e25c82ad01be) (w 0xfc05c851d00c1 0x72c45d41e98fb2 0x1cf401f80b90996 0x206c27a89ed0e26)) (q (w 0x72e3ec880f00c2 0x2874102819715a1 0x22ec2418581010e 0x7b64b2820f168e) (w 0x12242458037163d 0x1adc45d81a50582 0xd3c15381e50d06 0x18440688170c7a))) (q (q (w 0xa401f80b90396 0x7a44b2880f0716 0x45201bc15705ee 0xfc401b41158246) (w 0x20c02785c9022a 0x16a40b18165156a 0x72c0f482b10afa 0x7b201bc06109f2)) (q (w 0x7a40e5803701da 0x1aec39e80aa806f 0xe2c030803f0ede 0x205c3ec880f054e) (w 0x13c1078530809f 0x13c01b87d8809f 0xefc4b28940806f 0x8ac40d404f806e))))) (q (q (q (q (w 0xefc03084d50107 0x13e3ec804f006e 0x3440c8850d0c85 0x2e3c3ec40ed853a) (w 0xfec1b585b105f2 0x13e404d87650dba 0x176a08ac817069e 0x3b40808415017e)) (q (w 0x28d41b5808f022a 0x1b9436e87090b62 0x1d943b387690422 0x13e41fd809b0ebe) (w 0xdc15a80610f06 0xd3c31e838b009e 0x1d8c04140bf902e 0x13e404d87650e26))) (q (q (w 0x18405f83ad0fb2 0x2ffa01bc04f006e 0xdc0f3404f8132 0xc0460c4083809e) (w 0x19f40ab8689033e 0x24041b5808f04fe 0x83c2d38817069e 0x1e0c3ec80b90156)) (q (w 0x13c01b803f101a 0x1dac34582110b62 0x1d9436e87670d96 0x1da4384893107f6) (w 0x1841c584f90136 0x48c15740378106 0x11c40cc81bb096a 0x47c3808a46809f)))) (q (q (q (w 0x50c03482a10dca 0xae411684650506 0x189a041c46309e6 0x20c03883d900d2) (w 0x1da43a187170232 0xef43cf880d0e46 0x203c153863d0666 0xe8c40b80610772)) (q (w 0x1ac401b812f076a 0x1f62034c78302e2 0x1a435f80838ede 0xe8c40b82a71562) (w 0x1e7c03083b9101e 0xdc09783b5077a 0x47c20d835280d3 0x30a435b8082811f))) (q (q (w 0x1e7c04780690a2a 0x18431e83b5077a 0x205c1dc880f054e 0x1a601b812f0746) (w 0xed41de80830f3d 0xee440782a700c2 0xdc09783a3102e 0x12840d48546811f)) (q (w 0x1adc35d88cd0e7a 0xed4199808f0a2a 0x203c15380610c7a 0x4bc1d188170772) (w 0x504003408f806e 0x236c0384007837e 0x154c3f940bf8d72 0x4942228413000e))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c05f82a1004a 0x23c0548b9f101a 0x1b9452c86b911b6 0xa9c35b88cd0232) (w 0x1e7c1d1863d102e 0xee44078333077a 0x18401b812f076a 0x13dc0e881b0800f)) (q (w 0x14fc250854708d6 0x464003850b0936 0x1b94466873d14b2 0x20343c186b70d76) (w 0x18431e83b50666 0x2a41dc880f054e 0xef43cf83a3102e 0x20c0478037025e))) (q (q (w 0xed41de879f00d2 0xee440782a700c2 0xdc09783a3102e 0xdf426c81c0800f) (w 0x594607803f0342 0xd6c2c084e1037a 0x12b425881c5007e 0xe8c1dc82af08da)) (q (w 0x1c25c8037025e 0x1e01b812f013a 0x2e40b08c0d0e89 0xee4407803f0156) (w 0x4bc1da83bd0f3e 0x1f64003881b006e 0x960c18740800f 0x1a601b81db025d)))) (q (q (q (w 0x1a440780290049 0x9601f80b90716 0x1c01283f91035 0x250402d8b46804b) (w 0xdc097802f11fa 0x1d940be4007800e 0x206c2178713006f 0x1f640308025000e)) (q (w 0x1fc032837e800f 0x16e0a081b8804b 0x942030c2a7057d 0x58c17a4069897e) (w 0x4ac0dd407f82ca 0x1fc04982f48107 0x4410408f8256 0x24e01f853701ce))) (q (q (w 0x259a054c1cd05e9 0x136405440ab87e2 0x139c05540a98626 0x2fe01f87ee8157) (w 0xf8c1ef80a90105 0x40600d80a081db 0x402076c03f01da 0x5a40274101807e)) (q (w 0xc9c0b081d50302 0x31dc26e80dd0fde 0x1dac34081010626 0x6c41085b10b92) (w 0xfc076813f112a 0x1ea027c4e707e2 0x69c03a809300ca 0x12fc0dd81b9095e))))) (q (q (q (q (w 0x16c402780bf064e 0x137406e83f11012 0xc4c63b84db09b2 0x6c080813f112a) (w 0x40402d803f01da 0x3b463b84dd09b2 0x13e189803f01ba 0x4a202dc1230375)) (q (w 0x25f440b40758246 0x21f40a9869f0036 0x6e4091823b15d2 0x4ac27383f10376) (w 0xc4c28484d909ba 0x3b600d881a817f 0x4061ef83e30375 0x6e2084c3130211))) (q (q (w 0x161c0554115832e 0x2fc3f240ab809e 0x4ac08081090156 0x2ac03f805a8157) (w 0x2a6054812b0626 0x7ec005c0010015 0x139c1f888ac8157 0x2baa027c0a9009e)) (q (w 0x19447540a9876e 0x2d8205fc3b3005e 0x362080c029161e 0x16c15740d983aa) (w 0xc4435405b895a 0x654449403183ba 0x192084c895007e 0x984000812f024e)))) (q (q (q (w 0x27c017827a823f 0x4960a08af88247 0x4f402f819701a5 0x3c40ba8cea81a7) (w 0x1832094c20d11a2 0x984091813f82ce 0x15413688428283 0x42435183f10d96)) (q (w 0x1ebc130827b172a 0xfc44987e90282 0x6744a04109912a 0x9ec0848143876a) (w 0x225403182610282 0x3040ae8b868213 0x95c33983871086 0xa545df831d07aa))) (q (q (w 0x2b745a183030266 0x31c40182df1166 0x22e434088db1256 0x1d3c449811b0dca) (w 0x2144ba874d0eb2 0xb4443e85870b2a 0x48c417879116b2 0x5043d7827b03e2)) (q (w 0x4243f4826103aa 0x21408f89fc810b 0x5043d787e90212 0x3a44ea408581da) (w 0x1dc01940c18a26 0x3f40da831a8067 0x9bc06d81890a82 0x43434f867b0e76)))))) (q (q (q (q (q (w 0x58427e889f071a 0xdc413740e983aa 0x7407840ed9172 0x204424828500a2) (w 0x21402388210fde 0x10bc0768718803b 0x13c63b818500d2 0xd1c22f81cd039e)) (q (w 0x7540b080810782 0x14605e80e901ba 0x14400e80a900f5 0x20843f780e901ba) (w 0x2f4042809f008e 0x207c4fa8036803b 0x27c0674037810a 0x11e27e8aa10b0e))) (q (q (w 0x2ad40c28a0900d1 0x117c0e681cf009e 0x11c40783c1068e 0x13f404080370256) (w 0x326c1694037810a 0x4ac04b829e808f 0x2040428047103e 0xedc012827f00ca)) (q (w 0x11e27e804680a3 0x11c40f812b04ad 0x1204389876500a2 0x1941db802504fe) (w 0x13f401a8037025e 0x7404080850fb2 0x1c643b5803c803b 0x960b081d501da)))) (q (q (q (w 0x21405e801d002a 0xd60038820803b 0x6b201bc1e106cd 0x4012403d832e) (w 0x940424047810a 0x3d40a1889e804b 0x22cc3b587671172 0x2022028c4fd02c2)) (q (w 0x940428051018e 0x9601a8047025e 0x2122023c18b0229 0x14601f80850222) (w 0x514396804700bd 0x14412b83b30026 0x39c0978065005e 0x9429b80dd0126))) (q (q (w 0x540428411003a 0x760c5803c8027 0x31da012c4bf095d 0x6c009403d82c6) (w 0x11e0df88fe8027 0x1a2c0d980050349 0x48419880db0312 0x5ec0f1867b0ed6)) (q (w 0xfec1c6810d03be 0x1460f0816109ea 0x4c034c007014d 0x5fc145800480f7) (w 0x804441816913de 0x67c11d81af015a 0x1a0436e8267034a 0x83409088b90d16))))) (q (q (q (q (w 0x32cc3b58765007e 0x13f40ef808901ce 0x5840ea83fb00a2 0x1ec0978013010a) (w 0x1fdc6a08128800b 0xec0258285024a 0x16643a788db0946 0x12c3bd802a8097)) (q (w 0x22dc1fd8051175e 0x21400285990e9e 0x5403d812f0026 0x75427e8cb2800b) (w 0x4c042811b025e 0x1600a807b000a 0xae00280a3027d 0x71c47b85b1042d))) (q (q (w 0x58410781470f46 0x1d3a025c7b501ce 0x12c0168593071a 0x1400980850056) (w 0x1a7a002c01500f6 0x89c5ca856d0e3a 0x1403d8013010a 0x3e417a4005802a)) (q (w 0x4c402f40138392 0x6c002402b827a 0xf60b2803c800b 0x12e00289e70109) (w 0x14031801b0069 0x18c01a40058096 0x5d42908024806b 0x12e01082be804b)))) (q (q (q (w 0x5a028c4750009 0x2d440f4017972a 0xd6404a40638fe6 0x1ee0b281050806) (w 0x12dc065807f11fd 0x12042c00508da 0x11c40440238046 0xfd445c868b001a)) (q (w 0x1540f1874507fa 0xa64002400d8666 0x24e14b8004808f 0x1204ac48f0009) (w 0xa6c00240978916 0x2b628280048153 0x12067c0510521 0x124c00240db898a))) (q (q (w 0x3a6281800481bb 0x1207acae10009 0x1d2c00240f9981e 0x43632780048213) (w 0x12021c0430009 0xc44002411199e2 0x2460488004822b 0x1208fc5770009)) (q (w 0x12dc00241238972 0x4c625d8004824b 0x1209ec46d0009 0x524002413f936a) (w 0x1f603e80048283 0x12028c05102a9 0x7d400241458da2 0x5261778004828f))))))) (q (q (q (q (q (q (w 0x12037c06f0009 0x3dc00240df81be 0x32e065800481ef 0x6f2002c6c10009) (w 0x12c4256817509c2 0x2bc4a94153827a 0x30d44a9415587da 0xbd4002804d07c6)) (q (w 0x32c023813f06b6 0x362026c13d024a 0xb3c00a80a5024e 0x3ec04840a5806a) (w 0x8a404e88db0fae 0xd44d787d90e9e 0x203c12087f681b3 0x5a42858b610baa))) (q (q (w 0x45415784b1095a 0x47c04a839f02ae 0x26a41f884e70cba 0x242434088db14c6) (w 0x26bc3a687590e9e 0x16ac1ad800501b2 0xb3c09e81250b06 0x13602680a5006a)) (q (w 0x554157865505e9 0x28c011820d074a 0x32c1ad804d000a 0x141a011c13d024a) (w 0xd6c002869309ba 0x30c4403404d828a 0xd42c180630452 0x23fa031c74f11b6)))) (q (q (q (w 0x4f401780650122 0x8c05289af00c6 0x25c2aa4063806a 0xabc1ad800502a6) (w 0x28c10683a50c1a 0xd4011804d00c6 0x545ad80168047 0xdf40b180f8802f)) (q (w 0x1941ad8063800a 0x4f403d802f0123 0x5c03d8090812f 0x1e7a00bc09d027a) (w 0x5c01687b30272 0x5e011808506c6 0x227c424800d012d 0x5c3ca88210fde))) (q (q (w 0x8c042804d027a 0x4f40b288f4801b 0x18c0e4807e802f 0x34051835b000a) (w 0x3600d8023002e 0x1604256815302d5 0x83c45d835b196e 0x3401f8123002f)) (q (w 0x160c01a400d827a 0x1f6c35f8bba8047 0x2fc4d788250eae 0x347a031c27704f2) (w 0x18a03dc5970052 0x20d43d0801b014a 0x1ec4124063801a 0x1662048c27704f2))))) (q (q (q (q (w 0x20943ed80291a3e 0x9dc13c8085009a 0x18c00688350f42 0xfc09e8016809b) (w 0x5ca00bc04d0246 0x540ea860d02ae 0x5c006880d0146 0x6c0508023009b)) (q (w 0x63c19f80168047 0x161c41540238046 0x834051804d074a 0x8c00b800d106a) (w 0x34091891c801b 0x44067400d802e 0x8e35780ce802f 0x13604481250129))) (q (q (w 0x18e27c82090cfd 0x21602a84f91225 0xfec0928281113d 0x16a04ac00d10ee) (w 0x16e09e81790256 0x5e4095807d00fd 0x12a02dc05b027a 0xc0d5404b850e)) (q (w 0x504047407d8646 0x4ac02d83470086 0x1f62021c179024a 0x2cf4151405b81fe) (w 0x160c4fc810100d6 0x4f40c980ea80d7 0x23e066879a80ff 0x3400d80ab014d)))) (q (q (q (w 0xfc40638040812f 0x16543a788db1506 0x940648583001a 0x6c006805b027a) (w 0x946188222804b 0x342ca874f11b6 0x55c03540258b06 0x9fc11d81b301ba)) (q (w 0xa94285807b0296 0x66c0b484b1095e 0x16ac2c1813d024a 0x53c1fb83228083) (w 0x2e41f584530226 0xa402082231766 0x236c3658025018a 0x1d54484862d0d02))) (q (q (w 0x16543a687590e9e 0x1e0c2d5809700b6 0x6c09782cf101a 0x962c1800d0156) (w 0x3540e183c1021d 0x234c05781750406 0x31c07f80a70102 0x94106809f0036)) (q (w 0x13e40264025801a 0x165427386db04fe 0xfec000802d0cfe 0x34097813d014e) (w 0x236c0be40418036 0x16e2cc804d8e9e 0x22e446d86cb00b9 0x164c3ac874f0eaa)))))) (q (q (q (q (q (w 0x16c000802d0f42 0x1040218223025e 0xb600680250036 0x1e4567816d0ac1) (w 0x3c410180b70066 0x12b402f80af0252 0x2240bc812500fe 0x29c01d80d300c6)) (q (w 0x4bc1068025027a 0x34016809f0036 0x205c2c380b48067 0x326a020c01b0422) (w 0x10401b80ed0ed6 0x22c11180b909f2 0x2f401280330086 0x6c3068157002a))) (q (q (w 0x96006802d013e 0x1ed401d802b0251 0x284410807f0002 0x3443b81310036) (w 0xc2c44f402d804a 0x21401e816f02da 0xf1c03b85b1021a 0x80c02980f11012)) (q (w 0x17c057802b018e 0xec03f810903e6 0x43da8095041a 0x212400d80a11042) (w 0x1fbc09e83fb005a 0xae006802510ee 0x234c0788d1d0ed5 0x183440481570aa6)))) (q (q (q (w 0x76404f8081018e 0xac0508043113e 0x208400087b50fde 0x9400688770036) (w 0x3c0c68002804b 0x9c0d2819f146a 0x31c0ab868b0dba 0x26c5a3876b0eca)) (q (w 0x45c04c87a10ef6 0x30c00084f9069e 0x6c07a8007025e 0x22ec06f820f0cc6) (w 0x540ec812311fa 0x9401f800d0112 0x22401c80c48003 0x23f445d80df007e))) (q (q (w 0x9400080150246 0x6006801b025e 0x5dc00280870405 0x464e84ad02d6) (w 0x23f445d801b006a 0x48c2c7813d041e 0x24c18b4001804a 0x124011835c8007)) (q (w 0x360178cd4800b 0xd22007c08d0849 0x2443d0402384fe 0xfba012c0010b0a) (w 0x350400040278806 0x2cc00782d08057 0xb600d80a4801f 0x184006c27f0019))))) (q (q (q (q (w 0x2a0c1f8800f102e 0x236c35f87d90052 0x203c2c8874f0eae 0xb407b82b10b12) (w 0x6c0008035059e 0x1f7402c87e4801f 0x1ffa019c0010fb6 0x2b7409987f702a2)) (q (w 0xcc5c98025178a 0x162401782d1018e 0x1d6445c86e506c6 0x30bc07d87570d7e) (w 0x298c3a689090b56 0x236c4d485011256 0xd416785990e9e 0x3dc01bc01b0002))) (q (q (w 0x186a007c00f005a 0xb6c085811b120e 0xb3c063821106ba 0x1d342d58783101a) (w 0x1d3c46d87590c5a 0x4bc055808f13aa 0x6c0008035001e 0x40608034801f)) (q (w 0x1f6405c802d8036 0xda01cc01b103e 0x1fb400f8127017e 0x3c01a80390016) (w 0xb400d8001059e 0x3e007803901e6 0x1ea016c01b00d1 0x161403287d9001a)))) (q (q (q (w 0xac403a8817054e 0x207c01680f7101e 0x3c3cf80071042 0x4d2006c01b0002) (w 0x73c0014035820a 0x7ac0398035156a 0x5242ac81850316 0x6c1a380db0256)) (q (w 0x116c0c580c88007 0xbd40b281050106 0xc02780ad01d2 0xe007812b068e) (w 0xd60c281630105 0xde00d81cd03ad 0xd0c05d88bd05e9 0xdc22d814d0696))) (q (q (w 0x61c00e80c9006a 0x1b9400180c50562 0x4bc2c285970e9a 0x4ac0038821001a) (w 0x6c40f800f005a 0x1342c940038002 0x1c41080030b0a 0xdf2001c0010036)) (q (w 0x7c00a40078026 0x360008003024e 0x36c09f835b000d 0x342003c02f008e) (w 0xa8416181b70042 0x1dec3d083fd0882 0x40018121119a 0x16c40db80b08027)))))))) (q (q (q (q (q (w 0x4a00ec0010ada 0x7453083f10046 0x7c6a7897d0242 0x236c35f892b0f36) (w 0x1d3c3ab88cd1172 0x165416a874d0eb2 0x4ec3d980070f46 0xd8c2c2858f001e)) (q (w 0x1dec3d0802f0006 0x1f5a006c001001a 0x42c2803301c2 0xb8c16e80ee8027) (w 0x2d0c0858a610a02 0x1fdc41f85b103a6 0x24ac3a686e50f0e 0x2f1400f874f11b6))) (q (q (w 0x16142ca87591172 0x186c18e40218002 0x3194071814f0032 0x7c37b80210052) (w 0x24ac009802503aa 0x1b9434088db0d7e 0x1d343ac874f0eae 0xb441b185850b2a)) (q (w 0x19406380bf005e 0x4e0008003001a 0x3f403681b705cd 0x29845c9897d0ada) (w 0x233437281370f36 0x1afc3ac88b90e9a 0x1d3c46d892b0eae 0x1eac15385850b2a)))) (q (q (q (w 0x1e8c00782b100ea 0x1dec09d87b301ee 0x3400187a106c6 0x72006c0010026) (w 0x1e6c5c9897d0242 0x98c008800518c2 0x3c1fd830514e2 0x2c3bd87a1025e)) (q (w 0x22e43a688cd001a 0x1c243a788db0eb2 0xc2c285950eae 0xb6a002c01b0002) (w 0x932008c21f0b62 0x14007812d008a 0x97434c82470cce 0x1243d081a31256))) (q (q (w 0x444be80fd025e 0x1d6445c8b930236 0x1d3c46d800b0f36 0x3400185850b2a) (w 0x2fe2002c01b0002 0x195c0ac815f06d2 0x2e5401486a11406 0x1c424801503aa)) (q (w 0x20d43ca812706c6 0x14e2003c003000a 0x1184497834d087a 0xfd437286cb06fa) (w 0x65434e86a307e2 0x18ec4418015172a 0x20d43ca804700de 0x227c27c81dd005e))))) (q (q (q (w 0x40028003000e 0x212427c8030801b 0x14003800d113e 0x53c1b440078006) (w 0x35c083802917f2 0x49c32b8b5d000a 0x2e543508a010dee 0x15bc29c400d8006)) (q (w 0x19c55185c5107e 0x326c1f883f5087a 0x65402a846106f2 0x2d74006810309f2) (w 0x236c32b86bb0d96 0x1a7c35086a30dca 0x49c1b18b950d3a 0x51c001801501e6))) (q (q (w 0x4003803f005e 0x3604e8146800f 0x176408c800900a1 0x2a8c3d582a70596) (w 0x172c64d83f107ea 0x233446d86bb00e2 0x1ce439d873d005e 0x7741b184f914d2)) (w 0x343d183330006 0x1400380e70f6a 0x78002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102),(1,1245248),(2,1245305),(3,14295433313),(5,14227611673),(7,1245311),(11,1459208065542299669),(13,193),(19,75566055066688480936673376),(21,153),(30,1130539859603079288),(37,12101446958458664722437),(43,1441214007528112169),(50,14832803936),(51,2292187139034779041122569016295430),(62,6896281734222374313926686580719620),(77,208914457829461),(84,14295867589),(97,963886881375977558),(98,954873085051469896),(99,187),(114,1794203),(115,83570937692184),(130,122610244370528),(133,1860043274912604195),(136,1126019767905960133),(142,14462684238689358585862),(151,14228652116),(161,136903492878432),(173,62129588461616),(178,16846119038),(206,141303955308640),(290,140754200223840),(560,202317723467817),(594,140754200109152),(681,25502294075),(854,3219781),(861,3449161),(869,3481969),(878,3449173),(1116,3547457),(1332,13577312604388260913200),(1426,1531277205727518740),(1479,67077793251369),(1498,6107603012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1ab45da80171649 0x9bc07e811d00ce 0x428a833100ae 0x1e843cd84610a82) (w 0x1dac45c81dd0ef6 0x1d9c36587650dba 0x39c09784f90136 0x1400180070016)) (q (w 0x312004c01b056a 0x1d9c365800914d2 0x77409784f90136 0x14003800b01ce) (w 0x9a003c01b0006 0x5941ac810501ca 0x442004c007001e 0x3c1be80a9007a))) (q (q (w 0x194004835b000a 0x3c0a1809d000e 0x6741224009800e 0x2400587b5001e) (w 0x3600380050006 0x1aec36e804b00f9 0x1d7c3b2832f0216 0x1e742d88553171e)) (q (w 0x1e6c3bd87a1018e 0x4bc07381dd02b6 0x31400680c3054e 0x1ed4007819d094a) (w 0x1c00280030016 0xac00d80010012 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h22 h28 h44 h52 h58 h62 h64 h73 h84 h90 h91 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4058,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2351 u14 14),Z3299⟩,⟨⟨Z386,Z4143,Z386,Z386⟩,Z1723,(R (R Z2567 u52 52) u58 58),Z3515⟩,⟨(R u7 Z716 7),(R u37 Z1912 37),(R u62 (R u22 Z2773 22) 62),Z3758⟩,⟨(R (R Z992 u28 28) u52 52),Z2170,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3907⟩⟩,⟨⟨⟨Z157,Z4076,Z157,Z157⟩,(R Z1469 u30 30),Z2395,Z3327⟩,⟨⟨Z479,Z4164,Z479,Z479⟩,(R (R Z1762 u66 66) u97 97),(R Z2619 u52 52),Z3616⟩,⟨Z768,(R u37 (R u7 Z1974 7) 37),Z2831,Z3789⟩,⟨(R (R u22 Z1100 22) u30 30),Z2251,(R (R Z3100 u122 122) u123 123),Z3946⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4107,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1557,Z2450,Z3386⟩,⟨Z551,(R (R Z1843 u44 44) u52 52),Z2681,Z3660⟩,⟨Z797,Z2049,(R (R Z2881 u52 52) u64 64),Z3830⟩,⟨(R u71 Z1171 71),Z2267,(R u62 Z3166 62),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z334,Z4124,Z334,Z334⟩,Z1606,Z2488,Z3445⟩,⟨(R u73 Z626 73),(R u37 Z1873 37),(R u101 Z2740 101),Z3713⟩,⟨(R u22 Z877 22),(R u121 (R u73 Z2109 73) 121),Z2910,Z3874⟩,⟨Z1200,(R u101 Z2307 101),Z3241,(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2366,Z3309⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z4148,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1728,Z2580,Z3531⟩,⟨(R u7 Z723 7),(R u101 Z1933 101),(R (R Z2804 u86 86) u126 126),Z3762⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2194 u44 44),(R u57 Z3010 57),Z3918⟩⟩,⟨⟨⟨Z161,Z4085,Z161,Z161⟩,Z1473,Z2408,Z3335⟩,⟨Z500,Z1788,Z2636,Z3620⟩,⟨Z778,(R u101 (R u71 Z2000 71) 101),Z2837,Z3806⟩,⟨(R u7 Z1135 7),Z2255,Z3105,Z3951⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4111,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1569,(R (R Z2460 u44 44) u64 64),Z3417⟩,⟨(R (R Z571 u28 28) u44 44),Z1853,Z2690,Z3666⟩,⟨Z802,Z2056,(R (R Z2885 u52 52) u64 64),Z3835⟩,⟨Z1182,Z2271,(R u62 (R (R Z3183 u30 30) u58 58) 62),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4130,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2499 57),Z3470⟩,⟨(R Z649 u69 69),(R u101 Z1889 101),(R u62 Z2755 62),Z3719⟩,⟨Z917,Z2135,(R u57 Z2921 57),Z3878⟩,⟨Z1228,(R u101 Z2316 101),Z3252,(R Z3993 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1426 91),(R Z2376 u126 126),(R Z3316 u126 126)⟩,⟨⟨(R (R (R Z461 u9 9) u14 14) u26 26),Z4153,(R (R (R Z461 u9 9) u14 14) u26 26),(R (R (R Z461 u9 9) u14 14) u26 26)⟩,Z1735,(R Z2589 u122 122),Z3591⟩,⟨(R u71 Z740 71),(R u101 Z1938 101),Z2810,Z3776⟩,⟨(R u22 Z1032 22),Z2205,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3927⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4093,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R Z1499 u89 89),Z2418,Z3353⟩,⟨(R u73 Z523 73),(R (R Z1814 u67 67) u97 97),(R Z2644 u123 123),Z3641⟩,⟨Z785,Z2025,Z2850,Z3821⟩,⟨(R u7 Z1145 7),Z2259,(R u62 (R u57 Z3112 57) 62),Z3955⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4116,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 Z1584 91),Z2473,Z3430⟩,⟨Z591,Z1859,(R u37 Z2703 37),Z3690⟩,⟨(R u1 Z825 1),(R u57 Z2070 57),Z2892,Z3860⟩,⟨Z1189,Z2276,Z3231,(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4134,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u94 Z1636 94),(R u121 Z2525 121),Z3500⟩,⟨(R u94 Z690 94),(R u101 Z1896 101),(R u62 (R u22 Z2762 22) 62),Z3739⟩,⟨(R Z942 u27 27),(R (R Z2143 u44 44) u58 58),(R u57 Z2925 57),Z3882⟩,⟨(R u94 (R u90 Z1326 90) 94),Z2329,(R Z3259 u123 123),(R Z3998 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4072,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u90 Z1433 90),Z2388,Z3321⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4158,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1752,Z2613,Z3611⟩,⟨(R u71 Z751 71),Z1958,Z2817,Z3783⟩,⟨(R u22 Z1080 22),(R Z2220 u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4103,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R u94 (R Z1550 u86 86) 94) u126 126),Z2432,Z3380⟩,⟨(R u91 (R u73 Z535 73) 91),Z1822,Z2675,Z3653⟩,⟨Z791,Z2031,Z2862,Z3826⟩,⟨Z1151,Z2263,(R u121 Z3143 121),(R (R Z3960 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4120,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 Z1592 91),Z2484,Z3436⟩,⟨Z597,Z1866,(R u101 Z2729 101),Z3707⟩,⟨(R u22 Z865 22),(R u121 Z2096 121),Z2906,Z3864⟩,⟨(R u22 Z1195 22),(R u37 Z2287 37),(R Z3235 u64 64),(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4139,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u52 52) u58 58),Z3508⟩,⟨(R u7 Z707 7),(R u37 Z1906 37),(R u62 (R u22 Z2768 22) 62),Z3752⟩,⟨Z971,(R Z2166 u122 122),(R (R u57 Z2929 57) u58 58),Z3886⟩,⟨(R u91 Z1373 91),Z2340,Z3295,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4059,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2356,Z3300⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z4144,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1724,Z2571,Z3527⟩,⟨(R u7 Z719 7),(R u37 Z1913 37),Z2780,Z3759⟩,⟨(R Z993 u52 52),(R Z2191 u44 44),(R u57 Z3000 57),Z3909⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,(R Z1470 u30 30),Z2401,Z3328⟩,⟨⟨(R u90 Z482 90),Z4166,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R Z1763 u66 66) u97 97),Z2627,Z3617⟩,⟨Z775,(R u101 (R u71 Z1988 71) 101),Z2832,Z3791⟩,⟨(R (R u22 Z1101 22) u30 30),Z2252,(R (R Z3101 u122 122) u123 123),Z3948⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4108,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1562,(R (R Z2456 u44 44) u64 64),Z3388⟩,⟨Z557,(R (R Z1844 u44 44) u52 52),Z2684,Z3661⟩,⟨Z798,Z2051,(R Z2882 u52 52),Z3831⟩,⟨(R u71 Z1172 71),Z2268,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4125,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1614,(R u57 Z2490 57),Z3446⟩,⟨(R u73 Z631 73),(R u37 Z1879 37),(R u101 Z2742 101),Z3715⟩,⟨Z880,Z2117,Z2911,Z3875⟩,⟨Z1201,(R u101 Z2310 101),Z3246,(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4064,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 (R u90 Z1421 90) 91),Z2368,Z3310⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4149,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1729,Z2583,Z3534⟩,⟨(R u7 Z725 7),(R u101 Z1934 101),Z2806,Z3763⟩,⟨(R u22 Z1025 22),(R Z2195 u44 44),(R u57 Z3011 57),Z3921⟩⟩,⟨⟨⟨Z163,Z4087,Z163,Z163⟩,(R u94 Z1476 94),Z2411,Z3337⟩,⟨(R (R Z514 u9 9) u27 27),Z1791,Z2639,Z3632⟩,⟨(R Z779 u14 14),Z2011,Z2839,Z3809⟩,⟨(R u7 Z1137 7),Z2256,(R u62 (R u57 Z3106 57) 62),Z3952⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4113,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1574 u27 27),(R (R Z2461 u44 44) u64 64),Z3424⟩,⟨(R (R Z572 u28 28) u44 44),Z1854,(R Z2696 u84 84),Z3668⟩,⟨Z803,Z2057,Z2887,Z3854⟩,⟨(R u22 Z1183 22),Z2273,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4131,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2503 57),Z3472⟩,⟨(R u94 Z681 94),(R u101 Z1891 101),(R u22 Z2757 22),Z3721⟩,⟨Z921,(R (R Z2138 u44 44) u58 58),(R u57 Z2922 57),Z3879⟩,⟨(R (R Z1229 u84 84) u86 86),(R u101 Z2320 101),Z3253,(R Z3994 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1427 91),Z2382,Z3317⟩,⟨⟨(R (R (R Z465 u9 9) u14 14) u26 26),Z4154,(R (R (R Z465 u9 9) u14 14) u26 26),(R (R (R Z465 u9 9) u14 14) u26 26)⟩,Z1737,(R Z2591 u122 122),Z3596⟩,⟨(R u71 Z745 71),(R u101 Z1939 101),Z2811,Z3778⟩,⟨Z1041,Z2211,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3931⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4095,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u94 (R u90 Z1527 90) 94),Z2420,Z3372⟩,⟨(R u91 Z525 91),(R (R Z1817 u67 67) u97 97),(R Z2645 u123 123),Z3645⟩,⟨Z787,Z2028,Z2855,Z3823⟩,⟨(R u7 Z1146 7),Z2260,(R u57 Z3118 57),Z3956⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 Z1585 91),Z2480,Z3432⟩,⟨Z593,Z1862,(R u37 Z2710 37),Z3691⟩,⟨(R u1 Z830 1),(R u57 Z2076 57),Z2896,Z3861⟩,⟨Z1191,(R u37 Z2278 37),(R Z3232 u64 64),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4135,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u94 Z1647 94),(R (R Z2537 u81 81) u97 97),Z3501⟩,⟨(R u94 Z694 94),(R u101 Z1901 101),(R u62 Z2764 62),Z3743⟩,⟨(R Z943 u27 27),Z2145,(R u57 Z2926 57),Z3883⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2330,(R Z3260 u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4073,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 Z1436 90),Z2389,Z3322⟩,⟨⟨(R u73 Z473 73),Z4159,(R u73 Z473 73),(R u73 Z473 73)⟩,Z1755,(R Z2615 u52 52),Z3613⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),Z2824,Z3784⟩,⟨(R u22 Z1089 22),(R Z2221 u123 123),Z3095,(R Z3940 u84 84)⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,Z1553,Z2435,Z3382⟩,⟨(R u91 Z538 91),Z1831,Z2676,Z3654⟩,⟨Z794,Z2033,Z2863,Z3827⟩,⟨(R u71 Z1161 71),Z2264,(R u121 Z3144 121),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4121,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 Z1597 91),Z2485,Z3437⟩,⟨Z598,Z1867,(R u101 Z2732 101),Z3708⟩,⟨Z868,(R u121 (R u73 Z2100 73) 121),Z2907,Z3866⟩,⟨(R u22 Z1196 22),(R u37 Z2290 37),(R Z3236 u64 64),(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u52 52) u58 58),Z3509⟩,⟨(R u7 Z710 7),(R u37 Z1907 37),(R u62 Z2770 62),Z3754⟩,⟨Z973,(R Z2167 u122 122),(R u121 Z2939 121),Z3895⟩,⟨(R u91 Z1375 91),(R u62 Z2341 62),Z3296,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2359,Z3307⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4146,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1726,Z2574,Z3528⟩,⟨(R u7 Z720 7),(R u37 Z1915 37),Z2791,Z3760⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2192 u44 44),(R u57 Z3001 57),Z3911⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,(R Z1471 u30 30),Z2404,Z3331⟩,⟨(R u90 Z485 90),Z1765,Z2630,Z3618⟩,⟨Z776,(R u101 (R u71 Z1997 71) 101),Z2833,Z3792⟩,⟨(R (R u22 Z1102 22) u30 30),Z2253,(R (R Z3102 u122 122) u123 123),Z3949⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4109,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1563,(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨(R (R Z569 u28 28) u44 44),Z1846,Z2685,Z3663⟩,⟨Z799,Z2052,(R Z2883 u64 64),Z3832⟩,⟨(R u71 Z1174 71),Z2269,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4126,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1627 u28 28) u30 30),(R u57 Z2493 57),Z3449⟩,⟨(R u73 Z632 73),(R u37 Z1880 37),Z2748,Z3716⟩,⟨(R u22 Z883 22),Z2124,(R u57 Z2919 57),Z3876⟩,⟨Z1202,(R u101 Z2311 101),Z3247,(R Z3991 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4065,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 (R u90 Z1423 90) 91),Z2370,(R Z3313 u126 126)⟩,⟨⟨Z440,Z4150,Z440,Z440⟩,Z1732,Z2586,Z3536⟩,⟨(R u71 Z736 71),(R u101 Z1936 101),Z2807,Z3764⟩,⟨(R u22 Z1028 22),Z2201,(R u57 Z3013 57),Z3923⟩⟩,⟨⟨⟨Z164,Z4089,Z164,Z164⟩,(R u94 Z1477 94),Z2414,Z3339⟩,⟨(R (R Z519 u9 9) u27 27),Z1799,(R Z2641 u123 123),Z3633⟩,⟨(R Z780 u14 14),Z2022,Z2841,Z3818⟩,⟨(R u7 Z1139 7),Z2257,(R u62 (R u57 Z3110 57) 62),Z3953⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1579 u27 27),Z2468,Z3425⟩,⟨Z579,Z1855,(R Z2697 u84 84),Z3670⟩,⟨Z804,Z2064,Z2889,Z3858⟩,⟨(R u22 Z1184 22),Z2274,Z3211,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4132,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2516 121),Z3475⟩,⟨(R u94 Z686 94),(R u101 Z1892 101),(R u62 Z2758 62),Z3722⟩,⟨Z924,(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57),Z3880⟩,⟨(R u57 Z1253 57),(R u101 Z2322 101),Z3257,(R Z3995 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4070,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u91 Z1430 91),Z2383,Z3318⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4155,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1749,(R Z2592 u122 122),Z3608⟩,⟨(R u71 Z748 71),(R u101 Z1941 101),Z2813,Z3780⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R Z2217 u123 123),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3933⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z4097,(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,(R u94 (R u90 Z1532 90) 94),Z2427,Z3373⟩,⟨(R u91 Z529 91),Z1818,(R Z2646 u123 123),Z3651⟩,⟨Z788,Z2029,Z2856,Z3824⟩,⟨(R u7 Z1148 7),Z2261,(R u57 Z3123 57),Z3957⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1586 91),Z2482,Z3433⟩,⟨Z595,Z1864,(R u37 Z2716 37),Z3699⟩,⟨Z833,(R Z2086 u9 9),Z2902,Z3862⟩,⟨(R u22 Z1193 22),(R u37 Z2281 37),(R Z3233 u64 64),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4136,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1657,Z2541,Z3505⟩,⟨(R u94 Z697 94),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u22 Z2766 22),Z3745⟩,⟨(R u91 Z961 91),Z2158,(R u57 Z2927 57),Z3884⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u62 Z2332 62),(R Z3262 u123 123),Z4051⟩⟩⟩,⟨⟨⟨⟨Z141,Z4074,Z141,Z141⟩,Z1439,Z2392,Z3323⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4161,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R (R Z1760 u66 66) u97 97),(R Z2616 u52 52),Z3614⟩,⟨Z764,(R u37 (R u7 Z1971 7) 37),Z2829,Z3786⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z2222 u123 123),Z3096,Z3944⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4105,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1555,Z2437,Z3384⟩,⟨Z546,(R (R Z1839 u44 44) u52 52),Z2678,Z3656⟩,⟨Z795,Z2034,Z2875,Z3828⟩,⟨(R u71 Z1163 71),Z2265,(R u121 Z3149 121),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1598 91),Z2486,Z3439⟩,⟨Z599,Z1868,(R u101 Z2734 101),Z3710⟩,⟨(R u22 Z871 22),(R u121 Z2102 121),Z2908,Z3868⟩,⟨(R u22 Z1197 22),Z2299,Z3239,(R Z3987 u84 84)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u52 52) u58 58),Z3510⟩,⟨(R u7 Z713 7),(R u37 Z1910 37),(R u62 (R u22 Z2771 22) 62),Z3756⟩,⟨Z982,(R Z2168 u122 122),(R u121 Z2940 121),(R Z3897 u14 14)⟩,⟨(R u91 Z1384 91),(R u62 Z2343 62),Z3297,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4061,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u91 Z1392 91) u123 123),Z2362,Z3308⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4147,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1727,Z2577,Z3530⟩,⟨(R u7 Z722 7),(R u101 Z1932 101),(R (R Z2803 u86 86) u126 126),Z3761⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2193 u44 44),(R u57 Z3002 57),Z3915⟩⟩,⟨⟨⟨Z160,Z4082,Z160,Z160⟩,(R Z1472 u30 30),Z2406,Z3333⟩,⟨Z493,Z1773,Z2633,Z3619⟩,⟨Z777,(R u101 (R u71 Z1999 71) 101),Z2834,Z3801⟩,⟨Z1129,Z2254,(R Z3103 u123 123),Z3950⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4110,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1568,(R Z2459 u64 64),Z3412⟩,⟨(R (R Z570 u28 28) u44 44),Z1852,Z2687,Z3665⟩,⟨Z801,Z2054,(R (R Z2884 u52 52) u64 64),Z3833⟩,⟨(R u71 Z1175 71),Z2270,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4127,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2497 57),Z3469⟩,⟨Z635,(R u37 (R Z1888 u5 5) 37),Z2753,Z3718⟩,⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u86 86),Z2126,(R u57 Z2920 57),Z3877⟩,⟨Z1217,(R u101 Z2313 101),Z3251,(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4067,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 (R u90 Z1424 90) 91),Z2373,(R Z3314 u126 126)⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,Z1734,(R Z2588 u122 122),Z3589⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),Z2808,Z3775⟩,⟨(R u22 Z1030 22),Z2203,Z3052,Z3925⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,(R u94 Z1483 94),Z2415,Z3351⟩,⟨(R u91 (R u73 Z522 73) 91),(R (R Z1813 u67 67) u97 97),(R Z2642 u123 123),Z3635⟩,⟨(R Z782 u14 14),Z2023,Z2843,Z3820⟩,⟨(R u7 Z1143 7),Z2258,(R u62 (R u57 Z3111 57) 62),Z3954⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4115,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1580 91),Z2470,Z3427⟩,⟨Z581,Z1858,Z2700,Z3689⟩,⟨(R u1 Z814 1),(R u57 Z2067 57),Z2891,Z3859⟩,⟨Z1187,Z2275,Z3230,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4133,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2519 121),Z3477⟩,⟨(R u94 Z688 94),(R u101 Z1895 101),(R u22 Z2760 22),Z3724⟩,⟨(R Z938 u27 27),(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57),Z3881⟩,⟨(R u94 (R u90 Z1325 90) 94),Z2325,(R Z3258 u123 123),(R Z3996 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 Z1432 90),Z2385,Z3319⟩,⟨⟨(R u73 Z470 73),Z4157,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1750,Z2594,Z3610⟩,⟨(R u71 Z749 71),Z1957,Z2815,Z3782⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z2219 u123 123),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3937⟩⟩,⟨⟨⟨Z247,Z4101,Z247,Z247⟩,(R u94 (R u90 Z1538 90) 94),Z2430,Z3375⟩,⟨(R u91 (R u73 Z531 73) 91),Z1819,Z2674,Z3652⟩,⟨Z790,Z2030,Z2859,Z3825⟩,⟨(R u7 Z1149 7),Z2262,(R u121 Z3142 121),Z3959⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1588,Z2483,Z3434⟩,⟨Z596,Z1865,Z2722,Z3704⟩,⟨Z864,(R u121 Z2093 121),Z2903,Z3863⟩,⟨(R u22 Z1194 22),(R u37 Z2284 37),(R Z3234 u64 64),(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4137,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3506⟩,⟨Z700,Z1905,(R u62 Z2767 62),Z3746⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z2164 u122 122),(R u57 Z2928 57),Z3885⟩,⟨(R u91 Z1372 91),(R u62 Z2335 62),(R Z3263 u123 123),Z4053⟩⟩⟩,⟨⟨⟨⟨Z155,Z4075,Z155,Z155⟩,Z1447,Z2394,Z3324⟩,⟨⟨(R u90 Z478 90),Z4162,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R Z1761 u66 66) u97 97),(R Z2618 u52 52),Z3615⟩,⟨Z765,(R u37 (R u7 Z1973 7) 37),Z2830,Z3787⟩,⟨(R (R u22 Z1098 22) u30 30),Z2250,(R (R Z3099 u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4106,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1556,Z2439,Z3385⟩,⟨Z547,(R (R Z1842 u44 44) u52 52),Z2679,Z3658⟩,⟨Z796,Z2035,(R (R Z2880 u52 52) u64 64),Z3829⟩,⟨(R u71 Z1167 71),Z2266,(R u121 Z3150 121),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4123,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1603,Z2487,Z3443⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z1869,(R u101 Z2738 101),Z3712⟩,⟨(R u22 Z876 22),(R u121 (R u73 Z2106 73) 121),Z2909,Z3873⟩,⟨Z1199,(R u101 Z2304 101),Z3240,(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1712,(R Z2566 u58 58),Z3512⟩,⟨(R u7 Z714 7),(R u37 Z1911 37),(R u22 Z2772 22),Z3757⟩,⟨(R Z991 u28 28),(R Z2169 u122 122),(R u121 Z2942 121),(R Z3899 u84 84)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u62 Z2346 62),Z3298,Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
