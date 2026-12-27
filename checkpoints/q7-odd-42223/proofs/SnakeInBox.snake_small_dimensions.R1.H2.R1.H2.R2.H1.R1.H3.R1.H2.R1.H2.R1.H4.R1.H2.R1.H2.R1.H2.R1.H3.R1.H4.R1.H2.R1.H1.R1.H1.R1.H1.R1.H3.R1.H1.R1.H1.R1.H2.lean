import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 3557105699) (lf 117111747289221) (lf 9076870067985174806694)) (node (node (lf 2214731789) (lf 2080894) (lf 2214731789) (lf 2214731789)) (lf 102816082665643) (lf 1513262256791060496) (lf 16040960177)) (node (lf 118209782145171) (lf 11879653521) (lf 1008925627905638552) (lf 17114816731)) (node (lf 4228128799) (lf 106115557187741) (lf 140202833862815) (lf 3309861))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (lf 10773348923201055637508) (lf 40136939708425) (lf 128108608430249)) (node (lf 1204243) (lf 4094009357) (lf 6107586579) (lf 974931)) (node (lf 119307817394313) (lf 16376103093) (lf 16846135515) (lf 9445881521099734106334)) (node (lf 1318945) (lf 69823350956087) (lf 53332488618016) (lf 3277119))) (node (node (node (lf 92919001325701) (lf 109963645616186) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 8560262142083443753096) (lf 16040943787)) (node (lf 46732801122323) (lf 4228243495) (lf 134705007239381) (lf 2056419)) (node (lf 120407194837147) (lf 16510279846) (lf 12839366271999406604316) (lf 3285391)) (node (lf 53330676293649) (lf 35738356162593) (lf 7181492323) (lf 3211601))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824393) (lf 6241755149) (lf 1957999)) (node (lf 47830433718291) (lf 11215841098488869093392) (lf 8191327264458147414166) (lf 7986798679)) (node (lf 2213753419977885646860) (lf 137451504222362) (lf 69825498701915) (lf 3178773)) (node (lf 123705863905425) (lf 1613893) (lf 1099008066820260036) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 6778429475) (lf 1026937276964839556) (lf 57731273498665)) (node (lf 5435957257) (lf 129205167038635) (lf 14027432081) (lf 17248936145)) (node (lf 1253401) (lf 3557187619) (lf 1794139) (lf 1144052309766652090)) (node (lf 6375596059) (lf 106115557138605) (lf 140202699579551) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 102266661453876) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 468418346611163204) (lf 15638012073)) (node (lf 5570207763) (lf 846773498580123788) (lf 14295916691) (lf 1007667)) (node (lf 118757524684936) (lf 1499191) (lf 14967070875) (lf 1153061708850118878)) (node (lf 35736342749209) (lf 34638576148511) (lf 141302345474257) (lf 3227973))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427555) (lf 181426532859980) (lf 59930162339885)) (node (lf 29138736029701) (lf 11745452199) (lf 1098997070630109380) (lf 16443547861)) (node (lf 102815008776339) (lf 1531963) (lf 121510733455517) (lf 3178761)) (node (lf 106113677910173) (lf 35738289143840) (lf 15772459235) (lf 3227987))) (node (node (node (lf 112711552966797) (lf 117661971955796) (lf 112711552966797) (lf 112711552966797)) (lf 127554691580040) (lf 15906513101) (lf 69826438291503)) (node (lf 47832446984211) (lf 11879702701) (lf 9076798001593970114710) (lf 17114783959)) (node (lf 3394471143134332092428) (lf 35738222026781) (lf 69825498701855) (lf 3227927)) (node (lf 8265006124671624773784) (lf 46734143692805) (lf 61029808365639) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 1277980) (lf 1089541) (lf 1089541)) (lf 3557105669) (lf 179227241021511) (lf 7047258185)) (node (lf 2951695242168969035784) (lf 1053944579064422562) (lf 15101206673) (lf 1153052362330144976)) (node (lf 144128933447761928) (lf 3691405331) (lf 6241869851) (lf 69827243532351)) (node (lf 3468267126628559306774) (lf 864795044787617948) (lf 1843297) (lf 3244337))) (node (node (node (lf 40134926016521) (lf 126455917625396) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 110514274869385) (lf 7449960547)) (node (lf 5570256915) (lf 1062952877965025420) (lf 981902380739747986) (lf 549504032302579762)) (node (lf 32437673631771) (lf 34638307581975) (lf 1810525) (lf 141304358772929)) (node (lf 35736342732825) (lf 69823216672815) (lf 9445746397716005191840) (lf 3342663))) (node (node (node (lf 900803498022609028) (lf 116561118134336) (lf 900803498022609028) (lf 900803498022609028)) (lf 1035923583082487970) (lf 15705260236) (lf 15906726117)) (node (lf 46731190509573) (lf 1450033) (lf 52232641470487) (lf 2023543)) (node (lf 981871590655615122) (lf 4501284810151336230938) (lf 121510330736797) (lf 3178765)) (node (lf 123708011454623) (lf 141300197728433) (lf 15772442787) (lf 3178845))) (node (node (node (lf 385041) (lf 123159664394326) (lf 385041) (lf 385041)) (lf 32438747504683) (lf 15906611405) (lf 17114718443)) (node (lf 10256777044239291965458) (lf 106114751766697) (lf 123709622509769) (lf 16577650871)) (node (lf 846764701413228684) (lf 35738221977645) (lf 12913153249393756520478) (lf 3244315)) (node (lf 319523) (lf 11953940561512800755716) (lf 4353900032388126785574) (lf 3309935)))) (node (node (node (node (lf 172037) (lf 116559507521576) (lf 172037) (lf 172037)) (lf 6778429485) (lf 15436677319) (lf 128108608659657)) (node (lf 11879587985) (lf 7315234859) (lf 6107603027) (lf 1153052362061512880)) (node (lf 17593863929864) (lf 4094074931) (lf 6107586587) (lf 572024230804963390)) (node (lf 10671579287) (lf 35738356244511) (lf 53332622934096) (lf 3277117))) (node (node (node (lf 9740205152083120300036) (lf 109963377180726) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10847144912193109418018) (lf 7969930299079227113608) (lf 4501501009324950700074)) (node (lf 29138736029715) (lf 4228259887) (lf 46734747664404) (lf 2007251)) (node (lf 10404369013426501156891) (lf 531454995955236886) (lf 53332555767885) (lf 3195139)) (node (lf 53330676293661) (lf 96114251522628260181950494) (lf 1859683) (lf 3260747))) (node (node (node (lf 9887797112474236461060) (lf 1572928) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 2751782921) (lf 7315529805) (lf 15906676909)) (node (lf 83418980732527781374738436) (lf 35737416605737) (lf 531476438915366934) (lf 974903)) (node (lf 33537319477269) (lf 103366643761306) (lf 995415378645057692) (lf 3244303)) (node (lf 106113677893777) (lf 140750441906336) (lf 9003074085041039229124) (lf 3162463))) (node (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 58827831861283) (lf 44535388905489) (lf 140203773485287)) (node (lf 100615985504407) (lf 12953460909) (lf 123709622493337) (lf 8523833403)) (node (lf 990895282651873420) (lf 11658630518499585654812) (lf 140202833862875) (lf 3277089)) (node (lf 11476983971) (lf 125908377215173) (lf 9076870068535266394278) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 1245208) (lf 286725) (lf 286725)) (lf 6778331171) (lf 125908377182341) (lf 1908841)) (node (lf 5435957261) (lf 129204361732267) (lf 14027432137) (lf 17248936169)) (node (lf 118209782210711) (lf 12953460881) (lf 977398781112287384) (lf 17114816699)) (node (lf 6375612447) (lf 103916399665325) (lf 140202699612375) (lf 3211559))) (node (node (node (lf 107761535877253) (lf 109962706092076) (lf 107761535877253) (lf 107761535877253)) (lf 10773348927599370584068) (lf 44535120453641) (lf 15638241481)) (node (lf 1543675923) (lf 7315365933) (lf 12470404365078758055954) (lf 974899)) (node (lf 87971199107208) (lf 16376103093) (lf 14832853147) (lf 1153061709118619886)) (node (lf 18144022470681) (lf 69823350956079) (lf 123710025212113) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 116560715481146) (lf 110511187370117) (lf 110511187370117)) (lf 127005338443943) (lf 745549) (lf 9224444023324234498218)) (node (lf 15944596496389) (lf 7449468967) (lf 9003002018649834406084) (lf 2056403)) (node (lf 102814874558611) (lf 16510279830) (lf 12839352759550854397980) (lf 3293443)) (node (lf 87045020344130017658339344) (lf 35738221944865) (lf 6913024035) (lf 3244369))) (node (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 96768366002312) (lf 3984911095072614285324) (lf 69826438324327)) (node (lf 30238650343447) (lf 11215908654132681342992) (lf 9076798002144061571222) (lf 7986798647)) (node (lf 3394345040695296950284) (lf 1548349) (lf 53332690034719) (lf 3195157)) (node (lf 123708011454617) (lf 46734412161093) (lf 1099008067021611204) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 3557138473) (lf 1630279) (lf 7047274569)) (node (lf 3288604689) (lf 102816082649251) (lf 15101206729) (lf 17248936113)) (node (lf 18143619768341) (lf 3557187603) (lf 6376104027) (lf 2089087)) (node (lf 4228112407) (lf 106115557138589) (lf 1008928926708973726) (lf 3326247))) (node (node (node (lf 40134925950981) (lf 109963242962996) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 468414498119122952) (lf 1049465172316979368)) (node (lf 1812127763) (lf 1062952877965025450) (lf 14698602707) (lf 811091)) (node (lf 972865490711134344) (lf 34638307680295) (lf 14698569883) (lf 1148555360443678942)) (node (lf 53328528793625) (lf 69823216705591) (lf 123709890896033) (lf 3211591))) (node (node (node (lf 110512261177481) (lf 1523770) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298467) (lf 1794253) (lf 1639370194860933196)) (node (lf 46730922074117) (lf 16040452267) (lf 1098999269653364932) (lf 16443547829)) (node (lf 120407194820755) (lf 67624059232283) (lf 123709890928845) (lf 3211529)) (node (lf 123705863954589) (lf 292768064666468384) (lf 15369789603) (lf 3277139))) (node (node (node (lf 918820095555379332) (lf 123159530176596) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881915957384) (lf 14832738501) (lf 1648378493627318318)) (node (lf 47832447049751) (lf 106114751783081) (lf 123709622509781) (lf 17114783927)) (node (lf 88521223397517) (lf 33539064504365) (lf 69825364451415) (lf 3277079)) (node (lf 8265006124671624773776) (lf 55530236715013) (lf 61029808136231) (lf 3244399)))) (node (node (node (node (lf 73733) (lf 98967321215016) (lf 73733) (lf 73733)) (lf 6778429481) (lf 179227241136199) (lf 7047258153)) (node (lf 10805715081) (lf 1417261) (lf 1008921229187940496) (lf 1153052362330144944)) (node (lf 17593863946260) (lf 3959840803) (lf 6376087635) (lf 69826438225983)) (node (lf 10805829787) (lf 851282596235411612) (lf 53332690051153) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 1474612) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 114912455598217) (lf 8255299691)) (node (lf 3025491222364862709779) (lf 1433647) (lf 1744981) (lf 2023669)) (node (lf 32437539397651) (lf 279253416822489110) (lf 53332555817045) (lf 17248821441)) (node (lf 53328528777241) (lf 69823216672799) (lf 9445746397716005126304) (lf 3162443))) (node (node (node (lf 900812294115631236) (lf 117660629778496) (lf 900812294115631236) (lf 900812294115631236)) (lf 1035927981531652258) (lf 1679437) (lf 15906726061)) (node (lf 46732801187861) (lf 26941189365801) (lf 47834326425623) (lf 1040503)) (node (lf 981886983952621714) (lf 4501284810151336165402) (lf 1008927827197329612) (lf 3195149)) (node (lf 88521223381137) (lf 141300197728417) (lf 1876069) (lf 3195229))) (node (node (node (lf 385055) (lf 125358687682646) (lf 385055) (lf 385055)) (lf 58827026571307) (lf 14832738445) (lf 17114718439)) (node (lf 87421443301523) (lf 97318390276241) (lf 123709622509721) (lf 2056315)) (node (lf 990879889489084556) (lf 35738221977629) (lf 12913288357932669026334) (lf 3277083)) (node (lf 352291) (lf 11953940565911115702276) (lf 4353927054535982366758) (lf 3342703)))) (node (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 6778363909) (lf 15436792007) (lf 128108608659625)) (node (lf 14027071633) (lf 4094042157) (lf 5704933395) (lf 1153051262549885104)) (node (lf 88520954929289) (lf 4094074901) (lf 4501428942933745877018) (lf 572024230268092478)) (node (lf 14966579355) (lf 69823350956091) (lf 436900847076114464) (lf 3326269))) (node (node (node (lf 84122371432581) (lf 116560447045686) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 8560226109437932765320) (lf 16040960235)) (node (lf 46730922074131) (lf 7449485359) (lf 50583239688212) (lf 2056439)) (node (lf 10404369013426501148690) (lf 531458844581478422) (lf 53332555767837) (lf 3227907)) (node (lf 35736342700049) (lf 1581121) (lf 6913040483) (lf 3293515))) (node (node (node (lf 9887797121270329483268) (lf 116561655005256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663433) (lf 6241755205) (lf 15906480301)) (node (lf 1237015) (lf 26941055115281) (lf 531472590289027094) (lf 8523800679)) (node (lf 51129505521685) (lf 137451571470506) (lf 1008927826794610844) (lf 3260687)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 1099008067021611234) (lf 3211615))) (node (node (node (lf 1433759) (lf 1835104) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 53331750395921) (lf 140203773452463)) (node (lf 118208171548823) (lf 11879686289) (lf 119311307448473) (lf 8255266875)) (node (lf 990895282853224588) (lf 11658617006051033448476) (lf 123710025195679) (lf 3178789)) (node (lf 15235080355) (lf 117111478853765) (lf 8781695141208057757862) (lf 98966247473176))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (lf 3557138467) (lf 954875284611965060) (lf 7047274597)) (node (lf 2214731785) (lf 102815948431523) (lf 15101206733) (lf 16040927441)) (node (lf 963857191877664914) (lf 3691421747) (lf 1008925627905540248) (lf 16846250171)) (node (lf 2080595991) (lf 103916399665309) (lf 122610245099679) (lf 3227943))) (node (node (node (lf 1122313) (lf 1409068) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 44535120437257) (lf 15638241449)) (node (lf 1812111379) (lf 3984766962290204688396) (lf 14430150867) (lf 1007715)) (node (lf 972865490711134344) (lf 1999029) (lf 14967070931) (lf 1153061709118619870)) (node (lf 35736342749213) (lf 69823350956063) (lf 123710025212065) (lf 3178821))) (node (node (node (lf 110512261111941) (lf 117660227125306) (lf 110512261111941) (lf 110512261111941)) (lf 127005875314855) (lf 876621) (lf 1941613)) (node (lf 29139004497941) (lf 7449600047) (lf 990910679573217476) (lf 1859795)) (node (lf 120407060603027) (lf 135252212498582) (lf 123709890978005) (lf 3326211)) (node (lf 87046200935750735069642768) (lf 292768064666468384) (lf 7181459491) (lf 3260753))) (node (node (node (lf 112711552868493) (lf 1638472) (lf 112711552868493) (lf 112711552868493)) (lf 127555161366694) (lf 14027432133) (lf 61030076833839)) (node (lf 47830836387863) (lf 97318524526761) (lf 9076770979996205891734) (lf 7986667575)) (node (lf 3394471143134332141588) (lf 35738222026805) (lf 69825498701911) (lf 3326229)) (node (lf 123708011454609) (lf 55530505183301) (lf 1892455) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 3020234757) (lf 56630687899719) (lf 7047274537)) (node (lf 5436088337) (lf 129205167022243) (lf 123709085524113) (lf 17248919785)) (node (lf 13745439023113) (lf 3959873587) (lf 6241869907) (lf 69827243663455)) (node (lf 6375596055) (lf 106115557073053) (lf 1144037465621479582) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 116560312827956) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 468418346611163144) (lf 1925227)) (node (lf 3422740499) (lf 1062946280693907596) (lf 14430134419) (lf 811059)) (node (lf 118757994471560) (lf 34638307680279) (lf 16846119067) (lf 17249067233)) (node (lf 53330676293663) (lf 69823216705583) (lf 9445746397716005191888) (lf 3227975))) (node (node (node (lf 110512261243017) (lf 139650460008506) (lf 110512261243017) (lf 110512261243017)) (lf 127005875364007) (lf 1925325) (lf 13429720636300764741676)) (node (lf 46732801155093) (lf 16040452263) (lf 1098999269854716100) (lf 16443416757)) (node (lf 120409073901723) (lf 2287666513556575436826) (lf 123709890928797) (lf 3227913)) (node (lf 106113677910169) (lf 35738289045536) (lf 15772475619) (lf 3293523))) (node (node (node (lf 918828892453707908) (lf 126458065109076) (lf 918828892453707908) (lf 918828892453707908)) (lf 127555161366664) (lf 15906480325) (lf 1648386740300103726)) (node (lf 10256632915856673923090) (lf 11879702697) (lf 119311441764553) (lf 16577781975)) (node (lf 121506840682651) (lf 33539064504349) (lf 52232909938719) (lf 3326231)) (node (lf 8265006124671490523280) (lf 55531042086981) (lf 4353927054535982596166) (lf 3260783)))) (node (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 6778331141) (lf 127008023060679) (lf 7047028777)) (node (lf 11879456905) (lf 3288703019) (lf 1728595) (lf 1071986469257216176)) (node (lf 13745371906056) (lf 3959840787) (lf 8255168603) (lf 572024230805094494)) (node (lf 10805829783) (lf 35738356244535) (lf 53332690051105) (lf 3326257))) (node (node (node (lf 9740061028098951421956) (lf 139650057355316) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10846928735012546469922) (lf 119310502109321) (lf 7449960491)) (node (lf 10403111059) (lf 3288719403) (lf 50583239802948) (lf 2056437)) (node (lf 50031738724379) (lf 531458844581576742) (lf 53332555816989) (lf 3162371)) (node (lf 35736342732817) (lf 96111964126363120197550110) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 24740957921293) (lf 123158187999296) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 5436448837) (lf 130307900350637)) (node (lf 46732801122309) (lf 35737416622125) (lf 52232641372183) (lf 974951)) (node (lf 1286173) (lf 4501275802401721630746) (lf 1008927827197329564) (lf 3162383)) (node (lf 106113677893785) (lf 106115489988768) (lf 6778806341) (lf 3244381))) (node (node (node (lf 148437157003280) (lf 126458199326806) (lf 148437157003280) (lf 148437157003280)) (lf 32438613270563) (lf 1712209) (lf 16040911023)) (node (lf 100615582834835) (lf 11879686313) (lf 119311441666201) (lf 8523833451)) (node (lf 990895282853224602) (lf 35738221912093) (lf 12913288357382577635358) (lf 3326235)) (node (lf 811043) (lf 117111747322053) (lf 131407277777063) (lf 3252619)))) (node (node (node (node (lf 565253) (lf 126455112319016) (lf 565253) (lf 565253)) (lf 6778429445) (lf 1646665) (lf 15638257865)) (node (lf 14027202705) (lf 3288702989) (lf 6107619411) (lf 1007735)) (node (lf 119307817394327) (lf 32988906012692) (lf 14967087323) (lf 572022031244836926)) (node (lf 14966579351) (lf 35738356211759) (lf 53332622934048) (lf 3211583))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 8560262138234951729288) (lf 16846266603)) (node (lf 29139004465171) (lf 3154468903) (lf 121510599237843) (lf 2023651)) (node (lf 87421711769747) (lf 135801968320663) (lf 53332555702301) (lf 3252619)) (node (lf 53328528744465) (lf 35738356260913) (lf 7181475939) (lf 3342667))) (node (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 3288670217) (lf 7315497029) (lf 130307497500845)) (node (lf 17044108140563) (lf 35737416605713) (lf 531476438915268630) (lf 8523800663)) (node (lf 51131384602653) (lf 137451571470490) (lf 1826911) (lf 3293455)) (node (lf 123708011454621) (lf 140750441808032) (lf 1062977070778040516) (lf 3244383))) (node (node (node (lf 11678236816) (lf 1867876) (lf 11678236816) (lf 11678236816)) (lf 10994736881380318601250) (lf 53331750363153) (lf 1144045712696983726)) (node (lf 118209782161559) (lf 106114751733905) (lf 123709622395033) (lf 8255135803)) (node (lf 2214846491) (lf 106115557187765) (lf 140202833862871) (lf 3195173)) (node (lf 124256223805603) (lf 125907571875973) (lf 9076843046387410583718) (lf 100065759117336))))) (node (node (node (node (node (lf 141839281831940) (lf 98966515908636) (lf 141839281831940) (lf 141839281831940)) (lf 6778363939) (lf 1026932878649892996) (lf 57731273498697)) (node (lf 3288473609) (lf 129204227498147) (lf 123709085556881) (lf 16040927409)) (node (lf 963870386419851410) (lf 3959857203) (lf 1008925627771322520) (lf 16846119099)) (node (lf 4228112411) (lf 103916399599773) (lf 140202699612319) (lf 3260711))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 57729796874249) (lf 128108474212521)) (node (lf 3422724115) (lf 130304812884139) (lf 14698586323) (lf 1007699)) (node (lf 118757994471574) (lf 16376103093) (lf 16846151899) (lf 1153061709118554334)) (node (lf 53328528793629) (lf 34638576148527) (lf 123710025179297) (lf 3195205))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360931) (lf 876635) (lf 59930565189677)) (node (lf 46731190542357) (lf 11879702695) (lf 1098999269854716114) (lf 1126035163149254866)) (node (lf 120409073885339) (lf 135252212498582) (lf 123709890977949) (lf 3350935)) (node (lf 88521357631641) (lf 35738289143856) (lf 15504023779) (lf 3342673))) (node (node (node (lf 95118293049477) (lf 139651399532616) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881915957384) (lf 14832771277) (lf 69826438324271)) (node (lf 47832447000599) (lf 106114751783085) (lf 9076798002144061472918) (lf 17114783975)) (node (lf 3394471143134332141580) (lf 35738222026797) (lf 53332690001951) (lf 3211543)) (node (lf 8264866511433774596240) (lf 55531042054213) (lf 61029942616135) (lf 3309933)))) (node (node (node (node (lf 10872832132) (lf 126454307012636) (lf 10872832132) (lf 10872832132)) (lf 6778363945) (lf 179226167279687) (lf 57731273269289)) (node (lf 5436219409) (lf 1053937981860438178) (lf 14027399313) (lf 15906513073)) (node (lf 18143619768329) (lf 3691405347) (lf 8255152219) (lf 69827243663423)) (node (lf 6375858207) (lf 103915996946589) (lf 1144037465621446814) (lf 3178801))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 468418346611146760) (lf 7449976939)) (node (lf 5570224147) (lf 8707709976289488486540) (lf 14698569875) (lf 679987)) (node (lf 1269787) (lf 30239992635415) (lf 9224371956933029675162) (lf 17249067201)) (node (lf 18143888220177) (lf 69823216705567) (lf 8302034753247350751392) (lf 3260743))) (node (node (node (lf 756688309946753156) (lf 109964048269376) (lf 756688309946753156) (lf 756688309946753156)) (lf 819750800968704162) (lf 1925339) (lf 1639370194860736556)) (node (lf 29139004465157) (lf 1071953480082866342) (lf 1761367) (lf 134705476960436)) (node (lf 120409073868947) (lf 4501284810151336230954) (lf 123709890863261) (lf 3326217)) (node (lf 123705863954585) (lf 35738154827808) (lf 15504007331) (lf 3342675))) (node (node (node (lf 253969) (lf 1736788) (lf 253969) (lf 253969)) (lf 1400875) (lf 13758931085) (lf 16040943847)) (node (lf 10256777031044749778962) (lf 12953460911) (lf 119311441764505) (lf 16577781943)) (node (lf 121508719763613) (lf 33539064438813) (lf 69825364418591) (lf 3195163)) (node (lf 1335331) (lf 55531042021381) (lf 4353927054535982596134) (lf 3285391)))) (node (node (node (node (lf 106501) (lf 109962437656616) (lf 106501) (lf 106501)) (lf 3557138437) (lf 14362935495) (lf 15638257893)) (node (lf 14026940553) (lf 4094009387) (lf 5839167571) (lf 1153052362329948336)) (node (lf 17593863946248) (lf 1482805) (lf 6376087579) (lf 572024230805094462)) (node (lf 14966595743) (lf 35738356244527) (lf 53332689952801) (lf 3244349))) (node (node (node (lf 9740205143287027277828) (lf 102266795671606) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144907794660253730) (lf 8560262142083443769540) (lf 7181459499)) (node (lf 115459056910483) (lf 3288719399) (lf 50583239802900) (lf 2007267)) (node (lf 10404368998033204142098) (lf 531458844581576726) (lf 51133398294557) (lf 3187075)) (node (lf 53328528777233) (lf 96114251527134608856825886) (lf 9445746396616225063072) (lf 3244363))) (node (node (node (lf 24740957888517) (lf 126456722931776) (lf 24740957888517) (lf 24740957888517)) (lf 3288670247) (lf 6241787981) (lf 15906676941)) (node (lf 83417800140907063963435012) (lf 35737416622121) (lf 531476438915366982) (lf 974935)) (node (lf 18143888236565) (lf 4501284809600976371738) (lf 1008927827197264028) (lf 3211535)) (node (lf 123705863938201) (lf 140750441906352) (lf 486445941139456068) (lf 3277149))) (node (node (node (lf 1302673) (lf 1753174) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 53331750395977) (lf 17114718383)) (node (lf 118207768879251) (lf 106114751766673) (lf 123709622493385) (lf 8523833435)) (node (lf 8117414157133615939724) (lf 33538661785629) (lf 123710025195735) (lf 3178785)) (node (lf 3422871587) (lf 125907840344261) (lf 9076870068535266394310) (lf 3187075)))) (node (node (node (node (lf 13221568645) (lf 1376296) (lf 13221568645) (lf 13221568645)) (lf 10773132750418941853700) (lf 44535120453701) (lf 15638257833)) (node (lf 7674638256168252833928) (lf 7315267629) (lf 5839151123) (lf 974947)) (node (lf 119307280507017) (lf 1540277) (lf 14832853203) (lf 4686022498755334094910)) (node (lf 999887088878043286) (lf 35738356211743) (lf 53332622835744) (lf 3244351))) (node (node (node (lf 110510650499205) (lf 1490998) (lf 110510650499205) (lf 110510650499205)) (lf 127004935774371) (lf 8560262142083443769480) (lf 15906726059)) (node (lf 46731190509587) (lf 7449468971) (lf 119311307530437) (lf 2023635)) (node (lf 102815008792731) (lf 12282282134) (lf 51132995575837) (lf 3260675)) (node (lf 53330676293657) (lf 35738356260897) (lf 6778806307) (lf 3178833))) (node (node (node (lf 112709673787525) (lf 123158724870216) (lf 112709673787525) (lf 112709673787525)) (lf 468400752277372936) (lf 7315628109) (lf 1067481769849749676)) (node (lf 30238247673875) (lf 35737416572945) (lf 9076798002144061571270) (lf 8523800631)) (node (lf 51131384569877) (lf 1126003273486385306) (lf 53332690034775) (lf 3326223)) (node (lf 106113677861009) (lf 1153027620096835744) (lf 1099005867797004484) (lf 3277151))) (node (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 1513254010118275088) (lf 17248936173)) (node (lf 100615985488019) (lf 12953460905) (lf 1008925627905638600) (lf 17114816747)) (node (lf 2214846487) (lf 106115557187757) (lf 123710025162911) (lf 3227941)) (node (lf 3020234787) (lf 125908377247941) (lf 9076870068535266164902) (lf 116558433779736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1672441c3f90985 0xcda442c5350abe 0xe7c443c4d90d5e 0xcd2444c0eb0ace) (w 0x222e11785ef0d5a 0x223630f824504d5 0x223e0ed81cb00f9 0xb843aa87f70f1d)) (q (w 0x1d1c3a2489180ea 0xb441e34745800e 0x1cec3fa87b69127 0xc7244ac0070892) (w 0x1cf439d4897860a 0x1d5a39ec0070e77 0x1c03a87390ff2 0x9b404b869a9133))) (q (q (w 0x1b1a44dc6250602 0x6e41e4489d895e 0x228624885b2913f 0xc72451c1bf0791) (w 0x11c13548a5860e 0x19642ed48a78602 0x222e371888a9153 0x1f2455c22f0669)) (q (w 0x94a456c1d103ca 0x1d1c3af48af83f2 0x1d7e3d8874780ea 0xce2458c0610561) (w 0x22ce37185ef0d5a 0x1d2245ac13f06b9 0x1d401c87550fee 0x1a1c34085da916f)))) (q (q (q (w 0x1a1e30688628d03 0x131a45cc1e100f9 0x129426f48bb8952 0x22fe11785ee917b) (w 0xf3a460c4a509c5 0x15942ce48c38362 0x14ec0dc859c918b 0x232625284e4918f)) (q (w 0x12fe36284bf0bbd 0x1ed2465c44f0aad 0x1d422487570ff2 0x233e1d58718919b) (w 0x1e1a0a8c19b02a1 0xbfc34c47878fde 0x234e366886e91a3 0x1a4a46ac4fb0251))) (q (q (w 0x12a405b48d785fe 0x236e245843e91b3 0x99a46ec53b0975 0xbfc41048df8c4e) (w 0x1fe43b7482185ea 0x238624b84b88edf 0x131a471c6c50991 0xdbc42548e5894e)) (q (w 0x23a6175807c91cf 0x23ae175824104d5 0xcfa476c23d067d 0xc1419a48ef8482) (w 0x1c8a479c6d911e3 0x208413648f58dd6 0x23e611d826691ef 0x23ee36483f90bbd))))) (q (q (q (q (w 0xd0c47ec6bb06b9 0x105437684e491ff 0x240e38183609203 0xd0a3d7c7ef0f5d) (w 0xbd413649058dd6 0x24262e385d8920f 0x9aa485c3711049 0x90403e490d85da)) (q (w 0x244636284c6921f 0xd72489c2e500f9 0x159438c49158326 0x246609f88fe922f) (w 0xd7a48dc7031101 0x1b0c271491d850a 0x15f43748724923f 0x248e3da84489243))) (q (q (w 0x2362492c5cb0bb5 0x105427449278286 0x24ae37883429253 0xd6a496c3f90bb1) (w 0x22d403e492f8502 0xeac19b48b5925e 0xbb434c49318dbe 0x18445a49338cee)) (q (w 0x1aa438c49358d6a 0x1be41a749378d46 0x1c7434e871a9273 0xc7435784b88e37) (w 0x10ac04484288e3b 0x24f624b84d89277 0x24fe0cd85290b19 0x18be31786310bad)))) (q (q (q (w 0x250604380850799 0x7a60f4807703d9 0x11220f6c7f90e71 0x1f239bc7370f66) (w 0x1c8a4a1c30305de 0xfec21e49458d82 0x17242ec40438086 0x1f24a4c651128f)) (q (w 0x3e403e42ed85da 0x15dc25584de9297 0x1b2420185de929b 0xfe430c85de929f) (w 0xffc26149518b8e 0x1cd43fb876092a7 0x1f206cc00701b2 0x1fbc3d040998132))) (q (q (w 0x1d41dc87618eb6 0x25561be83208f43 0x255e0ef82fd07b9 0x17f2455c6e31155) (w 0x171c37684150c32 0x22e60e788b892b3 0xa424adc0330229 0x130a4aec2c903f2)) (q (w 0x1b0c35a83f509da 0x8ac1d3833487eb 0x258603482b092bf 0x1d0622487410f71) (w 0xd9c1e347b98fae 0x259611e834092c7 0x16ca08dc11b04c5 0x106427449678aba)))))) (q (q (q (q (q (w 0x25ae06684b892d3 0x176a4b6c06902f5 0x3f41a1496f8c36 0x1ad431385da92e3) (w 0xcc08c49738d82 0x12ea4bbc1b312eb 0x34c4bcc53b07ce 0x25f60df811292f7)) (q (w 0x12d24bfc5bb0bad 0x6c41e44981892e 0x1ede3db84489307 0xd0a4c1c3691305) (w 0x31c4bb498581b6 0x262630b85da930f 0xf3a4c5c497096d 0x1fdc3aa498d8372))) (q (q (w 0x263e23f80750f7e 0x17b24c8c2d9079d 0x1d5c03a49938b76 0x26561c483208eaf) (w 0x1f24cbc1b30b41 0x17c217bc2f705ce 0x1b9419b4999881a 0x89412f499b81ce)) (q (w 0x267e35784b6933b 0x22624d0c3e712fd 0xc824d1c0e301be 0x1a9c25b49a58d96) (w 0x17042e18894934f 0xc861c283209353 0x26ae24b83e70971 0x44a4d6c6bb0681)))) (q (q (q (w 0x1ae426649af81b6 0x33408c44c5898a 0x26c61c5831e899b 0xc924d9c0c50231) (w 0x1acc19249b58d9a 0x10b24dcc343136f 0xc1419c49bb88fa 0xc1c1b2831c937b)) (q (w 0x27061128346937f 0xc724e1c383064d 0x1ef422449c5818a 0x267e4cf831c8f7b) (w 0x11cc03549c781a6 0x139c255858c80d7 0x11cc2a949c989ca 0x272e0ba81710a3e))) (q (q (w 0x273637386730bed 0x4523a6c7f50e99 0x13413549cf81be 0x1ea63fa87a893a3) (w 0x274e3fb8735000d 0x24d44eac1d302f5 0x275249ac6b5116a 0x157c26b49d580c2)) (q (w 0x19d42fc49d7893a 0x276635986b70486 0x138a4edc641051d 0xf724eec0db0aba) (w 0x171c4e649df85fe 0x156c225855493c3 0x156e31185d88aab 0x17724f1c49709b5))))) (q (q (q (q (w 0x12d22f1c5e30d6e 0xe041ae49e58d4e 0x1ca435d872693cf 0x1ca617e88e88e4f) (w 0x205a474c0d31315 0x182c40e46878d0e 0x10da343c6870c2a 0x119c21b481d87c2)) (q (w 0x147426f49e988d6 0x198438b49eb8a3e 0x11c431d845093db 0x27c634c869b13df) (w 0x243a4f9c2410681 0x27d61a1834101f2 0x1c922eec5c70bb9 0x1ba42be84f1123e))) (q (q (w 0x27de0698896923f 0x21122acc1550ab1 0x211e423884d0aca 0x2732426c3051155) (w 0x17c24a2c673128a 0x1fbc3ad49f989aa 0x1d863b080748eb7 0x49a4fdc0250249)) (q (w 0x105427349fd81b6 0x1fe43be49ff8dda 0x138435f84e68efb 0x139e32c85e289c3) (w 0x1dde3aa87f70eed 0x135a0e1c0750386 0x1d2500c599083e 0x11c434b47778eee)))) (q (q (q (w 0xa241ad446788ce 0x28161c38a038e0a 0x1382503c04d0259 0x11cc1574a0981fa) (w 0x40c1a14a0b88e2 0x122c2d74a0d8de2 0x1fe43f44a0f89fa 0x1ed6224866b0f6a)) (q (w 0x4dc003873b0ee1 0x28461f084b48e77 0x12be07984af016d 0xd6a509c70506b5) (w 0xba403e4a15850a 0x1f943264a1785f6 0x193622487b30fee 0x88439a87f70ef5))) (q (q (w 0x4041a14735800e 0x28662e581fc8f67 0x1caa50dc0cd0639 0xa1c1554a1d8aba) (w 0x1ce639c8006943f 0x288635e86b30bc1 0xed2511c0e70671 0x84439e43b58ec2)) (q (w 0x1caa3b0c30b0612 0x1d9a512c6eb0e06 0x1d20f6c00703da 0x39c26c475b8eb6) (w 0x10542fb4a27892e 0x15f42d84a298dda 0x16ec2f74a2b8e62 0x276e16589da945b))))))) (q (q (q (q (q (q (w 0xc8a457c2c9115d 0x1b244a84a2f8d9a 0x276630f89d892a3 0x241a518c6cb1151) (w 0xc344984a338c4a 0x10e27d80429263 0x22222eec61b0bb9 0xe1c49a48898dca)) (q (w 0x1cfe39f8006926b 0x1d2003c743000d 0x1d5403a47438eb2 0x1d63ae80748eab) (w 0x128a224c7bb0891 0x1f3c25147598f96 0x1eee3e484a28ebb 0x1f62251c7cd0945))) (q (q (w 0x1fdc3aa47c98fee 0x1d4e3fc87528eab 0x1e9a3b1c7f90ec5 0x1fe43e947a78ff2) (w 0x1ce63fc87388f97 0x1eb23e6c7f91245 0x1fd43b447ad8fea 0x1dfe3fa877e8ed3)) (q (w 0x1eea3c2c7f50f09 0x1fbc3e247bb8fea 0x1f3e3f787ec8f8b 0x1a39fc7ef0e7d) (w 0x1f8403a40078fc2 0x11263f0844880eb 0x1d3a251c7e10945 0x1e8c3b2474f8f46)))) (q (q (q (w 0x1db63d1876c8ecb 0x1e2a3bac7a30ee9 0x1e8c3ca478b8f46 0x1e6e3d1879a8f2b) (w 0x22d23d1c6e5144d 0x194c22847d3870e 0x1f860a7800e8fb3 0x17ee2fd86bd0bfd)) (q (w 0x2da2ffc305066d 0x3ce25480f30292 0x1ac23f6c6c90bc1 0x1d043ac87450b7e) (w 0x1fbe2b085650f7a 0x27a3fac5bd0d61 0x1f841ae47f7807a 0x11b426547e18e0e))) (q (q (w 0xc2c39e47f988e2 0x1c1c4f348b58612 0x1b244414923828e 0x138c37684189107) (w 0x15dc29749e789c2 0x14ba513c707029e 0x1ad41ae4a358e0e 0x28e65018450946f)) (q (w 0x28ee1428a1308a1 0x1bbc1ad828504a1 0x28f619f83430d76 0x28f251fc2f107a9) (w 0xf5417382f701f2 0x1f2173c37f147e 0x48c4778a3d808e 0xd02520c0f501e6))))) (q (q (q (q (w 0xa1411e81fd0d7a 0x244e17989129487 0x22c2488c6b71221 0x27f419c48b1870e) (w 0x1cb42db49fd844a 0x1b0c2634a458922 0x1a741a74a478d6a 0xc341158271066a)) (q (w 0x292636f83348d3b 0x177c2ed846d0809 0x1d7e3af84129497 0x268c11582d304bd) (w 0x293e1f484ba949b 0x2262528c2271345 0xe9c34e4a5384e2 0x29461158a508d3b))) (q (q (w 0xc344988a55866a 0x258a52bc3ab0dbe 0x1b1426f496385b2 0x296e20a85f714b3) (w 0x18d4003878d04f5 0x1d43f8866a94bb 0xd5c15f863514bf 0xd3a530c6f90e2e)) (q (w 0x145c09b4a638df6 0x299e24d84b694cb 0x2ce24d80df0165 0xb4534c1bd0231) (w 0x15842b488cc94d7 0x9ec09b835694db 0x1d43ad878d0ee6 0x29be063881084f7)))) (q (q (q (w 0x295a538c38b0645 0x17c2539ca6b0422 0x8bc3048a758b76 0x1eb42084a778dc6) (w 0x1b7448b4a798e86 0x14cc29c87bc922f 0x29f637c891694f7 0x29fe063853b096d)) (q (w 0x452540c3e7085d 0xe6c48b4a8381b6 0x1cdc3df4a858df2 0xe943a14a8788fe) (w 0x15a40784a898746 0x102c33085f69517 0x2a3e24b8a7e951b 0x2a4611280db068d))) (q (q (w 0x260a549c13306a9 0x9408c49838736 0x156e1fb855a952b 0x12da54bc3af0e31) (w 0x3a54cc4990a66 0xe6c38c4a9b8b96 0x2a7e33085f8953b 0x12dc25c853907e1)) (q (w 0x1d5c3d387390936 0x1ac42ea84b88f4f 0x80c10a87390936 0x1be42b48a969543) (w 0x14e42e087cc9547 0x97c35884b70472 0x185401982e30936 0x1e9c3c787890e72)))))) (q (q (q (q (q (w 0x2a643aa80750eae 0x6040c187188f1f 0x12e422d83f08f4f 0x1e9439c849b096e) (w 0x2a5a552c7550eae 0x3c254bc6f9031a 0x125c24d8aa783da 0x2aae2b280f09553)) (q (w 0x2982556c0cd137d 0x2ac55286b10b76 0x3c400283150936 0x9c16b875b0ed6) (w 0x25f44ba8119079a 0xe6c37c81bf150a 0x126428584b6955f 0x6a40c681129563))) (q (q (w 0xb7c0dd83cc9567 0x1e9c54b8112956b 0xe5c1e34a978df2 0xe641e44ab785ae) (w 0x15c255dc1a91573 0xeac4cd87191562 0x18dc3e64abd8df2 0x1ac41aa85370a7e)) (q (w 0x18de24d8133096e 0x1ac429f85c50f99 0x2ac428d45c5896e 0x146e24c81350a6e) (w 0x298255fc15d096d 0x8e2530c3ab1156 0x8e63c187db157a 0x295a560c7390f05)))) (q (q (q (w 0x2abc08c8ac3804e 0xe6c55a8a97037e 0x12dc22d8540955f 0x1f7c2b8849711c2) (w 0x2ac43aa875b0fa2 0x1d043eb8540956b 0x12dc22d84b8958b 0x2b261f888e0958f)) (q (w 0x1ac407083130e79 0xfc42cf85bd0aea 0x12e456387cd08fe 0xe5452a4acb9532) (w 0x1abc24b849b01e2 0x2b2c37d87cc94ab 0x1f7c3b58a55158e 0x1d6c3a187a50f7e))) (q (q (w 0x6fc54c87550eae 0x2b361cb83cc9597 0x9e41ab4acf85ae 0x1cf43e683130df6) (w 0x1f0e23f87c30f82 0x1f7c23f85750b3d 0x2b3c3aa875b0f7e 0x2b460df8975159f)) (q (w 0x45401381f30e71 0x1dac09b80f106aa 0xefc3ab875b0ede 0x2b4e0d88395072e) (w 0x2b5622b84550975 0x97a56bc39b12c5 0x2b1c5624ad98026 0xb7c16b8756958b))))) (q (q (q (q (w 0x18c42ca87cd079a 0x126c35884b7158e 0xda444f4adb862a 0xb40dd8118913f) (w 0x84439e8a8895bb 0x44a56fc3090616 0x2b8e0d58ae18316 0x2b961d983b10ead)) (q (w 0x286a573c1bf079d 0x1b5c49e4ae9860e 0xb40d7811895d7 0x2bbe24285b295db) (w 0x1cf2578c3691185 0x3740894af3862a 0x1ba41a140dd8176 0x3940718877107e))) (q (q (w 0xea419b4af581b6 0x256c548825e95ef 0x1cbc42c4af98066 0x2b1c4408ad115f7) (w 0x2a6435086d30dae 0x2bf60138aca95a3 0x2a861018af31541 0x1d0c57fc2030e79)) (q (w 0x2b360df8acc9603 0x44a581c2c304bd 0x2bf408c4b058366 0x25f416b8aaf12ea) (w 0x1c62557ca6b037e 0x260c1cd8afd956a 0x2b7416b86d30df2 0x1ccc39688591102)))) (q (q (q (w 0x40c0cf4b0790f6 0xd5c2ae8877025e 0xeb403e871914fa 0x20fc13780610566) (w 0x29cc15582b10f1e 0x196453586d30df2 0x1cbc43e887b1102 0x84c40882f90e66)) (q (w 0x209442c82110402 0x2ba41058aad06da 0xc7c41980cd060e 0x6a41e6412f9006) (w 0x1b4c54b478f8732 0x9c22b87c294e7 0x4640c2859d0b3e 0x25f455980dd12ea))) (q (q (w 0x21640d58a9915c6 0x2204396872f10f6 0x20ca06ec06f14e6 0x37406687c3863e) (w 0x21bc4258803025e 0x4be365887c81bb 0x29f643d872d1101 0xf3c1e381bf0736)) (q (w 0x2c1c5688aae952f 0x20941c78a6f15ba 0x2ba44198a9705b2 0x7fc5544a6f86c6) (w 0x44c08c802714ae 0x6cc0638aed14fe 0x21ec4408811104a 0x1ccc397838b0712)))))))) (q (q (q (q (q (q (q (w 0x2ba44198a6f10b2 0x2bd44404a6f86c6 0x31c0d18a730226 0x2ba4419838b1022) (w 0x2aec42c4a9786c6 0x3741b18a6f152e 0x376401886f1096 0x1ef2537c2011549)) (q (w 0x1a9c37d86fd158e 0x6fc54c8ace955f 0x1b04390857d10f6 0x219430e84150bee) (w 0x2204339887715ba 0x2b462be8726959f 0x2b3c4ba81bf10f6 0x220443b887f0ce6))) (q (q (w 0x1b4c36b86d5158e 0x2b32567c6d10d42 0x4640138acb05ae 0x2b740df897d12ea) (w 0x1d5c5578aa09597 0x5ea550c7470e86 0x2b8e2c0807d00c2 0x122c43280331501)) (q (w 0x2b8c4124a8188ea 0x2bc44b183631022 0xacc16b8397156e 0x21dc47083ef1542) (w 0x2b7454085b30afa 0x2b3c565887b1102 0x2be455242b39096 0x1f0a540c6eb03fe)))) (q (q (q (w 0x2a864378803155a 0x1504569844504f5 0x12ec10686af0932 0x1f4400e84b911c2) (w 0x2b743a38aaf0eaa 0x4640d880010006 0x2a04412427b804e 0x20441ca838f107e)) (q (w 0x2ab44198af1078e 0x1712222c36315ba 0x44c5528a550626 0x20440d8851b12ea) (w 0x111416c8825071e 0x1dac3ab8aad1066 0x2b743a38aaf0eb6 0x20941c78810888b))) (q (q (w 0x2a8413d84448b8b 0x178213dc86f1006 0xd8c18f44458b96 0xacc13d8ab70fa3) (w 0x2ab441988811596 0x200c42580dd159e 0x2b0c078427b90de 0x25f45428adb0232)) (q (w 0x1d6c55a876b037e 0x2ac438b898315ba 0xace37c839b0e32 0x260e2d9848b10c9) (w 0x2b3412f887b0066 0x157415982d70586 0x1be41cd87190e2e 0x200c4258acf04f6))))) (q (q (q (q (w 0x17c213dc86f01ba 0x15f42d942b3881e 0x2a0612e811894ab 0x212c13d81a90f1e) (w 0x1a4228427b9006 0x5ec41285830dfe 0xd8c1b387270e46 0xe3c18f478f879e)) (q (w 0xb64561c8251543 0x21ec0df878f159b 0x21dc43f867315a2 0x20cc36886d70daa) (w 0x200c0638811155a 0x6fc3e883ce8f1f 0x1bac4e04acf9006 0x36c086883f04be))) (q (q (w 0x15f443b893d0f46 0x6ec3a149c18aba 0xd8c55b83cf15a3 0x97c0f8831f0e7a) (w 0x16cc24588650066 0x2ec567887b1382 0x1e3c56688030196 0x31c4088aad1066)) (q (w 0x2b5c561478f9006 0x20cc3c788811383 0x200c0638811155a 0x2b363e883c88f1f) (w 0x9ec3c783990352 0x3744258aad1066 0xcd213dc80310de 0x28344a1478f8456)))) (q (q (q (w 0x294419b4acf87ba 0x256c5524ad3866a 0xf6442c4aa59346 0x11fc3e287de95b7) (w 0x16842ce8ad50aea 0x14ec0d98987092e 0x1f165768a9914fe 0x36c0ce895b1305)) (q (w 0x1bac1ee83431286 0x7fc106873c9307 0x8340ff89a295c7 0x28ac278886512b6) (w 0x146c2b987a310ee 0x1d6c3a387df155e 0x21ec4c1883f0d3a 0x20444128aed0f8a))) (q (q (w 0x2b6c1b1838b0712 0x21fa34ec88110b2 0xe2c1ec47c58ce6 0x1a744c1c0c71022) (w 0xbe41ef469d90b2 0x82c574882506c6 0x2b6e4018a2b9066 0x2b6c34e8a9707b1)) (q (w 0x2af234ec8591006 0x1f7c08c81370366 0x1d5c3ad80270ede 0x24c406f8a611346) (w 0x89c37c87191562 0xc341d583350456 0x122c217886494c3 0x2342d98739003a)))))) (q (q (q (q (q (w 0x29ac08c887b0472 0x89c1158a61005a 0x1c6419a80df0aba 0xc341d589311156) (w 0x7fc39e42398df2 0x2bb43a187570c6e 0x18dc1898af28c6f 0x225231bcaed0e86)) (q (w 0x199c3578315158e 0x9c438b81ff069e 0x7431b86f9075a 0x250c506887711c2) (w 0x2044412851b07ba 0xf641b1838b0712 0x1be43698239107e 0x9c64c188588473))) (q (q (w 0x21641388a730471 0x9ec42c869d1456 0x374401886f1096 0x122c4b384d68473) (w 0x125c36b8acb10f6 0x2734205841510ee 0x42c26d427b9102 0x21dc24b86d7079e)) (q (w 0x9ec4e6840b082a 0xd9c16c8ad71102 0x28c4556883284f7 0x9ee2e3827b104a) (w 0x220231bc0e50225 0x21dc20a89cd14e6 0x264231bc1a90c6e 0x20cc518882506ce)))) (q (q (q (w 0x9ec0d48637019a 0x1574393427b8b8e 0x21dc24b86d709ae 0x19cc4e6840b082a) (w 0x1a761f085de8c6f 0x171c567887711c2 0x256443b49678d96 0xeac19a899b044a)) (q (w 0x259c5154983861a 0x22043698983107e 0x20ca31bc5c70c6e 0x216431b80cd04e2) (w 0x21f4432887f04f6 0x180c30986150c1a 0x200c42580dd0472 0x1bb449440dd90de))) (q (q (w 0x9c625586c68473 0x176a13dc0dd103d 0xf3a31bc5c70c32 0x1c5a494c2df0376) (w 0x11243f346678cce 0x260e3c982e292cf 0x1c5a1abc3ab06ad 0xc3445549cd8756)) (q (w 0x298610087389457 0xc341ab4a738eae 0x173c12585f886af 0xf1a54bc61d0dde) (w 0x97a556c2d70746 0xc4c1aa4ab18662 0x1edc2df873c957b 0x2b3e35585f09597))))) (q (q (q (q (w 0x2b6e4ad817f12e9 0x2bc618680e315ed 0x175a4afc30d12bd 0xaec3da4af38b7a) (w 0x2bde24d86b095eb 0x6342ce4af9862a 0x126c25c4b0782fe 0x2c2e2e38a309613)) (q (w 0x1d0a586c6b90bb1 0x2952587c3a9074e 0x18c43584a558e62 0x175c35584b49623) (w 0x2c56166824e9627 0x2c5e17c838907bd 0x1c5258cc2db1345 0x2a3636e84d7151a))) (q (q (w 0x2c6e36e85650e29 0x2c7617c838d07b5 0x2c7e1d086df0e31 0x238a590c22f04bd) (w 0xfe42ef88e38d6e 0x1b344e14b238d92 0xc3c1888738964b 0x1edc2b68742964f)) (q (w 0xa3614681fc8adb 0x2ca624e849f1129 0xd041a1824d1295 0x2cb635487169657) (w 0x314597c36d0639 0x9c06181189663 0x2cce24584408187 0x1d5a59ac7ad0f6d)))) (q (q (q (w 0x5a40c3805b0ea6 0x8445394b3782ca 0xc141d0833694e7 0x2cee37c884a9673) (w 0xa3a176c30105d9 0x50c1ae430183f2 0x2cf450a800e967b 0xc061648300967f)) (q (w 0x2d0639c87ab081d 0x1a8424b849b0be2 0x62c3b580ee9687 0x2d1619c83350e7e) (w 0xe7c5a3c1ad0791 0x36c2ae89e69693 0x2d362e385fc9697 0x167a5a7c46b0bc5))) (q (q (w 0x15942cc4b518e26 0x2d5620685ec96a7 0x2d5e35786a115a5 0x13624bbc0c512ed) (w 0x2d66073899b0d5e 0x1b1a5adc6f70e29 0x1aac2f64b5d8b9a 0x2d8606d84e096bf)) (q (w 0x97a5b1c6f71199 0x24dc19a49fb93f6 0x2d9e24b84d696cb 0x1625b1c6f516c5) (w 0x27225b4c7550ea2 0x15742cf49c9941a 0x2db61b983c896d7 0xc725b7c0a301d9))))))) (q (q (q (q (q (q (w 0xe9446647618ec2 0x10e25b9c3a316e3 0x2e418e409b8136 0x1d5c3a18739116a) (w 0x2dd60e083ce8873 0x7044664b7785be 0xf1c1e78b49073a 0x2dee0d083d496f3)) (q (w 0xf1c5bec2570669 0x1b7c4784b7f860a 0x2ac408b4b818742 0x2ec06587389563) (w 0x136a5c2c1151707 0x89c44c4b878d5e 0x1f6c2b94b898456 0x2e3620684dc9717))) (q (q (w 0x262a5c7c2f50d25 0x5042974b91818e 0x2e4e56784d68283 0x21604480850b3d) (w 0x1c82496c6c91259 0x27825cac57d0e5a 0x11bc20249e18c2e 0x176c15880210d92)) (q (w 0x2e5e2e386590bba 0x171c4ac8b151451 0x2e6617a8960962b 0x2e6e33785cd0bf1) (w 0x28a25cec2ff04c9 0x2c2a5cfc66f0b9a 0x8641704b0b8c2e 0x2e8e104873c9743)))) (q (q (q (w 0xc725d0c2131741 0x1bbc1a04ba5817a 0xadc2f74ba7848a 0x22d45d24ba98576) (w 0x2eb61f3871c9757 0x1674047818f0e85 0x4a25d7c2b90b42 0x1e825d8c12d032a)) (q (w 0x8941334bb3810e 0x14ec4e34bb58c52 0x1c8a5dcc373176f 0x1bbc5954bbb8cf6) (w 0x2eee3738bba9657 0x3f437884ef1191 0x235607a88d4977b 0x1ac2565c5bd1595))) (q (q (w 0x1d663db87590dea 0x14d629a85610b39 0x2efe25c86ab0bad 0x9c638086e904e1) (w 0x1c525e0c70708a1 0x1b742b285ed0d4a 0xdcc42c4bc3881a 0x34c06287fe978b)) (q (w 0x99404a8268978f 0x102600f8408812b 0x2f262bc87010e49 0x25d2082c1990209) (w 0xad444c4bcb837e 0x7041e0834f03e6 0x2f3e025826c979b 0xd0a5e8c04d04d9))))) (q (q (q (q (w 0x1c625e9c07d01fe 0xfbc45b4bd58ad2 0x2f663ca87bc97af 0x11fa5edc6610bf5) (w 0x14ec2ce4bdd8f7e 0x2f86022826c97bf 0x1b6c1d186690e2d 0x2d605a810497c7)) (q (w 0x2092082c2050e79 0x10ea5f2c83306d6 0x136a5f3c04507fa 0x2d44814acf959e) (w 0x131c23584069207 0x15242284be98992 0x12c43634beb8aa2 0x245c35384d68963))) (q (q (w 0xfac44a4bed8aca 0x11f42174bef87ca 0x181c2dd899897e3 0xe1c0a181789333) (w 0x2fd623e859e97e7 0x2fde23e81c10b41 0x13a6256810109d1 0x17e253ac60714e9)) (q (w 0x25e22fcc5cf047e 0x283403e4bf9818e 0x9041758264941b 0x2d3630d8b4c97f7) (w 0x251e1fc8627128d 0x2d25fec2450681 0xbf45e74bff8de2 0x9143778b4c9803)))) (q (q (q (w 0x1af435985da969b 0x2d7e5af84da9807 0x1f8600680090fc1 0x2982515c3951455) (w 0x2c12530c31d019e 0xfe42644c0581ce 0x3026144835e980f 0x41a605c09300a5)) (q (w 0x1af45254c0d9762 0x6840934c0f8d66 0x7e41284c1181b6 0x2cce27e8b329827) (w 0xe5c60ac1c10e85 0x2f0260bc3c7079e 0x18745cf4bc18e0a 0x13a637884e8973f))) (q (q (w 0x156a513c4ad144d 0x171c4c4455b8cae 0x2e563748b949313 0x2f8260cc6eb13e5) (w 0x189c5f34be18c4e 0x181e30389a097cf 0x287a4a3c6c9128d 0xc4405949a18caa)) (q (w 0x287e1838b308167 0x251230cc6191629 0x196c5cc49458dce 0x1f6632d87d8962b) (w 0x2cfa598c6c90649 0x185c5cb4b3f870e 0x2d7e3708b5e972f 0x2d6228dc6fd0a35)))))) (q (q (q (q (q (w 0x1b944434b598dca 0x2e6636e8bec910f 0xa325a1c6ab1685 0x2ec059428d8ba2) (w 0x2e5e17a8b968167 0x48a5f6c02f1375 0x13ec4714c1b808e 0x307e4968c1d87f2)) (q (w 0x308636488e30bb1 0x28d2586c6c51619 0x19bc3214a35828e 0x5e2611c2890ca6) (w 0x89454f4c25828e 0x2ce636f8b38953f 0xc14371822f0671 0x30a649b88aa984f))) (q (q (w 0x11423bbc7770389 0x30b632b8c2b8ca2 0x173c47a8bbb049d 0x1b9c2fd85f70d82) (w 0x844100873c9777 0x18fe31f8a12985f 0x1c1c509c14706b9 0x30ce14082a89863)) (q (w 0x1c9261ac6510bb5 0x1d43f84c378d82 0x30ee01681169873 0x30f638c82c50e29) (w 0x2efa61fc0670561 0x31063088bbf87ce 0x1a4a621c7d9055d 0x12da622c69908d2)))) (q (q (q (w 0x189c2024c47819a 0x1ae425385e10bb6 0x1c1c48e4c498d8a 0x232a48ec387028e) (w 0xeac52448cb889a 0x26ee01889ba9493 0x200a625c65d08a1 0x19546254c4d837e)) (q (w 0x313662683cc9897 0x310a627ca171885 0x247451d8069050a 0xd6409f8a17070e) (w 0x1ed248ec285070e 0x7b45b74a3b88b6 0x1ce20f6c0d50182 0x277438c4c518182))) (q (q (w 0x1ab434f833493bb 0xcec35183328d3f 0xcee4f9807c8667 0xce2524c30d1491) (w 0x1d5a629c31101be 0x1f3416a8c5585ba 0x2e763128b9c98af 0x292262cc0a30671)) (q (w 0xa4c32f4c5b845e 0x15945bd859c98bb 0x29c63668a7096f7 0x17c262fc4ef1179) (w 0x8bc1994c6189a6 0x31960e0874698c7 0x270a52cca590c01 0xb745ba49c38d96))))) (q (q (q (q (w 0x2332633ca8916eb 0xe5444f4c69811e 0x31ae3788970913f 0x1372636c0f50689) (w 0x6cc4d94c6f81b6 0x93e0fc824e9367 0x2afa638c4a9001d 0x159449e4abf82b2)) (q (w 0xd045ff833e98e7 0x2cbe1838b2e97ff 0xc8a63acb890671 0x7c444c4c77871e) (w 0x31ee20684d698f3 0x31f605c80c90e89 0x1ec263fc4210229 0x36c19f4c818e8a))) (q (q (w 0x1e6c1bc4c83844a 0x321e1bb8896990b 0xd9c644c395078d 0x32361b283c89917) (w 0x25aa647c3e712d5 0x323234ec6a10d3a 0x2fac40846a18736 0x167a646c86f17d7)) (q (w 0x1312648c59d08ae 0x17346114c9387f2 0x1736382887f104a 0x3232611c6591049) (w 0x84c4394c95889e 0x28d62558a34992f 0x220a64cc21310f9 0x149c3634c9b89da)))) (q (q (q (w 0x3276066897c8a4f 0x216264fcbc51021 0x24fc2714ca19216 0x171c32c892c9947) (w 0x326e2528c9a994b 0x15d2653c5c71151 0x15d2654c5a10a16 0x6fc08b4cab8fc6)) (q (w 0x32be37f8450995b 0x10e2658c225067d 0x62c08b4cb38572 0x32de64c881e996b) (w 0x220265cc67700f9 0x36c08b4cbb8da6 0x20fc43280330686 0x278265ec6d90da2))) (q (q (w 0x21fc65e8877082a 0x6fc36b86d51976 0x21ec42c881f1932 0x102c23a842c997b) (w 0x19cc30b89e10d22 0x330625284c8997f 0x330e20b89e110e9 0x2512662c6d710ed)) (q (w 0x331443f861d082a 0x32ec65e872d0daa 0x325e6618c96998b 0x2e543808c2d197d) (w 0x219433986150066 0x1b5c64b872d10fe 0x32ec6628cb70daa 0x27c264bc81f197a))))))))) (q (q (q (q (q (q (q (q (w 0x2eea4f8c303091e 0x1cbc20a86730c3a 0xffc32e85e29777 0x32fe2e586c6997b) (w 0x21fc397867311e9 0x1b6436a8c97107e 0xffc22848f59976 0x331623f85989987)) (q (w 0x330c0aa8c8d0995 0x1bfc38086c30d6a 0x331e64c8cbb11ea 0x332630a861310c1) (w 0x26cc0198bbb10c9 0x325c43d88771022 0x32ec663887f0dae 0x1a724d9c86f0daa))) (q (q (w 0x1ad436a887f0c2e 0x32644d988f50d82 0x23d649088768d3b 0x130a4d9c7310dae) (w 0x114466184eb0a96 0x1bfc380886f10ee 0x1b5c4d986b50d86 0x40c2fa83468987)) (q (w 0x11a4232807d1212 0xdb44084469890e 0x29542a7831d0beb 0x1c9c33d88ad08d2) (w 0x21dc42584510afa 0x1bfc380883f10fe 0x3344d986b50e06 0x1b6465d87310986)))) (q (q (q (w 0x1a8c36886d50dae 0x11a634e8c97196e 0x207a261c2d11339 0x330c2ef446988d2) (w 0x1a762e386c68cf7 0x20fc3688bfd08d1 0x1b5c43a44698db2 0x1b5443f46a38daa)) (q (w 0x14ec2cd446988d2 0x21641b2884a915b 0x26760e987d29213 0x2f324d9c04900f9) (w 0xec0964a55835a 0x27604e86929777 0x28f25e6c1d300f9 0x28f6093812d01f6))) (q (q (w 0x28d264bc3f70bbd 0x187c5c74a358b06 0x132400f8be8971f 0x77c0e6807c9977) (w 0x332e20187ec998f 0x1caa666c46b0aa5 0x10b2667c7010b06 0x100c2644cd18ebe)) (q (w 0x3356126833e99a7 0x334a234c4691005 0x74c0924cd38d92 0x308c4c44cd78076) (w 0x336e04b869499b3 0x21da66ec5310b39 0x1b5c368897192e2 0xe34408446988d2))))) (q (q (q (q (w 0x11a441f438d904a 0x29452a44698db2 0x10ac49d80348da3 0x337e0a180b694ab) (w 0x12b40808ca3016d 0xd941cd83509947 0x249a670c6f9060e 0x231c408492781ea)) (q (w 0x3396377834299c7 0x12cc27f8ce781fa 0x33ae484883299d3 0x12d2676c1ad0b39) (w 0x242c4194cef87d2 0x33c610588249217 0x8443684cf3870e 0x1a844df8351078e))) (q (q (w 0x210c18386f90736 0x33d6542882e9087 0x12f45e08b5d08a1 0x12f626085510a92) (w 0x132c007840108a1 0x1f4c36187050e0e 0x249c48e89d5126a 0x21bc25e8cf10983)) (q (w 0x12f6674881f0dde 0x242c1df8cdd0981 0x12f625e8832926b 0x212a421c8431031) (w 0x13bc5aec877150a 0x33d2421c8811086 0x20d4414882d09de 0x207a41acceb1086)))) (q (q (q (w 0x20d425e883319e6 0xb5c1e644bd99d2 0x2bfa41ac7431512 0x210e4bc80bf01a2) (w 0x20424bcc1b91321 0x1b2466c4cdd9772 0x21bc4c8821310fa 0x337440f88110372)) (q (w 0x12f625e8833193e 0x2cd2674c30b01d9 0x1bd437b841108aa 0x245c5cc89810b32) (w 0x15945b34cf38aca 0x3b4056831c99eb 0xe945a34cf796de 0x33e64c28aea968f))) (q (q (w 0x220443788770aca 0x12f427d84f50dde 0x2e961858ba4897b 0x33ee0d281b50e85) (w 0xf2467ec2df1511 0x21ea67fccfb079e 0x36225ec859097a 0x127c18e82110402)) (q (w 0x1d9c5b74d018d5e 0x1a9c18e8a6109b2 0x2fd2530cba50d52 0x30f43a14bf5836e) (w 0x29865d28c2f14c2 0x21da25ecba70979 0x341638d8d038aca 0x207c4258ad71049)))))) (q (q (q (q (q (w 0xc7a683c38f15af 0x36c5754d09870a 0x34366848b5c9a17 0x21ec44084bd19ce) (w 0x6e44084d0f90b2 0x31cc4374d118792 0x25e44124c7390ee 0x25e61b183831022)) (q (w 0x2d72689c56515d5 0x31cc366832312f2 0x12f467280db103e 0x21ec4408ce71a1e) (w 0x12f63778bfd10b2 0xd1c1ad82c904a1 0xdc416c83c697fb 0xd1c0fc835a99cb))) (q (q (w 0x7043b48a8883f3 0x262c575859d16de 0x2a1a673c3a50aca 0xf34648859f05be) (w 0xcfc164835a950f 0x19a40e0875a9a1f 0x34565a3871b0792 0x345268bc2dd079d)) (q (w 0x33dc3b5876918ce 0x2dba633c371168e 0x2d8c3ad8ac70ed6 0x34660d681c11a2b) (w 0x2a1c16b840d0f69 0x346468dc3cd1922 0x1c6c37a86f70cd2 0x346624b8565122e)))) (q (q (q (w 0x33f2530cbf514c1 0x2e944c683c9185e 0x203467ec1b906e6 0x10344054d1d905e) (w 0x7e45fe4d1f901e 0x2ff60e3817083f3 0x3b2474c53b11d1 0x2d8c3584d218ed6)) (q (w 0x1f4c35d83429a47 0x339c1c3853113aa 0x36c6338d19104a 0x2d74639856519ea) (w 0xca4084887f10ee 0x3242692c8810966 0xe9468088cd077e 0x135c4dd86630cd2))) (q (q (w 0x10345e18b9913ae 0x42443b88650aca 0x21bc27d887f02aa 0x13ec34384bd1a4a) (w 0x12f46358d2510de 0x1da467b4d259102 0x20cc692881e9a4f 0x204453088649a4b)) (q (w 0x42468e8b470aca 0x337443784fb09de 0x20cc64f8881103e 0x1dda530c3291a4a) (w 0x34761e383c905be 0x70a530ca6110f5 0x298442c41c3811a 0x349606d893c94c3))))) (q (q (q (q (w 0xd04609c2c91825 0x285c1584d2986b6 0x1bc443b4d2b8cb2 0x21fa4b8c9711a5b) (w 0x14ec4084d2f9a32 0x1acc5ae832119ce 0x2bac06d8d2f0686 0x133c194810919ea)) (q (w 0x298425e89710aca 0x21dc277886e9a5f 0x28bc4374d319a5e 0x212a69ac3631a67) (w 0x2d7269bca85070a 0x6e44c888250706 0x1b341918d371022 0x34c42678d3510de))) (q (q (w 0x21ec40f8a611a5e 0x3a530c88110b2 0x2a72697c1230082 0x21264248a9d8df2) (w 0x1bdc3348bd905c1 0xf346488c670dea 0x201c26c87190e36 0x243c19f4bd98aca)) (q (w 0x319e1cd884a921f 0x13fa698cc9f1a21 0x2f3269bc4b318d6 0x23bc0918bcd838e) (w 0x34ee5308d39809a 0x34f64088bb91065 0x21dc2b28d0b1a75 0x342e69b84f51a7a)))) (q (q (q (w 0x34de02381d30245 0x34ee02088ed001d 0x1ef41b8879505c1 0x167c64883c9011e) (w 0x34ec09181a1079a 0x1c6c37a86f70cd2 0x2dc23cac2550e32 0x2e644eb8bf51922)) (q (w 0x6e45e186630cd2 0x201c417840d0c16 0x2f644064b719056 0x1c641e486a706e6) (w 0x1c5433187bc97b3 0x20345b187470a6a 0x3b45c64d3b9922 0x2a243e3876908fe))) (q (q (w 0xe941d18d3b0e8e 0x1fc2cf8c9117b2 0x290407981a100fa 0x95419481090142) (w 0x1a8436883c681db 0xc1c1cd86f906a2 0x2112368c01906ca 0x290635386f909b2)) (q (w 0xe6c4208b8d1089 0x21164248a410e32 0xc1c1b286d10639 0x211c2b2882f0da3) (w 0xe8c69d4845908a 0xdcc5fa8b470792 0x203642e880d0372 0xf3c2cf8c9118d1))))))) (q (q (q (q (q (q (w 0x6e41b983a50cc6 0x347c38c871517c6 0x136426e86a7093a 0xb8224ecb71101a) (w 0xc743c980cf020a 0x1abc1d18a8900ea 0x13645a383c917ea 0x6e41b98ba5079e)) (q (w 0x20c44318875101e 0x71c69742e1893a 0x249c69b88ed121e 0xf3c0478a88893b) (w 0x10409181a10b3e 0x1e563ca88ed001e 0x1e52406c40d10c9 0x327c5a38cf70ed2))) (q (q (w 0xca40848b7101da 0x1274170887f11de 0x340c076c25516ba 0x12f463584ff093b) (w 0x13ec437479594c2 0x21dc40684dc901f 0x211e681883190fe 0x203c3ca80db01fa)) (q (w 0x2c6a25ecd0b097a 0x71c03e47958cc6 0x12f625e8858901f 0x135c3558cb10be1) (w 0x217657588529093 0x24ac520c9b509fd 0x1acc1a14b71897a 0x338c4374ba58642)))) (q (q (q (w 0x340c27d8b5d174a 0x2dc625e8b711256 0x344c5ecc8d30649 0x2dc406d80fd10ee) (w 0x1b2c1924b71897a 0x34e45ef880898d3 0x1342b281230342 0x214c52084fb10a2)) (q (w 0x2dc425e8a611256 0x21744da88509013 0x36c07e88530aca 0x12f625e8b711012) (w 0x202639c87830469 0x1dda407cd37101d 0xf241e3808b05aa 0x12f625e887a90a3))) (q (q (w 0x220242ec24104c5 0x28c26d44bd897a 0x264440f4a41893e 0x2dc65e0835c94c3) (w 0xb7c1de8d271511 0x2dbc5644bdf874a 0x29ec3db876d0f52 0x8442f587150dea)) (q (w 0x10342b2825f0426 0x1db629985390c1a 0x21468a87951199 0x2f7c29c85330eda) (w 0x34641d283a319ce 0x33d42b28aeb092e 0xb7c3a1476d903e 0x21bc64684c08f2b))))) (q (q (q (q (w 0x33c4502838702aa 0x8445d58c2e8983 0xf3c16f8a891593 0x327c40881b90792) (w 0x2eae3648c0696df 0x26425efc08f0b3d 0x188c60f4c0786ea 0x343c049807c983f)) (q (w 0x21da049c129024e 0x2e923b6c86f0eda 0x24f45d2cce301b6 0x20cc63588770aca) (w 0x424635876d10de 0x31ac5ae476d8652 0x13023b6c76d1963 0x20ca260c8330966))) (q (q (w 0x25e2260c4c116de 0x130436683230642 0x10da260c76d103e 0x32c23b6c3f90c46) (w 0x246404944c18982 0x130626088588127 0x221664888851199 0x2b2448ccaad19fd)) (q (w 0x130443d497986e6 0x2dbe09f8bfc8983 0x3c0338cd700fa 0xd8c485891d17fb) (w 0xe1c5fe4ce799aa 0x2ff666a8825123a 0x2ff267fc1c702f5 0x3f4651887f0416)))) (q (q (q (w 0x130443b84bd0de2 0x272a651c8111066 0x50c05b86c3133a 0x1f4a4cec38719ce) (w 0x2dc3ad86c300fe 0x2ff467b81430ed6 0x15941948109127a 0x2d1c556886f0526)) (q (w 0x249c5fe499d933a 0x21ba493c293133a 0x1a9c6808917126a 0x249c06d8aeb09b2) (w 0x21fc2b28cf1070e 0x130425e88330212 0x20ca260c8111946 0x1306260892799fa))) (q (q (w 0xc8406d86b50125 0x1594671893d070a 0x1b3419088108127 0x31ac43b809310de) (w 0xe0e1c188248127 0x34d446989910646 0x6e443b856519c6 0x1304635809302aa)) (q (w 0x1b444254093897a 0x207c0498cb08983 0x125c50089808127 0x24e0498858926b) (w 0x13624cec08504bd 0x24c43d49cb8316 0x272607e89c88127 0x21225fec48f087d)))))) (q (q (q (q (q (w 0x104202484998de 0x18945198b1509ce 0x10342b2884898df 0x182c4244ca38c16) (w 0x10f2658c80b1a3e 0x338e02683f90c4e 0x339e305840d1091 0x20cc66eccdd10dd)) (q (w 0x33de06d8c7299e3 0x3e409681d30675 0x11c19d41d38686 0x12f41a180f903a6) (w 0x12f409441d38126 0x49a19dcc6b19ee 0x36c477807d038e 0xcec023804d108e))) (q (q (w 0xcee6358093097a 0x5bc0b688fd16b9 0x1afc35984c7025a 0x2114146800e82db) (w 0x127406d80f5067a 0x1040268be91986 0x131c264854902da 0x74c35986bf0676)) (q (w 0x5b66358093097a 0x167c648807f131d 0x107409681a103d6 0x4a406d80f905c2) (w 0x34441d183a504aa 0x21dc2b28833193e 0x3b406d883082df 0x21dc2b2816f009a)))) (q (q (q (w 0x12f4635816d19e2 0x21640498ba70126 0x328c43040ed90f6 0x894131416d90e6) (w 0x5be5d882ed1332 0x5bc40588c710b5 0x5b443b85651a1a 0x36c094416d8c4a)) (q (w 0x15940e9caeb02df 0x5b60b6887510da 0xbb40f5c0f90685 0x3b40b682e184da) (w 0x12f404984191392 0x10340b789e282db 0x21e4435885f10e2 0x106425e89c902da))) (q (q (w 0x21041908cb082db 0x159442d8a85118e 0x74c436416f9946 0x1acc696856502de) (w 0x12f4076816d10f6 0x5be31482e082db 0x3b44db816d0126 0x3b404989b5174e)) (q (w 0x5b402389f482db 0x5b607689b70126 0x1594673816f109d 0x215c42a8c6b10a6) (w 0x3b44db809302da 0x214c37889c881db 0x13442784191946 0x24c25e885701da))))) (q (q (q (q (w 0x24c5d3816d10aa 0x3b60d68ab88127 0x29ca049c0931101 0xe8441f416d956e) (w 0x74e2568cde82df 0xb863ad82df15b1 0x3bc3b3876b164e 0xc4449b86690ad2)) (q (w 0x8bc4558c631116 0x205c1d086870677 0xe8419d433d9072 0x20f440d849d8c1a) (w 0xcf6084833d09ea 0x22ac26c8d191075 0x245c5cc89370d4e 0x17ac38d44bd8aca))) (q (q (w 0x2c7c354833519ea 0x159440a88190742 0x2cf436180b69017 0x1c3c2f748318286) (w 0x8ac3da48398d62 0xcdc05184b6907b 0x210639c8b270936 0x21163cc87cf0cd5)) (q (w 0x2094423c20f10f9 0x8c2918ccc90a7 0x2156033817b02e2 0xf3242bc91d001d) (w 0x10a4215859704ba 0x1bd452f485f87ce 0x341a435cb1f0e36 0xd9c4254871870a)))) (q (q (q (w 0x14e43e64367904a 0x1bd437b8cf30f56 0x21ce67a89170822 0xcd419b80e91711) (w 0x26de115866a90f3 0x1ce24e4c08b17bd 0x3bc3b3876b05c2 0xc3c188818d0cd2)) (q (w 0x22ac6148c631116 0x27e2170c3a1045e 0x18346148c630d3e 0x4077430f845e) (w 0x1d5c3a188410ed2 0x21fa420cbf7160e 0x13fc26781090676 0x27e63438093107e))) (q (q (w 0x21ca19ec33d10e9 0x12f44364875897a 0x107427a833d10ea 0xcf6049810913f2) (w 0x33941098cd910f9 0x34aa4fcc33d1066 0x14c4007806719fe 0x89c48e884103a6)) (q (w 0x242448580db0456 0x21945bf85ff11e2 0x2dfc1b184cf0212 0x13fc4fc86cf1066) (w 0x2192367c093107e 0x165c38c49f98c2a 0x96c23b83cd16c6 0x2c1c3af842b0852)))))))) (q (q (q (q (q (q (q (w 0x1b3c4374a5f97ee 0x179443988768d9f 0x21aa539c4f5083a 0x2224543822b0382) (w 0x2c7c37a86f711e2 0x20ec41688690aca 0x1b3c20e84f514e6 0x2164049833d0bca)) (q (w 0x1b3e438831e867b 0xcf20e9c0f703a5 0x2164049816f0d9e 0x16740e18598867b) (w 0x21ec19e881e8387 0x1b3e0108406867b 0x21da539ccc30995 0x70468d4a8589de))) (q (q (w 0xcd4543c22b10d6 0x24dc38d86f50dee 0x2ae644489171732 0x2a142b283a1061e) (w 0x24c40f8a85907e 0xcf643d8859067a 0x21f24f2c9e50e2d 0xcec421887f1616)) (q (w 0x21dc27a88650c2a 0x231c2b48565106a 0xb7c437883f104a 0x42468883cd06ea) (w 0x20440b781b9124e 0x31920b7c33d0126 0x5bc40f433b835a 0xcd423b883c82df)))) (q (q (q (w 0x1c6c2cc86f50dee 0xcf638c8c29126e 0x34c25b849b185d 0x5be0b78858907b) (w 0x210e16f81b50799 0x1c6a0b7c16f10f5 0x1bd437b84d71a36 0x15941d08b1f0d4e)) (q (w 0x24c542816e96bb 0x21aa0b7c859103e 0x5bc43d486b8586 0x259e4b3864e82df) (w 0xd72542c093107d 0x29625efc9ff127e 0x24dc38b855d0cc2 0xccc19b82250d52))) (q (q (w 0x1d9c0774a598dda 0x19c0e38d2a97d3 0x24740e9800f024e 0x2ce4412890901b6) (w 0xd8c1d08ce516fe 0x2dfe1d0883316fe 0x2dfc632cc991065 0x2dfe40f8a8502de)) (q (w 0x2a1a651c5390f69 0x23c438d86f50dee 0x22245cc8917097a 0xe84434882d0aca) (w 0x2bac6088b5c897b 0x42425e88770aca 0x2dfc542809302de 0x1c6c1618ca2897b))))) (q (q (q (q (w 0x1bd437b88f1126a 0x15944058873163e 0x12f440c881b1026 0x2a141d0809316fe) (w 0x2c9c3578cee897b 0x2fdc4208757066e 0xb7c12d8cd09017 0x202c2ca8593079a)) (q (w 0x296212dc22b044e 0x202e20a89ff01b6 0x35a420cb3b163d 0x12e400887650146) (w 0xcf41f3800f14f6 0x2f7c4298865123a 0x1a9c37a833701b6 0x24dc43f887d0de6))) (q (q (w 0x133c24e83a1163e 0xc9e35c8326867b 0x96c19980db09c6 0x15a42ae83a1099e) (w 0x332443f86ed10ca 0x21fa12dc4cf093a 0x96e2ae825b1016 0xc5c1d081d3067a)) (q (w 0x269408484cf093a 0xcf412d8840867b 0x42424e8871134a 0x12f454283a102de) (w 0xf3212dc86f099e 0x207a19ec1c105ba 0x328c49a425b84b6 0x1c6437b86f510ea)))) (q (q (q (w 0x24dc43b878f0e36 0x21bc68183a11852 0x96c54280930212 0x2c4a12dc811103e) (w 0x12f623f83ed08b2 0x12f23b2c92704b5 0x2c2c43e861310be 0x12743e3887f0ebe)) (q (w 0xb5c2b485650e8e 0xf3446385a1104a 0x6e429d8c071086 0x4243b2886f0742) (w 0x224225ec25b150a 0x2cb419a475f811e 0x1d7c3b2c2b70576 0x231c2d083750ad2))) (q (q (w 0xe8429d83cd0792 0x6e425e88151032 0x96e42c809304b6 0x58a25ec22f1459) (w 0x6dc09d85a10106 0x12dc3b887430936 0x58e29d80d3107a 0x17cc459840b16c1)) (q (w 0x11420dbc22f0c1a 0x11423c7c1431812 0x20f60078bc1113a 0x299a429c0fb09c1) (w 0x126c077485f8182 0xff42f14871892e 0x2e041158a5e90eb 0xe8443286151672)))))) (q (q (q (q (q (w 0x132429883e107f2 0x42424e86c9098e 0x1294267883f1932 0x24c12d816f103e) (w 0xe84187849c913b 0x135c5438d04893b 0x1bd437b80eb1702 0x159458f85ff0d4e)) (q (w 0x20fc1d0849d10ee 0x24c44e881f0212 0x249e22c8966913b 0x28ba49ac385145d) (w 0x204449a8ad7071e 0x95c1e649ff9066 0x138c06d8333145f 0x232c23584510a3a))) (q (q (w 0x1b3437684c70992 0x5540dc883310fe 0x20fc1d0849d13fe 0x5bc04984a50212) (w 0x5be40f825b113a 0x1ed43f9847b0e8d 0xb0c2f5825b8cd6 0x222426b871b0b3e)) (q (w 0x1a9c37a86f7066a 0x15941d08b1f0d52 0xe842b28ab888d7 0x20fc084849d10ee) (w 0x2164049816f103e 0x11ee5a5871882df 0x2e4a24ec9dd0bfd 0xb8244ec60f081a)))) (q (q (q (w 0xb861d0860d061e 0x1be44988b4b163d 0x5be0b7887a861f 0x267c06a820518a1) (w 0x16545b187189197 0xb743ab88cb0a72 0x2d1c1e383c905aa 0xdd41e448cb86e2)) (q (w 0xb9461949dd8372 0x203e08e880f13ff 0x2c2252cc04104cd 0x6c4f24a5f8182) (w 0x1d8c3ad80d70586 0x28c07787670ed6 0x1dac161875a81af 0x12dc35388710e2e))) (q (q (w 0x17ac19a40d781ae 0x21cc67a871b126e 0x16823b1c3a10aca 0x21ce0e083cd011e) (w 0x1c6c0e0840d10d5 0x11ac3b1888919ea 0x1d7a4f2c3a10aca 0xaec3af4a67856e)) (q (w 0x33b23afc3cd0b42 0x35c19b4a858ad2 0x27945b240d7866a 0x16824f2c3a10aca) (w 0x35c0dc83cd14ce 0xe844398a85066a 0x2a1443980d713ba 0x264a06bc3a113ca))))) (q (q (q (q (w 0xb4461948738c0a 0x6840e383cd00fa 0x215e0e98856838f 0x232e1d088cb1049) (w 0x232c260885510ad 0x1d8c43b49939022 0x264a3b1c4ff083a 0x215c0208067101e)) (q (w 0x204446587630982 0x1d8e42c883f0f86 0xe840dc8b6d0f85 0x1d8e3b1883f10b2) (w 0x2152407c8cb0f85 0x1040338cd7038e 0x130459c885701b6 0x203c3e183a11a62))) (q (q (w 0x279443b41c7907e 0x21643b1883f038e 0x13020e3c16f0126 0x20fc66e88cb070e) (w 0xc342ca80d68983 0x20441c2884b1082 0x20cc1d083c90372 0x9542608363107e)) (q (w 0x5bc04988590212 0x21aa06bc86f038e 0x2e6438d81c10bd6 0xe845c0846b1112) (w 0x6444c41c78aca 0x28c0e082b703e2 0x2ce45a383c9078e 0xc141d0831d1702)))) (q (q (q (w 0x13060cb858c88d7 0x71e41f81c710ed 0x5e22cac83309de 0x279c49f84c1192a) (w 0xfec59c80db024a 0x3c02080670046 0x3284484891d03a6 0x12cc1b18373193e)) (q (w 0x5bc41f846b094a 0x20cc06b80930b2a 0x8c0e388328047 0x8e06b89b50126) (w 0x18ba049c7450eb9 0x8c42c40d78c22 0xaec3d387768047 0x21ea092c3c90116))) (q (q (w 0x2b243ca40238046 0xadc63c416f879e 0xf1c1e488f10116 0x1ce45ba8756838f) (w 0xc45c4446b840a 0x17fc05181c68983 0x1c1453941c78032 0x22022cac6c30e0e)) (q (w 0x315c5bc40238046 0x804554475d9692 0x1bdc2b087188ec7 0x1bc55580848f2b) (w 0x1ce43a587670072 0xc2c647896b07de 0x1f32407c6af0612 0x1d2c35888418dea))))))) (q (q (q (q (q (q (w 0x323c4b580390baa 0x1a9c5ea8aa890ab 0x3274266894110aa 0x215e104821d037e) (w 0x175404287110d61 0xe94554896b10aa 0x203c10e820910ae 0x17560df8c9d099a)) (q (w 0x10842cf8cf51515 0x1d9c3d283f1084a 0x25ac00a873913a6 0x1c4635783090616) (w 0x21560f882b71345 0xe8412e880f0e21 0x228c50d8c9d079e 0x10e2388c1bf099a))) (q (q (w 0x1c5a407c0870026 0x311c54286a70ebe 0x308c458475f837e 0x258242bc87d0fa6) (w 0x21f442b8bc10cba 0x9743af85390baa 0xdc41b18c4d05a2 0x33454c81bf0232)) (q (w 0x22410088b68cbb 0x12ec2d08aa9084a 0x1d7e00980cd188e 0x84c016803314dd) (w 0x1ac242bc013019a 0x140fa80f1092e 0x2d8c3b4877f0442 0x7d61d183a51512)))) (q (q (q (w 0x1ad45e08627192d 0xbc3e988650d82 0x175443e81f500fe 0x1d7c29c8857103e) (w 0xdc432e83a50746 0x4c18c8a9912fa 0x7d60df80cd0232 0xcd4626894110a9)) (q (w 0xc6400981f50742 0x21ec0df897d0232 0x327c6508909019a 0x267a0fac0231006) (w 0x200c06687110a72 0x21bc01181f510f6 0x8861f684ba83eb 0xc6624c849b026d))) (q (q (w 0x99a013c0270231 0x22c22eac225004a 0x1ac217dc7d305f6 0x45a32ec8b50f76) (w 0x1e5c1bc4711810a 0xe43a787c68ebf 0x22456a842508fe 0x1dfe25d85a10232)) (q (w 0x17ba3ddc6610d29 0x1f1c66247d38582 0x21623e3c74714da 0x207425a41f583ea) (w 0x46400a877e903b 0x1e6c3de485591ba 0x1be437a86f706f6 0x21ae54a82668f37))))) (q (q (q (q (w 0x21fa44ccac5134d 0x8fc43f48b18dde 0x22de6848810847f 0xd0c06d897d018e) (w 0x15945d248cb8de2 0x212c465887718e6 0x196434d48cb907e 0x9e065802691e3)) (q (w 0x200a49fc0210809 0xe841cd84b31196 0xeec01188029197 0x1c2c01188ca9283) (w 0x7425d48cb8776 0x2506385894092fb 0x232c4a081bf1599 0xeec25981f51066))) (q (q (w 0x2a7c38b41f58e16 0x6ec3ab48cb9492 0x264e15d88909283 0x212a0fac1f510f5) (w 0x126c09d49e58706 0x78409645198a32 0x2192533c9f5008e 0x91427e887f1332)) (q (w 0xd04533887d044a 0x21dc19286b30d96 0x17ca533c81f18d6 0x339c305840d0e26) (w 0x29be3898b5e94db 0x29ce673860b081a 0x236a543c49718f5 0x2a2e20d88db8c52)))) (q (q (q (w 0x17b254ac2dd0795 0x21c2164a9f8e1a 0x13f402688da9553 0x2aae2f2841b10ca) (w 0x2a561ba81b51529 0x71255cc6b70649 0x15bc67441c580e2 0xca442486b113c6)) (q (w 0x2a7c4244ac5892e 0x1e1c11a48498d4a 0x29d45f183090ed6 0x125c19486b1158a) (w 0x4b23c3c5bb081a 0x3ec0954a9f808e 0xb1c17688b90257 0x13427e826904da))) (q (q (w 0x1bb452d42698c52 0x296e0eb812c9173 0x1f2562c23d04c9 0x2b3631482ed179e) (w 0x3fe07f813d016d 0xbb4566824104c9 0x60c68e413d8c52 0x71a56acaad0792)) (q (w 0x1c142284ad782fe 0x151c2a7878f8f1e 0x24a456f8a1a9613 0x2c7e00e88b495bf) (w 0x284e5e08a1308a1 0x5d25a5c03304bd 0x5da0bac1431612 0x6a45684177911e)))))) (q (q (q (q (q (w 0x60e0c1877695a3 0x286a01dc03b013d 0x6a44a04b5d860a 0x2b5656a87189283) (w 0xe1c509854f12d9 0x25b60eb8825140a 0x2d8640888030416 0x2b7c1df88570999)) (q (w 0x25e41d183a516c2 0x1bdc353889895bf 0x13452d48998dea 0x29cc6418a6c94b7) (w 0xe0e1c1831e94e7 0x225a52dc4fd14b5 0x2b5e59c83c915ae 0x2ce60d880c70225))) (q (q (w 0x2db25b2cb27066d 0x2c7c18e4b6d8362 0x2de6081807c96eb 0x3045bfc30b0639) (w 0x93e164824e8183 0xc7a164c46f0d9d 0x12cc64a46cf8712 0x2e4e3748cce9713)) (q (w 0x24925d2c3bb19d5 0x11a42ff49258d96 0x2f3e0ef8c1a8bff 0x329a5efc6171949) (w 0x1b2425f4be38c2e 0x1e3e1c3878e897f 0x2a1a4ccc6e11331 0xe1c5844a878dc2)))) (q (q (q (w 0x30462258c489613 0x12f24dec4691379 0xe1c0ba44bd8c12 0x1826377869c82eb) (w 0x202a34ec6e11139 0x1b9443c46ef8dbe 0x1276234849c9017 0x11aa0b7c37302dd)) (q (w 0x1bac4fa446b86e2 0x12f637184bc90f3 0x3142304c6c90c11 0x1b8c0db489d81aa) (w 0x71e18d81c6836f 0x60a235c21708d5 0x60e1e483c70116 0x6240c28937066d))) (q (q (w 0x1e9c3548336830b 0x2cb44cd4c1b82fe 0x3f44014b2d8dbe 0x18d449c4c2990ee) (w 0x2bfa619c7170cd6 0x83c1c1884b15f2 0x21f448c85bb042a 0x83c1c14af98da6)) (q (w 0x1be4425887d15ff 0xe144084af995f2 0x1acc35a8d289893 0x179462488110642) (w 0x2b52626caf904aa 0x7d42c88c4d18ce 0x34a2626caf90da6 0x212c19083850d66))))) (q (q (q (q (w 0x313437986f91022 0x31a412a85e515f2 0x2be61b189a48643 0x7d2190c7d10641) (w 0x200c19086d314ce 0xc5410a873c8643 0x1d43f88c330626 0x210c1e48919034a)) (q (w 0xe6c37c8369156e 0x31a443e8aff1096 0x27044254a678da6 0x27065338811116e) (w 0x299e2a885490f1d 0x1e1a260c02b0981 0x1e1e20684691092 0x3482424c7130bd9))) (q (q (w 0x2e9c5454aff8e7e 0x2a2e27e804d18d6 0x2c8a619c4030989 0x11b41564c4d8c4e) (w 0x30d2628c2c9080e 0x2e1c4cd4c358b92 0x315e16484c4970f 0x11ee37c847b1261)) (q (w 0x2e1a465c6df1195 0x1c1c6614b8781ce 0x31e632b85d898e7 0x320e3aa87bf0901) (w 0x5de140806902ed 0x266a64ac6570bc5 0x2ac0894c97861a 0x2f742cf4c9d8172)))) (q (q (q (w 0x15945ac4bdd9922 0x8cc11889a296b3 0x207a651c335066e 0xc844e0887f174e) (w 0xe84437883f194b 0x218c5d38816994f 0x205e30286130c22 0x21dc3c3c78710fd)) (q (w 0x2b7c40f8c6b174e 0x212c40b88651066 0x218e653839b1006 0x16ec206884919cd) (w 0x31ac5d3886910da 0x20b440b82131032 0x1b4c43187ff10b6 0x21f41d0883f194e))) (q (q (w 0x21260268906902f 0x212c5458adf103d 0xe8441f839b1066 0x2a2c109881890c7) (w 0xe84431883b105a 0x205e65388171006 0x21f240cc3211381 0x7d43ff4817902e)) (q (w 0x1b4c38583bb0046 0x21fa40bc817105b 0x3294419483b974e 0x25e4545881e90c7) (w 0x34c1b98bad10ca 0x200c416887d10c6 0x33944b6881090d3 0x21dc3c3886490db)))))))))) (q (q (q (q (w 0x207c6358a8b174e 0x25b6302883a8f0f 0x218c436881f0f0e 0x21a44018817105a) (w 0x1c5c20b8bda8f0f 0x31ac52d82450c3e 0x204440f887f0df2 0x20cc40c83211096)) (q (w 0x1c5a190c6d3105a 0xf1c42586f9024a 0xeec3c383211212 0x1b4c40b882d0b22) (w 0x49643e88691006 0x1a62190c29f0c0d 0x57425d47878c52 0x5661e383cd02b2))) (q (q (w 0xf9c4d5815b1301 0x104c12e842a82bb 0xf2448c87ad02ba 0x20fc17083e70c26) (w 0x202a0aec6d3078e 0x14c44c580d1164e 0x202e37785af10ee 0x1c6438d86f50cd5)) (q (w 0x122c3f8880b0aba 0x219403a875709fa 0xf240ae81a1034a 0xb8443f8843155a) (w 0xcca0aec6d3107e 0x1fcc3a3818d04ae 0x1c5c38c862f0cd6 0x2df212bc6d30c26)))) (q (q (w 0x56416b82570d52 0x566369884307ce 0x19ac39e83ef0c5d 0x278c3f880e90406) (w 0x1eb416b841100ea 0x15bc55f8835079a 0x157445c8877092e 0x210c38b87190cc2)) (w 0x21fc0ac88650c3a 0x12bc6d30c26 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222653386473476),(17,1144037463540572278),(19,382828510462550021),(29,62870636594534725597626501),(33,8560248627436069265541),(53,995381289220677764),(58,222654191878160),(66,53332622319625),(73,27204004159657835187290116),(74,127554691580049),(76,97318457319582),(77,65289410742128095838478472),(78,9445804952208547651729),(89,382836206641291283),(90,117658147291287),(96,46733271146515),(97,184665178854596613),(107,499958389288804420),(108,25388696716618210033680388),(110,8117522257818525302825),(118,436884902009856031),(121,959369535638675603),(127,945856537733341331),(130,1787958192144269316),(141,6494015113553058668695),(146,68916593961749672310087704),(149,7969961801734012739720),(151,16443154532),(158,110513200898206),(160,75566055071195379098968221),(168,1004422574141300882),(172,21103563488954692255562208927092645917),(174,2509081585821875082119929481485914472280465432),(177,1967616586453097127411857257381917),(182,160950341171348169194486251536),(183,19647000130797662296588317),(186,8301877101418111017107),(187,4564086916403296485998796700098714),(193,237713201929364845971105873944),(194,4686004453566807531547),(219,67103352950386161659338793),(225,240188780772613882345525837848),(226,87046200998802779254521880),(227,35665710034614559919292437),(233,968376734759198867),(244,1008911880453062808),(245,135252212441241),(246,210466129132587454921537937429),(250,1008876143438897217),(252,619044377066945490596765434006),(272,454914145604182036),(284,8523395679382683590806),(287,92919941062758),(295,100067035119783),(299,2408653365156499127614416507582511367323983901),(301,274854729019146898384798203934),(308,1013428127148613785),(312,1148552060566462679),(317,8117522257819062239384),(326,129205166981283),(345,807172572763133262769930436646),(356,125357748953229),(368,38387748668272371189489688),(371,7121285486199130292377),(374,11879653534),(379,106114751766686),(381,1126029661765476509),(384,128654404575399),(391,534855084482621865781398822967),(396,10404346509172259651611),(400,3800484189480675581997),(403,14161510581),(409,34088551759894),(413,1842025578270933025),(414,436884902143959057),(427,4686022466316049661978),(435,102266124640317),(449,12550840364),(454,106115556016156),(474,19345137664825822487494672),(506,9261256435132012273865),(516,1026937276964839561),(540,148568824678609120487421378564),(546,1099008066820014243),(548,222658218901580),(563,1153052361323290800),(564,974901),(565,29318849441100411766554642),(573,4381532852081638324510356417241143),(590,4990007617582793217391283436707893),(593,14942268070955837972498),(599,986375739904565395),(600,619044377583625478490983923858),(606,495452590638030889),(607,1044961022195704019),(608,22064925534484117701410825),(609,797228950245154824),(610,120960776315076),(614,382835107532316680),(624,999917878962077846),(627,127558718357677),(628,999917328065290387),(652,10404346509174138716187),(653,409874299294556180),(659,9076897086833958805714),(666,572010485097168925),(682,123160135106716),(684,995415378645057565),(685,1099004218328064201),(694,119687567279481713177509904),(714,9261364529220120387771),(738,103915995889692),(742,129205166456876),(746,1044931881914916873),(750,1062976521021980841),(753,129757943210180),(762,85766001090613),(764,9076870068535265927331),(765,1071984270166769830),(767,34088551882774),(771,486445391383535689),(772,9224412494277075681463),(780,69823915659915026832359586),(791,499958389490360388),(795,1099008066954502345),(799,130307900014779),(806,4021867644610805334060),(814,65965414036981566971374739240761049092),(819,4686022498755132506159),(829,73753109117679898526957781),(832,1099009716087701681),(835,126457260343401),(846,3800452665382795550758),(847,54429986775078),(848,571992890763812896),(849,15436791927),(871,12953493677),(872,572010483352559669),(887,571995401502796123194444464183),(904,3579091706258489786385),(909,69826371108926),(910,382843355748802580),(915,140754603065566),(916,106114751733918),(922,3689546995118029029380),(923,213862125879372),(924,216056316706820),(925,27202085455049552476389380),(926,218255339962372),(927,220454363217924),(928,220459195646028),(929,217706389553168),(930,224852409729028),(931,224853215133712),(934,3252489),(935,3350793),(937,3219725),(938,213858098855952),(939,215507366297616),(940,544517586435451098012144985773925164531730),(941,220455168622608),(942,262472608100382515613655293997),(943,14610109570293113913372),(944,1787962040972025876),(945,210474893881758723571110305796),(946,4686004453566807679023),(948,3252503),(950,8449581680390435315910),(951,3219739),(954,3350811),(955,29015916919841163728584720),(958,3219749),(959,240188176051341563911030865924),(962,3252519),(963,9445804936813304217769),(965,3350823),(967,8043699253277296402579),(970,572022030372397118),(973,38387933014113719121444892),(976,38083487868852574695440400),(977,423386199433338905),(979,572024230804463647),(980,3252549),(982,3252551),(983,3285319),(985,135254360121491),(986,4095654622005155168302),(987,217710416576588),(988,191871893323852),(989,1062977069368344687),(990,224307486343244),(993,1540148),(994,17114718310),(995,2576128492271936313337056757792784),(996,3187039),(997,3219805),(998,216061149134924),(999,3285359),(1000,1482813),(1001,35667370430758769427734575),(1004,15906586797),(1008,120409141239955),(1014,1062975421309165764),(1015,1416263397510015110796392331549878651709440004),(1018,4501537037571811065906),(1019,62870636635070970534658181),(1020,1099008615502201037),(1028,16322195845417702990692356),(1030,109958075703367),(1031,148568824789343630324566007817),(1035,8412670130555909038104),(1036,55315034540727853883138072),(1038,574469467897426504574728577106),(1040,97318120980524),(1046,1008922873286893592),(1048,846779544820170899),(1052,2576158204948905274243567503949862),(1053,12282306662),(1054,609140252437497739804618801284),(1056,1769984480800096332),(1058,1427702111886164014),(1059,15301189673),(1060,1044945626079764633),(1062,463904850171043881),(1064,237704134875028256363372576792),(1065,8191327264457341788313),(1066,240188176051341563911299342356),(1067,25691629228870808035860489),(1070,824255500577480840),(1071,50583239565331),(1073,6752080334863978627096),(1077,70124191552762036533534740),(1080,10256772556582583205911),(1081,531485236082286662),(1082,1062977070777835653),(1084,1148518521636069520),(1089,8449599696438547857609),(1090,2150175606767665130307527192584208),(1091,423386197889835030),(1092,436896996973273119),(1093,4058752127206357917737),(1094,1040432131049070728),(1095,123706736386205),(1096,1807988108998335512592),(1097,97311141642300),(1098,3911115109376611991556),(1099,32989040254996),(1100,4686026990258655297556),(1101,1153051262348238993),(1102,1769961386357833749),(1103,436884901942714397),(1104,9445746397716004733073),(1105,436884902144081945),(1106,32989308690452),(1107,1044928033423827089),(1108,1099005867797004461),(1109,463904850171019305),(1110,3579091735399238991901),(1111,126456052408487),(1112,16577388646),(1113,4058752127205888016406),(1114,218256615301124),(1115,12550840348),(1117,1098999269854716051),(1118,9076798002144061595846),(1119,35667370430758769427669033),(1120,9076798002144061595798),(1121,292766964349378585),(1122,572010485164728352),(1123,436900846606229533),(1124,9076770979996407218326),(1125,4990047236500343923828955613192247),(1126,3911115109377417396240),(1127,4686022498754260066359),(1128,9445804950007913652393),(1129,16443154516),(1130,7859218299540953260168),(1131,9445804952208547520681),(1132,117108324352147),(1133,8302007721203017785480),(1134,436895897662758932),(1135,8449514106052442112136),(1136,47834460618772),(1137,124809067012292),(1138,1098999270056067285),(1139,102258675392541),(1140,436896998315434013),(1141,8560158545546373832840),(1142,100616656674966),(1143,100617059377302),(1144,9445777926760881848493),(1145,34088551882790),(1146,1153061709118447702),(1147,1044928031409831980),(1148,8560081979954259320968),(1149,1044961022799683785),(1150,135802304028826),(1151,846779546565034134),(1152,8523368657784919367830),(1153,9408803350727875559575),(1154,17114259606),(1155,127554960040072),(1156,105565599014965),(1157,98967589756989),(1158,1044931332160143496),(1159,824251651145777296),(1160,124809335472341),(1161,97318390276254),(1162,1126003273486311583),(1163,572024229395619902),(1165,16845856894),(1166,102815948365981),(1167,9445881507353758081174),(1168,1153061709118447831),(1169,120409476784285),(1170,1062977070777671843),(1171,490950639540117548),(1172,292766963879583761),(1173,14429905046),(1174,8707908163813708046537),(1175,1126003273486426285),(1176,69822948237334),(1177,9445881511201578803369),(1178,117110539198621),(1179,69825297104947),(1180,4685752250888431747114),(1181,468414498119122961),(1182,531476438915391510),(1183,954875284611965069),(1184,1765446791144415257),(1185,12953460894),(1186,1153061707910537414),(1187,8707921674611717644457),(1188,1099007517265797316),(1189,824254399589310608),(1190,9076811514592278274246),(1191,1044961022799683717),(1192,127008962683081),(1193,73752924596188818204934349),(1194,134153372131509),(1195,1153027618821578897),(1196,1040457422434017446),(1197,328785314464317460),(1198,128655344099495),(1199,531457195314110505),(1200,8707786544080424902813),(1201,292768064599334953),(1202,135252212523171),(1203,490950639540076588),(1204,74357424408490929508909206),(1205,382851052867067929),(1206,100616656199781),(1207,9003074084491283415209),(1208,12282175574),(1209,1130533264211648681),(1210,328785314934104084),(1211,3578997142212260896793),(1212,571992890361061405),(1213,3726679198787327926301),(1214,50583239294981),(1215,486445941273698372),(1216,50583374045252),(1217,14905257468874591666192),(1218,16510279703),(1219,3579051196402905620505),(1220,134156258173157),(1221,50583374045204),(1222,436884902009765917),(1223,2988714853098133372944),(1224,292766964148150304),(1225,4095397884937202024464),(1226,134153372082349),(1227,436899746758762521),(1228,463926292795432998),(1229,391847256133091353),(1230,31435650401695414199042065),(1231,414377898989232148),(1232,8671001142324062691491),(1233,16624427273292065200537604),(1234,15369470133),(1235,67626139820052),(1236,3800475185030400983044),(1237,454911396825079828),(1238,16845824166),(1239,83015275585556),(1240,12953493661),(1241,905319193217540233),(1242,1745077),(1243,110620808149360572291686439),(1244,12282405014),(1245,3837359656632314044433),(1246,30240126844950),(1247,35738087759892),(1249,125906632220845),(1250,270245118056046617),(1251,414377898989232157),(1252,53332622581777),(1253,4353854987594686259231),(1254,4686022498755333808183),(1255,247711724743057416),(1256,8560194570494699421849),(1257,213857293451268),(1258,8117414164280441512081),(1259,531478088451285062),(1260,134705677983913),(1261,131403183644834),(1262,436884902143959069),(1263,140750441750688),(1264,140203236565190),(1265,531472590490353686),(1266,103915996004396),(1267,8191327264458147430550),(1268,8560284664479895593158),(1269,9076793500193768792262),(1270,1076430138118160446),(1271,131407546130650),(1272,77379812740001846319915153),(1273,135252212572329),(1274,1107986124989735056),(1275,382838957366747165),(1276,13422633001),(1277,534838459649448147600464486438),(1278,65288156192370655362474034),(1279,6936818041063988338828),(1280,292183169190877664491053064261),(1281,129205234262189),(1282,129205167038621),(1283,972888031773327513),(1284,8191327264457341984921),(1285,8154384221869138354346),(1286,118209782333584),(1287,8302034753246343725209),(1288,108308070047826),(1289,1053954475608727709),(1290,1126003273486409891),(1291,11879686302),(1292,125905491247267),(1293,382838957232504857),(1294,1148555360443678815),(1295,32439150026777),(1296,135805525598404),(1297,4353823444802960932889),(1298,1148548761762881719),(1299,8302025745498272915603),(1300,8781695141208057897161),(1301,463906499706937385),(1302,4353927054535982620710),(1303,292768063391326240),(1304,1044961022799421613),(1305,125905692598408),(1306,9408830389920846012573),(1307,134702792401050),(1308,981896881570799789),(1309,33551602663467881345884206),(1310,7969961809431265280153),(1311,869298093786734752),(1312,531472589483319315),(1313,842273747243442339),(1314,9408852908468805566609),(1315,138003475005653),(1316,69822948237350),(1317,73753035317191154599526532),(1318,17281079589159103469449283220818427908),(1319,414377899861377029),(1320,16624242828369326241873924),(1321,146090526637718666236546646020),(1322,653663775507530689626870317060),(1323,38385571736285695195611140),(1324,8560081976655523029125),(1325,1013420428419637401),(1326,33549388792942766262992900),(1327,46733808017427),(1328,756640475553046560),(1329,3947882487940049682474),(1330,10404391516031340994578),(1331,8154420250116200046739),(1332,436862909092601864),(1333,436871705521192977),(1334,453124442127117465080105000998),(1335,314468205850253739165141688342),(1336,117110941851805),(1337,55313042251845393686536255),(1338,4353895527687310065702),(1339,463926291654434857),(1340,3763460089245669244944),(1341,1837526928593756245),(1342,17248010336),(1343,436895898602283033),(1344,220698923877212180),(1345,83014805782536),(1346,572010485164548127),(1347,463922444504834121),(1348,1783495275789672464),(1349,1013420429359259801),(1350,4990047236500343923828957760905298),(1351,436896998315237401),(1352,135252211458071),(1353,36874451373274903599095827),(1354,292768063659679761),(1355,1071983718397567139),(1356,53332421550100),(1357,125909316288644),(1358,572022030170857531),(1359,972870438983245969),(1360,12148121757),(1361,572022030372134943),(1362,136127070931477031193699738993807652421636),(1363,25993897523213369436422148),(1364,3837283095438648811537),(1365,8301998696408556560456),(1366,571992890830872617),(1367,1837536273637007380),(1368,257510570782376071020819980296),(1369,427877700808679444),(1370,237713202667162534831567568912),(1371,292766965087723561),(1372,1859765),(1373,292766965087592473),(1374,4501275802401184702490),(1375,382851052397142045),(1376,162180246945796),(1377,12147990572),(1378,1044935730676441251),(1379,46734747738132),(1380,1787962040972025885),(1381,3726688208735562776580),(1382,110512596918430),(1383,35667149065317487313469462),(1384,1783461189653897241),(1385,292172589650920822259486687236),(1386,21103969179240050875516140370232836120),(1387,38387748497133936417628213),(1388,468400752277372933),(1389,328785314866995220),(1390,292756517445337105),(1391,557129539646343944047432212521),(1392,283744370790965268),(1393,218256078348306),(1394,1765480877145907216),(1395,436884902009765913),(1396,382838957635182617),(1397,51682885672982),(1398,184663529318678545),(1399,9445746397716005101728),(1400,531457195313979417),(1401,486447590608248900),(1402,4095654622005155168305),(1403,4501537032622934736915),(1404,15369412669),(1405,17249067072),(1406,172883715516334502816857256929651169853456),(1407,16321753078515690612342788),(1408,30527074230388246544777220),(1409,4095645585116200509448),(1410,436865108451442708),(1411,53332488216599),(1412,8302030231502895423635),(1413,127008962420909),(1414,1062977070777917636),(1415,1783460091014864912),(1416,4501537039771236974642),(1417,3984965149814021595204),(1418,923341289315180701),(1419,1153027619627049120),(1420,1115653860228999157785186401443844),(1421,572024230268117079),(1422,1153027619090071709),(1423,218257689059379),(1424,3837386668332997222408),(1425,1044961022128595145),(1426,117110539198637),(1427,216057726263300),(1428,3911101602428839280644),(1429,127005875183760),(1430,4685968438514153873433),(1431,32439150026772),(1432,15369674933),(1433,8560302670631463493768),(1434,179777265418316),(1435,125236539970805682994354307221482377445380),(1436,382841704400756758),(1437,12483289211),(1438,1126003273486278803),(1439,1126002722790940804),(1440,3173164278886158188548),(1441,257522661147534504764931063812),(1442,2393537275542229060697059556999172),(1443,572010483352567839),(1444,436884902009823263),(1445,3837251556495415623705),(1446,1040457421293019305),(1447,1062977070777999565),(1448,4685972947612547407904),(1449,572010485164728400),(1450,35667370430758769427931209),(1451,25087498400989216531152900),(1452,4685909891718998056985),(1453,572022031244836955),(1454,382838957366747161),(1455,4058752127208035762198),(1456,8301877035439426338840),(1457,4686026979260921790480),(1458,14499672300780288917508),(1459,531476438915391558),(1460,22971287808256118655918084),(1461,122602056712224),(1462,292768064196550681),(1463,6936818032266821443724),(1464,112162804031642),(1465,38387305887873854989656080),(1466,1787966989244211220),(1467,436884902009708561),(1468,968374536876777616),(1469,58337607564880932386865239),(1471,32988905766931),(1472,571992890495377446),(1473,1769961385082691605),(1474,14499523666597409636360),(1475,4353823453050103586841),(1476,121510733455388),(1477,14462814860124271362078),(1478,4353895523839958917142),(1479,9445804952208480247977),(1480,414379000178384921),(1481,140203706245335),(1482,1148555359906701527),(1483,8523427196332261351593),(1484,572010484829044798),(1485,1108014716520554662),(1486,125907034775718),(1487,129208120172745),(1488,11216075289518118649872),(1489,1787984580960206852),(1490,102266661511229),(1491,15503646889),(1492,4353900032388126613551),(1493,1031443076219551945),(1494,3726625148993857298452),(1495,14610258206123582955552),(1496,118757927362696),(1497,311979932621640293555389054985),(1498,905320293467226151),(1499,436895897126084637),(1500,436895897461628957),(1501,972865490711093381),(1502,968391031162069145),(1503,3984965149813551734804),(1504,16845996219),(1505,38387453524891685003911241),(1506,105557210341405),(1507,954846687443263509),(1508,1153061708850012379),(1509,3578997148809330630676),(1510,95668317429913),(1511,869287647083937937),(1512,1044945626281091225),(1513,1107986125325230224),(1514,4686022498754461417503),(1515,2048733841538707838398477398835209),(1516,1482836),(1518,14315110302044345597968),(1519,1040457422299799725),(1520,1031434827398979717),(1521,134155922612397),(1522,98967589724219),(1523,8449545644995675234437),(1524,14462634679850527547410),(1525,128657693253660),(1526,3837359656632313913361),(1527,32040260867454665727688722),(1528,3837359656632179630088),(1529,8117409660680814092428),(1530,436900845800628241),(1531,436899746289295377),(1532,3726679198787327729689),(1533,1044941228704391337),(1534,8560262138234951311496),(1535,100616455282840),(1536,1044945627421941905),(1537,135805525623013),(1538,3579060193705750372372),(1539,292758717542432797),(1540,9224430486133851660442),(1541,900812295256481924),(1542,65289890285392778077814920),(1543,9113736533434378551428),(1544,8707894647516260802692),(1545,126455314186407),(1546,14610258191279034998814),(1547,119687235102965553036656670),(1548,140200014897321),(1549,4686004453566807547935),(1550,1031449123533430937),(1551,1062975420436652185),(1552,8707908163813036957892),(1553,15906676780),(1554,8117553784117240504460),(1555,463901001746030614),(1556,100615448084504),(1557,130307497607372),(1558,15906676954),(1559,218256615219218),(1560,120409141239965),(1561,1031445275444158597),(1562,134156191072485),(1563,1153061708850028766),(1564,201763470950416),(1565,184665178586136593),(1566,572024230804963375),(1567,8707709976289488380037),(1568,486444290798067732),(1569,8043627189635944628364),(1570,1153052362061488304),(1571,414377900465627161),(1572,103916399665180),(1573,130307497607341),(1574,1031443076219478185),(1575,8043627187986475761804),(1576,68916151302969242005356676),(1577,531454995149824019),(1578,14462540114705189806110),(1579,8412706208291128672397),(1580,4353679326865300561939),(1581,572013781484757033),(1582,1067481769849749549),(1583,9076798001594171441305),(1584,292185285143130405016711774231),(1585,463904850170945558),(1586,15302295593),(1587,102263104741439),(1588,1876149),(1589,14429905049),(1590,1107986124788408467),(1591,567040618440688142582923108505),(1592,117112149655684),(1593,9261319493223376789691),(1594,2393460521748304015173008079585284),(1595,134152566710429),(1596,9003056068993060806852),(1597,4353895523839958990921),(1598,1842001386934575125),(1599,2693544428269966901268),(1600,179772432990212),(1601,3542139695506580029456),(1602,15089724916209562255388),(1603,247727119583649812),(1604,292766965087789104),(1605,292766415063482413),(1606,128657692196892),(1607,3726625153942532038681),(1608,53332622811168),(1609,1031445275444158665),(1610,127558718431428),(1611,391847256401567769),(1612,15301255209),(1613,1031445275377049801),(1614,238708374248824851),(1615,105563585749045),(1616,105564659490869),(1617,292184981398848812186400325636),(1619,7822234708608754901016),(1620,866596112242180292797012377630),(1621,15053110669932885622814),(1622,436884899660742664),(1623,140204578652364),(1625,1277940373854844526293606509707268),(1626,283744370790965256),(1627,15302197301),(1628,140203772854416),(1629,73752887684684622807498889),(1630,1044961021927202989),(1631,9224480056518897189027),(1632,1098997070764351684),(1633,1053968221517553861),(1635,106114550341785),(1637,1062975421309165701),(1641,1031443076219551877),(1642,127005875363990),(1645,8781713156152967176329),(1648,571992890763812890),(1649,69218973125754597615673497),(1651,6752039812364883386441),(1660,1107986119956029525),(1661,1783461189653897245),(1668,12550840477),(1673,572010484829167638),(1675,292766964148076561),(1678,1947272272896231480638395224653848),(1681,2576158203134741682473742811512848),(1682,680108421227929685),(1685,1031427680371982476),(1687,6235729168024661573778),(1689,12617949268),(1691,761194658957279377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c19a8abf145d 0x13f436982570d52 0xb840ae815910ca 0x34720acc6d3107e) (w 0x1b4c55683c91836 0x95e36982e082bb 0x1ed43bc81c50799 0x15ac2b7874115ea)) (q (w 0xccc3e789b6838b 0x279c1bd80db0f32 0xd8c2798327061e 0x10bc12c869e861f) (w 0x260422f84570bae 0x18bc38c8257038a 0x1b4c30983e70e2e 0xc3e1878832864f))) (q (q (w 0x1c34187832710ed 0x84c12b815d0aba 0x83c1f3862f083a 0x12d2187c5910c26) (w 0x1a9c3cd85d708be 0x83c18787190d4a 0x84c2c8861302ba 0x1e6a187c3e70da6)) (q (w 0x175c25a820f08be 0xc3c38b86a50d4e 0x1644309815d07ce 0x712187c6d30426) (w 0x260422883ed0c5a 0x21dc29885470a9e 0x16442ae86ef141e 0x13f440881d710fe)))) (q (q (q (w 0xdec1158844838b 0x24dc37a86f9066a 0x57410781c50e32 0x219410982570b22) (w 0x11420aec6d3061e 0x151c2a7820f0b9a 0x1be42ae884b141e 0x21940ae87170e36)) (q (w 0x95c40881d7061e 0x20b43698159107e 0x49441f41599006 0x21941348aaa82bb) (w 0x2c9c35841c58642 0x18bc2b883ef092e 0x71433584470b7a 0x7162c886d30e32))) (q (q (w 0x2d8c1f686490bad 0x71438b42578d4a 0x1d5c3ef87f104ae 0xb540d2875b00ea) (w 0xdd454a83c70792 0x1d9444841c58da6 0xf1c1e481b5034a 0xdcc41941b58da6)) (q (w 0x6d41b1831f04af 0x21920dac81f038a 0xf1c168881f17a2 0x56c47041c586ea) (w 0x10541f088771302 0x13f402688db1666 0xf2440f887f10ca 0x212c1c1883282b7))))) (q (q (q (q (w 0x7140ad836906e6 0x6d430186050c22 0x306c4288ac282b7 0xf244088ad71066) (w 0x20120dac5910da6 0x1343148a5b120e 0xa4c18f890a838b 0x5d4007426986c6)) (q (w 0x19c5508ba5123a 0xd8c30386450562 0x2964007430f83ae 0x24741128175064f) (w 0x2a844198ba51702 0x2194187887f0c3e 0x9a441282f5038a 0x6d440f881103ae))) (q (q (w 0x564401882d02b6 0x21f40ae8817024a 0x18a4424412590de 0x56e1fb8c9482b3) (w 0x21dc4328a7310fd 0x20fc6358a8b174e 0xe1c637415d8da6 0x20b41d0815c82eb)) (q (w 0x2bac4b8415d9006 0x16443bb818302fe 0x2dd438e41b58792 0x6d467d886301a6) (w 0xf1c1e482dd05aa 0x6d60ae8803105a 0x20fc56b8c691065 0x5743698125036a)))) (q (q (q (w 0x34c0ba8810836b 0x189427383e10e3a 0x5d44e1883282eb 0x1c5c3d3899282eb) (w 0x22c0ba884b0df2 0x20940ac83c70792 0x49412a815d036a 0x20ca0aec6d31006)) (q (w 0xf1c65381758416 0x6d60ae881f05b2 0x329c4258b611065 0x212a0e2c82d0736) (w 0x2b5437986f905f6 0x20b42c88811038a 0x308c0ae881f0da6 0x7160da8825024a))) (q (q (w 0x21fc1708819107d 0x712134c6d31616 0x2094134883312f2 0x4940ae881f036a) (w 0x6d6237893e82bb 0x196417a82b109ce 0xd8c40f890b0c4a 0x1b042ad8bc0838b)) (q (w 0x21dc2988a2684d3 0x238425d800f0f1e 0x139c1f083fd07ee 0x2ad2170c91d0c46) (w 0xf0c38b87191606 0xcc4ba8adf0352 0x226417088650c2a 0x204441980cd15ba)))))) (q (q (q (q (q (w 0x2e9436981f50b22 0x1e3a17dcaf91216 0xff41fb800f1862 0x201c48e862309ce) (w 0x3341708c9e861f 0x95c17d81c5061e 0xeec57c8ba51216 0xd8c36981f50966)) (q (w 0xb86109883284af 0x28e212bc25718c9 0x2c24618835902ee 0xbd461f800f0286) (w 0x30c43ec4177923a 0x207c4198c9f02ee 0x1b4c0fa83bb1216 0x5de5d2825706c6))) (q (q (w 0x95e5f980690f1d 0xbee0bc806916e1 0x1c14604430f828e 0x115e559899286f7) (w 0x7f20bbc7d102ed 0x12c04f41fd8476 0x1c5c22b87188477 0x226457e44578da6)) (q (w 0xc845eb446f8da6 0x9d449c456b810e 0x2ac09d42758626 0x2cdc02d853702c2) (w 0x1d543a8875b0ee6 0x2b1c28c816480b7 0x9c02d413b8a7e 0x1dcc09d8b391322)))) (q (q (q (w 0xf3c08c80870eb6 0x31c1e483a50746 0xfc2013c1770362 0x238453680150ad6) (w 0xcfc43f8877044a 0x207c4488ba71256 0x1ea43b9813b004e 0x21c41f8a890eb6)) (q (w 0x36c1d083a50746 0x2ce41e483cf0232 0x5dc36981b1018e 0x1332013c349116e) (w 0x10e456883cf010e 0x1c74184801d163e 0x5dc41980cd1436 0xe941d1802700b7))) (q (q (w 0xb5444c84568277 0x20cc02d80cd05ae 0x22c0d881a9004e 0x164409d83c70792) (w 0x9e369817703ea 0x29941a8405b98ce 0x32c39e876f0626 0x11bc56889410176)) (q (w 0x1be438b87190576 0x9c0fa85911096 0x6a40d883c70116 0x5dc369805b0792) (w 0x16e3968920804f 0xc0209dc55d0f45 0x5c02c41778c82 0x1b2c5254017854a))))) (q (q (q (q (w 0x6a64d7890480b3 0x2d9a0a8c52902a1 0xbb411d41f58dae 0x1c8c2c08cb88477) (w 0x25a2189c72d0e4a 0x15f435d86c3123e 0x16cc33b888e88af 0x9e455e446f8e4e)) (q (w 0x11ba13ccb83026e 0x15f4237c4850a9e 0x60457045198e5a 0x15c60c789ca8ad7) (w 0x23d2377c7031095 0x1dde377870d8e5a 0x141c20c89af09c9 0x176c2f186c507ee))) (q (q (w 0x1b2c3128c2d1312 0x1ba443e844b0212 0x172c129886a8ef3 0x9c416886770ce6) (w 0x30d422883cf1726 0x1de443e86cb0c4a 0x94e43d81bf0966 0x167c23f8427177d)) (q (w 0x1f7c3df86470aea 0x1d6c3aa88cd1122 0xf3c08c8a99010e 0x882138c1bf004e) (w 0x94c13882218a72 0x9541cf839d10f6 0x2a041e742539066 0x94c43d81bf103e)))) (q (q (q (w 0x20ca129c777107e 0x94c138c0c7116e 0x24aa129c84b10ee 0x9c443d81bf135e) (w 0x1ddc12988771096 0x21dc02d887a84a7 0x1894190887c84e3 0xf3c13688651122)) (q (w 0xbb403f803d027a 0x4045bc887f001e 0x2e9c4b28c190206 0xc8637482551256) (w 0x7a60f4855504f5 0xf3c16c88251542 0xeec0848321103e 0x164441f88770966))) (q (q (w 0xe641ca8271037e 0x20cc1298349072e 0xf4244809e84e3 0x2de40d082ed00be) (w 0xc840818101001e 0x1ba449589651832 0x31c4d78456807b 0x1cb439388110ce6)) (q (w 0x1bfc228857d0a32 0x31dc0f4405f8e02 0xf3c16c882500be 0x1ad425983bb0212) (w 0x153c43d405f903e 0x6fc13d81e99022 0xf402f81a10362 0xe641cb84b30212))))))) (q (q (q (q (q (q (w 0x20fc38086ff08a2 0x21dc1388349072a 0x1c9201ec2531066 0x2ce4408405f8276) (w 0xe54684884a8277 0x20fc073813b107e 0x7ec00684b08277 0x2bac06d834704a2)) (q (w 0x18c52285030476 0x19c433984510a9e 0x1c943918bc90aba 0x1e403b81db0922) (w 0x133c25983130e5a 0x203443f400d8dd6 0x1a243398063887e 0x94392872b0d06))) (q (q (w 0x278c08b855d0816 0x14040df898515d6 0x12cc084800d10f6 0x4ec37586d7099e) (w 0x15744c284d883f7 0x1bac39682538e4a 0x9c453f887a84e3 0x1b5c24b81fb1022)) (q (w 0x34941a141fb8276 0x1b5c396846f0aba 0x1bfc38084510dd6 0x1d5c3b7827884e3) (w 0x157c05d8087119a 0x26145758113022e 0x9c443d81bf079e 0x1bcc09d86eb02aa)))) (q (q (q (w 0x114c3778399072e 0x7ec37f870108a2 0x20444c28b3883f7 0x7ee09d86eb03f6) (w 0x19843398a2d10fd 0xc4e375898484f3 0x157449e43218276 0x18a213c6d70e4a)) (q (w 0x1a24339840b004a 0x1cac4f181170d06 0x21ec280855d037e 0xc84213872d15d6) (w 0x12cc08481fb0d6a 0x4ec37586d7099e 0x37201ec03d1066 0xe5441f40638a62))) (q (q (w 0x20cc3e8803c8277 0xda463b8810807b 0x121c17987f683f7 0x215c509807d103e) (w 0xa0409f888f00ce 0xd7459f84cd0512 0xd8c1df8ca106b6 0xe7406683bb063a)) (q (w 0x212c01e8305073e 0x207a179c83f072a 0x13345098857162a 0xd8c650835b0512) (w 0xbcc43d81bf063a 0xe7c1ce80cd0776 0xf41ca884b060a 0x327c18e42f3907e))))) (q (q (q (q (w 0xeec41f830505e6 0x1332179c03d019a 0xae42b583219766 0x6fc18e83cf060e) (w 0x334013870d10f6 0x44a213c329007a 0x115e37583bf130a 0x1504285831315d5)) (q (w 0xee415c83cf037e 0x2b1c58f879f0faa 0xc744cf83070e3a 0x125c2b88329004e) (w 0x109c01e80cd08d2 0xf4066815508ae 0xae4190431385e6 0x9c18e88c3060e))) (q (q (w 0x11a424b85710362 0x327c4088427019a 0xeec17983290626 0x2f8c43f42f3807a) (w 0x1bbc5d288a48627 0x33418b82f30e06 0x285c4b0403d807a 0xd7409f8c310fb2)) (q (w 0x9c01e888085e7 0xc862a78aee807b 0xee6390867108a2 0x21ea213c03d1145) (w 0x228c43d44578e5a 0x121e01e83c888df 0x4dc18c8511096d 0x1d1c3b78aaf06a2)))) (q (q (q (w 0x42c15b81bb1282 0x2bc41e483c701be 0x1b6401e8337066a 0x146465742b7861a) (w 0xc6637489211792 0x2282138c2710019 0x212a1dcc3b90a8e 0x204441f8385056e)) (q (w 0x195c3118690856f 0xee42a38cae8963 0x15f439688a10642 0x2834375846f111e) (w 0x21ea190cc1910ee 0xc841e481bf04e2 0x207c084803d1022 0x20944b18323056e))) (q (q (w 0x20441c2838f1096 0x15ca138c03d0646 0x3345d642b7831a 0x33444b883e8643) (w 0xc6443b43859066 0x1cb418386ef001a 0x20cc1c281091436 0xf4138881108de)) (q (w 0xc141838836801b 0xc66381892084e3 0x3600681b1090d 0x21f41c2c60710c9) (w 0x3435a805a871f 0x21ea02dc42710f6 0x2a442f743b9884e 0x157433086b309b2)))))) (q (q (q (q (q (w 0x1ad435987250e46 0x4be097883288df 0x1acc396805f107d 0x16c00688770d6a) (w 0x16c43b405f8772 0xee6097800c80b7 0x1cb424b85bb08dd 0x1b5c006860500be)) (q (w 0x1c8a1dcc05b0772 0x1cb435986b50ce6 0x21ec00683b910fe 0x1acc12943b9884e) (w 0x1cb402d849708d2 0x3435a805f0772 0x2202006c42710f6 0x360068027804e))) (q (q (w 0x114202dc8330fa2 0xd8c5028c3105e6 0x3402d83bb1942 0x16c3e88ba480b7) (w 0xc6443b405b801a 0x204459c872d01ce 0x215202fc05b107e 0x17c43d82538a76)) (q (w 0x204406381b104aa 0x2e5443d405f80b6 0x39c53f827910ee 0x2bb459c8b5714a2) (w 0x270c43e8613042a 0x20fc36c805f103e 0x20940638833007a 0xeec64f881106ea)))) (q (q (q (w 0x31c0d4805b001a 0xf602d88110362 0xf442583691021 0x3201ec00d00b6) (w 0x2e941b3884b03f6 0x3401e86b50e06 0xf62c38140801b 0x2e8a006c00d004d)) (q (w 0x7c439a4027843a 0x17e6618c7880b7 0x50606d855d09b9 0x139a0d4c0c5112d) (w 0x30920fdc62907f2 0x39c43b42798a92 0xd9e32b869a8633 0x345a1dcc00d10dd))) (q (q (w 0x30e433644278376 0x121e22d85d688df 0x32d2230c4610549 0x182c2f845018302) (w 0x8a281c6d7081a 0x2ff2288c1e1198e 0x6342ff45198c46 0x153e312826c8a83)) (q (w 0x4a22afc0ff001d 0x18944784571981a 0x135c0758a788bff 0x113c32f460789b2) (w 0x29bc26e465f8896 0xd3c15f87168ce7 0x31c60242bf875a 0x6e41ba83ce8d13))))) (q (q (q (q (w 0xd440c487188de7 0x1ad44974189875e 0x1c363758340875f 0x31ca396c56509b9) (w 0x183c5a547058e0a 0x32e0658a4e8c1f 0x1dde1868af118e9 0x10440168b850f55)) (q (w 0x8bc115818f14f2 0x1e8c19c899b044e 0x89e073849709b6 0x30123bcc21911ed) (w 0x6f408b4799818a 0x1be44e6479b805e 0x1ed61d5847a8f3f 0x10e23e7c789046d))) (q (q (w 0x20ca18dc0190636 0x7c452e45f58bea 0x292449c87170146 0xafc00c83ab1262) (w 0xcd40c580ee8fef 0x4cc52940ef8672 0x1be41a889390262 0x1ce4015842c8263)) (q (w 0x26ec466875708ee 0x12b407b84e48057 0xc1c37c86b081ef 0x189c43a44ad88d2) (w 0x25342c18022900b 0x8e23484ab09be 0x2dfa403c5c712dd 0x1b242ca480b8172)))) (q (q (q (w 0xb14074802a8b2b 0x170c2e0869f0672 0x275c2f985670d5a 0x8bc206869d0a06) (w 0xe4a015c6150dae 0x203c08c48178cb2 0xf3c1d283a30612 0x6c40628b6d063a)) (q (w 0x20660ff8a4c901f 0x21e2416c06702f5 0x265a41ac0f51a6e 0x69c2ce48378a76) (w 0x210e3748722834f 0x1cdc2ba83b10ccd 0xfc43d287c90eaa 0x224071801508aa))) (q (q (w 0x269c2ce8837084a 0x46408988dd1532 0x5629d86d9018e 0x44a1f8c6bd186d) (w 0x30ea0d1c0e30346 0x4cc05941af835e 0x199e37c88ce884b 0x32ca3d2c6231259)) (q (w 0xf3c0c580870026 0x6fc08981190792 0x5b23e4c31d0612 0x11a432e416d96ee) (w 0x20de18383548cbb 0x211625284ef098d 0x3132424c04104d9 0x14ec0d3485189f6)))))))) (q (q (q (q (q (q (q (w 0x215601387b6834f 0x1c7606a801d0e39 0x23ba431c4fb19c5 0x1fda08eccc7023a) (w 0xdcc40747f78df2 0x576006815c901f 0x1c42434c01d0bad 0x5fc1e44711837a)) (q (w 0x21ae328869082ff 0x21fa30bc61710fd 0x179420c486d911a 0x19f62f2867c8833) (w 0x21fa20dc5e50835 0x17dc43f45c78b8e 0x17f62fe887e8bef 0x21fa2fdc5fb10fd))) (q (q (w 0x179412846018c02 0x21d62f288ae84a3 0x18aa30ec61d10fd 0x188443f462b8bca) (w 0x186e30d887e8c43 0x21fa30fc61f10fd 0x1b9c43f46ed8dda 0x916122887e8dcf)) (q (w 0x21fa2e7c5cf10fd 0x19e443f466f8cde 0x19d633a887e8cf3 0x21fa20ac41510fd) (w 0x90c43f424b8496 0x936126887e8487 0x21fa124c24910fd 0x256443f488d9202)))) (q (q (q (w 0x22664a8887e911f 0x1a1a2eec5dd10fd 0x276443f46878bca 0x22be54b887e9143) (w 0x21fa31bc63710fd 0x2a3443f48b79656 0x230e4f0887e9173 0x21fa467c98910fd)) (q (w 0x2e7c43f48db9736 0x186630c887e91e3 0x21fa47ac94510fd 0x2e5c43f48f79452) (w 0x8e611c887e9203 0x304a483cbdf10fd 0x182443f49198bca 0x247e5c7887e8c13))) (q (q (w 0x21fa351c5e50d45 0x17940fc492199aa 0x17965a6887e83f3 0x21fa2fcc5f910fd) (w 0x201c43f48cb9196 0x21fe33b8726900f 0x2c1238fc55d0e3d 0x1e9c2ce492b818a)) (q (w 0xb541e347a78ad2 0xc7455d831b072e 0x109c183836b040a 0x206408a431b86d6) (w 0x4c2213caed0066 0x1bb4363413186de 0xa6c12f4819894a 0x7f614581fc925b))))) (q (q (q (q (w 0xf641eb81cd05ed 0xb1c0ca8098927f 0x354565409987b2 0x39c49842c794be) (w 0x5fe0bf81c6928b 0x1ca40e3c0f9067d 0xd140128a82929b 0xd1612288b110da)) (q (w 0x6961cc81a50791 0x24c411b80df1581 0x9d409843999492 0x2546276888c8263) (w 0x17ac4acc61f0bf5 0xccc2058661044a 0x1b641d08b87165a 0x1f14390496381ce))) (q (q (w 0x25a636285e092cb 0x250a4b7c41501ed 0x132a4c4c3d7039a 0x1b241fc8b23097e) (w 0x218c660841a897f 0x19b2431c3f90d92 0x189461a4991858a 0x22da4cbc6c91327)) (q (w 0x1a041ee499f83be 0xfc443f8727198e 0x77e0ef8a9e87e3 0x23ea340c6610c01) (w 0xb43a1487f8c46 0xab24d7cae304be 0x18a45e849b792ba 0x270e07a89049383)))) (q (q (q (w 0x11a418e817f066d 0x64c47f417f860a 0xe241eb48ff832a 0x46c47749cb85e2) (w 0x265208dccc70482 0xeac46549cd8d9a 0x24fe1bf893e9197 0x10e2326c8550c99)) (q (w 0xb743e480c9040a 0x21560df8371079e 0x132a4ecc7130b39 0x1b0c5e085510802) (w 0xae45a388548803 0x21560df83cf1146 0xed2451c56b17a9 0x159448b8085187a))) (q (q (w 0xc2400988a3154e 0xc7408c88970d52 0x24ac50f80c50366 0x27421dac80b08d2) (w 0x10542fe48a385fe 0xbfc1ed49d18dda 0x279e2388b4e93c3 0x21ea27bc4f710f5)) (q (w 0x1cc443d41dd83ba 0x13e627c887a8e63 0x21ea399c73310f5 0x75c43d41db83b6) (w 0x15362a6887a83af 0x21ea2a5c54b10f5 0x15f443d4485890a 0x15e62bc887a8afb)))))) (q (q (q (q (q (w 0x21ea2bdc57b10f5 0x15fc43d45818b02 0x168e2d1887a8aff 0x21ea2d2c5a510f5) (w 0x123443d448b8916 0x1246248887a891b 0x21ea2d5c5ab10f5 0x13f443d45a98b52)) (q (w 0x13c6278887a89fb 0x21ea279c4f310f5 0x169c43d44eb89d6 0x78e0f1887a8b4f) (w 0x21ea2a2c54510f5 0x15dc43d45478a8e 0x7460e8887a8aef 0x21ea0e7c1cf10f5))) (q (q (w 0x79443d41cb8396 0x7860f0887a83cb 0x21ea2dbc5b710f5 0x16c443d45ad8b5a) (w 0x16ce2d9887a8b63 0x21ea2d7c5af10f5 0x16442aa45b58b6a 0x163e2c8858e8aab)) (q (w 0x16322c5c5910b15 0x1644249458d8b22 0x14162c885048927 0x155a2a9c5910aa5) (w 0x16440f345578b22 0x141e2c8850683cf 0x139a27fc59109fd 0x1e428844e78c4a)))) (q (q (q (w 0x120e24184b08a23 0x1e7a258c6df0ccd 0x13d44b745918dbe 0x1e7e31488a28ccf) (w 0x1cb211dc0770475 0x1b8463d46dd8dba 0x6961b481a48e5b 0x612431c4fb10c5)) (q (w 0x112c02f41858dbe 0x6060c08c1a80bf 0xafa0c4c6f90311 0x1b9430342bf8df2) (w 0x21ee36d8ce68c0f 0x328a23dc6df08f5 0x6cc00a46e38dc6 0x228e1b78130802b))) (q (q (w 0x25be27e81e30b6d 0x1f44a186750d31 0x16dc0cb81e5141f 0x11942284a278b5a) (w 0x1a6a21ec43f087a 0x12942634a298916 0x29160f18126945f 0x1f44d9848d087d)) (q (w 0x10da246c4f50afe 0x1b1a525c41509e2 0x149a295c52b0a5a 0x15ec2d745278a4a) (w 0x1ab419785028af7 0x16be4c483d8865f 0x11424c4c4850b6d 0x1ea43db4a4d8a8a))))) (q (q (q (q (w 0x259637389648f53 0x1f7a435c66f10d5 0x22c43634a4f8f5e 0x129c2a288828d8f) (w 0x1b2461a867a94a3 0x7940e88a0e8cf7 0x73c2bd4a0f8e66 0x92422889b313d6)) (q (w 0x223c30c843f07ee 0x23c437684151496 0x92630e84fd0916 0x1054270824d0919) (w 0x92427e80fd111e 0x9263f5866a81fb 0x99a126c37f07ad 0x18a4514404b8096))) (q (q (w 0x8341698b18891b 0x1386117860f03fe 0x150a2bdc4910b69 0x79403e47b98f72) (w 0x285c34b4a2983a2 0x183407388b29497 0x13c42d64a53845e 0x1bb420a89ea94b3)) (q (w 0x29762be84de94b7 0x2252532c47516d5 0x2552099c133026a 0xf6439489150d6a) (w 0x3a426d413587ae 0x29b62b2887a922b 0x16d2499c6291265 0x25922bfc1d10afe)))) (q (q (q (w 0x11943484a6f8af2 0x76c03e45d98bb2 0x2a063058b5494e7 0x7cc56880190e79) (w 0xf244df880b056a 0xd94183834f078e 0x2a0e1ce83c683e7 0x2d245bb874305ae)) (q (w 0x34dc07f807c9517 0xe5419a40ff81ea 0x2a461038894951b 0x12ec24c849b01a2) (w 0x91446d40d1896a 0x14fc3de4a978c3e 0x2fc25a87450a6e 0x2bcc35585bf0032))) (q (q (w 0x18441f385d7177e 0x19243238a90953f 0x2a8612283409523 0x1102486c2431219) (w 0xf3a555c6290916 0x18bc2374aad8342 0x17b449d818d0586 0xf9c54389e31332)) (q (w 0x2c5a317c40d0b76 0x27cc5064aaf8e66 0x189c47d4ab38de2 0xd740a4807c956b) (w 0x2afe2428404957b 0xf5a46bc73311ad 0x2c82560c2ff0e66 0xe840bf4ac385be))))))) (q (q (q (q (q (q (w 0x2b462b289c89597 0x1ccc56ac1e307b9 0x1594568899c95af 0x97c49682e2933b) (w 0x28ee51d842e925b 0x135c20887ad0491 0x245c38d86a70dea 0x2342cc42498aca)) (q (w 0x204041859e95a3 0x9240428a3a8103 0x198420585fb0c06 0x17ac12d8599044a) (w 0xcd416186a709ae 0x1bd444380eb126e 0x1b6448b86f70e36 0xc11b40838aca))) (q (q (w 0x116c21784c1006a 0x181c5b187490f12 0x1664041875500ea 0x17ac2fd825b0c06) (w 0x135c11282c30816 0x1bdc37a8661066a 0x24dc07580e90d4e 0x1b6444389170e36)) (q (w 0x242a001cb590aca 0x2554425408395f2 0x13427d812c8493 0x1a942f48b1a84b7) (w 0x1306630883888b7 0x1594355845b09ad 0x1306260833889af 0xcb6357832d09b1)))) (q (q (q (w 0xb8c10681ff0e71 0x17a6568859c85c7 0x125c25a8a010c0d 0x13ec44145fb8bd2) (w 0x135c19684c08c0f 0x159436c822f0c1a 0xbac66348398006 0x220e30b869485d7)) (q (w 0x348a443c2ff07a9 0x17a42cc845b08aa 0x14ec0fa85fb096a 0xcb41d883b3092e) (w 0x116e36c85650006 0x135c2f385eb0981 0xcb41d883b314f2 0x234c4aa432d8aca))) (q (q (w 0xe8422d88591096 0x116e41980030756 0x39c388832d09b9 0x2cd4208432d8aca) (w 0x26c440844c18c62 0xe8422d88590bcf 0x180222dc0031066 0x18c626389110d66)) (q (w 0x18c4646862d0cd5 0xcb42f5841d0a0a 0x102c3f88b1b0cc2 0x1d411284950d4e) (w 0x26f426c84dd10de 0x39c3d187990e22 0xecc2b284cf1006 0x116c36c80030762))))) (q (q (q (q (w 0x1ac426b84c0865b 0x221c40f44c18e1e 0x212c1c085eb9072 0x23a440881d50756) (w 0xe8442c845b10de 0x1eaa318c32d0006 0x13042088b1b1082 0x1bd45888b1a8823)) (q (w 0x207c30a899c8983 0x14cc20888cd110e 0x13042b281f50a72 0x75431885fb092e) (w 0x2bac40883310702 0x2164425886f11d2 0xecc1d583a10aca 0xc1436c80030762))) (q (q (w 0x21620fac32d08b6 0x104600183a10bd6 0x130661186c9119d 0x207c109820b10fa) (w 0x116c20888870bd7 0xc1d0885903ea 0x187c12182648823 0x308c44145fb85de)) (q (w 0x207c109820b10fa 0x18c617786750bf6 0x103428183310db9 0x135c40f89c110ca) (w 0x11d417786311072 0x15940d08cc70b3e 0x2164196845b0db2 0x219226bc0030742)))) (q (q (q (w 0x207c3a1885117ea 0x82c102873d10fa 0x204405e80cf0432 0xdfc1c0831d104a) (w 0x212c26b841106c6 0xeac1d0856510b2 0xc1400183b10766 0xe0fa832d08b6)) (q (w 0x7d624f80e909b1 0xd62208c48b0d21 0x13f4503414d829a 0x18c639989e089af) (w 0x266a335cc850f79 0x122c2db46dd8756 0x274241cc4f70e23 0x6a2420c5cf047e))) (q (q (w 0xe1c59e485186e6 0xb543a148838e06 0x1cf460b891785ba 0x24de1b880ed040a) (w 0x73e0f081cf00f9 0x297225fc627097d 0x255627584a50dd2 0xf724cec56b0f41)) (q (w 0x1aac26d49d18236 0x30a4432840d0a06 0x205a4f0c0db0daa 0x300c007855f01e6) (w 0x27d44dc86bf181e 0x904023811f00fa 0x994562826d1092 0x155a2afc3d10c4a)))))) (q (q (q (q (q (w 0x155e07f80b70296 0x1fe420384cb001e 0x9b4020804700fa 0xf4456b868d09fe) (w 0x23b4477855f18d6 0x1a361a186bf0d66 0x155c035844d136d 0xa42035c0ff00fa)) (q (w 0x132c2038c51089a 0x3cc07f839300d6 0x2f3c020800f00fa 0xf4408e89b90246) (w 0x1afc35988ed11de 0x1ae27c833f0686 0x1a3403584ff15ad 0x1ae2af8c6b07a2))) (q (q (w 0x47c131822513c1 0xf4441d810900d6 0x221a035c3d11382 0x1cca035c06b023a) (w 0x2204614886514da 0x1340238879067e 0x20ec084894d04c6 0x77c4a5812681e7)) (q (w 0x1ac0798241198e 0x3ce175811a80d7 0x3fe07c895700f9 0x46e035894d13a1) (w 0x46c120806b01fd 0x1ac13083dc81ff 0x3fc091811b01e6 0x71c176406b81e6)))) (q (q (q (w 0x216a079c23d158a 0x52c33d40ff82ba 0x23641a1890f0d7a 0x3fa08dc0f5008e) (w 0x213c12a811b038a 0x21e44338c6900d6 0x11c02080f3001e 0x1f44e185108237)) (q (w 0x64c176826b0482 0x46c36a88d90246 0x181443080f50c06 0x2414433411d8c16) (w 0x20ac1b8811d01fe 0x1ac4278c6901ea 0x180c08d8a331046 0x3fe305860510c2))) (q (q (w 0x3e41b88aad0245 0x31a416882ed1056 0x208c07f800f1092 0x2184079811b1466) (w 0x180c3058605109e 0xb9442e40ff80d6 0x26642e187348237 0x55c4df411d8a06)) (q (w 0x60a08fc6a119c2 0x1b4c3688719057e 0x55e183839b0df2 0x26da0c1cc6d001d) (w 0x716226846d00ca 0xd4a0e3c47108a1 0xad411ec34d0d52 0x9ae424800e84c3))))) (q (q (q (q (w 0x21ba15ac7cd1715 0x105c30042e582ba 0xfec04d8bba85d7 0x664297409b89f6) (w 0xd365ff88fc8333 0x23221a9c37f0682 0x123c11d43d189d6 0x1ccc51483dc8477)) (q (w 0x1104276841a87f7 0x123e481890488db 0x4c227fc62704d9 0x4c602b8055061a) (w 0x144624b85651171 0x2ad22abc54b08a1 0x1884420455f8b96 0x10e439d82608c03))) (q (q (w 0x1bf41e483c70376 0x2e40648b6d03e6 0x6ee55d8307063a 0x178a02dc05b0239) (w 0x7c440442619846 0x265c661468d9016 0x1aa631284a7161a 0x17b42f882c30469)) (q (w 0xb1415d83c68da3 0x28b412247f98cda 0x24a421c4817844a 0x117422c842e9047) (w 0x1176399848c88b3 0xf5a415c1d11285 0x34c59740998132 0x13f4024812c9083)))) (q (q (q (w 0xf6441583d68093 0x250c1ed482b8e66 0x216e5728ad2909f 0x16d242ec31115ed) (w 0x22fa430c48b09fa 0x3162433c6d90c1a 0x19d416748b98622 0x23d42be84168ceb)) (q (w 0x115c3e2861f0e4e 0x23662ae872c917f 0x23b62e386170bbd 0x49233cc6790e55) (w 0x240a94125801a 0x13fe02684fe82a7 0x38c0c285690321 0xf0c1e0817e91eb))) (q (q (w 0x240e1cf83368787 0x217c39c889d12f9 0x18ce3198b10913b 0x2942482c30106b1) (w 0x13ac263492989ee 0x25a4265494d894a 0x1ce442d49578d92 0x14a40cd858a90b7)) (q (w 0x1eac101873892d3 0x8bc53b8c53081e 0x6cc061897d8db2 0x12a42528106936f) (w 0x13f40f1812c820f 0x6ac1d988f48953 0x32740be813891eb 0x1ef405987750696))))))))) (q (q (q (q (q (q (q (q (w 0x8743bf417d912a 0x14ec06680150426 0x1294282434b8366 0x1dfe1b588a48eeb) (w 0x32fa452c6f91195 0x90c13148cb8de2 0x132c3ba84c49373 0xd3c0c3873a93a3)) (q (w 0x111c13b86fb106e 0x116c4174837860e 0x85c39d445b904e 0x1c6455180ab0a2e) (w 0x11a4498835104ea 0x2ae37c836b060a 0xbaa196c32d1001 0x173c12588b1115e))) (q (q (w 0x49c60581288497 0x27604e84928253 0x29ca175c48b157d 0x13ac3da41cb8396) (w 0x191c1f380d08a2f 0xb0411a45cf8c92 0xa8c14f83ce8583 0x1ed62dd86110bae)) (q (w 0x1fea3e9c2c50fa5 0xf1a3fdc7ff136a 0x6b436a87570fa6 0x25c43fd47ff8382) (w 0x2006644884a8ff7 0x21bc419883f126a 0x12d23fdc7fb1022 0x10344eb45338a66)))) (q (q (q (w 0x1ce425085330ff6 0x6e40df87ff0f9a 0xa8c32386490f6a 0x86410d8207053e) (w 0x16ec30886d50bae 0x1ed65fb8b728943 0xcec33685430796 0x1d043de87e90fae)) (q (w 0x7045b443cb8f9a 0x136a3ffc889079e 0x202424f8633015a 0x18d415282070ffe) (w 0xf941f383cb0c8e 0xb0c4eb84a107d6 0x26642dd840d0bda 0x31ea152c6d50c22))) (q (q (w 0x1d43ffc4db031a 0x1b444048789093e 0x1b5420685ed0586 0x22be24f8632905f) (w 0x1d743ab8739164e 0xb0c4eb882f1112 0x24d636a840d0bda 0xf9415282dd03e2)) (q (w 0x26642dd84a107d6 0x27645cc42a58c22 0x1f5c19d866d0a86 0x1f343a087bd0fd2) (w 0xcc419e875693b3 0x127c39c88091112 0x103436a872d09ba 0xcac457873c867b))))) (q (q (q (q (w 0x7042a183cd0faa 0x1e0c3ab823517ee 0xc44417432b8586 0x150c24f8bf70c66) (w 0x159c19587cb0e72 0xfac152829b067a 0x266416189d9040e 0xf9420685ed13ae)) (q (w 0x18442dd84a107ce 0x2332152c20f0daa 0xb743368543150a 0x1d041e587e90fae) (w 0x63c1e443118f9a 0x1b4420f859f0657 0xcf636a81ad1692 0xf2e23e80850121))) (q (q (w 0x1d5c04082dd0382 0x1e0c3ed833d0aea 0x2d9405786328103 0xcf620f86d1164e) (w 0x15d42ce85990782 0x1d1c3a187e30f0a 0x159e5fb87390cc6 0x159c0d6832b0b39)) (q (w 0x1f2c2a18bf7002e 0xfac10380810ea6 0xc4431a8663054a 0x16ec25083e707ca) (w 0xc4432386d50c22 0x20625083e507ce 0xf340c787471955 0xcf42cc43118b3a)))) (q (q (q (w 0x1d0c3f187850aea 0xc441df81ad0676 0x1f2c39c854317ee 0x7043ab43118cc6) (w 0x107c368432b835a 0xcf60c7839f0b3e 0xcf43ab85750795 0x1e0c3ed832b079a)) (q (w 0x198c10382a10622 0x20414d83eb0b76 0xa9436a861107ca 0x1ed2188c4a107ce) (w 0x1f5c33683cd0a86 0x1f343a087e90656 0xf9c040829b0622 0x167a040c4a107ca))) (q (q (w 0x2fdc23e83118a16 0x1fac544866c8797 0x1ac40fb8a748a17 0x167c287850d083e) (w 0x16ec2b1833d0b3a 0x1b422b1c6d50c22 0x107c3588a7503ee 0xe842ce859f0a1a)) (q (w 0x158c23787130e1e 0x111c2dd850b0f0a 0xf2e36a86110796 0xf2c1e6829b0791) (w 0x8643fd450b8942 0x1bdc38c83bf0782 0x7040df846f0ac2 0x204223850b035a)))))) (q (q (q (q (q (w 0x1b5425082a507ce 0x15845ad4081841e 0x145428785988ac7 0x7dc59382348a1f) (w 0x144c28685988a2b 0x6b419d8caa8a27 0x1bd42a185a10b32 0xcee3e5850f0f9a)) (q (w 0xa5c14a8ae70ff5 0x1f3432386390432 0xfac28a86b10a26 0x107c19d820f0bde) (w 0xf9415280810bda 0x18442dd84a107ce 0x32b43fd450f8daa 0x86414ac297052a))) (q (q (w 0x1f3405786470c72 0xa5e2dd85130946 0x16ec32382950c71 0xc4618885a0852b) (w 0x1ef418881ad1829 0x1ce418580ad052a 0x1e2c14b86b103ee 0xcec28787890f0a)) (q (w 0xa941f583e507ce 0x17b4210841f0bde 0x184425085bb0102 0x2d2462a41f78daa) (w 0x1d5a14ac32b079e 0xa841e68091067a 0x81c11a82950536 0x83c0fb87830656)))) (q (q (q (w 0x17b42f7841f0842 0x16ec30886d50102 0x2c9c5f440818942 0x8cc1998335015a) (w 0xfac4018971107e 0x1f4c1e681bf00e6 0xa9404082d50b76 0x20636a86110942)) (q (w 0x202056c41f0bd9 0x1c4c2ba41f78de6 0x17bc20f850b0b3e 0x301c2508a751332) (w 0x1d1c3f180810372 0x1b540fb82dd05aa 0x58214ac5bb0c22 0x17b431980a90162))) (q (q (w 0xe842ba859f083e 0xa7411a873d126a 0xdd41f288cd040e 0xa5428a87470fc6) (w 0x1d5c04081b9180e 0xb5416e87430f0a 0x1b5425083eb03ee 0x2b2058c5bb0c22)) (q (w 0x18442dd83110796 0x18cc3e640ad8daa 0x5843c180a70152 0x81c14e82351012) (w 0x167c20f8a750bda 0x2c45a4818f030e 0xfac1f285bb015a 0x1b543088c070942))))) (q (q (q (q (w 0xb5404083750372 0x20604089dd03ee 0x29e32386490f99 0x20ca054c3a11101) (w 0x13ac45e40ad8432 0x12cc0ae862e8163 0xd407084da82c3 0x1cb201ac74d0e7a)) (q (w 0x1b5459480350ada 0x1d0a01ac3e5081a 0x137424f873d01d6 0x38620686d518f6) (w 0x1cf419b839f0e85 0x61e357849f09a2 0x61c319832f09b5 0x1b542f6803501c2))) (q (q (w 0x16ec4cc882f081a 0x2d943e040358c22 0x384240818f031a 0x20bc01a842d1906) (w 0x1b544cc840d07ca 0xa7c2eb85bb0c22 0xb6416a821b040e 0xd604085bb0c22)) (q (w 0x192459487ff1905 0x17b42eb842901ae 0x10342dd86d50c22 0x17b416182070102) (w 0x103430886d50b76 0x1034308893b1332 0x23408b40d78436 0xfca046c02f085a)))) (q (q (q (w 0xdfc42540e18f52 0x7de50f884a830f 0x1f1a14ac4a50a2d 0xeba14bc5e9187a) (w 0xdfc412429f86fe 0xcee17c8824854b 0x170c11487af0565 0x8a60788aa70ed6)) (q (w 0xace61e85e90ead 0xcf618683ab1271 0xf721d7c1cf0b69 0x11421e5c1e30e62) (w 0x25c13643cd83d2 0x1a6462280978926 0xfce518882487d7 0x2eac64984a7038d))) (q (q (w 0x1086245896e883f 0x283c210851d0b69 0xf32240c48b09fa 0x128e40884a18a8e) (w 0xf6a285c00d10b1 0x6421bfc2f906fe 0xecc58381850302 0x189460141858ad2)) (q (w 0x199413986388323 0xebe24583ae84e7 0x8f2287c6d510e5 0x8f61d388f3057a) (w 0xb4416c8c230d35 0x144e20689ba874f 0x1294638855f082d 0x47c1b281568a2b))))))) (q (q (q (q (q (q (w 0x115c2be8964823f 0x145e32b85d882af 0x187450745678c2e 0xc3435845698916) (w 0x1c5c11286808adb 0x22e45a245d99492 0x6445c80d88bdb 0x2ac415c89a28c73)) (q (w 0x42e086810b0032 0x19963078ad91681 0x1ce43a3801914d5 0x21f2340c7ab0f62) (w 0x25242ab46f7897a 0x188c1fc89291936 0x155e364886510ee 0x12dc56385371199))) (q (q (w 0xf7229bc0c715da 0xae429b881103ba 0x17cc071866505a2 0x1704629888b1166) (w 0x219c39986ab0b86 0x1b64437800d10b2 0x14de306822f1006 0x28840c383ff1471)) (q (w 0x216427288251846 0xe8406d84e10aee 0x212c44588b3036e 0x1bdc117860d18b6) (w 0x220427584a51006 0x21dc20e841912aa 0x14de37b85370aae 0x42c5e580751305)))) (q (q (q (w 0x21da085c2b901c6 0x178428386b909ca 0x2fc41f08a210fda 0xcc2708c230216) (w 0xae4340840f083a 0x16e42e1840b0cca 0x17cc44580db01c6 0x1b6462988b310ce)) (q (w 0x14dc37b822f0c1a 0x1062085c80314a6 0x129437488c91756 0xc8c419453789de) (w 0x199625e8557825e 0x22b2340c3e10bc1 0x188c34c886f08ea 0x331c43286770c0e))) (q (q (w 0x21dc1ee802b0342 0x161c28e85831286 0x1cbc1f8855d0a4a 0xfc637b810b185a) (w 0x149629d86810969 0x21dc01587a510c9 0xfc4292886f0a6e 0x20444258c5b1102)) (q (w 0x20cc42c838b06fa 0x36c25e810b025e 0x16e4306822f1166 0x199437b88670d56) (w 0x178c53d8a1087e3 0x21943d2862310de 0x1d9c077802b1846 0x22e400c87390e8a))))) (q (q (q (q (w 0x4241f888970416 0x16e411786d90216 0x17042e186ab0d5a 0x212a292c6f710ce) (w 0x75466385f50502 0x19c5e08b3e8a6f 0x21bc0b1881112c2 0x212c2ae81b709de)) (q (w 0x316c38a83b110ee 0x1cbc44080030ac6 0xac4155853707b6 0x216433282f9062e) (w 0x22cc0c586d90216 0x222c43386a5045e 0x196429283630c1a 0xfc217cc8250dee))) (q (q (w 0x167a17cc2f90416 0x192c00b43f19952 0x166422f8460802f 0xefc00b84430aea) (w 0x9f401b842307e2 0x1e343f387490ea2 0x1d6c03a87550fbe 0xfc4527840e802f)) (q (w 0x70401bc0890062 0x1bcc56c825f002e 0xdc561401785b2 0x3bc0008222806f) (w 0x1d6c03a876b0f02 0x88a000c22f006e 0xf041958ad90efa 0xe741d0822f0002)))) (q (q (q (w 0xc7445c873c8003 0xf0c1df8ad91516 0xef412f42238db2 0x103c0518423112e) (w 0x1dac3d883f101de 0xdc3ad87470fbe 0x8bc30686d90446 0xde1ce83a10316)) (q (w 0x42401b80170001 0x1b642f984bd0216 0x1ab411788b30316 0xe8443385c10b86) (w 0x222c17c839d072a 0x2143a140018c1a 0x5e56c825f0e7a 0xb7c1e0875517b9))) (q (q (w 0xac07484d5002e 0x170c17c839d0002 0x219c2f9888b0316 0x8bc30686d91166) (w 0xde306888a8003 0x17ca042c6e91101 0x2a401b40a3881a 0x207201bc00108ae)) (q (w 0x122c21086230a62 0x125c051886509fa 0xdc1d340a98e66 0x2a4012885904be) (w 0x1db4311886f087e 0x13f424584bd10fa 0x1b6443b80a310ca 0x4085822f0c1a)))))) (q (q (q (q (q (w 0x188c34d40378836 0x8442f640a38916 0x2092054c305112e 0x107a074c1e3155e) (w 0x30741fc87ed0caa 0x15f438a88808447 0x219c0db86a50aba 0x401b84f30db2)) (q (w 0x80405440378216 0x42e52488808153 0x21620dbc73110b1 0x9f643784f9148a) (w 0xf2c27e82d113f5 0x78c43b8a8710ca 0x36c13e855d0c1a 0x1c9c2be86d90672))) (q (q (w 0x1984515822f036e 0x28ac42c830d006e 0x9f61178a491102 0x1c9c2be83191005) (w 0x198413e8881036e 0xce45248a2b006e 0x6de18686d9045e 0x18aa085c22f0215)) (q (w 0x21bc34b83f50cae 0x14c429d84750d32 0x16742cf894308a2 0x210c2ae85890dfe) (w 0x21dc5c9872f0e4e 0x42c40180e70366 0xce401b866104aa 0x1b640db830d045e)))) (q (q (q (w 0x2ac213eca2b10b2 0x2bea016c02d1392 0x24b41aa42df9456 0x18d423f81370066) (w 0x1efc3b784470df6 0x1d543ab846f0f26 0x167c648802d00ea 0xb611783a9061a)) (q (w 0x1d5c12f879305c5 0xb40de810f00ea 0x314c16f87270aba 0x257c51580370cc2) (w 0x22ac1d483391492 0x183411781b7061a 0x2204401827d0db2 0x17a2016c22f1492))) (q (q (w 0x1da43ad87dd0aea 0x2a6425b88710ed6 0x13ec11140759316 0xac437887d10ca) (w 0xdb410988250152 0xb4084822f0416 0x21f2015c6d9036e 0x2654412820f1662)) (q (w 0x20cc42c886f11a6 0xb6c58742239456 0x8340ff873d002e 0xac11140178752) (w 0x1c9c2ae80168057 0xc7c1c488250e5e 0x22e408580370cc2 0x424015853b00ea))))) (q (q (q (q (w 0x22ac1d481b7005a 0x257c524830d0672 0x20cc36c822f0c1a 0x28ac42c802b1082) (w 0xae5158858802f 0x82c412872f1639 0x20440ea89b11066 0xb408580170056)) (q (w 0x1804021800e802f 0x1bb433384150c42 0xb615488248057 0x23ca021c18f0a81) (w 0x209203ac2c3058a 0x73451e410b8502 0xeac05541b780f6 0x2b1c00e817c8157))) (q (q (w 0x33435386f50972 0x5f6001834a803b 0x1d0a05dc0bb139d 0xb6c169873d0a02) (w 0x183c0ff820d18c6 0x88e117803309c2 0x1e8c389818f076d 0x1ab418685f1081e)) (q (w 0xb143ce87ab001a 0x268c16d89ae84fb 0xb1413e833901c6 0x8bc629820d0e72) (w 0x39c20740e383fe 0x38c34f83330be2 0x8340ff87390f56 0xdc111822f18a6)))) (q (q (q (w 0x1b64117860d18a6 0x88e1c4882481c7 0x209213ec3871049 0x196c412428185ea) (w 0xb1632988248553 0xe42169c2930725 0xac441242db8526 0xaae15588248563)) (q (w 0x2092032c0651049 0xabc412406980d2 0xab61568824855f 0x2092147c293051d) (w 0xa1441242df85e2 0x19e0338824850b 0x2092171c6551049 0xa1c41242a7854e))) (q (q (w 0xa261448824850f 0x2092036c29300d9 0x9fc41242e985d2 0xa0e141882484ff) (w 0x209202ec05d1049 0x28cc412406180c2 0xbd6497882485e3 0x209217cc9d51049)) (q (w 0x280c412432b940a 0xce650b88248667 0x20921a5c29313b5 0x282c41242e785ce) (w 0xe1e521882486ab 0x209217bc2f71049 0x28e44124389947e 0xe4e59288248723)))))))) (q (q (q (q (q (q (q (w 0xc021d3cb171049 0x22a441243018526 0xede50a88248753 0x20921dec9a11049) (w 0x312c41243bf9886 0xf0e3ec88248783 0x20921e5c6cf1049 0xc4c41243f5923a)) (q (w 0x108e65e88248627 0x2092221c2931941 0xa4c48544478f1e 0x11be695882488c3) (w 0x5da0acc1591049 0xdec41241778526 0xbee17d882486f7 0x20920fdc1fb1049))) (q (q (w 0x299c412447f89ce 0x12f64ff88248973 0x2092179c2f31049 0xc3c41244e18bfe) (w 0x139e149865e861f 0x209214fc29f1049 0x20b441245259202 0x150648f88248a6f)) (q (w 0x20922b1c9071049 0x244c41245879396 0x17a64e688248b87 0x20922f6c93f1049) (w 0x934412425784ae 0x17ce4418824849b 0x20a2faca4b1049 0xa4c5f240838526)))) (q (q (q (w 0x7160e288248bff 0x241208dc11b1049 0xd4c41242938526 0x61e0c3882486a7) (w 0x2092303cc4f1049 0x2654412437f86fe 0xf061e085da8c43 0x12da315cc3104ad)) (q (w 0x8a2325c49b017e 0xa1c3214229960e 0x22c5d042878ba2 0x16ec1e383c91752) (w 0xab22e8c4690c0a 0x1c92329c00b0522 0x200a32ac07d0b02 0x12242a943b98772))) (q (q (w 0x3ae07589028913 0x20fa32ccc231841 0x1064450465b860a 0x16c43598a29117a) (w 0x13ac2a28577145e 0x2fec1fd465f8e66 0xd9a332c2ff0c4a 0x8544be4367890a)) (q (w 0x1a0633788d68ccf 0xb9a34fc2ff0689 0x8044d142e7933e 0x108639984208d4f) (w 0x1fd2024c04900f9 0x1bf41a746cf8df6 0x1cc11e82bd026e 0x11a41ca8335046e))))) (q (q (q (q (w 0x12142fa4073860e 0x9144538878826f 0xb7c27f42378c3e 0xaf62528950847b) (w 0x7ce37c839b03e5 0x194158411f823e 0x52403e83910b86 0xd6c1ae810b029e)) (q (w 0x225c117863880cb 0x94433b8a248293 0x12943d98cbf02a2 0x1c3448c848f06c2) (w 0x2adc55d8822829f 0xd6a0a8c2110402 0x1b2422282850e0a 0x28a41bf434f854a))) (q (q (w 0x325c425437f8e66 0x20421c8c80310ee 0x1dc08341dd83ba 0x34c54c405380a6) (w 0x19c5b7846e820f 0x91c13f8a188737 0x49c023894a848f 0x2042093c1cf025a)) (q (w 0x253c28a412d8a9a 0x179430d85c70c12 0x123e4fb838c88df 0x131a27fc2310871) (w 0x75c408451598e2 0x1826035883e83af 0x1bb420a80230879 0x13d4026862911e2)))) (q (q (q (w 0x186e001881a887b 0x2a7a31cca6f1101 0x250c56b45cf8b9e 0x12942768baa8dd3) (w 0x1bde2068ace8de7 0x21da25cc4b90c55 0x42c303462b8006 0x1c6a37ec27d0df7)) (q (w 0x30f433486a50fa6 0x1ccc42c41c38386 0x12860aa84a08d4b 0x40e187131099) (w 0x18ac41f4001830a 0x70e001883e830b 0x146a315c20b103d 0x78c1ef451b818e))) (q (q (w 0x1c1610d8a9087bf 0x2962386c6ed082d 0xa0c321470f8aee 0x190e1dc88588507) (w 0x31438cc12d1299 0x42c51483d88e37 0x1d3638d831c8e8f 0x254a23dc3ab08f5)) (q (w 0xa523a8c6c90a96 0x1be42ec42958db2 0x20aa2ecc6bf0d8a 0x1204228475386fa) (w 0x21ac2e386cb0ab6 0x27c2240c7330916 0x10fc2db804f14b6 0x1ccc20a84f101fa)))))) (q (q (q (q (q (w 0x2042027c48b0ad2 0x262c43b40fd9246 0x129429580b68eab 0xb8c665452b8202) (w 0x1da6538881085c7 0x10ea219c4330d29 0x15dc2da446d88da 0x5ec408457789e2)) (q (w 0x1dbe61888108edb 0x129c27c8545098d 0x27604e86908efb 0x1cf413b83151525) (w 0x53a18ac743119a 0x123a0a7c7030dd6 0xf7a247c3630416 0x22021efc2ff0e66))) (q (q (w 0x21c448457d8afa 0x17c36287508e07 0xfe4311894908a2 0x1d46364892909ee) (w 0x2c9a3c0c60b085d 0x212219ac3350436 0x105a3c5c2810c3e 0x20420abc8c302ae)) (q (w 0x41448b478d84fa 0x1e4e43a82ac8f1f 0xce40a384890075 0x19c5b7817100fa) (w 0x1b4c54e403b979a 0x125c40684da8913 0x25c40f6823702b2 0x7b640184690652)))) (q (q (q (w 0x20fc1ca85d100e5 0x1dc43c8878903da 0x341048027000e 0x9aa039c81f06ca) (w 0x7c4546883f106a 0x21f439a862503de 0x207c039c28100e6 0x34401816d126e)) (q (w 0x3b41838bb91022 0x11a44df871d0182 0x21bc1b2815d1102 0x3cc4e1826a83db) (w 0x1c94341868b0c56 0x200c2ae86eb144a 0x212c48d8881001a 0x11ac3c78a82846f))) (q (q (w 0x8dc41f804306cb 0xdc410b815d0182 0x5ea11bc1ed10de 0x3c5e680670076) (w 0x220448d85f305ea 0x3a01dc3f504fa 0x159443b81d30736 0x9f41fa803b024a)) (q (w 0x200c5dc8811046e 0x7b4425886f001a 0x3040b6417b9066 0x5b64258ba501da) (w 0x20c20f6c27d0735 0x21dc0e1827d01ea 0x4940f6800f03a6 0x2ee440883f50076))))) (q (q (q (q (w 0xee437800d1006 0x1c7440f80731101 0x26fc24480ed0182 0x212c5d2816d060e) (w 0x11a45dc88110076 0x34401817b1066 0x33e44b8407390de 0x2d241b240f58dd6)) (q (w 0x3d441f416d86e2 0x574060888102da 0x200c0398371042e 0x5ec4378833001a) (w 0x85c060810480e7 0x1ca40e6812a81eb 0x1b24226805e820b 0x31c0d9816880bf))) (q (q (w 0xd0404c83428257 0x5a402b81328133 0xcac509415d82ca 0x1ad4200416585e6) (w 0x9e437d807c82f7 0x19c0bc85370326 0xfd41dc84b9001e 0x64e144802c82f3)) (q (w 0x12e4007817b02c9 0xd8c1dc816587ea 0xdcc40883bb1212 0x19c30341c386e2) (w 0xdec223813f001e 0xd8c226844f0512 0xdcc408837107ea 0x1f20e6c3bb1212)))) (q (q (q (w 0x114409f80690dfa 0x74e61882f905f6 0x74c5f5803b0941 0xdcc408837106c6) (w 0x7340e183bb1212 0x15ac10987028077 0x2db415c82190232 0xec1e781b1018a)) (q (w 0x26720e1c87d0362 0xc6c16e82d5060a 0xec1e78b6d063a 0x5920e6c1b1018a) (w 0x34437884b04fa 0x6fc35081659022 0xbd40e541d39102 0x3c29b817b0397))) (q (q (w 0x212c13e83f50972 0x3443781d30a9a 0x22040f981c31022 0x219408e88be82f7) (w 0x291c499865483a7 0x3c40e984f70916 0x1fc043811708ae 0x250421c86eb079e)) (q (w 0xe541cb8235107e 0x1ce40dd87670f06 0x2aec0a88cb70412 0xec18e80c90172) (w 0x5ec0e188110a9a 0x3c6183800d10de 0x95c00781cb0a6d 0x212c13e83f5061e))))))) (q (q (q (q (q (w 0x21bc2a680f10dde 0x5ec0e18811001a 0x143c37f867881e3 0x1b3c22987f908a2) (w 0x157426a84d10a86 0x27241f88311022e 0x2ebc375808f010e 0x10e43ea87dd0fd6)) (q (w 0xe541048027107e 0x340b280ed060e 0xf2415c880b0e16 0x1f2406481bf079e) (w 0x1caa08bc4690076 0x272403e855d0cee 0x20fc21c86eb00fe 0xae407683950412))) (q (q (w 0x3240df83cf0792 0xc3a0ddc03b0f92 0xf40dd884b04fa 0x45c25385490e02) (w 0x2044006886f01e2 0xf643e817b0386 0xf601e821910f9 0x2202078c5791101)) (q (w 0x12e40074117943a 0x5ee1fa827d0a6e 0x6ee408880f0399 0x55c0a782550e69) (w 0x20fc3a880130612 0xc7408c884b0dde 0x202c50f88510f92 0x6c440788810376)))) (q (q (q (w 0x42401d8811018a 0x21bc01e86c90ba6 0xf844ab4013801a 0x255443b840d0856) (w 0x27e4009854d1846 0x1d4420c88650066 0x53e006886f007a 0x9f40bd81db02f1)) (q (w 0x34437854d0212 0x53c064805a82f3 0x1d3444088770626 0x212c18389bf03e6) (w 0x174c3a8886502f2 0x4c006886f0d92 0x16e01d803d1016 0x21c43283e10f01))) (q (q (w 0xc4c0fd847f011e 0x3b40a8881f1122 0xae4006886f0d92 0x6fc1e7803d0792) (w 0x5540b2805b0076 0x11b43ba405b8026 0x1412043c4cb098a 0xfe466188e5146a)) (q (w 0x167c6468475010e 0x14040c78997004a 0x5b441f87a108de 0xf2440582170c4a) (w 0xb5442586ef103e 0xc6c44082d905ba 0xec0df8855079e 0x21bc01e86c90212))))) (q (w 0x16c0098155001a 0x266c1cf84fe810f 0x136c16186af0d1a 0x182c01d86f716be) (w 0x1d444328469042e 0x34437803d010e 0x8f80b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1416257950665934526023530569576915456338657304),(1,69825498636343),(3,222653386473476),(6,5704785945),(9,85766269476889),(10,30226724546072329909936153),(11,56628808704041),(14,21103989392321687633595847057074257945),(17,609132695986992818824632541237),(19,218259836542994),(21,7933059328927998353510),(22,846773498378551340),(26,255046176679795873351557554192),(27,60480052191273),(29,4362575925),(30,125348688076825),(33,52230493741087),(36,7416374831937936892000),(37,8560194570494699421841),(39,4706086069572359507212711395901536),(41,527426234952074045781106040964),(44,70126147164364328549130372),(45,35737685032985),(46,79724056453164),(47,1044961022799683789),(48,86321394720812),(49,7822257244754672328745),(50,75566571435896659952951340),(51,86321126219820),(52,112710479093804),(53,106115154387097),(54,918820095353978925),(57,116560312934465),(58,61026586763311),(64,3800484196077745479725),(65,125898443956269),(66,16577650814),(67,53330676457497),(70,3837251568588969656337),(71,2089303611901557868532764290236432),(73,27204004159657835187290116),(74,127554691580049),(75,70125409195515589684437089),(76,1153056757490614455),(77,64382716377393483383636101),(78,77380034168492422027870305),(81,9445795941158921568352),(83,1769974583719051309),(84,292179843390328475367910981656),(85,38386973706857394091696156),(86,12080422957),(88,9076798001594171441248),(89,382836206641291283),(90,117658147291287),(93,382836206574133256),(96,46733271146515),(97,184665178854596613),(101,414377899861417989),(104,262473817100029644982165282845),(107,31133566489232894897692717),(108,25388696716618210033680388),(110,8117522257818525302825),(112,32040223973972566092587012),(113,3800412115392084123673),(116,869294244153262124),(117,4353823450300854714399),(119,688330328327437770552456183826),(120,122610244370528),(121,1044935730206630041),(122,1787975785337233453),(123,9076770979995400216723),(126,120409476784156),(127,7379521881134630510695),(130,65289927228433716745543816),(131,436899197338689565),(133,102816082649132),(139,1126035162745782367),(141,824254950418743340),(142,255041944922787769951751127044),(143,69823350923317),(146,1026937271796539457),(147,7969817694243189366880),(148,7969894252137246015620),(149,29319845709403275665809420),(150,121510329843740),(151,16442490932),(152,314455510542565648039336452109),(153,32039338390617948640468996),(154,9445602263834016784553),(155,77380034168477575533035564),(157,100059920719931),(158,110513200898206),(160,1004385737951076422),(164,19608202234008747764003487757262618648),(166,986391685037899935),(169,981886983952621701),(171,9408965503406217936992),(172,110512261242924),(173,127558718431433),(174,17614137114018693305244949292924510228),(176,2393581855892634958362446972592188),(177,1967616586453097127411857257381917),(183,19647000130797662296588317),(186,12079964201),(187,131403116503085),(190,38386973823950984403197977),(191,292768064666525749),(192,572022027553349663),(193,9076622334267246190724),(194,117659959025761),(195,106115556130860),(196,4686004452467564494879),(200,135805525598377),(201,8670816494189584416812),(204,75566055071195379098968215),(209,247715023881969684),(210,35738087579677),(211,436900846605951005),(212,270246217769000985),(215,184663529318694929),(218,116561655931021),(219,7969961819876625735833),(226,61964717110181085689552940),(227,130307833176282),(231,95668317397088),(232,106113677910112),(235,88520954478620),(238,106113677393948),(239,972883633726759057),(240,88520954880096),(241,106113677860960),(242,106113677795424),(243,5940563246247708852321),(244,121509792972828),(245,135252212441241),(250,531476438915145747),(251,102258138390553),(252,619044375517414482605505691751),(253,1031441426146467884),(254,1017916331868364963),(272,454916894383251476),(273,106115557138476),(275,292180146544197145004463169561),(276,1315885541293723943020716007796632373193490436),(284,8191322758109136601190),(285,905316444572622988),(286,8449514115398290841644),(287,92919941062758),(289,96218610196582),(290,100616656707686),(291,1031424931727171628),(292,134153372082234),(293,1071974371340607590),(294,1153027620029726764),(295,100067035119783),(296,783718705347706983),(297,29319587252308867337625620),(301,959377232891216025),(304,127558718357548),(308,1130537662258159803),(309,8560081976655254593682),(312,102266795630643),(313,36876222476907902646214701),(314,4685752250888431706147),(317,8117522257819062239384),(319,96218744381484),(320,11879653420),(321,75566645439072129009442860),(322,102815814148140),(323,9224444023324233981996),(324,129205167022124),(326,129205166981283),(327,1053937981793255469),(329,8633923006041561448493),(330,64987622018051469314842679),(331,21103969179243074370800930443191975966),(335,1103488024128643116),(338,106115557187628),(339,130304812867628),(340,15906480172),(341,1062952877965000748),(342,1062946280492335148),(343,8707709976289286914092),(344,1062952877964754988),(345,970583378696047932070993559582),(346,38085074460002242498494494),(347,12913288357932669026327),(350,968391031363125350),(351,4686004452467564494895),(352,10846969271807239315490),(354,15906725932),(355,250093812170479058623748546581),(356,125357748953229),(361,851282596235280429),(365,864795044787486765),(367,106114751733804),(368,12080422953),(369,8671001163217266319404),(370,116556755902524),(371,7121285486197787639852),(372,11879702572),(373,954878033189175392),(374,11879653534),(376,125905423892524),(378,1126003273486426156),(379,106114751643692),(384,128654337433645),(392,53332421509152),(393,134155787354156),(394,1360467971391342600104274465262375585578090500),(396,117651435364375),(397,292766414929240089),(400,3726625148993857298457),(403,70124191552762045258735762),(406,7895891080516546781208),(407,3800421132487614685207),(409,129205234262060),(410,118781315663636362785300518),(412,11879563308),(413,12953460780),(414,571990141984759850),(418,6752301057427690954772),(421,131403116462125),(422,9113538351959083630744),(423,71335072925421716334993452),(425,7121285486198660464684),(426,8154384221869138329644),(427,4686022466316049661978),(435,9445777926760680521824),(447,869297544097431596),(449,12550840364),(450,900779306015039573),(451,842273746974957612),(452,869298093518225452),(454,106115556016156),(455,1026930673451851861),(456,963872585039724599),(457,117110539198508),(460,2576118577265461549768844085764100),(467,1153027619626942508),(468,1099005867797004332),(471,77379443782593026330927200),(474,38386973729378141007487001),(475,1126003273486327852),(476,14228324417),(478,8671001142324062609452),(479,8043627189635743055916),(480,9003056068993060913196),(481,15906586668),(485,12953493548),(486,1053963823470084124),(488,9076766475296261193824),(495,869298093518168160),(501,77380034150460429453041761),(505,1044961022799421484),(509,106114684665952),(516,1026937276964839561),(520,9445804952208547586144),(522,118210990497894),(524,13423403111),(525,14362927207),(527,8744810659159710802121),(528,990902431893364832),(529,1044961021927202860),(530,3136212235147154759699),(531,2109551354649899800941963736416260),(537,71939794175218854493814921),(540,148568824678609120487421378564),(542,64987179260187996836380725),(545,105557210341421),(546,1099008066820014243),(548,222658218901580),(556,490949539156008968),(557,7896026217644439642164),(558,8707768532430694457440),(560,98960409075757),(563,1153052361323290800),(564,974901),(565,29318849441100411766554642),(566,70125556787483128968052839),(567,9224403478279714316390),(573,65289927305007551975219255),(575,125907236102188),(576,574473396648049796948838629472),(577,1153052361860161737),(578,14027432032),(579,3984965149814424313933),(581,14027399264),(582,9445795925764081000544),(583,7121294439514395549737),(584,14026940512),(585,941364485729419361),(590,4990007617582793217391283436707893),(593,128657692295196),(596,905329638242320480),(598,572011034249224245),(599,986375739904565395),(600,69825297080375),(606,6936818041063719665708),(607,1031445275242733737),(608,125908376404012),(609,797228950245154824),(610,120960776315076),(614,382835107532316680),(619,905316444572688480),(624,9445764404414980104236),(627,130307430506541),(628,999917328065290387),(629,119311441764448),(632,119311441666144),(633,119311441272928),(635,119311307448416),(636,119311307055200),(638,119310501748832),(641,463924643527991334),(642,977398780306587745),(643,977397680794959969),(645,12885598233),(647,60480052568134),(648,4990047234985534171455083749498965),(649,31435871776156540220022801),(650,9003002018649834012804),(651,77380255538428507475165389),(652,8449581673792694001800),(653,409874299294556185),(658,8449509609049883983916),(659,1108019663920160987),(661,609140252142318315476933337235),(665,436899197338927172),(666,572010485097168925),(672,9445804952204318916652),(674,121510733455456),(675,121510732996704),(677,121510330736736),(678,121510330343520),(679,125905893925000),(681,995415378645057633),(682,121510263226465),(683,12617285684),(684,995415378645057565),(685,1099004218328064201),(687,1031441426146468003),(689,1031441426145919020),(691,77380255538426858006224998),(692,905329638778912864),(694,4501537032622733484087),(696,7969957310228610564232),(699,77379333097628834548940896),(701,9445732883614561083488),(702,122609975935072),(703,77379222417164391754752096),(704,140202699120736),(707,1153027619627016236),(709,1004422578033639521),(710,1144036915529629793),(711,1144036915261194337),(712,69826370822199),(714,1130529415317070011),(721,122610379268192),(722,122610378874976),(723,122610110439520),(724,141302076940384),(725,121510061940832),(726,9445732885817342951520),(727,140750441906329),(728,9445732885817342558304),(729,9445732885816805687392),(730,9445732883617782431840),(731,9445723876418527690848),(737,97318121750572),(738,103915995889692),(739,15369789542),(742,129205166456876),(743,3726656680789191008285),(746,1044931881914916873),(748,522470543092505875709088456759),(750,1062975419295539302),(753,129757943210180),(754,1031433178601300070),(755,12953493532),(756,117110941851692),(757,117109263482933),(758,1153027620029538348),(762,9445804952206936621100),(763,9076870068534930620518),(764,9076870068531105128550),(765,106114617516134),(766,9076843043636752203878),(767,98960140623917),(768,968384432145981542),(772,106114214731830),(775,3800358068347996520473),(779,15638241382),(780,69218936178212807294337126),(781,7895963138110584709160),(782,15638012006),(783,15637749862),(784,134153372082220),(789,11274723373),(791,311996557048981154459615404105),(792,869298093518225504),(793,531485786106380338),(795,1099008066820055142),(796,9445858986051112845408),(799,130307900014779),(801,14228652184),(805,50583239368723),(806,32947139699608022898016274),(809,584378427566128470180385300524),(812,8560320693277451386924),(813,12214247475),(814,8052418699641302172941567645597700),(815,66196621683229327168446560),(818,1031430429822230624),(819,31133566484728744641896473),(821,262470491963635310554046103580),(823,16040943718),(825,314472437127551907311691227158),(826,792729753094504550),(829,1044961022799724757),(830,1144045712696524903),(832,71335294371918992561193056),(835,109962437927015),(836,3579060210200169652249),(838,148569127168372489870674960388),(846,3800452665382795550758),(847,7121267464099273580564),(849,14362271847),(850,17247764544),(851,136189424285786840186908442628),(852,1062975420436734121),(867,9224471039422762508390),(872,5963320608758734235036160794886178),(878,4685864840329091760153),(881,31132127499067310207008772),(883,17114783846),(884,106113476534368),(886,16577650790),(889,125908511531209),(891,35667149065317487514796054),(898,490947890760753170),(902,135803109433446),(903,77379370009135229238321248),(904,9445723876418057928800),(908,1098996520873361436),(909,73752408055763575509295125),(911,8227819881105265115198),(915,140754603065566),(916,106114751733918),(918,463922444504809545),(920,141304358510688),(921,17248559200),(923,213862125879372),(924,216056316706820),(925,27202085455049552476389380),(926,218255339962372),(927,220454363217924),(928,220459195646028),(929,217706389553168),(930,224852409729028),(931,77378373745328264827371564),(935,3350793),(936,125908377215072),(937,106115422920800),(938,117653918883860),(939,215507366297616),(940,544517586435451098012144985773925164531730),(941,220455168622608),(942,262472608100382515613655293997),(943,14610109570293113913372),(944,1787962040972025876),(945,210474893881758723571110305796),(946,4686004453566807679023),(948,117110941851676),(950,990895282853085212),(951,120409141239836),(955,2393470426779775550215495604109316),(956,8560050433311826772021),(958,1098998719897084000),(959,32439150157844),(962,3252519),(963,9445804936813304217769),(965,761192458591453228),(966,103916398542876),(967,19647000144310660067639300),(969,71333338764831304618663980),(970,572022030372397118),(972,3579060193707361017881),(973,436889297707253777),(975,905329639316308121),(978,1062975421309165769),(979,4686022498754461663263),(982,3252551),(987,217710416576588),(988,3911128627875431415836),(989,1062977069368344687),(993,1540148),(994,17114718310),(998,216061149134924),(999,14905428604010761609250),(1000,1482813),(1001,4353900032388126728239),(1008,120409141239955),(1014,1062975421309165764),(1015,1416263397510015110796392331549878651709440004),(1019,314472435504040252848118005781),(1024,837705268845797424),(1026,1062975419631083653),(1027,1099008066819792998),(1029,32988905807891),(1035,55314591999032214910992485),(1036,9224471039423098298470),(1040,97318120980524),(1045,12953550944),(1051,2170366398229054377863614130438148),(1052,9445723874768790487136),(1053,12282306662),(1054,609140252437497739804618801284),(1058,1098999269787607193),(1059,15301189673),(1062,463904850171043881),(1063,1153027620096704670),(1065,8191327264457341788313),(1067,25691629228870808035860489),(1069,21103887893607287786381126137806979076),(1070,4501537032622934777875),(1071,50583239565331),(1072,9445732875368223940704),(1073,8449568162991865798759),(1076,486445941139456005),(1077,9445791439210440949862),(1078,824255500174557286),(1082,100067035111527),(1085,6752080344761529720905),(1087,125909249728713),(1090,2150175606767665130307527192584208),(1091,106115489931424),(1094,7969961829224621981798),(1095,1031442525658071142),(1096,1807988108998335512592),(1097,97311141642300),(1098,3911115109376611991556),(1099,32989040254996),(1100,125908377215078),(1101,1153051262348238993),(1102,1769965236796170274),(1103,436884901942714397),(1104,134701919838310),(1105,314455510505631621996639027204),(1106,74357498213433237096063031),(1109,463904850171019305),(1112,16577388646),(1114,218256615301124),(1115,100615582777446),(1116,531454995149791251),(1117,1098999269854716051),(1120,9076798002144061595798),(1122,572010485164728352),(1123,436900846606229533),(1125,75566866768464819942514851),(1126,3911115109377417396240),(1127,134156258156646),(1128,9445804950007913652393),(1129,16443154516),(1130,7859218299540953260168),(1131,8781713156154108223584),(1132,1004359347591594057),(1133,1108014716520022118),(1134,436895897662758932),(1135,8449514106052442112136),(1136,47834460618772),(1137,124809067012292),(1138,1098999270056067285),(1139,102258675392541),(1140,436896998315434013),(1141,8560158545546373832840),(1142,134155788124262),(1143,100617059377302),(1145,34088551882790),(1146,572010482681241625),(1147,8781695138458540515430),(1148,8560081979954259320968),(1149,1044961022799683785),(1150,135802304028826),(1151,846779546565091487),(1158,1044931332159897702),(1159,824251651145777296),(1160,124809335472341),(1162,4353823459647710224403),(1164,94019519832167),(1165,16845856894),(1168,100617059221606),(1170,1062977070777671843),(1171,490950639540117548),(1173,436878302859436054),(1176,69822948237334),(1180,4685752250888431747114),(1182,531476438915391510),(1185,12953460894),(1186,572004985391734809),(1187,8707921674611717644457),(1188,1099007517265797316),(1190,1098999269787607136),(1191,1044961022799683717),(1196,1071965574308085862),(1197,328785314464317460),(1198,128655344099495),(1199,531457195314110505),(1201,6235571501899622834201),(1203,490950639540076588),(1204,122609909063777),(1205,382851052867067929),(1206,100616656199781),(1208,12282175574),(1209,1130533264211648681),(1210,328785314934104084),(1211,3578997142212260896793),(1212,571992890361061405),(1213,3726679198787327926301),(1215,486445941273698372),(1216,50583374045252),(1218,16510279703),(1219,3579051196402905620505),(1220,9445723876418326364256),(1221,50583374045204),(1222,436884902009765917),(1223,2988714853098133372944),(1224,1648386740300103743),(1225,134156191047849),(1228,463926292795432998),(1229,391847256133091353),(1231,869295344202227814),(1233,16624427273292065200537604),(1234,15369470133),(1235,67626139820052),(1236,3800475185030400983044),(1237,454911396825079828),(1238,16845824166),(1241,905319193217540233),(1242,1745077),(1243,2089338282383681990406944527196185),(1244,792729753027149926),(1246,30240126844950),(1248,110512731136153),(1250,270245118056046617),(1251,414377898989232157),(1252,53332622581777),(1256,73752592523261496807063649),(1257,213857293451268),(1259,531478088451285062),(1262,436884902143959069),(1263,140750441750688),(1265,531472590490353686),(1266,103915996004396),(1267,127558718562509),(1268,8560284664479895593158),(1269,9076793500193768792262),(1270,1076430138118160446),(1271,131407546130650),(1273,135252212572329),(1275,382838957366747165),(1276,13422633001),(1278,65288156192370655362474034),(1284,8191327264457341984921),(1286,118209782333584),(1293,382838957232504857),(1295,32439150026777),(1297,4353823444802960932889),(1299,633895425929192633554361434208),(1300,106114550341728),(1307,134702792401050),(1312,531472589483319315),(1315,138003475005653),(1316,69822948237350),(1318,1053963823135424608),(1322,653663775507530689626870317060),(1323,38385571736285695195611140),(1327,46733808017427),(1328,756640475553046560),(1329,3947882487940049682474),(1330,122609573044256),(1332,436862909092601864),(1333,436871705521192977),(1334,6752080344761731047497),(1341,1837526928593756245),(1342,17248010336),(1343,436895898602283033),(1344,4353927053985891147849),(1350,4353724367810517680166),(1351,436896998315237401),(1354,292768063659679761),(1355,1108014713231712358),(1356,53332421550100),(1357,125909316288644),(1360,135252212523110),(1361,572022030372134943),(1362,136127070931477031193699738993807652421636),(1363,25993897523213369436422148),(1364,3837283095438648811537),(1365,7969898771131109802080),(1369,118209782292624),(1372,1859765),(1374,9224218816400736805008),(1376,106115489931360),(1378,1044935730676441251),(1380,1787962040972025885),(1381,571992890830938165),(1382,110512596918430),(1385,292172589650920822259486687236),(1386,1153027619291340896),(1389,328785314866995220),(1394,1765480877145907216),(1396,382838957635182617),(1400,531457195313979417),(1401,486447590608248900),(1407,16321753078515690612342788),(1408,30527074230388246544777220),(1415,1783460091014864912),(1417,3984965149814021595204),(1421,572024230268117079),(1428,3911101602428839280644),(1437,12483289211),(1441,257522661147534504764931063812),(1444,436884902009823263),(1448,4685972947612547407904),(1449,572010485164728400),(1454,382838957366747161),(1455,4058752127208035762198),(1459,531476438915391558),(1467,436884902009708561),(1468,968374536876777616),(1469,58337607564880932386865239),(1476,121510733455388),(1478,4353895523839958917142),(1480,414379000178384921),(1486,125907034775718),(1492,4353900032388126613551),(1494,3726625148993857298452),(1495,14610258206123582955552),(1496,118757927362696),(1498,905320293467226151),(1499,436895897126084637),(1502,968391031162069145),(1504,16845996219),(1505,38387453524891685003911241),(1506,105557210341405),(1507,954846687443263509),(1513,1107986125325230224),(1516,1482836),(1520,1031434827398979717),(1523,8449545644995675234437),(1525,128657693253660),(1526,3837359656632313913361),(1527,32040260867454665727688722),(1528,3837359656632179630088),(1530,436900845800628241),(1532,3726679198787327729689),(1533,1044941228704391337),(1536,1044945627421941905),(1544,8707894647516260802692),(1551,1062975420436652185),(1553,15906676780),(1555,463901001746030614),(1556,100615448084504),(1557,130307497607372),(1558,15906676954),(1559,218256615219218),(1561,1031445275444158597),(1562,134156191072485),(1568,486444290798067732),(1570,1153052362061488304),(1571,414377900465627161),(1572,103916399665180),(1574,1031443076219478185),(1579,8412706208291128672397),(1582,1067481769849749549),(1583,9076798001594171441305),(1586,15302295593),(1588,1876149),(1589,14429905049),(1592,117112149655684),(1598,1842001386934575125),(1599,2693544428269966901268),(1600,179772432990212),(1603,247727119583649812),(1605,292766415063482413),(1606,128657692196892),(1607,3726625153942532038681),(1612,15301255209),(1627,15302197301),(1629,73752887684684622807498889),(1632,1098997070764351684),(1633,1053968221517553861),(1635,106114550341785),(1637,1062975421309165701),(1641,1031443076219551877),(1645,8781713156152967176329),(1673,572010484829167638),(1687,6235729168024661573778),(1689,12617949268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab41e287d30871 0x39418e878f040a 0x182c047810f021a 0x11a410b803b1016) (w 0x1d44432802f00b6 0x34437803d010e 0x1534364894c811f 0x10ac019808e8193)) (q (w 0x182c0648877081a 0x21c3a888650026 0x23e006886f007a 0x21bc2378963107d) (w 0x32443b862b001a 0x4c04781571102 0xf4043875100b6 0x212a047c00d10de))) (q (q (w 0xffc0478bc10636 0x21bc02d803d07c2 0x1aa4315408f801a 0x1b2426584a7185a) (w 0x21c2a6805b007a 0x23c009800d10de 0xb5c1cb83c48027 0x16e23480a8807b)) (q (w 0x25c42f284cf082d 0x23e092886e810f 0x642054c8b1152d 0x188c0ad40c99846) (w 0x43e2e482e281db 0x1382092c6b504d1 0x187c486414f8502 0x55e30b886a82a3)))) (q (q (q (w 0x7d209ac37d0269 0xbfc22e415b8dca 0x3ce31280f282cb 0x26a07fc0ff0d0d) (w 0x1264299403f807e 0x5b627e83ae8137 0x9ca0bcc5c70acd 0x1b94075417b8b82)) (q (w 0x6461868a8c81d7 0x602095c53b0255 0x185c61a41818dbe 0x6fe3708a808377) (w 0x1bda01ac2dd0069 0x4c1da41c38dc2 0x7361d887648397 0x21a20e9c6d30e29))) (q (q (w 0x1b8431741db8b76 0x4c61b7813083db 0x89a0b0c6e102c1 0x20c18941f38dca) (w 0x7d63d382b28107 0x2302024c1cf0091 0x1bac440422789da 0x95e37f8880846f)) (q (w 0x2202134c7011101 0x1cbc44042738dce 0x9f63e2888084f3 0x2202159c6711101) (w 0x162444042d98cee 0xbce2c1888085c7 0x220217cc7311101 0x1c9c44042fb8b02))))) (q (q (q (q (w 0xc3e39188808613 0x2202189c7251101 0x1cac440431b8e42 0xd96385867c8657) (w 0x16321b8c70b0b1d 0x1c2c38443738e16 0x50e0a1881086f7 0x20420a2c1451021)) (q (w 0x4fc408416b82d6 0x51e0a38810827f 0x20421cac5511021 0xe2c408406980d2) (w 0xe061c088108717 0x20420eac1d51021 0x19c40841d983b2 0x186030881080cf))) (q (q (w 0x20420e4c1c91021 0x5cc40843978a8e 0x5c60b8881082e7 0x1552036c15500d9) (w 0x554169439b82aa 0x79e0aa81e685a7 0xc4a0aac15505b5 0x6fa16dc6b50d66)) (q (w 0xebe330827d0b76 0x17d21dac2d9061d 0xbb43c343c5858a 0xfd617d807c87e3) (w 0x1006272819d06e5 0x2334014801b14d1 0x4b4262402981c2 0x111e5c488e481c3)))) (q (q (q (w 0x1042229c40d0855 0x36c11c44118c3a 0x13d420d42398aba 0x117613e895888af) (w 0x17f2237c14706b9 0x10fa244c6b70d66 0x1dfa204c4370812 0xa3c0a64437819a)) (q (w 0x12ba0a6c44f00f6 0x6620a5c4510296 0x9cc1874199833a 0xa3e13e8279033b) (w 0x10fe134825708a1 0x1ad4192428f851e 0xf6a250c273061e 0x16ac1ee44af8716))) (q (q (w 0x13461c583d68973 0x13564018b9110ed 0x20fc425894510ed 0xe2c41544e19006) (w 0x13fe11b831289cb 0x1b1a280cc6909cd 0xc6a299c6cb0b8e 0xb641844537846e)) (q (w 0x14de53e85368a8f 0x29f421f863908a1 0x122c39988d08a93 0x774257454d8c52) (w 0x15460478858895f 0x155640f8037107d 0x11c422885450c85 0x5b41c245678c76)))))) (q (q (q (q (q (w 0x9f443e83c30a3a 0x1914437808f05b2 0x216461185670cfe 0x88c4154385936a) (w 0xb921c2c3850acf 0x14042ac456b86ea 0x128c2598471070a 0x293443743858c76)) (q (w 0xe1631d8471070a 0x200a280cc6918b9 0xdd4611450b8a16 0x207a2bcc08f05ca) (w 0x14041d34581908e 0x1a642ac85ab089e 0xe1423882ff095e 0x12e21d3c9b50e66))) (q (q (w 0x160225cc7330d1e 0x12e434c833b18d2 0xe9e1d38733070a 0x148428f853309c1) (w 0x23dc3a9848108a2 0x11c432885c70a92 0x139225cc61d070a 0xcec25c84e70ab2)) (q (w 0x11c4245861d0d32 0x12e64da8733070a 0x21f443280c71881 0x19141cb84e19006) (w 0x185c2388c5d01d2 0x26d443784b9074e 0xb1225cc47108a2 0x185c30f84b90b02)))) (q (q (q (w 0x19141c743a7874e 0xe3e5ec8c69074e 0x15141cb89c710dd 0x151c51443a78a62) (w 0xc3a25cc7330b4a 0x21405844e7846e 0x127c48a40b18afa 0x1fac3c2873d046a)) (q (w 0x7c4161866d0436 0x21dc4cc840d037e 0x10642dd86d50162 0x18ec53e8865033a) (w 0x11c462e862d0c7a 0x6762a283c310fa 0x8d62be80850635 0x15140ce88470785))) (q (q (w 0x18441f38b12833b 0x1406432887d10de 0x6763228531033a 0x20cc1cb8377074d) (w 0x6746118385185a 0x30b42a2886e874f 0x18cc15a451f833a 0x278c0df818d065e)) (q (w 0x2fc39683e31352 0x125c4c0840d0036 0x219441f88771316 0x18e429b82350daa) (w 0x142428e8521072e 0x147c1d38a7d0a62 0x674328847108a2 0xad62388c2a833b))))) (q (q (q (q (w 0x207c1f882fb0611 0xcbe0ce848b14fa 0x71c19788470589 0x147418441c7856a) (w 0x27bc0e3c1c714fa 0xcbe24b8c46856b 0x14c443b88331006 0x216425c857710de)) (q (w 0x5b42a283850916 0xb640ce82b50a3a 0x5b41dc8a7d038e 0xb6415a851d0a8a) (w 0x67653e819d038e 0x71e51485770ea9 0x14c41cb80c70916 0x287c1b0884a856b))) (q (q (w 0xe1441982b50596 0xad61cb85230a42 0x46425b82591685 0x15dc10a82030342) (w 0x1874311887d0eaa 0x207c245841d0c06 0x1a6417781c6870b 0x31c15a854d070a)) (q (w 0x200c24583970a62 0x71e2a2886f0a16 0x308c15ac377138d 0x142c1c785011066) (w 0x191429881c710de 0x20ca0e3c3970a8a 0x308c298838f056a 0x1404611856b10b2)))) (q (q (q (w 0x15140ce86450a62 0x78c43042b5872e 0x14744378859056a 0x6742a283970af2) (w 0xe5c2bc86a5038e 0x73a0e3c19d0a8a 0x546026825b02a2 0xf0c15ac20f103d)) (q (w 0x71c1c2cc2d10fa 0x256438688da872f 0x13ac66043a78c3e 0xf1a285c6cd0973) (w 0x2ca439681bf0e26 0x20ca28fc5bb006a 0x147c10c88770a16 0x175c10383e107ca))) (q (q (w 0x18b41d385bb03b6 0x12e20edc8650c22 0x26642eb887707c2 0xe9e36686110b76) (w 0x2a5416a81810ead 0xe8419a83c70792 0xe9c419418186ea 0x60441f80a90432)) (q (w 0x21641ba81db044a 0x2b20c0c8650da6 0x4b41cb8181071e 0x67432285310a02) (w 0x18ec616887d0786 0x60623881c708a2 0x18ec0c0854d0709 0x76e23881c708a2))))))) (q (q (q (q (q (q (w 0xf840a8860512fd 0x13dc245804d0882 0x23c107881f0c52 0x30b443e81db10b2) (w 0x19140ce81c70786 0x29439e41518302 0xa743a1816702d2 0x86c1d183a505ba)) (q (w 0xdd41e483cf040e 0x4b40a888030362 0x21f40ed8859011e 0x6740e38c2d0786) (w 0x16a434a40a58a62 0xe8444980a50d26 0x19bc30f80a9107e 0xad42a5854508a2))) (q (q (w 0x207c30f88d68153 0x2940548859041e 0x152c2a284510cde 0x20cc3a988588153) (w 0x2a41bb88e706ea 0x95c18740a9825a 0x19bc0548a7d04e6 0x2a62a5854508a2)) (q (w 0x9a412b85cf0799 0xf9c4c08877046a 0x14c453e841110ca 0x546054886f014a) (w 0x12d424c849b0e09 0x1044432850107ce 0x54404788590e66 0x21bc2e980a50a62)))) (q (q (q (w 0x59415a41518152 0x128c2e7886502cf 0x9f4337808f10b2 0x14c4054886f02a2) (w 0x2162054c5d3014a 0x174c052808f02ce 0x18a415a41518966 0x29f4245869102cf)) (q (w 0x10220a8c0a502a2 0x13c426a416993d2 0x59c0b4418189fa 0x1984287840b0302) (w 0x174c29884a302a2 0x546259848b0152 0x60640f84e502e9 0x75c53e857d0b69))) (q (q (w 0x6c642c8643011e 0x106c0d881650301 0x174c052816702d2 0x113c2ac848b0152) (w 0x2a62598151089a 0x125c62384e51065 0x13c4321880310ee 0x113c2ac80a909fa)) (q (w 0x14c42598151089a 0x207c2e98c988153 0x59e4d5887682a3 0x78c0b4c73313bd) (w 0xd8c01d85568303 0x6c604782e50ba6 0xe840e3c83b107d 0x86e4da808e83b7))))) (q (q (q (q (w 0xc7a14ec2c90ed9 0xa7407043358b8a 0x47e08f8832853b 0x3ac0e682191121) (w 0x22c436883f060a 0x1b4c1e483c705a2 0x10f443b804d0076 0x4c401861110ca)) (q (w 0x184c40f86050776 0x181440f81db1066 0x15bc44841cd8c26 0x219201ac03510f6) (w 0x16ec5d4803504b6 0xf1c0d0808b1076 0x207c4b886d30792 0x734565883f0426))) (q (q (w 0x20cc00988030076 0x2ec401f807c806b 0x235408d8387001e 0x219427d804d0432) (w 0x21ec38981be807f 0x76c2dd841b007e 0x207c4b884cf006a 0x212c565883f0426)) (q (w 0xec0098803023e 0x23c10d887d1066 0x6fc334868c806b 0xf5201fc5bb1332) (w 0xfec49581d90702 0xd0c4f982fd01b6 0x1bc403588031566 0x10e43cd8ac08117)))) (q (q (q (w 0x6241c68209154e 0x7dc10c8307057e 0xfc43b808b1096 0xca403588031016) (w 0x87412a803510b2 0x1d6201fc46910fa 0x1e545f8811b87ca 0x1acc38d411f88d2)) (q (w 0xbc06d811f07a2 0x106423486e3066e 0xc142dd821d083a 0x315c3b6411f899e) (w 0x73609684eb03ba 0x11f45f883110235 0x2b9401781cd037a 0x107423484cf023e))) (q (q (w 0x46e06283050b76 0x1034073808d15c9 0xe3408d88771336 0x314013873f0e72) (w 0x21bc01a88591016 0x82410c8897043a 0xf7a046c87d060a 0xb24264411b8006)) (q (w 0x1f408fc29f097a 0x129427781df036e 0x61c401811b10ee 0x8643fb884b011a) (w 0xfc41f8305112e 0x11a443e803510b2 0x26e201fc86f083a 0x6dc03e829f1976)))))) (q (q (q (q (q (w 0xb7c25284ef03be 0x23408d8876811b 0x8643fb884b030e 0x1ac41f8305112e) (w 0x11a443e803510b2 0x26f400387ce8237 0x39c10e82090762 0x71c40583051336)) (q (w 0x200c43e825510ee 0x1074437803f0236 0x10ac37a8bee83b7 0x1e54161810d0e2e) (w 0x2b9421c88f3066e 0x2fb441d883f11ea 0xc74062838d039a 0x1ce410c803510b2))) (q (q (w 0x8243a287b10826 0x21bc08d88031016 0x21f410e8469083a 0x43601f81db099e) (w 0x43408dc305038d 0xe341c4403f807e 0x200c069821903aa 0x216401f8321175a)) (q (w 0x219201fc87d006a 0xc207410d9382 0x90c41f85bb0be2 0x8944328acd027a) (w 0x76c0e483d483b7 0x2194234862904ca 0x76e10c838d05be 0xb7c0ed81dd07a9)))) (q (q (q (w 0xd7210dc219071a 0x19c1db800f0286 0x1ec410d4243871a 0x43440180c518fa) (w 0x86416f8209063a 0x72c0ed421b90b2 0x1ec440183d51452 0x1d1403583530482)) (q (w 0xc2c4258187107e 0xb7c10d8307060a 0x216410c821d0412 0xfe43e8035007e) (w 0x86e120834d13e5 0x24aa12dc04d0951 0xb0e0358803130a 0xddc1b682e71095))) (q (q (w 0x1fc45b430b978a 0x62415f8ac90e86 0x207c185830708d2 0x267c1ee418980d6) (w 0x212c19d818904f2 0x9e4187418985ce 0x26d441942bf84fa 0xc2e13c83dc85cf)) (q (w 0x2fac3b643038606 0x17423882b0866f 0x17dc11a841680bb 0xe16207850e869b) (w 0x20fa09dc13b1095 0x15f41894387913e 0xe8448d83b6871f 0x1f0a1cbc83f0276))))) (q (q (q (q (w 0x22421d0c3630076 0xcda1d1c3cf1392 0xe5c00780670326 0x170c0d081b90f1a) (w 0x3dc2ae82e30746 0xe0c03984ef18be 0x20fc09d839f0742 0x21dc042881f12e2)) (q (w 0x5041954067806a 0x50611b89ad067e 0x1d0c4c6847d1551 0x87444b802701b2) (w 0xe0c26d8833093e 0xe7c19882310742 0x19840a0883f0276 0x266420682250a1e))) (q (q (w 0xd4084806703da 0x107420c80810ba6 0x181436a85bb0fa6 0x50600982e680cf) (w 0x19c0c9c8030772 0x7b616889c080cf 0x21f404083cf10ca 0x8c63e881b918d2)) (q (w 0x1894432808110f9 0x89416882651382 0x207c36a81911916 0x3e409e42e3802e) (w 0x7b41e781a10246 0x20443282b5009a 0xb8c41f8325025e 0x8c453040f9862e)))) (q (q (q (w 0x3e44258c490372 0xbec42940f9863e 0x25c441f412389e6 0xa5a118c6d70db2) (w 0x1ccc2da42978f4e 0x4fc1ae42e383c6 0xbd2195c78d062f 0x246c19543319236)) (q (w 0xe5e11b8342866f 0xf5a1d0c1d900f9 0xe961ec81c905ee 0xa3a04cc2370131) (w 0x1b6451143a7988a 0xd7409f807c879b 0xe54034876c87a3 0xc3c042896887bf))) (q (q (w 0xf6a204c91b0612 0xcdc17b807d03b2 0x213a19bc38b0662 0x9f209fc13f03ba) (w 0x1ba2205c661006e 0x103e13c830905f6 0x9e41c581d507b1 0x10e607884fe8827)) (q (w 0x10e0b18043034d 0x122447b817706b5 0x217a0bbc4150d6e 0x133439e81a100c6) (w 0x84410088570e86 0x334259810914d6 0x269c3d3876280c7 0x11a40be853b14fe)))))))) (q (q (q (q (q (q (q (w 0x1e3a0d3c92b018a 0x225c1cf80bd019e 0xf6a067c03b02fe 0x13e414e443d8676) (w 0xa14007429d825a 0x50c2a9835500ba 0x1843b68171028e 0xa1601d8aca80bb)) (q (w 0x77417c838107b1 0x10344c88b5e86ab 0x2822238c0e71336 0x8940e1449f8afa) (w 0x8dc1cb834101b6 0xe5e17d816c8387 0x28a2174c2e90672 0x28a2254c23713e6))) (q (q (w 0x1ac15283890436 0x9e430e83a6896b 0xed648d83b48973 0x87a264c2690c71) (w 0x16fc16387370ef6 0x31042eb8af30032 0x17d200cc3e70c22 0x7a405284510566)) (q (w 0x16d42db82fb01e2 0x5ca0f4ca7d0916 0xbec078878d02a6 0x16c414e82c9080e) (w 0x75c53e88391312 0x38627c80e1025a 0x207c64c83351065 0x1c420a9c81f108e)))) (q (q (q (w 0x1ec1cb417389fa 0xa763618234843f 0xacc17d85a30789 0xb261548450858f) (w 0xe5e12b82b30469 0xf9c4d5815f1301 0x27c239845082bf 0x1f419c80f1058e)) (q (w 0x87c4d9816d02e6 0x73c0af88650916 0xdd41b4884b0662 0xebc250409f86c6) (w 0x27e309809f02c2 0x6741e180f10b59 0x12616c8048858f 0x83c198c2c70be9))) (q (q (w 0x13f4245821f0092 0x21f443b809f10ca 0x21448d83128093 0x3ec09b409f8afa) (w 0x9a427183c308a2 0x15f404282350d86 0x106209bc39709e6 0x9f42aa8a0902da)) (q (w 0x13cc2be866105b2 0x1ad40aa832282db 0x27c0b68235026e 0x21bc42c81530092) (w 0x344018a7d18ca 0x3192024c85910de 0x126024809f936a 0x207a0a9c6350cd9))))) (q (q (q (q (w 0x87c1f840498092 0x27ca0aac48b04fa 0x13241e1416d846e 0x5861d781610a82) (w 0x7a60eb84fd03d1 0x7a4432861102c1 0x7a619a88330076 0x13f424582c70919)) (q (w 0x57c0b0421f8502 0x7a410f88650c22 0x34401886f10ee 0x15ea0afca7d10de) (w 0x1064091416183c2 0x58416c827d00fa 0x13cc2be821f026e 0x12442c815f14fa))) (q (q (w 0xec0bf412390fa 0x34091880282bf 0x552091c85910de 0x2ae42fb415594fa) (w 0x35c13983af0c3e 0x21dc20e83e7082e 0x122c16c83f081af 0x135c5d881cf14fa)) (q (w 0x21940b0c4fd009a 0x216402480ad01ae 0xb6c19240d790fa 0x35c2be80ad14fa) (w 0x200c091886f10fa 0x35e42c886f001a 0x168c19840e181c2 0x1acc35f82fb098e)))) (q (q (q (w 0x246c53e830f0612 0x19b40a98a628247 0x11742dd8233037e 0x212c09d8191044a) (w 0x2f43a287f30246 0xebc104821d063a 0x1b641948877082e 0x48e43283050076)) (q (w 0x2c409b841904f9 0x38453e821f0246 0x2164024887d1066 0x21f405680d709f2) (w 0x3864da80d68163 0x20fc27c816d024d 0x12407080b101ae 0x35c42c81411006))) (q (q (w 0x26611180988093 0x207c401840b081d 0xe341ed40b18092 0x7ac17b40d783ba) (w 0x20fc0f1823707ba 0x2c402482f91006 0x932058c87d056a 0x30c3bb40e185f2)) (q (w 0x3840d781a11096 0x39c0ad80d707ba 0xbec2be82f710ee 0x1b6440f82f90aba) (w 0x102c18440e1907e 0x12417c883f01c2 0xb82058c0b1103e 0x12417c80b10132)))))) (q (q (q (q (q (w 0x21f415a881f10fa 0x38616c854c8163 0x48e0ee838107b5 0x200a093c085071d) (w 0x1c14270413783ee 0x4da0a0c86f10fa 0x9341ee883303c6 0xbe416f858701ae)) (q (w 0x277a06bc0490162 0x131a09bc2f903c6 0x136443788d3092a 0xf742d285a7127a) (w 0xbe42ae82fb0e52 0x56e17c89de82a7 0xc240ad82d91451 0x1b64073815302db))) (q (q (w 0x54e17c82191066 0x54c43b857d02d9 0x20fc06b81371006 0x21f402480b105f2) (w 0x54e254815a81af 0x12602480b101ae 0x2c02058c07310b1 0xda40d2803d16ee)) (q (w 0x85432583831096 0x83c19a853b0372 0x21bc024887d00e6 0x207c04f881f10b2) (w 0x22e41128326807b 0x9cc13e85f90142 0x27944b88386813f 0x21941f3831f1302)))) (q (q (q (w 0x1cc19a853b02b2 0x2164024887d10de 0x36206bc03d1006 0xc7410e8209013e) (w 0x12cc40182310c3e 0x2ed204fc3050076 0x36443288b9009a 0x57c10e820900ce)) (q (w 0x20cc01d809f112e 0x200c1188255066a 0xe8a04fc2810966 0x4ec1cf891b022e) (w 0xca44c6815f0572 0x9cc12a803b0372 0x19b20adc27d05ce 0x17c42f784d30c66))) (q (q (w 0x99c11289bd01de 0x1fac3b5804d0c52 0x19c39e873f10ca 0x87410480bd073a) (w 0xec182889702be 0x16ec401823104aa 0xe4c419416d8c0a 0x56c44f884b02da)) (q (w 0x60a04fc281013e 0x9f412582450f16 0x56e4b884cf046e 0xaec0e081ad1121) (w 0x19c0df83c9078e 0x56443240678b76 0x20cc01d815b00ce 0x27c41f8971136a))))) (q (q (q (q (w 0x12443e880301ae 0x19e42c803d04aa 0x4c00682e710dd 0x62033c85900ce) (w 0xf9c04d8b130a72 0x14e43e8875c8033 0x26c3088b1315e6 0xa8c3ae409f87ce)) (q (w 0x26c04f86490c8e 0x3124400409f87ce 0x21943e8831f03da 0x3e4550409f813e) (w 0x20fc11b831f06c6 0x2164056886f013e 0xf443e804900ce 0x21f403380ad136a))) (q (q (w 0x35e11b8aa0813f 0x27e42c809f0325 0x19c056c0ad10f9 0x110422b843a81f3) (w 0xf842d0847502b7 0x56a0b6c6051626 0x1684068847507c2 0x246c08b40d18a76)) (q (w 0x45e4ee813b118e 0x4ee16a82dd131d 0x9cc13e8aa1022d 0x18a40dc853b02da) (w 0xbb41364117809a 0x13431484fb1762 0xf241cf813a82b7 0x2a8441f85a1079e)))) (q (q (q (w 0x192432380d104e6 0x56c437853b022e 0x10741ba81b9009a 0xf4033809f0c52) (w 0x3460c9887d0092 0x1402040c08110c9 0x12429d84b301a2 0x3e607c8bd9013e)) (q (w 0x1a543ae84750621 0x191c41f83cf05a2 0x35c07c86450c92 0xf4040861f04fa) (w 0x27c03383750372 0x2164068804910fa 0x15d4044859a807b 0x19e3a587db0072))) (q (q (w 0x2702040c2ff0615 0x27e01e808985fe 0x331c18181eb00f9 0x27c40f40d1846e) (w 0x35e16c80d0813f 0x162a04fc847013d 0xc3c184807b04d2 0x8dc63580d101ae)) (q (w 0x35e17783dc80f7 0x2f6407cc53b0b9d 0x124209886510fa 0x27e01e80ad013e) (w 0x321a03dc27900f5 0x65c1d04117818a 0xe041da83db0626 0xc5209dc2791236))))))) (q (q (q (q (q (q (w 0x5744d3805502f6 0x4ac06383ed0a36 0x1561b781b30a76 0x4641f780a700cd) (w 0x1a2406388dd0a36 0x29e0d9853b17f2 0x10241e8828b0695 0xf6c47e81d906b6)) (q (w 0x9e448d83810276 0x57618b89428277 0x1b8a09dc2ff0275 0xf620b6c30d161e) (w 0xe2c26887290392 0x81c02a417b903e 0x4ac05384bb00ae 0x2bc41b7853b018e))) (q (q (w 0x5ec4018bd90daa 0x2fe45ec405584f2 0xf740ca813d10ca 0xbfc13c82370686) (w 0x15409a884a80af 0x200c40f8057107e 0xf4024827902f6 0x83c43e80ad013e)) (q (w 0x7241d0405590fa 0x187c17f83a680af 0x15404fc27904fa 0xaf443b4055807a) (w 0x207a053c0db01ce 0x15643e820f00aa 0x12e2095c38d0749 0xf5a09ac27d0676)))) (q (q (q (w 0x1d7a0bdc81f05be 0x4aa0bfc307116a 0x15401e812b84f2 0x23741f3810c8307) (w 0x207c16f881f01a6 0x64641982131066 0x4640d1810700cd 0x23741f38209113a)) (q (w 0x87419781b301a6 0x8dc16140678a76 0x207c033883f0327 0x84c024803d10fa) (w 0x20cc43781911006 0xf4024887d0306 0xd8c1eb406780aa 0x1bc01c4191912e))) (q (q (w 0x4542ea89bc8073 0x119c262406f9346 0xa9c34b849308ca 0x331c09082d9059e) (w 0xb7c131804707ba 0x47407741218b5e 0x1ce43b38121044a 0x5644328897017a)) (q (w 0x1ac41f830508d2 0x212c1b68209043a 0x20cc40f88030bda 0x9f430f83a6817b) (w 0x9e440f82df017a 0x19c0c1887d0092 0x5ea033c03d00aa 0x19c0fb82a504f2))))) (q (q (q (q (w 0x60c4198055007a 0x19e43e88330426 0xf440f82790b0d 0x16ba05ec05500ce) (w 0x19c13c88030446 0x1dda077c03d00aa 0x80c05d8bf11346 0x8544af83e70066)) (q (w 0x7cc3338134823b 0x1b64309811d10ca 0xcdc4258bd9061a 0x4d208ec279107e) (w 0x261c5478865136e 0x476194811c8243 0x88c08e81211a65 0x20fc13c8098823b))) (q (q (w 0x19c05e80ef023a 0x15401e804910fa 0x9e419d83d6807b 0x5ac1ac4049854a) (w 0x19e13c85ae80ab 0x21413482f30625 0x2f60ae83da8133 0x3be01e803510b1)) (q (w 0x221a08ec06b103d 0x216a090c21b00ae 0x1b4c18282010422 0x1eac3318384826b) (w 0x56642e8739112a 0x6f4017847d0121 0x57610d80568123 0x30a20bdc1cb1005)))) (q (q (q (w 0x60e1a180db1a26 0x22543b981390165 0x176411c40b38e82 0x4e61d584b11262) (w 0x65605685e701dd 0x65e06381b304a5 0x68e01e84b30aa1 0xbfc43e80f90219)) (q (w 0x68c0ca887d056a 0x9540cb40f99006 0x21f40ca80f9056a 0x212a07cc0ad17b2) (w 0xdf4086c81f002e 0x68e37c856c832b 0x216440181810b01 0x69601e80f9006a))) (q (q (w 0x13c4330871f0b59 0x504245854d0152 0x21dc21286b10932 0x1b4c18683ab1336) (w 0xf437c81090e66 0x2a643e85bb0966 0x68406d80250221 0xfec1ee88ef11d6)) (q (w 0xbfc25780c70c52 0x1e41fd41118e66 0x1e4559816680f3 0x2a441f811110ca) (w 0x31c3a9884b10fa 0x1ccc17f84af034a 0xf401a8859015a 0x15a41ee407981f2)))))) (q (q (q (q (q (w 0xcf2054c2ff0e66 0x42401e84e10532 0x69403c80a9038e 0xbfc25788e71096) (w 0xd442c87530e66 0x1e607c80ad007a 0x2f6207cc0df0125 0x21f415a80ad00f2)) (q (w 0x774096883880f3 0xa541c840ad8e66 0xd92088c84b0756 0x300455941418596) (w 0x6962a8803c82cf 0x219402686290ef1 0x6b601e808f10fa 0x2a64104801d02b1))) (q (q (w 0x3340be8a1b0442 0xc36985bb1006 0xc1443e803d043a 0x16f442e802682b3) (w 0xde4059801d0f2e 0x88454c81390412 0x5f450d88f5082a 0x200c43b8865019a)) (q (w 0x23c36981ad02b2 0xf410e800300f2 0xf52013c30510fa 0x216409cc38d03aa) (w 0x56643e897b00f2 0x21f430880790031 0xde439d83568033 0x200c19088f5003a)))) (q (q (q (w 0xaac39e826f0f2e 0x191442c8159071a 0x26c52f82090032 0x87401383e712f6) (w 0xf4047882110fa 0x182442c402780f2 0x1bd437c866a82b3 0x32020bec079007a)) (q (w 0x1ac410481db0936 0x181401f817d02fe 0x88454c821d0b76 0x3340cb883f0d3e) (w 0x21f40ac88591006 0x1e401e808f0da6 0x15740e9417f804e 0x1934378866309be))) (q (q (w 0x5f424a88770832 0x323c47083450442 0x200c00c80cd0642 0x297c0ac8507107e) (w 0x10741f3897b0136 0x1e4410802702fe 0x207c01e887d011e 0x9e1e588328033)) (q (w 0x6404dc07910b2 0x137a00cc03d011e 0x21ba0acc9eb0802 0x7dc1c640198032) (w 0x17a44198ac1096a 0x3140c8417d80f2 0x20cc399833b015a 0x5f441f80790bd2))))) (q (q (q (q (w 0xaac052894c815b 0x7dc1bf8747053e 0x73439980790676 0xd8c0d4838c82ff) (w 0x266c38984dc8323 0x21dc073840d037e 0x64418285bb02fe 0x20fc01e86d310ca)) (q (w 0x1e443e88331006 0x6a632f845082ff 0x1ccc2a58485144d 0x6a41e18680835b) (w 0x1e427581ad0cbe 0x1d1c33a41a98c3e 0x2514112884b06fe 0x5fc0d48877079a))) (q (q (w 0x20fc18280ad0322 0xcec01e880302fa 0x1e42f488330e66 0x207c19d873315aa) (w 0x1e401e803510b2 0xb143378540815b 0x446088883e82fb 0xf7c0bfcbc10485)) (q (w 0x84c05641918eda 0x1e42f440ad90fa 0x6b62f488328353 0x2b60778079015a) (w 0xe2440f41a5834a 0x34c0f1889706c6 0x1e40d2811d107e 0x1e40748c651066)))) (q (q (q (w 0x2b040d240e9834a 0x47450f8186823b 0x3a44018833103e 0xd1a074c079034a) (w 0x3194074411d8d76 0x69403c856681d3 0x2b443740e981d2 0x7741ed40e981d2)) (q (w 0x6961c687330676 0x23c42c807901d2 0x5fa056c03d015a 0xa7c1e8406980d2) (w 0x23ca074c38d0d6a 0x620bfcae50456 0x12cc43e80ad0426 0x4e200cc079004e))) (q (q (w 0x4e603c80278676 0x12cc047801910b1 0x23e4378019807a 0xaba09cc1391005) (w 0xbdc03e810b00aa 0x1561c681c903b2 0x7240ec84bd00f9 0x42e1c680690322)) (q (w 0x207c08585cd17d5 0x7c41cc419180f2 0x212c2c88a4900ea 0x20cc01e821d0322) (w 0x21f4047883f0352 0x1e408541918272 0x8243ca80f88217 0xf41d589310346))))))))) (q (q (q (q (q (q (q (q (w 0x21f42dd8019015a 0xb41448bea81f3 0x3e442580690216 0xe3440f82df0322) (w 0x87400186d300f2 0x6a4419803d015a 0x4e443e808f107e 0x23c0d488330426)) (q (w 0x5741c4402d90fa 0x6841c440f9871a 0xf42b0859d0217 0x121a0aec0ad00f2) (w 0x1432e419188be 0x17bc38b8b1b0582 0x1ee43ea86630f0a 0x12b428681910a86))) (q (q (w 0xca441d85bb0c0a 0x212c10e86f90da6 0x2b4084881f01f2 0x21bc2f48833007a) (w 0x21f403c802d0032 0x2bc63f41918272 0x76c25685d70da2 0x2e41a285bb0c0a)) (q (w 0x7d432787ef000a 0x1f343f287890f5a 0xca439b84490f6e 0xc1c10e86f905be) (w 0x21f408480f91096 0x17a4419819102ba 0x4e440f801910de 0xb401e86d3015a)))) (q (q (q (w 0x1682002c079071a 0x2b41c689270216 0x40c09e40af80f2 0x1664432855d044e) (w 0x2bc2eb845507ca 0x21dc378815d000a 0x21bc16f819116f6 0x1e41c6896d0032)) (q (w 0x20ec2dd80ad007a 0x1643e802d103e 0x1433188170681 0x21dc378896d1076) (w 0x207c16f819116f6 0xb4369838d10fa 0x84c01e80ad00f2 0x21f443785e91066))) (q (q (w 0x16077801900f2 0x259c493845f0b41 0x6cc01e853500f2 0x6b2016c0ad000a) (w 0x11542d040af80f2 0xb6016853d0bae 0x8940178ae511e5 0x187c053826710ca)) (q (w 0x1bd401640a7804a 0x16ec30286b10eb2 0x84c40f86d3014e 0x1e64049873d0232) (w 0x1cfc39c80190a6a 0x21f4182821d0412 0x6cc01e811301be 0xb7c00280c5015a))))) (q (q (q (q (w 0x1e441f8213103e 0xb604d880310fa 0xb4049cbc502f5 0x26c00280ad007a) (w 0x198c3348884805b 0x205c2b280e500fe 0x21dc30288ff03ce 0x22c41d838906a6)) (q (w 0x24ac1b181b300f2 0x212c401887d0da6 0xf4056817b06da 0x24c43e8151000a) (w 0x14056803d005a 0x6600c886f0136 0x212a016c0af01dd 0x184401f836d011a))) (q (q (w 0x1443e802b10ca 0xc43b8079007a 0xae40f803d015a 0xe2466389c1023d) (w 0x13bc1b1836d1096 0x21dc01f82df094a 0xc0158605103e 0xf443e800500f2)) (q (w 0xb400c883f015a 0x1642c802d1932 0x14057806b196d 0x1604780ef0032) (w 0x1600280350079 0x17c14740198ba6 0xae00285c70c2e 0x105a016c1bb0009)))) (q (q (q (w 0x10fc2fb88191132 0x1b2430b827d00be 0xd600282730b8e 0x1201ec5630009) (w 0x2694002403f8982 0x171c30b867a80f3 0x1fe00286c90efa 0x2742045c8a51095)) (q (w 0x10e2046c0050d92 0xdca047c2f904d2 0x1b2400240938336 0x29e44d80048137) (w 0x12056c6270009 0xfdc00240af87f2 0x37e36580048173 0x12072c6250009))) (q (q (w 0xfcc00240ef9846 0x40e2e4800481f3 0x12085c5cb0009 0x1784002411f8bc6) (w 0x4f62ed80048273 0x120a8c4030009 0x195c002415d87fe 0x66e1fe80048323)) (q (w 0x120d1c6230009 0x194400241a98bbe 0x6be46f8004835b 0x120ddc2f10009) (w 0x253c00241bd92e6 0x71e3f680048383 0x120e6c2610009 0xea400241d98ab6)))))) (q (q (q (q (q (w 0x7865f0800483b7 0x120f3cbe70009 0xef400241e991f6 0x7b6616800483d7) (w 0x120f8cc110009 0x2e7400241f3928e 0x7de661800483eb 0x12101ccd30009)) (q (w 0x24940024207983e 0x83e61980048413 0x12109cc350009 0x31340024125824a) (w 0x7ee0fd8004842b 0x1210cc47f0009 0x120c002421b888a 0x4be00c812e843b))) (q (q (w 0x120a7c14f0009 0x31a4002421f8a9e 0x88e40280048443 0x12113c5190009) (w 0x233c002422b8b2a 0x8ce29280048463 0x1211ac6170009 0x18640024239911e)) (q (w 0x5600c80148487 0x12125c6370009 0x201c002424d8b8e 0x9862f2800484a7) (w 0x12131c9e70009 0x1e94002426990fe 0xa2e4a4800484df 0x1214ac8630009)))) (q (q (q (w 0x264c0024299897e 0x55e0ab8004853f 0x12151c67b0009 0x20c00242a78a2e) (w 0xabe2af80048107 0x1215ac8ed0009 0x107c00240f381e6 0xaee1e080048573)) (q (w 0x1215ec4230009 0x332c002417982f2 0x28e05180048583 0x12064c0c90009) (w 0x8f400242c78bba 0x91e1238004847b 0x12167c6650009 0xd9c00242d58de6))) (q (q (w 0xb7632c800485b7 0x12170c34f0009 0x21c00242ed8902 0x13e0278004810f) (w 0x12178c8cb0009 0x43c00243078ea2 0x17e02f8004821f 0x2a92076c0ed0009)) (q (w 0x64014430b8032 0xa602c80048033 0x1f82002ca9b0009 0x48c08840598702) (w 0x446105881f05fe 0x2062091c3771389 0x1bb4452884b1782 0x17c04d800310ee))))) (q (q (q (q (w 0x442187c235049a 0x20fc18783070e66 0xc14401803f0246 0x1f2088c2e7107e) (w 0x8fc023800f0296 0xb4132826d0bf6 0x93411a81c100be 0x2112016c2ff0136)) (q (w 0xb8441e40478a62 0x8d402f80ef0b9a 0x11ec425824d0136 0x129410186ed007a) (w 0xf6001887709de 0xb9c105802d103d 0x44441f807f007a 0xf60098858805b))) (q (q (w 0x17e173802d1006 0xb441f828510b1 0xcb43fe402d85ce 0x7b4179841680ff) (w 0x10fc04e831b0bee 0x9e413e823502f2 0x216204ec273049a 0x200c17380130056)) (q (w 0x14ac007401380be 0x544046402b8136 0x13a404980b680bf 0xae252802b0202) (w 0xb9c009883b0bd5 0x24e035862a8027 0x18ac009815b010d 0xd4016803f05ce)))) (q (q (q (w 0xb630d88148027 0x131c2b880530251 0x2af201ac20f0136 0x4ba01fc2a51802) (w 0x14e1b1838d02f6 0xb2c4ae803f001d 0x8447b82390c02 0xb1c15882ab036a)) (q (w 0x4c126861f05be 0xcec155403f889e 0x2192043c239049e 0x21bc401881f130e) (w 0x48e0da82b08223 0x8d419d8129839a 0x52e0098053025f 0x56e2c2819909c5))) (q (q (w 0x52e01f80870295 0x21ba0bcc23100a6 0x6ba0cccbc711ba 0x11bc4ae84890862) (w 0xaac1f081b50332 0x187c16f82c70562 0x20fa0ccc44f0026 0xac20e0c92b0632)) (q (w 0xbdc1b8852f02d6 0x70423780dd0392 0x1fc22d8199005a 0x8c435c805302f2) (w 0x1ad4118402d8026 0x2cec38a402d805a 0x5ea06ec52f0aba 0xe04237416b86ee))))))) (q (q (q (q (q (q (w 0x5ea0bcc83302d6 0x51406e419991ce 0x88c3008661001e 0x187c255824d11ee) (w 0x20fc23d884a81bb 0x20cc0cc80dd0a0e 0x1ad425586d302f2 0x4c01681850462)) (q (w 0x5e6315883281bb 0xe32016c02d01ba 0xb206ec36302f6 0x1dbc045402d81de) (w 0x46c50d819706c6 0x9544378803107e 0x1bb411a88330c56 0x4c126802d030a))) (q (q (w 0x4f402e80e8805b 0x8c2074c2350676 0xe6c1c685210296 0x21da0a5c013005a) (w 0x1fc22d886f065e 0xb429880130296 0x93451b813c80ff 0x4c1cd8381046a)) (q (w 0x20fa0a5c02d0a46 0x18ac30f808b8116 0x1bb40a58833032f 0x1fe126807f030a) (w 0x1dfc15a8a371095 0x12ec1b183e101de 0x200c41f80cd16ba 0x148c03f883310de)))) (q (q (q (w 0xb6009802d0a62 0xfc0438013025d 0x229201fc2a50e0e 0x209c376824d046a) (w 0x89c03e407f9052 0x223416680fb1366 0x187447b84150472 0x22a07dc24d09ea)) (q (w 0x22e376824d046a 0xa94009824d01d1 0x61401f808a81d3 0x4be1bb8bb6807f) (w 0x4c419886f01fa 0x212c09780aa8297 0x4c03f886f107e 0xfc0c2814b0333))) (q (q (w 0x28dc0d4403f81de 0xe040a38171036a 0x21bc419812f03aa 0x8d4009824d0332) (w 0xfc0c284ab01f6 0xa24228402d805a 0xb7c16382ab0172 0x92c35a83b70486)) (q (w 0x48c163403f854a 0x4d207dc01305be 0x3340198a6b0176 0x20fc4198865103e) (w 0xfc07d886f1006 0x48e009802d054a 0xaac05c864108a1 0x14c04382df058e))))) (q (q (q (q (w 0x93430e88f70496 0x14c07d4087805a 0x29ac52b405384a6 0x212c40f8211019a) (w 0x1fc4378803107e 0x4c091808700a6 0x3a2029c02d0786 0x1c40bf408783aa)) (q (w 0x41c1008043113a 0x20cc40f80870a76 0xfc07d886f107e 0xb40098349054a) (w 0xf0c0c2808b00a6 0x244572403f805a 0x141c4328739093a 0x1ae41f0817714be))) (q (q (w 0x94c08f801d0d6a 0x81410b829b0542 0x18ac1c08a990c3e 0x20cc09780cd16ba) (w 0xfc4378803107e 0x1fa00ec0130dda 0xfc126801d032e 0x221c315401d8dda)) (q (w 0x4bc0ea80438702 0xfc009886f1066 0x7601f8199003a 0x7201fc3e1023d) (w 0x760c2802d03da 0x922016c0df04a5 0x37c1268235114a 0x614376801d107e)))) (q (q (q (w 0x14e00980b0803b 0x2162038c0130c85 0x76009801d0362 0x80418583b115a5) (w 0x33447a821114d6 0x21ba03fc3050da6 0x7404f40878026 0x3bc19d86928117)) (q (w 0x27e13e823504f2 0x9f413c821d051d 0x2e605c811e81d3 0x20cc40f820b013d) (w 0x272045c08b003a 0x22c00e80e901be 0x18c200ec22100a6 0x74045c1dd0702))) (q (q (w 0x200c36e884a813f 0x29451384f110ee 0x187c399848b02ca 0x77426b40fb860a) (w 0x20cc07d883e8247 0x27e00e8123013e 0x216407dc03b05c9 0x4c04f81239066)) (q (w 0x1c209ac0e9013f 0x7404f813502aa 0x27e0ee816880e3 0x4d60098123003a) (w 0x93413e8a7d0699 0xa9c21f414b84e6 0x1ad4126827d14fa 0x1c409a814b8296)))))) (q (q (q (q (q (w 0x1a6a038c01d0c3e 0x1ccc245833b01de 0x1a41c6876c826b 0x90c005804e82ab) (w 0x5c6399843c809f 0x3561f480d511c1 0x20fc40f848f1055 0x4c00e883310de)) (q (w 0x4c091807180e2 0x5fe11a814a82ef 0x29f40b9819d0821 0x2164006880304fa) (w 0x75c0bf801310de 0x21bc42c800d1006 0x4c00e817700e2 0x4d41bb8b5c801b))) (q (q (w 0x21bc30f825b1006 0xa9432940718026 0x8cc45081b5080a 0xb6c077821902fa) (w 0x4c126873303b6 0x216403882df0c3e 0xc72038c01301f6 0x34c038817386ee)) (q (w 0x74437883f0236 0x360098833001a 0x4c07d813510b1 0x187402740718c3a) (w 0x207c1058070809f 0x46e077812880e3 0x4a600982350676 0x207c038848f0416)))) (q (q (q (w 0x34437883f10b2 0x20cc009801d01f6 0x8740ab8548801b 0x8d453e814b0916) (w 0x74006807184fa 0xa400f821e801b 0x6a400980a905fe 0x2a606f824d0c3e)) (q (w 0x179c42c808305c9 0x2162041c01301be 0xb404180a90af2 0xb6006801d0026) (w 0x21da041c23505d9 0x4c437804f11c2 0xa40088426809f 0xf84027886513f2))) (q (q (w 0x20fc40f80df0352 0x200c009886f018e 0x179c11a824d01f2 0x116423c84628053) (w 0x4cc01883e30a7e 0x4c413a88a304ee 0x1be4106893906a2 0x212c473830d0756)) (q (w 0x20c3a9886513f2 0x20fc40f801310de 0xa42f380df0c42 0x21643e882e48053) (w 0x74009802d0052 0x3600e8071001a 0x18c47b83ad13d9 0x1be42888aa310ee))))) (q (q (q (q (w 0x20cc401881f1096 0x1b4c00688b1049a 0x3f400ec86f0c3a 0xa6009800d1076) (w 0x200c40f8211034d 0xa4016c86f1066 0x34029883b0026 0xccc05c84508053)) (q (w 0x207c105861d0786 0x14c41d83811066 0x13e0cd811e8063 0x20ec01480310039) (w 0x20ec0168013001a 0x4a200ec013001a 0x334574877f06c6 0x21c41988031096))) (q (q (w 0x14c00e80fd0053 0xf0c03482b0805b 0x89412f820b05a2 0xcc4ad80db068e) (w 0x219440f80cd0c2a 0xe0404388331006 0x7400688b11076 0x74014802d00a6)) (q (w 0x254506402980a6 0x187c1308bfb082e 0xa4088802d848a 0x4c0068053003a) (w 0x28dc0ec8bc0803b 0x934399813f017a 0x4d2014c38103ba 0x334425861d0efe)))) (q (q (q (w 0xa404388331006 0xe340944029803a 0x20cc016881f0416 0xee442c800d0052) (w 0x82c09a40298026 0x20cc41d881f0c3a 0xdfa018c01d001a 0x82c08a80db1242)) (q (w 0x2f1c0198a1f1096 0x20cc4018865103e 0x4c0068031005a 0xee442c8029003a) (w 0x1ad415f401d8026 0x1c445880e9013a 0x4c321800d003a 0x4c0c1886e803b))) (q (q (w 0x7400681091162 0x22dc03b86e88053 0xa600e800d0052 0x7540148303116d) (w 0x21ba014c00d003a 0x4c4198189025e 0x1ccc19d83dc805b 0x207c018c20b03c6)) (q (w 0x34035802d1066 0x48a006c029003a 0x278a00ec00d0026 0x2c40384029856e) (w 0x3600e8013001a 0x32009c2e510b1 0xbdc02e400d8442 0xa9417a832b07a2)))))))) (q (q (q (q (q (q (w 0x90435e8bd2803b 0x9940f48c01001e 0xabc05682df03c2 0x2e240f681f2805b) (w 0xb22029c29917d6 0x129c63882c1021e 0x17604d84cb0d8a 0x20a2038c10308a1)) (q (w 0x344138813002e 0x40c162826e80ef 0x20e057805d17d6 0x82c041810b04d1) (w 0x1da40298833103e 0x2b415480b880a7 0x14e029886e8107 0xf0c02a81250039))) (q (q (w 0x15602984b301fa 0xbf4025830106bd 0xe0408581fd07a2 0x51c383844f015a) (w 0x11414982668097 0x12c0a6800f0e52 0x16422780ad0702 0xe405d4045828e)) (q (w 0x29ec44a80b30e9e 0x18fc08f40398a72 0x85c01c84bb07c2 0xe041a48a99040a) (w 0x114201cc62d019a 0x20cc41f803901da 0x2b412a841d1006 0x38c40f4039808a)))) (q (q (q (w 0x3401c8803107e 0x48201cc05500a6 0x1ad40ec40458702 0x1140bc404b8d82) (w 0x10ca01cc0550072 0x21d414881af0596 0x2b410c80ef0556 0x56a02ac44f001a)) (q (w 0x14c40d7807d086a 0x21d413f806110ee 0xac40f888e10976 0x3241f081bd0556) (w 0x34005821901de 0x33416f838d00aa 0x21d421981ae8017 0x1144155811f0c82))) (q (q (w 0x200c419800b0786 0xe3405682df0106 0x43441f400b801a 0x3401c80530016) (w 0x15621b884a8017 0x2c02cc8031066 0xe22005c03900a6 0xb7c132824100ae)) (q (w 0x15a043c38d015a 0x9e434983db05b2 0x25ac1168b42812b 0x47c55183e100c6) (w 0x3bc19d81a3012a 0x183436a838d083a 0x212c00682010422 0x14c4018833103e))))) (q (q (q (q (w 0x2e00580870072 0x2c01c805900a5 0xa2c15c400b8bce 0x26c05784fb040e) (w 0x9c00540398346 0x11d45a88278804f 0xcec0d186950d26 0x19a029c66101de)) (q (w 0x9e406b40598702 0x2924425406381a2 0x221c04082250702 0x2c41f81d50f3e) (w 0x24c01388330c56 0x179c00580271066 0x9e0d181348017 0x20cc04f881f0416))) (q (q (w 0x38c01340678016 0x19a043c00d107e 0x59a005c00b09ca 0x29ac3534067815a) (w 0x155461380750422 0x1d6006883f103e 0x85200ac01510dd 0x19c41f801509da)) (q (w 0x22aa00ac4cf0016 0x20fc2aa80e300a6 0x207c53f86af0366 0x14e006886f0016) (w 0x192c02983290451 0x14ec06381130186 0x207c30682d510de 0x200c36a81b3002a)))) (q (q (q (w 0x34005841d099e 0x225c1bb81fa802b 0x72c0c94053818a 0x14c41f802d06ee) (w 0x21ba016c8330016 0x2c016805391d2 0x68c236402d9066 0x2bc2b2859f08ea)) (q (w 0x246c0fc4067801a 0x94033800d046e 0x46442582a501b6 0x21bc50f820b1256) (w 0xb440f807511d2 0x21dc41981b3018a 0x88400a800b1006 0x13408289c0802b))) (q (q (w 0x68c16e402d89ea 0xc140b9823c80cf 0xb5443780d3107e 0x12da04ac8330016) (w 0x8bc10882011686 0x34c04a881f0c1a 0x20fc16a886f0a76 0x34419841d0016)) (q (w 0x65441f409598d6 0x25403c802d18d6 0x19a016c00d002a 0x82c033c4fb015e) (w 0x3414a881f1066 0x2c4198053002a 0x207a029c02d10ee 0x2642044c0150112)))))) (q (q (q (q (q (w 0x18cc455873d0fd6 0x262c00d80bf03fe 0x6142aa830d1302 0x21dc24b853b107e) (w 0x3412a837d1096 0x260422a8b528037 0x1be40e98663052e 0x6c03d800d0aca)) (q (w 0xdf429d884b0112 0x26d4310807910de 0x1a8c43b805301be 0x2c20e8015005a) (w 0x12c2284015801a 0xbe404c812704ae 0x8ec1fa401b802a 0x28a40c8806d0b66))) (q (q (w 0x2c070816503ce 0x54245802705f2 0x15341668364805b 0x3406f829f03ea) (w 0x594052802c8097 0xbbc128402d802a 0x340d180a30412 0xb8c28e855880a7)) (q (w 0x108424581a313d2 0x1b600a84fd0016 0xd8203cc015060d 0x243c4d682d3016a) (w 0x1c3c44b883f1582 0x2940f682cb059a 0x15340e88a2903ca 0x200c062816902ca)))) (q (q (q (w 0x9c1bb87330916 0x18ac419800b002a 0x9e4198015004e 0x12e01380150095) (w 0x1a6c052870f03d9 0x122c278857f1286 0xf72044c1a30e66 0x36c0d0833f0986)) (q (w 0x10ec01281150232 0x106c43b88e107c2 0x122c39981a30112 0x3400580c7002a) (w 0x12c40f860d010e 0x200c00a807910de 0x26d4013400b801a 0xd040f680528097))) (q (q (w 0x207c0438237011e 0x200c00d841b005a 0x5400582f9004e 0x2e006804b10de) (w 0x5403680890835 0x2e03c800d0016 0x18443a805104cd 0x86415881510556)) (q (w 0xbfc005838d01de 0xa342284015801a 0x21d40a18147001e 0x8ac0ae835b06ba) (w 0x34005805f011a 0x1b8c1d8806e8037 0x814150829b0122 0x9e006831d042e))))) (q (q (q (w 0x212c00d829f1919 0x39400a809b0156 0x2ac425401b907e 0x5400d883f0702) (w 0x212a00ac83301ca 0xdb4360800500ca 0x5ec09e815106c6 0x26c0b580ef0432)) (q (w 0x5641980e5002a 0x994425887506b5 0x131c0ac847b0d76 0x20fc0c284a509de) (w 0xbfc04d800b0832 0x6e00a800d01ca 0x25c16683d30d31 0x994131807d13fa))) (q (w 0x13bc42281df036e 0x2c41f8185060a 0x3417f809b0db6 0x5441980e50036) (w 0x2b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1416257950665934526023530569576915456338657304),(1,69825498636343),(2,15234908292),(3,222653386473476),(5,1646785),(6,102),(9,116561118486588),(10,527420794121793986645166137428),(11,56628808704041),(12,17614238560736286845820823039488802841),(14,619034099832415186345466888220),(17,609132695986992818824632541237),(19,2587126029898382142254865659539914040830795796),(20,7099155357834838445595973879767110),(21,334875404102329859011795168327163335139425),(24,869278847164915753),(26,4462664967585729340725205128126610),(27,60480052191273),(28,14295834777),(29,4362575925),(30,12885336089),(31,15839592517),(33,7121285473546692567068),(34,7121285486198861791260),(35,1098996520873828445),(36,106115422470188),(39,129757942980741),(42,837716263492231193),(43,106114550341660),(44,869297542688391196),(45,25994118978730491717664792),(46,990909029164531756),(47,8117526769114197041249),(48,79724055724060),(49,869295344135118974),(51,117111478493228),(52,869297541882413084),(53,106115154387097),(56,15235498188),(57,116560312934465),(58,6715371500897545953300),(59,837769598330011700),(61,869295343665135713),(63,38386973823950984403296281),(64,106114214789246),(65,112713432113196),(66,16577650814),(69,869297543761887260),(70,8117526769117149986913),(73,869295343664537645),(76,140752186957950),(77,2007253),(81,1153051260469248096),(83,140753327431825),(85,38386973706857394091696156),(88,116561118920801),(96,46733271146515),(100,16577273900),(101,414377899861417989),(103,2398324456702093926429),(106,391859901724794885),(108,25388696716618210033680388),(110,58337644350282688748757036),(114,1908905),(117,391848905400533023),(119,1941548),(120,122610244370528),(121,100616656674969),(122,1787975785337233453),(123,9076770979995400216723),(125,116556755902517),(126,120409476784156),(127,900820541056557159),(129,1925347),(131,436899197338689565),(133,1859747),(136,7822320299547502059549),(139,247727119583649817),(141,8560244123286015180844),(142,138000991568022),(143,15839592644),(149,106111328157724),(150,121510329843740),(151,436895896656257053),(155,869287647083741280),(156,134156258132164),(157,58337570639867037819969564),(158,134156258181346),(160,1076488965278654567),(162,120406926319644),(164,19608202234008747764003487757262618648),(167,140751448383532),(168,14295801989),(169,869295344738877536),(170,8117436689975360192540),(174,14295867589),(175,35738289102901),(176,905316444102705248),(177,1967616586453097127411857257381917),(181,5608382208890250829853),(182,119687456436870088726020100),(183,19647000130797662296588317),(184,869298092913721388),(186,12079964201),(188,12080971821),(192,106114214731872),(194,117659959025761),(195,106115556130860),(205,13490495621),(209,1908937),(210,106109314891804),(214,1941739),(218,116561655931021),(221,11342512172),(223,495452590436966473),(225,6752075841712262144073),(226,61964717110181085689552940),(227,129757540425924),(231,95668317397088),(234,106113677860892),(235,88520954478620),(241,106113677860960),(245,1058449278337572908),(246,1941722),(251,128657491927237),(257,118761551708293),(263,120960776315013),(265,16376488168),(268,13154721836),(269,134156257886371),(272,181),(283,16577388670),(291,100617059328044),(299,16846250110),(309,8560081976655254593682),(312,102266795630643),(316,17248559230),(317,8117522257819062239384),(320,11879653420),(321,75566645439072129009442860),(323,9224444023324233981996),(330,959377232891158631),(334,9445804940662265593952),(335,16376488105),(337,127558517211349),(338,106115557187628),(342,1062946280492335148),(344,1062952877964754988),(345,16040943742),(349,1099005867595612204),(350,127557644689452),(352,129757540425861),(353,74356059173763793182695453),(359,106115154387040),(364,16040452222),(365,1153049061714428000),(367,106114751733804),(368,8707822575626961051692),(370,116556755902524),(372,77378668843675153561550892),(373,954878033189175392),(376,9224471033375448555683),(380,141300197212256),(381,122606217838688),(387,14295834720),(388,140753462083710),(413,12953460780),(426,869297540876206108),(434,1076488965479981159),(445,1130532163961700479),(454,106115556016156),(458,121510330736668),(459,1153050711652548704),(479,8043627189635743055916),(501,77380034150460429453041761),(524,13423403111),(542,1153027620096704556),(543,16845996158),(545,105557210341421),(547,1098998720098902044),(553,3837386685926861209608),(560,98960409075757),(565,29318849441100411766554642),(568,60814736653244685496054321486259175449),(578,14027432032),(584,14026940512),(585,941364485729419361),(591,65289927250955012343316576),(593,128657692295196),(610,120960776315076),(627,1153058959533727870),(628,999917328065290387),(633,119311441272928),(636,119311307055200),(638,119310501748832),(641,463924643527991334),(642,977398780306587745),(649,31435871776156540220022801),(650,9003002018649834012804),(659,1108019663920160987),(675,140752387956862),(677,121510330736736),(682,100066833317991),(702,122609975935072),(728,9445732885817342558304),(731,9445723876418527690848),(762,9445804952206936621100),(767,98960140623917),(775,3800358068347996520473),(789,11274723373),(813,12214247475),(825,314472437127551907311691227158),(835,109962437927015),(846,3800452665382795550758),(908,1098996520873361436),(918,463922444504809545),(921,17248559200),(924,216056316706820),(926,218255339962372),(929,217706389553168),(941,220455168622608),(944,1787962040972025876),(958,1098998719897084000),(959,32439150157844),(969,71333338764831304618663980),(989,1062977069368344687),(1029,32988905807891),(1051,2170366398229054377863614130438148),(1058,1098999269787607193),(1062,463904850171043881),(1071,50583239565331),(1099,32989040254996),(1109,463904850171019305),(1117,1098999269854716051),(1122,572010485164728352),(1132,1004359347591594057),(1137,124809067012292),(1148,8560081979954259320968),(1160,124809335472341),(1164,94019519832167),(1190,1098999269787607136),(1197,328785314464317460),(1208,12282175574),(1210,328785314934104084),(1211,3578997142212260896793),(1212,571992890361061405),(1221,50583374045204),(1222,436884902009765917),(1229,391847256133091353),(1233,16624427273292065200537604),(1242,1745077),(1252,53332622581777),(1257,213857293451268),(1259,531478088451285062),(1265,531472590490353686),(1275,382838957366747165),(1293,382838957232504857),(1295,32439150026777),(1312,531472589483319315),(1315,138003475005653),(1322,653663775507530689626870317060),(1330,122609573044256),(1334,6752080344761731047497),(1342,17248010336),(1363,25993897523213369436422148),(1365,7969898771131109802080),(1378,1044935730676441251),(1380,1787962040972025885),(1381,571992890830938165),(1389,328785314866995220),(1407,16321753078515690612342788),(1415,1783460091014864912),(1444,436884902009823263),(1449,572010485164728400),(1459,531476438915391558),(1467,436884902009708561),(1468,968374536876777616),(1476,121510733455388),(1478,4353895523839958917142),(1495,14610258206123582955552),(1502,968391031162069145),(1505,38387453524891685003911241),(1525,128657693253660),(1528,3837359656632179630088),(1530,436900845800628241),(1533,1044941228704391337),(1555,463901001746030614),(1559,218256615219218),(1603,247727119583649812),(1606,128657692196892),(1635,106114550341785),(1645,8781713156152967176329),(1687,6235729168024661573778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x6e16f80e50235 0x183a00ac01510dd 0x8bc4d187131392 0x844334884d184e) (w 0x200c2aa881f0402 0x2c4198865107e 0x25dc40f402d801a 0x14e432804b9006)) (q (w 0x5401640659066 0x207c0238000805b 0xeec04d883f030a 0x1b6c00586870212) (w 0x54419886f001a 0x2840074047805a 0x3bc3a182e1185e 0x1c4c1d9837717ea))) (q (q (w 0x8bc02d82031096 0x13bc3348017109a 0x155440f8003094a 0x2194437883f030a) (w 0x34084800b1066 0xe00a802d008e 0x544028836519b5 0x8640dd80ef053e)) (q (w 0x2da00ac00d0136 0x3c0808451028a 0x26c02f84cb02ba 0x26c14f8c8d094a) (w 0x21945368ac510ee 0x2c03580e505fe 0x20cc0b5800d0006 0x39417f8bfb002a)))) (q (q (q (w 0x21bc005800300d6 0x1c429480b6802b 0x574015810109d2 0x106402f808d001e) (w 0xb600686f1094a 0x149c03e8b79033d 0xdec02b80610a5a 0xbc40f582470562)) (q (w 0xb6005802c808f 0x26c08582e1008d 0x1bc425280ef0676 0xb04015800e808f) (w 0xb41ca8b8900e2 0x3bc20c86f1008e 0xae00680dd0016 0x114a016c09b0a29))) (q (q (w 0x2c43288770066 0x71c1f08803001a 0x3bc02f802d0216 0x62016c00b0a0a) (w 0x275c33481ab08ee 0x2f0c4628b530c5a 0x3234019840d08a6 0x1b6c005886510ee)) (q (w 0xb4401800d0a62 0x2c343881f0056 0x3400180151066 0x54419800b00a6) (w 0x6400a862a8033 0x29b443b40159066 0x2c20c8bbd10ca 0x2c4324019801a))))) (q (q (q (q (w 0xc00c80148057 0x2c00d400390de 0x200c03f881e802b 0x12cc06e8015107e) (w 0xbfc06680268033 0x20fc401865b01ca 0x20cc00c862b10ca 0x101200cc0030016)) (q (w 0x7c1528051038a 0x86400a81bb04ca 0x5600580e505fe 0xefc48c811d0039) (w 0xcec1c680fd00d2 0x804553401b801a 0x14c442f80cb1316 0x68406d801b04f6))) (q (q (w 0x33456d897512b6 0x4440158803103e 0xc259800b002a 0x6e41980190652) (w 0x5ac02280551005 0xc419801b0c56 0x6d43c940198032 0xbfc10c80ef04ca)) (q (w 0x6e006800b01ca 0x754000853102a9 0x212c08486db0776 0x6006883f002e) (w 0xecc000810702c5 0x207c00b884d0cd2 0x6c343883f0aaa 0x3441984b30016)))) (q (q (q (w 0x219453689708003 0xc00c800b0002 0x10c4254001801a 0x20fc09781d50156) (w 0x20cc00080931066 0x4ac000c0190006 0x1a5c53283088007 0xf6c0d0805705b2)) (q (w 0xe3413c80ef0676 0x29c15e8492802f 0x3bc00580e5029e 0x219443782790096) (w 0x2c00180011066 0x5403280168007 0x2c00080030966 0x2fc41f0808c8007))) (q (q (w 0xa7c0b68c8d005e 0x202c10b82050e7a 0x182c09d884b06d6 0x21bc04d88030016) (w 0x441f862b001a 0x20cc005800310ca 0x17fc09d884a802b 0x200c0668a1b00ea)) (q (w 0x4419865b002a 0x45c41f40158006 0x5441980179006 0x2fec02b40158006) (w 0x18ac07282ff07ba 0x54001883304f2 0xb0c40f40198002 0x8dc00c88330416)))))) (q (q (q (q (q (w 0xe0008003002a 0x754040805900ed 0x75413c843c802b 0x2043154019871a) (w 0x5600a801903aa 0x2041f582d9198d 0x9e400580e505fe 0x16c2898b0e8033)) (q (w 0x212c1b688ab1592 0x207c182822f0092 0x643438865107e 0x20cc00a81090016) (w 0x18ac00680010006 0xc00088330032 0x6000800300f6 0x6ea001c09b0e31))) (q (q (w 0xf8423a842f004a 0x207c3998219029e 0x400ac02b0c16 0x540064019801a) (w 0x1dfc045884a802b 0xc401886f019a 0x640008833103e 0x416780168007)) (q (w 0x644198003103e 0x60440f400390ee 0xe0008003002f 0x103418286731335) (w 0x219441f80e70c16 0x1b5416788331006 0x207c00680010016 0xe00080170006)))) (q (q (q (w 0x25d40c381a102e1 0x20cc40180c5143e 0x5d40058865034a 0x6600180178002) (w 0xc00c80311065 0x26422840038002 0x41aa4019872e 0x1c3f884708037)) (q (w 0x85c1028877106e 0xdac16d880b0032 0x207c09580e505fe 0x212c41f82f9002e) (w 0x20cc001801b04e2 0x200c00588650c16 0x20fa003c00d0002 0x5c0628015190e))) (q (q (w 0x1c00088031066 0x5c0a9881e800f 0x1e00380030002 0x140c35588d90611) (w 0x40c1414015801a 0x121403e843f08a2 0xbec07785f50922 0xdc330830901e2)) (q (w 0xa7426f4017801a 0x21dc2be808509e6 0x8bc01b8661002a 0x207c41f8019801a) (w 0x2c20c8865026e 0x52005c00d05f2 0x207c43b8661045e 0x5600688650aaa))))) (q (q (q (q (w 0x400380030015 0x2c0f180628017 0x60008003000e 0x2001c02916cd) (w 0xf441940018442 0x2162003c8030002 0x884003400b8002 0x6e0a4800c800f)) (q (w 0x6fa00ec109000d 0x10a42dc84750f76 0xa0410c83e1027a 0x103430580ef01ca) (w 0x14151401f801a 0x13bc10180f7088e 0x106404d8085094a 0x1600680070072))) (q (q (w 0x9600e821714a9 0x2fac00f884510ed 0x219440f80e50426 0x9e00380390136) (w 0xa6003803910c9 0x21dc235840d1481 0x225c5a48005073a 0x3436a8acb02be)) (q (w 0x25c453681c2800b 0x394002802b907e 0x182c0138833103e 0x1c00680290016) (w 0x401388330886 0x21dc2778022800b 0x4f40ae8071003e 0x219407280c90432)))) (q (q (q (w 0x3bc04d8833103e 0x1c00080670832 0x33c015401f801a 0xa54432860b131a) (w 0x2c1ba8833103e 0x1c0068005003e 0x7e12e842c800b 0x13743eb818b0eb5)) (q (w 0x8e4eb85930a86 0x1d84520821101b1 0x7c23b8023175e 0x2ddc1e783c905ae) (w 0x1b5401d860d0402 0x7e006801d081a 0x8e04d821b00b9 0x10ac2cb82590d39))) (q (q (w 0x9e006840d0852 0x8c64681030271 0x21dc00f802707c2 0x80400d883f177a) (w 0x12cc41988650076 0x1430686d50136 0x34003801d0832 0x2ef45c688768037)) (q (w 0x2d240c7818b107e 0x6e420c886502de 0xb5c003800d0076 0x20cc01d83cf0792) (w 0x19c077801b0372 0x3400580050daa 0x26d40028175000e 0xa8c0fb88e2800b))))))) (q (q (q (q (q (w 0x26c3be84f9053e 0x6e0728007000a 0x26c45d894d0069 0x7e003800509f2) (w 0x16da00dc01b103d 0xa1c0e786830d0a 0x13e404d82470576 0x82c00381ad000a)) (q (w 0x3c0fb8833003e 0x83c52384c51222 0x26c3be84f91176 0x14183801b04aa) (w 0x139c41f401f800e 0x29f412b82b30032 0x20cc432897908a2 0x106400f812d0a96))) (q (q (w 0x26c3be800b060e 0x1c006801b000a 0x6643780058442 0x6e00080050161) (w 0x104010879304cd 0x23e200fc007001a 0x113c2028365009a 0x1400680070896)) (q (w 0xab422681408043 0x1400681b5080a 0x7ac1b180128047 0x84011808308a2) (w 0xbac0a7869514fa 0x86400d801f001e 0x1407780e50502 0x3ec41940138002)))) (q (q (q (w 0x86002800b003f 0x8e07781a3009d 0x207c41f8a7d002d 0x4e009801b0042) (w 0x39414080f304d5 0x1400f4017800e 0x1c279849e803f 0x9e0c68afe8043)) (q (w 0x80439689e30182 0x219443b8497081a 0x84419803b103e 0x440118419003e) (w 0x6c19486d5001e 0x740058013002e 0x28a00bc00d0032 0x1c53e80ef05d2))) (q (q (w 0x9e06a80268047 0x103439689e30182 0x844328877092e 0x20cc01d80230832) (w 0x2c00b81ef003e 0x4c19486d50036 0x4e0068019003a 0x10427e819b1555)) (q (w 0x16c200bc00f000e 0x13cc2be83970946 0x6e00381d714fa 0xf8428481ed023d) (w 0x1034001c0250006 0x274c3a4801b10ee 0x81407a80c10fba 0x3c30589f70022))))) (q (q (q (q (w 0x1b5400b8865107e 0x39412a80fb0886 0x4002800d0032 0x460b08006801f) (w 0x142401281ed007d 0x1f744e985730e92 0x125c20680eb0e5a 0x85c43b80f50182)) (q (w 0xc1430589f70036 0x7bc008883f10ca 0x110c12a80e5001e 0x1400c800d01f6) (w 0x2c039862b0002 0x600280131066 0x278c0e780db1a5d 0x1cb4206855d0a8e))) (q (q (w 0x3cc008849710ca 0xb9453e86d512e2 0x64003807308c2 0x2c0bc8005001a) (w 0x2192000c0130002 0x25c400880ff0386 0x53a007c007001a 0x4e002821905d6)) (q (w 0x1c279808501ed 0x1c00a883e800f 0x29f401184190026 0x1cc0008009003e) (w 0x56002800d0016 0x1ce43a487db0005 0x1034102821713a6 0x1c43288770c16)))) (q (q (w 0x95407280110832 0x6417280a10daa 0x20cc3158005001a 0x1cc000801508c2) (w 0x278a001c0050016 0x10343968201004e 0x207c4328877092e 0x4c20c88330042)) (q (w 0x1b5400f8a7d0046 0x1cc00080a10012 0x7400183290016 0x6002800d0032) (w 0x20cc172800f0c55 0x1cc001800108c2 0x11080050016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h28 h44 h56 h58 h60 h62 h64 h74 h89 h92 h95 h126 h188
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u18 Z866 18),Z1756,Z2646⟩,⟨⟨(R u7 Z336 7),(R (R Z4167 u62 62) u126 126),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1051,(R (R Z2035 u39 39) u56 56),(R u120 Z2889 120)⟩,⟨Z535,(R u120 Z1227 120),(R Z2272 u124 124),(R u121 Z3143 121)⟩,⟨(R u7 Z713 7),Z1529,Z2418,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u18 Z887 18),Z1822,Z2683⟩,⟨Z387,(R u18 Z1093 18),(R u57 Z2083 57),(R u57 Z2921 57)⟩,⟨Z590,(R (R (R Z1336 u82 82) u89 89) u92 92),(R u101 Z2310 101),Z3258⟩,⟨Z758,Z1560,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨Z181,Z4053,Z181,Z181⟩,Z948,Z1870,(R u101 Z2742 101)⟩,⟨Z450,(R u7 Z1146 7),Z2155,(R u121 Z2939 121)⟩,⟨Z629,(R (R (R Z1389 u89 89) u92 92) u95 95),(R Z2353 u62 62),Z3324⟩,⟨Z778,Z1614,(R u57 Z2499 57),Z3690⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,Z1002,(R u37 Z1914 37),Z2806⟩,⟨Z497,(R Z1205 u56 56),Z2218,(R u57 Z3013 57)⟩,⟨(R Z673 u142 142),(R (R Z1499 u89 89) u95 95),Z2385,Z3412⟩,⟨Z802,Z1712,(R Z2592 u82 82),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u18 Z873 18),(R Z1763 u97 97),Z2651⟩,⟨(R u7 Z341 7),Z1058,(R u120 Z2053 120),(R u120 Z2893 120)⟩,⟨Z546,(R u57 Z1244 57),Z2276,(R Z3155 u126 126)⟩,⟨(R u7 Z720 7),Z1537,Z2427,Z3505⟩⟩,⟨⟨⟨Z156,Z4018,Z156,Z156⟩,Z921,(R (R Z1839 u44 44) u164 164),(R u120 Z2692 120)⟩,⟨(R u1 Z396 1),(R Z1123 u82 82),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨(R (R Z596 u74 74) u92 92),Z1341,(R u101 Z2317 101),(R Z3262 u95 95)⟩,⟨Z764,Z1565,Z2475,Z3635⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2772⟩,⟨Z454,(R u71 Z1167 71),(R Z2167 u74 74),(R u121 Z2980 121)⟩,⟨Z637,Z1447,Z2362,Z3351⟩,⟨Z787,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3701⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,(R (R Z1020 u82 82) u92 92),(R u101 Z1934 101),Z2824⟩,⟨Z509,(R u120 Z1212 120),Z2222,(R u121 Z3037 121)⟩,⟨(R Z678 u142 142),Z1503,Z2392,Z3425⟩,⟨Z807,Z1727,Z2606,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3978 u62 62) u126 126),Z35,Z35⟩,(R u18 Z878 18),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 Z2661 60)⟩,⟨(R Z360 u136 136),(R Z1075 u69 69),(R u120 Z2057 120),(R u120 Z2906 120)⟩,⟨(R (R Z568 u44 44) u140 140),(R u57 Z1251 57),(R u37 Z2285 37),Z3227⟩,⟨(R Z728 u143 143),(R Z1550 u126 126),Z2435,Z3547⟩⟩,⟨⟨⟨Z160,Z4029,Z160,Z160⟩,Z932,Z1848,(R u37 Z2712 37)⟩,⟨(R u1 Z405 1),(R Z1128 u82 82),(R Z2112 u97 97),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z602,Z1358,Z2329,Z3300⟩,⟨Z770,Z1571,Z2484,Z3651⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4070,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z966 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2780 120)⟩,⟨Z458,Z1182,Z2183,Z2999⟩,⟨(R Z647 u69 69),(R Z1470 u157 157),Z2373,Z3372⟩,⟨Z794,Z1647,(R u121 Z2532 121),Z3742⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4140,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1025,(R u101 Z1939 101),(R u120 Z2834 120)⟩,⟨(R Z519 u3 3),Z1219,Z2254,(R u121 Z3041 121)⟩,⟨(R Z699 u74 74),Z1511,(R Z2404 u39 39),Z3445⟩,⟨(R u18 (R u1 Z814 1) 18),(R Z1735 u33 33),(R Z2618 u179 179),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3990,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R u18 Z882 18),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2676⟩,⟨(R u71 Z368 71),(R u18 Z1083 18),(R u57 Z2070 57),(R u120 Z2910 120)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u18 Z1293 18),(R u37 Z2294 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z742 71),Z1556,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3602⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4038,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z943 u3 3),Z1866,(R Z2722 u181 181)⟩,⟨Z443,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨(R Z623 u5 5),(R (R Z1365 u28 28) u155 155),Z2340,Z3319⟩,⟨Z774,Z1579,Z2488,Z3666⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4077 u62 62) u126 126),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u18 Z973 18),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨Z462,Z1193,(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z664,(R (R Z1494 u89 89) u95 95),(R Z2380 u126 126),Z3385⟩,⟨Z798,(R (R Z1655 u92 92) u95 95),Z2588,Z3750⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1041,Z2024,Z2843⟩,⟨Z525,(R u120 Z1223 120),Z2262,(R u57 Z3118 57)⟩,⟨(R Z703 u74 74),(R Z1524 u62 62),Z2411,Z3472⟩,⟨(R u65 Z849 65),Z1752,Z2642,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3958 u62 62) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u18 Z868 18),Z1758,Z2647⟩,⟨(R u7 Z338 7),Z1053,(R u120 Z2049 120),(R u120 Z2890 120)⟩,⟨Z538,(R u120 Z1228 120),(R Z2273 u124 124),(R u121 Z3144 121)⟩,⟨(R u7 Z714 7),Z1531,Z2420,Z3500⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4005,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R u18 Z889 18),Z1825,(R u120 Z2685 120)⟩,⟨(R u1 Z389 1),(R u18 Z1094 18),(R Z2086 u33 33),(R u57 Z2922 57)⟩,⟨(R (R Z593 u74 74) u92 92),(R (R (R Z1337 u74 74) u89 89) u92 92),(R u101 Z2311 101),(R Z3259 u95 95)⟩,⟨Z759,Z1562,Z2463,Z3613⟩⟩,⟨⟨⟨Z182,Z4056,Z182,Z182⟩,Z950,(R u37 Z1875 37),Z2748⟩,⟨Z451,(R u7 Z1148 7),Z2164,(R u121 Z2940 121)⟩,⟨Z631,(R (R (R Z1390 u89 89) u92 92) u95 95),(R Z2354 u62 62),Z3325⟩,⟨Z779,Z1620,(R u57 Z2503 57),Z3691⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,(R (R Z1017 u82 82) u92 92),(R Z1931 u166 166),Z2817⟩,⟨Z499,(R Z1206 u56 56),Z2219,(R u57 Z3014 57)⟩,⟨(R Z674 u142 142),Z1500,Z2386,Z3413⟩,⟨Z803,Z1723,(R Z2593 u82 82),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u18 Z875 18),Z1765,(R u60 Z2655 60)⟩,⟨(R u7 Z342 7),Z1060,(R u120 Z2054 120),(R u120 Z2894 120)⟩,⟨Z547,(R u57 Z1245 57),(R u37 Z2278 37),Z3211⟩,⟨(R u7 Z722 7),Z1538,(R Z2430 u103 103),Z3506⟩⟩,⟨⟨⟨Z157,Z4022,Z157,Z157⟩,Z922,(R (R Z1842 u44 44) u164 164),(R Z2697 u124 124)⟩,⟨(R u1 Z398 1),(R Z1124 u82 82),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R Z597 u92 92),Z1352,(R u101 Z2320 101),(R Z3263 u95 95)⟩,⟨Z765,Z1566,Z2476,Z3644⟩⟩,⟨⟨⟨Z186,(R (R Z4063 u62 62) u126 126),Z186,Z186⟩,Z958,(R u101 Z1891 101),(R (R Z2774 u56 56) u62 62)⟩,⟨Z455,(R u71 Z1171 71),(R Z2168 u74 74),(R u121 Z2981 121)⟩,⟨Z638,Z1457,Z2366,Z3352⟩,⟨Z788,(R (R Z1630 u64 64) u160 160),(R u121 Z2523 121),Z3703⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4133,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1021 u92 92),(R u101 Z1936 101),(R (R Z2829 u39 39) u56 56)⟩,⟨Z512,Z1213,Z2250,(R u121 Z3038 121)⟩,⟨Z680,Z1505,Z2394,Z3427⟩,⟨Z808,Z1728,Z2613,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3981,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u18 Z879 18),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 Z2662 60)⟩,⟨(R u71 Z365 71),Z1076,(R Z2059 u103 103),(R u120 Z2907 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z1253 57),(R u37 Z2287 37),Z3231⟩,⟨(R u71 Z733 71),(R Z1551 u126 126),Z2437,Z3550⟩⟩,⟨⟨⟨Z161,(R (R Z4032 u62 62) u126 126),Z161,Z161⟩,Z935,Z1857,(R u37 Z2714 37)⟩,⟨(R Z410 u137 137),Z1129,Z2117,(R u121 Z2930 121)⟩,⟨Z605,(R (R Z1362 u28 28) u155 155),Z2330,(R u120 Z3310 120)⟩,⟨Z771,Z1572,Z2485,Z3661⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4071,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z969 u67 67),Z1905,(R u120 Z2783 120)⟩,⟨Z459,Z1183,Z2185,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z651 u69 69),(R Z1471 u157 157),(R Z2376 u126 126),Z3373⟩,⟨Z795,Z1648,Z2541,Z3743⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4141,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1027,(R u101 Z1940 101),(R u120 Z2837 120)⟩,⟨Z520,Z1220,Z2256,Z3105⟩,⟨(R Z700 u74 74),Z1512,(R Z2406 u39 39),Z3446⟩,⟨(R u18 (R u1 Z817 1) 18),(R Z1737 u33 33),(R Z2619 u179 179),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u18 Z883 18),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2677⟩,⟨(R u71 Z369 71),(R u18 Z1087 18),(R u57 Z2074 57),(R u120 Z2911 120)⟩,⟨Z577,(R u18 Z1305 18),(R Z2299 u173 173),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z746 71),Z1557,(R (R Z2457 u44 44) u176 176),Z3604⟩⟩,⟨⟨⟨Z178,Z4041,Z178,Z178⟩,Z944,Z1867,(R u101 Z2729 101)⟩,⟨Z444,(R u7 Z1139 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R Z625 u5 5),(R (R Z1366 u28 28) u155 155),Z2342,Z3321⟩,⟨Z775,Z1606,(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4105,(R Z270 u5 5),(R Z270 u5 5)⟩,Z976,(R u37 Z1910 37),(R u120 Z2795 120)⟩,⟨Z493,Z1194,(R (R Z2194 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨Z665,(R (R Z1495 u89 89) u95 95),(R Z2381 u126 126),Z3386⟩,⟨Z799,(R Z1656 u95 95),(R Z2589 u82 82),Z3752⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4151 u62 62) u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),Z2026,Z2850⟩,⟨Z526,(R u120 Z1224 120),Z2264,(R u57 Z3123 57)⟩,⟨(R Z704 u74 74),(R Z1525 u62 62),Z2412,Z3488⟩,⟨(R u65 Z853 65),Z1753,Z2643,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z869 18),(R Z1760 u97 97),(R u60 Z2649 60)⟩,⟨(R u7 Z339 7),Z1054,(R u120 Z2051 120),(R u120 Z2891 120)⟩,⟨(R Z541 u67 67),(R u57 Z1239 57),(R Z2274 u124 124),(R u121 Z3149 121)⟩,⟨(R u7 Z716 7),Z1532,Z2421,Z3501⟩⟩,⟨⟨⟨Z141,(R (R Z4015 u62 62) u126 126),Z141,Z141⟩,Z917,Z1831,(R u120 Z2686 120)⟩,⟨(R u1 Z392 1),(R Z1100 u150 150),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨(R Z594 u74 74),(R (R (R (R Z1338 u74 74) u82 82) u89 89) u92 92),(R u101 Z2313 101),(R Z3260 u95 95)⟩,⟨Z761,Z1563,Z2465,Z3632⟩⟩,⟨⟨⟨Z183,Z4057,Z183,Z183⟩,Z952,(R u37 Z1876 37),Z2753⟩,⟨Z452,(R u7 Z1149 7),(R Z2165 u74 74),(R u121 Z2942 121)⟩,⟨Z632,(R (R Z1391 u89 89) u92 92),Z2356,Z3327⟩,⟨Z780,(R (R Z1627 u28 28) u160 160),(R u57 Z2506 57),Z3692⟩⟩,⟨⟨⟨Z289,(R (R Z4112 u62 62) u126 126),Z289,Z289⟩,(R (R Z1018 u82 82) u92 92),(R u101 Z1932 101),Z2819⟩,⟨Z500,Z1209,Z2220,(R u57 Z3015 57)⟩,⟨(R Z675 u142 142),Z1501,Z2388,Z3420⟩,⟨Z804,Z1724,Z2594,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z876 18),Z1773,(R u60 Z2656 60)⟩,⟨(R u7 Z343 7),Z1067,Z2055,(R u120 Z2896 120)⟩,⟨Z548,(R u57 Z1248 57),(R u37 Z2281 37),Z3225⟩,⟨(R u7 Z723 7),Z1540,(R Z2432 u103 103),Z3524⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z924,(R (R Z1843 u44 44) u164 164),Z2700⟩,⟨(R u1 Z401 1),(R Z1125 u82 82),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R (R Z598 u74 74) u92 92),Z1353,(R u101 Z2322 101),(R u120 Z3298 120)⟩,⟨Z768,Z1568,Z2482,Z3645⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,Z961,(R u101 Z1892 101),(R Z2776 u56 56)⟩,⟨Z456,(R u71 Z1174 71),(R Z2169 u74 74),(R u121 Z2982 121)⟩,⟨Z641,(R Z1468 u157 157),Z2368,Z3353⟩,⟨Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2525 121),Z3704⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4135,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1022 u82 82) u92 92),(R u101 Z1937 101),(R (R Z2830 u39 39) u56 56)⟩,⟨(R Z514 u3 3),(R u120 Z1215 120),Z2251,(R u121 Z3039 121)⟩,⟨Z682,Z1506,Z2395,Z3430⟩,⟨Z810,Z1729,(R Z2615 u179 179),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u18 Z880 18),Z1799,(R u60 Z2667 60)⟩,⟨(R u71 Z366 71),(R u18 Z1077 18),Z2064,(R u120 Z2908 120)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u57 Z1254 57),(R u37 Z2290 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z736 71),Z1554,Z2439,Z3551⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4033,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z938 u3 3),Z1859,(R u37 Z2716 37)⟩,⟨(R u65 Z424 65),(R u7 Z1132 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨Z609,(R (R Z1363 u28 28) u155 155),Z2333,Z3317⟩,⟨Z772,Z1574,Z2486,Z3663⟩⟩,⟨⟨⟨Z261,Z4072,Z261,Z261⟩,Z970,(R u37 Z1906 37),Z2786⟩,⟨Z460,Z1184,Z2188,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z652,(R Z1472 u157 157),(R Z2378 u126 126),Z3382⟩,⟨Z796,(R (R Z1653 u92 92) u95 95),(R u18 Z2551 18),Z3745⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4142,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1028,Z2011,(R u120 Z2839 120)⟩,⟨Z522,(R u120 Z1221 120),Z2258,(R u57 Z3116 57)⟩,⟨(R Z701 u74 74),Z1514,(R Z2408 u39 39),Z3449⟩,⟨(R u18 (R u1 Z821 1) 18),Z1749,Z2627,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3994,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u18 Z884 18),Z1818,(R u120 Z2679 120)⟩,⟨(R u71 Z370 71),(R u18 Z1088 18),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨Z579,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1558,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨Z179,Z4042,Z179,Z179⟩,Z945,Z1868,(R u101 Z2734 101)⟩,⟨Z446,(R u7 Z1141 7),Z2144,(R u121 Z2936 121)⟩,⟨Z626,Z1387,Z2344,Z3322⟩,⟨Z776,Z1608,(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨Z285,Z4106,Z285,Z285⟩,(R u18 Z982 18),(R u37 Z1911 37),Z2798⟩,⟨Z494,Z1196,(R (R Z2195 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨Z668,(R (R Z1496 u89 89) u95 95),Z2382,Z3388⟩,⟨Z800,(R (R Z1657 u92 92) u95 95),(R Z2590 u82 82),Z3753⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z4156 u62 62) u126 126),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1049 u5 5),Z2029,(R Z2858 u103 103)⟩,⟨Z529,Z1225,Z2267,(R u57 Z3124 57)⟩,⟨(R u7 Z707 7),Z1527,Z2414,Z3489⟩,⟨(R (R Z859 u82 82) u89 89),Z1754,Z2644,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3962,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u18 Z871 18),(R Z1761 u97 97),Z2650⟩,⟨(R u7 Z340 7),Z1056,Z2052,(R u120 Z2892 120)⟩,⟨(R Z545 u67 67),(R u57 Z1242 57),(R Z2275 u124 124),(R u121 Z3150 121)⟩,⟨(R u7 Z719 7),Z1534,Z2424,Z3503⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,Z919,Z1837,Z2689⟩,⟨(R u1 Z395 1),Z1111,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨(R (R Z595 u74 74) u92 92),(R (R (R Z1339 u74 74) u82 82) u89 89),(R u101 Z2316 101),(R Z3261 u95 95)⟩,⟨Z762,Z1564,Z2468,Z3633⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z954,(R u37 Z1885 37),Z2760⟩,⟨Z453,(R u71 Z1161 71),(R Z2166 u74 74),(R u121 (R Z2945 u89 89) 121)⟩,⟨Z635,(R (R Z1393 u89 89) u95 95),Z2359,Z3328⟩,⟨Z785,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3696⟩⟩,⟨⟨⟨Z290,Z4113,Z290,Z290⟩,(R Z1019 u82 82),(R u101 Z1933 101),Z2821⟩,⟨Z503,Z1210,Z2221,(R u121 Z3036 121)⟩,⟨(R Z676 u142 142),Z1502,Z2389,Z3424⟩,⟨Z806,Z1726,Z2600,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3975,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u18 Z877 18),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2657⟩,⟨(R u7 Z344 7),(R Z1072 u69 69),(R u120 Z2056 120),(R u120 Z2901 120)⟩,⟨Z551,(R u57 Z1250 57),(R u37 Z2284 37),Z3226⟩,⟨(R u7 Z725 7),Z1543,(R Z2433 u103 103),Z3545⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,Z926,(R (R Z1844 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨(R u1 Z402 1),Z1126,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨Z599,Z1355,Z2325,(R u120 Z3299 120)⟩,⟨Z769,Z1569,Z2483,Z3647⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4067,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z964 u67 67),(R u101 Z1901 101),(R (R Z2777 u56 56) u62 62)⟩,⟨Z457,(R Z1177 u95 95),Z2170,(R (R Z2998 u124 124) u126 126)⟩,⟨Z644,(R Z1469 u157 157),Z2370,Z3359⟩,⟨Z791,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3706⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4138 u62 62) u126 126),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,(R u101 Z1938 101),(R u120 Z2833 120)⟩,⟨(R Z515 u3 3),(R u120 Z1217 120),Z2253,(R u121 Z3040 121)⟩,⟨Z694,Z1508,Z2401,Z3443⟩,⟨Z811,Z1732,(R Z2616 u179 179),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3987,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u18 Z881 18),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2674 120)⟩,⟨(R u71 Z367 71),(R u18 Z1081 18),(R u57 Z2067 57),(R u120 Z2909 120)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1288,(R u37 Z2291 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z740 71),Z1555,Z2444,Z3601⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4034,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z940 u3 3),Z1865,(R u37 Z2719 37)⟩,⟨(R (R Z436 u74 74) u89 89),(R u7 Z1135 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨(R Z621 u5 5),(R (R Z1364 u28 28) u155 155),Z2336,Z3318⟩,⟨Z773,Z1577,Z2487,Z3665⟩⟩,⟨⟨⟨Z264,Z4074,Z264,Z264⟩,(R u18 Z971 18),(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨Z461,Z1187,(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z653,(R Z1473 u157 157),(R Z2379 u126 126),Z3384⟩,⟨Z797,(R (R Z1654 u92 92) u95 95),(R (R Z2562 u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4145 u62 62) u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,Z2022,(R u120 Z2841 120)⟩,⟨Z523,Z1222,Z2260,(R u57 Z3117 57)⟩,⟨Z702,Z1517,Z2409,Z3469⟩,⟨(R u1 Z825 1),Z1750,Z2641,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z3997 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u18 Z885 18),Z1819,(R u120 Z2680 120)⟩,⟨Z386,(R u18 Z1089 18),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨Z581,(R (R (R (R Z1335 u74 74) u82 82) u89 89) u92 92),(R u101 Z2307 101),(R Z3237 u191 191)⟩,⟨(R Z754 u95 95),Z1559,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3609⟩⟩,⟨⟨⟨Z180,(R (R Z4048 u62 62) u126 126),Z180,Z180⟩,Z947,Z1869,(R u101 Z2736 101)⟩,⟨Z447,(R u7 Z1145 7),Z2145,(R u121 Z2937 121)⟩,⟨Z628,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2347,Z3323⟩,⟨Z777,Z1609,(R u57 Z2497 57),Z3689⟩⟩,⟨⟨⟨Z286,Z4107,Z286,Z286⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1913 37),(R Z2804 u126 126)⟩,⟨Z496,Z1199,Z2217,(R u57 Z3012 57)⟩,⟨Z671,(R Z1498 u89 89),Z2383,Z3390⟩,⟨Z801,(R Z1658 u92 92),(R Z2591 u82 82),Z3754⟩⟩,⟨⟨⟨Z334,(R (R Z4160 u62 62) u126 126),Z334,Z334⟩,Z1050,(R (R Z2034 u39 39) u56 56),(R u120 Z2887 120)⟩,⟨Z531,(R u120 Z1226 120),(R Z2270 u124 124),(R u121 Z3142 121)⟩,⟨(R u7 Z710 7),Z1528,Z2415,Z3491⟩,⟨(R u18 Z865 18),Z1755,Z2645,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
